/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Mohammadi, Hasan Barzegar, "New
   boundes for Sombor index of Graphs", arXiv:2409.07099, https://arxiv.org/abs/2409.07099.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07099.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted AM-GM Bounds and Asymptotic Ratio for the Sombor Index

Formalization of Section 5 (Theorems 5.3 and 5.4) of *New Boundes for Sombor Index of Graphs* by
Maryam Mohammadi and Hasan Barzegar (`arXiv:2409.07099`), using standard Lean axioms:

- **Aldaz (2011), Theorem 2.1**: `aldaz_2011_theorem_2_1`, comparing weighted arithmetic-geometric
  gaps across arbitrary positive probability weight vectors.
- **Theorem 5.3 (bounds, sufficient equality, sharp equality characterization, and refutation of
  the stated "only if" clause)**: `theorem_5_3`, `theorem_5_3_eq_of_const_or_uniform`,
  `theorem_5_3_left_eq_iff`, `theorem_5_3_right_eq_iff`, together with the explicit 13-vertex,
  11-edge counterexample graph `counterexample53Graph` ($T_9 \sqcup K_{1,3}$) in
  `theorem_5_3_left_only_if_counterexample` and `theorem_5_3_right_only_if_counterexample`.
- **Theorem 5.4 (bounds and refutation of the asymptotic limit claim)**: `somborRatio_mem_Icc`,
  `somborRatio_pos`, `somborRatio_eq_one_of_const_dRadius`, `somborRatio_cycleGraph`,
  `cycleGraph_standing_witness`, `theorem_5_4_limit_refuted`, and
  `not_forall_connected_tendsto_somborRatio_exp_neg_gamma`.
-/

public section

open scoped BigOperators Finset Topology
open Filter SimpleGraph

namespace Papers.arxiv_2409_07099

/-! ### Aldaz (2011), Theorem 2.1 and general equality analysis -/

section Aldaz

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma inf'_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    0 < Finset.univ.inf' Finset.univ_nonempty w := by
  rw [Finset.lt_inf'_iff]
  exact fun i _ ↦ hw i

private lemma sup'_pos {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    0 < Finset.univ.sup' Finset.univ_nonempty w := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact lt_of_lt_of_le (hw i) (Finset.le_sup' w (Finset.mem_univ i))

private lemma inf'_div_sup'_le_one {α β : ι → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hα_sum : ∑ i, α i = 1) (hβ_sum : ∑ i, β i = 1) :
    Finset.univ.inf' Finset.univ_nonempty α / Finset.univ.sup' Finset.univ_nonempty β ≤ 1 := by
  set α_min := Finset.univ.inf' Finset.univ_nonempty α
  set β_max := Finset.univ.sup' Finset.univ_nonempty β
  have hα_min_pos : 0 < α_min := inf'_pos hα
  have hβ_max_pos : 0 < β_max := sup'_pos hβ
  have hle : ∀ i, (α_min / β_max) * β i ≤ α i := fun i ↦ by
    have h1 : β i ≤ β_max := Finset.le_sup' β (Finset.mem_univ i)
    have h2 : α_min ≤ α i := Finset.inf'_le α (Finset.mem_univ i)
    have h3 : (α_min / β_max) * β i ≤ α_min := by
      calc (α_min / β_max) * β i
          ≤ (α_min / β_max) * β_max := by gcongr
        _ = α_min := div_mul_cancel₀ _ hβ_max_pos.ne'
    exact h3.trans h2
  have hsum : ∑ i, (α_min / β_max) * β i ≤ ∑ i, α i :=
    Finset.sum_le_sum fun i _ ↦ hle i
  rw [← Finset.mul_sum, hβ_sum, hα_sum, mul_one] at hsum
  exact hsum

private lemma eq_of_inf'_eq_sup' {α β : ι → ℝ}
    (hα_sum : ∑ i, α i = 1) (hβ_sum : ∑ i, β i = 1)
    (h : Finset.univ.inf' Finset.univ_nonempty α = Finset.univ.sup' Finset.univ_nonempty β) :
    α = β := by
  have hle : ∀ i ∈ (Finset.univ : Finset ι), β i ≤ α i := fun i _ ↦
    (Finset.le_sup' β (Finset.mem_univ i)).trans
      (h.symm.trans_le (Finset.inf'_le α (Finset.mem_univ i)))
  have hsum : ∑ i ∈ (Finset.univ : Finset ι), β i = ∑ i ∈ (Finset.univ : Finset ι), α i := by
    rw [hα_sum, hβ_sum]
  funext i
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum i (Finset.mem_univ i) |>.symm

omit [Fintype ι] [Nonempty ι] in
private lemma prod_rpow_eq {s : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    ∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

omit [Nonempty ι] in
private lemma prod_rpow_split {x α β γ : ι → ℝ} {c : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hc_pos : 0 < c)
    (hsplit : ∀ i, α i = c * β i + (1 - c) * γ i) :
    ∏ i, x i ^ α i = (∏ i, x i ^ β i) ^ c * (∏ i, x i ^ γ i) ^ (1 - c) := by
  by_cases hpos : ∀ i, 0 < x i
  · have h1 : ∀ i, x i ^ α i = (x i ^ β i) ^ c * (x i ^ γ i) ^ (1 - c) := fun i ↦ by
      rw [hsplit i, Real.rpow_add (hpos i), ← Real.rpow_mul (hx i), ← Real.rpow_mul (hx i)]
      ring_nf
    calc ∏ i, x i ^ α i
        = ∏ i, ((x i ^ β i) ^ c * (x i ^ γ i) ^ (1 - c)) :=
          Finset.prod_congr rfl fun i _ ↦ h1 i
      _ = (∏ i, (x i ^ β i) ^ c) * (∏ i, (x i ^ γ i) ^ (1 - c)) := Finset.prod_mul_distrib
      _ = (∏ i, x i ^ β i) ^ c * (∏ i, x i ^ γ i) ^ (1 - c) := by
          rw [prod_rpow_eq (fun i _ ↦ Real.rpow_nonneg (hx i) _),
              prod_rpow_eq (fun i _ ↦ Real.rpow_nonneg (hx i) _)]
  · push Not at hpos
    obtain ⟨i₀, hi₀⟩ := hpos
    have hx₀ : x i₀ = 0 := le_antisymm hi₀ (hx i₀)
    have hL : ∏ i, x i ^ α i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hx₀, Real.zero_rpow (hα i₀).ne'])
    have hA : ∏ i, x i ^ β i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hx₀, Real.zero_rpow (hβ i₀).ne'])
    rw [hL, hA, Real.zero_rpow hc_pos.ne', zero_mul]

private lemma aldaz_lower_bound {x α β : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hα_sum : ∑ i, α i = 1) (hβ_sum : ∑ i, β i = 1) :
    let α_min := Finset.univ.inf' Finset.univ_nonempty α
    let β_max := Finset.univ.sup' Finset.univ_nonempty β
    (α_min / β_max) * ((∑ i, β i * x i) - ∏ i, x i ^ β i) ≤
      (∑ i, α i * x i) - ∏ i, x i ^ α i := by
  intro α_min β_max
  set c := α_min / β_max
  have hα_min_pos : 0 < α_min := inf'_pos hα
  have hβ_max_pos : 0 < β_max := sup'_pos hβ
  have hc_pos : 0 < c := div_pos hα_min_pos hβ_max_pos
  have hc_le : c ≤ 1 := inf'_div_sup'_le_one hα hβ hα_sum hβ_sum
  rcases eq_or_lt_of_le hc_le with hc_eq | hc_lt
  · have hαβ : α = β := eq_of_inf'_eq_sup' hα_sum hβ_sum
      ((div_eq_one_iff_eq hβ_max_pos.ne').mp hc_eq)
    rw [hc_eq, one_mul, hαβ]
  · have h1mc : 0 < 1 - c := sub_pos.mpr hc_lt
    let γ : ι → ℝ := fun i ↦ (α i - c * β i) / (1 - c)
    have hγ_nn : ∀ i, 0 ≤ γ i := fun i ↦ by
      refine div_nonneg ?_ h1mc.le
      have h1 : β i ≤ β_max := Finset.le_sup' β (Finset.mem_univ i)
      have h2 : α_min ≤ α i := Finset.inf'_le α (Finset.mem_univ i)
      have h3 : c * β i ≤ α_min := by
        calc c * β i ≤ c * β_max := by gcongr
          _ = α_min := div_mul_cancel₀ _ hβ_max_pos.ne'
      linarith
    have hγ_sum : ∑ i, γ i = 1 := by
      simp only [γ, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hα_sum, hβ_sum, mul_one]
      exact div_self h1mc.ne'
    have hsplit : ∀ i, α i = c * β i + (1 - c) * γ i := fun i ↦ by
      dsimp only [γ]
      field_simp [h1mc.ne']
      ring
    have hsum_eq : ∑ i, α i * x i =
        c * (∑ i, β i * x i) + (1 - c) * (∑ i, γ i * x i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsplit i]
      ring
    set A := ∏ i, x i ^ β i
    set B := ∏ i, x i ^ γ i
    have hA_nn : 0 ≤ A := Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) _
    have hB_nn : 0 ≤ B := Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) _
    have hprod_eq : ∏ i, x i ^ α i = A ^ c * B ^ (1 - c) :=
      prod_rpow_split hx hα hβ hc_pos hsplit
    have hstep1 : A ^ c * B ^ (1 - c) ≤ c * A + (1 - c) * B :=
      Real.geom_mean_le_arith_mean2_weighted hc_pos.le h1mc.le hA_nn hB_nn (by ring)
    have hstep2 : B ≤ ∑ i, γ i * x i :=
      Real.geom_mean_le_arith_mean_weighted Finset.univ γ x
        (fun i _ ↦ hγ_nn i) hγ_sum (fun i _ ↦ hx i)
    have hcomb : ∏ i, x i ^ α i ≤ c * A + (1 - c) * ∑ i, γ i * x i := by
      rw [hprod_eq]
      nlinarith
    linarith

private lemma aldaz_lower_eq_iff {x α β : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hα_sum : ∑ i, α i = 1) (hβ_sum : ∑ i, β i = 1)
    (hlt : Finset.univ.inf' Finset.univ_nonempty α /
      Finset.univ.sup' Finset.univ_nonempty β < 1) :
    let α_min := Finset.univ.inf' Finset.univ_nonempty α
    let β_max := Finset.univ.sup' Finset.univ_nonempty β
    (α_min / β_max) * ((∑ i, β i * x i) - ∏ i, x i ^ β i) =
      (∑ i, α i * x i) - ∏ i, x i ^ α i ↔
    ∃ v : ℝ, (∀ i, (α_min / β_max) * β i < α i → x i = v) ∧ ∏ i, x i ^ β i = v := by
  intro α_min β_max
  set c := α_min / β_max
  have hα_min_pos : 0 < α_min := inf'_pos hα
  have hβ_max_pos : 0 < β_max := sup'_pos hβ
  have hc_pos : 0 < c := div_pos hα_min_pos hβ_max_pos
  have h1mc : 0 < 1 - c := sub_pos.mpr hlt
  let γ : ι → ℝ := fun i ↦ (α i - c * β i) / (1 - c)
  have hγ_nn : ∀ i, 0 ≤ γ i := fun i ↦ by
    refine div_nonneg ?_ h1mc.le
    have h1 : β i ≤ β_max := Finset.le_sup' β (Finset.mem_univ i)
    have h2 : α_min ≤ α i := Finset.inf'_le α (Finset.mem_univ i)
    have h3 : c * β i ≤ α_min := by
      calc c * β i ≤ c * β_max := by gcongr
        _ = α_min := div_mul_cancel₀ _ hβ_max_pos.ne'
    linarith
  have hγ_sum : ∑ i, γ i = 1 := by
    simp only [γ, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hα_sum, hβ_sum, mul_one]
    exact div_self h1mc.ne'
  have hγ_ne_zero : ∀ i, γ i ≠ 0 ↔ c * β i < α i := fun i ↦ by
    have hnn := hγ_nn i
    constructor
    · intro hne
      have hpos : 0 < γ i := lt_of_le_of_ne hnn hne.symm
      have : 0 < α i - c * β i := (div_pos_iff_of_pos_right h1mc).mp hpos
      linarith
    · intro hlt_i
      exact (div_pos (sub_pos.mpr hlt_i) h1mc).ne'
  have hsplit : ∀ i, α i = c * β i + (1 - c) * γ i := fun i ↦ by
    dsimp only [γ]
    field_simp [h1mc.ne']
    ring
  have hsum_eq : ∑ i, α i * x i =
      c * (∑ i, β i * x i) + (1 - c) * (∑ i, γ i * x i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsplit i]
    ring
  set A := ∏ i, x i ^ β i
  set B := ∏ i, x i ^ γ i
  have hA_nn : 0 ≤ A := Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) _
  have hB_nn : 0 ≤ B := Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx i) _
  have hprod_eq : ∏ i, x i ^ α i = A ^ c * B ^ (1 - c) :=
    prod_rpow_split hx hα hβ hc_pos hsplit
  have hstep1 : A ^ c * B ^ (1 - c) ≤ c * A + (1 - c) * B :=
    Real.geom_mean_le_arith_mean2_weighted hc_pos.le h1mc.le hA_nn hB_nn (by ring)
  have hstep2 : B ≤ ∑ i, γ i * x i :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ γ x
      (fun i _ ↦ hγ_nn i) hγ_sum (fun i _ ↦ hx i)
  constructor
  · intro heq
    have hprod_eq_rhs : A ^ c * B ^ (1 - c) = c * A + (1 - c) * ∑ i, γ i * x i := by
      linarith [hsum_eq, hprod_eq]
    have h1_eq : A ^ c * B ^ (1 - c) = c * A + (1 - c) * B := by nlinarith
    have h2_eq : B = ∑ i, γ i * x i := by nlinarith
    have hAB : A = B :=
      (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hc_pos h1mc hA_nn hB_nn (by ring)).mp
        h1_eq
    have hconst :=
      (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg' Finset.univ γ x
        (fun i _ ↦ hγ_nn i) hγ_sum (fun i _ ↦ hx i)).mp h2_eq
    refine ⟨B, fun i hi ↦ ?_, hAB⟩
    rw [h2_eq]
    exact hconst i (Finset.mem_univ i) ((hγ_ne_zero i).mpr hi)
  · rintro ⟨v, hv, hAv⟩
    have hsum_γ : ∑ i, γ i * x i = v := by
      calc ∑ i, γ i * x i
          = ∑ i, γ i * v := Finset.sum_congr rfl fun i _ ↦ by
              by_cases hγ0 : γ i = 0
              · simp [hγ0]
              · rw [hv i ((hγ_ne_zero i).mp hγ0)]
        _ = (∑ i, γ i) * v := by rw [← Finset.sum_mul]
        _ = v := by rw [hγ_sum, one_mul]
    have hB_eq : B = v := by
      have hne_γ : ∃ i₀, γ i₀ ≠ 0 := by
        by_contra h
        push Not at h
        have h0 : ∑ i, γ i = 0 := Finset.sum_eq_zero fun i _ ↦ h i
        linarith [hγ_sum]
      obtain ⟨i₀, hi₀⟩ := hne_γ
      have hv_nn : 0 ≤ v := by
        rw [← hv i₀ ((hγ_ne_zero i₀).mp hi₀)]
        exact hx i₀
      have hprod_v : B = ∏ i, v ^ γ i := Finset.prod_congr rfl fun i _ ↦ by
        by_cases hγ0 : γ i = 0
        · simp [hγ0]
        · rw [hv i ((hγ_ne_zero i).mp hγ0)]
      rw [hprod_v]
      rcases eq_or_lt_of_le hv_nn with rfl | hv_pos
      · exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Real.zero_rpow hi₀)
      · rw [← Real.rpow_sum_of_pos hv_pos, hγ_sum, Real.rpow_one]
    have hprod_v : ∏ i, x i ^ α i = v := by
      rw [hprod_eq, hAv, hB_eq]
      rcases eq_or_lt_of_le (hAv ▸ hA_nn) with hv0 | hv_pos
      · rw [← hv0, Real.zero_rpow hc_pos.ne', zero_mul]
      · rw [← Real.rpow_add hv_pos, add_sub_cancel, Real.rpow_one]
    rw [hsum_eq, hsum_γ, hAv, hprod_v]
    ring

/-- **Aldaz (2011), Theorem 2.1**: comparison of weighted arithmetic-geometric gaps across
arbitrary positive probability weight vectors `α` and `β`. -/
theorem aldaz_2011_theorem_2_1 (x α β : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hα_sum : ∑ i, α i = 1) (hβ_sum : ∑ i, β i = 1) :
    let α_min := Finset.univ.inf' Finset.univ_nonempty α
    let α_max := Finset.univ.sup' Finset.univ_nonempty α
    let β_min := Finset.univ.inf' Finset.univ_nonempty β
    let β_max := Finset.univ.sup' Finset.univ_nonempty β
    (α_min / β_max) * ((∑ i, β i * x i) - ∏ i, x i ^ β i) ≤
      (∑ i, α i * x i) - ∏ i, x i ^ α i ∧
    (∑ i, α i * x i) - ∏ i, x i ^ α i ≤
      (α_max / β_min) * ((∑ i, β i * x i) - ∏ i, x i ^ β i) := by
  intro α_min α_max β_min β_max
  refine ⟨aldaz_lower_bound hx hα hβ hα_sum hβ_sum, ?_⟩
  have hswap := aldaz_lower_bound hx hβ hα hβ_sum hα_sum
  have hα_max_pos : 0 < α_max := sup'_pos hα
  have hβ_min_pos : 0 < β_min := inf'_pos hβ
  have hmul := mul_le_mul_of_nonneg_left hswap (div_nonneg hα_max_pos.le hβ_min_pos.le)
  have hcancel : (α_max / β_min) * (β_min / α_max) = 1 := by
    field_simp [hα_max_pos.ne', hβ_min_pos.ne']
  rw [← mul_assoc, hcancel, one_mul] at hmul
  exact hmul

end Aldaz

/-! ### Theorem 5.3: Weighted Sombor Bounds and Sharp Equality Characterization -/

section Theorem53

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma card_edgeFinset_pos (hne : G.edgeFinset.Nonempty) :
    (0 : ℝ) < (#G.edgeFinset : ℝ) :=
  Nat.cast_pos.mpr hne.card_pos

private lemma uniform_weights_sum (hne : G.edgeFinset.Nonempty) :
    ∑ _ : G.edgeFinset, (1 / (#G.edgeFinset : ℝ)) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, one_div]
  exact mul_inv_cancel₀ (card_edgeFinset_pos G hne).ne'

private lemma uniform_arith_mean :
    ∑ e : G.edgeFinset, (1 / (#G.edgeFinset : ℝ)) * dRadius G e =
      G.somborIndex / (#G.edgeFinset : ℝ) := by
  rw [← Finset.mul_sum, sum_dRadius_eq_somborIndex, one_div, inv_mul_eq_div]

private lemma uniform_geom_mean :
    ∏ e : G.edgeFinset, dRadius G e ^ (1 / (#G.edgeFinset : ℝ)) = somborGeomMean G := by
  rw [somborGeomMean_def, geomMean_def, Fintype.card_coe, one_div]

private lemma inv_card_le_sup' (hne : G.edgeFinset.Nonempty)
    (β : G.edgeFinset → ℝ) (hβ_sum : ∑ e, β e = 1) :
    let hne_u : (Finset.univ : Finset G.edgeFinset).Nonempty :=
      Finset.univ_nonempty_iff.mpr hne.to_subtype
    1 / (#G.edgeFinset : ℝ) ≤ Finset.univ.sup' hne_u β := by
  intro hne_u
  have hm : (0 : ℝ) < (#G.edgeFinset : ℝ) := card_edgeFinset_pos G hne
  have hsum : (1 : ℝ) ≤ (#G.edgeFinset : ℝ) * Finset.univ.sup' hne_u β := by
    calc (1 : ℝ) = ∑ e : G.edgeFinset, β e := hβ_sum.symm
      _ ≤ ∑ _ : G.edgeFinset, Finset.univ.sup' hne_u β :=
        Finset.sum_le_sum fun e _ ↦ Finset.le_sup' β (Finset.mem_univ e)
      _ = (#G.edgeFinset : ℝ) * Finset.univ.sup' hne_u β := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  rwa [div_le_iff₀ hm, mul_comm]

private lemma inf'_le_inv_card (hne : G.edgeFinset.Nonempty)
    (β : G.edgeFinset → ℝ) (hβ_sum : ∑ e, β e = 1) :
    let hne_u : (Finset.univ : Finset G.edgeFinset).Nonempty :=
      Finset.univ_nonempty_iff.mpr hne.to_subtype
    Finset.univ.inf' hne_u β ≤ 1 / (#G.edgeFinset : ℝ) := by
  intro hne_u
  have hm : (0 : ℝ) < (#G.edgeFinset : ℝ) := card_edgeFinset_pos G hne
  have hsum : (#G.edgeFinset : ℝ) * Finset.univ.inf' hne_u β ≤ 1 := by
    calc (#G.edgeFinset : ℝ) * Finset.univ.inf' hne_u β
        = ∑ _ : G.edgeFinset, Finset.univ.inf' hne_u β := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ∑ e : G.edgeFinset, β e :=
        Finset.sum_le_sum fun e _ ↦ Finset.inf'_le β (Finset.mem_univ e)
      _ = 1 := hβ_sum
  rwa [le_div_iff₀ hm, mul_comm]

private lemma eq_uniform_of_sup'_eq (hne : G.edgeFinset.Nonempty)
    (β : G.edgeFinset → ℝ) (hβ_sum : ∑ e, β e = 1)
    (h : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne.to_subtype) β =
      1 / (#G.edgeFinset : ℝ)) :
    ∀ e, β e = 1 / (#G.edgeFinset : ℝ) := by
  have hle : ∀ e ∈ (Finset.univ : Finset G.edgeFinset), β e ≤ 1 / (#G.edgeFinset : ℝ) :=
    fun e _ ↦ (Finset.le_sup' β (Finset.mem_univ e)).trans h.le
  have hsum : ∑ e ∈ (Finset.univ : Finset G.edgeFinset), β e =
      ∑ _ ∈ (Finset.univ : Finset G.edgeFinset), (1 / (#G.edgeFinset : ℝ)) := by
    rw [hβ_sum, uniform_weights_sum G hne]
  intro e
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum e (Finset.mem_univ e)

private lemma eq_uniform_of_inf'_eq (hne : G.edgeFinset.Nonempty)
    (β : G.edgeFinset → ℝ) (hβ_sum : ∑ e, β e = 1)
    (h : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hne.to_subtype) β =
      1 / (#G.edgeFinset : ℝ)) :
    ∀ e, β e = 1 / (#G.edgeFinset : ℝ) := by
  have hle : ∀ e ∈ (Finset.univ : Finset G.edgeFinset), 1 / (#G.edgeFinset : ℝ) ≤ β e :=
    fun e _ ↦ h.symm.le.trans (Finset.inf'_le β (Finset.mem_univ e))
  have hsum : ∑ _ ∈ (Finset.univ : Finset G.edgeFinset), (1 / (#G.edgeFinset : ℝ)) =
      ∑ e ∈ (Finset.univ : Finset G.edgeFinset), β e := by
    rw [hβ_sum, uniform_weights_sum G hne]
  intro e
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum e (Finset.mem_univ e)).symm

/-- **Theorem 5.3 (two-sided weighted Sombor bounds)**: for any finite graph `G` with at least
one edge and any positive probability weights `β` on `E(G)`,
`(1 / β_max) * (∑ β_e |z_e| - ∏ |z_e|^{β_e}) + m R_g ≤ SO(G) ≤
 (1 / β_min) * (∑ β_e |z_e| - ∏ |z_e|^{β_e}) + m R_g`. -/
theorem theorem_5_3 (hne : G.edgeFinset.Nonempty)
    (β : G.edgeFinset → ℝ) (hβ_pos : ∀ e, 0 < β e) (hβ_sum : ∑ e, β e = 1) :
    let hne_u : (Finset.univ : Finset G.edgeFinset).Nonempty :=
      Finset.univ_nonempty_iff.mpr hne.to_subtype
    let β_min := Finset.univ.inf' hne_u β
    let β_max := Finset.univ.sup' hne_u β
    (1 / β_max) * ((∑ e, β e * dRadius G e) - ∏ e, dRadius G e ^ β e) +
        (#G.edgeFinset : ℝ) * somborGeomMean G ≤ G.somborIndex ∧
      G.somborIndex ≤
        (1 / β_min) * ((∑ e, β e * dRadius G e) - ∏ e, dRadius G e ^ β e) +
          (#G.edgeFinset : ℝ) * somborGeomMean G := by
  have : Nonempty G.edgeFinset := hne.to_subtype
  intro hne_u β_min β_max
  have hm : (0 : ℝ) < (#G.edgeFinset : ℝ) := card_edgeFinset_pos G hne
  let α : G.edgeFinset → ℝ := fun _ ↦ 1 / (#G.edgeFinset : ℝ)
  have hα_pos : ∀ e, 0 < α e := fun _ ↦ one_div_pos.mpr hm
  have hα_sum : ∑ e, α e = 1 := uniform_weights_sum G hne
  have hα_min : Finset.univ.inf' Finset.univ_nonempty α = 1 / (#G.edgeFinset : ℝ) :=
    Finset.inf'_const _ _
  have hα_max : Finset.univ.sup' Finset.univ_nonempty α = 1 / (#G.edgeFinset : ℝ) :=
    Finset.sup'_const _ _
  have haldaz := aldaz_2011_theorem_2_1 (dRadius G) α β
    (dRadius_nonneg G) hα_pos hβ_pos hα_sum hβ_sum
  dsimp only at haldaz
  rw [hα_min, hα_max, uniform_arith_mean, uniform_geom_mean] at haldaz
  rcases haldaz with ⟨hlo, hhi⟩
  have hlo_m := mul_le_mul_of_nonneg_left hlo hm.le
  have hhi_m := mul_le_mul_of_nonneg_left hhi hm.le
  have hβ_max_pos : 0 < β_max := sup'_pos hβ_pos
  have hβ_min_pos : 0 < β_min := inf'_pos hβ_pos
  have h1 : (#G.edgeFinset : ℝ) * (1 / (#G.edgeFinset : ℝ) / β_max) = 1 / β_max := by
    field_simp [hm.ne', hβ_max_pos.ne']
  have h2 : (#G.edgeFinset : ℝ) * (1 / (#G.edgeFinset : ℝ) / β_min) = 1 / β_min := by
    field_simp [hm.ne', hβ_min_pos.ne']
  have h3 : (#G.edgeFinset : ℝ) * (G.somborIndex / (#G.edgeFinset : ℝ) - somborGeomMean G) =
      G.somborIndex - (#G.edgeFinset : ℝ) * somborGeomMean G := by
    field_simp [hm.ne']
  rw [← mul_assoc, h1, h3] at hlo_m
  rw [← mul_assoc, h2, h3] at hhi_m
  exact ⟨by linarith, by linarith⟩

/-- **Sharp equality characterization for the lower bound in Theorem 5.3**:
the lower bound is tight if and only if either `β` is uniform (`β_max = 1 / m`) or `dRadius G` is
constant on all edges with `β e < β_max` with common value equal to `∏ e, dRadius G e ^ β e`. -/
theorem theorem_5_3_left_eq_iff (hne : G.edgeFinset.Nonempty)
    (β : G.edgeFinset → ℝ) (hβ_pos : ∀ e, 0 < β e) (hβ_sum : ∑ e, β e = 1) :
    let hne_u : (Finset.univ : Finset G.edgeFinset).Nonempty :=
      Finset.univ_nonempty_iff.mpr hne.to_subtype
    let β_max := Finset.univ.sup' hne_u β
    (1 / β_max) * ((∑ e, β e * dRadius G e) - ∏ e, dRadius G e ^ β e) +
        (#G.edgeFinset : ℝ) * somborGeomMean G = G.somborIndex ↔
      β_max = 1 / (#G.edgeFinset : ℝ) ∨
      ∃ v : ℝ, (∀ e, β e < β_max → dRadius G e = v) ∧ ∏ e, dRadius G e ^ β e = v := by
  have : Nonempty G.edgeFinset := hne.to_subtype
  intro hne_u β_max
  have hm : (0 : ℝ) < (#G.edgeFinset : ℝ) := card_edgeFinset_pos G hne
  have hβ_max_pos : 0 < β_max := sup'_pos hβ_pos
  have hle : 1 / (#G.edgeFinset : ℝ) ≤ β_max := inv_card_le_sup' G hne β hβ_sum
  rcases eq_or_lt_of_le hle with h_eq | h_lt
  · have hβ_unif := eq_uniform_of_sup'_eq G hne β hβ_sum h_eq.symm
    have hsum_eq : ∑ e : G.edgeFinset, β e * dRadius G e =
        G.somborIndex / (#G.edgeFinset : ℝ) := by
      rw [← uniform_arith_mean G]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [hβ_unif e]
    have hprod_eq : ∏ e : G.edgeFinset, dRadius G e ^ β e = somborGeomMean G := by
      rw [← uniform_geom_mean G]
      exact Finset.prod_congr rfl fun e _ ↦ by rw [hβ_unif e]
    have hlhs : (1 / β_max) * ((∑ e, β e * dRadius G e) - ∏ e, dRadius G e ^ β e) +
        (#G.edgeFinset : ℝ) * somborGeomMean G = G.somborIndex := by
      rw [← h_eq, one_div_one_div, hsum_eq, hprod_eq, mul_sub, mul_div_cancel₀ _ hm.ne']
      ring
    exact ⟨fun _ ↦ Or.inl h_eq.symm, fun _ ↦ hlhs⟩
  · let α : G.edgeFinset → ℝ := fun _ ↦ 1 / (#G.edgeFinset : ℝ)
    have hα_pos : ∀ e, 0 < α e := fun _ ↦ one_div_pos.mpr hm
    have hα_sum : ∑ e, α e = 1 := uniform_weights_sum G hne
    have hα_min : Finset.univ.inf' Finset.univ_nonempty α = 1 / (#G.edgeFinset : ℝ) :=
      Finset.inf'_const _ _
    have hlt_c : Finset.univ.inf' Finset.univ_nonempty α / β_max < 1 := by
      rw [hα_min, div_lt_one hβ_max_pos]
      exact h_lt
    have hiff := aldaz_lower_eq_iff (dRadius_nonneg G) hα_pos hβ_pos hα_sum hβ_sum hlt_c
    dsimp only at hiff
    rw [hα_min, uniform_arith_mean, uniform_geom_mean] at hiff
    have heq_equiv :
        (1 / β_max) * ((∑ e, β e * dRadius G e) - ∏ e, dRadius G e ^ β e) +
            (#G.edgeFinset : ℝ) * somborGeomMean G = G.somborIndex ↔
        (1 / (#G.edgeFinset : ℝ) / β_max) *
            ((∑ e, β e * dRadius G e) - ∏ e, dRadius G e ^ β e) =
          G.somborIndex / (#G.edgeFinset : ℝ) - somborGeomMean G := by
      have h1 : (#G.edgeFinset : ℝ) * (1 / (#G.edgeFinset : ℝ) / β_max) = 1 / β_max := by
        field_simp [hm.ne', hβ_max_pos.ne']
      have h2 : (#G.edgeFinset : ℝ) *
          (G.somborIndex / (#G.edgeFinset : ℝ) - somborGeomMean G) =
          G.somborIndex - (#G.edgeFinset : ℝ) * somborGeomMean G := by
        field_simp [hm.ne']
      constructor <;> intro h
      · apply mul_left_cancel₀ hm.ne'
        rw [← mul_assoc, h1, h2]
        linarith
      · have hmul := congrArg (fun t ↦ (#G.edgeFinset : ℝ) * t) h
        rw [← mul_assoc, h1, h2] at hmul
        linarith
    have hcond_iff : ∀ e, (1 / (#G.edgeFinset : ℝ) / β_max) * β e < 1 / (#G.edgeFinset : ℝ) ↔
        β e < β_max := fun e ↦ by
      have hpos : 0 < 1 / (#G.edgeFinset : ℝ) := one_div_pos.mpr hm
      rw [div_mul_eq_mul_div, div_lt_iff₀ hβ_max_pos, mul_lt_mul_iff_right₀ hpos]
    rw [heq_equiv, hiff]
    constructor
    · rintro ⟨v, hv, hprod⟩
      exact Or.inr ⟨v, fun e he ↦ hv e ((hcond_iff e).mpr he), hprod⟩
    · rintro (heq | ⟨v, hv, hprod⟩)
      · exact absurd heq.symm h_lt.ne
      · exact ⟨v, fun e he ↦ hv e ((hcond_iff e).mp he), hprod⟩

/-- **Sharp equality characterization for the upper bound in Theorem 5.3**:
the upper bound is tight if and only if either `β` is uniform (`β_min = 1 / m`) or `dRadius G` is
constant on all edges with `β_min < β e` with common value equal to `somborGeomMean G`. -/
theorem theorem_5_3_right_eq_iff (hne : G.edgeFinset.Nonempty)
    (β : G.edgeFinset → ℝ) (hβ_pos : ∀ e, 0 < β e) (hβ_sum : ∑ e, β e = 1) :
    let hne_u : (Finset.univ : Finset G.edgeFinset).Nonempty :=
      Finset.univ_nonempty_iff.mpr hne.to_subtype
    let β_min := Finset.univ.inf' hne_u β
    G.somborIndex =
        (1 / β_min) * ((∑ e, β e * dRadius G e) - ∏ e, dRadius G e ^ β e) +
          (#G.edgeFinset : ℝ) * somborGeomMean G ↔
      β_min = 1 / (#G.edgeFinset : ℝ) ∨
      ∃ v : ℝ, (∀ e, β_min < β e → dRadius G e = v) ∧ somborGeomMean G = v := by
  have : Nonempty G.edgeFinset := hne.to_subtype
  intro hne_u β_min
  have hm : (0 : ℝ) < (#G.edgeFinset : ℝ) := card_edgeFinset_pos G hne
  have hβ_min_pos : 0 < β_min := inf'_pos hβ_pos
  have hle : β_min ≤ 1 / (#G.edgeFinset : ℝ) := inf'_le_inv_card G hne β hβ_sum
  rcases eq_or_lt_of_le hle with h_eq | h_lt
  · have hβ_unif := eq_uniform_of_inf'_eq G hne β hβ_sum h_eq
    have hsum_eq : ∑ e : G.edgeFinset, β e * dRadius G e =
        G.somborIndex / (#G.edgeFinset : ℝ) := by
      rw [← uniform_arith_mean G]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [hβ_unif e]
    have hprod_eq : ∏ e : G.edgeFinset, dRadius G e ^ β e = somborGeomMean G := by
      rw [← uniform_geom_mean G]
      exact Finset.prod_congr rfl fun e _ ↦ by rw [hβ_unif e]
    have hrhs : G.somborIndex =
        (1 / β_min) * ((∑ e, β e * dRadius G e) - ∏ e, dRadius G e ^ β e) +
          (#G.edgeFinset : ℝ) * somborGeomMean G := by
      rw [h_eq, one_div_one_div, hsum_eq, hprod_eq, mul_sub, mul_div_cancel₀ _ hm.ne']
      ring
    exact ⟨fun _ ↦ Or.inl h_eq, fun _ ↦ hrhs⟩
  · let α : G.edgeFinset → ℝ := fun _ ↦ 1 / (#G.edgeFinset : ℝ)
    have hα_pos : ∀ e, 0 < α e := fun _ ↦ one_div_pos.mpr hm
    have hα_sum : ∑ e, α e = 1 := uniform_weights_sum G hne
    have hα_max : Finset.univ.sup' Finset.univ_nonempty α = 1 / (#G.edgeFinset : ℝ) :=
      Finset.sup'_const _ _
    have hlt_c : β_min / Finset.univ.sup' Finset.univ_nonempty α < 1 := by
      rw [hα_max, div_lt_one (one_div_pos.mpr hm)]
      exact h_lt
    have hiff := aldaz_lower_eq_iff (dRadius_nonneg G) hβ_pos hα_pos hβ_sum hα_sum hlt_c
    dsimp only at hiff
    rw [hα_max, uniform_arith_mean, uniform_geom_mean] at hiff
    have heq_equiv :
        G.somborIndex =
          (1 / β_min) * ((∑ e, β e * dRadius G e) - ∏ e, dRadius G e ^ β e) +
            (#G.edgeFinset : ℝ) * somborGeomMean G ↔
        (β_min / (1 / (#G.edgeFinset : ℝ))) *
            (G.somborIndex / (#G.edgeFinset : ℝ) - somborGeomMean G) =
          (∑ e, β e * dRadius G e) - ∏ e, dRadius G e ^ β e := by
      have hsimpl : (β_min / (1 / (#G.edgeFinset : ℝ))) *
          (G.somborIndex / (#G.edgeFinset : ℝ) - somborGeomMean G) =
          β_min * (G.somborIndex - (#G.edgeFinset : ℝ) * somborGeomMean G) := by
        field_simp [hm.ne']
      rw [hsimpl]
      constructor <;> intro h
      · have h1 : G.somborIndex - (#G.edgeFinset : ℝ) * somborGeomMean G =
            (1 / β_min) * ((∑ e, β e * dRadius G e) - ∏ e, dRadius G e ^ β e) := by linarith
        rw [h1, ← mul_assoc, mul_one_div_cancel hβ_min_pos.ne', one_mul]
      · have h1 := congrArg (fun t ↦ (1 / β_min) * t) h
        rw [← mul_assoc, one_div_mul_cancel hβ_min_pos.ne', one_mul] at h1
        linarith
    have hcond_iff : ∀ e, (β_min / (1 / (#G.edgeFinset : ℝ))) * (1 / (#G.edgeFinset : ℝ)) < β e ↔
        β_min < β e := fun e ↦ by
      rw [div_mul_cancel₀ _ (one_div_pos.mpr hm).ne']
    rw [heq_equiv, hiff]
    constructor
    · rintro ⟨v, hv, hprod⟩
      exact Or.inr ⟨v, fun e he ↦ hv e ((hcond_iff e).mpr he), hprod⟩
    · rintro (heq | ⟨v, hv, hprod⟩)
      · exact absurd heq h_lt.ne
      · exact ⟨v, fun e he ↦ hv e ((hcond_iff e).mp he), hprod⟩

/-- **Theorem 5.3 (sufficient "if" direction of the equality claim)**:
both the lower and upper bounds in Theorem 5.3 hold with equality whenever all edge degree-radii
are equal or `β` is uniform (`β_max = 1 / m` or `β_min = 1 / m`). -/
theorem theorem_5_3_eq_of_const_or_uniform (hne : G.edgeFinset.Nonempty)
    (β : G.edgeFinset → ℝ) (hβ_pos : ∀ e, 0 < β e) (hβ_sum : ∑ e, β e = 1) :
    let hne_u : (Finset.univ : Finset G.edgeFinset).Nonempty :=
      Finset.univ_nonempty_iff.mpr hne.to_subtype
    let β_min := Finset.univ.inf' hne_u β
    let β_max := Finset.univ.sup' hne_u β
    ((∀ e₁ e₂, dRadius G e₁ = dRadius G e₂) ∨
      β_max = 1 / (#G.edgeFinset : ℝ) ∨ β_min = 1 / (#G.edgeFinset : ℝ)) →
    (1 / β_max) * ((∑ e, β e * dRadius G e) - ∏ e, dRadius G e ^ β e) +
        (#G.edgeFinset : ℝ) * somborGeomMean G = G.somborIndex ∧
      G.somborIndex =
        (1 / β_min) * ((∑ e, β e * dRadius G e) - ∏ e, dRadius G e ^ β e) +
          (#G.edgeFinset : ℝ) * somborGeomMean G := by
  have : Nonempty G.edgeFinset := hne.to_subtype
  intro hne_u β_min β_max h
  rcases h with hconst | hmax | hmin
  · obtain ⟨e₀⟩ := ‹Nonempty G.edgeFinset›
    set v := dRadius G e₀
    have hv : ∀ e, dRadius G e = v := fun e ↦ hconst e e₀
    have hv_pos : 0 < v := dRadius_pos G e₀
    have hprod_β : ∏ e, dRadius G e ^ β e = v := by
      calc ∏ e, dRadius G e ^ β e
          = ∏ e, v ^ β e := Finset.prod_congr rfl fun e _ ↦ by rw [hv e]
        _ = v ^ (∑ e, β e) := (Real.rpow_sum_of_pos hv_pos _ _).symm
        _ = v := by rw [hβ_sum, Real.rpow_one]
    have hgm : somborGeomMean G = v := by
      rw [somborGeomMean_def]
      have hfn : dRadius G = fun _ ↦ v := funext hv
      rw [hfn, geomMean_const hv_pos.le]
    exact ⟨(theorem_5_3_left_eq_iff G hne β hβ_pos hβ_sum).mpr
        (Or.inr ⟨v, fun e _ ↦ hv e, hprod_β⟩),
      (theorem_5_3_right_eq_iff G hne β hβ_pos hβ_sum).mpr
        (Or.inr ⟨v, fun e _ ↦ hv e, hgm⟩)⟩
  · have hunif := eq_uniform_of_sup'_eq G hne β hβ_sum hmax
    have hmin : β_min = 1 / (#G.edgeFinset : ℝ) := by
      dsimp only [β_min]
      have hfn : β = fun _ ↦ 1 / (#G.edgeFinset : ℝ) := funext hunif
      rw [hfn, Finset.inf'_const]
    exact ⟨(theorem_5_3_left_eq_iff G hne β hβ_pos hβ_sum).mpr (Or.inl hmax),
      (theorem_5_3_right_eq_iff G hne β hβ_pos hβ_sum).mpr (Or.inl hmin)⟩
  · have hunif := eq_uniform_of_inf'_eq G hne β hβ_sum hmin
    have hmax : β_max = 1 / (#G.edgeFinset : ℝ) := by
      dsimp only [β_max]
      have hfn : β = fun _ ↦ 1 / (#G.edgeFinset : ℝ) := funext hunif
      rw [hfn, Finset.sup'_const]
    exact ⟨(theorem_5_3_left_eq_iff G hne β hβ_pos hβ_sum).mpr (Or.inl hmax),
      (theorem_5_3_right_eq_iff G hne β hβ_pos hβ_sum).mpr (Or.inl hmin)⟩

end Theorem53

/-! ### Counterexample to the "only if" clause of Theorem 5.3 on `T_9 ⊔ K_{1,3}` -/

section Counterexample53

/-- The subdivided 4-star $T_9$ on `Fin 9`: center `0` adjacent to `1, 2, 3, 4`, and each
`i ∈ {1, 2, 3, 4}` adjacent to `i + 4 ∈ {5, 6, 7, 8}`. -/
def subdividedStarFour : SimpleGraph (Fin 9) where
  Adj u v :=
    (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 4) ∨
    (v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ 4) ∨
    (1 ≤ u.val ∧ u.val ≤ 4 ∧ v.val = u.val + 4) ∨
    (1 ≤ v.val ∧ v.val ≤ 4 ∧ u.val = v.val + 4)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega⟩

/-- Adjacency characterization for `subdividedStarFour`. -/
theorem subdividedStarFour_adj (u v : Fin 9) :
    subdividedStarFour.Adj u v ↔
      (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 4) ∨
      (v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ 4) ∨
      (1 ≤ u.val ∧ u.val ≤ 4 ∧ v.val = u.val + 4) ∨
      (1 ≤ v.val ∧ v.val ≤ 4 ∧ u.val = v.val + 4) := by
  rfl

/-- Decidable adjacency for `subdividedStarFour`. -/
instance instDecidableRelSubdividedStarFourAdj : DecidableRel subdividedStarFour.Adj :=
  fun u v ↦ decidable_of_iff' _ (subdividedStarFour_adj u v)

/-- Disjoint union $T_9 \sqcup K_{1,3}$ on `Fin 9 ⊕ Fin 4` (13 vertices, 11 edges), with four
edges of degree-radius $\sqrt{20}$, four of $\sqrt{5}$, and three of $\sqrt{10}$. -/
def counterexample53Graph : SimpleGraph (Fin 9 ⊕ Fin 4) :=
  subdividedStarFour.sum (starGraph (0 : Fin 4))

/-- Unfolding formula for `counterexample53Graph`. -/
theorem counterexample53Graph_def :
    counterexample53Graph = subdividedStarFour.sum (starGraph (0 : Fin 4)) := by
  rfl

/-- Decidable adjacency for `counterexample53Graph`. -/
instance instDecidableRelCounterexample53GraphAdj : DecidableRel counterexample53Graph.Adj := by
  intro u v
  rw [counterexample53Graph_def]
  cases u <;> cases v
  · exact decidable_of_iff' _ SimpleGraph.sum_adj_inl
  · exact isFalse (SimpleGraph.not_adj_sum_inl_inr _ _)
  · exact isFalse fun h ↦ SimpleGraph.not_adj_sum_inl_inr _ _ h.symm
  · exact decidable_of_iff' _ SimpleGraph.sum_adj_inr

private def ceEdgeVal : Fin 11 → Sym2 (Fin 9 ⊕ Fin 4)
  | 0 => s(.inl 0, .inl 1)
  | 1 => s(.inl 0, .inl 2)
  | 2 => s(.inl 0, .inl 3)
  | 3 => s(.inl 0, .inl 4)
  | 4 => s(.inl 1, .inl 5)
  | 5 => s(.inl 2, .inl 6)
  | 6 => s(.inl 3, .inl 7)
  | 7 => s(.inl 4, .inl 8)
  | 8 => s(.inr 0, .inr 1)
  | 9 => s(.inr 0, .inr 2)
  | 10 => s(.inr 0, .inr 3)

private lemma ceEdgeVal_mem (i : Fin 11) :
    ceEdgeVal i ∈ counterexample53Graph.edgeFinset := by
  fin_cases i <;> decide

private lemma ceEdgeVal_injective : Function.Injective ceEdgeVal := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [ceEdgeVal] at h ⊢

private lemma mem_range_ceEdgeVal {e : Sym2 (Fin 9 ⊕ Fin 4)}
    (he : e ∈ counterexample53Graph.edgeFinset) :
    ∃ i : Fin 11, ceEdgeVal i = e := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : counterexample53Graph.Adj u v := counterexample53Graph.mem_edgeFinset.mp he
    rw [counterexample53Graph_def] at hadj
    cases u with
    | inl a =>
      cases v with
      | inl b =>
        rw [SimpleGraph.sum_adj_inl] at hadj
        fin_cases a <;> fin_cases b <;> first
          | exact absurd hadj (by decide)
          | exact ⟨0, by decide⟩
          | exact ⟨1, by decide⟩
          | exact ⟨2, by decide⟩
          | exact ⟨3, by decide⟩
          | exact ⟨4, by decide⟩
          | exact ⟨5, by decide⟩
          | exact ⟨6, by decide⟩
          | exact ⟨7, by decide⟩
      | inr b => exact absurd hadj (SimpleGraph.not_adj_sum_inl_inr _ _)
    | inr a =>
      cases v with
      | inl b => exact absurd hadj.symm (SimpleGraph.not_adj_sum_inl_inr _ _)
      | inr b =>
        rw [SimpleGraph.sum_adj_inr] at hadj
        fin_cases a <;> fin_cases b <;> first
          | exact absurd hadj (by decide)
          | exact ⟨8, by decide⟩
          | exact ⟨9, by decide⟩
          | exact ⟨10, by decide⟩

private noncomputable def ceEdgeEquiv : Fin 11 ≃ counterexample53Graph.edgeFinset :=
  Equiv.ofBijective (fun i ↦ ⟨ceEdgeVal i, ceEdgeVal_mem i⟩)
    ⟨fun _ _ h ↦ ceEdgeVal_injective (congrArg Subtype.val h),
     fun ⟨e, he⟩ ↦ by
       obtain ⟨i, hi⟩ := mem_range_ceEdgeVal he
       exact ⟨i, Subtype.ext hi⟩⟩

/-- `counterexample53Graph` has 11 edges. -/
theorem counterexample53Graph_card_edgeFinset : #counterexample53Graph.edgeFinset = 11 := by
  rw [← Fintype.card_coe, ← Fintype.card_congr ceEdgeEquiv, Fintype.card_fin]

/-- `counterexample53Graph` has nonempty edge set. -/
theorem counterexample53Graph_edgeFinset_nonempty : counterexample53Graph.edgeFinset.Nonempty :=
  ⟨ceEdgeVal 0, ceEdgeVal_mem 0⟩

private lemma ceGraph_degree_inl (u : Fin 9) :
    counterexample53Graph.degree (.inl u) = subdividedStarFour.degree u := by
  have h : (counterexample53Graph.neighborFinset (.inl u) : Set (Fin 9 ⊕ Fin 4)) =
      Sum.inl '' (subdividedStarFour.neighborFinset u : Set (Fin 9)) := by
    simp only [coe_neighborFinset, counterexample53Graph_def, SimpleGraph.neighborSet_sum_inl]
  have hfin : counterexample53Graph.neighborFinset (.inl u) =
      (subdividedStarFour.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    have hx := Set.ext_iff.mp h x
    simpa [Finset.mem_coe] using hx
  rw [SimpleGraph.degree, SimpleGraph.degree, hfin, Finset.card_map]

private lemma ceGraph_degree_inr (w : Fin 4) :
    counterexample53Graph.degree (.inr w) = (starGraph (0 : Fin 4)).degree w := by
  have h : (counterexample53Graph.neighborFinset (.inr w) : Set (Fin 9 ⊕ Fin 4)) =
      Sum.inr '' ((starGraph (0 : Fin 4)).neighborFinset w : Set (Fin 4)) := by
    simp only [coe_neighborFinset, counterexample53Graph_def, SimpleGraph.neighborSet_sum_inr]
  have hfin : counterexample53Graph.neighborFinset (.inr w) =
      ((starGraph (0 : Fin 4)).neighborFinset w).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    have hx := Set.ext_iff.mp h x
    simpa [Finset.mem_coe] using hx
  rw [SimpleGraph.degree, SimpleGraph.degree, hfin, Finset.card_map]

private lemma subdividedStarFour_degree (u : Fin 9) :
    subdividedStarFour.degree u =
      if u.val = 0 then 4 else if u.val ≤ 4 then 2 else 1 := by
  fin_cases u <;> decide

private lemma starGraph4_degree (w : Fin 4) :
    (starGraph (0 : Fin 4)).degree w = if w.val = 0 then 3 else 1 := by
  fin_cases w <;> decide

private lemma dRadius_ceEdgeEquiv (i : Fin 11) :
    dRadius counterexample53Graph (ceEdgeEquiv i) =
      if i.val < 4 then Real.sqrt 20
      else if i.val < 8 then Real.sqrt 5
      else Real.sqrt 10 := by
  fin_cases i <;>
    simp only [ceEdgeEquiv, Equiv.ofBijective_apply, ceEdgeVal, dRadius_mk,
      ceGraph_degree_inl, ceGraph_degree_inr, subdividedStarFour_degree, starGraph4_degree] <;>
    norm_num

private def isLeftEdge : Sym2 (Fin 9 ⊕ Fin 4) → Bool :=
  Sym2.lift ⟨fun u v ↦ u.isLeft && v.isLeft, fun u v ↦ by simp [Bool.and_comm]⟩

private lemma isLeftEdge_ceEdgeEquiv (i : Fin 11) :
    isLeftEdge (ceEdgeEquiv i).1 = decide (i.val < 8) := by
  fin_cases i <;> decide

private lemma ceGraph_prod_rpow (a b : ℝ) (hsum : 8 * a + 3 * b = 1) :
    ∏ e : counterexample53Graph.edgeFinset,
      dRadius counterexample53Graph e ^ (if isLeftEdge e.1 then a else b) = Real.sqrt 10 := by
  rw [← Fintype.prod_equiv ceEdgeEquiv
    (fun i ↦ dRadius counterexample53Graph (ceEdgeEquiv i) ^
      (if isLeftEdge (ceEdgeEquiv i).1 then a else b)) _ (fun _ ↦ rfl)]
  simp only [dRadius_ceEdgeEquiv, isLeftEdge_ceEdgeEquiv, decide_eq_true_eq,
    Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ, mul_one]
  norm_num only
  simp only [ite_true, ite_false]
  have h5_20 : Real.sqrt 20 * Real.sqrt 5 = 10 := by
    rw [← Real.sqrt_mul (by norm_num), show (20 : ℝ) * 5 = 10 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h10 : Real.sqrt 10 = (10 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 10
  have hpow4 : ∀ (x : ℝ), 0 < x → x ^ a * x ^ a * x ^ a * x ^ a = x ^ (4 * a) := fun x hx ↦ by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1; ring
  have hpow3 : ∀ (x : ℝ), 0 < x → x ^ b * x ^ b * x ^ b = x ^ (3 * b) := fun x hx ↦ by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1; ring
  have hgrp :
      Real.sqrt 20 ^ a * (Real.sqrt 20 ^ a * (Real.sqrt 20 ^ a * (Real.sqrt 20 ^ a *
        (Real.sqrt 5 ^ a * (Real.sqrt 5 ^ a * (Real.sqrt 5 ^ a * (Real.sqrt 5 ^ a *
          (Real.sqrt 10 ^ b * (Real.sqrt 10 ^ b * Real.sqrt 10 ^ b))))))))) =
      (Real.sqrt 20 ^ a * Real.sqrt 20 ^ a * Real.sqrt 20 ^ a * Real.sqrt 20 ^ a) *
      (Real.sqrt 5 ^ a * Real.sqrt 5 ^ a * Real.sqrt 5 ^ a * Real.sqrt 5 ^ a) *
      (Real.sqrt 10 ^ b * Real.sqrt 10 ^ b * Real.sqrt 10 ^ b) := by ring
  rw [hgrp, hpow4 _ (Real.sqrt_pos.mpr (by norm_num)),
    hpow4 _ (Real.sqrt_pos.mpr (by norm_num)),
    hpow3 _ (Real.sqrt_pos.mpr (by norm_num)),
    ← Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), h5_20, h10,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1
  linarith

private lemma ceGraph_somborGeomMean :
    somborGeomMean counterexample53Graph = Real.sqrt 10 := by
  rw [somborGeomMean_def, geomMean_def, Fintype.card_coe, counterexample53Graph_card_edgeFinset]
  have h := ceGraph_prod_rpow ((11 : ℝ)⁻¹) ((11 : ℝ)⁻¹) (by norm_num)
  simpa only [ite_self, Nat.cast_ofNat] using h

/-- **Refutation of the "only if" clause for the lower bound of Theorem 5.3**:
on `counterexample53Graph` ($T_9 \sqcup K_{1,3}$, 11 edges), setting $\beta = 1/10$ on $T_9$ and
$\beta = 1/15$ on $K_{1,3}$ achieves exact equality in the lower bound while `dRadius` is
non-constant and $\beta$ is non-uniform ($\beta_{\max} = 1/10 \ne 1/11$ and
$\beta_{\min} = 1/15 \ne 1/11$). -/
theorem theorem_5_3_left_only_if_counterexample :
    ∃ (β : counterexample53Graph.edgeFinset → ℝ),
      (∀ e, 0 < β e) ∧ (∑ e, β e = 1) ∧
      let hne_u : (Finset.univ : Finset counterexample53Graph.edgeFinset).Nonempty :=
        Finset.univ_nonempty_iff.mpr counterexample53Graph_edgeFinset_nonempty.to_subtype
      let β_min := Finset.univ.inf' hne_u β
      let β_max := Finset.univ.sup' hne_u β
      (1 / β_max) * ((∑ e, β e * dRadius counterexample53Graph e) -
          ∏ e, dRadius counterexample53Graph e ^ β e) +
        (#counterexample53Graph.edgeFinset : ℝ) * somborGeomMean counterexample53Graph =
          counterexample53Graph.somborIndex ∧
      (∃ e₁ e₂, dRadius counterexample53Graph e₁ ≠ dRadius counterexample53Graph e₂) ∧
      β_max ≠ 1 / (#counterexample53Graph.edgeFinset : ℝ) ∧
      β_min ≠ 1 / (#counterexample53Graph.edgeFinset : ℝ) := by
  let β : counterexample53Graph.edgeFinset → ℝ :=
    fun e ↦ if isLeftEdge e.1 then (1 / 10 : ℝ) else 1 / 15
  have hβ_apply : ∀ i : Fin 11, β (ceEdgeEquiv i) =
      if i.val < 8 then (1 / 10 : ℝ) else 1 / 15 := fun i ↦ by
    simp only [β, isLeftEdge_ceEdgeEquiv, decide_eq_true_eq]
  have hβ_pos : ∀ e, 0 < β e := fun e ↦ by
    dsimp only [β]; split_ifs <;> norm_num
  have hβ_sum : ∑ e, β e = 1 := by
    rw [← Fintype.sum_equiv ceEdgeEquiv (fun i ↦ β (ceEdgeEquiv i)) _ (fun _ ↦ rfl)]
    simp only [hβ_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
    norm_num
  refine ⟨β, hβ_pos, hβ_sum, ?_⟩
  dsimp only
  set hne_u : (Finset.univ : Finset counterexample53Graph.edgeFinset).Nonempty :=
    Finset.univ_nonempty_iff.mpr counterexample53Graph_edgeFinset_nonempty.to_subtype
  have hβ_max : Finset.univ.sup' hne_u β = 1 / 10 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro e _
      dsimp only [β]; split_ifs <;> norm_num
    · calc (1 / 10 : ℝ) = β (ceEdgeEquiv 0) := by rw [hβ_apply]; norm_num
        _ ≤ Finset.univ.sup' hne_u β := Finset.le_sup' β (Finset.mem_univ _)
  have hβ_min : Finset.univ.inf' hne_u β = 1 / 15 := by
    apply le_antisymm
    · calc Finset.univ.inf' hne_u β ≤ β (ceEdgeEquiv 8) :=
            Finset.inf'_le β (Finset.mem_univ _)
        _ = 1 / 15 := by rw [hβ_apply]; norm_num
    · rw [Finset.le_inf'_iff]
      intro e _
      dsimp only [β]; split_ifs <;> norm_num
  have hprod : ∏ e, dRadius counterexample53Graph e ^ β e = Real.sqrt 10 :=
    ceGraph_prod_rpow (1 / 10) (1 / 15) (by norm_num)
  have heq : (1 / Finset.univ.sup' hne_u β) *
      ((∑ e, β e * dRadius counterexample53Graph e) -
        ∏ e, dRadius counterexample53Graph e ^ β e) +
      (#counterexample53Graph.edgeFinset : ℝ) * somborGeomMean counterexample53Graph =
      counterexample53Graph.somborIndex := by
    refine (theorem_5_3_left_eq_iff counterexample53Graph counterexample53Graph_edgeFinset_nonempty
      β hβ_pos hβ_sum).mpr (Or.inr ⟨Real.sqrt 10, ?_, hprod⟩)
    intro e he
    obtain ⟨i, rfl⟩ := ceEdgeEquiv.surjective e
    rw [hβ_apply, hβ_max] at he
    have hi : ¬ (i.val < 8) := by
      intro hlt
      simp only [hlt, ite_true] at he
      exact lt_irrefl _ he
    rw [dRadius_ceEdgeEquiv]
    have hi4 : ¬ (i.val < 4) := by omega
    simp only [hi4, hi, ite_false]
  refine ⟨heq, ?_, ?_, ?_⟩
  · refine ⟨ceEdgeEquiv 0, ceEdgeEquiv 4, ?_⟩
    rw [dRadius_ceEdgeEquiv, dRadius_ceEdgeEquiv]
    intro h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    norm_num at hsq
  · rw [hβ_max, counterexample53Graph_card_edgeFinset]
    norm_num
  · rw [hβ_min, counterexample53Graph_card_edgeFinset]
    norm_num

/-- **Refutation of the "only if" clause for the upper bound of Theorem 5.3**:
on `counterexample53Graph` ($T_9 \sqcup K_{1,3}$, 11 edges), setting $\beta = 1/12$ on $T_9$ and
$\beta = 1/9$ on $K_{1,3}$ achieves exact equality in the upper bound while `dRadius` is
non-constant and $\beta$ is non-uniform ($\beta_{\min} = 1/12 \ne 1/11$ and
$\beta_{\max} = 1/9 \ne 1/11$). -/
theorem theorem_5_3_right_only_if_counterexample :
    ∃ (β : counterexample53Graph.edgeFinset → ℝ),
      (∀ e, 0 < β e) ∧ (∑ e, β e = 1) ∧
      let hne_u : (Finset.univ : Finset counterexample53Graph.edgeFinset).Nonempty :=
        Finset.univ_nonempty_iff.mpr counterexample53Graph_edgeFinset_nonempty.to_subtype
      let β_min := Finset.univ.inf' hne_u β
      let β_max := Finset.univ.sup' hne_u β
      counterexample53Graph.somborIndex =
        (1 / β_min) * ((∑ e, β e * dRadius counterexample53Graph e) -
            ∏ e, dRadius counterexample53Graph e ^ β e) +
          (#counterexample53Graph.edgeFinset : ℝ) * somborGeomMean counterexample53Graph ∧
      (∃ e₁ e₂, dRadius counterexample53Graph e₁ ≠ dRadius counterexample53Graph e₂) ∧
      β_min ≠ 1 / (#counterexample53Graph.edgeFinset : ℝ) ∧
      β_max ≠ 1 / (#counterexample53Graph.edgeFinset : ℝ) := by
  let β : counterexample53Graph.edgeFinset → ℝ :=
    fun e ↦ if isLeftEdge e.1 then (1 / 12 : ℝ) else 1 / 9
  have hβ_apply : ∀ i : Fin 11, β (ceEdgeEquiv i) =
      if i.val < 8 then (1 / 12 : ℝ) else 1 / 9 := fun i ↦ by
    simp only [β, isLeftEdge_ceEdgeEquiv, decide_eq_true_eq]
  have hβ_pos : ∀ e, 0 < β e := fun e ↦ by
    dsimp only [β]; split_ifs <;> norm_num
  have hβ_sum : ∑ e, β e = 1 := by
    rw [← Fintype.sum_equiv ceEdgeEquiv (fun i ↦ β (ceEdgeEquiv i)) _ (fun _ ↦ rfl)]
    simp only [hβ_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
    norm_num
  refine ⟨β, hβ_pos, hβ_sum, ?_⟩
  dsimp only
  set hne_u : (Finset.univ : Finset counterexample53Graph.edgeFinset).Nonempty :=
    Finset.univ_nonempty_iff.mpr counterexample53Graph_edgeFinset_nonempty.to_subtype
  have hβ_min : Finset.univ.inf' hne_u β = 1 / 12 := by
    apply le_antisymm
    · calc Finset.univ.inf' hne_u β ≤ β (ceEdgeEquiv 0) :=
            Finset.inf'_le β (Finset.mem_univ _)
        _ = 1 / 12 := by rw [hβ_apply]; norm_num
    · rw [Finset.le_inf'_iff]
      intro e _
      dsimp only [β]; split_ifs <;> norm_num
  have hβ_max : Finset.univ.sup' hne_u β = 1 / 9 := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro e _
      dsimp only [β]; split_ifs <;> norm_num
    · calc (1 / 9 : ℝ) = β (ceEdgeEquiv 8) := by rw [hβ_apply]; norm_num
        _ ≤ Finset.univ.sup' hne_u β := Finset.le_sup' β (Finset.mem_univ _)
  have heq : counterexample53Graph.somborIndex =
      (1 / Finset.univ.inf' hne_u β) *
        ((∑ e, β e * dRadius counterexample53Graph e) -
          ∏ e, dRadius counterexample53Graph e ^ β e) +
      (#counterexample53Graph.edgeFinset : ℝ) * somborGeomMean counterexample53Graph := by
    refine (theorem_5_3_right_eq_iff counterexample53Graph counterexample53Graph_edgeFinset_nonempty
      β hβ_pos hβ_sum).mpr (Or.inr ⟨Real.sqrt 10, ?_, ceGraph_somborGeomMean⟩)
    intro e he
    obtain ⟨i, rfl⟩ := ceEdgeEquiv.surjective e
    rw [hβ_apply, hβ_min] at he
    have hi : ¬ (i.val < 8) := by
      intro hlt
      simp only [hlt, ite_true] at he
      exact lt_irrefl _ he
    rw [dRadius_ceEdgeEquiv]
    have hi4 : ¬ (i.val < 4) := by omega
    simp only [hi4, hi, ite_false]
  refine ⟨heq, ?_, ?_, ?_⟩
  · refine ⟨ceEdgeEquiv 0, ceEdgeEquiv 4, ?_⟩
    rw [dRadius_ceEdgeEquiv, dRadius_ceEdgeEquiv]
    intro h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    norm_num at hsq
  · rw [hβ_min, counterexample53Graph_card_edgeFinset]
    norm_num
  · rw [hβ_max, counterexample53Graph_card_edgeFinset]
    norm_num

end Counterexample53

/-! ### Theorem 5.4: Bounds on `somborRatio` and Refutation of the Asymptotic Limit Claim -/

section Theorem54

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The ratio $r_m(z) = m R_g / SO(G)$ is strictly positive for any graph with at least one edge.
-/
theorem somborRatio_pos (hne : G.edgeFinset.Nonempty) : 0 < somborRatio G := by
  rw [somborRatio_def]
  exact div_pos (mul_pos (card_edgeFinset_pos G hne) (somborGeomMean_pos G))
    (somborIndex_pos G hne)

/-- **Theorem 5.4 (range bound)**: for every finite graph `G`, $0 \le r_m(z) \le 1$. -/
theorem somborRatio_mem_Icc : 0 ≤ somborRatio G ∧ somborRatio G ≤ 1 := by
  by_cases hne : G.edgeFinset.Nonempty
  · refine ⟨(somborRatio_pos G hne).le, ?_⟩
    rw [somborRatio_def, div_le_one (somborIndex_pos G hne)]
    have hm : (0 : ℝ) < (#G.edgeFinset : ℝ) := card_edgeFinset_pos G hne
    have hamgm : somborGeomMean G ≤ G.somborIndex / (#G.edgeFinset : ℝ) := by
      rw [← uniform_geom_mean G, ← uniform_arith_mean G]
      exact Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ ↦ 1 / (#G.edgeFinset : ℝ)) (dRadius G)
        (fun _ _ ↦ (one_div_pos.mpr hm).le) (uniform_weights_sum G hne)
        (fun e _ ↦ dRadius_nonneg G e)
    rwa [le_div_iff₀' hm] at hamgm
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [somborRatio_def, hne, Finset.card_empty]
    norm_num

/-- Whenever all edges of a nonempty graph have the same degree-radius, `somborRatio G = 1`. -/
theorem somborRatio_eq_one_of_const_dRadius (hne : G.edgeFinset.Nonempty)
    (hconst : ∀ e₁ e₂, dRadius G e₁ = dRadius G e₂) : somborRatio G = 1 := by
  have : Nonempty G.edgeFinset := hne.to_subtype
  obtain ⟨e₀⟩ := ‹Nonempty G.edgeFinset›
  set c := dRadius G e₀
  have hc_pos : 0 < c := dRadius_pos G e₀
  have hfn : dRadius G = fun _ ↦ c := funext fun e ↦ hconst e e₀
  have hgm : somborGeomMean G = c := by
    rw [somborGeomMean_def, hfn, geomMean_const hc_pos.le]
  have hso : G.somborIndex = (#G.edgeFinset : ℝ) * c := by
    rw [← sum_dRadius_eq_somborIndex, hfn, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul]
  rw [somborRatio_def, hgm, hso]
  exact div_self (mul_pos (card_edgeFinset_pos G hne) hc_pos).ne'

/-- Standing-hypothesis witness for Theorem 5.4: for every $m \ge 3$, the cycle graph $C_m$ is
connected, has $m$ vertices, and has $m$ edges. -/
theorem cycleGraph_standing_witness {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).Connected ∧ Fintype.card (Fin m) = m ∧ #(cycleGraph m).edgeFinset = m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  refine ⟨SimpleGraph.connected_cycleGraph_add_one, Fintype.card_fin _, ?_⟩
  have hhs := (cycleGraph (k + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin (k + 3), (cycleGraph (k + 3)).degree v = 2 * (k + 3) := by
    calc ∑ v : Fin (k + 3), (cycleGraph (k + 3)).degree v
        = ∑ _ : Fin (k + 3), 2 :=
          Finset.sum_congr rfl fun v _ ↦ SimpleGraph.cycleGraph_degree_three_le
      _ = (k + 3) * 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = 2 * (k + 3) := mul_comm _ _
  omega

/-- Every cycle graph $C_m$ ($m \ge 3$) has `somborRatio (cycleGraph m) = 1`. -/
theorem somborRatio_cycleGraph {m : ℕ} (hm : 3 ≤ m) : somborRatio (cycleGraph m) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hne : (cycleGraph (k + 3)).edgeFinset.Nonempty := by
    have hcard : #(cycleGraph (k + 3)).edgeFinset = k + 3 :=
      (cycleGraph_standing_witness (Nat.le_add_left 3 k)).2.2
    exact Finset.card_pos.mp (by omega)
  refine somborRatio_eq_one_of_const_dRadius (cycleGraph (k + 3)) hne ?_
  intro e₁ e₂
  have hval : ∀ e : (cycleGraph (k + 3)).edgeFinset,
      dRadius (cycleGraph (k + 3)) e = Real.sqrt 8 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [dRadius_mk, SimpleGraph.cycleGraph_degree_three_le,
        SimpleGraph.cycleGraph_degree_three_le]
      norm_num
  rw [hval e₁, hval e₂]

private lemma exp_neg_eulerMascheroni_ne_one :
    Real.exp (-Real.eulerMascheroniConstant) ≠ 1 := by
  have hpos : 0 < Real.eulerMascheroniConstant :=
    lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
  have hlt : Real.exp (-Real.eulerMascheroniConstant) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hpos)
  exact hlt.ne

/-- **Refutation of the asymptotic limit claim in Theorem 5.4**:
along the connected $m$-vertex, $m$-edge cycle graphs $C_m$, `somborRatio (cycleGraph m)` is
identically `1` for $m \ge 3$ and therefore does not converge to $e^{-\gamma} < 1$. -/
theorem theorem_5_4_limit_refuted :
    ¬ Filter.Tendsto (fun m : ℕ ↦ somborRatio (cycleGraph m)) Filter.atTop
        (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  intro ht
  have h1 : Filter.Tendsto (fun m : ℕ ↦ somborRatio (cycleGraph m)) Filter.atTop (nhds 1) :=
    tendsto_atTop_of_eventually_const (i₀ := 3) fun m hm ↦ somborRatio_cycleGraph hm
  exact exp_neg_eulerMascheroni_ne_one (tendsto_nhds_unique ht h1)

/-- **Universal refutation of Theorem 5.4**:
it is false that every sequence of connected graphs $G_m$ on $m + 3$ vertices with $m + 3$ edges
satisfies $\lim_{m \to \infty} r_{m+3}(G_m) = e^{-\gamma}$. -/
theorem not_forall_connected_tendsto_somborRatio_exp_neg_gamma :
    ¬ (∀ (G : ∀ m : ℕ, SimpleGraph (Fin (m + 3))) [∀ m, DecidableRel (G m).Adj],
        (∀ m, (G m).Connected ∧ #(G m).edgeFinset = m + 3) →
        Filter.Tendsto (fun m ↦ somborRatio (G m)) Filter.atTop
          (nhds (Real.exp (-Real.eulerMascheroniConstant)))) := by
  intro hall
  have hcycle := hall (fun m ↦ cycleGraph (m + 3)) (fun m ↦ by
    have hw := cycleGraph_standing_witness (Nat.le_add_left 3 m)
    exact ⟨hw.1, hw.2.2⟩)
  have h1 : Filter.Tendsto (fun m : ℕ ↦ somborRatio (cycleGraph (m + 3))) Filter.atTop
      (nhds 1) := by
    have hfun : (fun m : ℕ ↦ somborRatio (cycleGraph (m + 3))) = fun _ ↦ (1 : ℝ) :=
      funext fun m ↦ somborRatio_cycleGraph (Nat.le_add_left 3 m)
    rw [hfun]
    exact tendsto_const_nhds
  exact exp_neg_eulerMascheroni_ne_one (tendsto_nhds_unique hcycle h1)

end Theorem54

end Papers.arxiv_2409_07099

end
