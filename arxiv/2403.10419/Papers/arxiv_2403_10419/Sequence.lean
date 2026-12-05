module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J.M. Aldaz, H. Render, "Fischer
   decompositions for entire functions of sufficiently low order", arXiv:2403.10419,
   https://arxiv.org/abs/2403.10419, DOI: https://doi.org/10.1016/j.jmaa.2024.129201. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Sequence Vanishing Lemma and Order-Threshold Inequalities

This module formalizes Section 2 (`Lemma` `\label{lemmaSeq}`) and the order-threshold comparisons
from Section 3 (lines 458--489) of J. M. Aldaz and H. Render, *"Fischer decompositions for entire
functions of sufficiently low order"* (`arXiv:2403.10419`,
`AlRe6UniquenessJMAA.tex`).

## Main declarations

* `Papers.arxiv_2403_10419.lemma_seq`: vanishing of a nonnegative sequence satisfying the
  shifted maximum recurrence and super-exponential factorial decay in both the strict
  positive-exponent (`0 ≤ α < β_* / σ`) and negative-exponent (`α < 0` and `α < β^* / σ`) regimes.
* `Papers.arxiv_2403_10419.lemma_seq_boundary`: the critical boundary case
  `α = β_* / σ > 0` under the additional threshold `A < b₀ ^ β_*`.
* `Papers.arxiv_2403_10419.order_threshold_nonneg_bounds`,
  `Papers.arxiv_2403_10419.order_threshold_neg_bounds`,
  `Papers.arxiv_2403_10419.order_threshold_neg_le_existence`: the Section 3 comparisons
  between the uniqueness order bounds and the existence order bound of Aldaz--Render (2023).

## Source correspondence

In `AlRe6UniquenessJMAA.tex` (`arXiv:2403.10419`):

* `Lemma` `\label{lemmaSeq}` (lines 179--203): `lemma_seq` and `lemma_seq_boundary`.
* Section 3 order-bound comparisons (lines 458--489): `order_threshold_nonneg_bounds`,
  `order_threshold_neg_bounds`, and `order_threshold_neg_le_existence`.

## Formalization Notes

None for Section 2 or Section 3 threshold bounds.
-/

public section

open Filter Topology

namespace Papers.arxiv_2403_10419

/-! ### 1. Auxiliary Limit and Chain Construction Lemmas -/

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (x : ℝ) :
    (∏ i ∈ s, f i) ^ x = ∏ i ∈ s, (f i) ^ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma exists_chain {a : ℕ → ℝ} {E : Finset ℕ} (hE : E.Nonempty)
    {A D α : ℝ} (hA : 1 ≤ A) (hD : 0 ≤ D)
    (hrec : ∀ m : ℕ, a m ≤ A * ((m : ℝ) + D) ^ α * (E.image (fun j ↦ a (m + j))).max' (hE.image _))
    (m : ℕ) :
    ∃ l : ℕ → ℕ, (∀ i, l i ∈ E) ∧
      ∀ j : ℕ, a m ≤ A ^ j *
        (∏ i ∈ Finset.range j, (((m + ∑ t ∈ Finset.range i, l t : ℕ) : ℝ) + D) ^ α) *
        a (m + ∑ t ∈ Finset.range j, l t) := by
  have hstep : ∀ n : ℕ, ∃ e ∈ E, a n ≤ A * ((n : ℝ) + D) ^ α * a (n + e) := by
    intro n
    have hmax_mem := Finset.max'_mem (E.image (fun j ↦ a (n + j))) (hE.image _)
    rcases Finset.mem_image.mp hmax_mem with ⟨e, he, heq⟩
    exact ⟨e, he, heq ▸ hrec n⟩
  choose f hfE hf_le using hstep
  let s : ℕ → ℕ := Nat.rec m (fun _ acc ↦ acc + f acc)
  let l : ℕ → ℕ := fun i ↦ f (s i)
  have hs_eq : ∀ j : ℕ, s j = m + ∑ t ∈ Finset.range j, l t := by
    intro j
    induction j with
    | zero => simp [s]
    | succ j ih =>
      change s j + f (s j) = m + ∑ t ∈ Finset.range (j + 1), l t
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
  refine ⟨l, fun i ↦ hfE (s i), fun j ↦ ?_⟩
  induction j with
  | zero => simp
  | succ j ih =>
    have hnext' : a (m + ∑ t ∈ Finset.range j, l t) ≤
        A * (((m + ∑ t ∈ Finset.range j, l t : ℕ) : ℝ) + D) ^ α *
          a (m + ∑ t ∈ Finset.range j, l t + l j) := by
      have h := hf_le (s j)
      simpa only [l, ← hs_eq j] using h
    have hnonneg : 0 ≤ A ^ j *
        ∏ i ∈ Finset.range j, (((m + ∑ t ∈ Finset.range i, l t : ℕ) : ℝ) + D) ^ α := by
      refine mul_nonneg (pow_nonneg (by linarith) _) (Finset.prod_nonneg fun i _ ↦ ?_)
      exact Real.rpow_nonneg (by positivity) _
    have h1 := ih.trans (mul_le_mul_of_nonneg_left hnext' hnonneg)
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← add_assoc, pow_succ]
    calc a m
        ≤ A ^ j * (∏ i ∈ Finset.range j, (((m + ∑ t ∈ Finset.range i, l t : ℕ) : ℝ) + D) ^ α) *
            (A * (((m + ∑ t ∈ Finset.range j, l t : ℕ) : ℝ) + D) ^ α *
              a (m + ∑ t ∈ Finset.range j, l t + l j)) := h1
      _ = A ^ j * A *
            ((∏ i ∈ Finset.range j, (((m + ∑ t ∈ Finset.range i, l t : ℕ) : ℝ) + D) ^ α) *
              (((m + ∑ t ∈ Finset.range j, l t : ℕ) : ℝ) + D) ^ α) *
            a (m + ∑ t ∈ Finset.range j, l t + l j) := by ring

private lemma tendsto_const_rpow_inv {c : ℝ} (hc : 0 < c) {k : ℕ → ℕ}
    (hk : Tendsto (fun j ↦ (k j : ℝ)) atTop atTop) :
    Tendsto (fun j ↦ c ^ ((1 : ℝ) / (k j : ℝ))) atTop (nhds 1) := by
  have hinv : Tendsto (fun j ↦ (1 : ℝ) / (k j : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hk
  have hcomp : Tendsto (fun t : ℝ ↦ c ^ t) (nhds 0) (nhds (c ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hc.ne').tendsto
  simpa only [Function.comp_def, Real.rpow_zero] using hcomp.comp hinv

private lemma tendsto_add_rpow_div {D₀ α₀ : ℝ} {k : ℕ → ℕ}
    (hk : Tendsto (fun j ↦ (k j : ℝ)) atTop atTop) :
    Tendsto (fun j ↦ ((k j : ℝ) + D₀) ^ (α₀ / (k j : ℝ))) atTop (nhds 1) := by
  have harg : Tendsto (fun j ↦ α₀ * (Real.log ((k j : ℝ) + D₀) / (k j : ℝ))) atTop (nhds 0) := by
    have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
      simpa only [pow_one, one_mul, add_zero] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hshift : Tendsto (fun j ↦ (k j : ℝ) + D₀) atTop atTop :=
      hk.atTop_add tendsto_const_nhds
    have hratio : Tendsto (fun j ↦ ((k j : ℝ) + D₀) / (k j : ℝ)) atTop (nhds 1) := by
      have hdiv0 : Tendsto (fun j ↦ D₀ / (k j : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hk
      have hev : ∀ᶠ j in atTop, ((k j : ℝ) + D₀) / (k j : ℝ) = 1 + D₀ / (k j : ℝ) := by
        filter_upwards [hk.eventually_gt_atTop 0] with j hj
        rw [add_div, div_self hj.ne']
      simpa only [add_zero] using (tendsto_const_nhds.add hdiv0).congr' (hev.mono fun _ h ↦ h.symm)
    have hprod : Tendsto (fun j ↦ (Real.log ((k j : ℝ) + D₀) / ((k j : ℝ) + D₀)) *
        (((k j : ℝ) + D₀) / (k j : ℝ))) atTop (nhds 0) := by
      simpa only [Function.comp_def, zero_mul] using (hlog.comp hshift).mul hratio
    have hmain : Tendsto (fun j ↦ Real.log ((k j : ℝ) + D₀) / (k j : ℝ)) atTop (nhds 0) := by
      refine hprod.congr' ?_
      filter_upwards [hshift.eventually_gt_atTop 0] with j hj
      field_simp [hj.ne']
    simpa only [mul_zero] using tendsto_const_nhds.mul hmain
  have hexp : Tendsto (fun j ↦ Real.exp (α₀ * (Real.log ((k j : ℝ) + D₀) / (k j : ℝ))))
      atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp harg
  refine hexp.congr' ?_
  filter_upwards [(hk.atTop_add (tendsto_const_nhds (x := D₀))).eventually_gt_atTop 0] with j hj
  rw [Real.rpow_def_of_pos hj]
  ring_nf

private lemma tendsto_add_div_rpow {D c : ℝ} {k : ℕ → ℕ}
    (hk : Tendsto (fun j ↦ (k j : ℝ)) atTop atTop) :
    Tendsto (fun j ↦ ((D + (k j : ℝ)) / (k j : ℝ)) ^ c) atTop (nhds 1) := by
  have hratio : Tendsto (fun j ↦ (D + (k j : ℝ)) / (k j : ℝ)) atTop (nhds 1) := by
    have hdiv0 : Tendsto (fun j ↦ D / (k j : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hk
    have hev : ∀ᶠ j in atTop, (D + (k j : ℝ)) / (k j : ℝ) = D / (k j : ℝ) + 1 := by
      filter_upwards [hk.eventually_gt_atTop 0] with j hj
      rw [add_div, div_self hj.ne']
    simpa only [zero_add] using (hdiv0.add tendsto_const_nhds).congr' (hev.mono fun _ h ↦ h.symm)
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ c) 1 :=
    Real.continuousAt_rpow_const 1 c (Or.inl one_ne_zero)
  simpa only [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp hratio

private lemma tendsto_rpow_neg_of_lt {c : ℝ} (hc : c < 0) {k : ℕ → ℕ}
    (hk : Tendsto (fun j ↦ (k j : ℝ)) atTop atTop) :
    Tendsto (fun j ↦ (k j : ℝ) ^ c) atTop (nhds 0) := by
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hc)).comp hk
  simpa only [Function.comp_def, neg_neg] using h

private lemma chain_root_bound {a : ℕ → ℝ} {E : Finset ℕ} (hE : E.Nonempty)
    {A D α A₀ b₀ D₀ α₀ σ : ℝ}
    (hA : 1 ≤ A) (hD : 0 ≤ D) (hA₀ : 0 < A₀) (hb₀ : 0 < b₀) (hD₀ : 0 ≤ D₀)
    (hrec : ∀ m : ℕ, a m ≤ A * ((m : ℝ) + D) ^ α * (E.image (fun j ↦ a (m + j))).max' (hE.image _))
    (hdec : ∀ m : ℕ, 0 < m →
      a m ≤ A₀ * (((m : ℝ) + D₀) ^ α₀ / b₀ ^ m) * (m : ℝ) ^ (-(m : ℝ) / σ))
    {m : ℕ} (hm_pos : 0 < m) (ham : 0 < a m) :
    ∃ l : ℕ → ℕ, (∀ i, l i ∈ E) ∧
      ∀ j : ℕ, 1 ≤ j →
        let k := m + ∑ t ∈ Finset.range j, l t
        let p := ∏ i ∈ Finset.range j, (((m + ∑ t ∈ Finset.range i, l t : ℕ) : ℝ) + D)
        0 < p ∧
        (a m) ^ ((1 : ℝ) / (k : ℝ)) ≤
          A₀ ^ ((1 : ℝ) / (k : ℝ)) * (((k : ℝ) + D₀) ^ (α₀ / (k : ℝ)) / b₀) *
            A ^ ((j : ℝ) / (k : ℝ)) * p ^ (α / (k : ℝ)) * (k : ℝ) ^ (-(1 : ℝ) / σ) := by
  obtain ⟨l, hlE, hchain⟩ := exists_chain hE hA hD hrec m
  refine ⟨l, hlE, fun j _hj ↦ ?_⟩
  set k : ℕ := m + ∑ t ∈ Finset.range j, l t
  set p : ℝ := ∏ i ∈ Finset.range j, (((m + ∑ t ∈ Finset.range i, l t : ℕ) : ℝ) + D)
  have hk_pos_nat : 0 < k := Nat.lt_of_lt_of_le hm_pos (Nat.le_add_right m _)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos_nat
  have hp_pos : 0 < p := by
    refine Finset.prod_pos fun i _ ↦ ?_
    have hmi : (0 : ℝ) < (m + ∑ t ∈ Finset.range i, l t : ℕ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hm_pos (Nat.le_add_right m _))
    linarith
  have hprod_rpow :
      (∏ i ∈ Finset.range j, (((m + ∑ t ∈ Finset.range i, l t : ℕ) : ℝ) + D) ^ α) = p ^ α :=
    (finset_prod_rpow _ _ (fun _ _ ↦ by positivity) α).symm
  have h1 : a m ≤ A ^ j * p ^ α *
      (A₀ * (((k : ℝ) + D₀) ^ α₀ / b₀ ^ k) * (k : ℝ) ^ (-(k : ℝ) / σ)) := by
    have hc := hchain j
    rw [hprod_rpow] at hc
    have hnonneg : 0 ≤ A ^ j * p ^ α :=
      mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hp_pos.le _)
    exact hc.trans (mul_le_mul_of_nonneg_left (hdec k hk_pos_nat) hnonneg)
  have hroot := Real.rpow_le_rpow ham.le h1 (inv_nonneg.mpr hk_pos.le)
  have hinv : ((k : ℝ))⁻¹ = (1 : ℝ) / (k : ℝ) := (one_div _).symm
  rw [hinv] at hroot
  have hrhs :
      (A ^ j * p ^ α * (A₀ * (((k : ℝ) + D₀) ^ α₀ / b₀ ^ k) * (k : ℝ) ^ (-(k : ℝ) / σ))) ^
          ((1 : ℝ) / (k : ℝ)) =
        A₀ ^ ((1 : ℝ) / (k : ℝ)) * (((k : ℝ) + D₀) ^ (α₀ / (k : ℝ)) / b₀) *
          A ^ ((j : ℝ) / (k : ℝ)) * p ^ (α / (k : ℝ)) * (k : ℝ) ^ (-(1 : ℝ) / σ) := by
    have hA_pos : 0 < A := by linarith
    have hkD₀_pos : 0 < (k : ℝ) + D₀ := by linarith
    rw [Real.mul_rpow (mul_nonneg (pow_nonneg hA_pos.le _) (Real.rpow_nonneg hp_pos.le _))
          (mul_nonneg (mul_nonneg hA₀.le (div_nonneg (Real.rpow_nonneg hkD₀_pos.le _)
            (pow_nonneg hb₀.le _))) (Real.rpow_nonneg hk_pos.le _)),
      Real.mul_rpow (pow_nonneg hA_pos.le _) (Real.rpow_nonneg hp_pos.le _),
      Real.mul_rpow (mul_nonneg hA₀.le (div_nonneg (Real.rpow_nonneg hkD₀_pos.le _)
        (pow_nonneg hb₀.le _))) (Real.rpow_nonneg hk_pos.le _),
      Real.mul_rpow hA₀.le (div_nonneg (Real.rpow_nonneg hkD₀_pos.le _) (pow_nonneg hb₀.le _)),
      Real.div_rpow (Real.rpow_nonneg hkD₀_pos.le _) (pow_nonneg hb₀.le _),
      ← Real.rpow_natCast A j, ← Real.rpow_mul hA_pos.le,
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hkD₀_pos.le,
      ← Real.rpow_natCast b₀ k, ← Real.rpow_mul hb₀.le,
      ← Real.rpow_mul hk_pos.le]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hbk : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := by field_simp [hk_ne]
    have hsig : -(k : ℝ) / σ * ((1 : ℝ) / (k : ℝ)) = -(1 : ℝ) / σ := by field_simp [hk_ne]
    have hAj : (j : ℝ) * ((1 : ℝ) / (k : ℝ)) = (j : ℝ) / (k : ℝ) := by ring
    have hpα : α * ((1 : ℝ) / (k : ℝ)) = α / (k : ℝ) := by ring
    have hα₀ : α₀ * ((1 : ℝ) / (k : ℝ)) = α₀ / (k : ℝ) := by ring
    rw [hbk, Real.rpow_one, hsig, hAj, hpα, hα₀]
    ring
  rw [hrhs] at hroot
  exact ⟨hp_pos, hroot⟩

/-! ### 2. Main Sequence Vanishing Lemmas (`Lemma` `\label{lemmaSeq}`) -/

/-- **Sequence vanishing lemma (strict threshold regimes)**:
Let `{a_m}_{m ∈ ℕ}` be a nonnegative sequence and `E ⊂ ℕ \ {0}` a nonempty finite set with
`β_* = min E` and `β^* = max E`. If `a_m ≤ A (m + D)^α max_{j ∈ E} a_{m+j}` for all `m ∈ ℕ`
(with `A ≥ 1`, `D ≥ 0`) and `a_m ≤ A₀ ((m + D₀)^{α₀} / b₀^m) m^{-m/σ}` for all `m ≥ 1`
(with `A₀, b₀ > 0`, `D₀ ≥ 0`, `α₀ ∈ ℝ`, `σ ≠ 0`), then `a_m = 0` for all `m ∈ ℕ` whenever either
`0 ≤ α < β_* / σ` or (`α < 0` and `α < β^* / σ`). -/
theorem lemma_seq {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) {E : Finset ℕ} (hE : E.Nonempty)
    (hE_pos : ∀ e ∈ E, 0 < e) {A D α A₀ b₀ D₀ α₀ σ : ℝ}
    (hA : 1 ≤ A) (hD : 0 ≤ D) (hA₀ : 0 < A₀) (hb₀ : 0 < b₀) (hD₀ : 0 ≤ D₀)
    (hσ : σ ≠ 0)
    (hrec : ∀ m : ℕ, a m ≤ A * ((m : ℝ) + D) ^ α * (E.image (fun j ↦ a (m + j))).max' (hE.image _))
    (hdec : ∀ m : ℕ, 0 < m →
      a m ≤ A₀ * (((m : ℝ) + D₀) ^ α₀ / b₀ ^ m) * (m : ℝ) ^ (-(m : ℝ) / σ))
    (hcrit : (0 ≤ α ∧ α < (E.min' hE : ℝ) / σ) ∨ (α < 0 ∧ α < (E.max' hE : ℝ) / σ)) :
    ∀ m : ℕ, a m = 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨m₀, hm₀⟩ := hnot
  have ham₀ : 0 < a m₀ := lt_of_le_of_ne (ha m₀) (Ne.symm hm₀)
  obtain ⟨m, hm_pos, ham⟩ : ∃ m : ℕ, 0 < m ∧ 0 < a m := by
    by_cases h0 : m₀ = 0
    · subst h0
      have hmax_mem := Finset.max'_mem (E.image (fun j ↦ a (0 + j))) (hE.image _)
      rcases Finset.mem_image.mp hmax_mem with ⟨e, he, heq⟩
      refine ⟨e, hE_pos e he, ?_⟩
      by_contra hle
      push Not at hle
      have hzero : a e = 0 := le_antisymm hle (ha e)
      have hrec0 := hrec 0
      rw [← heq, zero_add, hzero, mul_zero] at hrec0
      linarith
    · exact ⟨m₀, Nat.pos_of_ne_zero h0, ham₀⟩
  obtain ⟨l, hlE, hbound⟩ := chain_root_bound hE hA hD hA₀ hb₀ hD₀ hrec hdec hm_pos ham
  set β_min : ℕ := E.min' hE
  set β_max : ℕ := E.max' hE
  have hβ_min_pos_nat : 0 < β_min := hE_pos β_min (Finset.min'_mem E hE)
  have hβ_min_pos : (0 : ℝ) < β_min := Nat.cast_pos.mpr hβ_min_pos_nat
  have hβ_max_pos_nat : 0 < β_max := hE_pos β_max (Finset.max'_mem E hE)
  have hβ_max_pos : (0 : ℝ) < β_max := Nat.cast_pos.mpr hβ_max_pos_nat
  let k : ℕ → ℕ := fun j ↦ m + ∑ t ∈ Finset.range j, l t
  let p : ℕ → ℝ := fun j ↦ ∏ i ∈ Finset.range j, (((k i : ℕ) : ℝ) + D)
  have hk_ge : ∀ j : ℕ, m + β_min * j ≤ k j := by
    intro j
    have hsum : β_min * j ≤ ∑ t ∈ Finset.range j, l t := by
      calc β_min * j = ∑ _t ∈ Finset.range j, β_min := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
        _ ≤ ∑ t ∈ Finset.range j, l t := Finset.sum_le_sum fun t _ ↦ Finset.min'_le E _ (hlE t)
    dsimp only [k]; omega
  have hk_le : ∀ j : ℕ, k j ≤ m + β_max * j := by
    intro j
    have hsum : ∑ t ∈ Finset.range j, l t ≤ β_max * j := by
      calc ∑ t ∈ Finset.range j, l t ≤ ∑ _t ∈ Finset.range j, β_max :=
            Finset.sum_le_sum fun t _ ↦ Finset.le_max' E _ (hlE t)
        _ = β_max * j := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    dsimp only [k]; omega
  have hk_tendsto : Tendsto (fun j ↦ (k j : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun j ↦ ?_) tendsto_natCast_atTop_atTop
    have h1 : j ≤ k j := by have := hk_ge j; nlinarith
    exact_mod_cast h1
  have hjk_le : ∀ j : ℕ, 1 ≤ j → (j : ℝ) / (k j : ℝ) ≤ 1 / (β_min : ℝ) := by
    intro j _hj
    have hk_pos : (0 : ℝ) < k j := Nat.cast_pos.mpr (by have := hk_ge j; omega)
    rw [div_le_div_iff₀ hk_pos hβ_min_pos, one_mul]
    have h1 : β_min * j ≤ k j := by have := hk_ge j; omega
    have h2 : (β_min : ℝ) * (j : ℝ) ≤ (k j : ℝ) := by exact_mod_cast h1
    linarith
  have hA_bound : ∀ j : ℕ, 1 ≤ j → A ^ ((j : ℝ) / (k j : ℝ)) ≤ A ^ ((1 : ℝ) / (β_min : ℝ)) := by
    intro j hj
    exact Real.rpow_le_rpow_of_exponent_le hA (hjk_le j hj)
  have hpref_tendsto : Tendsto (fun j ↦
      A₀ ^ ((1 : ℝ) / (k j : ℝ)) * (((k j : ℝ) + D₀) ^ (α₀ / (k j : ℝ)) / b₀) *
        A ^ ((1 : ℝ) / (β_min : ℝ))) atTop (nhds (1 * (1 / b₀) * A ^ ((1 : ℝ) / (β_min : ℝ)))) :=
    ((tendsto_const_rpow_inv hA₀ hk_tendsto).mul
      ((tendsto_add_rpow_div hk_tendsto).div_const b₀)).mul tendsto_const_nhds
  have hmain_zero : Tendsto (fun j ↦ p j ^ (α / (k j : ℝ)) * (k j : ℝ) ^ (-(1 : ℝ) / σ))
      atTop (nhds 0) := by
    rcases hcrit with ⟨hα_nn, hα_lt⟩ | ⟨hα_neg, hα_lt⟩
    · have hexp_neg : α / (β_min : ℝ) - 1 / σ < 0 := by
        have h1 : α / (β_min : ℝ) < (β_min : ℝ) / σ / (β_min : ℝ) :=
          div_lt_div_of_pos_right hα_lt hβ_min_pos
        rw [div_div_cancel_left₀ hβ_min_pos.ne', ← one_div] at h1
        linarith
      have hdom : Tendsto (fun j ↦ ((D + (k j : ℝ)) / (k j : ℝ)) ^ (α / (β_min : ℝ)) *
          (k j : ℝ) ^ (α / (β_min : ℝ) - 1 / σ)) atTop (nhds 0) := by
        simpa only [one_mul] using
          (tendsto_add_div_rpow hk_tendsto).mul (tendsto_rpow_neg_of_lt hexp_neg hk_tendsto)
      refine squeeze_zero' (Eventually.of_forall fun j ↦ ?_) ?_ hdom
      · exact mul_nonneg (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ by positivity) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · filter_upwards [eventually_ge_atTop 1] with j hj
        have hk_pos : (0 : ℝ) < k j := Nat.cast_pos.mpr (by have := hk_ge j; omega)
        have hDkj_ge1 : 1 ≤ D + (k j : ℝ) := by
          have : (1 : ℝ) ≤ (k j : ℝ) := by exact_mod_cast (show 1 ≤ k j by have := hk_ge j; omega)
          linarith
        have hp_le : p j ≤ (D + (k j : ℝ)) ^ j := by
          calc p j ≤ ∏ _i ∈ Finset.range j, (D + (k j : ℝ)) := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
                have hil : ∑ t ∈ Finset.range i, l t ≤ ∑ t ∈ Finset.range j, l t :=
                  Finset.sum_le_sum_of_subset (Finset.range_mono (Finset.mem_range.mp hi).le)
                have hki : (k i : ℝ) ≤ (k j : ℝ) := by exact_mod_cast (Nat.add_le_add_left hil m)
                linarith
            _ = (D + (k j : ℝ)) ^ j := by rw [Finset.prod_const, Finset.card_range]
        have hp_pos : 0 < p j := (hbound j hj).1
        have h1 : p j ^ (α / (k j : ℝ)) ≤ ((D + (k j : ℝ)) ^ j) ^ (α / (k j : ℝ)) :=
          Real.rpow_le_rpow hp_pos.le hp_le (div_nonneg hα_nn hk_pos.le)
        have h2 : ((D + (k j : ℝ)) ^ j) ^ (α / (k j : ℝ)) =
            (D + (k j : ℝ)) ^ (α * ((j : ℝ) / (k j : ℝ))) := by
          rw [← Real.rpow_natCast (D + (k j : ℝ)) j, ← Real.rpow_mul (by linarith)]
          congr 1; ring
        have h3 : (D + (k j : ℝ)) ^ (α * ((j : ℝ) / (k j : ℝ))) ≤
            (D + (k j : ℝ)) ^ (α / (β_min : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le hDkj_ge1 ?_
          rw [show α / (β_min : ℝ) = α * (1 / (β_min : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left (hjk_le j hj) hα_nn
        have h4 : (D + (k j : ℝ)) ^ (α / (β_min : ℝ)) * (k j : ℝ) ^ (-(1 : ℝ) / σ) =
            ((D + (k j : ℝ)) / (k j : ℝ)) ^ (α / (β_min : ℝ)) *
              (k j : ℝ) ^ (α / (β_min : ℝ) - 1 / σ) := by
          rw [Real.div_rpow (by linarith) hk_pos.le, div_mul_eq_mul_div,
            eq_div_iff (Real.rpow_pos_of_pos hk_pos _).ne', mul_assoc, ← Real.rpow_add hk_pos]
          congr 2; ring
        have hstep := (h1.trans_eq h2).trans h3
        rw [← h4]
        exact mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hk_pos.le _)
    · have hα_div_lt : α / (β_max : ℝ) < 1 / σ := by
        have h1 := div_lt_div_of_pos_right hα_lt hβ_max_pos
        rwa [div_div_cancel_left₀ hβ_max_pos.ne', ← one_div] at h1
      obtain ⟨ε, hε_pos, hε_lt⟩ : ∃ ε > 0, α / ((1 + ε) * (β_max : ℝ)) < 1 / σ := by
        rcases lt_or_gt_of_ne hσ with hσ_neg | hσ_pos
        · have hratio_lim : Tendsto (fun ε : ℝ ↦ α / ((1 + ε) * (β_max : ℝ))) (nhds 0)
              (nhds (α / (β_max : ℝ))) := by
            have hcont : ContinuousAt (fun ε : ℝ ↦ α / ((1 + ε) * (β_max : ℝ))) 0 := by
              refine ContinuousAt.div continuousAt_const ?_ (by simp [hβ_max_pos.ne'])
              exact (continuousAt_const.add continuousAt_id).mul continuousAt_const
            simpa using hcont.tendsto
          have hev_eps : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
              α / ((1 + ε) * (β_max : ℝ)) < 1 / σ :=
            (hratio_lim.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hα_div_lt)
          obtain ⟨ε, hlt, hpos⟩ := (hev_eps.and self_mem_nhdsWithin).exists
          exact ⟨ε, hpos, hlt⟩
        · refine ⟨1, one_pos, ?_⟩
          have hneg : α / ((1 + 1) * (β_max : ℝ)) < 0 :=
            div_neg_of_neg_of_pos hα_neg (by positivity)
          exact hneg.trans (one_div_pos.mpr hσ_pos)
      have h1ε_pos : 0 < 1 + ε := by linarith
      have hexp_neg : α / ((1 + ε) * (β_max : ℝ)) - 1 / σ < 0 := by linarith
      let C₁ : ℝ := Real.exp (-α / (β_min : ℝ)) *
        ((1 + ε) * (β_max : ℝ)) ^ (-α / (β_min : ℝ))
      have hdom : Tendsto (fun j ↦ C₁ * (k j : ℝ) ^ (α / ((1 + ε) * (β_max : ℝ)) - 1 / σ))
          atTop (nhds 0) := by
        simpa only [mul_zero] using
          tendsto_const_nhds.mul (tendsto_rpow_neg_of_lt hexp_neg hk_tendsto)
      have hkj_eventually_le : ∀ᶠ j : ℕ in atTop,
          2 ≤ j ∧ (k j : ℝ) ≤ (1 + ε) * (β_max : ℝ) * ((j - 1 : ℕ) : ℝ) := by
        have hlim : Tendsto (fun j : ℕ ↦ ((m : ℝ) + (β_max : ℝ)) / ((j - 1 : ℕ) : ℝ))
            atTop (nhds 0) := by
          have hj1 : Tendsto (fun j : ℕ ↦ ((j - 1 : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
          exact tendsto_const_nhds.div_atTop hj1
        filter_upwards [eventually_ge_atTop 2,
          hlim.eventually (Iio_mem_nhds (mul_pos hε_pos hβ_max_pos))] with j hj2 hlt
        refine ⟨hj2, ?_⟩
        have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : (m : ℝ) + (β_max : ℝ) < ε * (β_max : ℝ) * ((j - 1 : ℕ) : ℝ) :=
          (div_lt_iff₀ hj1_pos).mp hlt
        have hkj_nat : (k j : ℝ) ≤ (m : ℝ) + (β_max : ℝ) * (j : ℝ) := by exact_mod_cast hk_le j
        have hj_eq : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
          have : j = (j - 1) + 1 := by omega
          exact_mod_cast this
        rw [hj_eq] at hkj_nat
        nlinarith
      refine squeeze_zero' (Eventually.of_forall fun j ↦ ?_) ?_ hdom
      · exact mul_nonneg (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ by positivity) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · filter_upwards [hkj_eventually_le] with j ⟨hj2, hkj_ub⟩
        have hj1 : 1 ≤ j := by omega
        have hk_pos : (0 : ℝ) < k j := Nat.cast_pos.mpr (by have := hk_ge j; omega)
        have hk_ge1 : (1 : ℝ) ≤ (k j : ℝ) := by
          exact_mod_cast (show 1 ≤ k j by have := hk_ge j; omega)
        have hj1_pos_nat : 1 ≤ j - 1 := by omega
        have hp_ge_fac : (β_min : ℝ) ^ (j - 1) * ((j - 1).factorial : ℝ) ≤ p j := by
          have hfac_prod : ((j - 1).factorial : ℝ) =
              ∏ i ∈ Finset.range (j - 1), ((i + 1 : ℕ) : ℝ) := by
            have hnat : (j - 1).factorial = ∏ i ∈ Finset.range (j - 1), (i + 1) := by
              rw [Finset.prod_range_add_one_eq_factorial]
            exact_mod_cast hnat
          have hpow_prod : (β_min : ℝ) ^ (j - 1) * ((j - 1).factorial : ℝ) =
              ∏ i ∈ Finset.range (j - 1), ((β_min : ℝ) * ((i + 1 : ℕ) : ℝ)) := by
            rw [hfac_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
          rw [hpow_prod]
          have hp_split : p j = (((k 0 : ℕ) : ℝ) + D) *
              ∏ i ∈ Finset.range (j - 1), (((k (i + 1) : ℕ) : ℝ) + D) := by
            have hj_eq : j = (j - 1) + 1 := by omega
            dsimp only [p]
            conv_lhs => rw [hj_eq, Finset.prod_range_succ']
            rw [mul_comm]
          rw [hp_split]
          have hk0_ge1 : 1 ≤ (((k 0 : ℕ) : ℝ) + D) := by
            have : (1 : ℝ) ≤ (k 0 : ℝ) := by exact_mod_cast hm_pos
            linarith
          have hprod_le :
              ∏ i ∈ Finset.range (j - 1), ((β_min : ℝ) * ((i + 1 : ℕ) : ℝ)) ≤
                ∏ i ∈ Finset.range (j - 1), (((k (i + 1) : ℕ) : ℝ) + D) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
            have h1 : β_min * (i + 1) ≤ k (i + 1) := by have := hk_ge (i + 1); omega
            have h2 : (β_min : ℝ) * ((i + 1 : ℕ) : ℝ) ≤ (k (i + 1) : ℝ) := by exact_mod_cast h1
            linarith
          calc ∏ i ∈ Finset.range (j - 1), ((β_min : ℝ) * ((i + 1 : ℕ) : ℝ))
              = 1 * ∏ i ∈ Finset.range (j - 1), ((β_min : ℝ) * ((i + 1 : ℕ) : ℝ)) :=
                  (one_mul _).symm
            _ ≤ (((k 0 : ℕ) : ℝ) + D) *
                  ∏ i ∈ Finset.range (j - 1), (((k (i + 1) : ℕ) : ℝ) + D) :=
                mul_le_mul hk0_ge1 hprod_le
                  (Finset.prod_nonneg fun _ _ ↦ by positivity) (by linarith)
        have hstirl_lb :
            (((j - 1 : ℕ) : ℝ) / Real.exp 1) ^ (j - 1) ≤ ((j - 1).factorial : ℝ) := by
          have hs := Real.stirling_robbins_lt_factorial hj1_pos_nat
          have hsq : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * ((j - 1 : ℕ) : ℝ)) := by
            rw [Real.one_le_sqrt]
            have hpi : 2 ≤ Real.pi := Real.two_le_pi
            have hj1_ge1 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast hj1_pos_nat
            nlinarith
          have hexp1 : (1 : ℝ) ≤ Real.exp (1 / (12 * ((j - 1 : ℕ) : ℝ) + 1)) :=
            Real.one_le_exp (by positivity)
          have hpow_nn : 0 ≤ (((j - 1 : ℕ) : ℝ) / Real.exp 1) ^ (j - 1) := by positivity
          calc (((j - 1 : ℕ) : ℝ) / Real.exp 1) ^ (j - 1)
              = 1 * (((j - 1 : ℕ) : ℝ) / Real.exp 1) ^ (j - 1) * 1 := by ring
            _ ≤ Real.sqrt (2 * Real.pi * ((j - 1 : ℕ) : ℝ)) *
                  (((j - 1 : ℕ) : ℝ) / Real.exp 1) ^ (j - 1) *
                  Real.exp (1 / (12 * ((j - 1 : ℕ) : ℝ) + 1)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right hsq hpow_nn) hexp1 zero_le_one ?_
                exact mul_nonneg (Real.sqrt_nonneg _) hpow_nn
            _ ≤ ((j - 1).factorial : ℝ) := hs.le
        have hβ_ge1 : (1 : ℝ) ≤ (β_min : ℝ) := by exact_mod_cast hβ_min_pos_nat
        have hp_lb : (((j - 1 : ℕ) : ℝ) / Real.exp 1) ^ (j - 1) ≤ p j := by
          calc (((j - 1 : ℕ) : ℝ) / Real.exp 1) ^ (j - 1)
              = 1 * (((j - 1 : ℕ) : ℝ) / Real.exp 1) ^ (j - 1) := (one_mul _).symm
            _ ≤ (β_min : ℝ) ^ (j - 1) * ((j - 1).factorial : ℝ) :=
                mul_le_mul (one_le_pow₀ hβ_ge1) hstirl_lb (by positivity) (by positivity)
            _ ≤ p j := hp_ge_fac
        have hratio_lb : (k j : ℝ) / ((1 + ε) * (β_max : ℝ)) ≤ ((j - 1 : ℕ) : ℝ) :=
          (div_le_iff₀ (mul_pos h1ε_pos hβ_max_pos)).mpr (by linarith)
        have hbase_pos : 0 < (k j : ℝ) / ((1 + ε) * (β_max : ℝ) * Real.exp 1) := by positivity
        have hp_lb2 : ((k j : ℝ) / ((1 + ε) * (β_max : ℝ) * Real.exp 1)) ^ (j - 1) ≤ p j := by
          refine (pow_le_pow_left₀ hbase_pos.le ?_ (j - 1)).trans hp_lb
          rw [div_mul_eq_div_div]
          exact div_le_div_of_nonneg_right hratio_lb (Real.exp_pos 1).le
        have hαk_neg : α / (k j : ℝ) ≤ 0 := (div_neg_of_neg_of_pos hα_neg hk_pos).le
        have hp_rpow : p j ^ (α / (k j : ℝ)) ≤
            (((k j : ℝ) / ((1 + ε) * (β_max : ℝ) * Real.exp 1)) ^ (j - 1)) ^ (α / (k j : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos hbase_pos _) hp_lb2 hαk_neg
        have hrewrite :
            (((k j : ℝ) / ((1 + ε) * (β_max : ℝ) * Real.exp 1)) ^ (j - 1)) ^ (α / (k j : ℝ)) =
              Real.exp (-α * (((j - 1 : ℕ) : ℝ) / (k j : ℝ))) *
                ((1 + ε) * (β_max : ℝ)) ^ (-α * (((j - 1 : ℕ) : ℝ) / (k j : ℝ))) *
                (k j : ℝ) ^ (α * (((j - 1 : ℕ) : ℝ) / (k j : ℝ))) := by
          rw [← Real.rpow_natCast _ (j - 1), ← Real.rpow_mul hbase_pos.le,
            Real.div_rpow hk_pos.le (by positivity),
            Real.mul_rpow (by positivity) (Real.exp_pos 1).le,
            div_eq_mul_inv, mul_inv,
            ← Real.rpow_neg (by positivity), ← Real.rpow_neg (Real.exp_pos 1).le,
            ← Real.exp_mul, one_mul]
          have hex1 : ((j - 1 : ℕ) : ℝ) * (α / (k j : ℝ)) =
              α * (((j - 1 : ℕ) : ℝ) / (k j : ℝ)) := by ring
          have hex2 : -(α * (((j - 1 : ℕ) : ℝ) / (k j : ℝ))) =
              -α * (((j - 1 : ℕ) : ℝ) / (k j : ℝ)) := by ring
          rw [hex1, hex2]
          ring
        have hfrac_ub : ((j - 1 : ℕ) : ℝ) / (k j : ℝ) ≤ 1 / (β_min : ℝ) := by
          have hj1_le_j : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
          exact (div_le_div_of_nonneg_right hj1_le_j hk_pos.le).trans (hjk_le j hj1)
        have hfrac_lb : 1 / ((1 + ε) * (β_max : ℝ)) ≤ ((j - 1 : ℕ) : ℝ) / (k j : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos h1ε_pos hβ_max_pos) hk_pos, one_mul]
          linarith
        have hneg_α_pos : 0 < -α := neg_pos.mpr hα_neg
        have hC_ge1 : 1 ≤ (1 + ε) * (β_max : ℝ) := by
          have hbm1 : (1 : ℝ) ≤ (β_max : ℝ) := by exact_mod_cast hβ_max_pos_nat
          nlinarith
        have hexp_le : Real.exp (-α * (((j - 1 : ℕ) : ℝ) / (k j : ℝ))) ≤
            Real.exp (-α / (β_min : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [show -α / (β_min : ℝ) = -α * (1 / (β_min : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left hfrac_ub hneg_α_pos.le
        have hCpow_le : ((1 + ε) * (β_max : ℝ)) ^ (-α * (((j - 1 : ℕ) : ℝ) / (k j : ℝ))) ≤
            ((1 + ε) * (β_max : ℝ)) ^ (-α / (β_min : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le hC_ge1 ?_
          rw [show -α / (β_min : ℝ) = -α * (1 / (β_min : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left hfrac_ub hneg_α_pos.le
        have hkj_pow_le : (k j : ℝ) ^ (α * (((j - 1 : ℕ) : ℝ) / (k j : ℝ))) ≤
            (k j : ℝ) ^ (α / ((1 + ε) * (β_max : ℝ))) := by
          refine Real.rpow_le_rpow_of_exponent_le hk_ge1 ?_
          rw [show α / ((1 + ε) * (β_max : ℝ)) = α * (1 / ((1 + ε) * (β_max : ℝ))) by ring]
          exact mul_le_mul_of_nonpos_left hfrac_lb hα_neg.le
        have hp_final : p j ^ (α / (k j : ℝ)) ≤
            C₁ * (k j : ℝ) ^ (α / ((1 + ε) * (β_max : ℝ))) := by
          refine (hp_rpow.trans_eq hrewrite).trans ?_
          dsimp only [C₁]
          exact mul_le_mul
            (mul_le_mul hexp_le hCpow_le (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)
            hkj_pow_le (Real.rpow_nonneg hk_pos.le _) (by positivity)
        calc p j ^ (α / (k j : ℝ)) * (k j : ℝ) ^ (-(1 : ℝ) / σ)
            ≤ C₁ * (k j : ℝ) ^ (α / ((1 + ε) * (β_max : ℝ))) * (k j : ℝ) ^ (-(1 : ℝ) / σ) :=
              mul_le_mul_of_nonneg_right hp_final (Real.rpow_nonneg hk_pos.le _)
          _ = C₁ * (k j : ℝ) ^ (α / ((1 + ε) * (β_max : ℝ)) - 1 / σ) := by
              rw [mul_assoc, ← Real.rpow_add hk_pos]
              congr 2; ring
  have hrhs_tendsto : Tendsto (fun j ↦
      A₀ ^ ((1 : ℝ) / (k j : ℝ)) * (((k j : ℝ) + D₀) ^ (α₀ / (k j : ℝ)) / b₀) *
        A ^ ((1 : ℝ) / (β_min : ℝ)) *
        (p j ^ (α / (k j : ℝ)) * (k j : ℝ) ^ (-(1 : ℝ) / σ))) atTop (nhds 0) := by
    simpa only [mul_zero] using hpref_tendsto.mul hmain_zero
  have hlhs_tendsto : Tendsto (fun j ↦ (a m) ^ ((1 : ℝ) / (k j : ℝ))) atTop (nhds 1) :=
    tendsto_const_rpow_inv ham hk_tendsto
  have hle_lim : (1 : ℝ) ≤ 0 := by
    refine le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hb := (hbound j hj).2
    have hpref_nn : 0 ≤ A₀ ^ ((1 : ℝ) / (k j : ℝ)) *
        (((k j : ℝ) + D₀) ^ (α₀ / (k j : ℝ)) / b₀) :=
      mul_nonneg (Real.rpow_nonneg hA₀.le _)
        (div_nonneg (Real.rpow_nonneg (by positivity) _) hb₀.le)
    have htail_nn : 0 ≤ p j ^ (α / (k j : ℝ)) * (k j : ℝ) ^ (-(1 : ℝ) / σ) :=
      mul_nonneg (Real.rpow_nonneg (hbound j hj).1.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    calc (a m) ^ ((1 : ℝ) / (k j : ℝ))
        ≤ A₀ ^ ((1 : ℝ) / (k j : ℝ)) * (((k j : ℝ) + D₀) ^ (α₀ / (k j : ℝ)) / b₀) *
            A ^ ((j : ℝ) / (k j : ℝ)) * p j ^ (α / (k j : ℝ)) * (k j : ℝ) ^ (-(1 : ℝ) / σ) := hb
      _ = A₀ ^ ((1 : ℝ) / (k j : ℝ)) * (((k j : ℝ) + D₀) ^ (α₀ / (k j : ℝ)) / b₀) *
            A ^ ((j : ℝ) / (k j : ℝ)) *
            (p j ^ (α / (k j : ℝ)) * (k j : ℝ) ^ (-(1 : ℝ) / σ)) := by ring
      _ ≤ A₀ ^ ((1 : ℝ) / (k j : ℝ)) * (((k j : ℝ) + D₀) ^ (α₀ / (k j : ℝ)) / b₀) *
            A ^ ((1 : ℝ) / (β_min : ℝ)) *
            (p j ^ (α / (k j : ℝ)) * (k j : ℝ) ^ (-(1 : ℝ) / σ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hA_bound j hj) hpref_nn) htail_nn
  linarith

/-- **Sequence vanishing lemma (critical boundary case)**:
Under the recurrence and decay hypotheses of `lemma_seq` (with any `α₀ : ℝ`), when
`α = β_* / σ > 0` (which implies `σ > 0`) and additionally `A < b₀ ^ β_*`, one still has
`a_m = 0` for all `m ∈ ℕ`. -/
theorem lemma_seq_boundary {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) {E : Finset ℕ} (hE : E.Nonempty)
    (hE_pos : ∀ e ∈ E, 0 < e) {A D α A₀ b₀ D₀ α₀ σ : ℝ}
    (hA : 1 ≤ A) (hD : 0 ≤ D) (hA₀ : 0 < A₀) (hb₀ : 0 < b₀) (hD₀ : 0 ≤ D₀)
    (hrec : ∀ m : ℕ, a m ≤ A * ((m : ℝ) + D) ^ α * (E.image (fun j ↦ a (m + j))).max' (hE.image _))
    (hdec : ∀ m : ℕ, 0 < m →
      a m ≤ A₀ * (((m : ℝ) + D₀) ^ α₀ / b₀ ^ m) * (m : ℝ) ^ (-(m : ℝ) / σ))
    (hα_pos : 0 < α) (hα_eq : α = (E.min' hE : ℝ) / σ) (hAb : A < b₀ ^ (E.min' hE)) :
    ∀ m : ℕ, a m = 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨m₀, hm₀⟩ := hnot
  have ham₀ : 0 < a m₀ := lt_of_le_of_ne (ha m₀) (Ne.symm hm₀)
  obtain ⟨m, hm_pos, ham⟩ : ∃ m : ℕ, 0 < m ∧ 0 < a m := by
    by_cases h0 : m₀ = 0
    · subst h0
      have hmax_mem := Finset.max'_mem (E.image (fun j ↦ a (0 + j))) (hE.image _)
      rcases Finset.mem_image.mp hmax_mem with ⟨e, he, heq⟩
      refine ⟨e, hE_pos e he, ?_⟩
      by_contra hle
      push Not at hle
      have hzero : a e = 0 := le_antisymm hle (ha e)
      have hrec0 := hrec 0
      rw [← heq, zero_add, hzero, mul_zero] at hrec0
      linarith
    · exact ⟨m₀, Nat.pos_of_ne_zero h0, ham₀⟩
  obtain ⟨l, hlE, hbound⟩ := chain_root_bound hE hA hD hA₀ hb₀ hD₀ hrec hdec hm_pos ham
  set β_min : ℕ := E.min' hE
  have hβ_min_pos_nat : 0 < β_min := hE_pos β_min (Finset.min'_mem E hE)
  have hβ_min_pos : (0 : ℝ) < β_min := Nat.cast_pos.mpr hβ_min_pos_nat
  let k : ℕ → ℕ := fun j ↦ m + ∑ t ∈ Finset.range j, l t
  let p : ℕ → ℝ := fun j ↦ ∏ i ∈ Finset.range j, (((k i : ℕ) : ℝ) + D)
  have hk_ge : ∀ j : ℕ, m + β_min * j ≤ k j := by
    intro j
    have hsum : β_min * j ≤ ∑ t ∈ Finset.range j, l t := by
      calc β_min * j = ∑ _t ∈ Finset.range j, β_min := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
        _ ≤ ∑ t ∈ Finset.range j, l t := Finset.sum_le_sum fun t _ ↦ Finset.min'_le E _ (hlE t)
    dsimp only [k]; omega
  have hk_tendsto : Tendsto (fun j ↦ (k j : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun j ↦ ?_) tendsto_natCast_atTop_atTop
    have h1 : j ≤ k j := by have := hk_ge j; nlinarith
    exact_mod_cast h1
  have hjk_le : ∀ j : ℕ, 1 ≤ j → (j : ℝ) / (k j : ℝ) ≤ 1 / (β_min : ℝ) := by
    intro j _hj
    have hk_pos : (0 : ℝ) < k j := Nat.cast_pos.mpr (by have := hk_ge j; omega)
    rw [div_le_div_iff₀ hk_pos hβ_min_pos, one_mul]
    have h1 : β_min * j ≤ k j := by have := hk_ge j; omega
    have h2 : (β_min : ℝ) * (j : ℝ) ≤ (k j : ℝ) := by exact_mod_cast h1
    linarith
  have hα_div : α / (β_min : ℝ) = 1 / σ := by
    rw [hα_eq, div_div_cancel_left₀ hβ_min_pos.ne', one_div]
  have hlhs_tendsto : Tendsto (fun j ↦ (a m) ^ ((1 : ℝ) / (k j : ℝ))) atTop (nhds 1) :=
    tendsto_const_rpow_inv ham hk_tendsto
  have hrhs_tendsto : Tendsto (fun j ↦
      A₀ ^ ((1 : ℝ) / (k j : ℝ)) * (((k j : ℝ) + D₀) ^ (α₀ / (k j : ℝ)) / b₀) *
        A ^ ((1 : ℝ) / (β_min : ℝ)) *
        ((D + (k j : ℝ)) / (k j : ℝ)) ^ (α / (β_min : ℝ)))
      atTop (nhds (1 * (1 / b₀) * A ^ ((1 : ℝ) / (β_min : ℝ)) * 1)) :=
    (((tendsto_const_rpow_inv hA₀ hk_tendsto).mul
      ((tendsto_add_rpow_div hk_tendsto).div_const b₀)).mul tendsto_const_nhds).mul
      (tendsto_add_div_rpow hk_tendsto)
  have hle_lim : (1 : ℝ) ≤ 1 * (1 / b₀) * A ^ ((1 : ℝ) / (β_min : ℝ)) * 1 := by
    refine le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hb := (hbound j hj).2
    have hk_pos : (0 : ℝ) < k j := Nat.cast_pos.mpr (by have := hk_ge j; omega)
    have hDkj_ge1 : 1 ≤ D + (k j : ℝ) := by
      have : (1 : ℝ) ≤ (k j : ℝ) := by exact_mod_cast (show 1 ≤ k j by have := hk_ge j; omega)
      linarith
    have hp_le : p j ≤ (D + (k j : ℝ)) ^ j := by
      calc p j ≤ ∏ _i ∈ Finset.range j, (D + (k j : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
            have hil : ∑ t ∈ Finset.range i, l t ≤ ∑ t ∈ Finset.range j, l t :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (Finset.mem_range.mp hi).le)
            have hki : (k i : ℝ) ≤ (k j : ℝ) := by exact_mod_cast (Nat.add_le_add_left hil m)
            linarith
        _ = (D + (k j : ℝ)) ^ j := by rw [Finset.prod_const, Finset.card_range]
    have hp_tail : p j ^ (α / (k j : ℝ)) * (k j : ℝ) ^ (-(1 : ℝ) / σ) ≤
        ((D + (k j : ℝ)) / (k j : ℝ)) ^ (α / (β_min : ℝ)) := by
      have h1 : p j ^ (α / (k j : ℝ)) ≤ (D + (k j : ℝ)) ^ (α / (β_min : ℝ)) := by
        calc p j ^ (α / (k j : ℝ))
            ≤ ((D + (k j : ℝ)) ^ j) ^ (α / (k j : ℝ)) :=
              Real.rpow_le_rpow (hbound j hj).1.le hp_le (div_nonneg hα_pos.le hk_pos.le)
          _ = (D + (k j : ℝ)) ^ (α * ((j : ℝ) / (k j : ℝ))) := by
              rw [← Real.rpow_natCast (D + (k j : ℝ)) j, ← Real.rpow_mul (by linarith)]
              congr 1; ring
          _ ≤ (D + (k j : ℝ)) ^ (α / (β_min : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le hDkj_ge1 ?_
              rw [show α / (β_min : ℝ) = α * (1 / (β_min : ℝ)) by ring]
              exact mul_le_mul_of_nonneg_left (hjk_le j hj) hα_pos.le
      calc p j ^ (α / (k j : ℝ)) * (k j : ℝ) ^ (-(1 : ℝ) / σ)
          ≤ (D + (k j : ℝ)) ^ (α / (β_min : ℝ)) * (k j : ℝ) ^ (-(1 : ℝ) / σ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hk_pos.le _)
        _ = ((D + (k j : ℝ)) / (k j : ℝ)) ^ (α / (β_min : ℝ)) := by
            rw [Real.div_rpow (by linarith) hk_pos.le,
              eq_div_iff (Real.rpow_pos_of_pos hk_pos _).ne', mul_assoc,
              ← Real.rpow_add hk_pos, hα_div, show -(1 : ℝ) / σ + 1 / σ = 0 by ring,
              Real.rpow_zero, mul_one]
    have hpref_nn : 0 ≤ A₀ ^ ((1 : ℝ) / (k j : ℝ)) *
        (((k j : ℝ) + D₀) ^ (α₀ / (k j : ℝ)) / b₀) :=
      mul_nonneg (Real.rpow_nonneg hA₀.le _)
        (div_nonneg (Real.rpow_nonneg (by positivity) _) hb₀.le)
    have hA_le : A ^ ((j : ℝ) / (k j : ℝ)) ≤ A ^ ((1 : ℝ) / (β_min : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hA (hjk_le j hj)
    calc (a m) ^ ((1 : ℝ) / (k j : ℝ))
        ≤ A₀ ^ ((1 : ℝ) / (k j : ℝ)) * (((k j : ℝ) + D₀) ^ (α₀ / (k j : ℝ)) / b₀) *
            A ^ ((j : ℝ) / (k j : ℝ)) *
            (p j ^ (α / (k j : ℝ)) * (k j : ℝ) ^ (-(1 : ℝ) / σ)) := by linarith [hb]
      _ ≤ A₀ ^ ((1 : ℝ) / (k j : ℝ)) * (((k j : ℝ) + D₀) ^ (α₀ / (k j : ℝ)) / b₀) *
            A ^ ((1 : ℝ) / (β_min : ℝ)) *
            ((D + (k j : ℝ)) / (k j : ℝ)) ^ (α / (β_min : ℝ)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hA_le hpref_nn)
            hp_tail
            (mul_nonneg (Real.rpow_nonneg (hbound j hj).1.le _) (Real.rpow_nonneg hk_pos.le _))
            (mul_nonneg hpref_nn (Real.rpow_nonneg (by linarith) _))
  have hlt1 : 1 * (1 / b₀) * A ^ ((1 : ℝ) / (β_min : ℝ)) * 1 < 1 := by
    simp only [one_mul, mul_one, one_div]
    rw [inv_mul_lt_iff₀ hb₀, mul_one]
    have hpow := Real.rpow_lt_rpow (by linarith) hAb (inv_pos.mpr hβ_min_pos)
    have hcancel : (b₀ ^ β_min) ^ ((β_min : ℝ)⁻¹) = b₀ := by
      rw [← Real.rpow_natCast b₀ β_min, ← Real.rpow_mul hb₀.le,
        mul_inv_cancel₀ hβ_min_pos.ne', Real.rpow_one]
    rwa [hcancel] at hpow
  linarith

/-! ### 3. Section 3 Order-Threshold Comparisons (lines 458--489) -/

/-- When `β₂ ≤ k - 1`, `0 ≤ τ ≤ k - 1`, `k ≥ 2`, and `β₂ - τ ≥ 0`, the uniqueness order bound
satisfies `2 / k ≤ 2 (k - β₂) / (k - τ) ≤ 2`. -/
theorem order_threshold_nonneg_bounds {k β₂ : ℕ} {τ : ℝ}
    (hk : 2 ≤ k) (hβ₂ : β₂ ≤ k - 1) (hτ₀ : 0 ≤ τ) (hτk : τ ≤ (k : ℝ) - 1)
    (hβτ : 0 ≤ (β₂ : ℝ) - τ) :
    2 / (k : ℝ) ≤ 2 * ((k : ℝ) - (β₂ : ℝ)) / ((k : ℝ) - τ) ∧
      2 * ((k : ℝ) - (β₂ : ℝ)) / ((k : ℝ) - τ) ≤ 2 := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hkt_pos : 0 < (k : ℝ) - τ := by linarith
  have hkβ_ge1 : 1 ≤ (k : ℝ) - (β₂ : ℝ) := by
    have : β₂ + 1 ≤ k := by omega
    have h : (β₂ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
    linarith
  constructor
  · rw [div_le_div_iff₀ hk_pos hkt_pos]
    nlinarith
  · rw [div_le_iff₀ hkt_pos]
    linarith

/-- When `β₁ ≤ β₂`, `τ ≤ k - 1`, `k ≥ 2`, and `β₂ - τ < 0`, the uniqueness order bound satisfies
`2 < 2 (k - β₁) / (k + β₂ - β₁ - τ) ≤ 2 k`. -/
theorem order_threshold_neg_bounds {k β₁ β₂ : ℕ} {τ : ℝ}
    (hk : 2 ≤ k) (hβ₁₂ : β₁ ≤ β₂) (hτk : τ ≤ (k : ℝ) - 1)
    (hβτ : (β₂ : ℝ) - τ < 0) :
    2 < 2 * ((k : ℝ) - (β₁ : ℝ)) / ((k : ℝ) + (β₂ : ℝ) - (β₁ : ℝ) - τ) ∧
      2 * ((k : ℝ) - (β₁ : ℝ)) / ((k : ℝ) + (β₂ : ℝ) - (β₁ : ℝ) - τ) ≤ 2 * (k : ℝ) := by
  have hβ12_r : (β₁ : ℝ) ≤ (β₂ : ℝ) := by exact_mod_cast hβ₁₂
  have hden_ge1 : 1 ≤ (k : ℝ) + (β₂ : ℝ) - (β₁ : ℝ) - τ := by linarith
  have hden_pos : 0 < (k : ℝ) + (β₂ : ℝ) - (β₁ : ℝ) - τ := by linarith
  constructor
  · rw [lt_div_iff₀ hden_pos]
    linarith
  · rw [div_le_iff₀ hden_pos]
    have hβ₁_nn : (0 : ℝ) ≤ β₁ := Nat.cast_nonneg β₁
    have hk_pos : (0 : ℝ) < k := by positivity
    nlinarith

/-- When `β₁ ≤ β₂`, `τ ≤ k - 1`, and `β₂ < τ`, the uniqueness order threshold is at most the
existence order threshold `2 (k - β₂) / (k - τ)` of Aldaz--Render (2023). -/
theorem order_threshold_neg_le_existence {k β₁ β₂ : ℕ} {τ : ℝ}
    (hβ₁₂ : β₁ ≤ β₂) (hτk : τ ≤ (k : ℝ) - 1) (hβτ : (β₂ : ℝ) < τ) :
    2 * ((k : ℝ) - (β₁ : ℝ)) / ((k : ℝ) + (β₂ : ℝ) - (β₁ : ℝ) - τ) ≤
      2 * ((k : ℝ) - (β₂ : ℝ)) / ((k : ℝ) - τ) := by
  have hβ12_r : (β₁ : ℝ) ≤ (β₂ : ℝ) := by exact_mod_cast hβ₁₂
  have hkt_pos : 0 < (k : ℝ) - τ := by linarith
  have hden_pos : 0 < (k : ℝ) + (β₂ : ℝ) - (β₁ : ℝ) - τ := by linarith
  rw [div_le_div_iff₀ hden_pos hkt_pos]
  nlinarith

end Papers.arxiv_2403_10419
