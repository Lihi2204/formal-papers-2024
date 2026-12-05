module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.MutualInformation
public import Papers.arxiv_2411_03296.Defs

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kullback–Leibler Divergence, Product Distributions, and Protocol Leaves

This module provides the finite-distribution KL divergence infrastructure, direct-product setup,
and `ProtocolLeaf` representation used in the formalization of the communication direct product
theorem (`thm: direct product`, [BRWY13], `main.tex:1011-1016`) in
*Quantum Communication Advantage in TFNP* (`arXiv:2411.03296`).

## Main definitions

* `Papers.arxiv_2411_03296.klBits`: base-2 Kullback–Leibler divergence on finite PMFs.
* `Papers.arxiv_2411_03296.condDist`: conditioning a finite PMF on a deterministic function value.
* `Papers.arxiv_2411_03296.prodRel`, `Papers.arxiv_2411_03296.pairProdDist`,
  `Papers.arxiv_2411_03296.prodDist`: `n`-fold direct product relation and product input
  distributions.
* `Papers.arxiv_2411_03296.ProtocolLeaf`: finite inductive type of leaves (full transcripts) of a
  deterministic `Cslib.Communication.Protocol`, together with `runLeaf`, `leafOutput`, and
  `swapLeaf`.

## Main results

* `Papers.arxiv_2411_03296.klBits_nonneg`, `Papers.arxiv_2411_03296.dist_le_sqrt_klBits`,
  `Papers.arxiv_2411_03296.klBits_filter_eq`, `Papers.arxiv_2411_03296.klBits_chain_rule`,
  `Papers.arxiv_2411_03296.klBits_prod_right`,
  `Papers.arxiv_2411_03296.klBits_cond_add_mutualInfo`,
  `Papers.arxiv_2411_03296.expected_klBits_cond_eq_condMutualInfo`: core identities and Pinsker
  inequality for `klBits`.
* `Papers.arxiv_2411_03296.ProtocolLeaf.entropy_runLeaf_le_depth`: transcript entropy is bounded
  by protocol depth.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### 1. Base-2 Kullback–Leibler divergence on finite PMFs -/

section KLDivergence

/-- Base-2 Kullback–Leibler divergence `D(p ‖ q) = ∑ a, p(a) * log₂(p(a) / q(a))` on finite
PMFs. -/
@[expose] def klBits {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  (∑ a : α, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / Real.log 2

theorem klBits_eq {α : Type*} [Fintype α] (p q : PMF α) :
    klBits p q = (∑ a : α, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / Real.log 2 :=
  rfl

theorem klBits_nonneg {α : Type*} [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    0 ≤ klBits p q :=
  div_nonneg (PMF.sum_mul_log_div_nonneg h) (Real.log_pos (by norm_num)).le

theorem klBits_self {α : Type*} [Fintype α] (p : PMF α) : klBits p p = 0 := by
  unfold klBits
  have h0 : ∀ a : α, (p a).toReal * Real.log ((p a).toReal / (p a).toReal) = 0 := fun a => by
    by_cases ha : (p a).toReal = 0
    · simp [ha]
    · rw [div_self ha, Real.log_one, mul_zero]
  rw [Finset.sum_eq_zero fun a _ => h0 a, zero_div]

/-- `klBits` is invariant under pushing both PMFs forward along an equivalence. -/
theorem klBits_map_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p q : PMF α) :
    klBits (p.map e) (q.map e) = klBits p q := by
  unfold klBits
  congr 1
  rw [← Fintype.sum_equiv e _ _ (fun a => ?_)]
  have hm : ∀ (r : PMF α), (r.map e) (e a) = r a := fun r => by
    classical
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single a]
    · simp
    · intro a' _ hne
      have : e a ≠ e a' := fun h => hne (e.injective h).symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hm p, hm q]

/-- Base-2 Pinsker inequality: `dist p q ≤ √((ln 2 / 2) * klBits p q)`. -/
theorem dist_le_sqrt_klBits {α : Type*} [Fintype α] {p q : PMF α} (h : p.support ⊆ q.support) :
    dist p q ≤ Real.sqrt (Real.log 2 / 2 * klBits p q) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpin := PMF.two_mul_dist_sq_le_sum_mul_log_div h
  have hkl : Real.log 2 / 2 * klBits p q =
      (∑ a : α, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / 2 := by
    unfold klBits
    field_simp
  rw [hkl]
  have hsq : dist p q ^ 2 ≤
      (∑ a : α, (p a).toReal * Real.log ((p a).toReal / (q a).toReal)) / 2 := by
    linarith
  calc dist p q = Real.sqrt (dist p q ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hsq

/-- Conditioning a PMF `μ` on an event `W` incurs KL divergence `-log₂ μ(W)`. -/
theorem klBits_filter_eq {α : Type*} [Fintype α] (μ : PMF α) (W : Set α)
    (hW : ∃ a ∈ W, a ∈ μ.support) :
    klBits (μ.filter W hW) μ = -Real.logb 2 (μ.toOuterMeasure W).toReal := by
  classical
  have hpos : 0 < (μ.toOuterMeasure W).toReal := by
    obtain ⟨a, haW, haμ⟩ := hW
    have hle : μ a ≤ μ.toOuterMeasure W := by
      have h1 : μ.toOuterMeasure {a} ≤ μ.toOuterMeasure W :=
        MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr haW)
      simpa [PMF.toOuterMeasure_apply_singleton] using h1
    have hne : μ a ≠ 0 := (PMF.mem_support_iff _ _).mp haμ
    have hpos_a : 0 < (μ a).toReal := ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)
    exact lt_of_lt_of_le hpos_a
      (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hle)
  have hsum :
      ∑ a : α, ((μ.filter W hW) a).toReal *
          Real.log (((μ.filter W hW) a).toReal / (μ a).toReal) =
        -Real.log (μ.toOuterMeasure W).toReal := by
    have hterm : ∀ a : α,
        ((μ.filter W hW) a).toReal *
          Real.log (((μ.filter W hW) a).toReal / (μ a).toReal) =
        ((μ.filter W hW) a).toReal * (-Real.log (μ.toOuterMeasure W).toReal) := by
      intro a
      by_cases ha : a ∈ (μ.filter W hW).support
      · have hfilt : (μ.filter W hW) a = μ a / μ.toOuterMeasure W := by
          have haW : a ∈ W := by
            rw [PMF.mem_support_iff, PMF.filter_apply] at ha
            by_contra hnW
            simp [hnW] at ha
          rw [PMF.filter_apply, Set.indicator_of_mem haW, PMF.toOuterMeasure_apply, div_eq_mul_inv]
        have haμ : μ a ≠ 0 := by
          rw [PMF.mem_support_iff, hfilt] at ha
          intro h0; simp [h0] at ha
        have ha_pos : 0 < (μ a).toReal := ENNReal.toReal_pos haμ (PMF.apply_ne_top _ _)
        have hdiv : ((μ.filter W hW) a).toReal / (μ a).toReal =
            ((μ.toOuterMeasure W).toReal)⁻¹ := by
          rw [hfilt, ENNReal.toReal_div]
          field_simp
        rw [hdiv, Real.log_inv]
      · have h0 : (μ.filter W hW) a = 0 := (PMF.apply_eq_zero_iff _ _).mpr ha
        simp [h0]
    simp_rw [hterm, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
  unfold klBits
  rw [hsum, Real.logb, neg_div]

theorem klBits_support_filter_subset {α : Type*} (μ : PMF α) (W : Set α)
    (hW : ∃ a ∈ W, a ∈ μ.support) :
    (μ.filter W hW).support ⊆ μ.support := by
  intro a ha
  rw [PMF.mem_support_iff] at ha ⊢
  rw [PMF.filter_apply] at ha
  intro h0
  simp [h0] at ha

/-- Chain rule for `klBits` on `α × β`:
`D(p ‖ q) = D(p₁ ‖ q₁) + ∑ a, p₁(a) * D(p_{2|a} ‖ q_{2|a})`. -/
theorem klBits_chain_rule {α β : Type*} [Fintype α] [Fintype β] {p q : PMF (α × β)}
    (h : p.support ⊆ q.support) :
    klBits p q = klBits (p.map Prod.fst) (q.map Prod.fst) +
      ∑ a : α, ((p.map Prod.fst) a).toReal *
        klBits (conditionalSnd p a) (conditionalSnd q a) := by
  unfold klBits
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← add_div]
  congr 1
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ a : α,
      ∑ b : β, (p (a, b)).toReal * Real.log ((p (a, b)).toReal / (q (a, b)).toReal) =
        ((p.map Prod.fst) a).toReal *
          Real.log (((p.map Prod.fst) a).toReal / ((q.map Prod.fst) a).toReal) +
        ((p.map Prod.fst) a).toReal *
          ∑ b : β, (conditionalSnd p a b).toReal *
            Real.log ((conditionalSnd p a b).toReal / (conditionalSnd q a b).toReal) := by
    intro a
    by_cases hap : a ∈ (p.map Prod.fst).support
    · have haq : a ∈ (q.map Prod.fst).support := by
        rw [PMF.mem_support_map_iff] at hap ⊢
        obtain ⟨ab, hab, rfl⟩ := hap
        exact ⟨ab, h hab, rfl⟩
      have hp1 : 0 < ((p.map Prod.fst) a).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hap) (PMF.apply_ne_top _ _)
      have hq1 : 0 < ((q.map Prod.fst) a).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp haq) (PMF.apply_ne_top _ _)
      have hterm : ∀ b : β,
          (p (a, b)).toReal * Real.log ((p (a, b)).toReal / (q (a, b)).toReal) =
            ((p.map Prod.fst) a).toReal * (conditionalSnd p a b).toReal *
              Real.log (((p.map Prod.fst) a).toReal / ((q.map Prod.fst) a).toReal) +
            ((p.map Prod.fst) a).toReal * ((conditionalSnd p a b).toReal *
              Real.log ((conditionalSnd p a b).toReal / (conditionalSnd q a b).toReal)) := by
        intro b
        by_cases hab : (a, b) ∈ p.support
        · have habq : (a, b) ∈ q.support := h hab
          have hpab : (p (a, b)).toReal =
              ((p.map Prod.fst) a).toReal * (conditionalSnd p a b).toReal := by
            rw [← PMF.marginal_mul_conditionalSnd p a b, ENNReal.toReal_mul]
          have hqab : (q (a, b)).toReal =
              ((q.map Prod.fst) a).toReal * (conditionalSnd q a b).toReal := by
            rw [← PMF.marginal_mul_conditionalSnd q a b, ENNReal.toReal_mul]
          have hcp : 0 < (conditionalSnd p a b).toReal :=
            ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp
              ((PMF.mem_support_conditionalSnd_iff p a hap b).mpr hab)) (PMF.apply_ne_top _ _)
          have hcq : 0 < (conditionalSnd q a b).toReal :=
            ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp
              ((PMF.mem_support_conditionalSnd_iff q a haq b).mpr habq)) (PMF.apply_ne_top _ _)
          rw [hpab, hqab, mul_div_mul_comm,
            Real.log_mul (div_pos hp1 hq1).ne' (div_pos hcp hcq).ne']
          ring
        · have hp0 : p (a, b) = 0 := (PMF.apply_eq_zero_iff _ _).mpr hab
          have hc0 : conditionalSnd p a b = 0 := by
            rw [PMF.apply_eq_zero_iff, PMF.mem_support_conditionalSnd_iff p a hap b]
            exact hab
          simp [hp0, hc0]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      have h1 : ∑ b : β, ((p.map Prod.fst) a).toReal * (conditionalSnd p a b).toReal *
          Real.log (((p.map Prod.fst) a).toReal / ((q.map Prod.fst) a).toReal) =
        ((p.map Prod.fst) a).toReal * (∑ b : β, (conditionalSnd p a b).toReal) *
          Real.log (((p.map Prod.fst) a).toReal / ((q.map Prod.fst) a).toReal) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [h1, PMF.sum_toReal, mul_one]
    · have hp1 : (p.map Prod.fst) a = 0 := (PMF.apply_eq_zero_iff _ _).mpr hap
      have hp0 : ∀ b : β, p (a, b) = 0 := fun b =>
        le_antisymm ((PMF.apply_le_map_fst p a b).trans_eq hp1) zero_le
      simp [hp1, hp0]
  simp_rw [hsplit, Finset.sum_add_distrib]

/-- Exact identity `D(p ‖ q₁ × q₂) = D(p₁ ‖ q₁) + D(p₂ ‖ q₂) + I(p)` for a product reference
distribution `q₁ × q₂`. -/
theorem klBits_prod_right {α β : Type*} [Fintype α] [Fintype β] (p : PMF (α × β))
    (q₁ : PMF α) (q₂ : PMF β)
    (h : p.support ⊆ (q₁.bind fun a => q₂.map (a, ·)).support) :
    klBits p (q₁.bind fun a => q₂.map (a, ·)) =
      klBits (p.map Prod.fst) q₁ + klBits (p.map Prod.snd) q₂ + mutualInfo p := by
  classical
  set q := q₁.bind fun a => q₂.map (a, ·)
  have hq_apply : ∀ a b, q (a, b) = q₁ a * q₂ b := fun a b => by
    simp only [q, PMF.bind_apply, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        have : (a, b) ≠ (a, b') := fun h => hb' (congrArg Prod.snd h).symm
        simp [this]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    · intro a' _ ha'
      have h0 : ∀ b', (a, b) ≠ (a', b') := fun b' h => ha' (congrArg Prod.fst h).symm
      simp [h0]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  have hMI_eq :
      mutualInfo p =
        (∑ ab : α × β, (p ab).toReal *
          Real.log ((p ab).toReal / (((p.map Prod.fst) ab.1).toReal *
            ((p.map Prod.snd) ab.2).toReal))) / Real.log 2 := by
    have hm := PMF.mutualInfo_map p Prod.fst Prod.snd
    have hmap_id : (p.map fun ω => (ω.1, ω.2)) = p := PMF.map_id p
    rw [hmap_id] at hm
    rw [hm]
    have hent_fst : entropy (p.map Prod.fst) =
        -(∑ x : α, ((p.map Prod.fst) x).toReal * Real.log ((p.map Prod.fst) x).toReal) /
          Real.log 2 := by
      rw [PMF.entropy_eq_sum_surprisal, ← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold PMF.surprisal; simp only [Real.logb]; ring
    have hent_snd : entropy (p.map Prod.snd) =
        -(∑ x : β, ((p.map Prod.snd) x).toReal * Real.log ((p.map Prod.snd) x).toReal) /
          Real.log 2 := by
      rw [PMF.entropy_eq_sum_surprisal, ← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold PMF.surprisal; simp only [Real.logb]; ring
    have hent_p : entropy p =
        -(∑ x : α × β, (p x).toReal * Real.log (p x).toReal) / Real.log 2 := by
      rw [PMF.entropy_eq_sum_surprisal, ← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold PMF.surprisal; simp only [Real.logb]; ring
    rw [hent_fst, hent_snd, hent_p]
    have hmarg1 :
        ∑ a : α, ((p.map Prod.fst) a).toReal * Real.log ((p.map Prod.fst) a).toReal =
          ∑ ab : α × β, (p ab).toReal * Real.log ((p.map Prod.fst) ab.1).toReal := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [← Finset.sum_mul, PMF.map_fst_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
    have hmarg2 :
        ∑ b : β, ((p.map Prod.snd) b).toReal * Real.log ((p.map Prod.snd) b).toReal =
          ∑ ab : α × β, (p ab).toReal * Real.log ((p.map Prod.snd) ab.2).toReal := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [← Finset.sum_mul]
      congr 1
      have h2 : (p.map Prod.snd) b = ∑ a : α, p (a, b) := by
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm,
          Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro hb; exact absurd (Finset.mem_univ _) hb
      rw [h2, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
    rw [hmarg1, hmarg2]
    have hcomb :
        -(∑ ab : α × β, (p ab).toReal * Real.log ((p.map Prod.fst) ab.1).toReal) / Real.log 2 +
        -(∑ ab : α × β, (p ab).toReal * Real.log ((p.map Prod.snd) ab.2).toReal) / Real.log 2 -
        -(∑ ab : α × β, (p ab).toReal * Real.log (p ab).toReal) / Real.log 2 =
        (∑ ab : α × β, (p ab).toReal *
          (Real.log (p ab).toReal -
            (Real.log ((p.map Prod.fst) ab.1).toReal + Real.log ((p.map Prod.snd) ab.2).toReal))) /
          Real.log 2 := by
      rw [← add_div, ← sub_div]
      congr 1
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    rw [hcomb]
    congr 1
    refine Finset.sum_congr rfl fun ab _ => ?_
    by_cases hab : ab ∈ p.support
    · have hp_pos : 0 < (p ab).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hab) (PMF.apply_ne_top _ _)
      have hp1_pos : 0 < ((p.map Prod.fst) ab.1).toReal :=
        lt_of_lt_of_le hp_pos
          (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (PMF.apply_le_map_fst p ab.1 ab.2))
      have hp2_pos : 0 < ((p.map Prod.snd) ab.2).toReal := by
        have hle : p ab ≤ (p.map Prod.snd) ab.2 := by
          rw [PMF.map_apply]
          exact le_trans (by simp) (le_tsum (f := fun x => if ab.2 = x.2 then p x else 0) ab)
        exact lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle)
      rw [Real.log_div hp_pos.ne' (mul_pos hp1_pos hp2_pos).ne',
        Real.log_mul hp1_pos.ne' hp2_pos.ne']
    · have hp0 : p ab = 0 := (PMF.apply_eq_zero_iff _ _).mpr hab
      simp [hp0]
  rw [hMI_eq]
  unfold klBits
  rw [← add_div, ← add_div]
  congr 1
  have h1 :
      ∑ a : α, ((p.map Prod.fst) a).toReal *
          Real.log (((p.map Prod.fst) a).toReal / (q₁ a).toReal) =
        ∑ ab : α × β, (p ab).toReal *
          Real.log (((p.map Prod.fst) ab.1).toReal / (q₁ ab.1).toReal) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [← Finset.sum_mul, PMF.map_fst_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  have h2 :
      ∑ b : β, ((p.map Prod.snd) b).toReal *
          Real.log (((p.map Prod.snd) b).toReal / (q₂ b).toReal) =
        ∑ ab : α × β, (p ab).toReal *
          Real.log (((p.map Prod.snd) ab.2).toReal / (q₂ ab.2).toReal) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    rw [← Finset.sum_mul]
    congr 1
    have hsnd : (p.map Prod.snd) b = ∑ a : α, p (a, b) := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_comm,
        Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro hb; exact absurd (Finset.mem_univ _) hb
    rw [hsnd, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
  by_cases hab : (a, b) ∈ p.support
  · have hqab : (a, b) ∈ q.support := h hab
    have hp_pos : 0 < (p (a, b)).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hab) (PMF.apply_ne_top _ _)
    have hq_pos : 0 < (q (a, b)).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hqab) (PMF.apply_ne_top _ _)
    have hqmul : (q (a, b)).toReal = (q₁ a).toReal * (q₂ b).toReal := by
      rw [hq_apply a b, ENNReal.toReal_mul]
    have hq1_pos : 0 < (q₁ a).toReal := by
      rw [hqmul] at hq_pos
      by_contra h0
      have h0' : (q₁ a).toReal = 0 := le_antisymm (not_lt.mp h0) ENNReal.toReal_nonneg
      rw [h0', zero_mul] at hq_pos
      exact lt_irrefl _ hq_pos
    have hq2_pos : 0 < (q₂ b).toReal := by
      rw [hqmul] at hq_pos
      by_contra h0
      have h0' : (q₂ b).toReal = 0 := le_antisymm (not_lt.mp h0) ENNReal.toReal_nonneg
      rw [h0', mul_zero] at hq_pos
      exact lt_irrefl _ hq_pos
    have hp1_pos : 0 < ((p.map Prod.fst) a).toReal :=
      lt_of_lt_of_le hp_pos
        (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (PMF.apply_le_map_fst p a b))
    have hp2_pos : 0 < ((p.map Prod.snd) b).toReal := by
      have hle : p (a, b) ≤ (p.map Prod.snd) b := by
        rw [PMF.map_apply]
        exact le_trans (by simp) (le_tsum (f := fun x => if b = x.2 then p x else 0) (a, b))
      exact lt_of_lt_of_le hp_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle)
    rw [hqmul, Real.log_div hp_pos.ne' (mul_pos hq1_pos hq2_pos).ne',
      Real.log_mul hq1_pos.ne' hq2_pos.ne',
      Real.log_div hp1_pos.ne' hq1_pos.ne',
      Real.log_div hp2_pos.ne' hq2_pos.ne',
      Real.log_div hp_pos.ne' (mul_pos hp1_pos hp2_pos).ne',
      Real.log_mul hp1_pos.ne' hp2_pos.ne']
    ring
  · have hp0 : p (a, b) = 0 := (PMF.apply_eq_zero_iff _ _).mpr hab
    simp [hp0]

/-- Conditioning a PMF `D` on `f ω = c`. -/
@[expose] def condDist {Ω β : Type*} (D : PMF Ω) (f : Ω → β) (c : β) : PMF Ω :=
  conditionalSnd (D.map fun ω => (f ω, ω)) c

theorem condDist_eq_conditionalSnd {Ω β : Type*} (D : PMF Ω) (f : Ω → β) (c : β) :
    condDist D f c = conditionalSnd (D.map fun ω => (f ω, ω)) c := rfl

theorem condDist_support_subset {Ω β : Type*}
    (D : PMF Ω) (f : Ω → β) {c : β} (hc : c ∈ (D.map f).support) :
    (condDist D f c).support ⊆ D.support := by
  classical
  intro ω hω
  rw [PMF.mem_support_iff, condDist,
    PMF.conditionalSnd_map_prodMk_apply D f ((PMF.mem_support_iff _ _).mp hc) ω] at hω
  rw [PMF.mem_support_iff]
  intro h0
  simp [h0] at hω

theorem condDist_map_eq_conditionalSnd {Ω α β : Type*} [Finite Ω]
    (D : PMF Ω) (f : Ω → β) (g : Ω → α) {c : β} (hc : c ∈ (D.map f).support) :
    (condDist D f c).map g = conditionalSnd (D.map fun ω => (f ω, g ω)) c := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  have hfst : ((D.map fun ω => (f ω, g ω)).map Prod.fst) = D.map f := by
    rw [PMF.map_comp]; rfl
  have hc' : c ∈ ((D.map fun ω => (f ω, g ω)).map Prod.fst).support := by rwa [hfst]
  have hcf : D.map f c ≠ 0 := (PMF.mem_support_iff _ _).mp hc
  ext a
  rw [PMF.map_apply, PMF.conditionalSnd_apply _ c hc', hfst, tsum_fintype]
  have hsum : ∑ ω : Ω, (if a = g ω then condDist D f c ω else 0) =
      (∑ ω : Ω, if f ω = c ∧ g ω = a then D ω else 0) / D.map f c := by
    rw [ENNReal.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    unfold condDist
    rw [PMF.conditionalSnd_map_prodMk_apply D f hcf ω]
    by_cases h1 : a = g ω <;> by_cases h2 : f ω = c <;> simp [h1, h2, eq_comm]
  rw [hsum]
  congr 1
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h1 : f ω = c <;> by_cases h2 : g ω = a
  · simp [h1, h2]
  · simp [h1, h2, Prod.mk.injEq, Ne.symm]
  · simp [h1, h2, Prod.mk.injEq, Ne.symm]
  · simp [h1, h2, Prod.mk.injEq, Ne.symm]

/-- Outside the marginal support, `conditionalSnd` defaults to the second marginal. -/
theorem conditionalSnd_of_notMem_support {α β : Type*} (J : PMF (α × β)) {a : α}
    (ha : a ∉ (J.map Prod.fst).support) :
    conditionalSnd J a = J.map Prod.snd := by
  have ha' : a ∉ (J.bind fun pair => PMF.pure pair.1).support := ha
  simp only [conditionalSnd, ha', ↓reduceDIte]

theorem condDist_map_equiv {Ω₁ Ω₂ β : Type*}
    (e : Ω₁ ≃ Ω₂) (D : PMF Ω₁) (f : Ω₂ → β) (c : β) :
    condDist (D.map e) f c = (condDist D (f ∘ e) c).map e := by
  classical
  by_cases hc : c ∈ (D.map (f ∘ e)).support
  · have hc' : c ∈ ((D.map e).map f).support := by rwa [PMF.map_comp]
    ext ω₂
    unfold condDist
    rw [PMF.conditionalSnd_map_prodMk_apply _ _ ((PMF.mem_support_iff _ _).mp hc') ω₂]
    conv_rhs => rw [PMF.map_apply, tsum_eq_single (e.symm ω₂) (fun ω₁ hne => by
      have : ω₂ ≠ e ω₁ := fun h => hne (by rw [h, Equiv.symm_apply_apply])
      simp [this])]
    simp only [Equiv.apply_symm_apply, ↓reduceIte]
    rw [PMF.conditionalSnd_map_prodMk_apply D (f ∘ e)
      ((PMF.mem_support_iff _ _).mp hc) (e.symm ω₂)]
    have h1 : (D.map e) ω₂ = D (e.symm ω₂) := by
      rw [PMF.map_apply, tsum_eq_single (e.symm ω₂)]
      · simp
      · intro ω₁ hne
        have : ω₂ ≠ e ω₁ := fun h => hne (by rw [h, Equiv.symm_apply_apply])
        simp [this]
    have h2 : ((D.map e).map f) c = (D.map (f ∘ e)) c := by rw [PMF.map_comp]
    simp [h1, h2]
  · have hc1 : c ∉ (((D.map e).map fun ω => (f ω, ω)).map Prod.fst).support := by
      rw [PMF.map_comp, PMF.map_comp]; exact hc
    have hc2 : c ∉ ((D.map fun ω => ((f ∘ e) ω, ω)).map Prod.fst).support := by
      rw [PMF.map_comp]; exact hc
    unfold condDist
    rw [conditionalSnd_of_notMem_support _ hc1, conditionalSnd_of_notMem_support _ hc2]
    simp only [PMF.map_comp]
    rfl

theorem klBits_cond_add_mutualInfo {Ω α β γ : Type*} [Finite Ω] [Fintype α] [Fintype β]
    [Fintype γ] (D : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ)
    (μA : PMF α) (hsupp : (D.map A).support ⊆ μA.support) :
    ∑ bc : β × γ, ((D.map fun ω => (B ω, C ω)) bc).toReal *
        klBits ((condDist D (fun ω => (B ω, C ω)) bc).map A) μA =
      (∑ b : β, ((D.map B) b).toReal * klBits ((condDist D B b).map A) μA) +
        condMutualInfo (D.map fun ω => (B ω, A ω, C ω)) := by
  classical
  let pBC := D.map fun ω => ((B ω, C ω), A ω)
  let qBC := (D.map fun ω => (B ω, C ω)).bind fun bc => μA.map (bc, ·)
  let pB := D.map fun ω => (B ω, A ω)
  let qB := (D.map B).bind fun b => μA.map (b, ·)
  have hsuppBC : pBC.support ⊆ qBC.support := by
    intro ⟨bc, a⟩ hmem
    rw [PMF.mem_support_map_iff] at hmem
    obtain ⟨ω, hω, hEq⟩ := hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    rw [PMF.mem_support_bind_iff]
    refine ⟨(B ω, C ω), (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, rfl⟩, ?_⟩
    rw [PMF.mem_support_map_iff]
    exact ⟨A ω, hsupp ((PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, rfl⟩), rfl⟩
  have hsuppB : pB.support ⊆ qB.support := by
    intro ⟨b, a⟩ hmem
    rw [PMF.mem_support_map_iff] at hmem
    obtain ⟨ω, hω, hEq⟩ := hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    rw [PMF.mem_support_bind_iff]
    refine ⟨B ω, (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, rfl⟩, ?_⟩
    rw [PMF.mem_support_map_iff]
    exact ⟨A ω, hsupp ((PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, rfl⟩), rfl⟩
  have h1 := klBits_chain_rule hsuppBC
  have h2 := klBits_prod_right pBC (D.map fun ω => (B ω, C ω)) μA hsuppBC
  have h3 := klBits_chain_rule hsuppB
  have h4 := klBits_prod_right pB (D.map B) μA hsuppB
  have hpBC_fst : pBC.map Prod.fst = D.map fun ω => (B ω, C ω) := by rw [PMF.map_comp]; rfl
  have hpBC_snd : pBC.map Prod.snd = D.map A := by rw [PMF.map_comp]; rfl
  have hqBC_fst : qBC.map Prod.fst = D.map fun ω => (B ω, C ω) := by
    simp only [qBC, PMF.map_bind, PMF.map_comp, Function.comp_def]
    change (D.map fun ω => (B ω, C ω)).bind (fun a => μA.map (Function.const _ a)) = _
    simp only [PMF.map_const, PMF.bind_pure]
  have hpB_fst : pB.map Prod.fst = D.map B := by rw [PMF.map_comp]; rfl
  have hpB_snd : pB.map Prod.snd = D.map A := by rw [PMF.map_comp]; rfl
  have hqB_fst : qB.map Prod.fst = D.map B := by
    simp only [qB, PMF.map_bind, PMF.map_comp, Function.comp_def]
    change (D.map B).bind (fun a => μA.map (Function.const _ a)) = _
    simp only [PMF.map_const, PMF.bind_pure]
  have hsumBC :
      ∑ bc : β × γ, ((pBC.map Prod.fst) bc).toReal *
          klBits (conditionalSnd pBC bc) (conditionalSnd qBC bc) =
        ∑ bc : β × γ, ((D.map fun ω => (B ω, C ω)) bc).toReal *
          klBits ((condDist D (fun ω => (B ω, C ω)) bc).map A) μA := by
    refine Finset.sum_congr rfl fun bc _ => ?_
    rw [hpBC_fst]
    by_cases hbc : bc ∈ (D.map fun ω => (B ω, C ω)).support
    · rw [condDist_map_eq_conditionalSnd D (fun ω => (B ω, C ω)) A hbc,
        PMF.conditionalSnd_bind_pair _ _ bc hbc]
    · have h0 : (D.map fun ω => (B ω, C ω)) bc = 0 := (PMF.apply_eq_zero_iff _ _).mpr hbc
      simp [h0]
  have hsumB :
      ∑ b : β, ((pB.map Prod.fst) b).toReal *
          klBits (conditionalSnd pB b) (conditionalSnd qB b) =
        ∑ b : β, ((D.map B) b).toReal * klBits ((condDist D B b).map A) μA := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hpB_fst]
    by_cases hb : b ∈ (D.map B).support
    · rw [condDist_map_eq_conditionalSnd D B A hb, PMF.conditionalSnd_bind_pair _ _ b hb]
    · have h0 : (D.map B) b = 0 := (PMF.apply_eq_zero_iff _ _).mpr hb
      simp [h0]
  rw [hsumBC] at h1
  rw [hsumB] at h3
  rw [hpBC_fst, hqBC_fst, klBits_self, zero_add] at h1
  rw [hpBC_fst, hpBC_snd, klBits_self, zero_add] at h2
  rw [hpB_fst, hqB_fst, klBits_self, zero_add] at h3
  rw [hpB_fst, hpB_snd, klBits_self, zero_add] at h4
  have hchain :
      mutualInfo pBC = mutualInfo pB + condMutualInfo (D.map fun ω => (B ω, A ω, C ω)) := by
    have hcr := PMF.mutualInfo_map_prodMk_eq_add D B C A
    have hsym : condMutualInfo (D.map fun ω => (B ω, C ω, A ω)) =
        condMutualInfo (D.map fun ω => (B ω, A ω, C ω)) := by
      rw [PMF.condMutualInfo_map, PMF.condMutualInfo_map]
      have h3eq : entropy (D.map fun ω => (B ω, C ω, A ω)) =
          entropy (D.map fun ω => (B ω, A ω, C ω)) :=
        PMF.entropy_map_eq_of_comp D (e := fun t : β × α × γ => (t.1, t.2.2, t.2.1))
          (fun ⟨b₁, a₁, c₁⟩ ⟨b₂, a₂, c₂⟩ h => by
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1))
          (fun _ _ => rfl)
      linarith
    rw [← hsym]
    exact hcr
  linarith [h1, h2, h3, h4, hchain]

/-- Exact expected conditional KL identity:
`E_{(b, c)}[ D(D(A | b, c) ‖ D(A | b)) ] = I_D(C; A | B)`. -/
theorem expected_klBits_cond_eq_condMutualInfo {Ω α β γ : Type*} [Finite Ω] [Fintype α]
    [Nonempty α] [Fintype β] [Fintype γ]
    (D : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    ∑ bc : β × γ, ((D.map fun ω => (B ω, C ω)) bc).toReal *
        klBits ((condDist D (fun ω => (B ω, C ω)) bc).map A) ((condDist D B bc.1).map A) =
      condMutualInfo (D.map fun ω => (B ω, C ω, A ω)) := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  set μA := PMF.uniformOfFintype α
  have hsupp : (D.map A).support ⊆ μA.support := fun a _ => by simp [μA]
  have h1 := klBits_cond_add_mutualInfo D A B C μA hsupp
  have hkl_diff : ∀ bc : β × γ, bc ∈ (D.map fun ω => (B ω, C ω)).support →
      klBits ((condDist D (fun ω => (B ω, C ω)) bc).map A) μA -
      klBits ((condDist D (fun ω => (B ω, C ω)) bc).map A) ((condDist D B bc.1).map A) =
      (∑ a : α, (((condDist D (fun ω => (B ω, C ω)) bc).map A) a).toReal *
        Real.log ((((condDist D B bc.1).map A) a).toReal / (μA a).toReal)) / Real.log 2 := by
    intro bc hbc
    unfold klBits
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    set p1 := (condDist D (fun ω => (B ω, C ω)) bc).map A
    set q1 := (condDist D B bc.1).map A
    by_cases ha : a ∈ p1.support
    · have hp_pos : 0 < (p1 a).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ha) (PMF.apply_ne_top _ _)
      have hq_pos : 0 < (q1 a).toReal := by
        rw [_root_.PMF.mem_support_map_iff] at ha
        obtain ⟨ω, hω, rfl⟩ := ha
        have hcf := (PMF.mem_support_iff _ _).mp hbc
        rw [PMF.mem_support_iff, condDist, PMF.conditionalSnd_map_prodMk_apply _ _ hcf] at hω
        have hω_eq : (B ω, C ω) = bc := by by_contra hne; simp [hne] at hω
        have hω_supp : ω ∈ D.support := by
          rw [PMF.mem_support_iff]; intro h0; simp [hω_eq, h0] at hω
        have hb_eq : B ω = bc.1 := congrArg Prod.fst hω_eq
        have hb_supp : bc.1 ∈ (D.map B).support :=
          (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω_supp, hb_eq⟩
        have hmemq : A ω ∈ q1.support := by
          rw [PMF.mem_support_map_iff]
          refine ⟨ω, ?_, rfl⟩
          rw [PMF.mem_support_iff, condDist,
            PMF.conditionalSnd_map_prodMk_apply _ _ ((PMF.mem_support_iff _ _).mp hb_supp)]
          simp only [hb_eq, ↓reduceIte]
          exact ENNReal.div_ne_zero.mpr
            ⟨(PMF.mem_support_iff _ _).mp hω_supp, PMF.apply_ne_top _ _⟩
        exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hmemq) (PMF.apply_ne_top _ _)
      have hu_pos : 0 < (μA a).toReal := by
        simp [μA, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_pos]
      rw [Real.log_div hp_pos.ne' hu_pos.ne', Real.log_div hp_pos.ne' hq_pos.ne',
        Real.log_div hq_pos.ne' hu_pos.ne']
      ring
    · have h0 : p1 a = 0 := (PMF.apply_eq_zero_iff _ _).mpr ha
      simp [h0]
  have hcollapse :
      ∑ bc : β × γ, ((D.map fun ω => (B ω, C ω)) bc).toReal *
        (klBits ((condDist D (fun ω => (B ω, C ω)) bc).map A) μA -
        klBits ((condDist D (fun ω => (B ω, C ω)) bc).map A) ((condDist D B bc.1).map A)) =
      ∑ b : β, ((D.map B) b).toReal * klBits ((condDist D B b).map A) μA := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hbc_sum :
        ∑ c : γ, ((D.map fun ω => (B ω, C ω)) (b, c)).toReal *
          (klBits ((condDist D (fun ω => (B ω, C ω)) (b, c)).map A) μA -
          klBits ((condDist D (fun ω => (B ω, C ω)) (b, c)).map A) ((condDist D B b).map A)) =
        (∑ a : α,
          (∑ c : γ, ((D.map fun ω => (B ω, C ω)) (b, c)).toReal *
            (((condDist D (fun ω => (B ω, C ω)) (b, c)).map A) a).toReal) *
            Real.log ((((condDist D B b).map A) a).toReal / (μA a).toReal)) / Real.log 2 := by
      have h1' :
          ∑ c : γ, ((D.map fun ω => (B ω, C ω)) (b, c)).toReal *
            (klBits ((condDist D (fun ω => (B ω, C ω)) (b, c)).map A) μA -
            klBits ((condDist D (fun ω => (B ω, C ω)) (b, c)).map A) ((condDist D B b).map A)) =
          ∑ c : γ, ((D.map fun ω => (B ω, C ω)) (b, c)).toReal *
            ((∑ a : α, (((condDist D (fun ω => (B ω, C ω)) (b, c)).map A) a).toReal *
              Real.log ((((condDist D B b).map A) a).toReal / (μA a).toReal)) / Real.log 2) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hbc : (b, c) ∈ (D.map fun ω => (B ω, C ω)).support
        · rw [hkl_diff (b, c) hbc]
        · have h0 : (D.map fun ω => (B ω, C ω)) (b, c) = 0 := (PMF.apply_eq_zero_iff _ _).mpr hbc
          simp [h0]
      rw [h1']
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hbc_sum]
    unfold klBits
    rw [← mul_div_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc]
    congr 1
    have hmarg :
        ∑ c : γ, (D.map fun ω => (B ω, C ω)) (b, c) *
          ((condDist D (fun ω => (B ω, C ω)) (b, c)).map A) a =
        (D.map B) b * ((condDist D B b).map A) a := by
      have hL1 : ∀ c : γ,
          (D.map fun ω => (B ω, C ω)) (b, c) *
            ((condDist D (fun ω => (B ω, C ω)) (b, c)).map A) a =
          (D.map fun ω => ((B ω, C ω), A ω)) ((b, c), a) := by
        intro c
        by_cases hbc : (b, c) ∈ (D.map fun ω => (B ω, C ω)).support
        · rw [condDist_map_eq_conditionalSnd D _ _ hbc]
          have hfst : ((D.map fun ω => ((B ω, C ω), A ω)).map Prod.fst) =
              D.map fun ω => (B ω, C ω) := by rw [PMF.map_comp]; rfl
          rw [← hfst, PMF.marginal_mul_conditionalSnd]
        · have h0 : (D.map fun ω => (B ω, C ω)) (b, c) = 0 := (PMF.apply_eq_zero_iff _ _).mpr hbc
          rw [h0, zero_mul]
          symm
          rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
          rintro ⟨ω, hω, hEq⟩
          exact hbc ((PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, (Prod.mk.inj hEq).1⟩)
      have hR1 : (D.map B) b * ((condDist D B b).map A) a = (D.map fun ω => (B ω, A ω)) (b, a) := by
        by_cases hb : b ∈ (D.map B).support
        · rw [condDist_map_eq_conditionalSnd D _ _ hb]
          have hfst : ((D.map fun ω => (B ω, A ω)).map Prod.fst) = D.map B := by
            rw [PMF.map_comp]; rfl
          rw [← hfst, PMF.marginal_mul_conditionalSnd]
        · have h0 : (D.map B) b = 0 := (PMF.apply_eq_zero_iff _ _).mpr hb
          rw [h0, zero_mul]
          symm
          rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
          rintro ⟨ω, hω, hEq⟩
          exact hb ((PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, (Prod.mk.inj hEq).1⟩)
      simp_rw [hL1, hR1, PMF.map_apply, tsum_fintype]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (C ω)]
      · simp [Prod.mk.injEq]
      · intro c _ hc
        have : ((b, c), a) ≠ ((B ω, C ω), A ω) := fun h => hc (congrArg (fun t => t.1.2) h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have htoReal := congrArg ENNReal.toReal hmarg
    rw [ENNReal.toReal_sum (fun c _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)), ENNReal.toReal_mul] at htoReal
    simpa [ENNReal.toReal_mul] using htoReal
  have hsym : condMutualInfo (D.map fun ω => (B ω, A ω, C ω)) =
      condMutualInfo (D.map fun ω => (B ω, C ω, A ω)) := by
    rw [PMF.condMutualInfo_map, PMF.condMutualInfo_map]
    have h3eq : entropy (D.map fun ω => (B ω, A ω, C ω)) =
        entropy (D.map fun ω => (B ω, C ω, A ω)) :=
      PMF.entropy_map_eq_of_comp D (e := fun t : β × γ × α => (t.1, t.2.2, t.2.1))
        (fun ⟨b₁, c₁, a₁⟩ ⟨b₂, c₂, a₂⟩ h => by
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1))
        (fun _ _ => rfl)
    linarith
  simp_rw [mul_sub, Finset.sum_sub_distrib] at hcollapse
  linarith

end KLDivergence

/-! ### 2. Direct product relation, product distributions, and `ProtocolLeaf` -/

section ProductSetup

/-- `n`-fold direct product relation `R^n`: solve `R` on all `n` coordinates simultaneously. -/
@[expose] def prodRel {X Y Z : Type*} (R : X → Y → Z → Prop) (n : ℕ) :
    (Fin n → X) → (Fin n → Y) → (Fin n → Z) → Prop :=
  fun xs ys zs => ∀ j : Fin n, R (xs j) (ys j) (zs j)

/-- Product distribution `μ_X × μ_Y` on a single instance `X × Y`. -/
@[expose] def pairProdDist {X Y : Type*} (μX : PMF X) (μY : PMF Y) : PMF (X × Y) :=
  μX.bind fun x => μY.map (x, ·)

theorem pairProdDist_eq_bind {X Y : Type*} (μX : PMF X) (μY : PMF Y) :
    pairProdDist μX μY = μX.bind fun x => μY.map (x, ·) := rfl

/-- `n`-fold product input distribution `(μ_X × μ_Y)^n` on `(Fin n → X) × (Fin n → Y)`. -/
@[expose] def prodDist {X Y : Type*} [Finite X] [Finite Y] (μX : PMF X) (μY : PMF Y) (n : ℕ) :
    PMF ((Fin n → X) × (Fin n → Y)) :=
  (PMF.pi fun _ : Fin n => μX).bind fun xs => (PMF.pi fun _ : Fin n => μY).map (xs, ·)

theorem prodDist_eq_bind {X Y : Type*} [Finite X] [Finite Y] (μX : PMF X) (μY : PMF Y) (n : ℕ) :
    prodDist μX μY n =
      (PMF.pi fun _ : Fin n => μX).bind fun xs => (PMF.pi fun _ : Fin n => μY).map (xs, ·) := rfl

theorem pairProdDist_apply {X Y : Type*} (μX : PMF X) (μY : PMF Y)
    (x : X) (y : Y) :
    pairProdDist μX μY (x, y) = μX x * μY y := by
  classical
  simp only [pairProdDist, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single x]
  · rw [tsum_eq_single y]
    · simp
    · intro y' hy'
      have : (x, y) ≠ (x, y') := fun h => hy' (congrArg Prod.snd h).symm
      simp [this]
  · intro x' hx'
    have h0 : ∀ y', (x, y) ≠ (x', y') := fun y' h => hx' (congrArg Prod.fst h).symm
    simp [h0]

theorem prodDist_apply {X Y : Type*} [Finite X] [Finite Y] (μX : PMF X) (μY : PMF Y) (n : ℕ)
    (xs : Fin n → X) (ys : Fin n → Y) :
    prodDist μX μY n (xs, ys) = (∏ j : Fin n, μX (xs j)) * (∏ j : Fin n, μY (ys j)) := by
  have h := pairProdDist_apply (PMF.pi fun _ : Fin n => μX) (PMF.pi fun _ : Fin n => μY) xs ys
  simpa [prodDist, pairProdDist, PMF.pi_apply] using h

theorem mem_support_pairProdDist_of_mem_prodDist {X Y : Type*} [Finite X] [Finite Y]
    (μX : PMF X) (μY : PMF Y) {n : ℕ} {ω : (Fin n → X) × (Fin n → Y)}
    (hω : ω ∈ (prodDist μX μY n).support) (j : Fin n) :
    (ω.1 j, ω.2 j) ∈ (pairProdDist μX μY).support := by
  rw [PMF.mem_support_iff, pairProdDist_apply]
  rw [PMF.mem_support_iff, prodDist_apply] at hω
  have hx : μX (ω.1 j) ≠ 0 := by
    intro h0
    apply hω
    have hpx : ∏ i : Fin n, μX (ω.1 i) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
    rw [hpx, zero_mul]
  have hy : μY (ω.2 j) ≠ 0 := by
    intro h0
    apply hω
    have hpy : ∏ i : Fin n, μY (ω.2 i) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
    rw [hpy, mul_zero]
  exact mul_ne_zero hx hy

/-- Finite inductive type of leaves (equivalently full transcripts) of a deterministic
`Cslib.Communication.Protocol`. -/
inductive ProtocolLeaf {X Y Z : Type*} : Protocol X Y Z → Type _
  | here {z : Z} : ProtocolLeaf (.output z)
  | aliceFalse {s : X → Bool} {p₀ p₁ : Protocol X Y Z} :
      ProtocolLeaf p₀ → ProtocolLeaf (.alice s p₀ p₁)
  | aliceTrue {s : X → Bool} {p₀ p₁ : Protocol X Y Z} :
      ProtocolLeaf p₁ → ProtocolLeaf (.alice s p₀ p₁)
  | bobFalse {s : Y → Bool} {p₀ p₁ : Protocol X Y Z} :
      ProtocolLeaf p₀ → ProtocolLeaf (.bob s p₀ p₁)
  | bobTrue {s : Y → Bool} {p₀ p₁ : Protocol X Y Z} :
      ProtocolLeaf p₁ → ProtocolLeaf (.bob s p₀ p₁)

namespace ProtocolLeaf

variable {X Y Z : Type*}

/-- Bijection between `ProtocolLeaf p` and `Fin p.leafCount`. -/
def equivFin : ∀ p : Protocol X Y Z, ProtocolLeaf p ≃ Fin p.leafCount
  | .output _ =>
      { toFun := fun _ => ⟨0, by simp [Protocol.leafCount]⟩
        invFun := fun _ => .here
        left_inv := fun l => by cases l; rfl
        right_inv := fun i => Fin.ext (by
          have h := i.isLt
          simp only [Protocol.leafCount] at h
          dsimp only
          omega) }
  | .alice _ p₀ p₁ =>
      { toFun := fun
          | .aliceFalse l => finSumFinEquiv (Sum.inl (equivFin p₀ l))
          | .aliceTrue l => finSumFinEquiv (Sum.inr (equivFin p₁ l))
        invFun := fun i =>
          match finSumFinEquiv.symm i with
          | Sum.inl i₀ => .aliceFalse ((equivFin p₀).symm i₀)
          | Sum.inr i₁ => .aliceTrue ((equivFin p₁).symm i₁)
        left_inv := fun l => by cases l <;> simp
        right_inv := fun i => by
          dsimp only [Protocol.leafCount] at i ⊢
          cases h : finSumFinEquiv.symm i with
          | inl i₀ =>
            have hi : i = finSumFinEquiv (Sum.inl i₀) := by rw [← h, Equiv.apply_symm_apply]
            dsimp only; simpa using hi.symm
          | inr i₁ =>
            have hi : i = finSumFinEquiv (Sum.inr i₁) := by rw [← h, Equiv.apply_symm_apply]
            dsimp only; simpa using hi.symm }
  | .bob _ p₀ p₁ =>
      { toFun := fun
          | .bobFalse l => finSumFinEquiv (Sum.inl (equivFin p₀ l))
          | .bobTrue l => finSumFinEquiv (Sum.inr (equivFin p₁ l))
        invFun := fun i =>
          match finSumFinEquiv.symm i with
          | Sum.inl i₀ => .bobFalse ((equivFin p₀).symm i₀)
          | Sum.inr i₁ => .bobTrue ((equivFin p₁).symm i₁)
        left_inv := fun l => by cases l <;> simp
        right_inv := fun i => by
          dsimp only [Protocol.leafCount] at i ⊢
          cases h : finSumFinEquiv.symm i with
          | inl i₀ =>
            have hi : i = finSumFinEquiv (Sum.inl i₀) := by rw [← h, Equiv.apply_symm_apply]
            dsimp only; simpa using hi.symm
          | inr i₁ =>
            have hi : i = finSumFinEquiv (Sum.inr i₁) := by rw [← h, Equiv.apply_symm_apply]
            dsimp only; simpa using hi.symm }

instance instFintype (p : Protocol X Y Z) : Fintype (ProtocolLeaf p) :=
  Fintype.ofEquiv (Fin p.leafCount) (equivFin p).symm

instance instDecidableEq (p : Protocol X Y Z) : DecidableEq (ProtocolLeaf p) :=
  (equivFin p).decidableEq

theorem card_eq_leafCount (p : Protocol X Y Z) :
    Fintype.card (ProtocolLeaf p) = p.leafCount := by
  rw [Fintype.card_congr (equivFin p), Fintype.card_fin]

/-- Leaf reached by running `p` on `(x, y)`. -/
@[expose] def runLeaf : ∀ (p : Protocol X Y Z), X → Y → ProtocolLeaf p
  | .output _, _, _ => .here
  | .alice s p₀ p₁, x, y =>
      if s x then .aliceTrue (runLeaf p₁ x y) else .aliceFalse (runLeaf p₀ x y)
  | .bob s p₀ p₁, x, y =>
      if s y then .bobTrue (runLeaf p₁ x y) else .bobFalse (runLeaf p₀ x y)

@[simp]
theorem runLeaf_output (z : Z) (x : X) (y : Y) :
    runLeaf (Protocol.output (X := X) (Y := Y) z) x y = .here := rfl

@[simp]
theorem runLeaf_alice (s : X → Bool) (p₀ p₁ : Protocol X Y Z) (x : X) (y : Y) :
    runLeaf (.alice s p₀ p₁) x y =
      if s x then .aliceTrue (runLeaf p₁ x y) else .aliceFalse (runLeaf p₀ x y) := rfl

@[simp]
theorem runLeaf_bob (s : Y → Bool) (p₀ p₁ : Protocol X Y Z) (x : X) (y : Y) :
    runLeaf (.bob s p₀ p₁) x y =
      if s y then .bobTrue (runLeaf p₁ x y) else .bobFalse (runLeaf p₀ x y) := rfl

/-- Output label stored at a leaf of `p`. -/
@[expose] def leafOutput : ∀ {p : Protocol X Y Z}, ProtocolLeaf p → Z
  | .output z, .here => z
  | .alice _ _ _, .aliceFalse l => leafOutput l
  | .alice _ _ _, .aliceTrue l => leafOutput l
  | .bob _ _ _, .bobFalse l => leafOutput l
  | .bob _ _ _, .bobTrue l => leafOutput l

theorem leafOutput_runLeaf (p : Protocol X Y Z) (x : X) (y : Y) :
    leafOutput (runLeaf p x y) = p.run x y := by
  induction p with
  | output _ => rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    simp only [runLeaf, Protocol.run]
    cases hs : s x
    · simp [leafOutput, ih₀]
    · simp [leafOutput, ih₁]
  | bob s p₀ p₁ ih₀ ih₁ =>
    simp only [runLeaf, Protocol.run]
    cases hs : s y
    · simp [leafOutput, ih₀]
    · simp [leafOutput, ih₁]

/-- Swapping Alice and Bob on a leaf of `p` produces a leaf of `p.swap`. -/
@[expose] def swapLeaf : ∀ {p : Protocol X Y Z}, ProtocolLeaf p → ProtocolLeaf p.swap
  | .output _, .here => .here
  | .alice _ _ _, .aliceFalse l => .bobFalse (swapLeaf l)
  | .alice _ _ _, .aliceTrue l => .bobTrue (swapLeaf l)
  | .bob _ _ _, .bobFalse l => .aliceFalse (swapLeaf l)
  | .bob _ _ _, .bobTrue l => .aliceTrue (swapLeaf l)

/-- Inverse of `swapLeaf`. -/
@[expose] def unswapLeaf : ∀ {p : Protocol X Y Z}, ProtocolLeaf p.swap → ProtocolLeaf p
  | .output _, .here => .here
  | .alice _ _ _, .bobFalse l => .aliceFalse (unswapLeaf l)
  | .alice _ _ _, .bobTrue l => .aliceTrue (unswapLeaf l)
  | .bob _ _ _, .aliceFalse l => .bobFalse (unswapLeaf l)
  | .bob _ _ _, .aliceTrue l => .bobTrue (unswapLeaf l)

theorem swapLeaf_unswapLeaf (p : Protocol X Y Z) (l : ProtocolLeaf p.swap) :
    swapLeaf (unswapLeaf l) = l := by
  induction p with
  | output _ => cases l; rfl
  | alice _ _ _ ih₀ ih₁ =>
    cases l with
    | bobFalse l₀ => exact congrArg ProtocolLeaf.bobFalse (ih₀ l₀)
    | bobTrue l₁ => exact congrArg ProtocolLeaf.bobTrue (ih₁ l₁)
  | bob _ _ _ ih₀ ih₁ =>
    cases l with
    | aliceFalse l₀ => exact congrArg ProtocolLeaf.aliceFalse (ih₀ l₀)
    | aliceTrue l₁ => exact congrArg ProtocolLeaf.aliceTrue (ih₁ l₁)

theorem unswapLeaf_swapLeaf (p : Protocol X Y Z) (l : ProtocolLeaf p) :
    unswapLeaf (swapLeaf l) = l := by
  induction p with
  | output _ => cases l; rfl
  | alice _ _ _ ih₀ ih₁ =>
    cases l with
    | aliceFalse l₀ => exact congrArg ProtocolLeaf.aliceFalse (ih₀ l₀)
    | aliceTrue l₁ => exact congrArg ProtocolLeaf.aliceTrue (ih₁ l₁)
  | bob _ _ _ ih₀ ih₁ =>
    cases l with
    | bobFalse l₀ => exact congrArg ProtocolLeaf.bobFalse (ih₀ l₀)
    | bobTrue l₁ => exact congrArg ProtocolLeaf.bobTrue (ih₁ l₁)

/-- Equivalence between `ProtocolLeaf p` and `ProtocolLeaf p.swap`. -/
@[expose] def swapEquiv (p : Protocol X Y Z) : ProtocolLeaf p ≃ ProtocolLeaf p.swap where
  toFun := swapLeaf
  invFun := unswapLeaf
  left_inv := unswapLeaf_swapLeaf p
  right_inv := swapLeaf_unswapLeaf p

theorem swapLeaf_runLeaf (p : Protocol X Y Z) (x : X) (y : Y) :
    swapLeaf (runLeaf p x y) = runLeaf p.swap y x := by
  induction p with
  | output _ => rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    simp only [runLeaf, Protocol.swap]
    cases hs : s x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg ProtocolLeaf.bobFalse ih₀
    · simp only [↓reduceIte]
      exact congrArg ProtocolLeaf.bobTrue ih₁
  | bob s p₀ p₁ ih₀ ih₁ =>
    simp only [runLeaf, Protocol.swap]
    cases hs : s y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg ProtocolLeaf.aliceFalse ih₀
    · simp only [↓reduceIte]
      exact congrArg ProtocolLeaf.aliceTrue ih₁

theorem depth_swap (p : Protocol X Y Z) : p.swap.depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ => simp [Protocol.swap, Protocol.depth, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ => simp [Protocol.swap, Protocol.depth, ih₀, ih₁]

theorem entropy_runLeaf_le_depth {Ω : Type*} (D : PMF Ω) (p : Protocol X Y Z)
    (f : Ω → X) (g : Ω → Y) :
    entropy (D.map fun ω => runLeaf p (f ω) (g ω)) ≤ (p.depth : ℝ) := by
  have h1 : entropy (D.map fun ω => runLeaf p (f ω) (g ω)) ≤
      Real.logb 2 (Fintype.card (ProtocolLeaf p) : ℝ) := by
    have hsub : (D.map fun ω => runLeaf p (f ω) (g ω)).support ⊆
        (Finset.univ : Finset (ProtocolLeaf p)) := fun _ _ => Finset.mem_univ _
    have := PMF.entropy_le_logb_card_of_support_subset
      (D.map fun ω => runLeaf p (f ω) (g ω)) hsub
    simpa [Finset.card_univ] using this
  have hcard : (Fintype.card (ProtocolLeaf p) : ℝ) ≤ (2 : ℝ) ^ p.depth := by
    rw [card_eq_leafCount]
    exact_mod_cast p.leafCount_le_two_pow_depth
  have hpos : (0 : ℝ) < (Fintype.card (ProtocolLeaf p) : ℝ) := by
    rw [card_eq_leafCount]
    exact Nat.cast_pos.mpr p.leafCount_pos
  have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hcard
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h2
  exact h1.trans h2

end ProtocolLeaf

end ProductSetup

end Papers.arxiv_2411_03296

end
