module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Banerjee, Alankrita Bhatt,
   Christina Lee Yu, "The SMART approach to instance-optimal online learning", arXiv:2402.17720
   (v1), https://arxiv.org/abs/2402.17720v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17720.EpochAlternation

import all Papers.arxiv_2402_17720.EpochAlternation

/-!
# Repaired Doubling Small-Loss Instance-Optimality Guarantees

This module formalizes the sharp instance-optimal regret guarantees for the regret-monitored
(`smallLossSmartRegretPolicy`) and loss-monitored (`smallLossSmartLossPolicy`) doubling small-loss
SMART meta-algorithms of Siddhartha Banerjee, Alankrita Bhatt, and Christina Lee Yu, *The SMART
approach to instance-optimal online learning* (`arXiv:2402.17720v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_17720.onlineRegret_smallLossSmartRegret_le`: sharp small-loss
  instance-optimality bound for `smallLossSmartRegretPolicy` summing epochs from $z = 0$ with
  additive remainder $2 \log_2(1 + L^* / \log m) + 2$.
- `Papers.arxiv_2402_17720.onlineRegret_smallLossSmartLoss_le`: sharp small-loss
  instance-optimality bound for `smallLossSmartLossPolicy` summing epochs from $z = 0$ with
  additive remainder $2 \log_2(1 + L^* / \log m) + 2$.

## Source correspondence (`arXiv:2402.17720v1`)

- `extensions_arxiv.tex` & `appendix_arxiv.tex`:
  `Papers.arxiv_2402_17720.onlineRegret_smallLossSmartRegret_le`,
  `Papers.arxiv_2402_17720.onlineRegret_smallLossSmartLoss_le`.

## Formalization Notes

- `extensions_arxiv.tex`: the printed statement starts the epoch
  sum at $z = 1$ and writes the additive remainder as $O(\log L^* / \log m)$, both of which fail
  at $L^* = 1$ (refuted in `Papers.arxiv_2402_17720.SmallLossHedge`); the repaired bounds proved
  here sum from $z = 0$ with explicit additive remainder $2 \log_2(1 + L^* / \log m) + 2$.
-/

public section

namespace Papers.arxiv_2402_17720

open scoped BigOperators
open Convexity Finset ProbabilityTheory

/-! ### Repaired Small-Loss Instance-Optimality Theorems -/

section SmallLossTheorems

private lemma log_card_pos {E : Type*} [Fintype E] (hE : 2 ≤ Fintype.card E) :
    0 < Real.log (Fintype.card E) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card E))

private lemma g_nonneg_of_wc_bound {E : Type*} [Fintype E] [Nonempty E]
    {wcAlg : ∀ k : ℕ, Fin k → (Fin k → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E}
    {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hwc_bound : ∀ k (u : Fin k → E → ℝ), (∀ t e, u t e ∈ Set.Icc 0 1) →
      onlineRegret (wcAlg k) (fun t ↦ simplexLinearLoss (u t)) ≤ g (bestExpertLoss u))
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x := by
  have h0 := hwc_bound 0 (fun t ↦ Fin.elim0 t) fun t ↦ Fin.elim0 t
  have hb0 : bestExpertLoss (fun t : Fin 0 ↦ Fin.elim0 t : Fin 0 → E → ℝ) = 0 := by
    simp [bestExpertLoss_def]
  rw [onlineRegret_zero, hb0] at h0
  exact h0.trans (hg_mono hx)

private lemma geom_sum_two_eq (k : ℕ) :
    ∑ z ∈ Finset.range k, (2 : ℝ) ^ z = (2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma logb_pos_bound {m : ℕ} (hm : 2 ≤ m) {Lstar : ℝ} (hL : 0 ≤ Lstar) :
    0 ≤ Real.logb 2 (1 + Lstar / Real.log m) :=
  Real.logb_nonneg (by norm_num) (by
    have hlog : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    linarith [div_nonneg hL hlog.le])

private lemma zLast_lt_logb_of_sum_lt {m zLast : ℕ} (hm : 2 ≤ m)
    {Lstar : ℝ} (hsum : ∑ z ∈ Finset.range zLast, (2 : ℝ) ^ z * Real.log m < Lstar) :
    (zLast : ℝ) < Real.logb 2 (1 + Lstar / Real.log m) := by
  have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have h1 : (∑ z ∈ Finset.range zLast, (2 : ℝ) ^ z) * Real.log m < Lstar := by
    rwa [Finset.sum_mul]
  rw [geom_sum_two_eq] at h1
  have h2 : (2 : ℝ) ^ zLast - 1 < Lstar / Real.log m := (lt_div_iff₀ hlog).mpr h1
  have h3 : (2 : ℝ) ^ (zLast : ℝ) < 1 + Lstar / Real.log m := by rw [Real.rpow_natCast]; linarith
  exact (Real.lt_logb_iff_rpow_lt (by norm_num)
    (by linarith [show (0 : ℝ) < 2 ^ zLast by positivity])).mpr h3

private lemma range_zLast_subset_epochBound {m zLast : ℕ} {Lstar : ℝ}
    (hlog : zLast = 0 ∨ (zLast : ℝ) < Real.logb 2 (1 + Lstar / Real.log m)) :
    Finset.range (zLast + 1) ⊆ Finset.range (smallLossEpochBound m Lstar + 1) := by
  refine Finset.range_mono ?_
  rw [smallLossEpochBound_def]
  rcases hlog with rfl | hlt
  · omega
  · have hfl := Nat.le_floor hlt.le; omega

private lemma linear_ep_mono {ep : ℕ → ℕ}
    (hstep : ∀ t, ep (t + 1) = ep t ∨ ep (t + 1) = ep t + 1) {s t : ℕ} (hst : s ≤ t) :
    ep s ≤ ep t := by
  induction hst with
  | refl => exact le_rfl
  | @step m _ ih => rcases hstep m with h | h <;> rw [Nat.succ_eq_add_one] <;> omega

private lemma linear_ep_surj {ep : ℕ → ℕ} (h0 : ep 0 = 0)
    (hstep : ∀ t, ep (t + 1) = ep t ∨ ep (t + 1) = ep t + 1)
    {n z : ℕ} (hz : z ≤ ep n) : ∃ t ≤ n, ep t = z := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simpa [show z = 0 by omega] using h0⟩
  | succ n ih =>
    rcases hstep n with h | h
    · obtain ⟨t, ht, hteq⟩ := ih (h ▸ hz); exact ⟨t, ht.trans (Nat.le_succ n), hteq⟩
    · by_cases hzn : z = ep (n + 1)
      · exact ⟨n + 1, le_rfl, hzn.symm⟩
      · obtain ⟨t, ht, hteq⟩ := ih (by omega); exact ⟨t, ht.trans (Nat.le_succ n), hteq⟩

private noncomputable def epochStart (ep : ℕ → ℕ) (n z : ℕ) : ℕ := by
  classical
  exact if z = 0 then 0 else if h : ∃ t < n, z ≤ ep t then Nat.find h else n

private lemma epochStart_zero (ep : ℕ → ℕ) (n : ℕ) : epochStart ep n 0 = 0 := by
  simp [epochStart]

private lemma epochStart_top (ep : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hstep : ∀ t, ep (t + 1) = ep t ∨ ep (t + 1) = ep t + 1) :
    epochStart ep n (ep (n - 1) + 1) = n := by
  classical
  have hex : ¬ ∃ t < n, ep (n - 1) + 1 ≤ ep t := by
    rintro ⟨t, _, hle⟩
    have hm := linear_ep_mono hstep (by omega : t ≤ n - 1)
    omega
  have hz : ep (n - 1) + 1 ≠ 0 := by omega
  rw [epochStart, ite_eq_right_iff.mpr fun h ↦ (hz h).elim,
    dite_eq_right_of_eq_false (eq_false hex)]

private lemma epochStart_pos_spec {ep : ℕ → ℕ} (h0 : ep 0 = 0)
    (hstep : ∀ t, ep (t + 1) = ep t ∨ ep (t + 1) = ep t + 1)
    {n z : ℕ} (hn : 1 ≤ n) (hz1 : 1 ≤ z) (hz : z ≤ ep (n - 1)) :
    0 < epochStart ep n z ∧ epochStart ep n z < n ∧
      ep (epochStart ep n z) = z ∧ ep (epochStart ep n z - 1) = z - 1 := by
  classical
  obtain ⟨t, _, hteq⟩ := linear_ep_surj h0 hstep hz
  have hex : ∃ t < n, z ≤ ep t := ⟨t, by omega, hteq.ge⟩
  have hdef : epochStart ep n z = Nat.find hex := by
    simp [epochStart, show z ≠ 0 by omega, dite_eq_left_of_eq_true (eq_true hex)]
  rw [hdef]
  have hspec := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra hc
    have h0eq : Nat.find hex = 0 := by omega
    rw [h0eq, h0] at hspec; omega
  have hprev : ep (Nat.find hex - 1) < z := not_le.mp fun hge ↦
    Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) ⟨by omega, hge⟩
  have hstep1 := hstep (Nat.find hex - 1)
  rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hstep1; omega

private lemma epochStart_lt_succ {ep : ℕ → ℕ} (h0 : ep 0 = 0)
    (hstep : ∀ t, ep (t + 1) = ep t ∨ ep (t + 1) = ep t + 1)
    {n z : ℕ} (hn : 1 ≤ n) (hz : z ≤ ep (n - 1)) :
    epochStart ep n z < epochStart ep n (z + 1) := by
  by_cases hz_top : z = ep (n - 1)
  · rw [hz_top, epochStart_top ep hn hstep]
    by_cases hz0 : ep (n - 1) = 0
    · rw [hz0, epochStart_zero]; omega
    · exact (epochStart_pos_spec h0 hstep hn (by omega) le_rfl).2.1
  · have hb := epochStart_pos_spec h0 hstep hn (by omega : 1 ≤ z + 1) (by omega)
    by_cases hz0 : z = 0
    · rw [hz0, epochStart_zero]; simpa [hz0] using hb.1
    · have ha := epochStart_pos_spec h0 hstep hn (by omega) hz
      by_contra hle; have hm := linear_ep_mono hstep (not_lt.mp hle); omega

private lemma epochStart_mem_iff {ep : ℕ → ℕ} (h0 : ep 0 = 0)
    (hstep : ∀ t, ep (t + 1) = ep t ∨ ep (t + 1) = ep t + 1)
    {n z : ℕ} (hn : 1 ≤ n) (hz : z ≤ ep (n - 1)) {t : ℕ} (ht : t < n) :
    (epochStart ep n z ≤ t ∧ t < epochStart ep n (z + 1)) ↔ ep t = z := by
  have hle_iff : ∀ w ≤ ep (n - 1), epochStart ep n w ≤ t ↔ w ≤ ep t := fun w hw ↦ by
    by_cases hw0 : w = 0
    · subst hw0; simp [epochStart_zero]
    · obtain ⟨t0, _, hteq⟩ := linear_ep_surj h0 hstep hw
      have hex : ∃ s < n, w ≤ ep s := ⟨t0, by omega, hteq.ge⟩
      rw [show epochStart ep n w = Nat.find hex by
        simp [epochStart, hw0, dite_eq_left_of_eq_true (eq_true hex)]]
      exact ⟨fun hle ↦ (Nat.find_spec hex).2.trans (linear_ep_mono hstep hle),
        fun hle ↦ Nat.find_min' hex ⟨ht, hle⟩⟩
  rw [hle_iff z hz]
  by_cases hz_top : z = ep (n - 1)
  · rw [hz_top, epochStart_top ep hn hstep]
    have hm := linear_ep_mono hstep (by omega : t ≤ n - 1); omega
  · have hlt := hle_iff (z + 1) (by omega); omega

private lemma epochStart_succ_sub_one_lt {ep : ℕ → ℕ} (h0 : ep 0 = 0)
    (hstep : ∀ t, ep (t + 1) = ep t ∨ ep (t + 1) = ep t + 1)
    {n z : ℕ} (hn : 1 ≤ n) (hz : z ≤ ep (n - 1)) : epochStart ep n (z + 1) - 1 < n := by
  by_cases htop : z = ep (n - 1)
  · rw [htop, epochStart_top ep hn hstep]; omega
  · have := (epochStart_pos_spec h0 hstep hn (by omega : 1 ≤ z + 1) (by omega)).2.1; omega

private lemma epochStart_eq_of_tz {ep : ℕ → ℕ} (h0 : ep 0 = 0)
    (hstep : ∀ t, ep (t + 1) = ep t ∨ ep (t + 1) = ep t + 1)
    {n z : ℕ} (hn : 1 ≤ n) (hz : z ≤ ep (n - 1)) (tz : ℕ)
    (htz_le : tz ≤ epochStart ep n (z + 1) - 1)
    (hep_tz : ep tz = z) (hedge : tz = 0 ∨ ep (tz - 1) < z) :
    tz = epochStart ep n z := by
  have hbm1_lt := epochStart_succ_sub_one_lt h0 hstep hn hz
  have hmem := (epochStart_mem_iff h0 hstep hn hz (htz_le.trans_lt hbm1_lt)).mpr hep_tz
  rcases hedge with rfl | _
  · rw [h0] at hep_tz; rw [← hep_tz, epochStart_zero]
  · by_contra hne; have hlt : epochStart ep n z ≤ tz - 1 := by omega
    have hm := (epochStart_mem_iff h0 hstep hn hz (by omega)).mp ⟨hlt, by omega⟩; omega

private lemma epochStart_Ico_pairwiseDisjoint {ep : ℕ → ℕ} (h0 : ep 0 = 0)
    (hstep : ∀ t, ep (t + 1) = ep t ∨ ep (t + 1) = ep t + 1)
    {n : ℕ} (hn : 1 ≤ n) (b : ℕ → ℕ)
    (hb : ∀ z ≤ ep (n - 1), b z ≤ epochStart ep n (z + 1)) :
    (Finset.range (ep (n - 1) + 1) : Set ℕ).PairwiseDisjoint
      fun z ↦ Finset.Ico (epochStart ep n z) (min (b z) n) := by
  intro z₁ hz₁ z₂ hz₂ hne
  change Disjoint (Finset.Ico (epochStart ep n z₁) (min (b z₁) n))
    (Finset.Ico (epochStart ep n z₂) (min (b z₂) n))
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_Ico] at hx1 hx2
  have h1 : z₁ ≤ ep (n - 1) := by have := Finset.mem_range.mp hz₁; omega
  have h2 : z₂ ≤ ep (n - 1) := by have := Finset.mem_range.mp hz₂; omega
  have hxlt : x < n := hx1.2.trans_le (Nat.min_le_right _ _)
  have e1 := (epochStart_mem_iff h0 hstep hn h1 hxlt).mp ⟨hx1.1, by have := hb z₁ h1; omega⟩
  have e2 := (epochStart_mem_iff h0 hstep hn h2 hxlt).mp ⟨hx2.1, by have := hb z₂ h2; omega⟩
  exact hne (e1.symm.trans e2)

private lemma subIntervalOptLoss_mono_right {A : Type*} [Nonempty A] {n : ℕ}
    (ℓ : Fin n → A → ℝ) (hℓ_nn : ∀ i a, 0 ≤ ℓ i a) {a b c : ℕ} (hbc : b ≤ c) :
    subIntervalOptLoss ℓ a b ≤ subIntervalOptLoss ℓ a c := by
  rw [subIntervalOptLoss_def, subIntervalOptLoss_def]
  refine le_ciInf fun x ↦ ?_
  have h1 := ciInf_le (⟨0, by rintro _ ⟨y, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ hℓ_nn _ _⟩ :
    BddBelow (Set.range fun y : A ↦ ∑ t : Fin n with a ≤ t.1 ∧ t.1 < b, ℓ t y)) x
  refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_) fun _ _ _ ↦ hℓ_nn _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; omega

private lemma subIntervalRegret_succ_le {A : Type*} [Nonempty A] {n : ℕ}
    (wcAlg : ∀ k : ℕ, Fin k → (Fin k → A → ℝ) → A) (hwc : IsAnytimePolicy wcAlg)
    {ℓ : Fin n → A → ℝ} (hℓ_Icc : ∀ i x, ℓ i x ∈ Set.Icc 0 1)
    {s b : ℕ} (hsb : s ≤ b) (hbn : b + 1 ≤ n) :
    subIntervalRegret wcAlg ℓ s (b + 1) ≤ subIntervalRegret wcAlg ℓ s b + 1 := by
  rw [subIntervalRegret_def, onlineRegret_def, optPrefixLoss_subLossSeq_eq ℓ (by omega) hbn,
    subIntervalRegret_def, onlineRegret_def, optPrefixLoss_subLossSeq_eq ℓ hsb (by omega),
    learnerLoss_def, learnerLoss_def]
  have hopt := subIntervalOptLoss_mono_right (a := s) ℓ (fun i x ↦ (hℓ_Icc i x).1) (Nat.le_succ b)
  let lastIdx : Fin (min (b + 1) n - s) := ⟨b - s, by omega⟩
  have hsplit := (Finset.add_sum_erase Finset.univ (fun t : Fin (min (b + 1) n - s) ↦
    subLossSeq ℓ s (b + 1) t (wcAlg (min (b + 1) n - s) t (subLossSeq ℓ s (b + 1))))
    (Finset.mem_univ lastIdx)).symm
  have hrest : (∑ t ∈ Finset.univ.erase lastIdx, subLossSeq ℓ s (b + 1) t
      (wcAlg (min (b + 1) n - s) t (subLossSeq ℓ s (b + 1)))) =
      ∑ t : Fin (min b n - s), subLossSeq ℓ s b t (wcAlg (min b n - s) t (subLossSeq ℓ s b)) := by
    refine (Finset.sum_bij
      (fun (t : Fin (min b n - s)) _ ↦ (⟨t.1, by have := t.2; omega⟩ : Fin (min (b + 1) n - s)))
      (fun t _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ absurd (congrArg Fin.val h)
        (by have := t.2; change t.1 ≠ b - s; omega), Finset.mem_univ _⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
      (fun t ht ↦ by
        have hne : t.1 ≠ b - s := fun h ↦ (Finset.mem_erase.mp ht).1 (Fin.ext h)
        exact ⟨⟨t.1, by have := t.2; omega⟩, Finset.mem_univ _, rfl⟩)
      (fun t _ ↦ by
        have hwc_eq := hwc (min (b + 1) n - s) (min b n - s) t.1 (by have := t.2; omega) t.2
          (subLossSeq ℓ s (b + 1)) (subLossSeq ℓ s b) fun _ _ _ _ ↦ rfl
        rw [hwc_eq]; rfl)).symm
  have hlast_le : subLossSeq ℓ s (b + 1) lastIdx
      (wcAlg (min (b + 1) n - s) lastIdx (subLossSeq ℓ s (b + 1))) ≤ 1 :=
    (hℓ_Icc ⟨s + lastIdx.1, by have := lastIdx.2; omega⟩ _).2
  linarith

private lemma smallLoss_finish_bound {E : Type*} [Fintype E] [Nonempty E] {n : ℕ}
    (hE : 2 ≤ Fintype.card E)
    (alg : Fin n → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E)
    {leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E}
    {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ x → 0 ≤ g x)
    (v : Fin n → E → ℝ) (hv : ∀ t e, v t e ∈ Set.Icc 0 1) {zLast : ℕ}
    (hlogb_bound : zLast = 0 ∨
      (zLast : ℝ) < Real.logb 2 (1 + bestExpertLoss v / Real.log (Fintype.card E)))
    (hbound_ftl : onlineRegret alg (fun t ↦ simplexLinearLoss (v t)) ≤
      2 * onlineRegret (ftlFromLeader leader) (fun t ↦ simplexLinearLoss (v t)) +
        2 * (zLast : ℝ) + 2)
    (hbound_g : onlineRegret alg (fun t ↦ simplexLinearLoss (v t)) ≤
      2 * (∑ z ∈ Finset.range (zLast + 1), g ((2 : ℝ) ^ z * Real.log (Fintype.card E))) +
        2 * (zLast : ℝ) + 2) :
    onlineRegret alg (fun t ↦ simplexLinearLoss (v t)) ≤
      2 * min (onlineRegret (ftlFromLeader leader) (fun t ↦ simplexLinearLoss (v t)))
        (∑ z ∈ Finset.range (smallLossEpochBound (Fintype.card E) (bestExpertLoss v) + 1),
          g ((2 : ℝ) ^ z * Real.log (Fintype.card E))) +
      2 * Real.logb 2 (1 + bestExpertLoss v / Real.log (Fintype.card E)) + 2 := by
  have hlogb_nn := logb_pos_bound hE (bestExpertLoss_nonneg fun t e ↦ (hv t e).1)
  have hsum_g_sub : ∑ z ∈ Finset.range (zLast + 1), g ((2 : ℝ) ^ z * Real.log (Fintype.card E)) ≤
      ∑ z ∈ Finset.range (smallLossEpochBound (Fintype.card E) (bestExpertLoss v) + 1),
        g ((2 : ℝ) ^ z * Real.log (Fintype.card E)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (range_zLast_subset_epochBound hlogb_bound)
      fun _ _ _ ↦ hg0 _ (by positivity)
  have hz_logb : 2 * (zLast : ℝ) + 2 ≤
      2 * Real.logb 2 (1 + bestExpertLoss v / Real.log (Fintype.card E)) + 2 := by
    rcases hlogb_bound with rfl | hlt <;> [simp; skip] <;> linarith
  rcases le_total (onlineRegret (ftlFromLeader leader) (fun t ↦ simplexLinearLoss (v t)))
      (∑ z ∈ Finset.range (smallLossEpochBound (Fintype.card E) (bestExpertLoss v) + 1),
        g ((2 : ℝ) ^ z * Real.log (Fintype.card E))) with hmin | hmin
  · rw [min_eq_left hmin]; linarith
  · rw [min_eq_right hmin]; linarith

private lemma zLast_logb_of_epoch_lower {E : Type*} [Fintype E] [Nonempty E] {n : ℕ}
    (hE : 2 ≤ Fintype.card E) (v : Fin n → E → ℝ) (hv : ∀ t e, v t e ∈ Set.Icc 0 1)
    {ep : ℕ → ℕ} (hep0 : ep 0 = 0)
    (hep_step : ∀ t, ep (t + 1) = ep t ∨ ep (t + 1) = ep t + 1) (hn : 1 ≤ n)
    (hsub_loss : ∀ z < ep (n - 1), (2 : ℝ) ^ z * Real.log (Fintype.card E) <
      optPrefixLoss (fun t ↦ simplexLinearLoss (v t)) (epochStart ep n (z + 1)) -
        optPrefixLoss (fun t ↦ simplexLinearLoss (v t)) (epochStart ep n z)) :
    ep (n - 1) = 0 ∨
      (ep (n - 1) : ℝ) < Real.logb 2 (1 + bestExpertLoss v / Real.log (Fintype.card E)) := by
  set ℓ : Fin n → Convexity.StdSimplex ℝ E → ℝ := fun t ↦ simplexLinearLoss (v t)
  have hℓ_nn : ∀ i a, 0 ≤ ℓ i a := fun i a ↦ (simplexLinearLoss_mem_Icc (hv i) a).1
  rcases Nat.eq_zero_or_pos (ep (n - 1)) with hz0 | hzpos
  · exact Or.inl hz0
  · right
    refine zLast_lt_logb_of_sum_lt hE ?_
    have hsum_ep := Finset.sum_lt_sum (fun z hz ↦ (hsub_loss z (Finset.mem_range.mp hz)).le)
      ⟨0, Finset.mem_range.mpr hzpos, hsub_loss 0 hzpos⟩
    rw [Finset.sum_range_sub (fun k ↦ optPrefixLoss ℓ (epochStart ep n k)) (ep (n - 1)),
      epochStart_zero, optPrefixLoss_zero, sub_zero] at hsum_ep
    have htz_le := (epochStart_pos_spec hep0 hep_step hn hzpos le_rfl).2.1.le
    have hsub_nn : 0 ≤ subIntervalOptLoss ℓ (epochStart ep n (ep (n - 1))) n := by
      rw [subIntervalOptLoss_def]
      exact le_ciInf fun a ↦ Finset.sum_nonneg fun _ _ ↦ hℓ_nn _ a
    rw [bestExpertLoss_eq_optPrefixLoss]
    linarith [optPrefixLoss_add_subIntervalOptLoss_le ℓ hℓ_nn htz_le]

private lemma wc_contradiction_epoch_opt {E : Type*} [Fintype E] [Nonempty E] {n : ℕ}
    {wcAlg : ∀ k : ℕ, Fin k → (Fin k → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E}
    {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hwc_bound : ∀ k (u : Fin k → E → ℝ), (∀ t e, u t e ∈ Set.Icc 0 1) →
      onlineRegret (wcAlg k) (fun t ↦ simplexLinearLoss (u t)) ≤ g (bestExpertLoss u))
    (v : Fin n → E → ℝ) (hv : ∀ t e, v t e ∈ Set.Icc 0 1)
    {a tau b : ℕ} (ha : a ≤ tau + 1) (htb : tau + 1 ≤ b) (hbn : b ≤ n) {Lz : ℝ}
    (hgt : g Lz < subIntervalRegret wcAlg (fun t ↦ simplexLinearLoss (v t)) (tau + 1) b) :
    Lz < optPrefixLoss (fun t ↦ simplexLinearLoss (v t)) b -
      optPrefixLoss (fun t ↦ simplexLinearLoss (v t)) a := by
  set ℓ : Fin n → Convexity.StdSimplex ℝ E → ℝ := fun t ↦ simplexLinearLoss (v t)
  have hℓ_nn : ∀ i x, 0 ≤ ℓ i x := fun i x ↦ (simplexLinearLoss_mem_Icc (hv i) x).1
  have hsub_le := hwc_bound (min b n - (tau + 1)) (subLossSeq v (tau + 1) b) fun s e ↦ hv _ e
  have hseq_eq : (fun s ↦ simplexLinearLoss (subLossSeq v (tau + 1) b s)) =
      subLossSeq ℓ (tau + 1) b := rfl
  rw [hseq_eq, ← subIntervalRegret_def] at hsub_le
  have hbest_lt : Lz < bestExpertLoss (subLossSeq v (tau + 1) b) := by
    by_contra hle; exact not_le.mpr hgt (hsub_le.trans (hg_mono (not_lt.mp hle)))
  rw [bestExpertLoss_eq_optPrefixLoss, hseq_eq, optPrefixLoss_subLossSeq_eq ℓ htb hbn] at hbest_lt
  have hsub_nn : 0 ≤ subIntervalOptLoss ℓ a (tau + 1) := by
    rw [subIntervalOptLoss_def]; exact le_ciInf fun x ↦ Finset.sum_nonneg fun _ _ ↦ hℓ_nn _ x
  linarith [optPrefixLoss_add_subIntervalOptLoss_le ℓ hℓ_nn ha,
    optPrefixLoss_add_subIntervalOptLoss_le ℓ hℓ_nn htb]

private lemma regretStateAux_inv {E : Type*} [Fintype E] [Nonempty E] {n : ℕ}
    (leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E)
    (wcAlg : ∀ k : ℕ, Fin k → (Fin k → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E)
    {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ x → 0 ≤ g x)
    (ℓ : Fin n → Convexity.StdSimplex ℝ E → ℝ) (hE : 2 ≤ Fintype.card E) (t : ℕ) :
    let st := regretStateAux leader wcAlg g ℓ (t + 1)
    let Lz := (2 : ℝ) ^ st.1 * Real.log (Fintype.card E)
    st.2.1 ≤ t ∧
    (st.1 = (regretStateAux leader wcAlg g ℓ t).1 ∨
      st.1 = (regretStateAux leader wcAlg g ℓ t).1 + 1) ∧
    (st.2.1 = 0 ∨ (regretStateAux leader wcAlg g ℓ st.2.1).1 < st.1) ∧
    (match st.2.2 with
    | none =>
      ftlIntervalTrace leader ℓ st.2.1 t ≤ g Lz ∧
      (∀ s, st.2.1 ≤ s → s ≤ t → (regretStateAux leader wcAlg g ℓ (s + 1)).1 = st.1 ∧
        (∀ hs : s < n, smallLossSmartRegretPolicy leader wcAlg g ⟨s, hs⟩ ℓ = leader s ℓ))
    | some tau =>
      st.2.1 ≤ tau ∧ tau < t ∧
      ftlIntervalTrace leader ℓ st.2.1 tau ≤ g Lz ∧
      g Lz < ftlIntervalTrace leader ℓ st.2.1 (tau + 1) ∧
      subIntervalRegret wcAlg ℓ (tau + 1) t ≤ g Lz ∧
      (∀ s, st.2.1 ≤ s → s ≤ tau → (regretStateAux leader wcAlg g ℓ (s + 1)).1 = st.1 ∧
        (∀ hs : s < n, smallLossSmartRegretPolicy leader wcAlg g ⟨s, hs⟩ ℓ = leader s ℓ)) ∧
      (∀ s, tau + 1 ≤ s → s ≤ t → (regretStateAux leader wcAlg g ℓ (s + 1)).1 = st.1 ∧
        (∀ hs : s < n, smallLossSmartRegretPolicy leader wcAlg g ⟨s, hs⟩ ℓ =
          wcSubAction leader wcAlg ℓ (tau + 1) s))) := by
  have hlog : 0 ≤ Real.log (Fintype.card E) := (log_card_pos hE).le
  have hsucc : ∀ s, regretStateAux leader wcAlg g ℓ (s + 1) =
      (regretStep leader wcAlg g ℓ s (regretStateAux leader wcAlg g ℓ s)).1 := fun _ ↦ rfl
  induction t with
  | zero =>
    have h0 : regretStateAux leader wcAlg g ℓ 1 = (0, 0, none) := by
      simp [regretStateAux, regretStep]
    refine ⟨by rw [h0], Or.inl (by rw [h0]; rfl), Or.inl (by rw [h0]), ?_⟩
    rw [h0]
    refine ⟨by rw [ftlIntervalTrace_of_le _ _ le_rfl]; exact hg0 _ (by positivity),
      fun s _ hle ↦ ?_⟩
    have : s = 0 := by omega
    subst this
    exact ⟨by rw [h0], fun _ ↦ by
      rw [smallLossSmartRegretPolicy_apply]; simp [regretStateAux, regretStep]⟩
  | succ t ih =>
    rcases ih with ⟨htz, _, hedge, hbody⟩
    set prev := regretStateAux leader wcAlg g ℓ (t + 1)
    have hLz : 0 ≤ (2 : ℝ) ^ prev.1 * Real.log (Fintype.card E) := by positivity
    cases hsw : prev.2.2 with
    | none =>
      rw [hsw] at hbody
      rcases hbody with ⟨htr, hnone⟩
      by_cases hc : t + 1 = prev.2.1 ∨ ftlIntervalTrace leader ℓ prev.2.1 (t + 1) ≤
          g ((2 : ℝ) ^ prev.1 * Real.log (Fintype.card E))
      · have hstep : regretStep leader wcAlg g ℓ (t + 1) prev =
            ((prev.1, prev.2.1, none), leader (t + 1) ℓ) := by
          rcases prev with ⟨z, tz, sw⟩; dsimp at hsw; subst hsw; simp [regretStep, hc]
        have hnext : regretStateAux leader wcAlg g ℓ (t + 2) = (prev.1, prev.2.1, none) := by
          rw [hsucc (t + 1), hstep]
        refine ⟨by rw [hnext]; dsimp; omega, Or.inl (by rw [hnext]),
          by rw [hnext]; exact hedge, ?_⟩
        rw [hnext]
        refine ⟨?_, fun s hs0 hle ↦ ?_⟩
        · rcases hc with heq | htr'
          · dsimp; rw [← heq, ftlIntervalTrace_of_le _ _ le_rfl]; exact hg0 _ hLz
          · exact htr'
        · rcases Nat.lt_or_eq_of_le hle with hlt | rfl
          · exact hnone s hs0 (Nat.lt_succ_iff.mp hlt)
          · exact ⟨by rw [hnext], fun _ ↦ by
              change (regretStep leader wcAlg g ℓ (t + 1) prev).2 = _; rw [hstep]⟩
      · have hgt : g ((2 : ℝ) ^ prev.1 * Real.log (Fintype.card E)) <
            ftlIntervalTrace leader ℓ prev.2.1 (t + 1) := lt_of_not_ge fun h ↦ hc (Or.inr h)
        have hstep : regretStep leader wcAlg g ℓ (t + 1) prev =
            ((prev.1, prev.2.1, some t), wcSubAction leader wcAlg ℓ (t + 1) (t + 1)) := by
          rcases prev with ⟨z, tz, sw⟩; dsimp at hsw; subst hsw; simp [regretStep, hc]
        have hnext : regretStateAux leader wcAlg g ℓ (t + 2) = (prev.1, prev.2.1, some t) := by
          rw [hsucc (t + 1), hstep]
        refine ⟨by rw [hnext]; dsimp; omega, Or.inl (by rw [hnext]),
          by rw [hnext]; exact hedge, ?_⟩
        rw [hnext]
        refine ⟨htz, Nat.lt_succ_self t, htr, hgt,
          by rw [subIntervalRegret_of_le _ _ le_rfl]; exact hg0 _ hLz, hnone, fun s _ hle ↦ ?_⟩
        have : s = t + 1 := by omega
        subst this
        exact ⟨by rw [hnext], fun _ ↦ by
          change (regretStep leader wcAlg g ℓ (t + 1) prev).2 = _; rw [hstep]⟩
    | some tau =>
      rw [hsw] at hbody
      rcases hbody with ⟨htau1, htau2, htr1, htr2, _, hnone, hsome⟩
      by_cases hc : subIntervalRegret wcAlg ℓ (tau + 1) (t + 1) ≤
          g ((2 : ℝ) ^ prev.1 * Real.log (Fintype.card E))
      · have hstep : regretStep leader wcAlg g ℓ (t + 1) prev =
            ((prev.1, prev.2.1, some tau), wcSubAction leader wcAlg ℓ (tau + 1) (t + 1)) := by
          rcases prev with ⟨z, tz, sw⟩; dsimp at hsw; subst hsw; simp [regretStep, hc]
        have hnext : regretStateAux leader wcAlg g ℓ (t + 2) = (prev.1, prev.2.1, some tau) := by
          rw [hsucc (t + 1), hstep]
        refine ⟨by rw [hnext]; dsimp; omega, Or.inl (by rw [hnext]),
          by rw [hnext]; exact hedge, ?_⟩
        rw [hnext]
        refine ⟨htau1, Nat.lt_succ_of_lt htau2, htr1, htr2, hc, hnone, fun s hs0 hle ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | rfl
        · exact hsome s hs0 (Nat.lt_succ_iff.mp hlt)
        · exact ⟨by rw [hnext], fun _ ↦ by
            change (regretStep leader wcAlg g ℓ (t + 1) prev).2 = _; rw [hstep]⟩
      · have hstep : regretStep leader wcAlg g ℓ (t + 1) prev =
            ((prev.1 + 1, t + 1, none), leader (t + 1) ℓ) := by
          rcases prev with ⟨z, tz, sw⟩; dsimp at hsw; subst hsw; simp [regretStep, hc]
        have hnext : regretStateAux leader wcAlg g ℓ (t + 2) = (prev.1 + 1, t + 1, none) := by
          rw [hsucc (t + 1), hstep]
        refine ⟨by rw [hnext], Or.inr (by rw [hnext]),
          Or.inr (by rw [hnext]; dsimp; exact Nat.lt_succ_self _), ?_⟩
        rw [hnext]
        refine ⟨by rw [ftlIntervalTrace_of_le _ _ le_rfl]; exact hg0 _ (by positivity),
          fun s hs0 hle ↦ ?_⟩
        dsimp at hs0
        have : s = t + 1 := by omega
        subst this
        exact ⟨by rw [hnext], fun _ ↦ by
          change (regretStep leader wcAlg g ℓ (t + 1) prev).2 = _; rw [hstep]⟩

private lemma state_tz_eq_epochStart {n : ℕ} (hn : 1 ≤ n)
    {ep tz : ℕ → ℕ} (hep0 : ep 0 = 0)
    (hep_step : ∀ t, ep (t + 1) = ep t ∨ ep (t + 1) = ep t + 1)
    (hinv : ∀ z < ep (n - 1) + 1,
      tz (epochStart ep n (z + 1)) ≤ epochStart ep n (z + 1) - 1 ∧
      ep (tz (epochStart ep n (z + 1))) = z ∧
      (tz (epochStart ep n (z + 1)) = 0 ∨ ep (tz (epochStart ep n (z + 1)) - 1) < z)) :
    ∀ z < ep (n - 1) + 1, tz (epochStart ep n (z + 1)) = epochStart ep n z := fun z hz ↦
  let ⟨hle, hep_tz, hedge⟩ := hinv z hz
  epochStart_eq_of_tz hep0 hep_step hn (Nat.lt_succ_iff.mp hz) _ hle hep_tz hedge

/-- **Sharp small-loss instance-optimality bound for `smallLossSmartRegretPolicy`**: on any
$[0, 1]$-valued expert loss sequence $v$ with $m = |E| \ge 2$ and best expert loss $L^*$,
regret is at most $2 \min(\mathrm{Reg}(\mathrm{FTL}), \sum_{z=0}^{\lfloor \log_2(1 + L^*/\log m)
\rfloor + 1} g(2^z \log m)) + 2 \log_2(1 + L^*/\log m) + 2$. -/
theorem onlineRegret_smallLossSmartRegret_le {E : Type*} [Fintype E] [Nonempty E]
    (hE : 2 ≤ Fintype.card E) {n : ℕ}
    {leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E}
    (hL : IsLeaderRule (simplexLinearLosses E) leader)
    {wcAlg : ∀ k : ℕ, Fin k → (Fin k → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E}
    (hwc_any : IsAnytimePolicy wcAlg) {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hwc_bound : ∀ k (u : Fin k → E → ℝ), (∀ t e, u t e ∈ Set.Icc 0 1) →
      onlineRegret (wcAlg k) (fun t ↦ simplexLinearLoss (u t)) ≤ g (bestExpertLoss u))
    (v : Fin n → E → ℝ) (hv : ∀ t e, v t e ∈ Set.Icc 0 1) :
    onlineRegret (smallLossSmartRegretPolicy leader wcAlg g) (fun t ↦ simplexLinearLoss (v t)) ≤
      2 * min (onlineRegret (ftlFromLeader leader) (fun t ↦ simplexLinearLoss (v t)))
        (∑ z ∈ Finset.range (smallLossEpochBound (Fintype.card E) (bestExpertLoss v) + 1),
          g ((2 : ℝ) ^ z * Real.log (Fintype.card E))) +
      2 * Real.logb 2 (1 + bestExpertLoss v / Real.log (Fintype.card E)) + 2 := by
  set ℓ : Fin n → Convexity.StdSimplex ℝ E → ℝ := fun t ↦ simplexLinearLoss (v t)
  set m := Fintype.card E; set Lstar := bestExpertLoss v
  have hg0 : ∀ x, 0 ≤ x → 0 ≤ g x := fun _ hx ↦ g_nonneg_of_wc_bound hg_mono hwc_bound hx
  have hℓ : ∀ i, ℓ i ∈ simplexLinearLosses E := fun i ↦ ⟨v i, hv i, rfl⟩
  have hL_Icc : ∀ f ∈ simplexLinearLosses E, ∀ a, f a ∈ Set.Icc 0 1 := by
    intro f hf a
    have hf' : ∃ u : E → ℝ, (∀ e, u e ∈ Set.Icc 0 1) ∧ f = simplexLinearLoss u := hf
    rcases hf' with ⟨u, hu, rfl⟩
    exact simplexLinearLoss_mem_Icc hu a
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsum_nn : 0 ≤ ∑ z ∈ Finset.range (smallLossEpochBound m Lstar + 1),
        g ((2 : ℝ) ^ z * Real.log m) := Finset.sum_nonneg fun z _ ↦ hg0 _ (by positivity)
    have hlogb_nn := logb_pos_bound hE (bestExpertLoss_nonneg fun t e ↦ (hv t e).1)
    rw [onlineRegret_zero, onlineRegret_zero, min_eq_left hsum_nn]
    linarith
  · set alg := smallLossSmartRegretPolicy leader wcAlg g
    set ep : ℕ → ℕ := fun t ↦ (regretStateAux leader wcAlg g ℓ (t + 1)).1
    have hep0 : ep 0 = 0 := by simp [ep, regretStateAux, regretStep]
    have hep_step : ∀ t, ep (t + 1) = ep t ∨ ep (t + 1) = ep t + 1 := fun t ↦
      (regretStateAux_inv leader wcAlg hg0 ℓ hE (t + 1)).2.1
    set zLast := ep (n - 1); set numEpochs := zLast + 1; set tStart := epochStart ep n
    have h0 : tStart 0 = 0 := epochStart_zero ep n
    have htop : tStart numEpochs = n := epochStart_top ep hn hep_step
    have hmono : ∀ z < numEpochs, tStart z < tStart (z + 1) := fun z hz ↦
      epochStart_lt_succ hep0 hep_step hn (Nat.lt_succ_iff.mp hz)
    have htz_eq : ∀ z < numEpochs,
        (regretStateAux leader wcAlg g ℓ (tStart (z + 1))).2.1 = tStart z :=
      state_tz_eq_epochStart (tz := fun k ↦ (regretStateAux leader wcAlg g ℓ k).2.1)
        hn hep0 hep_step fun z hz ↦ by
        have hbm1_lt := epochStart_succ_sub_one_lt hep0 hep_step hn (Nat.lt_succ_iff.mp hz)
        have hgt : epochStart ep n z < epochStart ep n (z + 1) := hmono z hz
        have hep_bm1 := (epochStart_mem_iff hep0 hep_step hn (Nat.lt_succ_iff.mp hz) hbm1_lt).mp
          ⟨by omega, by omega⟩
        have hb_eq : epochStart ep n (z + 1) - 1 + 1 = epochStart ep n (z + 1) := by omega
        have hinv := regretStateAux_inv leader wcAlg hg0 ℓ hE (epochStart ep n (z + 1) - 1)
        rw [hb_eq] at hinv
        rcases hinv with ⟨htz_le, _, hedge, hbody⟩
        have hst1 : (regretStateAux leader wcAlg g ℓ (epochStart ep n (z + 1))).1 = z := by
          have h1 : (regretStateAux leader wcAlg g ℓ
            (epochStart ep n (z + 1) - 1 + 1)).1 = z := hep_bm1
          rwa [hb_eq] at h1
        have hep_tz : ep (regretStateAux leader wcAlg g ℓ (epochStart ep n (z + 1))).2.1 = z := by
          cases hsw : (regretStateAux leader wcAlg g ℓ (epochStart ep n (z + 1))).2.2 with
          | none =>
            rw [hsw] at hbody
            exact ((hbody.2 _ le_rfl htz_le).1).trans hst1
          | some _ =>
            rw [hsw] at hbody
            exact ((hbody.2.2.2.2.2.1 _ le_rfl hbody.1).1).trans hst1
        refine ⟨htz_le, hep_tz, ?_⟩
        by_cases h0s : (regretStateAux leader wcAlg g ℓ (epochStart ep n (z + 1))).2.1 = 0
        · exact Or.inl h0s
        · right
          rcases hedge with h | hlt
          · exact absurd h h0s
          · have h1 : (regretStateAux leader wcAlg g ℓ (epochStart ep n (z + 1))).2.1 - 1 + 1 =
              (regretStateAux leader wcAlg g ℓ (epochStart ep n (z + 1))).2.1 := by omega
            dsimp only [ep]
            rw [h1]
            exact hlt.trans_eq hst1
    have hprev_reg : ∀ z < zLast, ∃ tau,
        tStart z ≤ tau ∧ tau + 1 < tStart (z + 1) ∧
        ftlIntervalTrace leader ℓ (tStart z) tau ≤ g ((2 : ℝ) ^ z * Real.log m) ∧
        g ((2 : ℝ) ^ z * Real.log m) < ftlIntervalTrace leader ℓ (tStart z) (tau + 1) ∧
        g ((2 : ℝ) ^ z * Real.log m) < subIntervalRegret wcAlg ℓ (tau + 1) (tStart (z + 1)) ∧
        subIntervalLearnerLoss alg ℓ (tStart z) (tStart (z + 1)) -
          (optPrefixLoss ℓ (tStart (z + 1)) - optPrefixLoss ℓ (tStart z)) ≤
          ftlIntervalTrace leader ℓ (tStart z) tau + g ((2 : ℝ) ^ z * Real.log m) + 2 := by
      intro z hz
      have hb_pos := epochStart_pos_spec hep0 hep_step hn (by omega : 1 ≤ z + 1) (by omega)
      set b := tStart (z + 1)
      have hb_pos1 : 0 < b := hb_pos.1
      have hb_lt : b < n := hb_pos.2.1
      have hidx : b - 1 + 1 = b := by omega
      have hinv := regretStateAux_inv leader wcAlg hg0 ℓ hE (b - 1)
      rw [hidx] at hinv
      rcases hinv with ⟨_, _, _, hbody⟩
      have htz := htz_eq z (by omega)
      set st := regretStateAux leader wcAlg g ℓ b
      have hst1 : st.1 = z := by
        have h1 : (regretStateAux leader wcAlg g ℓ (b - 1 + 1)).1 = z + 1 - 1 := hb_pos.2.2.2
        rw [hidx] at h1; dsimp only [st, b, tStart] at *; omega
      have hep_b : (regretStep leader wcAlg g ℓ b st).1.1 = z + 1 := hb_pos.2.2.1
      cases hsw : st.2.2 with
      | none =>
        exfalso
        rw [regretStep, hsw] at hep_b
        split_ifs at hep_b <;> dsimp only at hep_b <;> omega
      | some tau =>
        rw [hsw] at hbody
        rcases hbody with ⟨htau1, htau2, htr1, htr2, hreg, hnone, hsome⟩
        simp only [htz, hst1] at htau1 htr1 htr2 hreg
        have hgt_exit : g ((2 : ℝ) ^ z * Real.log m) < subIntervalRegret wcAlg ℓ (tau + 1) b := by
          by_contra hle; have hle' := not_lt.mp hle
          rw [regretStep, hsw] at hep_b
          simp only [hst1] at hep_b
          dsimp only [m] at hle'
          split_ifs at hep_b <;> dsimp only at hep_b <;> linarith
        have hreg_succ := subIntervalRegret_succ_le wcAlg hwc_any
          (fun i x ↦ hL_Icc _ (hℓ i) x) (by omega : tau + 1 ≤ b - 1) (by omega : b - 1 + 1 ≤ n)
        rw [hidx] at hreg_succ
        have hsub_le := subIntervalLearnerLoss_epoch_sub_le hL hL_Icc alg wcAlg hℓ
          htau1 (by omega : tau < b) hb_lt.le
          (fun t ht1 ht2 ↦ (hnone t.1 (by rwa [htz]) ht2).2 t.2)
          (fun t ht1 ht2 ht_sub ↦ ((hsome t.1 ht1 (by omega)).2 t.2).trans
            (wcSubAction_eq_sub leader hwc_any ℓ ht1 ht2 hb_lt.le ht_sub))
        dsimp only [b, m] at *
        exact ⟨tau, htau1, by omega, htr1, htr2, hgt_exit, by linarith⟩
    have hlogb_bound := zLast_logb_of_epoch_lower hE v hv hep0 hep_step hn fun z hz ↦ by
      obtain ⟨tau, htau1, htau2, _, _, hgt, _⟩ := hprev_reg z hz
      exact wc_contradiction_epoch_opt hg_mono hwc_bound v hv (Nat.le_succ_of_le htau1)
        htau2.le (epochStart_pos_spec hep0 hep_step hn (by omega) (by omega)).2.1.le hgt
    have hn_idx : n - 1 + 1 = n := by omega
    have hinv_last := regretStateAux_inv leader wcAlg hg0 ℓ hE (n - 1)
    rw [hn_idx] at hinv_last
    rcases hinv_last with ⟨_, _, _, hlast_body⟩
    have htz_last := htz_eq zLast (Nat.lt_succ_self zLast)
    rw [show zLast + 1 = numEpochs by rfl, htop] at htz_last
    set stn := regretStateAux leader wcAlg g ℓ n
    have hstn1 : stn.1 = zLast := by simp [stn, zLast, ep, hn_idx]
    let tauOf : ℕ → ℕ := fun z ↦
      if hz : z < zLast then Classical.choose (hprev_reg z hz)
      else match stn.2.2 with | none => n - 1 | some tau => tau
    have htau_lt : ∀ z (hzl : z < zLast), tauOf z = Classical.choose (hprev_reg z hzl) :=
      fun z hzl ↦ dite_eq_left_of_eq_true (eq_true hzl)
    have htau_top : tauOf zLast = match stn.2.2 with | none => n - 1 | some tau => tau :=
      dite_eq_right_of_eq_false (eq_false (lt_irrefl zLast))
    have hprev_sum : (∑ z ∈ Finset.range zLast,
          (subIntervalLearnerLoss alg ℓ (tStart z) (tStart (z + 1)) -
            (optPrefixLoss ℓ (tStart (z + 1)) - optPrefixLoss ℓ (tStart z)))) ≤
        ∑ z ∈ Finset.range zLast,
          (ftlIntervalTrace leader ℓ (tStart z) (tauOf z) +
            g ((2 : ℝ) ^ z * Real.log m) + 2) :=
      Finset.sum_le_sum fun z hz ↦ by
        have hzl := Finset.mem_range.mp hz; rw [htau_lt z hzl]
        exact (Classical.choose_spec (hprev_reg z hzl)).2.2.2.2.2
    have hprev_tr_le_g : ∑ z ∈ Finset.range zLast,
        ftlIntervalTrace leader ℓ (tStart z) (tauOf z) ≤
        ∑ z ∈ Finset.range zLast, g ((2 : ℝ) ^ z * Real.log m) :=
      Finset.sum_le_sum fun z hz ↦ by
        have hzl := Finset.mem_range.mp hz; rw [htau_lt z hzl]
        exact (Classical.choose_spec (hprev_reg z hzl)).2.2.1
    have hprev_g_le_tr : ∑ z ∈ Finset.range zLast, g ((2 : ℝ) ^ z * Real.log m) ≤
        ∑ z ∈ Finset.range zLast, ftlIntervalTrace leader ℓ (tStart z) (tauOf z + 1) :=
      Finset.sum_le_sum fun z hz ↦ by
        have hzl := Finset.mem_range.mp hz; rw [htau_lt z hzl]
        exact (Classical.choose_spec (hprev_reg z hzl)).2.2.2.1.le
    have hprev_tr_mono : ∑ z ∈ Finset.range zLast,
        ftlIntervalTrace leader ℓ (tStart z) (tauOf z) ≤
        ∑ z ∈ Finset.range zLast, ftlIntervalTrace leader ℓ (tStart z) (tauOf z + 1) :=
      Finset.sum_le_sum fun z _ ↦ ftlIntervalTrace_mono_right hL hℓ _ (Nat.le_succ _)
    have hsum_g_succ := Finset.sum_range_succ (fun z ↦ g ((2 : ℝ) ^ z * Real.log m)) zLast
    have hb_gt_n : tStart zLast < n := by
      have h := hmono zLast (Nat.lt_succ_self zLast)
      rwa [show zLast + 1 = numEpochs by rfl, htop] at h
    have hreg_split : onlineRegret alg ℓ = (∑ z ∈ Finset.range zLast,
        (subIntervalLearnerLoss alg ℓ (tStart z) (tStart (z + 1)) -
          (optPrefixLoss ℓ (tStart (z + 1)) - optPrefixLoss ℓ (tStart z)))) +
        (subIntervalLearnerLoss alg ℓ (tStart zLast) n -
          (optPrefixLoss ℓ n - optPrefixLoss ℓ (tStart zLast))) := by
      rw [onlineRegret_eq_sum_epochRegret alg ℓ tStart h0 htop fun z hz ↦ (hmono z hz).le,
        show numEpochs = zLast + 1 by rfl, Finset.sum_range_succ,
        show zLast + 1 = numEpochs by rfl, htop]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hprev_sum
    cases hsw_n : stn.2.2 with
    | none =>
      rw [hsw_n] at hlast_body
      rcases hlast_body with ⟨htr_nm1, hnone_n⟩
      simp only [htz_last, hstn1] at htr_nm1
      have hdisj := epochStart_Ico_pairwiseDisjoint hep0 hep_step hn
        (fun z ↦ if z < zLast then tauOf z + 1 else n) fun z hz ↦ by
          split_ifs with hzl
          · rw [htau_lt z hzl]
            have := (Classical.choose_spec (hprev_reg z hzl)).2.1
            dsimp only [tStart] at *; omega
          · have : z = zLast := by omega
            subst this; exact htop.symm.le
      have hftl_sum := sum_ftlIntervalTrace_le_onlineRegret (Finset.range (zLast + 1)) hL hℓ
        tStart (fun z ↦ if z < zLast then tauOf z + 1 else n) hdisj
      rw [Finset.sum_range_succ, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim] at hftl_sum
      have hftl_clean : (∑ z ∈ Finset.range zLast, ftlIntervalTrace leader ℓ (tStart z)
          (tauOf z + 1)) + ftlIntervalTrace leader ℓ (tStart zLast) n ≤
          onlineRegret (ftlFromLeader leader) ℓ := by
        have hc : ∑ z ∈ Finset.range zLast, ftlIntervalTrace leader ℓ (tStart z)
            (if z < zLast then tauOf z + 1 else n) =
            ∑ z ∈ Finset.range zLast, ftlIntervalTrace leader ℓ (tStart z) (tauOf z + 1) :=
          Finset.sum_congr rfl fun z hz ↦ by simp [Finset.mem_range.mp hz]
        linarith
      have hlast_eq := subIntervalLearnerLoss_ftl_sub_opt hL alg hℓ hb_gt_n.le le_rfl
        fun t ht1 ht2 ↦ (hnone_n t.1 (by rwa [htz_last]) (by omega)).2 t.2
      have hstep1 := ftlIntervalTrace_succ_of_lt leader ℓ
        (show tStart zLast ≤ n - 1 by omega) (by omega : n - 1 < n)
      have h1 := ftlStep_le_one hL hℓ (fun i x ↦ hL_Icc _ (hℓ i) x) (by omega : n - 1 < n)
      rw [hn_idx] at hstep1 h1
      have htr_nn := ftlIntervalTrace_nonneg hL hℓ (tStart zLast) n
      have hgN_nn : 0 ≤ g ((2 : ℝ) ^ zLast * Real.log m) := hg0 _ (by positivity)
      dsimp only [alg, ℓ, m, zLast] at *
      exact smallLoss_finish_bound hE _ hg0 v hv hlogb_bound (by linarith) (by linarith)
    | some tau_n =>
      rw [hsw_n] at hlast_body
      rcases hlast_body with ⟨htau1_n, htau2_n, htr1_n, htr2_n, hreg_n, hnone_n, hsome_n⟩
      simp only [htz_last, hstn1] at htau1_n htr1_n htr2_n hreg_n
      have hreg_last_le := subIntervalRegret_succ_le wcAlg hwc_any
        (fun i x ↦ hL_Icc _ (hℓ i) x) (by omega : tau_n + 1 ≤ n - 1) (by omega : n - 1 + 1 ≤ n)
      rw [hn_idx] at hreg_last_le
      have hdisj := epochStart_Ico_pairwiseDisjoint hep0 hep_step hn
        (fun z ↦ tauOf z + 1) fun z hz ↦ by
          by_cases hzl : z < zLast
          · rw [htau_lt z hzl]
            have := (Classical.choose_spec (hprev_reg z hzl)).2.1
            dsimp only [tStart] at *; omega
          · have : z = zLast := by omega
            subst this
            dsimp only [tStart] at htop
            rw [htau_top, hsw_n, show zLast + 1 = numEpochs by rfl, htop]; dsimp only; omega
      have hftl_sum := sum_ftlIntervalTrace_le_onlineRegret (Finset.range (zLast + 1)) hL hℓ
        tStart (fun z ↦ tauOf z + 1) hdisj
      rw [Finset.sum_range_succ, htau_top, hsw_n] at hftl_sum
      have hlast_sub := subIntervalLearnerLoss_epoch_sub_le hL hL_Icc alg wcAlg hℓ
        htau1_n (by omega : tau_n < n) le_rfl
        (fun t ht1 ht2 ↦ (hnone_n t.1 (by rwa [htz_last]) ht2).2 t.2)
        (fun t ht1 ht2 ht_sub ↦ ((hsome_n t.1 ht1 (by omega)).2 t.2).trans
          (wcSubAction_eq_sub leader hwc_any ℓ ht1 ht2 le_rfl ht_sub))
      have hmono_n := ftlIntervalTrace_mono_right hL hℓ (tStart zLast) (Nat.le_succ tau_n)
      dsimp only [alg, ℓ, m, zLast] at *
      exact smallLoss_finish_bound hE _ hg0 v hv hlogb_bound (by linarith) (by linarith)

private lemma subIntervalLearnerLoss_succ_of_lt {A : Type*} {n : ℕ}
    (alg : Fin n → (Fin n → A → ℝ) → A) (ℓ : Fin n → A → ℝ)
    {a t : ℕ} (hat : a ≤ t) (ht : t < n) :
    subIntervalLearnerLoss alg ℓ a (t + 1) =
      subIntervalLearnerLoss alg ℓ a t + ℓ ⟨t, ht⟩ (alg ⟨t, ht⟩ ℓ) := by
  rw [subIntervalLearnerLoss_split alg ℓ hat (Nat.le_succ t), add_right_inj,
    subIntervalLearnerLoss_def]
  have hsing : ({i : Fin n | t ≤ i.1 ∧ i.1 < t + 1} : Finset (Fin n)) = {⟨t, ht⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hsing, Finset.sum_singleton]

private lemma subIntervalLearnerLoss_succ_le_one {A : Type*} {n : ℕ}
    (alg : Fin n → (Fin n → A → ℝ) → A) {ℓ : Fin n → A → ℝ}
    (hℓ_Icc : ∀ i a, ℓ i a ∈ Set.Icc 0 1) {a t : ℕ} (hat : a ≤ t) :
    subIntervalLearnerLoss alg ℓ a (t + 1) ≤ subIntervalLearnerLoss alg ℓ a t + 1 := by
  by_cases ht : t < n
  · rw [subIntervalLearnerLoss_succ_of_lt alg ℓ hat ht]
    linarith [(hℓ_Icc ⟨t, ht⟩ (alg ⟨t, ht⟩ ℓ)).2]
  · rw [subIntervalLearnerLoss_def, subIntervalLearnerLoss_def]
    have hsame : ({i : Fin n | a ≤ i.1 ∧ i.1 < t + 1} : Finset (Fin n)) =
        ({i : Fin n | a ≤ i.1 ∧ i.1 < t} : Finset (Fin n)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := i.2; omega
    rw [hsame]; linarith

private lemma lossStateAux_inv {E : Type*} [Fintype E] {n : ℕ}
    (leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E)
    (wcAlg : ∀ k : ℕ, Fin k → (Fin k → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E)
    {g : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ x → 0 ≤ g x)
    (ℓ : Fin n → Convexity.StdSimplex ℝ E → ℝ) (hE : 2 ≤ Fintype.card E) (t : ℕ) :
    let st := lossStateAux leader wcAlg g ℓ (t + 1)
    let alg := smallLossSmartLossPolicy leader wcAlg g
    let Lz := (2 : ℝ) ^ st.1 * Real.log (Fintype.card E)
    st.2.1 ≤ t ∧
    st.2.2.2 = subIntervalLearnerLoss alg ℓ st.2.1 (t + 1) ∧
    (st.1 = (lossStateAux leader wcAlg g ℓ t).1 ∨
      st.1 = (lossStateAux leader wcAlg g ℓ t).1 + 1) ∧
    (st.2.1 = 0 ∨ (lossStateAux leader wcAlg g ℓ st.2.1).1 < st.1) ∧
    (match st.2.2.1 with
    | none =>
      ftlIntervalTrace leader ℓ st.2.1 t ≤ g Lz ∧
      (∀ s, st.2.1 ≤ s → s ≤ t → (lossStateAux leader wcAlg g ℓ (s + 1)).1 = st.1 ∧
        (∀ hs : s < n, alg ⟨s, hs⟩ ℓ = leader s ℓ))
    | some tau =>
      st.2.1 ≤ tau ∧ tau < t ∧
      ftlIntervalTrace leader ℓ st.2.1 tau ≤ g Lz ∧
      g Lz < ftlIntervalTrace leader ℓ st.2.1 (tau + 1) ∧
      subIntervalLearnerLoss alg ℓ st.2.1 t ≤
        Lz + 2 * min (ftlIntervalTrace leader ℓ st.2.1 t) (g Lz) + 1 ∧
      (∀ s, st.2.1 ≤ s → s ≤ tau → (lossStateAux leader wcAlg g ℓ (s + 1)).1 = st.1 ∧
        (∀ hs : s < n, alg ⟨s, hs⟩ ℓ = leader s ℓ)) ∧
      (∀ s, tau + 1 ≤ s → s ≤ t → (lossStateAux leader wcAlg g ℓ (s + 1)).1 = st.1 ∧
        (∀ hs : s < n, alg ⟨s, hs⟩ ℓ = wcSubAction leader wcAlg ℓ (tau + 1) s))) := by
  have hlog : 0 ≤ Real.log (Fintype.card E) := (log_card_pos hE).le
  set alg := smallLossSmartLossPolicy leader wcAlg g
  have hsucc : ∀ s, lossStateAux leader wcAlg g ℓ (s + 1) =
      (lossStep leader wcAlg g ℓ s (lossStateAux leader wcAlg g ℓ s)).1 := fun _ ↦ rfl
  have haddLoss : ∀ a s, a ≤ s → subIntervalLearnerLoss alg ℓ a s +
      (if hs : s < n then ℓ ⟨s, hs⟩
        (lossAction leader wcAlg g ℓ s (lossStateAux leader wcAlg g ℓ s)) else 0) =
      subIntervalLearnerLoss alg ℓ a (s + 1) := fun a s has ↦ by
    by_cases hs : s < n
    · rw [dite_eq_left_of_eq_true (eq_true hs), subIntervalLearnerLoss_succ_of_lt alg ℓ has hs]
      rfl
    · rw [dite_eq_right_of_eq_false (eq_false hs), add_zero, subIntervalLearnerLoss_def,
        subIntervalLearnerLoss_def]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := i.2; omega
  have hrLoss : ∀ s, (if hs : s < n then ℓ ⟨s, hs⟩
      (lossAction leader wcAlg g ℓ s (lossStateAux leader wcAlg g ℓ s)) else 0) =
      subIntervalLearnerLoss alg ℓ s (s + 1) := fun s ↦ by
    have h := haddLoss s s le_rfl; rwa [subIntervalLearnerLoss_of_le _ _ le_rfl, zero_add] at h
  induction t with
  | zero =>
    have hm0 : lossNextMode leader g ℓ 0 (0, 0, none, 0) = (0, 0, none, false) := by
      simp [lossNextMode]
    have ha0 : lossAction leader wcAlg g ℓ 0 (0, 0, none, 0) = leader 0 ℓ := by
      simp [lossAction, hm0]
    have hst1 : lossStateAux leader wcAlg g ℓ 1 =
        (0, 0, none, subIntervalLearnerLoss alg ℓ 0 1) := by
      rw [hsucc 0]; change (let m := lossNextMode leader g ℓ 0 (0, 0, none, 0)
        (m.1, m.2.1, m.2.2.1, if m.2.2.2 then _ else (0 : ℝ) + _)) = _
      rw [hm0]; dsimp; rw [zero_add, hrLoss 0]
    refine ⟨by rw [hst1], by rw [hst1], Or.inl (by rw [hst1]; rfl), Or.inl (by rw [hst1]), ?_⟩
    rw [hst1]
    refine ⟨by rw [ftlIntervalTrace_of_le _ _ le_rfl]; exact hg0 _ (by positivity),
      fun s _ hle ↦ ?_⟩
    have : s = 0 := by omega
    subst this; exact ⟨by rw [hst1], fun _ ↦ ha0⟩
  | succ t ih =>
    rcases ih with ⟨htz, hepL, _, hedge, hbody⟩
    set prev := lossStateAux leader wcAlg g ℓ (t + 1)
    set Lz := (2 : ℝ) ^ prev.1 * Real.log (Fintype.card E)
    set tr := ftlIntervalTrace leader ℓ prev.2.1 (t + 1)
    set thr := Lz + 2 * min tr (g Lz) + 1
    have hLz : 0 ≤ Lz := by positivity
    have hfalse : ∀ sw' : Option ℕ, lossNextMode leader g ℓ (t + 1) prev =
        (prev.1, prev.2.1, sw', false) → lossStateAux leader wcAlg g ℓ (t + 2) =
        (prev.1, prev.2.1, sw', subIntervalLearnerLoss alg ℓ prev.2.1 (t + 2)) := fun sw' hm ↦ by
      rw [hsucc (t + 1)]
      change (let m := lossNextMode leader g ℓ (t + 1) prev
        (m.1, m.2.1, m.2.2.1, if m.2.2.2 then _ else prev.2.2.2 + _)) = _
      rw [hm]; dsimp; rw [hepL, haddLoss prev.2.1 (t + 1) (by omega)]
    have htrue : lossNextMode leader g ℓ (t + 1) prev = (prev.1 + 1, t + 1, none, true) →
        lossStateAux leader wcAlg g ℓ (t + 2) =
        (prev.1 + 1, t + 1, none, subIntervalLearnerLoss alg ℓ (t + 1) (t + 2)) := fun hm ↦ by
      rw [hsucc (t + 1)]
      change (let m := lossNextMode leader g ℓ (t + 1) prev
        (m.1, m.2.1, m.2.2.1, if m.2.2.2 then _ else prev.2.2.2 + _)) = _
      rw [hm]; dsimp; rw [hrLoss (t + 1)]
    cases hsw : prev.2.2.1 with
    | none =>
      rw [hsw] at hbody; rcases hbody with ⟨htr_prev, hnone⟩
      by_cases hc : t + 1 = prev.2.1 ∨ tr ≤ g Lz
      · have hm : lossNextMode leader g ℓ (t + 1) prev = (prev.1, prev.2.1, none, false) := by
          rcases prev with ⟨z, tz, sw, epL⟩; dsimp at hsw; subst hsw
          simp [lossNextMode, hc, tr, Lz]
        have ha : lossAction leader wcAlg g ℓ (t + 1) prev = leader (t + 1) ℓ := by
          simp [lossAction, hm]
        have hnext := hfalse none hm
        refine ⟨by rw [hnext]; dsimp; omega, by rw [hnext], Or.inl (by rw [hnext]),
          by rw [hnext]; exact hedge, ?_⟩
        rw [hnext]; refine ⟨?_, fun s hs0 hle ↦ ?_⟩
        · rcases hc with heq | hle_tr
          · dsimp; rw [← heq, ftlIntervalTrace_of_le _ _ le_rfl]; exact hg0 _ hLz
          · exact hle_tr
        · rcases Nat.lt_or_eq_of_le hle with hlt | rfl
          · exact hnone s hs0 (Nat.lt_succ_iff.mp hlt)
          · exact ⟨by rw [hnext], fun _ ↦ ha⟩
      · have hgt : g Lz < tr := lt_of_not_ge fun h ↦ hc (Or.inr h)
        by_cases hc2 : prev.2.2.2 ≤ thr
        · have hm : lossNextMode leader g ℓ (t + 1) prev = (prev.1, prev.2.1, some t, false) := by
            rcases prev with ⟨z, tz, sw, epL⟩; dsimp at hsw; subst hsw
            simp [lossNextMode, hc, hc2, tr, Lz, thr]
          have ha : lossAction leader wcAlg g ℓ (t + 1) prev =
              wcSubAction leader wcAlg ℓ (t + 1) (t + 1) := by simp [lossAction, hm]
          have hnext := hfalse (some t) hm
          refine ⟨by rw [hnext]; dsimp; omega, by rw [hnext], Or.inl (by rw [hnext]),
            by rw [hnext]; exact hedge, ?_⟩
          rw [hnext]
          refine ⟨htz, Nat.lt_succ_self t, htr_prev, hgt, by rwa [hepL] at hc2,
            hnone, fun s _ hle ↦ ?_⟩
          have : s = t + 1 := by omega
          subst this; exact ⟨by rw [hnext], fun _ ↦ ha⟩
        · have hm : lossNextMode leader g ℓ (t + 1) prev = (prev.1 + 1, t + 1, none, true) := by
            rcases prev with ⟨z, tz, sw, epL⟩; dsimp at hsw; subst hsw
            simp [lossNextMode, hc, hc2, tr, Lz, thr]
          have ha : lossAction leader wcAlg g ℓ (t + 1) prev = leader (t + 1) ℓ := by
            simp [lossAction, hm]
          have hnext := htrue hm
          refine ⟨by rw [hnext], by rw [hnext], Or.inr (by rw [hnext]),
            Or.inr (by rw [hnext]; dsimp; exact Nat.lt_succ_self _), ?_⟩
          rw [hnext]
          refine ⟨by rw [ftlIntervalTrace_of_le _ _ le_rfl]; exact hg0 _ (by positivity),
            fun s hs0 hle ↦ ?_⟩
          dsimp at hs0; have : s = t + 1 := by omega
          subst this; exact ⟨by rw [hnext], fun _ ↦ ha⟩
    | some tau =>
      rw [hsw] at hbody; rcases hbody with ⟨htau1, htau2, htr1, htr2, _, hnone, hsome⟩
      by_cases hc2 : prev.2.2.2 ≤ thr
      · have hm : lossNextMode leader g ℓ (t + 1) prev =
            (prev.1, prev.2.1, some tau, false) := by
          rcases prev with ⟨z, tz, sw, epL⟩; dsimp at hsw; subst hsw
          simp [lossNextMode, hc2, tr, Lz, thr]
        have ha : lossAction leader wcAlg g ℓ (t + 1) prev =
            wcSubAction leader wcAlg ℓ (tau + 1) (t + 1) := by simp [lossAction, hm]
        have hnext := hfalse (some tau) hm
        refine ⟨by rw [hnext]; dsimp; omega, by rw [hnext], Or.inl (by rw [hnext]),
          by rw [hnext]; exact hedge, ?_⟩
        rw [hnext]
        refine ⟨htau1, Nat.lt_succ_of_lt htau2, htr1, htr2, by rwa [hepL] at hc2,
          hnone, fun s hs0 hle ↦ ?_⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | rfl
        · exact hsome s hs0 (Nat.lt_succ_iff.mp hlt)
        · exact ⟨by rw [hnext], fun _ ↦ ha⟩
      · have hm : lossNextMode leader g ℓ (t + 1) prev = (prev.1 + 1, t + 1, none, true) := by
          rcases prev with ⟨z, tz, sw, epL⟩; dsimp at hsw; subst hsw
          simp [lossNextMode, hc2, tr, Lz, thr]
        have ha : lossAction leader wcAlg g ℓ (t + 1) prev = leader (t + 1) ℓ := by
          simp [lossAction, hm]
        have hnext := htrue hm
        refine ⟨by rw [hnext], by rw [hnext], Or.inr (by rw [hnext]),
          Or.inr (by rw [hnext]; dsimp; exact Nat.lt_succ_self _), ?_⟩
        rw [hnext]
        refine ⟨by rw [ftlIntervalTrace_of_le _ _ le_rfl]; exact hg0 _ (by positivity),
          fun s hs0 hle ↦ ?_⟩
        dsimp at hs0; have : s = t + 1 := by omega
        subst this; exact ⟨by rw [hnext], fun _ ↦ ha⟩

/-- **Sharp small-loss instance-optimality bound for `smallLossSmartLossPolicy`**: on any
$[0, 1]$-valued expert loss sequence $v$ with $m = |E| \ge 2$ and best expert loss $L^*$,
regret is at most $2 \min(\mathrm{Reg}(\mathrm{FTL}), \sum_{z=0}^{\lfloor \log_2(1 + L^*/\log m)
\rfloor + 1} g(2^z \log m)) + 2 \log_2(1 + L^*/\log m) + 2$. -/
theorem onlineRegret_smallLossSmartLoss_le {E : Type*} [Fintype E] [Nonempty E]
    (hE : 2 ≤ Fintype.card E) {n : ℕ}
    {leader : ℕ → (Fin n → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E}
    (hL : IsLeaderRule (simplexLinearLosses E) leader)
    {wcAlg : ∀ k : ℕ, Fin k → (Fin k → Convexity.StdSimplex ℝ E → ℝ) → Convexity.StdSimplex ℝ E}
    (hwc_any : IsAnytimePolicy wcAlg) {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hwc_bound : ∀ k (u : Fin k → E → ℝ), (∀ t e, u t e ∈ Set.Icc 0 1) →
      onlineRegret (wcAlg k) (fun t ↦ simplexLinearLoss (u t)) ≤ g (bestExpertLoss u))
    (v : Fin n → E → ℝ) (hv : ∀ t e, v t e ∈ Set.Icc 0 1) :
    onlineRegret (smallLossSmartLossPolicy leader wcAlg g) (fun t ↦ simplexLinearLoss (v t)) ≤
      2 * min (onlineRegret (ftlFromLeader leader) (fun t ↦ simplexLinearLoss (v t)))
        (∑ z ∈ Finset.range (smallLossEpochBound (Fintype.card E) (bestExpertLoss v) + 1),
          g ((2 : ℝ) ^ z * Real.log (Fintype.card E))) +
      2 * Real.logb 2 (1 + bestExpertLoss v / Real.log (Fintype.card E)) + 2 := by
  set ℓ : Fin n → Convexity.StdSimplex ℝ E → ℝ := fun t ↦ simplexLinearLoss (v t)
  set m := Fintype.card E; set Lstar := bestExpertLoss v
  have hg0 : ∀ x, 0 ≤ x → 0 ≤ g x := fun _ hx ↦ g_nonneg_of_wc_bound hg_mono hwc_bound hx
  have hℓ : ∀ i, ℓ i ∈ simplexLinearLosses E := fun i ↦ ⟨v i, hv i, rfl⟩
  have hL_Icc : ∀ f ∈ simplexLinearLosses E, ∀ a, f a ∈ Set.Icc 0 1 := by
    intro f hf a
    have hf' : ∃ u : E → ℝ, (∀ e, u e ∈ Set.Icc 0 1) ∧ f = simplexLinearLoss u := hf
    rcases hf' with ⟨u, hu, rfl⟩
    exact simplexLinearLoss_mem_Icc hu a
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsum_nn : 0 ≤ ∑ z ∈ Finset.range (smallLossEpochBound m Lstar + 1),
        g ((2 : ℝ) ^ z * Real.log m) := Finset.sum_nonneg fun z _ ↦ hg0 _ (by positivity)
    have hlogb_nn := logb_pos_bound hE (bestExpertLoss_nonneg fun t e ↦ (hv t e).1)
    rw [onlineRegret_zero, onlineRegret_zero, min_eq_left hsum_nn]
    linarith
  · set alg := smallLossSmartLossPolicy leader wcAlg g
    set ep : ℕ → ℕ := fun t ↦ (lossStateAux leader wcAlg g ℓ (t + 1)).1
    have hep0 : ep 0 = 0 := by simp [ep, lossStateAux, lossStep, lossNextMode]
    have hep_step : ∀ t, ep (t + 1) = ep t ∨ ep (t + 1) = ep t + 1 := fun t ↦
      (lossStateAux_inv leader wcAlg hg0 ℓ hE (t + 1)).2.2.1
    set zLast := ep (n - 1); set numEpochs := zLast + 1; set tStart := epochStart ep n
    have h0 : tStart 0 = 0 := epochStart_zero ep n
    have htop : tStart numEpochs = n := epochStart_top ep hn hep_step
    have hmono : ∀ z < numEpochs, tStart z < tStart (z + 1) := fun z hz ↦
      epochStart_lt_succ hep0 hep_step hn (Nat.lt_succ_iff.mp hz)
    have htz_eq : ∀ z < numEpochs,
        (lossStateAux leader wcAlg g ℓ (tStart (z + 1))).2.1 = tStart z :=
      state_tz_eq_epochStart (tz := fun k ↦ (lossStateAux leader wcAlg g ℓ k).2.1)
        hn hep0 hep_step fun z hz ↦ by
        have hbm1_lt := epochStart_succ_sub_one_lt hep0 hep_step hn (Nat.lt_succ_iff.mp hz)
        have hgt : epochStart ep n z < epochStart ep n (z + 1) := hmono z hz
        have hep_bm1 := (epochStart_mem_iff hep0 hep_step hn (Nat.lt_succ_iff.mp hz) hbm1_lt).mp
          ⟨by omega, by omega⟩
        have hb_eq : epochStart ep n (z + 1) - 1 + 1 = epochStart ep n (z + 1) := by omega
        have hinv := lossStateAux_inv leader wcAlg hg0 ℓ hE (epochStart ep n (z + 1) - 1)
        rw [hb_eq] at hinv
        rcases hinv with ⟨htz_le, _, _, hedge, hbody⟩
        have hst1 : (lossStateAux leader wcAlg g ℓ (epochStart ep n (z + 1))).1 = z := by
          have h1 : (lossStateAux leader wcAlg g ℓ (epochStart ep n (z + 1) - 1 + 1)).1 = z :=
            hep_bm1
          rwa [hb_eq] at h1
        have hep_tz : ep (lossStateAux leader wcAlg g ℓ (epochStart ep n (z + 1))).2.1 = z := by
          cases hsw : (lossStateAux leader wcAlg g ℓ (epochStart ep n (z + 1))).2.2.1 with
          | none =>
            rw [hsw] at hbody
            exact ((hbody.2 _ le_rfl htz_le).1).trans hst1
          | some _ =>
            rw [hsw] at hbody
            exact ((hbody.2.2.2.2.2.1 _ le_rfl hbody.1).1).trans hst1
        refine ⟨htz_le, hep_tz, ?_⟩
        by_cases h0s : (lossStateAux leader wcAlg g ℓ (epochStart ep n (z + 1))).2.1 = 0
        · exact Or.inl h0s
        · right
          rcases hedge with h | hlt
          · exact absurd h h0s
          · have h1 : (lossStateAux leader wcAlg g ℓ (epochStart ep n (z + 1))).2.1 - 1 + 1 =
              (lossStateAux leader wcAlg g ℓ (epochStart ep n (z + 1))).2.1 := by omega
            dsimp only [ep]
            rw [h1]
            exact hlt.trans_eq hst1
    have hsub_loss : ∀ z < zLast,
        (2 : ℝ) ^ z * Real.log m <
          optPrefixLoss ℓ (tStart (z + 1)) - optPrefixLoss ℓ (tStart z) :=
      fun z hz ↦ by
        have hb_pos := epochStart_pos_spec hep0 hep_step hn (by omega : 1 ≤ z + 1) (by omega)
        set b := tStart (z + 1)
        have hb_pos1 : 0 < b := hb_pos.1
        have hb_lt : b < n := hb_pos.2.1
        have hidx : b - 1 + 1 = b := by omega
        have hinv := lossStateAux_inv leader wcAlg hg0 ℓ hE (b - 1)
        rw [hidx] at hinv
        rcases hinv with ⟨htz_le, hepL, _, _, hbody⟩
        have htz := htz_eq z (by omega)
        set st := lossStateAux leader wcAlg g ℓ b
        have hst1 : st.1 = z := by
          have h1 : (lossStateAux leader wcAlg g ℓ (b - 1 + 1)).1 = z + 1 - 1 := hb_pos.2.2.2
          rw [hidx] at h1; dsimp only [st, b, tStart] at *; omega
        have hep_b : (lossStep leader wcAlg g ℓ b st).1.1 = z + 1 := hb_pos.2.2.1
        set Lz := (2 : ℝ) ^ z * Real.log m
        have hgLz : 0 ≤ g Lz := hg0 _ (by positivity)
        have hexit : Lz + 2 * min (ftlIntervalTrace leader ℓ (tStart z) b) (g Lz) + 1 <
            subIntervalLearnerLoss alg ℓ (tStart z) b := by
          by_contra hle; have hle' := not_lt.mp hle; rw [← htz, ← hepL] at hle'
          rcases st with ⟨z', tz', sw', epL'⟩; dsimp at hst1 htz hle'; subst hst1
          cases sw' <;> (dsimp [lossStep, lossNextMode] at hep_b; split_ifs at hep_b <;> linarith)
        cases hsw : st.2.2.1 with
        | none =>
          rw [hsw] at hbody; rcases hbody with ⟨htr_bm1, hnone⟩
          have hftl_eq := subIntervalLearnerLoss_ftl_sub_opt hL alg hℓ
            (hmono z (by omega)).le hb_lt.le fun t ht1 ht2 ↦
              (hnone t.1 (by rwa [htz]) (by omega)).2 t.2
          have htr_nn := ftlIntervalTrace_nonneg hL hℓ (tStart z) b
          have hstep1 := ftlIntervalTrace_succ_of_lt leader ℓ
            (show tStart z ≤ b - 1 by rw [← htz]; exact htz_le) (by omega : b - 1 < n)
          have h1 := ftlStep_le_one hL hℓ (fun i x ↦ hL_Icc _ (hℓ i) x) (by omega : b - 1 < n)
          rw [hidx] at hstep1 h1; simp only [htz, hst1] at htr_bm1
          dsimp only [b, Lz, m] at *
          rcases le_total (ftlIntervalTrace leader ℓ (tStart z) (tStart (z + 1)))
              (g ((2 : ℝ) ^ z * Real.log (Fintype.card E))) with hmin | hmin <;>
            [rw [min_eq_left hmin] at hexit; rw [min_eq_right hmin] at hexit] <;> linarith
        | some tau =>
          rw [hsw] at hbody; rcases hbody with ⟨htau1, _, htr1, htr2, _, hnone, hsome⟩
          simp only [htz, hst1] at htau1 htr1 htr2
          have htr_b : g Lz < ftlIntervalTrace leader ℓ (tStart z) b :=
            htr2.trans_le (ftlIntervalTrace_mono_right hL hℓ _ (by omega))
          rw [min_eq_right htr_b.le] at hexit
          have hsub_le := subIntervalLearnerLoss_epoch_sub_le hL hL_Icc alg wcAlg hℓ
            htau1 (by omega : tau < b) hb_lt.le
            (fun t ht1 ht2 ↦ (hnone t.1 (by rwa [htz]) ht2).2 t.2)
            (fun t ht1 ht2 ht_sub ↦ ((hsome t.1 ht1 (by omega)).2 t.2).trans
              (wcSubAction_eq_sub leader hwc_any ℓ ht1 ht2 hb_lt.le ht_sub))
          by_cases hwc_gt : g Lz < subIntervalRegret wcAlg ℓ (tau + 1) b
          · exact wc_contradiction_epoch_opt hg_mono hwc_bound v hv
              (by omega) (by omega) hb_lt.le hwc_gt
          · have hwc_le := not_lt.mp hwc_gt
            dsimp only [b, Lz, m] at *
            linarith
    have hlogb_bound := zLast_logb_of_epoch_lower hE v hv hep0 hep_step hn hsub_loss
    have hn_idx : n - 1 + 1 = n := by omega
    have hprev_reg : ∀ z < zLast,
        subIntervalLearnerLoss alg ℓ (tStart z) (tStart (z + 1)) -
          (optPrefixLoss ℓ (tStart (z + 1)) - optPrefixLoss ℓ (tStart z)) ≤
        2 * min (ftlIntervalTrace leader ℓ (tStart z) (tStart (z + 1)))
          (g ((2 : ℝ) ^ z * Real.log m)) + 2 := fun z hzl ↦ by
      have hz : z < numEpochs := Nat.lt_succ_of_lt hzl
      set b := tStart (z + 1); set Lz := (2 : ℝ) ^ z * Real.log m
      have hgLz : 0 ≤ g Lz := hg0 _ (by positivity)
      have hb_pos := epochStart_pos_spec hep0 hep_step hn (by omega : 1 ≤ z + 1) (by omega)
      have hb_le : b ≤ n := hb_pos.2.1.le; have hb_gt : tStart z < b := hmono z hz
      have hidx : b - 1 + 1 = b := by omega
      have hinv := lossStateAux_inv leader wcAlg hg0 ℓ hE (b - 1)
      rw [hidx] at hinv; rcases hinv with ⟨htz_le, _, _, _, hbody⟩
      have htz := htz_eq z hz; set st := lossStateAux leader wcAlg g ℓ b
      have hst1 : st.1 = z := by
        have h1 : (lossStateAux leader wcAlg g ℓ (b - 1 + 1)).1 = z + 1 - 1 := hb_pos.2.2.2
        rw [hidx] at h1; dsimp only [st, b, tStart] at *; omega
      cases hsw : st.2.2.1 with
      | none =>
        rw [hsw] at hbody; rcases hbody with ⟨htr_bm1, hnone⟩
        have hftl_eq := subIntervalLearnerLoss_ftl_sub_opt hL alg hℓ hb_gt.le hb_le
          fun t ht1 ht2 ↦ (hnone t.1 (by rwa [htz]) (by omega)).2 t.2
        have htr_nn := ftlIntervalTrace_nonneg hL hℓ (tStart z) b
        have hstep1 := ftlIntervalTrace_succ_of_lt leader ℓ
          (show tStart z ≤ b - 1 by rw [← htz]; exact htz_le) (by omega : b - 1 < n)
        have h1 := ftlStep_le_one hL hℓ (fun i x ↦ hL_Icc _ (hℓ i) x) (by omega : b - 1 < n)
        rw [hidx] at hstep1 h1; simp only [htz, hst1] at htr_bm1
        dsimp only [b, Lz, m] at *
        rcases le_total (ftlIntervalTrace leader ℓ (tStart z) (tStart (z + 1)))
            (g ((2 : ℝ) ^ z * Real.log (Fintype.card E))) with hmin | hmin <;>
          [rw [min_eq_left hmin]; rw [min_eq_right hmin]] <;> linarith
      | some _ =>
        rw [hsw] at hbody; rcases hbody with ⟨_, _, _, _, hloss_bm1, _, _⟩
        simp only [htz, hst1] at hloss_bm1
        have hloss_b := subIntervalLearnerLoss_succ_le_one alg (fun i x ↦ hL_Icc _ (hℓ i) x)
          (show tStart z ≤ b - 1 by rw [← htz]; exact htz_le)
        rw [hidx] at hloss_b
        have hmin_mono : min (ftlIntervalTrace leader ℓ (tStart z) (b - 1)) (g Lz) ≤
            min (ftlIntervalTrace leader ℓ (tStart z) b) (g Lz) :=
          min_le_min_right _ (ftlIntervalTrace_mono_right hL hℓ _ (by omega))
        have hsub_z := hsub_loss z hzl
        dsimp only [alg, b, Lz, m] at *
        linarith
    have hsum_prev : ∑ z ∈ Finset.range zLast,
        (subIntervalLearnerLoss alg ℓ (tStart z) (tStart (z + 1)) -
          (optPrefixLoss ℓ (tStart (z + 1)) - optPrefixLoss ℓ (tStart z))) ≤
        2 * (∑ z ∈ Finset.range zLast, min (ftlIntervalTrace leader ℓ (tStart z) (tStart (z + 1)))
          (g ((2 : ℝ) ^ z * Real.log m))) + 2 * (zLast : ℝ) := by
      have hp := Finset.sum_le_sum fun z hz ↦ hprev_reg z (Finset.mem_range.mp hz)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hp
      linarith
    have hdisj := epochStart_Ico_pairwiseDisjoint hep0 hep_step hn
      (fun z ↦ tStart (z + 1)) fun _ _ ↦ le_rfl
    have hftl_tot := sum_ftlIntervalTrace_le_onlineRegret (Finset.range (zLast + 1)) hL hℓ
      tStart (fun z ↦ tStart (z + 1)) hdisj
    rw [Finset.sum_range_succ, htop] at hftl_tot
    have hprev_min_ftl : ∑ z ∈ Finset.range zLast,
        min (ftlIntervalTrace leader ℓ (tStart z) (tStart (z + 1)))
          (g ((2 : ℝ) ^ z * Real.log m)) ≤
        ∑ z ∈ Finset.range zLast, ftlIntervalTrace leader ℓ (tStart z) (tStart (z + 1)) :=
      Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
    have hprev_min_g : ∑ z ∈ Finset.range zLast,
        min (ftlIntervalTrace leader ℓ (tStart z) (tStart (z + 1)))
          (g ((2 : ℝ) ^ z * Real.log m)) ≤
        ∑ z ∈ Finset.range zLast, g ((2 : ℝ) ^ z * Real.log m) :=
      Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
    have hsum_g_succ := Finset.sum_range_succ (fun z ↦ g ((2 : ℝ) ^ z * Real.log m)) zLast
    have hb_gt_n : tStart zLast < n := by
      have h := hmono zLast (Nat.lt_succ_self zLast)
      rwa [show zLast + 1 = numEpochs by rfl, htop] at h
    have hinv_n := lossStateAux_inv leader wcAlg hg0 ℓ hE (n - 1)
    rw [hn_idx] at hinv_n; rcases hinv_n with ⟨htz_n, _, _, _, hbody_n⟩
    have htz_last := htz_eq zLast (Nat.lt_succ_self zLast)
    rw [show zLast + 1 = numEpochs by rfl, htop] at htz_last
    set stn := lossStateAux leader wcAlg g ℓ n
    have hstn1 : stn.1 = zLast := by simp [stn, zLast, ep, hn_idx]
    set LzN := (2 : ℝ) ^ zLast * Real.log m
    have hreg_split : onlineRegret alg ℓ = (∑ z ∈ Finset.range zLast,
        (subIntervalLearnerLoss alg ℓ (tStart z) (tStart (z + 1)) -
          (optPrefixLoss ℓ (tStart (z + 1)) - optPrefixLoss ℓ (tStart z)))) +
        (subIntervalLearnerLoss alg ℓ (tStart zLast) n -
          (optPrefixLoss ℓ n - optPrefixLoss ℓ (tStart zLast))) := by
      rw [onlineRegret_eq_sum_epochRegret alg ℓ tStart h0 htop fun z hz ↦ (hmono z hz).le,
        show numEpochs = zLast + 1 by rfl, Finset.sum_range_succ,
        show zLast + 1 = numEpochs by rfl, htop]
    cases hsw_n : stn.2.2.1 with
    | none =>
      rw [hsw_n] at hbody_n; rcases hbody_n with ⟨htr_nm1, hnone_n⟩
      have hftl_eq := subIntervalLearnerLoss_ftl_sub_opt hL alg hℓ hb_gt_n.le le_rfl
        fun t ht1 ht2 ↦ (hnone_n t.1 (by rwa [htz_last]) (by omega)).2 t.2
      have htr_nn := ftlIntervalTrace_nonneg hL hℓ (tStart zLast) n
      have hstep1 := ftlIntervalTrace_succ_of_lt leader ℓ
        (show tStart zLast ≤ n - 1 by rw [← htz_last]; exact htz_n) (by omega : n - 1 < n)
      have h1 := ftlStep_le_one hL hℓ (fun i x ↦ hL_Icc _ (hℓ i) x) (by omega : n - 1 < n)
      rw [hn_idx] at hstep1 h1; simp only [htz_last, hstn1] at htr_nm1
      have hgN_nn : 0 ≤ g LzN := hg0 _ (by positivity)
      dsimp only [alg, ℓ, m, zLast, LzN] at *
      exact smallLoss_finish_bound hE _ hg0 v hv hlogb_bound (by linarith) (by linarith)
    | some tau =>
      rw [hsw_n] at hbody_n
      rcases hbody_n with ⟨htau1, _, htr1, htr2, hloss_nm1, hnone_n, hsome_n⟩
      simp only [htz_last, hstn1] at htau1 htr1 htr2 hloss_nm1
      have htr_n : g LzN < ftlIntervalTrace leader ℓ (tStart zLast) n :=
        htr2.trans_le (ftlIntervalTrace_mono_right hL hℓ _ (by omega))
      by_cases hL_le : LzN ≤ optPrefixLoss ℓ n - optPrefixLoss ℓ (tStart zLast)
      · have hloss_n := subIntervalLearnerLoss_succ_le_one alg (fun i x ↦ hL_Icc _ (hℓ i) x)
          (show tStart zLast ≤ n - 1 by rw [← htz_last]; exact htz_n)
        rw [hn_idx] at hloss_n
        have hmin_le1 : min (ftlIntervalTrace leader ℓ (tStart zLast) (n - 1)) (g LzN) ≤
            ftlIntervalTrace leader ℓ (tStart zLast) n :=
          (min_le_left _ _).trans (ftlIntervalTrace_mono_right hL hℓ _ (by omega))
        have hmin_le2 : min (ftlIntervalTrace leader ℓ (tStart zLast) (n - 1)) (g LzN) ≤ g LzN :=
          min_le_right _ _
        have hz1_logb : (zLast : ℝ) + 1 ≤ Real.logb 2 (1 + Lstar / Real.log m) := by
          have hsum_all : ∑ z ∈ Finset.range (zLast + 1), (2 : ℝ) ^ z * Real.log m ≤ Lstar := by
            rw [Finset.sum_range_succ]
            have hprev_sum' : ∑ z ∈ Finset.range zLast, (2 : ℝ) ^ z * Real.log m ≤
                optPrefixLoss ℓ (tStart zLast) := by
              have hs := Finset.sum_le_sum fun z hz ↦ (hsub_loss z (Finset.mem_range.mp hz)).le
              rwa [Finset.sum_range_sub (fun k ↦ optPrefixLoss ℓ (tStart k)) zLast,
                h0, optPrefixLoss_zero, sub_zero] at hs
            rw [show Lstar = optPrefixLoss ℓ n from bestExpertLoss_eq_optPrefixLoss v]
            linarith
          have hlog : 0 < Real.log m := log_card_pos hE
          have h1 : (∑ z ∈ Finset.range (zLast + 1), (2 : ℝ) ^ z) * Real.log m ≤ Lstar := by
            rwa [Finset.sum_mul]
          rw [geom_sum_two_eq] at h1
          have h2 : (2 : ℝ) ^ (zLast + 1) - 1 ≤ Lstar / Real.log m := (le_div_iff₀ hlog).mpr h1
          have h3 : (2 : ℝ) ^ ((zLast : ℝ) + 1) ≤ 1 + Lstar / Real.log m := by
            rw [show ((zLast : ℝ) + 1) = ((zLast + 1 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast]
            linarith
          exact (Real.le_logb_iff_rpow_le (by norm_num)
            (by linarith [show (0 : ℝ) < 2 ^ (zLast + 1) by positivity])).mpr h3
        have hsum_g_sub : ∑ z ∈ Finset.range (zLast + 1), g ((2 : ℝ) ^ z * Real.log m) ≤
            ∑ z ∈ Finset.range (smallLossEpochBound m Lstar + 1),
              g ((2 : ℝ) ^ z * Real.log m) :=
          Finset.sum_le_sum_of_subset_of_nonneg (range_zLast_subset_epochBound hlogb_bound)
            fun _ _ _ ↦ hg0 _ (by positivity)
        dsimp only [alg, ℓ, m, Lstar, zLast, LzN] at *
        rcases le_total (onlineRegret (ftlFromLeader leader) (fun t ↦ simplexLinearLoss (v t)))
            (∑ z ∈ Finset.range (smallLossEpochBound (Fintype.card E) (bestExpertLoss v) + 1),
              g ((2 : ℝ) ^ z * Real.log (Fintype.card E))) with hmin | hmin <;>
          [rw [min_eq_left hmin]; rw [min_eq_right hmin]] <;> linarith
      · have hsub_le := subIntervalLearnerLoss_epoch_sub_le hL hL_Icc alg wcAlg hℓ
          htau1 (by omega : tau < n) le_rfl
          (fun t ht1 ht2 ↦ (hnone_n t.1 (by rwa [htz_last]) ht2).2 t.2)
          (fun t ht1 ht2 ht_sub ↦ ((hsome_n t.1 ht1 (by omega)).2 t.2).trans
            (wcSubAction_eq_sub leader hwc_any ℓ ht1 ht2 le_rfl ht_sub))
        have hwc_le : subIntervalRegret wcAlg ℓ (tau + 1) n ≤ g LzN := by
          by_contra hgt
          exact hL_le (wc_contradiction_epoch_opt hg_mono hwc_bound v hv
            (by omega) (by omega) le_rfl (not_le.mp hgt)).le
        dsimp only [alg, ℓ, m, zLast, LzN] at *
        exact smallLoss_finish_bound hE _ hg0 v hv hlogb_bound (by linarith) (by linarith)

end SmallLossTheorems

end Papers.arxiv_2402_17720
