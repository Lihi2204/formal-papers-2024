module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhimanyu Pallavi Sudhir, Long Tran-Thanh,
   "Betting on what is neither verifiable nor falsifiable", arXiv:2402.14021,
   https://arxiv.org/abs/2402.14021. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14021.Market

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Agent Phase Transitions and Trajectory Invariants

Derives single-agent phase update lemmas (`phase1`, `phase2`, `phase3`), affordability demand
bounds (`effDemand_eval_ge_neg_inv`, `mul_effDemand_eval_le_inv_top`), and multi-round trajectory
invariants for the polynomial-time test agents (`buyOnlyAgent`, `buySellAgent`, `buyPlayAgent`,
`passiveBuyer`) used in `Results.lean`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_14021

namespace VFMarket

variable {env : ℕ → ℕ → Bool}

/-! ### Part 1: Single-Agent Phase Update Lemmas and Affordability Bounds -/

theorem effDemand_eval_ge_neg_inv (M : VFMarket env) (t k : ℕ) (inv : Inventory) (P : Sentence)
    {p : ℚ} (hnn : 0 ≤ inv P) (hp1 : p ≤ 1) :
    -inv P ≤ (M.effDemand t k inv P).eval p := by
  by_cases h : k < t + 1 ∧ M.canAfford t k inv = true ∧ IsTradable P
  · obtain ⟨hk, haff, hPt⟩ := h
    rw [M.effDemand_of_afford hk haff hPt]
    rw [M.canAfford_eq_true_iff] at haff
    by_cases hmem : P ∈ ((M.father.agent k).1.trader t inv).support
    · have hms := haff.1 P hmem hPt
      have hge := DemandSchedule.neg_eval_le_maxSell ((M.father.agent k).1.trader t inv P) hp1
      linarith
    · have h0 : (M.father.agent k).1.trader t inv P = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0, DemandSchedule.eval_zero_schedule]
      linarith
  · rw [M.effDemand_of_not_afford h, DemandSchedule.eval_zero_schedule]
    linarith

theorem mul_effDemand_eval_le_inv_top (M : VFMarket env) (t k : ℕ) (inv : Inventory) (P : Sentence)
    {p : ℚ} (hnn : 0 ≤ inv Sentence.top) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (M.effDemand t k inv P).eval p ≤ inv Sentence.top := by
  by_cases h : k < t + 1 ∧ M.canAfford t k inv = true ∧ IsTradable P
  · obtain ⟨hk, haff, hPt⟩ := h
    rw [M.effDemand_of_afford hk haff hPt]
    rw [M.canAfford_eq_true_iff] at haff
    by_cases hmem : P ∈ ((M.father.agent k).1.trader t inv).support
    · have hmemf : P ∈ ((M.father.agent k).1.trader t inv).support.filter IsTradable :=
        Finset.mem_filter.mpr ⟨hmem, hPt⟩
      have hle_sum : ((M.father.agent k).1.trader t inv P).maxBuyCost ≤
          ∑ Q ∈ ((M.father.agent k).1.trader t inv).support.filter IsTradable,
            ((M.father.agent k).1.trader t inv Q).maxBuyCost :=
        Finset.single_le_sum (f := fun Q => ((M.father.agent k).1.trader t inv Q).maxBuyCost)
          (fun Q _ => DemandSchedule.maxBuyCost_nonneg _) hmemf
      have hcost := DemandSchedule.mul_eval_le_maxBuyCost
        ((M.father.agent k).1.trader t inv P) hp0 hp1
      linarith [haff.2]
    · have h0 : (M.father.agent k).1.trader t inv P = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0, DemandSchedule.eval_zero_schedule, mul_zero]
      exact hnn
  · rw [M.effDemand_of_not_afford h, DemandSchedule.eval_zero_schedule, mul_zero]
    exact hnn

theorem phase1_single_tradable_trader (M : VFMarket env) (t k : ℕ) (invs : ℕ → Inventory)
    {P : Sentence} (hP : IsTradable P) (d : DemandSchedule)
    (hk : k < t + 1)
    (htr : (M.father.agent k).1.trader t (invs k) = Finsupp.single P d)
    (hsell : d.maxSell ≤ invs k P)
    (hbuy : d.maxBuyCost ≤ invs k Sentence.top) :
    M.canAfford t k (invs k) = true ∧
    M.phase1 t invs k =
      invs k + Finsupp.single P (d.eval (M.eqPriceAt t invs P)) -
        Finsupp.single Sentence.top (M.eqPriceAt t invs P * d.eval (M.eqPriceAt t invs P)) := by
  have haff : M.canAfford t k (invs k) = true := by
    rw [M.canAfford_eq_true_iff, htr]
    refine ⟨fun Q hQ _ => ?_, ?_⟩
    · have hQP : Q = P := Finset.mem_singleton.mp (Finsupp.support_single_subset hQ)
      subst hQP; simpa using hsell
    · by_cases hd0 : d = 0
      · subst hd0
        have h0 : (0 : ℚ) ≤ invs k Sentence.top :=
          le_trans (DemandSchedule.maxBuyCost_nonneg 0) hbuy
        simpa using h0
      · have hsupp : (Finsupp.single P d).support = {P} := by simp [Finsupp.support_single, hd0]
        rw [hsupp, Finset.filter_singleton]
        simp [hP, hbuy]
  refine ⟨haff, ?_⟩
  rw [M.phase1_of_single_trader t k invs hP d hk htr,
    M.effDemand_of_afford hk haff hP, htr, Finsupp.single_eq_same]

theorem phase2_unchanged_of_trivial_player_no_pi (M : VFMarket env) (t k : ℕ)
    (invs : ℕ → Inventory) (hk : k < t + 1)
    (hpl : ∀ P l, (M.father.agent k).1.player t P l = none)
    (hnopi : ∀ P, P.IsPi → invs k P = 0) :
    M.phase2 t invs k = invs k := by
  rw [M.phase2_of_lt hk]
  have hzero : ∑ P ∈ (invs k).support, M.moveDelta t invs k P = 0 := by
    refine Finset.sum_eq_zero fun P hP => ?_
    cases P with
    | delta0 φ => exact M.moveDelta_of_isDelta0 t invs k (P := .delta0 φ) trivial
    | quant pol r body =>
      cases pol
      · rw [M.moveDelta_of_isSigma t invs k (P := .quant .sigma r body) trivial]
        exact Finset.sum_eq_zero fun l _ => by simp [hpl _ l]
      · exact absurd (hnopi (.quant .pi r body) trivial) (Finsupp.mem_support_iff.mp hP)
  rw [hzero, add_zero]

theorem phase2_buyPlay_sigma (M : VFMarket env) (t k : ℕ) (invs : ℕ → Inventory)
    (hk : k < t + 1) (hnn : ∀ Q, 0 ≤ invs k Q)
    {P : Sentence} (hP : P.IsSigma) (S : Finset ℕ)
    (hpl : ∀ Q l, (M.father.agent k).1.player t Q l =
      if Q = P ∧ l = fooLabel then some S else none)
    (hlbl : (M.father.agent k).1.labeler = constFooLabeler)
    (hnopi : ∀ Q, Q.IsPi → invs k Q = 0) :
    M.phase2 t invs k =
      invs k + Finsupp.single (P.play S) (invs k P) - Finsupp.single P (invs k P) := by
  rw [M.phase2_of_lt hk]
  have hfoo_mem : fooLabel ∈ M.playerSupp t k P :=
    M.mem_playerSupp_of_isSome t k P fooLabel (by simp [hpl])
  have hmd_other : ∀ Q ∈ (invs k).support, Q ≠ P → M.moveDelta t invs k Q = 0 := by
    intro Q hQ hQP
    cases Q with
    | delta0 φ => exact M.moveDelta_of_isDelta0 t invs k (P := .delta0 φ) trivial
    | quant pol r body =>
      cases pol
      · rw [M.moveDelta_of_isSigma t invs k (P := .quant .sigma r body) trivial]
        exact Finset.sum_eq_zero fun l _ => by simp [hpl _ l, hQP]
      · exact absurd (hnopi (.quant .pi r body) trivial) (Finsupp.mem_support_iff.mp hQ)
  have hmd_P : M.moveDelta t invs k P =
      Finsupp.single (P.play S) (invs k P) - Finsupp.single P (invs k P) := by
    rw [M.moveDelta_of_isSigma t invs k hP, ← Finset.add_sum_erase _ _ hfoo_mem,
      Finset.sum_eq_zero (fun l hl => by
        have hne : l ≠ fooLabel := Finset.ne_of_mem_erase hl
        simp [hpl P l, hne]),
      add_zero, hpl P fooLabel]
    simp only [and_self, ↓reduceIte, hlbl, constFooLabeler_preimageLen_foo t (invs k) P (hnn P)]
  by_cases hmem : P ∈ (invs k).support
  · rw [← Finset.add_sum_erase _ _ hmem,
      Finset.sum_eq_zero (fun Q hQ => hmd_other Q (Finset.mem_of_mem_erase hQ)
        (Finset.ne_of_mem_erase hQ)),
      add_zero, hmd_P, add_sub_assoc]
  · have h0 : invs k P = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [Finset.sum_eq_zero (fun Q hQ => hmd_other Q hQ (fun heq => hmem (heq ▸ hQ))),
      h0, Finsupp.single_zero, Finsupp.single_zero, add_zero, sub_zero]

theorem phase3_unchanged_of_unresolved (M : VFMarket env) (t k : ℕ) (invs : ℕ → Inventory)
    (hk : k < t + 1)
    (hunres : ∀ P ∈ (invs k).support, IsTradable P → M.reality.resolve t P = none) :
    M.phase3 t invs k = invs k := by
  rw [M.phase3_of_lt hk, Finset.sum_eq_zero (fun P hP => by
    obtain ⟨hs, ht⟩ := Finset.mem_filter.mp hP
    rw [hunres P hs ht]), add_zero]

theorem phase3_resolve_single_true (M : VFMarket env) (t k : ℕ) (invs : ℕ → Inventory)
    (hk : k < t + 1) {Q : Sentence} (hQ : IsTradable Q)
    (hres : M.reality.resolve t Q = some true)
    (hother : ∀ R ∈ (invs k).support, IsTradable R → R ≠ Q → M.reality.resolve t R = none) :
    M.phase3 t invs k =
      invs k + Finsupp.single Sentence.top (invs k Q) - Finsupp.single Q (invs k Q) := by
  rw [M.phase3_of_lt hk]
  by_cases hmem : Q ∈ (invs k).support.filter IsTradable
  · rw [← Finset.add_sum_erase _ _ hmem,
      Finset.sum_eq_zero (fun R hR => by
        obtain ⟨hs, ht⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hR)
        rw [hother R hs ht (Finset.ne_of_mem_erase hR)]),
      add_zero, hres, add_sub_assoc]
  · have h0 : invs k Q = 0 :=
      Finsupp.notMem_support_iff.mp fun hs => hmem (Finset.mem_filter.mpr ⟨hs, hQ⟩)
    rw [Finset.sum_eq_zero (fun R hR => by
        obtain ⟨hs, ht⟩ := Finset.mem_filter.mp hR
        rw [hother R hs ht (fun heq => hmem (heq ▸ hR))]),
      h0, Finsupp.single_zero, Finsupp.single_zero, add_zero, sub_zero]

/-! ### Part 2: Trajectory Invariants for Concrete Test Agents -/

private theorem phase1_single_tradable_step (M : VFMarket env) (t k : ℕ)
    (invs0 : ℕ → Inventory) (hinvs0 : invs0 = M.phase0 t (M.state t))
    {P : Sentence} (hP : IsTradable P) (d : DemandSchedule) (hk : k < t + 1)
    (htr : (M.father.agent k).1.trader t (invs0 k) = Finsupp.single P d)
    (hsell : d.maxSell ≤ invs0 k P)
    (hbuy : d.maxBuyCost ≤ invs0 k Sentence.top) :
    let p := M.eqPrice t P
    let q := d.eval p
    M.phase1 t invs0 k = invs0 k + Finsupp.single P q - Finsupp.single Sentence.top (p * q) ∧
    (M.phase1 t invs0 k) Sentence.top = invs0 k Sentence.top - p * q ∧
    (M.phase1 t invs0 k) P = invs0 k P + q ∧
    ∀ R, R ≠ Sentence.top → R ≠ P → invs0 k R = 0 → M.phase1 t invs0 k R = 0 := by
  subst hinvs0
  have hp1 := (M.phase1_single_tradable_trader t k (M.phase0 t (M.state t)) hP d hk htr
    hsell hbuy).2
  refine ⟨hp1, ?_, ?_, fun R hRt hRP h0 => ?_⟩
  · rw [hp1, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp [hP.1]; rfl
  · rw [hp1, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp [hP.1.symm]; rfl
  · rw [hp1, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    simp [h0, hRP.symm, hRt.symm]

private theorem phase0_birth_eq (M : VFMarket env) (t : ℕ) :
    M.phase0 t (M.state t) t = Finsupp.single Sentence.top (M.father.endowment t) := by
  rw [M.phase0_self, M.state_inactive le_rfl, zero_add]

/-- One-round transition for `buyOnlyAgent P a₁ a₂` when `P ∈ Δ₀` is tradable and true. -/
private theorem buyOnlyAgent_step (M : VFMarket env) (k t : ℕ) (hk : k ≤ t)
    {P : Sentence} (hPd0 : P.IsDelta0) (hPtr : IsTradable P)
    (a₁ a₂ : ℚ) (h0 : 0 < a₁) (h1 : a₁ < a₂) (h2 : a₂ < 1)
    (hagent : M.father.agent k = buyOnlyAgent P a₁ a₂ h0 h1 h2)
    (hnotfalse : ∀ s, M.reality.resolve s P ≠ some false)
    (hsupp0 : ∀ R, R ≠ Sentence.top → R ≠ P → M.phase0 t (M.state t) k R = 0) :
    let inv0 := M.phase0 t (M.state t) k
    (∀ R, R ≠ Sentence.top → R ≠ P → M.state (t + 1) k R = 0) ∧
    inv0 Sentence.top + a₂ * inv0 P ≤
      M.state (t + 1) k Sentence.top + a₂ * M.state (t + 1) k P ∧
    (M.reality.resolve t P = some true → M.state (t + 1) k P = 0) ∧
    (M.reality.resolve t P = some true → inv0 P = 0 → M.eqPrice t P ≤ a₁ →
      (2 - a₁) * inv0 Sentence.top ≤ M.state (t + 1) k Sentence.top) := by
  set invs0 := M.phase0 t (M.state t)
  set c₀ := invs0 k Sentence.top
  set s₀ := invs0 k P
  have hc₀ : 0 ≤ c₀ := M.phase0_nonneg t k Sentence.top
  have hs₀ : 0 ≤ s₀ := M.phase0_nonneg t k P
  have hkt : k < t + 1 := Nat.lt_succ_of_le hk
  let d := DemandSchedule.buyRamp a₁ a₂ h0 h1 h2 (max 0 c₀) (le_max_left _ _)
  have hmax0 : max 0 c₀ = c₀ := max_eq_right hc₀
  have htr : (M.father.agent k).1.trader t (invs0 k) = Finsupp.single P d := by
    rw [hagent]; exact buyOnlyAgent_trader P a₁ a₂ h0 h1 h2 t (invs0 k)
  have hsell : d.maxSell ≤ s₀ := by
    rw [DemandSchedule.maxSell_buyRamp]; exact hs₀
  have hbuy : d.maxBuyCost ≤ c₀ := by
    have hle : d.maxBuyCost ≤ a₂ * max 0 c₀ :=
      DemandSchedule.maxBuyCost_buyRamp_le h0 h1 h2 (le_max_left (0 : ℚ) c₀)
    rw [hmax0] at hle
    nlinarith
  obtain ⟨_, htop1, hP1, hsupp1_of⟩ :=
    M.phase1_single_tradable_step t k invs0 rfl hPtr d hkt htr hsell hbuy
  set invs1 := M.phase1 t invs0
  set p := M.eqPrice t P
  set q := d.eval p
  have hq_nn : 0 ≤ q := DemandSchedule.eval_buyRamp_nonneg h0 h1 h2 (le_max_left (0 : ℚ) c₀) p
  have hsupp1 : ∀ R, R ≠ Sentence.top → R ≠ P → invs1 k R = 0 := fun R hRt hRP =>
    hsupp1_of R hRt hRP (hsupp0 R hRt hRP)
  have hnpi1 : ∀ R, R.IsPi → invs1 k R = 0 := fun R hR =>
    hsupp1 R (fun h => Sentence.not_isPi_of_isDelta0 Sentence.top_isDelta0 (h ▸ hR))
      (fun h => Sentence.not_isPi_of_isDelta0 hPd0 (h ▸ hR))
  have hp2 : M.phase2 t invs1 k = invs1 k :=
    M.phase2_unchanged_of_trivial_player_no_pi t k invs1 hkt
      (fun Q l => by rw [hagent]; exact buyOnlyAgent_player P a₁ a₂ h0 h1 h2 t Q l) hnpi1
  set invs2 := M.phase2 t invs1
  have hinv2_eq : invs2 k = invs1 k := hp2
  have hc1 : invs2 k Sentence.top = c₀ - p * q := by rw [hinv2_eq, htop1]
  have hs1 : invs2 k P = s₀ + q := by rw [hinv2_eq, hP1]
  have hsupp2 : ∀ R, R ≠ Sentence.top → R ≠ P → invs2 k R = 0 := fun R h1 h2 => by
    rw [hinv2_eq]; exact hsupp1 R h1 h2
  have hV1 : c₀ + a₂ * s₀ ≤ invs2 k Sentence.top + a₂ * invs2 k P := by
    rw [hc1, hs1]
    by_cases hpa : p ≤ a₂
    · nlinarith
    · have hq0 : q = 0 :=
        DemandSchedule.eval_buyRamp_ge h0 h1 h2 (le_max_left (0 : ℚ) c₀) (le_of_not_ge hpa)
      rw [hq0]; linarith
  have hother : ∀ R ∈ (invs2 k).support, IsTradable R → R ≠ P → M.reality.resolve t R = none := by
    intro R hR hRt hRP
    exact absurd (hsupp2 R hRt.1 hRP) (Finsupp.mem_support_iff.mp hR)
  cases hres : M.reality.resolve t P with
  | none =>
    have hp3 : M.state (t + 1) k = invs2 k := by
      change M.phase3 t invs2 k = invs2 k
      exact M.phase3_unchanged_of_unresolved t k invs2 hkt fun R hR hRt => by
        by_cases hRP : R = P
        · subst hRP; exact hres
        · exact hother R hR hRt hRP
    refine ⟨fun R hRt hRP => by rw [hp3]; exact hsupp2 R hRt hRP,
      by rw [hp3]; exact hV1, fun h => by simp at h, fun h => by simp at h⟩
  | some b =>
    cases b with
    | false => exact absurd hres (hnotfalse t)
    | true =>
      have hp3 : M.state (t + 1) k =
          invs2 k + Finsupp.single Sentence.top (invs2 k P) - Finsupp.single P (invs2 k P) := by
        change M.phase3 t invs2 k = _
        exact M.phase3_resolve_single_true t k invs2 hkt hPtr hres hother
      have hc3 : M.state (t + 1) k Sentence.top = c₀ - p * q + (s₀ + q) := by
        rw [hp3, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
          hc1, hs1]
        simp [hPtr.1]
      have hs3 : M.state (t + 1) k P = 0 := by
        rw [hp3, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
        simp [hPtr.1.symm]
      refine ⟨?_, ?_, fun _ => hs3, ?_⟩
      · intro R hRt hRP
        rw [hp3, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
        simp [hsupp2 R hRt hRP, hRt.symm, hRP.symm]
      · rw [hc3, hs3]
        nlinarith
      · intro _ hs0_eq hpa1
        have hq_eq : q = c₀ :=
          (DemandSchedule.eval_buyRamp_le h0 h1 h2 (le_max_left (0 : ℚ) c₀) hpa1).trans hmax0
        change s₀ = 0 at hs0_eq
        change (2 - a₁) * c₀ ≤ M.state (t + 1) k Sentence.top
        rw [hc3, hs0_eq, hq_eq]
        nlinarith

/-- Full trajectory invariant for `buyOnlyAgent P a₁ a₂` on a true tradable `Δ₀` sentence `P`. -/
theorem buyOnlyAgent_trajectory (M : VFMarket env) (k t₀ : ℕ)
    {P : Sentence} (hPd0 : P.IsDelta0) (hPtr : IsTradable P)
    (a₁ a₂ : ℚ) (h0 : 0 < a₁) (h1 : a₁ < a₂) (h2 : a₂ < 1)
    (hagent : M.father.agent k = buyOnlyAgent P a₁ a₂ h0 h1 h2)
    (hres0 : M.reality.resolve t₀ P = some true) :
    ∀ t ≥ k + 1,
      (∀ R, R ≠ Sentence.top → R ≠ P → M.state t k R = 0) ∧
      M.father.endowment k ≤ M.state t k Sentence.top + a₂ * M.state t k P ∧
      M.state t k Sentence.top + a₂ * M.state t k P ≤
        M.state (t + 1) k Sentence.top + a₂ * M.state (t + 1) k P ∧
      (t₀ < t → M.state t k P = 0) ∧
      (t₀ < t → M.eqPrice t P ≤ a₁ →
        (2 - a₁) * M.state t k Sentence.top ≤ M.state (t + 1) k Sentence.top) := by
  have hnotfalse : ∀ s, M.reality.resolve s P ≠ some false := by
    intro s hs
    have ht := (M.reality.sound t₀ P true hres0).mpr rfl
    have hf := (M.reality.sound s P false hs).mp ht
    exact Bool.noConfusion hf
  have hinv : ∀ t ≥ k + 1,
      (∀ R, R ≠ Sentence.top → R ≠ P → M.state t k R = 0) ∧
      M.father.endowment k ≤ M.state t k Sentence.top + a₂ * M.state t k P ∧
      (t₀ < t → M.state t k P = 0) := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases htk : t = k
      · subst htk
        have hsupp0 : ∀ R, R ≠ Sentence.top → R ≠ P → M.phase0 t (M.state t) t R = 0 := by
          intro R hRt _
          rw [M.phase0_birth_eq t, Finsupp.single_apply]; simp [hRt.symm]
        have hst := buyOnlyAgent_step M t t le_rfl hPd0 hPtr a₁ a₂ h0 h1 h2 hagent hnotfalse hsupp0
        have hc0 : M.phase0 t (M.state t) t Sentence.top = M.father.endowment t := by
          rw [M.phase0_birth_eq t, Finsupp.single_eq_same]
        have hs0 : M.phase0 t (M.state t) t P = 0 := by
          rw [M.phase0_birth_eq t, Finsupp.single_eq_of_ne hPtr.1]
        have hV := hst.2.1
        rw [hc0, hs0] at hV
        refine ⟨hst.1, by linarith, fun hlt =>
          hst.2.2.1 (M.reality.mono (Nat.le_of_lt_succ hlt) hres0)⟩
      · have htge : k + 1 ≤ t := by omega
        obtain ⟨hsupp_t, hV_t, _⟩ := ih htge
        have hne : k ≠ t := by omega
        have hph0 : M.phase0 t (M.state t) k = M.state t k := M.phase0_of_ne hne (M.state t)
        have hsupp0 : ∀ R, R ≠ Sentence.top → R ≠ P → M.phase0 t (M.state t) k R = 0 := by
          rw [hph0]; exact hsupp_t
        have hst := buyOnlyAgent_step M k t (by omega) hPd0 hPtr a₁ a₂ h0 h1 h2
          hagent hnotfalse hsupp0
        rw [hph0] at hst
        refine ⟨hst.1, le_trans hV_t hst.2.1, fun hlt =>
          hst.2.2.1 (M.reality.mono (Nat.le_of_lt_succ hlt) hres0)⟩
  intro t ht
  obtain ⟨hsupp_t, hV_t, hP0_t⟩ := hinv t ht
  have hne : k ≠ t := by omega
  have hph0 : M.phase0 t (M.state t) k = M.state t k := M.phase0_of_ne hne (M.state t)
  have hsupp0 : ∀ R, R ≠ Sentence.top → R ≠ P → M.phase0 t (M.state t) k R = 0 := by
    rw [hph0]; exact hsupp_t
  have hst := buyOnlyAgent_step M k t (by omega) hPd0 hPtr a₁ a₂ h0 h1 h2 hagent hnotfalse hsupp0
  rw [hph0] at hst
  exact ⟨hsupp_t, hV_t, hst.2.1, hP0_t, fun hlt hpa1 =>
    hst.2.2.2 (M.reality.mono (Nat.le_of_lt hlt) hres0) (hP0_t hlt) hpa1⟩

/-- One-round transition for `buySellAgent P a₁ a₂ b₁ b₂` on a `Σ` sentence `P`. -/
private theorem buySellAgent_step (M : VFMarket env) (k t : ℕ) (hk : k ≤ t)
    {P : Sentence} (hPsig : P.IsSigma)
    (a₁ a₂ b₁ b₂ : ℚ) (h0 : 0 < a₁) (h1 : a₁ < a₂) (h2 : a₂ < b₁) (h3 : b₁ < b₂) (h4 : b₂ < 1)
    (hagent : M.father.agent k = buySellAgent P a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4)
    (hsupp0 : ∀ R, R ≠ Sentence.top → R ≠ P → M.phase0 t (M.state t) k R = 0) :
    let inv0 := M.phase0 t (M.state t) k
    let U0 := inv0 Sentence.top + a₂ * inv0 P
    let U1 := M.state (t + 1) k Sentence.top + a₂ * M.state (t + 1) k P
    (∀ R, R ≠ Sentence.top → R ≠ P → M.state (t + 1) k R = 0) ∧
    U0 ≤ U1 ∧
    (b₁ - a₂) * (inv0 P - M.state (t + 1) k P) ≤ U1 - U0 ∧
    (M.eqPrice t P ≤ a₁ → U0 ≤ M.state (t + 1) k P) ∧
    (b₂ ≤ M.eqPrice t P → M.state (t + 1) k P = 0) := by
  set invs0 := M.phase0 t (M.state t)
  set c₀ := invs0 k Sentence.top
  set s₀ := invs0 k P
  have hc₀ : 0 ≤ c₀ := M.phase0_nonneg t k Sentence.top
  have hs₀ : 0 ≤ s₀ := M.phase0_nonneg t k P
  have hkt : k < t + 1 := Nat.lt_succ_of_le hk
  have hPtr : IsTradable P := isTradable_of_isSigma hPsig
  let d := DemandSchedule.buySellRamp a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4
    (max 0 c₀) (max 0 s₀) (le_max_left _ _) (le_max_left _ _)
  have hmaxc : max 0 c₀ = c₀ := max_eq_right hc₀
  have hmaxs : max 0 s₀ = s₀ := max_eq_right hs₀
  have htr : (M.father.agent k).1.trader t (invs0 k) = Finsupp.single P d := by
    rw [hagent]; exact buySellAgent_trader P a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4 t (invs0 k)
  have hsell : d.maxSell ≤ s₀ := by
    rw [DemandSchedule.maxSell_buySellRamp, hmaxs]
  have hbuy : d.maxBuyCost ≤ c₀ := by
    have hle : d.maxBuyCost ≤ a₂ * max 0 c₀ :=
      DemandSchedule.maxBuyCost_buySellRamp_le h0 h1 h2 h3 h4
        (le_max_left (0 : ℚ) c₀) (le_max_left (0 : ℚ) s₀)
    rw [hmaxc] at hle
    nlinarith
  obtain ⟨_, htop1, hP1, hsupp1_of⟩ :=
    M.phase1_single_tradable_step t k invs0 rfl hPtr d hkt htr hsell hbuy
  set invs1 := M.phase1 t invs0
  set p := M.eqPrice t P
  set q := d.eval p
  have hsupp1 : ∀ R, R ≠ Sentence.top → R ≠ P → invs1 k R = 0 := fun R hRt hRP =>
    hsupp1_of R hRt hRP (hsupp0 R hRt hRP)
  have hnpi1 : ∀ R, R.IsPi → invs1 k R = 0 := fun R hR =>
    hsupp1 R (fun h => Sentence.not_isPi_of_isDelta0 Sentence.top_isDelta0 (h ▸ hR))
      (fun h => Sentence.not_isPi_of_isSigma hPsig (h ▸ hR))
  have hp2 : M.phase2 t invs1 k = invs1 k :=
    M.phase2_unchanged_of_trivial_player_no_pi t k invs1 hkt
      (fun Q l => by rw [hagent]; exact buySellAgent_player P a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4 t Q l)
      hnpi1
  have hp3 : M.state (t + 1) k = invs1 k := by
    change M.phase3 t (M.phase2 t invs1) k = invs1 k
    rw [M.phase3_unchanged_of_unresolved t k (M.phase2 t invs1) hkt, hp2]
    intro R hR hRt
    rw [hp2] at hR
    have hRP : R = P := by
      by_contra hne
      exact Finsupp.mem_support_iff.mp hR (hsupp1 R hRt.1 hne)
    subst hRP
    cases hres : M.reality.resolve t R with
    | none => rfl
    | some b =>
      exact absurd (M.reality.delta0_only t R b hres) (Sentence.not_isDelta0_of_isSigma hPsig)
  have hc1 : M.state (t + 1) k Sentence.top = c₀ - p * q := by rw [hp3, htop1]
  have hs1 : M.state (t + 1) k P = s₀ + q := by rw [hp3, hP1]
  have hU_diff : (M.state (t + 1) k Sentence.top + a₂ * M.state (t + 1) k P) -
      (c₀ + a₂ * s₀) = (a₂ - p) * q := by
    rw [hc1, hs1]; ring
  have hmid_a2 : d.eval a₂ = 0 :=
    DemandSchedule.eval_buySellRamp_mid h0 h1 h2 h3 h4
      (le_max_left (0 : ℚ) c₀) (le_max_left (0 : ℚ) s₀) le_rfl h2.le
  have hmid_b1 : d.eval b₁ = 0 :=
    DemandSchedule.eval_buySellRamp_mid h0 h1 h2 h3 h4
      (le_max_left (0 : ℚ) c₀) (le_max_left (0 : ℚ) s₀) h2.le le_rfl
  have hmono_diff : 0 ≤ (a₂ - p) * q ∧ (b₁ - a₂) * (-q) ≤ (a₂ - p) * q := by
    by_cases hpa2 : p ≤ a₂
    · have hq0 : 0 ≤ q := by rw [← hmid_a2]; exact d.antitone hpa2
      exact ⟨by nlinarith, by nlinarith⟩
    · by_cases hpb1 : p ≤ b₁
      · have hq0 : q = 0 := DemandSchedule.eval_buySellRamp_mid h0 h1 h2 h3 h4
          (le_max_left (0 : ℚ) c₀) (le_max_left (0 : ℚ) s₀) (le_of_not_ge hpa2) hpb1
        rw [hq0]; simp
      · have hpb1' : b₁ ≤ p := le_of_not_ge hpb1
        have hq0 : q ≤ 0 := by rw [← hmid_b1]; exact d.antitone hpb1'
        exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨fun R hRt hRP => by rw [hp3]; exact hsupp1 R hRt hRP,
    by linarith [hU_diff, hmono_diff.1], ?_, ?_, ?_⟩
  · have hsd : s₀ - M.state (t + 1) k P = -q := by rw [hs1]; ring
    rw [hsd, hU_diff]
    exact hmono_diff.2
  · intro hpa1
    have hq_eq : q = c₀ :=
      (DemandSchedule.eval_buySellRamp_le_a1 h0 h1 h2 h3 h4
        (le_max_left (0 : ℚ) c₀) (le_max_left (0 : ℚ) s₀) hpa1).trans hmaxc
    change c₀ + a₂ * s₀ ≤ M.state (t + 1) k P
    rw [hs1, hq_eq]
    nlinarith
  · intro hpb2
    have hq_eq : q = -s₀ := by
      have h := DemandSchedule.eval_buySellRamp_ge_b2 h0 h1 h2 h3 h4
        (le_max_left (0 : ℚ) c₀) (le_max_left (0 : ℚ) s₀) hpb2
      exact h.trans (congrArg Neg.neg hmaxs)
    rw [hs1, hq_eq]; ring

/-- Full trajectory invariant for `buySellAgent P a₁ a₂ b₁ b₂` on a `Σ` sentence `P`. -/
theorem buySellAgent_trajectory (M : VFMarket env) (k : ℕ)
    {P : Sentence} (hPsig : P.IsSigma)
    (a₁ a₂ b₁ b₂ : ℚ) (h0 : 0 < a₁) (h1 : a₁ < a₂) (h2 : a₂ < b₁) (h3 : b₁ < b₂) (h4 : b₂ < 1)
    (hagent : M.father.agent k = buySellAgent P a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4) :
    ∀ t ≥ k + 1,
      (∀ R, R ≠ Sentence.top → R ≠ P → M.state t k R = 0) ∧
      M.father.endowment k ≤ M.state t k Sentence.top + a₂ * M.state t k P ∧
      M.state t k Sentence.top + a₂ * M.state t k P ≤
        M.state (t + 1) k Sentence.top + a₂ * M.state (t + 1) k P ∧
      (b₁ - a₂) * (M.state t k P - M.state (t + 1) k P) ≤
        (M.state (t + 1) k Sentence.top + a₂ * M.state (t + 1) k P) -
        (M.state t k Sentence.top + a₂ * M.state t k P) ∧
      (M.eqPrice t P ≤ a₁ → M.state t k Sentence.top + a₂ * M.state t k P ≤ M.state (t + 1) k P) ∧
      (b₂ ≤ M.eqPrice t P → M.state (t + 1) k P = 0) := by
  have hPtr : IsTradable P := isTradable_of_isSigma hPsig
  have hinv : ∀ t ≥ k + 1,
      (∀ R, R ≠ Sentence.top → R ≠ P → M.state t k R = 0) ∧
      M.father.endowment k ≤ M.state t k Sentence.top + a₂ * M.state t k P := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases htk : t = k
      · subst htk
        have hsupp0 : ∀ R, R ≠ Sentence.top → R ≠ P → M.phase0 t (M.state t) t R = 0 := by
          intro R hRt _
          rw [M.phase0_birth_eq t, Finsupp.single_apply]; simp [hRt.symm]
        have hst := buySellAgent_step M t t le_rfl hPsig a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4 hagent hsupp0
        have hc0 : M.phase0 t (M.state t) t Sentence.top = M.father.endowment t := by
          rw [M.phase0_birth_eq t, Finsupp.single_eq_same]
        have hs0 : M.phase0 t (M.state t) t P = 0 := by
          rw [M.phase0_birth_eq t, Finsupp.single_eq_of_ne hPtr.1]
        have hU := hst.2.1
        rw [hc0, hs0] at hU
        exact ⟨hst.1, by linarith⟩
      · obtain ⟨hsupp_t, hU_t⟩ := ih (by omega)
        have hne : k ≠ t := by omega
        have hph0 : M.phase0 t (M.state t) k = M.state t k := M.phase0_of_ne hne (M.state t)
        have hsupp0 : ∀ R, R ≠ Sentence.top → R ≠ P → M.phase0 t (M.state t) k R = 0 := by
          rw [hph0]; exact hsupp_t
        have hst := buySellAgent_step M k t (by omega) hPsig a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4
          hagent hsupp0
        rw [hph0] at hst
        exact ⟨hst.1, le_trans hU_t hst.2.1⟩
  intro t ht
  obtain ⟨hsupp_t, hU_t⟩ := hinv t ht
  have hne : k ≠ t := by omega
  have hph0 : M.phase0 t (M.state t) k = M.state t k := M.phase0_of_ne hne (M.state t)
  have hsupp0 : ∀ R, R ≠ Sentence.top → R ≠ P → M.phase0 t (M.state t) k R = 0 := by
    rw [hph0]; exact hsupp_t
  have hst := buySellAgent_step M k t (by omega) hPsig a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4 hagent hsupp0
  rw [hph0] at hst
  exact ⟨hsupp_t, hU_t, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2⟩

/-- One-round transition for `buyPlayAgent P {n} a₁ a₂` on a `Σ₁` sentence `P` with true
played instance `Q = P.play {n} ∈ Δ₀`. -/
private theorem buyPlayAgent_step (M : VFMarket env) (k t : ℕ) (hk : k ≤ t)
    (body : QF) (n : ℕ)
    (a₁ a₂ : ℚ) (h0 : 0 < a₁) (h1 : a₁ < a₂) (h2 : a₂ < 1)
    (hagent : M.father.agent k =
      buyPlayAgent (Sentence.quant .sigma 0 body) {n} a₁ a₂ h0 h1 h2)
    (hnotfalse : ∀ s, M.reality.resolve s ((Sentence.quant .sigma 0 body).play {n}) ≠ some false)
    (hsupp0 : ∀ R, R ≠ Sentence.top → R ≠ (Sentence.quant .sigma 0 body).play {n} →
      M.phase0 t (M.state t) k R = 0) :
    let P := Sentence.quant .sigma 0 body
    let Q := P.play {n}
    let inv0 := M.phase0 t (M.state t) k
    (∀ R, R ≠ Sentence.top → R ≠ Q → M.state (t + 1) k R = 0) ∧
    inv0 Sentence.top + a₂ * inv0 Q ≤
      M.state (t + 1) k Sentence.top + a₂ * M.state (t + 1) k Q ∧
    (M.reality.resolve t Q = some true → M.state (t + 1) k Q = 0) ∧
    (M.reality.resolve t Q = some true → inv0 Q = 0 → M.eqPrice t P ≤ a₁ →
      (2 - a₁) * inv0 Sentence.top ≤ M.state (t + 1) k Sentence.top) := by
  set P := Sentence.quant .sigma 0 body
  set Q := P.play {n}
  have hPsig : P.IsSigma := trivial
  have hPtr : IsTradable P := isTradable_of_isSigma hPsig
  have hQd0 : Q.IsDelta0 := Sentence.play_sigma1_isDelta0 body {n}
  have hQtr : IsTradable Q :=
    ⟨Sentence.play_sigma1_singleton_ne_top body n, Sentence.play_sigma1_singleton_ne_bot body n⟩
  have hPQ : P ≠ Q := fun h => Sentence.not_isDelta0_of_isSigma hPsig (h ▸ hQd0)
  set invs0 := M.phase0 t (M.state t)
  set c₀ := invs0 k Sentence.top
  set s₀ := invs0 k Q
  have hc₀ : 0 ≤ c₀ := M.phase0_nonneg t k Sentence.top
  have hs₀ : 0 ≤ s₀ := M.phase0_nonneg t k Q
  have hkt : k < t + 1 := Nat.lt_succ_of_le hk
  let d := DemandSchedule.buyRamp a₁ a₂ h0 h1 h2 (max 0 c₀) (le_max_left _ _)
  have hmax0 : max 0 c₀ = c₀ := max_eq_right hc₀
  have htr : (M.father.agent k).1.trader t (invs0 k) = Finsupp.single P d := by
    rw [hagent]; exact buyPlayAgent_trader P {n} a₁ a₂ h0 h1 h2 t (invs0 k)
  have hsell : d.maxSell ≤ invs0 k P := by
    rw [DemandSchedule.maxSell_buyRamp]; exact M.phase0_nonneg t k P
  have hbuy : d.maxBuyCost ≤ c₀ := by
    have hle : d.maxBuyCost ≤ a₂ * max 0 c₀ :=
      DemandSchedule.maxBuyCost_buyRamp_le h0 h1 h2 (le_max_left (0 : ℚ) c₀)
    rw [hmax0] at hle; nlinarith
  obtain ⟨hp1, htop1, hP1, hsupp1_of⟩ :=
    M.phase1_single_tradable_step t k invs0 rfl hPtr d hkt htr hsell hbuy
  set invs1 := M.phase1 t invs0
  set p := M.eqPrice t P
  set q := d.eval p
  have hq_nn : 0 ≤ q := DemandSchedule.eval_buyRamp_nonneg h0 h1 h2 (le_max_left (0 : ℚ) c₀) p
  have hinv0_P : invs0 k P = 0 := hsupp0 P hPtr.1 hPQ
  have hsupp1 : ∀ R, R ≠ Sentence.top → R ≠ Q → R ≠ P → invs1 k R = 0 := fun R hRt hRQ hRP =>
    hsupp1_of R hRt hRP (hsupp0 R hRt hRQ)
  have hnpi1 : ∀ R, R.IsPi → invs1 k R = 0 := fun R hR =>
    hsupp1 R (fun h => Sentence.not_isPi_of_isDelta0 Sentence.top_isDelta0 (h ▸ hR))
      (fun h => Sentence.not_isPi_of_isDelta0 hQd0 (h ▸ hR))
      (fun h => Sentence.not_isPi_of_isSigma hPsig (h ▸ hR))
  have hp2 : M.phase2 t invs1 k =
      invs1 k + Finsupp.single Q (invs1 k P) - Finsupp.single P (invs1 k P) :=
    M.phase2_buyPlay_sigma t k invs1 hkt (M.phase1_nonneg t k) hPsig {n}
      (fun R l => by rw [hagent]; exact buyPlayAgent_player P {n} a₁ a₂ h0 h1 h2 t R l)
      (by rw [hagent]; exact buyPlayAgent_labeler P {n} a₁ a₂ h0 h1 h2) hnpi1
  set invs2 := M.phase2 t invs1
  have hinv1_P : invs1 k P = q := by rw [hP1, hinv0_P, zero_add]
  have hc2 : invs2 k Sentence.top = c₀ - p * q := by
    rw [hp2, Finsupp.sub_apply, Finsupp.add_apply, htop1]; simp [hPtr.1, hQtr.1]; rfl
  have hs2 : invs2 k Q = s₀ + q := by
    rw [hp2, hinv1_P, Finsupp.sub_apply, Finsupp.add_apply, hp1, Finsupp.sub_apply,
      Finsupp.add_apply]
    simp [hPQ, hQtr.1.symm]; rfl
  have hsupp2 : ∀ R, R ≠ Sentence.top → R ≠ Q → invs2 k R = 0 := by
    intro R hRt hRQ
    by_cases hRP : R = P
    · subst hRP
      rw [hp2, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      simp [hRQ.symm]
    · rw [hp2, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      simp [hsupp1 R hRt hRQ hRP, hRQ.symm, Ne.symm hRP]
  have hV1 : c₀ + a₂ * s₀ ≤ invs2 k Sentence.top + a₂ * invs2 k Q := by
    rw [hc2, hs2]
    by_cases hpa : p ≤ a₂
    · nlinarith
    · have hq0 : q = 0 :=
        DemandSchedule.eval_buyRamp_ge h0 h1 h2 (le_max_left (0 : ℚ) c₀) (le_of_not_ge hpa)
      rw [hq0]; linarith
  have hother : ∀ R ∈ (invs2 k).support, IsTradable R → R ≠ Q → M.reality.resolve t R = none := by
    intro R hR hRt hRQ
    exact absurd (hsupp2 R hRt.1 hRQ) (Finsupp.mem_support_iff.mp hR)
  cases hres : M.reality.resolve t Q with
  | none =>
    have hp3 : M.state (t + 1) k = invs2 k := by
      change M.phase3 t invs2 k = invs2 k
      exact M.phase3_unchanged_of_unresolved t k invs2 hkt fun R hR hRt => by
        by_cases hRQ : R = Q
        · subst hRQ; exact hres
        · exact hother R hR hRt hRQ
    refine ⟨fun R hRt hRQ => by rw [hp3]; exact hsupp2 R hRt hRQ,
      by rw [hp3]; exact hV1, ?_, ?_⟩
    · intro h; change M.reality.resolve t Q = some true at h; simp [hres] at h
    · intro h _ _; change M.reality.resolve t Q = some true at h; simp [hres] at h
  | some b =>
    cases b with
    | false => exact absurd hres (hnotfalse t)
    | true =>
      have hp3 : M.state (t + 1) k =
          invs2 k + Finsupp.single Sentence.top (invs2 k Q) - Finsupp.single Q (invs2 k Q) := by
        change M.phase3 t invs2 k = _
        exact M.phase3_resolve_single_true t k invs2 hkt hQtr hres hother
      have hc3 : M.state (t + 1) k Sentence.top = c₀ - p * q + (s₀ + q) := by
        rw [hp3, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply,
          hc2, hs2]
        simp [hQtr.1]
      have hs3 : M.state (t + 1) k Q = 0 := by
        rw [hp3, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
        simp [hQtr.1.symm]
      refine ⟨?_, ?_, fun _ => hs3, ?_⟩
      · intro R hRt hRQ
        have hRQ' : Q ≠ R := Ne.symm hRQ
        rw [hp3, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
        simp [hsupp2 R hRt hRQ, hRt.symm, hRQ']
      · rw [hc3, hs3]
        nlinarith
      · intro _ hs0_eq hpa1
        have hq_eq : q = c₀ :=
          (DemandSchedule.eval_buyRamp_le h0 h1 h2 (le_max_left (0 : ℚ) c₀) hpa1).trans hmax0
        change s₀ = 0 at hs0_eq
        change (2 - a₁) * c₀ ≤ M.state (t + 1) k Sentence.top
        rw [hc3, hs0_eq, hq_eq]
        nlinarith

/-- Full trajectory invariant for `buyPlayAgent P {n} a₁ a₂` on a `Σ₁` sentence `P` with true
played instance `Q = P.play {n}`. -/
theorem buyPlayAgent_trajectory (M : VFMarket env) (k t₀ : ℕ)
    (body : QF) (n : ℕ)
    (a₁ a₂ : ℚ) (h0 : 0 < a₁) (h1 : a₁ < a₂) (h2 : a₂ < 1)
    (hagent : M.father.agent k =
      buyPlayAgent (Sentence.quant .sigma 0 body) {n} a₁ a₂ h0 h1 h2)
    (hres0 : M.reality.resolve t₀ ((Sentence.quant .sigma 0 body).play {n}) = some true) :
    ∀ t ≥ k + 1,
      (∀ R, R ≠ Sentence.top → R ≠ (Sentence.quant .sigma 0 body).play {n} → M.state t k R = 0) ∧
      M.father.endowment k ≤
        M.state t k Sentence.top + a₂ * M.state t k ((Sentence.quant .sigma 0 body).play {n}) ∧
      M.state t k Sentence.top + a₂ * M.state t k ((Sentence.quant .sigma 0 body).play {n}) ≤
        M.state (t + 1) k Sentence.top +
          a₂ * M.state (t + 1) k ((Sentence.quant .sigma 0 body).play {n}) ∧
      (t₀ < t → M.state t k ((Sentence.quant .sigma 0 body).play {n}) = 0) ∧
      (t₀ < t → M.eqPrice t (Sentence.quant .sigma 0 body) ≤ a₁ →
        (2 - a₁) * M.state t k Sentence.top ≤ M.state (t + 1) k Sentence.top) := by
  set P := Sentence.quant .sigma 0 body
  set Q := P.play {n}
  have hQtr : IsTradable Q :=
    ⟨Sentence.play_sigma1_singleton_ne_top body n, Sentence.play_sigma1_singleton_ne_bot body n⟩
  have hnotfalse : ∀ s, M.reality.resolve s Q ≠ some false := by
    intro s hs
    have ht := (M.reality.sound t₀ Q true hres0).mpr rfl
    have hf := (M.reality.sound s Q false hs).mp ht
    exact Bool.noConfusion hf
  have hinv : ∀ t ≥ k + 1,
      (∀ R, R ≠ Sentence.top → R ≠ Q → M.state t k R = 0) ∧
      M.father.endowment k ≤ M.state t k Sentence.top + a₂ * M.state t k Q ∧
      (t₀ < t → M.state t k Q = 0) := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases htk : t = k
      · subst htk
        have hsupp0 : ∀ R, R ≠ Sentence.top → R ≠ Q → M.phase0 t (M.state t) t R = 0 := by
          intro R hRt _
          rw [M.phase0_birth_eq t, Finsupp.single_apply]; simp [hRt.symm]
        have hst := buyPlayAgent_step M t t le_rfl body n a₁ a₂ h0 h1 h2 hagent hnotfalse hsupp0
        have hc0 : M.phase0 t (M.state t) t Sentence.top = M.father.endowment t := by
          rw [M.phase0_birth_eq t, Finsupp.single_eq_same]
        have hs0 : M.phase0 t (M.state t) t Q = 0 := by
          rw [M.phase0_birth_eq t, Finsupp.single_eq_of_ne hQtr.1]
        have hV := hst.2.1
        rw [hc0, hs0] at hV
        refine ⟨hst.1, by linarith, fun hlt =>
          hst.2.2.1 (M.reality.mono (Nat.le_of_lt_succ hlt) hres0)⟩
      · obtain ⟨hsupp_t, hV_t, _⟩ := ih (by omega)
        have hne : k ≠ t := by omega
        have hph0 : M.phase0 t (M.state t) k = M.state t k := M.phase0_of_ne hne (M.state t)
        have hsupp0 : ∀ R, R ≠ Sentence.top → R ≠ Q → M.phase0 t (M.state t) k R = 0 := by
          rw [hph0]; exact hsupp_t
        have hst := buyPlayAgent_step M k t (by omega) body n a₁ a₂ h0 h1 h2
          hagent hnotfalse hsupp0
        rw [hph0] at hst
        refine ⟨hst.1, le_trans hV_t hst.2.1, fun hlt =>
          hst.2.2.1 (M.reality.mono (Nat.le_of_lt_succ hlt) hres0)⟩
  intro t ht
  obtain ⟨hsupp_t, hV_t, hQ0_t⟩ := hinv t ht
  have hne : k ≠ t := by omega
  have hph0 : M.phase0 t (M.state t) k = M.state t k := M.phase0_of_ne hne (M.state t)
  have hsupp0 : ∀ R, R ≠ Sentence.top → R ≠ Q → M.phase0 t (M.state t) k R = 0 := by
    rw [hph0]; exact hsupp_t
  have hst := buyPlayAgent_step M k t (by omega) body n a₁ a₂ h0 h1 h2 hagent hnotfalse hsupp0
  rw [hph0] at hst
  exact ⟨hsupp_t, hV_t, hst.2.1, hQ0_t, fun hlt hpa1 =>
    hst.2.2.2 (M.reality.mono (Nat.le_of_lt hlt) hres0) (hQ0_t hlt) hpa1⟩

/-- Trajectory invariant for `passiveBuyer P amt` on a `Σ` sentence `P` at index `0`:
agent `0` stays supported on `{⊤, P}` and its weighted wealth is unconditionally
non-decreasing (`≥ endowment 0`) across every round `t`. -/
theorem passiveBuyer_zero_trajectory (M : VFMarket env) {P : Sentence} (hPsig : P.IsSigma)
    (amt : ℚ) (hamt : 0 ≤ amt) (hagent : M.father.agent 0 = passiveBuyer P amt hamt) :
    ∀ t : ℕ,
      (∀ R, R ≠ Sentence.top → R ≠ P → M.phase0 t (M.state t) 0 R = 0) ∧
      M.father.endowment 0 ≤ agentWealth (M.phase0 t (M.state t) 0) := by
  have hPtr : IsTradable P := isTradable_of_isSigma hPsig
  have hstep : ∀ t : ℕ,
      (∀ R, R ≠ Sentence.top → R ≠ P → M.phase0 t (M.state t) 0 R = 0) →
      (∀ R, R ≠ Sentence.top → R ≠ P → M.state (t + 1) 0 R = 0) ∧
      agentWealth (M.phase0 t (M.state t) 0) ≤ agentWealth (M.state (t + 1) 0) := by
    intro t hsupp0
    set invs0 := M.phase0 t (M.state t)
    set d := DemandSchedule.buyRamp (1 / 4) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) amt hamt
    have htr : (M.father.agent 0).1.trader t (invs0 0) = Finsupp.single P d := by
      rw [hagent]; exact passiveBuyer_trader P amt hamt t (invs0 0)
    set invs1 := M.phase1 t invs0
    have hp1_eq : invs1 0 = invs0 0 +
        Finsupp.single P ((M.effDemand t 0 (invs0 0) P).eval (M.eqPrice t P)) -
        Finsupp.single Sentence.top
          (M.eqPrice t P * (M.effDemand t 0 (invs0 0) P).eval (M.eqPrice t P)) :=
      M.phase1_of_single_trader t 0 invs0 hPtr d (Nat.zero_lt_succ t) htr
    set q := (M.effDemand t 0 (invs0 0) P).eval (M.eqPrice t P)
    have hsupp1 : ∀ R, R ≠ Sentence.top → R ≠ P → invs1 0 R = 0 := by
      intro R hRt hRP
      rw [hp1_eq, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      simp [hsupp0 R hRt hRP, hRP.symm, hRt.symm]
    have hnpi1 : ∀ R, R.IsPi → invs1 0 R = 0 := fun R hR =>
      hsupp1 R (fun h => Sentence.not_isPi_of_isDelta0 Sentence.top_isDelta0 (h ▸ hR))
        (fun h => Sentence.not_isPi_of_isSigma hPsig (h ▸ hR))
    have hp2 : M.phase2 t invs1 0 = invs1 0 :=
      M.phase2_unchanged_of_trivial_player_no_pi t 0 invs1 (Nat.zero_lt_succ t)
        (fun Q l => by rw [hagent]; exact passiveBuyer_player P amt hamt t Q l) hnpi1
    have hp3 : M.state (t + 1) 0 = invs1 0 := by
      change M.phase3 t (M.phase2 t invs1) 0 = invs1 0
      rw [M.phase3_unchanged_of_unresolved t 0 (M.phase2 t invs1) (Nat.zero_lt_succ t), hp2]
      intro R hR hRt
      rw [hp2] at hR
      have hRP : R = P := by
        by_contra hne
        exact Finsupp.mem_support_iff.mp hR (hsupp1 R hRt.1 hne)
      subst hRP
      cases hres : M.reality.resolve t R with
      | none => rfl
      | some b =>
        exact absurd (M.reality.delta0_only t R b hres) (Sentence.not_isDelta0_of_isSigma hPsig)
    refine ⟨fun R hRt hRP => by rw [hp3]; exact hsupp1 R hRt hRP, ?_⟩
    rw [hp3, hp1_eq, agentWealth_sub, agentWealth_add, agentWealth_single, agentWealth_single,
      sentenceWeight_tradable hPtr, sentenceWeight_top]
    have hgain : 0 ≤ (1 / 2 - M.eqPrice t P) * q := by
      dsimp only [q]
      by_cases hc : 0 < t + 1 ∧ M.canAfford t 0 (invs0 0) = true ∧ IsTradable P
      · rw [M.effDemand_of_afford hc.1 hc.2.1 hc.2.2, htr, Finsupp.single_eq_same]
        by_cases hphalf : M.eqPrice t P ≤ 1 / 2
        · have hqnn := DemandSchedule.eval_buyRamp_nonneg (a := (1 / 4 : ℚ)) (b := (1 / 2 : ℚ))
            (by norm_num) (by norm_num) (by norm_num) hamt (M.eqPrice t P)
          nlinarith
        · have hq0 := DemandSchedule.eval_buyRamp_ge (a := (1 / 4 : ℚ)) (b := (1 / 2 : ℚ))
            (by norm_num) (by norm_num) (by norm_num) hamt (le_of_not_ge hphalf)
          rw [hq0]; ring_nf; exact le_rfl
      · rw [M.effDemand_of_not_afford hc, DemandSchedule.eval_zero_schedule, mul_zero]
    linarith
  intro t
  induction t with
  | zero =>
    have h0 : M.phase0 0 (M.state 0) 0 = Finsupp.single Sentence.top (M.father.endowment 0) :=
      M.phase0_birth_eq 0
    refine ⟨fun R hRt _ => by rw [h0, Finsupp.single_apply]; simp [hRt.symm], ?_⟩
    rw [h0, agentWealth_single, sentenceWeight_top]; linarith
  | succ t ih =>
    have hph : M.phase0 (t + 1) (M.state (t + 1)) 0 = M.state (t + 1) 0 :=
      M.phase0_of_ne (Nat.succ_ne_zero t).symm (M.state (t + 1))
    rw [hph]
    obtain ⟨hs, hw⟩ := hstep t ih.1
    exact ⟨hs, le_trans ih.2 hw⟩

end VFMarket

end Papers.arxiv_2402_14021
