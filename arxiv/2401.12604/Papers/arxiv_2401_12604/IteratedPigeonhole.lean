module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Jain, Jiawei Li, Robert Robere,
   Zhiyang Xun, "On Pigeonhole Principles and Ramsey in TFNP", arXiv:2401.12604,
   https://arxiv.org/abs/2401.12604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12604.Compression
public import Papers.arxiv_2401_12604.PeckingOrder
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterated Pigeonhole: `UPLC`, `PLC`, and `T-UPLC`

This module formalizes Section 6.2 of *On Pigeonhole Principles and Ramsey in TFNP*
(arXiv:2401.12604): the classes `UPLC^{dt}`, `PLC^{dt}`, and `T-UPLC^{dt}` and their exact
placement in the Pecking Order.

## Main definitions

* `uplcRel`, `uplcFamily`, `UPLCdt`: Unary Long Choice (`def:uplc`, `main.tex:1579`).
* `plcRel`, `plcFamily`, `PLCdt`: Polynomial Long Choice (adaptive iterated pigeonhole).
* `tuplcRel`, `tuplcFamily`, `TUPLCdt`: Tight Unary Long Choice (`def: tuplc`, `main.tex:1663`).
* `halfPigeonFamily`: `(n/2)-Pigeon^{N}_{√N}` (`lem:pwpp-uplc`).

## Main results

* `isTotal_uplcRel`, `isTotal_plcRel`, `isTotal_tuplcRel`: totality via majority halving.
* `PPPdt_subset_PLCdt`: `PPP^{dt} ⊆ PLC^{dt}` (Pasarkar–Papadimitriou–Yannakakis 2023).
* `halfPigeonFamily_mem_UPLCdt`: Lemma `lem:pwpp-uplc` (`(n/2)-Pigeon^N_{√N} ∈ UPLC^{dt}`).
* `uplcFamily_not_mem_SAPdt`: Corollary `cor:uplc-ppp` (`UPLC^{dt} ⊈ SAP^{dt}`).
* `uplcFamily_mem_nPWPPdt`, `UPLCdt_subset_nPWPPdt`: Lemma `lem:uplc-pap`
  (`UPLC^{dt} ⊆ n-PWPP^{dt}`).
* `not_PPPdt_subset_UPLCdt`, `not_PLCdt_subset_UPLCdt`: Corollary `cor:uplc-plc`
  (`PPP^{dt} ⊈ UPLC^{dt}` and `PLC^{dt} ⊈ UPLC^{dt}`).
* `tuplcFamily_PAP_complete`, `TUPLCdt_eq_PAPdt`: Lemma `lem: tuplc pap`
  (`T-UPLC^{dt}` is `PAP^{dt}`-complete).
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib

/-! ### Majority-halving existence lemmas for `UPLC` and `T-UPLC` -/

/-- Lower-triangular prefix agreement for `a : Fin r → α` under `P : α → Fin (r - 1) → Bool`:
for every `j < r - 1`, all `a k` with `k ≥ j` agree on bits `0 .. j`. -/
@[expose] def IsLowerTriangular {α : Type*} {r : ℕ} (P : α → Fin (r - 1) → Bool)
    (a : Fin r → α) : Prop :=
  Function.Injective a ∧
  ∀ (j : Fin (r - 1)) (k₁ k₂ : Fin r), j.val ≤ k₁.val → j.val ≤ k₂.val →
    ∀ (b : Fin (r - 1)), b.val ≤ j.val → P (a k₁) b = P (a k₂) b

/-- Majority-halving existence for `UPLC`: on any finite set `U` with `2 ^ (r - 1) + 1 ≤ U.card`
(for `r ≥ 1`), every `P : α → Fin (r - 1) → Bool` admits an `r`-tuple in `U` satisfying the
lower-triangular condition. -/
theorem exists_isLowerTriangular {α : Type*} :
    ∀ (r : ℕ) (U : Finset α) (P : α → Fin (r - 1) → Bool),
      (1 ≤ r → 2 ^ (r - 1) + 1 ≤ U.card) →
      ∃ a : Fin r → α, (∀ i, a i ∈ U) ∧ IsLowerTriangular P a := by
  classical
  intro r
  induction r with
  | zero =>
    intro U P _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
  | succ r ih =>
    intro U P hcard
    cases r with
    | zero =>
      have hpos : 0 < U.card := by have := hcard (by omega); omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      refine ⟨fun _ => u, fun _ => hu, ?_, fun j => Fin.elim0 j⟩
      intro i j _; exact Fin.ext (by omega)
    | succ r =>
      have hU : 2 ^ (r + 1) + 1 ≤ U.card := hcard (by omega)
      let Utrue := U.filter fun u => P u ⟨0, Nat.succ_pos r⟩ = true
      let Ufalse := U.filter fun u => P u ⟨0, Nat.succ_pos r⟩ = false
      have hsum : Utrue.card + Ufalse.card = U.card := by
        have hdisj : Disjoint Utrue Ufalse := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          have e1 := (Finset.mem_filter.mp hu1).2
          have e2 := (Finset.mem_filter.mp hu2).2
          rw [e1] at e2; cases e2
        have hunion : Utrue ∪ Ufalse = U := by
          ext u; simp only [Utrue, Ufalse, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; cases hP : P u ⟨0, Nat.succ_pos r⟩
            · exact Or.inr ⟨h, rfl⟩
            · exact Or.inl ⟨h, rfl⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hhalf : ∃ (b₀ : Bool) (U₁ : Finset α), U₁ ⊆ U ∧ 2 ^ r + 1 ≤ U₁.card ∧
          ∀ u ∈ U₁, P u ⟨0, Nat.succ_pos r⟩ = b₀ := by
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
        by_cases hT : 2 ^ r + 1 ≤ Utrue.card
        · exact ⟨true, Utrue, Finset.filter_subset _ _, hT,
            fun u hu => (Finset.mem_filter.mp hu).2⟩
        · exact ⟨false, Ufalse, Finset.filter_subset _ _, by omega,
            fun u hu => (Finset.mem_filter.mp hu).2⟩
      obtain ⟨b₀, U₁, hU₁sub, hU₁card, hU₁bit⟩ := hhalf
      let P' : α → Fin r → Bool := fun u b => P u ⟨b.val + 1, by omega⟩
      obtain ⟨a', ha'U₁, ha'inj, ha'tri⟩ := ih U₁ P' (fun _ => by simpa using hU₁card)
      let used : Finset α := Finset.univ.image a'
      have hused_card : used.card = r + 1 := by
        rw [Finset.card_image_of_injective _ ha'inj, Finset.card_univ, Fintype.card_fin]
      have hlt : used.card < U₁.card := by
        have := Nat.lt_two_pow_self (n := r)
        omega
      obtain ⟨a₀, ha₀U₁, ha₀not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have ha₀not : ∀ i : Fin (r + 1), a' i ≠ a₀ := fun i heq =>
        ha₀not_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
      let a : Fin (r + 2) → α := Fin.cons a₀ a'
      have haU₁ : ∀ i : Fin (r + 2), a i ∈ U₁ := fun i =>
        Fin.cases ha₀U₁ ha'U₁ i
      refine ⟨a, fun i => hU₁sub (haU₁ i), ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun _ => rfl) (fun j' h => False.elim (ha₀not j' h.symm)) j
        · refine Fin.cases (fun h => False.elim (ha₀not i' h))
            (fun j' h => congrArg Fin.succ (ha'inj h)) j
      · intro j k₁ k₂ hk₁ hk₂ b hbj
        by_cases hb0 : b.val = 0
        · have hbeq : b = ⟨0, Nat.succ_pos r⟩ := Fin.ext hb0
          rw [hbeq, hU₁bit (a k₁) (haU₁ k₁), hU₁bit (a k₂) (haU₁ k₂)]
        · have hjpos : 1 ≤ j.val := by omega
          have hk1pos : 1 ≤ k₁.val := by omega
          have hk2pos : 1 ≤ k₂.val := by omega
          let j' : Fin r := ⟨j.val - 1, by omega⟩
          let k₁' : Fin (r + 1) := ⟨k₁.val - 1, by omega⟩
          let k₂' : Fin (r + 1) := ⟨k₂.val - 1, by omega⟩
          let b' : Fin r := ⟨b.val - 1, by omega⟩
          have heq1 : a k₁ = a' k₁' := by
            have : k₁ = k₁'.succ := Fin.ext (by dsimp [k₁']; omega)
            rw [this]; simp [a]
          have heq2 : a k₂ = a' k₂' := by
            have : k₂ = k₂'.succ := Fin.ext (by dsimp [k₂']; omega)
            rw [this]; simp [a]
          have hbeq : b = ⟨b'.val + 1, by omega⟩ := Fin.ext (by dsimp [b']; omega)
          rw [heq1, heq2, hbeq]
          exact ha'tri j' k₁' k₂' (by dsimp [j', k₁']; omega) (by dsimp [j', k₂']; omega)
            b' (by dsimp [b', j']; omega)

/-- Majority-halving chain lemma: given `m` bits `P : α → Fin m → Bool` and `U` with
`2 ^ m + 1 ≤ U.card`, there is a descending chain `chain : ℕ → Finset α` with `chain 0 = U`,
`chain (j + 1) ⊆ chain j`, `2 ^ (m - j) + 1 ≤ (chain j).card`, and all elements of `chain j`
agreeing on bits `0 .. j - 1`. -/
private theorem exists_halving_chain {α : Type*} (m : ℕ) (U : Finset α)
    (P : α → Fin m → Bool) (hU : 2 ^ m + 1 ≤ U.card) :
    ∃ chain : ℕ → Finset α,
      chain 0 = U ∧
      (∀ j, chain (j + 1) ⊆ chain j) ∧
      (∀ j ≤ m, 2 ^ (m - j) + 1 ≤ (chain j).card) ∧
      (∀ j ≤ m, ∀ u ∈ chain j, ∀ v ∈ chain j, ∀ b : Fin m, b.val < j → P u b = P v b) := by
  classical
  let step : ℕ → Finset α → Finset α := fun j S =>
    if hj : j < m then
      let S1 := S.filter fun u => P u ⟨j, hj⟩ = true
      let S0 := S.filter fun u => P u ⟨j, hj⟩ = false
      if S0.card ≤ S1.card then S1 else S0
    else S
  let chain : ℕ → Finset α := fun j => Nat.rec U step j
  have hchain_succ : ∀ j, chain (j + 1) = step j (chain j) := fun _ => rfl
  have hsub : ∀ j, chain (j + 1) ⊆ chain j := by
    intro j
    rw [hchain_succ]
    dsimp only [step]
    split_ifs <;> first | exact Finset.filter_subset _ _ | exact Finset.Subset.rfl
  have hsub_le : ∀ {j₁ j₂}, j₁ ≤ j₂ → chain j₂ ⊆ chain j₁ := by
    intro j₁ j₂ hle
    induction hle with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact (hsub _).trans ih
  have hcard : ∀ j ≤ m, 2 ^ (m - j) + 1 ≤ (chain j).card := by
    intro j
    induction j with
    | zero => intro _; simpa [chain] using hU
    | succ j ih =>
      intro hjm
      have hprev := ih (by omega)
      have hjlt : j < m := by omega
      rw [hchain_succ]
      dsimp only [step]
      simp only [hjlt, ↓reduceDIte]
      let S := chain j
      let S1 := S.filter fun u => P u ⟨j, hjlt⟩ = true
      let S0 := S.filter fun u => P u ⟨j, hjlt⟩ = false
      have hsum : S1.card + S0.card = S.card := by
        have hdisj : Disjoint S1 S0 := by
          rw [Finset.disjoint_left]
          intro u h1 h2
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          rw [e1] at e2; cases e2
        have hunion : S1 ∪ S0 = S := by
          ext u; simp only [S1, S0, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; cases hP : P u ⟨j, hjlt⟩
            · exact Or.inr ⟨h, rfl⟩
            · exact Or.inl ⟨h, rfl⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hpow : 2 ^ (m - j) = 2 * 2 ^ (m - (j + 1)) := by
        rw [show m - j = (m - (j + 1)) + 1 by omega, pow_succ']
      change 2 ^ (m - (j + 1)) + 1 ≤ (if S0.card ≤ S1.card then S1 else S0).card
      have hS : S.card = (chain j).card := rfl
      split_ifs with hle <;> omega
  have hagree : ∀ j ≤ m, ∀ u ∈ chain j, ∀ v ∈ chain j,
      ∀ b : Fin m, b.val < j → P u b = P v b := by
    intro j hjm u hu v hv b hbj
    have hbu : u ∈ chain (b.val + 1) := hsub_le (show b.val + 1 ≤ j by omega) hu
    have hbv : v ∈ chain (b.val + 1) := hsub_le (show b.val + 1 ≤ j by omega) hv
    rw [hchain_succ] at hbu hbv
    dsimp only [step] at hbu hbv
    simp only [b.isLt, ↓reduceDIte] at hbu hbv
    have hbeq : (⟨b.val, b.isLt⟩ : Fin m) = b := Fin.ext rfl
    split_ifs at hbu hbv
    · have e1 := (Finset.mem_filter.mp hbu).2
      have e2 := (Finset.mem_filter.mp hbv).2
      rw [hbeq] at e1 e2; exact e1.trans e2.symm
    · have e1 := (Finset.mem_filter.mp hbu).2
      have e2 := (Finset.mem_filter.mp hbv).2
      rw [hbeq] at e1 e2; exact e1.trans e2.symm
  exact ⟨chain, rfl, hsub, hcard, hagree⟩

/-- Tight lower-triangular condition (`def: tuplc`, `main.tex:1667`): for `ℓ ≤ m`, a tuple
`a : Fin (2 ^ ℓ + 1) → α` of distinct elements such that for every `i ≤ ℓ`, all `a k` with
`k ≥ 2 ^ ℓ - 2 ^ i` agree on the first `m - i` bits of `P`. -/
@[expose] def IsTightLowerTriangular {α : Type*} {ℓ m : ℕ} (P : α → Fin m → Bool)
    (a : Fin (2 ^ ℓ + 1) → α) : Prop :=
  Function.Injective a ∧
  ∀ (i : ℕ), i ≤ ℓ → ∀ (k₁ k₂ : Fin (2 ^ ℓ + 1)),
    2 ^ ℓ - 2 ^ i ≤ k₁.val → 2 ^ ℓ - 2 ^ i ≤ k₂.val →
    ∀ (b : Fin m), b.val < m - i → P (a k₁) b = P (a k₂) b

/-- Existence of a tight lower-triangular tuple in any `U` with `2 ^ m + 1 ≤ U.card` (`ℓ ≤ m`). -/
theorem exists_isTightLowerTriangular {α : Type*} {ℓ m : ℕ} (hℓm : ℓ ≤ m)
    (U : Finset α) (P : α → Fin m → Bool) (hU : 2 ^ m + 1 ≤ U.card) :
    ∃ a : Fin (2 ^ ℓ + 1) → α, (∀ k, a k ∈ U) ∧ IsTightLowerTriangular P a := by
  classical
  obtain ⟨chain, hch0, hch_sub, hch_card, hch_agree⟩ := exists_halving_chain m U P hU
  have hsub_le : ∀ {j₁ j₂}, j₁ ≤ j₂ → chain j₂ ⊆ chain j₁ := by
    intro j₁ j₂ hle
    induction hle with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact (hch_sub _).trans ih
  let level (r : ℕ) : ℕ := Nat.clog 2 (max 1 r)
  have hlevel_le : ∀ r ≤ 2 ^ ℓ, level r ≤ ℓ := by
    intro r hr
    unfold level
    have h1 : max 1 r ≤ 2 ^ ℓ := max_le Nat.one_le_two_pow hr
    exact (Nat.clog_mono_right 2 h1).trans (Nat.clog_pow 2 ℓ (by omega)).le
  have hr_lt_card : ∀ r ≤ 2 ^ ℓ, r < (chain (m - level r)).card := by
    intro r hr
    have hlv := hlevel_le r hr
    have hc := hch_card (m - level r) (Nat.sub_le m _)
    have hsub_eq : m - (m - level r) = level r := by omega
    rw [hsub_eq] at hc
    have hle_pow : r ≤ 2 ^ level r :=
      (le_max_right 1 r).trans (Nat.le_pow_clog (by omega) (max 1 r))
    omega
  suffices hbuild : ∀ (N : ℕ), N ≤ 2 ^ ℓ + 1 →
      ∃ rev : Fin N → α,
        Function.Injective rev ∧
        ∀ r : Fin N, rev r ∈ chain (m - level r.val) by
    obtain ⟨rev, hrev_inj, hrev_mem⟩ := hbuild (2 ^ ℓ + 1) le_rfl
    let a : Fin (2 ^ ℓ + 1) → α := fun k => rev ⟨2 ^ ℓ - k.val, by omega⟩
    refine ⟨a, fun k => ?_, ?_, ?_⟩
    · have hm := hrev_mem ⟨2 ^ ℓ - k.val, by omega⟩
      exact hch0 ▸ hsub_le (Nat.zero_le _) hm
    · intro k₁ k₂ heq
      have h := congrArg Fin.val (hrev_inj heq)
      dsimp only at h
      exact Fin.ext (by omega)
    · intro i hi k₁ k₂ hk₁ hk₂ b hbm
      have hlv1 : level (2 ^ ℓ - k₁.val) ≤ i := by
        unfold level
        have h1 : max 1 (2 ^ ℓ - k₁.val) ≤ 2 ^ i := max_le Nat.one_le_two_pow (by omega)
        exact (Nat.clog_mono_right 2 h1).trans (Nat.clog_pow 2 i (by omega)).le
      have hlv2 : level (2 ^ ℓ - k₂.val) ≤ i := by
        unfold level
        have h1 : max 1 (2 ^ ℓ - k₂.val) ≤ 2 ^ i := max_le Nat.one_le_two_pow (by omega)
        exact (Nat.clog_mono_right 2 h1).trans (Nat.clog_pow 2 i (by omega)).le
      have hm1 : a k₁ ∈ chain (m - i) :=
        hsub_le (show m - i ≤ m - level (2 ^ ℓ - k₁.val) by omega)
          (hrev_mem ⟨2 ^ ℓ - k₁.val, by omega⟩)
      have hm2 : a k₂ ∈ chain (m - i) :=
        hsub_le (show m - i ≤ m - level (2 ^ ℓ - k₂.val) by omega)
          (hrev_mem ⟨2 ^ ℓ - k₂.val, by omega⟩)
      exact hch_agree (m - i) (Nat.sub_le m i) (a k₁) hm1 (a k₂) hm2 b hbm
  intro N
  induction N with
  | zero => intro _; exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ N ih =>
    intro hNle
    obtain ⟨rev, hrev_inj, hrev_mem⟩ := ih (by omega)
    let target := chain (m - level N)
    let used : Finset α := Finset.univ.image rev
    have hused_card : used.card = N := by
      rw [Finset.card_image_of_injective _ hrev_inj, Finset.card_univ, Fintype.card_fin]
    have hlt : used.card < target.card := by
      rw [hused_card]; exact hr_lt_card N (by omega)
    obtain ⟨x, hx_t, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    let rev' : Fin (N + 1) → α := Fin.snoc rev x
    refine ⟨rev', ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
        exfalso
        simp only [rev', Fin.snoc_last, Fin.snoc_castSucc] at h
        exact hx_not (Finset.mem_image.mpr ⟨j', Finset.mem_univ j', h.symm⟩)
      · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
        · exfalso
          simp only [rev', Fin.snoc_last, Fin.snoc_castSucc] at h
          exact hx_not (Finset.mem_image.mpr ⟨i', Finset.mem_univ i', h⟩)
        · simp only [rev', Fin.snoc_castSucc] at h
          exact congrArg Fin.castSucc (hrev_inj h)
    · intro r
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · simpa [rev', target] using hx_t
      · simpa [rev'] using hrev_mem r'

/-! ### `UPLC`, `PLC`, and `T-UPLC` definitions and totality -/

/-- Decode a flat Boolean vector on `Fin (U * k)` into `Fin U → Fin k → Bool`. -/
@[expose] def decodeCircuit {U k : ℕ} (x : Fin (U * k) → Bool) (u : Fin U) (b : Fin k) : Bool :=
  x (finProdFinEquiv (u, b))

theorem decodeCircuit_apply {U k : ℕ} (x : Fin (U * k) → Bool) (u : Fin U) (b : Fin k) :
    decodeCircuit x u b = x (finProdFinEquiv (u, b)) := rfl

/-- **Definition `def:uplc`** (`main.tex:1579`): Unary Long Choice on `2 ^ n` strings and `n - 1`
output bits. -/
@[expose] def uplcRel (n : ℕ) : QueryRel (Fin (2 ^ n * (n - 1))) (Fin n → Fin (2 ^ n)) :=
  fun x a => IsLowerTriangular (decodeCircuit x) a

theorem isTotal_uplcRel (n : ℕ) : IsTotal (uplcRel n) := by
  intro x
  obtain ⟨a, _, ha⟩ := exists_isLowerTriangular n Finset.univ (decodeCircuit x) (fun hn => by
    simp only [Finset.card_univ, Fintype.card_fin]
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [pow_succ']
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    omega)
  exact ⟨a, ha⟩

/-- The `UPLC` query total search family. -/
@[expose] def uplcFamily : SearchFamily where
  inputLen n := 2 ^ n * (n - 1)
  Out n := Fin n → Fin (2 ^ n)
  rel n := uplcRel n
  total n := isTotal_uplcRel n

/-- Complexity class `UPLC^{dt}`: problems `PolyLogRed`-reducible to `uplcFamily`. -/
@[expose] def UPLCdt : Set SearchFamily := { R | PolyLogRed R uplcFamily }

/-- Decode an adaptive `PLC` predicate table on `Fin (n * (2^n + 1) * (2^n + 1))` into
`P : Fin n → Fin (2^n + 1) → Fin (2^n + 1) → Bool`, where step `j` uses `P j (a (j - 1)) v`
for `j ≥ 1` and `P 0 0 v` for `j = 0`. -/
@[expose] def decodePLC {n : ℕ} (x : Fin (n * (2 ^ n + 1) * (2 ^ n + 1)) → Bool)
    (j : Fin n) (u v : Fin (2 ^ n + 1)) : Bool :=
  x (finProdFinEquiv (finProdFinEquiv (j, u), v))

/-- Polynomial Long Choice (`PLC`, Pasarkar–Papadimitriou–Yannakakis 2023): adaptive iterated
pigeonhole on `2 ^ n + 1` elements and `n` adaptive predicates. Find `n + 2` distinct elements
`a 0, ..., a (n + 1)` such that for every `j < n`, the predicate at step `j` (adaptively keyed on
`a (j - 1)` when `j ≥ 1`, and on `0` when `j = 0`) is constant across all `a k` with `k > j`. -/
def plcRel (n : ℕ) : QueryRel (Fin (n * (2 ^ n + 1) * (2 ^ n + 1)))
    (Fin (n + 2) → Fin (2 ^ n + 1)) :=
  fun x a =>
    Function.Injective a ∧
    ∀ (j : Fin n) (k₁ k₂ : Fin (n + 2)), j.val < k₁.val → j.val < k₂.val →
      let prev : Fin (2 ^ n + 1) :=
        if hj : j.val = 0 then ⟨0, Nat.succ_pos _⟩ else a ⟨j.val - 1, by omega⟩
      decodePLC x j prev (a k₁) = decodePLC x j prev (a k₂)

theorem isTotal_plcRel (n : ℕ) : IsTotal (plcRel n) := by
  classical
  intro x
  suffices hgen : ∀ (m : ℕ) (U : Finset (Fin (2 ^ n + 1))) (prev0 : Fin (2 ^ n + 1))
      (hm : m ≤ n), 2 ^ m + 1 ≤ U.card →
      ∃ a : Fin (m + 2) → Fin (2 ^ n + 1),
        (∀ i, a i ∈ U) ∧ Function.Injective a ∧
        ∀ (j : Fin m) (k₁ k₂ : Fin (m + 2)), j.val < k₁.val → j.val < k₂.val →
          let prev : Fin (2 ^ n + 1) :=
            if j.val = 0 then prev0 else a ⟨j.val - 1, by omega⟩
          decodePLC x ⟨n - m + j.val, by omega⟩ prev (a k₁) =
          decodePLC x ⟨n - m + j.val, by omega⟩ prev (a k₂) by
    obtain ⟨a, _, hinj, hcond⟩ := hgen n Finset.univ ⟨0, Nat.succ_pos _⟩ le_rfl (by simp)
    refine ⟨a, hinj, fun j k₁ k₂ hk₁ hk₂ => ?_⟩
    simpa [Nat.sub_self] using hcond j k₁ k₂ hk₁ hk₂
  intro m
  induction m with
  | zero =>
    intro U _ _ hU
    have h2 : 2 ≤ U.card := by simpa using hU
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    have hrem : 0 < (U.erase u₀).card := by rw [Finset.card_erase_of_mem hu₀]; omega
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hrem
    have hne : u₁ ≠ u₀ := (Finset.mem_erase.mp hu₁).1
    have hu₁U : u₁ ∈ U := (Finset.mem_erase.mp hu₁).2
    let a : Fin 2 → Fin (2 ^ n + 1) := fun i => if i.val = 0 then u₀ else u₁
    refine ⟨a, fun i => by dsimp [a]; split_ifs <;> assumption, ?_, fun j => Fin.elim0 j⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [a, hne, hne.symm] at hij ⊢
  | succ m ih =>
    intro U prev0 hm hU
    let j₀ : Fin n := ⟨n - (m + 1), by omega⟩
    let Utrue := U.filter fun u => decodePLC x j₀ prev0 u = true
    let Ufalse := U.filter fun u => decodePLC x j₀ prev0 u = false
    have hsum : Utrue.card + Ufalse.card = U.card := by
      have hdisj : Disjoint Utrue Ufalse := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        rw [e1] at e2; cases e2
      have hunion : Utrue ∪ Ufalse = U := by
        ext u; simp only [Utrue, Ufalse, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; cases hP : decodePLC x j₀ prev0 u
          · exact Or.inr ⟨h, rfl⟩
          · exact Or.inl ⟨h, rfl⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    -- Pick `a₀ ∈ U` and `U₁ ⊆ U.erase a₀` of card `≥ 2^m + 1` on which `decodePLC x j₀ prev0` is
    -- constant!
    have hsplit : ∃ (a₀ : Fin (2 ^ n + 1)) (b₀ : Bool) (U₁ : Finset (Fin (2 ^ n + 1))),
        a₀ ∈ U ∧ U₁ ⊆ U.erase a₀ ∧ 2 ^ m + 1 ≤ U₁.card ∧
        ∀ u ∈ U₁, decodePLC x j₀ prev0 u = b₀ := by
      by_cases hT : 2 ^ m + 1 ≤ Utrue.card
      · by_cases hFne : 0 < Ufalse.card
        · obtain ⟨a₀, ha₀F⟩ := Finset.card_pos.mp hFne
          have ha₀U : a₀ ∈ U := (Finset.mem_filter.mp ha₀F).1
          have ha₀_bit : decodePLC x j₀ prev0 a₀ = false := (Finset.mem_filter.mp ha₀F).2
          refine ⟨a₀, true, Utrue, ha₀U, ?_, hT, fun u hu => (Finset.mem_filter.mp hu).2⟩
          intro u hu
          have huU : u ∈ U := (Finset.mem_filter.mp hu).1
          have hub : decodePLC x j₀ prev0 u = true := (Finset.mem_filter.mp hu).2
          exact Finset.mem_erase.mpr ⟨(fun heq => by rw [heq, ha₀_bit] at hub; cases hub), huU⟩
        · have hF0 : Ufalse.card = 0 := by omega
          have hTbig : 2 ^ (m + 1) + 1 ≤ Utrue.card := by omega
          obtain ⟨a₀, ha₀T⟩ := Finset.card_pos.mp (by omega : 0 < Utrue.card)
          refine ⟨a₀, true, Utrue.erase a₀, (Finset.mem_filter.mp ha₀T).1, ?_, ?_, ?_⟩
          · intro u hu
            obtain ⟨hne, huT⟩ := Finset.mem_erase.mp hu
            exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp huT).1⟩
          · rw [Finset.card_erase_of_mem ha₀T]; omega
          · intro u hu; exact (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
      · have hF : 2 ^ m + 1 ≤ Ufalse.card := by omega
        by_cases hTne : 0 < Utrue.card
        · obtain ⟨a₀, ha₀T⟩ := Finset.card_pos.mp hTne
          have ha₀U : a₀ ∈ U := (Finset.mem_filter.mp ha₀T).1
          have ha₀_bit : decodePLC x j₀ prev0 a₀ = true := (Finset.mem_filter.mp ha₀T).2
          refine ⟨a₀, false, Ufalse, ha₀U, ?_, hF, fun u hu => (Finset.mem_filter.mp hu).2⟩
          intro u hu
          have huU : u ∈ U := (Finset.mem_filter.mp hu).1
          have hub : decodePLC x j₀ prev0 u = false := (Finset.mem_filter.mp hu).2
          exact Finset.mem_erase.mpr ⟨(fun heq => by rw [heq, ha₀_bit] at hub; cases hub), huU⟩
        · have hT0 : Utrue.card = 0 := by omega
          have hFbig : 2 ^ (m + 1) + 1 ≤ Ufalse.card := by omega
          obtain ⟨a₀, ha₀F⟩ := Finset.card_pos.mp (by omega : 0 < Ufalse.card)
          refine ⟨a₀, false, Ufalse.erase a₀, (Finset.mem_filter.mp ha₀F).1, ?_, ?_, ?_⟩
          · intro u hu
            obtain ⟨hne, huF⟩ := Finset.mem_erase.mp hu
            exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp huF).1⟩
          · rw [Finset.card_erase_of_mem ha₀F]; omega
          · intro u hu; exact (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
    obtain ⟨a₀, b₀, U₁, ha₀U, hU₁sub, hU₁card, hU₁bit⟩ := hsplit
    obtain ⟨a', ha'U₁, ha'inj, ha'cond⟩ := ih U₁ a₀ (by omega) hU₁card
    let a : Fin (m + 3) → Fin (2 ^ n + 1) := Fin.cons a₀ a'
    have ha'_ne : ∀ i : Fin (m + 2), a' i ≠ a₀ := fun i heq =>
      (Finset.mem_erase.mp (hU₁sub (ha'U₁ i))).1 heq
    refine ⟨a, fun i => Fin.cases ha₀U (fun i' => (Finset.mem_erase.mp (hU₁sub (ha'U₁ i'))).2) i,
      ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun _ => rfl) (fun j' h => False.elim (ha'_ne j' h.symm)) j
      · refine Fin.cases (fun h => False.elim (ha'_ne i' h))
          (fun j' h => congrArg Fin.succ (ha'inj h)) j
    · intro j k₁ k₂ hk₁ hk₂
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte]
        have hj_eq : (⟨n - (m + 1) + 0, by omega⟩ : Fin n) = j₀ :=
          Fin.ext (Nat.add_zero _)
        let k₁' : Fin (m + 2) := ⟨k₁.val - 1, by omega⟩
        let k₂' : Fin (m + 2) := ⟨k₂.val - 1, by omega⟩
        have heq1 : a k₁ = a' k₁' := by
          have : k₁ = k₁'.succ := Fin.ext (by dsimp [k₁']; omega)
          rw [this]; rfl
        have heq2 : a k₂ = a' k₂' := by
          have : k₂ = k₂'.succ := Fin.ext (by dsimp [k₂']; omega)
          rw [this]; rfl
        rw [hj_eq, heq1, heq2, hU₁bit (a' k₁') (ha'U₁ k₁'), hU₁bit (a' k₂') (ha'U₁ k₂')]
      · simp only [hj0, ↓reduceIte]
        let j' : Fin m := ⟨j.val - 1, by omega⟩
        let k₁' : Fin (m + 2) := ⟨k₁.val - 1, by omega⟩
        let k₂' : Fin (m + 2) := ⟨k₂.val - 1, by omega⟩
        have heq1 : a k₁ = a' k₁' := by
          have : k₁ = k₁'.succ := Fin.ext (by dsimp [k₁']; omega)
          rw [this]; rfl
        have heq2 : a k₂ = a' k₂' := by
          have : k₂ = k₂'.succ := Fin.ext (by dsimp [k₂']; omega)
          rw [this]; rfl
        have hidx : (⟨n - (m + 1) + j.val, by omega⟩ : Fin n) = ⟨n - m + j'.val, by omega⟩ :=
          Fin.ext (by dsimp [j']; omega)
        have hprev : a ⟨j.val - 1, by omega⟩ =
            if j'.val = 0 then a₀ else a' ⟨j'.val - 1, by omega⟩ := by
          by_cases hj1 : j'.val = 0
          · simp only [hj1, ↓reduceIte]
            have : (⟨j.val - 1, by omega⟩ : Fin (m + 3)) = 0 :=
              Fin.ext (show j.val - 1 = 0 by dsimp [j'] at hj1; omega)
            rw [this]; rfl
          · simp only [hj1, ↓reduceIte]
            have : (⟨j.val - 1, by omega⟩ : Fin (m + 3)) =
              (⟨j'.val - 1, by omega⟩ : Fin (m + 2)).succ :=
              Fin.ext (show j.val - 1 = j'.val - 1 + 1 by dsimp [j'] at hj1 ⊢; omega)
            rw [this]; rfl
        rw [hidx, heq1, heq2, hprev]
        exact ha'cond j' k₁' k₂' (by dsimp [j', k₁']; omega) (by dsimp [j', k₂']; omega)

/-- The `PLC` query total search family. -/
def plcFamily : SearchFamily where
  inputLen n := n * (2 ^ n + 1) * (2 ^ n + 1)
  Out n := Fin (n + 2) → Fin (2 ^ n + 1)
  rel n := plcRel n
  total n := isTotal_plcRel n

/-- Complexity class `PLC^{dt}`: problems `PolyLogRed`-reducible to `plcFamily`. -/
def PLCdt : Set SearchFamily := { R | PolyLogRed R plcFamily }

/-- `PPP^{dt} ⊆ PLC^{dt}` (Pasarkar–Papadimitriou–Yannakakis 2023): direct depth-1 reduction from
`2-Pigeon^{2^n + 1}_{2^n}` to `plcRel n` setting `P_j(u, v) := bit_j(h(v))`. Then `a n` and
`a (n + 1)` are distinct pigeons agreeing on all `n` bits of `h`. -/
theorem PPPdt_subset_PLCdt : PPPdt ⊆ PLCdt := by
  intro R hR
  refine polyLogRed_trans hR ⟨10, 2, fun n => ⟨n, ?_, ?_, ?_⟩⟩
  · have hL_ge : n ≤ logSize ((tightPigeonFamily (fun _ => 2) (fun _ => le_rfl)).inputLen n) :=
      le_logSize_tightPigeon _ n
    have hL1 := one_le_logSize ((tightPigeonFamily (fun _ => 2) (fun _ => le_rfl)).inputLen n)
    dsimp only [plcFamily]
    have h1 : n * (2 ^ n + 1) * (2 ^ n + 1) ≤ 2 ^ (3 * n + 4) := by
      have hn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      have h2n : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
        have := Nat.one_le_two_pow (n := n); rw [pow_succ']; omega
      calc n * (2 ^ n + 1) * (2 ^ n + 1)
          ≤ 2 ^ n * 2 ^ (n + 1) * 2 ^ (n + 1) := Nat.mul_le_mul (Nat.mul_le_mul hn h2n) h2n
        _ = 2 ^ (n + (n + 1) + (n + 1)) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (3 * n + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : logSize (n * (2 ^ n + 1) * (2 ^ n + 1)) ≤ 3 * n + 6 :=
      (logSize_mono h1).trans (logSize_two_pow_le (3 * n + 4))
    have hsq : logSize ((tightPigeonFamily (fun _ => 2) (fun _ => le_rfl)).inputLen n) ≤
        (logSize ((tightPigeonFamily (fun _ => 2) (fun _ => le_rfl)).inputLen n)) ^ 2 := by
      rw [sq]; exact Nat.le_mul_self _
    nlinarith
  · exact
    { f := fun idx =>
        let p1 := finProdFinEquiv.symm idx
        let p0 := finProdFinEquiv.symm p1.1
        let j : Fin n := p0.1
        let v : Fin (2 ^ n + 1) := p1.2
        have hj : j.val < bitWidth (2 ^ n) := by rw [bitWidth_two_pow]; omega
        .node (finProdFinEquiv (⟨v.val, by simpa using v.isLt⟩, ⟨j.val, hj⟩))
          (.leaf false) (.leaf true)
      g := fun a =>
        .leaf (({⟨(a ⟨n, by omega⟩).val, by simpa using (a ⟨n, by omega⟩).isLt⟩,
                 ⟨(a ⟨n + 1, by omega⟩).val, by simpa using (a ⟨n + 1, by omega⟩).isLt⟩} :
                 Finset (Fin ((2 - 1) * 2 ^ n + 1))))
      correct := fun x a ⟨hainj, haagree⟩ => by
        let p₁ : Fin ((2 - 1) * 2 ^ n + 1) :=
          ⟨(a ⟨n, by omega⟩).val, by simpa using (a ⟨n, by omega⟩).isLt⟩
        let p₂ : Fin ((2 - 1) * 2 ^ n + 1) :=
          ⟨(a ⟨n + 1, by omega⟩).val, by simpa using (a ⟨n + 1, by omega⟩).isLt⟩
        have hne : p₁ ≠ p₂ := by
          intro heq
          have hval : (a ⟨n, by omega⟩).val = (a ⟨n + 1, by omega⟩).val :=
            congrArg (Fin.val (n := (2 - 1) * 2 ^ n + 1)) heq
          have hidx := hainj (Fin.ext hval)
          have hval2 : n = n + 1 := congrArg Fin.val hidx
          omega
        have hEq : decodeMap (Nat.two_pow_pos n) x p₁ = decodeMap (Nat.two_pow_pos n) x p₂ := by
          let x' : Fin (((2 - 1) * 2 ^ n + 1) * bitWidth (2 ^ n)) → Bool := x
          change decodeMap (Nat.two_pow_pos n) x' p₁ = decodeMap (Nat.two_pow_pos n) x' p₂
          by_cases hn0 : n = 0
          · subst hn0
            exact Fin.ext (by
              have h1 := (decodeMap (Nat.two_pow_pos 0) x' p₁).isLt
              have h2 := (decodeMap (Nat.two_pow_pos 0) x' p₂).isLt
              norm_num at h1 h2; omega)
          · have hbw : bitWidth (2 ^ n) = n := by rw [bitWidth_two_pow]; omega
            rw [decodeMap_apply, decodeMap_apply, decodeFin_eq_dite, decodeFin_eq_dite]
            have hbits : (fun b : Fin (bitWidth (2 ^ n)) => x' (finProdFinEquiv (p₁, b))) =
                (fun b : Fin (bitWidth (2 ^ n)) => x' (finProdFinEquiv (p₂, b))) := by
              funext b
              let j : Fin n := ⟨b.val, b.isLt.trans_eq hbw⟩
              have hag := haagree j ⟨n, by omega⟩ ⟨n + 1, by omega⟩
                (by dsimp [j]; omega) (by dsimp [j]; omega)
              dsimp only [decodePLC] at hag
              simp only [Equiv.symm_apply_apply] at hag
              have hbeq : (⟨j.val, by rw [bitWidth_two_pow]; omega⟩ : Fin (bitWidth (2 ^ n))) = b :=
                Fin.ext rfl
              rw [hbeq] at hag
              dsimp only [DecisionTree.eval] at hag
              cases hx1 : x' (finProdFinEquiv (p₁, b)) <;> cases hx2 : x' (finProdFinEquiv (p₂,
                b)) <;>
                simp_all [x', p₁, p₂]
            rw [hbits]
        refine ⟨?_, decodeMap (Nat.two_pow_pos n) x p₁, fun p hp => ?_⟩
        · change ({p₁, p₂} : Finset (Fin ((2 - 1) * 2 ^ n + 1))).card = 2
          exact Finset.card_pair hne
        · change p ∈ ({p₁, p₂} : Finset (Fin ((2 - 1) * 2 ^ n + 1))) at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · rfl
          · exact hEq.symm }
  · have hL1 := one_le_logSize ((tightPigeonFamily (fun _ => 2) (fun _ => le_rfl)).inputLen n)
    refine ⟨fun _ => by change 1 ≤ _; omega, fun _ => Nat.zero_le _⟩

/-- **Definition `def: tuplc`** (`main.tex:1663`): Tight Unary Long Choice at parameter `ℓ`, with
`n = 2 ^ ℓ`, universe `2 ^ n + 1`, and `n`-bit output `P : Fin (2 ^ n + 1) → Fin n → Bool`. -/
@[expose] def tuplcRel (ℓ : ℕ) : QueryRel (Fin ((2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ))
    (Fin (2 ^ ℓ + 1) → Fin (2 ^ (2 ^ ℓ) + 1)) :=
  fun x a => IsTightLowerTriangular (decodeCircuit x) a

theorem isTotal_tuplcRel (ℓ : ℕ) : IsTotal (tuplcRel ℓ) := by
  intro x
  have hℓ : ℓ ≤ 2 ^ ℓ := Nat.lt_two_pow_self.le
  obtain ⟨a, _, ha⟩ := exists_isTightLowerTriangular hℓ Finset.univ (decodeCircuit x) (by simp)
  exact ⟨a, ha⟩

/-- The `T-UPLC` query total search family (indexed by `ℓ`, with `n = 2 ^ ℓ`). -/
@[expose] def tuplcFamily : SearchFamily where
  inputLen ℓ := (2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ
  Out ℓ := Fin (2 ^ ℓ + 1) → Fin (2 ^ (2 ^ ℓ) + 1)
  rel ℓ := tuplcRel ℓ
  total ℓ := isTotal_tuplcRel ℓ

theorem tuplcFamily_inputLen (ℓ : ℕ) : tuplcFamily.inputLen ℓ = (2 ^ (2 ^ ℓ) + 1) * 2 ^ ℓ := rfl

theorem tuplcFamily_rel (ℓ : ℕ) : tuplcFamily.rel ℓ = tuplcRel ℓ := rfl

/-- Complexity class `T-UPLC^{dt}`: problems `PolyLogRed`-reducible to `tuplcFamily`. -/
@[expose] def TUPLCdt : Set SearchFamily := { R | PolyLogRed R tuplcFamily }

/-! ### Lemma `lem:pwpp-uplc` and Corollary `cor:uplc-ppp` (`UPLC^{dt} ⊈ SAP^{dt}`) -/

/-- The `(k)-Pigeon^{2^{2k}}_{2^k}` family (`(n/2)-Pigeon^N_{√N}` with `k = max 2 n`). -/
def halfPigeonFamily : SearchFamily where
  inputLen n := 2 ^ (2 * max 2 n) * bitWidth (2 ^ max 2 n)
  Out n := Finset (Fin (2 ^ (2 * max 2 n)))
  rel n := pigeonRel (max 2 n) (2 ^ (2 * max 2 n)) (2 ^ max 2 n) (Nat.two_pow_pos _)
  total n := isTotal_pigeonRel (by omega) (Nat.two_pow_pos _) (by
    set k := max 2 n
    have hk : 2 ≤ k := le_max_left 2 n
    have hlt : k - 1 < 2 ^ k := lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le
    calc (k - 1) * 2 ^ k < 2 ^ k * 2 ^ k := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos k)
      _ = 2 ^ (2 * k) := by rw [← pow_add, two_mul])

/-- **Lemma `lem:pwpp-uplc`** (`main.tex:1610`): `(n/2)-Pigeon^N_{√N} ∈ UPLC^{dt}` via padding
the `k`-bit pigeonhole map with `k - 1` trailing zeros into a `2k`-parameter `UPLC` instance. -/
theorem halfPigeonFamily_mem_UPLCdt : halfPigeonFamily ∈ UPLCdt := by
  refine ⟨10, 2, fun n => ?_⟩
  set k := max 2 n
  have hk : 2 ≤ k := le_max_left 2 n
  have hbw : bitWidth (2 ^ k) = k := by rw [bitWidth_two_pow]; omega
  refine ⟨2 * k, ?_, ?_, ?_⟩
  · have hL_ge : 2 * k ≤ logSize (halfPigeonFamily.inputLen n) := by
      dsimp only [halfPigeonFamily]
      have h1 : 2 ^ (2 * k) ≤ 2 ^ (2 * k) * bitWidth (2 ^ k) :=
        Nat.le_mul_of_pos_right _ (one_le_bitWidth _)
      calc 2 * k = Nat.clog 2 (2 ^ (2 * k)) := (Nat.clog_pow 2 (2 * k) (by omega)).symm
        _ ≤ Nat.clog 2 (2 ^ (2 * k) * bitWidth (2 ^ k) + 2) := Nat.clog_mono_right 2 (by omega)
    have hL1 := one_le_logSize (halfPigeonFamily.inputLen n)
    dsimp only [uplcFamily]
    have hup : logSize (2 ^ (2 * k) * (2 * k - 1)) ≤ 4 * k + 4 := by
      have h1 : 2 ^ (2 * k) * (2 * k - 1) ≤ 2 ^ (4 * k) := by
        have hlt : 2 * k - 1 ≤ 2 ^ (2 * k) := le_trans (Nat.sub_le _ _) Nat.lt_two_pow_self.le
        calc 2 ^ (2 * k) * (2 * k - 1) ≤ 2 ^ (2 * k) * 2 ^ (2 * k) := Nat.mul_le_mul_left _ hlt
          _ = 2 ^ (4 * k) := by rw [← pow_add]; congr 1; omega
      exact (logSize_mono h1).trans ((logSize_two_pow_le (4 * k)).trans (by omega))
    have hsq : logSize (halfPigeonFamily.inputLen n) ≤
        (logSize (halfPigeonFamily.inputLen n)) ^ 2 := by
      rw [sq]; exact Nat.le_mul_self _
    nlinarith
  · exact
    { f := fun idx =>
        let pair := finProdFinEquiv.symm idx
        let u : Fin (2 ^ (2 * k)) := pair.1
        let b : Fin (2 * k - 1) := pair.2
        if hb : b.val < k then
          .node (finProdFinEquiv (u, ⟨b.val, by rw [hbw]; exact hb⟩)) (.leaf false) (.leaf true)
        else
          .leaf false
      g := fun a =>
        .leaf (Finset.univ.image fun i : Fin k => a ⟨k - 1 + i.val, by omega⟩)
      correct := fun x a ⟨hainj, hatri⟩ => by
        let fIdx : Fin k → Fin (2 * k) := fun i => ⟨k - 1 + i.val, by omega⟩
        have hfInj : Function.Injective (fun i : Fin k => a (fIdx i)) := by
          intro i₁ i₂ heq
          have h := congrArg Fin.val (hainj heq)
          dsimp only [fIdx] at h
          exact Fin.ext (by omega)
        let S : Finset (Fin (2 ^ (2 * k))) := Finset.univ.image (fun i : Fin k => a (fIdx i))
        have hScard : S.card = k := by
          rw [Finset.card_image_of_injective _ hfInj, Finset.card_univ, Fintype.card_fin]
        let y := decodeMap (Nat.two_pow_pos k) x (a ⟨k - 1, by omega⟩)
        refine ⟨?_, y, fun p hp => ?_⟩
        · change S.card = k; exact hScard
        · change p ∈ S at hp
          simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hp
          obtain ⟨i, rfl⟩ := hp
          dsimp only [halfPigeonFamily] at x ⊢
          unfold y
          rw [decodeMap_apply, decodeMap_apply, decodeFin_eq_dite, decodeFin_eq_dite]
          have hbits : (fun b : Fin (bitWidth (2 ^ k)) => x (finProdFinEquiv (a (fIdx i), b))) =
              (fun b : Fin (bitWidth (2 ^ k)) =>
                x (finProdFinEquiv (a ⟨k - 1, by omega⟩, b))) := by
            funext b
            have hbk : b.val < k := b.isLt.trans_eq hbw
            have htri := hatri ⟨k - 1, by omega⟩ (fIdx i) ⟨k - 1, by omega⟩
              (by dsimp [fIdx]; omega) (by omega) ⟨b.val, by omega⟩ (show b.val ≤ k - 1 by omega)
            dsimp only [decodeCircuit] at htri
            simp only [Equiv.symm_apply_apply, hbk, ↓reduceDIte] at htri
            have hbeq : (⟨b.val, b.isLt⟩ : Fin (bitWidth (2 ^ k))) = b :=
              Fin.ext rfl
            rw [hbeq] at htri
            dsimp only [DecisionTree.eval] at htri
            cases hx1 : x (finProdFinEquiv (a (fIdx i), b)) <;>
              cases hx2 : x (finProdFinEquiv (a ⟨k - 1, by omega⟩, b)) <;>
              simp_all
          rw [hbits] }
  · refine ⟨fun idx => ?_, fun _ => Nat.zero_le _⟩
    dsimp only
    split_ifs
    · change 1 ≤ _; omega
    · exact Nat.zero_le _

/-- Helper: if `t` is subpolynomial then for all sufficiently large `n` and all `m ≤ K * n^deg`,
`t m < n`. -/
private theorem subpoly_eventually_lt {t : ℕ → ℕ} (hsub : IsSubpolynomial t) (K deg : ℕ) :
    ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ m ≤ K * n ^ deg, t m < n := by
  obtain ⟨m₀, hm₀⟩ := hsub (deg + 1) (by omega)
  let B : ℕ := ((Finset.range (m₀ + 1)).sup t) + 1
  refine ⟨max (K + 1) B, fun n hn m hm => ?_⟩
  by_cases hmbig : m₀ ≤ m
  · have hpow := hm₀ m hmbig
    by_contra hge
    have hnge : n ≤ t m := by omega
    have h1 : n ^ (deg + 1) ≤ (t m) ^ (deg + 1) := Nat.pow_le_pow_left hnge _
    have h2 : K * n ^ deg < n ^ (deg + 1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right (by omega : K < n) (Nat.pow_pos (by omega : 0 < n))
    omega
  · have hmem : m ∈ Finset.range (m₀ + 1) := Finset.mem_range.mpr (by omega)
    have hle : t m ≤ (Finset.range (m₀ + 1)).sup t := Finset.le_sup hmem
    omega

/-- **Corollary `cor:uplc-ppp`** (`main.tex:1622`): `UPLC^{dt} ⊈ SAP^{dt}` (in fact
`uplcFamily ∉ SAPdt`). -/
theorem uplcFamily_not_mem_SAPdt : uplcFamily ∉ SAPdt := by
  rintro ⟨t, ht, hsub, hUPLC⟩
  have hRed : PolyLogRed halfPigeonFamily (tightPigeonFamily t ht) :=
    polyLogRed_trans halfPigeonFamily_mem_UPLCdt hUPLC
  obtain ⟨C, c, hRed⟩ := hRed
  let deg : ℕ := c + 1
  let K : ℕ := C * 8 ^ (c + 1) + C + 10
  have hL_le : ∀ n ≥ 2, logSize (halfPigeonFamily.inputLen n) ≤ 4 * n := by
    intro n hn
    dsimp only [halfPigeonFamily]
    have hmax : max 2 n = n := max_eq_right hn
    rw [hmax, bitWidth_two_pow, max_eq_right (by omega : 1 ≤ n)]
    have h1 : 2 ^ (2 * n) * n + 2 ≤ 2 ^ (4 * n) := by
      have hn2 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      have h2n : 2 ^ (2 * n) * n ≤ 2 ^ (3 * n) := by
        calc 2 ^ (2 * n) * n ≤ 2 ^ (2 * n) * 2 ^ n := Nat.mul_le_mul_left _ hn2
          _ = 2 ^ (3 * n) := by rw [← pow_add]; congr 1; omega
      have h34 : 2 ^ (3 * n) + 2 ≤ 2 ^ (4 * n) := by
        have hpos : 2 ≤ 2 ^ (3 * n) := by
          have : 2 ^ 1 ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        have hmul : 2 * 2 ^ (3 * n) ≤ 2 ^ (4 * n) := by
          calc 2 * 2 ^ (3 * n) = 2 ^ (3 * n + 1) := by rw [pow_succ']
            _ ≤ 2 ^ (4 * n) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega
    exact (Nat.clog_mono_right 2 h1).trans_eq (Nat.clog_pow 2 (4 * n) (by omega))
  obtain ⟨n₁, hn₁⟩ := exists_poly_le_two_pow_div_two (K ^ 4 + 10) (4 * deg + 1)
  obtain ⟨n₂, hn₂⟩ := subpoly_eventually_lt hsub K deg
  let n : ℕ := max n₁ (max n₂ 10)
  have hn2 : 2 ≤ n := by omega
  have hmax : max 2 n = n := max_eq_right hn2
  obtain ⟨m, hmSize, red, hredDepth⟩ := hRed n
  have hL : logSize (halfPigeonFamily.inputLen n) ≤ 4 * n := hL_le n hn2
  let d : ℕ := C * (logSize (halfPigeonFamily.inputLen n)) ^ c + C
  have hd_le : d ≤ K * n ^ deg := by
    dsimp only [d, K, deg]
    have hpow : (logSize (halfPigeonFamily.inputLen n)) ^ c ≤ 4 ^ c * n ^ c := by
      calc (logSize (halfPigeonFamily.inputLen n)) ^ c ≤ (4 * n) ^ c := Nat.pow_le_pow_left hL c
        _ = 4 ^ c * n ^ c := Nat.mul_pow 4 n c
    have h48 : 4 ^ c ≤ 8 ^ (c + 1) := by
      calc 4 ^ c ≤ 8 ^ c := Nat.pow_le_pow_left (by omega) c
        _ ≤ 8 ^ (c + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ c)
    have hnc : n ^ c ≤ n ^ (c + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ c)
    have h1n : 1 ≤ n ^ (c + 1) := Nat.one_le_pow _ _ (by omega)
    calc C * (logSize (halfPigeonFamily.inputLen n)) ^ c + C
        ≤ C * (4 ^ c * n ^ c) + C := Nat.add_le_add_right (Nat.mul_le_mul_left C hpow) C
      _ ≤ C * (8 ^ (c + 1) * n ^ (c + 1)) + C * n ^ (c + 1) := by
          have hmul1 : 4 ^ c * n ^ c ≤ 8 ^ (c + 1) * n ^ (c + 1) := Nat.mul_le_mul h48 hnc
          exact Nat.add_le_add (Nat.mul_le_mul_left C hmul1) (Nat.le_mul_of_pos_right C h1n)
      _ = (C * 8 ^ (c + 1) + C) * n ^ (c + 1) := by ring
      _ ≤ (C * 8 ^ (c + 1) + C + 10) * n ^ (c + 1) := Nat.mul_le_mul_right _ (by omega)
  have hm_le : m ≤ K * n ^ deg := ((le_logSize_tightPigeon ht m).trans hmSize).trans hd_le
  have htm_lt : t m < n := hn₂ n (by omega) m hm_le
  have hndeg1 : 1 ≤ n ^ deg := Nat.one_le_pow _ _ (by omega)
  have hd_max : max 1 d ≤ K * n ^ deg :=
    max_le (hndeg1.trans (Nat.le_mul_of_pos_left _ (by dsimp [K]; omega))) hd_le
  have hbw_m : bitWidth (2 ^ m) ≤ K * n ^ deg := by
    rw [bitWidth_two_pow]
    exact max_le (hndeg1.trans (Nat.le_mul_of_pos_left _ (by dsimp [K]; omega))) hm_le
  -- Apply `no_dtReduction_pigeon_of_lt` (`thm:general_lb`)!
  have hbound : (t m - 1) * (max 1 d * bitWidth (2 ^ m)) ^ 2 ≤ 2 ^ n / 2 := by
    have h1 : t m - 1 ≤ n := by omega
    have hprod : max 1 d * bitWidth (2 ^ m) ≤ K ^ 2 * n ^ (2 * deg) := by
      calc max 1 d * bitWidth (2 ^ m)
          ≤ (K * n ^ deg) * (K * n ^ deg) := Nat.mul_le_mul hd_max hbw_m
        _ = K ^ 2 * (n ^ deg * n ^ deg) := by ring
        _ = K ^ 2 * n ^ (2 * deg) := by rw [← pow_add, show deg + deg = 2 * deg by ring]
    have hsq : (max 1 d * bitWidth (2 ^ m)) ^ 2 ≤ K ^ 4 * n ^ (4 * deg) := by
      calc (max 1 d * bitWidth (2 ^ m)) ^ 2
          ≤ (K ^ 2 * n ^ (2 * deg)) ^ 2 := Nat.pow_le_pow_left hprod 2
        _ = K ^ 4 * n ^ (4 * deg) := by rw [Nat.mul_pow, ← pow_mul, ← pow_mul]; ring
    have h4 : (t m - 1) * (max 1 d * bitWidth (2 ^ m)) ^ 2 ≤ (K ^ 4 + 10) * n ^ (4 * deg + 1) := by
      calc (t m - 1) * (max 1 d * bitWidth (2 ^ m)) ^ 2
          ≤ n * (K ^ 4 * n ^ (4 * deg)) := Nat.mul_le_mul h1 hsq
        _ = K ^ 4 * n ^ (4 * deg + 1) := by ring
        _ ≤ (K ^ 4 + 10) * n ^ (4 * deg + 1) := Nat.mul_le_mul_right _ (by omega)
    exact (h4.trans (Nat.le_add_right _ _)).trans (hn₁ n (by omega))
  have hM_gt : (n - 1) * 2 ^ n < 2 ^ (2 * n) := by
    have hlt : n - 1 < 2 ^ n := lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le
    calc (n - 1) * 2 ^ n < 2 ^ n * 2 ^ n := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos n)
      _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
  have hredDepthMax : red.IsDepthBounded (max 1 d) :=
    ⟨fun j => (hredDepth.1 j).trans (le_max_right 1 d),
     fun o => (hredDepth.2 o).trans (le_max_right 1 d)⟩
  have hcast : ∀ {k₁ k₂ : ℕ} (_hEq : k₁ = k₂)
      (r : DTReduction (pigeonRel k₁ (2 ^ (2 * k₁)) (2 ^ k₁) (Nat.two_pow_pos k₁))
        (pigeonRel (t m) ((t m - 1) * 2 ^ m + 1) (2 ^ m) (Nat.two_pow_pos m))),
      r.IsDepthBounded (max 1 d) →
      ∃ r' : DTReduction (pigeonRel k₂ (2 ^ (2 * k₂)) (2 ^ k₂) (Nat.two_pow_pos k₂))
        (pigeonRel (t m) ((t m - 1) * 2 ^ m + 1) (2 ^ m) (Nat.two_pow_pos m)),
        r'.IsDepthBounded (max 1 d) := by
    rintro k _ rfl r hr; exact ⟨r, hr⟩
  obtain ⟨redC, hredC⟩ := hcast hmax red hredDepthMax
  exact no_dtReduction_pigeon_of_lt (ht m) htm_lt (Nat.two_pow_pos n) (Nat.two_pow_pos m)
    (le_max_left 1 d) hbound (Nat.lt_succ_self _) redC hredC

/-! ### Lemma `lem:uplc-pap` (`UPLC^{dt} ⊆ n-PWPP^{dt}`) and Corollary `cor:uplc-plc` -/

/-- Helper: reduce `uplcRel n` to `weakPigeonFamily (fun m => max 2 m) _ 1 le_rfl` at parameter `n`
for `n ≥ 5`, using `n` parallel shifted copies of the first `n - ⌈log₂ n⌉` bits of `P` and
brute-force majority-halving on the remaining `⌈log₂ n⌉ - 1` bits inside the `n`-collision. -/
private noncomputable def uplcToWeakPigeonRed (n : ℕ) (hn : 5 ≤ n) :
    DTReduction (uplcRel n)
      (pigeonRel (max 2 n) ((max 2 n - 1 + 1) * 2 ^ n) (2 ^ n) (Nat.two_pow_pos n)) := by
  classical
  let ℓ : ℕ := Nat.clog 2 n
  have hℓ_ge : 3 ≤ ℓ := by
    have : 2 ^ 2 < n := by omega
    have h := (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mpr this
    omega
  have hℓ_le : ℓ ≤ n - 2 := by
    -- For `n ≥ 5`, `n ≤ 2 ^ (n - 2)`!
    have hpow : n ≤ 2 ^ (n - 2) := by
      have hgen : ∀ k, k + 5 ≤ 2 ^ (k + 3) := by
        intro k
        induction k with
        | zero => decide
        | succ k ih => rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ']; omega
      have := hgen (n - 5)
      rw [show n - 5 + 5 = n by omega, show n - 5 + 3 = n - 2 by omega] at this
      exact this
    exact (Nat.clog_le_iff_le_pow (by omega)).mpr hpow
  let m : ℕ := n - ℓ
  have hm_ge : 2 ≤ m := by omega
  have h2ℓ_ge : n ≤ 2 ^ ℓ := Nat.le_pow_clog (by omega) n
  have h2ℓ_lt : 2 ^ (ℓ - 1) < n :=
    (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mp (by dsimp [ℓ]; omega)
  have hmax : max 2 n = n := max_eq_right (by omega)
  have hbw : bitWidth (2 ^ n) = n := by rw [bitWidth_two_pow]; omega
  refine
    { f := fun idx =>
        let pair := finProdFinEquiv.symm idx
        let p : Fin ((max 2 n - 1 + 1) * 2 ^ n) := pair.1
        let bit : Fin (bitWidth (2 ^ n)) := pair.2
        let copy : ℕ := p.val / 2 ^ n
        let u : Fin (2 ^ n) := ⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
        if hbit : bit.val < m then
          .node (finProdFinEquiv (u, ⟨bit.val, by omega⟩)) (.leaf false) (.leaf true)
        else
          .leaf (copy.testBit (bit.val - m))
      g := fun S =>
        if hSc : S.card = max 2 n then
          let U : Finset (Fin (2 ^ n)) := S.image fun p =>
            ⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
          let queries : List (Fin (2 ^ n * (n - 1))) :=
            (U.sort (· ≤ ·)).flatMap fun u =>
              (List.finRange (ℓ - 1)).map fun r => finProdFinEquiv (u, ⟨m + r.val, by omega⟩)
          dtQueryList (fun vals =>
            if hUcard : 2 ^ (ℓ - 1) + 1 ≤ U.card then
              let P_rem : Fin (2 ^ n) → Fin (ℓ - 1) → Bool := fun u r =>
                vals (finProdFinEquiv (u, ⟨m + r.val, by omega⟩))
              let b := Classical.choose (exists_isLowerTriangular ℓ U P_rem (fun _ => hUcard))
              let bSet : Finset (Fin (2 ^ n)) := Finset.univ.image b
              let remList : List (Fin (2 ^ n)) := (U \ bSet).sort (· ≤ ·)
              fun i : Fin n =>
                if hi : i.val < m then
                  if hlen : i.val < remList.length then remList[i.val] else ⟨0, Nat.two_pow_pos n⟩
                else
                  b ⟨i.val - m, by omega⟩
            else
              fun i => ⟨i.val, lt_of_lt_of_le i.isLt Nat.lt_two_pow_self.le⟩)
            queries (fun _ => false)
        else
          .leaf (fun i => ⟨i.val, lt_of_lt_of_le i.isLt Nat.lt_two_pow_self.le⟩)
      correct := fun x S ⟨hScard, y, hy⟩ => by
        simp only [hScard, ↓reduceDIte]
        -- First identify `decodeMap` of `f`: pigeon `p` maps to `h(u) + copy * 2^m < 2^n`!
        let h : Fin (2 ^ n) → Fin (2 ^ m) := fun u =>
          ⟨decodeNat (fun b : Fin m => x (finProdFinEquiv (u, ⟨b.val, by omega⟩))),
            decodeNat_lt_two_pow _⟩
        have hpow_add : 2 ^ n = 2 ^ m * 2 ^ ℓ := by
          rw [← pow_add, show m + ℓ = n by omega]
        have hdecode : ∀ p : Fin ((max 2 n - 1 + 1) * 2 ^ n),
            (decodeMap (Nat.two_pow_pos n) (fun j =>
              (let pair := finProdFinEquiv.symm j
               let p' : Fin ((max 2 n - 1 + 1) * 2 ^ n) := pair.1
               let bit : Fin (bitWidth (2 ^ n)) := pair.2
               let copy : ℕ := p'.val / 2 ^ n
               let u : Fin (2 ^ n) := ⟨p'.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
               if hbit : bit.val < m then
                 DecisionTree.node (finProdFinEquiv (u, ⟨bit.val, by omega⟩))
                   (.leaf false) (.leaf true)
               else
                 DecisionTree.leaf (copy.testBit (bit.val - m))).eval x) p).val =
            (h ⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩).val +
              (p.val / 2 ^ n) * 2 ^ m := by
          intro p
          have hcopy_lt : p.val / 2 ^ n < n := by
            have hM : (max 2 n - 1 + 1) * 2 ^ n = n * 2 ^ n := by
              rw [hmax, Nat.sub_add_cancel (by omega)]
            have hp : p.val < n * 2 ^ n := p.isLt.trans_eq hM
            exact Nat.div_lt_of_lt_mul (Nat.mul_comm n (2 ^ n) ▸ hp)
          have hcopy_lt2 : p.val / 2 ^ n < 2 ^ ℓ := lt_of_lt_of_le hcopy_lt h2ℓ_ge
          have hval_lt : (h ⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩).val +
              (p.val / 2 ^ n) * 2 ^ m < 2 ^ n := by
            have h1 := (h ⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩).isLt
            have h3 : (p.val / 2 ^ n + 1) * 2 ^ m ≤ 2 ^ ℓ * 2 ^ m :=
              Nat.mul_le_mul_right _ hcopy_lt2
            calc (h ⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩).val +
                  (p.val / 2 ^ n) * 2 ^ m
                < 2 ^ m + (p.val / 2 ^ n) * 2 ^ m := Nat.add_lt_add_right h1 _
              _ = (p.val / 2 ^ n + 1) * 2 ^ m := by ring
              _ ≤ 2 ^ ℓ * 2 ^ m := h3
              _ = 2 ^ n := by rw [hpow_add, Nat.mul_comm]
          have hbits : (fun b : Fin (bitWidth (2 ^ n)) =>
              (let pair := finProdFinEquiv.symm (finProdFinEquiv (p, b))
               let p' : Fin ((max 2 n - 1 + 1) * 2 ^ n) := pair.1
               let bit : Fin (bitWidth (2 ^ n)) := pair.2
               let copy : ℕ := p'.val / 2 ^ n
               let u : Fin (2 ^ n) := ⟨p'.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
               if hbit : bit.val < m then
                 DecisionTree.node (finProdFinEquiv (u, ⟨bit.val, by omega⟩))
                   (.leaf false) (.leaf true)
               else
                 DecisionTree.leaf (copy.testBit (bit.val - m))).eval x) =
              encodeNat (bitWidth (2 ^ n))
                ((h ⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩).val +
                  (p.val / 2 ^ n) * 2 ^ m) := by
            funext b
            simp only [Equiv.symm_apply_apply]
            rw [encodeNat_apply]
            have hlt_m := (h ⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩).isLt
            rw [testBit_add_mul_two_pow_of_lt hlt_m]
            by_cases hbit : b.val < m
            · simp only [hbit, ↓reduceDIte, ↓reduceIte, DecisionTree.eval_node]
              have hres := testBit_decodeNat (fun b' : Fin m =>
                x (finProdFinEquiv (⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩,
                  ⟨b'.val, by omega⟩))) ⟨b.val, hbit⟩
              dsimp only [h]
              rw [hres]
              cases x (finProdFinEquiv (⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩,
                ⟨b.val, by omega⟩)) <;> simp
            · simp [hbit]
          have hdec_nat : decodeNat (fun b : Fin (bitWidth (2 ^ n)) =>
              (let pair := finProdFinEquiv.symm (finProdFinEquiv (p, b))
               let p' : Fin ((max 2 n - 1 + 1) * 2 ^ n) := pair.1
               let bit : Fin (bitWidth (2 ^ n)) := pair.2
               let copy : ℕ := p'.val / 2 ^ n
               let u : Fin (2 ^ n) := ⟨p'.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
               if hbit : bit.val < m then
                 DecisionTree.node (finProdFinEquiv (u, ⟨bit.val, by omega⟩))
                   (.leaf false) (.leaf true)
               else
                 DecisionTree.leaf (copy.testBit (bit.val - m))).eval x) =
              (h ⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩).val +
                (p.val / 2 ^ n) * 2 ^ m := by
            rw [hbits, decodeNat_encodeNat (lt_of_lt_of_le hval_lt (le_two_pow_bitWidth _))]
          rw [decodeMap_apply, decodeFin_eq_dite]
          simp only [hdec_nat, hval_lt, ↓reduceDIte]
        -- All `p ∈ S` share the same copy index and same `h(u)`!
        have hsame : ∀ p ∈ S, p.val / 2 ^ n = y.val / 2 ^ m ∧
            (h ⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩).val = y.val % 2 ^ m := by
          intro p hp
          have heq := congrArg Fin.val (hy p hp)
          rw [hdecode p] at heq
          have hlt := (h ⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩).isLt
          have hdiv : ((h ⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩).val +
              (p.val / 2 ^ n) * 2 ^ m) / 2 ^ m = p.val / 2 ^ n := by
            rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hlt, zero_add]
          have hmod : ((h ⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩).val +
              (p.val / 2 ^ n) * 2 ^ m) % 2 ^ m =
              (h ⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩).val := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
          exact ⟨by rw [← heq, hdiv], by rw [← heq, hmod]⟩
        let proj : Fin ((max 2 n - 1 + 1) * 2 ^ n) → Fin (2 ^ n) :=
          fun p => ⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
        have hinj : Set.InjOn proj (S : Set (Fin ((max 2 n - 1 + 1) * 2 ^ n))) := by
          intro p₁ hp₁ p₂ hp₂ heq
          have hmod : p₁.val % 2 ^ n = p₂.val % 2 ^ n := congrArg Fin.val heq
          have hdiv : p₁.val / 2 ^ n = p₂.val / 2 ^ n :=
            (hsame p₁ hp₁).1.trans (hsame p₂ hp₂).1.symm
          have e1 := Nat.div_add_mod p₁.val (2 ^ n)
          have e2 := Nat.div_add_mod p₂.val (2 ^ n)
          have hmul : 2 ^ n * (p₁.val / 2 ^ n) = 2 ^ n * (p₂.val / 2 ^ n) :=
            congrArg (2 ^ n * ·) hdiv
          ext; omega
        let U : Finset (Fin (2 ^ n)) := S.image fun p =>
          ⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
        have hUcard_eq : U.card = n := by
          rw [Finset.card_image_of_injOn hinj, hScard, hmax]
        have hUcard : 2 ^ (ℓ - 1) + 1 ≤ U.card := by omega
        -- All elements of `U` agree on bits `0 .. m - 1`!
        have hU_first : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ b : Fin (n - 1), b.val < m →
            decodeCircuit x u₁ b = decodeCircuit x u₂ b := by
          intro u₁ hu₁ u₂ hu₂ b hbm
          obtain ⟨p₁, hp₁S, rfl⟩ := Finset.mem_image.mp hu₁
          obtain ⟨p₂, hp₂S, rfl⟩ := Finset.mem_image.mp hu₂
          have hheq : (h (proj p₁)).val = (h (proj p₂)).val :=
            (hsame p₁ hp₁S).2.trans (hsame p₂ hp₂S).2.symm
          have e1 := testBit_decodeNat
            (fun b' : Fin m => x (finProdFinEquiv (proj p₁, ⟨b'.val, by omega⟩))) ⟨b.val, hbm⟩
          have e2 := testBit_decodeNat
            (fun b' : Fin m => x (finProdFinEquiv (proj p₂, ⟨b'.val, by omega⟩))) ⟨b.val, hbm⟩
          dsimp only [h] at hheq
          rw [hheq] at e1
          have hbe : (⟨b.val, by omega⟩ : Fin (n - 1)) = b := Fin.ext rfl
          dsimp only [decodeCircuit, proj] at e1 e2 ⊢
          rw [← hbe]; exact e1.symm.trans e2
        -- Evaluate `dtQueryList` and check the chosen `b` and `remList`!
        rw [eval_dtQueryList]
        let queries : List (Fin (2 ^ n * (n - 1))) :=
          (U.sort (· ≤ ·)).flatMap fun u =>
            (List.finRange (ℓ - 1)).map fun r => finProdFinEquiv (u, ⟨m + r.val, by omega⟩)
        let vals := fun j => if j ∈ queries then x j else false
        have hvals_eq : ∀ u ∈ U, ∀ r : Fin (ℓ - 1),
            vals (finProdFinEquiv (u, ⟨m + r.val, by omega⟩)) =
              decodeCircuit x u ⟨m + r.val, by omega⟩ := by
          intro u hu r
          have hmem : finProdFinEquiv (u, ⟨m + r.val, by omega⟩) ∈ queries := by
            simp only [queries, List.mem_flatMap, List.mem_map]
            exact ⟨u, (Finset.mem_sort (r := (· ≤ ·))).mpr hu, r, List.mem_finRange r, rfl⟩
          simp [vals, hmem, decodeCircuit]
        let P_rem : Fin (2 ^ n) → Fin (ℓ - 1) → Bool := fun u r =>
          vals (finProdFinEquiv (u, ⟨m + r.val, by omega⟩))
        let b := Classical.choose (exists_isLowerTriangular ℓ U P_rem (fun _ => hUcard))
        have hbSpec := Classical.choose_spec (exists_isLowerTriangular ℓ U P_rem (fun _ => hUcard))
        obtain ⟨hbU, hbinj, hbtri⟩ := hbSpec
        let bSet : Finset (Fin (2 ^ n)) := Finset.univ.image b
        let remList : List (Fin (2 ^ n)) := (U \ bSet).sort (· ≤ ·)
        have hbSet_sub : bSet ⊆ U := by
          intro u hu; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hbU i
        have hbSet_card : bSet.card = ℓ := by
          rw [Finset.card_image_of_injective _ hbinj, Finset.card_univ, Fintype.card_fin]
        have hrem_len : remList.length = m := by
          dsimp only [remList]
          rw [Finset.length_sort, Finset.card_sdiff_of_subset hbSet_sub, hUcard_eq, hbSet_card]
        have hrem_nodup : remList.Nodup := (U \ bSet).sort_nodup (· ≤ ·)
        let a : Fin n → Fin (2 ^ n) := fun i =>
          if hi : i.val < m then
            if hlen : i.val < remList.length then remList[i.val] else ⟨0, Nat.two_pow_pos n⟩
          else b ⟨i.val - m, by omega⟩
        have hgoal_eq : (if hU : 2 ^ (ℓ - 1) + 1 ≤ U.card then
            let P_rem' : Fin (2 ^ n) → Fin (ℓ - 1) → Bool := fun u r =>
              vals (finProdFinEquiv (u, ⟨m + r.val, by omega⟩))
            let b' := Classical.choose (exists_isLowerTriangular ℓ U P_rem' (fun _ => hU))
            let bSet' : Finset (Fin (2 ^ n)) := Finset.univ.image b'
            let remList' : List (Fin (2 ^ n)) := (U \ bSet').sort (· ≤ ·)
            fun i : Fin n =>
              if hi : i.val < m then
                if hlen : i.val < remList'.length then remList'[i.val] else ⟨0, Nat.two_pow_pos n⟩
              else b' ⟨i.val - m, by omega⟩
          else fun i => ⟨i.val, lt_of_lt_of_le i.isLt Nat.lt_two_pow_self.le⟩) = a := by
          simp only [hUcard, ↓reduceDIte]
          rfl
        change IsLowerTriangular (decodeCircuit x) _
        rw [hgoal_eq]
        have haU : ∀ i : Fin n, a i ∈ U := by
          intro i
          dsimp only [a]
          by_cases hi : i.val < m
          · have hlen : i.val < remList.length := by omega
            simp only [hi, hlen, ↓reduceDIte]
            have hmem : remList[i.val] ∈ U \ bSet :=
              (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hlen)
            exact (Finset.mem_sdiff.mp hmem).1
          · simp only [hi, ↓reduceDIte]
            exact hbU _
        refine ⟨?_, ?_⟩
        · intro i₁ i₂ heq
          dsimp only [a] at heq
          by_cases h1 : i₁.val < m <;> by_cases h2 : i₂.val < m
          · have hl1 : i₁.val < remList.length := by omega
            have hl2 : i₂.val < remList.length := by omega
            simp only [h1, h2, hl1, hl2, ↓reduceDIte] at heq
            have hidx := (List.Nodup.getElem_inj_iff hrem_nodup).mp heq
            exact Fin.ext hidx
          · have hl1 : i₁.val < remList.length := by omega
            simp only [h1, h2, hl1, ↓reduceDIte] at heq
            have hnot : remList[i₁.val] ∉ bSet :=
              (Finset.mem_sdiff.mp ((Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hl1))).2
            exfalso; apply hnot
            rw [heq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
          · have hl2 : i₂.val < remList.length := by omega
            simp only [h1, h2, hl2, ↓reduceDIte] at heq
            have hnot : remList[i₂.val] ∉ bSet :=
              (Finset.mem_sdiff.mp ((Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hl2))).2
            exfalso; apply hnot
            rw [← heq]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
          · simp only [h1, h2, ↓reduceDIte] at heq
            have hidx := congrArg Fin.val (hbinj heq)
            dsimp only at hidx
            exact Fin.ext (by omega)
        · intro j k₁ k₂ hk₁ hk₂ bit hbitj
          by_cases hbm : bit.val < m
          · exact hU_first (a k₁) (haU k₁) (a k₂) (haU k₂) bit hbm
          · have hjm : m ≤ j.val := by omega
            have hk1m : ¬ k₁.val < m := by omega
            have hk2m : ¬ k₂.val < m := by omega
            have ha1 : a k₁ = b ⟨k₁.val - m, by omega⟩ := by simp [a, hk1m]
            have ha2 : a k₂ = b ⟨k₂.val - m, by omega⟩ := by simp [a, hk2m]
            let j' : Fin (ℓ - 1) := ⟨j.val - m, by omega⟩
            let r' : Fin (ℓ - 1) := ⟨bit.val - m, by omega⟩
            have htri := hbtri j' ⟨k₁.val - m, by omega⟩ ⟨k₂.val - m, by omega⟩
              (by dsimp [j']; omega) (by dsimp [j']; omega) r' (by dsimp [r', j']; omega)
            have h1 := hvals_eq (b ⟨k₁.val - m, by omega⟩) (hbU _) r'
            have h2 := hvals_eq (b ⟨k₂.val - m, by omega⟩) (hbU _) r'
            have hbit_eq : (⟨m + r'.val, by omega⟩ : Fin (n - 1)) = bit :=
              Fin.ext (by dsimp [r']; omega)
            rw [ha1, ha2, ← hbit_eq, ← h1, ← h2]
            exact htri }

private theorem isDepthBounded_uplcToWeakPigeonRed (n : ℕ) (hn : 5 ≤ n) :
    (uplcToWeakPigeonRed n hn).IsDepthBounded (max 1 (n * n)) := by
  classical
  refine ⟨fun idx => ?_, fun S => ?_⟩
  · dsimp only [uplcToWeakPigeonRed]
    split_ifs
    · change 1 ≤ max 1 (n * n); exact le_max_left 1 _
    · exact Nat.zero_le _
  · dsimp only [uplcToWeakPigeonRed]
    by_cases hSc : S.card = max 2 n
    · simp only [hSc, ↓reduceDIte]
      rw [depth_dtQueryList, List.length_flatMap]
      have hclog_le : Nat.clog 2 n ≤ n :=
        (Nat.clog_le_iff_le_pow (by omega)).mpr Nat.lt_two_pow_self.le
      have hlist_le : ∀ (L : List (Fin (2 ^ n))) (k : ℕ)
          (f : Fin (2 ^ n) → List (Fin (2 ^ n * (n - 1)))),
          (∀ u, (f u).length = k) → (L.map fun u => (f u).length).sum ≤ L.length * k := by
        intro L k f hf
        induction L with
        | nil => simp
        | cons u us ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [hf u]
          have : (us.length + 1) * k = k + us.length * k := by ring
          omega
      have hsum := hlist_le
        ((S.image fun p =>
          (⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n))).sort (· ≤ ·))
        (Nat.clog 2 n - 1)
        (fun u => (List.finRange (Nat.clog 2 n - 1)).map fun r =>
          finProdFinEquiv (u, ⟨n - Nat.clog 2 n + r.val, by omega⟩))
        (fun _ => by simp [List.length_map, List.length_finRange])
      have hcard_im : ((S.image fun p =>
          (⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n))).sort (· ≤ ·)).length ≤
          n := by
        rw [Finset.length_sort]
        exact (Finset.card_image_le).trans (by rw [hSc, max_eq_right (by omega)])
      have hmul : ((S.image fun p =>
          (⟨p.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n))).sort (· ≤ ·)).length *
          (Nat.clog 2 n - 1) ≤ n * n :=
        Nat.mul_le_mul hcard_im (by omega)
      exact (hsum.trans hmul).trans (le_max_right 1 _)
    · simp only [hSc, ↓reduceDIte]
      exact Nat.zero_le _

/-- **Lemma `lem:uplc-pap`** (`main.tex:1630`): `uplcFamily ∈ n-PWPP^{dt}` (specifically
`PolyLogRed uplcFamily (weakPigeonFamily (fun n => max 2 n) _ 1 le_rfl)`). -/
theorem uplcFamily_mem_nPWPPdt :
    uplcFamily ∈ tPWPPdt (fun n => max 2 n) (fun _ => le_max_left 2 _) := by
  refine ⟨1, le_rfl, 64, 3, fun n => ?_⟩
  by_cases hn5 : 5 ≤ n
  · refine ⟨n, ?_, uplcToWeakPigeonRed n hn5, ?_⟩
    · have hL_ge : n ≤ logSize (uplcFamily.inputLen n) := by
        dsimp only [uplcFamily]
        have hpos : 1 ≤ n - 1 := by omega
        have h1 : 2 ^ n ≤ 2 ^ n * (n - 1) := Nat.le_mul_of_pos_right _ hpos
        calc n = Nat.clog 2 (2 ^ n) := (Nat.clog_pow 2 n (by omega)).symm
          _ ≤ Nat.clog 2 (2 ^ n * (n - 1) + 2) := Nat.clog_mono_right 2 (by omega)
      have hL1 := one_le_logSize (uplcFamily.inputLen n)
      rw [weakPigeonFamily_inputLen]
      have hmax : max 2 n = n := max_eq_right (by omega)
      have hbw : bitWidth (2 ^ n) = n := by rw [bitWidth_two_pow]; omega
      have h1 : (max 2 n - 1 + 1) * 2 ^ n * bitWidth (2 ^ n) ≤ 2 ^ (3 * n) := by
        rw [hmax, hbw]
        have hnn : n * n ≤ 2 ^ (2 * n) := by
          have hn2 := Nat.lt_two_pow_self (n := n)
          calc n * n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hn2.le hn2.le
            _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
        calc (n - 1 + 1) * 2 ^ n * n = n * 2 ^ n * n := by rw [Nat.sub_add_cancel (by omega)]
          _ = 2 ^ n * (n * n) := by ring
          _ ≤ 2 ^ n * 2 ^ (2 * n) := Nat.mul_le_mul_left _ hnn
          _ = 2 ^ (3 * n) := by rw [← pow_add]; congr 1; omega
      have hup : logSize ((max 2 n - 1 + 1) * 2 ^ n * bitWidth (2 ^ n)) ≤ 3 * n + 2 :=
        (logSize_mono h1).trans (logSize_two_pow_le (3 * n))
      have hcube : logSize (uplcFamily.inputLen n) ≤ (logSize (uplcFamily.inputLen n)) ^ 3 := by
        calc logSize (uplcFamily.inputLen n)
            = logSize (uplcFamily.inputLen n) * 1 * 1 := by ring
          _ ≤ logSize (uplcFamily.inputLen n) * logSize (uplcFamily.inputLen n) *
                logSize (uplcFamily.inputLen n) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hL1) hL1
          _ = (logSize (uplcFamily.inputLen n)) ^ 3 := by ring
      nlinarith
    · have hL_ge : n ≤ logSize (uplcFamily.inputLen n) := by
        dsimp only [uplcFamily]
        have h1 : 2 ^ n ≤ 2 ^ n * (n - 1) := Nat.le_mul_of_pos_right _ (by omega)
        calc n = Nat.clog 2 (2 ^ n) := (Nat.clog_pow 2 n (by omega)).symm
          _ ≤ Nat.clog 2 (2 ^ n * (n - 1) + 2) := Nat.clog_mono_right 2 (by omega)
      have hL1 := one_le_logSize (uplcFamily.inputLen n)
      have hdb := isDepthBounded_uplcToWeakPigeonRed n hn5
      have hnn : n * n ≤ (logSize (uplcFamily.inputLen n)) ^ 3 := by
        calc n * n ≤ logSize (uplcFamily.inputLen n) * logSize (uplcFamily.inputLen n) :=
              Nat.mul_le_mul hL_ge hL_ge
          _ = logSize (uplcFamily.inputLen n) * logSize (uplcFamily.inputLen n) * 1 := by ring
          _ ≤ logSize (uplcFamily.inputLen n) * logSize (uplcFamily.inputLen n) *
                logSize (uplcFamily.inputLen n) := Nat.mul_le_mul_left _ hL1
          _ = (logSize (uplcFamily.inputLen n)) ^ 3 := by ring
      have hbound : max 1 (n * n) ≤ 64 * (logSize (uplcFamily.inputLen n)) ^ 3 + 64 :=
        max_le (by omega) (by omega)
      exact ⟨fun idx => (hdb.1 idx).trans hbound, fun S => (hdb.2 S).trans hbound⟩
  · dsimp only [uplcFamily]
    refine ⟨0, ?_, ?_, ?_⟩
    · rw [weakPigeonFamily_inputLen, bitWidth_two_pow, logSize_eq_clog]
      have hclog4 : Nat.clog 2 4 = 2 := by decide
      simp [hclog4]
    · exact
      { f := fun _ => .leaf false
        g := fun _ =>
          dtQueryList (fun vals => Classical.choose (isTotal_uplcRel n vals))
            (List.finRange (2 ^ n * (n - 1))) (fun _ => false)
        correct := fun x _ _ => by
          rw [eval_dtQueryList]
          have heq : (fun j : Fin (2 ^ n * (n - 1)) =>
              if j ∈ List.finRange (2 ^ n * (n - 1)) then x j else false) = x := by
            funext j; simp [List.mem_finRange]
          rw [heq]
          exact Classical.choose_spec (isTotal_uplcRel n x) }
    · refine ⟨fun _ => Nat.zero_le _, fun _ => ?_⟩
      rw [depth_dtQueryList, List.length_finRange]
      have hle : 2 ^ n * (n - 1) ≤ 48 := by
        interval_cases n <;> decide
      omega

/-- **Lemma `lem:uplc-pap`** (class inclusion): `UPLC^{dt} ⊆ n-PWPP^{dt}`. -/
theorem UPLCdt_subset_nPWPPdt :
    UPLCdt ⊆ tPWPPdt (fun n => max 2 n) (fun _ => le_max_left 2 _) := by
  intro R hR
  obtain ⟨c, hc, hU⟩ := uplcFamily_mem_nPWPPdt
  exact ⟨c, hc, polyLogRed_trans hR hU⟩

/-- **Corollary `cor:uplc-plc` (part 1)** (`main.tex:1648`): `PPP^{dt} ⊈ UPLC^{dt}`. -/
theorem not_PPPdt_subset_UPLCdt : ¬ (PPPdt ⊆ UPLCdt) := by
  intro hsub
  have hmem : tightPigeonFamily (fun _ => 2) (fun _ => le_rfl) ∈
      tPWPPdt (fun n => max 2 n) (fun _ => le_max_left 2 _) :=
    UPLCdt_subset_nPWPPdt (hsub (polyLogRed_refl _))
  exact not_mem_nPWPPdt_tightPigeonTwo hmem

/-- **Corollary `cor:uplc-plc` (part 2)** (`main.tex:1648`): `PLC^{dt} ⊈ UPLC^{dt}`. -/
theorem not_PLCdt_subset_UPLCdt : ¬ (PLCdt ⊆ UPLCdt) :=
  fun hsub => not_PPPdt_subset_UPLCdt (PPPdt_subset_PLCdt.trans hsub)

end Papers.arxiv_2401_12604
