module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shabnam Ghasemirad, Christoph Sprenger, Si
   Liu, Luca Multazzu, David Basin, "Pushing the Limit: Verified Performance-Optimal
   Causally-Consistent Database Transactions", arXiv:2411.07049,
   https://arxiv.org/abs/2411.07049. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07049.TraceOrder
public import Papers.arxiv_2411_07049.Refinement
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin

/-!
# Reduction Proof and Main Correctness Theorem (Lemma 1 & Theorem 1)

Formalizes Lemma 1 (`lem:epp-reduction`, Section 4.4) and Theorem 1 (`thm:epp-correct`, Section
4.4) of Ghasemirad et al., "Pushing the Limit: Verified Performance-Optimal Causally-Consistent
Database Transactions" (`arXiv:2411.07049`).

Given any finite `EPPTrace` from `eppInitConfig initVal`, we iteratively select the remaining
`clWriteCommit` step `j` with minimal unique commit timestamp `txUniqueTS`, form its backward
`EPPConflict`-cone (which contains no other `clWriteCommit` by `eppTrace_conflict_time_le`), and
bubble the cone stably to the front of the unsorted suffix via `epp_commute_of_not_conflict`.
This yields a valid `EPP_hat` (`eppOrdered`) trace with the identical final state, establishing
`reach EPP = reach EPP_hat` and hence `r_EPP '' reach EPP ⊆ reach I_TCCv`.

## Main results

* `epp_reach_subset_ordered`: `(epp initVal).reach ⊆ (eppOrdered initVal).reach`.
* `epp_reduction` (Lemma 1, `lem:epp-reduction`):
  `(epp initVal).reach = (eppOrdered initVal).reach`.
* `epp_correct` (Theorem 1, `thm:epp-correct`):
  `refMapEPP initVal '' (epp initVal).reach ⊆ (absTCCv initVal).reach`.
-/

public section

namespace Papers.arxiv_2411_07049

open Cslib

universe uK uV uC

section TraceReordering

variable {Key : Type uK} {Val : Type uV} {ClientID : Type uC}
variable [Fintype Key] [Nonempty Key] [LinearOrder ClientID]

/-- Swap two adjacent non-conflicting steps `m` and `m + 1` in `T`. -/
private theorem eppTrace_swap_adj {initVal : Key → Val} {n : ℕ}
    (T : EPPTrace ClientID initVal n) {m : ℕ} (hm : m + 1 < n)
    (hnc : ¬ EPPConflict (T.event ⟨m, Nat.lt_of_succ_lt hm⟩) (T.event ⟨m + 1, hm⟩)) :
    ∃ T' : EPPTrace ClientID initVal n,
      T'.state (Fin.last n) = T.state (Fin.last n) ∧
      (∀ i : Fin (n + 1), i.val ≠ m + 1 → T'.state i = T.state i) ∧
      (∀ i : Fin n, i.val ≠ m → i.val ≠ m + 1 → T'.event i = T.event i) ∧
      sameAction (T.event ⟨m + 1, hm⟩) (T'.event ⟨m, Nat.lt_of_succ_lt hm⟩) ∧
      sameAction (T.event ⟨m, Nat.lt_of_succ_lt hm⟩) (T'.event ⟨m + 1, hm⟩) := by
  have hm_lt : m < n := Nat.lt_of_succ_lt hm
  obtain ⟨e₂', e₁', s₁', hsa₂, hsa₁, htr₂', htr₁'⟩ :=
    epp_commute_of_not_conflict (T.inv ⟨m, Nat.lt_trans hm_lt (Nat.lt_succ_self n)⟩)
      (T.step ⟨m, hm_lt⟩) (T.step ⟨m + 1, hm⟩) hnc
  let T' : EPPTrace ClientID initVal n :=
    { state := fun j => if j.val = m + 1 then s₁' else T.state j
      event := fun i =>
        if i.val = m then e₂' else if i.val = m + 1 then e₁' else T.event i
      init_eq := by
        change (if (0 : ℕ) = m + 1 then s₁' else T.state 0) = eppInitConfig initVal
        simp [T.init_eq]
      step := fun i => by
        by_cases hi₁ : i.val = m
        · have hne : m ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_self m)
          have hsucc : i.succ.val = m + 1 := by simp [hi₁]
          have hcs : i.castSucc = ⟨m, Nat.lt_trans hm_lt (Nat.lt_succ_self n)⟩ := Fin.ext hi₁
          simp only [Fin.val_castSucc, hi₁, ↓reduceIte, hne, hsucc]
          rw [hcs]; exact htr₂'
        · by_cases hi₂ : i.val = m + 1
          · have hne : m + 1 ≠ m := Nat.succ_ne_self m
            have hsucc_ne : i.succ.val ≠ m + 1 := by simp; omega
            have hsucc_eq : i.succ = ⟨m + 2, Nat.succ_lt_succ hm⟩ := Fin.ext (by simp [hi₂])
            simp only [Fin.val_castSucc, hi₂, ↓reduceIte, hne, hsucc_ne]
            rw [hsucc_eq]; exact htr₁'
          · have hsucc_ne : i.succ.val ≠ m + 1 := by simp; omega
            simp only [Fin.val_castSucc, hi₁, hi₂, ↓reduceIte, hsucc_ne]
            exact T.step i }
  refine ⟨T', ?_, ?_, ?_, ?_, ?_⟩
  · change (if n = m + 1 then s₁' else T.state (Fin.last n)) = T.state (Fin.last n)
    have hne : n ≠ m + 1 := by omega
    simp [hne]
  · intro i hi; simp [T', hi]
  · intro i hi₁ hi₂; simp [T', hi₁, hi₂]
  · simp [T', hsa₂]
  · dsimp only [T']; simp [hsa₁]

/-- Bubble step `p` left to position `q` (`q ≤ p < n`) when `p` conflicts with no step in `[q, p)`.
-/
private theorem eppTrace_bubble_one {initVal : Key → Val} {n : ℕ}
    (T : EPPTrace ClientID initVal n) {q p : ℕ} (hqp : q ≤ p) (hp : p < n)
    (hnc : ∀ a (ha : a < n), q ≤ a → a < p → ¬ EPPConflict (T.event ⟨a, ha⟩) (T.event ⟨p, hp⟩)) :
    ∃ T' : EPPTrace ClientID initVal n,
      T'.state (Fin.last n) = T.state (Fin.last n) ∧
      (∀ i : Fin (n + 1), i.val ≤ q → T'.state i = T.state i) ∧
      (∀ i : Fin n, i.val < q → T'.event i = T.event i) ∧
      (∀ i : Fin n, p < i.val → T'.event i = T.event i) ∧
      sameAction (T.event ⟨p, hp⟩) (T'.event ⟨q, Nat.lt_of_le_of_lt hqp hp⟩) ∧
      (∀ i : Fin n, q < i.val → i.val ≤ p →
        sameAction (T.event ⟨i.val - 1, by omega⟩) (T'.event i)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
  suffices hmain : ∀ d (T : EPPTrace ClientID initVal n) (hp : q + d < n),
      (∀ a (ha : a < n), q ≤ a → a < q + d →
        ¬ EPPConflict (T.event ⟨a, ha⟩) (T.event ⟨q + d, hp⟩)) →
      ∃ T' : EPPTrace ClientID initVal n,
        T'.state (Fin.last n) = T.state (Fin.last n) ∧
        (∀ i : Fin (n + 1), i.val ≤ q → T'.state i = T.state i) ∧
        (∀ i : Fin n, i.val < q → T'.event i = T.event i) ∧
        (∀ i : Fin n, q + d < i.val → T'.event i = T.event i) ∧
        sameAction (T.event ⟨q + d, hp⟩) (T'.event ⟨q, by omega⟩) ∧
        (∀ i : Fin n, q < i.val → i.val ≤ q + d →
          sameAction (T.event ⟨i.val - 1, by omega⟩) (T'.event i)) by
    exact hmain d T hp hnc
  intro d
  induction d with
  | zero =>
    intro T hp _
    exact ⟨T, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, sameAction_refl _,
      fun i h1 h2 => by omega⟩
  | succ d ih =>
    intro T hp hnc
    have hqd_lt : q + d < n := by omega
    have hnc_last : ¬ EPPConflict (T.event ⟨q + d, hqd_lt⟩) (T.event ⟨q + d + 1, hp⟩) :=
      hnc (q + d) hqd_lt (Nat.le_add_right q d) (Nat.lt_succ_self (q + d))
    obtain ⟨T₁, hlast₁, hst₁, hev₁, hsa_left, hsa_right⟩ :=
      eppTrace_swap_adj T (m := q + d) hp hnc_last
    have hnc₁ : ∀ a (ha : a < n), q ≤ a → a < q + d →
        ¬ EPPConflict (T₁.event ⟨a, ha⟩) (T₁.event ⟨q + d, hqd_lt⟩) := by
      intro a ha hqa had hconf
      have hev_a : T₁.event ⟨a, ha⟩ = T.event ⟨a, ha⟩ :=
        hev₁ ⟨a, ha⟩ (by dsimp only; omega) (by dsimp only; omega)
      rw [hev_a] at hconf
      exact hnc a ha hqa (by omega)
        ((eppConflict_congr (sameAction_refl _) hsa_left).mpr hconf)
    obtain ⟨T₂, hlast₂, hst₂, hev_lt₂, hev_gt₂, hsa_q, hsa_mid⟩ := ih T₁ hqd_lt hnc₁
    refine ⟨T₂, hlast₂.trans hlast₁, ?_, ?_, ?_, sameAction_trans hsa_left hsa_q, ?_⟩
    · intro i hi
      rw [hst₂ i hi, hst₁ i (by omega)]
    · intro i hi
      rw [hev_lt₂ i hi, hev₁ i (by omega) (by omega)]
    · intro i hi
      rw [hev_gt₂ i (by omega), hev₁ i (by omega) (by omega)]
    · intro i hqi hip
      rcases eq_or_lt_of_le hip with hi_eq | hi_lt
      · have hgt : q + d < i.val := by omega
        rw [hev_gt₂ i hgt]
        have hi_fin : i = ⟨q + d + 1, hp⟩ := Fin.ext hi_eq
        have him1 : (⟨i.val - 1, by omega⟩ : Fin n) = ⟨q + d, hqd_lt⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [him1, hi_fin]; exact hsa_right
      · have hi_le : i.val ≤ q + d := Nat.lt_succ_iff.mp hi_lt
        have hsa_i := hsa_mid i hqi hi_le
        have hev_prev : T₁.event ⟨i.val - 1, by omega⟩ = T.event ⟨i.val - 1, by omega⟩ :=
          hev₁ ⟨i.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        exact hev_prev ▸ hsa_i

/-- Backward `EPPConflict`-cone of step `j` inside `[k, n)`. -/
private inductive InConflictCone {initVal : Key → Val} {n : ℕ}
    (T : EPPTrace ClientID initVal n) (k : ℕ) (j : Fin n) : Fin n → Prop where
  | base : InConflictCone T k j j
  | step {a b : Fin n} : k ≤ a.val → a.val < b.val →
      EPPConflict (T.event a) (T.event b) → InConflictCone T k j b → InConflictCone T k j a

private theorem inConflictCone_bounds {initVal : Key → Val} {n : ℕ}
    {T : EPPTrace ClientID initVal n} {k : ℕ} {j a : Fin n} (hkj : k ≤ j.val)
    (h : InConflictCone T k j a) : k ≤ a.val ∧ a.val ≤ j.val := by
  induction h with
  | base => exact ⟨hkj, le_refl _⟩
  | step hka hab _ _ ih => exact ⟨hka, le_trans hab.le ih.2⟩

private theorem inConflictCone_time_le {initVal : Key → Val} {n : ℕ}
    {T : EPPTrace ClientID initVal n} {k : ℕ} {j a : Fin n}
    (h : InConflictCone T k j a) :
    T.time a ≤ T.time j ∧ (a ≠ j → isWriteCommitEvent (T.event a) → T.time a < T.time j) := by
  induction h with
  | base => exact ⟨le_refl _, fun hne => absurd rfl hne⟩
  | step _ hab hconf _ ih =>
    have hstep := eppTrace_conflict_time_le T hab hconf
    exact ⟨le_trans hstep.1 ih.1, fun _ hwc => lt_of_lt_of_le (hstep.2 hwc) ih.1⟩

/-- Stably bubble all indices `≥ k` satisfying a backward-closed predicate `P` to `[k, k + m)`. -/
private theorem eppTrace_bubble_closed {initVal : Key → Val} {n : ℕ}
    (T : EPPTrace ClientID initVal n) (k : ℕ) (hk : k ≤ n) (P : Fin n → Prop)
    (hclosed : ∀ a b : Fin n, k ≤ a.val → a.val < b.val → P b →
      EPPConflict (T.event a) (T.event b) → P a) :
    ∃ (m : ℕ), ∃ T' : EPPTrace ClientID initVal n, ∃ σ : Equiv.Perm (Fin n),
      k + m ≤ n ∧
      T'.state (Fin.last n) = T.state (Fin.last n) ∧
      (∀ i : Fin (n + 1), i.val ≤ k → T'.state i = T.state i) ∧
      (∀ i : Fin n, i.val < k → σ i = i) ∧
      (∀ i : Fin n, sameAction (T.event (σ i)) (T'.event i)) ∧
      (∀ i : Fin n, k ≤ i.val → (i.val < k + m ↔ P (σ i))) ∧
      (∀ i₁ i₂ : Fin n, k ≤ i₁.val → i₁.val < i₂.val → i₂.val < k + m →
        (σ i₁).val < (σ i₂).val) := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun a => k ≤ a.val ∧ P a
  suffices hmain : ∀ c (k : ℕ) (hk : k ≤ n) (T : EPPTrace ClientID initVal n) (P : Fin n → Prop),
      (Finset.univ.filter fun a : Fin n => k ≤ a.val ∧ P a).card = c →
      (∀ a b : Fin n, k ≤ a.val → a.val < b.val → P b →
        EPPConflict (T.event a) (T.event b) → P a) →
      ∃ T' : EPPTrace ClientID initVal n, ∃ σ : Equiv.Perm (Fin n),
        k + c ≤ n ∧
        T'.state (Fin.last n) = T.state (Fin.last n) ∧
        (∀ i : Fin (n + 1), i.val ≤ k → T'.state i = T.state i) ∧
        (∀ i : Fin n, i.val < k → σ i = i) ∧
        (∀ i : Fin n, sameAction (T.event (σ i)) (T'.event i)) ∧
        (∀ i : Fin n, k ≤ i.val → (i.val < k + c ↔ P (σ i))) ∧
        (∀ i₁ i₂ : Fin n, k ≤ i₁.val → i₁.val < i₂.val → i₂.val < k + c →
          (σ i₁).val < (σ i₂).val) by
    obtain ⟨T', σ, hle, hlast, hst, hfix, hsa, hmem, hmono⟩ := hmain S.card k hk T P rfl hclosed
    exact ⟨S.card, T', σ, hle, hlast, hst, hfix, hsa, hmem, hmono⟩
  intro c
  induction c with
  | zero =>
    intro k hk T P hcard _
    have hnone : ∀ a : Fin n, k ≤ a.val → ¬ P a := by
      intro a hka hPa
      have hmem : a ∈ Finset.univ.filter fun x : Fin n => k ≤ x.val ∧ P x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, hka, hPa⟩
      have hpos := Finset.card_pos.mpr ⟨a, hmem⟩
      omega
    exact ⟨T, Equiv.refl _, hk, rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ => sameAction_refl _,
      fun i hi => ⟨fun hlt => by omega, fun hPi => absurd hPi (hnone i hi)⟩,
      fun _ _ _ h1 h2 => by omega⟩
  | succ c ih =>
    intro k hk T P hcard hcl
    let F : Finset (Fin n) := Finset.univ.filter fun a : Fin n => k ≤ a.val ∧ P a
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by rw [show F.card = c + 1 from hcard]; omega)
    let p : Fin n := F.min' hF_ne
    have hp_mem : p ∈ F := Finset.min'_mem F hF_ne
    obtain ⟨_, hkp, hPp⟩ := Finset.mem_filter.mp hp_mem
    have hp_min : ∀ a : Fin n, k ≤ a.val → P a → p.val ≤ a.val := fun a hka hPa =>
      Finset.min'_le F a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hka, hPa⟩)
    have hnc_p : ∀ a (ha : a < n), k ≤ a → a < p.val →
        ¬ EPPConflict (T.event ⟨a, ha⟩) (T.event p) := by
      intro a ha hka hap hconf
      have hPa := hcl ⟨a, ha⟩ p hka hap hPp hconf
      have hle := hp_min ⟨a, ha⟩ hka hPa
      dsimp only at hle; omega
    obtain ⟨T₁, hlast₁, hst₁, hev_lt₁, hev_gt₁, hsa_k, hsa_mid⟩ :=
      eppTrace_bubble_one T hkp p.isLt hnc_p
    let τ_to : Fin n → Fin n := fun i =>
      if h1 : i.val = k then p
      else if h2 : k < i.val ∧ i.val ≤ p.val then ⟨i.val - 1, by omega⟩
      else i
    let τ_inv : Fin n → Fin n := fun i =>
      if h1 : i.val = p.val then ⟨k, Nat.lt_of_le_of_lt hkp p.isLt⟩
      else if h2 : k ≤ i.val ∧ i.val < p.val then ⟨i.val + 1, by omega⟩
      else i
    let τ : Equiv.Perm (Fin n) :=
      { toFun := τ_to
        invFun := τ_inv
        left_inv := fun i => by
          ext; dsimp only [τ_to, τ_inv]
          by_cases h1 : i.val = k
          · simp only [h1, ↓reduceDIte]
          · by_cases h2 : k < i.val ∧ i.val ≤ p.val
            · have ha : i.val - 1 ≠ p.val := by omega
              have hb : k ≤ i.val - 1 ∧ i.val - 1 < p.val := by omega
              simp only [h1, h2.1, h2.2, and_self, ↓reduceDIte, ha, hb]; omega
            · have ha : i.val ≠ p.val := by omega
              have hb : ¬ (k ≤ i.val ∧ i.val < p.val) := by omega
              simp only [h1, h2, ↓reduceDIte, ha, hb]
        right_inv := fun i => by
          ext; dsimp only [τ_to, τ_inv]
          by_cases h1 : i.val = p.val
          · simp only [h1, ↓reduceDIte]
          · by_cases h2 : k ≤ i.val ∧ i.val < p.val
            · have ha : i.val + 1 ≠ k := by omega
              have hb : k < i.val + 1 ∧ i.val + 1 ≤ p.val := by omega
              simp only [h1, h2.1, h2.2, and_self, ↓reduceDIte, ha, hb]; omega
            · have ha : i.val ≠ k := by omega
              have hb : ¬ (k < i.val ∧ i.val ≤ p.val) := by omega
              simp only [h1, h2, ↓reduceDIte, ha, hb] }
    have hτ_eq_k : ∀ i : Fin n, i.val = k → τ i = p := fun i hi => by
      change τ_to i = p; simp only [τ_to, hi, ↓reduceDIte]
    have hτ_mid : ∀ i : Fin n, k < i.val → i.val ≤ p.val →
        (τ i).val = i.val - 1 := fun i h1 h2 => by
      change (τ_to i).val = i.val - 1
      have hne : i.val ≠ k := by omega
      simp only [τ_to, hne, h1, h2, and_self, ↓reduceDIte]
    have hτ_lt : ∀ i : Fin n, i.val < k → τ i = i := fun i hi => by
      change τ_to i = i
      have h1 : i.val ≠ k := by omega
      have h2 : ¬ (k < i.val ∧ i.val ≤ p.val) := by omega
      simp only [τ_to, h1, h2, ↓reduceDIte]
    have hτ_gt : ∀ i : Fin n, p.val < i.val → τ i = i := fun i hi => by
      change τ_to i = i
      have h1 : i.val ≠ k := by omega
      have h2 : ¬ (k < i.val ∧ i.val ≤ p.val) := by omega
      simp only [τ_to, h1, h2, ↓reduceDIte]
    have hτ_sa : ∀ i : Fin n, sameAction (T.event (τ i)) (T₁.event i) := by
      intro i
      by_cases h1 : i.val = k
      · have hi : i = ⟨k, Nat.lt_of_le_of_lt hkp p.isLt⟩ := Fin.ext h1
        rw [hτ_eq_k i h1, hi]; exact hsa_k
      · by_cases h2 : k < i.val ∧ i.val ≤ p.val
        · have hτi : τ i = ⟨i.val - 1, by omega⟩ := Fin.ext (hτ_mid i h2.1 h2.2)
          rw [hτi]; exact hsa_mid i h2.1 h2.2
        · rcases lt_or_gt_of_ne h1 with hlt | hgt
          · rw [hτ_lt i hlt, hev_lt₁ i hlt]; exact sameAction_refl _
          · have hpgt : p.val < i.val := by omega
            rw [hτ_gt i hpgt, hev_gt₁ i hpgt]; exact sameAction_refl _
    let P₁ : Fin n → Prop := fun a => p.val < a.val ∧ P a
    have hF₁_eq : (Finset.univ.filter fun a : Fin n => k + 1 ≤ a.val ∧ P₁ a) = F.erase p := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, F, P₁]
      constructor
      · rintro ⟨_, hpa, hPa⟩
        exact ⟨fun heq => by subst heq; omega, by omega, hPa⟩
      · rintro ⟨hne, hka, hPa⟩
        have hle := hp_min a hka hPa
        have hlt : p.val < a.val := lt_of_le_of_ne hle (fun heq => hne (Fin.ext heq.symm))
        exact ⟨by omega, hlt, hPa⟩
    have hcard₁ : (Finset.univ.filter fun a : Fin n => k + 1 ≤ a.val ∧ P₁ a).card = c := by
      rw [hF₁_eq, Finset.card_erase_of_mem hp_mem, hcard]; omega
    have hcl₁ : ∀ a b : Fin n, k + 1 ≤ a.val → a.val < b.val → P₁ b →
        EPPConflict (T₁.event a) (T₁.event b) → P₁ a := by
      intro a b hka hab ⟨hpb, hPb⟩ hconf
      have hconf₀ : EPPConflict (T.event (τ a)) (T.event (τ b)) :=
        (eppConflict_congr (hτ_sa a) (hτ_sa b)).mpr hconf
      rw [hτ_gt b hpb] at hconf₀
      by_cases hap : p.val < a.val
      · rw [hτ_gt a hap] at hconf₀
        exact ⟨hap, hcl a b (by omega) hab hPb hconf₀⟩
      · exfalso
        have hτa_val : (τ a).val = a.val - 1 := hτ_mid a (by omega) (by omega)
        have hP_τa : P (τ a) := hcl (τ a) b (by omega) (by omega) hPb hconf₀
        have hle := hp_min (τ a) (by omega) hP_τa
        omega
    obtain ⟨T₂, σ₂, hle₂, hlast₂, hst₂, hfix₂, hsa₂, hmem₂, hmono₂⟩ :=
      ih (k + 1) (by have := p.isLt; omega) T₁ P₁ (by convert hcard₁) hcl₁
    refine ⟨T₂, σ₂.trans τ, by omega, hlast₂.trans hlast₁, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hst₂ i (by omega), hst₁ i hi]
    · intro i hi
      simp only [Equiv.trans_apply, hfix₂ i (by omega)]
      exact hτ_lt i hi
    · intro i
      exact sameAction_trans (hτ_sa (σ₂ i)) (hsa₂ i)
    · intro i hi
      rcases eq_or_lt_of_le hi with hi_eq | hi_lt
      · have hσ₂ : σ₂ i = i := hfix₂ i (by omega)
        simp only [Equiv.trans_apply, hσ₂, hτ_eq_k i hi_eq.symm]
        exact ⟨fun _ => hPp, fun _ => by omega⟩
      · have h1 := hmem₂ i hi_lt
        have hσ₂_ge : k + 1 ≤ (σ₂ i).val := by
          by_contra hlt
          have hfix_inv := hfix₂ (σ₂ i) (by omega)
          have heq : σ₂ i = i := σ₂.injective hfix_inv
          rw [heq] at hlt; omega
        constructor
        · intro hlt
          have hP₁ : P₁ (σ₂ i) := h1.mp (by omega)
          simp only [Equiv.trans_apply, hτ_gt (σ₂ i) hP₁.1]
          exact hP₁.2
        · intro hP_τ
          have hgt_p : p.val < (σ₂ i).val := by
            by_contra hle_p
            have hτ_val : (τ (σ₂ i)).val = (σ₂ i).val - 1 := hτ_mid (σ₂ i) (by omega) (by omega)
            have hmin := hp_min (τ (σ₂ i)) (by omega) hP_τ
            omega
          simp only [Equiv.trans_apply, hτ_gt (σ₂ i) hgt_p] at hP_τ
          have hlt := h1.mpr ⟨hgt_p, hP_τ⟩
          omega
    · intro i₁ i₂ hki₁ hi₁₂ hi₂
      rcases eq_or_lt_of_le hki₁ with hi₁_eq | hi₁_lt
      · have hσ₂₁ : σ₂ i₁ = i₁ := hfix₂ i₁ (by omega)
        have hP₁₂ : P₁ (σ₂ i₂) := (hmem₂ i₂ (by omega)).mp (by omega)
        simp only [Equiv.trans_apply, hσ₂₁, hτ_eq_k i₁ hi₁_eq.symm, hτ_gt (σ₂ i₂) hP₁₂.1]
        exact hP₁₂.1
      · have hP₁₁ : P₁ (σ₂ i₁) := (hmem₂ i₁ hi₁_lt).mp (by omega)
        have hP₁₂ : P₁ (σ₂ i₂) := (hmem₂ i₂ (by omega)).mp (by omega)
        simp only [Equiv.trans_apply, hτ_gt (σ₂ i₁) hP₁₁.1, hτ_gt (σ₂ i₂) hP₁₂.1]
        exact hmono₂ i₁ i₂ hi₁_lt hi₁₂ (by omega)

/-- Non-`clWriteCommit` steps preserve `wtxnCts` and `ctsOrder`. -/
private theorem epp_step_preserves_cts_of_not_wc {s s' : GlobalConf Key Val ClientID}
    {e : EPPEvent Key Val ClientID} (hnwc : ¬ isWriteCommitEvent e) (htr : eppTr s e s') :
    s'.wtxnCts = s.wtxnCts ∧ s'.ctsOrder = s.ctsOrder := by
  cases e with
  | skip => have h := (eppTr_skip_iff).mp htr; exact ⟨by rw [h], by rw [h]⟩
  | clReadInvoke _ _ _ =>
    obtain ⟨_, _, _, _, _, hw, ho, _⟩ := (eppTr_clReadInvoke_iff).mp htr; exact ⟨hw, ho⟩
  | registerRead _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw, ho⟩ :=
      (eppTr_registerRead_iff).mp htr; exact ⟨hw, ho⟩
  | clRead _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw, ho⟩ :=
      (eppTr_clRead_iff).mp htr; exact ⟨hw, ho⟩
  | clReadDone _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hw, ho⟩ := (eppTr_clReadDone_iff).mp htr; exact ⟨hw, ho⟩
  | clWriteInvoke _ _ =>
    obtain ⟨_, _, _, _, _, hw, ho⟩ := (eppTr_clWriteInvoke_iff).mp htr; exact ⟨hw, ho⟩
  | prepareWrite _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hw, ho⟩ := (eppTr_prepareWrite_iff).mp htr; exact ⟨hw, ho⟩
  | clWriteCommit cl kv cts sn u clk =>
    exact absurd ((isWriteCommitEvent_iff).mpr ⟨cl, kv, cts, sn, u, clk, rfl⟩) hnwc
  | commitWrite _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hw, ho⟩ := (eppTr_commitWrite_iff).mp htr
    exact ⟨hw, ho⟩
  | clWriteDone _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hw, ho⟩ := (eppTr_clWriteDone_iff).mp htr; exact ⟨hw, ho⟩

private theorem eppOrderedTr_of_not_wc {s s' : GlobalConf Key Val ClientID}
    {e : EPPEvent Key Val ClientID} (hnwc : ¬ isWriteCommitEvent e) (htr : eppTr s e s') :
    eppOrderedTr s e s' := by
  refine (eppOrderedTr_iff).mpr ⟨htr, ?_⟩
  cases e with
  | clWriteCommit cl kv cts sn u clk =>
    exact absurd ((isWriteCommitEvent_iff).mpr ⟨cl, kv, cts, sn, u, clk, rfl⟩) hnwc
  | _ => trivial

/-- Outer induction invariant: steps before `k` satisfy `eppOrderedTr`, and every `clWriteCommit`
at or after `k` strictly exceeds all commit timestamps already in `(T.state k).ctsOrder`. -/
private def PrefixOrdered {initVal : Key → Val} {n : ℕ}
    (T : EPPTrace ClientID initVal n) (k : ℕ) (hk : k ≤ n) : Prop :=
  (∀ i : Fin n, i.val < k → eppOrderedTr (T.state i.castSucc) (T.event i) (T.state i.succ)) ∧
  (∀ i : Fin n, k ≤ i.val → ∀ cl kv cts sn u clk,
    T.event i = .clWriteCommit cl kv cts sn u clk →
    IsOrderedCommit (T.state ⟨k, Nat.lt_succ_of_le hk⟩) cl sn cts)

private theorem reorder_to_ordered {initVal : Key → Val} {n : ℕ}
    (T : EPPTrace ClientID initVal n) :
    ∃ T' : EPPTrace ClientID initVal n,
      T'.state (Fin.last n) = T.state (Fin.last n) ∧
      ∀ i : Fin n, eppOrderedTr (T'.state i.castSucc) (T'.event i) (T'.state i.succ) := by
  let : DecidablePred (isWriteCommitEvent (Key := Key) (Val := Val) (ClientID := ClientID)) :=
    Classical.decPred _
  suffices hmain : ∀ c (k : ℕ) (hk : k ≤ n) (T : EPPTrace ClientID initVal n),
      (Finset.univ.filter fun i : Fin n => k ≤ i.val ∧ isWriteCommitEvent (T.event i)).card = c →
      PrefixOrdered T k hk →
      ∃ T' : EPPTrace ClientID initVal n,
        T'.state (Fin.last n) = T.state (Fin.last n) ∧
        ∀ i : Fin n, eppOrderedTr (T'.state i.castSucc) (T'.event i) (T'.state i.succ) by
    have hinit : PrefixOrdered T 0 (Nat.zero_le n) := by
      refine ⟨fun i hi => by omega, fun i _ cl kv cts sn u clk _ => ?_⟩
      rw [isOrderedCommit_iff]
      intro key t ht
      have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
      rw [h0, T.init_eq, eppInitConfig_ctsOrder] at ht
      simp only [List.mem_singleton] at ht
      subst ht
      rw [h0, T.init_eq, uniqueTSOf_t0, txUniqueTS_tn]
      exact WithBot.bot_lt_coe _
    exact hmain _ 0 (Nat.zero_le n) T rfl hinit
  intro c
  induction c with
  | zero =>
    intro k hk T hcard ⟨hpref, _⟩
    refine ⟨T, rfl, fun i => ?_⟩
    by_cases hik : i.val < k
    · exact hpref i hik
    · have hnwc : ¬ isWriteCommitEvent (T.event i) := by
        intro hwc
        have hmem : i ∈ Finset.univ.filter fun x : Fin n =>
            k ≤ x.val ∧ isWriteCommitEvent (T.event x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, hwc⟩
        have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      exact eppOrderedTr_of_not_wc hnwc (T.step i)
  | succ c ih =>
    intro k hk T hcard ⟨hpref, hsuff⟩
    let W : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      k ≤ i.val ∧ isWriteCommitEvent (T.event i)
    have hW_ne : W.Nonempty := Finset.card_pos.mp (by rw [show W.card = c + 1 from hcard]; omega)
    let score : Fin n → UniqueTS ClientID := fun i =>
      match T.event i with
      | .clWriteCommit cl _ cts sn _ _ => txUniqueTS (.tn sn cl) cts
      | _ => ⊥
    obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_min_image W score hW_ne
    obtain ⟨_, hkj, hj_wc⟩ := Finset.mem_filter.mp hj_mem
    obtain ⟨cl_j, kv_j, cts_j, sn_j, u_j, clk_j, hj_ev⟩ := (isWriteCommitEvent_iff).mp hj_wc
    have hscore_j : score j = txUniqueTS (.tn sn_j cl_j) cts_j := by simp [score, hj_ev]
    let P : Fin n → Prop := InConflictCone T k j
    have hP_closed : ∀ a b : Fin n, k ≤ a.val → a.val < b.val → P b →
        EPPConflict (T.event a) (T.event b) → P a := fun a b hka hab hPb hconf =>
      InConflictCone.step hka hab hconf hPb
    have hP_no_other_wc : ∀ a : Fin n, P a → a ≠ j → ¬ isWriteCommitEvent (T.event a) := by
      intro a hPa hne hwc_a
      have hlt_time : T.time a < T.time j := (inConflictCone_time_le hPa).2 hne hwc_a
      have ha_ge : k ≤ a.val := (inConflictCone_bounds hkj hPa).1
      have ha_mem : a ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_ge, hwc_a⟩
      have hle_score := hj_min a ha_mem
      obtain ⟨cl_a, kv_a, cts_a, sn_a, u_a, clk_a, ha_ev⟩ := (isWriteCommitEvent_iff).mp hwc_a
      have hcts_lt : cts_a < cts_j := by
        simpa [EPPTrace.time_eq, ha_ev, hj_ev, stepLamportTime_clWriteCommit] using hlt_time
      have hscore_a : score a = txUniqueTS (.tn sn_a cl_a) cts_a := by simp [score, ha_ev]
      rw [hscore_j, hscore_a, txUniqueTS_tn, txUniqueTS_tn] at hle_score
      have hle_lex : toLex (cts_j, cl_j) ≤ toLex (cts_a, cl_a) :=
        WithBot.coe_le_coe.mp hle_score
      have hcts_le : cts_j ≤ cts_a := by
        rcases (Prod.Lex.le_iff).mp hle_lex with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
      omega
    obtain ⟨m, T', σ, hkm_le, hlast', hst', hfix', hsa', hmem', hmono'⟩ :=
      eppTrace_bubble_closed T k hk P hP_closed
    have hP_j : P j := InConflictCone.base
    have hm_pos : 0 < m := by
      let j' := σ.symm j
      have hj'_ge : k ≤ j'.val := by
        by_contra hlt
        have hfix_j' := hfix' j' (by omega)
        have hEq : j' = j := by rw [← hfix_j']; exact Equiv.apply_symm_apply σ j
        rw [hEq] at hlt; omega
      have hj'_lt : j'.val < k + m := (hmem' j' hj'_ge).mpr (by simpa [j'] using hP_j)
      omega
    let lastIdx : Fin n := ⟨k + m - 1, by omega⟩
    have hσ_last : σ lastIdx = j := by
      have hP_last : P (σ lastIdx) :=
        (hmem' lastIdx (by dsimp only [lastIdx]; omega)).mp (by dsimp only [lastIdx]; omega)
      have hle_j : (σ lastIdx).val ≤ j.val := (inConflictCone_bounds hkj hP_last).2
      by_contra hne
      have hlt_j : (σ lastIdx).val < j.val :=
        lt_of_le_of_ne hle_j (fun heq => hne (Fin.ext heq))
      let j' := σ.symm j
      have hj'_ge : k ≤ j'.val := by
        by_contra hlt
        have hfix_j' := hfix' j' (by omega)
        have hEq : j' = j := by rw [← hfix_j']; exact Equiv.apply_symm_apply σ j
        rw [hEq] at hlt; omega
      have hj'_lt : j'.val < k + m := (hmem' j' hj'_ge).mpr (by simpa [j'] using hP_j)
      rcases lt_or_eq_of_le (show j'.val ≤ lastIdx.val by dsimp only [lastIdx]; omega) with
        hj'_lt_last | hj'_eq_last
      · have hlt := hmono' j' lastIdx hj'_ge hj'_lt_last (by dsimp only [lastIdx]; omega)
        simp only [j', Equiv.apply_symm_apply] at hlt
        omega
      · exact hne (by
          have : lastIdx = j' := Fin.ext hj'_eq_last.symm
          rw [this]; exact Equiv.apply_symm_apply σ j)
    have hblock_nwc : ∀ i : Fin n, k ≤ i.val → i.val < k + m - 1 →
        ¬ isWriteCommitEvent (T'.event i) := by
      intro i hki him
      have hPi : P (σ i) := (hmem' i hki).mp (by omega)
      have hne : σ i ≠ j := by
        intro heq
        have hi_eq : i = lastIdx := σ.injective (heq.trans hσ_last.symm)
        have := congrArg Fin.val hi_eq
        dsimp only [lastIdx] at this; omega
      exact fun hwc => hP_no_other_wc (σ i) hPi hne
        ((sameAction_isWriteCommitEvent (hsa' i)).mpr hwc)
    have hcts_const : ∀ t (ht : t ≤ k + m - 1), k ≤ t →
        (T'.state ⟨t, by omega⟩).wtxnCts = (T.state ⟨k, Nat.lt_succ_of_le hk⟩).wtxnCts ∧
        (T'.state ⟨t, by omega⟩).ctsOrder = (T.state ⟨k, Nat.lt_succ_of_le hk⟩).ctsOrder := by
      intro t
      induction t with
      | zero =>
        intro _ hk0
        have hk_eq : k = 0 := Nat.eq_zero_of_le_zero hk0
        subst hk_eq
        have hs := hst' ⟨0, by omega⟩ (le_refl 0)
        exact ⟨congrArg GlobalConf.wtxnCts hs, congrArg GlobalConf.ctsOrder hs⟩
      | succ t iht =>
        intro ht hkt
        rcases eq_or_lt_of_le hkt with hkeq | hklt
        · have hs := hst' ⟨t + 1, by omega⟩ (by dsimp only; omega)
          have hfin : (⟨t + 1, by omega⟩ : Fin (n + 1)) = ⟨k, Nat.lt_succ_of_le hk⟩ :=
            Fin.ext hkeq.symm
          rw [hfin] at hs ⊢
          exact ⟨congrArg GlobalConf.wtxnCts hs, congrArg GlobalConf.ctsOrder hs⟩
        · have hprev := iht (by omega) (by omega)
          have hstep := epp_step_preserves_cts_of_not_wc
            (hblock_nwc ⟨t, by omega⟩ (by dsimp only; omega) (by dsimp only; omega))
            (T'.step ⟨t, by omega⟩)
          exact ⟨hstep.1.trans hprev.1, hstep.2.trans hprev.2⟩
    have hsa_last : sameAction (.clWriteCommit cl_j kv_j cts_j sn_j u_j clk_j)
        (T'.event lastIdx) := by
      rw [← hj_ev, ← hσ_last]; exact hsa' lastIdx
    obtain ⟨u_j', hlast_ev⟩ := exists_clWriteCommit_of_sameAction_left hsa_last
    have hcts_pre := hcts_const (k + m - 1) (le_refl _) (by omega)
    have hlast_cs : lastIdx.castSucc = ⟨k + m - 1, by omega⟩ := rfl
    have hord_last : IsOrderedCommit (T'.state lastIdx.castSucc) cl_j sn_j cts_j := by
      rw [isOrderedCommit_iff, hlast_cs]
      intro key t ht
      have hord_j := (isOrderedCommit_iff).mp
        (hsuff j hkj cl_j kv_j cts_j sn_j u_j clk_j hj_ev) key t
      rw [hcts_pre.1]
      exact hord_j (hcts_pre.2 ▸ ht)
    have hpref' : PrefixOrdered T' (k + m) hkm_le := by
      refine ⟨?_, ?_⟩
      · intro i hikm
        by_cases hik : i.val < k
        · have hst_cs : T'.state i.castSucc = T.state i.castSucc :=
            hst' i.castSucc (by simp only [Fin.val_castSucc]; omega)
          have hst_sc : T'.state i.succ = T.state i.succ :=
            hst' i.succ (by simp only [Fin.val_succ]; omega)
          have hfix_i : σ i = i := hfix' i hik
          have hsa_i : sameAction (T.event i) (T'.event i) := by
            have h := hsa' i; rw [hfix_i] at h; exact h
          have hev_i : T.event i = T'.event i :=
            sameAction_eq_of_same_step hsa_i (T.step i) (hst_cs ▸ hst_sc ▸ T'.step i)
          rw [hst_cs, hst_sc, ← hev_i]
          exact hpref i hik
        · rcases lt_or_eq_of_le (show i.val ≤ k + m - 1 by omega) with hilt | hieq
          · exact eppOrderedTr_of_not_wc (hblock_nwc i (by omega) hilt) (T'.step i)
          · have hi_last : i = lastIdx := Fin.ext hieq
            rw [hi_last]
            refine (eppOrderedTr_iff).mpr ⟨T'.step lastIdx, ?_⟩
            rw [hlast_ev]; exact hord_last
      · intro i hikm cl_i kv_i cts_i sn_i u_i clk_i hi_ev
        have hσi_ge : k ≤ (σ i).val := by
          by_contra hlt
          have hfix_s := hfix' (σ i) (by omega)
          have heq : σ i = i := σ.injective hfix_s
          rw [heq] at hlt; omega
        have hσi_ne_j : σ i ≠ j := by
          intro heq
          have hi_eq : i = lastIdx := σ.injective (heq.trans hσ_last.symm)
          have := congrArg Fin.val hi_eq
          dsimp only [lastIdx] at this; omega
        have hsa_i := hsa' i
        rw [hi_ev] at hsa_i
        obtain ⟨u_i₀, hσi_ev⟩ := exists_clWriteCommit_of_sameAction_right hsa_i
        have hord_i_k : IsOrderedCommit (T.state ⟨k, Nat.lt_succ_of_le hk⟩) cl_i sn_i cts_i :=
          hsuff (σ i) hσi_ge cl_i kv_i cts_i sn_i u_i₀ clk_i hσi_ev
        have hσi_wc : isWriteCommitEvent (T.event (σ i)) :=
          (isWriteCommitEvent_iff).mpr ⟨cl_i, kv_i, cts_i, sn_i, u_i₀, clk_i, hσi_ev⟩
        have hσi_mem : σ i ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσi_ge, hσi_wc⟩
        have hle_j_i : txUniqueTS (.tn sn_j cl_j) cts_j ≤ txUniqueTS (.tn sn_i cl_i) cts_i := by
          simpa [score, hj_ev, hσi_ev] using hj_min (σ i) hσi_mem
        have hlt_j_i : txUniqueTS (.tn sn_j cl_j) cts_j < txUniqueTS (.tn sn_i cl_i) cts_i := by
          refine lt_of_le_of_ne hle_j_i ?_
          intro heq
          have hpair : cts_j = cts_i ∧ cl_j = cl_i := by simpa [txUniqueTS_tn] using heq
          obtain ⟨hcts_eq, hcl_eq⟩ := hpair
          have hcj : isClientEvent (T.event j) :=
            (isClientEvent_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨cl_j, kv_j, cts_j, sn_j, u_j, clk_j, hj_ev⟩)))))
          have hci : isClientEvent (T.event (σ i)) :=
            (isClientEvent_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨cl_i, kv_i, cts_i, sn_i, u_i₀, clk_i, hσi_ev⟩)))))
          have hcl_j_eq : eventClient? (T.event j) = some cl_j :=
            (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨kv_j, cts_j, sn_j, u_j, clk_j, hj_ev⟩)))))))
          have hcl_i_eq : eventClient? (T.event (σ i)) = some cl_j := by
            rw [hcl_eq]
            exact (eventClient_eq_some_iff).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨kv_i, cts_i, sn_i, u_i₀, clk_i, hσi_ev⟩)))))))
          have hconf : EPPConflict (T.event j) (T.event (σ i)) :=
            (eppConflict_iff).mpr (Or.inr (Or.inl ⟨hcj, hci, hcl_j_eq.trans hcl_i_eq.symm⟩))
          rcases lt_or_gt_of_ne hσi_ne_j with hlt_idx | hgt_idx
          · have hlt_t := (eppTrace_conflict_time_le T hlt_idx (eppConflict_symm hconf)).2 hσi_wc
            simp only [EPPTrace.time_eq, hσi_ev, hj_ev, stepLamportTime_clWriteCommit] at hlt_t
            omega
          · have hlt_t := (eppTrace_conflict_time_le T hgt_idx hconf).2 hj_wc
            simp only [EPPTrace.time_eq, hσi_ev, hj_ev, stepLamportTime_clWriteCommit] at hlt_t
            omega
        have hlast_succ : lastIdx.succ = ⟨k + m, Nat.lt_succ_of_le hkm_le⟩ :=
          Fin.ext (by simp only [Fin.val_succ, lastIdx]; omega)
        have hstep_last := hlast_ev ▸ T'.step lastIdx
        obtain ⟨hcl_st_j, _, _, _, _, hsn_j, _, _, _, _, _, hwcts_last, hord_last_eq⟩ :=
          (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp hstep_last)
        rw [isOrderedCommit_iff]
        intro key t ht
        rw [← hlast_succ] at ht ⊢
        rw [hord_last_eq, extendCtsOrder_apply] at ht
        rw [hwcts_last]
        by_cases ht_eq : t = .tn sn_j cl_j
        · subst ht_eq
          rw [uniqueTSOf_tn_of_some (Function.update_self _ _ _)]
          exact hlt_j_i
        · have ht_prev : t ∈ (T'.state lastIdx.castSucc).ctsOrder key := by
            split_ifs at ht
            · rcases mem_insertByUT.mp ht with heq | hmem
              · exact absurd heq ht_eq
              · exact hmem
            · exact ht
          have hut_eq : uniqueTSOf (Function.update (T'.state lastIdx.castSucc).wtxnCts
              (.tn sn_j cl_j) (some cts_j)) t =
              uniqueTSOf (T'.state lastIdx.castSucc).wtxnCts t := by
            cases t with
            | t0 => simp [uniqueTSOf_t0]
            | tn sn' cl' =>
              have hupd : Function.update (T'.state lastIdx.castSucc).wtxnCts
                  (.tn sn_j cl_j) (some cts_j) (.tn sn' cl') =
                  (T'.state lastIdx.castSucc).wtxnCts (.tn sn' cl') :=
                Function.update_of_ne ht_eq _ _
              cases hc : (T'.state lastIdx.castSucc).wtxnCts (.tn sn' cl') with
              | none => rw [uniqueTSOf_tn_of_none hc, uniqueTSOf_tn_of_none (hupd.trans hc)]
              | some c => rw [uniqueTSOf_tn_of_some hc, uniqueTSOf_tn_of_some (hupd.trans hc)]
          rw [hut_eq, hlast_cs, hcts_pre.1]
          exact (isOrderedCommit_iff).mp hord_i_k key t (hcts_pre.2 ▸ (hlast_cs ▸ ht_prev))
    let W' : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      k + m ≤ i.val ∧ isWriteCommitEvent (T'.event i)
    have hcard' : W'.card = c := by
      have hbij : W'.image σ = W.erase j := by
        ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, W', W]
        constructor
        · rintro ⟨i, ⟨hikm, hwc'⟩, rfl⟩
          have hσi_ge : k ≤ (σ i).val := by
            by_contra hlt
            have hfix_s := hfix' (σ i) (by omega)
            have heq : σ i = i := σ.injective hfix_s
            rw [heq] at hlt; omega
          have hne : σ i ≠ j := by
            intro heq
            have hi_eq : i = lastIdx := σ.injective (heq.trans hσ_last.symm)
            have := congrArg Fin.val hi_eq
            dsimp only [lastIdx] at this; omega
          exact ⟨hne, hσi_ge, (sameAction_isWriteCommitEvent (hsa' i)).mpr hwc'⟩
        · rintro ⟨hne, hka, hwc⟩
          refine ⟨σ.symm a, ⟨?_, ?_⟩, Equiv.apply_symm_apply σ a⟩
          · have hge : k ≤ (σ.symm a).val := by
              by_contra hlt
              have hfix_s := hfix' (σ.symm a) (by omega)
              rw [Equiv.apply_symm_apply] at hfix_s
              rw [hfix_s] at hka; omega
            by_contra hlt
            have hPa : P a := by
              have h := (hmem' (σ.symm a) hge).mp (by omega)
              simpa using h
            exact hP_no_other_wc a hPa hne hwc
          · have hsa_s := hsa' (σ.symm a)
            rw [Equiv.apply_symm_apply] at hsa_s
            exact (sameAction_isWriteCommitEvent hsa_s).mp hwc
      rw [← Finset.card_image_of_injective W' σ.injective, hbij,
        Finset.card_erase_of_mem hj_mem, hcard]
      omega
    obtain ⟨T'', hlast'', hord''⟩ := ih (k + m) hkm_le T' hcard' hpref'
    exact ⟨T'', hlast''.trans hlast', hord''⟩

end TraceReordering

section MainTheorems

variable {Key : Type uK} {Val : Type uV} {ClientID : Type uC}
variable [Fintype Key] [Nonempty Key] [LinearOrder ClientID]

/-- Every state reachable in `EPP` is reachable in the restricted model `EPP_hat` (the `⊆`
direction of Lemma 1). -/
theorem epp_reach_subset_ordered (initVal : Key → Val) :
    (epp (ClientID := ClientID) initVal).reach ⊆
      (eppOrdered (ClientID := ClientID) initVal).reach := by
  intro s hs
  obtain ⟨n, T, hlast⟩ := exists_eppTrace_of_reach hs
  obtain ⟨T', hlast', hord'⟩ := reorder_to_ordered T
  rw [← hlast, ← hlast']
  exact reach_eppOrdered_of_trace T' hord'

/-- **Lemma 1 (`lem:epp-reduction`, Section 4.4)**: The reachable states of the Eiger-PORT+ protocol
`EPP` coincide with those of the commit-ordered restricted model `EPP_hat`:
`reach EPP = reach EPP_hat`. -/
theorem epp_reduction (initVal : Key → Val) :
    (epp (ClientID := ClientID) initVal).reach =
      (eppOrdered (ClientID := ClientID) initVal).reach :=
  Set.Subset.antisymm (epp_reach_subset_ordered initVal) (eppOrdered_reach_subset initVal)

/-- **Theorem 1 (`thm:epp-correct`, Section 4.4)**: The Eiger-PORT+ protocol `EPP` satisfies
transactional causal consistency with convergence (`TCCv`), i.e.,
`r_EPP '' reach EPP ⊆ reach I_TCCv`. -/
theorem epp_correct (initVal : Key → Val) :
    refMapEPP initVal '' (epp (ClientID := ClientID) initVal).reach ⊆
      (absTCCv (ClientID := ClientID) initVal).reach := by
  rw [epp_reduction initVal]
  exact epp_refinement initVal

end MainTheorems

end Papers.arxiv_2411_07049

end
