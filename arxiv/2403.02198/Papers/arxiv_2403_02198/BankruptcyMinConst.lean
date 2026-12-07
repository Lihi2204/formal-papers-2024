module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Friedetzky, David C. Kutner, George B.
   Mertzios, Iain A. Stewart, Amitabh Trehan, "Payment Scheduling in the Interval Debt Model",
   arXiv:2403.02198, https://arxiv.org/abs/2403.02198, DOI:
   https://doi.org/10.1016/j.tcs.2024.115028. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02198.BankruptcyMinConstAoNComplete
public import Papers.arxiv_2403_02198.BankruptcyMinConstSound
public import Papers.arxiv_2403_02198.BankruptcyMinConstPay

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Theorem 2 (`thm:bankminconstant`): Completeness, Polytime, and Unified NP-Completeness

Completes the formalization of **Theorem 2** (`thm:bankminconstant`, `tcs_idm.tex:743-1030`):
- `thm2PPFPRed_complete`: explicit integral Claim 4 schedule valid in both `.PP` and `.FP` with
  exactly 16 bankruptcies (`14` red nodes + `m7A` + `m7B`).
- `computableInPolyTime_thm2PPFPRed`: polynomial-time computability of `thm2PPFPRed`.
- `thm2_bankruptcyMinimization_npComplete`: unified NP-completeness of `BankruptcyMinimization`
  on the fixed 32-node digraph `thm2Digraph` with `k = 16` for all `variant ∈ {AoN, PP, FP}`.
- `thm2_nonvacuous_yes`, `thm2_nonvacuous_no`: joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2403_02198

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private lemma thm2_cash_formula (ds' : List ℕ) (hpos : ∀ a ∈ ds', 1 ≤ a)
    (h2 : 2 ≤ ds'.length) (hev : ds'.length % 2 = 0)
    (m : List Bool) (σ : Schedule)
    (hsum_T_eq : (∑ i ∈ Finset.range ds'.length,
      if m.getD i false = true then (2 * ds'.getD i 0 : ℚ) else 0) = (ds'.sum : ℚ))
    (hsum_F_eq : (∑ i ∈ Finset.range ds'.length,
      if m.getD i false = false then (2 * ds'.getD i 0 : ℚ) else 0) = (ds'.sum : ℚ))
    (hcnt_T_eq : (∑ i ∈ Finset.range ds'.length,
      if m.getD i false = true then (1 : ℚ) else 0) = ((ds'.length / 2 : ℕ) : ℚ))
    (hcnt_F_eq : (∑ i ∈ Finset.range ds'.length,
      if m.getD i false = false then (1 : ℚ) else 0) = ((ds'.length / 2 : ℕ) : ℚ))
    (hnet : ∀ v < 32, ∀ t, 1 ≤ t → t ≤ 10 * ds'.length + 7 →
      (thm2PPFPRedCore ds').1.incoming σ v t - (thm2PPFPRedCore ds').1.outgoing σ v t =
        if v = 0 then
          -(if 10 ≤ t ∧ t ≤ 10 * ds'.length + 7 ∧
              ((t % 10 = 0 ∧ m.getD (t / 10 - 1) false = true) ∨
               (t % 10 = 5 ∧ m.getD (t / 10 - 1) false = false))
            then (2 * ds'.getD (t / 10 - 1) 0 : ℚ) else 0)
        else if v = 1 then
          if 10 ≤ t ∧ t ≤ 10 * ds'.length + 7 ∧
              ((t % 10 = 0 ∧ m.getD (t / 10 - 1) false = true) ∨
               (t % 10 = 5 ∧ m.getD (t / 10 - 1) false = false))
            then (1 : ℚ) else 0
        else if v = 8 then
          if 10 ≤ t ∧ t ≤ 10 * ds'.length + 7 ∧ t % 10 = 0 ∧ m.getD (t / 10 - 1) false = true then
            (2 * ds'.getD (t / 10 - 1) 0 : ℚ) - 1
          else if 10 ≤ t ∧ t ≤ 10 * ds'.length + 7 ∧ t % 10 = 1 ∧
              m.getD (t / 10 - 1) false = true then 1
          else if 10 ≤ t ∧ t ≤ 10 * ds'.length + 7 ∧ t % 10 = 2 ∧
              m.getD (t / 10 - 1) false = true then
            -(2 * ds'.getD (t / 10 - 1) 0 : ℚ)
          else 0
        else if v = 13 then
          if 10 ≤ t ∧ t ≤ 10 * ds'.length + 7 ∧ t % 10 = 1 ∧ m.getD (t / 10 - 1) false = true then
            (-1 : ℚ) else 0
        else if v = 17 then
          (if 10 ≤ t ∧ t ≤ 10 * ds'.length + 7 ∧ t % 10 = 2 ∧ m.getD (t / 10 - 1) false = true then
            (2 * ds'.getD (t / 10 - 1) 0 : ℚ) else 0) -
            (if t = 10 * ds'.length + 7 then (ds'.sum : ℚ) else 0)
        else if v = 21 then
          if 10 ≤ t ∧ t ≤ 10 * ds'.length + 7 ∧ t % 10 = 5 ∧ m.getD (t / 10 - 1) false = false then
            (2 * ds'.getD (t / 10 - 1) 0 : ℚ) - 1
          else if 10 ≤ t ∧ t ≤ 10 * ds'.length + 7 ∧ t % 10 = 6 ∧
              m.getD (t / 10 - 1) false = false then 1
          else if 10 ≤ t ∧ t ≤ 10 * ds'.length + 7 ∧ t % 10 = 7 ∧
              m.getD (t / 10 - 1) false = false then
            -(2 * ds'.getD (t / 10 - 1) 0 : ℚ)
          else 0
        else if v = 26 then
          if 10 ≤ t ∧ t ≤ 10 * ds'.length + 7 ∧ t % 10 = 6 ∧ m.getD (t / 10 - 1) false = false then
            (-1 : ℚ) else 0
        else if v = 30 then
          (if 10 ≤ t ∧ t ≤ 10 * ds'.length + 7 ∧ t % 10 = 7 ∧ m.getD (t / 10 - 1) false = false then
            (2 * ds'.getD (t / 10 - 1) 0 : ℚ) else 0) -
            (if t = 10 * ds'.length + 7 then (ds'.sum : ℚ) else 0)
        else if v = 31 then
          if t = 10 * ds'.length + 7 then (2 * ds'.sum : ℚ) else 0
        else 0) :
    ∀ v < 32, ∀ t, t ≤ 10 * ds'.length + 7 →
      0 ≤ (thm2PPFPRedCore ds').1.cash σ v t ∧
      (v ∉ ([0, 1, 8, 13, 17, 21, 26, 30, 31] : List ℕ) →
        (thm2PPFPRedCore ds').1.cash σ v t = 0) ∧
      (v = 8 → ∀ i < ds'.length, t = 10 * (i + 1) → m.getD i false = false →
        (thm2PPFPRedCore ds').1.cash σ 8 t = 0) ∧
      (v = 21 → ∀ i < ds'.length, t = 10 * (i + 1) + 5 → m.getD i false = true →
        (thm2PPFPRedCore ds').1.cash σ 21 t = 0) := by
  set n := ds'.length
  set h := n / 2
  set K := ds'.sum
  set T := 10 * n + 7
  set I := (thm2PPFPRedCore ds').1
  have hm7_cash : ∀ (off : ℕ) (b : Bool), (off = 0 ∧ b = true) ∨ (off = 5 ∧ b = false) →
      ∀ t, t ≤ T →
        let delta : ℕ → ℚ := fun τ =>
          if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = off ∧ m.getD (τ / 10 - 1) false = b then
            (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) - 1
          else if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = off + 1 ∧ m.getD (τ / 10 - 1) false = b then 1
          else if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = off + 2 ∧ m.getD (τ / 10 - 1) false = b then
            -(2 * ds'.getD (τ / 10 - 1) 0 : ℚ)
          else 0
        0 ≤ (∑ τ ∈ Finset.Icc 1 t, delta τ) ∧
        (∀ i < n, t = 10 * (i + 1) + off → m.getD i false ≠ b →
          (∑ τ ∈ Finset.Icc 1 t, delta τ) = 0) := by
    intro off b hob t htT
    dsimp only
    have hsplit : (∑ τ ∈ Finset.Icc 1 t,
        (if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = off ∧ m.getD (τ / 10 - 1) false = b then
          (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) - 1
        else if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = off + 1 ∧ m.getD (τ / 10 - 1) false = b then 1
        else if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = off + 2 ∧ m.getD (τ / 10 - 1) false = b then
          -(2 * ds'.getD (τ / 10 - 1) 0 : ℚ)
        else 0)) =
        ∑ i ∈ Finset.range n,
          ((if 10 * (i + 1) + off ≤ t then
              if m.getD i false = b then (2 * ds'.getD i 0 : ℚ) - 1 else 0 else 0) +
           (if 10 * (i + 1) + (off + 1) ≤ t then
              if m.getD i false = b then (1 : ℚ) else 0 else 0) +
           (if 10 * (i + 1) + (off + 2) ≤ t then
              if m.getD i false = b then -(2 * ds'.getD i 0 : ℚ) else 0 else 0)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← finset_sum_Icc_slot n off t (by rcases hob with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) htT,
        ← finset_sum_Icc_slot n (off + 1) t (by rcases hob with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) htT,
        ← finset_sum_Icc_slot n (off + 2) t (by rcases hob with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) htT,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro τ _
      by_cases h1 : 10 ≤ τ ∧ τ ≤ 10 * n + 7
      · rcases hob with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases (show τ % 10 = 0 ∨ τ % 10 = 1 ∨ τ % 10 = 2 ∨
              (τ % 10 ≠ 0 ∧ τ % 10 ≠ 1 ∧ τ % 10 ≠ 2) by omega) with
              h | h | h | ⟨h0, h1', h2'⟩
          · simp only [T, h1, h, true_and, Nat.reduceEqDiff, false_and, ↓reduceIte, add_zero]
          · simp only [T, h1, h, true_and, Nat.reduceEqDiff, false_and, ↓reduceIte, add_zero,
              zero_add]
          · simp only [T, h1, h, true_and, Nat.reduceEqDiff, false_and, ↓reduceIte, zero_add]
          · simp only [T, h1, h0, h1', h2', true_and, false_and, ↓reduceIte, add_zero]
        · rcases (show τ % 10 = 5 ∨ τ % 10 = 6 ∨ τ % 10 = 7 ∨
              (τ % 10 ≠ 5 ∧ τ % 10 ≠ 6 ∧ τ % 10 ≠ 7) by omega) with
              h | h | h | ⟨h5, h6, h7⟩
          · simp only [T, h1, h, true_and, Nat.reduceEqDiff, false_and, ↓reduceIte, add_zero]
          · simp only [T, h1, h, true_and, Nat.reduceEqDiff, false_and, ↓reduceIte, add_zero,
              zero_add]
          · simp only [T, h1, h, true_and, Nat.reduceEqDiff, false_and, ↓reduceIte, zero_add]
          · simp only [T, h1, h5, h6, h7, true_and, false_and, ↓reduceIte, add_zero]
      · have h1f : ∀ P : Prop, ¬(10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ P) := fun _ hh => h1 ⟨hh.1, hh.2.1⟩
        simp only [T, h1f, ↓reduceIte, add_zero]
    rw [hsplit]
    constructor
    · apply Finset.sum_nonneg; intro i hi
      have ha1 : 1 ≤ ds'.getD i 0 := by
        have hi' := Finset.mem_range.mp hi
        rw [List.getD_eq_getElem _ _ hi']; exact hpos _ (List.getElem_mem hi')
      have haq : (1 : ℚ) ≤ (ds'.getD i 0 : ℚ) := by exact_mod_cast ha1
      by_cases hmb : m.getD i false = b
      · simp only [hmb, ↓reduceIte]; split_ifs <;> linarith
      · simp only [hmb, ↓reduceIte, ite_self, add_zero, le_rfl]
    · intro i hi ht_eq hne
      have hoff : off = 0 ∨ off = 5 := by rcases hob with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      apply Finset.sum_eq_zero; intro j hj
      by_cases hmb : m.getD j false = b
      · have hjne : j ≠ i := fun heq => hne (heq ▸ hmb)
        by_cases hlt : j < i
        · have h1 : 10 * (j + 1) + off ≤ t := by omega
          have h2' : 10 * (j + 1) + (off + 1) ≤ t := by omega
          have h3 : 10 * (j + 1) + (off + 2) ≤ t := by omega
          simp only [h1, h2', h3, hmb, ↓reduceIte]; ring
        · have h1 : ¬ 10 * (j + 1) + off ≤ t := by omega
          have h2' : ¬ 10 * (j + 1) + (off + 1) ≤ t := by omega
          have h3 : ¬ 10 * (j + 1) + (off + 2) ≤ t := by omega
          simp only [h1, h2', h3, ↓reduceIte, add_zero]
      · simp only [hmb, ↓reduceIte, ite_self, add_zero]
  intro v hv t htT
  have hinit_v := thm2PPFPRedCore_initAsset ds' v hv
  have hsum_net : (∑ τ ∈ Finset.Icc 1 t, (I.incoming σ v τ - I.outgoing σ v τ)) =
      ∑ τ ∈ Finset.Icc 1 t,
        (if v = 0 then
          -(if 10 ≤ τ ∧ τ ≤ T ∧
              ((τ % 10 = 0 ∧ m.getD (τ / 10 - 1) false = true) ∨
               (τ % 10 = 5 ∧ m.getD (τ / 10 - 1) false = false))
            then (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) else 0)
        else if v = 1 then
          if 10 ≤ τ ∧ τ ≤ T ∧
              ((τ % 10 = 0 ∧ m.getD (τ / 10 - 1) false = true) ∨
               (τ % 10 = 5 ∧ m.getD (τ / 10 - 1) false = false))
            then (1 : ℚ) else 0
        else if v = 8 then
          if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = 0 ∧ m.getD (τ / 10 - 1) false = true then
            (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) - 1
          else if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = 1 ∧ m.getD (τ / 10 - 1) false = true then 1
          else if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = 2 ∧ m.getD (τ / 10 - 1) false = true then
            -(2 * ds'.getD (τ / 10 - 1) 0 : ℚ)
          else 0
        else if v = 13 then
          if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = 1 ∧ m.getD (τ / 10 - 1) false = true then (-1 : ℚ) else 0
        else if v = 17 then
          (if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = 2 ∧ m.getD (τ / 10 - 1) false = true then
            (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) else 0) - (if τ = T then (K : ℚ) else 0)
        else if v = 21 then
          if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = 5 ∧ m.getD (τ / 10 - 1) false = false then
            (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) - 1
          else if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = 6 ∧ m.getD (τ / 10 - 1) false = false then 1
          else if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = 7 ∧ m.getD (τ / 10 - 1) false = false then
            -(2 * ds'.getD (τ / 10 - 1) 0 : ℚ)
          else 0
        else if v = 26 then
          if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = 6 ∧ m.getD (τ / 10 - 1) false = false then (-1 : ℚ) else 0
        else if v = 30 then
          (if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = 7 ∧ m.getD (τ / 10 - 1) false = false then
            (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) else 0) - (if τ = T then (K : ℚ) else 0)
        else if v = 31 then
          if τ = T then (2 * K : ℚ) else 0
        else 0) :=
    Finset.sum_congr rfl fun τ hτ =>
      hnet v hv τ (Finset.mem_Icc.mp hτ).1 ((Finset.mem_Icc.mp hτ).2.trans htT)
  have hcash_eq : I.cash σ v t = (I.initAsset v : ℚ) +
      ∑ τ ∈ Finset.Icc 1 t, (I.incoming σ v τ - I.outgoing σ v τ) := by
    dsimp only [IDMInstance.cash_eq, IDMInstance.cashWithBailout_eq]; rw [add_zero]
  rw [hcash_eq, hinit_v, hsum_net]
  by_cases hv0 : v = 0
  · subst hv0; simp only [↓reduceIte, Finset.sum_neg_distrib]
    refine ⟨?_, fun h => absurd (by simp) h, fun h => by omega, fun h => by omega⟩
    have hle : (∑ τ ∈ Finset.Icc 1 t,
        if 10 ≤ τ ∧ τ ≤ T ∧ ((τ % 10 = 0 ∧ m.getD (τ / 10 - 1) false = true) ∨
          (τ % 10 = 5 ∧ m.getD (τ / 10 - 1) false = false))
        then (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) else 0) ≤ (2 * K : ℚ) := by
      have hsp : (∑ τ ∈ Finset.Icc 1 t,
          if 10 ≤ τ ∧ τ ≤ T ∧ ((τ % 10 = 0 ∧ m.getD (τ / 10 - 1) false = true) ∨
            (τ % 10 = 5 ∧ m.getD (τ / 10 - 1) false = false))
          then (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) else 0) =
          (∑ i ∈ Finset.range n, if 10 * (i + 1) + 0 ≤ t then
            if m.getD i false = true then (2 * ds'.getD i 0 : ℚ) else 0 else 0) +
          (∑ i ∈ Finset.range n, if 10 * (i + 1) + 5 ≤ t then
            if m.getD i false = false then (2 * ds'.getD i 0 : ℚ) else 0 else 0) := by
        rw [← finset_sum_Icc_slot n 0 t (by omega) htT,
          ← finset_sum_Icc_slot n 5 t (by omega) htT, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro τ _
        by_cases h1 : 10 ≤ τ ∧ τ ≤ 10 * n + 7
        · by_cases h0' : τ % 10 = 0
          · simp only [T, h1, h0', Nat.reduceEqDiff, true_and, false_and, or_false, ↓reduceIte,
              add_zero]
          · by_cases h5' : τ % 10 = 5
            · simp only [T, h1, h5', Nat.reduceEqDiff, true_and, false_and, false_or, ↓reduceIte,
                zero_add]
            · simp only [T, h1, h0', h5', true_and, false_and, or_self, ↓reduceIte, add_zero]
        · have h1f : ∀ P : Prop, ¬(10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ P) := fun _ hh => h1 ⟨hh.1, hh.2.1⟩
          simp only [T, h1f, ↓reduceIte, add_zero]
      rw [hsp]
      have h1 : (∑ i ∈ Finset.range n, if 10 * (i + 1) + 0 ≤ t then
          if m.getD i false = true then (2 * ds'.getD i 0 : ℚ) else 0 else 0) ≤ (K : ℚ) := by
        rw [← hsum_T_eq]; apply Finset.sum_le_sum; intro i _
        split_ifs <;> first | exact le_rfl | positivity
      have h2' : (∑ i ∈ Finset.range n, if 10 * (i + 1) + 5 ≤ t then
          if m.getD i false = false then (2 * ds'.getD i 0 : ℚ) else 0 else 0) ≤ (K : ℚ) := by
        rw [← hsum_F_eq]; apply Finset.sum_le_sum; intro i _
        split_ifs <;> first | exact le_rfl | positivity
      linarith
    have h2K : ((2 * K : ℕ) : ℚ) = 2 * (K : ℚ) := by push_cast; rfl
    change 0 ≤ ((2 * K : ℕ) : ℚ) + _
    rw [h2K]; linarith
  · by_cases hv1 : v = 1
    · subst hv1
      simp only [↓reduceIte, Nat.reduceEqDiff, or_self, Nat.cast_zero, zero_add]
      refine ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity,
        fun h => absurd (by simp) h, fun h => absurd h id, fun h => absurd h id⟩
    · by_cases hv8 : v = 8
      · subst hv8
        simp only [↓reduceIte, Nat.reduceEqDiff, or_self, Nat.cast_zero, zero_add]
        obtain ⟨hnn, hz⟩ := hm7_cash 0 true (Or.inl ⟨rfl, rfl⟩) t htT
        refine ⟨hnn, fun h => absurd (by simp) h, fun _ i hi ht hm => ?_, fun h => absurd h id⟩
        rw [hcash_eq, hinit_v, hsum_net]
        simp only [↓reduceIte, Nat.reduceEqDiff, or_self, Nat.cast_zero, zero_add]
        exact hz i hi (by omega) (by rw [hm]; decide)
      · by_cases hv13 : v = 13
        · subst hv13
          simp only [↓reduceIte, Nat.reduceEqDiff, true_or]
          refine ⟨?_, fun h => absurd (by simp) h, fun h => absurd h id, fun h => absurd h id⟩
          have hsp : (∑ τ ∈ Finset.Icc 1 t,
              if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = 1 ∧ m.getD (τ / 10 - 1) false = true then
                (-1 : ℚ) else 0) =
              -(∑ i ∈ Finset.range n, if 10 * (i + 1) + 1 ≤ t then
                if m.getD i false = true then (1 : ℚ) else 0 else 0) := by
            rw [← finset_sum_Icc_slot n 1 t (by omega) htT, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro τ _
            by_cases h1 : 10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = 1
            · rcases h1 with ⟨ha, hb, hc⟩
              simp only [T, ha, hb, hc, true_and, ↓reduceIte]; split_ifs <;> ring
            · have h1f : ¬(10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = 1 ∧
                  m.getD (τ / 10 - 1) false = true) := fun hh => h1 ⟨hh.1, hh.2.1, hh.2.2.1⟩
              simp only [T, h1, h1f, ↓reduceIte, neg_zero]
          rw [hsp]
          have hle : (∑ i ∈ Finset.range n, if 10 * (i + 1) + 1 ≤ t then
              if m.getD i false = true then (1 : ℚ) else 0 else 0) ≤ (h : ℚ) := by
            rw [← hcnt_T_eq]; apply Finset.sum_le_sum; intro i _
            split_ifs <;> first | exact le_rfl | positivity
          linarith
        · by_cases hv17 : v = 17
          · subst hv17
            simp only [↓reduceIte, Nat.reduceEqDiff, or_self, Nat.cast_zero, zero_add]
            refine ⟨?_, fun h => absurd (by simp) h, fun h => absurd h id, fun h => absurd h id⟩
            rw [Finset.sum_sub_distrib]
            have hin : (∑ τ ∈ Finset.Icc 1 t,
                if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = 2 ∧ m.getD (τ / 10 - 1) false = true then
                  (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) else 0) =
                ∑ i ∈ Finset.range n, if 10 * (i + 1) + 2 ≤ t then
                  if m.getD i false = true then (2 * ds'.getD i 0 : ℚ) else 0 else 0 := by
              rw [← finset_sum_Icc_slot n 2 t (by omega) htT]
              apply Finset.sum_congr rfl; intro τ _
              by_cases h1 : 10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = 2
              · rcases h1 with ⟨ha, hb, hc⟩
                simp only [T, ha, hb, hc, true_and, ↓reduceIte]
              · have h1f : ¬(10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = 2 ∧
                    m.getD (τ / 10 - 1) false = true) := fun hh => h1 ⟨hh.1, hh.2.1, hh.2.2.1⟩
                simp only [T, h1, h1f, ↓reduceIte]
            rw [hin]
            by_cases ht_eq : t = T
            · subst ht_eq
              have h1 : (∑ i ∈ Finset.range n, if 10 * (i + 1) + 2 ≤ T then
                  if m.getD i false = true then (2 * ds'.getD i 0 : ℚ) else 0 else 0) =
                  (K : ℚ) := by
                rw [← hsum_T_eq]; apply Finset.sum_congr rfl; intro i hi
                have := Finset.mem_range.mp hi
                simp only [show 10 * (i + 1) + 2 ≤ T by omega, ↓reduceIte]
              have h2' : (∑ τ ∈ Finset.Icc 1 T, if τ = T then (K : ℚ) else 0) = (K : ℚ) := by
                rw [Finset.sum_eq_single T (fun _ _ hne => by simp [hne])
                  (fun h => absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h)]; simp
              rw [h1, h2', sub_self]
            · have hout0 : (∑ τ ∈ Finset.Icc 1 t, if τ = T then (K : ℚ) else 0) = 0 :=
                Finset.sum_eq_zero fun τ hτ => by
                  have := (Finset.mem_Icc.mp hτ).2; simp [show τ ≠ T by omega]
              rw [hout0, sub_zero]
              exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          · by_cases hv21 : v = 21
            · subst hv21
              simp only [↓reduceIte, Nat.reduceEqDiff, or_self, Nat.cast_zero, zero_add]
              obtain ⟨hnn, hz⟩ := hm7_cash 5 false (Or.inr ⟨rfl, rfl⟩) t htT
              refine ⟨hnn, fun h => absurd (by simp) h, fun h => absurd h id,
                fun _ i hi ht hm => ?_⟩
              rw [hcash_eq, hinit_v, hsum_net]
              simp only [↓reduceIte, Nat.reduceEqDiff, or_self, Nat.cast_zero, zero_add]
              exact hz i hi ht (by rw [hm]; decide)
            · by_cases hv26 : v = 26
              · subst hv26
                simp only [↓reduceIte, Nat.reduceEqDiff, or_true]
                refine ⟨?_, fun h => absurd (by simp) h, fun h => absurd h id,
                  fun h => absurd h id⟩
                have hsp : (∑ τ ∈ Finset.Icc 1 t,
                    if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = 6 ∧ m.getD (τ / 10 - 1) false = false then
                      (-1 : ℚ) else 0) =
                    -(∑ i ∈ Finset.range n, if 10 * (i + 1) + 6 ≤ t then
                      if m.getD i false = false then (1 : ℚ) else 0 else 0) := by
                  rw [← finset_sum_Icc_slot n 6 t (by omega) htT, ← Finset.sum_neg_distrib]
                  apply Finset.sum_congr rfl; intro τ _
                  by_cases h1 : 10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = 6
                  · rcases h1 with ⟨ha, hb, hc⟩
                    simp only [T, ha, hb, hc, true_and, ↓reduceIte]; split_ifs <;> ring
                  · have h1f : ¬(10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = 6 ∧
                        m.getD (τ / 10 - 1) false = false) := fun hh => h1 ⟨hh.1, hh.2.1, hh.2.2.1⟩
                    simp only [T, h1, h1f, ↓reduceIte, neg_zero]
                rw [hsp]
                have hle : (∑ i ∈ Finset.range n, if 10 * (i + 1) + 6 ≤ t then
                    if m.getD i false = false then (1 : ℚ) else 0 else 0) ≤ (h : ℚ) := by
                  rw [← hcnt_F_eq]; apply Finset.sum_le_sum; intro i _
                  split_ifs <;> first | exact le_rfl | positivity
                linarith
              · by_cases hv30 : v = 30
                · subst hv30
                  simp only [↓reduceIte, Nat.reduceEqDiff, or_self, Nat.cast_zero, zero_add]
                  refine ⟨?_, fun h => absurd (by simp) h, fun h => absurd h id,
                    fun h => absurd h id⟩
                  rw [Finset.sum_sub_distrib]
                  have hin : (∑ τ ∈ Finset.Icc 1 t,
                      if 10 ≤ τ ∧ τ ≤ T ∧ τ % 10 = 7 ∧ m.getD (τ / 10 - 1) false = false then
                        (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) else 0) =
                      ∑ i ∈ Finset.range n, if 10 * (i + 1) + 7 ≤ t then
                        if m.getD i false = false then (2 * ds'.getD i 0 : ℚ) else 0 else 0 := by
                    rw [← finset_sum_Icc_slot n 7 t (by omega) htT]
                    apply Finset.sum_congr rfl; intro τ _
                    by_cases h1 : 10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = 7
                    · rcases h1 with ⟨ha, hb, hc⟩
                      simp only [T, ha, hb, hc, true_and, ↓reduceIte]
                    · have h1f : ¬(10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = 7 ∧
                          m.getD (τ / 10 - 1) false = false) :=
                        fun hh => h1 ⟨hh.1, hh.2.1, hh.2.2.1⟩
                      simp only [T, h1, h1f, ↓reduceIte]
                  rw [hin]
                  by_cases ht_eq : t = T
                  · subst ht_eq
                    have h1 : (∑ i ∈ Finset.range n, if 10 * (i + 1) + 7 ≤ T then
                        if m.getD i false = false then (2 * ds'.getD i 0 : ℚ) else 0 else 0) =
                        (K : ℚ) := by
                      rw [← hsum_F_eq]; apply Finset.sum_congr rfl; intro i hi
                      have := Finset.mem_range.mp hi
                      simp only [show 10 * (i + 1) + 7 ≤ T by omega, ↓reduceIte]
                    have h2' : (∑ τ ∈ Finset.Icc 1 T, if τ = T then (K : ℚ) else 0) =
                        (K : ℚ) := by
                      rw [Finset.sum_eq_single T (fun _ _ hne => by simp [hne])
                        (fun h => absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h)]; simp
                    rw [h1, h2', sub_self]
                  · have hout0 : (∑ τ ∈ Finset.Icc 1 t, if τ = T then (K : ℚ) else 0) = 0 :=
                      Finset.sum_eq_zero fun τ hτ => by
                        have := (Finset.mem_Icc.mp hτ).2; simp [show τ ≠ T by omega]
                    rw [hout0, sub_zero]
                    exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
                · by_cases hv31 : v = 31
                  · subst hv31
                    simp only [↓reduceIte, Nat.reduceEqDiff, or_self, Nat.cast_zero, zero_add]
                    refine ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity,
                      fun h => absurd (by simp) h, fun h => absurd h id, fun h => absurd h id⟩
                  · simp only [hv0, hv1, hv8, hv13, hv17, hv21, hv26, hv30, hv31,
                      ↓reduceIte, Finset.sum_const_zero, add_zero]
                    exact ⟨le_rfl, fun _ => rfl, False.elim, False.elim⟩

private lemma thm2_overdue_props (ds' : List ℕ) (h2 : 2 ≤ ds'.length)
    (m : List Bool) (σ : Schedule)
    (hsum_T_eq : (∑ i ∈ Finset.range ds'.length,
      if m.getD i false = true then (2 * ds'.getD i 0 : ℚ) else 0) = (ds'.sum : ℚ))
    (hsum_F_eq : (∑ i ∈ Finset.range ds'.length,
      if m.getD i false = false then (2 * ds'.getD i 0 : ℚ) else 0) = (ds'.sum : ℚ))
    (hσ_eq : ∀ (e : Fin (thm2PPFPRedCore ds').1.debts.length) (t : ℕ),
      σ e.1 t = (thm2Pay ds' m (thm2PPFPRedCore ds').1.debts[e] t : ℚ))
    (hcash_formula : ∀ v < 32, ∀ t, t ≤ 10 * ds'.length + 7 →
      0 ≤ (thm2PPFPRedCore ds').1.cash σ v t ∧
      (v ∉ ([0, 1, 8, 13, 17, 21, 26, 30, 31] : List ℕ) →
        (thm2PPFPRedCore ds').1.cash σ v t = 0) ∧
      (v = 8 → ∀ i < ds'.length, t = 10 * (i + 1) → m.getD i false = false →
        (thm2PPFPRedCore ds').1.cash σ 8 t = 0) ∧
      (v = 21 → ∀ i < ds'.length, t = 10 * (i + 1) + 5 → m.getD i false = true →
        (thm2PPFPRedCore ds').1.cash σ 21 t = 0)) :
    let I := (thm2PPFPRedCore ds').1
    let bankList : List ℕ := [2, 4, 5, 7, 8, 9, 12, 14, 16, 18, 20, 21, 22, 25, 27, 29]
    ∀ (e : Fin I.debts.length) (t : ℕ),
      I.IsOverdue σ e t →
      I.debts[e].debtor ∈ bankList ∧ I.cash σ I.debts[e].debtor t = 0 := by
  intro I bankList e t ⟨hdl, htT, hunpaid⟩
  set n := ds'.length
  set K := ds'.sum
  set M := 6 * K + 2 * n + 1
  set T := 10 * n + 7
  have hlife : I.lifetime = T := thm2PPFPRedCore_lifetime h2
  rw [hlife] at htT
  have hd_mem : I.debts[e] ∈ I.debts := List.getElem_mem e.2
  have hpb : IDMInstance.paidBy σ e t =
      ∑ τ ∈ Finset.Icc 1 t, (thm2Pay ds' m I.debts[e] τ : ℚ) := by
    dsimp only [IDMInstance.paidBy_eq]
    exact Finset.sum_congr rfl fun τ _ => hσ_eq e τ
  rw [hpb] at hunpaid
  have hred_cash : ∀ u ∈ bankList, u ≠ 8 → u ≠ 21 → I.cash σ u t = 0 := by
    intro u hu h8 h21
    have hlt : u < 32 := (show ∀ x ∈ bankList, x < 32 by decide) u hu
    have hnot : u ∉ ([0, 1, 8, 13, 17, 21, 26, 30, 31] : List ℕ) := by
      simp only [bankList, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl <;> first | exact absurd rfl h8 | exact absurd rfl h21 | decide
    exact (hcash_formula u hlt t htT).2.1 hnot
  have hexact_paid : ∀ (d : Debt),
      (∀ τ, (thm2Pay ds' m d τ : ℚ) = if τ = d.start then (d.amount : ℚ) else 0) →
      1 ≤ d.start → d.start ≤ d.deadline → d.deadline ≤ t →
      ¬ (∑ τ ∈ Finset.Icc 1 t, (thm2Pay ds' m d τ : ℚ)) < (d.amount : ℚ) := by
    intro d hpay hst hsd hdt
    rw [Finset.sum_congr rfl fun τ _ => hpay τ,
      Finset.sum_eq_single d.start (fun _ _ hne => by simp [hne])
        (fun h => absurd (Finset.mem_Icc.mpr ⟨hst, by omega⟩) h)]
    simp
  have hslot_K : ∀ (r : ℕ), r ≤ 7 → ∀ (b : Bool),
      (∑ τ ∈ Finset.Icc 1 T,
        (if (decide (10 ≤ τ ∧ τ ≤ T) && (τ % 10 == r) && (m.getD (τ / 10 - 1) false == b))
          then (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) else 0)) = (K : ℚ) := by
    intro r hr b
    have heq : ∀ τ ∈ Finset.Icc 1 T,
        (if (decide (10 ≤ τ ∧ τ ≤ T) && (τ % 10 == r) && (m.getD (τ / 10 - 1) false == b))
          then (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) else 0) =
        if 10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = r then
          (if m.getD (τ / 10 - 1) false = b then (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) else 0)
        else 0 := by
      intro τ _
      by_cases h1 : 10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = r
      · cases m.getD (τ / 10 - 1) false <;> cases b <;> simp [T, h1]
      · simp only [T, h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ite_eq_right_iff.mpr fun h => absurd ⟨h.1.1.1, h.1.1.2, h.1.2⟩ h1
    rw [Finset.sum_congr rfl heq,
      finset_sum_Icc_slot n r T hr le_rfl (f := fun i =>
        if m.getD i false = b then (2 * ds'.getD i 0 : ℚ) else 0)]
    have hcongr : (∑ i ∈ Finset.range n,
          if 10 * (i + 1) + r ≤ T then
            if m.getD i false = b then (2 * ds'.getD i 0 : ℚ) else 0
          else 0) =
        ∑ i ∈ Finset.range n,
          if m.getD i false = b then (2 * ds'.getD i 0 : ℚ) else 0 :=
      Finset.sum_congr rfl fun i hi => by
        have := Finset.mem_range.mp hi; simp only [show 10 * (i + 1) + r ≤ T by omega, ↓reduceIte]
    rw [hcongr]
    cases b
    · exact hsum_F_eq
    · exact hsum_T_eq
  have hbranch_ov : ∀ (base off : ℕ), (base = 5 ∧ off = 0) ∨ (base = 18 ∧ off = 5) →
      I.debts[e] ∈ thm2BranchDebts ds' base off K M T →
      I.debts[e].debtor ∈ bankList ∧ I.cash σ I.debts[e].debtor t = 0 := by
    intro base off hbo hd
    simp only [thm2BranchDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at hd
    rcases hd with (hr | ⟨i, hi, hi_mem⟩) | (hd | hd)
    · rcases hr with hd | hd | hd | hd | hd | hd | hd | hd | hd <;>
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (rw [hd]; dsimp only; exact ⟨by decide, hred_cash _ (by decide) (by decide) (by decide)⟩)
    · rcases hi_mem with hd | hd | hd | hd | hd | hd | hd | hd | hd <;>
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hd]; dsimp only; exact ⟨by decide, hred_cash _ (by decide) (by decide) (by decide)⟩
      · rw [hd]; dsimp only; exact ⟨by decide, hred_cash _ (by decide) (by decide) (by decide)⟩
      · exfalso; rw [hd] at hdl hunpaid
        exact hexact_paid _ (fun τ => by dsimp only [thm2Pay_eq]; simp only [Nat.cast_ite,
          Nat.cast_zero])
          (by dsimp only; omega) le_rfl hdl hunpaid
      · exfalso; rw [hd] at hdl hunpaid
        exact hexact_paid _ (fun τ => by dsimp only [thm2Pay_eq]; simp only [Nat.cast_ite,
          Nat.cast_zero])
          (by dsimp only; omega) le_rfl hdl hunpaid
      · rw [hd] at hdl hunpaid ⊢; dsimp only
        refine ⟨by decide, ?_⟩
        have hdiv : (10 * (i + 1) + 0) / 10 - 1 = i := by omega
        by_cases hbi : m.getD i false = true
        · exfalso
          have hpay : ∀ τ, (thm2Pay ds' m ⟨8, 9, 1, 10 * (i + 1) + 0, 10 * (i + 1) + 0⟩ τ : ℚ) =
              if τ = 10 * (i + 1) + 0 then 1 else 0 := fun τ => by
            dsimp only [thm2Pay_eq]; rw [hdiv, hbi]
            simp only [↓reduceIte, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          exact hexact_paid _ hpay (by dsimp only; omega) le_rfl hdl hunpaid
        · have hbf : m.getD i false = false := Bool.eq_false_iff.mpr hbi
          by_cases ht1 : 10 * (i + 1) + 1 ≤ t
          · exfalso
            have hpay : ∀ τ,
                (thm2Pay ds' m ⟨8, 9, 1, 10 * (i + 1) + 0, 10 * (i + 1) + 0⟩ τ : ℚ) =
                if τ = 10 * (i + 1) + 1 then 1 else 0 := fun τ => by
              dsimp only [thm2Pay_eq]; rw [hdiv, hbf]
              simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_ite, Nat.cast_one,
                Nat.cast_zero]
            rw [Finset.sum_congr rfl fun τ _ => hpay τ,
              Finset.sum_eq_single (10 * (i + 1) + 1) (fun _ _ hne => by simp [hne])
                (fun h => absurd (Finset.mem_Icc.mpr ⟨by omega, ht1⟩) h)] at hunpaid
            simp at hunpaid
          · have hteq : t = 10 * (i + 1) := by dsimp only at hdl; omega
            exact (hcash_formula 8 (by decide) t htT).2.2.1 rfl i hi hteq hbf
      · rw [hd] at hdl hunpaid ⊢; dsimp only
        refine ⟨by decide, ?_⟩
        have hdiv : (10 * (i + 1) + 5) / 10 - 1 = i := by omega
        by_cases hbi : m.getD i false = false
        · exfalso
          have hpay : ∀ τ, (thm2Pay ds' m ⟨21, 22, 1, 10 * (i + 1) + 5, 10 * (i + 1) + 5⟩ τ : ℚ) =
              if τ = 10 * (i + 1) + 5 then 1 else 0 := fun τ => by
            dsimp only [thm2Pay_eq]; rw [hdiv, hbi]
            simp only [Bool.not_false, ↓reduceIte, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          exact hexact_paid _ hpay (by dsimp only; omega) le_rfl hdl hunpaid
        · have hbt : m.getD i false = true := Bool.eq_true_of_not_eq_false hbi
          by_cases ht1 : 10 * (i + 1) + 6 ≤ t
          · exfalso
            have hpay : ∀ τ,
                (thm2Pay ds' m ⟨21, 22, 1, 10 * (i + 1) + 5, 10 * (i + 1) + 5⟩ τ : ℚ) =
                if τ = 10 * (i + 1) + 6 then 1 else 0 := fun τ => by
              dsimp only [thm2Pay_eq]; rw [hdiv, hbt]
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.cast_ite, Nat.cast_one,
                Nat.cast_zero]
            rw [Finset.sum_congr rfl fun τ _ => hpay τ,
              Finset.sum_eq_single (10 * (i + 1) + 6) (fun _ _ hne => by simp [hne])
                (fun h => absurd (Finset.mem_Icc.mpr ⟨by omega, ht1⟩) h)] at hunpaid
            simp at hunpaid
          · have hteq : t = 10 * (i + 1) + 5 := by dsimp only at hdl; omega
            exact (hcash_formula 21 (by decide) t htT).2.2.2 rfl i hi hteq hbt
      · rw [hd]; dsimp only; exact ⟨by decide, hred_cash _ (by decide) (by decide) (by decide)⟩
      · rw [hd]; dsimp only; exact ⟨by decide, hred_cash _ (by decide) (by decide) (by decide)⟩
      · exfalso; rw [hd] at hdl hunpaid
        exact hexact_paid _ (fun τ => by dsimp only [thm2Pay_eq]; simp only [Nat.cast_ite,
          Nat.cast_zero])
          (by dsimp only; omega) le_rfl hdl hunpaid
      · exfalso; rw [hd] at hdl hunpaid
        exact hexact_paid _ (fun τ => by dsimp only [thm2Pay_eq]; simp only [Nat.cast_ite,
          Nat.cast_zero])
          (by dsimp only; omega) le_rfl hdl hunpaid
      · exfalso; rw [hd] at hdl hunpaid
        exact hexact_paid _ (fun τ => by dsimp only [thm2Pay_eq]; simp only [Nat.cast_ite,
          Nat.cast_zero])
          (by dsimp only; omega) le_rfl hdl hunpaid
      · exfalso; rw [hd] at hdl hunpaid
        exact hexact_paid _ (fun τ => by dsimp only [thm2Pay_eq]; simp only [Nat.cast_ite,
          Nat.cast_zero])
          (by dsimp only; omega) le_rfl hdl hunpaid
      · exfalso; rw [hd] at hdl hunpaid
        exact hexact_paid _ (fun τ => by dsimp only [thm2Pay_eq]; simp only [Nat.cast_ite,
          Nat.cast_zero])
          (by dsimp only; omega) le_rfl hdl hunpaid
      · exfalso; rw [hd] at hdl hunpaid
        exact hexact_paid _ (fun τ => by dsimp only [thm2Pay_eq]; simp only [Nat.cast_ite,
          Nat.cast_zero])
          (by dsimp only; omega) le_rfl hdl hunpaid
      · rw [hd]; dsimp only; exact ⟨by decide, hred_cash _ (by decide) (by decide) (by decide)⟩
      · rw [hd]; dsimp only; exact ⟨by decide, hred_cash _ (by decide) (by decide) (by decide)⟩
      · exfalso; rw [hd] at hdl hunpaid
        exact hexact_paid _ (fun τ => by dsimp only [thm2Pay_eq]; simp only [Nat.cast_ite,
          Nat.cast_zero])
          (by dsimp only; omega) le_rfl hdl hunpaid
      · exfalso; rw [hd] at hdl hunpaid
        exact hexact_paid _ (fun τ => by dsimp only [thm2Pay_eq]; simp only [Nat.cast_ite,
          Nat.cast_zero])
          (by dsimp only; omega) le_rfl hdl hunpaid
    · exfalso
      rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hd] at hdl hunpaid
        have hteq : t = T := by dsimp only at hdl; omega
        subst hteq
        have heq : (∑ τ ∈ Finset.Icc 1 T, (thm2Pay ds' m ⟨8, 14, K, 1, T⟩ τ : ℚ)) = (K : ℚ) := by
          rw [← hslot_K 2 (by omega) true]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
        dsimp only at hunpaid; linarith
      · rw [hd] at hdl hunpaid
        have hteq : t = T := by dsimp only at hdl; omega
        subst hteq
        have heq : (∑ τ ∈ Finset.Icc 1 T, (thm2Pay ds' m ⟨21, 27, K, 1, T⟩ τ : ℚ)) = (K : ℚ) := by
          rw [← hslot_K 7 (by omega) false]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
        dsimp only at hunpaid; linarith
    · exfalso
      rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rw [hd] at hdl hunpaid
        exact hexact_paid _ (fun τ => by dsimp only [thm2Pay_eq]; simp only [Nat.cast_ite,
          Nat.cast_zero])
          (by dsimp only; omega) le_rfl hdl hunpaid
  have hd_mem' : I.debts[e] ∈ (thm2PPFPRedCore ds').1.debts := hd_mem
  simp only [thm2PPFPRedCore_eq, List.mem_append] at hd_mem'
  rcases hd_mem' with ((htr | hti) | hbA) | hbB
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
    rcases htr with hd | hd | hd | hd <;>
      (rw [hd]; dsimp only; exact ⟨by decide, hred_cash _ (by decide) (by decide) (by decide)⟩)
  · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hti
    rcases hti with ⟨i, hi, hi_mem⟩
    rcases hi_mem with hd | hd | hd | hd | hd
    · exfalso; rw [hd] at hdl hunpaid
      have hdiv : (10 * (i + 1)) / 10 - 1 = i := by omega
      by_cases hbi : m.getD i false = true
      · have hpay : ∀ τ,
            (thm2Pay ds' m ⟨0, 2, 2 * ds'.getD i 0, 10 * (i + 1), 10 * (i + 1) + 5⟩ τ : ℚ) =
            if τ = 10 * (i + 1) then ((2 * ds'.getD i 0 : ℕ) : ℚ) else 0 := fun τ => by
          dsimp only [thm2Pay_eq]; rw [hdiv, hbi]
          simp only [↓reduceIte, Nat.cast_ite, Nat.cast_zero]
        exact hexact_paid _ hpay (by dsimp only; omega) (by dsimp only; omega) hdl hunpaid
      · have hbf : m.getD i false = false := Bool.eq_false_iff.mpr hbi
        have hpay : ∀ τ,
            (thm2Pay ds' m ⟨0, 2, 2 * ds'.getD i 0, 10 * (i + 1), 10 * (i + 1) + 5⟩ τ : ℚ) =
            if τ = 10 * (i + 1) + 5 then (2 * ds'.getD i 0 : ℚ) else 0 := fun τ => by
          dsimp only [thm2Pay_eq]; rw [hdiv, hbf]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_ite, Nat.cast_mul, Nat.cast_ofNat,
            Nat.cast_zero]
        have hsum_eq : (∑ τ ∈ Finset.Icc 1 t,
            (thm2Pay ds' m ⟨0, 2, 2 * ds'.getD i 0, 10 * (i + 1), 10 * (i + 1) + 5⟩ τ : ℚ)) =
            (2 * ds'.getD i 0 : ℚ) := by
          rw [Finset.sum_congr rfl fun τ _ => hpay τ,
            Finset.sum_eq_single (10 * (i + 1) + 5) (fun _ _ hne => by simp [hne])
              (fun h => absurd (Finset.mem_Icc.mpr ⟨by omega, by dsimp only at hdl; omega⟩) h)]
          simp
        rw [hsum_eq] at hunpaid
        dsimp only at hunpaid; push_cast at hunpaid; linarith
    · rw [hd]; dsimp only; exact ⟨by decide, hred_cash _ (by decide) (by decide) (by decide)⟩
    · rw [hd]; dsimp only; exact ⟨by decide, hred_cash _ (by decide) (by decide) (by decide)⟩
    · exfalso; rw [hd] at hdl hunpaid
      exact hexact_paid _ (fun τ => by dsimp only [thm2Pay_eq]; simp only [Nat.cast_ite,
        Nat.cast_zero])
        (by dsimp only; omega) le_rfl hdl hunpaid
    · exfalso; rw [hd] at hdl hunpaid
      exact hexact_paid _ (fun τ => by dsimp only [thm2Pay_eq]; simp only [Nat.cast_ite,
        Nat.cast_zero])
        (by dsimp only; omega) le_rfl hdl hunpaid
  · exact hbranch_ov 5 0 (Or.inl ⟨rfl, rfl⟩) hbA
  · exact hbranch_ov 18 5 (Or.inr ⟨rfl, rfl⟩) hbB

/-- **Completeness of Theorem 2 (`thm:bankminconstant`, Claim 4)**:
For both `variant = .PP` and `variant = .FP`, if `ds ∈ EqualCardPartition`, then
`thm2PPFPRed ds ∈ BankruptcyMinimization variant`. -/
theorem thm2PPFPRed_complete {variant : PaymentVariant}
    (hvar : variant = .PP ∨ variant = .FP) (ds : List ℕ) :
    ds ∈ EqualCardPartition → thm2PPFPRed ds ∈ BankruptcyMinimization variant := by
  rw [← normalizeECP_mem_iff ds]
  obtain ⟨h2, hev, hsum_ev, hpos⟩ := normalizeECP_valid ds
  set ds' := normalizeECP ds
  set n := ds'.length
  set h := n / 2
  set K := ds'.sum
  set M := 6 * K + 2 * n + 1
  set T := 10 * n + 7
  set I := (thm2PPFPRedCore ds').1
  rintro ⟨_, _, _, m, hml, hm_cnt, hm_sum⟩
  have hwf : I.IsWellFormed := thm2PPFPRedCore_isWellFormed h2 hpos
  have hlife : I.lifetime = T := thm2PPFPRedCore_lifetime h2
  have hsum_split : maskedSum ds' m true + maskedSum ds' m false = K := by
    have hgen : ∀ (L : List ℕ) (ms : List Bool), ms.length = L.length →
        maskedSum L ms true + maskedSum L ms false = L.sum := by
      intro L; induction L with
      | nil => intro ms hm; cases ms <;> simp [maskedSum_nil_right] at hm ⊢
      | cons a as ih =>
        intro ms hm; cases ms with
        | nil => simp at hm
        | cons c cs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hm
          have := ih cs hm; cases c <;> simp [maskedSum_cons] <;> omega
    exact hgen ds' m hml
  have hsum_T_eq : (∑ i ∈ Finset.range n,
      if m.getD i false = true then (2 * ds'.getD i 0 : ℚ) else 0) = (K : ℚ) := by
    have h1 := maskedSum_eq_finset_sum ds' m hml true
    have h2' : 2 * maskedSum ds' m true = K := by omega
    calc (∑ i ∈ Finset.range n, if m.getD i false = true then (2 * ds'.getD i 0 : ℚ) else 0)
        = 2 * ∑ i ∈ Finset.range n, if m.getD i false = true then (ds'.getD i 0 : ℚ) else 0 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
      _ = 2 * (maskedSum ds' m true : ℚ) := by rw [← h1]
      _ = (K : ℚ) := by exact_mod_cast h2'
  have hsum_F_eq : (∑ i ∈ Finset.range n,
      if m.getD i false = false then (2 * ds'.getD i 0 : ℚ) else 0) = (K : ℚ) := by
    have h1 := maskedSum_eq_finset_sum ds' m hml false
    have h2' : 2 * maskedSum ds' m false = K := by omega
    calc (∑ i ∈ Finset.range n, if m.getD i false = false then (2 * ds'.getD i 0 : ℚ) else 0)
        = 2 * ∑ i ∈ Finset.range n, if m.getD i false = false then (ds'.getD i 0 : ℚ) else 0 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
      _ = 2 * (maskedSum ds' m false : ℚ) := by rw [← h1]
      _ = (K : ℚ) := by exact_mod_cast h2'
  have hcnt_T_eq : (∑ i ∈ Finset.range n, if m.getD i false = true then (1 : ℚ) else 0) =
      (h : ℚ) := by
    have h1 := count_true_eq_finset_sum m true
    rw [hml] at h1; rw [← h1]; exact_mod_cast hm_cnt
  have hcnt_F_eq : (∑ i ∈ Finset.range n, if m.getD i false = false then (1 : ℚ) else 0) =
      (h : ℚ) := by
    have htot_gen : ∀ L : List Bool, L.count true + L.count false = L.length := by
      intro L; induction L with
      | nil => simp
      | cons c cs ih => cases c <;> simp <;> omega
    have htot := htot_gen m
    have h1 := count_true_eq_finset_sum m false
    rw [hml] at h1; rw [← h1]
    have hcf : m.count false = h := by omega
    exact_mod_cast hcf
  -- Define the schedule `σ` via `thm2Pay`.
  let σ : Schedule := fun e t =>
    (thm2Pay ds' m (I.debts.getD e ⟨0, 0, 1, 1, 1⟩) t : ℚ)
  have hσ_eq : ∀ e : Fin I.debts.length, ∀ t, σ e.1 t = (thm2Pay ds' m I.debts[e] t : ℚ) := by
    intro e t; simp only [σ, List.getD_eq_getElem _ _ e.2, Fin.getElem_fin]
  -- Step 1: `MeetsVariant variant σ` (every payment is a natural number!).
  have hmv : I.MeetsVariant variant σ := by
    rcases hvar with rfl | rfl
    · intro e t _ _; exact ⟨thm2Pay ds' m (I.debts.getD e.1 ⟨0, 0, 1, 1, 1⟩) t, rfl⟩
    · intro e t _ _; exact Nat.cast_nonneg _
  -- Step 2: `totalPaid ≤ amount` and `zero_before_start` for every debt `e`.
  have hpay_bounds : ∀ d ∈ I.debts,
      (∀ t, 1 ≤ t → t < d.start → (thm2Pay ds' m d t : ℚ) = 0) ∧
      (∑ τ ∈ Finset.Icc 1 T, (thm2Pay ds' m d τ : ℚ)) ≤ (d.amount : ℚ) := by
    have hred_sum_A : ∀ (r : ℕ), r ≤ 7 → ∀ (b : Bool),
        (∑ τ ∈ Finset.Icc 1 T,
          (if (decide (10 ≤ τ ∧ τ ≤ T) && (τ % 10 == r) && (m.getD (τ / 10 - 1) false == b))
            then 2 * ds'.getD (τ / 10 - 1) 0 else 0 : ℚ)) = (K : ℚ) := by
      intro r hr b
      have heq : ∀ τ ∈ Finset.Icc 1 T,
          (if (decide (10 ≤ τ ∧ τ ≤ T) && (τ % 10 == r) && (m.getD (τ / 10 - 1) false == b))
            then (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) else 0) =
          if 10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = r then
            (if m.getD (τ / 10 - 1) false = b then (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) else 0)
          else 0 := by
        intro τ _
        by_cases h1 : 10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = r
        · cases m.getD (τ / 10 - 1) false <;> cases b <;> simp [T, h1]
        · simp only [T, h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ite_eq_right_iff.mpr fun h => absurd ⟨h.1.1.1, h.1.1.2, h.1.2⟩ h1
      rw [Finset.sum_congr rfl heq,
        finset_sum_Icc_slot n r T hr le_rfl (f := fun i =>
          if m.getD i false = b then (2 * ds'.getD i 0 : ℚ) else 0)]
      have hleT : ∀ i ∈ Finset.range n, 10 * (i + 1) + r ≤ T := by
        intro i hi; have := Finset.mem_range.mp hi; omega
      have hcongr : (∑ i ∈ Finset.range n,
            if 10 * (i + 1) + r ≤ T then
              if m.getD i false = b then (2 * ds'.getD i 0 : ℚ) else 0
            else 0) =
          ∑ i ∈ Finset.range n, if m.getD i false = b then (2 * ds'.getD i 0 : ℚ) else 0 :=
        Finset.sum_congr rfl fun i hi => by simp only [hleT i hi, ↓reduceIte]
      rw [hcongr]
      cases b
      · exact hsum_F_eq
      · exact hsum_T_eq
    have hred_sum_1 : ∀ (r : ℕ), r ≤ 7 → ∀ (b : Bool),
        (∑ τ ∈ Finset.Icc 1 T,
          (if (decide (10 ≤ τ ∧ τ ≤ T) && (τ % 10 == r) && (m.getD (τ / 10 - 1) false == b))
            then (1 : ℚ) else 0)) = (h : ℚ) := by
      intro r hr b
      have heq : ∀ τ ∈ Finset.Icc 1 T,
          (if (decide (10 ≤ τ ∧ τ ≤ T) && (τ % 10 == r) && (m.getD (τ / 10 - 1) false == b))
            then (1 : ℚ) else 0) =
          if 10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = r then
            (if m.getD (τ / 10 - 1) false = b then (1 : ℚ) else 0)
          else 0 := by
        intro τ _
        by_cases h1 : 10 ≤ τ ∧ τ ≤ 10 * n + 7 ∧ τ % 10 = r
        · cases m.getD (τ / 10 - 1) false <;> cases b <;> simp [T, h1]
        · simp only [T, h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ite_eq_right_iff.mpr fun h => absurd ⟨h.1.1.1, h.1.1.2, h.1.2⟩ h1
      rw [Finset.sum_congr rfl heq,
        finset_sum_Icc_slot n r T hr le_rfl (f := fun i =>
          if m.getD i false = b then (1 : ℚ) else 0)]
      have hleT : ∀ i ∈ Finset.range n, 10 * (i + 1) + r ≤ T := by
        intro i hi; have := Finset.mem_range.mp hi; omega
      have hcongr : (∑ i ∈ Finset.range n,
            if 10 * (i + 1) + r ≤ T then if m.getD i false = b then (1 : ℚ) else 0 else 0) =
          ∑ i ∈ Finset.range n, if m.getD i false = b then (1 : ℚ) else 0 :=
        Finset.sum_congr rfl fun i hi => by simp only [hleT i hi, ↓reduceIte]
      rw [hcongr]
      cases b
      · exact hcnt_F_eq
      · exact hcnt_T_eq
    have hK_le_M : (K : ℚ) ≤ (M : ℚ) := by exact_mod_cast (show K ≤ M by omega)
    have h2K_le_M : (2 * K : ℚ) ≤ (M : ℚ) := by exact_mod_cast (show 2 * K ≤ M by omega)
    have hh_le_M : (h : ℚ) ≤ (M : ℚ) := by exact_mod_cast (show h ≤ M by omega)
    have hbranch : ∀ (base off : ℕ), (base = 5 ∧ off = 0) ∨ (base = 18 ∧ off = 5) →
        ∀ d ∈ thm2BranchDebts ds' base off K M T,
          (∀ t, 1 ≤ t → t < d.start → (thm2Pay ds' m d t : ℚ) = 0) ∧
          (∑ τ ∈ Finset.Icc 1 T, (thm2Pay ds' m d τ : ℚ)) ≤ (d.amount : ℚ) := by
      intro base off hbo d hd
      simp only [thm2BranchDebts_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_range] at hd
      rcases hd with (hr | ⟨i, hi, hi_mem⟩) | (rfl | rfl)
      · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun _ ht hlt => by dsimp only at hlt; omega, by simp [thm2Pay_eq]⟩
        · exact ⟨fun _ ht hlt => by dsimp only at hlt; omega, by simp [thm2Pay_eq]⟩
        · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_trans (le_of_eq ?_) hK_le_M⟩
          rw [← hred_sum_A 0 (by omega) false]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
        · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_trans (le_of_eq ?_) hK_le_M⟩
          rw [← hred_sum_A 5 (by omega) true]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
        · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_trans (le_of_eq ?_) hK_le_M⟩
          rw [← hred_sum_A 0 (by omega) true]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
        · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_trans (le_of_eq ?_) hK_le_M⟩
          rw [← hred_sum_A 5 (by omega) false]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
        · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_trans (le_of_eq ?_) hh_le_M⟩
          rw [← hred_sum_1 0 (by omega) true]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
        · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_trans (le_of_eq ?_) hh_le_M⟩
          rw [← hred_sum_1 5 (by omega) false]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
        · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_trans (le_of_eq ?_) hh_le_M⟩
          rw [← hred_sum_1 1 (by omega) true]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
        · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_trans (le_of_eq ?_) hh_le_M⟩
          rw [← hred_sum_1 6 (by omega) false]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
        · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_trans (le_of_eq ?_) hh_le_M⟩
          rw [← hred_sum_1 1 (by omega) false]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
        · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_trans (le_of_eq ?_) hh_le_M⟩
          rw [← hred_sum_1 6 (by omega) true]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
        · exact ⟨fun _ ht hlt => by dsimp only at hlt; omega, by simp [thm2Pay_eq]⟩
        · exact ⟨fun _ ht hlt => by dsimp only at hlt; omega, by simp [thm2Pay_eq]⟩
        · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_trans (le_of_eq ?_) hK_le_M⟩
          rw [← hred_sum_A 2 (by omega) false]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
        · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_trans (le_of_eq ?_) hK_le_M⟩
          rw [← hred_sum_A 7 (by omega) true]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
        · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_trans (le_of_eq ?_) hK_le_M⟩
          rw [← hred_sum_A 2 (by omega) true]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
        · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_trans (le_of_eq ?_) hK_le_M⟩
          rw [← hred_sum_A 7 (by omega) false]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
      · have hstd : ∀ (u v a s : ℕ), 1 ≤ s → s ≤ T →
            (∀ τ, thm2Pay ds' m ⟨u, v, a, s, s⟩ τ = if τ = s then a else 0) →
            (∀ t, 1 ≤ t → t < s → (thm2Pay ds' m ⟨u, v, a, s, s⟩ t : ℚ) = 0) ∧
            (∑ τ ∈ Finset.Icc 1 T, (thm2Pay ds' m ⟨u, v, a, s, s⟩ τ : ℚ)) ≤ (a : ℚ) := by
          intro u v a s hs1 hsT heq
          refine ⟨fun t _ hlt => by rw [heq]; simp [show t ≠ s by omega], le_of_eq ?_⟩
          simp only [heq, Nat.cast_ite, Nat.cast_zero]
          exact sum_Icc_ite_eq T s hs1 hsT (a : ℚ)
        have hch : ∀ (u v s : ℕ) (b : Bool), 1 ≤ s → s + 1 ≤ T →
            (∀ τ, thm2Pay ds' m ⟨u, v, 1, s, s⟩ τ =
              if b then (if τ = s then 1 else 0) else (if τ = s + 1 then 1 else 0)) →
            (∀ t, 1 ≤ t → t < s → (thm2Pay ds' m ⟨u, v, 1, s, s⟩ t : ℚ) = 0) ∧
            (∑ τ ∈ Finset.Icc 1 T, (thm2Pay ds' m ⟨u, v, 1, s, s⟩ τ : ℚ)) ≤ ((1 : ℕ) : ℚ) := by
          intro u v s b hs1 hsT heq
          refine ⟨fun t _ hlt => by rw [heq]; cases b <;> simp [show t ≠ s by omega, show t ≠
            s + 1 by omega],
            le_of_eq ?_⟩
          cases b <;> simp only [heq, ↓reduceIte, Bool.false_eq_true, Nat.cast_ite, Nat.cast_zero]
          · exact sum_Icc_ite_eq T (s + 1) (by omega) hsT ((1 : ℕ) : ℚ)
          · exact sum_Icc_ite_eq T s hs1 (by omega) ((1 : ℕ) : ℚ)
        rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hi_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hstd _ _ _ (10 * (i + 1) + 0) (by omega) (by omega) fun _ => rfl
        · exact hstd _ _ _ (10 * (i + 1) + 0) (by omega) (by omega) fun _ => rfl
        · exact hch _ _ (10 * (i + 1) + 0) (m.getD ((10 * (i + 1) + 0) / 10 - 1) false)
            (by omega) (by omega) fun _ => rfl
        · exact hstd _ _ _ (10 * (i + 1) + 0 + 1) (by omega) (by omega) fun _ => rfl
        · exact hstd _ _ _ (10 * (i + 1) + 0 + 1) (by omega) (by omega) fun _ => rfl
        · exact hstd _ _ _ (10 * (i + 1) + 0 + 1) (by omega) (by omega) fun _ => rfl
        · exact hstd _ _ _ (10 * (i + 1) + 0 + 1) (by omega) (by omega) fun _ => rfl
        · exact hstd _ _ _ (10 * (i + 1) + 0 + 2) (by omega) (by omega) fun _ => rfl
        · exact hstd _ _ _ (10 * (i + 1) + 0 + 2) (by omega) (by omega) fun _ => rfl
        · exact hstd _ _ _ (10 * (i + 1) + 5) (by omega) (by omega) fun _ => rfl
        · exact hstd _ _ _ (10 * (i + 1) + 5) (by omega) (by omega) fun _ => rfl
        · exact hch _ _ (10 * (i + 1) + 5) (!m.getD ((10 * (i + 1) + 5) / 10 - 1) false)
            (by omega) (by omega) fun _ => rfl
        · exact hstd _ _ _ (10 * (i + 1) + 5 + 1) (by omega) (by omega) fun _ => rfl
        · exact hstd _ _ _ (10 * (i + 1) + 5 + 1) (by omega) (by omega) fun _ => rfl
        · exact hstd _ _ _ (10 * (i + 1) + 5 + 1) (by omega) (by omega) fun _ => rfl
        · exact hstd _ _ _ (10 * (i + 1) + 5 + 1) (by omega) (by omega) fun _ => rfl
        · exact hstd _ _ _ (10 * (i + 1) + 5 + 2) (by omega) (by omega) fun _ => rfl
        · exact hstd _ _ _ (10 * (i + 1) + 5 + 2) (by omega) (by omega) fun _ => rfl
      · rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_of_eq ?_⟩
          rw [← hred_sum_A 2 (by omega) true]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
        · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_of_eq ?_⟩
          rw [← hred_sum_A 7 (by omega) false]; apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
      · rcases hbo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨fun t _ hlt => by dsimp only at hlt; simp [thm2Pay_eq, show t ≠ T by omega], by
            simp only [thm2Pay_eq, Nat.cast_ite, Nat.cast_zero]
            rw [sum_Icc_ite_eq T T (by omega) le_rfl]⟩
    intro d hd
    simp only [I, thm2PPFPRedCore_eq, List.mem_append] at hd
    rcases hd with ((htr | hti) | hbA) | hbB
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at htr
      rcases htr with rfl | rfl | rfl | rfl
      · exact ⟨fun _ ht hlt => by dsimp only at hlt; omega,
          by simp only [thm2Pay_eq, Nat.cast_zero, Finset.sum_const_zero]; exact Nat.cast_nonneg _⟩
      · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, ?_⟩
        have h0 := hred_sum_A 0 (by omega) false
        have h5 := hred_sum_A 5 (by omega) true
        have hsplit : (∑ τ ∈ Finset.Icc 1 T, (thm2Pay ds' m ⟨4, 2, M, 1, 1⟩ τ : ℚ)) =
            (∑ τ ∈ Finset.Icc 1 T,
              (if (decide (10 ≤ τ ∧ τ ≤ T) && (τ % 10 == 0) &&
                (m.getD (τ / 10 - 1) false == false))
                then (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) else 0)) +
            (∑ τ ∈ Finset.Icc 1 T,
              (if (decide (10 ≤ τ ∧ τ ≤ T) && (τ % 10 == 5) &&
                (m.getD (τ / 10 - 1) false == true))
                then (2 * ds'.getD (τ / 10 - 1) 0 : ℚ) else 0)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro τ _
          simp only [thm2Pay_eq, n, T]
          by_cases h0' : τ % 10 = 0
          · cases m.getD (τ / 10 - 1) false <;> simp [h0']
          · by_cases h5' : τ % 10 = 5
            · cases m.getD (τ / 10 - 1) false <;> simp [h5']
            · cases m.getD (τ / 10 - 1) false <;> simp [h0', h5']
        rw [hsplit, h0, h5]; linarith
      · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_trans (le_of_eq ?_) hK_le_M⟩
        rw [← hred_sum_A 0 (by omega) true]; apply Finset.sum_congr rfl; intro τ _
        simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
      · refine ⟨fun _ ht hlt => by dsimp only at hlt; omega, le_trans (le_of_eq ?_) hK_le_M⟩
        rw [← hred_sum_A 5 (by omega) false]; apply Finset.sum_congr rfl; intro τ _
        simp only [thm2Pay_eq, n, T]; cases m.getD (τ / 10 - 1) false <;> simp
    · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hti
      rcases hti with ⟨i, hi, hi_mem⟩
      rcases hi_mem with rfl | rfl | rfl | rfl | rfl
      · refine ⟨fun t _ hlt => by
            dsimp only [thm2Pay_eq] at hlt ⊢
            cases m.getD (10 * (i + 1) / 10 - 1) false <;>
              simp [show t ≠ 10 * (i + 1) by omega, show t ≠
                10 * (i + 1) + 5 by omega], le_of_eq ?_⟩
        cases hm : m.getD (10 * (i + 1) / 10 - 1) false <;>
          simp only [thm2Pay_eq, hm, ↓reduceIte, Bool.false_eq_true, Nat.cast_ite, Nat.cast_zero]
        · exact sum_Icc_ite_eq T (10 * (i + 1) + 5) (by omega) (by omega) _
        · exact sum_Icc_ite_eq T (10 * (i + 1)) (by omega) (by omega) _
      · refine ⟨fun t _ hlt => by dsimp only [thm2Pay_eq] at hlt ⊢; simp [show t ≠
        10 * (i + 1) by omega],
          le_of_eq ?_⟩
        simp only [thm2Pay_eq, Nat.cast_ite, Nat.cast_zero]
        exact sum_Icc_ite_eq T (10 * (i + 1)) (by omega) (by omega) _
      · refine ⟨fun t _ hlt => by dsimp only [thm2Pay_eq] at hlt ⊢; simp [show t ≠
        10 * (i + 1) + 5 by omega],
          le_of_eq ?_⟩
        simp only [thm2Pay_eq, Nat.cast_ite, Nat.cast_zero]
        exact sum_Icc_ite_eq T (10 * (i + 1) + 5) (by omega) (by omega) _
      · refine ⟨fun t _ hlt => by dsimp only [thm2Pay_eq] at hlt ⊢; simp [show t ≠
        10 * (i + 1) by omega],
          le_of_eq ?_⟩
        simp only [thm2Pay_eq, Nat.cast_ite, Nat.cast_zero]
        exact sum_Icc_ite_eq T (10 * (i + 1)) (by omega) (by omega) _
      · refine ⟨fun t _ hlt => by dsimp only [thm2Pay_eq] at hlt ⊢; simp [show t ≠
        10 * (i + 1) + 5 by omega],
          le_of_eq ?_⟩
        simp only [thm2Pay_eq, Nat.cast_ite, Nat.cast_zero]
        exact sum_Icc_ite_eq T (10 * (i + 1) + 5) (by omega) (by omega) _
    · exact hbranch 5 0 (Or.inl ⟨rfl, rfl⟩) d hbA
    · exact hbranch 18 5 (Or.inr ⟨rfl, rfl⟩) d hbB
  -- Step 3: Exact net flow `incoming σ v t - outgoing σ v t` for every `v < 32` and `t ∈ [1, T]`.
  have hnet : ∀ v < 32, ∀ t, 1 ≤ t → t ≤ T →
      I.incoming σ v t - I.outgoing σ v t =
        if v = 0 then
          -(if 10 ≤ t ∧ t ≤ T ∧
              ((t % 10 = 0 ∧ m.getD (t / 10 - 1) false = true) ∨
               (t % 10 = 5 ∧ m.getD (t / 10 - 1) false = false))
            then (2 * ds'.getD (t / 10 - 1) 0 : ℚ) else 0)
        else if v = 1 then
          if 10 ≤ t ∧ t ≤ T ∧
              ((t % 10 = 0 ∧ m.getD (t / 10 - 1) false = true) ∨
               (t % 10 = 5 ∧ m.getD (t / 10 - 1) false = false))
            then (1 : ℚ) else 0
        else if v = 8 then
          if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 0 ∧ m.getD (t / 10 - 1) false = true then
            (2 * ds'.getD (t / 10 - 1) 0 : ℚ) - 1
          else if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 1 ∧ m.getD (t / 10 - 1) false = true then 1
          else if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 2 ∧ m.getD (t / 10 - 1) false = true then
            -(2 * ds'.getD (t / 10 - 1) 0 : ℚ)
          else 0
        else if v = 13 then
          if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 1 ∧ m.getD (t / 10 - 1) false = true then (-1 : ℚ) else 0
        else if v = 17 then
          (if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 2 ∧ m.getD (t / 10 - 1) false = true then
            (2 * ds'.getD (t / 10 - 1) 0 : ℚ) else 0) - (if t = T then (K : ℚ) else 0)
        else if v = 21 then
          if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 5 ∧ m.getD (t / 10 - 1) false = false then
            (2 * ds'.getD (t / 10 - 1) 0 : ℚ) - 1
          else if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 6 ∧ m.getD (t / 10 - 1) false = false then 1
          else if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 7 ∧ m.getD (t / 10 - 1) false = false then
            -(2 * ds'.getD (t / 10 - 1) 0 : ℚ)
          else 0
        else if v = 26 then
          if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 6 ∧ m.getD (t / 10 - 1) false = false then (-1 : ℚ) else 0
        else if v = 30 then
          (if 10 ≤ t ∧ t ≤ T ∧ t % 10 = 7 ∧ m.getD (t / 10 - 1) false = false then
            (2 * ds'.getD (t / 10 - 1) 0 : ℚ) else 0) - (if t = T then (K : ℚ) else 0)
        else if v = 31 then
          if t = T then (2 * K : ℚ) else 0
        else 0 := by
    intro v hv t ht1 htT
    have hsum_eq : I.incoming σ v t - I.outgoing σ v t =
        (I.debts.map fun d =>
          ((if d.creditor = v then (thm2Pay ds' m d t : ℚ) else 0) -
           (if d.debtor = v then (thm2Pay ds' m d t : ℚ) else 0))).sum := by
      dsimp only [IDMInstance.incoming_eq, IDMInstance.outgoing_eq]
      rw [← Finset.sum_sub_distrib]
      have hc : (∑ e : Fin I.debts.length,
          ((if I.debts[e].creditor = v then σ e.1 t else 0) -
           (if I.debts[e].debtor = v then σ e.1 t else 0))) =
          ∑ e : Fin I.debts.length,
          ((if I.debts[e].creditor = v then (thm2Pay ds' m I.debts[e] t : ℚ) else 0) -
           (if I.debts[e].debtor = v then (thm2Pay ds' m I.debts[e] t : ℚ) else 0)) := by
        apply Finset.sum_congr rfl; intro e _; rw [hσ_eq]
      rw [hc, fin_debts_sum_eq_list_sum
        (f := fun d =>
          ((if d.creditor = v then (thm2Pay ds' m d t : ℚ) else 0) -
           (if d.debtor = v then (thm2Pay ds' m d t : ℚ) else 0)))]
    rw [hsum_eq]
    exact thm2Pay_net ds' m v hv t htT
  -- Step 4: Non-negative cash for ALL `v < 32` and `t ≤ T`, plus exact `cash = 0` whenever needed.
  have hcash_formula := thm2_cash_formula ds' hpos h2 hev m σ hsum_T_eq hsum_F_eq hcnt_T_eq
    hcnt_F_eq hnet
  -- Step 5: Every overdue debt `(e, t)` has `I.cash σ (I.debts[e].debtor) t = 0` AND belongs to
  -- the 16-node set `bankSet = thm2RedNodes ∪ {8, 21}`!
  let bankList : List ℕ :=
    [2, 4, 5, 7, 8, 9, 12, 14, 16, 18, 20, 21, 22, 25, 27, 29]
  have hoverdue_props : ∀ (e : Fin I.debts.length) (t : ℕ),
      I.IsOverdue σ e t →
      I.debts[e].debtor ∈ bankList ∧ I.cash σ I.debts[e].debtor t = 0 :=
    thm2_overdue_props ds' h2 m σ hsum_T_eq hsum_F_eq hσ_eq hcash_formula
  -- Step 6: Assemble `IsValidSchedule variant σ` and `bankruptcyCount σ ≤ 16`.
  have hvalid : I.IsValidSchedule variant σ := by
    refine ⟨hmv, ?_, ?_, ?_, ?_⟩
    · intro v hv t htT
      rw [hlife] at htT
      exact (hcash_formula v hv t htT).1
    · intro e
      dsimp only [IDMInstance.totalPaid_eq, IDMInstance.paidBy_eq]
      rw [hlife, Finset.sum_congr rfl fun τ _ => hσ_eq e τ]
      exact (hpay_bounds I.debts[e] (List.getElem_mem e.2)).2
    · intro e t ht1 hlt
      rw [hσ_eq]
      exact (hpay_bounds I.debts[e] (List.getElem_mem e.2)).1 t ht1 hlt
    · intro v _ t hwith
      rcases hvar with rfl | rfl
      · rcases hwith with ⟨_, _, e, hdeb, hov, hpos_c⟩
        dsimp only at hpos_c
        change 0 < I.cash σ v t at hpos_c
        have h0 := (hoverdue_props e t hov).2
        rw [hdeb] at h0; linarith
      · rcases hwith with ⟨_, _, e, hdeb, hov, hpos_c⟩
        dsimp only at hpos_c
        change 0 < I.cash σ v t at hpos_c
        have h0 := (hoverdue_props e t hov).2
        rw [hdeb] at h0; linarith
  refine ⟨hwf, σ, hvalid, ?_⟩
  classical
  rw [IDMInstance.bankruptcyCount_eq_card]
  have hsub : (Finset.range I.numNodes).filter (I.IsBankrupt σ) ⊆ bankList.toFinset := by
    intro v hv
    obtain ⟨_, t, e, hdeb, hov⟩ := Finset.mem_filter.mp hv
    have hm := (hoverdue_props e t hov).1
    rw [hdeb] at hm
    exact List.mem_toFinset.mpr hm
  have hcard16 : bankList.toFinset.card = 16 := by decide
  exact (Finset.card_le_card hsub).trans (le_of_eq hcard16)

/-! ### Polynomial-Time Computability of `thm2PPFPRed` -/

private lemma poly_cons_debt {α : Type} {enc : α ↪ List Bool}
    {f : α → Debt} {g : α → List Debt}
    (hf : ComputableInPolyTime f enc encDebt)
    (hg : ComputableInPolyTime g enc (encList encDebt)) :
    ComputableInPolyTime (fun x => f x :: g x) enc (encList encDebt) := by
  have h := (ComputableInPolyTime.cons encDebt).comp (hf.prod hg)
  dsimp only [Function.comp_def] at h
  exact h

theorem computableInPolyTime_thm2PPFPRed :
    ComputableInPolyTime thm2PPFPRed (encList encNat) encIDMBound := by
  have hidNat : ComputableInPolyTime (fun n : ℕ => n) encNat encNat := by fun_prop
  have hmod2 : ComputableInPolyTime (fun n : ℕ => decide (n % 2 = 0)) encNat encBool := by
    have h1 : ComputableInPolyTime (fun n : ℕ => decide ((n &&& 1) = 0)) encNat encBool :=
      (show ComputableInPolyTime (fun m : ℕ => decide (m = 0)) encNat encBool by fun_prop).comp
        (ComputableInPolyTime.binary_and.comp (hidNat.prod (const 1)))
    rwa [show (fun n : ℕ => decide ((n &&& 1) = 0)) = (fun n => decide (n % 2 = 0)) from
      funext fun n => by rw [Nat.and_one_is_mod]] at h1
  have hdiv2 : ComputableInPolyTime (fun n : ℕ => n / 2) encNat encNat := by
    have h1 := ComputableInPolyTime.binary_shiftRight.comp (hidNat.prod (const 1))
    dsimp only [Function.comp_def] at h1
    rwa [show (fun n : ℕ => n >>> 1) = (fun n => n / 2) from
      funext fun n => by simp [Nat.shiftRight_eq_div_pow]] at h1
  have hnorm : ComputableInPolyTime normalizeECP (encList encNat) (encList encNat) := by
    change ComputableInPolyTime (fun ds => normalizeECP ds) (encList encNat) (encList encNat)
    dsimp only [normalizeECP_eq]
    have hlenU : ComputableInPolyTime (fun ds : List ℕ => ds.length) (encList encNat) encUnary :=
      ComputableInPolyTime.length_list encNat
    have hlenB : ComputableInPolyTime (fun ds : List ℕ => ds.length) (encList encNat) encNat :=
      unary_to_binary.comp hlenU
    have hc1 : ComputableInPolyTime (fun ds : List ℕ => decide (2 ≤ ds.length))
        (encList encNat) encBool :=
      (show ComputableInPolyTime (fun n : ℕ => decide (2 ≤ n)) encUnary encBool by
        fun_prop).comp hlenU
    have hc2 : ComputableInPolyTime (fun ds : List ℕ => decide (ds.length % 2 = 0))
        (encList encNat) encBool := hmod2.comp hlenB
    have hc3 : ComputableInPolyTime (fun ds : List ℕ => decide (ds.sum % 2 = 0))
        (encList encNat) encBool := hmod2.comp ComputableInPolyTime.binary_sum
    have hc4 : ComputableInPolyTime (fun ds : List ℕ => ds.all fun d => decide (1 ≤ d))
        (encList encNat) encBool := by
      refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
      exact (show ComputableInPolyTime (fun d : ℕ => decide (1 ≤ d)) encNat encBool by
        fun_prop).comp (snd (encList encNat) encNat)
    have hcond : ComputableInPolyTime
        (fun ds : List ℕ =>
          decide (2 ≤ ds.length) && decide (ds.length % 2 = 0) &&
            decide (ds.sum % 2 = 0) && (ds.all fun d => decide (1 ≤ d)))
        (encList encNat) encBool := by
      have hand := show ComputableInPolyTime (fun r : Bool × Bool => r.1 && r.2)
        (encPair encBool encBool) encBool by fun_prop
      exact hand.comp ((hand.comp ((hand.comp (hc1.prod hc2)).prod hc3)).prod hc4)
    exact ComputableInPolyTime.ite hcond (by fun_prop) (const [1, 3])
  have hcore : ComputableInPolyTime thm2PPFPRedCore (encList encNat) encIDMBound := by
    change ComputableInPolyTime (fun ds => thm2PPFPRedCore ds) (encList encNat) encIDMBound
    dsimp only [thm2PPFPRedCore_eq]
    have hnU : ComputableInPolyTime (fun ds : List ℕ => ds.length) (encList encNat) encUnary :=
      ComputableInPolyTime.length_list encNat
    have hnB : ComputableInPolyTime (fun ds : List ℕ => ds.length) (encList encNat) encNat :=
      unary_to_binary.comp hnU
    have hhB : ComputableInPolyTime (fun ds : List ℕ => ds.length / 2) (encList encNat) encNat :=
      hdiv2.comp hnB
    have hK : ComputableInPolyTime (fun ds : List ℕ => ds.sum) (encList encNat) encNat :=
      ComputableInPolyTime.binary_sum
    have hM : ComputableInPolyTime (fun ds : List ℕ => 6 * ds.sum + 2 * ds.length + 1)
        (encList encNat) encNat :=
      (show ComputableInPolyTime (fun p : ℕ × ℕ => 6 * p.1 + 2 * p.2 + 1)
        (encPair encNat encNat) encNat by fun_prop).comp (hK.prod hnB)
    have hT : ComputableInPolyTime (fun ds : List ℕ => 10 * ds.length + 7)
        (encList encNat) encNat :=
      (show ComputableInPolyTime (fun n : ℕ => 10 * n + 7) encNat encNat by fun_prop).comp hnB
    have hrange : ComputableInPolyTime (fun ds : List ℕ => List.range ds.length)
        (encList encNat) (encList encUnary) :=
      (show ComputableInPolyTime List.range encUnary (encList encUnary) by fun_prop).comp hnU
    have htopRed : ComputableInPolyTime
        (fun ds : List ℕ =>
          let M := 6 * ds.sum + 2 * ds.length + 1
          ([⟨2, 1, M, 1, 1⟩, ⟨4, 2, M, 1, 1⟩, ⟨4, 5, M, 1, 1⟩, ⟨4, 18, M, 1, 1⟩] : List Debt))
        (encList encNat) (encList encDebt) := by
      have d1 := encDebt_mk_polyTime (const 2) (const 1) hM (const 1) (const 1)
      have d2 := encDebt_mk_polyTime (const 4) (const 2) hM (const 1) (const 1)
      have d3 := encDebt_mk_polyTime (const 4) (const 5) hM (const 1) (const 1)
      have d4 := encDebt_mk_polyTime (const 4) (const 18) hM (const 1) (const 1)
      exact poly_cons_debt d1 (poly_cons_debt d2 (poly_cons_debt d3
        (poly_cons_debt d4 (const []))))
    have htopItems : ComputableInPolyTime
        (fun ds : List ℕ => (List.range ds.length).flatMap fun i =>
          let A := 2 * ds.getD i 0
          let tA := 10 * (i + 1)
          let tB := 10 * (i + 1) + 5
          [⟨0, 2, A, tA, tB⟩, ⟨2, 3, A, tA, tA⟩, ⟨2, 3, A, tB, tB⟩,
           ⟨3, 4, A, tA, tA⟩, ⟨3, 4, A, tB, tB⟩])
        (encList encNat) (encList encDebt) := by
      refine ComputableInPolyTime.flatMapWithInput hrange ?_
      have hget : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD p.2 0)
          (encPair (encList encNat) encUnary) encNat := ComputableInPolyTime.listGetD 0
      have hA : ComputableInPolyTime (fun p : List ℕ × ℕ => 2 * p.1.getD p.2 0)
          (encPair (encList encNat) encUnary) encNat :=
        (show ComputableInPolyTime (fun a : ℕ => 2 * a) encNat encNat by fun_prop).comp hget
      have hiB : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2)
          (encPair (encList encNat) encUnary) encNat := unary_to_binary.comp (snd _ _)
      have htA : ComputableInPolyTime (fun p : List ℕ × ℕ => 10 * (p.2 + 1))
          (encPair (encList encNat) encUnary) encNat :=
        (show ComputableInPolyTime (fun i : ℕ => 10 * (i + 1)) encNat encNat by fun_prop).comp hiB
      have htB : ComputableInPolyTime (fun p : List ℕ × ℕ => 10 * (p.2 + 1) + 5)
          (encPair (encList encNat) encUnary) encNat :=
        (show ComputableInPolyTime (fun i : ℕ => 10 * (i + 1) + 5) encNat encNat by
          fun_prop).comp hiB
      have d1 := encDebt_mk_polyTime (const 0) (const 2) hA htA htB
      have d2 := encDebt_mk_polyTime (const 2) (const 3) hA htA htA
      have d3 := encDebt_mk_polyTime (const 2) (const 3) hA htB htB
      have d4 := encDebt_mk_polyTime (const 3) (const 4) hA htA htA
      have d5 := encDebt_mk_polyTime (const 3) (const 4) hA htB htB
      exact poly_cons_debt d1 (poly_cons_debt d2 (poly_cons_debt d3
        (poly_cons_debt d4 (poly_cons_debt d5 (const [])))))
    have hbranch : ∀ (base off : ℕ), ComputableInPolyTime
        (fun ds : List ℕ =>
          thm2BranchDebts ds base off ds.sum (6 * ds.sum + 2 * ds.length + 1) (10 * ds.length + 7))
        (encList encNat) (encList encDebt) := by
      intro base off
      dsimp only [thm2BranchDebts_eq]
      have hred : ComputableInPolyTime
          (fun ds : List ℕ =>
            let M := 6 * ds.sum + 2 * ds.length + 1
            ([⟨base, 1, M, 1, 1⟩, ⟨base + 2, base, M, 1, 1⟩, ⟨base + 2, base + 3, M, 1, 1⟩,
              ⟨base + 4, 1, M, 1, 1⟩, ⟨base + 7, base + 4, M, 1, 1⟩,
              ⟨base + 7, base + 8, M, 1, 1⟩, ⟨base + 9, 1, M, 1, 1⟩,
              ⟨base + 11, base + 9, M, 1, 1⟩, ⟨base + 11, base + 12, M, 1, 1⟩] : List Debt))
          (encList encNat) (encList encDebt) := by
        have r1 := encDebt_mk_polyTime (const base) (const 1) hM (const 1) (const 1)
        have r2 := encDebt_mk_polyTime (const (base + 2)) (const base) hM (const 1) (const 1)
        have r3 := encDebt_mk_polyTime (const (base + 2)) (const (base + 3)) hM (const 1) (const 1)
        have r4 := encDebt_mk_polyTime (const (base + 4)) (const 1) hM (const 1) (const 1)
        have r5 := encDebt_mk_polyTime (const (base + 7)) (const (base + 4)) hM (const 1) (const 1)
        have r6 := encDebt_mk_polyTime (const (base + 7)) (const (base + 8)) hM (const 1) (const 1)
        have r7 := encDebt_mk_polyTime (const (base + 9)) (const 1) hM (const 1) (const 1)
        have r8 := encDebt_mk_polyTime (const (base + 11)) (const (base + 9)) hM (const 1) (const 1)
        have r9 := encDebt_mk_polyTime (const (base + 11)) (const (base + 12)) hM
          (const 1) (const 1)
        exact poly_cons_debt r1 (poly_cons_debt r2 (poly_cons_debt r3 (poly_cons_debt r4
          (poly_cons_debt r5 (poly_cons_debt r6 (poly_cons_debt r7
            (poly_cons_debt r8 (poly_cons_debt r9 (const [])))))))))
      have hitems : ComputableInPolyTime
          (fun ds : List ℕ => (List.range ds.length).flatMap fun i =>
            let A := 2 * ds.getD i 0
            let t0 := 10 * (i + 1) + off
            [⟨base, base + 1, A, t0, t0⟩, ⟨base + 1, base + 2, A, t0, t0⟩,
             ⟨base + 3, base + 4, 1, t0, t0⟩, ⟨base + 4, base + 5, 1, t0 + 1, t0 + 1⟩,
             ⟨base + 5, base + 6, 1, t0 + 1, t0 + 1⟩, ⟨base + 6, base + 7, 1, t0 + 1, t0 + 1⟩,
             ⟨base + 8, base + 3, 1, t0 + 1, t0 + 1⟩, ⟨base + 9, base + 10, A, t0 + 2, t0 + 2⟩,
             ⟨base + 10, base + 11, A, t0 + 2, t0 + 2⟩])
          (encList encNat) (encList encDebt) := by
        refine ComputableInPolyTime.flatMapWithInput hrange ?_
        have hget : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD p.2 0)
            (encPair (encList encNat) encUnary) encNat := ComputableInPolyTime.listGetD 0
        have hA : ComputableInPolyTime (fun p : List ℕ × ℕ => 2 * p.1.getD p.2 0)
            (encPair (encList encNat) encUnary) encNat :=
          (show ComputableInPolyTime (fun a : ℕ => 2 * a) encNat encNat by fun_prop).comp hget
        have hiB : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2)
            (encPair (encList encNat) encUnary) encNat := unary_to_binary.comp (snd _ _)
        have ht0 : ComputableInPolyTime (fun p : List ℕ × ℕ => 10 * (p.2 + 1) + off)
            (encPair (encList encNat) encUnary) encNat :=
          (show ComputableInPolyTime (fun i : ℕ => 10 * (i + 1) + off) encNat encNat by
            fun_prop).comp hiB
        have ht1 : ComputableInPolyTime (fun p : List ℕ × ℕ => 10 * (p.2 + 1) + off + 1)
            (encPair (encList encNat) encUnary) encNat :=
          (show ComputableInPolyTime (fun i : ℕ => i + 1) encNat encNat by fun_prop).comp ht0
        have ht2 : ComputableInPolyTime (fun p : List ℕ × ℕ => 10 * (p.2 + 1) + off + 2)
            (encPair (encList encNat) encUnary) encNat :=
          (show ComputableInPolyTime (fun i : ℕ => i + 2) encNat encNat by fun_prop).comp ht0
        have d1 := encDebt_mk_polyTime (const base) (const (base + 1)) hA ht0 ht0
        have d2 := encDebt_mk_polyTime (const (base + 1)) (const (base + 2)) hA ht0 ht0
        have d3 := encDebt_mk_polyTime (const (base + 3)) (const (base + 4)) (const 1) ht0 ht0
        have d4 := encDebt_mk_polyTime (const (base + 4)) (const (base + 5)) (const 1) ht1 ht1
        have d5 := encDebt_mk_polyTime (const (base + 5)) (const (base + 6)) (const 1) ht1 ht1
        have d6 := encDebt_mk_polyTime (const (base + 6)) (const (base + 7)) (const 1) ht1 ht1
        have d7 := encDebt_mk_polyTime (const (base + 8)) (const (base + 3)) (const 1) ht1 ht1
        have d8 := encDebt_mk_polyTime (const (base + 9)) (const (base + 10)) hA ht2 ht2
        have d9 := encDebt_mk_polyTime (const (base + 10)) (const (base + 11)) hA ht2 ht2
        exact poly_cons_debt d1 (poly_cons_debt d2 (poly_cons_debt d3 (poly_cons_debt d4
          (poly_cons_debt d5 (poly_cons_debt d6 (poly_cons_debt d7
            (poly_cons_debt d8 (poly_cons_debt d9 (const [])))))))))
      have htail : ComputableInPolyTime
          (fun ds : List ℕ =>
            ([⟨base + 3, base + 9, ds.sum, 1, 10 * ds.length + 7⟩,
              ⟨base + 12, 31, ds.sum, 10 * ds.length + 7, 10 * ds.length + 7⟩] : List Debt))
          (encList encNat) (encList encDebt) := by
        have t1 := encDebt_mk_polyTime (const (base + 3)) (const (base + 9)) hK (const 1) hT
        have t2 := encDebt_mk_polyTime (const (base + 12)) (const 31) hK hT hT
        exact poly_cons_debt t1 (poly_cons_debt t2 (const []))
      exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hred hitems) htail
    have hdebts := ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' htopRed htopItems) (hbranch 5 0))
      (hbranch 18 5)
    have hassets : ComputableInPolyTime
        (fun ds : List ℕ =>
          (List.range 32).map fun v =>
            if v = 0 then 2 * ds.sum else if v = 13 ∨ v = 26 then ds.length / 2 else 0)
        (encList encNat) (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput (encA := encNat) (const (List.range 32)) ?_
      have hv0 : ComputableInPolyTime (fun p : List ℕ × ℕ => decide (p.2 = 0))
          (encPair (encList encNat) encNat) encBool :=
        (show ComputableInPolyTime (fun v : ℕ => decide (v = 0)) encNat encBool by
          fun_prop).comp (snd _ _)
      have hv13 : ComputableInPolyTime (fun p : List ℕ × ℕ => decide (p.2 = 13 ∨ p.2 = 26))
          (encPair (encList encNat) encNat) encBool := by
        have hor : ComputableInPolyTime (fun v : ℕ => decide (v = 13 ∨ v = 26)) encNat encBool := by
          have c1 : ComputableInPolyTime (fun v : ℕ => decide (v = 13)) encNat encBool := by
            fun_prop
          have c2 : ComputableInPolyTime (fun v : ℕ => decide (v = 26)) encNat encBool := by
            fun_prop
          have h12 := (show ComputableInPolyTime (fun r : Bool × Bool => r.1 || r.2)
            (encPair encBool encBool) encBool by fun_prop).comp (c1.prod c2)
          dsimp only [Function.comp_def] at h12
          rwa [show (fun v : ℕ => decide (v = 13) || decide (v = 26)) =
              (fun v => decide (v = 13 ∨ v = 26)) from funext fun v => by simp] at h12
        exact hor.comp (snd (encList encNat) encNat)
      have h2K : ComputableInPolyTime (fun p : List ℕ × ℕ => 2 * p.1.sum)
          (encPair (encList encNat) encNat) encNat :=
        (show ComputableInPolyTime (fun x : ℕ => 2 * x) encNat encNat by fun_prop).comp
          (hK.comp (fst _ _))
      have hh' : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.length / 2)
          (encPair (encList encNat) encNat) encNat := hhB.comp (fst _ _)
      have hite := ComputableInPolyTime.ite hv0 h2K
        (ComputableInPolyTime.ite hv13 hh' (const 0))
      rwa [show (fun p : List ℕ × ℕ =>
            if decide (p.2 = 0) = true then 2 * p.1.sum
            else if decide (p.2 = 13 ∨ p.2 = 26) = true then p.1.length / 2 else 0) =
          (fun p => if p.2 = 0 then 2 * p.1.sum
            else if p.2 = 13 ∨ p.2 = 26 then p.1.length / 2 else 0) from
        funext fun p => by simp] at hite
    exact (encIDM_mk_polyTime (const 32) hdebts hassets).prod (const 16)
  exact hcore.comp hnorm

/-! ### Unified Theorem 2 and Joint Non-Vacuity Witnesses -/

/-- **Theorem 2 (`thm:bankminconstant`, `tcs_idm.tex:743-1030`)**:
For each of the AoN, PP, and FP variants, `BankruptcyMinimization` is NP-complete even when
restricted to instances on the fixed 32-node digraph `thm2Digraph` with bankruptcy bound `k = 16`.
In particular, the problem is para-NP-hard parameterized by the number of vertices (and hence by
any parameter bounded by the number of vertices, such as `k` or footprint treewidth). -/
theorem thm2_bankruptcyMinimization_npComplete (variant : PaymentVariant) :
    NPComplete encIDMBound (BankruptcyMinimization variant ∩ {p | Thm2Restriction p}) := by
  cases variant with
  | AoN => exact thm2_bankruptcyMinimization_aon_npComplete
  | PP =>
    refine ⟨thm2_mem_NP .PP,
      equalCardPartition_npHard.trans ⟨thm2PPFPRed, computableInPolyTime_thm2PPFPRed, ?_⟩⟩
    intro ds
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, thm2PPFPRed_restriction ds, and_true]
    exact ⟨thm2PPFPRed_complete (Or.inl rfl) ds, thm2PPFPRed_sound (Or.inl rfl) ds⟩
  | FP =>
    refine ⟨thm2_mem_NP .FP,
      equalCardPartition_npHard.trans ⟨thm2PPFPRed, computableInPolyTime_thm2PPFPRed, ?_⟩⟩
    intro ds
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, thm2PPFPRed_restriction ds, and_true]
    exact ⟨thm2PPFPRed_complete (Or.inr rfl) ds, thm2PPFPRed_sound (Or.inr rfl) ds⟩

/-- Joint non-vacuity yes-instance witness for Theorem 2 (all 3 payment variants). -/
theorem thm2_nonvacuous_yes (variant : PaymentVariant) :
    ∃ p, Thm2Restriction p ∧ p ∈ BankruptcyMinimization variant := by
  have hyes_P : [1, 1] ∈ Partition := by
    rw [mem_Partition_iff_sublist]
    exact ⟨[1], List.Sublist.cons_cons 1 (List.Sublist.cons 1 List.Sublist.slnil), by decide⟩
  have hyes_ECP : [1, 1] ∈ EqualCardPartition :=
    ⟨by decide, by decide, by decide, [true, false], by decide, by decide, by decide⟩
  cases variant with
  | AoN =>
    exact ⟨thm2AoNRed [1, 1], thm2AoNRed_restriction [1, 1],
      (thm2AoNRed_mem_iff [1, 1]).mpr hyes_P⟩
  | PP =>
    exact ⟨thm2PPFPRed [1, 1], thm2PPFPRed_restriction [1, 1],
      thm2PPFPRed_complete (Or.inl rfl) [1, 1] hyes_ECP⟩
  | FP =>
    exact ⟨thm2PPFPRed [1, 1], thm2PPFPRed_restriction [1, 1],
      thm2PPFPRed_complete (Or.inr rfl) [1, 1] hyes_ECP⟩

/-- Joint non-vacuity no-instance witness for Theorem 2 (all 3 payment variants). -/
theorem thm2_nonvacuous_no (variant : PaymentVariant) :
    ∃ p, p.1.IsWellFormed ∧ Thm2Restriction p ∧ p ∉ BankruptcyMinimization variant := by
  have hno_P : [1, 3] ∉ Partition := by
    rw [mem_Partition_iff_sublist]; rintro ⟨s, hs, h2s⟩
    have hsub : s = [] ∨ s = [1] ∨ s = [3] ∨ s = [1, 3] := by
      cases hs with
      | cons _ h1 => cases h1 with
        | cons _ h2 => cases h2; exact Or.inl rfl
        | cons_cons _ h2 => cases h2; exact Or.inr (Or.inr (Or.inl rfl))
      | cons_cons _ h1 => cases h1 with
        | cons _ h2 => cases h2; exact Or.inr (Or.inl rfl)
        | cons_cons _ h2 => cases h2; exact Or.inr (Or.inr (Or.inr rfl))
    rcases hsub with rfl | rfl | rfl | rfl <;> simp at h2s
  have hno_ECP : [1, 3] ∉ EqualCardPartition := by
    rintro ⟨_, _, _, m, hml, hct, hmeq⟩
    rcases m with _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ <;> simp at hml
    cases b1 <;> cases b2 <;> simp [maskedSum_nil_right, maskedSum_cons] at hct hmeq
  cases variant with
  | AoN =>
    exact ⟨thm2AoNRed [1, 3], thm2AoNRed_isWellFormed [1, 3], thm2AoNRed_restriction [1, 3],
      fun h => hno_P ((thm2AoNRed_mem_iff [1, 3]).mp h)⟩
  | PP =>
    exact ⟨thm2PPFPRed [1, 3], thm2PPFPRed_isWellFormed [1, 3], thm2PPFPRed_restriction [1, 3],
      fun h => hno_ECP (thm2PPFPRed_sound (Or.inl rfl) [1, 3] h)⟩
  | FP =>
    exact ⟨thm2PPFPRed [1, 3], thm2PPFPRed_isWellFormed [1, 3], thm2PPFPRed_restriction [1, 3],
      fun h => hno_ECP (thm2PPFPRed_sound (Or.inr rfl) [1, 3] h)⟩

end Papers.arxiv_2403_02198
