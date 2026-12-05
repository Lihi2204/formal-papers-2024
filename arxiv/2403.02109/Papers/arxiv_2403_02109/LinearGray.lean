module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Tułowiecki, Łukasz Czerwiński, Konrad
   Deka, Jan Gwinner, Witold Jarnicki, Adam Szady, "Diagonal operator decomposition on
   restricted topologies via enumeration of quantum state subsets", arXiv:2403.02109v1,
   https://arxiv.org/abs/2403.02109v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Dist
public import Papers.arxiv_2403_02109.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Topology: `V` Circuits, `GRAY_n`, and Linear `SPA_n`

This module formalizes the constructive part of Section 4.2 of arXiv:2403.02109:

- **Definition (`V` circuit, `main.tex:389-400`)** and **Lemma `lem:vij-circuit`
  (`main.tex:414-437`)**: `vCircuit i j`, its length `2 |i - j| - 1`, linear-topology validity,
  and its action summing all wire signatures between `i` and `j` into wire `j`.
- **Recursive `GRAY_n` circuit (`main.tex:439-444`)**, **Lemma `lem:gray-circuit`
  (`main.tex:473-495`)**, and **Lemma (`main.tex:497-513`)**: exact gate count
  `5 · 2ⁿ / 6 - n + (-1)ⁿ / 6 - 1/2`.
- **Theorem `thm:linear-spa-upper-bound` (`main.tex:515-563`)**: explicit `linearSPACircuit n`
  solving SPA on `linearGraph n` with exact gate count
  `(5/3) · 2ⁿ + (6 n² - 60 n - 33 - 7(-1)ⁿ) / 24 = (5/3) · 2ⁿ + O(n²)`.
-/

public section

namespace Papers.arxiv_2403_02109

/-! ### Shifting Circuits onto Contiguous Wire Intervals -/

/-- Embed a `CX` circuit on `m` wires onto wires `[offset, offset + m)` of an `n`-wire register. -/
def shiftWiresCX (n m offset : ℕ) (h : offset + m ≤ n) (Q : CXCircuit m) : CXCircuit n :=
  Q.map fun g =>
    ⟨⟨offset + g.ctrl.1, by omega⟩, ⟨offset + g.targ.1, by omega⟩, by
      intro heq
      apply g.ne
      apply Fin.ext
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega⟩

@[simp]
theorem shiftWiresCX_length (n m offset : ℕ) (h : offset + m ≤ n) (Q : CXCircuit m) :
    (shiftWiresCX n m offset h Q).length = Q.length :=
  List.length_map _

/-- Shifting a linear-topology circuit onto a contiguous subregister preserves linear topology. -/
theorem shiftWiresCX_respects_linear (n m offset : ℕ) (h : offset + m ≤ n) {Q : CXCircuit m}
    (hQ : RespectsTopology (linearGraph m) Q) :
    RespectsTopology (linearGraph n) (shiftWiresCX n m offset h Q) := by
  rw [respectsTopology_iff] at hQ ⊢
  intro g hg
  rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
  have hadj := linearGraph_adj_iff.mp (hQ g' hg')
  rw [linearGraph_adj_iff]
  dsimp only
  omega

/-- Linearity of `shiftWiresCX` acting on an arbitrary initial signature state `init`. -/
theorem applyCXCircuit_shiftWiresCX (n m offset : ℕ) (h : offset + m ≤ n) (Q : CXCircuit m)
    (init : Fin n → Fin n → ZMod 2) (t : ℕ) :
    (∀ k : Fin m,
      applyCXCircuit (shiftWiresCX n m offset h Q) init t ⟨offset + k.1, by omega⟩ =
        ∑ j : Fin m, wireSignature Q t k j • init ⟨offset + j.1, by omega⟩) ∧
    (∀ i : Fin n, i.1 < offset ∨ offset + m ≤ i.1 →
      applyCXCircuit (shiftWiresCX n m offset h Q) init t i = init i) := by
  induction t with
  | zero =>
    refine ⟨fun k => ?_, fun i _ => by simp⟩
    simp only [applyCXCircuit_zero, wireSignature_zero, stdBasis_apply]
    have hsum : ∑ j : Fin m, (if j = k then (1 : ZMod 2) else 0) •
        init ⟨offset + j.1, by omega⟩ = init ⟨offset + k.1, by omega⟩ := by
      have hterm : ∀ j : Fin m,
          (if j = k then (1 : ZMod 2) else 0) • init ⟨offset + j.1, by omega⟩ =
            if j = k then init ⟨offset + k.1, by omega⟩ else 0 := by
        intro j
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
      simp_rw [hterm]
      simp
    exact hsum.symm
  | succ t ih =>
    rcases ih with ⟨ihIn, ihOut⟩
    by_cases ht : t < Q.length
    · have ht' : t < (shiftWiresCX n m offset h Q).length := by simpa using ht
      let g' : CXGate n :=
        ⟨⟨offset + (Q[t]'ht).ctrl.1, by omega⟩, ⟨offset + (Q[t]'ht).targ.1, by omega⟩, by
          intro heq; apply (Q[t]'ht).ne; apply Fin.ext
          have hval := congrArg Fin.val heq; dsimp only at hval; omega⟩
      have hg' : (shiftWiresCX n m offset h Q)[t]'ht' = g' := by simp [shiftWiresCX, g']
      refine ⟨fun k => ?_, fun i hi => ?_⟩
      · rw [applyCXCircuit_succ, wireSignature_succ]
        simp only [ht, ht', ↓reduceDIte, hg']
        by_cases hk : k = (Q[t]'ht).targ
        · subst hk
          have htg : (⟨offset + (Q[t]'ht).targ.1, by omega⟩ : Fin n) = g'.targ := rfl
          simp only [↓reduceIte, htg, applyCXGate_targ]
          rw [← htg, ihIn (Q[t]'ht).targ]
          have hcg : g'.ctrl = ⟨offset + (Q[t]'ht).ctrl.1, by omega⟩ := rfl
          rw [hcg, ihIn (Q[t]'ht).ctrl, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Pi.add_apply, add_smul]
        · have hne : (⟨offset + k.1, by omega⟩ : Fin n) ≠ g'.targ := by
            intro heq; apply hk; apply Fin.ext
            have hval := congrArg Fin.val heq; dsimp only [g'] at hval; omega
          simp only [hk, ↓reduceIte, applyCXGate_of_ne g' _ hne]
          exact ihIn k
      · rw [applyCXCircuit_succ]
        simp only [ht', ↓reduceDIte, hg']
        have hne : i ≠ g'.targ := by
          intro heq
          have hval := congrArg Fin.val heq
          dsimp only [g'] at hval
          omega
        rw [applyCXGate_of_ne g' _ hne, ihOut i hi]
    · have ht' : ¬t < (shiftWiresCX n m offset h Q).length := by simpa using ht
      refine ⟨fun k => ?_, fun i hi => ?_⟩
      · rw [applyCXCircuit_succ, wireSignature_succ]
        simp only [ht, ht', ↓reduceDIte]
        exact ihIn k
      · rw [applyCXCircuit_succ]
        simp only [ht', ↓reduceDIte]
        exact ihOut i hi

/-! ### Definition (`V` circuit) and Lemma `lem:vij-circuit` (`main.tex:389-437`) -/

private theorem eq_of_nat_dist_zero {a b : ℕ} (h : Nat.dist a b = 0) : a = b := by
  unfold Nat.dist at h
  omega

/-- Auxiliary recursive definition of `V(i, j)` parameterized by `d = |i - j|`. -/
def vCircuitAux (n : ℕ) : (d : ℕ) → (i j : Fin n) → d = Nat.dist i.1 j.1 → i ≠ j → CXCircuit n
  | 0, i, j, hd, hne => absurd (Fin.ext (eq_of_nat_dist_zero hd.symm)) hne
  | 1, i, j, _, hne => [⟨i, j, hne⟩]
  | d + 2, i, j, hd, hne =>
    let next : Fin n :=
      if hlt : i.1 < j.1 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
    have hstep : i ≠ next := by
      intro heq
      dsimp only [next] at heq
      split_ifs at heq with hlt
      · simp only [Fin.ext_iff] at heq; omega
      · have : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
        simp only [Fin.ext_iff] at heq; omega
    have hnextNe : next ≠ j := by
      intro heq
      dsimp only [next] at heq
      split_ifs at heq with hlt
      · have hdist : Nat.dist i.1 j.1 = j.1 - i.1 :=
          Nat.dist_eq_sub_of_le (Nat.le_of_lt hlt)
        simp only [Fin.ext_iff] at heq; omega
      · have hji : j.1 < i.1 := by
          have : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
          omega
        have hdist : Nat.dist i.1 j.1 = i.1 - j.1 := by
          rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (Nat.le_of_lt hji)]
        simp only [Fin.ext_iff] at heq; omega
    have hdistNext : d + 1 = Nat.dist next.1 j.1 := by
      by_cases hlt : i.1 < j.1
      · have hnextVal : next.1 = i.1 + 1 := by simp [next, hlt]
        have hdist1 : Nat.dist i.1 j.1 = j.1 - i.1 :=
          Nat.dist_eq_sub_of_le (Nat.le_of_lt hlt)
        have hdist2 : Nat.dist next.1 j.1 = j.1 - next.1 := by
          rw [hnextVal, Nat.dist_eq_sub_of_le (by omega)]
        omega
      · have hji : j.1 < i.1 := by
          have : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
          omega
        have hnextVal : next.1 = i.1 - 1 := by simp [next, hlt]
        have hdist1 : Nat.dist i.1 j.1 = i.1 - j.1 := by
          rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (Nat.le_of_lt hji)]
        have hdist2 : Nat.dist next.1 j.1 = next.1 - j.1 := by
          rw [hnextVal, Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]
        omega
    [⟨i, next, hstep⟩] ++ vCircuitAux n (d + 1) next j hdistNext hnextNe ++ [⟨i, next, hstep⟩]

/-- **Definition (`V` circuit, `main.tex:389-400`)**: linear-topology circuit `V(i, j)` on `n`
wires for `i ≠ j`. -/
def vCircuit {n : ℕ} (i j : Fin n) (hne : i ≠ j) : CXCircuit n :=
  vCircuitAux n (Nat.dist i.1 j.1) i j rfl hne

private theorem vCircuitAux_length (n : ℕ) (d : ℕ) (i j : Fin n) (hd : d = Nat.dist i.1 j.1)
    (hne : i ≠ j) :
    (vCircuitAux n d i j hd hne).length = 2 * d - 1 := by
  induction d generalizing i with
  | zero => exact absurd (Fin.ext (eq_of_nat_dist_zero hd.symm)) hne
  | succ d ih =>
    cases d with
    | zero => simp [vCircuitAux]
    | succ d =>
      simp only [vCircuitAux, List.length_append, List.length_singleton]
      rw [ih]
      omega

/-- Exact gate count of `V(i, j)`: `2 · |i - j| - 1` (`main.tex:401`). -/
theorem vCircuit_length {n : ℕ} (i j : Fin n) (hne : i ≠ j) :
    (vCircuit i j hne).length = 2 * Nat.dist i.1 j.1 - 1 :=
  vCircuitAux_length n (Nat.dist i.1 j.1) i j rfl hne

private theorem vCircuitAux_respects_linear (n : ℕ) (d : ℕ) (i j : Fin n)
    (hd : d = Nat.dist i.1 j.1) (hne : i ≠ j) :
    RespectsTopology (linearGraph n) (vCircuitAux n d i j hd hne) := by
  induction d generalizing i with
  | zero => exact absurd (Fin.ext (eq_of_nat_dist_zero hd.symm)) hne
  | succ d ih =>
    cases d with
    | zero =>
      rw [vCircuitAux, respectsTopology_iff]
      intro g hg
      rw [List.mem_singleton.mp hg, linearGraph_adj_iff]
      dsimp only
      have hdist : Nat.dist i.1 j.1 = 1 := hd.symm
      by_cases hlt : i.1 ≤ j.1
      · rw [Nat.dist_eq_sub_of_le hlt] at hdist; left; omega
      · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)] at hdist; right; omega
    | succ d =>
      rw [vCircuitAux]
      have hstepAdj : (linearGraph n).Adj i
          (if hlt : i.1 < j.1 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩) := by
        rw [linearGraph_adj_iff]
        split_ifs with hlt
        · left; rfl
        · have : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
          right; dsimp only; omega
      exact (RespectsTopology.cons hstepAdj RespectsTopology.nil).append (ih _ _ _)
        |>.append (RespectsTopology.cons hstepAdj RespectsTopology.nil)

/-- Every gate in `vCircuit i j` respects the linear coupling topology. -/
theorem vCircuit_respects_linear {n : ℕ} (i j : Fin n) (hne : i ≠ j) :
    RespectsTopology (linearGraph n) (vCircuit i j hne) :=
  vCircuitAux_respects_linear n (Nat.dist i.1 j.1) i j rfl hne

private theorem vCircuitAux_ctrl_ne_targ (n : ℕ) (d : ℕ) (i j : Fin n)
    (hd : d = Nat.dist i.1 j.1) (hne : i ≠ j) :
    ∀ g ∈ vCircuitAux n d i j hd hne, g.ctrl ≠ j := by
  induction d generalizing i with
  | zero => exact absurd (Fin.ext (eq_of_nat_dist_zero hd.symm)) hne
  | succ d ih =>
    cases d with
    | zero =>
      intro g hg
      rw [vCircuitAux, List.mem_singleton] at hg
      subst hg
      exact hne
    | succ d =>
      intro g hg
      rw [vCircuitAux] at hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with (rfl | hg) | rfl
      · exact hne
      · exact ih _ _ _ g hg
      · exact hne

/-- Wire `j` is never used as a control wire in `vCircuit i j`. -/
theorem vCircuit_ctrl_ne_targ {n : ℕ} (i j : Fin n) (hne : i ≠ j) :
    ∀ g ∈ vCircuit i j hne, g.ctrl ≠ j :=
  vCircuitAux_ctrl_ne_targ n (Nat.dist i.1 j.1) i j rfl hne

private theorem applyCXCircuitFinal_vCircuitAux (n : ℕ) (d : ℕ) (i j : Fin n)
    (hd : d = Nat.dist i.1 j.1) (hne : i ≠ j) (init : Fin n → Fin n → ZMod 2) (k : Fin n) :
    applyCXCircuitFinal init (vCircuitAux n d i j hd hne) k =
      if k = j then ∑ l ∈ Finset.Icc (min i j) (max i j), init l else init k := by
  induction d generalizing i init k with
  | zero => exact absurd (Fin.ext (eq_of_nat_dist_zero hd.symm)) hne
  | succ d ih =>
    cases d with
    | zero =>
      simp only [vCircuitAux, applyCXCircuitFinal_cons, applyCXCircuitFinal_nil]
      have hdist : Nat.dist i.1 j.1 = 1 := hd.symm
      by_cases hk : k = j
      · rcases hk with rfl
        have htg : applyCXGate ⟨i, k, hne⟩ init k = init k + init i :=
          applyCXGate_targ ⟨i, k, hne⟩ init
        simp only [htg, ↓reduceIte]
        have hIcc : Finset.Icc (min i k) (max i k) = {i, k} := by
          ext l
          simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton,
            Fin.le_iff_val_le_val, Fin.ext_iff]
          by_cases hlt : i ≤ k
          · have hsub : k.1 - i.1 = 1 := by
              rw [← Nat.dist_eq_sub_of_le (Fin.le_iff_val_le_val.mp hlt)]; exact hdist
            simp only [min_eq_left hlt, max_eq_right hlt]
            omega
          · have hgt : k ≤ i := le_of_not_ge hlt
            have hsub : i.1 - k.1 = 1 := by
              rw [← Nat.dist_eq_sub_of_le (Fin.le_iff_val_le_val.mp hgt), Nat.dist_comm]
              exact hdist
            simp only [min_eq_right hgt, max_eq_left hgt]
            omega
        rw [hIcc, Finset.sum_pair hne, add_comm]
      · have hne' : k ≠ (⟨i, j, hne⟩ : CXGate n).targ := hk
        rw [applyCXGate_of_ne ⟨i, j, hne⟩ init hne']
        simp only [hk, ↓reduceIte]
    | succ d =>
      rw [vCircuitAux]
      let next : Fin n :=
        if hlt : i.1 < j.1 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
      have hstep : i ≠ next := by
        intro heq; dsimp only [next] at heq
        split_ifs at heq with hlt
        · simp only [Fin.ext_iff] at heq; omega
        · have : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
          simp only [Fin.ext_iff] at heq; omega
      have hnextNe : next ≠ j := by
        intro heq; dsimp only [next] at heq
        split_ifs at heq with hlt
        · have := Nat.dist_eq_sub_of_le (Nat.le_of_lt hlt)
          simp only [Fin.ext_iff] at heq; omega
        · have hji : j.1 < i.1 := by have : i.1 ≠ j.1 := fun h => hne (Fin.ext h); omega
          have := Nat.dist_eq_sub_of_le (Nat.le_of_lt hji); rw [Nat.dist_comm] at hd
          simp only [Fin.ext_iff] at heq; omega
      have hdistNext : d + 1 = Nat.dist next.1 j.1 := by
        by_cases hlt : i.1 < j.1
        · have hnextVal : next.1 = i.1 + 1 := by simp [next, hlt]
          have hdist1 : Nat.dist i.1 j.1 = j.1 - i.1 := Nat.dist_eq_sub_of_le (Nat.le_of_lt hlt)
          have hdist2 : Nat.dist next.1 j.1 = j.1 - next.1 := by
            rw [hnextVal, Nat.dist_eq_sub_of_le (by omega)]
          omega
        · have hji : j.1 < i.1 := by have : i.1 ≠ j.1 := fun h => hne (Fin.ext h); omega
          have hnextVal : next.1 = i.1 - 1 := by simp [next, hlt]
          have hdist1 : Nat.dist i.1 j.1 = i.1 - j.1 := by
            rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (Nat.le_of_lt hji)]
          have hdist2 : Nat.dist next.1 j.1 = next.1 - j.1 := by
            rw [hnextVal, Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]
          omega
      let g : CXGate n := ⟨i, next, hstep⟩
      simp only [applyCXCircuitFinal_append, applyCXCircuitFinal_cons, applyCXCircuitFinal_nil]
      let init₁ := applyCXGate g init
      let init₂ := applyCXCircuitFinal init₁ (vCircuitAux n (d + 1) next j hdistNext hnextNe)
      have hih : ∀ r : Fin n, init₂ r =
          if r = j then ∑ l ∈ Finset.Icc (min next j) (max next j), init₁ l else init₁ r :=
        fun r => ih next hdistNext hnextNe init₁ r
      change applyCXGate g init₂ k = _
      by_cases hk : k = j
      · rcases hk with rfl
        have hjne : k ≠ g.targ := hnextNe.symm
        rw [applyCXGate_of_ne g init₂ hjne, hih k]
        simp only [↓reduceIte]
        have hmemNext : next ∈ Finset.Icc (min next k) (max next k) := by
          simp only [Finset.mem_Icc]; exact ⟨min_le_left _ _, le_max_left _ _⟩
        have hnotMemI : i ∉ Finset.Icc (min next k) (max next k) := by
          simp only [Finset.mem_Icc, Fin.le_iff_val_le_val, not_and_or, not_le]
          dsimp only [next]
          split_ifs with hlt
          · have hmin : (min (⟨i.1 + 1, by omega⟩ : Fin n) k).1 = i.1 + 1 := by
              have : (⟨i.1 + 1, by omega⟩ : Fin n) ≤ k := by
                have := Nat.dist_eq_sub_of_le (Nat.le_of_lt hlt)
                rw [Fin.le_iff_val_le_val]; dsimp only; omega
              simp [min_eq_left this]
            left; omega
          · have hji : k.1 < i.1 := by have : i.1 ≠ k.1 := fun h => hne (Fin.ext h); omega
            have hmax : (max (⟨i.1 - 1, by omega⟩ : Fin n) k).1 = i.1 - 1 := by
              have : k ≤ (⟨i.1 - 1, by omega⟩ : Fin n) := by
                have := Nat.dist_eq_sub_of_le (Nat.le_of_lt hji)
                rw [Nat.dist_comm] at hd; rw [Fin.le_iff_val_le_val]; dsimp only; omega
              simp [max_eq_left this]
            right; omega
        have hIccEq : insert i (Finset.Icc (min next k) (max next k)) =
            Finset.Icc (min i k) (max i k) := by
          ext l
          simp only [Finset.mem_insert, Finset.mem_Icc, Fin.ext_iff, Fin.le_iff_val_le_val]
          dsimp only [next]
          split_ifs with hlt
          · have hdist : k.1 - i.1 = d + 2 := by
              rw [← Nat.dist_eq_sub_of_le (Nat.le_of_lt hlt)]; exact hd.symm
            have hle1 : (⟨i.1 + 1, by omega⟩ : Fin n) ≤ k := by
              rw [Fin.le_iff_val_le_val]; dsimp only; omega
            have hle2 : i ≤ k := Fin.le_iff_val_le_val.mpr (Nat.le_of_lt hlt)
            simp only [min_eq_left hle1, max_eq_right hle1, min_eq_left hle2, max_eq_right hle2]
            omega
          · have hji : k.1 < i.1 := by have : i.1 ≠ k.1 := fun h => hne (Fin.ext h); omega
            have hdist : i.1 - k.1 = d + 2 := by
              rw [← Nat.dist_eq_sub_of_le (Nat.le_of_lt hji), Nat.dist_comm]; exact hd.symm
            have hle1 : k ≤ (⟨i.1 - 1, by omega⟩ : Fin n) := by
              rw [Fin.le_iff_val_le_val]; dsimp only; omega
            have hle2 : k ≤ i := Fin.le_iff_val_le_val.mpr (Nat.le_of_lt hji)
            simp only [min_eq_right hle1, max_eq_left hle1, min_eq_right hle2, max_eq_left hle2]
            omega
        rw [← Finset.add_sum_erase _ _ hmemNext]
        have hrest : ∑ l ∈ (Finset.Icc (min next k) (max next k)).erase next, init₁ l =
            ∑ l ∈ (Finset.Icc (min next k) (max next k)).erase next, init l := by
          refine Finset.sum_congr rfl fun l hl => ?_
          exact applyCXGate_of_ne g init (Finset.mem_erase.mp hl).1
        rw [hrest]
        have hgt : init₁ next = init next + init i := applyCXGate_targ g init
        rw [hgt, ← hIccEq, Finset.sum_insert hnotMemI, ← Finset.add_sum_erase _ _ hmemNext]
        abel
      · simp only [hk, ↓reduceIte]
        by_cases hkn : k = next
        · rcases hkn with rfl
          have htg : next = g.targ := rfl
          rw [htg, applyCXGate_targ g, hih g.targ, hih g.ctrl]
          have h1 : g.targ ≠ j := hnextNe
          have h2 : g.ctrl ≠ j := hne
          simp only [h1, h2, ↓reduceIte]
          have h3 : init₁ g.targ = init g.targ + init g.ctrl := applyCXGate_targ g init
          have h4 : init₁ g.ctrl = init g.ctrl := applyCXGate_of_ne g init g.ne
          rw [h3, h4]
          funext c
          simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
        · have hne' : k ≠ g.targ := hkn
          rw [applyCXGate_of_ne g init₂ hne', hih k]
          simp only [hk, ↓reduceIte]
          exact applyCXGate_of_ne g init hne'

/-- **Lemma `lem:vij-circuit` (`main.tex:414-437`)**:
After applying `V(i, j)` to any initial wire signature configuration `init`, wire `j` holds
`∑_{l between i and j} init l` and every wire `k ≠ j` retains `init k`. -/
theorem applyCXCircuitFinal_vCircuit {n : ℕ} (i j : Fin n) (hne : i ≠ j)
    (init : Fin n → Fin n → ZMod 2) (k : Fin n) :
    applyCXCircuitFinal init (vCircuit i j hne) k =
      if k = j then ∑ l ∈ Finset.Icc (min i j) (max i j), init l else init k :=
  applyCXCircuitFinal_vCircuitAux n (Nat.dist i.1 j.1) i j rfl hne init k

/-! ### Recursive `GRAY_n` Circuit and Lemmas (`main.tex:439-513`) -/

/-- **Recursive `GRAY_n` circuit (`main.tex:439-444`)** on `n ≥ 1` wires in linear topology. -/
def grayCircuit : (n : ℕ) → 1 ≤ n → CXCircuit n
  | 0, hn => absurd hn (by decide)
  | 1, _ => []
  | n + 2, _ =>
    let N := n + 2
    let m : Fin N := ⟨N / 2, by omega⟩
    let prev := grayCircuit (n + 1) (Nat.succ_pos n)
    if hEven : N % 2 = 0 then
      let sub := shiftWiresCX N (n + 1) 1 (by omega) prev
      let hne : (⟨0, by omega⟩ : Fin N) ≠ m := by
        intro h; have h1 : (0 : ℕ) = (n + 2) / 2 := congrArg Fin.val h; omega
      sub ++ vCircuit ⟨0, by omega⟩ m hne ++ sub
    else
      let sub := shiftWiresCX N (n + 1) 0 (by omega) prev
      let hne : (⟨N - 1, by omega⟩ : Fin N) ≠ m := by
        intro h; have h1 : (n + 2) - 1 = (n + 2) / 2 := congrArg Fin.val h
        dsimp only [N] at hEven; omega
      sub ++ vCircuit ⟨N - 1, by omega⟩ m hne ++ sub

/-- Every gate in `GRAY_n` respects the linear coupling topology. -/
theorem grayCircuit_respects_linear (n : ℕ) (hn : 1 ≤ n) :
    RespectsTopology (linearGraph n) (grayCircuit n hn) := by
  match n with
  | 0 => omega
  | 1 => exact RespectsTopology.nil
  | m + 2 =>
    have ih := grayCircuit_respects_linear (m + 1) (Nat.succ_pos m)
    simp only [grayCircuit]
    split_ifs
    · exact ((shiftWiresCX_respects_linear _ _ _ _ ih).append
        (vCircuit_respects_linear _ _ _)).append (shiftWiresCX_respects_linear _ _ _ _ ih)
    · exact ((shiftWiresCX_respects_linear _ _ _ _ ih).append
        (vCircuit_respects_linear _ _ _)).append (shiftWiresCX_respects_linear _ _ _ _ ih)

/-- The middle wire `⌊n/2⌋` is never used as a control wire in `GRAY_n`. -/
theorem grayCircuit_middle_not_ctrl (n : ℕ) (hn : 1 ≤ n) :
    ∀ g ∈ grayCircuit n hn, g.ctrl ≠ ⟨n / 2, by omega⟩ := by
  match n with
  | 0 => omega
  | 1 => intro _ h; exact nomatch h
  | k + 2 =>
    have ih := grayCircuit_middle_not_ctrl (k + 1) (Nat.succ_pos k)
    simp only [grayCircuit]
    split_ifs with heven
    · intro g hg
      simp only [List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
        intro heq
        apply ih g' hg'
        apply Fin.ext
        simp only [Fin.ext_iff] at heq ⊢
        omega
      · exact vCircuit_ctrl_ne_targ _ _ _ g hg
      · rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
        intro heq
        apply ih g' hg'
        apply Fin.ext
        simp only [Fin.ext_iff] at heq ⊢
        omega
    · intro g hg
      simp only [List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
        intro heq
        apply ih g' hg'
        apply Fin.ext
        simp only [Fin.ext_iff] at heq ⊢
        omega
      · exact vCircuit_ctrl_ne_targ _ _ _ g hg
      · rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
        intro heq
        apply ih g' hg'
        apply Fin.ext
        simp only [Fin.ext_iff] at heq ⊢
        omega

private theorem sum_stdBasis_smul {m : ℕ} {V : Type*} [AddCommMonoid V] [Module (ZMod 2) V]
    (r : Fin m) (f : Fin m → V) :
    ∑ j : Fin m, stdBasis m r j • f j = f r := by
  have hterm : ∀ j : Fin m, stdBasis m r j • f j = if j = r then f r else 0 := by
    intro j
    by_cases hj : j = r
    · subst hj; simp
    · simp [hj]
  simp_rw [hterm]
  simp

private theorem mid_coord_one_of_others_stdBasis {N : ℕ} (Q : CXCircuit N) (t : ℕ) (m : Fin N)
    (hOthers : ∀ r : Fin N, r ≠ m → wireSignature Q t r = stdBasis N r) :
    wireSignature Q t m m = 1 := by
  have hli := wireSignature_linearIndependent Q t
  have hne : wireSignature Q t m m ≠ 0 := by
    intro h0
    have hsum : ∑ r : Fin N, (if r = m then (1 : ZMod 2) else wireSignature Q t m r) •
        wireSignature Q t r = 0 := by
      funext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hterm : ∀ r : Fin N,
          (if r = m then (1 : ZMod 2) else wireSignature Q t m r) * wireSignature Q t r c =
          if r = m then wireSignature Q t m c
          else if r = c then wireSignature Q t m c else 0 := by
        intro r
        by_cases hrm : r = m
        · subst hrm; simp
        · simp only [hrm, ↓reduceIte, hOthers r hrm, stdBasis_apply]
          by_cases hcr : c = r
          · subst hcr; simp
          · simp [hcr, Ne.symm hcr]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      simp only [↓reduceIte]
      by_cases hcm : c = m
      · subst hcm
        have hrest : ∑ r ∈ Finset.univ.erase c,
            (if r = c then wireSignature Q t c c
            else if r = c then wireSignature Q t c c else 0) = 0 := by
          apply Finset.sum_eq_zero; intro r hr
          simp [(Finset.mem_erase.mp hr).1]
        rw [hrest, add_zero, h0]
      · have hmemc : c ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hcm, Finset.mem_univ c⟩
        rw [← Finset.add_sum_erase _ _ hmemc]
        have hrest : ∑ r ∈ (Finset.univ.erase m).erase c,
            (if r = m then wireSignature Q t m c
            else if r = c then wireSignature Q t m c else 0) = 0 := by
          apply Finset.sum_eq_zero; intro r hr
          have h1 := (Finset.mem_erase.mp hr).1
          have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [h1, h2]
        simp only [hcm, ↓reduceIte, hrest, add_zero]
        exact zmod2_add_self _
    have h1 := Fintype.linearIndependent_iff.mp hli _ hsum m
    simp at h1
  rcases zmod2_eq_zero_or_one (wireSignature Q t m m) with h0 | h1
  · exact absurd h0 hne
  · exact h1

/-- **Lemma `lem:gray-circuit` (`main.tex:473-495`)**:
For `n ≥ 1` and middle wire `m = ⌊n/2⌋`:
1. `GRAY_n` enumerates every `v ∈ 𝔽₂ⁿ` with `⟨v, e_m⟩ = 1` on wire `m`.
2. After `GRAY_n`, every wire `k ≠ m` retains its initial signature `e_k` (and in particular,
   wire `m` is the unique wire whose final signature satisfies `⟨v, e_m⟩ = 1`). -/
theorem grayCircuit_spec (n : ℕ) (hn : 1 ≤ n) :
    (∀ v : Fin n → ZMod 2, v ⟨n / 2, by omega⟩ = 1 →
      ∃ t ≤ (grayCircuit n hn).length,
        wireSignature (grayCircuit n hn) t ⟨n / 2, by omega⟩ = v) ∧
    (∀ k : Fin n, k ≠ ⟨n / 2, by omega⟩ →
      wireSignature (grayCircuit n hn) (grayCircuit n hn).length k = stdBasis n k) := by
  match n with
  | 0 => omega
  | 1 =>
    refine ⟨fun v hv => ⟨0, le_rfl, ?_⟩, fun k hk => absurd (Subsingleton.elim k ⟨0, by omega⟩) hk⟩
    rw [wireSignature_zero]
    funext i
    fin_cases i
    simpa [stdBasis_apply] using hv.symm
  | k + 2 =>
    have ih := grayCircuit_spec (k + 1) (Nat.succ_pos k)
    let N := k + 2
    let m : Fin N := ⟨N / 2, by omega⟩
    let prev := grayCircuit (k + 1) (Nat.succ_pos k)
    have hne0 : (⟨0, by omega⟩ : Fin N) ≠ m := by
      intro h; have h1 : (0 : ℕ) = (k + 2) / 2 := congrArg Fin.val h; omega
    have hgrayDef : grayCircuit N (by omega) =
        if hEven : N % 2 = 0 then
          let sub := shiftWiresCX N (k + 1) 1 (by omega) prev
          sub ++ vCircuit ⟨0, by omega⟩ m hne0 ++ sub
        else
          let sub := shiftWiresCX N (k + 1) 0 (by omega) prev
          let hneL : (⟨N - 1, by omega⟩ : Fin N) ≠ m := by
            intro h; have h1 : (k + 2) - 1 = (k + 2) / 2 := congrArg Fin.val h
            dsimp only [N] at hEven; omega
          sub ++ vCircuit ⟨N - 1, by omega⟩ m hneL ++ sub := rfl
    rw [hgrayDef]
    by_cases heven : N % 2 = 0
    · simp only [heven, ↓reduceDIte]
      let sub := shiftWiresCX N (k + 1) 1 (by omega) prev
      let vC := vCircuit ⟨0, by omega⟩ m hne0
      let m' : Fin (k + 1) := ⟨(k + 1) / 2, by omega⟩
      have hm' : (⟨1 + m'.1, by omega⟩ : Fin N) = m := by apply Fin.ext; dsimp [m', m, N]; omega
      have hSub1End : ∀ r : Fin N, r ≠ m → wireSignature sub sub.length r = stdBasis N r := by
        intro r hr
        rw [wireSignature_eq_applyCXCircuit]
        by_cases hr0 : r.1 = 0
        · exact (applyCXCircuit_shiftWiresCX N (k + 1) 1 (by omega) prev (stdBasis N)
            sub.length).2 r (Or.inl (by omega))
        · let r' : Fin (k + 1) := ⟨r.1 - 1, by omega⟩
          have hrEq : (⟨1 + r'.1, by omega⟩ : Fin N) = r := by apply Fin.ext; dsimp [r']; omega
          have hr'ne : r' ≠ m' := by
            intro heq; apply hr; apply Fin.ext
            simp only [Fin.ext_iff, m', m, r', N] at hrEq hm' heq ⊢; omega
          rw [← hrEq, (applyCXCircuit_shiftWiresCX N (k + 1) 1 (by omega) prev (stdBasis N)
            sub.length).1 r', show sub.length = prev.length from shiftWiresCX_length _ _ _ _ _,
            ih.2 r' hr'ne, sum_stdBasis_smul, hrEq]
      have hSub1MidCoord : wireSignature sub sub.length m m = 1 :=
        mid_coord_one_of_others_stdBasis sub sub.length m hSub1End
      have hSub1MidZero : wireSignature sub sub.length m ⟨0, by omega⟩ = 0 := by
        rw [wireSignature_eq_applyCXCircuit, ← hm',
          (applyCXCircuit_shiftWiresCX N (k + 1) 1 (by omega) prev (stdBasis N) sub.length).1 m']
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
        apply Finset.sum_eq_zero
        intro j _
        have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1 + j.1, by omega⟩ := by
          intro h; simp only [Fin.ext_iff] at h; omega
        simp only [hne, ↓reduceIte, mul_zero]
      let state2 := wireSignature (sub ++ vC) (sub ++ vC).length
      have hState2Other : ∀ r : Fin N, r ≠ m → state2 r = stdBasis N r := by
        intro r hr
        dsimp only [state2]
        rw [List.length_append, congrFun (wireSignature_append_right sub vC vC.length) r,
          applyCXCircuit_length, applyCXCircuitFinal_vCircuit]
        simp only [hr, ↓reduceIte, hSub1End r hr]
      have hState2Mid0 : state2 m ⟨0, by omega⟩ = 1 := by
        dsimp only [state2]
        rw [List.length_append, congrFun (wireSignature_append_right sub vC vC.length) m,
          applyCXCircuit_length, applyCXCircuitFinal_vCircuit]
        simp only [↓reduceIte]
        have hmin : min (⟨0, by omega⟩ : Fin N) m = ⟨0, by omega⟩ := min_eq_left (Fin.zero_le m)
        have hmax : max (⟨0, by omega⟩ : Fin N) m = m := max_eq_right (Fin.zero_le m)
        rw [hmin, hmax]
        simp only [Finset.sum_apply]
        have hmem0 : (⟨0, by omega⟩ : Fin N) ∈ Finset.Icc ⟨0, by omega⟩ m :=
          Finset.mem_Icc.mpr ⟨le_rfl, Fin.zero_le m⟩
        rw [← Finset.add_sum_erase _ _ hmem0]
        have h0val : wireSignature sub sub.length ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
          rw [hSub1End ⟨0, by omega⟩ hne0]; simp
        have hrest : ∑ l ∈ (Finset.Icc (⟨0, by omega⟩ : Fin N) m).erase ⟨0, by omega⟩,
            wireSignature sub sub.length l ⟨0, by omega⟩ = 0 := by
          apply Finset.sum_eq_zero; intro l hl
          have hl0 : l ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hl).1
          by_cases hlm : l = m
          · subst hlm; exact hSub1MidZero
          · rw [hSub1End l hlm, stdBasis_apply]
            simp only [hl0.symm, ↓reduceIte]
        rw [h0val, hrest, add_zero]
      have hState2MidM : state2 m m = 1 := by
        dsimp only [state2]
        rw [List.length_append, congrFun (wireSignature_append_right sub vC vC.length) m,
          applyCXCircuit_length, applyCXCircuitFinal_vCircuit]
        simp only [↓reduceIte]
        have hmin : min (⟨0, by omega⟩ : Fin N) m = ⟨0, by omega⟩ := min_eq_left (Fin.zero_le m)
        have hmax : max (⟨0, by omega⟩ : Fin N) m = m := max_eq_right (Fin.zero_le m)
        rw [hmin, hmax]
        simp only [Finset.sum_apply]
        have hmemM : m ∈ Finset.Icc (⟨0, by omega⟩ : Fin N) m :=
          Finset.mem_Icc.mpr ⟨Fin.zero_le m, le_rfl⟩
        rw [← Finset.add_sum_erase _ _ hmemM]
        have hrest : ∑ l ∈ (Finset.Icc (⟨0, by omega⟩ : Fin N) m).erase m,
            wireSignature sub sub.length l m = 0 := by
          apply Finset.sum_eq_zero; intro l hl
          have hlm : l ≠ m := (Finset.mem_erase.mp hl).1
          rw [hSub1End l hlm, stdBasis_apply]
          simp only [hlm.symm, ↓reduceIte]
        rw [hSub1MidCoord, hrest, add_zero]
      refine ⟨fun v hv => ?_, fun r hr => ?_⟩
      · by_cases hv0 : v ⟨0, by omega⟩ = 0
        · let v' : Fin (k + 1) → ZMod 2 := fun j => v ⟨1 + j.1, by omega⟩
          have hv'm : v' m' = 1 := by dsimp only [v']; rw [hm']; exact hv
          rcases ih.1 v' hv'm with ⟨t, ht, hwt⟩
          refine ⟨t, by
            simp only [List.length_append, shiftWiresCX_length, prev] at ht ⊢; omega, ?_⟩
          have hle1 : t ≤ (sub ++ vC).length := by
            simp only [List.length_append, sub, shiftWiresCX_length, prev]; omega
          have hle2 : t ≤ sub.length := by simpa [sub, prev] using ht
          rw [congrFun (wireSignature_append_left (sub ++ vC) sub hle1) m,
            congrFun (wireSignature_append_left sub vC hle2) m, wireSignature_eq_applyCXCircuit,
            ← hm', (applyCXCircuit_shiftWiresCX N (k + 1) 1 (by omega) prev (stdBasis N) t).1 m',
            hwt]
          funext c
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
          by_cases hc0 : c.1 = 0
          · have hcEq : c = ⟨0, by omega⟩ := Fin.ext hc0
            rw [hcEq, hv0]
            apply Finset.sum_eq_zero; intro j _
            have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1 + j.1, by omega⟩ := by
              intro h; simp only [Fin.ext_iff] at h; omega
            simp only [hne, ↓reduceIte, mul_zero]
          · let c' : Fin (k + 1) := ⟨c.1 - 1, by omega⟩
            have hcEq : c = ⟨1 + c'.1, by omega⟩ := by apply Fin.ext; dsimp [c']; omega
            have hterm : ∀ j : Fin (k + 1),
                v' j * (if c = ⟨1 + j.1, by omega⟩ then (1 : ZMod 2) else 0) =
                  if j = c' then v' c' else 0 := by
              intro j
              by_cases hj : j = c'
              · subst hj; simp [hcEq]
              · have hne : c ≠ ⟨1 + j.1, by omega⟩ := by
                  intro h; apply hj; apply Fin.ext
                  simp only [Fin.ext_iff, c'] at h ⊢; omega
                simp only [hj, hne, ↓reduceIte, mul_zero]
            simp_rw [hterm]
            simp [v', ← hcEq]
        · have hv01 : v ⟨0, by omega⟩ = 1 := by
            rcases zmod2_eq_zero_or_one (v ⟨0, by omega⟩) with h0 | h1
            · exact absurd h0 hv0
            · exact h1
          let diff : Fin N → ZMod 2 := v + state2 m
          let u : Fin (k + 1) → ZMod 2 :=
            fun j => if j = m' then 1 else diff ⟨1 + j.1, by omega⟩
          have hum : u m' = 1 := by simp [u]
          rcases ih.1 u hum with ⟨t, ht, hwt⟩
          refine ⟨(sub ++ vC).length + t, by
            simp only [List.length_append, sub, vC, shiftWiresCX_length, prev] at ht ⊢; omega, ?_⟩
          rw [congrFun (wireSignature_append_right (sub ++ vC) sub t) m, ← hm',
            (applyCXCircuit_shiftWiresCX N (k + 1) 1 (by omega) prev state2 t).1 m', hwt]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m')]
          simp only [hum, one_smul, hm']
          funext c
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hc0 : c.1 = 0
          · have hcEq : c = ⟨0, by omega⟩ := Fin.ext hc0
            rw [hcEq]
            have hrest : ∑ j ∈ Finset.univ.erase m',
                u j * state2 ⟨1 + j.1, by omega⟩ ⟨0, by omega⟩ = 0 := by
              apply Finset.sum_eq_zero; intro j hj
              have hneM : (⟨1 + j.1, by omega⟩ : Fin N) ≠ m := by
                intro h; apply (Finset.mem_erase.mp hj).1; rw [← hm'] at h
                apply Fin.ext; simp only [Fin.ext_iff] at h; omega
              rw [hState2Other _ hneM, stdBasis_apply]
              have hne0' : (⟨0, by omega⟩ : Fin N) ≠ ⟨1 + j.1, by omega⟩ := by
                intro h; simp only [Fin.ext_iff] at h; omega
              simp only [hne0', ↓reduceIte, mul_zero]
            rw [hrest, add_zero, hState2Mid0, hv01]
          · by_cases hcm : c = m
            · subst hcm
              have hrest : ∑ j ∈ Finset.univ.erase m',
                  u j * state2 ⟨1 + j.1, by omega⟩ m = 0 := by
                apply Finset.sum_eq_zero; intro j hj
                have hneM : (⟨1 + j.1, by omega⟩ : Fin N) ≠ m := by
                  intro h; apply (Finset.mem_erase.mp hj).1; rw [← hm'] at h
                  apply Fin.ext; simp only [Fin.ext_iff] at h; omega
                rw [hState2Other _ hneM, stdBasis_apply]
                simp only [hneM.symm, ↓reduceIte, mul_zero]
              rw [hrest, add_zero, hState2MidM, hv]
            · let c' : Fin (k + 1) := ⟨c.1 - 1, by omega⟩
              have hcEq : c = ⟨1 + c'.1, by omega⟩ := by apply Fin.ext; dsimp [c']; omega
              have hc'ne : c' ≠ m' := by
                intro h; apply hcm; apply Fin.ext
                simp only [Fin.ext_iff, m', m, c', N] at hcEq hm' h ⊢; omega
              have hmemc : c' ∈ Finset.univ.erase m' :=
                Finset.mem_erase.mpr ⟨hc'ne, Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ hmemc]
              have hrest : ∑ j ∈ (Finset.univ.erase m').erase c',
                  u j * state2 ⟨1 + j.1, by omega⟩ c = 0 := by
                apply Finset.sum_eq_zero; intro j hj
                have hjc' : j ≠ c' := (Finset.mem_erase.mp hj).1
                have hjm' : j ≠ m' := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                have hneM : (⟨1 + j.1, by omega⟩ : Fin N) ≠ m := by
                  intro h; apply hjm'; rw [← hm'] at h; apply Fin.ext
                  simp only [Fin.ext_iff] at h; omega
                have hneC : c ≠ ⟨1 + j.1, by omega⟩ := by
                  intro h; apply hjc'; apply Fin.ext
                  simp only [Fin.ext_iff, c'] at h ⊢; omega
                rw [hState2Other _ hneM, stdBasis_apply]
                simp only [hneC, ↓reduceIte, mul_zero]
              rw [hrest, add_zero, ← hcEq, hState2Other c hcm, stdBasis_apply]
              simp only [↓reduceIte, mul_one, u, hc'ne, diff, ← hcEq, Pi.add_apply]
              have hadd : state2 m c + (v c + state2 m c) =
                  (state2 m c + state2 m c) + v c := by ring
              rw [hadd, zmod2_add_self, zero_add]
      · rw [List.length_append,
          congrFun (wireSignature_append_right (sub ++ vC) sub sub.length) r]
        by_cases hr0 : r.1 = 0
        · rw [(applyCXCircuit_shiftWiresCX N (k + 1) 1 (by omega) prev state2 sub.length).2 r
            (Or.inl (by omega)), hState2Other r hr]
        · let r' : Fin (k + 1) := ⟨r.1 - 1, by omega⟩
          have hrEq : (⟨1 + r'.1, by omega⟩ : Fin N) = r := by apply Fin.ext; dsimp [r']; omega
          have hr'ne : r' ≠ m' := by
            intro heq; apply hr; apply Fin.ext
            simp only [Fin.ext_iff, m', m, r', N] at hrEq hm' heq ⊢; omega
          rw [← hrEq, (applyCXCircuit_shiftWiresCX N (k + 1) 1 (by omega) prev state2
            sub.length).1 r', show sub.length = prev.length from shiftWiresCX_length _ _ _ _ _,
            ih.2 r' hr'ne, sum_stdBasis_smul, hrEq, hState2Other r hr]
    · simp only [heven, ↓reduceDIte]
      have hneL : (⟨N - 1, by omega⟩ : Fin N) ≠ m := by
        intro h; have h1 : (k + 2) - 1 = (k + 2) / 2 := congrArg Fin.val h
        dsimp only [N] at heven; omega
      let sub := shiftWiresCX N (k + 1) 0 (by omega) prev
      let vC := vCircuit ⟨N - 1, by omega⟩ m hneL
      let m' : Fin (k + 1) := ⟨(k + 1) / 2, by omega⟩
      have hm' : (⟨0 + m'.1, by omega⟩ : Fin N) = m := by apply Fin.ext; dsimp [m', m, N]; omega
      let lastW : Fin N := ⟨N - 1, by omega⟩
      have hSub1End : ∀ r : Fin N, r ≠ m → wireSignature sub sub.length r = stdBasis N r := by
        intro r hr
        rw [wireSignature_eq_applyCXCircuit]
        by_cases hrLast : r.1 = N - 1
        · exact (applyCXCircuit_shiftWiresCX N (k + 1) 0 (by omega) prev (stdBasis N)
            sub.length).2 r (Or.inr (by omega))
        · let r' : Fin (k + 1) := ⟨r.1, by omega⟩
          have hrEq : (⟨0 + r'.1, by omega⟩ : Fin N) = r := by apply Fin.ext; dsimp [r']; omega
          have hr'ne : r' ≠ m' := by
            intro heq; apply hr; apply Fin.ext
            simp only [Fin.ext_iff, m', m, r', N] at hrEq hm' heq ⊢; omega
          rw [← hrEq, (applyCXCircuit_shiftWiresCX N (k + 1) 0 (by omega) prev (stdBasis N)
            sub.length).1 r', show sub.length = prev.length from shiftWiresCX_length _ _ _ _ _,
            ih.2 r' hr'ne, sum_stdBasis_smul, hrEq]
      have hSub1MidCoord : wireSignature sub sub.length m m = 1 :=
        mid_coord_one_of_others_stdBasis sub sub.length m hSub1End
      have hSub1MidLast : wireSignature sub sub.length m lastW = 0 := by
        rw [wireSignature_eq_applyCXCircuit, ← hm',
          (applyCXCircuit_shiftWiresCX N (k + 1) 0 (by omega) prev (stdBasis N) sub.length).1 m']
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
        apply Finset.sum_eq_zero; intro j _
        have hne : lastW ≠ ⟨0 + j.1, by omega⟩ := by
          intro h; simp only [Fin.ext_iff, lastW, N] at h; omega
        simp only [hne, ↓reduceIte, mul_zero]
      let state2 := wireSignature (sub ++ vC) (sub ++ vC).length
      have hState2Other : ∀ r : Fin N, r ≠ m → state2 r = stdBasis N r := by
        intro r hr
        dsimp only [state2]
        rw [List.length_append, congrFun (wireSignature_append_right sub vC vC.length) r,
          applyCXCircuit_length, applyCXCircuitFinal_vCircuit]
        simp only [hr, ↓reduceIte, hSub1End r hr]
      have hmlast : m ≤ lastW := by rw [Fin.le_iff_val_le_val]; dsimp [m, lastW, N]; omega
      have hState2MidLast : state2 m lastW = 1 := by
        dsimp only [state2]
        rw [List.length_append, congrFun (wireSignature_append_right sub vC vC.length) m,
          applyCXCircuit_length, applyCXCircuitFinal_vCircuit]
        simp only [↓reduceIte]
        rw [min_eq_right hmlast, max_eq_left hmlast]
        simp only [Finset.sum_apply]
        have hmemL : lastW ∈ Finset.Icc m lastW := Finset.mem_Icc.mpr ⟨hmlast, le_rfl⟩
        rw [← Finset.add_sum_erase _ _ hmemL]
        have hLval : wireSignature sub sub.length lastW lastW = 1 := by
          rw [hSub1End lastW hneL]; simp
        have hrest : ∑ l ∈ (Finset.Icc m lastW).erase lastW,
            wireSignature sub sub.length l lastW = 0 := by
          apply Finset.sum_eq_zero; intro l hl
          have hlL : l ≠ lastW := (Finset.mem_erase.mp hl).1
          by_cases hlm : l = m
          · subst hlm; exact hSub1MidLast
          · rw [hSub1End l hlm, stdBasis_apply]
            simp only [hlL.symm, ↓reduceIte]
        rw [hLval, hrest, add_zero]
      have hState2MidM : state2 m m = 1 := by
        dsimp only [state2]
        rw [List.length_append, congrFun (wireSignature_append_right sub vC vC.length) m,
          applyCXCircuit_length, applyCXCircuitFinal_vCircuit]
        simp only [↓reduceIte]
        rw [min_eq_right hmlast, max_eq_left hmlast]
        simp only [Finset.sum_apply]
        have hmemM : m ∈ Finset.Icc m lastW := Finset.mem_Icc.mpr ⟨le_rfl, hmlast⟩
        rw [← Finset.add_sum_erase _ _ hmemM]
        have hrest : ∑ l ∈ (Finset.Icc m lastW).erase m, wireSignature sub sub.length l m = 0 := by
          apply Finset.sum_eq_zero; intro l hl
          have hlm : l ≠ m := (Finset.mem_erase.mp hl).1
          rw [hSub1End l hlm, stdBasis_apply]
          simp only [hlm.symm, ↓reduceIte]
        rw [hSub1MidCoord, hrest, add_zero]
      refine ⟨fun v hv => ?_, fun r hr => ?_⟩
      · by_cases hvL : v lastW = 0
        · let v' : Fin (k + 1) → ZMod 2 := fun j => v ⟨0 + j.1, by omega⟩
          have hv'm : v' m' = 1 := by dsimp only [v']; rw [hm']; exact hv
          rcases ih.1 v' hv'm with ⟨t, ht, hwt⟩
          refine ⟨t, by
            simp only [List.length_append, shiftWiresCX_length, prev] at ht ⊢; omega, ?_⟩
          have hle1 : t ≤ (sub ++ vC).length := by
            simp only [List.length_append, sub, shiftWiresCX_length, prev]; omega
          have hle2 : t ≤ sub.length := by simpa [sub, prev] using ht
          rw [congrFun (wireSignature_append_left (sub ++ vC) sub hle1) m,
            congrFun (wireSignature_append_left sub vC hle2) m, wireSignature_eq_applyCXCircuit,
            ← hm', (applyCXCircuit_shiftWiresCX N (k + 1) 0 (by omega) prev (stdBasis N) t).1 m',
            hwt]
          funext c
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
          by_cases hcL : c.1 = N - 1
          · have hcEq : c = lastW := Fin.ext hcL
            rw [hcEq, hvL]
            apply Finset.sum_eq_zero; intro j _
            have hne : lastW ≠ ⟨0 + j.1, by omega⟩ := by
              intro h; simp only [Fin.ext_iff, lastW, N] at h; omega
            simp only [hne, ↓reduceIte, mul_zero]
          · let c' : Fin (k + 1) := ⟨c.1, by omega⟩
            have hcEq : c = ⟨0 + c'.1, by omega⟩ := by apply Fin.ext; dsimp [c']; omega
            have hterm : ∀ j : Fin (k + 1),
                v' j * (if c = ⟨0 + j.1, by omega⟩ then (1 : ZMod 2) else 0) =
                  if j = c' then v' c' else 0 := by
              intro j
              by_cases hj : j = c'
              · subst hj; simp only [hcEq, ↓reduceIte, mul_one]
              · have hne : c ≠ ⟨0 + j.1, by omega⟩ := by
                  intro h; apply hj; apply Fin.ext
                  simp only [Fin.ext_iff, c'] at h ⊢; omega
                simp only [hj, hne, ↓reduceIte, mul_zero]
            simp_rw [hterm]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, v', ← hcEq]
        · have hvL1 : v lastW = 1 := by
            rcases zmod2_eq_zero_or_one (v lastW) with h0 | h1
            · exact absurd h0 hvL
            · exact h1
          let diff : Fin N → ZMod 2 := v + state2 m
          let u : Fin (k + 1) → ZMod 2 :=
            fun j => if j = m' then 1 else diff ⟨0 + j.1, by omega⟩
          have hum : u m' = 1 := by simp [u]
          rcases ih.1 u hum with ⟨t, ht, hwt⟩
          refine ⟨(sub ++ vC).length + t, by
            simp only [List.length_append, sub, vC, shiftWiresCX_length, prev] at ht ⊢; omega, ?_⟩
          rw [congrFun (wireSignature_append_right (sub ++ vC) sub t) m, ← hm',
            (applyCXCircuit_shiftWiresCX N (k + 1) 0 (by omega) prev state2 t).1 m', hwt]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m')]
          simp only [hum, one_smul, hm']
          funext c
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hcL : c.1 = N - 1
          · have hcEq : c = lastW := Fin.ext hcL
            rw [hcEq]
            have hrest : ∑ j ∈ Finset.univ.erase m',
                u j * state2 ⟨0 + j.1, by omega⟩ lastW = 0 := by
              apply Finset.sum_eq_zero; intro j hj
              have hneM : (⟨0 + j.1, by omega⟩ : Fin N) ≠ m := by
                intro h; apply (Finset.mem_erase.mp hj).1; rw [← hm'] at h
                apply Fin.ext; simp only [Fin.ext_iff] at h; omega
              rw [hState2Other _ hneM, stdBasis_apply]
              have hneL' : lastW ≠ ⟨0 + j.1, by omega⟩ := by
                intro h; simp only [Fin.ext_iff, lastW, N] at h; omega
              simp only [hneL', ↓reduceIte, mul_zero]
            rw [hrest, add_zero, hState2MidLast, hvL1]
          · by_cases hcm : c = m
            · subst hcm
              have hrest : ∑ j ∈ Finset.univ.erase m',
                  u j * state2 ⟨0 + j.1, by omega⟩ m = 0 := by
                apply Finset.sum_eq_zero; intro j hj
                have hneM : (⟨0 + j.1, by omega⟩ : Fin N) ≠ m := by
                  intro h; apply (Finset.mem_erase.mp hj).1; rw [← hm'] at h
                  apply Fin.ext; simp only [Fin.ext_iff] at h; omega
                rw [hState2Other _ hneM, stdBasis_apply]
                simp only [hneM.symm, ↓reduceIte, mul_zero]
              rw [hrest, add_zero, hState2MidM, hv]
            · let c' : Fin (k + 1) := ⟨c.1, by omega⟩
              have hcEq : c = ⟨0 + c'.1, by omega⟩ := by apply Fin.ext; dsimp [c']; omega
              have hc'ne : c' ≠ m' := by
                intro h; apply hcm; apply Fin.ext
                simp only [Fin.ext_iff, m', m, c', N] at hcEq hm' h ⊢; omega
              have hmemc : c' ∈ Finset.univ.erase m' :=
                Finset.mem_erase.mpr ⟨hc'ne, Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ hmemc]
              have hrest : ∑ j ∈ (Finset.univ.erase m').erase c',
                  u j * state2 ⟨0 + j.1, by omega⟩ c = 0 := by
                apply Finset.sum_eq_zero; intro j hj
                have hjc' : j ≠ c' := (Finset.mem_erase.mp hj).1
                have hjm' : j ≠ m' := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                have hneM : (⟨0 + j.1, by omega⟩ : Fin N) ≠ m := by
                  intro h; apply hjm'; rw [← hm'] at h; apply Fin.ext
                  simp only [Fin.ext_iff] at h; omega
                have hneC : c ≠ ⟨0 + j.1, by omega⟩ := by
                  intro h; apply hjc'; apply Fin.ext
                  simp only [Fin.ext_iff, c'] at h ⊢; omega
                rw [hState2Other _ hneM, stdBasis_apply]
                simp only [hneC, ↓reduceIte, mul_zero]
              rw [hrest, add_zero, ← hcEq, hState2Other c hcm, stdBasis_apply]
              simp only [↓reduceIte, mul_one, u, hc'ne, diff, ← hcEq, Pi.add_apply]
              have hadd : state2 m c + (v c + state2 m c) =
                  (state2 m c + state2 m c) + v c := by ring
              rw [hadd, zmod2_add_self, zero_add]
      · rw [List.length_append,
          congrFun (wireSignature_append_right (sub ++ vC) sub sub.length) r]
        by_cases hrL : r.1 = N - 1
        · rw [(applyCXCircuit_shiftWiresCX N (k + 1) 0 (by omega) prev state2 sub.length).2 r
            (Or.inr (by omega)), hState2Other r hr]
        · let r' : Fin (k + 1) := ⟨r.1, by omega⟩
          have hrEq : (⟨0 + r'.1, by omega⟩ : Fin N) = r := by apply Fin.ext; dsimp [r']; omega
          have hr'ne : r' ≠ m' := by
            intro heq; apply hr; apply Fin.ext
            simp only [Fin.ext_iff, m', m, r', N] at hrEq hm' heq ⊢; omega
          rw [← hrEq, (applyCXCircuit_shiftWiresCX N (k + 1) 0 (by omega) prev state2
            sub.length).1 r', show sub.length = prev.length from shiftWiresCX_length _ _ _ _ _,
            ih.2 r' hr'ne, sum_stdBasis_smul, hrEq, hState2Other r hr]

/-- **Lemma (`main.tex:497-513`, integer form)**:
`6 · len(GRAY_n) = 5 · 2ⁿ - 6 n + (-1)ⁿ - 3` for all `n ≥ 1`. -/
theorem grayCircuit_length_int (n : ℕ) (hn : 1 ≤ n) :
    6 * ((grayCircuit n hn).length : ℤ) = 5 * (2 : ℤ) ^ n - 6 * n + (-1 : ℤ) ^ n - 3 := by
  match n with
  | 0 => omega
  | 1 => norm_num [grayCircuit]
  | k + 2 =>
    have ih := grayCircuit_length_int (k + 1) (Nat.succ_pos k)
    simp only [grayCircuit]
    split_ifs with heven
    · simp only [List.length_append, shiftWiresCX_length, vCircuit_length]
      have hdist : Nat.dist 0 ((k + 2) / 2) = (k + 2) / 2 := by simp [Nat.dist]
      have hdiv : 2 * ((k + 2) / 2) = k + 2 := by omega
      have hodd : (-1 : ℤ) ^ (k + 1) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
      have hev : (-1 : ℤ) ^ (k + 2) = 1 := Even.neg_one_pow (Nat.even_iff.mpr heven)
      have hlen : (2 * Nat.dist 0 ((k + 2) / 2) - 1 : ℕ) = k + 1 := by omega
      rw [hlen]
      push_cast at ih ⊢
      rw [hodd] at ih
      rw [hev, pow_succ (2 : ℤ) (k + 1)]
      linarith
    · simp only [List.length_append, shiftWiresCX_length, vCircuit_length]
      have hdist : Nat.dist (k + 2 - 1) ((k + 2) / 2) = (k + 1) / 2 := by
        rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]; omega
      have hlen : (2 * Nat.dist (k + 2 - 1) ((k + 2) / 2) - 1 : ℕ) = k := by omega
      have hevPrev : (-1 : ℤ) ^ (k + 1) = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
      have hoddCur : (-1 : ℤ) ^ (k + 2) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
      rw [hlen]
      push_cast at ih ⊢
      rw [hevPrev] at ih
      rw [hoddCur, pow_succ (2 : ℤ) (k + 1)]
      linarith

/-- **Lemma (`main.tex:497-513`, rational form)**:
`GRAY_n` consists of `5 · 2ⁿ / 6 - n + (-1)ⁿ / 6 - 1/2` `CX` gates. -/
theorem grayCircuit_length_rat (n : ℕ) (hn : 1 ≤ n) :
    ((grayCircuit n hn).length : ℚ) =
      5 * (2 : ℚ) ^ n / 6 - n + (-1 : ℚ) ^ n / 6 - 1 / 2 := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (grayCircuit_length_int n hn)
  push_cast at h
  linarith

/-! ### Theorem `thm:linear-spa-upper-bound`: Linear-Topology `SPA_n` (`main.tex:515-563`) -/

/-- A `SWAP(a, b)` gate decomposed into 3 `CX` gates. -/
def swapCX {n : ℕ} (a b : Fin n) (hne : a ≠ b) : CXCircuit n :=
  [⟨a, b, hne⟩, ⟨b, a, hne.symm⟩, ⟨a, b, hne⟩]

@[simp]
theorem swapCX_length {n : ℕ} (a b : Fin n) (hne : a ≠ b) : (swapCX a b hne).length = 3 := by
  rfl

/-- `swapCX a b` respects the linear topology whenever `a` and `b` are adjacent. -/
theorem swapCX_respects_linear {n : ℕ} (a b : Fin n) (hne : a ≠ b)
    (hadj : (linearGraph n).Adj a b) :
    RespectsTopology (linearGraph n) (swapCX a b hne) :=
  RespectsTopology.cons hadj <|
    RespectsTopology.cons hadj.symm <|
      RespectsTopology.cons hadj RespectsTopology.nil

/-- `swapCX a b` exchanges the signatures on wires `a` and `b` and fixes all other wires. -/
theorem applyCXCircuitFinal_swapCX {n : ℕ} (a b : Fin n) (hne : a ≠ b)
    (init : Fin n → Fin n → ZMod 2) (k : Fin n) :
    applyCXCircuitFinal init (swapCX a b hne) k =
      if k = a then init b else if k = b then init a else init k := by
  simp only [swapCX, applyCXCircuitFinal_cons, applyCXCircuitFinal_nil]
  let s1 := applyCXGate ⟨a, b, hne⟩ init
  let s2 := applyCXGate ⟨b, a, hne.symm⟩ s1
  have hs1a : s1 a = init a := applyCXGate_of_ne ⟨a, b, hne⟩ init hne
  have hs1b : s1 b = init b + init a := applyCXGate_targ ⟨a, b, hne⟩ init
  have hs2a : s2 a = init a + (init b + init a) := by
    dsimp only [s2]; rw [applyCXGate_targ, hs1a, hs1b]
  have hs2b : s2 b = init b + init a := by
    dsimp only [s2]; rw [applyCXGate_of_ne ⟨b, a, hne.symm⟩ s1 hne.symm, hs1b]
  change applyCXGate ⟨a, b, hne⟩ s2 k = _
  by_cases hka : k = a
  · rcases hka with rfl
    rw [applyCXGate_of_ne ⟨k, b, hne⟩ s2 hne, hs2a]
    simp only [↓reduceIte]
    funext c; simp only [Pi.add_apply]
    have h1 : init k c + (init b c + init k c) = (init k c + init k c) + init b c := by ring
    rw [h1, zmod2_add_self, zero_add]
  · by_cases hkb : k = b
    · rcases hkb with rfl
      rw [applyCXGate_targ ⟨a, k, hne⟩ s2, hs2b, hs2a]
      simp only [hka, ↓reduceIte]
      funext c; simp only [Pi.add_apply]
      have h1 : init k c + init a c + (init a c + (init k c + init a c)) =
          (init k c + init k c) + (init a c + init a c) + init a c := by ring
      rw [h1, zmod2_add_self, zmod2_add_self, zero_add, zero_add]
    · rw [applyCXGate_of_ne ⟨a, b, hne⟩ s2 hkb]
      dsimp only [s2, s1]
      rw [applyCXGate_of_ne ⟨b, a, hne.symm⟩ _ hka, applyCXGate_of_ne ⟨a, b, hne⟩ _ hkb]
      simp only [hka, hkb, ↓reduceIte]

/-- Sequence of adjacent `SWAP` gates moving wire `m` up to wire `n - 1`
(Phase 2 of `thm:linear-spa-upper-bound`, `main.tex:526-529`). -/
def bubbleToEnd (n : ℕ) : (m : ℕ) → m < n → CXCircuit n
  | m, hm =>
    if hlt : m + 1 < n then
      let hne : (⟨m, hm⟩ : Fin n) ≠ ⟨m + 1, hlt⟩ := by
        intro h; simp only [Fin.ext_iff] at h; omega
      swapCX ⟨m, hm⟩ ⟨m + 1, hlt⟩ hne ++ bubbleToEnd n (m + 1) hlt
    else []
termination_by m => n - m

/-- `bubbleToEnd n m` uses `3 * (n - 1 - m)` `CX` gates. -/
theorem bubbleToEnd_length (n m : ℕ) (hm : m < n) :
    (bubbleToEnd n m hm).length = 3 * (n - 1 - m) := by
  unfold bubbleToEnd
  split_ifs with hlt
  · simp only [List.length_append, swapCX_length]
    rw [bubbleToEnd_length n (m + 1) hlt]
    omega
  · simp only [List.length_nil]
    omega
termination_by n - m

/-- Every gate in `bubbleToEnd n m` respects the linear coupling topology. -/
theorem bubbleToEnd_respects_linear (n m : ℕ) (hm : m < n) :
    RespectsTopology (linearGraph n) (bubbleToEnd n m hm) := by
  unfold bubbleToEnd
  split_ifs with hlt
  · refine RespectsTopology.append ?_ (bubbleToEnd_respects_linear n (m + 1) hlt)
    exact swapCX_respects_linear _ _ _ (linearGraph_adj_iff.mpr (Or.inl rfl))
  · exact RespectsTopology.nil
termination_by n - m

/-- Action of `bubbleToEnd n m` on wire signatures: rotates wires `m, ..., n - 1` cyclically
so wire `m` moves to wire `n - 1`. -/
theorem applyCXCircuitFinal_bubbleToEnd (n m : ℕ) (hm : m < n)
    (init : Fin n → Fin n → ZMod 2) (k : Fin n) :
    applyCXCircuitFinal init (bubbleToEnd n m hm) k =
      if k.1 < m then init k
      else if hlt : k.1 + 1 < n then init ⟨k.1 + 1, hlt⟩
      else init ⟨m, hm⟩ := by
  unfold bubbleToEnd
  by_cases hlt : m + 1 < n
  · simp only [hlt, ↓reduceDIte]
    rw [applyCXCircuitFinal_append, applyCXCircuitFinal_bubbleToEnd n (m + 1) hlt]
    by_cases hk : k.1 < m
    · have hk' : k.1 < m + 1 := by omega
      simp only [hk, hk', ↓reduceIte, applyCXCircuitFinal_swapCX]
      have hne1 : k ≠ ⟨m, hm⟩ := by intro h; simp only [Fin.ext_iff] at h; omega
      have hne2 : k ≠ ⟨m + 1, hlt⟩ := by intro h; simp only [Fin.ext_iff] at h; omega
      simp only [hne1, hne2, ↓reduceIte]
    · by_cases hkm : k.1 = m
      · have hk1 : k.1 < m + 1 := by omega
        have hklt : k.1 + 1 < n := by omega
        simp only [hk, hk1, hklt, ↓reduceIte, ↓reduceDIte, applyCXCircuitFinal_swapCX]
        have hkeq : k = ⟨m, hm⟩ := Fin.ext hkm
        simp only [hkeq, ↓reduceIte]
      · have hkNotLt : ¬k.1 < m + 1 := by omega
        simp only [hk, hkNotLt, ↓reduceIte]
        by_cases hklt : k.1 + 1 < n
        · simp only [hklt, ↓reduceDIte, applyCXCircuitFinal_swapCX]
          have hne1 : (⟨k.1 + 1, hklt⟩ : Fin n) ≠ ⟨m, hm⟩ := by
            intro h; simp only [Fin.ext_iff] at h; omega
          have hne2 : (⟨k.1 + 1, hklt⟩ : Fin n) ≠ ⟨m + 1, hlt⟩ := by
            intro h; simp only [Fin.ext_iff] at h; omega
          simp only [hne1, hne2, ↓reduceIte]
        · simp only [hklt, ↓reduceDIte, applyCXCircuitFinal_swapCX]
          have hne1 : (⟨m + 1, hlt⟩ : Fin n) ≠ ⟨m, hm⟩ := by
            intro h; simp only [Fin.ext_iff] at h; omega
          simp only [hne1, ↓reduceIte]
  · simp only [hlt, ↓reduceDIte, applyCXCircuitFinal_nil]
    by_cases hk : k.1 < m
    · simp only [hk, ↓reduceIte]
    · have hkm : k.1 = m := by omega
      have hkNotLt : ¬k.1 + 1 < n := by omega
      simp only [hk, hkNotLt, ↓reduceIte, ↓reduceDIte]
      exact congrArg init (Fin.ext hkm)
termination_by n - m

/-- Explicit recursive linear-topology SPA circuit (Theorem `thm:linear-spa-upper-bound`,
`main.tex:523-531`). -/
def linearSPACircuit : (n : ℕ) → 1 ≤ n → CXCircuit n
  | 0, hn => absurd hn (by decide)
  | 1, _ => []
  | n + 2, _ =>
    let N := n + 2
    grayCircuit N (by omega) ++
      bubbleToEnd N (N / 2) (by omega) ++
      shiftWiresCX N (n + 1) 0 (by omega) (linearSPACircuit (n + 1) (Nat.succ_pos n))

/-- `linearSPACircuit n` solves SPA on the linear topology for all `n ≥ 1`. -/
theorem linearSPACircuit_isSPASolution (n : ℕ) (hn : 1 ≤ n) :
    IsSPASolution (linearGraph n) (linearSPACircuit n hn) := by
  match n with
  | 0 => omega
  | 1 =>
    rw [isSPASolution_iff, enumeratesNonzero_iff]
    refine ⟨RespectsTopology.nil, fun v hv => ?_⟩
    refine mem_achievedSignatures_iff.mpr ⟨0, le_rfl, 0, ?_⟩
    rw [wireSignature_zero]
    funext i; fin_cases i
    rcases zmod2_eq_zero_or_one (v 0) with h0 | h1
    · exfalso; apply hv; funext j; fin_cases j; exact h0
    · simp [h1]
  | k + 2 =>
    have ih := isSPASolution_iff.mp (linearSPACircuit_isSPASolution (k + 1) (Nat.succ_pos k))
    let N := k + 2
    let m : Fin N := ⟨N / 2, by omega⟩
    let Q₁ := grayCircuit N (by omega)
    let Q₂ := bubbleToEnd N (N / 2) (by omega)
    let Q₃ := shiftWiresCX N (k + 1) 0 (by omega) (linearSPACircuit (k + 1) (Nat.succ_pos k))
    have hResp : RespectsTopology (linearGraph N) (Q₁ ++ Q₂ ++ Q₃) :=
      ((grayCircuit_respects_linear N (by omega)).append
        (bubbleToEnd_respects_linear N (N / 2) (by omega))).append
        (shiftWiresCX_respects_linear N (k + 1) 0 (by omega) ih.1)
    rw [isSPASolution_iff, enumeratesNonzero_iff]
    refine ⟨hResp, fun v hv => ?_⟩
    by_cases hvm : v m = 1
    · rcases (grayCircuit_spec N (by omega)).1 v hvm with ⟨t, ht, hwt⟩
      refine mem_achievedSignatures_iff.mpr
        ⟨t, by simp only [linearSPACircuit, List.length_append, N] at ht ⊢; omega, m, ?_⟩
      change wireSignature (Q₁ ++ Q₂ ++ Q₃) t m = v
      rw [congrFun (wireSignature_append_left (Q₁ ++ Q₂) Q₃
            (by simp only [List.length_append, Q₁]; omega)) m,
        congrFun (wireSignature_append_left Q₁ Q₂ ht) m, hwt]
    · have hvm0 : v m = 0 := by
        rcases zmod2_eq_zero_or_one (v m) with h0 | h1
        · exact h0
        · exact absurd h1 hvm
      let state2 := wireSignature (Q₁ ++ Q₂) (Q₁ ++ Q₂).length
      have hState2 : ∀ j : Fin (k + 1),
          state2 ⟨0 + j.1, by omega⟩ =
            if j.1 < m.1 then stdBasis N ⟨j.1, by omega⟩
            else stdBasis N ⟨j.1 + 1, by omega⟩ := by
        intro j
        dsimp only [state2]
        rw [List.length_append,
          congrFun (wireSignature_append_right Q₁ Q₂ Q₂.length) ⟨0 + j.1, by omega⟩,
          applyCXCircuit_length, applyCXCircuitFinal_bubbleToEnd]
        have hjlt : (0 + j.1) + 1 < N := by omega
        by_cases hjm : j.1 < m.1
        · have hjm' : 0 + j.1 < N / 2 := by dsimp [m] at hjm; omega
          simp only [hjm, hjm', ↓reduceIte]
          have hneM : (⟨0 + j.1, by omega⟩ : Fin N) ≠ m := by
            intro h; simp only [Fin.ext_iff, m] at h; omega
          rw [(grayCircuit_spec N (by omega)).2 _ hneM]
          congr 1; apply Fin.ext; dsimp only; omega
        · have hjm' : ¬(0 + j.1 < N / 2) := by dsimp [m] at hjm; omega
          simp only [hjm, hjm', hjlt, ↓reduceIte, ↓reduceDIte]
          have hneM : (⟨0 + j.1 + 1, hjlt⟩ : Fin N) ≠ m := by
            intro h; simp only [Fin.ext_iff, m] at h; omega
          rw [(grayCircuit_spec N (by omega)).2 _ hneM]
          congr 1; apply Fin.ext; dsimp only; omega
      let u : Fin (k + 1) → ZMod 2 := fun j =>
        if j.1 < m.1 then v ⟨j.1, by omega⟩ else v ⟨j.1 + 1, by omega⟩
      have huNe : u ≠ 0 := by
        intro h0
        apply hv
        funext i
        by_cases him : i.1 < m.1
        · have := congrFun h0 ⟨i.1, by omega⟩
          simpa [u, him] using this
        · by_cases hiEq : i = m
          · subst hiEq; exact hvm0
          · have hgt : m.1 < i.1 := by
              have : i.1 ≠ m.1 := fun h => hiEq (Fin.ext h)
              omega
            have := congrFun h0 ⟨i.1 - 1, by omega⟩
            have hnot : ¬(i.1 - 1 < m.1) := by omega
            have hi1 : (⟨i.1 - 1 + 1, by omega⟩ : Fin N) = i := by apply Fin.ext; dsimp only; omega
            simpa [u, hnot, hi1] using this
      rcases mem_achievedSignatures_iff.mp (enumeratesNonzero_iff.mp ih.2 u huNe) with
        ⟨t, ht, wire, hwire⟩
      refine mem_achievedSignatures_iff.mpr ⟨(Q₁ ++ Q₂).length + t, by
        change (Q₁ ++ Q₂).length + t ≤ (Q₁ ++ Q₂ ++ Q₃).length
        simp only [List.length_append, Q₃, shiftWiresCX_length]; omega, ⟨0 + wire.1, by omega⟩, ?_⟩
      change wireSignature (Q₁ ++ Q₂ ++ Q₃) ((Q₁ ++ Q₂).length + t) ⟨0 + wire.1, by omega⟩ = v
      rw [congrFun (wireSignature_append_right (Q₁ ++ Q₂) Q₃ t) ⟨0 + wire.1, by omega⟩,
        (applyCXCircuit_shiftWiresCX N (k + 1) 0 (by omega) _ state2 t).1 wire, hwire]
      funext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hState2,
        apply_ite (fun f : Fin N → ZMod 2 => f c)]
      by_cases hcm : c = m
      · subst hcm
        rw [hvm0]
        apply Finset.sum_eq_zero; intro j _
        by_cases hjm : j.1 < m.1
        · simp only [hjm, ↓reduceIte]
          have hne : m ≠ ⟨j.1, by omega⟩ := by
            intro h
            have h1 : (k + 2) / 2 = j.1 := congrArg Fin.val h
            have h2 : j.1 < (k + 2) / 2 := hjm
            omega
          simp only [stdBasis_apply, hne, ↓reduceIte, mul_zero]
        · simp only [hjm, ↓reduceIte]
          have hne : m ≠ ⟨j.1 + 1, by omega⟩ := by
            intro h
            have h1 : (k + 2) / 2 = j.1 + 1 := congrArg Fin.val h
            have h2 : ¬j.1 < (k + 2) / 2 := hjm
            omega
          simp only [stdBasis_apply, hne, ↓reduceIte, mul_zero]
      · by_cases hclt : c.1 < m.1
        · let c' : Fin (k + 1) := ⟨c.1, by omega⟩
          have hterm : ∀ j : Fin (k + 1),
              u j * (if j.1 < m.1 then stdBasis N ⟨j.1, by omega⟩ c
                else stdBasis N ⟨j.1 + 1, by omega⟩ c) =
                if j = c' then v c else 0 := by
            intro j
            by_cases hj : j = c'
            · subst hj
              have hc'lt : c'.1 < m.1 := hclt
              have hc'eq : (⟨c'.1, by omega⟩ : Fin N) = c := Fin.ext rfl
              simp only [hc'lt, ↓reduceIte, stdBasis_apply, hc'eq, mul_one, u]
            · by_cases hjm : j.1 < m.1
              · have hne : c ≠ ⟨j.1, by omega⟩ := by
                  intro h; apply hj; apply Fin.ext; exact (congrArg Fin.val h).symm
                simp only [hjm, ↓reduceIte, stdBasis_apply, hj, hne, mul_zero]
              · have hne : c ≠ ⟨j.1 + 1, by omega⟩ := by
                  intro h; simp only [Fin.ext_iff] at h; omega
                simp only [hjm, ↓reduceIte, stdBasis_apply, hj, hne, mul_zero]
          simp_rw [hterm]
          simp
        · have hcgt : m.1 < c.1 := by
            have : c.1 ≠ m.1 := fun h => hcm (Fin.ext h)
            omega
          let c' : Fin (k + 1) := ⟨c.1 - 1, by omega⟩
          have hterm : ∀ j : Fin (k + 1),
              u j * (if j.1 < m.1 then stdBasis N ⟨j.1, by omega⟩ c
                else stdBasis N ⟨j.1 + 1, by omega⟩ c) =
                if j = c' then v c else 0 := by
            intro j
            by_cases hj : j = c'
            · subst hj
              have hnot : ¬c'.1 < m.1 := by dsimp [c']; omega
              have hc'eq : (⟨c'.1 + 1, by omega⟩ : Fin N) = c := by
                apply Fin.ext; dsimp [c']; omega
              simp only [hnot, ↓reduceIte, stdBasis_apply, hc'eq, mul_one, u]
            · by_cases hjm : j.1 < m.1
              · have hne : c ≠ ⟨j.1, by omega⟩ := by
                  intro h; simp only [Fin.ext_iff] at h; omega
                simp only [hjm, ↓reduceIte, stdBasis_apply, hj, hne, mul_zero]
              · have hne : c ≠ ⟨j.1 + 1, by omega⟩ := by
                  intro h; apply hj; apply Fin.ext
                  simp only [Fin.ext_iff, c'] at h ⊢; omega
                simp only [hjm, ↓reduceIte, stdBasis_apply, hj, hne, mul_zero]
          simp_rw [hterm]
          simp

/-- **Theorem `thm:linear-spa-upper-bound` (exact gate count, `main.tex:551`)**:
`24 · len(SPA_n) = 40 · 2ⁿ + 6 n² - 60 n - 33 - 7(-1)ⁿ` for all `n ≥ 1`. -/
theorem linearSPACircuit_length_int (n : ℕ) (hn : 1 ≤ n) :
    24 * ((linearSPACircuit n hn).length : ℤ) =
      40 * (2 : ℤ) ^ n + 6 * (n : ℤ) ^ 2 - 60 * n - 33 - 7 * (-1 : ℤ) ^ n := by
  match n with
  | 0 => omega
  | 1 => norm_num [linearSPACircuit]
  | k + 2 =>
    have ih := linearSPACircuit_length_int (k + 1) (Nat.succ_pos k)
    have hgray := grayCircuit_length_int (k + 2) (by omega)
    simp only [linearSPACircuit, List.length_append, bubbleToEnd_length, shiftWiresCX_length]
    by_cases heven : (k + 2) % 2 = 0
    · have hsub : 2 * (k + 1 - (k + 2) / 2) = k := by omega
      have hodd : (-1 : ℤ) ^ (k + 1) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
      have hev : (-1 : ℤ) ^ (k + 2) = 1 := Even.neg_one_pow (Nat.even_iff.mpr heven)
      have hcast : (2 : ℤ) * ((k + 1 - (k + 2) / 2 : ℕ) : ℤ) = k := by exact_mod_cast hsub
      push_cast at ih hgray ⊢
      rw [hodd] at ih
      rw [hev] at hgray ⊢
      rw [pow_succ (2 : ℤ) (k + 1)] at hgray ⊢
      linarith
    · have hsub : 2 * (k + 1 - (k + 2) / 2) = k + 1 := by omega
      have hev : (-1 : ℤ) ^ (k + 1) = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
      have hodd : (-1 : ℤ) ^ (k + 2) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
      have hcast : (2 : ℤ) * ((k + 1 - (k + 2) / 2 : ℕ) : ℤ) = k + 1 := by exact_mod_cast hsub
      push_cast at ih hgray ⊢
      rw [hev] at ih
      rw [hodd] at hgray ⊢
      rw [pow_succ (2 : ℤ) (k + 1)] at hgray ⊢
      linarith

/-- **Theorem `thm:linear-spa-upper-bound` (rational formula, `main.tex:551`)**:
`len(SPA_n) = (5/3) · 2ⁿ + (6 n² - 60 n - 33 - 7(-1)ⁿ) / 24`. -/
theorem linearSPACircuit_length_rat (n : ℕ) (hn : 1 ≤ n) :
    ((linearSPACircuit n hn).length : ℚ) =
      5 / 3 * (2 : ℚ) ^ n + (6 * (n : ℚ) ^ 2 - 60 * n - 33 - 7 * (-1 : ℚ) ^ n) / 24 := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (linearSPACircuit_length_int n hn)
  push_cast at h
  linarith

/-- **Theorem `thm:linear-spa-upper-bound` (`main.tex:515-519`)**:
On linear topology, `linearSPACircuit n` solves SPA in `(5/3) · 2ⁿ + O(n²)` `CX` gates,
and hence `minSPA (linearGraph n) ≤ (5/3) · 2ⁿ + O(n²)`. -/
theorem linear_spa_upper_bound :
    (∀ n (hn : 1 ≤ n), IsSPASolution (linearGraph n) (linearSPACircuit n hn)) ∧
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => if h : 1 ≤ n then ((linearSPACircuit n h).length : ℝ) - (5 / 3 : ℝ) * 2 ^ n
        else 0)
      (fun n : ℕ => (n : ℝ) ^ 2) ∧
    (∀ n, 1 ≤ n →
      (minSPA (linearGraph n) : ℝ) ≤ (5 / 3 : ℝ) * (2 : ℝ) ^ n + (n : ℝ) ^ 2) := by
  have hbound : ∀ n (hn : 1 ≤ n),
      |((linearSPACircuit n hn).length : ℝ) - (5 / 3 : ℝ) * (2 : ℝ) ^ n| ≤ 5 * (n : ℝ) ^ 2 := by
    intro n hn
    have h := congrArg (fun z : ℤ => (z : ℝ)) (linearSPACircuit_length_int n hn)
    push_cast at h
    have hneg : |(-1 : ℝ) ^ n| = 1 := by simp
    have hneg1 : -1 ≤ (-1 : ℝ) ^ n ∧ (-1 : ℝ) ^ n ≤ 1 := abs_le.mp (le_of_eq hneg)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨linearSPACircuit_isSPASolution, ?_, fun n hn => ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨5, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    simp only [hn, ↓reduceDIte, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ))]
    exact hbound n hn
  · have hmin : (minSPA (linearGraph n) : ℝ) ≤ ((linearSPACircuit n hn).length : ℝ) := by
      exact_mod_cast minSPA_le_of_isSPASolution (linearSPACircuit_isSPASolution n hn)
    have h := congrArg (fun z : ℤ => (z : ℝ)) (linearSPACircuit_length_int n hn)
    push_cast at h
    have hneg1 : -1 ≤ (-1 : ℝ) ^ n := (abs_le.mp (le_of_eq (by simp : |(-1 : ℝ) ^ n| = 1))).1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

end Papers.arxiv_2403_02109
