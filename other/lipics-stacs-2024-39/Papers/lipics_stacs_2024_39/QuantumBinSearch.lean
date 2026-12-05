module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Guan, Yunqi Huang, Penghui Yao, and
   Zekun Ye, "Quantum and Classical Communication Complexity of Permutation-Invariant Functions",
   lipics-stacs-2024-39, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.39. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.lipics_stacs_2024_39.Defs
public import Papers.lipics_stacs_2024_39.QuantumQAE
public import Papers.lipics_stacs_2024_39.QuantumStep

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_stacs_2024_39.QuantumAmplify

/-!
# Quantum Simulation of Classical Protocols and Binary-Search Multiplexing

This module provides two core bridges for proving Theorems 5 and 14:

1. **Deterministic & randomized classical-to-quantum simulation**
   (`detToQuantum`, `publicCoinQuantum_Q_le_three_mul_randComplexity`,
   `publicCoinQuantum_Q_le_three_mul_detComplexity`): every depth-`d` classical protocol can be
   simulated by an unentangled `QuantumProtocol` of cost `3 * d`, giving `Q*(f) ≤ Q(f) ≤ 3 * R(f)`
   and `Q*(f) ≤ Q(f) ≤ 3 * D(f)`.
2. **Alternating-schedule multiplexer** (`AltQuantumProto`, `altLeaf`, `altCond`,
   `altWeightExchange`): unentangled `QuantumProtocol`s normalized to `[alice, bob]` rounds can be
   composed conditionally (`acceptProb = pS * pL + (1 - pS) * pR`) with **additive** cost
   `cS + 4 + cRec`, and dispatched over Hamming weights `(weight x, weight y)` in
   `4 * Nat.clog 2 (n + 1) + 2 + cRec` qubits.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Communication Cslib.Probability Cslib.Quantum Finset

/-! ### Part 1: Deterministic and Randomized Simulation (`Q ≤ 3 · R`) -/

private def protoNodeAt {X Y o : Type*} : Protocol X Y o → List Bool → Protocol X Y o
  | p, [] => p
  | .output v, _ :: _ => .output v
  | .alice _ l r, b :: bs => protoNodeAt (if b then r else l) bs
  | .bob _ l r, b :: bs => protoNodeAt (if b then r else l) bs

private theorem protoNodeAt_append_singleton {X Y o : Type*} (p : Protocol X Y o)
    (bs : List Bool) (b : Bool) :
    protoNodeAt p (bs ++ [b]) = protoNodeAt (protoNodeAt p bs) [b] := by
  induction bs generalizing p with
  | nil => rfl
  | cons b₀ bs ih =>
    cases p with
    | output v => simp [protoNodeAt]
    | alice _ l r => dsimp [protoNodeAt]; exact ih (if b₀ then r else l)
    | bob _ l r => dsimp [protoNodeAt]; exact ih (if b₀ then r else l)

private def traceBitAtNode {X Y : Type*} (x : X) (y : Y) : Protocol X Y Bool → Bool
  | .alice f _ _ => f x
  | .bob g _ _ => g y
  | .output _ => false

private def protoTraceBits {X Y : Type*} (p : Protocol X Y Bool) (x : X) (y : Y) :
    ℕ → List Bool
  | 0 => []
  | t + 1 => protoTraceBits p x y t ++ [traceBitAtNode x y (protoNodeAt p (protoTraceBits p x y t))]

private def protoStepNode {X Y : Type*} (x : X) (y : Y) :
    Protocol X Y Bool → ℕ → Protocol X Y Bool
  | p, 0 => p
  | .output v, _ + 1 => .output v
  | .alice f l r, t + 1 => protoStepNode x y (if f x then r else l) t
  | .bob g l r, t + 1 => protoStepNode x y (if g y then r else l) t

private theorem protoNodeAt_protoTraceBits {X Y : Type*} (p : Protocol X Y Bool) (x : X) (y : Y)
    (t : ℕ) :
    protoNodeAt p (protoTraceBits p x y t) = protoStepNode x y p t := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    dsimp [protoTraceBits]
    rw [protoNodeAt_append_singleton, ih p]
    clear ih
    induction t generalizing p with
    | zero => cases p <;> simp [protoStepNode, traceBitAtNode, protoNodeAt]
    | succ s ihs =>
      cases p with
      | output v => simp [protoStepNode, traceBitAtNode, protoNodeAt]
      | alice f l r => exact ihs (if f x then r else l)
      | bob g l r => exact ihs (if g y then r else l)

private theorem protoStepNode_eq_output {X Y : Type*} (p : Protocol X Y Bool) (x : X) (y : Y)
    (t : ℕ) (ht : p.depth ≤ t) :
    protoStepNode x y p t = .output (p.run x y) := by
  induction p generalizing t with
  | output v => cases t <;> rfl
  | alice f l r ihl ihr =>
    cases t with
    | zero => simp [Protocol.depth] at ht
    | succ t =>
      simp only [Protocol.depth] at ht
      dsimp [protoStepNode, Protocol.run]
      cases hfx : f x
      · exact ihl t (le_trans (le_max_left _ _) (Nat.succ_le_succ_iff.mp ht))
      · exact ihr t (le_trans (le_max_right _ _) (Nat.succ_le_succ_iff.mp ht))
  | bob g l r ihl ihr =>
    cases t with
    | zero => simp [Protocol.depth] at ht
    | succ t =>
      simp only [Protocol.depth] at ht
      dsimp [protoStepNode, Protocol.run]
      cases hgy : g y
      · exact ihl t (le_trans (le_max_left _ _) (Nat.succ_le_succ_iff.mp ht))
      · exact ihr t (le_trans (le_max_right _ _) (Nat.succ_le_succ_iff.mp ht))

private def prefixList {d : ℕ} (h : BitString d) (t : ℕ) : List Bool :=
  (List.finRange t).map fun i ↦ if hi : i.val < d then h ⟨i.val, hi⟩ else false

private theorem prefixList_congr {d : ℕ} (t : ℕ) {h₁ h₂ : BitString d}
    (heq : ∀ i : Fin d, i.val < t → h₁ i = h₂ i) :
    prefixList h₁ t = prefixList h₂ t := by
  dsimp [prefixList]
  congr 1
  funext i
  split_ifs with hi
  · exact heq ⟨i.val, hi⟩ i.isLt
  · rfl

private theorem prefixList_succ {d : ℕ} (h : BitString d) {t : ℕ} (ht : t < d) :
    prefixList h (t + 1) = prefixList h t ++ [h ⟨t, ht⟩] := by
  dsimp [prefixList]
  have hfr : List.finRange (t + 1) =
      (List.finRange t).map (Fin.castLE (Nat.le_succ t)) ++ [⟨t, Nat.lt_succ_self t⟩] := by
    refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
    by_cases hit : i < t
    · have hl : i < ((List.finRange t).map (Fin.castLE (Nat.le_succ t))).length := by simp; omega
      rw [List.getElem_finRange, List.getElem_append_left hl, List.getElem_map,
        List.getElem_finRange]
      rfl
    · have hieq : i = t := by simp at hi1; omega
      rcases hieq with rfl
      have hlast :
          ((List.finRange i).map (Fin.castLE (Nat.le_succ i)) ++
            [⟨i, Nat.lt_succ_self i⟩])[i]'(by simp) = ⟨i, Nat.lt_succ_self i⟩ := by
        simp [List.getElem_append_right]
      rw [List.getElem_finRange, hlast]
      rfl
  rw [hfr, List.map_append, List.map_singleton]
  simp only [ht, ↓reduceDIte, List.map_map]
  rfl

private def flipBitAt {d : ℕ} (t : Fin d) (b : Bool) (h : BitString d) : BitString d :=
  fun i ↦ if i = t then h i ^^ b else h i

private theorem flipBitAt_involutive {d : ℕ} (t : Fin d) (b : Bool) :
    Function.Involutive (flipBitAt t b) := by
  intro h; funext i
  by_cases hi : i = t
  · subst hi; simp [flipBitAt]
  · simp [flipBitAt, hi]

private theorem prefixList_flipBitAt {d : ℕ} (t : Fin d) (b : Bool) (h : BitString d) :
    prefixList (flipBitAt t b h) t.val = prefixList h t.val := by
  refine prefixList_congr t.val fun i hi ↦ ?_
  have hne : i ≠ t := fun heq ↦ by subst heq; omega
  simp [flipBitAt, hne]

private def detStep1Equiv {X Y : Type*} (p : Protocol X Y Bool) (t : Fin p.depth) (x : X) :
    (BitString p.depth × Bool) ≃ (BitString p.depth × Bool) where
  toFun := fun (hA, c) ↦
    match protoNodeAt p (prefixList hA t.val) with
    | .alice f _ _ => (flipBitAt t (f x) hA, c ^^ f x)
    | _ => (hA, c)
  invFun := fun (hA, c) ↦
    match protoNodeAt p (prefixList hA t.val) with
    | .alice f _ _ => (flipBitAt t (f x) hA, c ^^ f x)
    | _ => (hA, c)
  left_inv := fun (hA, c) ↦ by
    dsimp only
    cases hm : protoNodeAt p (prefixList hA t.val) with
    | output _ => simp [hm]
    | bob _ _ _ => simp [hm]
    | alice f l r =>
      have hpre : prefixList (flipBitAt t (f x) hA) t.val = prefixList hA t.val :=
        prefixList_flipBitAt t (f x) hA
      rw [hpre, hm]
      ext
      · exact congrFun (flipBitAt_involutive t (f x) hA) _
      · simp
  right_inv := fun (hA, c) ↦ by
    dsimp only
    cases hm : protoNodeAt p (prefixList hA t.val) with
    | output _ => simp [hm]
    | bob _ _ _ => simp [hm]
    | alice f l r =>
      have hpre : prefixList (flipBitAt t (f x) hA) t.val = prefixList hA t.val :=
        prefixList_flipBitAt t (f x) hA
      rw [hpre, hm]
      ext
      · exact congrFun (flipBitAt_involutive t (f x) hA) _
      · simp

private def detStep2Equiv {X Y : Type*} (p : Protocol X Y Bool) (t : Fin p.depth) (y : Y) :
    (Bool × BitString p.depth) ≃ (Bool × BitString p.depth) where
  toFun := fun (c, hB) ↦
    match protoNodeAt p (prefixList hB t.val) with
    | .alice _ _ _ => (hB t, fun i ↦ if i = t then c else hB i)
    | .bob g _ _ => (c ^^ g y, flipBitAt t (g y) hB)
    | .output _ => (c, hB)
  invFun := fun (c, hB) ↦
    match protoNodeAt p (prefixList hB t.val) with
    | .alice _ _ _ => (hB t, fun i ↦ if i = t then c else hB i)
    | .bob g _ _ => (c ^^ g y, flipBitAt t (g y) hB)
    | .output _ => (c, hB)
  left_inv := fun (c, hB) ↦ by
    dsimp only
    cases hm : protoNodeAt p (prefixList hB t.val) with
    | output _ => simp [hm]
    | alice f l r =>
      have hpre : prefixList (fun i ↦ if i = t then c else hB i) t.val = prefixList hB t.val :=
        prefixList_congr t.val fun i hi ↦ by
          have hne : i ≠ t := fun heq ↦ by subst heq; omega
          simp [hne]
      rw [hpre, hm]
      refine Prod.ext (by simp) (funext fun i ↦ ?_)
      by_cases hi : i = t <;> simp [hi]
    | bob g l r =>
      have hpre : prefixList (flipBitAt t (g y) hB) t.val = prefixList hB t.val :=
        prefixList_flipBitAt t (g y) hB
      rw [hpre, hm]
      refine Prod.ext (by simp) (funext fun i ↦ ?_)
      exact congrFun (flipBitAt_involutive t (g y) hB) i
  right_inv := fun (c, hB) ↦ by
    dsimp only
    cases hm : protoNodeAt p (prefixList hB t.val) with
    | output _ => simp [hm]
    | alice f l r =>
      have hpre : prefixList (fun i ↦ if i = t then c else hB i) t.val = prefixList hB t.val :=
        prefixList_congr t.val fun i hi ↦ by
          have hne : i ≠ t := fun heq ↦ by subst heq; omega
          simp [hne]
      rw [hpre, hm]
      refine Prod.ext (by simp) (funext fun i ↦ ?_)
      by_cases hi : i = t <;> simp [hi]
    | bob g l r =>
      have hpre : prefixList (flipBitAt t (g y) hB) t.val = prefixList hB t.val :=
        prefixList_flipBitAt t (g y) hB
      rw [hpre, hm]
      refine Prod.ext (by simp) (funext fun i ↦ ?_)
      exact congrFun (flipBitAt_involutive t (g y) hB) i

private def detStep3Equiv {X Y : Type*} (p : Protocol X Y Bool) (t : Fin p.depth) :
    (BitString p.depth × Bool) ≃ (BitString p.depth × Bool) where
  toFun := fun (hA, c) ↦
    match protoNodeAt p (prefixList hA t.val) with
    | .bob _ _ _ => (fun i ↦ if i = t then c else hA i, hA t)
    | _ => (hA, c)
  invFun := fun (hA, c) ↦
    match protoNodeAt p (prefixList hA t.val) with
    | .bob _ _ _ => (fun i ↦ if i = t then c else hA i, hA t)
    | _ => (hA, c)
  left_inv := fun (hA, c) ↦ by
    dsimp only
    cases hm : protoNodeAt p (prefixList hA t.val) with
    | output _ => simp [hm]
    | alice _ _ _ => simp [hm]
    | bob g l r =>
      have hpre : prefixList (fun i ↦ if i = t then c else hA i) t.val = prefixList hA t.val :=
        prefixList_congr t.val fun i hi ↦ by
          have hne : i ≠ t := fun heq ↦ by subst heq; omega
          simp [hne]
      rw [hpre, hm]
      refine Prod.ext (funext fun i ↦ ?_) (by simp)
      by_cases hi : i = t <;> simp [hi]
  right_inv := fun (hA, c) ↦ by
    dsimp only
    cases hm : protoNodeAt p (prefixList hA t.val) with
    | output _ => simp [hm]
    | alice _ _ _ => simp [hm]
    | bob g l r =>
      have hpre : prefixList (fun i ↦ if i = t then c else hA i) t.val = prefixList hA t.val :=
        prefixList_congr t.val fun i hi ↦ by
          have hne : i ≠ t := fun heq ↦ by subst heq; omega
          simp [hne]
      rw [hpre, hm]
      refine Prod.ext (funext fun i ↦ ?_) (by simp)
      by_cases hi : i = t <;> simp [hi]

private noncomputable def detBitEquiv (d : ℕ) : BitString d ≃ Fin (Fintype.card (BitString d)) :=
  Fintype.equivFin (BitString d)

private noncomputable def detRoundSteps {X Y : Type*} (p : Protocol X Y Bool) (t : Fin p.depth) :
    List (QuantumStep X Y (Fintype.card (BitString p.depth))
      (Fintype.card (BitString p.depth))) :=
  let e := detBitEquiv p.depth
  [ .alice fun x ↦ conjUnitary (e.prodCongr (Equiv.refl Bool)) (permUnitary (detStep1Equiv p t x)),
    .bob fun y ↦ conjUnitary ((Equiv.refl Bool).prodCongr e) (permUnitary (detStep2Equiv p t y)),
    .alice fun _ ↦ conjUnitary (e.prodCongr (Equiv.refl Bool)) (permUnitary (detStep3Equiv p t)) ]

private noncomputable def detToQuantum {X Y : Type*} (p : Protocol X Y Bool) :
    QuantumProtocol X Y where
  dA := Fintype.card (BitString p.depth)
  dB := Fintype.card (BitString p.depth)
  init := ketBasis (detBitEquiv p.depth (fun _ ↦ false), detBitEquiv p.depth (fun _ ↦ false))
  norm_init := norm_ketBasis _
  initA := fun _ ↦ LinearIsometryEquiv.refl _ _
  initB := fun _ ↦ LinearIsometryEquiv.refl _ _
  steps := (List.finRange p.depth).flatMap (detRoundSteps p)
  finalB := fun _ ↦ LinearIsometryEquiv.refl _ _
  accept := fun _ ↦ by
    classical
    exact Finset.univ.filter fun cb ↦
      !cb.1 &&
        (match protoNodeAt p (prefixList ((detBitEquiv p.depth).symm cb.2) p.depth) with
         | .output b => b
         | _ => false)

private theorem detToQuantum_isUnentangled {X Y : Type*} (p : Protocol X Y Bool) :
    (detToQuantum p).IsUnentangled := by
  let h0A : Fin (detToQuantum p).dA := detBitEquiv p.depth (fun _ ↦ false)
  let h0B : Fin (detToQuantum p).dB := detBitEquiv p.depth (fun _ ↦ false)
  refine ⟨ketBasis h0A, ketBasis h0B, norm_ketBasis h0A, norm_ketBasis h0B, fun a b ↦ ?_⟩
  erw [ketBasis_apply, ketBasis_apply, ketBasis_apply]
  change (if (a, b) = (h0A, h0B) then (1 : ℂ) else 0) =
    (if a = h0A then (1 : ℂ) else 0) * (if b = h0B then (1 : ℂ) else 0)
  by_cases ha : a = h0A <;> by_cases hb : b = h0B <;> simp [ha, hb]

private theorem detToQuantum_cost {X Y : Type*} (p : Protocol X Y Bool) :
    (detToQuantum p).cost = 3 * p.depth := by
  have hl : ((List.finRange p.depth).flatMap (detRoundSteps p)).length = 3 * p.depth := by
    rw [List.length_flatMap]
    have hconst : (List.finRange p.depth).map (fun t ↦ (detRoundSteps p t).length) =
        List.replicate p.depth 3 := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ by simp [detRoundSteps]
    rw [hconst, List.sum_replicate, smul_eq_mul]
    ring
  exact hl

private def detRunHist {X Y : Type*} (p : Protocol X Y Bool) (x : X) (y : Y) :
    ℕ → BitString p.depth
  | 0 => fun _ ↦ false
  | t + 1 =>
    if ht : t < p.depth then
      flipBitAt ⟨t, ht⟩ (traceBitAtNode x y (protoNodeAt p (prefixList (detRunHist p x y t) t)))
        (detRunHist p x y t)
    else
      detRunHist p x y t

private theorem detRunHist_eq_false_of_ge {X Y : Type*} (p : Protocol X Y Bool) (x : X) (y : Y) :
    ∀ t (i : Fin p.depth), t ≤ i.val → detRunHist p x y t i = false
  | 0, _, _ => rfl
  | t + 1, i, hit => by
    dsimp [detRunHist]
    split_ifs with ht
    · have hne : i ≠ ⟨t, ht⟩ := fun heq ↦ by
        have hval : i.val = t := congrArg Fin.val heq
        omega
      simp [flipBitAt, hne, detRunHist_eq_false_of_ge p x y t i (by omega)]
    · exact detRunHist_eq_false_of_ge p x y t i (by omega)

private theorem detRunHist_lt_eq {X Y : Type*} (p : Protocol X Y Bool) (x : X) (y : Y) :
    ∀ t (i : Fin p.depth), i.val < t → detRunHist p x y (t + 1) i = detRunHist p x y t i
  | t, i, hi => by
    dsimp [detRunHist]
    split_ifs with ht
    · have hne : i ≠ ⟨t, ht⟩ := fun heq ↦ by
        have hval : i.val = t := congrArg Fin.val heq
        omega
      simp [flipBitAt, hne]
    · rfl

private theorem prefixList_detRunHist_succ {X Y : Type*} (p : Protocol X Y Bool) (x : X) (y : Y)
    {t : ℕ} (ht : t < p.depth) :
    prefixList (detRunHist p x y (t + 1)) (t + 1) =
      prefixList (detRunHist p x y t) t ++
        [traceBitAtNode x y (protoNodeAt p (prefixList (detRunHist p x y t) t))] := by
  rw [prefixList_succ _ ht]
  have h1 : prefixList (detRunHist p x y (t + 1)) t = prefixList (detRunHist p x y t) t :=
    prefixList_congr t fun i hi ↦ detRunHist_lt_eq p x y t i hi
  have h2 : detRunHist p x y (t + 1) ⟨t, ht⟩ =
      traceBitAtNode x y (protoNodeAt p (prefixList (detRunHist p x y t) t)) := by
    have h0 := detRunHist_eq_false_of_ge p x y t ⟨t, ht⟩ le_rfl
    dsimp [detRunHist]
    simp [ht, flipBitAt, h0]
  rw [h1, h2]

private theorem prefixList_detRunHist_eq {X Y : Type*} (p : Protocol X Y Bool) (x : X) (y : Y) :
    ∀ t ≤ p.depth, prefixList (detRunHist p x y t) t = protoTraceBits p x y t
  | 0, _ => rfl
  | t + 1, ht => by
    rw [prefixList_detRunHist_succ p x y (by omega),
      prefixList_detRunHist_eq p x y t (by omega)]
    rfl

private theorem liftAliceChannelEquiv_conj_perm_ketBasis {dA dB : ℕ} {α : Type*} [Fintype α]
    (e : α ≃ Fin dA) (σ : (α × Bool) ≃ (α × Bool))
    (a : α) (c : Bool) (b : Fin dB) :
    liftAliceChannelEquiv (conjUnitary (e.prodCongr (Equiv.refl Bool)) (permUnitary σ))
        (ketBasis (e a, c, b)) =
      ketBasis (e (σ (a, c)).1, (σ (a, c)).2, b) := by
  classical
  ext ⟨a', c', b'⟩
  by_cases hb : b' = b
  · subst hb
    let g := e.prodCongr (Equiv.refl Bool)
    have hL : (liftAliceChannelEquiv (conjUnitary g (permUnitary σ))
          (ketBasis (e a, c, b'))).ofLp (a', c', b') =
        if g (σ.symm (g.symm (a', c'))) = (e a, c) then (1 : ℂ) else 0 := by
      change (ketBasis (e a, c, b')).ofLp
        ((g (σ.symm (g.symm (a', c')))).1, (g (σ.symm (g.symm (a', c')))).2, b') = _
      rw [ketBasis_apply]
      simp [Prod.ext_iff]
    have hR : (ketBasis (e (σ (a, c)).1, (σ (a, c)).2, b')).ofLp (a', c', b') =
        if (a', c') = g (σ (a, c)) then (1 : ℂ) else 0 := by
      rw [ketBasis_apply]
      simp [g, Prod.ext_iff]
    have hiff : g (σ.symm (g.symm (a', c'))) = (e a, c) ↔ (a', c') = g (σ (a, c)) := by
      have hid2 : g (a, c) = (e a, c) := rfl
      have hid3 : g.symm (e a, c) = (a, c) := by simp [g]
      constructor <;> intro h
      · have h1 := congrArg g.symm h
        rw [Equiv.symm_apply_apply, hid3] at h1
        have h2 := congrArg (fun q ↦ g (σ q)) h1
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
        exact h2
      · rw [h, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hid2]
    rw [hL, hR]
    simp only [hiff]
  · have hL : (liftAliceChannelEquiv (conjUnitary (e.prodCongr (Equiv.refl Bool))
        (permUnitary σ)) (ketBasis (e a, c, b))).ofLp (a', c', b') = 0 := by
      change (ketBasis (e a, c, b)).ofLp (_, _, b') = 0
      simp only [ketBasis_apply, Prod.mk.injEq, hb, and_false, ↓reduceIte]
    have hR : (ketBasis (e (σ (a, c)).1, (σ (a, c)).2, b)).ofLp (a', c', b') = 0 := by
      simp only [ketBasis_apply, Prod.mk.injEq, hb, and_false, ↓reduceIte]
    rw [hL, hR]

private theorem liftBobChannelEquiv_conj_perm_ketBasis {dA dB : ℕ} {β : Type*} [Fintype β]
    (e : β ≃ Fin dB) (σ : (Bool × β) ≃ (Bool × β))
    (a : Fin dA) (c : Bool) (b : β) :
    liftBobChannelEquiv (conjUnitary ((Equiv.refl Bool).prodCongr e) (permUnitary σ))
        (ketBasis (a, c, e b)) =
      ketBasis (a, (σ (c, b)).1, e (σ (c, b)).2) := by
  classical
  ext ⟨a', c', b'⟩
  by_cases ha : a' = a
  · subst ha
    let g := (Equiv.refl Bool).prodCongr e
    have hL : (liftBobChannelEquiv (conjUnitary g (permUnitary σ))
          (ketBasis (a', c, e b))).ofLp (a', c', b') =
        if g (σ.symm (g.symm (c', b'))) = (c, e b) then (1 : ℂ) else 0 := by
      change (ketBasis (a', c, e b)).ofLp
        (a', (g (σ.symm (g.symm (c', b')))).1, (g (σ.symm (g.symm (c', b')))).2) = _
      rw [ketBasis_apply]
      simp [Prod.ext_iff]
    have hR : (ketBasis (a', (σ (c, b)).1, e (σ (c, b)).2)).ofLp (a', c', b') =
        if (c', b') = g (σ (c, b)) then (1 : ℂ) else 0 := by
      rw [ketBasis_apply]
      simp [g, Prod.ext_iff]
    have hiff : g (σ.symm (g.symm (c', b'))) = (c, e b) ↔ (c', b') = g (σ (c, b)) := by
      have hid2 : g (c, b) = (c, e b) := rfl
      have hid3 : g.symm (c, e b) = (c, b) := by simp [g]
      constructor <;> intro h
      · have h1 := congrArg g.symm h
        rw [Equiv.symm_apply_apply, hid3] at h1
        have h2 := congrArg (fun q ↦ g (σ q)) h1
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
        exact h2
      · rw [h, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hid2]
    rw [hL, hR]
    simp only [hiff]
  · have hL : (liftBobChannelEquiv (conjUnitary ((Equiv.refl Bool).prodCongr e)
        (permUnitary σ)) (ketBasis (a, c, e b))).ofLp (a', c', b') = 0 := by
      change (ketBasis (a, c, e b)).ofLp (a', _, _) = 0
      simp only [ketBasis_apply, Prod.mk.injEq, ha, false_and, ↓reduceIte]
    have hR : (ketBasis (a, (σ (c, b)).1, e (σ (c, b)).2)).ofLp (a', c', b') = 0 := by
      simp only [ketBasis_apply, Prod.mk.injEq, ha, false_and, ↓reduceIte]
    rw [hL, hR]

private theorem real_ite_congr {P Q : Prop} (iP : Decidable P) (iQ : Decidable Q)
    {a b c d : ℝ} (h : P ↔ Q) (h1 : Q → a = c) (h2 : ¬ Q → b = d) :
    @ite ℝ P iP a b = @ite ℝ Q iQ c d := by
  cases iP with
  | isFalse hp =>
    cases iQ with
    | isFalse hq => exact h2 hq
    | isTrue hq => exact absurd (h.mpr hq) hp
  | isTrue hp =>
    cases iQ with
    | isFalse hq => exact absurd (h.mp hp) hq
    | isTrue hq => exact h1 hq

private theorem acceptProb_eq_sum_univ {X Y : Type*} (P : QuantumProtocol X Y) (x : X) (y : Y) :
    P.acceptProb x y =
      ∑ p : Fin P.dA × Bool × Fin P.dB,
        if (p.2.1, p.2.2) ∈ P.accept y then ‖(P.finalState x y).ofLp p‖ ^ 2 else 0 := by
  classical
  rw [QuantumProtocol.acceptProb_def, measureProb, Finset.sum_filter]

private theorem detToQuantum_acceptProb {X Y : Type*} (p : Protocol X Y Bool) (x : X) (y : Y) :
    (detToQuantum p).acceptProb x y = if p.run x y then 1 else 0 := by
  classical
  let e := detBitEquiv p.depth
  have hprefix : ∀ t ≤ p.depth,
      stepsUnitary x y (((List.finRange p.depth).take t).flatMap (detRoundSteps p))
        (ketBasis (e (fun _ ↦ false), false, e (fun _ ↦ false))) =
      ketBasis (e (detRunHist p x y t), false, e (detRunHist p x y t)) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [detRunHist, stepsUnitary_nil]
    | succ t ih =>
      intro ht
      have htake : (List.finRange p.depth).take (t + 1) =
          (List.finRange p.depth).take t ++ [⟨t, by omega⟩] := by
        refine List.ext_getElem (by simp; omega) fun i hi1 _ ↦ ?_
        by_cases hit : i < t
        · have hl : i < ((List.finRange p.depth).take t).length := by simp; omega
          rw [List.getElem_take, List.getElem_append_left hl, List.getElem_take]
        · have hieq : i = t := by simp at hi1; omega
          rcases hieq with rfl
          have hlen : ((List.finRange p.depth).take i).length = i := by simp; omega
          have hlast :
              ((List.finRange p.depth).take i ++ [⟨i, by omega⟩])[i]'(by simp; omega) =
                ⟨i, by omega⟩ := by
            rw [List.getElem_append_right (by omega)]
            simp [hlen]
          rw [List.getElem_take, hlast]
          simp [List.getElem_finRange]
      rw [htake, List.flatMap_append, List.flatMap_singleton, stepsUnitary_append, ih (by omega)]
      simp only [detRoundSteps, stepsUnitary_cons, stepsUnitary_nil, LinearIsometryEquiv.trans_refl,
        LinearIsometryEquiv.trans_apply, stepEquiv_alice, stepEquiv_bob]
      rw [liftAliceChannelEquiv_conj_perm_ketBasis, liftBobChannelEquiv_conj_perm_ketBasis,
        liftAliceChannelEquiv_conj_perm_ketBasis]
      set h := detRunHist p x y t
      have hnext : detRunHist p x y (t + 1) =
          flipBitAt ⟨t, by omega⟩ (traceBitAtNode x y (protoNodeAt p (prefixList h t))) h := by
        dsimp [detRunHist]; simp [show t < p.depth by omega, h]
      have h0 : h ⟨t, by omega⟩ = false := detRunHist_eq_false_of_ge p x y t ⟨t, by omega⟩ le_rfl
      cases hnd : protoNodeAt p (prefixList h t) with
      | output v =>
        have hpre_eq : flipBitAt ⟨t, by omega⟩ false h = h := by
          funext i; by_cases hi : i = ⟨t, by omega⟩ <;> simp [flipBitAt, hi]
        simp [e, detStep1Equiv, detStep2Equiv, detStep3Equiv, hnd, hnext, traceBitAtNode, hpre_eq]
      | alice f l r =>
        have hfx_eq : flipBitAt ⟨t, by omega⟩ (f x) h =
            fun i ↦ if i = ⟨t, by omega⟩ then f x else h i := by
          funext i; by_cases hi : i = ⟨t, by omega⟩
          · subst hi; simp [flipBitAt, h0]
          · simp [flipBitAt, hi]
        have hpre2 : prefixList (fun i ↦ if i = ⟨t, by omega⟩ then f x else h i) t =
            prefixList h t := prefixList_congr t fun i hi ↦ by
          have hne : i ≠ ⟨t, by omega⟩ := fun heq ↦ by
            have hval : i.val = t := congrArg Fin.val heq
            omega
          simp [hne]
        simp [e, detStep1Equiv, detStep2Equiv, detStep3Equiv, hnd, hpre2, hnext,
          traceBitAtNode, hfx_eq, h0]
      | bob g l r =>
        have hset : (fun i ↦ if i = ⟨t, by omega⟩ then g y else h i) =
            flipBitAt ⟨t, by omega⟩ (g y) h := by
          funext i; by_cases hi : i = ⟨t, by omega⟩
          · subst hi; simp [flipBitAt, h0]
          · simp [flipBitAt, hi]
        simp [e, detStep1Equiv, detStep2Equiv, detStep3Equiv, hnd, hset, hnext,
          traceBitAtNode, h0]
  have hfinal : (detToQuantum p).finalState x y =
      ketBasis (e (detRunHist p x y p.depth), false, e (detRunHist p x y p.depth)) := by
    have h0 : liftBobWorkspace ((detToQuantum p).initB y)
        (liftAliceWorkspace ((detToQuantum p).initA x) (detToQuantum p).initState) =
        ketBasis (e (fun _ ↦ false), false, e (fun _ ↦ false)) := by
      ext ⟨a, c, b⟩
      let h0A : Fin (detToQuantum p).dA := e (fun _ ↦ false)
      let h0B : Fin (detToQuantum p).dB := e (fun _ ↦ false)
      change (if c then (0 : ℂ) else (ketBasis (h0A, h0B)).ofLp (a, b)) =
        (ketBasis (h0A, false, h0B)).ofLp (a, c, b)
      erw [ketBasis_apply, ketBasis_apply]
      cases c <;> by_cases ha : a = h0A <;> by_cases hb : b = h0B <;> simp [ha, hb]
    have hfin : (detToQuantum p).finalState x y =
        stepsUnitary x y (detToQuantum p).steps
          (ketBasis (e (fun _ ↦ false), false, e (fun _ ↦ false))) := by
      rw [QuantumProtocol.finalState_def]
      dsimp only [detToQuantum] at h0 ⊢
      rw [h0, foldl_applyStep_eq_stepsUnitary]
      rfl
    rw [hfin]
    have htake : ((List.finRange p.depth).take p.depth).flatMap (detRoundSteps p) =
        (detToQuantum p).steps := by
      have htk : (List.finRange p.depth).take p.depth = List.finRange p.depth := by
        simp [List.take_of_length_le]
      rw [htk]; rfl
    rw [← htake]
    exact hprefix p.depth le_rfl
  have hnode : protoNodeAt p (prefixList (detRunHist p x y p.depth) p.depth) =
      .output (p.run x y) := by
    rw [prefixList_detRunHist_eq p x y p.depth le_rfl, protoNodeAt_protoTraceBits,
      protoStepNode_eq_output p x y p.depth le_rfl]
  rw [acceptProb_eq_sum_univ]
  dsimp only [detToQuantum] at hfinal ⊢
  rw [hfinal]
  rw [Finset.sum_eq_single (e (detRunHist p x y p.depth), false, e (detRunHist p x y p.depth))]
  · refine real_ite_congr _ _ ?_ (fun _ ↦ by simp [ketBasis_apply]) (fun _ ↦ rfl)
    erw [Finset.mem_filter]
    simp [e, hnode]
  · intro r _ hr
    simp only [ketBasis_apply, hr, ↓reduceIte, norm_zero, zero_pow two_ne_zero, ite_self]
  · intro h; exact absurd (mem_univ _) h

private theorem tsum_toReal_map_mul' {α β : Type*} (μ : PMF α) (φ : α → β)
    (g : β → ℝ) (hg0 : ∀ b, 0 ≤ g b) (hg1 : ∀ b, g b ≤ 1) :
    (∑' b : β, ((μ.map φ) b).toReal * g b) = ∑' a : α, (μ a).toReal * g (φ a) := by
  classical
  let F : β → α → ℝ := fun b a ↦ if b = φ a then (μ a).toReal * g (φ a) else 0
  have hb_eq : ∀ b : β, ((μ.map φ) b).toReal * g b = ∑' a : α, F b a := by
    intro b
    rw [PMF.map_apply]
    have hne : ∀ a : α, (if b = φ a then μ a else 0) ≠ ⊤ := fun a ↦ by
      split_ifs
      · exact μ.apply_ne_top a
      · exact ENNReal.zero_ne_top
    rw [ENNReal.tsum_toReal_eq hne, ← tsum_mul_right]
    refine tsum_congr fun a ↦ ?_
    change (if b = φ a then μ a else 0).toReal * g b = F b a
    dsimp only [F]
    split_ifs with h
    · rw [h]
    · simp
  simp_rw [hb_eq]
  have hs_all : Summable fun a : α ↦ (μ a).toReal :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have hs_g : Summable fun a : α ↦ (μ a).toReal * g (φ a) :=
    Summable.of_nonneg_of_le (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 (φ a)))
      (fun a ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hg1 (φ a))) hs_all
  have hs_b : Summable fun b : β ↦ ((μ.map φ) b).toReal * g b := by
    have hs1 : Summable fun b : β ↦ ((μ.map φ) b).toReal :=
      ENNReal.summable_toReal (by rw [(μ.map φ).tsum_coe]; exact ENNReal.one_ne_top)
    exact Summable.of_nonneg_of_le (fun b ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 b))
      (fun b ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hg1 b)) hs1
  have hs : Summable (Function.uncurry F) := by
    refine (summable_prod_of_nonneg (f := Function.uncurry F) fun ⟨b, a⟩ ↦ ?_).mpr
      ⟨fun b ↦ ?_, ?_⟩
    · dsimp only [Function.uncurry, F]
      split_ifs
      · exact mul_nonneg ENNReal.toReal_nonneg (hg0 (φ a))
      · exact le_rfl
    · refine Summable.of_nonneg_of_le
        (fun a ↦ by
          dsimp only [Function.uncurry, F]
          split_ifs
          · exact mul_nonneg ENNReal.toReal_nonneg (hg0 (φ a))
          · exact le_rfl)
        (fun a ↦ by
          dsimp only [Function.uncurry, F]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg ENNReal.toReal_nonneg (hg0 (φ a))) hs_g
    · have hle : (fun b ↦ ∑' a, Function.uncurry F (b, a)) =
          fun b ↦ ((μ.map φ) b).toReal * g b := funext fun b ↦ (hb_eq b).symm
      rw [hle]
      exact hs_b
  rw [← Summable.tsum_comm hs]
  refine tsum_congr fun a ↦ ?_
  dsimp only [F]
  rw [tsum_eq_single (φ a)]
  · simp
  · intro b hb; simp [hb]

/-- Every public-coin randomized protocol can be simulated by an unentangled public-coin quantum
protocol with at most `3×` qubit cost (`Q_ε(f) ≤ 3 · R_ε(f)`). -/
theorem publicCoinQuantum_complexity_le_three_mul_publicCoin {X Y : Type*} (ε : ℝ)
    (f : X → Y → Option Bool) :
    PublicCoinQuantum.complexity ε f ≤
      3 * PublicCoin.ecomplexity ε (PartialRel f) Set.univ Set.univ := by
  classical
  by_cases htop : PublicCoin.ecomplexity ε (PartialRel f) Set.univ Set.univ = ⊤
  · rw [htop]
    have h3 : (3 : ℕ∞) * ⊤ = ⊤ := ENat.mul_top (by decide)
    rw [h3]
    exact le_top
  · obtain ⟨C, hC⟩ : ∃ C : ℕ, PublicCoin.ecomplexity ε (PartialRel f) Set.univ Set.univ = C :=
      Option.ne_none_iff_exists'.mp htop
    obtain ⟨μ, hμ, hμC⟩ :=
      PublicCoin.ecomplexity_le_iff.mp (hC.le :
        PublicCoin.ecomplexity ε (PartialRel f) Set.univ Set.univ ≤ C)
    let ν : PublicCoinQuantum X Y := μ.map detToQuantum
    have hu : ν.IsUnentangled := by
      intro Q hQ
      rw [PMF.mem_support_map_iff] at hQ
      obtain ⟨p, _, rfl⟩ := hQ
      exact detToQuantum_isUnentangled p
    have hcost : ν.cost ≤ (3 * C : ℕ∞) := by
      refine PMF.maxCost_le_iff.mpr fun Q hQ ↦ ?_
      rw [PMF.mem_support_map_iff] at hQ
      obtain ⟨p, hp, rfl⟩ := hQ
      have hpC : p.depth ≤ C := by
        have := (PMF.le_maxCost hp).trans hμC
        exact_mod_cast this
      rw [detToQuantum_cost]
      exact_mod_cast Nat.mul_le_mul_left 3 hpC
    have hts1 : ∑' p : Protocol X Y Bool, (μ p).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun p ↦ μ.apply_ne_top p), μ.tsum_coe, ENNReal.toReal_one]
    have hs1 : Summable fun p : Protocol X Y Bool ↦ (μ p).toReal :=
      ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
    have hsol : ν.Solves ε f := by
      intro x y
      have hacc : ν.acceptProb x y =
          ∑' p : Protocol X Y Bool, (μ p).toReal * if p.run x y then 1 else 0 := by
        rw [PublicCoinQuantum.acceptProb_def]; dsimp [ν]
        rw [tsum_toReal_map_mul' μ detToQuantum (fun Q ↦ Q.acceptProb x y)
          (fun Q ↦ Q.acceptProb_nonneg x y) (fun Q ↦ Q.acceptProb_le_one x y)]
        refine tsum_congr fun p ↦ congrArg ((μ p).toReal * ·) (detToQuantum_acceptProb p x y)
      have hμ_err : μ.errorProb (PartialRel f) x y ≤ ε := hμ x trivial y trivial
      rw [PublicCoinQuantum.errorProb_def]
      cases hfx : f x y with
      | none =>
        have h0 : 0 ≤ μ.errorProb (PartialRel f) x y := PublicCoin.errorProb_nonneg
        linarith
      | some v =>
        have herr_ev : μ.errorProb (PartialRel f) x y =
            ∑' p : Protocol X Y Bool, (μ p).toReal * if p.run x y ≠ v then 1 else 0 := by
          change (μ.toOuterMeasure
            {p : Protocol X Y Bool | ¬ PartialRel f x y (p.run x y)}).toReal = _
          have hset : {p : Protocol X Y Bool | ¬ PartialRel f x y (p.run x y)} =
              {p : Protocol X Y Bool | p.run x y ≠ v} := by
            ext p; simp [PartialRel_def, hfx]
          rw [hset, Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
          have hne : ∀ p : Protocol X Y Bool,
              μ p * Set.indicator {p | p.run x y ≠ v} 1 p ≠ ⊤ := fun p ↦ by
            by_cases hp : p.run x y ≠ v
            · simp [hp, μ.apply_ne_top]
            · simp [hp]
          rw [ENNReal.tsum_toReal_eq hne]
          refine tsum_congr fun p ↦ ?_
          by_cases hp : p.run x y ≠ v
          · simp [hp]
          · simp [hp]
        rw [hacc]
        cases v
        · have heq : (fun p : Protocol X Y Bool ↦ (μ p).toReal * if p.run x y =
              true then 1 else 0) =
              fun p ↦ (μ p).toReal * if p.run x y ≠ false then 1 else 0 := by
            funext p; cases p.run x y <;> simp
          rw [heq, ← herr_ev]
          exact hμ_err
        · have hsub : (∑' p : Protocol X Y Bool, (μ p).toReal * if p.run x y = true then 1 else 0) =
              1 - ∑' p : Protocol X Y Bool, (μ p).toReal * if p.run x y ≠ true then 1 else 0 := by
            have hadd : (∑' p : Protocol X Y Bool,
                  (μ p).toReal * if p.run x y = true then 1 else 0) +
                (∑' p : Protocol X Y Bool,
                  (μ p).toReal * if p.run x y ≠ true then 1 else 0) = 1 := by
              have hsA : Summable fun p : Protocol X Y Bool ↦
                  (μ p).toReal * if p.run x y = true then 1 else 0 :=
                Summable.of_nonneg_of_le
                  (fun p ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
                  (fun p ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
                  hs1
              have hsB : Summable fun p : Protocol X Y Bool ↦
                  (μ p).toReal * if p.run x y ≠ true then 1 else 0 :=
                Summable.of_nonneg_of_le
                  (fun p ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
                  (fun p ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
                  hs1
              rw [← hsA.tsum_add hsB]
              trans ∑' p : Protocol X Y Bool, (μ p).toReal
              · refine tsum_congr fun p ↦ ?_
                cases p.run x y <;> simp
              · exact hts1
            linarith
          rw [hsub, ← herr_ev]
          linarith
    have hmul_le : PublicCoinQuantum.complexity ε f ≤ 3 * (C : ℕ∞) :=
      (PublicCoinQuantum.complexity_le_cost hu hsol).trans (by simpa [mul_comm] using hcost)
    rw [hC]
    exact hmul_le

theorem publicCoinQuantum_Q_le_three_mul_randComplexity {n : ℕ} (f : PartialBoolFun n) :
    PublicCoinQuantum.Q f ≤ 3 * randComplexity f :=
  publicCoinQuantum_complexity_le_three_mul_publicCoin (1 / 3) f

theorem publicCoinQuantum_Q_le_three_mul_detComplexity {X Y : Type*} (f : X → Y → Option Bool) :
    PublicCoinQuantum.Q f ≤ 3 * detComplexity f := by
  have h1 := publicCoinQuantum_complexity_le_three_mul_publicCoin (1 / 3) f
  have h2 := PublicCoin.ecomplexity_le_protocol (R := PartialRel f) (A := Set.univ) (B := Set.univ)
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  exact h1.trans (mul_le_mul_right h2 3)

/-! ### Part 2: Alternating Quantum Protocol Multiplexer for Binary Search -/

/-- An unentangled quantum communication protocol with alternating `[alice, bob]` rounds. -/
structure AltQuantumProto (X Y : Type*) where
  /-- Alice workspace dimension. -/ dA : ℕ
  /-- Bob workspace dimension. -/ dB : ℕ
  /-- Alice's initial workspace state vector. -/ initA_vec : EuclideanSpace ℂ (Fin dA)
  /-- Bob's initial workspace state vector. -/ initB_vec : EuclideanSpace ℂ (Fin dB)
  norm_initA : ‖initA_vec‖ = 1
  norm_initB : ‖initB_vec‖ = 1
  /-- Alice's input-dependent initial workspace unitary. -/
  initA : X → (EuclideanSpace ℂ (Fin dA) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA))
  /-- Bob's input-dependent initial workspace unitary. -/
  initB : Y → (EuclideanSpace ℂ (Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dB))
  /-- Alternating Alice/Bob channel round unitaries. -/
  rounds : List ((X → (EuclideanSpace ℂ (Fin dA × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA × Bool))) ×
    (Y → (EuclideanSpace ℂ (Bool × Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin dB))))
  /-- Bob's final local unitary before measurement. -/
  finalB : Y → (EuclideanSpace ℂ (Bool × Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin dB))
  /-- Bob's acceptance set on `(channel, workspace)`. -/
  accept : Y → Finset (Bool × Fin dB)

namespace AltQuantumProto

variable {X Y : Type*}

/-- Embed an alternating protocol into `QuantumProtocol`. -/
@[expose] noncomputable def toQuantumProtocol (A : AltQuantumProto X Y) : QuantumProtocol X Y where
  dA := A.dA
  dB := A.dB
  init := WithLp.toLp 2 fun p ↦ A.initA_vec.ofLp p.1 * A.initB_vec.ofLp p.2
  norm_init := by
    have hsq : ‖WithLp.toLp 2 (fun p : Fin A.dA × Fin A.dB ↦
        A.initA_vec.ofLp p.1 * A.initB_vec.ofLp p.2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [norm_mul, mul_pow]
      have hfa : ∀ a : Fin A.dA,
          ∑ b : Fin A.dB, ‖A.initA_vec.ofLp a‖ ^ 2 * ‖A.initB_vec.ofLp b‖ ^ 2 =
            ‖A.initA_vec.ofLp a‖ ^ 2 := fun a ↦ by
        rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, A.norm_initB, one_pow, mul_one]
      simp_rw [hfa, ← EuclideanSpace.norm_sq_eq, A.norm_initA, one_pow]
    nlinarith [norm_nonneg (WithLp.toLp 2 fun p : Fin A.dA × Fin A.dB ↦
      A.initA_vec.ofLp p.1 * A.initB_vec.ofLp p.2)]
  initA := A.initA
  initB := A.initB
  steps := A.rounds.flatMap fun r ↦ [.alice r.1, .bob r.2]
  finalB := A.finalB
  accept := A.accept

theorem isUnentangled (A : AltQuantumProto X Y) : A.toQuantumProtocol.IsUnentangled :=
  ⟨A.initA_vec, A.initB_vec, A.norm_initA, A.norm_initB, fun _ _ ↦ rfl⟩

@[simp] theorem cost_toQuantumProtocol (A : AltQuantumProto X Y) :
    A.toQuantumProtocol.cost = 2 * A.rounds.length := by
  change (A.rounds.flatMap fun r ↦ [QuantumStep.alice r.1, QuantumStep.bob r.2]).length = _
  rw [List.length_flatMap]
  induction A.rounds with
  | nil => simp
  | cons _ _ ih => simp; omega

/-- Convert any unentangled `QuantumProtocol` into an `AltQuantumProto` with
`rounds.length = P.cost`. -/
@[expose] noncomputable def ofQuantumProtocol (P : QuantumProtocol X Y) (hU : P.IsUnentangled) :
    AltQuantumProto X Y where
  dA := P.dA
  dB := P.dB
  initA_vec := hU.choose
  initB_vec := hU.choose_spec.choose
  norm_initA := hU.choose_spec.choose_spec.1
  norm_initB := hU.choose_spec.choose_spec.2.1
  initA := P.initA
  initB := P.initB
  rounds := P.steps.map fun
    | .alice U => (U, fun _ ↦ LinearIsometryEquiv.refl _ _)
    | .bob V => (fun _ ↦ LinearIsometryEquiv.refl _ _, V)
  finalB := P.finalB
  accept := P.accept

@[simp] theorem rounds_length_ofQuantumProtocol (P : QuantumProtocol X Y) (hU : P.IsUnentangled) :
    (ofQuantumProtocol P hU).rounds.length = P.cost := by
  change (P.steps.map _).length = P.steps.length
  exact List.length_map _

theorem acceptProb_ofQuantumProtocol (P : QuantumProtocol X Y) (hU : P.IsUnentangled)
    (x : X) (y : Y) :
    (ofQuantumProtocol P hU).toQuantumProtocol.acceptProb x y = P.acceptProb x y := by
  let conv : QuantumStep X Y P.dA P.dB →
      (X → EuclideanSpace ℂ (Fin P.dA × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin P.dA × Bool)) ×
      (Y → EuclideanSpace ℂ (Bool × Fin P.dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin P.dB)) := fun
    | .alice U => (U, fun _ ↦ LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Bool × Fin P.dB)))
    | .bob V => (fun _ ↦ LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin P.dA × Bool)), V)
  have hsteps : ∀ (l : List (QuantumStep X Y P.dA P.dB))
      (ψ : EuclideanSpace ℂ (Fin P.dA × Bool × Fin P.dB)),
      stepsUnitary x y ((l.map conv).flatMap fun r ↦ [.alice r.1, .bob r.2]) ψ =
      stepsUnitary x y l ψ := by
    intro l
    induction l with
    | nil => intro ψ; rfl
    | cons s rest ih =>
      intro ψ
      cases s with
      | alice U =>
        change stepsUnitary x y _ (liftBobChannelEquiv
          (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Bool × Fin P.dB)))
          (liftAliceChannelEquiv (U x) ψ)) = stepsUnitary x y rest (liftAliceChannelEquiv (U x) ψ)
        have hid : liftBobChannelEquiv
            (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Bool × Fin P.dB)))
            (liftAliceChannelEquiv (U x) ψ) = liftAliceChannelEquiv (U x) ψ := by
          ext ⟨a, c, b⟩; rfl
        rw [hid]
        exact ih _
      | bob V =>
        change stepsUnitary x y _ (liftBobChannelEquiv (V y)
          (liftAliceChannelEquiv
            (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin P.dA × Bool))) ψ)) =
          stepsUnitary x y rest (liftBobChannelEquiv (V y) ψ)
        have hid : liftAliceChannelEquiv
            (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin P.dA × Bool))) ψ = ψ := by
          ext ⟨a, c, b⟩; rfl
        rw [hid]
        exact ih _
  have hinit : (ofQuantumProtocol P hU).toQuantumProtocol.initState = P.initState := by
    ext ⟨a, c, b⟩
    change (if c then (0 : ℂ) else hU.choose.ofLp a * hU.choose_spec.choose.ofLp b) =
      if c then (0 : ℂ) else P.init.ofLp (a, b)
    rw [← hU.choose_spec.choose_spec.2.2 a b]
  have hfin : (ofQuantumProtocol P hU).toQuantumProtocol.finalState x y = P.finalState x y := by
    rw [QuantumProtocol.finalState_def, QuantumProtocol.finalState_def]
    dsimp only [ofQuantumProtocol, toQuantumProtocol] at hinit ⊢
    rw [foldl_applyStep_eq_stepsUnitary, foldl_applyStep_eq_stepsUnitary, hinit]
    exact congrArg (liftBobChannel (P.finalB y)) (hsteps P.steps _)
  rw [QuantumProtocol.acceptProb_def, QuantumProtocol.acceptProb_def, hfin]; rfl

/-- Pad an `AltQuantumProto` with identity rounds up to length `m`. -/
@[expose] noncomputable def pad (m : ℕ) (A : AltQuantumProto X Y) : AltQuantumProto X Y where
  dA := A.dA
  dB := A.dB
  initA_vec := A.initA_vec
  initB_vec := A.initB_vec
  norm_initA := A.norm_initA
  norm_initB := A.norm_initB
  initA := A.initA
  initB := A.initB
  rounds := A.rounds ++
    List.replicate (m - A.rounds.length)
      (fun _ ↦ LinearIsometryEquiv.refl _ _, fun _ ↦ LinearIsometryEquiv.refl _ _)
  finalB := A.finalB
  accept := A.accept

theorem rounds_length_pad (m : ℕ) (A : AltQuantumProto X Y) :
    (A.pad m).rounds.length = max m A.rounds.length := by
  dsimp only [pad]
  erw [List.length_append, List.length_replicate]
  change A.rounds.length + (m - A.rounds.length) = max m A.rounds.length
  omega

theorem acceptProb_pad (m : ℕ) (A : AltQuantumProto X Y) (x : X) (y : Y) :
    (A.pad m).toQuantumProtocol.acceptProb x y = A.toQuantumProtocol.acceptProb x y := by
  have hid : ∀ k (ψ : EuclideanSpace ℂ (Fin A.dA × Bool × Fin A.dB)),
      stepsUnitary x y ((List.replicate k
        (fun _ ↦ LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin A.dA × Bool)),
         fun _ ↦ LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Bool × Fin A.dB)))).flatMap
        fun r ↦ [.alice r.1, .bob r.2]) ψ = ψ := by
    intro k
    induction k with
    | zero => intro ψ; rfl
    | succ k ih =>
      intro ψ
      rw [List.replicate_succ, List.flatMap_cons]
      have h1 : stepEquiv x y (.alice fun _ ↦ LinearIsometryEquiv.refl _ _) ψ = ψ := by
        ext ⟨a, c, b⟩; rfl
      have h2 : stepEquiv x y (.bob fun _ ↦ LinearIsometryEquiv.refl _ _) ψ = ψ := by
        ext ⟨a, c, b⟩; rfl
      change stepsUnitary x y _ (stepEquiv x y (.bob _) (stepEquiv x y (.alice _) ψ)) = ψ
      rw [h1, h2]
      exact ih ψ
  have hfin : (A.pad m).toQuantumProtocol.finalState x y = A.toQuantumProtocol.finalState x y := by
    rw [QuantumProtocol.finalState_def, QuantumProtocol.finalState_def]
    dsimp only [toQuantumProtocol, pad]
    rw [foldl_applyStep_eq_stepsUnitary, foldl_applyStep_eq_stepsUnitary,
      List.flatMap_append, stepsUnitary_append, hid]; rfl
  rw [QuantumProtocol.acceptProb_def, QuantumProtocol.acceptProb_def, hfin]; rfl

/-- Constant Boolean leaf `AltQuantumProto` with `0` communication rounds. -/
@[expose] noncomputable def altLeaf (v : Bool) : AltQuantumProto X Y where
  dA := 1
  dB := 1
  initA_vec := ketBasis 0
  initB_vec := ketBasis 0
  norm_initA := norm_ketBasis 0
  norm_initB := norm_ketBasis 0
  initA := fun _ ↦ LinearIsometryEquiv.refl _ _
  initB := fun _ ↦ LinearIsometryEquiv.refl _ _
  rounds := []
  finalB := fun _ ↦ LinearIsometryEquiv.refl _ _
  accept := fun _ ↦ if v then {(false, 0)} else ∅

@[simp] theorem rounds_length_altLeaf (v : Bool) :
    (altLeaf v : AltQuantumProto X Y).rounds.length = 0 :=
  rfl

theorem acceptProb_eq_sum_univ (P : QuantumProtocol X Y) (x : X) (y : Y) :
    P.acceptProb x y =
      ∑ p : Fin P.dA × Bool × Fin P.dB,
        if (p.2.1, p.2.2) ∈ P.accept y then ‖(P.finalState x y).ofLp p‖ ^ 2 else 0 := by
  classical
  rw [QuantumProtocol.acceptProb_def, measureProb, Finset.sum_filter]

theorem acceptProb_altLeaf (v : Bool) (x : X) (y : Y) :
    (altLeaf v : AltQuantumProto X Y).toQuantumProtocol.acceptProb x y = if v then 1 else 0 := by
  classical
  have hfin : (altLeaf v : AltQuantumProto X Y).toQuantumProtocol.finalState x y =
      ketBasis ((0 : Fin 1), false, (0 : Fin 1)) := by
    let P := (altLeaf v : AltQuantumProto X Y).toQuantumProtocol
    change P.finalState x y = ketBasis ((0 : Fin 1), false, (0 : Fin 1))
    ext ⟨a, c, b⟩
    have hst : P.steps = [] := rfl
    rw [QuantumProtocol.finalState_def, hst, List.foldl_nil, liftBobChannel_apply]
    simp_rw [liftBobWorkspace_apply, liftAliceWorkspace_apply, QuantumProtocol.initState_apply]
    dsimp [P, AltQuantumProto.toQuantumProtocol, altLeaf] at a b ⊢
    change (if c = true then 0 else (ketBasis (0 : Fin 1)).ofLp a * (ketBasis (0 : Fin 1)).ofLp b) =
      (ketBasis ((0 : Fin 1), false, (0 : Fin 1))).ofLp (a, c, b)
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    cases c <;> simp [ketBasis_apply]
  rw [AltQuantumProto.acceptProb_eq_sum_univ]
  dsimp only [altLeaf, toQuantumProtocol] at hfin ⊢
  rw [hfin, Finset.sum_eq_single ((0 : Fin 1), false, (0 : Fin 1))]
  · cases v
    · simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff]
      intro h; exact absurd h (Finset.notMem_empty _)
    · simp only [↓reduceIte, ite_eq_left_iff, ketBasis_apply, norm_one, one_pow]
      intro h; exact absurd (Finset.mem_singleton_self _) h
  · intro r _ hr
    simp only [ketBasis_apply, hr, ↓reduceIte, norm_zero, zero_pow two_ne_zero, ite_self]
  · intro h; exact absurd (mem_univ _) h
end AltQuantumProto

/-! ### Part 3: Generalized Product-Space Protocol Bridge (`genFinalState`) -/

section GenBridge

/-- Lift Alice's workspace unitary to act on the `α` factor of `α × Bool × β`. -/
@[expose] noncomputable def genLiftAliceWs {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (α × Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool × β) where
  toFun ψ := WithLp.toLp 2 fun p ↦ (U (WithLp.toLp 2 fun a ↦ ψ.ofLp (a, p.2.1, p.2.2))).ofLp p.1
  invFun ψ := WithLp.toLp 2 fun p ↦ (U.symm (WithLp.toLp 2 fun a ↦ ψ.ofLp (a, p.2.1,
    p.2.2))).ofLp p.1
  left_inv ψ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun a' ↦ (U (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (a'', c, b))).ofLp a') =
        U (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (a'', c, b)) := rfl
    change (U.symm _).ofLp a = ψ.ofLp (a, c, b); rw [h, U.symm_apply_apply]
  right_inv ψ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun a' ↦
        (U.symm (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (a'', c, b))).ofLp a') =
        U.symm (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (a'', c, b)) := rfl
    change (U _).ofLp a = ψ.ofLp (a, c, b); rw [h, U.apply_symm_apply]
  map_add' ψ₁ ψ₂ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun a' ↦ (ψ₁ + ψ₂).ofLp (a', c, b)) =
        (WithLp.toLp 2 fun a' ↦ ψ₁.ofLp (a', c, b)) +
        (WithLp.toLp 2 fun a' ↦ ψ₂.ofLp (a', c, b)) := rfl
    change (U _).ofLp a = (U _).ofLp a + (U _).ofLp a; rw [h, U.map_add]; rfl
  map_smul' r ψ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun a' ↦ (r • ψ).ofLp (a', c, b)) =
        r • (WithLp.toLp 2 fun a' ↦ ψ.ofLp (a', c, b)) := rfl
    change (U _).ofLp a = r * (U _).ofLp a; rw [h, U.map_smul]; rfl
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun p : α × Bool × β ↦
        (U (WithLp.toLp 2 fun a ↦ ψ.ofLp (a, p.2.1, p.2.2))).ofLp p.1)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have := congrArg (· ^ 2) (U.norm_map (WithLp.toLp 2 fun a ↦ ψ.ofLp (a, c, b)))
      simpa only [EuclideanSpace.norm_sq_eq, PiLp.toLp_apply] using this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Lift Bob's workspace unitary to act on the `β` factor of `α × Bool × β`. -/
@[expose] noncomputable def genLiftBobWs {α β : Type*} [Fintype α] [Fintype β]
    (V : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) :
    EuclideanSpace ℂ (α × Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool × β) where
  toFun ψ := WithLp.toLp 2 fun p ↦ (V (WithLp.toLp 2 fun b ↦ ψ.ofLp (p.1, p.2.1, b))).ofLp p.2.2
  invFun ψ := WithLp.toLp 2 fun p ↦ (V.symm (WithLp.toLp 2 fun b ↦ ψ.ofLp (p.1, p.2.1,
    b))).ofLp p.2.2
  left_inv ψ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun b' ↦ (V (WithLp.toLp 2 fun b'' ↦ ψ.ofLp (a, c, b''))).ofLp b') =
        V (WithLp.toLp 2 fun b'' ↦ ψ.ofLp (a, c, b'')) := rfl
    change (V.symm _).ofLp b = ψ.ofLp (a, c, b); rw [h, V.symm_apply_apply]
  right_inv ψ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun b' ↦
        (V.symm (WithLp.toLp 2 fun b'' ↦ ψ.ofLp (a, c, b''))).ofLp b') =
        V.symm (WithLp.toLp 2 fun b'' ↦ ψ.ofLp (a, c, b'')) := rfl
    change (V _).ofLp b = ψ.ofLp (a, c, b); rw [h, V.apply_symm_apply]
  map_add' ψ₁ ψ₂ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun b' ↦ (ψ₁ + ψ₂).ofLp (a, c, b')) =
        (WithLp.toLp 2 fun b' ↦ ψ₁.ofLp (a, c, b')) +
        (WithLp.toLp 2 fun b' ↦ ψ₂.ofLp (a, c, b')) := rfl
    change (V _).ofLp b = (V _).ofLp b + (V _).ofLp b; rw [h, V.map_add]; rfl
  map_smul' r ψ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun b' ↦ (r • ψ).ofLp (a, c, b')) =
        r • (WithLp.toLp 2 fun b' ↦ ψ.ofLp (a, c, b')) := rfl
    change (V _).ofLp b = r * (V _).ofLp b; rw [h, V.map_smul]; rfl
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun p : α × Bool × β ↦
        (V (WithLp.toLp 2 fun b ↦ ψ.ofLp (p.1, p.2.1, b))).ofLp p.2.2)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      have := congrArg (· ^ 2) (V.norm_map (WithLp.toLp 2 fun b ↦ ψ.ofLp (a, c, b)))
      simpa only [EuclideanSpace.norm_sq_eq, PiLp.toLp_apply] using this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Lift Alice's channel unitary to act on `α × Bool` inside `α × Bool × β`. -/
@[expose] noncomputable def genLiftAliceCh {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool)) :
    EuclideanSpace ℂ (α × Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool × β) where
  toFun ψ := WithLp.toLp 2 fun p ↦
    (U (WithLp.toLp 2 fun q : α × Bool ↦ ψ.ofLp (q.1, q.2, p.2.2))).ofLp (p.1, p.2.1)
  invFun ψ := WithLp.toLp 2 fun p ↦
    (U.symm (WithLp.toLp 2 fun q : α × Bool ↦ ψ.ofLp (q.1, q.2, p.2.2))).ofLp (p.1, p.2.1)
  left_inv ψ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun q : α × Bool ↦
        (U (WithLp.toLp 2 fun q' : α × Bool ↦ ψ.ofLp (q'.1, q'.2, b))).ofLp q) =
        U (WithLp.toLp 2 fun q' : α × Bool ↦ ψ.ofLp (q'.1, q'.2, b)) := rfl
    change (U.symm _).ofLp (a, c) = ψ.ofLp (a, c, b); rw [h, U.symm_apply_apply]
  right_inv ψ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun q : α × Bool ↦
        (U.symm (WithLp.toLp 2 fun q' : α × Bool ↦ ψ.ofLp (q'.1, q'.2, b))).ofLp q) =
        U.symm (WithLp.toLp 2 fun q' : α × Bool ↦ ψ.ofLp (q'.1, q'.2, b)) := rfl
    change (U _).ofLp (a, c) = ψ.ofLp (a, c, b); rw [h, U.apply_symm_apply]
  map_add' ψ₁ ψ₂ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun q : α × Bool ↦ (ψ₁ + ψ₂).ofLp (q.1, q.2, b)) =
        (WithLp.toLp 2 fun q : α × Bool ↦ ψ₁.ofLp (q.1, q.2, b)) +
        (WithLp.toLp 2 fun q : α × Bool ↦ ψ₂.ofLp (q.1, q.2, b)) := rfl
    change (U _).ofLp (a, c) = (U _).ofLp (a, c) + (U _).ofLp (a, c); rw [h, U.map_add]; rfl
  map_smul' r ψ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun q : α × Bool ↦ (r • ψ).ofLp (q.1, q.2, b)) =
        r • (WithLp.toLp 2 fun q : α × Bool ↦ ψ.ofLp (q.1, q.2, b)) := rfl
    change (U _).ofLp (a, c) = r * (U _).ofLp (a, c); rw [h, U.map_smul]; rfl
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun p : α × Bool × β ↦
        (U (WithLp.toLp 2 fun q : α × Bool ↦ ψ.ofLp (q.1, q.2, p.2.2))).ofLp (p.1, p.2.1))‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hcomm (f : α → Bool → β → ℝ) :
          ∑ a, ∑ c, ∑ b, f a c b = ∑ b, ∑ a, ∑ c, f a c b := by
        calc ∑ a, ∑ c, ∑ b, f a c b
            = ∑ a, ∑ b, ∑ c, f a c b := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ b, ∑ a, ∑ c, f a c b := Finset.sum_comm
      rw [hcomm, hcomm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have := congrArg (· ^ 2) (U.norm_map (WithLp.toLp 2 fun q : α × Bool ↦ ψ.ofLp (q.1, q.2, b)))
      simpa only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, PiLp.toLp_apply] using this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Lift Bob's channel unitary to act on `Bool × β` inside `α × Bool × β`. -/
@[expose] noncomputable def genLiftBobCh {α β : Type*} [Fintype α] [Fintype β]
    (V : EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)) :
    EuclideanSpace ℂ (α × Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool × β) where
  toFun ψ := WithLp.toLp 2 fun p ↦
    (V (WithLp.toLp 2 fun q : Bool × β ↦ ψ.ofLp (p.1, q.1, q.2))).ofLp (p.2.1, p.2.2)
  invFun ψ := WithLp.toLp 2 fun p ↦
    (V.symm (WithLp.toLp 2 fun q : Bool × β ↦ ψ.ofLp (p.1, q.1, q.2))).ofLp (p.2.1, p.2.2)
  left_inv ψ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun q : Bool × β ↦
        (V (WithLp.toLp 2 fun q' : Bool × β ↦ ψ.ofLp (a, q'.1, q'.2))).ofLp q) =
        V (WithLp.toLp 2 fun q' : Bool × β ↦ ψ.ofLp (a, q'.1, q'.2)) := rfl
    change (V.symm _).ofLp (c, b) = ψ.ofLp (a, c, b); rw [h, V.symm_apply_apply]
  right_inv ψ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun q : Bool × β ↦
        (V.symm (WithLp.toLp 2 fun q' : Bool × β ↦ ψ.ofLp (a, q'.1, q'.2))).ofLp q) =
        V.symm (WithLp.toLp 2 fun q' : Bool × β ↦ ψ.ofLp (a, q'.1, q'.2)) := rfl
    change (V _).ofLp (c, b) = ψ.ofLp (a, c, b); rw [h, V.apply_symm_apply]
  map_add' ψ₁ ψ₂ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun q : Bool × β ↦ (ψ₁ + ψ₂).ofLp (a, q.1, q.2)) =
        (WithLp.toLp 2 fun q : Bool × β ↦ ψ₁.ofLp (a, q.1, q.2)) +
        (WithLp.toLp 2 fun q : Bool × β ↦ ψ₂.ofLp (a, q.1, q.2)) := rfl
    change (V _).ofLp (c, b) = (V _).ofLp (c, b) + (V _).ofLp (c, b); rw [h, V.map_add]; rfl
  map_smul' r ψ := by
    ext ⟨a, c, b⟩
    have h : (WithLp.toLp 2 fun q : Bool × β ↦ (r • ψ).ofLp (a, q.1, q.2)) =
        r • (WithLp.toLp 2 fun q : Bool × β ↦ ψ.ofLp (a, q.1, q.2)) := rfl
    change (V _).ofLp (c, b) = r * (V _).ofLp (c, b); rw [h, V.map_smul]; rfl
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun p : α × Bool × β ↦
        (V (WithLp.toLp 2 fun q : Bool × β ↦ ψ.ofLp (p.1, q.1, q.2))).ofLp (p.2.1, p.2.2))‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have := congrArg (· ^ 2) (V.norm_map (WithLp.toLp 2 fun q : Bool × β ↦ ψ.ofLp (a, q.1, q.2)))
      simpa only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, PiLp.toLp_apply] using this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem genLiftAliceWs_ofLp {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (ψ : EuclideanSpace ℂ (α × Bool × β)) (a : α) (c : Bool) (b : β) :
    (genLiftAliceWs U ψ).ofLp (a, c, b) =
      (U (WithLp.toLp 2 fun a' ↦ ψ.ofLp (a', c, b))).ofLp a := rfl

theorem genLiftBobWs_ofLp {α β : Type*} [Fintype α] [Fintype β]
    (V : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    (ψ : EuclideanSpace ℂ (α × Bool × β)) (a : α) (c : Bool) (b : β) :
    (genLiftBobWs V ψ).ofLp (a, c, b) =
      (V (WithLp.toLp 2 fun b' ↦ ψ.ofLp (a, c, b'))).ofLp b := rfl

theorem genLiftAliceCh_ofLp {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))
    (ψ : EuclideanSpace ℂ (α × Bool × β)) (a : α) (c : Bool) (b : β) :
    (genLiftAliceCh U ψ).ofLp (a, c, b) =
      (U (WithLp.toLp 2 fun q : α × Bool ↦ ψ.ofLp (q.1, q.2, b))).ofLp (a, c) := rfl

theorem genLiftBobCh_ofLp {α β : Type*} [Fintype α] [Fintype β]
    (V : EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β))
    (ψ : EuclideanSpace ℂ (α × Bool × β)) (a : α) (c : Bool) (b : β) :
    (genLiftBobCh V ψ).ofLp (a, c, b) =
      (V (WithLp.toLp 2 fun q : Bool × β ↦ ψ.ofLp (a, q.1, q.2))).ofLp (c, b) := rfl

/-- Apply a list of generalized `[alice, bob]` rounds on `EuclideanSpace ℂ (α × Bool × β)`. -/
@[expose] noncomputable def genRoundsState {X Y α β : Type*} [Fintype α] [Fintype β] (x : X)
    (y : Y) :
    List ((X → (EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))) ×
      (Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))) →
    EuclideanSpace ℂ (α × Bool × β) → EuclideanSpace ℂ (α × Bool × β)
  | [], ψ => ψ
  | r :: rs, ψ => genRoundsState x y rs (genLiftBobCh (r.2 y) (genLiftAliceCh (r.1 x) ψ))

theorem genRoundsState_nil {X Y α β : Type*} [Fintype α] [Fintype β] (x : X) (y : Y)
    (ψ : EuclideanSpace ℂ (α × Bool × β)) :
    genRoundsState x y [] ψ = ψ := rfl

theorem genRoundsState_cons {X Y α β : Type*} [Fintype α] [Fintype β] (x : X) (y : Y)
    (r : (X → (EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))) ×
      (Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β))))
    (rs : List ((X → (EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))) ×
      (Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))))
    (ψ : EuclideanSpace ℂ (α × Bool × β)) :
    genRoundsState x y (r :: rs) ψ =
      genRoundsState x y rs (genLiftBobCh (r.2 y) (genLiftAliceCh (r.1 x) ψ)) := rfl

theorem genRoundsState_append {X Y α β : Type*} [Fintype α] [Fintype β] (x : X) (y : Y)
    (l₁ l₂ : List ((X → (EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))) ×
      (Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))))
    (ψ : EuclideanSpace ℂ (α × Bool × β)) :
    genRoundsState x y (l₁ ++ l₂) ψ = genRoundsState x y l₂ (genRoundsState x y l₁ ψ) := by
  induction l₁ generalizing ψ with
  | nil => rfl
  | cons _ _ ih => exact ih _

/-- Initial product state `|initA_vec⟩ ⊗ |false⟩ ⊗ |initB_vec⟩` in `mkAltProto` space. -/
@[expose] noncomputable def genInitState {α β : Type*}
    (initA_vec : EuclideanSpace ℂ α) (initB_vec : EuclideanSpace ℂ β) :
    EuclideanSpace ℂ (α × Bool × β) :=
  WithLp.toLp 2 fun p ↦ if p.2.1 then 0 else initA_vec.ofLp p.1 * initB_vec.ofLp p.2.2

theorem genInitState_ofLp {α β : Type*}
    (initA_vec : EuclideanSpace ℂ α) (initB_vec : EuclideanSpace ℂ β) (a : α) (c : Bool) (b : β) :
    (genInitState initA_vec initB_vec).ofLp (a, c, b) =
      if c then 0 else initA_vec.ofLp a * initB_vec.ofLp b := rfl

/-- Final unmeasured quantum state on `α × Bool × β` for generalized alternating protocols. -/
@[expose] noncomputable def genFinalState {X Y α β : Type*} [Fintype α] [Fintype β]
    (initA_vec : EuclideanSpace ℂ α) (initB_vec : EuclideanSpace ℂ β)
    (initA : X → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (initB : Y → (EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β))
    (rounds : List ((X → (EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))) ×
      (Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))))
    (finalB : Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))
    (x : X) (y : Y) : EuclideanSpace ℂ (α × Bool × β) :=
  let ψ₀ := genLiftBobWs (initB y) (genLiftAliceWs (initA x) (genInitState initA_vec initB_vec))
  genLiftBobCh (finalB y) (genRoundsState x y rounds ψ₀)

theorem genFinalState_def {X Y α β : Type*} [Fintype α] [Fintype β]
    (initA_vec : EuclideanSpace ℂ α) (initB_vec : EuclideanSpace ℂ β)
    (initA : X → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (initB : Y → (EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β))
    (rounds : List ((X → (EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))) ×
      (Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))))
    (finalB : Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))
    (x : X) (y : Y) :
    genFinalState initA_vec initB_vec initA initB rounds finalB x y =
      genLiftBobCh (finalB y) (genRoundsState x y rounds
        (genLiftBobWs (initB y) (genLiftAliceWs (initA x) (genInitState initA_vec initB_vec)))) :=
  rfl

/-- Compile an `AltQuantumProto` over arbitrary finite types `(α, β)` via `eA`, `eB`. -/
@[expose] noncomputable def mkAltProto {X Y α β : Type*} [Fintype α] [Fintype β]
    (eA : α ≃ Fin (Fintype.card α)) (eB : β ≃ Fin (Fintype.card β))
    (initA_vec : EuclideanSpace ℂ α) (initB_vec : EuclideanSpace ℂ β)
    (hA : ‖initA_vec‖ = 1) (hB : ‖initB_vec‖ = 1)
    (initA : X → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (initB : Y → (EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β))
    (rounds : List ((X → (EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))) ×
      (Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))))
    (finalB : Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))
    (accept : Y → Finset (Bool × β)) : AltQuantumProto X Y where
  dA := Fintype.card α
  dB := Fintype.card β
  initA_vec := equivUnitary eA initA_vec
  initB_vec := equivUnitary eB initB_vec
  norm_initA := (equivUnitary eA).norm_map initA_vec ▸ hA
  norm_initB := (equivUnitary eB).norm_map initB_vec ▸ hB
  initA := fun x ↦ conjUnitary eA (initA x)
  initB := fun y ↦ conjUnitary eB (initB y)
  rounds := rounds.map fun r ↦
    (fun x ↦ conjUnitary (eA.prodCongr (Equiv.refl Bool)) (r.1 x),
     fun y ↦ conjUnitary ((Equiv.refl Bool).prodCongr eB) (r.2 y))
  finalB := fun y ↦ conjUnitary ((Equiv.refl Bool).prodCongr eB) (finalB y)
  accept := fun y ↦ (accept y).map ((Equiv.refl Bool).prodCongr eB).toEmbedding

@[simp] theorem rounds_length_mkAltProto {X Y α β : Type*} [Fintype α] [Fintype β]
    (eA : α ≃ Fin (Fintype.card α)) (eB : β ≃ Fin (Fintype.card β))
    (initA_vec : EuclideanSpace ℂ α) (initB_vec : EuclideanSpace ℂ β)
    (hA : ‖initA_vec‖ = 1) (hB : ‖initB_vec‖ = 1)
    (initA : X → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (initB : Y → (EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β))
    (rounds : List ((X → (EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))) ×
      (Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))))
    (finalB : Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))
    (accept : Y → Finset (Bool × β)) :
    (mkAltProto eA eB initA_vec initB_vec hA hB initA initB rounds finalB accept).rounds.length =
      rounds.length :=
  List.length_map _

private theorem equivUnitary_genLiftAliceWs {α β : Type*} [Fintype α] [Fintype β]
    (eA : α ≃ Fin (Fintype.card α)) (eB : β ≃ Fin (Fintype.card β))
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ (α × Bool × β)) :
    equivUnitary (eA.prodCongr ((Equiv.refl Bool).prodCongr eB)) (genLiftAliceWs U ψ) =
      liftAliceWorkspace (conjUnitary eA U)
        (equivUnitary (eA.prodCongr ((Equiv.refl Bool).prodCongr eB)) ψ) := by
  ext ⟨a, c, b⟩
  change (U (WithLp.toLp 2 fun a' ↦ ψ.ofLp (a', c, eB.symm b))).ofLp (eA.symm a) =
    (U (WithLp.toLp 2 fun a' ↦ ψ.ofLp (eA.symm (eA a'), c, eB.symm b))).ofLp (eA.symm a)
  have harg : (WithLp.toLp 2 fun a' ↦ ψ.ofLp (a', c, eB.symm b)) =
      (WithLp.toLp 2 fun a' ↦ ψ.ofLp (eA.symm (eA a'), c, eB.symm b)) := by
    ext a'; simp
  rw [harg]

private theorem equivUnitary_genLiftBobWs {α β : Type*} [Fintype α] [Fintype β]
    (eA : α ≃ Fin (Fintype.card α)) (eB : β ≃ Fin (Fintype.card β))
    (V : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) (ψ : EuclideanSpace ℂ (α × Bool × β)) :
    equivUnitary (eA.prodCongr ((Equiv.refl Bool).prodCongr eB)) (genLiftBobWs V ψ) =
      liftBobWorkspace (conjUnitary eB V)
        (equivUnitary (eA.prodCongr ((Equiv.refl Bool).prodCongr eB)) ψ) := by
  ext ⟨a, c, b⟩
  change (V (WithLp.toLp 2 fun b' ↦ ψ.ofLp (eA.symm a, c, b'))).ofLp (eB.symm b) =
    (V (WithLp.toLp 2 fun b' ↦ ψ.ofLp (eA.symm a, c, eB.symm (eB b')))).ofLp (eB.symm b)
  have harg : (WithLp.toLp 2 fun b' ↦ ψ.ofLp (eA.symm a, c, b')) =
      (WithLp.toLp 2 fun b' ↦ ψ.ofLp (eA.symm a, c, eB.symm (eB b'))) := by
    ext b'; simp
  rw [harg]

private theorem equivUnitary_genLiftAliceCh {α β : Type*} [Fintype α] [Fintype β]
    (eA : α ≃ Fin (Fintype.card α)) (eB : β ≃ Fin (Fintype.card β))
    (U : EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))
    (ψ : EuclideanSpace ℂ (α × Bool × β)) :
    equivUnitary (eA.prodCongr ((Equiv.refl Bool).prodCongr eB)) (genLiftAliceCh U ψ) =
      liftAliceChannel (conjUnitary (eA.prodCongr (Equiv.refl Bool)) U)
        (equivUnitary (eA.prodCongr ((Equiv.refl Bool).prodCongr eB)) ψ) := by
  ext ⟨a, c, b⟩
  change (U (WithLp.toLp 2 fun q : α × Bool ↦ ψ.ofLp (q.1, q.2, eB.symm b))).ofLp (eA.symm a, c) =
    (U (WithLp.toLp 2 fun q : α × Bool ↦
      ψ.ofLp (eA.symm (eA q.1), q.2, eB.symm b))).ofLp (eA.symm a, c)
  have harg : (WithLp.toLp 2 fun q : α × Bool ↦ ψ.ofLp (q.1, q.2, eB.symm b)) =
      (WithLp.toLp 2 fun q : α × Bool ↦ ψ.ofLp (eA.symm (eA q.1), q.2, eB.symm b)) := by
    ext q; simp
  rw [harg]

private theorem equivUnitary_genLiftBobCh {α β : Type*} [Fintype α] [Fintype β]
    (eA : α ≃ Fin (Fintype.card α)) (eB : β ≃ Fin (Fintype.card β))
    (V : EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β))
    (ψ : EuclideanSpace ℂ (α × Bool × β)) :
    equivUnitary (eA.prodCongr ((Equiv.refl Bool).prodCongr eB)) (genLiftBobCh V ψ) =
      liftBobChannel (conjUnitary ((Equiv.refl Bool).prodCongr eB) V)
        (equivUnitary (eA.prodCongr ((Equiv.refl Bool).prodCongr eB)) ψ) := by
  ext ⟨a, c, b⟩
  change (V (WithLp.toLp 2 fun q : Bool × β ↦ ψ.ofLp (eA.symm a, q.1, q.2))).ofLp (c, eB.symm b) =
    (V (WithLp.toLp 2 fun q : Bool × β ↦
      ψ.ofLp (eA.symm a, q.1, eB.symm (eB q.2)))).ofLp (c, eB.symm b)
  have harg : (WithLp.toLp 2 fun q : Bool × β ↦ ψ.ofLp (eA.symm a, q.1, q.2)) =
      (WithLp.toLp 2 fun q : Bool × β ↦ ψ.ofLp (eA.symm a, q.1, eB.symm (eB q.2))) := by
    ext q; simp
  rw [harg]
theorem mkAltProto_acceptProb {X Y α β : Type*} [Fintype α] [Fintype β]
    (eA : α ≃ Fin (Fintype.card α)) (eB : β ≃ Fin (Fintype.card β))
    (initA_vec : EuclideanSpace ℂ α) (initB_vec : EuclideanSpace ℂ β)
    (hA : ‖initA_vec‖ = 1) (hB : ‖initB_vec‖ = 1)
    (initA : X → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (initB : Y → (EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β))
    (rounds : List ((X → (EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))) ×
      (Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))))
    (finalB : Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))
    (accept : Y → Finset (Bool × β)) (x : X) (y : Y) :
    (mkAltProto eA eB initA_vec initB_vec hA hB initA initB
        rounds finalB accept).toQuantumProtocol.acceptProb x y =
      measureProb (genFinalState initA_vec initB_vec initA initB rounds finalB x y)
        (@Finset.filter _ (fun p : α × Bool × β ↦ (p.2.1, p.2.2) ∈ accept y)
          (Classical.decPred _) Finset.univ) := by
  classical
  let eTot := eA.prodCongr ((Equiv.refl Bool).prodCongr eB)
  let initSt := genInitState initA_vec initB_vec
  have hinit : (mkAltProto eA eB initA_vec initB_vec hA hB initA initB rounds finalB
      accept).toQuantumProtocol.initState = equivUnitary eTot initSt := by
    ext ⟨a, c, b⟩; rw [QuantumProtocol.initState_apply]; erw [equivUnitary_apply]
    cases c
    · simp only [mkAltProto, AltQuantumProto.toQuantumProtocol, initSt, genInitState, eTot,
        Bool.false_eq_true, ↓reduceIte, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
        Equiv.refl_symm]
      erw [equivUnitary_apply, equivUnitary_apply]; rfl
    · simp [mkAltProto, AltQuantumProto.toQuantumProtocol, initSt, genInitState, eTot]
  have hrounds : ∀ (rs : List ((X →
    (EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))) ×
      (Y → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))))
      (ψ : EuclideanSpace ℂ (α × Bool × β)),
      ((rs.map fun r ↦
        (fun x ↦ conjUnitary (eA.prodCongr (Equiv.refl Bool)) (r.1 x),
         fun y ↦ conjUnitary ((Equiv.refl Bool).prodCongr eB) (r.2 y))).flatMap
        fun r ↦ [QuantumStep.alice r.1, QuantumStep.bob r.2]).foldl
          (fun φ s ↦ applyStep x y s φ) (equivUnitary eTot ψ) =
        equivUnitary eTot (genRoundsState x y rs ψ) := by
    intro rs
    induction rs with
    | nil => intro ψ; rfl
    | cons r rest ih =>
      intro ψ
      simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
        List.foldl_cons]
      have ha : applyStep x y (QuantumStep.alice fun x' ↦
            conjUnitary (eA.prodCongr (Equiv.refl Bool)) (r.1 x')) (equivUnitary eTot ψ) =
          equivUnitary eTot (genLiftAliceCh (r.1 x) ψ) := by
        change liftAliceChannel (conjUnitary (eA.prodCongr (Equiv.refl Bool)) (r.1 x))
            (equivUnitary eTot ψ) = _
        exact (equivUnitary_genLiftAliceCh eA eB (r.1 x) ψ).symm
      have hb : applyStep x y (QuantumStep.bob fun y' ↦
            conjUnitary ((Equiv.refl Bool).prodCongr eB) (r.2 y'))
            (equivUnitary eTot (genLiftAliceCh (r.1 x) ψ)) =
          equivUnitary eTot (genLiftBobCh (r.2 y) (genLiftAliceCh (r.1 x) ψ)) := by
        change liftBobChannel (conjUnitary ((Equiv.refl Bool).prodCongr eB) (r.2 y))
            (equivUnitary eTot (genLiftAliceCh (r.1 x) ψ)) = _
        exact (equivUnitary_genLiftBobCh eA eB (r.2 y) (genLiftAliceCh (r.1 x) ψ)).symm
      rw [ha, hb]
      exact ih (genLiftBobCh (r.2 y) (genLiftAliceCh (r.1 x) ψ))
  have hfin : (mkAltProto eA eB initA_vec initB_vec hA hB initA initB rounds finalB
      accept).toQuantumProtocol.finalState x y =
      equivUnitary eTot (genFinalState initA_vec initB_vec initA initB rounds finalB x y) := by
    rw [QuantumProtocol.finalState_def]
    dsimp only [mkAltProto, AltQuantumProto.toQuantumProtocol] at hinit ⊢
    erw [hinit]
    dsimp only [eTot]
    erw [← equivUnitary_genLiftAliceWs eA eB (initA x) initSt,
      ← equivUnitary_genLiftBobWs eA eB (initB y)]
    change (liftBobChannel (conjUnitary ((Equiv.refl Bool).prodCongr eB) (finalB y)))
        (((rounds.map fun r ↦
          (fun x ↦ conjUnitary (eA.prodCongr (Equiv.refl Bool)) (r.1 x),
           fun y ↦ conjUnitary ((Equiv.refl Bool).prodCongr eB) (r.2 y))).flatMap
          fun r ↦ [QuantumStep.alice r.1, QuantumStep.bob r.2]).foldl
            (fun φ s ↦ applyStep x y s φ)
            (equivUnitary eTot (genLiftBobWs (initB y) (genLiftAliceWs (initA x) initSt)))) = _
    erw [hrounds]
    dsimp only [eTot]
    erw [← equivUnitary_genLiftBobCh eA eB (finalB y)]
    rfl
  rw [AltQuantumProto.acceptProb_eq_sum_univ]
  dsimp only [mkAltProto, AltQuantumProto.toQuantumProtocol] at hfin ⊢
  rw [hfin, measureProb, Finset.sum_filter]
  refine (Fintype.sum_equiv eTot _ _ fun p ↦ ?_).symm
  refine real_ite_congr _ _ ?_ (fun _ ↦ by simp [equivUnitary_apply]) (fun _ ↦ rfl)
  constructor
  · intro hp; erw [Finset.mem_map]; exact ⟨(p.2.1, p.2.2), hp, rfl⟩
  · intro hp; erw [Finset.mem_map] at hp
    rcases hp with ⟨q, hq, hqe⟩
    exact (((Equiv.refl Bool).prodCongr eB).injective (hqe.trans rfl) :
      q = (p.2.1, p.2.2)) ▸ hq
end GenBridge
end Papers.lipics_stacs_2024_39
