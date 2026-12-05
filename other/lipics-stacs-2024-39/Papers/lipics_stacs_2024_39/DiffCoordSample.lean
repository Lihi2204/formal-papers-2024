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
public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.Data.Fintype.Perm
public import Papers.lipics_stacs_2024_39.ClassicalSampling
public import Papers.lipics_stacs_2024_39.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Differing-Coordinate Sampling (Fact 23)

This module formalizes **Fact 23** of Section 3.2 of `lipics-stacs-2024-39`: given strings
`x, y : BitString n` with `x ≠ y`, Alice and Bob sample a nearly uniform differing coordinate
`i ∈ {i | x i ≠ y i}` using `O(log n)` bits of public-coin communication via a random coordinate
permutation combined with a Feige–Raghavan–Peleg–Upfal (FRPU) noisy binary search on an unbounded
leaf-extension chain.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Communication Finset

/-- Binary integer value of a root-to-node path `v` in a depth-`d` binary tree. -/
@[expose] def listBitsVal : ℕ → List Bool → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | d + 1, b :: bs => (if b then 2 ^ d else 0) + listBitsVal d bs

/-- Length-`d` binary root-to-leaf path for index `k < 2 ^ d`. -/
@[expose] def targetPath : (d : ℕ) → ℕ → List Bool
  | 0, _ => []
  | d + 1, k => decide (2 ^ d ≤ k) :: targetPath d (k % 2 ^ d)

theorem targetPath_length (d k : ℕ) : (targetPath d k).length = d := by
  induction d generalizing k with
  | zero => simp [targetPath]
  | succ d ih => simp [targetPath, ih]

theorem listBitsVal_targetPath {d k : ℕ} (hk : k < 2 ^ d) :
    listBitsVal d (targetPath d k) = k := by
  induction d generalizing k with
  | zero => simp only [pow_zero] at hk; simp [listBitsVal]; omega
  | succ d ih =>
    rw [pow_succ'] at hk
    have ih' := ih (Nat.mod_lt k (by positivity : 0 < 2 ^ d))
    simp only [targetPath, listBitsVal, ih']
    by_cases h : 2 ^ d ≤ k
    · simp only [decide_eq_true_eq, h, ↓reduceIte]
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [decide_eq_true_eq, h, ↓reduceIte, zero_add]
      exact Nat.mod_eq_of_lt (by omega)

theorem listBitsVal_nil (d : ℕ) : listBitsVal d [] = 0 := by
  cases d <;> rfl

theorem listBitsVal_append_false {d : ℕ} (v : List Bool) (hv : d ≤ v.length) (b : Bool) :
    listBitsVal d (v ++ [b]) = listBitsVal d v := by
  induction d generalizing v with
  | zero => simp [listBitsVal]
  | succ d ih =>
    cases v with
    | nil => simp at hv
    | cons x xs =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hv
      simp only [List.cons_append, listBitsVal, ih xs hv]

theorem listBitsVal_lt_two_pow (d : ℕ) (v : List Bool) : listBitsVal d v < 2 ^ d := by
  induction d generalizing v with
  | zero => simp [listBitsVal]
  | succ d ih =>
    cases v with
    | nil => simp [listBitsVal]
    | cons b bs =>
      have := ih bs
      simp only [listBitsVal, pow_succ']
      split_ifs <;> omega

theorem listBitsVal_le_self_add (d : ℕ) (v : List Bool) (hv : v.length < d) (b : Bool) :
    listBitsVal d (v ++ [b]) =
      listBitsVal d v + (if b then 2 ^ (d - v.length - 1) else 0) := by
  induction d generalizing v with
  | zero => omega
  | succ d ih =>
    cases v with
    | nil =>
      simp only [List.nil_append, List.length_nil, Nat.sub_zero, Nat.add_sub_cancel, listBitsVal,
        listBitsVal_nil]
      omega
    | cons x xs =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hv
      simp only [List.cons_append, listBitsVal, ih xs hv, List.length_cons,
        Nat.succ_sub_succ_eq_sub]
      omega

/-- Longest common prefix length of two Boolean lists. -/
@[expose] def listLcp : List Bool → List Bool → ℕ
  | b₁ :: r₁, b₂ :: r₂ => if b₁ = b₂ then 1 + listLcp r₁ r₂ else 0
  | _, _ => 0

theorem listLcp_le_left : ∀ v w : List Bool, listLcp v w ≤ v.length
  | [], _ => by simp [listLcp]
  | _ :: _, [] => by simp [listLcp]
  | b₁ :: r₁, b₂ :: r₂ => by
    simp only [listLcp, List.length_cons]
    split_ifs <;> have := listLcp_le_left r₁ r₂ <;> omega

theorem listLcp_le_right : ∀ v w : List Bool, listLcp v w ≤ w.length
  | [], _ => by simp [listLcp]
  | _ :: _, [] => by simp [listLcp]
  | b₁ :: r₁, b₂ :: r₂ => by
    simp only [listLcp, List.length_cons]
    split_ifs <;> have := listLcp_le_right r₁ r₂ <;> omega

theorem listLcp_eq_iff_prefix {d : ℕ} {v w : List Bool} (hw : w.length = d) (hv : v.length ≤ d) :
    listLcp v w = v.length ↔ v <+: w := by
  induction v generalizing w d with
  | nil => simp [listLcp]
  | cons b₁ r₁ ih =>
    cases w with
    | nil => simp at hw hv; omega
    | cons b₂ r₂ =>
      cases d with
      | zero => simp at hw
      | succ d =>
        simp only [List.length_cons, Nat.succ.injEq] at hw
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hv
        simp only [listLcp, List.cons_prefix_cons, List.length_cons]
        split_ifs with hb
        · subst hb
          simp only [← ih hw hv, true_and]
          exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · constructor
          · intro h; simp at h
          · intro h; exact absurd h.1 hb

theorem listLcp_eq_right_iff_prefix {d : ℕ} {v w : List Bool} (hw : w.length = d)
    (hv : d ≤ v.length) :
    listLcp v w = d ↔ w <+: v := by
  induction w generalizing v d with
  | nil => subst hw; simp [listLcp]
  | cons b₂ r₂ ih =>
    cases v with
    | nil => simp at hw hv; omega
    | cons b₁ r₁ =>
      cases d with
      | zero => simp at hw
      | succ d =>
        simp only [List.length_cons, Nat.succ.injEq] at hw
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hv
        simp only [listLcp, List.cons_prefix_cons]
        split_ifs with hb
        · subst hb
          simp only [← ih hw hv, true_and]
          exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · constructor
          · intro h; simp at h
          · intro h; exact absurd h.1.symm hb

theorem listLcp_append_lt {v w : List Bool} (h : listLcp v w < v.length) (b : Bool) :
    listLcp (v ++ [b]) w = listLcp v w := by
  induction v generalizing w with
  | nil => simp at h
  | cons x xs ih =>
    cases w with
    | nil => simp [listLcp]
    | cons y ys =>
      by_cases hxy : x = y
      · simp only [List.cons_append, listLcp, hxy, ↓reduceIte, List.length_cons] at h ⊢
        rw [ih (by omega)]
      · simp [listLcp, hxy]

theorem listLcp_dropLast_lt {v w : List Bool} (h : listLcp v w < v.length) :
    listLcp v.dropLast w = listLcp v w := by
  induction v generalizing w with
  | nil => simp at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases w with
      | nil => simp [listLcp]
      | cons z zs =>
        by_cases hxz : x = z
        · simp [listLcp, hxz] at h
        · simp [listLcp, hxz]
    | cons y ys =>
      cases w with
      | nil => simp [listLcp]
      | cons z zs =>
        have hdrop : (x :: y :: ys).dropLast = x :: (y :: ys).dropLast := rfl
        rw [hdrop]
        by_cases hxz : x = z
        · simp only [listLcp, hxz, ↓reduceIte]
          simp only [listLcp, hxz, ↓reduceIte, List.length_cons] at h
          rw [ih (by simp only [List.length_cons]; omega)]
        · simp [listLcp, hxz]

theorem listLcp_append_eq {d : ℕ} {v w : List Bool} (hw : w.length = d) (hvd : v.length < d)
    (hpref : v <+: w) (b : Bool) :
    listLcp (v ++ [b]) w = v.length + if b = w[v.length]'(by omega) then 1 else 0 := by
  induction v generalizing w d with
  | nil =>
    cases w with
    | nil => simp at hw; omega
    | cons y ys =>
      simp only [List.nil_append, List.length_nil, List.getElem_cons_zero, listLcp]
      by_cases hby : b = y <;> simp [hby]
  | cons x xs ih =>
    cases w with
    | nil => simp at hw; omega
    | cons y ys =>
      cases d with
      | zero => simp at hvd
      | succ d =>
        simp only [List.cons_prefix_cons] at hpref
        rcases hpref with ⟨rfl, hpref'⟩
        simp only [List.length_cons, Nat.succ.injEq] at hw
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hvd
        simp only [List.cons_append, listLcp, ↓reduceIte, ih hw hvd hpref', List.length_cons,
          List.getElem_cons_succ]
        omega

theorem listLcp_append_ge {d : ℕ} {v w : List Bool} (hw : w.length = d) (hv : d ≤ v.length)
    (hpref : w <+: v) (b : Bool) :
    listLcp (v ++ [b]) w = d := by
  have heq : listLcp (v ++ [b]) w ≤ d := hw ▸ listLcp_le_right (v ++ [b]) w
  have hge : d ≤ listLcp (v ++ [b]) w := by
    rw [← hw]
    exact (listLcp_eq_right_iff_prefix rfl (by simp; omega)).mpr
      (hpref.trans (List.prefix_append v [b])) |>.ge
  omega

theorem listLcp_dropLast_pref {d : ℕ} {v w : List Bool} (hw : w.length = d)
    (hv1 : 1 ≤ v.length) (hvd : v.length ≤ d) (hpref : v <+: w) :
    listLcp v.dropLast w = v.length - 1 := by
  have hpref' : v.dropLast <+: w := (List.dropLast_prefix v).trans hpref
  have hlen : v.dropLast.length = v.length - 1 := List.length_dropLast
  have hlcp := (listLcp_eq_iff_prefix hw (by omega)).mpr hpref'
  omega

theorem listLcp_dropLast_ge {d : ℕ} {v w : List Bool} (hw : w.length = d)
    (hv : d ≤ v.length) (hpref : w <+: v) (hd1 : 1 ≤ d) :
    listLcp v.dropLast w = if v.length = d then d - 1 else d := by
  obtain ⟨t, ht⟩ := hpref
  split_ifs with heq
  · have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length ht
      simp only [List.length_append, hw] at this
      omega)
    have hweq : w = v := by rw [← ht, ht0, List.append_nil]
    have hpref' : v <+: w := hweq ▸ List.prefix_refl v
    exact (listLcp_dropLast_pref hw (by omega) (by omega) hpref').trans (by omega)
  · have hgt : d < v.length := by omega
    have ht_ne : t ≠ [] := by
      intro h; subst h; rw [← ht, List.append_nil, hw] at hgt; exact (lt_irrefl d) hgt
    have hdrop : v.dropLast = w ++ t.dropLast := by
      rw [← ht, List.dropLast_append_of_ne_nil ht_ne]
    have hpref_drop : w <+: v.dropLast := ⟨t.dropLast, hdrop.symm⟩
    exact (listLcp_eq_right_iff_prefix hw (by rw [List.length_dropLast]; omega)).mpr hpref_drop

/-- Prefix interval mask `decide (lo ≤ i < hi)` on `Fin m`. -/
@[expose] def intervalMask (m lo hi : ℕ) : BitString m :=
  fun i ↦ decide (lo ≤ i.val ∧ i.val < hi)

/-- Walk state transition given node `v`, tree depth `d`, and `(backtrack, goLeft)` bits.
`(false, _)` = backtrack; `(true, false)` = goLeft / step down; `(true, true)` =
  goRight / step down. -/
@[expose] def walkNextState (d : ℕ) (v : List Bool) (mv : Bool × Bool) : List Bool :=
  if mv.1 then
    if v.length < d then v ++ [mv.2] else v ++ [false]
  else
    v.dropLast

/-- Potential function for noisy binary search with target path `w` of length `d`. -/
@[expose] def walkPotential (d : ℕ) (w v : List Bool) : ℤ :=
  if d ≤ listLcp v w then (v.length : ℤ) - (d : ℤ)
  else 2 * (listLcp v w : ℤ) - (v.length : ℤ) - (d : ℤ)

theorem walkPotential_dropLast_ge (d : ℕ) {w v : List Bool} (hw : w.length = d) (hd : 1 ≤ d) :
    walkPotential d w v - 1 ≤ walkPotential d w v.dropLast := by
  by_cases hv0 : v.length = 0
  · have : v = [] := List.eq_nil_of_length_eq_zero hv0
    subst this
    simp [walkPotential, listLcp]
  · have hv1 : 1 ≤ v.length := Nat.pos_of_ne_zero hv0
    have hlcp_le1 := listLcp_le_left v w
    have hlcp_le2 := listLcp_le_right v w
    rw [hw] at hlcp_le2
    by_cases hlcp_d : d ≤ listLcp v w
    · have hlcp_eq : listLcp v w = d := le_antisymm hlcp_le2 hlcp_d
      have hvd : d ≤ v.length := hlcp_eq ▸ hlcp_le1
      have hpref : w <+: v := (listLcp_eq_right_iff_prefix hw hvd).mp hlcp_eq
      have hdrop_lcp := listLcp_dropLast_ge hw hvd hpref hd
      by_cases heq : v.length = d
      · have hnot : ¬ d ≤ d - 1 := by omega
        simp only [walkPotential, hlcp_d, ↓reduceIte, hdrop_lcp, heq, List.length_dropLast]
        simp only [hnot, ↓reduceIte]
        omega
      · simp only [walkPotential, hlcp_d, ↓reduceIte, hdrop_lcp, heq, le_refl,
          List.length_dropLast]
        omega
    · have hlcp_lt_d : listLcp v w < d := lt_of_not_ge hlcp_d
      by_cases hlcp_v : listLcp v w < v.length
      · have hdrop_lcp := listLcp_dropLast_lt hlcp_v
        simp only [walkPotential, hlcp_d, ↓reduceIte, hdrop_lcp, List.length_dropLast]
        omega
      · have hlcp_eq : listLcp v w = v.length := le_antisymm hlcp_le1 (le_of_not_gt hlcp_v)
        have hvd : v.length ≤ d := hlcp_eq ▸ hlcp_le2
        have hpref : v <+: w := (listLcp_eq_iff_prefix hw hvd).mp hlcp_eq
        have hdrop_lcp := listLcp_dropLast_pref hw hv1 hvd hpref
        have hnot : ¬ d ≤ listLcp v.dropLast w := by rw [hdrop_lcp]; omega
        simp only [walkPotential, hlcp_d, ↓reduceIte, hdrop_lcp, List.length_dropLast]
        split_ifs <;> omega

theorem walkPotential_append_ge (d : ℕ) {w v : List Bool} (hw : w.length = d) (b : Bool) :
    walkPotential d w v - 1 ≤ walkPotential d w (v ++ [b]) := by
  have hlcp_le1 := listLcp_le_left v w
  have hlcp_le2 := listLcp_le_right v w
  rw [hw] at hlcp_le2
  by_cases hlcp_d : d ≤ listLcp v w
  · have hlcp_eq : listLcp v w = d := le_antisymm hlcp_le2 hlcp_d
    have hvd : d ≤ v.length := hlcp_eq ▸ hlcp_le1
    have hpref : w <+: v := (listLcp_eq_right_iff_prefix hw hvd).mp hlcp_eq
    have happ_lcp := listLcp_append_ge hw hvd hpref b
    simp only [walkPotential, hlcp_d, ↓reduceIte, happ_lcp, le_refl, List.length_append,
      List.length_singleton]
    omega
  · by_cases hlcp_v : listLcp v w < v.length
    · have happ_lcp := listLcp_append_lt hlcp_v b
      simp only [walkPotential, hlcp_d, ↓reduceIte, happ_lcp, List.length_append,
        List.length_singleton]
      omega
    · have hlcp_eq : listLcp v w = v.length := le_antisymm hlcp_le1 (le_of_not_gt hlcp_v)
      have hvd : v.length < d := lt_of_le_of_ne (hlcp_eq ▸ hlcp_le2) (fun h ↦ hlcp_d (by omega))
      have hpref : v <+: w := (listLcp_eq_iff_prefix hw hvd.le).mp hlcp_eq
      have happ_lcp := listLcp_append_eq hw hvd hpref b
      simp only [walkPotential, hlcp_d, ↓reduceIte, happ_lcp, List.length_append,
        List.length_singleton]
      split_ifs <;> omega

theorem walkPotential_nextState_ge (d : ℕ) {w v : List Bool} (hw : w.length = d) (hd : 1 ≤ d)
    (mv : Bool × Bool) :
    walkPotential d w v - 1 ≤ walkPotential d w (walkNextState d v mv) := by
  simp only [walkNextState]
  split_ifs
  · exact walkPotential_append_ge d hw mv.2
  · exact walkPotential_append_ge d hw false
  · exact walkPotential_dropLast_ge d hw hd

theorem walkPotential_good_step (d : ℕ) {w v : List Bool} (hw : w.length = d) :
    let mv : Bool × Bool :=
      if h : v.length < d then
        if listLcp v w = v.length then (true, w[v.length]'(by omega)) else (false, false)
      else
        if listLcp v w = d then (true, false) else (false, false)
    walkPotential d w (walkNextState d v mv) = walkPotential d w v + 1 := by
  have hlcp_le1 := listLcp_le_left v w
  have hlcp_le2 := listLcp_le_right v w
  rw [hw] at hlcp_le2
  by_cases hvd : v.length < d
  · by_cases hlcp_v : listLcp v w = v.length
    · have hnot : ¬ d ≤ listLcp v w := by omega
      have hpref : v <+: w := (listLcp_eq_iff_prefix hw hvd.le).mp hlcp_v
      have happ_lcp := listLcp_append_eq hw hvd hpref (w[v.length]'(by omega))
      have hlcp_simp : listLcp (v ++ [w[v.length]'(by omega)]) w = v.length + 1 := by
        rw [happ_lcp]; simp
      simp only [hvd, ↓reduceDIte, hlcp_v, ↓reduceIte, walkNextState, walkPotential,
        hlcp_simp, List.length_append, List.length_singleton]
      split_ifs <;> omega
    · have hlcp_lt : listLcp v w < v.length := lt_of_le_of_ne hlcp_le1 hlcp_v
      have hnot : ¬ d ≤ listLcp v w := by omega
      have hdrop_lcp := listLcp_dropLast_lt hlcp_lt
      simp only [hvd, ↓reduceDIte, hlcp_v, ↓reduceIte, walkNextState, Bool.false_eq_true,
        walkPotential, hnot, hdrop_lcp, List.length_dropLast]
      omega
  · push Not at hvd
    by_cases hlcp_d : listLcp v w = d
    · have hpref : w <+: v := (listLcp_eq_right_iff_prefix hw hvd).mp hlcp_d
      have happ_lcp := listLcp_append_ge hw hvd hpref false
      have hlt : ¬ v.length < d := not_lt_of_ge hvd
      simp only [hlt, ↓reduceDIte, hlcp_d, ↓reduceIte, walkNextState, walkPotential,
        happ_lcp, le_refl, List.length_append, List.length_singleton]
      omega
    · have hlcp_lt_d : listLcp v w < d := lt_of_le_of_ne hlcp_le2 hlcp_d
      have hlcp_lt_v : listLcp v w < v.length := lt_of_lt_of_le hlcp_lt_d hvd
      have hnot : ¬ d ≤ listLcp v w := not_le_of_gt hlcp_lt_d
      have hdrop_lcp := listLcp_dropLast_lt hlcp_lt_v
      have hlt : ¬ v.length < d := not_lt_of_ge hvd
      simp only [hlt, ↓reduceDIte, hlcp_d, ↓reduceIte, walkNextState, Bool.false_eq_true,
        walkPotential, hnot, hdrop_lcp, List.length_dropLast]
      omega

/-- One step's triple of `B`-bit parity masks. -/
abbrev StepMasks (d B : ℕ) : Type :=
  (Fin B → BitString (2 ^ d)) × (Fin B → BitString (2 ^ d)) × (Fin B → BitString (2 ^ d))

/-- Compute the interval bounds `(lo, mid, hi)` for node `v` in the depth-`d` tree. -/
@[expose] def nodeBounds (d : ℕ) (v : List Bool) : ℕ × ℕ × ℕ :=
  let lo := listBitsVal d v
  if v.length < d then
    let half := 2 ^ (d - v.length - 1)
    (lo, lo + half, lo + 2 * half)
  else
    (lo, lo + 1, lo + 1)

/-- Bob's 2-bit move decision at node `v` from Alice's parity bits and Bob's string `y`. -/
@[expose] def bobStepMove (d B : ℕ) (v : List Bool) (y : BitString (2 ^ d))
    (m : StepMasks d B) (a₁ a₂ a₃ : Fin B → Bool) : Bool × Bool :=
  let bnds := nodeBounds d v
  let b₁ : Fin B → Bool := fun j ↦ bitParity (bitAnd y (intervalMask (2 ^ d) 0 bnds.1)) (m.1 j)
  let b₂ : Fin B → Bool :=
    fun j ↦ bitParity (bitAnd y (intervalMask (2 ^ d) bnds.1 bnds.2.2)) (m.2.1 j)
  let b₃ : Fin B → Bool :=
    fun j ↦ bitParity (bitAnd y (intervalMask (2 ^ d) bnds.1 bnds.2.1)) (m.2.2 j)
  let prefEq : Bool := decide (a₁ = b₁)
  let currDiff : Bool := decide (a₂ ≠ b₂)
  let leftDiff : Bool := decide (a₃ ≠ b₃)
  if prefEq && currDiff then
    if v.length < d then (true, !leftDiff) else (true, false)
  else
    (false, false)

/-- Deterministic communication protocol for one step of noisy binary search, sending `3 * B`
bits from Alice and `2` bits from Bob, returning the updated walk node `v'`. -/
@[expose] def noisySearchStepProto {α : Type*} (d B : ℕ) (m : StepMasks d B) (v : List Bool)
    (cont : List Bool → Protocol (BitString (2 ^ d)) (BitString (2 ^ d)) α) :
    Protocol (BitString (2 ^ d)) (BitString (2 ^ d)) α :=
  let bnds := nodeBounds d v
  let m₁ := intervalMask (2 ^ d) 0 bnds.1
  let m₂ := intervalMask (2 ^ d) bnds.1 bnds.2.2
  let m₃ := intervalMask (2 ^ d) bnds.1 bnds.2.1
  Protocol.aliceSend B (fun x j ↦ bitParity (bitAnd x m₁) (m.1 j)) fun a₁ ↦
    Protocol.aliceSend B (fun x j ↦ bitParity (bitAnd x m₂) (m.2.1 j)) fun a₂ ↦
      Protocol.aliceSend B (fun x j ↦ bitParity (bitAnd x m₃) (m.2.2 j)) fun a₃ ↦
        Protocol.bob (fun y ↦ (bobStepMove d B v y m a₁ a₂ a₃).1)
          (Protocol.bob (fun y ↦ (bobStepMove d B v y m a₁ a₂ a₃).2)
            (cont (walkNextState d v (false, false)))
            (cont (walkNextState d v (false, true))))
          (Protocol.bob (fun y ↦ (bobStepMove d B v y m a₁ a₂ a₃).2)
            (cont (walkNextState d v (true, false)))
            (cont (walkNextState d v (true, true))))

theorem run_noisySearchStepProto {α : Type*} (d B : ℕ) (m : StepMasks d B) (v : List Bool)
    (cont : List Bool → Protocol (BitString (2 ^ d)) (BitString (2 ^ d)) α)
    (x y : BitString (2 ^ d)) :
    (noisySearchStepProto d B m v cont).run x y =
      (cont (walkNextState d v (bobStepMove d B v y m
        (fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) 0 (nodeBounds d v).1)) (m.1 j))
        (fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) (nodeBounds d v).1
          (nodeBounds d v).2.2)) (m.2.1 j))
        (fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) (nodeBounds d v).1
          (nodeBounds d v).2.1)) (m.2.2 j))))).run x y := by
  simp only [noisySearchStepProto, Protocol.run_aliceSend, Protocol.run_bob]
  generalize bobStepMove d B v y m
    (fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) 0 (nodeBounds d v).1)) (m.1 j))
    (fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) (nodeBounds d v).1
      (nodeBounds d v).2.2)) (m.2.1 j))
    (fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) (nodeBounds d v).1
      (nodeBounds d v).2.1)) (m.2.2 j)) = mv
  rcases mv with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;> simp

theorem depth_noisySearchStepProto_le {α : Type*} {d B C : ℕ} (m : StepMasks d B)
    (v : List Bool) {cont : List Bool → Protocol (BitString (2 ^ d)) (BitString (2 ^ d)) α}
    (hc : ∀ v', (cont v').depth ≤ C) :
    (noisySearchStepProto d B m v cont).depth ≤ 3 * B + 2 + C := by
  simp only [noisySearchStepProto]
  refine le_trans (Protocol.depth_aliceSend_le (d := B + (B + (2 + C))) fun a₁ ↦
    Protocol.depth_aliceSend_le (d := B + (2 + C)) fun a₂ ↦
      Protocol.depth_aliceSend_le (d := 2 + C) fun a₃ ↦ ?_) (by omega)
  simp only [Protocol.depth_bob]
  have h0 := hc (walkNextState d v (false, false))
  have h1 := hc (walkNextState d v (false, true))
  have h2 := hc (walkNextState d v (true, false))
  have h3 := hc (walkNextState d v (true, true))
  omega

/-- Full `T`-step noisy binary search protocol returning `some (listBitsVal d vFinal)` if
`d ≤ vFinal.length`, or `none` on failure. -/
@[expose] def noisySearchAuxProto (d B : ℕ) :
    (T : ℕ) → (Fin T → StepMasks d B) → List Bool →
      Protocol (BitString (2 ^ d)) (BitString (2 ^ d)) (Option (Fin (2 ^ d)))
  | 0, _, v =>
    Protocol.output (if d ≤ v.length then some ⟨listBitsVal d v, listBitsVal_lt_two_pow d v⟩
      else none)
  | T + 1, ms, v =>
    noisySearchStepProto d B (ms 0) v fun v' ↦ noisySearchAuxProto d B T (Fin.tail ms) v'

theorem depth_noisySearchAuxProto_le (d B T : ℕ) (ms : Fin T → StepMasks d B) (v : List Bool) :
    (noisySearchAuxProto d B T ms v).depth ≤ T * (3 * B + 2) := by
  induction T generalizing v with
  | zero => simp [noisySearchAuxProto]
  | succ T ih =>
    simp only [noisySearchAuxProto]
    refine (depth_noisySearchStepProto_le (ms 0) v fun v' ↦ ih (Fin.tail ms) v').trans ?_
    exact Nat.le_of_eq (by ring)

/-- Pure walk evaluation function matching `noisySearchAuxProto`. -/
@[expose] def noisyWalkEval (d B : ℕ) (x y : BitString (2 ^ d)) :
    (T : ℕ) → (Fin T → StepMasks d B) → List Bool → List Bool
  | 0, _, v => v
  | T + 1, ms, v =>
    let bnds := nodeBounds d v
    let a₁ := fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) 0 bnds.1)) ((ms 0).1 j)
    let a₂ := fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) bnds.1 bnds.2.2)) ((ms 0).2.1 j)
    let a₃ := fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) bnds.1 bnds.2.1)) ((ms 0).2.2 j)
    let mv := bobStepMove d B v y (ms 0) a₁ a₂ a₃
    noisyWalkEval d B x y T (Fin.tail ms) (walkNextState d v mv)

theorem run_noisySearchAuxProto (d B T : ℕ) (ms : Fin T → StepMasks d B) (v : List Bool)
    (x y : BitString (2 ^ d)) :
    (noisySearchAuxProto d B T ms v).run x y =
      let vF := noisyWalkEval d B x y T ms v
      if d ≤ vF.length then some ⟨listBitsVal d vF, listBitsVal_lt_two_pow d vF⟩ else none := by
  induction T generalizing v with
  | zero => rfl
  | succ T ih =>
    simp only [noisySearchAuxProto]
    rw [run_noisySearchStepProto]
    exact ih (Fin.tail ms) _

/-- Expected true move at node `v` relative to target path `w`. -/
@[expose] def expectedMove (d : ℕ) (w v : List Bool) (hw : w.length = d) : Bool × Bool :=
  if h : v.length < d then
    if listLcp v w = v.length then (true, w[v.length]'(by omega))
    else (false, false)
  else
    if listLcp v w = d then (true, false) else (false, false)

/-- Indicator that the single step under mask `m` makes the right move toward first diff `k*`. -/
@[expose] def isGoodStepMove (d B : ℕ) (x y : BitString (2 ^ d)) (kStar : ℕ)
    (v : List Bool) (m : StepMasks d B) : Bool :=
  let bnds := nodeBounds d v
  let a₁ := fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) 0 bnds.1)) (m.1 j)
  let a₂ := fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) bnds.1 bnds.2.2)) (m.2.1 j)
  let a₃ := fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) bnds.1 bnds.2.1)) (m.2.2 j)
  let mv := bobStepMove d B v y m a₁ a₂ a₃
  decide (mv = expectedMove d (targetPath d kStar) v (targetPath_length d kStar))

private theorem listBitsVal_append_left_le {d : ℕ} {w : List Bool} (hw : d ≤ w.length) :
    ∀ s : List Bool, listBitsVal d (w ++ s) = listBitsVal d w := by
  intro s
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s b ih =>
    rw [← List.append_assoc,
      listBitsVal_append_false _ (by simp only [List.length_append]; omega) b,
      ih]

private theorem listBitsVal_add_pow_le {d : ℕ} :
    ∀ {v : List Bool}, v.length ≤ d → listBitsVal d v + 2 ^ (d - v.length) ≤ 2 ^ d := by
  induction d with
  | zero =>
    intro v hv
    have : v = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hv)
    subst this; simp [listBitsVal]
  | succ d ih =>
    intro v hv
    cases v with
    | nil => simp [listBitsVal]
    | cons b bs =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hv
      have hih := ih hv
      simp only [listBitsVal, List.length_cons, Nat.succ_sub_succ_eq_sub, pow_succ']
      split_ifs <;> omega

private theorem listBitsVal_take :
    ∀ (d : ℕ) (v : List Bool), listBitsVal d (v.take d) = listBitsVal d v
  | 0, _ => rfl
  | d + 1, [] => by simp [listBitsVal]
  | d + 1, a :: as => by simp only [List.take_succ_cons, listBitsVal, listBitsVal_take d as]

private theorem prefix_targetPath_iff_bounds {d k : ℕ} (hk : k < 2 ^ d) (v : List Bool)
    (hv : v.length ≤ d) :
    v <+: targetPath d k ↔ listBitsVal d v ≤ k ∧ k < listBitsVal d v + 2 ^ (d - v.length) := by
  induction d generalizing k v with
  | zero =>
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hv)
    subst hv0
    simp only [targetPath, List.nil_prefix, listBitsVal, zero_add, true_iff]
    exact ⟨Nat.zero_le k, by simpa using hk⟩
  | succ d ih =>
    cases v with
    | nil =>
      simp only [List.nil_prefix, listBitsVal, List.length_nil, Nat.sub_zero, zero_add, true_iff]
      exact ⟨Nat.zero_le k, hk⟩
    | cons b bs =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hv
      simp only [targetPath, List.cons_prefix_cons, listBitsVal]
      rw [pow_succ'] at hk
      have hmod_lt : k % 2 ^ d < 2 ^ d := Nat.mod_lt k (by positivity)
      have ih' := ih hmod_lt bs hv
      have hadd_le := listBitsVal_add_pow_le hv
      rw [ih']
      by_cases hk_hi : 2 ^ d ≤ k
      · have hmod_eq : k % 2 ^ d = k - 2 ^ d := by
          rw [Nat.mod_eq_sub_mod hk_hi, Nat.mod_eq_of_lt (by omega)]
        rw [hmod_eq]
        cases b <;> simp [hk_hi, List.length_cons, Nat.succ_sub_succ_eq_sub] <;> omega
      · have hmod_eq : k % 2 ^ d = k := Nat.mod_eq_of_lt (by omega)
        rw [hmod_eq]
        cases b <;> simp [hk_hi, List.length_cons, Nat.succ_sub_succ_eq_sub]; omega

theorem card_filter_bad_step_move_le {d B : ℕ} {x y : BitString (2 ^ d)}
    {kStar : ℕ} (hk_lt : kStar < 2 ^ d) (hk_diff : x ⟨kStar, hk_lt⟩ ≠ y ⟨kStar, hk_lt⟩)
    (hk_min : ∀ i : Fin (2 ^ d), i.val < kStar → x i = y i) (v : List Bool) :
    (#(univ.filter fun m : StepMasks d B ↦ !isGoodStepMove d B x y kStar v m) : ℝ) /
        (Fintype.card (StepMasks d B) : ℝ) ≤ 3 * (1 / 2 : ℝ) ^ B := by
  classical
  let w := targetPath d kStar
  have hw_len : w.length = d := targetPath_length d kStar
  let bnds := nodeBounds d v
  let u₁x := bitAnd x (intervalMask (2 ^ d) 0 bnds.1)
  let u₁y := bitAnd y (intervalMask (2 ^ d) 0 bnds.1)
  let u₂x := bitAnd x (intervalMask (2 ^ d) bnds.1 bnds.2.2)
  let u₂y := bitAnd y (intervalMask (2 ^ d) bnds.1 bnds.2.2)
  let u₃x := bitAnd x (intervalMask (2 ^ d) bnds.1 bnds.2.1)
  let u₃y := bitAnd y (intervalMask (2 ^ d) bnds.1 bnds.2.1)
  have hcheck : ∀ m : StepMasks d B,
      decide (∀ j, bitParity u₁x (m.1 j) = bitParity u₁y (m.1 j)) = decide (u₁x = u₁y) →
      decide (∀ j, bitParity u₂x (m.2.1 j) = bitParity u₂y (m.2.1 j)) = decide (u₂x = u₂y) →
      decide (∀ j, bitParity u₃x (m.2.2 j) = bitParity u₃y (m.2.2 j)) = decide (u₃x = u₃y) →
      isGoodStepMove d B x y kStar v m = true := by
    intro m hc1 hc2 hc3
    simp only [isGoodStepMove, decide_eq_true_eq]
    dsimp only [expectedMove, bobStepMove] at hc1 hc2 hc3 ⊢
    have heq1 : decide ((fun j ↦ bitParity u₁x (m.1 j)) = (fun j ↦ bitParity u₁y (m.1 j))) =
        decide (u₁x = u₁y) := by
      simpa only [funext_iff] using hc1
    have heq2 : decide ((fun j ↦ bitParity u₂x (m.2.1 j)) ≠ (fun j ↦ bitParity u₂y (m.2.1 j))) =
        decide (u₂x ≠ u₂y) := by
      have : (fun j ↦ bitParity u₂x (m.2.1 j)) = (fun j ↦ bitParity u₂y (m.2.1 j)) ↔
          u₂x = u₂y := by
        simpa only [decide_eq_decide, funext_iff] using hc2
      simp only [ne_eq, this]
    have heq3 : decide ((fun j ↦ bitParity u₃x (m.2.2 j)) ≠ (fun j ↦ bitParity u₃y (m.2.2 j))) =
        decide (u₃x ≠ u₃y) := by
      have : (fun j ↦ bitParity u₃x (m.2.2 j)) = (fun j ↦ bitParity u₃y (m.2.2 j)) ↔
          u₃x = u₃y := by
        simpa only [decide_eq_decide, funext_iff] using hc3
      simp only [ne_eq, this]
    change (if decide ((fun j ↦ bitParity u₁x (m.1 j)) = (fun j ↦ bitParity u₁y (m.1 j))) &&
        decide ((fun j ↦ bitParity u₂x (m.2.1 j)) ≠ (fun j ↦ bitParity u₂y (m.2.1 j))) then
      if v.length < d then (true, !decide ((fun j ↦ bitParity u₃x (m.2.2 j)) ≠
        (fun j ↦ bitParity u₃y (m.2.2 j))))
      else (true, false) else (false, false)) = _
    rw [heq1, heq2, heq3]
    have hbit_eq : ∀ a b, bitAnd x (intervalMask (2 ^ d) a b) =
        bitAnd y (intervalMask (2 ^ d) a b) ↔
        (∀ i : Fin (2 ^ d), a ≤ i.val ∧ i.val < b → x i = y i) := by
      intro a b
      constructor
      · intro heq i ⟨ha, hb⟩
        have hpt := congrFun heq i
        simp only [bitAnd_apply, intervalMask, ha, hb, and_self, decide_true, Bool.and_true] at hpt
        exact hpt
      · intro hforall
        funext i
        simp only [bitAnd_apply, intervalMask]
        by_cases hi : a ≤ i.val ∧ i.val < b
        · simp [hi, hforall i hi]
        · simp [hi]
    have hbnds1 : bnds.1 = listBitsVal d v := by dsimp [bnds, nodeBounds]; split_ifs <;> rfl
    by_cases hvd : v.length < d
    · have hbnds2 : bnds.2.1 = listBitsVal d v + 2 ^ (d - v.length - 1) := by
        simp [bnds, nodeBounds, hvd]
      have hbnds3 : bnds.2.2 = listBitsVal d v + 2 ^ (d - v.length) := by
        simp only [bnds, nodeBounds, hvd, ↓reduceIte]
        have hpow : 2 * 2 ^ (d - v.length - 1) = 2 ^ (d - v.length) := by
          rw [← pow_succ', show d - v.length - 1 + 1 = d - v.length by omega]
        omega
      by_cases hlcp_v : listLcp v w = v.length
      · have hpref : v <+: w := (listLcp_eq_iff_prefix hw_len hvd.le).mp hlcp_v
        have hk_bnds := (prefix_targetPath_iff_bounds hk_lt v hvd.le).mp hpref
        have hu1 : u₁x = u₁y := (hbit_eq 0 bnds.1).mpr fun i ⟨_, hi⟩ ↦ hk_min i (by omega)
        have hu2 : u₂x ≠ u₂y := fun h ↦ hk_diff ((hbit_eq bnds.1 bnds.2.2).mp h ⟨kStar, hk_lt⟩
          ⟨by dsimp only; omega, by dsimp only; omega⟩)
        have hw_next : decide (u₃x = u₃y) = w[v.length]'(by rw [hw_len]; exact hvd) := by
          have hstep_b := listBitsVal_le_self_add d v hvd
          have hpref_false :
              (v ++ [false]) <+: w ↔ w[v.length]'(by rw [hw_len]; exact hvd) = false := by
            by_cases hbf : w[v.length]'(by rw [hw_len]; exact hvd) = false
            · refine ⟨fun _ ↦ hbf, fun _ ↦ ?_⟩
              obtain ⟨s, hs⟩ := hpref
              cases s with
              | nil => simp [← hs] at hw_len; omega
              | cons c cs =>
                have hc_idx : w[v.length]'(by rw [hw_len]; exact hvd) = c := by
                  simp [← hs]
                rw [hbf] at hc_idx
                exact ⟨cs, by rw [← hs, List.append_assoc, hc_idx]; rfl⟩
            · refine ⟨fun hp ↦ ?_, fun hf ↦ absurd hf hbf⟩
              obtain ⟨cs, hcs⟩ := hp
              have : w[v.length]'(by rw [hw_len]; exact hvd) = false := by
                simp [← hcs]
              exact absurd this hbf
          have hk_left : (kStar < bnds.2.1) ↔
              w[v.length]'(by rw [hw_len]; exact hvd) = false := by
            rw [← hpref_false, prefix_targetPath_iff_bounds hk_lt (v ++ [false]) (by simp; omega),
              hstep_b false]
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero, List.length_append,
              List.length_singleton, show d - (v.length + 1) = d - v.length - 1 by omega]
            rw [← hbnds2, ← hbnds1]
            exact ⟨fun hk ↦ ⟨by rw [hbnds1]; exact hk_bnds.1, hk⟩, fun ⟨_, hk2⟩ ↦ hk2⟩
          by_cases hk_l : kStar < bnds.2.1
          · have hu3 : u₃x ≠ u₃y := fun h ↦ hk_diff ((hbit_eq bnds.1 bnds.2.1).mp h
              ⟨kStar, hk_lt⟩ ⟨by dsimp only; omega, hk_l⟩)
            have hwf : w[v.length]'(by rw [hw_len]; exact hvd) = false := hk_left.mp hk_l
            simp [hu3, hwf]
          · have hu3 : u₃x = u₃y := (hbit_eq bnds.1 bnds.2.1).mpr fun i ⟨_, hi⟩ ↦
              hk_min i (by omega)
            have hwt : w[v.length]'(by rw [hw_len]; exact hvd) = true := by
              cases hwv : w[v.length]'(by rw [hw_len]; exact hvd)
              · exact absurd (hk_left.mpr hwv) hk_l
              · rfl
            simp [hu3, hwt]
        simp [hvd, hlcp_v, hu1, hu2, hw_next, w]
      · have hnot_pref : ¬ (v <+: w) := fun hp ↦
          hlcp_v ((listLcp_eq_iff_prefix hw_len hvd.le).mpr hp)
        have hnot_bnds := mt (prefix_targetPath_iff_bounds hk_lt v hvd.le).mpr hnot_pref
        have hfalse : ¬ (u₁x = u₁y ∧ u₂x ≠ u₂y) := by
          intro ⟨hu1, hu2⟩
          apply hnot_bnds
          constructor
          · by_contra hlt_k
            have hk_lt_lo : kStar < bnds.1 := by omega
            exact hk_diff ((hbit_eq 0 bnds.1).mp hu1 ⟨kStar, hk_lt⟩ ⟨Nat.zero_le _, hk_lt_lo⟩)
          · by_contra hle_k
            have hu2_eq : u₂x = u₂y := (hbit_eq bnds.1 bnds.2.2).mpr fun i ⟨_, hi⟩ ↦
              hk_min i (by omega)
            exact hu2 hu2_eq
        simp [hvd, hlcp_v, hfalse, w]
    · push Not at hvd
      have hbnds2 : bnds.2.2 = listBitsVal d v + 1 := by simp [bnds, nodeBounds, not_lt_of_ge hvd]
      by_cases hlcp_d : listLcp v w = d
      · have hpref : w <+: v := (listLcp_eq_right_iff_prefix hw_len hvd).mp hlcp_d
        have hk_eq : listBitsVal d v = kStar := by
          obtain ⟨s, hs⟩ := hpref
          rw [← hs, listBitsVal_append_left_le hw_len.ge s, listBitsVal_targetPath hk_lt]
        have hu1 : u₁x = u₁y := (hbit_eq 0 bnds.1).mpr fun i ⟨_, hi⟩ ↦ hk_min i (by omega)
        have hu2 : u₂x ≠ u₂y := fun h ↦ hk_diff ((hbit_eq bnds.1 bnds.2.2).mp h ⟨kStar, hk_lt⟩
          ⟨by dsimp only; omega, by dsimp only; omega⟩)
        simp [not_lt_of_ge hvd, hlcp_d, hu1, hu2, w]
      · have hnot_pref : ¬ (w <+: v) := fun hp ↦
          hlcp_d ((listLcp_eq_right_iff_prefix hw_len hvd).mpr hp)
        have hne_k : listBitsVal d v ≠ kStar := by
          intro heq
          apply hnot_pref
          have htake : v.take d <+: targetPath d kStar := by
            rw [prefix_targetPath_iff_bounds hk_lt (v.take d) (by simp)]
            have hvtd : (v.take d).length = d := List.length_take_of_le hvd
            rw [listBitsVal_take d v, heq, hvtd, Nat.sub_self, pow_zero]
            omega
          have htake_len : (v.take d).length = d := List.length_take_of_le hvd
          obtain ⟨t, ht⟩ := htake
          have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
            have := congrArg List.length ht
            simp only [List.length_append, htake_len, targetPath_length] at this
            omega)
          have hwt : v.take d = w := by dsimp only [w]; rw [← ht, ht0, List.append_nil]
          rw [← hwt]
          exact List.take_prefix d v
        have hfalse : ¬ (u₁x = u₁y ∧ u₂x ≠ u₂y) := by
          intro ⟨hu1, hu2⟩
          by_cases hk_lt_lo : kStar < bnds.1
          · exact hk_diff ((hbit_eq 0 bnds.1).mp hu1 ⟨kStar, hk_lt⟩ ⟨Nat.zero_le _, hk_lt_lo⟩)
          · have hk_gt : bnds.2.2 ≤ kStar := by omega
            exact hu2 ((hbit_eq bnds.1 bnds.2.2).mpr fun i ⟨_, hi⟩ ↦ hk_min i (by omega))
        simp [not_lt_of_ge hvd, hlcp_d, hfalse, w]
  let E := univ.filter fun m : StepMasks d B ↦ !isGoodStepMove d B x y kStar v m
  let E₁ := univ.filter fun m : StepMasks d B ↦
    decide (∀ j, bitParity u₁x (m.1 j) = bitParity u₁y (m.1 j)) ≠ decide (u₁x = u₁y)
  let E₂ := univ.filter fun m : StepMasks d B ↦
    decide (∀ j, bitParity u₂x (m.2.1 j) = bitParity u₂y (m.2.1 j)) ≠ decide (u₂x = u₂y)
  let E₃ := univ.filter fun m : StepMasks d B ↦
    decide (∀ j, bitParity u₃x (m.2.2 j) = bitParity u₃y (m.2.2 j)) ≠ decide (u₃x = u₃y)
  have hsub : E ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro m hm
    simp only [E, mem_filter, mem_univ, true_and, Bool.not_eq_true'] at hm
    by_contra hnot
    simp only [E₁, E₂, E₃, mem_union, mem_filter, mem_univ, true_and, not_or, not_ne_iff] at hnot
    have hgood := hcheck m hnot.1.1 hnot.1.2 hnot.2
    rw [hm] at hgood; exact Bool.false_ne_true hgood
  let D := (2 ^ (2 ^ d) : ℝ) ^ B
  have hD_pos : 0 < D := by positivity
  have hcard_tot : (Fintype.card (StepMasks d B) : ℝ) = D ^ 3 := by
    simp only [StepMasks, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, D]
    push_cast; ring
  have hcard_mul : (Fintype.card ((Fin B → BitString (2 ^ d)) ×
      (Fin B → BitString (2 ^ d))) : ℝ) = D ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, D]
    push_cast; ring
  have hprob_comp : ∀ {u₁ u₂ : BitString (2 ^ d)},
      (#(univ.filter fun r : Fin B → BitString (2 ^ d) ↦
        decide (∀ j, bitParity u₁ (r j) = bitParity u₂ (r j)) ≠ decide (u₁ = u₂)) : ℝ) / D ≤
      (1 / 2 : ℝ) ^ B := by
    intro u₁ u₂
    by_cases hu : u₁ = u₂
    · subst hu
      have h0 : (univ.filter fun r : Fin B → BitString (2 ^ d) ↦
          decide (∀ j, bitParity u₁ (r j) = bitParity u₁ (r j)) ≠ decide (u₁ = u₁)) = ∅ := by
        ext r; simp
      rw [h0, card_empty, Nat.cast_zero, zero_div]
      positivity
    · have hsub_eq : (univ.filter fun r : Fin B → BitString (2 ^ d) ↦
          decide (∀ j, bitParity u₁ (r j) = bitParity u₂ (r j)) ≠ decide (u₁ = u₂)) =
          (univ.filter fun r : Fin B → BitString (2 ^ d) ↦
            ∀ j, bitParity u₁ (r j) = bitParity u₂ (r j)) := by
        ext r; simp [hu]
      rw [hsub_eq]
      exact (card_filter_forall_parity_eq B hu).le
  have hbound_equiv : ∀ (e : StepMasks d B ≃ (Fin B → BitString (2 ^ d)) ×
      ((Fin B → BitString (2 ^ d)) × (Fin B → BitString (2 ^ d))))
      (u₁ u₂ : BitString (2 ^ d)),
      (#(univ.filter fun m : StepMasks d B ↦
        decide (∀ j, bitParity u₁ ((e m).1 j) = bitParity u₂ ((e m).1 j)) ≠
          decide (u₁ = u₂)) : ℝ) / D ^ 3 ≤ (1 / 2 : ℝ) ^ B := by
    intro e u₁ u₂
    let S_r := univ.filter fun r : Fin B → BitString (2 ^ d) ↦
      decide (∀ j, bitParity u₁ (r j) = bitParity u₂ (r j)) ≠ decide (u₁ = u₂)
    let F := univ.filter fun m : StepMasks d B ↦
      decide (∀ j, bitParity u₁ ((e m).1 j) = bitParity u₂ ((e m).1 j)) ≠ decide (u₁ = u₂)
    have hbij : #F = #S_r * Fintype.card
        ((Fin B → BitString (2 ^ d)) × (Fin B → BitString (2 ^ d))) := by
      rw [← Finset.card_univ, ← Finset.card_product S_r univ]
      refine Finset.card_bij (fun m _ ↦ e m) ?_ ?_ ?_
      · intro m hm
        simp only [F, S_r, mem_filter, mem_univ, true_and, mem_product, and_true] at hm ⊢
        exact hm
      · intro m₁ _ m₂ _ h; exact e.injective h
      · rintro ⟨r, q⟩ hmem
        simp only [S_r, mem_product, mem_filter, mem_univ, true_and, and_true] at hmem
        exact ⟨e.symm (r, q), mem_filter.mpr ⟨mem_univ _, by simpa using hmem⟩, e.right_inv (r, q)⟩
    have hf_cast : (#F : ℝ) = (#S_r : ℝ) * D ^ 2 := by
      have hnat := congrArg (Nat.cast (R := ℝ)) hbij
      rw [Nat.cast_mul, hcard_mul] at hnat
      exact hnat
    change (#F : ℝ) / D ^ 3 ≤ (1 / 2 : ℝ) ^ B
    rw [hf_cast, show (#S_r : ℝ) * D ^ 2 / D ^ 3 = (#S_r : ℝ) / D by field_simp [hD_pos.ne']]
    exact hprob_comp
  have he1 : (#E₁ : ℝ) / D ^ 3 ≤ (1 / 2 : ℝ) ^ B :=
    hbound_equiv (Equiv.refl _) u₁x u₁y
  have he2 : (#E₂ : ℝ) / D ^ 3 ≤ (1 / 2 : ℝ) ^ B :=
    hbound_equiv
      { toFun := fun m ↦ (m.2.1, (m.1, m.2.2))
        invFun := fun q ↦ (q.2.1, q.1, q.2.2)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      u₂x u₂y
  have he3 : (#E₃ : ℝ) / D ^ 3 ≤ (1 / 2 : ℝ) ^ B :=
    hbound_equiv
      { toFun := fun m ↦ (m.2.2, (m.1, m.2.1))
        invFun := fun q ↦ (q.2.1, q.2.2, q.1)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      u₃x u₃y
  have hunion : (#E : ℝ) ≤ (#E₁ : ℝ) + (#E₂ : ℝ) + (#E₃ : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [hcard_tot]
  calc (#E : ℝ) / D ^ 3 ≤ ((#E₁ : ℝ) + (#E₂ : ℝ) + (#E₃ : ℝ)) / D ^ 3 :=
        div_le_div_of_nonneg_right hunion (by positivity)
    _ = (#E₁ : ℝ) / D ^ 3 + (#E₂ : ℝ) / D ^ 3 + (#E₃ : ℝ) / D ^ 3 := by ring
    _ ≤ (1 / 2 : ℝ) ^ B + (1 / 2 : ℝ) ^ B + (1 / 2 : ℝ) ^ B := by linarith
    _ = 3 * (1 / 2 : ℝ) ^ B := by ring

/-- Count of bad steps taken during `T` steps of `noisyWalkEval`. -/
@[expose] def noisyBadCount (d B : ℕ) (x y : BitString (2 ^ d)) (kStar : ℕ) :
    (T : ℕ) → (Fin T → StepMasks d B) → List Bool → ℕ
  | 0, _, _ => 0
  | T + 1, ms, v =>
    let bnds := nodeBounds d v
    let a₁ := fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) 0 bnds.1)) ((ms 0).1 j)
    let a₂ := fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) bnds.1 bnds.2.2)) ((ms 0).2.1 j)
    let a₃ := fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) bnds.1 bnds.2.1)) ((ms 0).2.2 j)
    let mv := bobStepMove d B v y (ms 0) a₁ a₂ a₃
    (if isGoodStepMove d B x y kStar v (ms 0) then 0 else 1) +
      noisyBadCount d B x y kStar T (Fin.tail ms) (walkNextState d v mv)

theorem walkPotential_le_noisyWalkEval {d B : ℕ} (hd : 1 ≤ d) {x y : BitString (2 ^ d)}
    {kStar : ℕ} :
    ∀ (T : ℕ) (ms : Fin T → StepMasks d B) (v : List Bool),
      walkPotential d (targetPath d kStar) v + (T : ℤ) -
        2 * (noisyBadCount d B x y kStar T ms v : ℤ) ≤
          walkPotential d (targetPath d kStar) (noisyWalkEval d B x y T ms v)
  | 0, _, v => by simp [noisyBadCount, noisyWalkEval]
  | T + 1, ms, v => by
    let w := targetPath d kStar
    have hw : w.length = d := targetPath_length d kStar
    let bnds := nodeBounds d v
    let a₁ := fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) 0 bnds.1)) ((ms 0).1 j)
    let a₂ := fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) bnds.1 bnds.2.2)) ((ms 0).2.1 j)
    let a₃ := fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) bnds.1 bnds.2.1)) ((ms 0).2.2 j)
    let mv := bobStepMove d B v y (ms 0) a₁ a₂ a₃
    have ih := walkPotential_le_noisyWalkEval hd (x := x) (y := y) (kStar := kStar)
      T (Fin.tail ms) (walkNextState d v mv)
    change walkPotential d w v + ((T + 1 : ℕ) : ℤ) -
        2 * (((if isGoodStepMove d B x y kStar v (ms 0) then 0 else 1) +
          noisyBadCount d B x y kStar T (Fin.tail ms) (walkNextState d v mv) : ℕ) : ℤ) ≤
      walkPotential d w (noisyWalkEval d B x y T (Fin.tail ms) (walkNextState d v mv))
    by_cases hg : isGoodStepMove d B x y kStar v (ms 0) = true
    · have hmv : mv = expectedMove d w v hw := by
        simpa [isGoodStepMove, mv, bnds, a₁, a₂, a₃, w] using hg
      have hpot := walkPotential_good_step (v := v) d hw
      have hpot' : walkPotential d w (walkNextState d v mv) = walkPotential d w v + 1 := by
        rw [hmv]; exact hpot
      simp only [hg, ↓reduceIte, zero_add]
      push_cast at ih ⊢
      linarith
    · have hpot := walkPotential_nextState_ge (v := v) d hw hd mv
      simp only [hg, Bool.false_eq_true, ↓reduceIte]
      push_cast at ih ⊢
      linarith

theorem walkEval_eq_target_of_walkPotential_nonneg {d kStar : ℕ} (hk : kStar < 2 ^ d)
    (vF : List Bool) (hv : 0 ≤ walkPotential d (targetPath d kStar) vF) :
    d ≤ vF.length ∧ listBitsVal d vF = kStar := by
  let w := targetPath d kStar
  have hw : w.length = d := targetPath_length d kStar
  have hlcp_le1 := listLcp_le_left vF w
  have hlcp_le2 : listLcp vF w ≤ d := hw ▸ listLcp_le_right vF w
  have hlcp_d : d ≤ listLcp vF w := by
    by_contra hlt
    change 0 ≤ walkPotential d w vF at hv
    dsimp only [walkPotential] at hv
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt] at hv
    omega
  have hlcp_eq : listLcp vF w = d := le_antisymm hlcp_le2 hlcp_d
  have hvd : d ≤ vF.length := hlcp_eq ▸ hlcp_le1
  have hpref : w <+: vF := (listLcp_eq_right_iff_prefix hw hvd).mp hlcp_eq
  obtain ⟨s, hs⟩ := hpref
  exact ⟨hvd, by rw [← hs, listBitsVal_append_left_le hw.ge s, listBitsVal_targetPath hk]⟩

/-- Recursive adaptive bad-step counter for Markov tail bounds. -/
private def adaptiveBadCount {α S : Type*} (step : S → α → S) (isBad : S → α → Bool) :
    (T : ℕ) → (Fin T → α) → S → ℕ
  | 0, _, _ => 0
  | T + 1, ms, s =>
    (if isBad s (ms 0) then 1 else 0) +
      adaptiveBadCount step isBad T (Fin.tail ms) (step s (ms 0))

private theorem sum_pow_adaptiveBadCount_le {α S : Type*} [Fintype α] [Nonempty α]
    (step : S → α → S) (isBad : S → α → Bool) {p r : ℝ} (hr1 : 1 ≤ r)
    (hp_le : ∀ s : S, (#(univ.filter fun m : α ↦ isBad s m = true) : ℝ) /
        (Fintype.card α : ℝ) ≤ p)
    (hrp : 1 + (r - 1) * p ≤ 2) :
    ∀ (T : ℕ) (s : S),
      ∑ ms : Fin T → α, r ^ (adaptiveBadCount step isBad T ms s) ≤
        (2 * Fintype.card α : ℝ) ^ T
  | 0, s => by simp [adaptiveBadCount]
  | T + 1, s => by
    let e : (Fin (T + 1) → α) ≃ α × (Fin T → α) :=
      { toFun := fun ms ↦ (ms 0, Fin.tail ms)
        invFun := fun q ↦ Fin.cons q.1 q.2
        left_inv := fun ms ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hsplit : ∀ (m : α) (ms' : Fin T → α),
        r ^ (adaptiveBadCount step isBad (T + 1) (e.symm (m, ms')) s) =
          (if isBad s m = true then r else 1) *
            r ^ (adaptiveBadCount step isBad T ms' (step s m)) := by
      intro m ms'
      simp only [adaptiveBadCount, e, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.tail_cons]
      cases isBad s m <;> simp [pow_add]
    simp_rw [hsplit]
    have hinner : ∀ m : α,
        ∑ ms' : Fin T → α,
          (if isBad s m = true then r else 1) *
            r ^ (adaptiveBadCount step isBad T ms' (step s m)) ≤
        (if isBad s m = true then r else 1) * (2 * Fintype.card α : ℝ) ^ T := by
      intro m
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_pow_adaptiveBadCount_le step isBad hr1 hp_le hrp T _) ?_
      split_ifs <;> linarith
    refine (Finset.sum_le_sum fun m _ ↦ hinner m).trans ?_
    rw [← Finset.sum_mul]
    have hstep : ∑ m : α, (if isBad s m = true then r else (1 : ℝ)) ≤ 2 * (Fintype.card α : ℝ) := by
      have hrw : ∀ m : α, (if isBad s m = true then r else (1 : ℝ)) =
          1 + (if isBad s m = true then r - 1 else 0) := fun m ↦ by split_ifs <;> ring
      simp_rw [hrw, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one]
      have hbad_sum : ∑ m : α, (if isBad s m = true then r - 1 else (0 : ℝ)) =
          (r - 1) * (#(univ.filter fun m : α ↦ isBad s m = true) : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hbad_sum]
      have hcard_pos : (0 : ℝ) < Fintype.card α := by positivity
      have hbad_le : (#(univ.filter fun m : α ↦ isBad s m = true) : ℝ) ≤
          p * (Fintype.card α : ℝ) := (div_le_iff₀ hcard_pos).mp (hp_le s)
      calc (Fintype.card α : ℝ) + (r - 1) * (#(univ.filter fun m : α ↦ isBad s m = true) : ℝ)
          ≤ (Fintype.card α : ℝ) + (r - 1) * (p * (Fintype.card α : ℝ)) := by gcongr
        _ = (1 + (r - 1) * p) * (Fintype.card α : ℝ) := by ring
        _ ≤ 2 * (Fintype.card α : ℝ) := mul_le_mul_of_nonneg_right hrp hcard_pos.le
    calc (∑ m : α, if isBad s m = true then r else 1) * (2 * (Fintype.card α : ℝ)) ^ T
        ≤ (2 * (Fintype.card α : ℝ)) * (2 * (Fintype.card α : ℝ)) ^ T :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = (2 * (Fintype.card α : ℝ)) ^ (T + 1) := by rw [pow_succ']

private theorem card_filter_adaptiveBadCount_le {α S : Type*} [Fintype α] [Nonempty α]
    (step : S → α → S) (isBad : S → α → Bool) {p r : ℝ} (hr1 : 1 ≤ r)
    (hp_le : ∀ s : S, (#(univ.filter fun m : α ↦ isBad s m = true) : ℝ) /
        (Fintype.card α : ℝ) ≤ p)
    (hrp : 1 + (r - 1) * p ≤ 2) (T k : ℕ) (s₀ : S) :
    (#(univ.filter fun ms : Fin T → α ↦ k ≤ adaptiveBadCount step isBad T ms s₀) : ℝ) /
        ((Fintype.card α : ℝ) ^ T) ≤ (2 : ℝ) ^ T / r ^ k := by
  classical
  have hr_pos : 0 < r := by linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) ^ T := by positivity
  let E := univ.filter fun ms : Fin T → α ↦ k ≤ adaptiveBadCount step isBad T ms s₀
  have h1 : (#E : ℝ) * r ^ k ≤ ∑ ms ∈ E, r ^ (adaptiveBadCount step isBad T ms s₀) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun ms hm ↦ pow_le_pow_right₀ hr1 (mem_filter.mp hm).2
  have h2 : ∑ ms ∈ E, r ^ (adaptiveBadCount step isBad T ms s₀) ≤
      ∑ ms : Fin T → α, r ^ (adaptiveBadCount step isBad T ms s₀) :=
    Finset.sum_le_univ_sum_of_nonneg fun ms ↦ by positivity
  have h3 := h1.trans (h2.trans (sum_pow_adaptiveBadCount_le step isBad hr1 hp_le hrp T s₀))
  rw [mul_pow] at h3
  rw [div_le_div_iff₀ hcard_pos (pow_pos hr_pos k)]
  linarith

private theorem noisyBadCount_eq_adaptive {d B : ℕ} (x y : BitString (2 ^ d)) (kStar : ℕ)
    (T : ℕ) (ms : Fin T → StepMasks d B) (v : List Bool) :
    noisyBadCount d B x y kStar T ms v =
      adaptiveBadCount
        (fun s m ↦ walkNextState d s (bobStepMove d B s y m
          (fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) 0 (nodeBounds d s).1)) (m.1 j))
          (fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) (nodeBounds d s).1
            (nodeBounds d s).2.2)) (m.2.1 j))
          (fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) (nodeBounds d s).1
            (nodeBounds d s).2.1)) (m.2.2 j))))
        (fun s m ↦ !isGoodStepMove d B x y kStar s m) T ms v := by
  induction T generalizing v with
  | zero => rfl
  | succ T ih =>
    simp only [noisyBadCount, adaptiveBadCount]
    by_cases h : isGoodStepMove d B x y kStar v (ms 0) = true <;> simp [h, ih]

theorem prob_noisySearchAuxProto_ne_le {d : ℕ} (hd : 1 ≤ d) {x y : BitString (2 ^ d)}
    {kStar : ℕ} (hk_lt : kStar < 2 ^ d) (hk_diff : x ⟨kStar, hk_lt⟩ ≠ y ⟨kStar, hk_lt⟩)
    (hk_min : ∀ i : Fin (2 ^ d), i.val < kStar → x i = y i) :
    (#(univ.filter fun ms : Fin (5 * d + 20) → StepMasks d 10 ↦
      (noisySearchAuxProto d 10 (5 * d + 20) ms []).run x y ≠ some ⟨kStar, hk_lt⟩) : ℝ) /
      (Fintype.card (Fin (5 * d + 20) → StepMasks d 10) : ℝ) ≤ (1 / 2 : ℝ) ^ (11 * d + 60) := by
  classical
  let step : List Bool → StepMasks d 10 → List Bool := fun s m ↦
    walkNextState d s (bobStepMove d 10 s y m
      (fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) 0 (nodeBounds d s).1)) (m.1 j))
      (fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) (nodeBounds d s).1
        (nodeBounds d s).2.2)) (m.2.1 j))
      (fun j ↦ bitParity (bitAnd x (intervalMask (2 ^ d) (nodeBounds d s).1
        (nodeBounds d s).2.1)) (m.2.2 j)))
  let isBad : List Bool → StepMasks d 10 → Bool := fun s m ↦ !isGoodStepMove d 10 x y kStar s m
  have hp_le : ∀ s, (#(univ.filter fun m : StepMasks d 10 ↦ isBad s m = true) : ℝ) /
      (Fintype.card (StepMasks d 10) : ℝ) ≤ 3 * (1 / 2 : ℝ) ^ 10 := fun s ↦ by
    simpa [isBad] using card_filter_bad_step_move_le (B := 10) hk_lt hk_diff hk_min s
  have hsub :
      (univ.filter fun ms : Fin (5 * d + 20) → StepMasks d 10 ↦
        (noisySearchAuxProto d 10 (5 * d + 20) ms []).run x y ≠ some ⟨kStar, hk_lt⟩) ⊆
      (univ.filter fun ms : Fin (5 * d + 20) → StepMasks d 10 ↦
        2 * d + 10 ≤ adaptiveBadCount step isBad (5 * d + 20) ms []) := by
    intro ms hm
    simp only [mem_filter, mem_univ, true_and] at hm ⊢
    by_contra hlt
    have hpot_init : walkPotential d (targetPath d kStar) [] = -(d : ℤ) := by
      simp [walkPotential, listLcp]
    have hpot_le := walkPotential_le_noisyWalkEval hd (B := 10) (x := x) (y := y)
      (kStar := kStar) (5 * d + 20) ms []
    have hbad_eq : noisyBadCount d 10 x y kStar (5 * d + 20) ms [] =
        adaptiveBadCount step isBad (5 * d + 20) ms [] :=
      noisyBadCount_eq_adaptive x y kStar (5 * d + 20) ms []
    have hbad_le : (noisyBadCount d 10 x y kStar (5 * d + 20) ms [] : ℤ) ≤ 2 * d + 9 := by
      rw [hbad_eq]; exact_mod_cast Nat.le_pred_of_lt (Nat.lt_of_not_ge hlt)
    rw [hpot_init] at hpot_le
    have hpot_nonneg : 0 ≤ walkPotential d (targetPath d kStar)
        (noisyWalkEval d 10 x y (5 * d + 20) ms []) := by omega
    obtain ⟨hvd, hbits⟩ := walkEval_eq_target_of_walkPotential_nonneg hk_lt
      (noisyWalkEval d 10 x y (5 * d + 20) ms []) hpot_nonneg
    have hrun : (noisySearchAuxProto d 10 (5 * d + 20) ms []).run x y = some ⟨kStar, hk_lt⟩ := by
      rw [run_noisySearchAuxProto]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hvd h]
      exact congrArg some (Fin.ext hbits)
    exact hm hrun
  have hmarkov := card_filter_adaptiveBadCount_le step isBad (r := (256 : ℝ))
    (by norm_num) hp_le (by norm_num) (5 * d + 20) (2 * d + 10) []
  have hcard_eq : (Fintype.card (Fin (5 * d + 20) → StepMasks d 10) : ℝ) =
      (Fintype.card (StepMasks d 10) : ℝ) ^ (5 * d + 20) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hcard_pos : (0 : ℝ) < (Fintype.card (StepMasks d 10) : ℝ) ^ (5 * d + 20) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hpow_eq : (2 : ℝ) ^ (5 * d + 20) / (256 : ℝ) ^ (2 * d + 10) =
      (1 / 2 : ℝ) ^ (11 * d + 60) := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, ← pow_mul,
      show 8 * (2 * d + 10) = (5 * d + 20) + (11 * d + 60) by ring,
      pow_add (2 : ℝ) (5 * d + 20) (11 * d + 60),
      div_mul_cancel_left₀ (by positivity), one_div, inv_pow]
  rw [hcard_eq]
  refine (div_le_div_of_nonneg_right ?_ hcard_pos.le).trans (hmarkov.trans_eq hpow_eq)
  exact_mod_cast Finset.card_le_card hsub

/-! ### Random Permutation Uniformity & Fact 23 Packaging -/

/-- Pull back a deterministic protocol along input encoders `gA`, `gB` and output map `gOut`. -/
@[expose] def protoLift {X X' Y Y' α β : Type*} (gA : X' → X) (gB : Y' → Y) (gOut : α → β) :
    Protocol X Y α → Protocol X' Y' β
  | .output a => .output (gOut a)
  | .alice q l r => .alice (fun x' ↦ q (gA x'))
      (protoLift gA gB gOut l) (protoLift gA gB gOut r)
  | .bob q l r => .bob (fun y' ↦ q (gB y'))
      (protoLift gA gB gOut l) (protoLift gA gB gOut r)

theorem run_protoLift {X X' Y Y' α β : Type*} (gA : X' → X) (gB : Y' → Y) (gOut : α → β)
    (p : Protocol X Y α) (x' : X') (y' : Y') :
    (protoLift gA gB gOut p).run x' y' = gOut (p.run (gA x') (gB y')) := by
  induction p with
  | output a => rfl
  | alice q l r ihl ihr =>
    simp only [protoLift, Protocol.run]
    cases q (gA x') <;> [exact ihl; exact ihr]
  | bob q l r ihl ihr =>
    simp only [protoLift, Protocol.run]
    cases q (gB y') <;> [exact ihl; exact ihr]

theorem depth_protoLift {X X' Y Y' α β : Type*} (gA : X' → X) (gB : Y' → Y) (gOut : α → β)
    (p : Protocol X Y α) :
    (protoLift gA gB gOut p).depth = p.depth := by
  induction p with
  | output a => rfl
  | alice q l r ihl ihr => simp [protoLift, Protocol.depth, ihl, ihr]
  | bob q l r ihl ihr => simp [protoLift, Protocol.depth, ihl, ihr]

theorem permDiff_nonempty {n : ℕ} (x y : BitString n) (hne : x ≠ y)
    (σ : Equiv.Perm (Fin n)) :
    (univ.filter fun k : Fin n ↦ x (σ k) ≠ y (σ k)).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hne; funext i
  have hmem : σ.symm i ∉ univ.filter (fun k : Fin n ↦ x (σ k) ≠ y (σ k)) := by
    rw [h]; exact notMem_empty _
  simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply, not_ne_iff] at hmem
  exact hmem

/-- Smallest permuted index `k` where `x (σ k) ≠ y (σ k)`, given `x ≠ y`. -/
@[expose] noncomputable def permFirstDiffPos {n : ℕ} (x y : BitString n) (hne : x ≠ y)
    (σ : Equiv.Perm (Fin n)) : Fin n :=
  (univ.filter fun k : Fin n ↦ x (σ k) ≠ y (σ k)).min' (permDiff_nonempty x y hne σ)

/-- Original coordinate `σ k*` corresponding to the first differing permuted index. -/
@[expose] noncomputable def permFirstDiffCoord {n : ℕ} (x y : BitString n) (hne : x ≠ y)
    (σ : Equiv.Perm (Fin n)) : Fin n :=
  σ (permFirstDiffPos x y hne σ)

theorem permFirstDiffCoord_mem {n : ℕ} (x y : BitString n) (hne : x ≠ y)
    (σ : Equiv.Perm (Fin n)) :
    x (permFirstDiffCoord x y hne σ) ≠ y (permFirstDiffCoord x y hne σ) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (permDiff_nonempty x y hne σ))).2

theorem permFirstDiffPos_min {n : ℕ} (x y : BitString n) (hne : x ≠ y)
    (σ : Equiv.Perm (Fin n)) {k : Fin n} (hk : k < permFirstDiffPos x y hne σ) :
    x (σ k) = y (σ k) := by
  by_contra hne'
  have hle : permFirstDiffPos x y hne σ ≤ k :=
    Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne'⟩)
  exact (not_le_of_gt hk) hle

theorem card_filter_perm_firstDiffCoord_eq {n : ℕ} (x y : BitString n) (hne : x ≠ y) :
    let S := univ.filter fun i : Fin n ↦ x i ≠ y i
    ∀ i ∈ S,
      (#(univ.filter fun σ : Equiv.Perm (Fin n) ↦ permFirstDiffCoord x y hne σ = i) : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = 1 / (#S : ℝ) := by
  classical
  intro S i hi
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi⟩)
  have hsame : ∀ j ∈ S,
      #(univ.filter fun σ : Equiv.Perm (Fin n) ↦ permFirstDiffCoord x y hne σ = i) =
      #(univ.filter fun σ : Equiv.Perm (Fin n) ↦ permFirstDiffCoord x y hne σ = j) := by
    intro j hj
    let τ : Equiv.Perm (Fin n) := Equiv.swap i j
    have hfilt_eq : ∀ σ : Equiv.Perm (Fin n),
        (univ.filter fun k : Fin n ↦ x ((τ * σ) k) ≠ y ((τ * σ) k)) =
          (univ.filter fun k : Fin n ↦ x (σ k) ≠ y (σ k)) := by
      intro σ; ext k
      rw [mem_filter, mem_filter]
      simp only [mem_univ, true_and, Equiv.Perm.mul_apply, τ]
      have hi' : x i ≠ y i := (mem_filter.mp hi).2
      have hj' : x j ≠ y j := (mem_filter.mp hj).2
      by_cases h1 : σ k = i
      · rw [h1, Equiv.swap_apply_left]; exact iff_of_true hj' hi'
      · by_cases h2 : σ k = j
        · rw [h2, Equiv.swap_apply_right]; exact iff_of_true hi' hj'
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hpos_eq : ∀ σ : Equiv.Perm (Fin n),
        permFirstDiffPos x y hne (τ * σ) = permFirstDiffPos x y hne σ := by
      intro σ; simp only [permFirstDiffPos, hfilt_eq σ]
    have hcoord_eq : ∀ σ : Equiv.Perm (Fin n),
        permFirstDiffCoord x y hne (τ * σ) = τ (permFirstDiffCoord x y hne σ) := by
      intro σ; simp only [permFirstDiffCoord, Equiv.Perm.mul_apply, hpos_eq σ]
    refine Finset.card_bij (fun σ _ ↦ τ * σ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      rw [hcoord_eq σ, hσ]; exact Equiv.swap_apply_left i j
    · intro σ' hσ'
      simp only [mem_filter, mem_univ, true_and] at hσ'
      refine ⟨τ * σ', mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [τ, ← mul_assoc]⟩
      rw [hcoord_eq σ', hσ']; exact Equiv.swap_apply_right i j
  have hsum_univ :
      (∑ j ∈ S, #(univ.filter fun σ : Equiv.Perm (Fin n) ↦ permFirstDiffCoord x y hne σ = j)) =
        Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · refine congrArg Finset.card ?_
      ext σ
      exact ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_biUnion.mpr ⟨permFirstDiffCoord x y hne σ,
        mem_filter.mpr ⟨mem_univ _, permFirstDiffCoord_mem _ _ _ _⟩,
        mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩
    · intro j₁ _ j₂ _ hne_j
      rw [Function.onFun, Finset.disjoint_left]
      intro σ h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact hne_j (h1.symm.trans h2)
  have hmul : #S * #(univ.filter fun σ : Equiv.Perm (Fin n) ↦ permFirstDiffCoord x y hne σ = i) =
      Fintype.card (Equiv.Perm (Fin n)) := by
    calc #S * #(univ.filter fun σ : Equiv.Perm (Fin n) ↦ permFirstDiffCoord x y hne σ = i)
        = ∑ _j ∈ S, #(univ.filter fun σ : Equiv.Perm (Fin n) ↦
            permFirstDiffCoord x y hne σ = i) := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ j ∈ S, #(univ.filter fun σ : Equiv.Perm (Fin n) ↦
            permFirstDiffCoord x y hne σ = j) := Finset.sum_congr rfl fun j hj ↦ hsame j hj
      _ = Fintype.card (Equiv.Perm (Fin n)) := hsum_univ
  have hcast : (#S : ℝ) *
      (#(univ.filter fun σ : Equiv.Perm (Fin n) ↦ permFirstDiffCoord x y hne σ = i) : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by exact_mod_cast hmul
  have hcard_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by positivity
  field_simp [hS_pos.ne', hcard_pos.ne']; linarith

/-- Depth parameter `d = max 1 (Nat.clog 2 n)` used by `diffCoordSampleProto`. -/
@[expose] def diffSampleDepth (n : ℕ) : ℕ := max 1 (Nat.clog 2 n)

/-- Finite public-coin protocol type for **Fact 23** on length-`n` bitstrings. -/
abbrev DiffSampleCoin (n : ℕ) : Type :=
  Equiv.Perm (Fin n) × (Fin (5 * diffSampleDepth n + 20) → StepMasks (diffSampleDepth n) 10)

/-- Public-coin differing-coordinate sampling protocol for **Fact 23**. -/
@[expose] def diffCoordSampleProto (n : ℕ) (r : DiffSampleCoin n) :
    Protocol (BitString n) (BitString n) (Option (Fin n)) :=
  let d := diffSampleDepth n
  protoLift
    (fun x ↦ padPowTwo n d (x ∘ r.1))
    (fun y ↦ padPowTwo n d (y ∘ r.1))
    (fun o ↦ o.bind fun k ↦ if h : k.val < n then some (r.1 ⟨k.val, h⟩) else none)
    (noisySearchAuxProto d 10 (5 * d + 20) r.2 [])

theorem depth_diffCoordSampleProto_le (n : ℕ) (r : DiffSampleCoin n) :
    (diffCoordSampleProto n r).depth ≤ (5 * diffSampleDepth n + 20) * 32 := by
  rw [diffCoordSampleProto, depth_protoLift]
  exact depth_noisySearchAuxProto_le (diffSampleDepth n) 10 (5 * diffSampleDepth n + 20) r.2 []

theorem prob_diffCoordSampleProto_ne_ideal {n : ℕ} {x y : BitString n} (hne : x ≠ y) :
    (#(univ.filter fun r : DiffSampleCoin n ↦
      (diffCoordSampleProto n r).run x y ≠ some (permFirstDiffCoord x y hne r.1)) : ℝ) /
      (Fintype.card (DiffSampleCoin n) : ℝ) ≤ (1 / 2 : ℝ) ^ (11 * diffSampleDepth n + 60) := by
  classical
  let d := diffSampleDepth n
  have hd : 1 ≤ d := le_max_left 1 _
  have hn_le : n ≤ 2 ^ d := (Nat.le_pow_clog (by omega : 1 < 2) n).trans
    (Nat.pow_le_pow_right (by omega) (le_max_right 1 _))
  let T := 5 * d + 20
  let B := 10
  have herr_perm : ∀ σ : Equiv.Perm (Fin n),
      (#(univ.filter fun ms : Fin T → StepMasks d B ↦
        (diffCoordSampleProto n (σ, ms)).run x y ≠ some (permFirstDiffCoord x y hne σ)) : ℝ) /
      (Fintype.card (Fin T → StepMasks d B) : ℝ) ≤ (1 / 2 : ℝ) ^ (11 * d + 60) := by
    intro σ
    let kStar := (permFirstDiffPos x y hne σ).val
    have hk_lt_n : kStar < n := (permFirstDiffPos x y hne σ).isLt
    have hk_lt : kStar < 2 ^ d := lt_of_lt_of_le hk_lt_n hn_le
    have hk_diff : padPowTwo n d (x ∘ σ) ⟨kStar, hk_lt⟩ ≠
        padPowTwo n d (y ∘ σ) ⟨kStar, hk_lt⟩ := by
      simp only [padPowTwo_apply, hk_lt_n, ↓reduceDIte, Function.comp_apply]
      exact permFirstDiffCoord_mem x y hne σ
    have hk_min : ∀ i : Fin (2 ^ d), i.val < kStar →
        padPowTwo n d (x ∘ σ) i = padPowTwo n d (y ∘ σ) i := by
      intro i hi
      have hi_n : i.val < n := lt_of_lt_of_le hi hk_lt_n.le
      simp only [padPowTwo_apply, hi_n, ↓reduceDIte, Function.comp_apply]
      exact permFirstDiffPos_min x y hne σ hi
    have hsub :
        (univ.filter fun ms : Fin T → StepMasks d B ↦
          (diffCoordSampleProto n (σ, ms)).run x y ≠ some (permFirstDiffCoord x y hne σ)) ⊆
        (univ.filter fun ms : Fin T → StepMasks d B ↦
          (noisySearchAuxProto d B T ms []).run
            (padPowTwo n d (x ∘ σ)) (padPowTwo n d (y ∘ σ)) ≠ some ⟨kStar, hk_lt⟩) := by
      intro ms hm
      simp only [mem_filter, mem_univ, true_and] at hm ⊢
      intro hrun; apply hm
      rw [diffCoordSampleProto, run_protoLift, hrun]
      simp [Option.bind, hk_lt_n, kStar, permFirstDiffCoord]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
      (Nat.cast_nonneg _)).trans (prob_noisySearchAuxProto_ne_le hd hk_lt hk_diff hk_min)
  let M : ℝ := Fintype.card (Fin T → StepMasks d B)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hP_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum :
      (#(univ.filter fun r : DiffSampleCoin n ↦
        (diffCoordSampleProto n r).run x y ≠ some (permFirstDiffCoord x y hne r.1)) : ℝ) =
      ∑ σ : Equiv.Perm (Fin n),
        (#(univ.filter fun ms : Fin T → StepMasks d B ↦
          (diffCoordSampleProto n (σ, ms)).run x y ≠ some (permFirstDiffCoord x y hne σ)) : ℝ) := by
    let f : Equiv.Perm (Fin n) → Finset (DiffSampleCoin n) := fun σ ↦
      (univ.filter fun ms : Fin T → StepMasks d B ↦
        (diffCoordSampleProto n (σ, ms)).run x y ≠ some (permFirstDiffCoord x y hne σ)).map
        ⟨fun ms ↦ (σ, ms), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hbi : (univ.filter fun r : DiffSampleCoin n ↦
        (diffCoordSampleProto n r).run x y ≠ some (permFirstDiffCoord x y hne r.1)) =
        (univ : Finset (Equiv.Perm (Fin n))).biUnion f := by
      ext ⟨σ, ms⟩
      refine ⟨fun h ↦ mem_biUnion.mpr ⟨σ, mem_univ _,
        mem_map.mpr ⟨ms, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩, rfl⟩⟩, fun h ↦ ?_⟩
      obtain ⟨_, _, hms⟩ := mem_biUnion.mp h
      obtain ⟨ms', h', heq⟩ := mem_map.mp hms
      cases heq
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h').2⟩
    exact_mod_cast (by
      rw [hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun σ _ ↦ Finset.card_map _
      · intro σ₁ _ σ₂ _ hne_σ
        rw [Function.onFun, Finset.disjoint_left]
        intro ⟨σ, ms⟩ h1 h2
        obtain ⟨_, _, heq1⟩ := mem_map.mp h1
        obtain ⟨_, _, heq2⟩ := mem_map.mp h2
        cases heq1; exact hne_σ (Prod.mk.inj heq2).1.symm)
  have hcard_coin : (Fintype.card (DiffSampleCoin n) : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M := by
    rw [show Fintype.card (DiffSampleCoin n) =
        Fintype.card (Equiv.Perm (Fin n)) * Fintype.card (Fin T → StepMasks d B)
      from Fintype.card_prod _ _, Nat.cast_mul]
  rw [hsum, hcard_coin]
  have hle_sum :
      (∑ σ : Equiv.Perm (Fin n),
        (#(univ.filter fun ms : Fin T → StepMasks d B ↦
          (diffCoordSampleProto n (σ, ms)).run x y ≠ some (permFirstDiffCoord x y hne σ)) : ℝ)) ≤
      ∑ _σ : Equiv.Perm (Fin n), M * (1 / 2 : ℝ) ^ (11 * d + 60) :=
    Finset.sum_le_sum fun σ _ ↦ (div_le_iff₀' hM_pos).mp (herr_perm σ)
  calc (∑ σ : Equiv.Perm (Fin n), _) / ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M)
      ≤ ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (M * (1 / 2 : ℝ) ^ (11 * d + 60))) /
          ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M) := by
        gcongr; simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hle_sum
    _ = (1 / 2 : ℝ) ^ (11 * d + 60) := by field_simp [hP_pos.ne', hM_pos.ne']

/-- **Fact 23** (near-uniform sampling of predicate `P` on differing coordinates): for any
`x ≠ y` and predicate `P : Fin n → Bool`, evaluating `P` on the output of `diffCoordSampleProto n`
has acceptance probability within `2^(-(11 * diffSampleDepth n + 60))` of the exact density of
`P` on `{i | x i ≠ y i}`. -/
theorem fact23_diff_coord_sample {n : ℕ} {x y : BitString n} (hne : x ≠ y) (P : Fin n → Bool) :
    let S := univ.filter fun i : Fin n ↦ x i ≠ y i
    let pIdeal : ℝ := (#(S.filter fun i ↦ P i = true) : ℝ) / (#S : ℝ)
    let outP : DiffSampleCoin n → Bool := fun r ↦
      match (diffCoordSampleProto n r).run x y with
      | some i => P i
      | none => false
    let pActual : ℝ := (#(univ.filter fun r ↦ outP r = true) : ℝ) /
        (Fintype.card (DiffSampleCoin n) : ℝ)
    |pActual - pIdeal| ≤ (1 / 2 : ℝ) ^ (11 * diffSampleDepth n + 60) := by
  classical
  intro S pIdeal outP pActual
  let d := diffSampleDepth n
  let T := 5 * d + 20
  let M : ℝ := Fintype.card (Fin T → StepMasks d 10)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hP_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := Nat.cast_pos.mpr Fintype.card_pos
  have hC_pos : (0 : ℝ) < Fintype.card (DiffSampleCoin n) := Nat.cast_pos.mpr Fintype.card_pos
  let A := univ.filter fun r : DiffSampleCoin n ↦ outP r = true
  let G := univ.filter fun r : DiffSampleCoin n ↦ P (permFirstDiffCoord x y hne r.1) = true
  let Err := univ.filter fun r : DiffSampleCoin n ↦
    (diffCoordSampleProto n r).run x y ≠ some (permFirstDiffCoord x y hne r.1)
  have hG_prob : (#G : ℝ) / (Fintype.card (DiffSampleCoin n) : ℝ) = pIdeal := by
    have hG_perm : #G =
        #(univ.filter fun σ : Equiv.Perm (Fin n) ↦ P (permFirstDiffCoord x y hne σ) = true) *
          Fintype.card (Fin T → StepMasks d 10) := by
      let S_perm := univ.filter fun σ : Equiv.Perm (Fin n) ↦
        P (permFirstDiffCoord x y hne σ) = true
      rw [← Finset.card_univ, ← Finset.card_product S_perm univ]
      refine Finset.card_bij (fun r _ ↦ r) (fun r hr ↦ by
        simp only [G, S_perm, mem_filter, mem_univ, true_and, mem_product, and_true] at hr ⊢
        exact hr) (fun _ _ _ _ h ↦ h) (fun r hr ↦ by
        simp only [S_perm, mem_product, mem_filter, mem_univ, true_and, and_true] at hr
        exact ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩, rfl⟩)
    have hS_decomp :
        #(univ.filter fun σ : Equiv.Perm (Fin n) ↦ P (permFirstDiffCoord x y hne σ) = true) =
        ∑ i ∈ S.filter (fun i ↦ P i = true),
          #(univ.filter fun σ : Equiv.Perm (Fin n) ↦ permFirstDiffCoord x y hne σ = i) := by
      rw [← Finset.card_biUnion]
      · refine congrArg Finset.card ?_
        ext σ
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, S]
        exact ⟨fun hP ↦ ⟨permFirstDiffCoord x y hne σ, ⟨⟨permFirstDiffCoord_mem x y hne σ, hP⟩,
          rfl⟩⟩,
          fun ⟨i, ⟨_, hPi⟩, heq⟩ ↦ heq ▸ hPi⟩
      · intro i₁ _ i₂ _ hne_i
        rw [Function.onFun, Finset.disjoint_left]
        intro σ h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2
        exact hne_i (h1.symm.trans h2)
    have hperm_unif := card_filter_perm_firstDiffCoord_eq x y hne
    have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr (Finset.card_pos.mpr (by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hne; funext i
      have hi : i ∉ S := by rw [h]; exact notMem_empty _
      simpa [S] using hi))
    have hsum_real :
        (#(univ.filter fun σ : Equiv.Perm (Fin n) ↦ P (permFirstDiffCoord x y hne σ) = true) : ℝ) =
        (#(S.filter fun i ↦ P i = true) : ℝ) *
          ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) / (#S : ℝ)) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hS_decomp
      rw [Nat.cast_sum] at hcast; rw [hcast]
      have hterm : ∀ i ∈ S.filter (fun i ↦ P i = true),
          (#(univ.filter fun σ : Equiv.Perm (Fin n) ↦ permFirstDiffCoord x y hne σ = i) : ℝ) =
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / (#S : ℝ) := by
        intro i hi
        have hEq := hperm_unif i (mem_filter.mp hi).1
        have hmul := (div_eq_div_iff hP_pos.ne' hS_pos.ne').mp hEq
        rw [one_mul] at hmul
        exact (eq_div_iff hS_pos.ne').mpr hmul
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard_coin : (Fintype.card (DiffSampleCoin n) : ℝ) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M := by
      rw [show Fintype.card (DiffSampleCoin n) =
          Fintype.card (Equiv.Perm (Fin n)) * Fintype.card (Fin T → StepMasks d 10)
        from Fintype.card_prod _ _, Nat.cast_mul]
    have hG_cast : (#G : ℝ) =
        (#(univ.filter fun σ : Equiv.Perm (Fin n) ↦
          P (permFirstDiffCoord x y hne σ) = true) : ℝ) * M := by
      rw [hG_perm, Nat.cast_mul]
    rw [hG_cast, hsum_real, hcard_coin]
    dsimp only [pIdeal]
    field_simp [hP_pos.ne', hM_pos.ne', hS_pos.ne']
  have hAG : A ⊆ G ∪ Err := fun r hr ↦ by
    by_cases herr : r ∈ Err
    · exact mem_union_right _ herr
    · simp only [Err, mem_filter, mem_univ, true_and, not_ne_iff] at herr
      simp only [A, outP, herr, mem_filter, mem_univ, true_and] at hr
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hr⟩)
  have hGA : G ⊆ A ∪ Err := fun r hr ↦ by
    by_cases herr : r ∈ Err
    · exact mem_union_right _ herr
    · simp only [Err, mem_filter, mem_univ, true_and, not_ne_iff] at herr
      simp only [G, mem_filter, mem_univ, true_and] at hr
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by simp [outP, herr, hr]⟩)
  have hc1 : (#A : ℝ) ≤ (#G : ℝ) + (#Err : ℝ) :=
    by exact_mod_cast (card_le_card hAG).trans (card_union_le _ _)
  have hc2 : (#G : ℝ) ≤ (#A : ℝ) + (#Err : ℝ) :=
    by exact_mod_cast (card_le_card hGA).trans (card_union_le _ _)
  have hdiff_le : |pActual - pIdeal| ≤ (#Err : ℝ) / (Fintype.card (DiffSampleCoin n) : ℝ) := by
    rw [← hG_prob]
    change |(#A : ℝ) / (Fintype.card (DiffSampleCoin n) : ℝ) -
        (#G : ℝ) / (Fintype.card (DiffSampleCoin n) : ℝ)| ≤
      (#Err : ℝ) / (Fintype.card (DiffSampleCoin n) : ℝ)
    rw [← sub_div, abs_div, abs_of_pos hC_pos]
    exact div_le_div_of_nonneg_right (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) hC_pos.le
  exact hdiff_le.trans (prob_diffCoordSampleProto_ne_ideal hne)

end Papers.lipics_stacs_2024_39
