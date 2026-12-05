module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.UnitMongeTree
public import Papers.arxiv_2404_13486.UnitMongeCuts
public import Papers.arxiv_2404_13486.MPCRoute

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.MPCReplicate

/-!
# Section 3.2 Grid-Line MPC Helpers and Phases A–B (Root and Tree Descent)

This module provides the fixed-width helpers, sub-stage protocol definitions, and correctness/space
proofs for Phases A (root `rankLt` batch) and B (`T`-level `H`-ary tree descent) of Section 3.2
(`main.tex:541-583`) of Jaehyun Koo, *An Optimal MPC Algorithm for Subunit-Monge Matrix
Multiplication, with Applications to LIS* (`arXiv:2404.13486`).

## Main definitions

- `MPCProtocol.seqIter`: `K`-step sequential iteration combinator.
- `padToB`, `ownedLines`: zero-routing query padding and per-machine grid-line ownership.
- `gridLineRounds`, `gridLineSpace`: round and space bounds for the Section 3.2 protocol.
- `gridRootStage`, `gridDescendOneLevel`, `gridPrepDelta`, `gridDeltaOneLevel`, `gridFinish`:
  five sub-stage protocols composing `unitMongeGridLineProto`.

## Main results

- `MPCProtocol.seqIter_run_and_space`
- `distArray_lineTable_eq`, `fwLocalBatchSearch_correct_and_space`
- `rankLt_le_card`, `rankLt_wvec2_rootKey`, `rankLt_wvec3_treeKey`
- `gridRootStage_correct_and_space`, `gridDescendOneLevel_correct_and_space`
-/

public section

namespace Papers.arxiv_2404_13486

section GridHelpers

/-- Sequentially compose `step 0`, `step 1`, ..., `step (K - 1)`, each running for `rStep` rounds.
-/
def MPCProtocol.seqIter {m : ℕ} {W : Type*} (step : ℕ → MPCProtocol m W) (rStep : ℕ) :
    ℕ → MPCProtocol m W
  | 0 => MPCProtocol.idle m W
  | k + 1 => (MPCProtocol.seqIter step rStep k).seq (k * rStep) (step k)

/-- Induction principle for `MPCProtocol.seqIter` correctness and space. -/
theorem MPCProtocol.seqIter_run_and_space {m rStep S : ℕ} {W : Type*}
    (step : ℕ → MPCProtocol m W) (states : ℕ → Fin m → List W) :
    ∀ K : ℕ,
      (∀ u, (states 0 u).length ≤ S) →
      (∀ s < K, (step s).run (states s) rStep = states (s + 1) ∧
        (step s).RespectsSpace (states s) rStep S) →
      (MPCProtocol.seqIter step rStep K).run (states 0) (K * rStep) = states K ∧
      (MPCProtocol.seqIter step rStep K).RespectsSpace (states 0) (K * rStep) S := by
  intro K h0 hsteps
  induction K with
  | zero =>
    simp only [Nat.zero_mul, MPCProtocol.seqIter]
    exact ⟨MPCProtocol.run_idle _ _, MPCProtocol.respectsSpace_idle _ _ _ h0⟩
  | succ k ih =>
    rcases ih (fun s hs ↦ hsteps s (Nat.lt_succ_of_lt hs)) with ⟨hrun_k, hsp_k⟩
    rcases hsteps k (Nat.lt_succ_self k) with ⟨hrun_last, hsp_last⟩
    have hmul : (k + 1) * rStep = k * rStep + rStep := Nat.succ_mul k rStep
    rw [hmul, MPCProtocol.seqIter]
    refine ⟨?_, ?_⟩
    · funext u
      rw [MPCProtocol.run_seq, hrun_k]
      exact congrFun hrun_last u
    · refine MPCProtocol.respectsSpace_seq hsp_k ?_
      rw [hrun_k]; exact hsp_last

/-- Pad a list `l` of length `≤ b` to exact length `b` with default element `d`. -/
def padToB {X : Type*} (b : ℕ) (d : X) (l : List X) : List X :=
  l ++ List.replicate (b - l.length) d

/-- Length of `padToB b d l` equals `b` whenever `l.length ≤ b`. -/
theorem padToB_length {X : Type*} {b : ℕ} (d : X) {l : List X} (hl : l.length ≤ b) :
    (padToB b d l).length = b := by
  simp [padToB]; omega

/-- Taking the first `l.length` elements of `padToB b d l` recovers `l`. -/
theorem take_padToB {X : Type*} (b : ℕ) (d : X) (l : List X) :
    (padToB b d l).take l.length = l := by
  simp [padToB]

/-- Grid lines owned by machine `u : Fin m` under `distArray (qG + 1)` across `m * qG + 1` lines. -/
def ownedLines (m qG : ℕ) (u : Fin m) : List (Fin (m * qG + 1)) :=
  distArray (qG + 1) (fun L : Fin (m * qG + 1) ↦ L) u

/-- Each machine owns at most `qG + 1` grid lines. -/
theorem ownedLines_length_le (m qG : ℕ) (u : Fin m) : (ownedLines m qG u).length ≤ qG + 1 :=
  distArray_length_le (Nat.succ_pos qG) _ u

/-- Distributing a table `f : Fin ((m * qG + 1) * h) → X` with block size `(qG + 1) * h` matches
mapping over `ownedLines m qG u` and `List.finRange h`. -/
theorem distArray_lineTable_eq {m qG h : ℕ} {X : Type*} (hh : 0 < h)
    (f : Fin ((m * qG + 1) * h) → X) (u : Fin m) :
    distArray ((qG + 1) * h) f u =
      (ownedLines m qG u).flatMap fun L ↦
        (List.finRange h).map fun k : Fin h ↦
          f ⟨L.val * h + k.val, by
            have h1 : (L.val + 1) * h ≤ (m * qG + 1) * h := Nat.mul_le_mul_right h L.isLt
            have h2 : (L.val + 1) * h = L.val * h + h := by ring
            have hk := k.isLt; omega⟩ := by
  rw [ownedLines, distArray_eq_finRange_b (Nat.succ_pos qG),
    distArray_eq_finRange_b (Nat.mul_pos (Nat.succ_pos qG) hh)]
  have hL : ∀ t : Fin (qG + 1),
      (List.finRange h).filterMap (fun k : Fin h ↦
        if hlt : u.val * ((qG + 1) * h) + (t.val * h + k.val) < (m * qG + 1) * h then
          some (f ⟨u.val * ((qG + 1) * h) + (t.val * h + k.val), hlt⟩)
        else none) =
      if hltL : u.val * (qG + 1) + t.val < m * qG + 1 then
        (List.finRange h).map fun k : Fin h ↦
          f ⟨(u.val * (qG + 1) + t.val) * h + k.val, by
            have h1 : (u.val * (qG + 1) + t.val + 1) * h ≤ (m * qG + 1) * h :=
              Nat.mul_le_mul_right h hltL
            have h2 : (u.val * (qG + 1) + t.val + 1) * h =
                (u.val * (qG + 1) + t.val) * h + h := by ring
            have hk := k.isLt; omega⟩
      else [] := by
    intro t
    by_cases hltL : u.val * (qG + 1) + t.val < m * qG + 1
    · simp only [hltL, ↓reduceDIte]
      have haux : ∀ l : List (Fin h),
          (l.filterMap fun k : Fin h ↦
            if hlt : u.val * ((qG + 1) * h) + (t.val * h + k.val) < (m * qG + 1) * h then
              some (f ⟨u.val * ((qG + 1) * h) + (t.val * h + k.val), hlt⟩)
            else none) =
          l.map fun k : Fin h ↦
            f ⟨(u.val * (qG + 1) + t.val) * h + k.val, by
              have h1 : (u.val * (qG + 1) + t.val + 1) * h ≤ (m * qG + 1) * h :=
                Nat.mul_le_mul_right h hltL
              have h2 : (u.val * (qG + 1) + t.val + 1) * h =
                  (u.val * (qG + 1) + t.val) * h + h := by ring
              have hk := k.isLt; omega⟩ := fun l ↦ by
        induction l with
        | nil => rfl
        | cons k rest ih =>
          have hEq : u.val * ((qG + 1) * h) + (t.val * h + k.val) =
              (u.val * (qG + 1) + t.val) * h + k.val := by ring
          have hlt : u.val * ((qG + 1) * h) + (t.val * h + k.val) < (m * qG + 1) * h := by
            have h1 : (u.val * (qG + 1) + t.val + 1) * h ≤ (m * qG + 1) * h :=
              Nat.mul_le_mul_right h hltL
            have h2 : (u.val * (qG + 1) + t.val + 1) * h =
                (u.val * (qG + 1) + t.val) * h + h := by ring
            have hk := k.isLt; omega
          simp only [List.filterMap_cons, List.map_cons, hlt, ↓reduceDIte, ih]
          congr 2; exact Fin.ext hEq
      exact haux (List.finRange h)
    · simp only [hltL, ↓reduceDIte, List.filterMap_eq_nil_iff]
      intro k _
      have hge : (m * qG + 1) * h ≤ u.val * ((qG + 1) * h) + (t.val * h + k.val) := by
        have h1 : (m * qG + 1) * h ≤ (u.val * (qG + 1) + t.val) * h :=
          Nat.mul_le_mul_right h (by omega)
        have h2 : (u.val * (qG + 1) + t.val) * h = u.val * ((qG + 1) * h) + t.val * h := by ring
        omega
      simp [not_lt.mpr hge]
  have hfinSplit : List.finRange ((qG + 1) * h) =
      (List.finRange (qG + 1)).flatMap fun t : Fin (qG + 1) ↦
        (List.finRange h).map fun k : Fin h ↦ mulAddFin t k := by
    have hperm := distArray_flatMap_eq (m := qG + 1) (b := h) hh le_rfl
      (fun idx : Fin ((qG + 1) * h) ↦ idx)
    have hfun : (distArray h fun idx : Fin ((qG + 1) * h) ↦ idx) =
        fun t : Fin (qG + 1) ↦ (List.finRange h).map fun k : Fin h ↦ mulAddFin t k :=
      funext fun t ↦ distArray_eq_map_finRange hh _ t
    rw [hfun] at hperm
    rw [hperm, List.ofFn_eq_map, List.map_id']
  rw [hfinSplit, List.filterMap_flatMap]
  have hrhs : ((List.finRange (qG + 1)).filterMap fun t : Fin (qG + 1) ↦
      if hlt : u.val * (qG + 1) + t.val < m * qG + 1 then
        some (⟨u.val * (qG + 1) + t.val, hlt⟩ : Fin (m * qG + 1))
      else none).flatMap (fun L ↦ (List.finRange h).map fun k : Fin h ↦
        f ⟨L.val * h + k.val, by
          have h1 : (L.val + 1) * h ≤ (m * qG + 1) * h := Nat.mul_le_mul_right h L.isLt
          have h2 : (L.val + 1) * h = L.val * h + h := by ring
          have hk := k.isLt; omega⟩) =
      (List.finRange (qG + 1)).flatMap fun t : Fin (qG + 1) ↦
        if hltL : u.val * (qG + 1) + t.val < m * qG + 1 then
          (List.finRange h).map fun k : Fin h ↦
            f ⟨(u.val * (qG + 1) + t.val) * h + k.val, by
              have h1 : (u.val * (qG + 1) + t.val + 1) * h ≤ (m * qG + 1) * h :=
                Nat.mul_le_mul_right h hltL
              have h2 : (u.val * (qG + 1) + t.val + 1) * h =
                  (u.val * (qG + 1) + t.val) * h + h := by ring
              have hk := k.isLt; omega⟩
        else [] := by
    generalize List.finRange (qG + 1) = ls
    induction ls with
    | nil => rfl
    | cons t rest ih =>
      simp only [List.filterMap_cons, List.flatMap_cons]
      by_cases hltL : u.val * (qG + 1) + t.val < m * qG + 1
      · simp only [hltL, ↓reduceDIte, List.flatMap_cons, ih]
      · simp only [hltL, ↓reduceDIte, List.nil_append, ih]
  rw [hrhs]
  refine List.flatMap_congr fun t _ ↦ ?_
  rw [List.filterMap_map]
  simpa [Function.comp_apply, mulAddFin_val] using hL t

/-- Constant-stride `flatMap` indexing lemma. -/
theorem flatMap_const_len_getElem? {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hlen : ∀ a ∈ l, (f a).length = c) :
    ∀ (i : ℕ) (hi : i < l.length) (j : ℕ), j < c →
      (l.flatMap f)[i * c + j]? = (f (l[i]'hi))[j]? := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a t ih =>
    intro i hi j hj
    have ha : (f a).length = c := hlen a List.mem_cons_self
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (ha.symm ▸ hj)]
    | succ i' =>
      have hi' : i' < t.length := by simp at hi; omega
      have hidx : (i' + 1) * c + j = c + (i' * c + j) := by ring
      rw [hidx, List.getElem?_append_right (by omega), ha, Nat.add_sub_cancel_left]
      exact ih (fun x hx ↦ hlen x (List.mem_cons_of_mem a hx)) i' hi' j hj

/-- Length of `l.flatMap f` when every fiber has constant length `c`. -/
theorem flatMap_const_len_length {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (hlen : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hlen a List.mem_cons_self,
      ih fun x hx ↦ hlen x (List.mem_cons_of_mem a hx)]
    ring

/-- Indexing into `List.map` of `List.finRange` via `getD`. -/
theorem getD_map_finRange {X : Type*} (k : ℕ) (f : Fin k → X) (d : X) (i : Fin k) :
    ((List.finRange k).map f).getD i.val d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  simp only [Fin.cast_mk, Fin.eta]

/-- Indexing into a 2-level nested `flatMap` over `List.finRange`. -/
theorem getD_flatMap2 {X : Type*} (k₁ k₂ : ℕ) (f : Fin k₁ → Fin k₂ → X) (d : X)
    (i : Fin k₁) (j : Fin k₂) :
    (((List.finRange k₁).flatMap fun a ↦ (List.finRange k₂).map fun b ↦ f a b).getD
      (i.val * k₂ + j.val) d) = f i j := by
  rw [List.getD_eq_getElem?_getD]
  have h1 := flatMap_const_len_getElem? (List.finRange k₁)
    (fun a ↦ (List.finRange k₂).map fun b ↦ f a b) k₂ (fun _ _ ↦ by simp)
    i.val (by simp) j.val j.isLt
  rw [h1, List.getElem_finRange, List.getElem?_eq_getElem (by simp), Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  simp only [Fin.cast_mk, Fin.eta]

/-- Indexing into a 3-level nested `flatMap` emitting `c`-element lists. -/
theorem getD_flatMap3_pair {X : Type*} (k₁ k₂ k₃ : ℕ)
    (f : Fin k₁ → Fin k₂ → Fin k₃ → List X) (c : ℕ) (hc : ∀ a b e, (f a b e).length = c)
    (d : X) (i : Fin k₁) (j : Fin k₂) (e : Fin k₃) (t : ℕ) (ht : t < c) :
    (((List.finRange k₁).flatMap fun a ↦ (List.finRange k₂).flatMap fun b ↦
      (List.finRange k₃).flatMap fun z ↦ f a b z).getD
      (i.val * (c * k₂ * k₃) + (j.val * k₃ + e.val) * c + t) d) =
    (f i j e)[t]'(by rw [hc]; exact ht) := by
  rw [List.getD_eq_getElem?_getD]
  have hlen3 : ∀ a b, ((List.finRange k₃).flatMap fun z ↦ f a b z).length = k₃ * c := fun a b ↦
    by rw [flatMap_const_len_length _ _ c (fun z _ ↦ hc a b z), List.length_finRange]
  have hlen2 : ∀ a, ((List.finRange k₂).flatMap fun b ↦
      (List.finRange k₃).flatMap fun z ↦ f a b z).length = c * k₂ * k₃ := fun a ↦ by
    rw [flatMap_const_len_length _ _ (k₃ * c) (fun b _ ↦ hlen3 a b), List.length_finRange]; ring
  have hoff_lt : (j.val * k₃ + e.val) * c + t < c * k₂ * k₃ := by
    have h1 : j.val * k₃ + e.val + 1 ≤ k₂ * k₃ := by
      have hj : j.val + 1 ≤ k₂ := j.isLt
      have hmul : (j.val + 1) * k₃ ≤ k₂ * k₃ := Nat.mul_le_mul_right k₃ hj
      have hhe := e.isLt; nlinarith
    have hmul2 : (j.val * k₃ + e.val + 1) * c ≤ k₂ * k₃ * c := Nat.mul_le_mul_right c h1
    nlinarith
  have h1 := flatMap_const_len_getElem? (List.finRange k₁)
    (fun a ↦ (List.finRange k₂).flatMap fun b ↦ (List.finRange k₃).flatMap fun z ↦ f a b z)
    (c * k₂ * k₃) (fun a _ ↦ hlen2 a) i.val (by simp) ((j.val * k₃ + e.val) * c + t) hoff_lt
  have hidx1 : i.val * (c * k₂ * k₃) + (j.val * k₃ + e.val) * c + t =
      i.val * (c * k₂ * k₃) + ((j.val * k₃ + e.val) * c + t) := by omega
  rw [hidx1, h1, List.getElem_finRange]
  simp only [Fin.cast_mk, Fin.eta]
  have hidx2 : (j.val * k₃ + e.val) * c + t = j.val * (k₃ * c) + (e.val * c + t) := by ring
  have hoff2 : e.val * c + t < k₃ * c := by
    have h1' : (e.val + 1) * c ≤ k₃ * c := Nat.mul_le_mul_right c e.isLt; nlinarith
  have h2 := flatMap_const_len_getElem? (List.finRange k₂)
    (fun b ↦ (List.finRange k₃).flatMap fun z ↦ f i b z) (k₃ * c) (fun b _ ↦ hlen3 i b)
    j.val (by simp) (e.val * c + t) hoff2
  rw [hidx2, h2, List.getElem_finRange]
  simp only [Fin.cast_mk, Fin.eta]
  have h3 := flatMap_const_len_getElem? (List.finRange k₃) (fun z ↦ f i j z) c
    (fun z _ ↦ hc i j z) e.val (by simp) t ht
  rw [h3, List.getElem_finRange]
  simp only [Fin.cast_mk, Fin.eta]
  rw [List.getElem?_eq_getElem (by rw [hc i j e]; exact ht), Option.getD_some]

/-- Indexing into a 4-level nested `flatMap` emitting 2-element lists. -/
theorem getD_flatMap4_pair {X : Type*} (k₁ k₂ k₃ k₄ : ℕ)
    (f : Fin k₁ → Fin k₂ → Fin k₃ → Fin k₄ → List X) (hc : ∀ a b e z, (f a b e z).length = 2)
    (d : X) (i : Fin k₁) (j : Fin k₂) (e : Fin k₃) (z : Fin k₄) (t : ℕ) (ht : t < 2) :
    (((List.finRange k₁).flatMap fun a ↦ (List.finRange k₂).flatMap fun b ↦
      (List.finRange k₃).flatMap fun c ↦ (List.finRange k₄).flatMap fun y ↦ f a b c y).getD
      (i.val * (2 * k₂ * k₃ * k₄) + (j.val * k₃ + e.val) * (2 * k₄) + z.val * 2 + t) d) =
    (f i j e z)[t]'(by rw [hc]; exact ht) := by
  have hlen4 : ∀ a b c, ((List.finRange k₄).flatMap fun y ↦ f a b c y).length = 2 * k₄ :=
    fun a b c ↦ by
      rw [flatMap_const_len_length _ _ 2 (fun y _ ↦ hc a b c y), List.length_finRange]; ring
  have hidx : i.val * (2 * k₂ * k₃ * k₄) + (j.val * k₃ + e.val) * (2 * k₄) + z.val * 2 + t =
      i.val * ((2 * k₄) * k₂ * k₃) + (j.val * k₃ + e.val) * (2 * k₄) + (z.val * 2 + t) := by ring
  have hzt : z.val * 2 + t < 2 * k₄ := by have := z.isLt; omega
  rw [hidx, getD_flatMap3_pair k₁ k₂ k₃
    (fun a b c ↦ (List.finRange k₄).flatMap fun y ↦ f a b c y) (2 * k₄) hlen4 d i j e
    (z.val * 2 + t) hzt]
  have hget := flatMap_const_len_getElem? (List.finRange k₄) (fun y ↦ f i j e y) 2
    (fun y _ ↦ hc i j e y) z.val (by simp) t ht
  have h1 : ((List.finRange k₄).flatMap fun y ↦ f i j e y)[z.val * 2 + t]? =
      some ((f i j e z)[t]'(by rw [hc i j e z]; exact ht)) := by
    rw [hget, List.getElem_finRange]
    simp only [Fin.cast_mk, Fin.eta]
    rw [List.getElem?_eq_getElem (by rw [hc i j e z]; exact ht)]
  rw [List.getElem?_eq_getElem (by rw [hlen4]; exact hzt)] at h1
  exact Option.some.inj h1

/-- Upper bound `rankLt A q ≤ nA`. -/
theorem rankLt_le_card {K : Type*} [LinearOrder K] {nA : ℕ} (A : Fin nA → K) (q : K) :
    rankLt A q ≤ nA := by
  rw [rankLt_eq_card_filter]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- Zero-routing local batch `fwSearchWVec`: each machine `u` supplies `≤ b` queries `qs u`,
padded to exact length `b`, and receives back `(qs u).map (fun q ↦ encodeNatWord w (rankLt A q))`
on machine `u` while preserving `saved u`. -/
theorem fwLocalBatchSearch_correct_and_space {k B L b w sS : ℕ}
    (hk : 0 < k) (hB : 0 < B) (hL : 1 ≤ L) (hb : 0 < b)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b) (hmL : cs.prod ≤ B ^ L)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hM_w : cs.prod * (2 * b) + 1 < 2 ^ w)
    (hsp_w : (k + 4) * ((L + 1) * B + 1 + 4 * b) + 1 < 2 ^ w)
    (A : Fin (cs.prod * b) → WVec w k)
    (qs : Fin cs.prod → List (WVec w k)) (hqs : ∀ u, (qs u).length ≤ b)
    (saved : Fin cs.prod → List (Fin (2 ^ w))) (hS : ∀ u, (saved u).length ≤ sS) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let R := colSortRounds cs.length + 2 * L + 10
    let S_search := (k + 4) * ((L + 1) * B + 1 + 4 * b) + 1
    let active : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦
      packPair w ((distArray b A u).flatMap WVec.toList)
        ((padToB b (WVec.zero w k) (qs u)).flatMap WVec.toList)
    let init : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦ packPair w (active u) (saved u)
    (∀ u : Fin cs.prod,
      ((fwSearchWVec k hk cs hcs1 B L b (2 * b) w).withSaved R).run init (R + 2) u =
        packPair w ((padToB b (WVec.zero w k) (qs u)).map
          fun q ↦ encodeNatWord w (rankLt A q)) (saved u)) ∧
    ((fwSearchWVec k hk cs hcs1 B L b (2 * b) w).withSaved R).RespectsSpace init (R + 2)
      (2 * (S_search + sS) + 1) := by
  intro hcs1 R S_search active init
  let m := cs.prod
  let Q : Fin (m * b) → WVec w k := fun j ↦
    let u : Fin m := ⟨j.val / b, Nat.div_lt_of_lt_mul (mul_comm m b ▸ j.isLt)⟩
    (padToB b (WVec.zero w k) (qs u))[j.val % b]'(by
      rw [padToB_length _ (hqs u)]; exact Nat.mod_lt _ hb)
  have hdistQ : ∀ u : Fin m, distArray b Q u = padToB b (WVec.zero w k) (qs u) := by
    intro u
    rw [distArray_eq_map_finRange hb]
    refine List.ext_getElem
      (by rw [List.length_map, List.length_finRange, padToB_length _ (hqs u)]) fun i h1' h2' ↦ ?_
    have hi : i < b := by rwa [List.length_map, List.length_finRange] at h1'
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    dsimp only [Q]
    have hdiv : (mulAddFin u ⟨i, hi⟩).val / b = u.val := by
      rw [mulAddFin_val, mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hi, add_zero]
    have hmod : (mulAddFin u ⟨i, hi⟩).val % b = i := by
      rw [mulAddFin_val, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    have hget : ∀ (u' : Fin m) (j : ℕ) (hj : j < (padToB b (WVec.zero w k) (qs u')).length),
        u' = u → j = i → (padToB b (WVec.zero w k) (qs u'))[j]'hj =
          (padToB b (WVec.zero w k) (qs u))[i]'h2' := by
      rintro _ _ _ rfl rfl; rfl
    exact hget _ _ _ (Fin.ext hdiv) hmod
  have hkb_w : k * b < 2 ^ w := by
    have h1 : k * b ≤ (k + 4) * ((L + 1) * B + 1 + 4 * b) :=
      calc k * b ≤ (k + 4) * b := Nat.mul_le_mul_right b (by omega)
        _ ≤ (k + 4) * ((L + 1) * B + 1 + 4 * b) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hsrch := fwSearchWVec_correct_and_space (k := k) (B := B) (L := L) (b := b) (b_sort := 2 * b)
    (w := w) hk hB hL hb le_rfl (dvd_mul_right 2 b) cs hcs hmL le_rfl le_rfl
    h10 hL_w hB_w hkb_w hM_w A Q
  have hact_eq : active = fun u ↦ packPair w ((distArray b A u).flatMap WVec.toList)
      ((distArray b Q u).flatMap WVec.toList) :=
    funext fun u ↦ by dsimp only [active]; rw [hdistQ u]
  have hsp_srch : (fwSearchWVec k hk cs hcs1 B L b (2 * b) w).RespectsSpace active R S_search := by
    rw [hact_eq]
    have hEq : (k + 4) * ((L + 1) * B + 1 + 2 * (2 * b)) + 1 = S_search := by
      dsimp only [S_search]; ring
    rw [← hEq]; exact hsrch.2
  have hw := MPCProtocol.withSaved_run_and_space (by omega : 1 < 2 ^ w) hsp_w hsp_srch hS
  refine ⟨fun u ↦ ?_, hw.2⟩
  rw [hw.1 u, hact_eq, hsrch.1 u]
  congr 1
  rw [distArray_eq_map_finRange hb, ← hdistQ u, distArray_eq_map_finRange hb, List.map_map]
  rfl

/-- `rankLt` bridge on 2-word vectors matching `rootKey perm col`. -/
theorem rankLt_wvec2_rootKey {h n w : ℕ} (hn_w : n + 1 < 2 ^ w) (hh_w : h < 2 ^ w)
    (perm : Fin n → Fin n) (col : Fin n → Fin h) (x : Fin h) (j : Fin (n + 1)) :
    rankLt (fun r : Fin n ↦ wvec2 (encodeNatWord w (col r).val) (encodeNatWord w (perm r).val))
      (wvec2 (encodeNatWord w x.val) (encodeNatWord w j.val)) =
    rankLt (rootKey perm col) (toLex (x.val, j.val)) := by
  rw [rankLt_eq_card_filter, rankLt_eq_card_filter]
  congr 1; ext r
  have hp_w : (perm r).val < 2 ^ w := lt_trans (perm r).isLt (by omega)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [rootKey_lt_iff, wvec2_lt_iff, Prod.Lex.lt_iff]
  simp only [ofLex_toLex,
    encodeNatWord_val (lt_trans (col r).isLt hh_w), encodeNatWord_val hp_w,
    encodeNatWord_val (lt_trans x.isLt hh_w),
    encodeNatWord_val (lt_of_lt_of_le j.isLt (le_of_lt hn_w))]

/-- `rankLt` bridge on 3-word vectors matching `treeKey perm col stepSz`. -/
theorem rankLt_wvec3_treeKey {h n w : ℕ} (hn_w : n + 1 < 2 ^ w) (hh_w : h < 2 ^ w)
    (perm : Fin n → Fin n) (col : Fin n → Fin h) {stepSz : ℕ}
    {wNode : ℕ} (hw_lt : wNode < 2 ^ w) (x : Fin h) (j : Fin (n + 1)) :
    rankLt (fun r : Fin n ↦ wvec3 (encodeNatWord w (r.val / stepSz))
        (encodeNatWord w (col r).val) (encodeNatWord w (perm r).val))
      (wvec3 (encodeNatWord w wNode) (encodeNatWord w x.val) (encodeNatWord w j.val)) =
    rankLt (treeKey perm col stepSz) (toLex (wNode, toLex (x.val, j.val))) := by
  rw [rankLt_eq_card_filter, rankLt_eq_card_filter]
  congr 1; ext r
  have hdiv_w : r.val / stepSz < 2 ^ w :=
    lt_of_le_of_lt (Nat.div_le_self r.val stepSz) (by have := r.isLt; omega)
  have hp_w : (perm r).val < 2 ^ w := lt_trans (perm r).isLt (by omega)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [treeKey_lt_iff, wvec3_lt_iff, Prod.Lex.lt_iff]
  simp only [ofLex_toLex, Prod.Lex.lt_iff,
    encodeNatWord_val hdiv_w, encodeNatWord_val (lt_trans (col r).isLt hh_w),
    encodeNatWord_val hp_w, encodeNatWord_val hw_lt,
    encodeNatWord_val (lt_trans x.isLt hh_w),
    encodeNatWord_val (lt_of_lt_of_le j.isLt (le_of_lt hn_w))]

end GridHelpers

section GridStages

/-- Round count of `unitMongeGridLineProto`. -/
abbrev gridLineRounds (csLen L T : ℕ) : ℕ :=
  (2 * T + 1) * (colSortRounds csLen + 2 * L + 14) + 2

/-- Equational formula for `gridLineRounds`. -/
theorem gridLineRounds_eq (csLen L T : ℕ) :
    gridLineRounds csLen L T = (2 * T + 1) * (colSortRounds csLen + 2 * L + 14) + 2 := by rfl

/-- Space bound of `unitMongeGridLineProto`. -/
abbrev gridLineSpace (B L b : ℕ) : ℕ :=
  14 * ((L + 1) * B + 1) + 64 * b + 5

/-- Equational formula for `gridLineSpace`. -/
theorem gridLineSpace_eq (B L b : ℕ) :
    gridLineSpace B L b = 14 * ((L + 1) * B + 1) + 64 * b + 5 := by rfl

/-- Phase A of Section 3.2: evaluate root values `δ_{q, r}(0, line * G)` via one `fwSearchWVec 2`
batch and initialize tree-descent state plus adjacent root values. -/
def gridRootStage (h G qG b B L w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let n := m * b
  let B_blk := n / h
  let Rsearch := colSortRounds cs.length + 2 * L + 10
  let prep : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let permS := mem.take b
    let colS := mem.drop b
    let arr := (colS.zip permS).map fun p ↦ wvec2 p.1 p.2
    let qs := (ownedLines m qG u).flatMap fun line ↦
      (List.finRange h).map fun x : Fin h ↦
        wvec2 (encodeNatWord w x.val) (encodeNatWord w (line.val * G))
    packPair w
      (packPair w (arr.flatMap WVec.toList) ((padToB b (WVec.zero w 2) qs).flatMap WVec.toList))
      mem
  let srch := (fwSearchWVec 2 (by omega) cs hcs1 B L b (2 * b) w).withSaved Rsearch
  let initState : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (ans, savedPC) := unpackPair mem
    let lines := ownedLines m qG u
    let val0At : ℕ → Fin h → Fin h → ℤ := fun idxL q r ↦
      if q < r then
        ∑ x : Fin h, if q ≤ x ∧ x < r then
          ((ans.getD (idxL * h + x.val) (encodeNatWord w 0)).val : ℤ) -
            (((x.val + 1) * B_blk : ℕ) : ℤ)
        else 0
      else 0
    let descState := (List.finRange lines.length).flatMap fun idxL ↦
      (List.finRange h).flatMap fun q ↦
        (List.finRange h).flatMap fun r ↦
          [encodeNatWord w 0, encodeBiasInt w n (val0At idxL.val q r)]
    let adjVal0 := (List.finRange lines.length).flatMap fun idxL ↦
      (List.finRange h).map fun k ↦
        encodeBiasInt w n (if hk : k.val + 1 < h then val0At idxL.val k ⟨k.val + 1, hk⟩ else 0)
    packPair w descState (savedPC ++ adjVal0)
  prep.seq 1 (srch.seq (Rsearch + 2) initState)

/-- Phase B single level `s` of Section 3.2: query `2 * H` tree children per `(line, q, r)` via
`fwSearchWVec 3` and advance one `treeDescendStep`. -/
def gridDescendOneLevel (h H G qG b T B L w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c)
    (s : ℕ) : MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let n := m * b
  let stepSz := H ^ (T - 1 - s)
  let Rsearch := colSortRounds cs.length + 2 * L + 10
  let prep : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (descState, saved) := unpackPair mem
    let permS := saved.take b
    let colS := (saved.drop b).take b
    let arr := ((colS.zip permS).zipIdx).map fun p ↦
      wvec3 (encodeNatWord w ((u.val * b + p.2) / stepSz)) p.1.1 p.1.2
    let lines := ownedLines m qG u
    let qs := (List.finRange lines.length).flatMap fun idxL ↦
      let line := lines[idxL.val]
      (List.finRange h).flatMap fun q ↦
        (List.finRange h).flatMap fun r ↦
          let base := idxL.val * (2 * h * h) + (q.val * h + r.val) * 2
          let v := (descState.getD base (encodeNatWord w 0)).val
          (List.finRange H).flatMap fun d ↦
            [wvec3 (encodeNatWord w (v * H + d.val)) (encodeNatWord w r.val)
                (encodeNatWord w (line.val * G)),
             wvec3 (encodeNatWord w (v * H + d.val)) (encodeNatWord w q.val)
                (encodeNatWord w (line.val * G))]
    packPair w
      (packPair w (arr.flatMap WVec.toList) ((padToB b (WVec.zero w 3) qs).flatMap WVec.toList))
      mem
  let srch := (fwSearchWVec 3 (by omega) cs hcs1 B L b (2 * b) w).withSaved Rsearch
  let upd : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (ans, prevMem) := unpackPair mem
    let (descState, saved) := unpackPair prevMem
    let lines := ownedLines m qG u
    let nextState := (List.finRange lines.length).flatMap fun idxL ↦
      (List.finRange h).flatMap fun q ↦
        (List.finRange h).flatMap fun r ↦
          if q < r then
            let baseS := idxL.val * (2 * h * h) + (q.val * h + r.val) * 2
            let v := (descState.getD baseS (encodeNatWord w 0)).val
            let val := decodeBiasInt n (descState.getD (baseS + 1) (encodeNatWord w 0))
            let baseQ := idxL.val * (2 * h * h * H) + (q.val * h + r.val) * (2 * H)
            let diffs : Fin H → ℤ := fun d ↦
              ((ans.getD (baseQ + d.val * 2) (encodeNatWord w 0)).val : ℤ) -
                ((ans.getD (baseQ + d.val * 2 + 1) (encodeNatWord w 0)).val : ℤ)
            let res := treeDescendStep H diffs v val
            [encodeNatWord w res.1, encodeBiasInt w n res.2]
          else
            [encodeNatWord w 0, encodeBiasInt w n 0]
    packPair w nextState saved
  prep.seq 1 (srch.seq (Rsearch + 2) upd)

-- Phase C sub-stage definitions live in `UnitMongeGridMPC.lean`.

/-- Helper: arithmetic bounds implied by `2 * (qG + 1) * h * h * H ≤ b` and `6 * n + 2 < 2 ^ w`. -/
theorem gridLine_arith_bounds {h H G qG b B L w m : ℕ}
    (hh : 2 ≤ h) (hH : 1 ≤ H) (_hb : 0 < b) (hm : 0 < m)
    (hbEq : b = qG * G) (hq_fit : 2 * (qG + 1) * h * h * H ≤ b)
    (h6n_w : 6 * (m * b) + 2 < 2 ^ w) (hS_w : gridLineSpace B L b < 2 ^ w) :
    h < 2 ^ w ∧
    m * (2 * b) + 1 < 2 ^ w ∧
    (qG + 1) * h ≤ b ∧
    2 * (qG + 1) * h * h ≤ b ∧
    2 * (qG + 1) * h * H ≤ b ∧
    (∀ line : Fin (m * qG + 1), line.val * G ≤ m * b) ∧
    (2 + 4) * ((L + 1) * B + 1 + 4 * b) + 1 < 2 ^ w ∧
    (3 + 4) * ((L + 1) * B + 1 + 4 * b) + 1 < 2 ^ w := by
  have h1 : 2 * (qG + 1) * h * h ≤ b :=
    le_trans (Nat.le_mul_of_pos_right _ hH) hq_fit
  have hqG_h : (qG + 1) * h ≤ b := by
    have ha : (qG + 1) * h ≤ 2 * (qG + 1) * h := by
      have : 2 * (qG + 1) * h = 2 * ((qG + 1) * h) := by ring
      omega
    have hb' : 2 * (qG + 1) * h ≤ 2 * (qG + 1) * h * h :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h2qG_hH : 2 * (qG + 1) * h * H ≤ b := by
    have hmul : (2 * (qG + 1) * h) * H ≤ (2 * (qG + 1) * h * h) * H :=
      Nat.mul_le_mul_right H (Nat.le_mul_of_pos_right _ (by omega))
    exact le_trans hmul hq_fit
  have hh_le_b : h ≤ b :=
    le_trans (by have := Nat.le_mul_of_pos_left h (Nat.succ_pos qG); omega) hqG_h
  have hb_le_n : b ≤ m * b := Nat.le_mul_of_pos_left b hm
  have hline : ∀ line : Fin (m * qG + 1), line.val * G ≤ m * b := fun line ↦ by
    have hle := Nat.le_of_lt_succ line.isLt
    calc line.val * G ≤ (m * qG) * G := Nat.mul_le_mul_right G hle
      _ = m * (qG * G) := by ring
      _ = m * b := by rw [← hbEq]
  have hS_eq : gridLineSpace B L b = 14 * ((L + 1) * B + 1) + 64 * b + 5 := rfl
  refine ⟨by omega, ?_, hqG_h, h1, h2qG_hH, hline, ?_, ?_⟩
  · have : m * (2 * b) = 2 * (m * b) := by ring
    omega
  · have hsp : (2 + 4) * ((L + 1) * B + 1 + 4 * b) + 1 ≤ gridLineSpace B L b := by
      rw [hS_eq]; omega
    omega
  · have hsp : (3 + 4) * ((L + 1) * B + 1 + 4 * b) + 1 ≤ gridLineSpace B L b := by
      rw [hS_eq]; omega
    omega

/-- Helper: zipping `distArray b col` and `distArray b perm`. -/
theorem zip_distArray_eq {m b w h : ℕ} (hb : 0 < b)
    (perm : Fin (m * b) → Fin (m * b)) (col : Fin (m * b) → Fin h) (u : Fin m) :
    (distArray b (fun r ↦ encodeNatWord w (col r).val) u).zip
      (distArray b (fun r ↦ encodeNatWord w (perm r).val) u) =
    (List.finRange b).map fun off ↦
      (encodeNatWord w (col (mulAddFin u off)).val,
       encodeNatWord w (perm (mulAddFin u off)).val) := by
  rw [distArray_eq_map_finRange hb, distArray_eq_map_finRange hb]
  refine List.ext_getElem (by simp) fun i h1' _ ↦ ?_
  have hi : i < b := by simpa using h1'
  simp only [List.getElem_zip, List.getElem_map, List.getElem_finRange, Fin.cast_mk]

/-- Helper: `((List.finRange b).map f).zipIdx`. -/
theorem zipIdx_map_finRange {X : Type*} (b : ℕ) (f : Fin b → X) :
    ((List.finRange b).map f).zipIdx = (List.finRange b).map fun off ↦ (f off, off.val) := by
  refine List.ext_getElem (by simp) fun i h1' _ ↦ ?_
  have hi : i < b := by simpa using h1'
  simp only [List.getElem_zipIdx, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
    Nat.zero_add]

/-- Phase A (`gridRootStage`) correctness and space theorem. -/
theorem gridRootStage_correct_and_space {h H G qG b B L w : ℕ}
    (hh : 2 ≤ h) (hH : 1 ≤ H) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (hbEq : b = qG * G) (hq_fit : 2 * (qG + 1) * h * h * H ≤ b)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b) (hmL : cs.prod ≤ B ^ L)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (h6n_w : 6 * (cs.prod * b) + 2 < 2 ^ w) (hS_w : gridLineSpace B L b < 2 ^ w)
    (perm : Fin (cs.prod * b) → Fin (cs.prod * b)) (col : Fin (cs.prod * b) → Fin h)
    (f : Fin (cs.prod * qG + 1) → Fin h → Fin h → Fin (cs.prod * b + 1) → ℤ)
    (hf_root : ∀ line q r, q < r →
      f line q r 0 = ∑ x : Fin h, if q ≤ x ∧ x < r then
        (rankLt (rootKey perm col) (toLex (x.val, line.val * G)) : ℤ) -
          (((x.val + 1) * ((cs.prod * b) / h) : ℕ) : ℤ)
      else 0) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let m := cs.prod
    let n := m * b
    let Rstep := colSortRounds cs.length + 2 * L + 14
    let S := gridLineSpace B L b
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      distArray b (fun r ↦ encodeNatWord w (perm r).val) u ++
        distArray b (fun r ↦ encodeNatWord w (col r).val) u
    let desc0 : Fin m → List (Fin (2 ^ w)) := fun u ↦
      let lines := ownedLines m qG u
      (List.finRange lines.length).flatMap fun idxL ↦
        (List.finRange h).flatMap fun q ↦
          (List.finRange h).flatMap fun r ↦
            [encodeNatWord w 0, encodeBiasInt w n (if q < r then f lines[idxL.val] q r 0 else 0)]
    let adj0 : Fin m → List (Fin (2 ^ w)) := fun u ↦
      let lines := ownedLines m qG u
      (List.finRange lines.length).flatMap fun idxL ↦
        (List.finRange h).map fun k ↦
          encodeBiasInt w n
            (if hk : k.val + 1 < h then f lines[idxL.val] k ⟨k.val + 1, hk⟩ 0 else 0)
    let out : Fin m → List (Fin (2 ^ w)) := fun u ↦ packPair w (desc0 u) (init u ++ adj0 u)
    (gridRootStage h G qG b B L w cs hcs1).run init Rstep = out ∧
    (gridRootStage h G qG b B L w cs hcs1).RespectsSpace init Rstep S := by
  intro hcs1 m n Rstep S init desc0 adj0 out
  have hm_pos : 0 < m := prod_pos_of_ge_one cs hcs1
  have hbnds := gridLine_arith_bounds hh hH hb hm_pos hbEq hq_fit h6n_w hS_w
  rcases hbnds with ⟨hh_w, hM_w, hqG_h, h2qG_hh, _, hline_le_n, hS_srch2_w, _⟩
  have hn_w : n + 1 < 2 ^ w := by change cs.prod * b + 1 < 2 ^ w; omega
  have hb_w : b < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left b hm_pos) (by change cs.prod * b < 2 ^ w; omega)
  let Rsearch := colSortRounds cs.length + 2 * L + 10
  let S_srch2 := (2 + 4) * ((L + 1) * B + 1 + 4 * b) + 1
  have hS_eq : S = 14 * ((L + 1) * B + 1) + 64 * b + 5 := rfl
  have hS_ws2 : 2 * (S_srch2 + 2 * b) + 1 ≤ S := by dsimp only [S_srch2]; rw [hS_eq]; omega
  have hinit_len : ∀ u, (init u).length = 2 * b := fun u ↦ by
    dsimp only [init]; rw [List.length_append, distArray_length_eq hb, distArray_length_eq hb]; ring
  have hdesc0_le : ∀ u, (desc0 u).length ≤ b := fun u ↦ by
    dsimp only [desc0]
    rw [flatMap_const_len_length _ _ (2 * h * h) fun idxL _ ↦ by
      rw [flatMap_const_len_length _ _ (2 * h) fun q _ ↦ by
        rw [flatMap_const_len_length _ _ 2 (fun _ _ ↦ rfl), List.length_finRange]; ring,
        List.length_finRange]; ring, List.length_finRange]
    calc (ownedLines m qG u).length * (2 * h * h) ≤ (qG + 1) * (2 * h * h) :=
          Nat.mul_le_mul_right _ (ownedLines_length_le m qG u)
      _ = 2 * (qG + 1) * h * h := by ring
      _ ≤ b := h2qG_hh
  have hadj0_le : ∀ u, (adj0 u).length ≤ b := fun u ↦ by
    dsimp only [adj0]
    rw [flatMap_const_len_length _ _ h (fun _ _ ↦ by simp), List.length_finRange]
    exact le_trans (Nat.mul_le_mul_right h (ownedLines_length_le m qG u)) hqG_h
  let Aroot : Fin n → WVec w 2 := fun r ↦
    wvec2 (encodeNatWord w (col r).val) (encodeNatWord w (perm r).val)
  let qsRoot : Fin m → List (WVec w 2) := fun u ↦
    (ownedLines m qG u).flatMap fun line ↦
      (List.finRange h).map fun x : Fin h ↦
        wvec2 (encodeNatWord w x.val) (encodeNatWord w (line.val * G))
  have hqsRoot_le : ∀ u, (qsRoot u).length ≤ b := fun u ↦ by
    dsimp only [qsRoot]
    rw [flatMap_const_len_length _ _ h (fun _ _ ↦ by simp)]
    exact le_trans (Nat.mul_le_mul_right h (ownedLines_length_le m qG u)) hqG_h
  let prep : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let permS := mem.take b; let colS := mem.drop b
    let arr := (colS.zip permS).map fun p ↦ wvec2 p.1 p.2
    let qs := (ownedLines m qG u).flatMap fun line ↦
      (List.finRange h).map fun x : Fin h ↦
        wvec2 (encodeNatWord w x.val) (encodeNatWord w (line.val * G))
    packPair w
      (packPair w (arr.flatMap WVec.toList) ((padToB b (WVec.zero w 2) qs).flatMap WVec.toList))
      mem
  let srch := (fwSearchWVec 2 (by omega) cs hcs1 B L b (2 * b) w).withSaved Rsearch
  let initState : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (ans, savedPC) := unpackPair mem
    let lines := ownedLines m qG u
    let val0At : ℕ → Fin h → Fin h → ℤ := fun idxL q r ↦
      if q < r then
        ∑ x : Fin h, if q ≤ x ∧ x < r then
          ((ans.getD (idxL * h + x.val) (encodeNatWord w 0)).val : ℤ) -
            (((x.val + 1) * (n / h) : ℕ) : ℤ)
        else 0
      else 0
    let descState := (List.finRange lines.length).flatMap fun idxL ↦
      (List.finRange h).flatMap fun q ↦
        (List.finRange h).flatMap fun r ↦
          [encodeNatWord w 0, encodeBiasInt w n (val0At idxL.val q r)]
    let adjVal0 := (List.finRange lines.length).flatMap fun idxL ↦
      (List.finRange h).map fun k ↦
        encodeBiasInt w n (if hk : k.val + 1 < h then val0At idxL.val k ⟨k.val + 1, hk⟩ else 0)
    packPair w descState (savedPC ++ adjVal0)
  let stA1 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (packPair w ((distArray b Aroot u).flatMap WVec.toList)
      ((padToB b (WVec.zero w 2) (qsRoot u)).flatMap WVec.toList)) (init u)
  let stA2 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((padToB b (WVec.zero w 2) (qsRoot u)).map
      fun q ↦ encodeNatWord w (rankLt Aroot q)) (init u)
  have hprep_run : prep.run init 1 = stA1 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [init, stA1]
    rw [List.take_left' (distArray_length_eq hb _ u), List.drop_left' (distArray_length_eq hb _ u)]
    congr 3
    rw [zip_distArray_eq hb perm col u, distArray_eq_map_finRange hb, List.map_map]; rfl
  have hprep_sp : prep.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by rw [hinit_len u, hS_eq]; omega)
      (fun u ↦ by
        have h' := congrFun hprep_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [stA1]
        rw [packPair_length, packPair_length, length_flatMap_wvec, length_flatMap_wvec,
          distArray_length_eq hb, padToB_length _ (hqsRoot_le u), hinit_len u, hS_eq]; omega)
  have hsrch_spec := fwLocalBatchSearch_correct_and_space (k := 2) (B := B) (L := L) (b := b)
    (w := w) (sS := 2 * b) (by omega) hB hL hb cs hcs hmL h10 hL_w hB_w hM_w hS_srch2_w
    Aroot qsRoot hqsRoot_le init (fun u ↦ le_of_eq (hinit_len u))
  have hinit_run : initState.run stA2 1 = out := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [stA2, out]
    have hlen_act : ((padToB b (WVec.zero w 2) (qsRoot u)).map
        fun q ↦ encodeNatWord w (rankLt Aroot q)).length < 2 ^ w := by
      rw [List.length_map, padToB_length _ (hqsRoot_le u), hS_eq] at *; omega
    rw [unpackPair_packPair hlen_act]; dsimp only []
    have hans_get : ∀ (idxL : Fin (ownedLines m qG u).length) (x : Fin h),
        (((padToB b (WVec.zero w 2) (qsRoot u)).map
          fun q ↦ encodeNatWord w (rankLt Aroot q)).getD (idxL.val * h + x.val)
            (encodeNatWord w 0)).val =
        rankLt (rootKey perm col) (toLex (x.val, ((ownedLines m qG u)[idxL.val]).val * G)) := by
      intro idxL x
      have hlt_qs : idxL.val * h + x.val < (qsRoot u).length := by
        dsimp only [qsRoot]; rw [flatMap_const_len_length _ _ h (fun _ _ ↦ by simp)]
        have h1' : (idxL.val + 1) * h ≤ (ownedLines m qG u).length * h :=
          Nat.mul_le_mul_right h idxL.isLt
        have hx := x.isLt; nlinarith
      rw [List.getD_eq_getElem?_getD, padToB, List.map_append,
        List.getElem?_append_left (by rw [List.length_map]; exact hlt_qs),
        List.getElem?_map]
      have hqget := flatMap_const_len_getElem? (ownedLines m qG u)
        (fun line ↦ (List.finRange h).map fun y : Fin h ↦
          wvec2 (encodeNatWord w y.val) (encodeNatWord w (line.val * G))) h
        (fun _ _ ↦ by simp) idxL.val idxL.isLt x.val x.isLt
      dsimp only [qsRoot]
      rw [hqget, List.getElem?_eq_getElem (by simp), Option.map_some, Option.getD_some,
        List.getElem_map, List.getElem_finRange]
      simp only [Fin.cast_mk, Fin.eta]
      have hline_lt : ((ownedLines m qG u)[idxL.val]).val * G < n + 1 :=
        Nat.lt_succ_of_le (hline_le_n _)
      have hrk_eq := rankLt_wvec2_rootKey hn_w hh_w perm col x
        ⟨((ownedLines m qG u)[idxL.val]).val * G, hline_lt⟩
      have hrk_lt : rankLt Aroot (wvec2 (encodeNatWord w x.val)
          (encodeNatWord w (((ownedLines m qG u)[idxL.val]).val * G))) < 2 ^ w :=
        lt_of_le_of_lt (rankLt_le_card ..) (by omega)
      rw [encodeNatWord_val hrk_lt, hrk_eq]
    have hval0_eq : ∀ (idxL : Fin (ownedLines m qG u).length) (q r : Fin h),
        (if q < r then
          ∑ x : Fin h, if q ≤ x ∧ x < r then
            ((((padToB b (WVec.zero w 2) (qsRoot u)).map
              fun q ↦ encodeNatWord w (rankLt Aroot q)).getD (idxL.val * h + x.val)
                (encodeNatWord w 0)).val : ℤ) -
              (((x.val + 1) * (n / h) : ℕ) : ℤ)
          else 0
        else 0) =
        if q < r then f (ownedLines m qG u)[idxL.val] q r 0 else 0 := by
      intro idxL q r
      by_cases hqr : q < r
      · simp only [hqr, ↓reduceIte, hf_root _ q r hqr]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hqx : q ≤ x ∧ x < r
        · simp only [hqx.1, hqx.2, and_self, ↓reduceIte, hans_get idxL x]; rfl
        · simp only [hqx, ↓reduceIte]
      · simp only [hqr, ↓reduceIte]
    congr 1
    · dsimp only [desc0]
      refine List.flatMap_congr fun idxL _ ↦ List.flatMap_congr fun q _ ↦
        List.flatMap_congr fun r _ ↦ ?_
      rw [hval0_eq idxL q r]
    · congr 1
      dsimp only [adj0]
      refine List.flatMap_congr fun idxL _ ↦ List.map_congr_left fun k _ ↦ ?_
      congr 1
      by_cases hk : k.val + 1 < h
      · have hlt : k < ⟨k.val + 1, hk⟩ := by change k.val < k.val + 1; omega
        simp only [hk, ↓reduceDIte, hlt, ↓reduceIte]
        have hv := hval0_eq idxL k ⟨k.val + 1, hk⟩
        simp only [hlt, ↓reduceIte] at hv
        exact hv
      · simp only [hk, ↓reduceDIte]
  have hinit_sp : initState.RespectsSpace stA2 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [stA2]
        rw [packPair_length, List.length_map, padToB_length _ (hqsRoot_le u), hinit_len u, hS_eq]
        omega)
      (fun u ↦ by
        have h' := congrFun hinit_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [out]; rw [packPair_length, List.length_append, hinit_len u, hS_eq]
        have := hdesc0_le u; have := hadj0_le u; omega)
  have hR : Rstep = 1 + ((Rsearch + 2) + 1) := by dsimp only [Rstep, Rsearch]; omega
  rw [hR]; unfold gridRootStage
  refine ⟨?_, ?_⟩
  · change (prep.seq 1 (srch.seq (Rsearch + 2) initState)).run init _ = _
    funext u
    rw [MPCProtocol.run_seq, hprep_run, MPCProtocol.run_seq, funext hsrch_spec.1, hinit_run]
  · change (prep.seq 1 (srch.seq (Rsearch + 2) initState)).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hprep_sp ?_; rw [hprep_run]
    refine MPCProtocol.respectsSpace_seq (MPCProtocol.respectsSpace_mono hsrch_spec.2 hS_ws2) ?_
    rw [funext hsrch_spec.1]; exact hinit_sp

/-- Phase B (`gridDescendOneLevel`) correctness and space theorem for level `s < T`. -/
theorem gridDescendOneLevel_correct_and_space {h H G qG b T B L w : ℕ}
    (hh : 2 ≤ h) (hH : 1 ≤ H) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (hbEq : b = qG * G) (hq_fit : 2 * (qG + 1) * h * h * H ≤ b)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b) (hmL : cs.prod ≤ B ^ L)
    (hnT : cs.prod * b < H ^ T)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w)
    (hHT_w : H ^ T < 2 ^ w) (h6n_w : 6 * (cs.prod * b) + 2 < 2 ^ w)
    (hS_w : gridLineSpace B L b < 2 ^ w)
    (perm : Fin (cs.prod * b) → Fin (cs.prod * b)) (col : Fin (cs.prod * b) → Fin h)
    (f : Fin (cs.prod * qG + 1) → Fin h → Fin h → Fin (cs.prod * b + 1) → ℤ)
    (hf_mono : ∀ line q r, q < r → Monotone (f line q r))
    (hf_zero_le : ∀ line q r, q < r → f line q r 0 ≤ 0)
    (hf_bound : ∀ line q r, q < r → ∀ i : Fin (cs.prod * b + 1),
      -((cs.prod * b : ℕ) : ℤ) ≤ f line q r i ∧ f line q r i ≤ (cs.prod * b : ℕ))
    (hf_step : ∀ line q r, q < r → ∀ {stepSz : ℕ}, 0 < stepSz → ∀ wNode : ℕ,
      f line q r (clampFin (cs.prod * b) ((wNode + 1) * stepSz)) -
        f line q r (clampFin (cs.prod * b) (wNode * stepSz)) =
      (rankLt (treeKey perm col stepSz) (toLex (wNode, toLex (r.val, line.val * G))) : ℤ) -
        (rankLt (treeKey perm col stepSz) (toLex (wNode, toLex (q.val, line.val * G))) : ℤ))
    (tailSaved : Fin cs.prod → List (Fin (2 ^ w))) (htail : ∀ u, (tailSaved u).length ≤ b)
    {s : ℕ} (hs : s < T) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let m := cs.prod
    let n := m * b
    let Rstep := colSortRounds cs.length + 2 * L + 14
    let S := gridLineSpace B L b
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      distArray b (fun r ↦ encodeNatWord w (perm r).val) u ++
        distArray b (fun r ↦ encodeNatWord w (col r).val) u
    let diffDesc : Fin (m * qG + 1) → Fin h → Fin h → ℕ → ℕ → ℤ := fun line q r s' wNode ↦
      (rankLt (treeKey perm col (H ^ (T - 1 - s')))
        (toLex (wNode, toLex (r.val, line.val * G))) : ℤ) -
      (rankLt (treeKey perm col (H ^ (T - 1 - s')))
        (toLex (wNode, toLex (q.val, line.val * G))) : ℤ)
    let descAt : ℕ → Fin (m * qG + 1) → Fin h → Fin h → ℕ × ℤ := fun s' line q r ↦
      if q < r then treeDescend H (diffDesc line q r) (f line q r 0) s' else (0, 0)
    let descWords : ℕ → Fin m → List (Fin (2 ^ w)) := fun s' u ↦
      let lines := ownedLines m qG u
      (List.finRange lines.length).flatMap fun idxL ↦
        (List.finRange h).flatMap fun q ↦
          (List.finRange h).flatMap fun r ↦
            let res := descAt s' lines[idxL.val] q r
            [encodeNatWord w res.1, encodeBiasInt w n res.2]
    let stDesc : ℕ → Fin m → List (Fin (2 ^ w)) := fun s' u ↦
      packPair w (descWords s' u) (init u ++ tailSaved u)
    (gridDescendOneLevel h H G qG b T B L w cs hcs1 s).run (stDesc s) Rstep = stDesc (s + 1) ∧
    (gridDescendOneLevel h H G qG b T B L w cs hcs1 s).RespectsSpace (stDesc s) Rstep S := by
  intro hcs1 m n Rstep S init diffDesc descAt descWords stDesc
  have hm_pos : 0 < m := prod_pos_of_ge_one cs hcs1
  have hbnds := gridLine_arith_bounds hh hH hb hm_pos hbEq hq_fit h6n_w hS_w
  rcases hbnds with ⟨hh_w, hM_w, _, h2qG_hh, _, hline_le_n, _, hS_srch3_w⟩
  have hn_w : n + 1 < 2 ^ w := by change cs.prod * b + 1 < 2 ^ w; omega
  have hb_w : b < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left b hm_pos) (by change cs.prod * b < 2 ^ w; omega)
  let Rsearch := colSortRounds cs.length + 2 * L + 10
  let S_srch3 := (3 + 4) * ((L + 1) * B + 1 + 4 * b) + 1
  have hS_eq : S = 14 * ((L + 1) * B + 1) + 64 * b + 5 := rfl
  have hS_ws3 : 2 * (S_srch3 + (4 * b + 1)) + 1 ≤ S := by dsimp only [S_srch3]; rw [hS_eq]; omega
  have hinit_len : ∀ u, (init u).length = 2 * b := fun u ↦ by
    dsimp only [init]; rw [List.length_append, distArray_length_eq hb, distArray_length_eq hb]; ring
  have hdescWords_le : ∀ s' u, (descWords s' u).length ≤ b := fun s' u ↦ by
    dsimp only [descWords]
    rw [flatMap_const_len_length _ _ (2 * h * h) fun idxL _ ↦ by
      rw [flatMap_const_len_length _ _ (2 * h) fun q _ ↦ by
        rw [flatMap_const_len_length _ _ 2 (fun _ _ ↦ rfl), List.length_finRange]; ring,
        List.length_finRange]; ring, List.length_finRange]
    calc (ownedLines m qG u).length * (2 * h * h) ≤ (qG + 1) * (2 * h * h) :=
          Nat.mul_le_mul_right _ (ownedLines_length_le m qG u)
      _ = 2 * (qG + 1) * h * h := by ring
      _ ≤ b := h2qG_hh
  have hstDesc_le : ∀ s' u, (stDesc s' u).length ≤ 4 * b + 1 := fun s' u ↦ by
    dsimp only [stDesc]; rw [packPair_length, List.length_append, hinit_len u]
    have := hdescWords_le s' u; have := htail u; omega
  let stepSz := H ^ (T - 1 - s)
  let As : Fin n → WVec w 3 := fun r ↦
    wvec3 (encodeNatWord w (r.val / stepSz))
      (encodeNatWord w (col r).val) (encodeNatWord w (perm r).val)
  have hdesc_inv : ∀ (line : Fin (m * qG + 1)) (q r : Fin h),
      (descAt s line q r).1 < H ^ s ∧
      -(n : ℤ) ≤ (descAt s line q r).2 ∧ (descAt s line q r).2 ≤ (n : ℤ) := by
    intro line q r
    dsimp only [descAt]
    by_cases hqr : q < r
    · simp only [hqr, ↓reduceIte]
      have hbnd := treeDescend_bounds hH hnT (hf_mono line q r hqr) (hf_zero_le line q r hqr)
        (hf_bound line q r hqr) (diffDesc line q r)
        (fun s' _ wN ↦ (hf_step line q r hqr (Nat.pow_pos hH) wN).symm) s (le_of_lt hs)
      exact ⟨hbnd.1, hbnd.2.1, hbnd.2.2.1⟩
    · simp only [hqr, ↓reduceIte]; exact ⟨Nat.pow_pos hH, by omega, by omega⟩
  let qsS : Fin m → List (WVec w 3) := fun u ↦
    let lines := ownedLines m qG u
    (List.finRange lines.length).flatMap fun idxL ↦
      let line := lines[idxL.val]
      (List.finRange h).flatMap fun q ↦
        (List.finRange h).flatMap fun r ↦
          let v := (descAt s line q r).1
          (List.finRange H).flatMap fun d ↦
            [wvec3 (encodeNatWord w (v * H + d.val)) (encodeNatWord w r.val)
                (encodeNatWord w (line.val * G)),
             wvec3 (encodeNatWord w (v * H + d.val)) (encodeNatWord w q.val)
                (encodeNatWord w (line.val * G))]
  have hqsS_len : ∀ u, (qsS u).length = (ownedLines m qG u).length * (2 * h * h * H) := fun u ↦ by
    dsimp only [qsS]
    rw [flatMap_const_len_length _ _ (2 * h * h * H) fun idxL _ ↦ by
      rw [flatMap_const_len_length _ _ (2 * h * H) fun q _ ↦ by
        rw [flatMap_const_len_length _ _ (2 * H) fun r _ ↦ by
          rw [flatMap_const_len_length _ _ 2 (fun _ _ ↦ rfl), List.length_finRange]; ring,
          List.length_finRange]; ring, List.length_finRange]; ring, List.length_finRange]
  have hqsS_le : ∀ u, (qsS u).length ≤ b := fun u ↦ by
    rw [hqsS_len u]
    calc (ownedLines m qG u).length * (2 * h * h * H) ≤ (qG + 1) * (2 * h * h * H) :=
          Nat.mul_le_mul_right _ (ownedLines_length_le m qG u)
      _ = 2 * (qG + 1) * h * h * H := by ring
      _ ≤ b := hq_fit
  have hdesc_read : ∀ (u : Fin m) (idxL : Fin (ownedLines m qG u).length) (q r : Fin h),
      let base := idxL.val * (2 * h * h) + (q.val * h + r.val) * 2
      ((descWords s u).getD base (encodeNatWord w 0)).val =
        (descAt s (ownedLines m qG u)[idxL.val] q r).1 ∧
      decodeBiasInt n ((descWords s u).getD (base + 1) (encodeNatWord w 0)) =
        (descAt s (ownedLines m qG u)[idxL.val] q r).2 := by
    intro u idxL q r
    have hinv := hdesc_inv (ownedLines m qG u)[idxL.val] q r
    have hv_w : (descAt s (ownedLines m qG u)[idxL.val] q r).1 < 2 ^ w :=
      lt_of_lt_of_le (lt_of_lt_of_le hinv.1 (Nat.pow_le_pow_right hH (le_of_lt hs)))
        (le_of_lt hHT_w)
    have hget0 := getD_flatMap3_pair (ownedLines m qG u).length h h
      (fun a b c ↦ let res := descAt s (ownedLines m qG u)[a.val] b c
        [encodeNatWord w res.1, encodeBiasInt w n res.2])
      2 (fun _ _ _ ↦ rfl) (encodeNatWord w 0) idxL q r 0 (by omega)
    have hget1 := getD_flatMap3_pair (ownedLines m qG u).length h h
      (fun a b c ↦ let res := descAt s (ownedLines m qG u)[a.val] b c
        [encodeNatWord w res.1, encodeBiasInt w n res.2])
      2 (fun _ _ _ ↦ rfl) (encodeNatWord w 0) idxL q r 1 (by omega)
    dsimp only [descWords]
    simp only [Nat.add_zero] at hget0
    rw [hget0, hget1]
    have h2n_w : 2 * n + 1 < 2 ^ w := by change 2 * (cs.prod * b) + 1 < 2 ^ w; omega
    exact ⟨encodeNatWord_val hv_w, decodeBiasInt_encodeBiasInt (by omega) (by omega)⟩
  let prep : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (descState, saved) := unpackPair mem
    let permS := saved.take b; let colS := (saved.drop b).take b
    let arr := ((colS.zip permS).zipIdx).map fun p ↦
      wvec3 (encodeNatWord w ((u.val * b + p.2) / stepSz)) p.1.1 p.1.2
    let lines := ownedLines m qG u
    let qs := (List.finRange lines.length).flatMap fun idxL ↦
      let line := lines[idxL.val]
      (List.finRange h).flatMap fun q ↦
        (List.finRange h).flatMap fun r ↦
          let base := idxL.val * (2 * h * h) + (q.val * h + r.val) * 2
          let v := (descState.getD base (encodeNatWord w 0)).val
          (List.finRange H).flatMap fun d ↦
            [wvec3 (encodeNatWord w (v * H + d.val)) (encodeNatWord w r.val)
                (encodeNatWord w (line.val * G)),
             wvec3 (encodeNatWord w (v * H + d.val)) (encodeNatWord w q.val)
                (encodeNatWord w (line.val * G))]
    packPair w
      (packPair w (arr.flatMap WVec.toList) ((padToB b (WVec.zero w 3) qs).flatMap WVec.toList))
      mem
  let srch := (fwSearchWVec 3 (by omega) cs hcs1 B L b (2 * b) w).withSaved Rsearch
  let upd : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let (ans, prevMem) := unpackPair mem
    let (descState, saved) := unpackPair prevMem
    let lines := ownedLines m qG u
    let nextState := (List.finRange lines.length).flatMap fun idxL ↦
      (List.finRange h).flatMap fun q ↦
        (List.finRange h).flatMap fun r ↦
          if q < r then
            let baseS := idxL.val * (2 * h * h) + (q.val * h + r.val) * 2
            let v := (descState.getD baseS (encodeNatWord w 0)).val
            let val := decodeBiasInt n (descState.getD (baseS + 1) (encodeNatWord w 0))
            let baseQ := idxL.val * (2 * h * h * H) + (q.val * h + r.val) * (2 * H)
            let diffs : Fin H → ℤ := fun d ↦
              ((ans.getD (baseQ + d.val * 2) (encodeNatWord w 0)).val : ℤ) -
                ((ans.getD (baseQ + d.val * 2 + 1) (encodeNatWord w 0)).val : ℤ)
            let res := treeDescendStep H diffs v val
            [encodeNatWord w res.1, encodeBiasInt w n res.2]
          else
            [encodeNatWord w 0, encodeBiasInt w n 0]
    packPair w nextState saved
  let stB1 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w (packPair w ((distArray b As u).flatMap WVec.toList)
      ((padToB b (WVec.zero w 3) (qsS u)).flatMap WVec.toList)) (stDesc s u)
  let stB2 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    packPair w ((padToB b (WVec.zero w 3) (qsS u)).map
      fun q ↦ encodeNatWord w (rankLt As q)) (stDesc s u)
  have hprep_run : prep.run (stDesc s) 1 = stB1 := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [stDesc, stB1]
    rw [unpackPair_packPair (lt_of_le_of_lt (hdescWords_le s u) hb_w)]
    dsimp only [init]
    rw [List.append_assoc, List.take_left' (distArray_length_eq hb _ u),
      List.drop_left' (distArray_length_eq hb _ u), List.take_left' (distArray_length_eq hb _ u)]
    congr 1
    congr 1
    · congr 1
      rw [zip_distArray_eq hb perm col u, distArray_eq_map_finRange hb,
        zipIdx_map_finRange, List.map_map]
      refine List.map_congr_left fun off _ ↦ ?_
      simp only [Function.comp_apply, As, mulAddFin_val]
    · congr 2
      dsimp only [qsS]
      refine List.flatMap_congr fun idxL _ ↦ List.flatMap_congr fun q _ ↦
        List.flatMap_congr fun r _ ↦ ?_
      rw [(hdesc_read u idxL q r).1]
  have hprep_sp : prep.RespectsSpace (stDesc s) 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ le_trans (hstDesc_le s u) (by rw [hS_eq]; omega))
      (fun u ↦ by
        have h' := congrFun hprep_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [stB1]
        rw [packPair_length, packPair_length, length_flatMap_wvec, length_flatMap_wvec,
          distArray_length_eq hb, padToB_length _ (hqsS_le u), hS_eq]
        have := hstDesc_le s u; omega)
  have hsrch_spec := fwLocalBatchSearch_correct_and_space (k := 3) (B := B) (L := L) (b := b)
    (w := w) (sS := 4 * b + 1) (by omega) hB hL hb cs hcs hmL h10 hL_w hB_w hM_w hS_srch3_w
    As qsS hqsS_le (stDesc s) (hstDesc_le s)
  have hqsS_idx_lt : ∀ (u : Fin m) (idxL : Fin (ownedLines m qG u).length) (q r : Fin h)
      (d : Fin H) (t : ℕ), t < 2 →
      idxL.val * (2 * h * h * H) + (q.val * h + r.val) * (2 * H) + d.val * 2 + t <
        (qsS u).length := by
    intro u idxL q r d t ht
    rw [hqsS_len u]
    have h1' : q.val * h + r.val + 1 ≤ h * h := by
      have hm1 : (q.val + 1) * h ≤ h * h := Nat.mul_le_mul_right h q.isLt
      have hsq : (q.val + 1) * h = q.val * h + h := by ring
      have hr' := r.isLt; omega
    have h2' : (q.val * h + r.val) * (2 * H) + d.val * 2 + t < 2 * h * h * H := by
      have hm2 : (q.val * h + r.val + 1) * (2 * H) ≤ h * h * (2 * H) :=
        Nat.mul_le_mul_right _ h1'
      have hexp1 : (q.val * h + r.val + 1) * (2 * H) =
          (q.val * h + r.val) * (2 * H) + 2 * H := by ring
      have hexp2 : h * h * (2 * H) = 2 * h * h * H := by ring
      have hd' := d.isLt; omega
    have h3' : (idxL.val + 1) * (2 * h * h * H) ≤
        (ownedLines m qG u).length * (2 * h * h * H) :=
      Nat.mul_le_mul_right _ idxL.isLt
    have hexp3 : (idxL.val + 1) * (2 * h * h * H) =
        idxL.val * (2 * h * h * H) + 2 * h * h * H := by ring
    omega
  have hupd_run : upd.run stB2 1 = stDesc (s + 1) := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [stB2, stDesc]
    have hlen_act : ((padToB b (WVec.zero w 3) (qsS u)).map
        fun q ↦ encodeNatWord w (rankLt As q)).length < 2 ^ w := by
      rw [List.length_map, padToB_length _ (hqsS_le u)]; exact hb_w
    rw [unpackPair_packPair hlen_act]; dsimp only []
    rw [unpackPair_packPair (lt_of_le_of_lt (hdescWords_le s u) hb_w)]
    dsimp only []
    congr 1
    dsimp only [descWords]
    refine List.flatMap_congr fun idxL _ ↦ List.flatMap_congr fun q _ ↦
      List.flatMap_congr fun r _ ↦ ?_
    by_cases hqr : q < r
    · simp only [hqr, ↓reduceIte, descAt, treeDescend_succ]
      have hrd := hdesc_read u idxL q r
      simp only [descAt, hqr, ↓reduceIte] at hrd
      rw [hrd.1, hrd.2]
      have hdiffs : (fun d : Fin H ↦
          ((((padToB b (WVec.zero w 3) (qsS u)).map
            fun x ↦ encodeNatWord w (rankLt As x)).getD
              (idxL.val * (2 * h * h * H) + (q.val * h + r.val) * (2 * H) + d.val * 2)
              (encodeNatWord w 0)).val : ℤ) -
          ((((padToB b (WVec.zero w 3) (qsS u)).map
            fun x ↦ encodeNatWord w (rankLt As x)).getD
              (idxL.val * (2 * h * h * H) + (q.val * h + r.val) * (2 * H) + d.val * 2 + 1)
              (encodeNatWord w 0)).val : ℤ)) =
          fun d : Fin H ↦ diffDesc (ownedLines m qG u)[idxL.val] q r s
            ((treeDescend H (diffDesc (ownedLines m qG u)[idxL.val] q r)
              (f (ownedLines m qG u)[idxL.val] q r 0) s).1 * H + d.val) := by
        funext d
        set line := (ownedLines m qG u)[idxL.val]
        set v := (treeDescend H (diffDesc line q r) (f line q r 0) s).1
        have hinv := hdesc_inv line q r
        simp only [descAt, hqr, ↓reduceIte] at hinv
        have hwNode_lt : v * H + d.val < 2 ^ w := by
          have h1' : (v + 1) * H ≤ H ^ s * H := Nat.mul_le_mul_right H hinv.1
          have h2' : H ^ (s + 1) ≤ H ^ T := Nat.pow_le_pow_right hH hs
          rw [pow_succ] at h2'
          have hexp : (v + 1) * H = v * H + H := by ring
          have hd := d.isLt; omega
        have hget_t : ∀ (t : ℕ) (ht : t < 2),
            (((padToB b (WVec.zero w 3) (qsS u)).map
              fun x ↦ encodeNatWord w (rankLt As x)).getD
              (idxL.val * (2 * h * h * H) + (q.val * h + r.val) * (2 * H) + d.val * 2 + t)
              (encodeNatWord w 0)).val =
            rankLt (treeKey perm col stepSz) (toLex (v * H + d.val,
              toLex ((if t = 0 then r else q).val, line.val * G))) := by
          intro t ht
          have hidx_lt := hqsS_idx_lt u idxL q r d t ht
          rw [List.getD_eq_getElem?_getD, padToB, List.map_append,
            List.getElem?_append_left (by rw [List.length_map]; exact hidx_lt),
            List.getElem?_map, List.getElem?_eq_getElem hidx_lt,
            Option.map_some, Option.getD_some]
          have hqval := getD_flatMap4_pair (ownedLines m qG u).length h h H
            (fun a b c y ↦
              let ln := (ownedLines m qG u)[a.val]
              let v0 := (descAt s ln b c).1
              [wvec3 (encodeNatWord w (v0 * H + y.val)) (encodeNatWord w c.val)
                  (encodeNatWord w (ln.val * G)),
               wvec3 (encodeNatWord w (v0 * H + y.val)) (encodeNatWord w b.val)
                  (encodeNatWord w (ln.val * G))])
            (fun _ _ _ _ ↦ rfl) (WVec.zero w 3) idxL q r d t ht
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt,
            Option.getD_some] at hqval
          change (encodeNatWord w (rankLt As ((qsS u)[_]'(hidx_lt)))).val = _
          rw [hqval]
          have hrk : rankLt As (([wvec3 (encodeNatWord w (v * H + d.val)) (encodeNatWord w r.val)
              (encodeNatWord w (line.val * G)),
            wvec3 (encodeNatWord w (v * H + d.val)) (encodeNatWord w q.val)
              (encodeNatWord w (line.val * G))])[t]'ht) =
            rankLt (treeKey perm col stepSz) (toLex (v * H + d.val,
              toLex ((if t = 0 then r else q).val, line.val * G))) := by
            have hline_lt : line.val * G < n + 1 := Nat.lt_succ_of_le (hline_le_n line)
            rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
            · exact rankLt_wvec3_treeKey hn_w hh_w perm col hwNode_lt r ⟨line.val * G, hline_lt⟩
            · exact rankLt_wvec3_treeKey hn_w hh_w perm col hwNode_lt q ⟨line.val * G, hline_lt⟩
          have hv0_eq : (descAt s line q r).1 = v := by simp [descAt, hqr, v]
          dsimp only []
          have hln_eq : (ownedLines m qG u)[idxL.val] = line := rfl
          rw [hln_eq, hv0_eq, hrk]
          rw [encodeNatWord_val (lt_of_le_of_lt (rankLt_le_card ..) (by omega))]
        have h0 := hget_t 0 (by omega)
        have h1' := hget_t 1 (by omega)
        simp only [Nat.add_zero, ↓reduceIte] at h0
        simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h1'
        rw [h0, h1']
      rw [hdiffs]
    · simp only [hqr, ↓reduceIte, descAt]
  have hupd_sp : upd.RespectsSpace stB2 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [stB2]; rw [packPair_length, List.length_map, padToB_length _ (hqsS_le u), hS_eq]
        have := hstDesc_le s u; omega)
      (fun u ↦ by
        have h' := congrFun hupd_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        exact le_trans (hstDesc_le (s + 1) u) (by rw [hS_eq]; omega))
  have hR : Rstep = 1 + ((Rsearch + 2) + 1) := by dsimp only [Rstep, Rsearch]; omega
  rw [hR]; unfold gridDescendOneLevel
  refine ⟨?_, ?_⟩
  · change (prep.seq 1 (srch.seq (Rsearch + 2) upd)).run (stDesc s) _ = _
    funext u
    rw [MPCProtocol.run_seq, hprep_run, MPCProtocol.run_seq, funext hsrch_spec.1, hupd_run]
  · change (prep.seq 1 (srch.seq (Rsearch + 2) upd)).RespectsSpace (stDesc s) _ S
    refine MPCProtocol.respectsSpace_seq hprep_sp ?_; rw [hprep_run]
    refine MPCProtocol.respectsSpace_seq (MPCProtocol.respectsSpace_mono hsrch_spec.2 hS_ws3) ?_
    rw [funext hsrch_spec.1]; exact hupd_sp

end GridStages

end Papers.arxiv_2404_13486
