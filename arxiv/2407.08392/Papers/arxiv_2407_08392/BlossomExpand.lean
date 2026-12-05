module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Improved FPT Approximation for Non-metric TSP", arXiv:2407.08392,
   https://arxiv.org/abs/2407.08392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08392.BlossomState
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds' `O(N)` Blossom Expansion Operation (`arXiv:2407.08392`)

Implements `expandOp`, which expands a zero-dual nontrivial `Inner` top-level blossom
`B = Blossom.node 0 subs links` back into its sub-blossoms `subs`, promotes `oddIndexList links`
into `topMatches`, relabels the even-length alternating path from the entry sub-blossom `subs[j]`
to `subs[0]` (leaving remaining paired sub-blossoms `Free`), and shifts tree depths strictly above
`st.depth B.base` by `subs.length` to preserve strict depth monotonicity.

## Main definitions

* `Papers.arxiv_2407_08392.expandOp`: `O(N)` blossom expansion step in `TimeM ℕ`.

## Main results

* `expandOp_spec`: preserves `BlossomInv`, preserves `unmatchedCount`, and strictly decreases
  `st.potential`.
* `expandOp_time_le`: runs in `≤ 8 * N` ticks.
-/

public section

namespace Papers.arxiv_2407_08392

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.VertexCover

/-! ### Helper definitions for `expandOp` -/

/-- Replace the first blossom with base `b` in `L` by `rep`, in at most `L.length` ticks. -/
private def replaceBlossom {N : ℕ} [NeZero N] (b : Fin N) (rep : List (Blossom N)) :
    List (Blossom N) → TimeM ℕ (List (Blossom N))
  | [] => pure []
  | B :: rest => do
      let _ ← TimeM.tick 1
      if B.base = b then pure (rep ++ rest)
      else do
        let rest' ← replaceBlossom b rep rest
        pure (B :: rest')

private theorem replaceBlossom_time_le {N : ℕ} [NeZero N] (b : Fin N) (rep : List (Blossom N))
    (L : List (Blossom N)) : (replaceBlossom b rep L).time ≤ L.length := by
  induction L with
  | nil => simp [replaceBlossom]
  | cons B rest ih =>
    simp only [replaceBlossom, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    by_cases h : B.base = b
    · simp only [h, ↓reduceIte, TimeM.time_pure]; omega
    · simp only [h, ↓reduceIte, TimeM.time_bind, TimeM.time_pure]; omega

private theorem replaceBlossom_perm {N : ℕ} [NeZero N] {b : Fin N} {rep L : List (Blossom N)}
    {B : Blossom N} (hnd : (L.map Blossom.base).Nodup) (hB : B ∈ L) (hb : B.base = b) :
    (replaceBlossom b rep L).ret.Perm (rep ++ L.filter fun C => C.base != b) := by
  induction L with
  | nil => simp at hB
  | cons C rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [replaceBlossom, TimeM.ret_bind]
    rcases List.mem_cons.mp hB with rfl | hrest
    · simp only [hb, ↓reduceIte, TimeM.ret_pure, List.filter_cons, bne_self_eq_false,
        Bool.false_eq_true]
      have hfilt : rest.filter (fun D => D.base != b) = rest := by
        rw [List.filter_eq_self]
        intro D hD
        simp only [bne_iff_ne, ne_eq]
        intro hEq; exact hnd.1 ⟨D, hD, hEq.trans hb.symm⟩
      rw [hfilt]
    · have hne : C.base ≠ b := fun hEq => hnd.1 ⟨B, hrest, hb.trans hEq.symm⟩
      simp only [hne, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, List.filter_cons, bne_iff_ne,
        ne_eq, not_false_eq_true]
      exact (List.Perm.cons C (ih hnd.2 hrest)).trans List.perm_middle.symm

/-- Depth shift `d ↦ if dB < d then d + k else d`, strictly order-preserving on `ℕ` and opening
`k` slots `[dB, dB + k - 1]` strictly between `< dB` and `> dB`. -/
@[expose] def shiftDepth (dB k d : ℕ) : ℕ :=
  if dB < d then d + k else d

theorem shiftDepth_strictMono {dB k a b : ℕ} (hab : a < b) :
    shiftDepth dB k a < shiftDepth dB k b := by
  unfold shiftDepth
  split_ifs <;> omega

/-- Label assigned to `subs[i]` when expanding an `Inner` blossom of length `k` entered at
`subs[j]`. -/
private def expandLabel (_k j i : ℕ) : Label :=
  if j % 2 = 0 then
    if i > j then .free
    else if i = j then .inner
    else if i % 2 = 1 then .outer
    else .inner
  else
    if 0 < i ∧ i < j then .free
    else if i = j then .inner
    else if i = 0 then .inner
    else if i % 2 = 0 then .outer
    else .inner

/-- Depth assigned to `subs[i]` when expanding an `Inner` blossom of depth `dB` and length `k`
entered at `subs[j]`. -/
private def expandDepth (k j dB i : ℕ) : ℕ :=
  if j % 2 = 0 then
    if i ≤ j then dB + (j - i) else dB
  else
    if i = 0 then dB + (k - j)
    else if j ≤ i then dB + (i - j)
    else dB

/-- Parent pointer assigned to `subs[i].base` when expanding an `Inner` blossom with parent
`(p, c)`. -/
private def expandParent {N : ℕ} [NeZero N] (k j : ℕ) (p c : Fin N)
    (subs : List (Blossom N)) (links : List (Fin N × Fin N)) (i : ℕ) :
    Option (Fin N × Fin N) :=
  if j % 2 = 0 then
    if i > j then none
    else if i = j then some (p, c)
    else if i % 2 = 1 then
      let sNext := subs.getD (i + 1) (Blossom.leaf 0)
      let sCur := subs.getD i (Blossom.leaf 0)
      some (sNext.base, sCur.base)
    else
      let e := links.getD i (0, 0)
      some (e.2, e.1)
  else
    if 0 < i ∧ i < j then none
    else if i = j then some (p, c)
    else if i = 0 then
      let e := links.getD (k - 1) (0, 0)
      some (e.1, e.2)
    else if i % 2 = 0 then
      let sPrev := subs.getD (i - 1) (Blossom.leaf 0)
      let sCur := subs.getD i (Blossom.leaf 0)
      some (sPrev.base, sCur.base)
    else
      let e := links.getD (i - 1) (0, 0)
      some (e.1, e.2)

/-- Apply `expandLabel`, `expandParent`, `expandDepth` across the remaining sub-blossoms starting
at index `idx`, in `O(|rem|)` ticks. -/
private def applyExpandSubs {N : ℕ} [NeZero N] (k j dB : ℕ) (p c : Fin N)
    (subs : List (Blossom N)) (links : List (Fin N × Fin N)) :
    ℕ → List (Blossom N) → (Fin N → Label) → (Fin N → Option (Fin N × Fin N)) → (Fin N → ℕ) →
    TimeM ℕ ((Fin N → Label) × (Fin N → Option (Fin N × Fin N)) × (Fin N → ℕ))
  | _, [], lbl, par, dep => pure (lbl, par, dep)
  | idx, s :: rest, lbl, par, dep => do
      let _ ← TimeM.tick 1
      let lbl₁ ← fillVerts s.verts (expandLabel k j idx) lbl
      let par₁ := fun x => if x = s.base then expandParent k j p c subs links idx else par x
      let dep₁ := fun x => if x = s.base then expandDepth k j dB idx else dep x
      applyExpandSubs k j dB p c subs links (idx + 1) rest lbl₁ par₁ dep₁

private theorem applyExpandSubs_time_le {N : ℕ} [NeZero N] (k j dB : ℕ) (p c : Fin N)
    (subs : List (Blossom N)) (links : List (Fin N × Fin N))
    (idx : ℕ) (rem : List (Blossom N)) (lbl : Fin N → Label)
    (par : Fin N → Option (Fin N × Fin N)) (dep : Fin N → ℕ) :
    (applyExpandSubs k j dB p c subs links idx rem lbl par dep).time ≤
      (rem.flatMap Blossom.verts).length + rem.length := by
  induction rem generalizing idx lbl par dep with
  | nil => simp [applyExpandSubs]
  | cons s rest ih =>
    simp only [applyExpandSubs, TimeM.time_bind, TimeM.time_tick, fillVerts_time,
      List.flatMap_cons, List.length_append, List.length_cons]
    have := ih (idx + 1) (fillVerts s.verts (expandLabel k j idx) lbl).ret
      (fun x => if x = s.base then expandParent k j p c subs links idx else par x)
      (fun x => if x = s.base then expandDepth k j dB idx else dep x)
    omega

private theorem applyExpandSubs_spec {N : ℕ} [NeZero N] (k j dB : ℕ) (p c : Fin N)
    (subs : List (Blossom N)) (links : List (Fin N × Fin N))
    (idx : ℕ) (rem : List (Blossom N)) (lbl : Fin N → Label)
    (par : Fin N → Option (Fin N × Fin N)) (dep : Fin N → ℕ)
    (hval : ∀ s ∈ rem, s.IsValid) (hnd : (rem.flatMap Blossom.verts).Nodup) :
    let res := (applyExpandSubs k j dB p c subs links idx rem lbl par dep).ret
    (∀ x, x ∉ rem.flatMap Blossom.verts → res.1 x = lbl x) ∧
    (∀ t (ht : t < rem.length), ∀ x ∈ (rem[t]'ht).verts,
      res.1 x = expandLabel k j (idx + t)) ∧
    (∀ x, (∀ s ∈ rem, x ≠ s.base) → res.2.1 x = par x ∧ res.2.2 x = dep x) ∧
    (∀ t (ht : t < rem.length),
      res.2.1 (rem[t]'ht).base = expandParent k j p c subs links (idx + t) ∧
      res.2.2 (rem[t]'ht).base = expandDepth k j dB (idx + t)) := by
  induction rem generalizing idx lbl par dep with
  | nil =>
    simp [applyExpandSubs]
  | cons s rest ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    have hs_val := hval s (by simp)
    have hrest_val : ∀ r ∈ rest, r.IsValid := fun r hr => hval r (List.mem_cons_of_mem _ hr)
    let lbl₁ := (fillVerts s.verts (expandLabel k j idx) lbl).ret
    let par₁ := fun x => if x = s.base then expandParent k j p c subs links idx else par x
    let dep₁ := fun x => if x = s.base then expandDepth k j dB idx else dep x
    have ih' := ih (idx + 1) lbl₁ par₁ dep₁ hrest_val hnd.2.1
    obtain ⟨ihLblOut, ihLblIn, ihPdOut, ihPdIn⟩ := ih'
    simp only [applyExpandSubs, TimeM.ret_bind]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.flatMap_cons, List.mem_append, not_or] at hx
      rw [ihLblOut x hx.2]
      simp only [lbl₁, fillVerts_apply, hx.1, ↓reduceIte]
    · intro t ht x hx
      cases t with
      | zero =>
        simp only [List.getElem_cons_zero] at hx
        have hnotr : x ∉ rest.flatMap Blossom.verts := fun hm => hnd.2.2 x hx x hm rfl
        rw [ihLblOut x hnotr]
        simp only [lbl₁, fillVerts_apply, hx, ↓reduceIte, Nat.add_zero]
      | succ t' =>
        have ht' : t' < rest.length := by simp only [List.length_cons] at ht; omega
        simp only [List.getElem_cons_succ] at hx
        have := ihLblIn t' ht' x hx
        simpa [Nat.add_assoc, Nat.add_comm 1 t'] using this
    · intro x hne
      have hnes : x ≠ s.base := hne s (by simp)
      have hner : ∀ r ∈ rest, x ≠ r.base := fun r hr => hne r (List.mem_cons_of_mem _ hr)
      obtain ⟨h1, h2⟩ := ihPdOut x hner
      rw [h1, h2]
      simp only [par₁, dep₁, hnes, ↓reduceIte, and_self]
    · intro t ht
      cases t with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero]
        have hner : ∀ r ∈ rest, s.base ≠ r.base := fun r hr hEq =>
          hnd.2.2 s.base hs_val.base_mem_verts s.base
            (List.mem_flatMap.mpr ⟨r, hr, hEq ▸ (hrest_val r hr).base_mem_verts⟩) rfl
        obtain ⟨h1, h2⟩ := ihPdOut s.base hner
        rw [h1, h2]
        simp only [par₁, dep₁, ↓reduceIte, and_self]
      | succ t' =>
        have ht' : t' < rest.length := by simp only [List.length_cons] at ht; omega
        simp only [List.getElem_cons_succ]
        have := ihPdIn t' ht'
        simpa [Nat.add_assoc, Nat.add_comm 1 t'] using this

/-- `O(N)` Expand step: expand a zero-dual nontrivial `Inner` top-level blossom with base `b`. -/
def expandOp {N : ℕ} [NeZero N] (st : BlossomState N) (b : Fin N) : TimeM ℕ (BlossomState N) := do
  let ob ← findBlossomByBase b st.tops
  match ob with
  | some (Blossom.node _ subs links) =>
      match st.parent b with
      | some (p, c) =>
          let j ← Blossom.findSubIdx subs c
          let tops' ← replaceBlossom b subs st.tops
          let k := subs.length
          let dB := st.depth b
          let dep0 := fun x => shiftDepth dB k (st.depth x)
          let (lbl', par', dep') ← applyExpandSubs k j dB p c subs links 0 subs st.label st.parent
            dep0
          pure { st with
            tops := tops'
            topMatches := oddIndexList links ++ st.topMatches
            label := lbl'
            parent := par'
            depth := dep' }
      | none => pure st
  | _ => pure st

theorem expandOp_time_le {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ} {st : BlossomState N}
    (h : BlossomInv w st) (b : Fin N) : (expandOp st b).time ≤ 8 * N := by
  have htops := h.tops_length_le
  have hlen : (st.tops.flatMap Blossom.verts).length = N := by
    rw [h.tops_partition.length_eq, List.length_finRange]
  simp only [expandOp, TimeM.time_bind]
  have ht1 := findBlossomByBase_time_le b st.tops
  cases hfind : (findBlossomByBase b st.tops).ret with
  | none => simp only [TimeM.time_pure]; omega
  | some B =>
    have hBmem : B ∈ st.tops := findBlossomByBase_mem hfind
    have hBlen : B.verts.length ≤ N := by
      have hndB := (h.tops_valid B hBmem).nodup_verts
      have hsp := hndB.subperm (fun x hx => List.mem_flatMap.mpr ⟨B, hBmem, hx⟩)
      have := hsp.length_le
      omega
    cases B with
    | leaf v => simp only [TimeM.time_pure]; omega
    | node z subs links =>
      have hsub_len : subs.length ≤ (subs.flatMap Blossom.verts).length := by
        cases h.tops_valid _ hBmem with
        | node _ _ _ _ hsub _ _ _ =>
          rw [List.length_flatMap]
          have hgen : ∀ L : List (Blossom N), (∀ s ∈ L, s.IsValid) →
              L.length ≤ (L.map fun s => s.verts.length).sum := by
            intro L hL
            induction L with
            | nil => simp
            | cons s rest ihr =>
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              have := (hL s (by simp)).pos_length_verts
              have := ihr (fun t ht => hL t (List.mem_cons_of_mem _ ht))
              omega
          exact hgen subs hsub
      rw [Blossom.verts_node] at hBlen
      cases st.parent b with
      | none => simp only [TimeM.time_pure]; omega
      | some pc =>
        simp only [TimeM.time_bind, TimeM.time_pure]
        have ht2 := Blossom.findSubIdx_time_le subs pc.2
        have ht3 := replaceBlossom_time_le b subs st.tops
        have ht4 := applyExpandSubs_time_le subs.length (Blossom.findSubIdx subs pc.2).ret
          (st.depth b) pc.1 pc.2 subs links 0 subs st.label st.parent
          (fun x => shiftDepth (st.depth b) subs.length (st.depth x))
        omega

/-! ### Correctness of `expandOp` -/

private theorem mem_oddIndexList_links_iff {N : ℕ} [NeZero N] {subs : List (Blossom N)}
    {links : List (Fin N × Fin N)} (hodd : Odd subs.length) (hlen : links.length = subs.length)
    (halign : ∀ i (hi1 : 2 * i + 1 < subs.length) (hi2 : 2 * i + 2 < subs.length)
      (hli : 2 * i + 1 < links.length),
      (links[2 * i + 1]'hli).1 = (subs[2 * i + 1]'hi1).base ∧
      (links[2 * i + 1]'hli).2 = (subs[2 * i + 2]'hi2).base)
    {e : Fin N × Fin N} :
    e ∈ oddIndexList links ↔
      ∃ i, ∃ hi1 : 2 * i + 1 < subs.length, ∃ hi2 : 2 * i + 2 < subs.length,
        e = ((subs[2 * i + 1]'hi1).base, (subs[2 * i + 2]'hi2).base) := by
  rw [mem_oddIndexList_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi1 : 2 * i + 1 < subs.length := by omega
    have hi2 : 2 * i + 2 < subs.length := by obtain ⟨m, hm⟩ := hodd; omega
    obtain ⟨h1, h2⟩ := halign i hi1 hi2 hi
    exact ⟨i, hi1, hi2, Prod.ext h1 h2⟩
  · rintro ⟨i, hi1, hi2, rfl⟩
    have hi : 2 * i + 1 < links.length := by omega
    obtain ⟨h1, h2⟩ := halign i hi1 hi2 hi
    exact ⟨i, hi, Prod.ext h1 h2⟩

private theorem endpoints_oddIndexList_perm {N : ℕ} [NeZero N]
    {subs : List (Blossom N)} {links : List (Fin N × Fin N)}
    (hodd : Odd subs.length) (hlen : links.length = subs.length)
    (halign : ∀ i (hi1 : 2 * i + 1 < subs.length) (hi2 : 2 * i + 2 < subs.length)
      (hli : 2 * i + 1 < links.length),
      (links[2 * i + 1]'hli).1 = (subs[2 * i + 1]'hi1).base ∧
      (links[2 * i + 1]'hli).2 = (subs[2 * i + 2]'hi2).base) :
    (endpoints (oddIndexList links)).Perm (subs.tail.map Blossom.base) := by
  match subs, links with
  | [], _ => obtain ⟨m, hm⟩ := hodd; simp at hm
  | [_], [_] => simp [endpoints]
  | [_], [] => simp at hlen
  | [_], _ :: _ :: _ => simp at hlen
  | [_, _], _ => obtain ⟨m, hm⟩ := hodd; simp only [List.length_cons, List.length_nil] at hm; omega
  | s₀ :: s₁ :: s₂ :: restS, l₀ :: l₁ :: l₂ :: restL =>
    have h0 := halign 0 (by simp) (by simp) (by simp)
    simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero] at h0
    have hodd' : Odd (s₀ :: restS).length := by
      obtain ⟨m, hm⟩ := hodd; simp only [List.length_cons] at hm ⊢; exact ⟨m - 1, by omega⟩
    have hlen' : (l₂ :: restL).length = (s₀ :: restS).length := by
      simp only [List.length_cons] at hlen ⊢; omega
    have halign' : ∀ i (hi1 : 2 * i + 1 < (s₀ :: restS).length)
        (hi2 : 2 * i + 2 < (s₀ :: restS).length) (hli : 2 * i + 1 < (l₂ :: restL).length),
        ((l₂ :: restL)[2 * i + 1]'hli).1 = ((s₀ :: restS)[2 * i + 1]'hi1).base ∧
        ((l₂ :: restL)[2 * i + 1]'hli).2 = ((s₀ :: restS)[2 * i + 2]'hi2).base := by
      intro i hi1 hi2 hli
      have h' := halign (i + 1) (by simp only [List.length_cons] at hi1 ⊢; omega)
        (by simp only [List.length_cons] at hi2 ⊢; omega)
        (by simp only [List.length_cons] at hli ⊢; omega)
      simpa [Nat.mul_succ] using h'
    have ih := endpoints_oddIndexList_perm hodd' hlen' halign'
    simp only [oddIndexList_cons_cons, endpoints, h0.1, h0.2, List.tail_cons, List.map_cons]
    exact List.Perm.cons s₁.base (List.Perm.cons s₂.base ih)
  | _ :: _ :: _ :: _, [] => simp at hlen
  | _ :: _ :: _ :: _, [_] => simp at hlen
  | _ :: _ :: _ :: _, [_, _] => simp at hlen

private theorem nodup_flatMap_disjoint_idx {α β : Type*} {f : α → List β} {L : List α}
    (hnd : (L.flatMap f).Nodup) {i₁ i₂ : ℕ} (hi1 : i₁ < L.length) (hi2 : i₂ < L.length)
    (hne : i₁ ≠ i₂) {x : β} (hx1 : x ∈ f (L[i₁]'hi1)) (hx2 : x ∈ f (L[i₂]'hi2)) : False := by
  induction L generalizing i₁ i₂ with
  | nil => simp at hi1
  | cons a tl ihr =>
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero => exact hne rfl
      | succ j₂ =>
        simp only [List.getElem_cons_zero] at hx1
        simp only [List.getElem_cons_succ] at hx2
        exact hnd.2.2 x hx1 x
          (List.mem_flatMap.mpr ⟨tl[j₂]'(by simp at hi2; omega), List.getElem_mem _, hx2⟩) rfl
    | succ j₁ =>
      cases i₂ with
      | zero =>
        simp only [List.getElem_cons_succ] at hx1
        simp only [List.getElem_cons_zero] at hx2
        exact hnd.2.2 x hx2 x
          (List.mem_flatMap.mpr ⟨tl[j₁]'(by simp at hi1; omega), List.getElem_mem _, hx1⟩) rfl
      | succ j₂ =>
        exact ihr hnd.2.1 (by simp at hi1; omega) (by simp at hi2; omega) (by omega) hx1 hx2

private theorem perm_cons_filter_base {N : ℕ} [NeZero N] {L : List (Blossom N)} {B : Blossom N}
    (hnd : (L.map Blossom.base).Nodup) (hB : B ∈ L) :
    L.Perm (B :: L.filter fun C => C.base != B.base) := by
  induction L with
  | nil => simp at hB
  | cons C tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hB with rfl | htl
    · simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hfilt : tl.filter (fun D => D.base != B.base) = tl := by
        rw [List.filter_eq_self]
        intro D hD; simp only [bne_iff_ne, ne_eq]
        intro hEq; exact hnd.1 ⟨D, hD, hEq⟩
      rw [hfilt]
    · have hne : C.base ≠ B.base := fun hEq => hnd.1 ⟨B, htl, hEq.symm⟩
      simp only [List.filter_cons, bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]
      exact (List.Perm.cons C (ih hnd.2 htl)).trans (List.Perm.swap _ _ _)

/-- `expandOp` preserves `BlossomInv` and `unmatchedCount`, and strictly decreases
    `st.potential`. -/
theorem expandOp_spec {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    (hsymm : ∀ u v, w u v = w v u) {st : BlossomState N}
    (h : BlossomInv w st) {subs : List (Blossom N)} {links : List (Fin N × Fin N)}
    (hB : Blossom.node 0 subs links ∈ st.tops)
    (hin : st.label (Blossom.node 0 subs links).base = .inner) :
    let st' := (expandOp st (Blossom.node 0 subs links).base).ret
    BlossomInv w st' ∧
    st'.potential < st.potential ∧
    st'.unmatchedCount = st.unmatchedCount := by
  set B := Blossom.node 0 subs links with hB_def
  set b := B.base with hb_def
  set k := subs.length with hk_def
  set dB := st.depth b with hdB_def
  have hBval : (Blossom.node 0 subs links).IsValid := h.tops_valid _ hB
  cases hBval with
  | node _ h3 hodd hlen hsub hndB hinc halign =>
    obtain ⟨hb_matched, p, c, Bp, hpar_b, hc_mem, hBp_mem, hp_mem, hBp_out, hBp_lt, hpc_tight⟩ :=
      h.inner_spec B hB hin
    have hfindB : (findBlossomByBase b st.tops).ret = some B :=
      findBlossomByBase_spec h.nodup_bases hB rfl
    rw [Blossom.verts_node] at hc_mem
    obtain ⟨hj_lt, hc_j⟩ := Blossom.findSubIdx_spec hc_mem
    set j := (Blossom.findSubIdx subs c).ret with hj_def
    have htops_perm : (replaceBlossom b subs st.tops).ret.Perm
        (subs ++ st.tops.filter fun C => C.base != b) :=
      replaceBlossom_perm h.nodup_bases hB rfl
    have hrest_perm : st.tops.Perm (B :: st.tops.filter fun C => C.base != b) :=
      perm_cons_filter_base h.nodup_bases hB
    set restTops := st.tops.filter fun C => C.base != b with hrestTops_def
    have hrest_mem : ∀ C ∈ restTops, C ∈ st.tops ∧ C ≠ B := by
      intro C hC
      simp only [hrestTops_def, List.mem_filter, bne_iff_ne, ne_eq] at hC
      exact ⟨hC.1, fun hEq => hC.2 (congrArg Blossom.base hEq)⟩
    have hB_not_rest : B ∉ restTops := fun hm => (hrest_mem B hm).2 rfl
    have hrest_of_ne : ∀ C ∈ st.tops, C ≠ B → C ∈ restTops := by
      intro C hC hne
      simp only [hrestTops_def, List.mem_filter, bne_iff_ne, ne_eq]
      exact ⟨hC, fun hEq => hne (h.eq_of_base_eq hC hB hEq)⟩
    -- Unpack st'
    set st' := (expandOp st b).ret with hst'_def
    let dep0 := fun x => shiftDepth dB k (st.depth x)
    have happly :=
      applyExpandSubs_spec k j dB p c subs links 0 subs st.label st.parent dep0 hsub hndB
    obtain ⟨hLblOut, hLblIn, hPdOut, hPdIn⟩ := happly
    let res := (applyExpandSubs k j dB p c subs links 0 subs st.label st.parent dep0).ret
    have hst'_eq :
        st'.y = st.y ∧
        st'.tops = (replaceBlossom b subs st.tops).ret ∧
        st'.topMatches = oddIndexList links ++ st.topMatches ∧
        st'.label = res.1 ∧
        st'.parent = res.2.1 ∧
        st'.depth = res.2.2 := by
      have hpar_b' : st.parent b = some (p, c) := by rw [hb_def]; exact hpar_b
      simp only [hst'_def, expandOp, TimeM.ret_bind, hfindB, hB_def, hpar_b', TimeM.ret_pure,
        ← hj_def, ← hk_def, ← hdB_def]
      exact ⟨trivial, trivial, trivial, rfl, rfl, rfl⟩
    obtain ⟨hy', htops', htm', hlbl', hpar', hdep'⟩ := hst'_eq
    have htops'_perm : st'.tops.Perm (subs ++ restTops) := htops' ▸ htops_perm
    have hmem_tops' : ∀ C, C ∈ st'.tops ↔ C ∈ subs ∨ C ∈ restTops := by
      intro C; rw [htops'_perm.mem_iff, List.mem_append]
    -- All sub-blossoms are pairwise disjoint from each other and from restTops
    have hdisj_sub_idx : ∀ i₁ i₂ (hi1 : i₁ < k) (hi2 : i₂ < k), i₁ ≠ i₂ →
        ∀ x, x ∈ (subs[i₁]'hi1).verts → x ∉ (subs[i₂]'hi2).verts :=
      fun _ _ hi1 hi2 hne _ hx1 hx2 => nodup_flatMap_disjoint_idx hndB hi1 hi2 hne hx1 hx2
    have hdisj_rest_B : ∀ C ∈ restTops, ∀ x ∈ C.verts, x ∉ subs.flatMap Blossom.verts := by
      intro C hC x hx hm
      have ⟨hCmem, hCne⟩ := hrest_mem C hC
      exact hCne (h.eq_of_mem_verts hCmem hB hx (by rw [Blossom.verts_node]; exact hm))
    have hbase0 : b = (subs[0]'(by omega)).base := by
      cases subs with
      | nil => simp at h3
      | cons _ _ => rfl
    -- dualLHS is IDENTICAL on st' and st!
    have hdual_eq : ∀ u v, dualLHS st'.y st'.allOddSets u v = dualLHS st.y st.allOddSets u v := by
      intro u v
      rw [hy']
      have hodd_perm1 : st.allOddSets.Perm
          ((B.vertSet, (0 : ℝ)) ::
            (subs.flatMap Blossom.oddSets ++ restTops.flatMap Blossom.oddSets)) := by
        refine (BlossomState.allOddSets_perm_flatMap_of_tops_perm hrest_perm).trans ?_
        rw [List.flatMap_cons, hB_def, Blossom.oddSets_node, List.cons_append]
      have hodd_perm2 : st'.allOddSets.Perm
          (subs.flatMap Blossom.oddSets ++ restTops.flatMap Blossom.oddSets) := by
        refine (BlossomState.allOddSets_perm_flatMap_of_tops_perm htops'_perm).trans ?_
        rw [List.flatMap_append]
      rw [dualLHS_perm st.y hodd_perm1, dualLHS_perm st.y hodd_perm2, dualLHS_cons_zero]
    -- Partition & validity
    have hvalid' : ∀ C ∈ st'.tops, C.IsValid := by
      intro C hC
      rcases (hmem_tops' C).mp hC with hs | hr
      · exact hsub C hs
      · exact h.tops_valid C (hrest_mem C hr).1
    have hpart' : (st'.tops.flatMap Blossom.verts).Perm (List.finRange N) := by
      have h1 : (st'.tops.flatMap Blossom.verts).Perm (st.tops.flatMap Blossom.verts) := by
        refine (htops'_perm.flatMap (fun _ _ => List.Perm.refl _)).trans ?_
        rw [List.flatMap_append]
        have h2 : (st.tops.flatMap Blossom.verts).Perm
            (subs.flatMap Blossom.verts ++ restTops.flatMap Blossom.verts) := by
          refine (hrest_perm.flatMap (fun _ _ => List.Perm.refl _)).trans ?_
          rw [List.flatMap_cons, hB_def, Blossom.verts_node]
        exact h2.symm
      exact h1.trans h.tops_partition
    -- topMatches_nodup and endpoints characterization
    have hsub_bases_nd : (subs.map Blossom.base).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro a b hEq
      by_contra hne
      have hab : a.1 ≠ b.1 := fun h0 => hne (Fin.ext h0)
      have ha : a.1 < k := by simpa [List.length_map] using a.2
      have hb : b.1 < k := by simpa [List.length_map] using b.2
      simp only [List.getElem_map] at hEq
      exact hdisj_sub_idx a.1 b.1 ha hb hab (subs[a.1]'ha).base
        (hsub _ (List.getElem_mem ha)).base_mem_verts
        (hEq ▸ (hsub _ (List.getElem_mem hb)).base_mem_verts)
    have hend_odd : (endpoints (oddIndexList links)).Perm (subs.tail.map Blossom.base) :=
      endpoints_oddIndexList_perm hodd hlen halign
    have hdisj_odd_old : ∀ x, x ∈ endpoints (oddIndexList links) → x ∉ endpoints st.topMatches := by
      intro x hx1 hx2
      rw [hend_odd.mem_iff] at hx1
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨i, hi, hi0, rfl⟩ : ∃ i, ∃ hi : i < subs.length, i ≠ 0 ∧ subs[i]'hi = s := by
        cases hsub_eq : subs with
        | nil => simp [hsub_eq] at hs
        | cons s0 tl =>
          simp only [hsub_eq, List.tail_cons] at hs
          obtain ⟨j0, hj0, rfl⟩ := List.mem_iff_getElem.mp hs
          exact ⟨j0 + 1, by simp; omega, by omega, by simp⟩
      obtain ⟨C, hC, hCb⟩ := List.mem_map.mp (h.endpoints_topMatches_subset_bases hx2)
      have hCB : C = B := h.eq_of_mem_verts hC hB (hCb ▸ (h.tops_valid C hC).base_mem_verts)
        (by
          rw [Blossom.verts_node]
          exact List.mem_flatMap.mpr
            ⟨subs[i]'hi, List.getElem_mem hi, (hsub _ (List.getElem_mem hi)).base_mem_verts⟩)
      subst hCB
      have h0eq : (subs[0]'(by omega)).base = (subs[i]'hi).base := hbase0.symm.trans hCb
      exact hdisj_sub_idx 0 i (by omega) hi (Ne.symm hi0) (subs[0]'(by omega)).base
        (hsub _ (List.getElem_mem (by omega))).base_mem_verts
        (h0eq ▸ (hsub _ (List.getElem_mem hi)).base_mem_verts)
    have htm_nd' : (endpoints st'.topMatches).Nodup := by
      rw [htm', endpoints_append, List.nodup_append]
      refine ⟨hend_odd.nodup_iff.mpr ?_, h.topMatches_nodup, fun x hx1 y hx2 hEq =>
        hdisj_odd_old x hx1 (hEq ▸ hx2)⟩
      cases subs with
      | nil => simp
      | cons _ tl =>
        simp only [List.map_cons, List.nodup_cons] at hsub_bases_nd
        exact hsub_bases_nd.2
    -- Convenience lemmas for st'.label, st'.parent, st'.depth on subs[i] and restTops
    have hlbl_sub : ∀ i (hi : i < k), ∀ x ∈ (subs[i]'hi).verts,
        st'.label x = expandLabel k j i := by
      intro i hi x hx
      rw [hlbl']; simpa using hLblIn i hi x hx
    have hpar_sub : ∀ i (hi : i < k),
        st'.parent (subs[i]'hi).base = expandParent k j p c subs links i := by
      intro i hi; rw [hpar']; simpa using (hPdIn i hi).1
    have hdep_sub : ∀ i (hi : i < k),
        st'.depth (subs[i]'hi).base = expandDepth k j dB i := by
      intro i hi; rw [hdep']; simpa using (hPdIn i hi).2
    have hlbl_rest : ∀ C ∈ restTops, ∀ x ∈ C.verts, st'.label x = st.label x := by
      intro C hC x hx; rw [hlbl']; exact hLblOut x (hdisj_rest_B C hC x hx)
    have hpar_rest : ∀ C ∈ restTops, st'.parent C.base = st.parent C.base := by
      intro C hC
      have hne : ∀ s ∈ subs, C.base ≠ s.base := fun s hs hEq =>
        hdisj_rest_B C hC C.base (h.tops_valid C (hrest_mem C hC).1).base_mem_verts
          (List.mem_flatMap.mpr ⟨s, hs, hEq ▸ (hsub s hs).base_mem_verts⟩)
      rw [hpar']; exact (hPdOut C.base hne).1
    have hdep_rest : ∀ C ∈ restTops, st'.depth C.base = shiftDepth dB k (st.depth C.base) := by
      intro C hC
      have hne : ∀ s ∈ subs, C.base ≠ s.base := fun s hs hEq =>
        hdisj_rest_B C hC C.base (h.tops_valid C (hrest_mem C hC).1).base_mem_verts
          (List.mem_flatMap.mpr ⟨s, hs, hEq ▸ (hsub s hs).base_mem_verts⟩)
      rw [hdep']; exact (hPdOut C.base hne).2
    -- Key fact: subs[0] is ALWAYS Inner, with depth < dB + k!
    have hsub0_inner : expandLabel k j 0 = .inner := by
      unfold expandLabel
      by_cases hj2 : j % 2 = 0
      · by_cases hj0 : j = 0 <;> simp [hj2, hj0]
      · simp [hj2]
    have hsub0_dep_lt : expandDepth k j dB 0 < dB + k := by
      unfold expandDepth
      by_cases hj2 : j % 2 = 0
      · simp only [hj2, ↓reduceIte, Nat.zero_le, Nat.sub_zero]; omega
      · simp only [hj2, ↓reduceIte]; omega
    have hgetD_sub : ∀ i (hi : i < k), subs.getD i (Blossom.leaf 0) = subs[i]'hi := by
      intro i hi; simp [List.getD, hk_def ▸ hi]
    have hgetD_link : ∀ i (hi : i < k), links.getD i (0, 0) = links[i]'(by omega) := by
      intro i hi; simp [List.getD, show i < links.length by omega]
    -- Helper: memUndir for odd-index links in st'.topMatches
    have hodd_mem_tm' : ∀ i (hi1 : 2 * i + 1 < k) (hi2 : 2 * i + 2 < k),
        memUndir ((subs[2 * i + 1]'hi1).base, (subs[2 * i + 2]'hi2).base) st'.topMatches := by
      intro i hi1 hi2
      left
      rw [htm', List.mem_append]
      left
      exact (mem_oddIndexList_links_iff hodd hlen halign).mpr ⟨i, hi1, hi2, rfl⟩
    have hsub_mem_end' : ∀ i (hi : i < k), (subs[i]'hi).base ∈ endpoints st'.topMatches := by
      intro i hi
      rw [htm', endpoints_append, List.mem_append]
      by_cases hi0 : i = 0
      · subst hi0; right; rwa [← hbase0]
      · left
        rw [hend_odd.mem_iff]
        have hmem_tail : subs[i]'hi ∈ subs.tail := by
          have htail : subs.tail = subs.drop 1 := by cases subs <;> rfl
          rw [htail, List.mem_iff_getElem]
          refine ⟨i - 1, by rw [List.length_drop]; omega, ?_⟩
          rw [List.getElem_drop]
          congr 1; omega
        exact List.mem_map.mpr ⟨subs[i]'hi, hmem_tail, rfl⟩
    -- Helper: Bp ∈ restTops
    have hBp_rest : Bp ∈ restTops := hrest_of_ne Bp hBp_mem (fun hEq => by
      subst hEq; rw [hin] at hBp_out; cases hBp_out)
    -- Assemble BlossomInv w st'
    have hinv' : BlossomInv w st' := by
      refine ⟨hvalid', hpart', ?_, ?_, htm_nd', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- dual_feas
        intro u v hne; rw [hdual_eq]; exact h.dual_feas u v hne
      · -- cycle_tight
        intro C hC e he
        rw [hdual_eq]
        rcases (hmem_tops' C).mp hC with hs | hr
        · exact h.cycle_tight B hB e (by
            rw [Blossom.cycleEdgesAll_node, List.mem_append]
            exact Or.inr (List.mem_flatMap.mpr ⟨C, hs, he⟩))
        · exact h.cycle_tight C (hrest_mem C hr).1 e he
      · -- topMatches_bases
        intro e he
        rw [htm', List.mem_append] at he
        rcases he with hodd_e | hold_e
        · obtain ⟨i, hi1, hi2, rfl⟩ := (mem_oddIndexList_links_iff hodd hlen halign).mp hodd_e
          exact ⟨⟨subs[2 * i + 1]'hi1, (hmem_tops' _).mpr (Or.inl (List.getElem_mem hi1)), rfl⟩,
            ⟨subs[2 * i + 2]'hi2, (hmem_tops' _).mpr (Or.inl (List.getElem_mem hi2)), rfl⟩⟩
        · obtain ⟨⟨C₁, hC₁, he1⟩, ⟨C₂, hC₂, he2⟩⟩ := h.topMatches_bases e hold_e
          constructor
          · by_cases h1B : C₁ = B
            · subst h1B
              exact ⟨subs[0]'(by omega), (hmem_tops' _).mpr (Or.inl (List.getElem_mem (by omega))),
                he1.trans hbase0⟩
            · exact ⟨C₁, (hmem_tops' _).mpr (Or.inr (hrest_of_ne C₁ hC₁ h1B)), he1⟩
          · by_cases h2B : C₂ = B
            · subst h2B
              exact ⟨subs[0]'(by omega), (hmem_tops' _).mpr (Or.inl (List.getElem_mem (by omega))),
                he2.trans hbase0⟩
            · exact ⟨C₂, (hmem_tops' _).mpr (Or.inr (hrest_of_ne C₂ hC₂ h2B)), he2⟩
      · -- topMatches_tight
        intro e he
        rw [hdual_eq]
        rw [htm', List.mem_append] at he
        rcases he with hodd_e | hold_e
        · exact h.cycle_tight B hB e (by
            rw [Blossom.cycleEdgesAll_node, List.mem_append]
            exact Or.inl (oddIndexList_subset hodd_e))
        · exact h.topMatches_tight e hold_e
      · -- label_uniform
        intro C hC x hx
        rcases (hmem_tops' C).mp hC with hs | hr
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
          rw [hlbl_sub i hi x hx, hlbl_sub i hi _ (hsub _ (List.getElem_mem hi)).base_mem_verts]
        · rw [hlbl_rest C hr x hx, hlbl_rest C hr C.base
            (h.tops_valid C (hrest_mem C hr).1).base_mem_verts]
          exact h.label_uniform C (hrest_mem C hr).1 x hx
      · -- free_spec
        intro C hC hfr
        rcases (hmem_tops' C).mp hC with hs | hr
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
          rw [hlbl_sub i hi _ (hsub _ (List.getElem_mem hi)).base_mem_verts] at hfr
          refine ⟨?_, hsub_mem_end' i hi⟩
          rw [hpar_sub i hi]
          unfold expandLabel at hfr
          unfold expandParent
          by_cases hj2 : j % 2 = 0
          · simp only [hj2, ↓reduceIte] at hfr ⊢
            split_ifs at hfr ⊢; rfl
          · simp only [hj2, ↓reduceIte] at hfr ⊢
            split_ifs at hfr ⊢; rfl
        · have hfr0 : st.label C.base = .free := by
            rwa [hlbl_rest C hr C.base (h.tops_valid C (hrest_mem C hr).1).base_mem_verts] at hfr
          obtain ⟨hp0, hm0⟩ := h.free_spec C (hrest_mem C hr).1 hfr0
          refine ⟨by rw [hpar_rest C hr, hp0], ?_⟩
          rw [htm', endpoints_append, List.mem_append]; exact Or.inr hm0
      · -- outer_spec
        intro C hC hout
        rcases (hmem_tops' C).mp hC with hs | hr
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
          rw [hlbl_sub i hi _ (hsub _ (List.getElem_mem hi)).base_mem_verts] at hout
          right
          by_cases hj2 : j % 2 = 0
          · have hi_lt : i < j := by
              unfold expandLabel at hout; simp only [hj2, ↓reduceIte] at hout
              split_ifs at hout; omega
            have hi_odd : i % 2 = 1 := by
              unfold expandLabel at hout; simp only [hj2, ↓reduceIte] at hout
              split_ifs at hout; assumption
            have hi1 : i + 1 < k := by omega
            refine ⟨(subs[i + 1]'hi1).base, subs[i + 1]'hi1, ?_,
              (hmem_tops' _).mpr (Or.inl (List.getElem_mem hi1)), rfl, ?_, ?_, ?_⟩
            · rw [hpar_sub i hi]; unfold expandParent
              have hnot1 : ¬ (i > j) := by omega
              have hnot2 : i ≠ j := by omega
              simp only [hj2, hnot1, hnot2, hi_odd, ↓reduceIte,
                hgetD_sub i hi, hgetD_sub (i + 1) hi1]
            · rw [hlbl_sub (i + 1) hi1 _ (hsub _ (List.getElem_mem hi1)).base_mem_verts]
              unfold expandLabel
              by_cases hEq : i + 1 = j
              · rw [hEq]; simp [hj2]
              · have hnot1 : ¬ (i + 1 > j) := by omega
                have hev : (i + 1) % 2 ≠ 1 := by omega
                simp only [hj2, hnot1, hEq, hev, ↓reduceIte]
            · rw [hdep_sub (i + 1) hi1, hdep_sub i hi]
              unfold expandDepth
              have hle1 : i + 1 ≤ j := by omega
              have hle2 : i ≤ j := by omega
              simp only [hj2, hle1, hle2, ↓reduceIte]; omega
            · have hm := hodd_mem_tm' (i / 2) (by omega) (by omega)
              have h1 : subs[2 * (i / 2) + 1]'(by omega) = subs[i]'hi := by congr 1; omega
              have h2 : subs[2 * (i / 2) + 2]'(by omega) = subs[i + 1]'hi1 := by congr 1; omega
              rw [h1, h2] at hm
              exact memUndir_comm.mpr hm
          · have hi_gt : j < i := by
              unfold expandLabel at hout; simp only [hj2, ↓reduceIte] at hout
              split_ifs at hout; omega
            have hi_even : i % 2 = 0 := by
              unfold expandLabel at hout; simp only [hj2, ↓reduceIte] at hout
              split_ifs at hout; assumption
            have hi1 : i - 1 < k := by omega
            refine ⟨(subs[i - 1]'hi1).base, subs[i - 1]'hi1, ?_,
              (hmem_tops' _).mpr (Or.inl (List.getElem_mem hi1)), rfl, ?_, ?_, ?_⟩
            · rw [hpar_sub i hi]; unfold expandParent
              have hnot1 : ¬ (0 < i ∧ i < j) := by omega
              have hnot2 : i ≠ j := by omega
              have hnot0 : i ≠ 0 := by omega
              simp only [hj2, hnot1, hnot2, hnot0, hi_even, ↓reduceIte, hgetD_sub (i - 1) hi1,
                hgetD_sub i hi]
            · rw [hlbl_sub (i - 1) hi1 _ (hsub _ (List.getElem_mem hi1)).base_mem_verts]
              unfold expandLabel
              by_cases hEq : i - 1 = j
              · rw [hEq]; simp [hj2]
              · have hnot1 : ¬ (0 < i - 1 ∧ i - 1 < j) := by omega
                have hnot0 : i - 1 ≠ 0 := by omega
                have hodd' : (i - 1) % 2 ≠ 0 := by omega
                simp only [hj2, hnot1, hEq, hnot0, hodd', ↓reduceIte]
            · rw [hdep_sub (i - 1) hi1, hdep_sub i hi]
              unfold expandDepth
              have hne1 : i - 1 ≠ 0 := by omega
              have hne2 : i ≠ 0 := by omega
              have hle1 : j ≤ i - 1 := by omega
              have hle2 : j ≤ i := by omega
              simp only [hj2, hne1, hne2, hle1, hle2, ↓reduceIte]; omega
            · have hm := hodd_mem_tm' ((i - 1) / 2) (by omega) (by omega)
              have h1 : subs[2 * ((i - 1) / 2) + 1]'(by omega) = subs[i - 1]'hi1 := by
                congr 1; omega
              have h2 : subs[2 * ((i - 1) / 2) + 2]'(by omega) = subs[i]'hi := by congr 1; omega
              rw [h1, h2] at hm
              exact hm
        · -- C ∈ restTops
          have hout0 : st.label C.base = .outer := by
            rwa [hlbl_rest C hr C.base (h.tops_valid C (hrest_mem C hr).1).base_mem_verts] at hout
          rcases h.outer_spec C (hrest_mem C hr).1 hout0 with
            ⟨hpar0, hnotm, hdep0⟩ | ⟨p0, Bp0, hpar0, hBp0, hp0, hli0, hlt0, hmem0⟩
          · left
            refine ⟨by rw [hpar_rest C hr, hpar0], ?_, ?_⟩
            · rw [htm', endpoints_append, List.mem_append, not_or]
              refine ⟨fun hm => ?_, hnotm⟩
              rw [hend_odd.mem_iff] at hm
              obtain ⟨s, hs, hsEq⟩ := List.mem_map.mp hm
              have hs_sub : s ∈ subs := List.mem_of_mem_tail hs
              exact hdisj_rest_B C hr C.base (h.tops_valid C (hrest_mem C hr).1).base_mem_verts
                (List.mem_flatMap.mpr ⟨s, hs_sub, hsEq ▸ (hsub s hs_sub).base_mem_verts⟩)
            · rw [hdep_rest C hr, hdep0]
              unfold shiftDepth
              simp
          · right
            by_cases hBpB : Bp0 = B
            · subst hBpB
              refine ⟨p0, subs[0]'(by omega), by rw [hpar_rest C hr, hpar0],
                (hmem_tops' _).mpr (Or.inl (List.getElem_mem (by omega))), hp0.trans hbase0, ?_,
                ?_, ?_⟩
              · rw [hlbl_sub 0 (by omega) _ (hsub _ (List.getElem_mem (by omega))).base_mem_verts]
                exact hsub0_inner
              · rw [hdep_sub 0 (by omega), hdep_rest C hr]
                unfold shiftDepth
                have hlt' : dB < st.depth C.base := by rw [hdB_def, hb_def]; exact hlt0
                simp only [hlt', ↓reduceIte]
                omega
              · rcases hmem0 with hm | hm
                · exact Or.inl (by rw [htm', List.mem_append]; exact Or.inr hm)
                · exact Or.inr (by rw [htm', List.mem_append]; exact Or.inr hm)
            · have hBp0_rest := hrest_of_ne Bp0 hBp0 hBpB
              refine ⟨p0, Bp0, by rw [hpar_rest C hr, hpar0],
                (hmem_tops' _).mpr (Or.inr hBp0_rest), hp0, ?_, ?_, ?_⟩
              · rw [hlbl_rest Bp0 hBp0_rest Bp0.base (h.tops_valid Bp0 hBp0).base_mem_verts]
                exact hli0
              · rw [hdep_rest Bp0 hBp0_rest, hdep_rest C hr]
                exact shiftDepth_strictMono hlt0
              · rcases hmem0 with hm | hm
                · exact Or.inl (by rw [htm', List.mem_append]; exact Or.inr hm)
                · exact Or.inr (by rw [htm', List.mem_append]; exact Or.inr hm)
      · -- inner_spec
        intro C hC hin'
        rcases (hmem_tops' C).mp hC with hs | hr
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
          rw [hlbl_sub i hi _ (hsub _ (List.getElem_mem hi)).base_mem_verts] at hin'
          refine ⟨hsub_mem_end' i hi, ?_⟩
          by_cases hij : i = j
          · subst hij
            refine ⟨p, c, Bp, ?_, hc_j, (hmem_tops' Bp).mpr (Or.inr hBp_rest), hp_mem, ?_, ?_, ?_⟩
            · rw [hpar_sub j hi]; unfold expandParent
              by_cases hj2 : j % 2 = 0 <;> simp [hj2]
            · rw [hlbl_rest Bp hBp_rest Bp.base (h.tops_valid Bp hBp_mem).base_mem_verts]
              exact hBp_out
            · rw [hdep_rest Bp hBp_rest, hdep_sub j hi]
              unfold shiftDepth expandDepth
              have hnot_lt : ¬ (dB < st.depth Bp.base) := by
                rw [hdB_def, hb_def]; omega
              by_cases hj2 : j % 2 = 0
              · simp only [hj2, hnot_lt, ↓reduceIte, le_refl, Nat.sub_self, Nat.add_zero]
                rw [hdB_def, hb_def]; exact hBp_lt
              · have hj0 : j ≠ 0 := by omega
                simp only [hj2, hnot_lt, hj0, le_refl, Nat.sub_self, Nat.add_zero, ↓reduceIte]
                rw [hdB_def, hb_def]; exact hBp_lt
            · rw [hdual_eq]; exact hpc_tight
          · by_cases hj2 : j % 2 = 0
            · have hi_lt : i < j := by
                unfold expandLabel at hin'; simp only [hj2, hij, ↓reduceIte] at hin'
                split_ifs at hin'; omega
              have hi_even : i % 2 = 0 := by
                unfold expandLabel at hin'; simp only [hj2, hij, ↓reduceIte] at hin'
                split_ifs at hin'; omega
              have hi1 : i + 1 < k := by omega
              have hli : i < links.length := by omega
              obtain ⟨hinc1, hinc2⟩ := hinc i hi hli
              have hmod : (i + 1) % k = i + 1 := Nat.mod_eq_of_lt hi1
              simp only [← hk_def, hmod] at hinc2
              refine ⟨(links[i]'hli).2, (links[i]'hli).1, subs[i + 1]'hi1, ?_, hinc1,
                (hmem_tops' _).mpr (Or.inl (List.getElem_mem hi1)), hinc2, ?_, ?_, ?_⟩
              · rw [hpar_sub i hi]; unfold expandParent
                have hnot1 : ¬ (i > j) := by omega
                have hnotodd : i % 2 ≠ 1 := by omega
                simp only [hj2, hnot1, hij, hnotodd, ↓reduceIte, hgetD_link i hi]
              · rw [hlbl_sub (i + 1) hi1 _ (hsub _ (List.getElem_mem hi1)).base_mem_verts]
                unfold expandLabel
                have hnot1 : ¬ (i + 1 > j) := by omega
                have hne : i + 1 ≠ j := by omega
                have hodd1 : (i + 1) % 2 = 1 := by omega
                simp only [hj2, hnot1, hne, hodd1, ↓reduceIte]
              · rw [hdep_sub (i + 1) hi1, hdep_sub i hi]
                unfold expandDepth
                have hle1 : i + 1 ≤ j := by omega
                have hle2 : i ≤ j := by omega
                simp only [hj2, hle1, hle2, ↓reduceIte]; omega
              · rw [hdual_eq, dualLHS_comm, hsymm]
                exact h.cycle_tight B hB (links[i]'hli) (by
                  rw [Blossom.cycleEdgesAll_node, List.mem_append]
                  exact Or.inl (List.getElem_mem hli))
            · by_cases hi0 : i = 0
              · subst hi0
                have hkm1 : k - 1 < k := by omega
                have hli : k - 1 < links.length := by omega
                obtain ⟨hinc1, hinc2⟩ := hinc (k - 1) hkm1 hli
                have hmod : (k - 1 + 1) % k = 0 := by
                  rw [show k - 1 + 1 = k by omega, Nat.mod_self]
                simp only [← hk_def, hmod] at hinc2
                refine ⟨(links[k - 1]'hli).1, (links[k - 1]'hli).2, subs[k - 1]'hkm1, ?_, hinc2,
                  (hmem_tops' _).mpr (Or.inl (List.getElem_mem hkm1)), hinc1, ?_, ?_, ?_⟩
                · rw [hpar_sub 0 hi]; unfold expandParent
                  have hnot0 : ¬ (0 < 0 ∧ 0 < j) := by omega
                  simp only [hj2, hnot0, hij, ↓reduceIte, hgetD_link (k - 1) hkm1]
                · rw [hlbl_sub (k - 1) hkm1 _ (hsub _ (List.getElem_mem hkm1)).base_mem_verts]
                  unfold expandLabel
                  obtain ⟨m, hm⟩ := hodd
                  have hnot1 : ¬ (0 < k - 1 ∧ k - 1 < j) := by omega
                  have hne1 : k - 1 ≠ j := by omega
                  have hne0 : k - 1 ≠ 0 := by omega
                  have hev : (k - 1) % 2 = 0 := by omega
                  simp only [hj2, hnot1, hne1, hne0, hev, ↓reduceIte]
                · rw [hdep_sub (k - 1) hkm1, hdep_sub 0 hi]
                  unfold expandDepth
                  have hne0 : k - 1 ≠ 0 := by omega
                  have hle : j ≤ k - 1 := by omega
                  simp only [hj2, hne0, hle, ↓reduceIte]; omega
                · rw [hdual_eq]
                  exact h.cycle_tight B hB (links[k - 1]'hli) (by
                    rw [Blossom.cycleEdgesAll_node, List.mem_append]
                    exact Or.inl (List.getElem_mem hli))
              · have hi_gt : j < i := by
                  unfold expandLabel at hin'; simp only [hj2, hij, hi0, ↓reduceIte] at hin'
                  split_ifs at hin'; omega
                have hi_odd : i % 2 = 1 := by
                  unfold expandLabel at hin'; simp only [hj2, hij, hi0, ↓reduceIte] at hin'
                  split_ifs at hin'; omega
                have him1 : i - 1 < k := by omega
                have hli : i - 1 < links.length := by omega
                obtain ⟨hinc1, hinc2⟩ := hinc (i - 1) him1 hli
                have hmod : (i - 1 + 1) % k = i := by
                  rw [show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
                simp only [← hk_def, hmod] at hinc2
                refine ⟨(links[i - 1]'hli).1, (links[i - 1]'hli).2, subs[i - 1]'him1, ?_, hinc2,
                  (hmem_tops' _).mpr (Or.inl (List.getElem_mem him1)), hinc1, ?_, ?_, ?_⟩
                · rw [hpar_sub i hi]; unfold expandParent
                  have hnot1 : ¬ (0 < i ∧ i < j) := by omega
                  have hnot_ev : i % 2 ≠ 0 := by omega
                  simp only [hj2, hnot1, hij, hi0, hnot_ev, ↓reduceIte, hgetD_link (i - 1) him1]
                · rw [hlbl_sub (i - 1) him1 _ (hsub _ (List.getElem_mem him1)).base_mem_verts]
                  unfold expandLabel
                  have hnot1 : ¬ (0 < i - 1 ∧ i - 1 < j) := by omega
                  have hne1 : i - 1 ≠ j := by omega
                  have hne0 : i - 1 ≠ 0 := by omega
                  have hev : (i - 1) % 2 = 0 := by omega
                  simp only [hj2, hnot1, hne1, hne0, hev, ↓reduceIte]
                · rw [hdep_sub (i - 1) him1, hdep_sub i hi]
                  unfold expandDepth
                  have hne1 : i - 1 ≠ 0 := by omega
                  have hle1 : j ≤ i - 1 := by omega
                  have hle2 : j ≤ i := by omega
                  simp only [hj2, hne1, hi0, hle1, hle2, ↓reduceIte]; omega
                · rw [hdual_eq]
                  exact h.cycle_tight B hB (links[i - 1]'hli) (by
                    rw [Blossom.cycleEdgesAll_node, List.mem_append]
                    exact Or.inl (List.getElem_mem hli))
        · -- C ∈ restTops
          have hin0 : st.label C.base = .inner := by
            rwa [hlbl_rest C hr C.base (h.tops_valid C (hrest_mem C hr).1).base_mem_verts] at hin'
          obtain ⟨hend, p0, c0, Bp0, hpar0, hc0, hBp0, hp0, hlo0, hlt0, ht0⟩ :=
            h.inner_spec C (hrest_mem C hr).1 hin0
          have hBp0_ne : Bp0 ≠ B := fun hEq => by subst hEq; rw [hin] at hlo0; cases hlo0
          have hBp0_rest := hrest_of_ne Bp0 hBp0 hBp0_ne
          refine ⟨by rw [htm', endpoints_append, List.mem_append]; exact Or.inr hend,
            p0, c0, Bp0, by rw [hpar_rest C hr, hpar0], hc0,
            (hmem_tops' Bp0).mpr (Or.inr hBp0_rest), hp0,
            by
              rw [hlbl_rest Bp0 hBp0_rest Bp0.base (h.tops_valid Bp0 hBp0).base_mem_verts]
              exact hlo0,
            by rw [hdep_rest Bp0 hBp0_rest, hdep_rest C hr]; exact shiftDepth_strictMono hlt0,
            by rw [hdual_eq]; exact ht0⟩
      · -- match_label_compat
        intro e he
        rw [htm', List.mem_append] at he
        rcases he with hodd_e | hold_e
        · obtain ⟨i, hi1, hi2, rfl⟩ := (mem_oddIndexList_links_iff hodd hlen halign).mp hodd_e
          have hl1 := hlbl_sub (2 * i + 1) hi1 _ (hsub _ (List.getElem_mem hi1)).base_mem_verts
          have hl2 := hlbl_sub (2 * i + 2) hi2 _ (hsub _ (List.getElem_mem hi2)).base_mem_verts
          by_cases hj2 : j % 2 = 0
          · by_cases hlt : 2 * i + 1 < j
            · right; right
              have hle2 : 2 * i + 2 ≤ j := by omega
              have h1out : expandLabel k j (2 * i + 1) = .outer := by
                unfold expandLabel
                have hnot1 : ¬ (2 * i + 1 > j) := by omega
                have hne : 2 * i + 1 ≠ j := by omega
                have hodd1 : (2 * i + 1) % 2 = 1 := by omega
                simp only [hj2, hnot1, hne, hodd1, ↓reduceIte]
              have h2in : expandLabel k j (2 * i + 2) = .inner := by
                unfold expandLabel
                by_cases hEq : 2 * i + 2 = j
                · rw [hEq]; simp [hj2]
                · have hnot1 : ¬ (2 * i + 2 > j) := by omega
                  have hev : (2 * i + 2) % 2 ≠ 1 := by omega
                  simp only [hj2, hnot1, hEq, hev, ↓reduceIte]
              refine ⟨hl1.trans h1out, hl2.trans h2in, ?_⟩
              rw [hpar_sub (2 * i + 1) hi1]; unfold expandParent
              have hnot1 : ¬ (2 * i + 1 > j) := by omega
              have hne : 2 * i + 1 ≠ j := by omega
              have hodd1 : (2 * i + 1) % 2 = 1 := by omega
              simp only [hj2, hnot1, hne, hodd1, ↓reduceIte, hgetD_sub (2 * i + 1) hi1,
                hgetD_sub (2 * i + 2) hi2]
            · left
              have hgt1 : 2 * i + 1 > j := by omega
              have hgt2 : 2 * i + 2 > j := by omega
              have h1fr : expandLabel k j (2 * i + 1) = .free := by
                unfold expandLabel; simp [hj2, hgt1]
              have h2fr : expandLabel k j (2 * i + 2) = .free := by
                unfold expandLabel; simp [hj2, hgt2]
              exact ⟨hl1.trans h1fr, hl2.trans h2fr⟩
          · by_cases hlt : 2 * i + 2 < j
            · left
              have h1fr : expandLabel k j (2 * i + 1) = .free := by
                unfold expandLabel
                have hcond : 0 < 2 * i + 1 ∧ 2 * i + 1 < j := by omega
                simp [hj2, hcond]
              have h2fr : expandLabel k j (2 * i + 2) = .free := by
                unfold expandLabel
                have hcond : 0 < 2 * i + 2 ∧ 2 * i + 2 < j := by omega
                simp [hj2, hcond]
              exact ⟨hl1.trans h1fr, hl2.trans h2fr⟩
            · right; left
              have hge1 : j ≤ 2 * i + 1 := by omega
              have h1in : expandLabel k j (2 * i + 1) = .inner := by
                unfold expandLabel
                by_cases hEq : 2 * i + 1 = j
                · rw [hEq]; simp [hj2]
                · have hnot1 : ¬ (0 < 2 * i + 1 ∧ 2 * i + 1 < j) := by omega
                  have hne0 : 2 * i + 1 ≠ 0 := by omega
                  have hodd1 : (2 * i + 1) % 2 ≠ 0 := by omega
                  simp only [hj2, hnot1, hEq, hne0, hodd1, ↓reduceIte]
              have h2out : expandLabel k j (2 * i + 2) = .outer := by
                unfold expandLabel
                have hnot1 : ¬ (0 < 2 * i + 2 ∧ 2 * i + 2 < j) := by omega
                have hne : 2 * i + 2 ≠ j := by omega
                have hne0 : 2 * i + 2 ≠ 0 := by omega
                have hev : (2 * i + 2) % 2 = 0 := by omega
                simp only [hj2, hnot1, hne, hne0, hev, ↓reduceIte]
              refine ⟨hl1.trans h1in, hl2.trans h2out, ?_⟩
              rw [hpar_sub (2 * i + 2) hi2]; unfold expandParent
              have hnot1 : ¬ (0 < 2 * i + 2 ∧ 2 * i + 2 < j) := by omega
              have hne : 2 * i + 2 ≠ j := by omega
              have hne0 : 2 * i + 2 ≠ 0 := by omega
              have hev : (2 * i + 2) % 2 = 0 := by omega
              simp only [hj2, hnot1, hne, hne0, hev, ↓reduceIte,
                show 2 * i + 2 - 1 = 2 * i + 1 by omega, hgetD_sub (2 * i + 1) hi1,
                hgetD_sub (2 * i + 2) hi2]
        · -- old edge in st.topMatches
          obtain ⟨⟨C₁, hC₁, he1⟩, ⟨C₂, hC₂, he2⟩⟩ := h.topMatches_bases e hold_e
          have hlbl_same : ∀ C ∈ st.tops, st'.label C.base = st.label C.base := by
            intro C hC
            by_cases hCB : C = B
            · subst hCB
              rw [← hb_def, hbase0,
                hlbl_sub 0 (by omega) _ (hsub _ (List.getElem_mem (by omega))).base_mem_verts,
                hsub0_inner, ← hbase0, hin]
            · exact hlbl_rest C (hrest_of_ne C hC hCB) C.base (h.tops_valid C hC).base_mem_verts
          have hl1 : st'.label e.1 = st.label e.1 := by rw [he1, hlbl_same C₁ hC₁]
          have hl2 : st'.label e.2 = st.label e.2 := by rw [he2, hlbl_same C₂ hC₂]
          rcases h.match_label_compat e hold_e with ⟨h1, h2⟩ | ⟨h1, h2, hp2⟩ | ⟨h1, h2, hp1⟩
          · exact Or.inl ⟨hl1.trans h1, hl2.trans h2⟩
          · right; left
            have hC2_ne : C₂ ≠ B := fun hEq => by subst hEq; rw [he2, hin] at h2; cases h2
            refine ⟨hl1.trans h1, hl2.trans h2, ?_⟩
            rw [he2, hpar_rest C₂ (hrest_of_ne C₂ hC₂ hC2_ne), ← he2, hp2]
          · right; right
            have hC1_ne : C₁ ≠ B := fun hEq => by subst hEq; rw [he1, hin] at h1; cases h1
            refine ⟨hl1.trans h1, hl2.trans h2, ?_⟩
            rw [he1, hpar_rest C₁ (hrest_of_ne C₁ hC₁ hC1_ne), ← he1, hp1]
    -- Potential strictly decreases: outerVertCount non-decreases, nonOuterNodeCount drops by ≥ 1!
    have hpot_lt : st'.potential < st.potential := by
      have houter_le : st.outerVertCount ≤ st'.outerVertCount := by
        apply BlossomState.outerVertCount_mono
        intro x hx_out
        obtain ⟨Cx, hCx, hxC⟩ := h.exists_owner x
        have hneB : Cx ≠ B := fun hEq => by
          have := h.label_uniform Cx hCx x hxC
          rw [hEq, hin] at this; rw [this] at hx_out; cases hx_out
        rw [hlbl_rest Cx (hrest_of_ne Cx hCx hneB) x hxC, hx_out]
      have hnon_lt : st'.nonOuterNodeCount + 1 ≤ st.nonOuterNodeCount := by
        apply BlossomState.nonOuterNodeCount_add_one_le_of_sum
        have hperm_filt' : (st'.tops.filter fun C => st'.label C.base != .outer).Perm
            ((subs.filter fun C => st'.label C.base != .outer) ++
             (restTops.filter fun C => st'.label C.base != .outer)) := by
          rw [← List.filter_append]
          exact htops'_perm.filter _
        have hperm_filt0 : (st.tops.filter fun C => st.label C.base != .outer).Perm
            (B :: (restTops.filter fun C => st.label C.base != .outer)) := by
          have h1 := hrest_perm.filter (fun C => st.label C.base != .outer)
          simpa only [List.filter_cons, ← hb_def, hin, bne_iff_ne, ne_eq, reduceCtorEq,
            not_false_eq_true, ↓reduceIte] using h1
        rw [(hperm_filt'.map Blossom.nodeCount).sum_eq,
          (hperm_filt0.map Blossom.nodeCount).sum_eq]
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hB_def,
          Blossom.nodeCount_node]
        have hrest_eq : (restTops.filter fun C => st'.label C.base != .outer) =
            (restTops.filter fun C => st.label C.base != .outer) := by
          apply List.filter_congr
          intro C hC
          rw [hlbl_rest C hC C.base (h.tops_valid C (hrest_mem C hC).1).base_mem_verts]
        rw [hrest_eq]
        have hsubs_le : ((subs.filter fun C => st'.label C.base != .outer).map
            Blossom.nodeCount).sum ≤ (subs.map Blossom.nodeCount).sum :=
          ((List.filter_sublist).map Blossom.nodeCount).sum_le_sum (fun _ _ => Nat.zero_le _)
        omega
      exact BlossomState.potential_lt_of_nonOuter_lt houter_le (by omega)
    have hunm' : st'.unmatchedCount = st.unmatchedCount := by
      apply BlossomState.unmatchedCount_eq_of_sub
      have htlen : st'.tops.length = subs.length + restTops.length := by
        rw [htops'_perm.length_eq, List.length_append]
      have htlen0 : st.tops.length = 1 + restTops.length := by
        rw [hrest_perm.length_eq, List.length_cons]; omega
      have hmlen : st'.topMatches.length = subs.length / 2 + st.topMatches.length := by
        rw [htm', List.length_append, length_oddIndexList, hlen]
      obtain ⟨m, hm⟩ := hodd
      omega
    exact ⟨hinv', hpot_lt, hunm'⟩

end Papers.arxiv_2407_08392
