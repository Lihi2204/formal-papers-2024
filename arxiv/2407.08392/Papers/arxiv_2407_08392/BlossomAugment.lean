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

public import Papers.arxiv_2407_08392.BlossomChain
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Edmonds' `O(N²)` Augmenting-Path Operation (`arXiv:2407.08392`)

Implements `augmentOp`, which augments the top-level matching along the disjoint alternating-tree
chains of a tight cross-blossom `Outer`–`Outer` edge `(u, v)` with distinct roots, reroots each
blossom on the augmenting path at its new matched endpoint via `Blossom.reroot`, and resets the
alternating forest (`matched ↦ Free`, `unmatched ↦ Outer`, `parent := none`, `depth := 0`).

## Main definitions

* `Papers.arxiv_2407_08392.augmentOp`: `O(N²)` matching augmentation step in `TimeM ℕ`.

## Main results

* `augmentOp_spec`: preserves `BlossomInv` and decreases `st.unmatchedCount` by `2`.
* `augmentOp_time_le`: runs in `≤ 9 * (N * N) + 12 * N` ticks.
-/

public section

namespace Papers.arxiv_2407_08392

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.VertexCover

/-! ### Helper routines for `augmentOp` -/

/-- Extract the new matched-pair reroot targets along an odd-length root-to-`Outer` chain:
for `[b₀, b₁, b₂, b₃, ..., b_{2m}]`, emits `((b_{2t}, p_t), (b_{2t+1}, c_t))` where
`parent b_{2t+1} = some (p_t, c_t)`. -/
private def chainAugPairs {N : ℕ} [NeZero N] (parent : Fin N → Option (Fin N × Fin N)) :
    List (Fin N) → TimeM ℕ (List ((Fin N × Fin N) × (Fin N × Fin N)))
  | b0 :: b1 :: rest => do
      let _ ← TimeM.tick 1
      let e := (parent b1).getD (0, 0)
      let r ← chainAugPairs parent rest
      pure (((b0, e.1), (b1, e.2)) :: r)
  | _ => pure []

private theorem chainAugPairs_time_le {N : ℕ} [NeZero N]
    (parent : Fin N → Option (Fin N × Fin N)) (L : List (Fin N)) :
    (chainAugPairs parent L).time ≤ L.length := by
  match L with
  | [] => simp [chainAugPairs]
  | [_] => simp [chainAugPairs]
  | _ :: _ :: rest =>
    have ih := chainAugPairs_time_le parent rest
    simp only [chainAugPairs, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons]
    omega

/-- Reroot each top-level blossom specified by `(base, newBase)` in `targets`. -/
private def rerootTargetsOp {N : ℕ} [NeZero N] :
    List (Fin N × Fin N) → List (Blossom N) → TimeM ℕ (List (Blossom N))
  | [], _ => pure []
  | (b, x) :: rest, tops => do
      let oB ← findBlossomByBase b tops
      let B' ← match oB with
        | some B => Blossom.reroot B x
        | none => pure (Blossom.leaf x)
      let r ← rerootTargetsOp rest tops
      pure (B' :: r)

/-- Mark endpoints of a matching in a Boolean lookup table in `M.length` ticks. -/
private def markMatched {N : ℕ} :
    List (Fin N × Fin N) → (Fin N → Bool) → TimeM ℕ (Fin N → Bool)
  | [], f => pure f
  | e :: rest, f => do
      let _ ← TimeM.tick 1
      markMatched rest (fun v => if v = e.1 ∨ v = e.2 then true else f v)

private theorem markMatched_time {N : ℕ} (M : List (Fin N × Fin N)) (f : Fin N → Bool) :
    (markMatched M f).time = M.length := by
  induction M generalizing f with
  | nil => simp [markMatched]
  | cons e rest ih =>
    simp only [markMatched, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

private theorem markMatched_apply {N : ℕ} (M : List (Fin N × Fin N)) (f : Fin N → Bool)
    (v : Fin N) :
    (markMatched M f).ret v = (decide (v ∈ endpoints M) || f v) := by
  induction M generalizing f with
  | nil => simp [markMatched, endpoints]
  | cons e rest ih =>
    simp only [markMatched, TimeM.ret_bind, ih, endpoints, List.mem_cons]
    by_cases hv : v = e.1 ∨ v = e.2
    · rcases hv with rfl | rfl <;> simp
    · push Not at hv
      simp [hv.1, hv.2]

/-- Reset all top-level blossom labels: `Free` if matched (`isMatched B.base`), else `Outer`. -/
private def resetLabels {N : ℕ} [NeZero N] (isMatched : Fin N → Bool) :
    List (Blossom N) → (Fin N → Label) → TimeM ℕ (Fin N → Label)
  | [], lbl => pure lbl
  | B :: rest, lbl => do
      let _ ← TimeM.tick 1
      let l := if isMatched B.base then Label.free else Label.outer
      let lbl₁ ← fillVerts B.verts l lbl
      resetLabels isMatched rest lbl₁

private theorem resetLabels_time_le {N : ℕ} [NeZero N] (isMatched : Fin N → Bool)
    (L : List (Blossom N)) (lbl : Fin N → Label) :
    (resetLabels isMatched L lbl).time ≤ L.length + (L.flatMap Blossom.verts).length := by
  induction L generalizing lbl with
  | nil => simp [resetLabels]
  | cons B rest ih =>
    simp only [resetLabels, TimeM.time_bind, TimeM.time_tick, fillVerts_time, List.length_cons,
      List.flatMap_cons, List.length_append]
    have := ih (fillVerts B.verts (if isMatched B.base then Label.free else Label.outer) lbl).ret
    omega

private theorem resetLabels_spec {N : ℕ} [NeZero N] (isMatched : Fin N → Bool) :
    ∀ (L : List (Blossom N)) (lbl : Fin N → Label),
      (L.flatMap Blossom.verts).Nodup →
      (∀ v, v ∉ L.flatMap Blossom.verts → (resetLabels isMatched L lbl).ret v = lbl v) ∧
      (∀ B ∈ L, ∀ v ∈ B.verts,
        (resetLabels isMatched L lbl).ret v =
          if isMatched B.base then Label.free else Label.outer) := by
  intro L
  induction L with
  | nil => intro lbl _; simp [resetLabels]
  | cons B rest ih =>
    intro lbl hnd
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    set lbl₁ := (fillVerts B.verts (if isMatched B.base then Label.free else Label.outer) lbl).ret
    have hrec := ih lbl₁ hnd.2.1
    simp only [resetLabels, TimeM.ret_bind]
    refine ⟨fun v hv => ?_, fun C hC v hv => ?_⟩
    · simp only [List.flatMap_cons, List.mem_append, not_or] at hv
      rw [hrec.1 v hv.2]
      simp [lbl₁, fillVerts_apply, hv.1]
    · rcases List.mem_cons.mp hC with rfl | hrest
      · have hnot : v ∉ rest.flatMap Blossom.verts := fun hm => hnd.2.2 v hv v hm rfl
        rw [hrec.1 v hnot]
        simp [lbl₁, fillVerts_apply, hv]
      · exact hrec.2 C hrest v hv

/-- `O(N²)` augmenting-path operation given a tight cross-blossom `Outer`–`Outer` edge `(u, v)`
whose alternating-tree chains have distinct roots. -/
def augmentOp {N : ℕ} [NeZero N] (st : BlossomState N) (u v : Fin N) :
    TimeM ℕ (BlossomState N) := do
  let owner ← computeOwner st.tops
  let bu := owner u
  let bv := owner v
  let ch_u ← traceChain st owner bu
  let ch_v ← traceChain st owner bv
  let pu ← chainAugPairs st.parent ch_u
  let pv ← chainAugPairs st.parent ch_v
  let augPairs := pu ++ [((bu, u), (bv, v))] ++ pv
  let targets := augPairs.flatMap fun p => [p.1, p.2]
  let augBases := targets.map Prod.fst
  let newMatches := augPairs.map fun p => (p.1.2, p.2.2)
  let rerooted ← rerootTargetsOp targets st.tops
  let restTops ← filterOutBases augBases st.tops
  let keptMatches ← filterOutMatches augBases st.topMatches
  let tops' := rerooted ++ restTops
  let topMatches' := newMatches ++ keptMatches
  let isMatched ← markMatched topMatches' (fun _ => false)
  let lbl' ← resetLabels isMatched tops' (fun _ => .outer)
  pure { st with
    tops := tops'
    topMatches := topMatches'
    label := lbl'
    parent := fun _ => none
    depth := fun _ => 0 }

/-! ### Specification of `chainAugPairs` and `rerootTargetsOp` -/

private theorem chainAugPairs_spec_aux {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    {st : BlossomState N} :
    ∀ (L : List (Fin N)) (hodd : Odd L.length),
      (∀ i (hi : 2 * i + 1 < L.length),
        ∃ p c, st.parent (L[2 * i + 1]'hi) = some (p, c) ∧
          (∃ B1 ∈ st.tops, B1.base = L[2 * i]'(by omega) ∧ p ∈ B1.verts) ∧
          (∃ B2 ∈ st.tops, B2.base = L[2 * i + 1]'hi ∧ c ∈ B2.verts) ∧
          dualLHS st.y st.allOddSets p c = w p c) →
      let ps := (chainAugPairs st.parent L).ret
      2 * ps.length + 1 = L.length ∧
      (ps.flatMap fun p => [p.1.1, p.2.1]) ++
        [L[L.length - 1]'(by obtain ⟨m, hm⟩ := hodd; omega)] = L ∧
      ∀ p ∈ ps,
        (∃ B1 ∈ st.tops, B1.base = p.1.1 ∧ p.1.2 ∈ B1.verts) ∧
        (∃ B2 ∈ st.tops, B2.base = p.2.1 ∧ p.2.2 ∈ B2.verts) ∧
        dualLHS st.y st.allOddSets p.1.2 p.2.2 = w p.1.2 p.2.2
  | [], hodd, _ => by obtain ⟨m, hm⟩ := hodd; simp at hm
  | [_], _, _ => by simp [chainAugPairs]
  | a :: c0 :: rest, hodd, hstep => by
      have hodd_r : Odd rest.length := by
        obtain ⟨m, hm⟩ := hodd
        simp only [List.length_cons] at hm
        exact ⟨m - 1, by omega⟩
      have hstep0 := hstep 0 (by simp)
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ]
        at hstep0
      obtain ⟨p0, c0v, hpar0, hB1, hB2, htight0⟩ := hstep0
      have hstep_r : ∀ i (hi : 2 * i + 1 < rest.length),
          ∃ p c, st.parent (rest[2 * i + 1]'hi) = some (p, c) ∧
            (∃ B1 ∈ st.tops, B1.base = rest[2 * i]'(by omega) ∧ p ∈ B1.verts) ∧
            (∃ B2 ∈ st.tops, B2.base = rest[2 * i + 1]'hi ∧ c ∈ B2.verts) ∧
            dualLHS st.y st.allOddSets p c = w p c := by
        intro i hi
        have hs := hstep (i + 1) (by simp only [List.length_cons]; omega)
        have hidx1 : 2 * (i + 1) = 2 * i + 2 := by omega
        have hidx2 : 2 * (i + 1) + 1 = 2 * i + 1 + 2 := by omega
        simpa only [hidx1, hidx2, List.getElem_cons_succ] using hs
      have hrec := chainAugPairs_spec_aux rest hodd_r hstep_r
      simp only [chainAugPairs, TimeM.ret_bind, hpar0, Option.getD_some, TimeM.ret_pure,
        List.length_cons, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons]
      refine ⟨by omega, ?_, ?_⟩
      · have hlast : (a :: c0 :: rest)[rest.length + 1 + 1 - 1]'(by simp) =
            rest[rest.length - 1]'(by obtain ⟨m, hm⟩ := hodd_r; omega) := by
          obtain ⟨m, hm⟩ := hodd_r
          have h1 : rest.length + 1 + 1 - 1 = (rest.length - 1) + 2 := by omega
          simp only [h1, List.getElem_cons_succ]
        rw [hlast]
        congr 2
        exact hrec.2.1
      · rintro p (rfl | hpr)
        · exact ⟨hB1, hB2, htight0⟩
        · exact hrec.2.2 p hpr

private theorem chainAugPairs_spec {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    {st : BlossomState N} {b : Fin N} {ch : List (Fin N)}
    (hc : ChainSpec w st b ch) :
    let ps := (chainAugPairs st.parent ch).ret
    2 * ps.length + 1 = ch.length ∧
    (ps.flatMap fun p => [p.1.1, p.2.1]) ++ [b] = ch ∧
    ∀ p ∈ ps,
      (∃ B1 ∈ st.tops, B1.base = p.1.1 ∧ p.1.2 ∈ B1.verts) ∧
      (∃ B2 ∈ st.tops, B2.base = p.2.1 ∧ p.2.2 ∈ B2.verts) ∧
      dualLHS st.y st.allOddSets p.1.2 p.2.2 = w p.1.2 p.2.2 := by
  have hstep : ∀ i (hi : 2 * i + 1 < ch.length),
      ∃ p c, st.parent (ch[2 * i + 1]'hi) = some (p, c) ∧
        (∃ B1 ∈ st.tops, B1.base = ch[2 * i]'(by omega) ∧ p ∈ B1.verts) ∧
        (∃ B2 ∈ st.tops, B2.base = ch[2 * i + 1]'hi ∧ c ∈ B2.verts) ∧
        dualLHS st.y st.allOddSets p c = w p c := by
    intro i hi
    obtain ⟨p, c, hpar, hpB, hcB, ht⟩ := hc.step_odd (2 * i) hi (by omega)
    obtain ⟨B1, hB1, hB1b⟩ := hc.mem_tops (2 * i) (by omega)
    obtain ⟨B2, hB2, hB2b⟩ := hc.mem_tops (2 * i + 1) hi
    exact ⟨p, c, hpar, ⟨B1, hB1, hB1b, hpB B1 hB1 hB1b⟩,
      ⟨B2, hB2, hB2b, hcB B2 hB2 hB2b⟩, ht⟩
  have hmain := chainAugPairs_spec_aux ch hc.odd_len hstep
  simpa only [hc.last_eq] using hmain

private theorem rerootTargetsOp_spec {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    {st : BlossomState N} (h : BlossomInv w st) :
    ∀ targets : List (Fin N × Fin N),
      (∀ t ∈ targets, ∃ B ∈ st.tops, B.base = t.1 ∧ t.2 ∈ B.verts) →
      ∃ origs : List (Blossom N),
        (rerootTargetsOp targets st.tops).ret.length = targets.length ∧
        origs.length = targets.length ∧
        (∀ i (hi : i < targets.length)
            (hr : i < (rerootTargetsOp targets st.tops).ret.length) (ho : i < origs.length),
          origs[i]'ho ∈ st.tops ∧
          (origs[i]'ho).base = (targets[i]'hi).1 ∧
          Blossom.RerootSpec (origs[i]'ho) ((rerootTargetsOp targets st.tops).ret[i]'hr)
            (targets[i]'hi).2) ∧
        (rerootTargetsOp targets st.tops).time ≤
          targets.length * st.tops.length +
          4 * (origs.map fun B => B.verts.length * B.verts.length).sum := by
  intro targets
  induction targets with
  | nil =>
    intro _
    exact ⟨[], by simp [rerootTargetsOp]⟩
  | cons t rest ih =>
    intro hsub
    rcases t with ⟨b, x⟩
    obtain ⟨B, hB, hBb, hxB⟩ := hsub (b, x) (by simp)
    have hfind := findBlossomByBase_spec h.nodup_bases hB hBb
    have hrr := Blossom.reroot_spec_and_time (h.tops_valid B hB) hxB
    obtain ⟨origsR, hlenR, horigsR, helemR, htimeR⟩ :=
      ih (fun t' ht' => hsub t' (List.mem_cons_of_mem _ ht'))
    have hfind_t := findBlossomByBase_time_le b st.tops
    refine ⟨B :: origsR, ?_, ?_, ?_, ?_⟩
    · simp only [rerootTargetsOp, TimeM.ret_bind, hfind, TimeM.ret_pure, List.length_cons]
      omega
    · simp only [List.length_cons]; omega
    · intro i hi hr ho
      cases i with
      | zero =>
        simp only [rerootTargetsOp, TimeM.ret_bind, hfind, TimeM.ret_pure, List.getElem_cons_zero]
        exact ⟨hB, hBb, hrr.1⟩
      | succ j =>
        simp only [rerootTargetsOp, TimeM.ret_bind, hfind, TimeM.ret_pure, List.length_cons] at hr
        simp only [rerootTargetsOp, TimeM.ret_bind, hfind, TimeM.ret_pure, List.getElem_cons_succ]
        exact helemR j (by simp at hi; omega) (by omega) (by simp at ho; omega)
    · simp only [rerootTargetsOp, TimeM.time_bind, hfind, TimeM.time_pure, List.length_cons,
        List.map_cons, List.sum_cons]
      have hmul : (rest.length + 1) * st.tops.length =
          rest.length * st.tops.length + st.tops.length := Nat.succ_mul _ _
      have hmul4 : 4 * (B.verts.length * B.verts.length +
            (origsR.map fun C => C.verts.length * C.verts.length).sum) =
          4 * (B.verts.length * B.verts.length) +
            4 * (origsR.map fun C => C.verts.length * C.verts.length).sum := Nat.mul_add _ _ _
      have hrr_t : (B.reroot x).time ≤ 4 * (B.verts.length * B.verts.length) := hrr.2
      omega

private theorem sum_sq_le_sq_sum (L : List ℕ) : (L.map fun x => x * x).sum ≤ L.sum * L.sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : (a + rest.sum) * (a + rest.sum) =
        a * a + 2 * (a * rest.sum) + rest.sum * rest.sum := by ring
    omega

private theorem flatMap_perm_of_elem_perm {α β : Type*} (f : α → List β) {L₁ L₂ : List α}
    (hlen : L₁.length = L₂.length)
    (h : ∀ i (h1 : i < L₁.length) (h2 : i < L₂.length), (f (L₁[i]'h1)).Perm (f (L₂[i]'h2))) :
    (L₁.flatMap f).Perm (L₂.flatMap f) := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => exact List.Perm.refl _
    | cons _ _ => simp at hlen
  | cons a r₁ ih =>
    cases L₂ with
    | nil => simp at hlen
    | cons b r₂ =>
      simp only [List.flatMap_cons]
      exact (h 0 (by simp) (by simp)).append
        (ih (by simp only [List.length_cons] at hlen; omega)
          (fun i h1 h2 => h (i + 1) (by simp; omega) (by simp; omega)))

private theorem sublist_endpoints_of_sublist_aug {α : Type*} {M₁ M₂ : List (α × α)}
    (h : M₁.Sublist M₂) : (endpoints M₁).Sublist (endpoints M₂) := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons _ _ ih => simp only [endpoints]; exact List.Sublist.cons _ (List.Sublist.cons _ ih)
  | cons_cons _ _ ih =>
    simp only [endpoints]; exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ ih)

/-! ### Correctness and complexity of `augmentOp` -/

/-- Combined correctness and `O(N²)` complexity theorem for `augmentOp`. -/
theorem augmentOp_spec_and_time {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    {st : BlossomState N} (h : BlossomInv w st)
    {u v : Fin N} {Bu Bv : Blossom N}
    (hBu : Bu ∈ st.tops) (hBv : Bv ∈ st.tops)
    (hu : u ∈ Bu.verts) (hv : v ∈ Bv.verts)
    (hBu_out : st.label Bu.base = .outer) (hBv_out : st.label Bv.base = .outer)
    (htight : dualLHS st.y st.allOddSets u v = w u v)
    (hdiff :
      let own := (computeOwner st.tops).ret
      let chu := (traceChain st own Bu.base).ret
      let chv := (traceChain st own Bv.base).ret
      ∀ (h1 : 0 < chu.length) (h2 : 0 < chv.length), chu[0]'h1 ≠ chv[0]'h2) :
    let st' := (augmentOp st u v).ret
    BlossomInv w st' ∧
    st'.unmatchedCount + 2 = st.unmatchedCount ∧
    (augmentOp st u v).time ≤ 9 * (N * N) + 12 * N := by
  set own := (computeOwner st.tops).ret with hown_def
  have hown_all : ∀ B ∈ st.tops, ∀ x ∈ B.verts, own x = B.base :=
    fun B hB x hx => computeOwner_apply h hB hx
  have hown_u : own u = Bu.base := hown_all Bu hBu u hu
  have hown_v : own v = Bv.base := hown_all Bv hBv v hv
  set chu := (traceChain st own Bu.base).ret with hchu_def
  set chv := (traceChain st own Bv.base).ret with hchv_def
  have hcu : ChainSpec w st Bu.base chu := traceChain_spec h hown_all hBu hBu_out
  have hcv : ChainSpec w st Bv.base chv := traceChain_spec h hown_all hBv hBv_out
  have hroot_ne : chu[0]'(List.length_pos_of_ne_nil hcu.nonempty) ≠
      chv[0]'(List.length_pos_of_ne_nil hcv.nonempty) :=
    hdiff (List.length_pos_of_ne_nil hcu.nonempty) (List.length_pos_of_ne_nil hcv.nonempty)
  have hdisj_ch : ∀ x, x ∈ chu → x ∉ chv := chain_disjoint_of_ne_root h hcu hcv hroot_ne
  -- Unpack chainAugPairs
  set pu := (chainAugPairs st.parent chu).ret with hpu_def
  set pv := (chainAugPairs st.parent chv).ret with hpv_def
  have hpu_s := chainAugPairs_spec hcu
  have hpv_s := chainAugPairs_spec hcv
  set augPairs := pu ++ [((Bu.base, u), (Bv.base, v))] ++ pv with haugPairs_def
  set targets := augPairs.flatMap fun p => [p.1, p.2] with htargets_def
  set augBases := targets.map Prod.fst with haugBases_def
  set newMatches := augPairs.map fun p => (p.1.2, p.2.2) with hnewMatches_def
  -- augBases is a permutation of chu ++ chv
  have haugBases_perm : augBases.Perm (chu ++ chv) := by
    have hmap_fm : ∀ (ps : List ((Fin N × Fin N) × (Fin N × Fin N))),
        (ps.flatMap fun p => [p.1, p.2]).map Prod.fst = ps.flatMap fun p => [p.1.1, p.2.1] := by
      intro ps; induction ps with
      | nil => rfl
      | cons p r ih => simp [ih]
    rw [haugBases_def, htargets_def, hmap_fm, haugPairs_def]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h1 : (pu.flatMap fun p => [p.1.1, p.2.1]) ++ [Bu.base] = chu := hpu_s.2.1
    have h2 : (pv.flatMap fun p => [p.1.1, p.2.1]) ++ [Bv.base] = chv := hpv_s.2.1
    rw [← h1, ← h2]
    have hsplit : [Bu.base, Bv.base] = [Bu.base] ++ [Bv.base] := rfl
    rw [hsplit]
    simp only [List.append_assoc]
    apply List.Perm.append_left
    apply List.Perm.append_left
    exact List.perm_append_comm
  have hch_nodup : (chu ++ chv).Nodup := by
    rw [List.nodup_append]
    exact ⟨hcu.nodup, hcv.nodup, fun x hx y hy hEq => hdisj_ch x hx (hEq ▸ hy)⟩
  have haugBases_nodup : augBases.Nodup := haugBases_perm.nodup_iff.mpr hch_nodup
  -- Target specification
  have haugPairs_spec : ∀ p ∈ augPairs,
      (∃ B1 ∈ st.tops, B1.base = p.1.1 ∧ p.1.2 ∈ B1.verts) ∧
      (∃ B2 ∈ st.tops, B2.base = p.2.1 ∧ p.2.2 ∈ B2.verts) ∧
      dualLHS st.y st.allOddSets p.1.2 p.2.2 = w p.1.2 p.2.2 := by
    intro p hp
    simp only [haugPairs_def, List.mem_append, List.mem_singleton] at hp
    rcases hp with (hpu' | rfl) | hpv'
    · exact hpu_s.2.2 p hpu'
    · exact ⟨⟨Bu, hBu, rfl, hu⟩, ⟨Bv, hBv, rfl, hv⟩, htight⟩
    · exact hpv_s.2.2 p hpv'
  have htargets_spec : ∀ t ∈ targets, ∃ B ∈ st.tops, B.base = t.1 ∧ t.2 ∈ B.verts := by
    intro t ht
    rw [htargets_def, List.mem_flatMap] at ht
    obtain ⟨p, hp, ht'⟩ := ht
    have hps := haugPairs_spec p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
    rcases ht' with rfl | rfl
    · exact hps.1
    · exact hps.2.1
  -- Unpack rerootTargetsOp, restTops, keptMatches, tops', topMatches', isMatched, lbl', st'
  set rerooted := (rerootTargetsOp targets st.tops).ret with hrerooted_def
  obtain ⟨origs, hrr_len0, horigs_len, hrr_elem, hrr_time⟩ :=
    rerootTargetsOp_spec h targets htargets_spec
  have hrr_len : rerooted.length = targets.length := hrr_len0
  set restTops := st.tops.filter fun B => !decide (B.base ∈ augBases) with hrestTops_def
  set keptMatches := st.topMatches.filter fun e =>
    !(decide (e.1 ∈ augBases) || decide (e.2 ∈ augBases)) with hkept_def
  set tops' := rerooted ++ restTops with htops'_def
  set topMatches' := newMatches ++ keptMatches with htm'_def
  set isMatched := (markMatched topMatches' (fun _ => false)).ret with hisM_def
  set lbl' := (resetLabels isMatched tops' (fun _ => .outer)).ret with hlbl'_def
  set st' := (augmentOp st u v).ret with hst'_def
  have hst'_eq : st'.y = st.y ∧ st'.tops = tops' ∧ st'.topMatches = topMatches' ∧
      st'.label = lbl' ∧ st'.parent = (fun _ => none) ∧ st'.depth = (fun _ => 0) := by
    simp only [hst'_def, augmentOp, TimeM.ret_bind, ← hown_def, hown_u, hown_v, ← hchu_def,
      ← hchv_def, ← hpu_def, ← hpv_def, ← haugPairs_def, ← htargets_def, ← haugBases_def,
      ← hnewMatches_def, ← hrerooted_def, filterOutBases_eq_filter, ← hrestTops_def,
      filterOutMatches_eq_filter, ← hkept_def, ← htops'_def, ← htm'_def, ← hisM_def,
      ← hlbl'_def, TimeM.ret_pure]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨hy', htops', htm', hlbl', hpar', hdep'⟩ := hst'_eq
  -- st.tops.Perm (origs ++ restTops)
  have horigs_map_base : origs.map Blossom.base = augBases := by
    apply List.ext_getElem (by rw [List.length_map, horigs_len, haugBases_def, List.length_map])
    intro i hi1 hi2
    have hi' : i < targets.length := by rw [haugBases_def, List.length_map] at hi2; exact hi2
    have h1 : (origs.map Blossom.base)[i]'hi1 = (origs[i]'(by omega)).base := by simp
    have h2 : augBases[i]'hi2 = (targets[i]'hi').1 := by simp [haugBases_def]
    rw [h1, h2]
    exact (hrr_elem i hi' (by omega) (by omega)).2.1
  have horigs_sub : ∀ s ∈ origs, s ∈ st.tops := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    exact (hrr_elem i (horigs_len ▸ hi) (by omega) hi).1
  have htops_perm : st.tops.Perm (origs ++ restTops) := by
    refine perm_split_by_bases h.nodup_bases (horigs_map_base ▸ haugBases_nodup) horigs_sub ?_ ?_
    · intro s hs
      rw [← horigs_map_base]; exact List.mem_map.mpr ⟨s, hs, rfl⟩
    · intro B hB hBb
      obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hBb
      have hi' : i < targets.length := by rw [haugBases_def, List.length_map] at hi; exact hi
      have ho := hrr_elem i hi' (by omega) (by omega)
      have htb : (targets[i]'hi').1 = augBases[i]'hi := by simp [haugBases_def]
      have hBEq : B = origs[i]'(by omega) :=
        h.eq_of_base_eq hB ho.1 (hEq.symm.trans (htb.symm.trans ho.2.1.symm))
      rw [hBEq]; exact List.getElem_mem (by omega)
  have hrest_mem : ∀ C ∈ restTops, C ∈ st.tops ∧ C.base ∉ augBases := by
    intro C hC
    simp only [hrestTops_def, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at hC
    exact hC
  have hrest_of_not : ∀ C ∈ st.tops, C.base ∉ augBases → C ∈ restTops := by
    intro C hC hnot
    simp only [hrestTops_def, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not]
    exact ⟨hC, hnot⟩
  -- Permutations of verts and oddSets across rerooting
  have hrr_verts_perm : (rerooted.flatMap Blossom.verts).Perm (origs.flatMap Blossom.verts) :=
    flatMap_perm_of_elem_perm Blossom.verts (by omega) (fun i h1 h2 =>
      (hrr_elem i (hrr_len ▸ h1) h1 h2).2.2.verts_perm)
  have hrr_oddSets_perm :
      (rerooted.flatMap Blossom.oddSets).Perm (origs.flatMap Blossom.oddSets) :=
    flatMap_perm_of_elem_perm Blossom.oddSets (by omega) (fun i h1 h2 =>
      (hrr_elem i (hrr_len ▸ h1) h1 h2).2.2.oddSets_perm)
  have htops'_verts_perm : (tops'.flatMap Blossom.verts).Perm (List.finRange N) := by
    rw [htops'_def, List.flatMap_append]
    have horig_p : (origs.flatMap Blossom.verts ++ restTops.flatMap Blossom.verts).Perm
        (st.tops.flatMap Blossom.verts) := by
      rw [← List.flatMap_append]
      exact htops_perm.symm.flatMap (fun _ _ => List.Perm.refl _)
    exact ((hrr_verts_perm.append (List.Perm.refl _)).trans horig_p).trans h.tops_partition
  have hallOddSets_perm : st'.allOddSets.Perm st.allOddSets := by
    rw [BlossomState.allOddSets_eq_flatMap_of_tops_eq htops', htops'_def, List.flatMap_append]
    exact (hrr_oddSets_perm.append (List.Perm.refl _)).trans (by
      rw [← List.flatMap_append]
      exact (BlossomState.allOddSets_perm_flatMap_of_tops_perm htops_perm).symm)
  have hdual_eq : ∀ x y : Fin N,
      dualLHS st'.y st'.allOddSets x y = dualLHS st.y st.allOddSets x y := by
    intro x y; rw [hy', dualLHS_perm st.y hallOddSets_perm]
  -- Matching edges in st.topMatches never cross augBases
  have hchain_tail_partner : ∀ (b0 : Fin N) (ch0 : List (Fin N)) (hc0 : ChainSpec w st b0 ch0),
      ∀ x ∈ ch0.tail, ∃ y ∈ ch0.tail, memUndir (x, y) st.topMatches := by
    intro b0 ch0 hc0 x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_tail, List.getElem_tail] at hi ⊢
    obtain ⟨m, hm⟩ := hc0.odd_len
    by_cases hpar : i % 2 = 0
    · have hi1 : i + 1 + 1 < ch0.length := by omega
      obtain ⟨_, hm'⟩ := hc0.step_even (i + 1) hi1 (by omega)
      refine ⟨ch0[i + 1 + 1]'hi1, ?_, hm'⟩
      rw [List.mem_iff_getElem]
      exact ⟨i + 1, by simp; omega, by simp⟩
    · obtain ⟨_, hm'⟩ := hc0.step_even i (by omega) (by omega)
      refine ⟨ch0[i]'(by omega), ?_, memUndir_comm.mpr hm'⟩
      rw [List.mem_iff_getElem]
      exact ⟨i - 1, by simp; omega, by simp; congr 1; omega⟩
  have haug_tail_partner : ∀ x ∈ chu.tail ++ chv.tail,
      ∃ y ∈ chu.tail ++ chv.tail, memUndir (x, y) st.topMatches := by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hxu | hxv
    · obtain ⟨y, hy, hm⟩ := hchain_tail_partner Bu.base chu hcu x hxu
      exact ⟨y, List.mem_append.mpr (Or.inl hy), hm⟩
    · obtain ⟨y, hy, hm⟩ := hchain_tail_partner Bv.base chv hcv x hxv
      exact ⟨y, List.mem_append.mpr (Or.inr hy), hm⟩
  have hroot_not_match : ∀ x ∈ augBases, x ∈ endpoints st.topMatches →
      x ∈ chu.tail ++ chv.tail := by
    intro x hx hm
    rw [haugBases_perm.mem_iff, List.mem_append] at hx
    rcases hx with hxu | hxv
    · cases hcu_c : chu with
      | nil => exact absurd hcu_c hcu.nonempty
      | cons r0 rt =>
        rw [hcu_c, List.mem_cons] at hxu
        rcases hxu with rfl | hrt
        · have := hcu.root_spec.2
          simp only [hcu_c, List.getElem_cons_zero] at this
          exact absurd hm this
        · simp [hrt]
    · cases hcv_c : chv with
      | nil => exact absurd hcv_c hcv.nonempty
      | cons r0 rt =>
        rw [hcv_c, List.mem_cons] at hxv
        rcases hxv with rfl | hrt
        · have := hcv.root_spec.2
          simp only [hcv_c, List.getElem_cons_zero] at this
          exact absurd hm this
        · simp [hrt]
  have htail_sub_aug : ∀ x ∈ chu.tail ++ chv.tail, x ∈ augBases := by
    intro x hx
    rw [haugBases_perm.mem_iff, List.mem_append]
    rw [List.mem_append] at hx
    rcases hx with hu' | hv'
    · exact Or.inl (List.mem_of_mem_tail hu')
    · exact Or.inr (List.mem_of_mem_tail hv')
  have hmatch_closed : ∀ e ∈ st.topMatches, (e.1 ∈ augBases ↔ e.2 ∈ augBases) := by
    intro e he
    constructor
    · intro h1
      have h1t := hroot_not_match e.1 h1 (mem_endpoints.mpr ⟨e, he, Or.inl rfl⟩)
      obtain ⟨y, hy, hmy⟩ := haug_tail_partner e.1 h1t
      have hme : memUndir (e.1, e.2) st.topMatches := Or.inl he
      rw [h.unique_partner hme hmy]
      exact htail_sub_aug y hy
    · intro h2
      have h2t := hroot_not_match e.2 h2 (mem_endpoints.mpr ⟨e, he, Or.inr rfl⟩)
      obtain ⟨y, hy, hmy⟩ := haug_tail_partner e.2 h2t
      have hme : memUndir (e.2, e.1) st.topMatches := Or.inr he
      rw [h.unique_partner hme hmy]
      exact htail_sub_aug y hy
  -- Endpoints of newMatches equal targets.map Prod.snd = rerooted.map Blossom.base!
  have hend_new : endpoints newMatches = rerooted.map Blossom.base := by
    have h1 : endpoints newMatches = targets.map Prod.snd := by
      rw [hnewMatches_def, htargets_def]
      generalize augPairs = L
      induction L with
      | nil => rfl
      | cons p r ih => simp [endpoints, ih]
    rw [h1]
    apply List.ext_getElem (by rw [List.length_map, List.length_map, hrr_len])
    intro i hi1 hi2
    have hi' : i < targets.length := by rw [List.length_map] at hi1; exact hi1
    rw [List.getElem_map, List.getElem_map]
    exact (hrr_elem i hi' (by omega) (by omega)).2.2.base_eq.symm
  have htops'_verts_nodup : (tops'.flatMap Blossom.verts).Nodup :=
    htops'_verts_perm.nodup_iff.mpr (List.nodup_finRange N)
  have htops'_valid : ∀ B ∈ tops', B.IsValid := by
    intro B hB
    rw [htops'_def, List.mem_append] at hB
    rcases hB with hr | hrest
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      exact (hrr_elem i (hrr_len ▸ hi) hi (by omega)).2.2.valid
    · exact h.tops_valid B (hrest_mem B hrest).1
  have htops'_bases_nodup : (tops'.map Blossom.base).Nodup := by
    have hgen : ∀ L : List (Blossom N), (∀ B ∈ L, B.IsValid) →
        (L.flatMap Blossom.verts).Nodup → (L.map Blossom.base).Nodup := by
      intro L hval hnd
      induction L with
      | nil => simp
      | cons B r ih =>
        simp only [List.flatMap_cons, List.nodup_append] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih (fun C hC => hval C (List.mem_cons_of_mem _ hC)) hnd.2.1⟩
        intro hm
        obtain ⟨C, hC, hEq⟩ := List.mem_map.mp hm
        exact hnd.2.2 B.base (hval B (by simp)).base_mem_verts C.base
          (List.mem_flatMap.mpr ⟨C, hC, (hval C (List.mem_cons_of_mem _ hC)).base_mem_verts⟩)
          hEq.symm
    exact hgen tops' htops'_valid htops'_verts_nodup
  have hmem_kept_iff : ∀ e, e ∈ keptMatches ↔
      e ∈ st.topMatches ∧ e.1 ∉ augBases ∧ e.2 ∉ augBases := by
    intro e
    simp only [hkept_def, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.or_eq_false_iff, decide_eq_false_iff_not]
  have hkept_end_sub : endpoints keptMatches ⊆ restTops.map Blossom.base := by
    intro x hx
    obtain ⟨e, he, rfl | rfl⟩ := mem_endpoints.mp hx
    · obtain ⟨he0, h1not, _⟩ := (hmem_kept_iff e).mp he
      obtain ⟨⟨B1, hB1, he1⟩, _⟩ := h.topMatches_bases e he0
      exact List.mem_map.mpr ⟨B1, hrest_of_not B1 hB1 (he1 ▸ h1not), he1.symm⟩
    · obtain ⟨he0, _, h2not⟩ := (hmem_kept_iff e).mp he
      obtain ⟨_, ⟨B2, hB2, he2⟩⟩ := h.topMatches_bases e he0
      exact List.mem_map.mpr ⟨B2, hrest_of_not B2 hB2 (he2 ▸ h2not), he2.symm⟩
  -- Label values via isMatched and resetLabels
  have hisM_eq : ∀ v : Fin N, isMatched v = decide (v ∈ endpoints topMatches') := by
    intro v
    rw [hisM_def, markMatched_apply]
    simp
  have hlbl'_at : ∀ B ∈ tops', ∀ v ∈ B.verts,
      lbl' v = if isMatched B.base then Label.free else Label.outer :=
    (resetLabels_spec isMatched tops' (fun _ => .outer) htops'_verts_nodup).2
  -- Prove BlossomInv w st'
  have hinv' : BlossomInv w st' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro B hB; rw [htops'] at hB; exact htops'_valid B hB
    · rw [htops']; exact htops'_verts_perm
    · intro x y hne; rw [hdual_eq]; exact h.dual_feas x y hne
    · intro B hB e he
      rw [hdual_eq]
      rw [htops', htops'_def, List.mem_append] at hB
      rcases hB with hr | hrest
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
        have ho := hrr_elem i (hrr_len ▸ hi) hi (by omega)
        exact h.cycle_tight (origs[i]'(by omega)) ho.1 e (ho.2.2.cycleEdges_perm.mem_iff.mp he)
      · exact h.cycle_tight B (hrest_mem B hrest).1 e he
    · -- topMatches_nodup
      rw [htm', htm'_def, endpoints_append, List.nodup_append, hend_new]
      rw [htops'_def, List.map_append, List.nodup_append] at htops'_bases_nodup
      refine ⟨htops'_bases_nodup.1,
        (sublist_endpoints_of_sublist_aug List.filter_sublist).nodup h.topMatches_nodup, ?_⟩
      intro x hx y hy hEq
      exact htops'_bases_nodup.2.2 x hx y (hkept_end_sub hy) hEq
    · -- topMatches_bases
      intro e he
      rw [htm', htm'_def, List.mem_append] at he
      rcases he with hnew | hkept
      · have he1 : e.1 ∈ rerooted.map Blossom.base := by
          rw [← hend_new]; exact mem_endpoints.mpr ⟨e, hnew, Or.inl rfl⟩
        have he2 : e.2 ∈ rerooted.map Blossom.base := by
          rw [← hend_new]; exact mem_endpoints.mpr ⟨e, hnew, Or.inr rfl⟩
        obtain ⟨B1, hB1, h1⟩ := List.mem_map.mp he1
        obtain ⟨B2, hB2, h2⟩ := List.mem_map.mp he2
        exact ⟨⟨B1, by rw [htops', htops'_def]; exact List.mem_append.mpr (Or.inl hB1), h1.symm⟩,
          ⟨B2, by rw [htops', htops'_def]; exact List.mem_append.mpr (Or.inl hB2), h2.symm⟩⟩
      · have he1 := hkept_end_sub (mem_endpoints.mpr ⟨e, hkept, Or.inl rfl⟩)
        have he2 := hkept_end_sub (mem_endpoints.mpr ⟨e, hkept, Or.inr rfl⟩)
        obtain ⟨B1, hB1, h1⟩ := List.mem_map.mp he1
        obtain ⟨B2, hB2, h2⟩ := List.mem_map.mp he2
        exact ⟨⟨B1, by rw [htops', htops'_def]; exact List.mem_append.mpr (Or.inr hB1), h1.symm⟩,
          ⟨B2, by rw [htops', htops'_def]; exact List.mem_append.mpr (Or.inr hB2), h2.symm⟩⟩
    · -- topMatches_tight
      intro e he
      rw [hdual_eq]
      rw [htm', htm'_def, List.mem_append] at he
      rcases he with hnew | hkept
      · rw [hnewMatches_def, List.mem_map] at hnew
        obtain ⟨p, hp, rfl⟩ := hnew
        exact (haugPairs_spec p hp).2.2
      · exact h.topMatches_tight e ((hmem_kept_iff e).mp hkept).1
    · -- label_uniform
      intro B hB x hx
      rw [htops'] at hB
      rw [hlbl', hlbl'_at B hB x hx, hlbl'_at B hB B.base (htops'_valid B hB).base_mem_verts]
    · -- free_spec
      intro B hB hfr
      rw [htops'] at hB
      rw [hlbl', hlbl'_at B hB B.base (htops'_valid B hB).base_mem_verts, hisM_eq] at hfr
      refine ⟨by rw [hpar'], ?_⟩
      rw [htm']
      by_contra hnot
      simp [hnot] at hfr
    · -- outer_spec
      intro B hB hout
      rw [htops'] at hB
      rw [hlbl', hlbl'_at B hB B.base (htops'_valid B hB).base_mem_verts, hisM_eq] at hout
      left
      refine ⟨by rw [hpar'], ?_, by rw [hdep']⟩
      rw [htm']
      intro hm
      simp [hm] at hout
    · -- inner_spec (vacuous!)
      intro B hB hin
      rw [htops'] at hB
      rw [hlbl', hlbl'_at B hB B.base (htops'_valid B hB).base_mem_verts] at hin
      cases hm : isMatched B.base <;> simp [hm] at hin
    · -- match_label_compat (all matched endpoints are Free!)
      intro e he
      rw [htm'] at he
      left
      have hB_end : ∀ x, x ∈ endpoints topMatches' → lbl' x = .free := by
        intro x hx
        have hx_in : x ∈ tops'.flatMap Blossom.verts :=
          htops'_verts_perm.mem_iff.mpr (List.mem_finRange x)
        obtain ⟨B, hB, hxB⟩ := List.mem_flatMap.mp hx_in
        -- Show x = B.base (since x is a base in tops')
        have hx_base : x ∈ tops'.map Blossom.base := by
          rw [htm'_def, endpoints_append, List.mem_append, hend_new] at hx
          rw [htops'_def, List.map_append, List.mem_append]
          rcases hx with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (hkept_end_sub h2)
        obtain ⟨B', hB', hB'b⟩ := List.mem_map.mp hx_base
        have hBB' : B = B' := by
          have hgen : ∀ L : List (Blossom N), (L.flatMap Blossom.verts).Nodup →
              ∀ C₁ ∈ L, ∀ C₂ ∈ L, x ∈ C₁.verts → x ∈ C₂.verts → C₁ = C₂ := by
            intro L hnd; induction L with
            | nil => intro C₁ h1; simp at h1
            | cons D r ih =>
              simp only [List.flatMap_cons, List.nodup_append] at hnd
              intro C₁ h1 C₂ h2 hx1 hx2
              rcases List.mem_cons.mp h1 with rfl | h1' <;>
                rcases List.mem_cons.mp h2 with rfl | h2'
              · rfl
              · exact False.elim (hnd.2.2 x hx1 x (List.mem_flatMap.mpr ⟨C₂, h2', hx2⟩) rfl)
              · exact False.elim (hnd.2.2 x hx2 x (List.mem_flatMap.mpr ⟨C₁, h1', hx1⟩) rfl)
              · exact ih hnd.2.1 C₁ h1' C₂ h2' hx1 hx2
          exact hgen tops' htops'_verts_nodup B hB B' hB' hxB
            (hB'b ▸ (htops'_valid B' hB').base_mem_verts)
        rw [hlbl'_at B hB x hxB, hBB', hB'b, hisM_eq]
        simp [hx]
      rw [hlbl']
      exact ⟨hB_end e.1 (mem_endpoints.mpr ⟨e, he, Or.inl rfl⟩),
        hB_end e.2 (mem_endpoints.mpr ⟨e, he, Or.inr rfl⟩)⟩
  -- unmatchedCount decreases by 2
  have hunm : st'.unmatchedCount + 2 = st.unmatchedCount := by
    have htops_len : st'.tops.length = st.tops.length := by
      rw [htops', htops'_def, List.length_append, hrr_len, htops_perm.length_eq, List.length_append,
        horigs_len]
    set remMatches := st.topMatches.filter fun e =>
      decide (e.1 ∈ augBases) || decide (e.2 ∈ augBases) with hrem_def
    have hm_split : keptMatches.length + remMatches.length = st.topMatches.length := by
      have hgen : ∀ (p : Fin N × Fin N → Bool) (M : List (Fin N × Fin N)),
          (M.filter fun e => !p e).length + (M.filter p).length = M.length := by
        intro p M; induction M with
        | nil => simp
        | cons e tl ih =>
          simp only [List.filter_cons, List.length_cons]; cases p e <;> simp <;> omega
      exact hgen _ st.topMatches
    have hrem_ep_perm : (endpoints remMatches).Perm (chu.tail ++ chv.tail) := by
      have hnd_rem : (endpoints remMatches).Nodup :=
        (sublist_endpoints_of_sublist_aug List.filter_sublist).nodup h.topMatches_nodup
      have hnd_tails : (chu.tail ++ chv.tail).Nodup := by
        rw [List.nodup_append]
        exact ⟨hcu.nodup.tail, hcv.nodup.tail, fun x hx y hy hEq =>
          hdisj_ch x (List.mem_of_mem_tail hx) (hEq ▸ List.mem_of_mem_tail hy)⟩
      rw [List.perm_ext_iff_of_nodup hnd_rem hnd_tails]
      intro x
      constructor
      · intro hx
        obtain ⟨e, he, rfl | rfl⟩ := mem_endpoints.mp hx
        · simp only [hrem_def, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at he
          have h1 : e.1 ∈ augBases := he.2.elim id (hmatch_closed e he.1).mpr
          exact hroot_not_match e.1 h1 (mem_endpoints.mpr ⟨e, he.1, Or.inl rfl⟩)
        · simp only [hrem_def, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at he
          have h2 : e.2 ∈ augBases := he.2.elim (hmatch_closed e he.1).mp id
          exact hroot_not_match e.2 h2 (mem_endpoints.mpr ⟨e, he.1, Or.inr rfl⟩)
      · intro hx
        obtain ⟨y, _, hmy⟩ := haug_tail_partner x hx
        have hxa := htail_sub_aug x hx
        rcases hmy with hm | hm
        · exact mem_endpoints.mpr ⟨(x, y), by
            simp only [hrem_def, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨hm, Or.inl hxa⟩, Or.inl rfl⟩
        · exact mem_endpoints.mpr ⟨(y, x), by
            simp only [hrem_def, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨hm, Or.inr hxa⟩, Or.inr rfl⟩
    have hrem_len : 2 * remMatches.length = (chu.length - 1) + (chv.length - 1) := by
      have := hrem_ep_perm.length_eq
      rw [length_endpoints, List.length_append, List.length_tail, List.length_tail] at this
      exact this
    have hnew_len : 2 * newMatches.length = chu.length + chv.length := by
      rw [hnewMatches_def, List.length_map, haugPairs_def, List.length_append, List.length_append,
        List.length_singleton]
      have hpu_len : 2 * pu.length + 1 = chu.length := hpu_s.1
      have hpv_len : 2 * pv.length + 1 = chv.length := hpv_s.1
      omega
    have hchu_pos : 1 ≤ chu.length := List.length_pos_of_ne_nil hcu.nonempty
    have hchv_pos : 1 ≤ chv.length := List.length_pos_of_ne_nil hcv.nonempty
    have htm'_len : st'.topMatches.length = st.topMatches.length + 1 := by
      rw [htm', htm'_def, List.length_append]
      omega
    exact BlossomState.unmatchedCount_add_two_eq htops_len htm'_len hinv'.two_mul_matches_le_tops
  -- Time bound
  have htime : (augmentOp st u v).time ≤ 9 * (N * N) + 12 * N := by
    have hchu_le : chu.length ≤ N := hcu.length_le h
    have hchv_le : chv.length ≤ N := hcv.length_le h
    have haugBases_le : augBases.length ≤ N := by
      have h1 := (haugBases_nodup.subperm (fun x hx => by
        rw [haugBases_perm.mem_iff, List.mem_append] at hx
        rcases hx with hxu | hxv
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxu
          obtain ⟨B, hB, hEq⟩ := hcu.mem_tops i hi
          exact List.mem_map.mpr ⟨B, hB, hEq⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxv
          obtain ⟨B, hB, hEq⟩ := hcv.mem_tops i hi
          exact List.mem_map.mpr ⟨B, hB, hEq⟩)).length_le
      have h2 : (st.tops.map Blossom.base).length = st.tops.length := by simp
      have h3 := h.tops_length_le
      omega
    have htargets_le : targets.length ≤ N := by
      rw [haugBases_def, List.length_map] at haugBases_le; exact haugBases_le
    have horigs_verts_le : (origs.map fun B => B.verts.length).sum ≤ N := by
      rw [← List.length_flatMap]
      have hnd : (origs.flatMap Blossom.verts).Nodup := by
        have h1 := (htops_perm.flatMap (fun _ _ => List.Perm.refl _)).nodup_iff.mp h.nodup_verts
        rw [List.flatMap_append] at h1
        exact h1.of_append_left
      have h1 := (hnd.subperm (fun x _ => List.mem_finRange x)).length_le
      rwa [List.length_finRange] at h1
    have horigs_sq_le : (origs.map fun B => B.verts.length * B.verts.length).sum ≤ N * N := by
      have hsq := sum_sq_le_sq_sum (origs.map fun B => B.verts.length)
      have hmc : ((origs.map fun B => B.verts.length).map fun x => x * x) =
          origs.map fun B => B.verts.length * B.verts.length := by rw [List.map_map]; rfl
      rw [hmc] at hsq
      exact Nat.le_trans hsq (Nat.mul_le_mul horigs_verts_le horigs_verts_le)
    simp only [augmentOp, TimeM.time_bind, ← hown_def, hown_u, hown_v, ← hchu_def, ← hchv_def,
      ← hpu_def, ← hpv_def, ← haugPairs_def, ← htargets_def, ← haugBases_def, ← hnewMatches_def,
      ← hrerooted_def, filterOutBases_eq_filter, ← hrestTops_def, filterOutMatches_eq_filter,
      ← hkept_def, ← htops'_def, ← htm'_def, ← hisM_def, TimeM.time_pure, markMatched_time]
    have ht1 := computeOwner_time_le st.tops
    have htops_v : (st.tops.flatMap Blossom.verts).length = N := by
      rw [h.tops_partition.length_eq, List.length_finRange]
    have ht2 := traceChain_time_le st own Bu.base
    have ht3 := traceChain_time_le st own Bv.base
    have ht4 := chainAugPairs_time_le st.parent chu
    have ht5 := chainAugPairs_time_le st.parent chv
    have ht6 := filterOutBases_time_le augBases st.tops
    have ht7 := filterOutMatches_time_le augBases st.topMatches
    have ht8 := resetLabels_time_le isMatched tops' (fun _ => .outer)
    have htops'_verts_len : (tops'.flatMap Blossom.verts).length = N := by
      rw [htops'_verts_perm.length_eq, List.length_finRange]
    have htops_le := h.tops_length_le
    have htops'_le : tops'.length ≤ N := by rw [← htops']; exact hinv'.tops_length_le
    have hm_le : st.topMatches.length ≤ N := by have := h.two_mul_matches_le_tops; omega
    have hm'_le : topMatches'.length ≤ N := by
      have := hinv'.two_mul_matches_le_tops; rw [htm', htops'] at this; omega
    have hm1 : targets.length * st.tops.length ≤ N * N := Nat.mul_le_mul htargets_le htops_le
    have hm2 : st.tops.length * (augBases.length + 1) ≤ N * N + N := by
      have := Nat.mul_le_mul htops_le (Nat.add_le_add_right haugBases_le 1)
      have hmul : N * (N + 1) = N * N + N := Nat.mul_succ N N
      omega
    have hm3 : st.topMatches.length * (2 * augBases.length + 1) ≤ 2 * (N * N) + N := by
      have := Nat.mul_le_mul hm_le (show 2 * augBases.length + 1 ≤ 2 * N + 1 by omega)
      have hmul : N * (2 * N + 1) = 2 * (N * N) + N := by ring
      omega
    omega
  exact ⟨hinv', hunm, htime⟩

/-- `augmentOp` preserves `BlossomInv` and decreases `st.unmatchedCount` by `2`. -/
theorem augmentOp_spec {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    {st : BlossomState N} (h : BlossomInv w st)
    {u v : Fin N} {Bu Bv : Blossom N}
    (hBu : Bu ∈ st.tops) (hBv : Bv ∈ st.tops)
    (hu : u ∈ Bu.verts) (hv : v ∈ Bv.verts)
    (hBu_out : st.label Bu.base = .outer) (hBv_out : st.label Bv.base = .outer)
    (htight : dualLHS st.y st.allOddSets u v = w u v)
    (hdiff :
      let own := (computeOwner st.tops).ret
      let chu := (traceChain st own Bu.base).ret
      let chv := (traceChain st own Bv.base).ret
      ∀ (h1 : 0 < chu.length) (h2 : 0 < chv.length), chu[0]'h1 ≠ chv[0]'h2) :
    let st' := (augmentOp st u v).ret
    BlossomInv w st' ∧ st'.unmatchedCount + 2 = st.unmatchedCount :=
  let ⟨h1, h2, _⟩ := augmentOp_spec_and_time h hBu hBv hu hv hBu_out hBv_out htight hdiff
  ⟨h1, h2⟩

/-- `augmentOp` runs in `≤ 9 * (N * N) + 12 * N` ticks. -/
theorem augmentOp_time_le {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    {st : BlossomState N} (h : BlossomInv w st)
    {u v : Fin N} {Bu Bv : Blossom N}
    (hBu : Bu ∈ st.tops) (hBv : Bv ∈ st.tops)
    (hu : u ∈ Bu.verts) (hv : v ∈ Bv.verts)
    (hBu_out : st.label Bu.base = .outer) (hBv_out : st.label Bv.base = .outer)
    (htight : dualLHS st.y st.allOddSets u v = w u v)
    (hdiff :
      let own := (computeOwner st.tops).ret
      let chu := (traceChain st own Bu.base).ret
      let chv := (traceChain st own Bv.base).ret
      ∀ (h1 : 0 < chu.length) (h2 : 0 < chv.length), chu[0]'h1 ≠ chv[0]'h2) :
    (augmentOp st u v).time ≤ 9 * (N * N) + 12 * N :=
  (augmentOp_spec_and_time h hBu hBv hu hv hBu_out hBv_out htight hdiff).2.2

end Papers.arxiv_2407_08392
