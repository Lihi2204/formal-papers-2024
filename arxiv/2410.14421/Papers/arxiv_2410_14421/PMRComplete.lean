module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish Chandramouleeswaran, Prajakta
   Nimbhorkar, Nidhi Rathi, "Fair Division in a Variable Setting", arXiv:2410.14421,
   https://arxiv.org/abs/2410.14421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14421.PMRStepEdges
import Mathlib.Data.List.GetD

/-!
# Completeness and Shared Soundness Invariant for `AndOrNCL → PMR`

This module defines the four explicit state-matching functions (`pmrEnteredFn`, `pmrLockedFn`,
`pmrRotatingFn` alongside `pmrIdleFn`), proves completeness (`nclReach_to_pmrReach`), defines
the four-state invariant `ValidPMRState`, and proves the shared edge-exclusion helper lemmas used
by `PMRSoundLocked.lean` and `PMRHardness.lean`.

## Main definitions

* `pmrChainLookup`: lookup table for locked literal vertices along a clause chain.
* `pmrEnteredFn`, `pmrLockedFn`, `pmrRotatingFn`: closed-form matchings for non-idle states.
* `ValidPMRState`: exact four-state invariant of `buildPMRInst x`.

## Main results

* `nclReach_to_pmrReach`: completeness of `buildPMRInst x` (legal NCL reachability implies `PMR`
  reachability).
* Shared edge-exclusion helpers (`no_exit_to_other_base`, `no_idle_cycle_to_last_q`,
  `no_lit_to_zero`, `lit_to_guard_forces_zero`, `no_lit_skip_edge`, `no_lit_neighbor_to_prev_q`,
  `no_lit_rot_swap`, `q_eq_last_q_forces_same`).
-/

public section

namespace Papers.arxiv_2410_14421

open Cslib.Complexity
open Cslib.Complexity.NCL

/-! ### Chain Lookup, State Functions, and Vertex Decomposition -/

/-- Recursive lookup of locked literal vertices `p_1, ..., p_j` in `pqs`. -/
@[expose] def pmrChainLookup (pqs : List (ℕ × ℕ)) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | k + 1, a =>
    if a = (pqs.getD (k + 1) (0, 0)).1 then some (pqs.getD k (0, 0)).2
    else pmrChainLookup pqs k a

/-- Base equation for `pmrChainLookup`. -/
theorem pmrChainLookup_zero (pqs : List (ℕ × ℕ)) (a : ℕ) :
    pmrChainLookup pqs 0 a = none := rfl

/-- Recursive step equation for `pmrChainLookup`. -/
theorem pmrChainLookup_succ (pqs : List (ℕ × ℕ)) (k a : ℕ) :
    pmrChainLookup pqs (k + 1) a =
      if a = (pqs.getD (k + 1) (0, 0)).1 then some (pqs.getD k (0, 0)).2
      else pmrChainLookup pqs k a := rfl

/-- `pmrChainLookup` returns `none` when `a` avoids all locked literal vertices `p_1..p_j`. -/
theorem pmrChainLookup_none_of_ne {pqs : List (ℕ × ℕ)} {j a : ℕ}
    (h : ∀ k < j, a ≠ (pqs.getD (k + 1) (0, 0)).1) :
    pmrChainLookup pqs j a = none := by
  induction j with
  | zero => rfl
  | succ k ih =>
    simp only [pmrChainLookup, ite_eq_right (h k (by omega))]
    exact ih fun t ht => h t (by omega)

/-- Exact characterization of `pmrChainLookup pqs j a = some v` under pairwise distinct `p_t`. -/
theorem pmrChainLookup_eq_some_iff {pqs : List (ℕ × ℕ)} {j a v : ℕ}
    (hInj : ∀ k1 < j, ∀ k2 < j,
      (pqs.getD (k1 + 1) (0, 0)).1 = (pqs.getD (k2 + 1) (0, 0)).1 → k1 = k2) :
    pmrChainLookup pqs j a = some v ↔
      ∃ k < j, a = (pqs.getD (k + 1) (0, 0)).1 ∧ v = (pqs.getD k (0, 0)).2 := by
  induction j with
  | zero => simp [pmrChainLookup]
  | succ k ih =>
    unfold pmrChainLookup
    by_cases hEq : a = (pqs.getD (k + 1) (0, 0)).1
    · rw [ite_eq_left hEq]
      constructor
      · intro h; injection h with hv; exact ⟨k, by omega, hEq, hv.symm⟩
      · rintro ⟨t, ht, hat, rfl⟩
        have htk : t = k := hInj t (by omega) k (by omega) (hat.symm.trans hEq)
        subst htk; rfl
    · rw [ite_eq_right hEq]
      rw [ih fun k1 h1 k2 h2 => hInj k1 (by omega) k2 (by omega)]
      constructor
      · rintro ⟨t, ht, h1, h2⟩; exact ⟨t, by omega, h1, h2⟩
      · rintro ⟨t, ht, h1, h2⟩
        have htk : t ≠ k := fun h => hEq (h ▸ h1)
        exact ⟨t, by omega, h1, h2⟩

/-- Pairwise injectivity of literal `p`-vertices in `pmrClausePQs`. -/
theorem pmrClausePQs_lit_p_inj {ne e ci : ℕ} {cl : List (ℕ × Bool)}
    (he : e < ne) (hci : ci < 16) (hclLen : cl.length ≤ 4)
    {k1 k2 : ℕ} (hk1 : k1 < cl.length) (hk2 : k2 < cl.length)
    (h : ((pmrClausePQs ne e ci cl).getD (k1 + 1) (0, 0)).1 =
      ((pmrClausePQs ne e ci cl).getD (k2 + 1) (0, 0)).1) : k1 = k2 := by
  rw [pmrClausePQs_getD_lit ne e ci cl hk1, pmrClausePQs_getD_lit ne e ci cl hk2] at h
  dsimp only at h
  have hB1 := pmrLitPos_strict_bounds (ne := ne) he hci (by omega : k1 < 4)
  have hB2 := pmrLitPos_strict_bounds (ne := ne) he hci (by omega : k2 < 4)
  obtain ⟨_, hpos⟩ := pmrBase_add_inj (by omega) (by omega) h
  exact (pmrLitPos_inj hci hci (by omega) (by omega) hpos).2.2

/-- Entered state matching function: `0` and `xe` swapped relative to `pmrIdleFn`. -/
@[expose] def pmrEnteredFn (ne : ℕ) (s : Fin ne → Bool) (e : ℕ) (he : e < ne) (a : ℕ) : ℕ :=
  if a = 0 then pmrBase ne e
  else if a = pmrExitVertex ne e (s ⟨e, he⟩) then 0
  else pmrIdleFn ne s a

/-- Locked state matching function: guard `p_0` and literals `p_1..p_j` locked for `(e, ci)`. -/
@[expose] def pmrLockedFn (ne : ℕ) (s : Fin ne → Bool) (e : ℕ) (he : e < ne)
    (ci : ℕ) (cl : List (ℕ × Bool)) (j a : ℕ) : ℕ :=
  let pqs := pmrClausePQs ne e ci cl
  if a = 0 then pmrBase ne e
  else if a = pmrExitVertex ne e (s ⟨e, he⟩) then (pqs.getD j (0, 0)).2
  else if a = pmrGuard ne e ci then 0
  else
    match pmrChainLookup pqs j a with
    | some v => v
    | none => pmrIdleFn ne s a

/-- Rotating state matching function (with `s ⟨e, he⟩ = false`): `b + pos` matched to `rot`,
`b + r` rotated for `r < pos`, unrotated for `r > pos`, all literals of `cl` locked. -/
@[expose] def pmrRotatingFn (ne : ℕ) (s : Fin ne → Bool) (e ci : ℕ)
    (cl : List (ℕ × Bool)) (pos a : ℕ) : ℕ :=
  let pqs := pmrClausePQs ne e ci cl
  let L := pmrCycleLen ne
  let b := pmrBase ne e
  if a = 0 then b
  else if a = pmrGuard ne e ci then 0
  else if a = pmrRot ne e ci then (pqs.getD cl.length (0, 0)).2
  else if b ≤ a ∧ a < b + L then
    let r := a - b
    if r < pos then b + r + 1
    else if r = pos then pmrRot ne e ci
    else a
  else
    match pmrChainLookup pqs cl.length a with
    | some v => v
    | none => pmrIdleFn ne s a

/-- Expansion lemma for `pmrEnteredFn`. -/
theorem pmrEnteredFn_eq (ne : ℕ) (s : Fin ne → Bool) (e : ℕ) (he : e < ne) (a : ℕ) :
    pmrEnteredFn ne s e he a =
      if a = 0 then pmrBase ne e
      else if a = pmrExitVertex ne e (s ⟨e, he⟩) then 0
      else pmrIdleFn ne s a := rfl

/-- Expansion lemma for `pmrLockedFn`. -/
theorem pmrLockedFn_eq (ne : ℕ) (s : Fin ne → Bool) (e : ℕ) (he : e < ne)
    (ci : ℕ) (cl : List (ℕ × Bool)) (j a : ℕ) :
    pmrLockedFn ne s e he ci cl j a =
      let pqs := pmrClausePQs ne e ci cl
      if a = 0 then pmrBase ne e
      else if a = pmrExitVertex ne e (s ⟨e, he⟩) then (pqs.getD j (0, 0)).2
      else if a = pmrGuard ne e ci then 0
      else
        match pmrChainLookup pqs j a with
        | some v => v
        | none => pmrIdleFn ne s a := rfl

/-- Expansion lemma for `pmrRotatingFn`. -/
theorem pmrRotatingFn_eq (ne : ℕ) (s : Fin ne → Bool) (e ci : ℕ)
    (cl : List (ℕ × Bool)) (pos a : ℕ) :
    pmrRotatingFn ne s e ci cl pos a =
      let pqs := pmrClausePQs ne e ci cl
      let L := pmrCycleLen ne
      let b := pmrBase ne e
      if a = 0 then b
      else if a = pmrGuard ne e ci then 0
      else if a = pmrRot ne e ci then (pqs.getD cl.length (0, 0)).2
      else if b ≤ a ∧ a < b + L then
        let r := a - b
        if r < pos then b + r + 1
        else if r = pos then pmrRot ne e ci
        else a
      else
        match pmrChainLookup pqs cl.length a with
        | some v => v
        | none => pmrIdleFn ne s a := rfl

private theorem edgeClauses_getD_props {g : AndOrGraph} (hv : g.Valid) {ne e ci : ℕ}
    (hlen : ne = g.edgeCount) (he : e < ne) (hlt : ci < (edgeClauses g e).length) :
    ci < 16 ∧ ((edgeClauses g e).getD ci []).length ≤ 4 ∧
    (((edgeClauses g e).getD ci []).map Prod.fst).Nodup ∧
    ∀ lit ∈ (edgeClauses g e).getD ci [],
      lit.1 < g.edgeCount ∧ lit.1 ≠ e ∧ nclIsLoop g lit.1 = false := by
  have hci : ci < 16 := lt_of_lt_of_le hlt (edgeClauses_length_le g e)
  have hclMem : (edgeClauses g e).getD ci [] ∈ edgeClauses g e := by
    rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
  obtain ⟨hclLen, hnd, hclProp⟩ := edgeClauses_clause_props hv (by omega) hclMem
  exact ⟨hci, hclLen, hnd, hclProp⟩

private theorem edgeClauses_lit_props {g : AndOrGraph} (hv : g.Valid) {ne e ci t : ℕ}
    (hlen : ne = g.edgeCount) (he : e < ne) (hlt : ci < (edgeClauses g e).length)
    (ht : t < ((edgeClauses g e).getD ci []).length) :
    let cl := (edgeClauses g e).getD ci []
    let lit := cl.getD t (0, false)
    ci < 16 ∧ cl.length ≤ 4 ∧
      (∀ l ∈ cl, l.1 < g.edgeCount ∧ l.1 ≠ e ∧ nclIsLoop g l.1 = false) ∧
      lit.1 < ne ∧ lit.1 ≠ e ∧
      (2 ≤ pmrLitPos e ci t ∧ pmrLitPos e ci t + 3 < pmrCycleLen ne) := by
  obtain ⟨hci, hclLen, _, hclProp⟩ := edgeClauses_getD_props hv hlen he hlt
  have hlitMem : ((edgeClauses g e).getD ci []).getD t (0, false) ∈
      (edgeClauses g e).getD ci [] := by
    rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
  have hP := hclProp _ hlitMem
  have hPosB := pmrLitPos_strict_bounds (ne := ne) he hci (by omega : t < 4)
  exact ⟨hci, hclLen, hclProp, by omega, hP.2.1, hPosB⟩

/-- Every vertex index `a < pmrNumVerts ne` lies in one of the four disjoint zones. -/
theorem pmr_vertex_cases {ne a : ℕ} (ha : a < pmrNumVerts ne) :
    a = 0 ∨
    (∃ e < ne, ∃ r < pmrCycleLen ne, a = pmrBase ne e + r) ∨
    (∃ e < ne, ∃ ci < 16, a = pmrGuard ne e ci) ∨
    (∃ e < ne, ∃ ci < 16, a = pmrRot ne e ci) := by
  by_cases ha0 : a = 0
  · exact Or.inl ha0
  · by_cases haC : a < 1 + ne * pmrCycleLen ne
    · have hL : 0 < pmrCycleLen ne := by have := pmrCycleLen_pos ne; omega
      let e := (a - 1) / pmrCycleLen ne
      let r := (a - 1) % pmrCycleLen ne
      have he : e < ne := (Nat.div_lt_iff_lt_mul hL).2 (by omega)
      have hr : r < pmrCycleLen ne := Nat.mod_lt _ hL
      refine Or.inr (Or.inl ⟨e, he, r, hr, ?_⟩)
      rw [pmrBase_eq]; dsimp only [e, r]
      have hdiv := Nat.div_add_mod (a - 1) (pmrCycleLen ne)
      have hcomm := Nat.mul_comm (pmrCycleLen ne) ((a - 1) / pmrCycleLen ne)
      omega
    · by_cases haG : a < 1 + ne * pmrCycleLen ne + 16 * ne
      · let t := a - (1 + ne * pmrCycleLen ne)
        have ht : t < 16 * ne := by omega
        refine Or.inr (Or.inr (Or.inl ⟨t / 16, by omega, t % 16, by omega, ?_⟩))
        rw [pmrGuard_eq]; omega
      · let t := a - (1 + ne * pmrCycleLen ne + 16 * ne)
        have ht : t < 16 * ne := by rw [pmrNumVerts_eq] at ha; omega
        refine Or.inr (Or.inr (Or.inr ⟨t / 16, by omega, t % 16, by omega, ?_⟩))
        rw [pmrRot_eq]; omega

/-- Injectivity of any perfect matching `m` on indices `< I.n`. -/
theorem pmr_inj {I : PMRInstance} {m : List ℕ} (hm : I.IsPerfectMatching m)
    {a b : ℕ} (ha : a < I.n) (hb : b < I.n) (hEq : m.getD a 0 = m.getD b 0) : a = b := by
  have hLen := hm.length_eq
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hEq
  have hInj := List.nodup_iff_injective_getElem.1 hm.nodup
  exact congrArg Fin.val (@hInj ⟨a, by omega⟩ ⟨b, by omega⟩ hEq)

/-- Symmetric WLOG helper for `PMRStep`: given `Active : ℕ → Prop` that cannot fail on both swap
endpoints simultaneously, we may assume `Active i`. -/
theorem wlog_active_swap {I : PMRInstance} {m m' : List ℕ} {P : Prop}
    (hStep : I.PMRStep m m') (Active : ℕ → Prop)
    (hNoBothIdle : ∀ i j, i < I.n → j < I.n → i ≠ j → ¬Active i → ¬Active j →
      (i, m.getD j 0) ∈ I.edges → (j, m.getD i 0) ∈ I.edges → False)
    (hCase : ∀ i j, i < I.n → j < I.n → i ≠ j → Active i →
      (i, m.getD j 0) ∈ I.edges → (j, m.getD i 0) ∈ I.edges →
      m'.getD i 0 = m.getD j 0 → m'.getD j 0 = m.getD i 0 →
      (∀ k < I.n, k ≠ i → k ≠ j → m'.getD k 0 = m.getD k 0) → P) : P := by
  obtain ⟨hm1, hm2, i, j, hi, hj, hij, hsw1, hsw2, hrest⟩ := hStep
  have hLen2 := hm2.length_eq
  have hei : (i, m.getD j 0) ∈ I.edges := by
    have h := hm2.2 i (by omega)
    rwa [← List.getD_eq_getElem _ 0 (by omega), hsw1] at h
  have hej : (j, m.getD i 0) ∈ I.edges := by
    have h := hm2.2 j (by omega)
    rwa [← List.getD_eq_getElem _ 0 (by omega), hsw2] at h
  by_cases hiA : Active i
  · exact hCase i j hi hj hij hiA hei hej hsw1 hsw2 hrest
  · by_cases hjA : Active j
    · exact hCase j i hj hi hij.symm hjA hej hei hsw2 hsw1
        (fun k hk hkj hki => hrest k hk hki hkj)
    · exact False.elim (hNoBothIdle i j hi hj hij hiA hjA hei hej)

/-- `ReflTransGen` inherits symmetry from `PMRStep.symm`. -/
theorem reflTransGen_pmrStep_symm {I : PMRInstance} {m1 m2 : List ℕ}
    (h : Relation.ReflTransGen I.PMRStep m1 m2) :
    Relation.ReflTransGen I.PMRStep m2 m1 := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

/-- Re-index an NCL configuration from `Fin x.graph.edgeCount` to `Fin x.initial.length`. -/
@[expose] def finOfCfg {x : AndOrNCL.Instance} (hlen : x.initial.length = x.graph.edgeCount)
    (s : Fin x.graph.edgeCount → Bool) : Fin x.initial.length → Bool :=
  fun e => s ⟨e.val, hlen ▸ e.isLt⟩

/-- `finOfCfg` is injective. -/
theorem finOfCfg_inj {x : AndOrNCL.Instance} (hlen : x.initial.length = x.graph.edgeCount)
    {s1 s2 : Fin x.graph.edgeCount → Bool} (h : finOfCfg hlen s1 = finOfCfg hlen s2) :
    s1 = s2 := by
  funext e
  have := congrFun h ⟨e.val, hlen.symm ▸ e.isLt⟩
  simpa [finOfCfg] using this

/-- `finOfCfg` commutes with `reverse`. -/
theorem finOfCfg_reverse {x : AndOrNCL.Instance}
    (hlen : x.initial.length = x.graph.edgeCount) (s : Fin x.graph.edgeCount → Bool)
    (e : ℕ) (he : e < x.initial.length) :
    finOfCfg hlen (reverse s ⟨e, hlen ▸ he⟩) = reverse (finOfCfg hlen s) ⟨e, he⟩ := by
  funext i
  unfold finOfCfg reverse
  by_cases hi : i.val = e
  · have h2 : i = ⟨e, he⟩ := Fin.ext hi
    subst h2; simp
  · have h1 : (⟨i.val, hlen ▸ i.isLt⟩ : Fin x.graph.edgeCount) ≠ ⟨e, hlen ▸ he⟩ :=
      fun h => hi (congrArg Fin.val h)
    have h2 : i ≠ ⟨e, he⟩ := fun h => hi (congrArg Fin.val h)
    simp [h1, h2]

/-- Any configuration reachable from a legal configuration is legal. -/
theorem ncl_reachable_legal {V E : Type*} [DecidableEq E] {G : ConstraintGraph V E}
    {s t : E → Bool} (hs : G.Legal s) (h : G.Reachable s t) : G.Legal t := by
  induction h with
  | refl => exact hs
  | tail _ hstep _ => exact hstep.legal_right

/-! ### Completeness: Legal NCL Reachability Implies `PMR` Reachability -/

section Completeness

variable (x : AndOrNCL.Instance)

private theorem idle_to_entered_step (s : Fin x.initial.length → Bool)
    {e : ℕ} (he : e < x.initial.length) :
    (buildPMRInst x).PMRStep
      (pmrMatchOfFn x.initial.length (pmrIdleFn x.initial.length s))
      (pmrMatchOfFn x.initial.length (pmrEnteredFn x.initial.length s e he)) := by
  have hL := pmrCycleLen_pos x.initial.length
  have hmIdle : (buildPMRInst x).IsPerfectMatching
      (pmrMatchOfFn x.initial.length (pmrIdleFn x.initial.length s)) := by
    have hEq : pmrMatchOfFn x.initial.length (pmrIdleFn x.initial.length s) =
        pmrIdleMatching x.initial.length (List.ofFn s) := by
      rw [pmrIdleMatching_eq_ofFn]
      refine pmrMatch_ext (pmrMatchOfFn_length _ _) (pmrMatchOfFn_length _ _) fun a ha => ?_
      rw [pmrMatchOfFn_getD _ _ ha, pmrMatchOfFn_getD _ _ ha]
      have hFun : (fun i : Fin x.initial.length => (List.ofFn s).getD i.val false) = s := by
        funext i; rw [List.getD_eq_getElem _ _ (by simp [i.isLt])]; simp
      rw [hFun]
    rw [hEq]
    exact pmrIdleMatching_isPerfectMatching x (List.ofFn s)
  let xe := pmrExitVertex x.initial.length e (s ⟨e, he⟩)
  have hxeLt : xe < pmrNumVerts x.initial.length := by
    dsimp only [xe]; rw [pmrExitVertex_eq]; split_ifs
    · exact pmrBase_add_lt_numVerts he (by omega)
    · simpa using pmrBase_add_lt_numVerts he (show 0 < pmrCycleLen x.initial.length by omega)
  have hxeNe0 : 0 ≠ xe := by
    dsimp only [xe]; rw [pmrExitVertex_eq, pmrBase_eq]; split_ifs <;> omega
  have hf0 : pmrIdleFn x.initial.length s 0 = 0 := pmrIdleFn_zero _ _
  have hfxe : pmrIdleFn x.initial.length s xe = pmrBase x.initial.length e := pmrIdleFn_exit s he
  refine pmrStep_of_fn_swap hmIdle (fun a ha => pmrMatchOfFn_getD _ _ ha)
    (pmrMatchOfFn_length _ _) (fun a ha => pmrMatchOfFn_getD _ _ ha)
    0 xe (by change 0 < pmrNumVerts x.initial.length; rw [pmrNumVerts_eq]; omega) hxeLt hxeNe0
    (by simp [pmrEnteredFn, hfxe])
    (by simp [pmrEnteredFn, hxeNe0.symm, xe, hf0])
    (fun k _ hk0 hkxe => by simp [pmrEnteredFn, hk0, hkxe, xe])
    ?_ ?_
  · rw [hfxe, edge_from_zero]; exact Or.inr ⟨e, he, rfl⟩
  · rw [hf0, edge_to_zero]
    refine Or.inr (Or.inl ⟨e, he, ?_⟩)
    dsimp only [xe]; rw [pmrExitVertex_eq]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem entered_to_locked0_step (s : Fin x.initial.length → Bool)
    {e ci : ℕ} (he : e < x.initial.length) (hlt : ci < (edgeClauses x.graph e).length)
    (hmEnt : (buildPMRInst x).IsPerfectMatching
      (pmrMatchOfFn x.initial.length (pmrEnteredFn x.initial.length s e he))) :
    (buildPMRInst x).PMRStep
      (pmrMatchOfFn x.initial.length (pmrEnteredFn x.initial.length s e he))
      (pmrMatchOfFn x.initial.length (pmrLockedFn x.initial.length s e he ci
        ((edgeClauses x.graph e).getD ci []) 0)) := by
  have hL := pmrCycleLen_pos x.initial.length
  have hci : ci < 16 := lt_of_lt_of_le hlt (edgeClauses_length_le x.graph e)
  let xe := pmrExitVertex x.initial.length e (s ⟨e, he⟩)
  let gV := pmrGuard x.initial.length e ci
  have hxeR : 1 ≤ xe ∧ xe < 1 + x.initial.length * pmrCycleLen x.initial.length := by
    dsimp only [xe]; rw [pmrExitVertex_eq]; split_ifs
    · exact pmrBase_add_range he (by omega)
    · simpa using pmrBase_add_range he (show 0 < pmrCycleLen x.initial.length by omega)
  have hgVR := pmrGuard_range he hci
  have hxeLt : xe < pmrNumVerts x.initial.length := by rw [pmrNumVerts_eq]; omega
  have hgVLt : gV < pmrNumVerts x.initial.length := pmrGuard_lt_numVerts he hci
  have hne : xe ≠ gV := by omega
  have hfxe : pmrEnteredFn x.initial.length s e he xe = 0 := by
    unfold pmrEnteredFn; rw [ite_eq_right (by omega), ite_eq_left rfl]
  have hfgV : pmrEnteredFn x.initial.length s e he gV = gV := by
    unfold pmrEnteredFn
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact pmrIdleFn_guard s he hci
  refine pmrStep_of_fn_swap hmEnt (fun a ha => pmrMatchOfFn_getD _ _ ha)
    (pmrMatchOfFn_length _ _) (fun a ha => pmrMatchOfFn_getD _ _ ha)
    xe gV hxeLt hgVLt hne
    (by
      unfold pmrLockedFn
      rw [ite_eq_right (by omega), ite_eq_left rfl, pmrClausePQs_getD_zero, hfgV])
    (by
      unfold pmrLockedFn
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, hfxe])
    (fun k _ hkxe hkgV => by
      unfold pmrLockedFn pmrEnteredFn
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_right hkxe, ite_eq_right hkxe,
          ite_eq_right hkgV]
        rfl)
    ?_ ?_
  · rw [hfgV, mem_buildPMRInst_edges_iff]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, ci, hlt, hci, Or.inr ?_⟩))))
    rw [mem_pmrChainEdges_iff]
    refine ⟨0, by rw [pmrClausePQs_length]; omega, Or.inr ⟨?_, ?_⟩⟩
    · dsimp only [xe]; rw [pmrExitVertex_eq]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [pmrClausePQs_getD_zero]
  · rw [hfxe, edge_to_zero]
    exact Or.inr (Or.inr ⟨e, he, ci, hlt, rfl⟩)

private theorem locked_succ_step (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount) (s : Fin x.initial.length → Bool)
    {e ci j : ℕ} (he : e < x.initial.length) (hlt : ci < (edgeClauses x.graph e).length)
    (hj : j < ((edgeClauses x.graph e).getD ci []).length)
    (hLit : let lit := ((edgeClauses x.graph e).getD ci []).getD j (0, false)
      ∃ h : lit.1 < x.initial.length, s ⟨lit.1, h⟩ = lit.2)
    (hmLock : (buildPMRInst x).IsPerfectMatching
      (pmrMatchOfFn x.initial.length (pmrLockedFn x.initial.length s e he ci
        ((edgeClauses x.graph e).getD ci []) j))) :
    (buildPMRInst x).PMRStep
      (pmrMatchOfFn x.initial.length (pmrLockedFn x.initial.length s e he ci
        ((edgeClauses x.graph e).getD ci []) j))
      (pmrMatchOfFn x.initial.length (pmrLockedFn x.initial.length s e he ci
        ((edgeClauses x.graph e).getD ci []) (j + 1))) := by
  have hL := pmrCycleLen_pos x.initial.length
  obtain ⟨hci, hclLen, _, hclProp⟩ := edgeClauses_getD_props hv hlen he hlt
  set cl := (edgeClauses x.graph e).getD ci []
  let pqs := pmrClausePQs x.initial.length e ci cl
  let xe := pmrExitVertex x.initial.length e (s ⟨e, he⟩)
  set lit := cl.getD j (0, false)
  have hlitMem : lit ∈ cl := by
    dsimp only [lit]; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  obtain ⟨hlitLt, hlitDir⟩ := hLit
  have hlitNe : lit.1 ≠ e := (hclProp _ hlitMem).2.1
  have hPosB := pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : j < 4)
  let pNext := (pqs.getD (j + 1) (0, 0)).1
  have hpNextEq : pNext = pmrBase x.initial.length lit.1 + pmrLitPos e ci j := by
    dsimp only [pNext, pqs]; rw [pmrClausePQs_getD_lit x.initial.length e ci cl hj]
  have hqNextEq : (pqs.getD (j + 1) (0, 0)).2 =
      if lit.2 then pmrBase x.initial.length lit.1 + (pmrLitPos e ci j + 1)
      else pmrBase x.initial.length lit.1 + pmrLitPos e ci j := by
    dsimp only [pqs]; rw [pmrClausePQs_getD_lit x.initial.length e ci cl hj]
    dsimp only [lit]; split_ifs <;> omega
  have hxeLt : xe < pmrNumVerts x.initial.length := by
    dsimp only [xe]; rw [pmrExitVertex_eq]; split_ifs
    · exact pmrBase_add_lt_numVerts he (by omega)
    · simpa using pmrBase_add_lt_numVerts he (show 0 < pmrCycleLen x.initial.length by omega)
  have hpNextR :=
    pmrBase_add_range hlitLt (by omega : pmrLitPos e ci j < pmrCycleLen x.initial.length)
  have hpNextLt : pNext < pmrNumVerts x.initial.length := by
    rw [hpNextEq]; exact pmrBase_add_lt_numVerts hlitLt (by omega)
  have hgVR := pmrGuard_range he hci
  have hxeNe0 : xe ≠ 0 := by
    dsimp only [xe]; rw [pmrExitVertex_eq, pmrBase_eq]; split_ifs <;> omega
  have hpNextNe0 : pNext ≠ 0 := by rw [hpNextEq]; omega
  have hpNextNeG : pNext ≠ pmrGuard x.initial.length e ci := by rw [hpNextEq]; omega
  have hne : xe ≠ pNext := by
    intro hEq
    rw [hpNextEq] at hEq
    dsimp only [xe] at hEq; rw [pmrExitVertex_eq] at hEq
    split_ifs at hEq
    · exact hlitNe (pmrBase_add_inj (by omega) (by omega) hEq).1.symm
    · have hEq' : pmrBase x.initial.length e + 0 =
          pmrBase x.initial.length lit.1 + pmrLitPos e ci j := by simpa using hEq
      exact hlitNe (pmrBase_add_inj (by omega) (by omega) hEq').1.symm
  have hLookupNone : pmrChainLookup pqs j pNext = none := by
    refine pmrChainLookup_none_of_ne fun k hk hEq => ?_
    have hkEq := pmrClausePQs_lit_p_inj he hci hclLen hj (by omega) hEq
    omega
  have hfxe : pmrLockedFn x.initial.length s e he ci cl j xe = (pqs.getD j (0, 0)).2 := by
    unfold pmrLockedFn; rw [ite_eq_right hxeNe0, ite_eq_left rfl]
  have hfpNext : pmrLockedFn x.initial.length s e he ci cl j pNext =
      (pqs.getD (j + 1) (0, 0)).2 := by
    unfold pmrLockedFn
    rw [ite_eq_right hpNextNe0, ite_eq_right hne.symm, ite_eq_right hpNextNeG]
    change (match pmrChainLookup pqs j pNext with | some v => v | none => _) = _
    rw [hLookupNone, hpNextEq, pmrIdleFn_cycle s hlitLt (by omega), hlitDir, hqNextEq]
    have hlt1 : pmrLitPos e ci j + 1 < pmrCycleLen x.initial.length := by omega
    cases hld : lit.2 <;> simp [hlt1]
  refine pmrStep_of_fn_swap hmLock (fun a ha => pmrMatchOfFn_getD _ _ ha)
    (pmrMatchOfFn_length _ _) (fun a ha => pmrMatchOfFn_getD _ _ ha)
    xe pNext hxeLt hpNextLt hne
    (by
      rw [hfpNext]; unfold pmrLockedFn
      rw [ite_eq_right hxeNe0, ite_eq_left rfl])
    (by
      rw [hfxe]; unfold pmrLockedFn
      rw [ite_eq_right hpNextNe0, ite_eq_right hne.symm, ite_eq_right hpNextNeG]
      change (match pmrChainLookup pqs (j + 1) pNext with | some v => v | none => _) = _
      rw [pmrChainLookup, ite_eq_left rfl])
    (fun k _ hkxe hkp => by
      unfold pmrLockedFn
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_right hkxe, ite_eq_right hkxe]
        by_cases hkG : k = pmrGuard x.initial.length e ci
        · rw [ite_eq_left hkG, ite_eq_left hkG]
        · rw [ite_eq_right hkG, ite_eq_right hkG]
          change (match pmrChainLookup pqs (j + 1) k with | some v => v | none => _) =
            match pmrChainLookup pqs j k with | some v => v | none => _
          have hkp' : k ≠ (pqs.getD (j + 1) (0, 0)).1 := hkp
          simp only [pmrChainLookup, ite_eq_right hkp'])
    ?_ ?_
  · rw [hfpNext, mem_buildPMRInst_edges_iff]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, ci, hlt, hci, Or.inr ?_⟩))))
    rw [mem_pmrChainEdges_iff]
    refine ⟨j + 1, by rw [pmrClausePQs_length]; change j + 1 < cl.length + 2; omega,
      Or.inr ⟨?_, rfl⟩⟩
    dsimp only [xe]; rw [pmrExitVertex_eq]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [hfxe, mem_buildPMRInst_edges_iff]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, ci, hlt, hci, Or.inr ?_⟩))))
    rw [mem_pmrChainEdges_iff]
    refine ⟨j + 1, by rw [pmrClausePQs_length]; change j + 1 < cl.length + 2; omega,
      Or.inl ⟨rfl, ?_⟩⟩
    rw [ite_eq_right (Nat.succ_ne_zero j)]; rfl

private theorem locked_to_rot0_step (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount) (s : Fin x.initial.length → Bool)
    {e ci : ℕ} (he : e < x.initial.length) (hsF : s ⟨e, he⟩ = false)
    (hlt : ci < (edgeClauses x.graph e).length)
    (hmLock : (buildPMRInst x).IsPerfectMatching
      (pmrMatchOfFn x.initial.length (pmrLockedFn x.initial.length s e he ci
        ((edgeClauses x.graph e).getD ci []) ((edgeClauses x.graph e).getD ci []).length))) :
    (buildPMRInst x).PMRStep
      (pmrMatchOfFn x.initial.length (pmrLockedFn x.initial.length s e he ci
        ((edgeClauses x.graph e).getD ci []) ((edgeClauses x.graph e).getD ci []).length))
      (pmrMatchOfFn x.initial.length (pmrRotatingFn x.initial.length s e ci
        ((edgeClauses x.graph e).getD ci []) 0)) := by
  have hL := pmrCycleLen_pos x.initial.length
  obtain ⟨hci, hclLen, _, hclProp⟩ := edgeClauses_getD_props hv hlen he hlt
  set cl := (edgeClauses x.graph e).getD ci []
  let pqs := pmrClausePQs x.initial.length e ci cl
  let b := pmrBase x.initial.length e
  let rV := pmrRot x.initial.length e ci
  have hxeEq : pmrExitVertex x.initial.length e (s ⟨e, he⟩) = b := by
    rw [pmrExitVertex_eq, hsF]; rfl
  have hbR : 1 ≤ b ∧ b < 1 + x.initial.length * pmrCycleLen x.initial.length := by
    simpa [b] using pmrBase_add_range he (show 0 < pmrCycleLen x.initial.length by omega)
  have hrVR := pmrRot_range he hci
  have hgVR := pmrGuard_range he hci
  have hLookupRot : pmrChainLookup pqs cl.length rV = none := by
    refine pmrChainLookup_none_of_ne fun k hk hEq => ?_
    have hlitMem : cl.getD k (0, false) ∈ cl := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    have hlitLt : (cl.getD k (0, false)).1 < x.initial.length := by
      have := (hclProp _ hlitMem).1; omega
    have hLR := pmrClausePQs_lit_range he hci hk hclLen hlitLt
    dsimp only at hLR; change rV = ((pmrClausePQs _ _ _ cl).getD _ _).1 at hEq; omega
  have hfb : pmrLockedFn x.initial.length s e he ci cl cl.length b =
      (pqs.getD cl.length (0, 0)).2 := by
    unfold pmrLockedFn; rw [hxeEq, ite_eq_right (by omega), ite_eq_left rfl]
  have hfrV : pmrLockedFn x.initial.length s e he ci cl cl.length rV = rV := by
    unfold pmrLockedFn
    rw [hxeEq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    change (match pmrChainLookup pqs cl.length rV with | some v => v | none => _) = _
    rw [hLookupRot]
    exact pmrIdleFn_rot s he hci
  refine pmrStep_of_fn_swap hmLock (fun a ha => pmrMatchOfFn_getD _ _ ha)
    (pmrMatchOfFn_length _ _) (fun a ha => pmrMatchOfFn_getD _ _ ha)
    b rV (by change b < pmrNumVerts x.initial.length; rw [pmrNumVerts_eq]; omega)
    (pmrRot_lt_numVerts he hci) (by omega)
    (by
      rw [hfrV]; unfold pmrRotatingFn; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (show b ≤ b ∧ b < b + pmrCycleLen x.initial.length by omega)]
      simp [b, rV])
    (by
      rw [hfb]; unfold pmrRotatingFn; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl])
    (fun k _ hkb hkrV => by
      unfold pmrRotatingFn pmrLockedFn
      rw [hxeEq]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_right hkb]
        by_cases hkG : k = pmrGuard x.initial.length e ci
        · rw [ite_eq_left hkG, ite_eq_left hkG]
        · rw [ite_eq_right hkG, ite_eq_right hkG, ite_eq_right hkrV]
          by_cases hkC : b ≤ k ∧ k < b + pmrCycleLen x.initial.length
          · rw [ite_eq_left hkC]
            have hkEq : k = pmrBase x.initial.length e + (k - b) := by omega
            have hLookupC : pmrChainLookup pqs cl.length k = none := by
              refine pmrChainLookup_none_of_ne fun t ht hEq => ?_
              have hlitMem : cl.getD t (0, false) ∈ cl := by
                rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
              have hlitNe : (cl.getD t (0, false)).1 ≠ e := (hclProp _ hlitMem).2.1
              have hPosB := pmrLitPos_strict_bounds (ne := x.initial.length) he hci
                (by omega : t < 4)
              rw [pmrClausePQs_getD_lit x.initial.length e ci cl ht] at hEq
              dsimp only at hEq; rw [hkEq] at hEq
              exact hlitNe (pmrBase_add_inj (by omega) (by omega) hEq).1.symm
            change (if k - b < 0 then _ else if k - b = 0 then _ else k) =
              match pmrChainLookup pqs cl.length k with | some v => v | none => _
            rw [hLookupC, ite_eq_right (by omega), ite_eq_right (by omega), hkEq,
              pmrIdleFn_cycle s he (by omega), hsF]
            simp
          · rw [ite_eq_right hkC])
    ?_ ?_
  · rw [hfrV, edge_to_rot x hv hlen he hci]
    exact Or.inr ⟨hlt, 0, by omega, by simp [b]⟩
  · rw [hfb, edge_from_rot x hv hlen he hci]
    exact Or.inr ⟨hlt, rfl⟩

private theorem rot_succ_step (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount) (s : Fin x.initial.length → Bool)
    {e ci pos : ℕ} (he : e < x.initial.length) (hlt : ci < (edgeClauses x.graph e).length)
    (hpos : pos + 1 < pmrCycleLen x.initial.length)
    (hmRot : (buildPMRInst x).IsPerfectMatching
      (pmrMatchOfFn x.initial.length (pmrRotatingFn x.initial.length s e ci
        ((edgeClauses x.graph e).getD ci []) pos))) :
    (buildPMRInst x).PMRStep
      (pmrMatchOfFn x.initial.length (pmrRotatingFn x.initial.length s e ci
        ((edgeClauses x.graph e).getD ci []) pos))
      (pmrMatchOfFn x.initial.length (pmrRotatingFn x.initial.length s e ci
        ((edgeClauses x.graph e).getD ci []) (pos + 1))) := by
  have hci : ci < 16 := lt_of_lt_of_le hlt (edgeClauses_length_le x.graph e)
  let cl := (edgeClauses x.graph e).getD ci []
  let b := pmrBase x.initial.length e
  let rV := pmrRot x.initial.length e ci
  let a1 := b + pos
  let a2 := b + (pos + 1)
  have ha1R := pmrBase_add_range he (by omega : pos < pmrCycleLen x.initial.length)
  have ha2R := pmrBase_add_range he hpos
  have hgVR := pmrGuard_range he hci
  have hrVR := pmrRot_range he hci
  have hfa1 : pmrRotatingFn x.initial.length s e ci cl pos a1 = rV := by
    unfold pmrRotatingFn; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    have h1 : ¬(a1 - b < pos) := by omega
    have h2 : a1 - b = pos := by omega
    rw [ite_eq_right h1, ite_eq_left h2]
  have hfa2 : pmrRotatingFn x.initial.length s e ci cl pos a2 = a2 := by
    unfold pmrRotatingFn; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    have h1 : ¬(a2 - b < pos) := by omega
    have h2 : ¬(a2 - b = pos) := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
  refine pmrStep_of_fn_swap hmRot (fun a ha => pmrMatchOfFn_getD _ _ ha)
    (pmrMatchOfFn_length _ _) (fun a ha => pmrMatchOfFn_getD _ _ ha)
    a1 a2 (pmrBase_add_lt_numVerts he (by omega)) (pmrBase_add_lt_numVerts he hpos) (by omega)
    (by
      rw [hfa2]; unfold pmrRotatingFn; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
      have h1 : a1 - b < pos + 1 := by omega
      rw [ite_eq_left h1]; omega)
    (by
      rw [hfa1]; unfold pmrRotatingFn; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega)]
      have h1 : ¬(a2 - b < pos + 1) := by omega
      have h2 : a2 - b = pos + 1 := by omega
      rw [ite_eq_right h1, ite_eq_left h2])
    (fun k _ hk1 hk2 => by
      unfold pmrRotatingFn; dsimp only
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [ite_eq_right hk0, ite_eq_right hk0]
        by_cases hkG : k = pmrGuard x.initial.length e ci
        · rw [ite_eq_left hkG, ite_eq_left hkG]
        · rw [ite_eq_right hkG, ite_eq_right hkG]
          by_cases hkR : k = rV
          · rw [ite_eq_left hkR, ite_eq_left hkR]
          · rw [ite_eq_right hkR, ite_eq_right hkR]
            by_cases hkC : b ≤ k ∧ k < b + pmrCycleLen x.initial.length
            · rw [ite_eq_left hkC, ite_eq_left hkC]
              have hr1 : k - b ≠ pos := by omega
              have hr2 : k - b ≠ pos + 1 := by omega
              split_ifs <;> omega
            · rw [ite_eq_right hkC, ite_eq_right hkC])
    ?_ ?_
  · rw [hfa2, edge_cycle_same x hv hlen he (by omega) hpos]
    exact Or.inr (by simp [hpos])
  · rw [hfa1, edge_to_rot x hv hlen he hci]
    exact Or.inr ⟨hlt, pos + 1, hpos, rfl⟩

private theorem rot_last_to_locked_step (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount) (s : Fin x.initial.length → Bool)
    {e ci : ℕ} (he : e < x.initial.length) (hsF : s ⟨e, he⟩ = false)
    (hlt : ci < (edgeClauses x.graph e).length)
    (hmRot : (buildPMRInst x).IsPerfectMatching
      (pmrMatchOfFn x.initial.length (pmrRotatingFn x.initial.length s e ci
        ((edgeClauses x.graph e).getD ci []) (pmrCycleLen x.initial.length - 1)))) :
    (buildPMRInst x).PMRStep
      (pmrMatchOfFn x.initial.length (pmrRotatingFn x.initial.length s e ci
        ((edgeClauses x.graph e).getD ci []) (pmrCycleLen x.initial.length - 1)))
      (pmrMatchOfFn x.initial.length (pmrLockedFn x.initial.length
        (reverse s ⟨e, he⟩) e he ci ((edgeClauses x.graph e).getD ci [])
        ((edgeClauses x.graph e).getD ci []).length)) := by
  have hL := pmrCycleLen_pos x.initial.length
  obtain ⟨hci, hclLen, _, hclProp⟩ := edgeClauses_getD_props hv hlen he hlt
  set cl := (edgeClauses x.graph e).getD ci []
  let pqs := pmrClausePQs x.initial.length e ci cl
  let b := pmrBase x.initial.length e
  let rV := pmrRot x.initial.length e ci
  let aLast := b + (pmrCycleLen x.initial.length - 1)
  have hRevT : reverse s ⟨e, he⟩ ⟨e, he⟩ = true := by simp [reverse, hsF]
  have hxeEq : pmrExitVertex x.initial.length e (reverse s ⟨e, he⟩ ⟨e, he⟩) = aLast := by
    rw [pmrExitVertex_eq, hRevT]; rfl
  have haLastR := pmrBase_add_range he (show pmrCycleLen x.initial.length - 1 <
    pmrCycleLen x.initial.length by omega)
  have hgVR := pmrGuard_range he hci
  have hrVR := pmrRot_range he hci
  have hLookupRot : pmrChainLookup pqs cl.length rV = none := by
    refine pmrChainLookup_none_of_ne fun k hk hEq => ?_
    have hlitMem : cl.getD k (0, false) ∈ cl := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    have hlitLt : (cl.getD k (0, false)).1 < x.initial.length := by
      have := (hclProp _ hlitMem).1; omega
    have hLR := pmrClausePQs_lit_range he hci hk hclLen hlitLt
    dsimp only at hLR; change rV = ((pmrClausePQs _ _ _ cl).getD _ _).1 at hEq; omega
  have hfaL : pmrRotatingFn x.initial.length s e ci cl (pmrCycleLen x.initial.length - 1) aLast =
      rV := by
    unfold pmrRotatingFn; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    have h1 : ¬(aLast - b < pmrCycleLen x.initial.length - 1) := by omega
    have h2 : aLast - b = pmrCycleLen x.initial.length - 1 := by omega
    rw [ite_eq_right h1, ite_eq_left h2]
  have hfrV : pmrRotatingFn x.initial.length s e ci cl (pmrCycleLen x.initial.length - 1) rV =
      (pqs.getD cl.length (0, 0)).2 := by
    unfold pmrRotatingFn; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  refine pmrStep_of_fn_swap hmRot (fun a ha => pmrMatchOfFn_getD _ _ ha)
    (pmrMatchOfFn_length _ _) (fun a ha => pmrMatchOfFn_getD _ _ ha)
    aLast rV (pmrBase_add_lt_numVerts he (by omega)) (pmrRot_lt_numVerts he hci) (by omega)
    (by
      rw [hfrV]; unfold pmrLockedFn; dsimp only
      rw [hxeEq, ite_eq_right (by omega), ite_eq_left rfl])
    (by
      rw [hfaL]; unfold pmrLockedFn; dsimp only
      rw [hxeEq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      change (match pmrChainLookup pqs cl.length rV with | some v => v | none => _) = _
      rw [hLookupRot]
      exact pmrIdleFn_rot _ he hci)
    (fun k hk hkL hkrV => by
      unfold pmrLockedFn pmrRotatingFn; dsimp only
      rw [hxeEq]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_right hkL]
        by_cases hkG : k = pmrGuard x.initial.length e ci
        · rw [ite_eq_left hkG, ite_eq_left hkG]
        · rw [ite_eq_right hkG, ite_eq_right hkG, ite_eq_right hkrV]
          by_cases hkC : b ≤ k ∧ k < b + pmrCycleLen x.initial.length
          · rw [ite_eq_left hkC]
            have hkEq : k = pmrBase x.initial.length e + (k - b) := by omega
            have hLookupC : pmrChainLookup pqs cl.length k = none := by
              refine pmrChainLookup_none_of_ne fun t ht hEq => ?_
              have hlitMem : cl.getD t (0, false) ∈ cl := by
                rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
              have hlitNe : (cl.getD t (0, false)).1 ≠ e := (hclProp _ hlitMem).2.1
              have hPosB := pmrLitPos_strict_bounds (ne := x.initial.length) he hci
                (by omega : t < 4)
              rw [pmrClausePQs_getD_lit x.initial.length e ci cl ht] at hEq
              dsimp only at hEq; rw [hkEq] at hEq
              exact hlitNe (pmrBase_add_inj (by omega) (by omega) hEq).1.symm
            change (match pmrChainLookup pqs cl.length k with | some v => v | none => _) =
              if k - b < pmrCycleLen x.initial.length - 1 then _ else _
            rw [hLookupC, ite_eq_left (by omega), hkEq, pmrIdleFn_cycle _ he (by omega), hRevT]
            have hlt1 : k - b + 1 < pmrCycleLen x.initial.length := by omega
            simp only [↓reduceIte, hlt1]; omega
          · rw [ite_eq_right hkC]
            cases hLook : pmrChainLookup pqs cl.length k with
            | some v => rfl
            | none =>
              rcases pmr_vertex_cases hk with rfl | ⟨ek, hek, rk, hrk, rfl⟩ |
                  ⟨ek, hek, cik, hcik, rfl⟩ | ⟨ek, hek, cik, hcik, rfl⟩
              · exact absurd rfl hk0
              · have hekNe : (⟨ek, hek⟩ : Fin x.initial.length) ≠ ⟨e, he⟩ := by
                  intro hEq
                  have heEq : ek = e := congrArg Fin.val hEq
                  subst heEq
                  exact hkC ⟨by omega, by omega⟩
                rw [pmrIdleFn_cycle _ hek hrk, pmrIdleFn_cycle _ hek hrk]
                simp [reverse, Function.update_of_ne hekNe]
              · rw [pmrIdleFn_guard _ hek hcik, pmrIdleFn_guard _ hek hcik]
              · rw [pmrIdleFn_rot _ hek hcik, pmrIdleFn_rot _ hek hcik])
    ?_ ?_
  · rw [hfrV, mem_buildPMRInst_edges_iff]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, ci, hlt, hci, Or.inr ?_⟩))))
    rw [mem_pmrChainEdges_iff]
    refine ⟨cl.length, by rw [pmrClausePQs_length]; change cl.length < cl.length + 2; omega,
      Or.inr ⟨Or.inr rfl, rfl⟩⟩
  · rw [hfaL, edge_from_rot x hv hlen he hci]; exact Or.inl rfl

/-- Forward single-edge reversal simulation when `s e = false`: from `idle s` to
`idle (reverse s e)` via a satisfied clause `ci`. -/
private theorem nclStep_false_to_pmrReach (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    {s : Fin x.graph.edgeCount → Bool} (hLegS : x.graph.graph.Legal s)
    {e : ℕ} (he : e < x.initial.length) (hsF : s ⟨e, hlen ▸ he⟩ = false)
    (hLegR : x.graph.graph.Legal (reverse s ⟨e, hlen ▸ he⟩)) :
    Relation.ReflTransGen (buildPMRInst x).PMRStep
      (pmrMatchOfFn x.initial.length (pmrIdleFn x.initial.length (finOfCfg hlen s)))
      (pmrMatchOfFn x.initial.length
        (pmrIdleFn x.initial.length (finOfCfg hlen (reverse s ⟨e, hlen ▸ he⟩)))) := by
  have hL := pmrCycleLen_pos x.initial.length
  obtain ⟨cl, hclMem, hclSat⟩ := (edgeClauses_iff hv hLegS ⟨e, hlen ▸ he⟩).1 hLegR
  obtain ⟨ci, hciLt, hclEq⟩ := List.mem_iff_getElem.1 hclMem
  have hclGetD : (edgeClauses x.graph e).getD ci [] = cl := by
    rw [List.getD_eq_getElem _ _ hciLt, hclEq]
  let sf := finOfCfg hlen s
  let sf' := finOfCfg hlen (reverse s ⟨e, hlen ▸ he⟩)
  have hsf' : sf' = reverse sf ⟨e, he⟩ := finOfCfg_reverse hlen s e he
  have hsfF : sf ⟨e, he⟩ = false := hsF
  have hSatF : ∀ k < ((edgeClauses x.graph e).getD ci []).length,
      let lit := ((edgeClauses x.graph e).getD ci []).getD k (0, false)
      ∃ h : lit.1 < x.initial.length, sf ⟨lit.1, h⟩ = lit.2 := by
    intro k hk
    have hmem : ((edgeClauses x.graph e).getD ci []).getD k (0, false) ∈ cl := by
      rw [← hclGetD, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    obtain ⟨hC, hEq⟩ := hclSat _ hmem
    exact ⟨by omega, hEq⟩
  have hSatR : ∀ k < ((edgeClauses x.graph e).getD ci []).length,
      let lit := ((edgeClauses x.graph e).getD ci []).getD k (0, false)
      ∃ h : lit.1 < x.initial.length, reverse sf ⟨e, he⟩ ⟨lit.1, h⟩ = lit.2 := by
    intro k hk
    obtain ⟨hC, hEq⟩ := hSatF k hk
    have hmem : ((edgeClauses x.graph e).getD ci []).getD k (0, false) ∈ cl := by
      rw [← hclGetD, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    have hneE : (((edgeClauses x.graph e).getD ci []).getD k (0, false)).1 ≠ e :=
      (edgeClauses_clause_props hv (by omega) hclMem).2.2 _ hmem |>.2.1
    refine ⟨hC, ?_⟩
    have hneF : (⟨_, hC⟩ : Fin x.initial.length) ≠ ⟨e, he⟩ := fun h => hneE (congrArg Fin.val h)
    unfold reverse; rw [Function.update_of_ne hneF]; exact hEq
  have hLockChain (t : Fin x.initial.length → Bool)
      (hSatT : ∀ k < ((edgeClauses x.graph e).getD ci []).length,
        let lit := ((edgeClauses x.graph e).getD ci []).getD k (0, false)
        ∃ h : lit.1 < x.initial.length, t ⟨lit.1, h⟩ = lit.2) :
      ∀ j ≤ ((edgeClauses x.graph e).getD ci []).length,
        Relation.ReflTransGen (buildPMRInst x).PMRStep
          (pmrMatchOfFn x.initial.length (pmrIdleFn x.initial.length t))
          (pmrMatchOfFn x.initial.length (pmrLockedFn x.initial.length t e he ci
            ((edgeClauses x.graph e).getD ci []) j)) := by
    intro j hj
    induction j with
    | zero =>
      have hs1 := idle_to_entered_step x t he
      have hs2 := entered_to_locked0_step x t he hciLt hs1.2.1
      exact Relation.ReflTransGen.head hs1 (Relation.ReflTransGen.single hs2)
    | succ k ih =>
      have hPrev := ih (by omega)
      have hmK : (buildPMRInst x).IsPerfectMatching
          (pmrMatchOfFn x.initial.length (pmrLockedFn x.initial.length t e he ci
            ((edgeClauses x.graph e).getD ci []) k)) := by
        rcases Relation.ReflTransGen.cases_tail hPrev with hEq | ⟨_, _, hstep⟩
        · have hs1 := idle_to_entered_step x t he; rw [hEq]; exact hs1.1
        · exact hstep.2.1
      exact hPrev.tail (locked_succ_step x hv hlen t he hciLt (by omega) (hSatT k (by omega)) hmK)
  have hP1 := hLockChain sf hSatF _ le_rfl
  have hmLockF : (buildPMRInst x).IsPerfectMatching
      (pmrMatchOfFn x.initial.length (pmrLockedFn x.initial.length sf e he ci
        ((edgeClauses x.graph e).getD ci []) ((edgeClauses x.graph e).getD ci []).length)) := by
    rcases Relation.ReflTransGen.cases_tail hP1 with hEq | ⟨_, _, hstep⟩
    · have hs1 := idle_to_entered_step x sf he; rw [hEq]; exact hs1.1
    · exact hstep.2.1
  have hStepRot0 := locked_to_rot0_step x hv hlen sf he hsfF hciLt hmLockF
  have hRotChain : ∀ pos < pmrCycleLen x.initial.length,
      Relation.ReflTransGen (buildPMRInst x).PMRStep
        (pmrMatchOfFn x.initial.length (pmrRotatingFn x.initial.length sf e ci
          ((edgeClauses x.graph e).getD ci []) 0))
        (pmrMatchOfFn x.initial.length (pmrRotatingFn x.initial.length sf e ci
          ((edgeClauses x.graph e).getD ci []) pos)) := by
    intro pos hpos
    induction pos with
    | zero => exact .refl
    | succ p ih =>
      have hPrev := ih (by omega)
      have hmP : (buildPMRInst x).IsPerfectMatching
          (pmrMatchOfFn x.initial.length (pmrRotatingFn x.initial.length sf e ci
            ((edgeClauses x.graph e).getD ci []) p)) := by
        rcases Relation.ReflTransGen.cases_tail hPrev with hEq | ⟨_, _, hstep⟩
        · rw [hEq]; exact hStepRot0.2.1
        · exact hstep.2.1
      exact hPrev.tail (rot_succ_step x hv hlen sf he hciLt hpos hmP)
  have hP3 := hRotChain (pmrCycleLen x.initial.length - 1) (by omega)
  have hmRotL : (buildPMRInst x).IsPerfectMatching
      (pmrMatchOfFn x.initial.length (pmrRotatingFn x.initial.length sf e ci
        ((edgeClauses x.graph e).getD ci []) (pmrCycleLen x.initial.length - 1))) := by
    rcases Relation.ReflTransGen.cases_tail hP3 with hEq | ⟨_, _, hstep⟩
    · rw [hEq]; exact hStepRot0.2.1
    · exact hstep.2.1
  have hStepUnlock := rot_last_to_locked_step x hv hlen sf he hsfF hciLt hmRotL
  have hP5 := reflTransGen_pmrStep_symm (hLockChain (reverse sf ⟨e, he⟩) hSatR _ le_rfl)
  rw [show finOfCfg hlen (reverse s ⟨e, hlen ▸ he⟩) = reverse sf ⟨e, he⟩ from hsf']
  exact ((hP1.tail hStepRot0).trans hP3).tail hStepUnlock |>.trans hP5

/-- Single NCL step simulates via a sequence of 4-cycle flips in `buildPMRInst x`. -/
theorem nclStep_to_pmrReach (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    {s t : Fin x.graph.edgeCount → Bool} (hStep : x.graph.graph.Step s t) :
    Relation.ReflTransGen (buildPMRInst x).PMRStep
      (pmrMatchOfFn x.initial.length (pmrIdleFn x.initial.length (finOfCfg hlen s)))
      (pmrMatchOfFn x.initial.length (pmrIdleFn x.initial.length (finOfCfg hlen t))) := by
  obtain ⟨hLegS, hLegT, e, rfl⟩ := hStep
  have he : e.val < x.initial.length := by omega
  have hFinEq : (⟨e.val, by omega⟩ : Fin x.graph.edgeCount) = e := Fin.ext rfl
  cases hs : s e
  · rw [← hFinEq] at hs hLegT ⊢
    exact nclStep_false_to_pmrReach x hv hlen hLegS he hs hLegT
  · have hRevF : reverse s e e = false := by simp [reverse, hs]
    have hRevRev : reverse (reverse s e) e = s := by
      funext i; by_cases hi : i = e <;> simp [reverse, hi]
    rw [← hFinEq] at hRevF
    have hLegRR : x.graph.graph.Legal (reverse (reverse s e) ⟨e.val, by omega⟩) := by
      rw [hFinEq, hRevRev]; exact hLegS
    have hBack := nclStep_false_to_pmrReach x hv hlen hLegT he hRevF hLegRR
    rw [hFinEq, hRevRev] at hBack
    exact reflTransGen_pmrStep_symm hBack

/-- **Completeness**: legal NCL reachability implies `PMRStep` reachability in `buildPMRInst x`. -/
theorem nclReach_to_pmrReach (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    {s t : Fin x.graph.edgeCount → Bool} (hReach : x.graph.graph.Reachable s t) :
    Relation.ReflTransGen (buildPMRInst x).PMRStep
      (pmrMatchOfFn x.initial.length (pmrIdleFn x.initial.length (finOfCfg hlen s)))
      (pmrMatchOfFn x.initial.length (pmrIdleFn x.initial.length (finOfCfg hlen t))) := by
  induction hReach with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans (nclStep_to_pmrReach x hv hlen hstep)

end Completeness

/-! ### Four-State Invariant and Shared Soundness Exclusion Helpers -/

/-- Exact four-state invariant characterizing every matching reachable from `pmrIdleMatching` in
`buildPMRInst x`. -/
inductive ValidPMRState (x : AndOrNCL.Instance)
    (hlen : x.initial.length = x.graph.edgeCount) : List ℕ → Prop
  | idle (s : Fin x.graph.edgeCount → Bool)
      (hReach : x.graph.graph.Reachable (x.graph.config x.initial) s)
      (m : List ℕ) (hLen : m.length = pmrNumVerts x.initial.length)
      (hEq : ∀ a < pmrNumVerts x.initial.length,
        m.getD a 0 = pmrIdleFn x.initial.length (finOfCfg hlen s) a) :
      ValidPMRState x hlen m
  | entered (s : Fin x.graph.edgeCount → Bool)
      (hReach : x.graph.graph.Reachable (x.graph.config x.initial) s)
      (e : ℕ) (he : e < x.initial.length)
      (m : List ℕ) (hLen : m.length = pmrNumVerts x.initial.length)
      (hEq : ∀ a < pmrNumVerts x.initial.length,
        m.getD a 0 = pmrEnteredFn x.initial.length (finOfCfg hlen s) e he a) :
      ValidPMRState x hlen m
  | locked (s : Fin x.graph.edgeCount → Bool)
      (hReach : x.graph.graph.Reachable (x.graph.config x.initial) s)
      (e : ℕ) (he : e < x.initial.length)
      (ci : ℕ) (hlt : ci < (edgeClauses x.graph e).length)
      (j : ℕ) (hj : j ≤ ((edgeClauses x.graph e).getD ci []).length)
      (hSat : ∀ k < j,
        let lit := ((edgeClauses x.graph e).getD ci []).getD k (0, false)
        ∃ h : lit.1 < x.graph.edgeCount, s ⟨lit.1, h⟩ = lit.2)
      (m : List ℕ) (hLen : m.length = pmrNumVerts x.initial.length)
      (hEq : ∀ a < pmrNumVerts x.initial.length,
        m.getD a 0 = pmrLockedFn x.initial.length (finOfCfg hlen s) e he ci
          ((edgeClauses x.graph e).getD ci []) j a) :
      ValidPMRState x hlen m
  | rotating (s : Fin x.graph.edgeCount → Bool)
      (hReach : x.graph.graph.Reachable (x.graph.config x.initial) s)
      (e : ℕ) (he : e < x.initial.length)
      (hsF : s ⟨e, hlen ▸ he⟩ = false)
      (ci : ℕ) (hlt : ci < (edgeClauses x.graph e).length)
      (pos : ℕ) (hpos : pos < pmrCycleLen x.initial.length)
      (hSat : ∀ k < ((edgeClauses x.graph e).getD ci []).length,
        let lit := ((edgeClauses x.graph e).getD ci []).getD k (0, false)
        ∃ h : lit.1 < x.graph.edgeCount, s ⟨lit.1, h⟩ = lit.2)
      (m : List ℕ) (hLen : m.length = pmrNumVerts x.initial.length)
      (hEq : ∀ a < pmrNumVerts x.initial.length,
        m.getD a 0 = pmrRotatingFn x.initial.length (finOfCfg hlen s) e ci
          ((edgeClauses x.graph e).getD ci []) pos a) :
      ValidPMRState x hlen m

/-- Pointwise agreement helper after swapping `i` and `j`. -/
theorem swap_eq_fn {N i j : ℕ} {m m' : List ℕ} {f g : ℕ → ℕ}
    (hm : ∀ a < N, m.getD a 0 = f a)
    (hsw1 : m'.getD i 0 = m.getD j 0) (hsw2 : m'.getD j 0 = m.getD i 0)
    (hrest : ∀ k < N, k ≠ i → k ≠ j → m'.getD k 0 = m.getD k 0)
    (hi : i < N) (hj : j < N)
    (hgi : g i = f j) (hgj : g j = f i)
    (hgrest : ∀ k < N, k ≠ i → k ≠ j → g k = f k) :
    ∀ a < N, m'.getD a 0 = g a := by
  intro a ha
  by_cases hai : a = i
  · subst hai; rw [hsw1, hm j hj, hgi]
  · by_cases haj : a = j
    · subst haj; rw [hsw2, hm i hi, hgj]
    · rw [hrest a ha hai haj, hm a ha, hgrest a ha hai haj]

/-- Two distinct cycle vertices both agreeing with `pmrIdleFn` cannot swap. -/
theorem no_both_idle_cycle {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount) (s : Fin x.initial.length → Bool)
    {m : List ℕ} {i j : ℕ} (hij : i ≠ j)
    (hi : ∃ ea < x.initial.length, ∃ ra < pmrCycleLen x.initial.length,
      i = pmrBase x.initial.length ea + ra ∧ m.getD i 0 = pmrIdleFn x.initial.length s i)
    (hj : ∃ eb < x.initial.length, ∃ rb < pmrCycleLen x.initial.length,
      j = pmrBase x.initial.length eb + rb ∧ m.getD j 0 = pmrIdleFn x.initial.length s j)
    (he1 : (i, m.getD j 0) ∈ (buildPMRInst x).edges)
    (he2 : (j, m.getD i 0) ∈ (buildPMRInst x).edges) : False := by
  obtain ⟨ea, hea, ra, hra, rfl, hmi⟩ := hi
  obtain ⟨eb, heb, rb, hrb, rfl, hmj⟩ := hj
  rw [hmj] at he1; rw [hmi] at he2
  exact no_idle_cycle_swap x hv hlen s hea heb hra hrb hij he1 he2

/-- Any swap involving an idle rotator `pmrRot ne e' ci'` forces `ci' < len`, `j ∈ C_{e'}`, and
`m[j] = q'_{last}`. -/
theorem idle_rot_swap_spec {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    {m : List ℕ} {e' ci' j : ℕ} (he' : e' < x.initial.length) (hci' : ci' < 16)
    (hne : pmrRot x.initial.length e' ci' ≠ j)
    (hmr : m.getD (pmrRot x.initial.length e' ci') 0 = pmrRot x.initial.length e' ci')
    (hmjNe : m.getD j 0 ≠ pmrRot x.initial.length e' ci')
    (he1 : (pmrRot x.initial.length e' ci', m.getD j 0) ∈ (buildPMRInst x).edges)
    (he2 : (j, m.getD (pmrRot x.initial.length e' ci') 0) ∈ (buildPMRInst x).edges) :
    ci' < (edgeClauses x.graph e').length ∧
      (∃ r' < pmrCycleLen x.initial.length, j = pmrBase x.initial.length e' + r') ∧
      m.getD j 0 = ((pmrClausePQs x.initial.length e' ci'
        ((edgeClauses x.graph e').getD ci' [])).getD
        ((edgeClauses x.graph e').getD ci' []).length (0, 0)).2 := by
  rw [edge_from_rot x hv hlen he' hci'] at he1
  rcases he1 with hEq | ⟨hlt', hmj⟩
  · exact absurd hEq hmjNe
  · rw [hmr, edge_to_rot x hv hlen he' hci'] at he2
    rcases he2 with hEq | ⟨_, r', hr', rfl⟩
    · exact absurd hEq.symm hne
    · exact ⟨hlt', ⟨r', hr', rfl⟩, hmj⟩

/-- Shared exclusion 1: no exit vertex of cycle `C_{e'}` connects to `pmrBase ne e` for `e' ≠ e`. -/
theorem no_exit_to_other_base {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    {e e' : ℕ} (he : e < x.initial.length) (he' : e' < x.initial.length) (hne : e' ≠ e)
    (dir : Bool)
    (hEdge : (pmrExitVertex x.initial.length e' dir, pmrBase x.initial.length e) ∈
      (buildPMRInst x).edges) : False := by
  have hL := pmrCycleLen_pos x.initial.length
  have hOff : ∃ rx < pmrCycleLen x.initial.length,
      pmrExitVertex x.initial.length e' dir = pmrBase x.initial.length e' + rx := by
    rw [pmrExitVertex_eq]; split_ifs
    · exact ⟨pmrCycleLen x.initial.length - 1, by omega, rfl⟩
    · exact ⟨0, by omega, by simp⟩
  obtain ⟨rx, hrx, hEq⟩ := hOff
  have hE' : (pmrBase x.initial.length e' + rx, pmrBase x.initial.length e + 0) ∈
      (buildPMRInst x).edges := by simpa [← hEq] using hEdge
  rw [edge_cycle_cycle x hv hlen he' he hrx (by omega)] at hE'
  rcases hE' with ⟨h, _⟩ | ⟨_, ⟨ci1, hlt1, k1, hk1, _, _, h0Eq⟩ |
      ⟨e1, he1L, ci1, hlt1, k1, hk1, _, _, _, h0Eq⟩⟩
  · exact hne h
  · have hci1 : ci1 < 16 := lt_of_lt_of_le hlt1 (edgeClauses_length_le x.graph e')
    have hclLen : ((edgeClauses x.graph e').getD ci1 []).length ≤ 4 := by
      have hmem : (edgeClauses x.graph e').getD ci1 [] ∈ edgeClauses x.graph e' := by
        rw [List.getD_eq_getElem _ _ hlt1]; exact List.getElem_mem hlt1
      exact (edgeClauses_clause_props hv (by omega) hmem).1
    have hB := pmrLitPos_strict_bounds (ne := x.initial.length) he' hci1 (by omega : k1 < 4)
    omega
  · have hci1 : ci1 < 16 := lt_of_lt_of_le hlt1 (edgeClauses_length_le x.graph e1)
    have hclLen : ((edgeClauses x.graph e1).getD ci1 []).length ≤ 4 := by
      have hmem : (edgeClauses x.graph e1).getD ci1 [] ∈ edgeClauses x.graph e1 := by
        rw [List.getD_eq_getElem _ _ hlt1]; exact List.getElem_mem hlt1
      exact (edgeClauses_clause_props hv (by omega) hmem).1
    have hB := pmrLitPos_strict_bounds (ne := x.initial.length) he1L hci1 (by omega : k1 < 4)
    omega

/-- Shared exclusion 2: an idle cycle vertex in `C_{ei}` cannot match `q_{cli.length}` of
`(ei, cii)`. -/
theorem no_idle_cycle_to_last_q {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount) (s : Fin x.initial.length → Bool)
    {ei cii rj : ℕ} (hei : ei < x.initial.length) (hlt : cii < (edgeClauses x.graph ei).length)
    (hrj : rj < pmrCycleLen x.initial.length)
    (hEq : pmrIdleFn x.initial.length s (pmrBase x.initial.length ei + rj) =
      ((pmrClausePQs x.initial.length ei cii ((edgeClauses x.graph ei).getD cii [])).getD
        ((edgeClauses x.graph ei).getD cii []).length (0, 0)).2) : False := by
  have hL := pmrCycleLen_pos x.initial.length
  have hcii : cii < 16 := lt_of_lt_of_le hlt (edgeClauses_length_le x.graph ei)
  let cl := (edgeClauses x.graph ei).getD cii []
  have hclMem : cl ∈ edgeClauses x.graph ei := by
    dsimp only [cl]; rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
  obtain ⟨hclLen, _, hclProp⟩ := edgeClauses_clause_props hv (by omega) hclMem
  rw [pmrIdleFn_cycle s hei hrj] at hEq
  cases hclL : cl.length with
  | zero =>
    change _ = ((pmrClausePQs _ _ _ cl).getD cl.length _).2 at hEq
    rw [hclL, pmrClausePQs_getD_zero] at hEq
    have hG := pmrGuard_range hei hcii
    have hR := pmrBase_add_range hei (show (if s ⟨ei, hei⟩ then
      if rj + 1 < pmrCycleLen x.initial.length then rj + 1 else 0 else rj) <
      pmrCycleLen x.initial.length by split_ifs <;> omega)
    split_ifs at hEq hR <;> omega
  | succ k =>
    change _ = ((pmrClausePQs _ _ _ cl).getD cl.length _).2 at hEq
    rw [hclL, pmrClausePQs_getD_lit x.initial.length ei cii cl (by omega)] at hEq
    dsimp only at hEq
    have hlitMem : cl.getD k (0, false) ∈ cl := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    have hlitNe : (cl.getD k (0, false)).1 ≠ ei := (hclProp _ hlitMem).2.1
    have hPosB := pmrLitPos_strict_bounds (ne := x.initial.length) hei hcii (by omega : k < 4)
    have hEqC : pmrBase x.initial.length ei +
        (if s ⟨ei, hei⟩ then
          if rj + 1 < pmrCycleLen x.initial.length then rj + 1 else 0 else rj) =
        pmrBase x.initial.length (cl.getD k (0, false)).1 +
        (pmrLitPos ei cii k + if (cl.getD k (0, false)).2 then 1 else 0) := by
      split_ifs at hEq ⊢ <;> omega
    exact hlitNe (pmrBase_add_inj (by split_ifs <;> omega)
      (by split_ifs <;> omega) hEqC).1.symm

/-- Shared exclusion 3: no literal `p_{t+1}` connects to `0`. -/
theorem no_lit_to_zero {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    {e ci t : ℕ} (he : e < x.initial.length) (hlt : ci < (edgeClauses x.graph e).length)
    (ht : t < ((edgeClauses x.graph e).getD ci []).length)
    (hEdge : (((pmrClausePQs x.initial.length e ci ((edgeClauses x.graph e).getD ci [])).getD
      (t + 1) (0, 0)).1, 0) ∈ (buildPMRInst x).edges) : False := by
  have hL := pmrCycleLen_pos x.initial.length
  obtain ⟨_, _, _, hlitLt, _, hPosB⟩ := edgeClauses_lit_props hv hlen he hlt ht
  set cl := (edgeClauses x.graph e).getD ci []
  have hpR :=
    pmrBase_add_range hlitLt (by omega : pmrLitPos e ci t < pmrCycleLen x.initial.length)
  rw [pmrClausePQs_getD_lit x.initial.length e ci cl ht, edge_to_zero] at hEdge
  dsimp only at hEdge
  rcases hEdge with h | ⟨e', he', h | h⟩ | ⟨e', he', ci', hlt', h⟩
  · omega
  · have := (pmrBase_add_inj (by omega) (by omega) (h.trans (Nat.add_zero _).symm)).2; omega
  · have := (pmrBase_add_inj (by omega) (by omega) h).2; omega
  · have hci' : ci' < 16 := lt_of_lt_of_le hlt' (edgeClauses_length_le x.graph e')
    have := pmrGuard_range he' hci'; omega

/-- Shared exclusion 4: `(p_{t+1}, pmrGuard eb cib) ∈ edges` forces `eb = e ∧ cib = ci ∧ t = 0`. -/
theorem lit_to_guard_forces_zero {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    {e ci t eb cib : ℕ} (he : e < x.initial.length) (hlt : ci < (edgeClauses x.graph e).length)
    (ht : t < ((edgeClauses x.graph e).getD ci []).length)
    (heb : eb < x.initial.length) (hcib : cib < 16)
    (hEdge : (((pmrClausePQs x.initial.length e ci ((edgeClauses x.graph e).getD ci [])).getD
      (t + 1) (0, 0)).1, pmrGuard x.initial.length eb cib) ∈ (buildPMRInst x).edges) :
    eb = e ∧ cib = ci ∧ t = 0 := by
  have hL := pmrCycleLen_pos x.initial.length
  obtain ⟨hci, hclLen, _, hlitLt, _, hPosB⟩ := edgeClauses_lit_props hv hlen he hlt ht
  set cl := (edgeClauses x.graph e).getD ci []
  have hpR :=
    pmrBase_add_range hlitLt (by omega : pmrLitPos e ci t < pmrCycleLen x.initial.length)
  have hGR' := pmrGuard_range heb hcib
  have hToG := edge_to_guard x hv hlen heb hcib _ hEdge
  rw [pmrClausePQs_getD_lit x.initial.length e ci cl ht] at hToG
  dsimp only at hToG
  rcases hToG with h | ⟨hltb, h | h | h⟩
  · omega
  · have := (pmrBase_add_inj (by omega) (by omega) (h.trans (Nat.add_zero _).symm)).2; omega
  · have := (pmrBase_add_inj (by omega) (by omega) h).2; omega
  · set clb := (edgeClauses x.graph eb).getD cib []
    cases hclbL : clb.length with
    | zero =>
      have h1 : ((pmrClausePQs x.initial.length eb cib clb).getD 1 (0, 0)).1 =
          pmrRot x.initial.length eb cib := by
        rw [show (1 : ℕ) = clb.length + 1 by omega, pmrClausePQs_getD_last]
      rw [h1] at h; have := pmrRot_range heb hcib; omega
    | succ kb =>
      rw [show (1 : ℕ) = 0 + 1 from rfl,
        pmrClausePQs_getD_lit x.initial.length eb cib clb (by omega)] at h
      dsimp only at h
      have hPosB' :=
        pmrLitPos_strict_bounds (ne := x.initial.length) heb hcib (by omega : 0 < 4)
      have hposEq := (pmrBase_add_inj (by omega) (by omega) h).2
      obtain ⟨rfl, rfl, rfl⟩ := pmrLitPos_inj hci hcib (by omega) (by omega) hposEq
      exact ⟨rfl, rfl, rfl⟩

/-- Shared exclusion 5: `p_{t+2}` never has an edge to `q_t`. -/
theorem no_lit_skip_edge {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    {e ci t : ℕ} (he : e < x.initial.length) (hlt : ci < (edgeClauses x.graph e).length)
    (ht : t + 1 < ((edgeClauses x.graph e).getD ci []).length)
    (hEdge : (((pmrClausePQs x.initial.length e ci ((edgeClauses x.graph e).getD ci [])).getD
        (t + 2) (0, 0)).1,
      ((pmrClausePQs x.initial.length e ci ((edgeClauses x.graph e).getD ci [])).getD
        t (0, 0)).2) ∈ (buildPMRInst x).edges) : False := by
  have hL := pmrCycleLen_pos x.initial.length
  obtain ⟨hci, hclLen, _, hclProp⟩ := edgeClauses_getD_props hv hlen he hlt
  set cl := (edgeClauses x.graph e).getD ci []
  cases ht0 : t with
  | zero =>
    rw [ht0, pmrClausePQs_getD_zero] at hEdge
    have hEq := lit_to_guard_forces_zero hv hlen he hlt (by omega : 1 < cl.length) he hci hEdge
    omega
  | succ t' =>
    rw [ht0] at hEdge ht
    have hlit2Mem : cl.getD (t' + 2) (0, false) ∈ cl := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    have hlit2Lt : (cl.getD (t' + 2) (0, false)).1 < x.initial.length := by
      have := (hclProp _ hlit2Mem).1; omega
    have hPosB2 := pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : t' + 2 < 4)
    rw [show t' + 1 + 2 = (t' + 2) + 1 from rfl,
      pmrClausePQs_getD_lit x.initial.length e ci cl (by omega),
      pmrClausePQs_getD_lit x.initial.length e ci cl (by omega)] at hEdge
    dsimp only at hEdge
    have hlit0Mem : cl.getD t' (0, false) ∈ cl := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    have hlit0Lt : (cl.getD t' (0, false)).1 < x.initial.length := by
      have := (hclProp _ hlit0Mem).1; omega
    have hPos0 := pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : t' < 4)
    have hEdge' : (pmrBase x.initial.length (cl.getD (t' + 2) (0, false)).1 +
          pmrLitPos e ci (t' + 2),
        pmrBase x.initial.length (cl.getD t' (0, false)).1 +
          (pmrLitPos e ci t' + if (cl.getD t' (0, false)).2 then 1 else 0)) ∈
        (buildPMRInst x).edges := by
      split_ifs at hEdge ⊢ <;> simpa only [Nat.add_assoc, Nat.add_zero] using hEdge
    rw [edge_cycle_cycle x hv hlen hlit2Lt hlit0Lt (by omega) (by split_ifs <;> omega)] at hEdge'
    rcases hEdge' with ⟨_, hSame⟩ | ⟨_, ⟨_, _, _, _, hEnd, _, _⟩ |
        ⟨e', he', ci', hlt', k', hk', _, hP1, _, hP2⟩⟩
    · have hGap : pmrLitPos e ci (t' + 2) = pmrLitPos e ci t' + 6 := by
        rw [pmrLitPos_eq, pmrLitPos_eq]; omega
      split_ifs at hSame <;> omega
    · rcases hEnd with h | h <;> omega
    · have hci' : ci' < 16 := lt_of_lt_of_le hlt' (edgeClauses_length_le x.graph e')
      have hcl'Len : ((edgeClauses x.graph e').getD ci' []).length ≤ 4 := by
        have hmem : (edgeClauses x.graph e').getD ci' [] ∈ edgeClauses x.graph e' := by
          rw [List.getD_eq_getElem _ _ hlt']; exact List.getElem_mem hlt'
        exact (edgeClauses_clause_props hv (by omega) hmem).1
      obtain ⟨rfl, rfl, hkEq⟩ := pmrLitPos_inj hci hci' (by omega) (by omega) hP1
      obtain ⟨_, _, hkEq2, _⟩ := pmrLitPos_near_inj hci hci (by omega) (by omega)
        (by split_ifs <;> omega) (by split_ifs <;> omega) hP2
      omega

/-- Shared exclusion 6: `p_{t+1} ± 1` (`rOther % 3 ≠ 2`) never connects to `q_t`. -/
theorem no_lit_neighbor_to_prev_q {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    {e ci t rOther : ℕ} (he : e < x.initial.length) (hlt : ci < (edgeClauses x.graph e).length)
    (ht : t < ((edgeClauses x.graph e).getD ci []).length)
    (hrLt : rOther < pmrCycleLen x.initial.length)
    (hrRange : rOther = pmrLitPos e ci t - 1 ∨ rOther = pmrLitPos e ci t + 1)
    (hEdge : (pmrBase x.initial.length (((edgeClauses x.graph e).getD ci []).getD t (0, false)).1 +
        rOther,
      ((pmrClausePQs x.initial.length e ci ((edgeClauses x.graph e).getD ci [])).getD
        t (0, 0)).2) ∈ (buildPMRInst x).edges) : False := by
  have hL := pmrCycleLen_pos x.initial.length
  obtain ⟨hci, hclLen, hclProp, hlitLt, hlitNe, hPosB⟩ := edgeClauses_lit_props hv hlen he hlt ht
  set cl := (edgeClauses x.graph e).getD ci []
  have hMod : rOther % 3 ≠ 2 := by
    have hm := pmrLitPos_mod3 e ci t; rcases hrRange with rfl | rfl <;> omega
  have huR := pmrBase_add_range hlitLt hrLt
  cases ht0 : t with
  | zero =>
    rw [ht0] at hEdge hlitNe huR
    rw [pmrClausePQs_getD_zero] at hEdge
    have hToG := edge_to_guard x hv hlen he hci _ hEdge
    have hGR := pmrGuard_range he hci
    rcases hToG with h | ⟨_, h | h | h⟩
    · omega
    · exact hlitNe (pmrBase_add_inj hrLt (by omega) (h.trans (Nat.add_zero _).symm)).1
    · exact hlitNe (pmrBase_add_inj hrLt (by omega) h).1
    · change _ = ((pmrClausePQs _ _ _ cl).getD 1 _).1 at h
      rw [show (1 : ℕ) = 0 + 1 from rfl,
        pmrClausePQs_getD_lit x.initial.length e ci cl (by omega)] at h
      dsimp only at h
      have hPos0 := pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : 0 < 4)
      have hMod0 := pmrLitPos_mod3 e ci 0
      have := (pmrBase_add_inj hrLt (by omega) h).2; omega
  | succ t' =>
    rw [ht0] at hEdge hlitLt hrRange hPosB ht
    rw [pmrClausePQs_getD_lit x.initial.length e ci cl (by omega)] at hEdge
    dsimp only at hEdge
    have hlit0Mem : cl.getD t' (0, false) ∈ cl := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    have hlit0Lt : (cl.getD t' (0, false)).1 < x.initial.length := by
      have := (hclProp _ hlit0Mem).1; omega
    have hPos0 := pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : t' < 4)
    have hEdge' : (pmrBase x.initial.length (cl.getD (t' + 1) (0, false)).1 + rOther,
        pmrBase x.initial.length (cl.getD t' (0, false)).1 +
          (pmrLitPos e ci t' + if (cl.getD t' (0, false)).2 then 1 else 0)) ∈
        (buildPMRInst x).edges := by
      split_ifs at hEdge ⊢ <;> simpa only [Nat.add_assoc, Nat.add_zero] using hEdge
    rw [edge_cycle_cycle x hv hlen hlitLt hlit0Lt hrLt (by split_ifs <;> omega)] at hEdge'
    rcases hEdge' with ⟨_, hSame⟩ | ⟨_, ⟨_, _, _, _, hEnd, _, _⟩ |
        ⟨e', he', ci', hlt', k', hk', _, hP1, _, _⟩⟩
    · have hGap : pmrLitPos e ci (t' + 1) = pmrLitPos e ci t' + 3 := by
        rw [pmrLitPos_eq, pmrLitPos_eq]; omega
      rcases hrRange with rfl | rfl <;> split_ifs at hSame <;> omega
    · rcases hrRange with rfl | rfl <;> rcases hEnd with h | h <;> omega
    · have hMod' := pmrLitPos_mod3 e' ci' (k' + 1); omega

/-- Shared exclusion 7: `q_t` of `(e, ci)` equals `q'_{clb.length}` of `(eb, cib)` iff
`eb = e ∧ cib = ci ∧ t = cl.length`. -/
theorem q_eq_last_q_forces_same {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    {e ci t eb cib : ℕ} (he : e < x.initial.length) (hlt : ci < (edgeClauses x.graph e).length)
    (ht : t ≤ ((edgeClauses x.graph e).getD ci []).length)
    (heb : eb < x.initial.length) (hltb : cib < (edgeClauses x.graph eb).length)
    (hEq : ((pmrClausePQs x.initial.length e ci ((edgeClauses x.graph e).getD ci [])).getD
        t (0, 0)).2 =
      ((pmrClausePQs x.initial.length eb cib ((edgeClauses x.graph eb).getD cib [])).getD
        ((edgeClauses x.graph eb).getD cib []).length (0, 0)).2) :
    eb = e ∧ cib = ci ∧ t = ((edgeClauses x.graph e).getD ci []).length := by
  have hL := pmrCycleLen_pos x.initial.length
  have hci : ci < 16 := lt_of_lt_of_le hlt (edgeClauses_length_le x.graph e)
  have hcib : cib < 16 := lt_of_lt_of_le hltb (edgeClauses_length_le x.graph eb)
  set cl := (edgeClauses x.graph e).getD ci []
  set clb := (edgeClauses x.graph eb).getD cib []
  have hclMem : cl ∈ edgeClauses x.graph e := by
    dsimp only [cl]; rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
  have hclbMem : clb ∈ edgeClauses x.graph eb := by
    dsimp only [clb]; rw [List.getD_eq_getElem _ _ hltb]; exact List.getElem_mem hltb
  obtain ⟨hclLen, _, hclProp⟩ := edgeClauses_clause_props hv (by omega) hclMem
  obtain ⟨hclbLen, _, hclbProp⟩ := edgeClauses_clause_props hv (by omega) hclbMem
  cases hclbL : clb.length with
  | zero =>
    rw [hclbL, pmrClausePQs_getD_zero] at hEq
    cases ht0 : t with
    | zero =>
      rw [ht0, pmrClausePQs_getD_zero] at hEq
      obtain ⟨rfl, rfl⟩ := pmrGuard_inj hci hcib hEq
      have hclEq : cl = clb := rfl
      exact ⟨rfl, rfl, by rw [hclEq]; omega⟩
    | succ t' =>
      rw [ht0] at hEq ht
      have hlitMem : cl.getD t' (0, false) ∈ cl := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
      have hlitLt : (cl.getD t' (0, false)).1 < x.initial.length := by
        have := (hclProp _ hlitMem).1; omega
      have hLR := pmrClausePQs_lit_range he hci (by omega : t' < cl.length) hclLen hlitLt
      dsimp only at hLR
      have := pmrGuard_range heb hcib; omega
  | succ kb =>
    rw [hclbL, pmrClausePQs_getD_lit x.initial.length eb cib clb (by omega)] at hEq
    dsimp only at hEq
    have hPosB' := pmrLitPos_strict_bounds (ne := x.initial.length) heb hcib (by omega : kb < 4)
    cases ht0 : t with
    | zero =>
      rw [ht0, pmrClausePQs_getD_zero] at hEq
      have hlitbMem : clb.getD kb (0, false) ∈ clb := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
      have hlitbLt : (clb.getD kb (0, false)).1 < x.initial.length := by
        have := (hclbProp _ hlitbMem).1; omega
      have hR1 := pmrBase_add_range hlitbLt
        (by omega : pmrLitPos eb cib kb < pmrCycleLen x.initial.length)
      have hR2 := pmrBase_add_range hlitbLt
        (by omega : pmrLitPos eb cib kb + 1 < pmrCycleLen x.initial.length)
      have := pmrGuard_range he hci
      split_ifs at hEq <;> omega
    | succ t' =>
      rw [ht0] at hEq ht
      rw [pmrClausePQs_getD_lit x.initial.length e ci cl (by omega)] at hEq
      dsimp only at hEq
      have hPos0 := pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : t' < 4)
      have hEqC : pmrBase x.initial.length (cl.getD t' (0, false)).1 +
          (pmrLitPos e ci t' + if (cl.getD t' (0, false)).2 then 1 else 0) =
          pmrBase x.initial.length (clb.getD kb (0, false)).1 +
          (pmrLitPos eb cib kb + if (clb.getD kb (0, false)).2 then 1 else 0) := by
        split_ifs at hEq ⊢ <;> omega
      obtain ⟨_, hposEq⟩ := pmrBase_add_inj (by split_ifs <;> omega)
        (by split_ifs <;> omega) hEqC
      obtain ⟨rfl, rfl, hkEq, _⟩ := pmrLitPos_near_inj hci hcib (by omega) (by omega)
        (by split_ifs <;> omega) (by split_ifs <;> omega) hposEq
      have hclEq : cl = clb := rfl
      exact ⟨rfl, rfl, by rw [hclEq]; omega⟩

/-- Shared exclusion 8: `(p_{t+1}, pmrRot eb cib)` and `(pmrRot eb cib, q_t)` cannot both be
edges! -/
theorem no_lit_rot_swap {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    {e ci t eb cib : ℕ} (he : e < x.initial.length) (hlt : ci < (edgeClauses x.graph e).length)
    (ht : t < ((edgeClauses x.graph e).getD ci []).length)
    (heb : eb < x.initial.length) (hcib : cib < 16)
    (he1 : (((pmrClausePQs x.initial.length e ci ((edgeClauses x.graph e).getD ci [])).getD
      (t + 1) (0, 0)).1, pmrRot x.initial.length eb cib) ∈ (buildPMRInst x).edges)
    (he2 : (pmrRot x.initial.length eb cib,
      ((pmrClausePQs x.initial.length e ci ((edgeClauses x.graph e).getD ci [])).getD
        t (0, 0)).2) ∈ (buildPMRInst x).edges) : False := by
  have hL := pmrCycleLen_pos x.initial.length
  obtain ⟨hci, hclLen, hclProp, hlitLt, hlitNe, hPosB⟩ := edgeClauses_lit_props hv hlen he hlt ht
  set cl := (edgeClauses x.graph e).getD ci []
  have hpR :=
    pmrBase_add_range hlitLt (by omega : pmrLitPos e ci t < pmrCycleLen x.initial.length)
  have hRR' := pmrRot_range heb hcib
  rw [pmrClausePQs_getD_lit x.initial.length e ci cl ht, edge_to_rot x hv hlen heb hcib] at he1
  dsimp only at he1
  rcases he1 with h | ⟨hltb, rb, hrb, hEq⟩
  · omega
  · have hebEq : eb = (cl.getD t (0, false)).1 := (pmrBase_add_inj (by omega) hrb hEq).1.symm
    rw [edge_from_rot x hv hlen heb hcib] at he2
    rcases he2 with hEq' | ⟨_, hqtEq⟩
    · cases ht0 : t with
      | zero =>
        rw [ht0, pmrClausePQs_getD_zero] at hEq'
        have := pmrGuard_range he hci; omega
      | succ t' =>
        rw [ht0] at hEq' ht
        have hlit0Mem : cl.getD t' (0, false) ∈ cl := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
        have hlit0Lt : (cl.getD t' (0, false)).1 < x.initial.length := by
          have := (hclProp _ hlit0Mem).1; omega
        have hLR := pmrClausePQs_lit_range he hci (by omega : t' < cl.length) hclLen hlit0Lt
        dsimp only at hLR; omega
    · obtain ⟨heEq, _, _⟩ := q_eq_last_q_forces_same hv hlen he hlt
        (show t ≤ ((edgeClauses x.graph e).getD ci []).length by change t ≤ cl.length; omega)
        heb hltb hqtEq
      exact hlitNe (hebEq.symm.trans heEq)

end Papers.arxiv_2410_14421
