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

public import Papers.arxiv_2410_14421.PMRSoundLocked
public import CslibFrontier.Computability.Complexity.Problems.NCL.Hardness
import Mathlib.Data.List.GetD

/-!
# PSPACE-Completeness of Perfect Matching Reconfiguration (`PMRLang`)

This module finishes the soundness proof (`step_from_rotating`, `ValidPMRState.step`,
`pmrReach_to_nclReach`) and proves unconditionally under standard Lean axioms that Perfect
Matching Reconfiguration (`PMRLang`, Definition 5.1 / `main.tex:562-564`) is `PSPACEComplete`.

## Main results

* `mem_andOrNCLToPMR_iff`: exact yes/no equivalence between `AndOrNCL` and `PMRLang`.
* `polyTimeReducible_AndOrNCL_PMR`: `PolyTimeReducible` certificate from `AndOrNCL` to `PMRLang`.
* `pmr_pspaceComplete`: `PSPACEComplete encPMRInstance PMRLang`.
-/

public section

namespace Papers.arxiv_2410_14421

open Cslib.Complexity
open Cslib.Complexity.NCL
open _root_.Turing.MultiTapeTM

section RotatingAndMain

/-- Soundness Case 4: from `rotating s e ci pos` (`s e = false`), the only valid flips step
`pos ± 1`, or unlock `rot` at `pos = 0` (`locked s`) or `pos = L - 1` (`locked (reverse s e)`). -/
private theorem step_from_rotating {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    (hLeg0 : x.graph.graph.Legal (x.graph.config x.initial))
    {s : Fin x.graph.edgeCount → Bool}
    (hReach : x.graph.graph.Reachable (x.graph.config x.initial) s)
    {e : ℕ} (he : e < x.initial.length) (hsF : s ⟨e, hlen ▸ he⟩ = false)
    {ci : ℕ} (hlt : ci < (edgeClauses x.graph e).length)
    {pos : ℕ} (hpos : pos < pmrCycleLen x.initial.length)
    (hSat : ∀ k < ((edgeClauses x.graph e).getD ci []).length,
      let lit := ((edgeClauses x.graph e).getD ci []).getD k (0, false)
      ∃ h : lit.1 < x.graph.edgeCount, s ⟨lit.1, h⟩ = lit.2)
    {m m' : List ℕ}
    (hmEq : ∀ a < pmrNumVerts x.initial.length,
      m.getD a 0 = pmrRotatingFn x.initial.length (finOfCfg hlen s) e ci
        ((edgeClauses x.graph e).getD ci []) pos a)
    (hStep : (buildPMRInst x).PMRStep m m') :
    ValidPMRState x hlen m' := by
  have hm1 := hStep.1
  have hLen2 : m'.length = pmrNumVerts x.initial.length := hStep.2.1.length_eq
  let sf := finOfCfg hlen s
  have hsfF : sf ⟨e, he⟩ = false := hsF
  have hL := pmrCycleLen_pos x.initial.length
  have hci : ci < 16 := lt_of_lt_of_le hlt (edgeClauses_length_le x.graph e)
  set cl := (edgeClauses x.graph e).getD ci []
  have hclMem : cl ∈ edgeClauses x.graph e := by
    dsimp only [cl]; rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
  obtain ⟨hclLen, _, hclProp⟩ := edgeClauses_clause_props hv (by omega) hclMem
  let pqs := pmrClausePQs x.initial.length e ci cl
  let b := pmrBase x.initial.length e
  let gV := pmrGuard x.initial.length e ci
  let rV := pmrRot x.initial.length e ci
  have h0Lt : 0 < pmrNumVerts x.initial.length := by rw [pmrNumVerts_eq]; omega
  have hgVR := pmrGuard_range he hci
  have hgVLt : gV < pmrNumVerts x.initial.length := pmrGuard_lt_numVerts he hci
  have hrVR := pmrRot_range he hci
  have hrVLt : rV < pmrNumVerts x.initial.length := pmrRot_lt_numVerts he hci
  have hbposLt : b + pos < pmrNumVerts x.initial.length := pmrBase_add_lt_numVerts he hpos
  have hbposR := pmrBase_add_range he hpos
  have hInjP : ∀ k1 < cl.length, ∀ k2 < cl.length,
      (pqs.getD (k1 + 1) (0, 0)).1 = (pqs.getD (k2 + 1) (0, 0)).1 → k1 = k2 :=
    fun k1 h1 k2 h2 => pmrClausePQs_lit_p_inj he hci hclLen h1 h2
  have hm0 : m.getD 0 0 = b := by rw [hmEq 0 h0Lt]; simp [pmrRotatingFn_eq, b]
  have hmgV : m.getD gV 0 = 0 := by
    rw [hmEq gV hgVLt, pmrRotatingFn_eq]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_left rfl]
  have hmrV : m.getD rV 0 = (pqs.getD cl.length (0, 0)).2 := by
    rw [hmEq rV hrVLt, pmrRotatingFn_eq]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hmbpos : m.getD (b + pos) 0 = rV := by
    rw [hmEq (b + pos) hbposLt, pmrRotatingFn_eq]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    have h1 : ¬(b + pos - b < pos) := by omega
    have h2 : b + pos - b = pos := by omega
    rw [ite_eq_right h1, ite_eq_left h2]
  have hmCyc : ∀ r < pmrCycleLen x.initial.length,
      m.getD (b + r) 0 = if r < pos then b + r + 1 else if r = pos then rV else b + r := by
    intro r hr
    have hR := pmrBase_add_range he hr
    rw [hmEq (b + r) (pmrBase_add_lt_numVerts he hr), pmrRotatingFn_eq]; dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    simp [b, rV]
  have hmp : ∀ t < cl.length,
      (pqs.getD (t + 1) (0, 0)).1 < pmrNumVerts x.initial.length ∧
      m.getD (pqs.getD (t + 1) (0, 0)).1 0 = (pqs.getD t (0, 0)).2 := by
    intro t ht
    have hlitMem : cl.getD t (0, false) ∈ cl := by
      rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
    have hlitLt : (cl.getD t (0, false)).1 < x.initial.length := by
      have := (hclProp _ hlitMem).1; omega
    have hlitNe : (cl.getD t (0, false)).1 ≠ e := (hclProp _ hlitMem).2.1
    have hPosB := pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : t < 4)
    have hpEq : (pqs.getD (t + 1) (0, 0)).1 =
        pmrBase x.initial.length (cl.getD t (0, false)).1 + pmrLitPos e ci t := by
      dsimp only [pqs]; rw [pmrClausePQs_getD_lit x.initial.length e ci cl ht]
    have hpLt : (pqs.getD (t + 1) (0, 0)).1 < pmrNumVerts x.initial.length := by
      rw [hpEq]; exact pmrBase_add_lt_numVerts hlitLt (by omega)
    have hpR :=
      pmrBase_add_range hlitLt (by omega : pmrLitPos e ci t < pmrCycleLen x.initial.length)
    have hpNotCe : ¬(b ≤ (pqs.getD (t + 1) (0, 0)).1 ∧
        (pqs.getD (t + 1) (0, 0)).1 < b + pmrCycleLen x.initial.length) := by
      rintro ⟨h1, h2⟩
      have hEq : pmrBase x.initial.length (cl.getD t (0, false)).1 + pmrLitPos e ci t =
          pmrBase x.initial.length e + ((pqs.getD (t + 1) (0, 0)).1 - b) := by
        rw [← hpEq]; dsimp only [b]; omega
      exact hlitNe (pmrBase_add_inj (by omega) (by omega) hEq).1
    refine ⟨hpLt, ?_⟩
    rw [hmEq _ hpLt, pmrRotatingFn_eq]; dsimp only
    rw [ite_eq_right (by rw [hpEq]; omega), ite_eq_right (by rw [hpEq]; omega),
      ite_eq_right (by rw [hpEq]; omega), ite_eq_right hpNotCe]
    have hLook : pmrChainLookup pqs cl.length (pqs.getD (t + 1) (0, 0)).1 =
        some (pqs.getD t (0, 0)).2 :=
      (pmrChainLookup_eq_some_iff hInjP).2 ⟨t, ht, rfl, rfl⟩
    change (match pmrChainLookup pqs cl.length _ with | some v => v | none => _) = _
    rw [hLook]
  have hmIdleOf : ∀ a < pmrNumVerts x.initial.length,
      a ≠ 0 → a ≠ gV → a ≠ rV → ¬(b ≤ a ∧ a < b + pmrCycleLen x.initial.length) →
      (∀ t < cl.length, a ≠ (pqs.getD (t + 1) (0, 0)).1) →
      m.getD a 0 = pmrIdleFn x.initial.length sf a := by
    intro a ha h0 hg hr hC hp
    rw [hmEq a ha, pmrRotatingFn_eq]; dsimp only
    rw [ite_eq_right h0, ite_eq_right hg, ite_eq_right hr, ite_eq_right hC]
    change (match pmrChainLookup pqs cl.length a with | some v => v | none => _) = _
    rw [pmrChainLookup_none_of_ne hp]
  -- Priority active vertices: `0`, all guards, all rotators, all `p_{t+1}` (strictly excluding
  -- `b + pos` so when we handle `i = b + pos` below, we immediately know `v ≠ rV`!).
  let IsPriority : ℕ → Prop := fun a =>
    a = 0 ∨
    (∃ ea < x.initial.length, ∃ cia < 16, a = pmrGuard x.initial.length ea cia) ∨
    (∃ ea < x.initial.length, ∃ cia < 16, a = pmrRot x.initial.length ea cia) ∨
    (∃ t < cl.length, a = (pqs.getD (t + 1) (0, 0)).1)
  have hPriority : ∀ i v, i < pmrNumVerts x.initial.length → v < pmrNumVerts x.initial.length →
      i ≠ v → IsPriority i →
      (i, m.getD v 0) ∈ (buildPMRInst x).edges → (v, m.getD i 0) ∈ (buildPMRInst x).edges →
      m'.getD i 0 = m.getD v 0 → m'.getD v 0 = m.getD i 0 →
      (∀ k < pmrNumVerts x.initial.length, k ≠ i → k ≠ v → m'.getD k 0 = m.getD k 0) →
      ValidPMRState x hlen m' := by
    intro i v hi hv' hiv hP he1 he2 hsw1 hsw2 hrest
    rcases hP with rfl | ⟨ei, hei, cii, hcii, rfl⟩ | ⟨ei, hei, cii, hcii, rfl⟩ | ⟨t, ht, rfl⟩
    · -- `i = 0`
      rw [edge_from_zero] at he1
      rcases he1 with hmv0 | ⟨e', he', hmvB⟩
      · have hvEq : v = gV := pmr_inj hm1 hv' hgVLt (hmv0.trans hmgV.symm)
        subst hvEq; rw [hm0, edge_from_guard x hv hlen he hci] at he2
        have hBR := pmrBase_add_range he (show 0 < pmrCycleLen x.initial.length by omega)
        rcases he2 with h | ⟨_, h⟩ <;> omega
      · by_cases heEq : e' = e
        · subst heEq; exact absurd (pmr_inj hm1 hi hv' (hm0.trans hmvB.symm)) hiv
        · let xe' := pmrExitVertex x.initial.length e' (sf ⟨e', he'⟩)
          have hxe'Lt : xe' < pmrNumVerts x.initial.length := by
            dsimp only [xe']; rw [pmrExitVertex_eq]; split_ifs
            · exact pmrBase_add_lt_numVerts he' (by omega)
            · simpa using pmrBase_add_lt_numVerts he'
                (show 0 < pmrCycleLen x.initial.length by omega)
          have hxe'Off : ∃ rx < pmrCycleLen x.initial.length,
              xe' = pmrBase x.initial.length e' + rx ∧
              (rx = 0 ∨ rx = pmrCycleLen x.initial.length - 1) := by
            dsimp only [xe']; rw [pmrExitVertex_eq]; split_ifs
            · exact ⟨pmrCycleLen x.initial.length - 1, by omega, rfl, Or.inr rfl⟩
            · exact ⟨0, by omega, by simp, Or.inl rfl⟩
          obtain ⟨rx, hrx, hxe'Eq, hrxEnd⟩ := hxe'Off
          have hxe'R := pmrBase_add_range he' hrx
          have hxe'Idle : m.getD xe' 0 = pmrBase x.initial.length e' := by
            rw [hmIdleOf xe' hxe'Lt (by omega) (by omega) (by omega) ?_ ?_, pmrIdleFn_exit sf he']
            · rintro ⟨h1, h2⟩
              have hEq : pmrBase x.initial.length e' + rx =
                  pmrBase x.initial.length e + (xe' - b) := by rw [← hxe'Eq]; dsimp only [b]; omega
              exact heEq (pmrBase_add_inj hrx (by omega) hEq).1
            · intro t ht hEq
              rw [hxe'Eq, pmrClausePQs_getD_lit x.initial.length e ci cl ht] at hEq
              dsimp only at hEq
              have hPosB :=
                pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : t < 4)
              have := (pmrBase_add_inj hrx (by omega) hEq).2
              rcases hrxEnd with rfl | rfl <;> omega
          have hvEq : v = xe' := pmr_inj hm1 hv' hxe'Lt (hmvB.trans hxe'Idle.symm)
          subst hvEq; rw [hm0] at he2
          exact False.elim (no_exit_to_other_base hv hlen he he' heEq (sf ⟨e', he'⟩) he2)
    · -- `i = pmrGuard ne ei cii`: impossible!
      exfalso
      by_cases hSameG : pmrGuard x.initial.length ei cii = gV
      · obtain ⟨heiEq, hciiEq⟩ := pmrGuard_inj hcii hci hSameG
        subst ei; subst cii
        rw [edge_from_guard x hv hlen he hci] at he1
        rcases he1 with hmvG | ⟨_, hmv0⟩
        · cases hclL : cl.length with
          | zero =>
            have hmrV0 : m.getD rV 0 = gV := by rw [hmrV, hclL, pmrClausePQs_getD_zero]
            have hvEq : v = rV := pmr_inj hm1 hv' hrVLt (hmvG.trans hmrV0.symm)
            subst hvEq; rw [hmgV, edge_from_rot x hv hlen he hci] at he2
            rcases he2 with h | ⟨_, h⟩
            · omega
            · have := (pmrClausePQs_pos (ne := x.initial.length) (e := e) (ci := ci)
                (cl := cl) (t := cl.length) (by rw [pmrClausePQs_length]; omega)).2
              change 0 = ((pmrClausePQs x.initial.length e ci cl).getD cl.length (0, 0)).2 at h
              omega
          | succ k =>
            have hp0 := hmp 0 (by omega)
            have hmp1 : m.getD (pqs.getD 1 (0, 0)).1 0 = gV := by
              rw [hp0.2, pmrClausePQs_getD_zero]
            have hvEq : v = (pqs.getD 1 (0, 0)).1 := pmr_inj hm1 hv' hp0.1 (hmvG.trans hmp1.symm)
            subst hvEq; rw [hmgV] at he2
            exact no_lit_to_zero hv hlen he hlt
              (show 0 < ((edgeClauses x.graph e).getD ci []).length by change 0 < cl.length; omega)
              he2
        · exact absurd (pmr_inj hm1 hi hv' (hmgV.trans hmv0.symm)) hiv
      · have hGR' := pmrGuard_range hei hcii
        have hmi : m.getD (pmrGuard x.initial.length ei cii) 0 =
            pmrGuard x.initial.length ei cii := by
          rw [hmIdleOf _ hi (by omega) hSameG (by omega) ?_ ?_, pmrIdleFn_guard sf hei hcii]
          · have hBR := pmrBase_add_range he (show pmrCycleLen x.initial.length - 1 <
              pmrCycleLen x.initial.length by omega)
            dsimp only [b]; omega
          · intro t ht hEq
            have hlitMem : cl.getD t (0, false) ∈ cl := by
              rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
            have hlitLt : (cl.getD t (0, false)).1 < x.initial.length := by
              have := (hclProp _ hlitMem).1; omega
            have hLR := pmrClausePQs_lit_range he hci ht hclLen hlitLt
            dsimp only at hLR; change _ = ((pmrClausePQs _ _ _ cl).getD _ _).1 at hEq; omega
        rw [edge_from_guard x hv hlen hei hcii] at he1
        rcases he1 with hEq | ⟨_, hmv0⟩
        · exact absurd (pmr_inj hm1 hi hv' (hmi.trans hEq.symm)) hiv
        · have hvEq : v = gV := pmr_inj hm1 hv' hgVLt (hmv0.trans hmgV.symm)
          subst hvEq; rw [hmi, edge_from_guard x hv hlen he hci] at he2
          rcases he2 with hEq | ⟨_, hEq⟩
          · exact hSameG hEq
          · omega
    · -- `i = pmrRot ne ei cii`
      by_cases hSameR : pmrRot x.initial.length ei cii = rV
      · obtain ⟨heiEq, hciiEq⟩ := pmrRot_inj hcii hci hSameR
        subst ei; subst cii
        rw [edge_from_rot x hv hlen he hci] at he1
        rcases he1 with hmvR | ⟨_, hmvQ⟩
        · have hvEq : v = b + pos := pmr_inj hm1 hv' hbposLt (hmvR.trans hmbpos.symm)
          subst hvEq; rw [hmrV] at he2
          have hPosEnd : pos = 0 ∨ pos = pmrCycleLen x.initial.length - 1 := by
            cases hclL : cl.length with
            | zero =>
              rw [hclL, pmrClausePQs_getD_zero] at he2
              have hToG := edge_to_guard x hv hlen he hci _ he2
              rcases hToG with h | ⟨_, h | h | h⟩
              · omega
              · exact Or.inl (pmrBase_add_inj hpos (by omega) (h.trans (Nat.add_zero _).symm)).2
              · exact Or.inr (pmrBase_add_inj hpos (by omega) h).2
              · have h1 : ((pmrClausePQs x.initial.length e ci cl).getD 1 (0, 0)).1 = rV := by
                  rw [show (1 : ℕ) = cl.length + 1 by omega, pmrClausePQs_getD_last]
                rw [h1] at h; omega
            | succ k =>
              rw [hclL, pmrClausePQs_getD_lit x.initial.length e ci cl (by omega)] at he2
              dsimp only at he2
              have hlitMem : cl.getD k (0, false) ∈ cl := by
                rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
              have hlitLt : (cl.getD k (0, false)).1 < x.initial.length := by
                have := (hclProp _ hlitMem).1; omega
              have hlitNe : (cl.getD k (0, false)).1 ≠ e := (hclProp _ hlitMem).2.1
              have hPosK :=
                pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : k < 4)
              have he2' : (pmrBase x.initial.length e + pos,
                  pmrBase x.initial.length (cl.getD k (0, false)).1 +
                    (pmrLitPos e ci k + if (cl.getD k (0, false)).2 then 1 else 0)) ∈
                  (buildPMRInst x).edges := by
                split_ifs at he2 ⊢ <;> simpa only [b, Nat.add_assoc, Nat.add_zero] using he2
              rw [edge_cycle_cycle x hv hlen he hlitLt hpos (by split_ifs <;> omega)] at he2'
              rcases he2' with ⟨hEq, _⟩ | ⟨_, ⟨_, _, _, _, hEnd, _, _⟩ |
                  ⟨e1, he1L, ci1, hlt1, k1, hk1, hE1, _, _, hPosEq⟩⟩
              · exact absurd hEq.symm hlitNe
              · exact hEnd
              · have hci1 : ci1 < 16 := lt_of_lt_of_le hlt1 (edgeClauses_length_le x.graph e1)
                have hcl1Len : ((edgeClauses x.graph e1).getD ci1 []).length ≤ 4 := by
                  have hmem : (edgeClauses x.graph e1).getD ci1 [] ∈ edgeClauses x.graph e1 := by
                    rw [List.getD_eq_getElem _ _ hlt1]; exact List.getElem_mem hlt1
                  exact (edgeClauses_clause_props hv (by omega) hmem).1
                obtain ⟨he1Eq, hci1Eq, hkEq, _⟩ := pmrLitPos_near_inj hci hci1 (by omega) (by omega)
                  (by split_ifs <;> omega) (by split_ifs <;> omega) hPosEq
                subst e1; subst ci1
                have hMem1 : (cl.getD (k1 + 1) (0, false)) ∈ cl := by
                  rw [List.getD_eq_getElem _ _ (by omega)]
                  exact List.getElem_mem _
                change _ = e at hE1
                exact absurd hE1 (hclProp _ hMem1).2.1
          rcases hPosEnd with rfl | rfl
          · -- `pos = 0` → `locked s e ci cl.length`!
            have hxeEq : pmrExitVertex x.initial.length e (sf ⟨e, he⟩) = b + 0 := by
              rw [pmrExitVertex_eq, hsfF]; simp [b]
            refine ValidPMRState.locked s hReach e he ci hlt cl.length le_rfl hSat m' hLen2
              (swap_eq_fn hmEq hsw1 hsw2 hrest hi hv' ?_ ?_ ?_)
            · rw [pmrLockedFn_eq]; dsimp only
              rw [hxeEq, ite_eq_right (by omega), ite_eq_right hiv, ite_eq_right (by omega)]
              have hLookupRot : pmrChainLookup pqs cl.length rV = none := by
                refine pmrChainLookup_none_of_ne fun t ht hEq => ?_
                have hlitMem : cl.getD t (0, false) ∈ cl := by
                  rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
                have hlitLt : (cl.getD t (0, false)).1 < x.initial.length := by
                  have := (hclProp _ hlitMem).1; omega
                have hLR := pmrClausePQs_lit_range he hci ht hclLen hlitLt
                dsimp only at hLR; change rV = ((pmrClausePQs _ _ _ cl).getD _ _).1 at hEq; omega
              change (match pmrChainLookup pqs cl.length rV with | some val => val | none => _) = _
              rw [hLookupRot, pmrIdleFn_rot sf he hci, ← hmEq _ hv', hmbpos]
            · rw [pmrLockedFn_eq]; dsimp only
              rw [hxeEq, ite_eq_right (by omega), ite_eq_left rfl, ← hmEq _ hi, hmrV]
            · intro k _ hkrV hkb
              rw [pmrLockedFn_eq, pmrRotatingFn_eq]; dsimp only; rw [hxeEq]
              by_cases hk0 : k = 0
              · subst hk0; simp
              · rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_right hkb]
                by_cases hkG : k = gV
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
                    change (match pmrChainLookup pqs cl.length k with
                      | some val => val | none => _) =
                      if k - b < 0 then _ else if k - b = 0 then _ else k
                    rw [hLookupC, ite_eq_right (by omega), ite_eq_right (by omega), hkEq,
                      pmrIdleFn_cycle sf he (by omega), hsfF]; simp
                  · rw [ite_eq_right hkC]
          · -- `pos = L - 1` → `locked (reverse s e) e ci cl.length`!
            have hLegS : x.graph.graph.Legal s := ncl_reachable_legal hLeg0 hReach
            have hLegRev : x.graph.graph.Legal (reverse s ⟨e, by omega⟩) := by
              rw [edgeClauses_iff hv hLegS ⟨e, by omega⟩]
              refine ⟨cl, hclMem, fun lit hlit => ?_⟩
              obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hlit
              have h := hSat k hk; rwa [List.getD_eq_getElem _ _ hk] at h
            have hReachRev : x.graph.graph.Reachable (x.graph.config x.initial)
                (reverse s ⟨e, by omega⟩) :=
              hReach.tail ⟨hLegS, hLegRev, ⟨e, by omega⟩, rfl⟩
            have hRevT : finOfCfg hlen (reverse s ⟨e, by omega⟩) ⟨e, he⟩ = true := by
              have hFinRev : finOfCfg hlen (reverse s ⟨e, by omega⟩) = reverse sf ⟨e, he⟩ :=
                finOfCfg_reverse hlen s e he
              rw [hFinRev]; simp [reverse, hsfF]
            have hxeEq : pmrExitVertex x.initial.length e
                (finOfCfg hlen (reverse s ⟨e, by omega⟩) ⟨e, he⟩) =
                b + (pmrCycleLen x.initial.length - 1) := by
              rw [pmrExitVertex_eq, hRevT]; rfl
            have hSatRev : ∀ k < cl.length,
                let lit := cl.getD k (0, false)
                ∃ h : lit.1 < x.graph.edgeCount,
                  reverse s ⟨e, by omega⟩ ⟨lit.1, h⟩ = lit.2 := by
              intro k hk
              obtain ⟨hC, hEq⟩ := hSat k hk
              have hlitMem : cl.getD k (0, false) ∈ cl := by
                rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
              have hlitNe : (cl.getD k (0, false)).1 ≠ e := (hclProp _ hlitMem).2.1
              have hneF : (⟨_, hC⟩ : Fin x.graph.edgeCount) ≠ ⟨e, by omega⟩ :=
                fun h => hlitNe (congrArg Fin.val h)
              exact ⟨hC, by unfold reverse; rw [Function.update_of_ne hneF]; exact hEq⟩
            refine ValidPMRState.locked (reverse s ⟨e, by omega⟩) hReachRev e he ci hlt
              cl.length le_rfl hSatRev m' hLen2 (swap_eq_fn hmEq hsw1 hsw2 hrest hi hv' ?_ ?_ ?_)
            · rw [pmrLockedFn_eq]; dsimp only
              rw [hxeEq, ite_eq_right (by omega), ite_eq_right hiv, ite_eq_right (by omega)]
              have hLookupRot : pmrChainLookup pqs cl.length rV = none := by
                refine pmrChainLookup_none_of_ne fun t ht hEq => ?_
                have hlitMem : cl.getD t (0, false) ∈ cl := by
                  rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
                have hlitLt : (cl.getD t (0, false)).1 < x.initial.length := by
                  have := (hclProp _ hlitMem).1; omega
                have hLR := pmrClausePQs_lit_range he hci ht hclLen hlitLt
                dsimp only at hLR; change rV = ((pmrClausePQs _ _ _ cl).getD _ _).1 at hEq; omega
              change (match pmrChainLookup pqs cl.length rV with | some val => val | none => _) = _
              rw [hLookupRot, pmrIdleFn_rot _ he hci, ← hmEq _ hv', hmbpos]
            · rw [pmrLockedFn_eq]; dsimp only
              rw [hxeEq, ite_eq_right (by omega), ite_eq_left rfl, ← hmEq _ hi, hmrV]
            · intro k hk hkrV hkb
              rw [pmrLockedFn_eq, pmrRotatingFn_eq]; dsimp only; rw [hxeEq]
              by_cases hk0 : k = 0
              · subst hk0; simp
              · rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_right hkb]
                by_cases hkG : k = gV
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
                    change (match pmrChainLookup pqs cl.length k with
                      | some val => val | none => _) =
                      if k - b < pmrCycleLen x.initial.length - 1 then _ else _
                    rw [hLookupC, ite_eq_left (by omega), hkEq, pmrIdleFn_cycle _ he (by omega),
                      hRevT]
                    have hlt1 : k - b + 1 < pmrCycleLen x.initial.length := by omega
                    simp only [↓reduceIte, hlt1]; omega
                  · rw [ite_eq_right hkC]
                    cases hLook : pmrChainLookup pqs cl.length k with
                    | some val => rfl
                    | none =>
                      have hFinRev : finOfCfg hlen (reverse s ⟨e, by omega⟩) =
                          reverse sf ⟨e, he⟩ := finOfCfg_reverse hlen s e he
                      rw [hFinRev]
                      rcases pmr_vertex_cases hk with rfl | ⟨ek, hek, rk, hrk, rfl⟩ |
                          ⟨ek, hek, cik, hcik, rfl⟩ | ⟨ek, hek, cik, hcik, rfl⟩
                      · exact absurd rfl hk0
                      · have hekNe : (⟨ek, hek⟩ : Fin x.initial.length) ≠ ⟨e, he⟩ := by
                          intro hEq; have hekE : ek = e := congrArg Fin.val hEq; subst ek
                          exact hkC ⟨by omega, by omega⟩
                        rw [pmrIdleFn_cycle _ hek hrk, pmrIdleFn_cycle _ hek hrk]
                        simp [reverse, Function.update_of_ne hekNe]; rfl
                      · rw [pmrIdleFn_guard _ hek hcik, pmrIdleFn_guard _ hek hcik]
                      · rw [pmrIdleFn_rot _ hek hcik, pmrIdleFn_rot _ hek hcik]
        · exact absurd (pmr_inj hm1 hi hv' (hmrV.trans hmvQ.symm)) hiv
      · -- Other rotator `rV' ≠ rV`: impossible!
        exfalso
        have hRR' := pmrRot_range hei hcii
        have hmi : m.getD (pmrRot x.initial.length ei cii) 0 = pmrRot x.initial.length ei cii := by
          rw [hmIdleOf _ hi (by omega) (by omega) hSameR ?_ ?_, pmrIdleFn_rot sf hei hcii]
          · have hBR := pmrBase_add_range he (show pmrCycleLen x.initial.length - 1 <
              pmrCycleLen x.initial.length by omega)
            dsimp only [b]; omega
          · intro t ht hEq
            have hlitMem : cl.getD t (0, false) ∈ cl := by
              rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
            have hlitLt : (cl.getD t (0, false)).1 < x.initial.length := by
              have := (hclProp _ hlitMem).1; omega
            have hLR := pmrClausePQs_lit_range he hci ht hclLen hlitLt
            dsimp only at hLR; change _ = ((pmrClausePQs _ _ _ cl).getD _ _).1 at hEq; omega
        have hmvNe : m.getD v 0 ≠ pmrRot x.initial.length ei cii := fun h =>
          hiv (pmr_inj hm1 hi hv' (hmi.trans h.symm))
        obtain ⟨hlti, ⟨rv, hrv, rfl⟩, hmvQ⟩ :=
          idle_rot_swap_spec hv hlen hei hcii hiv hmi hmvNe he1 he2
        by_cases heiE : ei = e
        · subst ei
          rw [hmCyc rv hrv] at hmvQ
          set cli := (edgeClauses x.graph e).getD cii []
          have hcliMem : cli ∈ edgeClauses x.graph e := by
            dsimp only [cli]; rw [List.getD_eq_getElem _ _ hlti]; exact List.getElem_mem hlti
          obtain ⟨hcliLen, _, hcliProp⟩ := edgeClauses_clause_props hv (by omega) hcliMem
          cases hcliL : cli.length with
          | zero =>
            rw [hcliL, pmrClausePQs_getD_zero] at hmvQ
            have hG' := pmrGuard_range he hcii
            have hR1 := pmrBase_add_range he hrv
            by_cases hltP : rv < pos
            · rw [ite_eq_left hltP] at hmvQ
              have := pmrBase_add_range he (show rv + 1 < pmrCycleLen x.initial.length by omega)
              dsimp only [b] at hmvQ; omega
            · rw [ite_eq_right hltP] at hmvQ
              by_cases heqP : rv = pos
              · rw [ite_eq_left heqP] at hmvQ; dsimp only [rV] at hmvQ; omega
              · rw [ite_eq_right heqP] at hmvQ; dsimp only [b] at hmvQ; omega
          | succ ki =>
            rw [hcliL, pmrClausePQs_getD_lit x.initial.length e cii cli (by omega)] at hmvQ
            dsimp only at hmvQ
            have hlitMem' : cli.getD ki (0, false) ∈ cli := by
              rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
            have hlitLt' : (cli.getD ki (0, false)).1 < x.initial.length := by
              have := (hcliProp _ hlitMem').1; omega
            have hlitNe' : (cli.getD ki (0, false)).1 ≠ e := (hcliProp _ hlitMem').2.1
            have hPosB' :=
              pmrLitPos_strict_bounds (ne := x.initial.length) he hcii (by omega : ki < 4)
            by_cases hltP : rv < pos
            · rw [ite_eq_left hltP] at hmvQ
              have hEqC : pmrBase x.initial.length e + (rv + 1) =
                  pmrBase x.initial.length (cli.getD ki (0, false)).1 +
                  (pmrLitPos e cii ki + if (cli.getD ki (0, false)).2 then 1 else 0) := by
                dsimp only [b] at hmvQ; split_ifs at hmvQ ⊢ <;> omega
              exact hlitNe' (pmrBase_add_inj (by omega) (by split_ifs <;> omega) hEqC).1.symm
            · rw [ite_eq_right hltP] at hmvQ
              by_cases heqP : rv = pos
              · rw [ite_eq_left heqP] at hmvQ
                have hR1 := pmrBase_add_range hlitLt'
                  (by omega : pmrLitPos e cii ki < pmrCycleLen x.initial.length)
                have hR2 := pmrBase_add_range hlitLt'
                  (by omega : pmrLitPos e cii ki + 1 < pmrCycleLen x.initial.length)
                dsimp only [rV] at hmvQ; split_ifs at hmvQ <;> omega
              · rw [ite_eq_right heqP] at hmvQ
                have hEqC : pmrBase x.initial.length e + rv =
                    pmrBase x.initial.length (cli.getD ki (0, false)).1 +
                    (pmrLitPos e cii ki + if (cli.getD ki (0, false)).2 then 1 else 0) := by
                  dsimp only [b] at hmvQ; split_ifs at hmvQ ⊢ <;> omega
                exact hlitNe' (pmrBase_add_inj hrv (by split_ifs <;> omega) hEqC).1.symm
        · by_cases hvP : ∃ t < cl.length,
              pmrBase x.initial.length ei + rv = (pqs.getD (t + 1) (0, 0)).1
          · obtain ⟨t, ht, hvt⟩ := hvP
            rw [hvt, (hmp t ht).2] at hmvQ
            obtain ⟨heEq, _, _⟩ := q_eq_last_q_forces_same hv hlen he hlt
              (show t ≤ ((edgeClauses x.graph e).getD ci []).length by change t ≤ cl.length; omega)
              hei hlti hmvQ
            exact heiE heEq
          · push Not at hvP
            have hvR := pmrBase_add_range hei hrv
            have hvNotCe : ¬(b ≤ pmrBase x.initial.length ei + rv ∧
                pmrBase x.initial.length ei + rv < b + pmrCycleLen x.initial.length) := by
              rintro ⟨h1, h2⟩
              have hEq : pmrBase x.initial.length ei + rv =
                  pmrBase x.initial.length e + (pmrBase x.initial.length ei + rv - b) := by
                dsimp only [b]; omega
              exact heiE (pmrBase_add_inj hrv (by omega) hEq).1
            rw [hmIdleOf _ hv' (by omega) (by omega) (by omega) hvNotCe hvP] at hmvQ
            exact no_idle_cycle_to_last_q hv hlen sf hei hlti hrv hmvQ
    · -- `i = p_{t+1}` (`t < cl.length`): ALWAYS impossible in `rotating`!
      exfalso
      have hlitMem : cl.getD t (0, false) ∈ cl := by
        rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
      have hlitLt : (cl.getD t (0, false)).1 < x.initial.length := by
        have := (hclProp _ hlitMem).1; omega
      have hlitNe : (cl.getD t (0, false)).1 ≠ e := (hclProp _ hlitMem).2.1
      have hPosB := pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : t < 4)
      have hpiEq : (pqs.getD (t + 1) (0, 0)).1 =
          pmrBase x.initial.length (cl.getD t (0, false)).1 + pmrLitPos e ci t := by
        dsimp only [pqs]; rw [pmrClausePQs_getD_lit x.initial.length e ci cl ht]
      have hmiEq : m.getD (pqs.getD (t + 1) (0, 0)).1 0 = (pqs.getD t (0, 0)).2 := (hmp t ht).2
      have hmvLt : m.getD v 0 < pmrNumVerts x.initial.length := by
        have hLen1 : m.length = pmrNumVerts x.initial.length := hm1.length_eq
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hm1.lt_n (List.getElem_mem _)
      rcases pmr_vertex_cases hmvLt with hmv0 | ⟨eb, heb, rb, hrb, hmvC⟩ |
          ⟨eb, heb, cib, hcib, hmvG⟩ | ⟨eb, heb, cib, hcib, hmvR⟩
      · rw [hmv0] at he1
        exact no_lit_to_zero hv hlen he hlt
          (show t < ((edgeClauses x.graph e).getD ci []).length by change t < cl.length; omega) he1
      · rw [hpiEq, hmvC, edge_cycle_cycle x hv hlen hlitLt heb (by omega) hrb] at he1
        rcases he1 with ⟨hebEq, hrbEq⟩ | ⟨_, ⟨_, _, _, _, hEnd, _, _⟩ |
            ⟨e', he', ci', hlt', k', hk', _, hPosEq, hebEq, hrbEq⟩⟩
        · have hlitSat : sf ⟨(cl.getD t (0, false)).1, hlitLt⟩ = (cl.getD t (0, false)).2 := by
            obtain ⟨_, hEq⟩ := hSat t ht; exact hEq
          have hqtEq : (pqs.getD (t + 1) (0, 0)).2 =
              pmrBase x.initial.length (cl.getD t (0, false)).1 +
                (pmrLitPos e ci t + if (cl.getD t (0, false)).2 then 1 else 0) := by
            dsimp only [pqs]; rw [pmrClausePQs_getD_lit x.initial.length e ci cl ht]
            dsimp only; split_ifs <;> omega
          have hrbCase : rb = pmrLitPos e ci t ∨ rb = pmrLitPos e ci t + 1 := by
            rcases hrbEq with rfl | hrbEq
            · exact Or.inl rfl
            · rw [ite_eq_left (by omega)] at hrbEq; exact Or.inr hrbEq
          by_cases hmvQt : m.getD v 0 = (pqs.getD (t + 1) (0, 0)).2
          · by_cases hLast : t + 1 = cl.length
            · have hvEq : v = rV := pmr_inj hm1 hv' hrVLt (hmvQt.trans (by rw [hmrV, hLast]))
              subst hvEq; rw [hmiEq, edge_from_rot x hv hlen he hci] at he2
              rcases he2 with hEq | ⟨_, hEq⟩
              · cases ht0 : t with
                | zero => rw [ht0, pmrClausePQs_getD_zero] at hEq; omega
                | succ t' =>
                  rw [ht0] at hEq ht
                  have hlit0Mem : cl.getD t' (0, false) ∈ cl := by
                    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
                  have hlit0Lt : (cl.getD t' (0, false)).1 < x.initial.length := by
                    have := (hclProp _ hlit0Mem).1; omega
                  have hLR := pmrClausePQs_lit_range he hci (by omega : t' < cl.length) hclLen
                    hlit0Lt
                  dsimp only [pqs] at hEq; dsimp only at hLR; omega
              · obtain ⟨_, _, htEq⟩ := q_eq_last_q_forces_same hv hlen he hlt
                  (show t ≤ ((edgeClauses x.graph e).getD ci []).length by
                    change t ≤ cl.length; omega) he hlt hEq
                change t = cl.length at htEq; omega
            · have hp2 := hmp (t + 1) (by omega)
              have hvEq : v = (pqs.getD (t + 2) (0, 0)).1 :=
                pmr_inj hm1 hv' hp2.1 (hmvQt.trans hp2.2.symm)
              subst hvEq; rw [hmiEq] at he2
              exact no_lit_skip_edge hv hlen he hlt
                (show t + 1 < ((edgeClauses x.graph e).getD ci []).length by
                  change t + 1 < cl.length; omega) he2
          · let rOther := if (cl.getD t (0, false)).2 then pmrLitPos e ci t - 1
              else pmrLitPos e ci t + 1
            let u := pmrBase x.initial.length (cl.getD t (0, false)).1 + rOther
            have hrOtherLt : rOther < pmrCycleLen x.initial.length := by
              dsimp only [rOther]; split_ifs <;> omega
            have hrOtherMod : rOther % 3 ≠ 2 := by
              have hm3 := pmrLitPos_mod3 e ci t; dsimp only [rOther]; split_ifs <;> omega
            have huLt : u < pmrNumVerts x.initial.length := pmrBase_add_lt_numVerts hlitLt hrOtherLt
            have huR := pmrBase_add_range hlitLt hrOtherLt
            have huNotCe : ¬(b ≤ u ∧ u < b + pmrCycleLen x.initial.length) := by
              rintro ⟨h1, h2⟩
              have hEq : pmrBase x.initial.length (cl.getD t (0, false)).1 + rOther =
                  pmrBase x.initial.length e + (u - b) := by dsimp only [u, b]; omega
              exact hlitNe (pmrBase_add_inj hrOtherLt (by omega) hEq).1
            have huIdle : m.getD u 0 = m.getD v 0 := by
              rw [hmIdleOf u huLt (by omega) (by omega) (by omega) huNotCe ?_,
                pmrIdleFn_cycle sf hlitLt hrOtherLt, hlitSat, hmvC, ← hebEq]
              · dsimp only [rOther]
                rcases Bool.eq_false_or_eq_true (cl.getD t (0, false)).2 with hdir | hdir
                · simp only [hdir, ↓reduceIte] at hqtEq hmvQt ⊢
                  have hlt1 : pmrLitPos e ci t - 1 + 1 < pmrCycleLen x.initial.length := by omega
                  simp only [hlt1, ↓reduceIte]
                  rcases hrbCase with rfl | rfl
                  · congr 1; omega
                  · exact absurd (hmvC.trans (by rw [← hebEq, hqtEq])) hmvQt
                · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hqtEq hmvQt ⊢
                  rcases hrbCase with rfl | rfl
                  · exact absurd (hmvC.trans (by rw [← hebEq, hqtEq]; simp)) hmvQt
                  · rfl
              · intro t' ht' hEq
                rw [pmrClausePQs_getD_lit x.initial.length e ci cl ht'] at hEq
                dsimp only at hEq
                have hPos' :=
                  pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : t' < 4)
                have hMod' := pmrLitPos_mod3 e ci t'
                have := (pmrBase_add_inj hrOtherLt (by omega) hEq).2; omega
            have hvEq : v = u := pmr_inj hm1 hv' huLt huIdle.symm
            subst hvEq; rw [hmiEq] at he2
            exact no_lit_neighbor_to_prev_q hv hlen he hlt
              (show t < ((edgeClauses x.graph e).getD ci []).length by change t < cl.length; omega)
              hrOtherLt (by dsimp only [rOther]; split_ifs <;> simp) he2
        · rcases hEnd with h | h <;> omega
        · have hci' : ci' < 16 := lt_of_lt_of_le hlt' (edgeClauses_length_le x.graph e')
          have hcl'Len : ((edgeClauses x.graph e').getD ci' []).length ≤ 4 := by
            have hmem : (edgeClauses x.graph e').getD ci' [] ∈ edgeClauses x.graph e' := by
              rw [List.getD_eq_getElem _ _ hlt']; exact List.getElem_mem hlt'
            exact (edgeClauses_clause_props hv (by omega) hmem).1
          obtain ⟨he'Eq, hci'Eq, hkEq⟩ := pmrLitPos_inj hci hci' (by omega) (by omega) hPosEq
          subst e'; subst ci'
          have hmvQt : m.getD v 0 = (pqs.getD t (0, 0)).2 := by
            rw [hmvC, ← hebEq, hrbEq, show t = k' + 1 by omega]
            dsimp only [pqs]; rw [pmrClausePQs_getD_lit x.initial.length e ci cl (by omega)]
            dsimp only [cl]; split_ifs <;> omega
          exact absurd (pmr_inj hm1 hi hv' (hmiEq.trans hmvQt.symm)) hiv
      · rw [hmvG] at he1
        obtain ⟨rfl, rfl, rfl⟩ := lit_to_guard_forces_zero hv hlen he hlt
          (show t < ((edgeClauses x.graph e).getD ci []).length by change t < cl.length; omega)
          heb hcib he1
        have hmiG : m.getD (pqs.getD 1 (0, 0)).1 0 = gV := by
          rw [hmiEq, pmrClausePQs_getD_zero]
        exact absurd (pmr_inj hm1 hi hv' (hmiG.trans hmvG.symm)) hiv
      · rw [hpiEq, hmvR, edge_to_rot x hv hlen heb hcib] at he1
        have hpR :=
          pmrBase_add_range hlitLt (by omega : pmrLitPos e ci t < pmrCycleLen x.initial.length)
        have hRR' := pmrRot_range heb hcib
        rcases he1 with h | ⟨hltb, rb, hrb, hEq⟩
        · omega
        · have hebEq : eb = (cl.getD t (0, false)).1 :=
            (pmrBase_add_inj (by omega) hrb hEq).1.symm
          have hrNe : pmrRot x.initial.length eb cib ≠ rV := fun h =>
            hlitNe (hebEq.symm.trans (pmrRot_inj hcib hci h).1)
          have hmrV' : m.getD (pmrRot x.initial.length eb cib) 0 =
              pmrRot x.initial.length eb cib := by
            rw [hmIdleOf _ (pmrRot_lt_numVerts heb hcib) (by omega) (by omega) hrNe ?_ ?_,
              pmrIdleFn_rot sf heb hcib]
            · have hBR := pmrBase_add_range he (show pmrCycleLen x.initial.length - 1 <
                pmrCycleLen x.initial.length by omega)
              dsimp only [b]; omega
            · intro t' ht' hEq'
              have hlit'Mem : cl.getD t' (0, false) ∈ cl := by
                rw [List.getD_eq_getElem _ _ ht']; exact List.getElem_mem ht'
              have hlit'Lt : (cl.getD t' (0, false)).1 < x.initial.length := by
                have := (hclProp _ hlit'Mem).1; omega
              have hLR := pmrClausePQs_lit_range he hci ht' hclLen hlit'Lt
              dsimp only at hLR; change _ = ((pmrClausePQs _ _ _ cl).getD _ _).1 at hEq'; omega
          have hvEq : v = pmrRot x.initial.length eb cib :=
            pmr_inj hm1 hv' (pmrRot_lt_numVerts heb hcib) (hmvR.trans hmrV'.symm)
          subst hvEq; rw [hmiEq] at he2
          have he1Back : (((pmrClausePQs x.initial.length e ci cl).getD (t + 1) (0, 0)).1,
              pmrRot x.initial.length eb cib) ∈ (buildPMRInst x).edges := by
            rw [hpiEq, edge_to_rot x hv hlen heb hcib]
            exact Or.inr ⟨hltb, rb, hrb, hEq⟩
          exact no_lit_rot_swap hv hlen he hlt
            (show t < ((edgeClauses x.graph e).getD ci []).length by change t < cl.length; omega)
            heb hcib he1Back he2
  -- Next tier: `b + pos` (knowing `¬IsPriority v` so `v ≠ rV`!).
  have hAtPos : ∀ v, v < pmrNumVerts x.initial.length → b + pos ≠ v → ¬IsPriority v →
      (b + pos, m.getD v 0) ∈ (buildPMRInst x).edges →
      (v, m.getD (b + pos) 0) ∈ (buildPMRInst x).edges →
      m'.getD (b + pos) 0 = m.getD v 0 → m'.getD v 0 = m.getD (b + pos) 0 →
      (∀ k < pmrNumVerts x.initial.length, k ≠ b + pos → k ≠ v → m'.getD k 0 = m.getD k 0) →
      ValidPMRState x hlen m' := by
    intro v hv' hiv hvNotP he1 he2 hsw1 hsw2 hrest
    rw [hmbpos, edge_to_rot x hv hlen he hci] at he2
    rcases he2 with rfl | ⟨_, rv, hrv, rfl⟩
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨e, he, ci, hci, rfl⟩))) hvNotP
    · have hrvNe : rv ≠ pos := fun h => hiv (by simp [b, h])
      rw [hmCyc rv hrv, ite_eq_right hrvNe] at he1
      split_ifs at he1 with hltP
      · have he1' : (pmrBase x.initial.length e + pos, pmrBase x.initial.length e + (rv + 1)) ∈
            (buildPMRInst x).edges := by simpa only [b, Nat.add_assoc] using he1
        rw [edge_cycle_same x hv hlen he hpos (by omega)] at he1'
        have hrvEq : rv + 1 = pos := by
          rcases he1' with h | h
          · omega
          · split_ifs at h; omega
        refine ValidPMRState.rotating s hReach e he hsF ci hlt rv hrv hSat m' hLen2
          (swap_eq_fn hmEq hsw1 hsw2 hrest hbposLt hv' ?_ ?_ ?_)
        · rw [← hmEq _ hv', hmCyc rv hrv, ite_eq_left hltP]
          rw [pmrRotatingFn_eq]; dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]
          have h1 : ¬(b + pos - b < rv) := by omega
          have h2 : ¬(b + pos - b = rv) := by omega
          rw [ite_eq_right h1, ite_eq_right h2]; omega
        · rw [← hmEq _ hbposLt, hmbpos]
          rw [pmrRotatingFn_eq]; dsimp only
          have hvR := pmrBase_add_range he hrv
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]
          have h1 : ¬(b + rv - b < rv) := by omega
          have h2 : b + rv - b = rv := by omega
          rw [ite_eq_right h1, ite_eq_left h2]
        · intro k _ hk1 hk2
          simp_rw [pmrRotatingFn_eq]
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [ite_eq_right hk0, ite_eq_right hk0]
            by_cases hkG : k = gV
            · rw [ite_eq_left hkG, ite_eq_left hkG]
            · rw [ite_eq_right hkG, ite_eq_right hkG]
              by_cases hkR : k = rV
              · rw [ite_eq_left hkR, ite_eq_left hkR]
              · rw [ite_eq_right hkR, ite_eq_right hkR]
                by_cases hkC : b ≤ k ∧ k < b + pmrCycleLen x.initial.length
                · rw [ite_eq_left hkC, ite_eq_left hkC]
                  have hne1 : k - b ≠ pos := by omega
                  have hne2 : k - b ≠ rv := by omega
                  split_ifs <;> omega
                · rw [ite_eq_right hkC, ite_eq_right hkC]
      · rw [edge_cycle_same x hv hlen he hpos hrv] at he1
        have hrvEq : rv = pos + 1 := by
          rcases he1 with h | h
          · omega
          · split_ifs at h <;> omega
        refine ValidPMRState.rotating s hReach e he hsF ci hlt rv hrv hSat m' hLen2
          (swap_eq_fn hmEq hsw1 hsw2 hrest hbposLt hv' ?_ ?_ ?_)
        · rw [← hmEq _ hv', hmCyc rv hrv, ite_eq_right hltP, ite_eq_right hrvNe]
          rw [pmrRotatingFn_eq]; dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]
          have h1 : b + pos - b < rv := by omega
          rw [ite_eq_left h1]; omega
        · rw [← hmEq _ hbposLt, hmbpos]
          rw [pmrRotatingFn_eq]; dsimp only
          have hvR := pmrBase_add_range he hrv
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]
          have h1 : ¬(b + rv - b < rv) := by omega
          have h2 : b + rv - b = rv := by omega
          rw [ite_eq_right h1, ite_eq_left h2]
        · intro k _ hk1 hk2
          simp_rw [pmrRotatingFn_eq]
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [ite_eq_right hk0, ite_eq_right hk0]
            by_cases hkG : k = gV
            · rw [ite_eq_left hkG, ite_eq_left hkG]
            · rw [ite_eq_right hkG, ite_eq_right hkG]
              by_cases hkR : k = rV
              · rw [ite_eq_left hkR, ite_eq_left hkR]
              · rw [ite_eq_right hkR, ite_eq_right hkR]
                by_cases hkC : b ≤ k ∧ k < b + pmrCycleLen x.initial.length
                · rw [ite_eq_left hkC, ite_eq_left hkC]
                  have hne1 : k - b ≠ pos := by omega
                  have hne2 : k - b ≠ rv := by omega
                  split_ifs <;> omega
                · rw [ite_eq_right hkC, ite_eq_right hkC]
  -- Dispatch all vertices: `IsPriority`, `b + pos`, or `b + ra` (`ra < pos`)!
  refine wlog_active_swap hStep
    (fun a => IsPriority a ∨ a = b + pos ∨ ∃ ra < pos, a = b + ra)
    (fun i j hi hj hij hiN hjN he1 he2 => by
      have hIdle (a : ℕ) (ha : a < pmrNumVerts x.initial.length)
          (hN : ¬(IsPriority a ∨ a = b + pos ∨ ∃ ra < pos, a = b + ra)) :
          ∃ ea < x.initial.length, ∃ ra < pmrCycleLen x.initial.length,
            a = pmrBase x.initial.length ea + ra ∧
            m.getD a 0 = pmrIdleFn x.initial.length sf a := by
        rcases pmr_vertex_cases ha with rfl | ⟨ea, hea, ra, hra, rfl⟩ |
            ⟨ea, hea, cia, hcia, rfl⟩ | ⟨ea, hea, cia, hcia, rfl⟩
        · exact absurd (Or.inl (Or.inl rfl)) hN
        · by_cases heaE : ea = e
          · subst ea
            have hgt : pos < ra := by
              by_contra hle
              by_cases hltP : ra < pos
              · exact hN (Or.inr (Or.inr ⟨ra, hltP, rfl⟩))
              · exact hN (Or.inr (Or.inl (by dsimp only [b]; omega)))
            refine ⟨e, he, ra, hra, rfl, ?_⟩
            rw [hmCyc ra hra, ite_eq_right (by omega), ite_eq_right (by omega),
              pmrIdleFn_cycle sf he hra, hsfF]; simp [b]
          · refine ⟨ea, hea, ra, hra, rfl, hmIdleOf _ ha ?_ ?_ ?_ ?_ ?_⟩
            · have := pmrBase_add_range hea hra; omega
            · have := pmrBase_add_range hea hra; omega
            · have := pmrBase_add_range hea hra; omega
            · rintro ⟨h1, h2⟩
              have hEq : pmrBase x.initial.length ea + ra =
                  pmrBase x.initial.length e + (pmrBase x.initial.length ea + ra - b) := by
                dsimp only [b]; omega
              exact heaE (pmrBase_add_inj hra (by omega) hEq).1
            · intro t ht h; exact hN (Or.inl (Or.inr (Or.inr (Or.inr ⟨t, ht, h⟩))))
        · exact absurd (Or.inl (Or.inr (Or.inl ⟨ea, hea, cia, hcia, rfl⟩))) hN
        · exact absurd (Or.inl (Or.inr (Or.inr (Or.inl ⟨ea, hea, cia, hcia, rfl⟩)))) hN
      exact no_both_idle_cycle hv hlen sf hij (hIdle i hi hiN) (hIdle j hj hjN) he1 he2)
    (fun i v hi hv' hiv hiAct he1 he2 hsw1 hsw2 hrest => ?_)
  rcases hiAct with hiP | rfl | ⟨ra, hraPos, rfl⟩
  · exact hPriority i v hi hv' hiv hiP he1 he2 hsw1 hsw2 hrest
  · by_cases hvP : IsPriority v
    · exact hPriority v (b + pos) hv' hi hiv.symm hvP he2 he1 hsw2 hsw1
        (fun k hk hkv hki => hrest k hk hki hkv)
    · exact hAtPos v hv' hiv hvP he1 he2 hsw1 hsw2 hrest
  · by_cases hvP : IsPriority v
    · exact hPriority v (b + ra) hv' hi hiv.symm hvP he2 he1 hsw2 hsw1
        (fun k hk hkv hki => hrest k hk hki hkv)
    · by_cases hvPos : v = b + pos
      · subst hvPos
        exact hAtPos (b + ra) hi hiv.symm (by
          rintro (h | ⟨ea, hea, cia, hcia, h⟩ | ⟨ea, hea, cia, hcia, h⟩ | ⟨t, ht, h⟩)
          · have := pmrBase_add_range he (show ra < pmrCycleLen x.initial.length by omega); omega
          · have := pmrBase_add_range he (show ra < pmrCycleLen x.initial.length by omega)
            have := pmrGuard_range hea hcia; omega
          · have := pmrBase_add_range he (show ra < pmrCycleLen x.initial.length by omega)
            have := pmrRot_range hea hcia; omega
          · have hlitMem : cl.getD t (0, false) ∈ cl := by
              rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
            have hlitNe : (cl.getD t (0, false)).1 ≠ e := (hclProp _ hlitMem).2.1
            have hPosB := pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : t < 4)
            rw [pmrClausePQs_getD_lit x.initial.length e ci cl ht] at h
            dsimp only at h
            exact hlitNe (pmrBase_add_inj (by omega) (by omega) h).1.symm)
          he2 he1 hsw2 hsw1 (fun k hk hkv hki => hrest k hk hki hkv)
      · -- `i = b + ra` (`ra < pos`) and `v ∉ IsPriority ∪ {b + pos}`: impossible!
        exfalso
        have hmi : m.getD (b + ra) 0 = b + ra + 1 := by
          rw [hmCyc ra (by omega), ite_eq_left hraPos]
        rcases pmr_vertex_cases hv' with rfl | ⟨ev, hev, rv, hrv, rfl⟩ |
            ⟨ev, hev, civ, hciv, rfl⟩ | ⟨ev, hev, civ, hciv, rfl⟩
        · exact hvP (Or.inl rfl)
        · by_cases hevE : ev = e
          · subst ev
            have hrvNePos : rv ≠ pos := fun h => hvPos (by simp [b, h])
            have hrvNeRa : ra ≠ rv := fun h => hiv (by simp [b, h])
            rw [hmCyc rv hrv, ite_eq_right hrvNePos] at he1
            rw [hmi] at he2
            have he2' : (pmrBase x.initial.length e + rv, pmrBase x.initial.length e + (ra + 1)) ∈
                (buildPMRInst x).edges := by simpa only [b, Nat.add_assoc] using he2
            rw [edge_cycle_same x hv hlen he hrv (by omega)] at he2'
            split_ifs at he1 with hrvPos
            · have he1' : (pmrBase x.initial.length e + ra,
                  pmrBase x.initial.length e + (rv + 1)) ∈ (buildPMRInst x).edges := by
                simpa only [b, Nat.add_assoc] using he1
              rw [edge_cycle_same x hv hlen he (by omega) (by omega)] at he1'
              rcases he1' with h1 | h1 <;> rcases he2' with h2 | h2 <;>
                (try split_ifs at h1 h2) <;> omega
            · rw [edge_cycle_same x hv hlen he (by omega) hrv] at he1
              rcases he1 with h1 | h1 <;> rcases he2' with h2 | h2 <;>
                (try split_ifs at h1 h2) <;> omega
          · have hmvIdle : m.getD (pmrBase x.initial.length ev + rv) 0 =
                pmrIdleFn x.initial.length sf (pmrBase x.initial.length ev + rv) := by
              have hvR := pmrBase_add_range hev hrv
              refine hmIdleOf _ hv' (by omega) (by omega) (by omega) ?_ ?_
              · rintro ⟨h1, h2⟩
                have hEq : pmrBase x.initial.length ev + rv =
                    pmrBase x.initial.length e + (pmrBase x.initial.length ev + rv - b) := by
                  dsimp only [b]; omega
                exact hevE (pmrBase_add_inj hrv (by omega) hEq).1
              · intro t ht h; exact hvP (Or.inr (Or.inr (Or.inr ⟨t, ht, h⟩)))
            rw [hmvIdle, pmrIdleFn_cycle sf hev hrv] at he1
            rw [hmi] at he2
            let rv' := if sf ⟨ev, hev⟩ then
              (if rv + 1 < pmrCycleLen x.initial.length then rv + 1 else 0) else rv
            have hrv' : rv' < pmrCycleLen x.initial.length := by
              dsimp only [rv']; split_ifs <;> omega
            have he1' : (pmrBase x.initial.length e + ra, pmrBase x.initial.length ev + rv') ∈
                (buildPMRInst x).edges := by
              dsimp only [rv'] at he1 ⊢; split_ifs at he1 ⊢ <;> exact he1
            have he2' : (pmrBase x.initial.length ev + rv, pmrBase x.initial.length e + (ra + 1)) ∈
                (buildPMRInst x).edges := by simpa only [b, Nat.add_assoc] using he2
            rw [edge_cycle_cycle x hv hlen he hev (by omega) hrv'] at he1'
            rw [edge_cycle_cycle x hv hlen hev he hrv (by omega)] at he2'
            rcases he1' with ⟨h, _⟩ | ⟨_, h1⟩
            · exact hevE h.symm
            · rcases he2' with ⟨h, _⟩ | ⟨_, h2⟩
              · exact hevE h
              · rcases h1 with ⟨_, _, _, _, hraEnd, _, _⟩ |
                    ⟨e1, he1L, ci1, hlt1, k1, hk1, _, hraEq, _, hrv'Eq⟩
                · have hra0 : ra = 0 := by rcases hraEnd with rfl | h <;> omega
                  rcases h2 with ⟨ci2, hlt2, k2, hk2, _, _, h1Eq⟩ |
                      ⟨e2, he2L, ci2, hlt2, k2, hk2, _, _, _, h1Eq⟩
                  · have hci2 : ci2 < 16 := lt_of_lt_of_le hlt2 (edgeClauses_length_le x.graph ev)
                    have hcl2Len : ((edgeClauses x.graph ev).getD ci2 []).length ≤ 4 := by
                      have hmem :
                          (edgeClauses x.graph ev).getD ci2 [] ∈ edgeClauses x.graph ev := by
                        rw [List.getD_eq_getElem _ _ hlt2]; exact List.getElem_mem hlt2
                      exact (edgeClauses_clause_props hv (by omega) hmem).1
                    have hB2 := pmrLitPos_strict_bounds (ne := x.initial.length) hev hci2
                      (by omega : k2 < 4)
                    split_ifs at h1Eq <;> omega
                  · have hci2 : ci2 < 16 := lt_of_lt_of_le hlt2 (edgeClauses_length_le x.graph e2)
                    have hcl2Len : ((edgeClauses x.graph e2).getD ci2 []).length ≤ 4 := by
                      have hmem :
                          (edgeClauses x.graph e2).getD ci2 [] ∈ edgeClauses x.graph e2 := by
                        rw [List.getD_eq_getElem _ _ hlt2]; exact List.getElem_mem hlt2
                      exact (edgeClauses_clause_props hv (by omega) hmem).1
                    have hB2 := pmrLitPos_strict_bounds (ne := x.initial.length) he2L hci2
                      (by omega : k2 < 4)
                    split_ifs at h1Eq <;> omega
                · have hci1 : ci1 < 16 := lt_of_lt_of_le hlt1 (edgeClauses_length_le x.graph e1)
                  have hcl1Len : ((edgeClauses x.graph e1).getD ci1 []).length ≤ 4 := by
                    have hmem : (edgeClauses x.graph e1).getD ci1 [] ∈ edgeClauses x.graph e1 := by
                      rw [List.getD_eq_getElem _ _ hlt1]; exact List.getElem_mem hlt1
                    exact (edgeClauses_clause_props hv (by omega) hmem).1
                  have hB1 := pmrLitPos_strict_bounds (ne := x.initial.length) he1L hci1
                    (by omega : k1 < 4)
                  have hB1' := pmrLitPos_strict_bounds (ne := x.initial.length) he1L hci1
                    (by omega : k1 + 1 < 4)
                  have hrvNotEnd : rv ≠ 0 ∧ rv ≠ pmrCycleLen x.initial.length - 1 := by
                    dsimp only [rv'] at hrv'Eq; split_ifs at hrv'Eq <;> omega
                  rcases h2 with ⟨_, _, _, _, hrvEnd, _, _⟩ |
                      ⟨e2, he2L, ci2, hlt2, k2, hk2, _, hrvEq, _, hra1Eq⟩
                  · rcases hrvEnd with h | h <;> omega
                  · have hci2 : ci2 < 16 := lt_of_lt_of_le hlt2 (edgeClauses_length_le x.graph e2)
                    have hcl2Len : ((edgeClauses x.graph e2).getD ci2 []).length ≤ 4 := by
                      have hmem :
                          (edgeClauses x.graph e2).getD ci2 [] ∈ edgeClauses x.graph e2 := by
                        rw [List.getD_eq_getElem _ _ hlt2]; exact List.getElem_mem hlt2
                      exact (edgeClauses_clause_props hv (by omega) hmem).1
                    have hrvMod : rv % 3 = 2 := by rw [hrvEq]; exact pmrLitPos_mod3 _ _ _
                    have hpos1Mod : pmrLitPos e1 ci1 k1 % 3 = 2 := pmrLitPos_mod3 _ _ _
                    have hEq1 : pmrLitPos e2 ci2 (k2 + 1) = pmrLitPos e1 ci1 k1 := by
                      dsimp only [rv'] at hrv'Eq; rw [hrvEq] at hrv'Eq
                      split_ifs at hrv'Eq <;> omega
                    obtain ⟨rfl, rfl, hkEq1⟩ :=
                      pmrLitPos_inj hci1 hci2 (by omega) (by omega) hEq1.symm
                    rw [hraEq] at hra1Eq
                    obtain ⟨_, _, hkEq2, _⟩ := pmrLitPos_near_inj hci1 hci1 (by omega) (by omega)
                      (by omega : 1 ≤ 1) (by split_ifs <;> omega) hra1Eq
                    omega
        · exact hvP (Or.inr (Or.inl ⟨ev, hev, civ, hciv, rfl⟩))
        · exact hvP (Or.inr (Or.inr (Or.inl ⟨ev, hev, civ, hciv, rfl⟩)))

/-- `ValidPMRState` is preserved by every 4-cycle flip in `buildPMRInst x`. -/
private theorem ValidPMRState.step {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    (hLeg0 : x.graph.graph.Legal (x.graph.config x.initial))
    {m m' : List ℕ} (hV : ValidPMRState x hlen m) (hStep : (buildPMRInst x).PMRStep m m') :
    ValidPMRState x hlen m' := by
  cases hV with
  | idle s hReach _ _ hmEq => exact step_from_idle hv hlen hReach hmEq hStep
  | entered s hReach e he _ _ hmEq => exact step_from_entered hv hlen hReach he hmEq hStep
  | locked s hReach e he ci hlt j hj hSat _ _ hmEq =>
    exact step_from_locked hv hlen hLeg0 hReach he hlt hj hSat hmEq hStep
  | rotating s hReach e he hsF ci hlt pos hpos hSat _ _ hmEq =>
    exact step_from_rotating hv hlen hLeg0 hReach he hsF hlt hpos hSat hmEq hStep

/-- **Soundness**: `PMRStep` reachability from `initial` to `target` in `buildPMRInst x` implies
NCL reachability from `x.graph.config x.initial` to `x.graph.config x.target`. -/
private theorem pmrReach_to_nclReach {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    (hLeg0 : x.graph.graph.Legal (x.graph.config x.initial))
    (hReach : Relation.ReflTransGen (buildPMRInst x).PMRStep
      (buildPMRInst x).initial (buildPMRInst x).target) :
    x.graph.graph.Reachable (x.graph.config x.initial) (x.graph.config x.target) := by
  have hInit : ValidPMRState x hlen (buildPMRInst x).initial := by
    refine ValidPMRState.idle (x.graph.config x.initial) .refl _
      (pmrIdleMatching_length _ _) fun a ha => ?_
    change (pmrIdleMatching x.initial.length x.initial).getD a 0 = _
    rw [List.getD_eq_getElem _ _ (by rw [pmrIdleMatching_length]; exact ha),
      pmrIdleMatching_getElem]
    rfl
  have hInv : ∀ {m}, Relation.ReflTransGen (buildPMRInst x).PMRStep
      (buildPMRInst x).initial m → ValidPMRState x hlen m := by
    intro m hr
    induction hr with
    | refl => exact hInit
    | tail _ hstep ih => exact ih.step hv hlen hLeg0 hstep
  have hTgt := hInv hReach
  have h0Lt : 0 < pmrNumVerts x.initial.length := by rw [pmrNumVerts_eq]; omega
  have hTgt0 : (buildPMRInst x).target.getD 0 0 = 0 := by
    change (pmrIdleMatching x.initial.length x.target).getD 0 0 = 0
    rw [List.getD_eq_getElem _ _ (by rw [pmrIdleMatching_length]; exact h0Lt),
      pmrIdleMatching_getElem, pmrIdleFn_zero]
  cases hTgt with
  | idle s hR _ _ hmEq =>
    have hSameFn : ∀ a < pmrNumVerts x.initial.length,
        pmrIdleFn x.initial.length (finOfCfg hlen s) a =
        pmrIdleFn x.initial.length (finOfCfg hlen (x.graph.config x.target)) a := by
      intro a ha
      rw [← hmEq a ha]
      change (pmrIdleMatching x.initial.length x.target).getD a 0 = _
      rw [List.getD_eq_getElem _ _ (by rw [pmrIdleMatching_length]; exact ha),
        pmrIdleMatching_getElem]
      rfl
    have hEqCfg : s = x.graph.config x.target := finOfCfg_inj hlen (pmrIdleFn_inj_config hSameFn)
    exact hEqCfg ▸ hR
  | entered _ _ e _ _ _ hmEq =>
    have := hmEq 0 h0Lt; rw [hTgt0] at this; simp [pmrEnteredFn_eq, pmrBase_eq] at this; omega
  | locked _ _ e _ _ _ _ _ _ _ _ hmEq =>
    have := hmEq 0 h0Lt; rw [hTgt0] at this; simp [pmrLockedFn_eq, pmrBase_eq] at this; omega
  | rotating _ _ e _ _ _ _ _ _ _ _ _ hmEq =>
    have := hmEq 0 h0Lt; rw [hTgt0] at this; simp [pmrRotatingFn_eq, pmrBase_eq] at this; omega

end RotatingAndMain

/-! ### Main PSPACE-Completeness Theorem for `PMRLang` -/

/-- Exact yes/no equivalence between `Cslib.Complexity.NCL.AndOrNCL` and `PMRLang` under
`andOrNCLToPMR`. -/
theorem mem_andOrNCLToPMR_iff (x : AndOrNCL.Instance) :
    x ∈ AndOrNCL ↔ andOrNCLToPMR x ∈ PMRLang := by
  rw [andOrNCLToPMR_eq]
  by_cases hx : checkNCLConfigInput x = true
  · rw [ite_eq_left hx]
    obtain ⟨hv, hlen1, hlen2, hLeg0, _⟩ := (checkNCLConfigInput_eq_true_iff x).1 hx
    have hValid := buildPMRInst_valid x hx
    constructor
    · rintro ⟨_, _, _, _, hReach⟩
      refine ⟨hValid, ?_⟩
      have hPMR := nclReach_to_pmrReach x hv hlen1 hReach
      have hInitEq : (buildPMRInst x).initial =
          pmrMatchOfFn x.initial.length
            (pmrIdleFn x.initial.length (finOfCfg hlen1 (x.graph.config x.initial))) := by
        change pmrIdleMatching x.initial.length x.initial = _
        rw [pmrIdleMatching_eq_ofFn]; rfl
      have hTgtEq : (buildPMRInst x).target =
          pmrMatchOfFn x.initial.length
            (pmrIdleFn x.initial.length (finOfCfg hlen1 (x.graph.config x.target))) := by
        change pmrIdleMatching x.initial.length x.target = _
        rw [pmrIdleMatching_eq_ofFn]; rfl
      rw [hInitEq, hTgtEq]
      exact hPMR
    · rintro ⟨_, hReach⟩
      exact ⟨hv, hlen1, hlen2, hLeg0, pmrReach_to_nclReach hv hlen1 hLeg0 hReach⟩
  · have hxF : checkNCLConfigInput x = false := by cases h : checkNCLConfigInput x <;> simp_all
    rw [ite_eq_right hx]
    constructor
    · rintro ⟨hv, hlen1, hlen2, hLeg0, hReach⟩
      have hLegT : x.graph.graph.Legal (x.graph.config x.target) :=
        ncl_reachable_legal hLeg0 hReach
      have hT : checkNCLConfigInput x = true :=
        (checkNCLConfigInput_eq_true_iff x).2 ⟨hv, hlen1, hlen2, hLeg0, hLegT⟩
      rw [hxF] at hT; exact Bool.noConfusion hT
    · intro hMem; exact absurd hMem noPMRInst_not_mem

/-- `AndOrNCL` polynomial-time reduces to `PMRLang`. -/
theorem polyTimeReducible_AndOrNCL_PMR :
    PolyTimeReducible encAndOrNCL encPMRInstance AndOrNCL PMRLang :=
  ⟨andOrNCLToPMR, computableInPolyTime_andOrNCLToPMR, mem_andOrNCLToPMR_iff⟩

/-- **PSPACE-Completeness of Perfect Matching Reconfiguration (`PMRLang`, Definition 5.1)**:
deciding whether two perfect matchings of a finite bipartite graph are connected by 4-cycle flips
is `PSPACEComplete` (proved unconditionally under standard Lean axioms). -/
theorem pmr_pspaceComplete : PSPACEComplete encPMRInstance PMRLang :=
  ⟨pmrLang_mem_PSPACE, AndOrNCL_pspaceHard.trans polyTimeReducible_AndOrNCL_PMR⟩

end Papers.arxiv_2410_14421
