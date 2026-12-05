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

public import Papers.arxiv_2410_14421.PMRComplete
import Mathlib.Data.List.GetD

/-!
# Soundness Step Lemmas (`idle`, `entered`, `locked`) for `buildPMRInst`

This module proves that any `PMRStep` from an `idle`, `entered`, or `locked` state of
`ValidPMRState` preserves `ValidPMRState`.

## Main results

* `step_from_idle`: any 4-cycle flip from `idle s` enters some cycle `C_e`.
* `step_from_entered`: any 4-cycle flip from `entered s e` returns to `idle s` or locks guard `0`
  of some clause `(e, ci)`.
* `step_from_locked`: any 4-cycle flip from `locked s e ci j` unlocks `j - 1` (or `entered`),
  locks literal `j` (certifying `s` satisfies literal `j`), or locks `rot` into `rotating`.
-/

public section

namespace Papers.arxiv_2410_14421

open Cslib.Complexity
open Cslib.Complexity.NCL

/-- Helper: `pmrBase ne e1 = pmrBase ne e2` implies `e1 = e2`. -/
private theorem pmrBase_inj {ne e1 e2 : ℕ} (h : pmrBase ne e1 = pmrBase ne e2) : e1 = e2 := by
  have hL := pmrCycleLen_pos ne
  exact (pmrBase_add_inj (r1 := 0) (r2 := 0) (by omega) (by omega)
    (((Nat.add_zero _).trans h).trans (Nat.add_zero _).symm)).1

/-- Helper: `pmrBase ne e1 = pmrBase ne e2 + r2` implies `e1 = e2 ∧ r2 = 0`. -/
private theorem pmrBase_eq_add_inj {ne e1 e2 r2 : ℕ} (hr2 : r2 < pmrCycleLen ne)
    (h : pmrBase ne e1 = pmrBase ne e2 + r2) : e1 = e2 ∧ r2 = 0 := by
  have hL := pmrCycleLen_pos ne
  obtain ⟨h1, h2⟩ := pmrBase_add_inj (r1 := 0) (by omega) hr2 ((Nat.add_zero _).symm.trans h)
  exact ⟨h1, h2.symm⟩

/-- Helper: `pmrBase ne e1 + r1 = pmrBase ne e2` implies `e1 = e2 ∧ r1 = 0`. -/
private theorem pmrBase_add_eq_inj {ne e1 e2 r1 : ℕ} (hr1 : r1 < pmrCycleLen ne)
    (h : pmrBase ne e1 + r1 = pmrBase ne e2) : e1 = e2 ∧ r1 = 0 := by
  obtain ⟨h1, h2⟩ := pmrBase_eq_add_inj hr1 h.symm
  exact ⟨h1.symm, h2⟩

/-- Helper: if `xe` connects to `pmrGuard ej cij`, then `ej = e`. -/
private theorem exit_to_guard_eq {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    {e ej cij : ℕ} (he : e < x.initial.length) (hej : ej < x.initial.length)
    (hltj : cij < (edgeClauses x.graph ej).length) (dir : Bool)
    (hEdge : (pmrExitVertex x.initial.length e dir, pmrGuard x.initial.length ej cij) ∈
      (buildPMRInst x).edges) : ej = e := by
  have hL := pmrCycleLen_pos x.initial.length
  have hcij : cij < 16 := lt_of_lt_of_le hltj (edgeClauses_length_le x.graph ej)
  have hToG := edge_to_guard x hv hlen hej hcij _ hEdge
  have hGR := pmrGuard_range hej hcij
  have hxeR : 1 ≤ pmrExitVertex x.initial.length e dir ∧
      pmrExitVertex x.initial.length e dir <
        1 + x.initial.length * pmrCycleLen x.initial.length := by
    rw [pmrExitVertex_eq]; split_ifs
    · exact pmrBase_add_range he (by omega)
    · simpa using pmrBase_add_range he (show 0 < pmrCycleLen x.initial.length by omega)
  rcases hToG with hEq | ⟨_, hEq | hEq | hEq⟩
  · omega
  · simp_rw [pmrExitVertex_eq] at hEq; split_ifs at hEq
    · exact (pmrBase_add_eq_inj (by omega) hEq).1.symm
    · exact (pmrBase_inj hEq).symm
  · simp_rw [pmrExitVertex_eq] at hEq; split_ifs at hEq
    · exact (pmrBase_add_inj (by omega) (by omega) hEq).1.symm
    · exact (pmrBase_eq_add_inj (by omega) hEq).1.symm
  · let clj := (edgeClauses x.graph ej).getD cij []
    cases hclL : clj.length with
    | zero =>
      have h1 : ((pmrClausePQs x.initial.length ej cij clj).getD 1 (0, 0)).1 =
          pmrRot x.initial.length ej cij := by
        rw [show (1 : ℕ) = clj.length + 1 by omega, pmrClausePQs_getD_last]
      change _ = ((pmrClausePQs _ _ _ clj).getD 1 _).1 at hEq
      rw [h1] at hEq; have := pmrRot_range hej hcij; omega
    | succ k =>
      change _ = ((pmrClausePQs _ _ _ clj).getD 1 _).1 at hEq
      rw [show (1 : ℕ) = 0 + 1 from rfl,
        pmrClausePQs_getD_lit x.initial.length ej cij clj (by omega)] at hEq
      dsimp only at hEq
      have hPosB := pmrLitPos_strict_bounds (ne := x.initial.length) hej hcij (by omega : 0 < 4)
      simp_rw [pmrExitVertex_eq] at hEq; split_ifs at hEq
      · have := (pmrBase_add_inj (by omega) (by omega) hEq).2; omega
      · have := (pmrBase_eq_add_inj (by omega) hEq).2; omega

/-- Soundness Case 1: from `idle s`, the only valid 4-cycle flip enters some cycle `C_e`. -/
theorem step_from_idle {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    {s : Fin x.graph.edgeCount → Bool}
    (hReach : x.graph.graph.Reachable (x.graph.config x.initial) s)
    {m m' : List ℕ}
    (hmEq : ∀ a < pmrNumVerts x.initial.length,
      m.getD a 0 = pmrIdleFn x.initial.length (finOfCfg hlen s) a)
    (hStep : (buildPMRInst x).PMRStep m m') :
    ValidPMRState x hlen m' := by
  have hm1 := hStep.1
  have hLen2 : m'.length = pmrNumVerts x.initial.length := hStep.2.1.length_eq
  let sf := finOfCfg hlen s
  have hL := pmrCycleLen_pos x.initial.length
  have h0Lt : 0 < pmrNumVerts x.initial.length := by rw [pmrNumVerts_eq]; omega
  refine wlog_active_swap hStep
    (fun a => ¬(∃ ea < x.initial.length, ∃ ra < pmrCycleLen x.initial.length,
      a = pmrBase x.initial.length ea + ra ∧ m.getD a 0 = pmrIdleFn x.initial.length sf a))
    (fun i j _ _ hij hi hj he1 he2 => by
      push Not at hi hj; exact no_both_idle_cycle hv hlen sf hij hi hj he1 he2)
    (fun i j hi hj hij hiAct he1 he2 hsw1 hsw2 hrest => ?_)
  rcases pmr_vertex_cases hi with rfl | ⟨ei, hei, ri, hri, rfl⟩ |
      ⟨ei, hei, cii, hcii, rfl⟩ | ⟨ei, hei, cii, hcii, rfl⟩
  · have hm0 : m.getD 0 0 = 0 := by rw [hmEq 0 hi, pmrIdleFn_zero]
    rw [edge_from_zero] at he1
    rcases he1 with hmj0 | ⟨e, he, hmjB⟩
    · exact absurd (pmr_inj hm1 hi hj (hm0.trans hmj0.symm)) hij
    · let xe := pmrExitVertex x.initial.length e (sf ⟨e, he⟩)
      have hxeLt : xe < pmrNumVerts x.initial.length := by
        dsimp only [xe]; rw [pmrExitVertex_eq]; split_ifs
        · exact pmrBase_add_lt_numVerts he (by omega)
        · simpa using pmrBase_add_lt_numVerts he (show 0 < pmrCycleLen x.initial.length by omega)
      have hmxe : m.getD xe 0 = pmrBase x.initial.length e := by
        rw [hmEq xe hxeLt, pmrIdleFn_exit sf he]
      have hjEq : j = xe := pmr_inj hm1 hj hxeLt (hmjB.trans hmxe.symm)
      subst hjEq
      refine ValidPMRState.entered s hReach e he m' hLen2
        (swap_eq_fn hmEq hsw1 hsw2 hrest hi hj ?_ ?_ ?_)
      · rw [pmrEnteredFn_eq, ite_eq_left rfl, pmrIdleFn_exit]
      · rw [pmrEnteredFn_eq, ite_eq_right hij.symm, ite_eq_left rfl, pmrIdleFn_zero]
      · intro k _ hk0 hkxe; rw [pmrEnteredFn_eq, ite_eq_right hk0, ite_eq_right hkxe]
  · exact False.elim (hiAct ⟨ei, hei, ri, hri, rfl, hmEq _ hi⟩)
  · have hmi : m.getD (pmrGuard x.initial.length ei cii) 0 = pmrGuard x.initial.length ei cii := by
      rw [hmEq _ hi, pmrIdleFn_guard sf hei hcii]
    rw [edge_from_guard x hv hlen hei hcii] at he1
    rcases he1 with hEq | ⟨_, hmj0⟩
    · exact absurd (pmr_inj hm1 hi hj (hmi.trans hEq.symm)) hij
    · have hm0 : m.getD 0 0 = 0 := by rw [hmEq 0 h0Lt, pmrIdleFn_zero]
      have hj0 : j = 0 := pmr_inj hm1 hj h0Lt (hmj0.trans hm0.symm)
      subst hj0
      rw [hmi, edge_from_zero] at he2
      have hG := pmrGuard_range hei hcii
      rcases he2 with h | ⟨e', he', h⟩
      · omega
      · have := pmrBase_add_range he' (show 0 < pmrCycleLen x.initial.length by omega); omega
  · have hmi : m.getD (pmrRot x.initial.length ei cii) 0 = pmrRot x.initial.length ei cii := by
      rw [hmEq _ hi, pmrIdleFn_rot sf hei hcii]
    have hmjNe : m.getD j 0 ≠ pmrRot x.initial.length ei cii := fun h =>
      hij (pmr_inj hm1 hi hj (hmi.trans h.symm))
    obtain ⟨hlt, ⟨rj, hrj, rfl⟩, hmj⟩ :=
      idle_rot_swap_spec hv hlen hei hcii hij hmi hmjNe he1 he2
    rw [hmEq _ hj] at hmj
    exact False.elim (no_idle_cycle_to_last_q hv hlen sf hei hlt hrj hmj)

private theorem pmrExitVertex_bounds {ne e : ℕ} (he : e < ne) (dir : Bool) :
    (1 ≤ pmrExitVertex ne e dir ∧ pmrExitVertex ne e dir < 1 + ne * pmrCycleLen ne) ∧
      pmrExitVertex ne e dir ≠ 0 ∧ pmrExitVertex ne e dir < pmrNumVerts ne := by
  have hR := pmrExitVertex_range he dir
  exact ⟨hR, by omega, by rw [pmrNumVerts_eq]; omega⟩

private theorem locked_clause_props {g : AndOrGraph} (hv : g.Valid) {ne e ci : ℕ}
    (hlen : ne = g.edgeCount) (he : e < ne) (hlt : ci < (edgeClauses g e).length) :
    let cl := (edgeClauses g e).getD ci []
    ci < 16 ∧ cl ∈ edgeClauses g e ∧ cl.length ≤ 4 ∧
      ∀ lit ∈ cl, lit.1 < g.edgeCount ∧ lit.1 ≠ e ∧ nclIsLoop g lit.1 = false := by
  have hci : ci < 16 := lt_of_lt_of_le hlt (edgeClauses_length_le g e)
  have hclMem : (edgeClauses g e).getD ci [] ∈ edgeClauses g e := by
    rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
  obtain ⟨hclLen, _, hclProp⟩ := edgeClauses_clause_props hv (by omega) hclMem
  exact ⟨hci, hclMem, hclLen, hclProp⟩

private theorem pmrLockedFn_idle_of_ne {ne e ci j a : ℕ} {s : Fin ne → Bool} {he : e < ne}
    {cl : List (ℕ × Bool)} {m : List ℕ}
    (hmEq : ∀ b < pmrNumVerts ne, m.getD b 0 = pmrLockedFn ne s e he ci cl j b)
    (ha : a < pmrNumVerts ne) (h0 : a ≠ 0) (hxe : a ≠ pmrExitVertex ne e (s ⟨e, he⟩))
    (hg : a ≠ pmrGuard ne e ci)
    (hp : ∀ t < j, a ≠ ((pmrClausePQs ne e ci cl).getD (t + 1) (0, 0)).1) :
    m.getD a 0 = pmrIdleFn ne s a := by
  rw [hmEq a ha, pmrLockedFn_eq, ite_eq_right h0, ite_eq_right hxe, ite_eq_right hg]
  change (match pmrChainLookup (pmrClausePQs ne e ci cl) j a with | some v => v | none => _) = _
  rw [pmrChainLookup_none_of_ne hp]

/-- Soundness Case 2: from `entered s e`, the only valid flips return to `idle s` or lock guard
`0` of some clause `(e, ci)`. -/
theorem step_from_entered {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    {s : Fin x.graph.edgeCount → Bool}
    (hReach : x.graph.graph.Reachable (x.graph.config x.initial) s)
    {e : ℕ} (he : e < x.initial.length)
    {m m' : List ℕ}
    (hmEq : ∀ a < pmrNumVerts x.initial.length,
      m.getD a 0 = pmrEnteredFn x.initial.length (finOfCfg hlen s) e he a)
    (hStep : (buildPMRInst x).PMRStep m m') :
    ValidPMRState x hlen m' := by
  have hm1 := hStep.1
  have hLen2 : m'.length = pmrNumVerts x.initial.length := hStep.2.1.length_eq
  let sf := finOfCfg hlen s
  have hL := pmrCycleLen_pos x.initial.length
  let xe := pmrExitVertex x.initial.length e (finOfCfg hlen s ⟨e, he⟩)
  obtain ⟨hxeR, hxeNe0, hxeLt⟩ := pmrExitVertex_bounds he (finOfCfg hlen s ⟨e, he⟩)
  have h0Lt : 0 < pmrNumVerts x.initial.length := by rw [pmrNumVerts_eq]; omega
  have hm0 : m.getD 0 0 = pmrBase x.initial.length e := by
    rw [hmEq 0 h0Lt]; simp [pmrEnteredFn_eq]
  have hmxe : m.getD xe 0 = 0 := by
    rw [hmEq xe hxeLt, pmrEnteredFn_eq, ite_eq_right hxeNe0, ite_eq_left rfl]
  refine wlog_active_swap hStep
    (fun a => ¬(∃ ea < x.initial.length, ∃ ra < pmrCycleLen x.initial.length,
      a = pmrBase x.initial.length ea + ra ∧ m.getD a 0 = pmrIdleFn x.initial.length sf a))
    (fun i j _ _ hij hi hj he1 he2 => by
      push Not at hi hj; exact no_both_idle_cycle hv hlen sf hij hi hj he1 he2)
    (fun i j hi hj hij hiAct he1 he2 hsw1 hsw2 hrest => ?_)
  rcases pmr_vertex_cases hi with rfl | ⟨ei, hei, ri, hri, rfl⟩ |
      ⟨ei, hei, cii, hcii, rfl⟩ | ⟨ei, hei, cii, hcii, rfl⟩
  · rw [edge_from_zero] at he1
    rcases he1 with hmj0 | ⟨e', he', hmjB⟩
    · have hjEq : j = xe := pmr_inj hm1 hj hxeLt (hmj0.trans hmxe.symm)
      subst hjEq
      refine ValidPMRState.idle s hReach m' hLen2
        (swap_eq_fn hmEq hsw1 hsw2 hrest hi hj ?_ ?_ ?_)
      · rw [pmrIdleFn_zero, pmrEnteredFn_eq, ite_eq_right (by omega), ite_eq_left rfl]
      · rw [pmrIdleFn_exit]; simp [pmrEnteredFn_eq]
      · intro k _ hk0 hkxe; rw [pmrEnteredFn_eq, ite_eq_right hk0, ite_eq_right hkxe]
    · by_cases heEq : e' = e
      · subst heEq; exact absurd (pmr_inj hm1 hi hj (hm0.trans hmjB.symm)) hij
      · let xe' := pmrExitVertex x.initial.length e' (sf ⟨e', he'⟩)
        have hxe'Lt : xe' < pmrNumVerts x.initial.length := by
          dsimp only [xe']; rw [pmrExitVertex_eq]; split_ifs
          · exact pmrBase_add_lt_numVerts he' (by omega)
          · simpa using pmrBase_add_lt_numVerts he' (show 0 < pmrCycleLen x.initial.length by omega)
        have hxe'Ne0 : xe' ≠ 0 := by
          dsimp only [xe']; rw [pmrExitVertex_eq, pmrBase_eq]; split_ifs <;> omega
        have hxe'NeXe : xe' ≠ xe := by
          intro hEq; dsimp only [xe', xe] at hEq; simp_rw [pmrExitVertex_eq] at hEq
          split_ifs at hEq
          · exact heEq (pmrBase_add_inj (by omega) (by omega) hEq).1
          · exact heEq (pmrBase_add_eq_inj (by omega) hEq).1
          · exact heEq (pmrBase_eq_add_inj (by omega) hEq).1
          · exact heEq (pmrBase_inj hEq)
        have hmxe' : m.getD xe' 0 = pmrBase x.initial.length e' := by
          rw [hmEq xe' hxe'Lt, pmrEnteredFn_eq]
          rw [ite_eq_right hxe'Ne0, ite_eq_right hxe'NeXe, pmrIdleFn_exit sf he']
        have hjEq : j = xe' := pmr_inj hm1 hj hxe'Lt (hmjB.trans hmxe'.symm)
        subst hjEq; rw [hm0] at he2
        exact False.elim (no_exit_to_other_base hv hlen he he' heEq (sf ⟨e', he'⟩) he2)
  · have hiXe : pmrBase x.initial.length ei + ri = xe := by
      by_contra hne
      apply hiAct
      refine ⟨ei, hei, ri, hri, rfl, ?_⟩
      rw [hmEq _ hi, pmrEnteredFn_eq]
      have hR := pmrBase_add_range hei hri
      rw [ite_eq_right (by omega), ite_eq_right hne]
    rw [hiXe] at he1 he2 hij hsw1 hsw2 hrest hi
    rw [hmxe, edge_to_zero] at he2
    rcases he2 with rfl | ⟨ej, hej, hjEnd⟩ | ⟨ej, hej, cij, hltj, rfl⟩
    · refine ValidPMRState.idle s hReach m' hLen2
        (swap_eq_fn hmEq hsw1 hsw2 hrest hi hj ?_ ?_ ?_)
      · rw [pmrIdleFn_exit]; simp [pmrEnteredFn_eq]
      · rw [pmrIdleFn_zero, pmrEnteredFn_eq, ite_eq_right (by omega), ite_eq_left rfl]
      · intro k _ hkxe hk0; rw [pmrEnteredFn_eq, ite_eq_right hk0, ite_eq_right hkxe]
    · exfalso
      have hmjIdle : m.getD j 0 = pmrIdleFn x.initial.length sf j := by
        rw [hmEq j hj, pmrEnteredFn_eq]
        have hjNe0 : j ≠ 0 := by rcases hjEnd with rfl | rfl <;> rw [pmrBase_eq] <;> omega
        rw [ite_eq_right hjNe0, ite_eq_right hij.symm]
      have hxeOff : ∃ rx < pmrCycleLen x.initial.length,
          xe = pmrBase x.initial.length e + rx ∧
          (rx = 0 ∨ rx = pmrCycleLen x.initial.length - 1) := by
        dsimp only [xe]; rw [pmrExitVertex_eq]; split_ifs
        · exact ⟨pmrCycleLen x.initial.length - 1, by omega, rfl, Or.inr rfl⟩
        · exact ⟨0, by omega, by simp, Or.inl rfl⟩
      have hjOff : ∃ rj < pmrCycleLen x.initial.length,
          j = pmrBase x.initial.length ej + rj ∧
          (rj = 0 ∨ rj = pmrCycleLen x.initial.length - 1) := by
        rcases hjEnd with rfl | rfl
        · exact ⟨0, by omega, by simp, Or.inl rfl⟩
        · exact ⟨pmrCycleLen x.initial.length - 1, by omega, rfl, Or.inr rfl⟩
      obtain ⟨rx, hrx, hxeEq, hrxEnd⟩ := hxeOff
      obtain ⟨rj, hrj, hjEq, hrjEnd⟩ := hjOff
      rw [hmjIdle, hjEq, pmrIdleFn_cycle sf hej hrj, hxeEq] at he1
      let rj' := if sf ⟨ej, hej⟩ then
        (if rj + 1 < pmrCycleLen x.initial.length then rj + 1 else 0) else rj
      have hrj' : rj' < pmrCycleLen x.initial.length := by dsimp only [rj']; split_ifs <;> omega
      have he1' : (pmrBase x.initial.length e + rx, pmrBase x.initial.length ej + rj') ∈
          (buildPMRInst x).edges := by
        dsimp only [rj'] at he1 ⊢; split_ifs at he1 ⊢ <;> exact he1
      rw [edge_cycle_cycle x hv hlen he hej hrx hrj'] at he1'
      rcases he1' with ⟨rfl, hSame⟩ | ⟨_, ⟨ci1, hlt1, k1, hk1, _, _, hrj'Eq⟩ |
          ⟨e1, he1L, ci1, hlt1, k1, hk1, _, hrxEq, _, _⟩⟩
      · dsimp only [rj'] at hSame
        cases hdir : sf ⟨e, he⟩
        · have hdir' : sf ⟨e, hej⟩ = false := hdir
          have hdirF : finOfCfg hlen s ⟨e, he⟩ = false := hdir
          have hrx0 : rx = 0 := by
            dsimp only [xe] at hxeEq; rw [pmrExitVertex_eq, hdirF] at hxeEq
            exact (pmrBase_eq_add_inj hrx hxeEq).2
          have hrjL : rj = pmrCycleLen x.initial.length - 1 := by
            rcases hrjEnd with rfl | rfl
            · exact absurd (by rw [hxeEq, hjEq, hrx0]) hij
            · rfl
          simp only [hdir', Bool.false_eq_true, ↓reduceIte, hrx0, hrjL] at hSame
          split_ifs at hSame <;> omega
        · have hdir' : sf ⟨e, hej⟩ = true := hdir
          have hdirF : finOfCfg hlen s ⟨e, he⟩ = true := hdir
          have hrxL : rx = pmrCycleLen x.initial.length - 1 := by
            dsimp only [xe] at hxeEq; rw [pmrExitVertex_eq, hdirF] at hxeEq
            exact (pmrBase_add_inj (by omega) hrx hxeEq).2.symm
          have hrj0 : rj = 0 := by
            rcases hrjEnd with rfl | rfl
            · rfl
            · exact absurd (by rw [hxeEq, hjEq, hrxL]) hij
          simp only [hdir', ite_true, hrxL, hrj0] at hSame
          rcases hSame with hSame | hSame <;> (split_ifs at hSame <;> omega)
      · have hci1 : ci1 < 16 := lt_of_lt_of_le hlt1 (edgeClauses_length_le x.graph e)
        have hclLen : ((edgeClauses x.graph e).getD ci1 []).length ≤ 4 := by
          have hmem : (edgeClauses x.graph e).getD ci1 [] ∈ edgeClauses x.graph e := by
            rw [List.getD_eq_getElem _ _ hlt1]; exact List.getElem_mem hlt1
          exact (edgeClauses_clause_props hv (by omega) hmem).1
        have hB := pmrLitPos_strict_bounds (ne := x.initial.length) he hci1 (by omega : k1 < 4)
        dsimp only [rj'] at hrj'Eq
        rcases hrjEnd with rfl | rfl <;> split_ifs at hrj'Eq <;> omega
      · have hci1 : ci1 < 16 := lt_of_lt_of_le hlt1 (edgeClauses_length_le x.graph e1)
        have hclLen : ((edgeClauses x.graph e1).getD ci1 []).length ≤ 4 := by
          have hmem : (edgeClauses x.graph e1).getD ci1 [] ∈ edgeClauses x.graph e1 := by
            rw [List.getD_eq_getElem _ _ hlt1]; exact List.getElem_mem hlt1
          exact (edgeClauses_clause_props hv (by omega) hmem).1
        have hB :=
          pmrLitPos_strict_bounds (ne := x.initial.length) he1L hci1 (by omega : k1 + 1 < 4)
        rcases hrxEnd with rfl | rfl <;> omega
    · have hcij : cij < 16 := lt_of_lt_of_le hltj (edgeClauses_length_le x.graph ej)
      have hGR := pmrGuard_range hej hcij
      have hmg : m.getD (pmrGuard x.initial.length ej cij) 0 =
          pmrGuard x.initial.length ej cij := by
        rw [hmEq _ hj, pmrEnteredFn_eq]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), pmrIdleFn_guard sf hej hcij]
      rw [hmg] at he1
      have hejEq : ej = e := exit_to_guard_eq hv hlen he hej hltj (sf ⟨e, he⟩) he1
      subst ej
      refine ValidPMRState.locked s hReach e he cij hltj 0 (Nat.zero_le _) (by intro k hk; omega)
        m' hLen2 (swap_eq_fn hmEq hsw1 hsw2 hrest hi hj ?_ ?_ ?_)
      · rw [pmrLockedFn_eq]
        rw [ite_eq_right hxeNe0, ite_eq_left rfl, pmrClausePQs_getD_zero]
        exact (hmEq _ hj).symm.trans hmg |>.symm
      · rw [pmrLockedFn_eq]
        rw [ite_eq_right (by omega), ite_eq_right hij.symm, ite_eq_left rfl]
        exact (hmEq _ hi).symm.trans hmxe |>.symm
      · intro k _ hkxe hkg
        rw [pmrLockedFn_eq, pmrEnteredFn_eq]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_right hkxe, ite_eq_right hkxe,
            ite_eq_right hkg]; rfl
  · have hGR := pmrGuard_range hei hcii
    have hmi : m.getD (pmrGuard x.initial.length ei cii) 0 = pmrGuard x.initial.length ei cii := by
      rw [hmEq _ hi, pmrEnteredFn_eq]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), pmrIdleFn_guard sf hei hcii]
    rw [edge_from_guard x hv hlen hei hcii] at he1
    rcases he1 with hEq | ⟨hlti, hmj0⟩
    · exact absurd (pmr_inj hm1 hi hj (hmi.trans hEq.symm)) hij
    · have hjEq : j = xe := pmr_inj hm1 hj hxeLt (hmj0.trans hmxe.symm)
      subst hjEq; rw [hmi] at he2
      have heiEq : ei = e := exit_to_guard_eq hv hlen he hei hlti (sf ⟨e, he⟩) he2
      subst ei
      refine ValidPMRState.locked s hReach e he cii hlti 0 (Nat.zero_le _) (by intro k hk; omega)
        m' hLen2 (swap_eq_fn hmEq hsw1 hsw2 hrest hi hj ?_ ?_ ?_)
      · rw [pmrLockedFn_eq]
        rw [ite_eq_right (by omega), ite_eq_right hij, ite_eq_left rfl]
        exact (hmEq _ hj).symm.trans hmxe |>.symm
      · rw [pmrLockedFn_eq]
        rw [ite_eq_right hxeNe0, ite_eq_left rfl, pmrClausePQs_getD_zero]
        exact (hmEq _ hi).symm.trans hmi |>.symm
      · intro k _ hkg hkxe
        rw [pmrLockedFn_eq, pmrEnteredFn_eq]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_right hkxe, ite_eq_right hkxe,
            ite_eq_right hkg]; rfl
  · have hRR := pmrRot_range hei hcii
    have hmi : m.getD (pmrRot x.initial.length ei cii) 0 = pmrRot x.initial.length ei cii := by
      rw [hmEq _ hi, pmrEnteredFn_eq]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), pmrIdleFn_rot sf hei hcii]
    have hmjNe : m.getD j 0 ≠ pmrRot x.initial.length ei cii := fun h =>
      hij (pmr_inj hm1 hi hj (hmi.trans h.symm))
    obtain ⟨hlt, ⟨rj, hrj, rfl⟩, hmj⟩ :=
      idle_rot_swap_spec hv hlen hei hcii hij hmi hmjNe he1 he2
    set cl := (edgeClauses x.graph ei).getD cii []
    have hqPos := (pmrClausePQs_pos (ne := x.initial.length) (e := ei) (ci := cii)
      (cl := cl) (t := cl.length) (by rw [pmrClausePQs_length]; omega)).2
    have hjNeXe : pmrBase x.initial.length ei + rj ≠ xe := by
      intro hEq; rw [hEq, hmxe] at hmj; change 0 = _ at hmj; omega
    have hjR := pmrBase_add_range hei hrj
    rw [hmEq _ hj, pmrEnteredFn_eq] at hmj
    rw [ite_eq_right (by omega), ite_eq_right hjNeXe] at hmj
    exact False.elim (no_idle_cycle_to_last_q hv hlen sf hei hlt hrj hmj)

/-! ### Factored Sub-Cases of `step_from_locked` -/

/-- Locked sub-case A: priority endpoint `i ∈ {0, pmrGuard, pmrRot}`. -/
private theorem step_from_locked_nonlit_pri {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    (hLeg0 : x.graph.graph.Legal (x.graph.config x.initial))
    {s : Fin x.graph.edgeCount → Bool}
    (hReach : x.graph.graph.Reachable (x.graph.config x.initial) s)
    {e : ℕ} (he : e < x.initial.length)
    {ci : ℕ} (hlt : ci < (edgeClauses x.graph e).length)
    {j : ℕ} (hj : j ≤ ((edgeClauses x.graph e).getD ci []).length)
    (hSat : ∀ k < j,
      let lit := ((edgeClauses x.graph e).getD ci []).getD k (0, false)
      ∃ h : lit.1 < x.graph.edgeCount, s ⟨lit.1, h⟩ = lit.2)
    {m m' : List ℕ}
    (hm1 : (buildPMRInst x).IsPerfectMatching m)
    (hLen2 : m'.length = pmrNumVerts x.initial.length)
    (hmEq : ∀ a < pmrNumVerts x.initial.length,
      m.getD a 0 = pmrLockedFn x.initial.length (finOfCfg hlen s) e he ci
        ((edgeClauses x.graph e).getD ci []) j a)
    {i v : ℕ} (hi : i < pmrNumVerts x.initial.length) (hv' : v < pmrNumVerts x.initial.length)
    (hiv : i ≠ v)
    (hP : i = 0 ∨
      (∃ ea < x.initial.length, ∃ cia < 16, i = pmrGuard x.initial.length ea cia) ∨
      (∃ ea < x.initial.length, ∃ cia < 16, i = pmrRot x.initial.length ea cia))
    (he1 : (i, m.getD v 0) ∈ (buildPMRInst x).edges)
    (he2 : (v, m.getD i 0) ∈ (buildPMRInst x).edges)
    (hsw1 : m'.getD i 0 = m.getD v 0) (hsw2 : m'.getD v 0 = m.getD i 0)
    (hrest : ∀ k < pmrNumVerts x.initial.length, k ≠ i → k ≠ v → m'.getD k 0 = m.getD k 0) :
    ValidPMRState x hlen m' := by
  let sf := finOfCfg hlen s
  have hL := pmrCycleLen_pos x.initial.length
  obtain ⟨hci, hclMem, hclLen, hclProp⟩ := locked_clause_props hv hlen he hlt
  set cl := (edgeClauses x.graph e).getD ci []
  let pqs := pmrClausePQs x.initial.length e ci cl
  let xe := pmrExitVertex x.initial.length e (finOfCfg hlen s ⟨e, he⟩)
  let gV := pmrGuard x.initial.length e ci
  have h0Lt : 0 < pmrNumVerts x.initial.length := by rw [pmrNumVerts_eq]; omega
  obtain ⟨hxeR, hxeNe0, hxeLt⟩ := pmrExitVertex_bounds he (finOfCfg hlen s ⟨e, he⟩)
  have hgVR := pmrGuard_range he hci
  have hgVLt : gV < pmrNumVerts x.initial.length := pmrGuard_lt_numVerts he hci
  have hInjP : ∀ k1 < j, ∀ k2 < j,
      (pqs.getD (k1 + 1) (0, 0)).1 = (pqs.getD (k2 + 1) (0, 0)).1 → k1 = k2 :=
    fun k1 h1 k2 h2 => pmrClausePQs_lit_p_inj he hci hclLen (by omega) (by omega)
  have hm0 : m.getD 0 0 = pmrBase x.initial.length e := by
    rw [hmEq 0 h0Lt]; simp [pmrLockedFn_eq]
  have hmxe : m.getD xe 0 = (pqs.getD j (0, 0)).2 := by
    rw [hmEq xe hxeLt, pmrLockedFn_eq, ite_eq_right hxeNe0, ite_eq_left rfl]
  have hmgV : m.getD gV 0 = 0 := by
    rw [hmEq gV hgVLt, pmrLockedFn_eq]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have hmp : ∀ t < j,
      (pqs.getD (t + 1) (0, 0)).1 < pmrNumVerts x.initial.length ∧
      m.getD (pqs.getD (t + 1) (0, 0)).1 0 = (pqs.getD t (0, 0)).2 := by
    intro t ht
    have hlitMem : cl.getD t (0, false) ∈ cl := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    have hlitLt : (cl.getD t (0, false)).1 < x.initial.length := by
      have := (hclProp _ hlitMem).1; omega
    have hlitNe : (cl.getD t (0, false)).1 ≠ e := (hclProp _ hlitMem).2.1
    have hPosB := pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : t < 4)
    have hpEq : (pqs.getD (t + 1) (0, 0)).1 =
        pmrBase x.initial.length (cl.getD t (0, false)).1 + pmrLitPos e ci t := by
      dsimp only [pqs]; rw [pmrClausePQs_getD_lit x.initial.length e ci cl (by omega)]
    have hpLt : (pqs.getD (t + 1) (0, 0)).1 < pmrNumVerts x.initial.length := by
      rw [hpEq]; exact pmrBase_add_lt_numVerts hlitLt (by omega)
    have hpR :=
      pmrBase_add_range hlitLt (by omega : pmrLitPos e ci t < pmrCycleLen x.initial.length)
    have hpNeXe : (pqs.getD (t + 1) (0, 0)).1 ≠ xe := by
      intro hEq; rw [hpEq] at hEq; dsimp only [xe] at hEq; rw [pmrExitVertex_eq] at hEq
      split_ifs at hEq
      · exact hlitNe (pmrBase_add_inj (by omega) (by omega) hEq).1
      · exact hlitNe (pmrBase_add_inj (by omega) (by omega) (hEq.trans (Nat.add_zero _).symm)).1
    refine ⟨hpLt, ?_⟩
    rw [hmEq _ hpLt, pmrLockedFn_eq]
    rw [ite_eq_right (by rw [hpEq]; omega), ite_eq_right hpNeXe,
      ite_eq_right (by rw [hpEq]; omega)]
    have hLook : pmrChainLookup pqs j (pqs.getD (t + 1) (0, 0)).1 =
        some (pqs.getD t (0, 0)).2 :=
      (pmrChainLookup_eq_some_iff hInjP).2 ⟨t, ht, rfl, rfl⟩
    change (match pmrChainLookup pqs j _ with | some v => v | none => _) = _
    rw [hLook]
  have hmIdleOf : ∀ a < pmrNumVerts x.initial.length,
      a ≠ 0 → a ≠ xe → a ≠ gV → (∀ t < j, a ≠ (pqs.getD (t + 1) (0, 0)).1) →
      m.getD a 0 = pmrIdleFn x.initial.length sf a :=
    fun _ ha h0 hxe hg hp => pmrLockedFn_idle_of_ne hmEq ha h0 hxe hg hp
  rcases hP with rfl | ⟨ei, hei, cii, hcii, rfl⟩ | ⟨ei, hei, cii, hcii, rfl⟩
  · -- `i = 0`
    rw [edge_from_zero] at he1
    rcases he1 with hmv0 | ⟨e', he', hmvB⟩
    · have hvEq : v = gV := pmr_inj hm1 hv' hgVLt (hmv0.trans hmgV.symm)
      subst hvEq
      rw [hm0, edge_from_guard x hv hlen he hci] at he2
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
        have hxe'Idle : m.getD xe' 0 = pmrBase x.initial.length e' := by
          rw [hmIdleOf xe' hxe'Lt ?_ ?_ ?_ ?_, pmrIdleFn_exit sf he']
          · dsimp only [xe']; rw [pmrExitVertex_eq, pmrBase_eq]; split_ifs <;> omega
          · intro hEq; dsimp only [xe', xe] at hEq; simp_rw [pmrExitVertex_eq] at hEq
            split_ifs at hEq
            · exact heEq (pmrBase_add_inj (by omega) (by omega) hEq).1
            · exact heEq (pmrBase_add_eq_inj (by omega) hEq).1
            · exact heEq (pmrBase_eq_add_inj (by omega) hEq).1
            · exact heEq (pmrBase_inj hEq)
          · have hR : xe' < 1 + x.initial.length * pmrCycleLen x.initial.length := by
              dsimp only [xe']; rw [pmrExitVertex_eq]; split_ifs
              · exact (pmrBase_add_range he' (by omega)).2
              · simpa using
                  (pmrBase_add_range he' (show 0 < pmrCycleLen x.initial.length by omega)).2
            omega
          · intro t ht hEq
            rw [pmrClausePQs_getD_lit x.initial.length e ci cl (by omega)] at hEq
            dsimp only at hEq
            have hPosB :=
              pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : t < 4)
            dsimp only [xe'] at hEq; rw [pmrExitVertex_eq] at hEq
            split_ifs at hEq
            · have := (pmrBase_add_inj (by omega) (by omega) hEq).2; omega
            · have := (pmrBase_eq_add_inj (by omega) hEq).2; omega
        have hvEq : v = xe' := pmr_inj hm1 hv' hxe'Lt (hmvB.trans hxe'Idle.symm)
        subst hvEq; rw [hm0] at he2
        exact False.elim (no_exit_to_other_base hv hlen he he' heEq (sf ⟨e', he'⟩) he2)
  · -- `i = pmrGuard ne ei cii`
    by_cases hSameG : pmrGuard x.initial.length ei cii = gV
    · obtain ⟨heiEq, hciiEq⟩ := pmrGuard_inj hcii hci hSameG
      subst ei; subst cii
      rw [edge_from_guard x hv hlen he hci] at he1
      rcases he1 with hmvG | ⟨_, hmv0⟩
      · cases hj0 : j with
        | zero =>
          have hmxe0 : m.getD xe 0 = gV := by rw [hmxe, hj0, pmrClausePQs_getD_zero]
          have hvEq : v = xe := pmr_inj hm1 hv' hxeLt (hmvG.trans hmxe0.symm)
          subst hvEq
          refine ValidPMRState.entered s hReach e he m' hLen2
            (swap_eq_fn hmEq hsw1 hsw2 hrest hi hv' ?_ ?_ ?_)
          · rw [pmrEnteredFn_eq]
            rw [ite_eq_right (by omega), ite_eq_right hiv, pmrIdleFn_guard sf he hci]
            exact (hmEq xe hxeLt).symm.trans hmxe0 |>.symm
          · rw [pmrEnteredFn_eq]
            rw [ite_eq_right hxeNe0, ite_eq_left rfl]
            exact (hmEq gV hgVLt).symm.trans hmgV |>.symm
          · intro k _ hkg hkxe
            rw [pmrEnteredFn_eq, pmrLockedFn_eq]
            by_cases hk0 : k = 0
            · subst hk0; simp
            · rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_right hkxe, ite_eq_right hkxe,
                ite_eq_right hkg, hj0]; rfl
        | succ j' =>
          have hp0 := hmp 0 (by omega)
          have hmp1 : m.getD (pqs.getD 1 (0, 0)).1 0 = gV := by
            rw [hp0.2, pmrClausePQs_getD_zero]
          have hvEq : v = (pqs.getD 1 (0, 0)).1 := pmr_inj hm1 hv' hp0.1 (hmvG.trans hmp1.symm)
          subst hvEq; rw [hmgV] at he2
          exact False.elim (no_lit_to_zero hv hlen he hlt
            (show 0 < ((edgeClauses x.graph e).getD ci []).length by change 0 < cl.length; omega)
            he2)
      · exact absurd (pmr_inj hm1 hi hv' (hmgV.trans hmv0.symm)) hiv
    · have hGR' := pmrGuard_range hei hcii
      have hmi : m.getD (pmrGuard x.initial.length ei cii) 0 =
          pmrGuard x.initial.length ei cii := by
        rw [hmIdleOf _ hi (by omega) (by dsimp only [xe]; omega) hSameG ?_,
          pmrIdleFn_guard sf hei hcii]
        intro t ht hEq
        have hlitMem : cl.getD t (0, false) ∈ cl := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
        have hlitLt : (cl.getD t (0, false)).1 < x.initial.length := by
          have := (hclProp _ hlitMem).1; omega
        have hLR := pmrClausePQs_lit_range he hci (by omega : t < cl.length) hclLen hlitLt
        dsimp only at hLR; change _ = ((pmrClausePQs _ _ _ cl).getD _ _).1 at hEq; omega
      rw [edge_from_guard x hv hlen hei hcii] at he1
      rcases he1 with hEq | ⟨_, hmv0⟩
      · exact absurd (pmr_inj hm1 hi hv' (hmi.trans hEq.symm)) hiv
      · have hvEq : v = gV := pmr_inj hm1 hv' hgVLt (hmv0.trans hmgV.symm)
        subst hvEq; rw [hmi, edge_from_guard x hv hlen he hci] at he2
        rcases he2 with hEq | ⟨_, hEq⟩
        · exact False.elim (hSameG hEq)
        · omega
  · -- `i = pmrRot ne ei cii`
    have hRR := pmrRot_range hei hcii
    have hmi : m.getD (pmrRot x.initial.length ei cii) 0 = pmrRot x.initial.length ei cii := by
      rw [hmIdleOf _ hi (by omega) (by dsimp only [xe]; omega) (by omega) ?_,
        pmrIdleFn_rot sf hei hcii]
      intro t ht hEq
      have hlitMem : cl.getD t (0, false) ∈ cl := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
      have hlitLt : (cl.getD t (0, false)).1 < x.initial.length := by
        have := (hclProp _ hlitMem).1; omega
      have hLR := pmrClausePQs_lit_range he hci (by omega : t < cl.length) hclLen hlitLt
      dsimp only at hLR; change _ = ((pmrClausePQs _ _ _ cl).getD _ _).1 at hEq; omega
    have hmvNe : m.getD v 0 ≠ pmrRot x.initial.length ei cii := fun h =>
      hiv (pmr_inj hm1 hi hv' (hmi.trans h.symm))
    obtain ⟨hlti, ⟨rv, hrv, rfl⟩, hmvQ⟩ :=
      idle_rot_swap_spec hv hlen hei hcii hiv hmi hmvNe he1 he2
    by_cases hCase : ei = e ∧ cii = ci ∧ j = cl.length
    · obtain ⟨heiEq, hciiEq, hjEq⟩ := hCase
      subst ei; subst cii
      have hmxeLast : m.getD xe 0 = (pqs.getD cl.length (0, 0)).2 := by rw [hmxe, hjEq]
      have hvEq : pmrBase x.initial.length e + rv = xe :=
        pmr_inj hm1 hv' hxeLt (hmvQ.trans hmxeLast.symm)
      rw [hvEq] at hsw1 hsw2 hrest hv' hiv
      have hSatAll : ∀ k < cl.length,
          let lit := cl.getD k (0, false)
          ∃ h : lit.1 < x.graph.edgeCount, s ⟨lit.1, h⟩ = lit.2 := by
        rw [← hjEq]; exact hSat
      have hLegS : x.graph.graph.Legal s := ncl_reachable_legal hLeg0 hReach
      have hLegRev : x.graph.graph.Legal (reverse s ⟨e, by omega⟩) := by
        rw [edgeClauses_iff hv hLegS ⟨e, by omega⟩]
        refine ⟨cl, hclMem, fun lit hlit => ?_⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hlit
        have h := hSatAll k hk; rwa [List.getD_eq_getElem _ _ hk] at h
      have hReachRev : x.graph.graph.Reachable (x.graph.config x.initial)
          (reverse s ⟨e, by omega⟩) :=
        hReach.tail ⟨hLegS, hLegRev, ⟨e, by omega⟩, rfl⟩
      cases hsE : s ⟨e, by omega⟩
      · have hsfF : sf ⟨e, he⟩ = false := hsE
        have hxeB : xe = pmrBase x.initial.length e := by
          dsimp only [xe]
          rw [pmrExitVertex_eq, show finOfCfg hlen s ⟨e, he⟩ = false from hsfF]
          rfl
        refine ValidPMRState.rotating s hReach e he hsE ci hlt 0 (by omega) hSatAll m' hLen2
          (swap_eq_fn hmEq hsw1 hsw2 hrest hi hv' ?_ ?_ ?_)
        · rw [pmrRotatingFn_eq]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ← hmEq xe hxeLt,
            hmxeLast]
        · rw [pmrRotatingFn_eq]
          rw [hxeB, ite_eq_right (by rw [pmrBase_eq]; omega),
            ite_eq_right (by dsimp only [xe] at hxeB; omega),
            ite_eq_right (by dsimp only [xe] at hxeB; omega), ite_eq_left (by omega)]
          have h1 : ¬(pmrBase x.initial.length e - pmrBase x.initial.length e < 0) := by omega
          have h2 : pmrBase x.initial.length e - pmrBase x.initial.length e = 0 := by omega
          rw [ite_eq_right h1, ite_eq_left h2, ← hmEq _ hi, hmi]
        · intro k _ hkrV hkxe
          rw [pmrRotatingFn_eq, pmrLockedFn_eq, hjEq]
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_right hkxe]
            by_cases hkG : k = gV
            · rw [ite_eq_left hkG, ite_eq_left hkG]
            · rw [ite_eq_right hkG, ite_eq_right hkG, ite_eq_right hkrV]
              by_cases hkC : pmrBase x.initial.length e ≤ k ∧
                  k < pmrBase x.initial.length e + pmrCycleLen x.initial.length
              · rw [ite_eq_left hkC]
                have hkEq : k = pmrBase x.initial.length e + (k - pmrBase x.initial.length e) :=
                  by omega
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
                change (if k - pmrBase x.initial.length e < 0 then _
                  else if k - pmrBase x.initial.length e = 0 then _ else k) =
                  match pmrChainLookup pqs cl.length k with | some v => v | none => _
                rw [hLookupC, ite_eq_right (by omega), ite_eq_right (by rw [hxeB] at hkxe; omega),
                  hkEq, pmrIdleFn_cycle sf he (by omega), hsfF]; simp
              · rw [ite_eq_right hkC]
      · have hsfT : sf ⟨e, he⟩ = true := hsE
        have hRevF : reverse s ⟨e, by omega⟩ ⟨e, by omega⟩ = false := by simp [reverse, hsE]
        have hxeL : xe = pmrBase x.initial.length e + (pmrCycleLen x.initial.length - 1) := by
          dsimp only [xe]
          rw [pmrExitVertex_eq, show finOfCfg hlen s ⟨e, he⟩ = true from hsfT]
          rfl
        have hSatRev : ∀ k < cl.length,
            let lit := cl.getD k (0, false)
            ∃ h : lit.1 < x.graph.edgeCount, reverse s ⟨e, by omega⟩ ⟨lit.1, h⟩ = lit.2 := by
          intro k hk
          obtain ⟨hC, hEq⟩ := hSatAll k hk
          have hlitMem : cl.getD k (0, false) ∈ cl := by
            rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
          have hlitNe : (cl.getD k (0, false)).1 ≠ e := (hclProp _ hlitMem).2.1
          have hneF : (⟨_, hC⟩ : Fin x.graph.edgeCount) ≠ ⟨e, by omega⟩ :=
            fun h => hlitNe (congrArg Fin.val h)
          exact ⟨hC, by unfold reverse; rw [Function.update_of_ne hneF]; exact hEq⟩
        refine ValidPMRState.rotating (reverse s ⟨e, by omega⟩) hReachRev e he hRevF ci hlt
          (pmrCycleLen x.initial.length - 1) (by omega) hSatRev m' hLen2
          (swap_eq_fn hmEq hsw1 hsw2 hrest hi hv' ?_ ?_ ?_)
        · rw [pmrRotatingFn_eq]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ← hmEq xe hxeLt,
            hmxeLast]
        · rw [pmrRotatingFn_eq]
          rw [hxeL, ite_eq_right (by rw [pmrBase_eq]; omega),
            ite_eq_right (by dsimp only [xe] at hxeL; omega),
            ite_eq_right (by dsimp only [xe] at hxeL; omega), ite_eq_left (by omega)]
          have h1 : ¬(pmrBase x.initial.length e + (pmrCycleLen x.initial.length - 1) -
              pmrBase x.initial.length e < pmrCycleLen x.initial.length - 1) := by omega
          have h2 : pmrBase x.initial.length e + (pmrCycleLen x.initial.length - 1) -
              pmrBase x.initial.length e = pmrCycleLen x.initial.length - 1 := by omega
          rw [ite_eq_right h1, ite_eq_left h2, ← hmEq _ hi, hmi]
        · intro k hk hkrV hkxe
          rw [pmrRotatingFn_eq, pmrLockedFn_eq, hjEq]
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_right hkxe]
            by_cases hkG : k = gV
            · rw [ite_eq_left hkG, ite_eq_left hkG]
            · rw [ite_eq_right hkG, ite_eq_right hkG, ite_eq_right hkrV]
              by_cases hkC : pmrBase x.initial.length e ≤ k ∧
                  k < pmrBase x.initial.length e + pmrCycleLen x.initial.length
              · rw [ite_eq_left hkC]
                have hkEq : k = pmrBase x.initial.length e + (k - pmrBase x.initial.length e) :=
                  by omega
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
                change (if k - pmrBase x.initial.length e < pmrCycleLen x.initial.length - 1
                  then _ else _) =
                  match pmrChainLookup pqs cl.length k with | some v => v | none => _
                rw [hLookupC, ite_eq_left (by rw [hxeL] at hkxe; omega), hkEq,
                  pmrIdleFn_cycle sf he (by omega), hsfT]
                have hlt1 : k - pmrBase x.initial.length e + 1 < pmrCycleLen x.initial.length :=
                  by rw [hxeL] at hkxe; omega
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
    · exfalso
      by_cases hvXe : pmrBase x.initial.length ei + rv = xe
      · rw [hvXe, hmxe] at hmvQ
        exact hCase (q_eq_last_q_forces_same hv hlen he hlt
          (show j ≤ ((edgeClauses x.graph e).getD ci []).length by change j ≤ cl.length; omega)
          hei hlti hmvQ)
      · by_cases hvP : ∃ t < j, pmrBase x.initial.length ei + rv = (pqs.getD (t + 1) (0, 0)).1
        · obtain ⟨t, ht, hvt⟩ := hvP
          rw [hvt, (hmp t ht).2] at hmvQ
          obtain ⟨_, _, htEq⟩ := q_eq_last_q_forces_same hv hlen he hlt
            (show t ≤ ((edgeClauses x.graph e).getD ci []).length by change t ≤ cl.length; omega)
            hei hlti hmvQ
          change t = cl.length at htEq; omega
        · push Not at hvP
          have hvR := pmrBase_add_range hei hrv
          rw [hmIdleOf _ hv' (by omega) hvXe (by omega) hvP] at hmvQ
          exact no_idle_cycle_to_last_q hv hlen sf hei hlti hrv hmvQ

/-- Locked sub-case B: priority endpoint `i = p_{t+1}` (`t < j`). -/
private theorem step_from_locked_lit {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    {s : Fin x.graph.edgeCount → Bool}
    (hReach : x.graph.graph.Reachable (x.graph.config x.initial) s)
    {e : ℕ} (he : e < x.initial.length)
    {ci : ℕ} (hlt : ci < (edgeClauses x.graph e).length)
    {j : ℕ} (hj : j ≤ ((edgeClauses x.graph e).getD ci []).length)
    (hSat : ∀ k < j,
      let lit := ((edgeClauses x.graph e).getD ci []).getD k (0, false)
      ∃ h : lit.1 < x.graph.edgeCount, s ⟨lit.1, h⟩ = lit.2)
    {m m' : List ℕ}
    (hm1 : (buildPMRInst x).IsPerfectMatching m)
    (hLen2 : m'.length = pmrNumVerts x.initial.length)
    (hmEq : ∀ a < pmrNumVerts x.initial.length,
      m.getD a 0 = pmrLockedFn x.initial.length (finOfCfg hlen s) e he ci
        ((edgeClauses x.graph e).getD ci []) j a)
    {t v : ℕ} (ht : t < j)
    (hi : ((pmrClausePQs x.initial.length e ci ((edgeClauses x.graph e).getD ci [])).getD
        (t + 1) (0, 0)).1 < pmrNumVerts x.initial.length)
    (hv' : v < pmrNumVerts x.initial.length)
    (hiv : ((pmrClausePQs x.initial.length e ci ((edgeClauses x.graph e).getD ci [])).getD
        (t + 1) (0, 0)).1 ≠ v)
    (he1 : (((pmrClausePQs x.initial.length e ci ((edgeClauses x.graph e).getD ci [])).getD
        (t + 1) (0, 0)).1, m.getD v 0) ∈ (buildPMRInst x).edges)
    (he2 : (v, m.getD ((pmrClausePQs x.initial.length e ci
        ((edgeClauses x.graph e).getD ci [])).getD (t + 1) (0, 0)).1 0) ∈ (buildPMRInst x).edges)
    (hsw1 : m'.getD ((pmrClausePQs x.initial.length e ci
        ((edgeClauses x.graph e).getD ci [])).getD (t + 1) (0, 0)).1 0 = m.getD v 0)
    (hsw2 : m'.getD v 0 = m.getD ((pmrClausePQs x.initial.length e ci
        ((edgeClauses x.graph e).getD ci [])).getD (t + 1) (0, 0)).1 0)
    (hrest : ∀ k < pmrNumVerts x.initial.length,
      k ≠ ((pmrClausePQs x.initial.length e ci ((edgeClauses x.graph e).getD ci [])).getD
        (t + 1) (0, 0)).1 → k ≠ v → m'.getD k 0 = m.getD k 0) :
    ValidPMRState x hlen m' := by
  let sf := finOfCfg hlen s
  have hL := pmrCycleLen_pos x.initial.length
  obtain ⟨hci, _, hclLen, hclProp⟩ := locked_clause_props hv hlen he hlt
  set cl := (edgeClauses x.graph e).getD ci []
  let pqs := pmrClausePQs x.initial.length e ci cl
  let xe := pmrExitVertex x.initial.length e (finOfCfg hlen s ⟨e, he⟩)
  let gV := pmrGuard x.initial.length e ci
  obtain ⟨hxeR, hxeNe0, hxeLt⟩ := pmrExitVertex_bounds he (finOfCfg hlen s ⟨e, he⟩)
  have hgVR := pmrGuard_range he hci
  have hInjP : ∀ k1 < j, ∀ k2 < j,
      (pqs.getD (k1 + 1) (0, 0)).1 = (pqs.getD (k2 + 1) (0, 0)).1 → k1 = k2 :=
    fun k1 h1 k2 h2 => pmrClausePQs_lit_p_inj he hci hclLen (by omega) (by omega)
  have hmxe : m.getD xe 0 = (pqs.getD j (0, 0)).2 := by
    rw [hmEq xe hxeLt, pmrLockedFn_eq, ite_eq_right hxeNe0, ite_eq_left rfl]
  have hmp : ∀ t' < j,
      (pqs.getD (t' + 1) (0, 0)).1 < pmrNumVerts x.initial.length ∧
      m.getD (pqs.getD (t' + 1) (0, 0)).1 0 = (pqs.getD t' (0, 0)).2 := by
    intro t' ht'
    have hlitMem : cl.getD t' (0, false) ∈ cl := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    have hlitLt : (cl.getD t' (0, false)).1 < x.initial.length := by
      have := (hclProp _ hlitMem).1; omega
    have hlitNe : (cl.getD t' (0, false)).1 ≠ e := (hclProp _ hlitMem).2.1
    have hPosB := pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : t' < 4)
    have hpEq : (pqs.getD (t' + 1) (0, 0)).1 =
        pmrBase x.initial.length (cl.getD t' (0, false)).1 + pmrLitPos e ci t' := by
      dsimp only [pqs]; rw [pmrClausePQs_getD_lit x.initial.length e ci cl (by omega)]
    have hpLt : (pqs.getD (t' + 1) (0, 0)).1 < pmrNumVerts x.initial.length := by
      rw [hpEq]; exact pmrBase_add_lt_numVerts hlitLt (by omega)
    have hpR :=
      pmrBase_add_range hlitLt (by omega : pmrLitPos e ci t' < pmrCycleLen x.initial.length)
    have hpNeXe : (pqs.getD (t' + 1) (0, 0)).1 ≠ xe := by
      intro hEq; rw [hpEq] at hEq; dsimp only [xe] at hEq; rw [pmrExitVertex_eq] at hEq
      split_ifs at hEq
      · exact hlitNe (pmrBase_add_inj (by omega) (by omega) hEq).1
      · exact hlitNe (pmrBase_add_inj (by omega) (by omega) (hEq.trans (Nat.add_zero _).symm)).1
    refine ⟨hpLt, ?_⟩
    rw [hmEq _ hpLt, pmrLockedFn_eq]
    rw [ite_eq_right (by rw [hpEq]; omega), ite_eq_right hpNeXe,
      ite_eq_right (by rw [hpEq]; omega)]
    have hLook : pmrChainLookup pqs j (pqs.getD (t' + 1) (0, 0)).1 =
        some (pqs.getD t' (0, 0)).2 :=
      (pmrChainLookup_eq_some_iff hInjP).2 ⟨t', ht', rfl, rfl⟩
    change (match pmrChainLookup pqs j _ with | some v => v | none => _) = _
    rw [hLook]
  have hmIdleOf : ∀ a < pmrNumVerts x.initial.length,
      a ≠ 0 → a ≠ xe → a ≠ gV → (∀ t' < j, a ≠ (pqs.getD (t' + 1) (0, 0)).1) →
      m.getD a 0 = pmrIdleFn x.initial.length sf a := by
    intro a ha h0 hxe hg hp
    rw [hmEq a ha, pmrLockedFn_eq]
    rw [ite_eq_right h0, ite_eq_right hxe, ite_eq_right hg]
    change (match pmrChainLookup pqs j a with | some v => v | none => _) = _
    rw [pmrChainLookup_none_of_ne hp]
  have hlitMem : cl.getD t (0, false) ∈ cl := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
  have hlitLt : (cl.getD t (0, false)).1 < x.initial.length := by
    have := (hclProp _ hlitMem).1; omega
  have hlitNe : (cl.getD t (0, false)).1 ≠ e := (hclProp _ hlitMem).2.1
  have hPosB := pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : t < 4)
  have hpiEq : (pqs.getD (t + 1) (0, 0)).1 =
      pmrBase x.initial.length (cl.getD t (0, false)).1 + pmrLitPos e ci t := by
    dsimp only [pqs]; rw [pmrClausePQs_getD_lit x.initial.length e ci cl (by omega)]
  have hmiEq : m.getD (pqs.getD (t + 1) (0, 0)).1 0 = (pqs.getD t (0, 0)).2 := (hmp t ht).2
  have hmvLt : m.getD v 0 < pmrNumVerts x.initial.length := by
    have hLen1 : m.length = pmrNumVerts x.initial.length := hm1.length_eq
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hm1.lt_n (List.getElem_mem _)
  rcases pmr_vertex_cases hmvLt with hmv0 | ⟨eb, heb, rb, hrb, hmvC⟩ |
      ⟨eb, heb, cib, hcib, hmvG⟩ | ⟨eb, heb, cib, hcib, hmvR⟩
  · rw [hmv0] at he1
    exact False.elim (no_lit_to_zero hv hlen he hlt
      (show t < ((edgeClauses x.graph e).getD ci []).length by change t < cl.length; omega) he1)
  · rw [hpiEq, hmvC, edge_cycle_cycle x hv hlen hlitLt heb (by omega) hrb] at he1
    rcases he1 with ⟨hebEq, hrbEq⟩ | ⟨_, ⟨_, _, _, _, hEnd, _, _⟩ |
        ⟨e', he', ci', hlt', k', hk', _, hPosEq, hebEq, hrbEq⟩⟩
    · have hlitSat : sf ⟨(cl.getD t (0, false)).1, hlitLt⟩ = (cl.getD t (0, false)).2 := by
        obtain ⟨_, hEq⟩ := hSat t ht; exact hEq
      have hqtEq : (pqs.getD (t + 1) (0, 0)).2 =
          pmrBase x.initial.length (cl.getD t (0, false)).1 +
            (pmrLitPos e ci t + if (cl.getD t (0, false)).2 then 1 else 0) := by
        dsimp only [pqs]; rw [pmrClausePQs_getD_lit x.initial.length e ci cl (by omega)]
        dsimp only; split_ifs <;> omega
      have hrbCase : rb = pmrLitPos e ci t ∨ rb = pmrLitPos e ci t + 1 := by
        rcases hrbEq with rfl | hrbEq
        · exact Or.inl rfl
        · rw [ite_eq_left (by omega)] at hrbEq; exact Or.inr hrbEq
      by_cases hmvQt : m.getD v 0 = (pqs.getD (t + 1) (0, 0)).2
      · by_cases hLast : t + 1 = j
        · have hvEq : v = xe := pmr_inj hm1 hv' hxeLt (hmvQt.trans (by rw [hmxe, hLast]))
          subst hvEq
          refine ValidPMRState.locked s hReach e he ci hlt t
            (show t ≤ ((edgeClauses x.graph e).getD ci []).length by change t ≤ cl.length; omega)
            (fun k hk => hSat k (by omega)) m' hLen2
            (swap_eq_fn hmEq hsw1 hsw2 hrest hi hv' ?_ ?_ ?_)
          · have hLookNone : pmrChainLookup pqs t (pqs.getD (t + 1) (0, 0)).1 = none := by
              refine pmrChainLookup_none_of_ne fun k hk hEq => ?_
              have := pmrClausePQs_lit_p_inj he hci hclLen (by omega) (by omega) hEq; omega
            have hpR := pmrBase_add_range hlitLt
              (by omega : pmrLitPos e ci t < pmrCycleLen x.initial.length)
            have hRhs : pmrLockedFn x.initial.length sf e he ci cl j xe =
                (pqs.getD (t + 1) (0, 0)).2 := by
              rw [← hmEq xe hxeLt, hmxe, hLast]
            rw [hRhs, pmrLockedFn_eq]
            rw [ite_eq_right (by rw [hpiEq]; omega), ite_eq_right hiv,
              ite_eq_right (by rw [hpiEq]; omega)]
            change (match pmrChainLookup pqs t _ with | some v => v | none => _) = _
            rw [hLookNone, hpiEq, pmrIdleFn_cycle sf hlitLt (by omega), hlitSat, hqtEq]
            have hlt1 : pmrLitPos e ci t + 1 < pmrCycleLen x.initial.length := by omega
            cases (cl.getD t (0, false)).2 <;> simp [hlt1]
          · have hRhs : pmrLockedFn x.initial.length sf e he ci cl j (pqs.getD (t + 1) (0, 0)).1 =
                (pqs.getD t (0, 0)).2 := by
              rw [← hmEq _ hi, hmiEq]
            rw [hRhs, pmrLockedFn_eq]
            rw [ite_eq_right hxeNe0, ite_eq_left rfl]
          · intro k _ hki hkxe
            simp_rw [pmrLockedFn_eq]
            by_cases hk0 : k = 0
            · subst hk0; simp
            · rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_right hkxe, ite_eq_right hkxe]
              by_cases hkG : k = gV
              · rw [ite_eq_left hkG, ite_eq_left hkG]
              · rw [ite_eq_right hkG, ite_eq_right hkG]
                change (match pmrChainLookup pqs t k with | some v => v | none => _) =
                  match pmrChainLookup pqs j k with | some v => v | none => _
                rw [← hLast, pmrChainLookup_succ, ite_eq_right hki]
        · exfalso
          have hp2 := hmp (t + 1) (by omega)
          have hvEq : v = (pqs.getD (t + 2) (0, 0)).1 :=
            pmr_inj hm1 hv' hp2.1 (hmvQt.trans hp2.2.symm)
          subst hvEq; rw [hmiEq] at he2
          exact no_lit_skip_edge hv hlen he hlt
            (show t + 1 < ((edgeClauses x.graph e).getD ci []).length by
              change t + 1 < cl.length; omega) he2
      · exfalso
        let rOther := if (cl.getD t (0, false)).2 then pmrLitPos e ci t - 1
          else pmrLitPos e ci t + 1
        let u := pmrBase x.initial.length (cl.getD t (0, false)).1 + rOther
        have hrOtherLt : rOther < pmrCycleLen x.initial.length := by
          dsimp only [rOther]; split_ifs <;> omega
        have hrOtherMod : rOther % 3 ≠ 2 := by
          have hm3 := pmrLitPos_mod3 e ci t; dsimp only [rOther]; split_ifs <;> omega
        have huLt : u < pmrNumVerts x.initial.length := pmrBase_add_lt_numVerts hlitLt hrOtherLt
        have huR := pmrBase_add_range hlitLt hrOtherLt
        have huIdle : m.getD u 0 = m.getD v 0 := by
          rw [hmIdleOf u huLt (by omega) ?_ (by omega) ?_, pmrIdleFn_cycle sf hlitLt hrOtherLt,
            hlitSat, hmvC, ← hebEq]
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
          · intro hEq; dsimp only [u, xe] at hEq; rw [pmrExitVertex_eq] at hEq
            split_ifs at hEq
            · exact hlitNe (pmrBase_add_inj hrOtherLt (by omega) hEq).1
            · exact hlitNe (pmrBase_add_eq_inj hrOtherLt hEq).1
          · intro t' ht' hEq
            rw [pmrClausePQs_getD_lit x.initial.length e ci cl (by omega)] at hEq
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
        have htEq : t = k' + 1 := by omega
        rw [hmvC, ← hebEq, hrbEq, htEq]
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
  · have hRR' := pmrRot_range heb hcib
    have hmrV' : m.getD (pmrRot x.initial.length eb cib) 0 =
        pmrRot x.initial.length eb cib := by
      rw [hmIdleOf _ (pmrRot_lt_numVerts heb hcib) (by omega) (by dsimp only [xe]; omega)
          (by omega) ?_,
        pmrIdleFn_rot sf heb hcib]
      intro t' ht' hEq
      have hlit'Mem : cl.getD t' (0, false) ∈ cl := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
      have hlit'Lt : (cl.getD t' (0, false)).1 < x.initial.length := by
        have := (hclProp _ hlit'Mem).1; omega
      have hLR := pmrClausePQs_lit_range he hci (by omega : t' < cl.length) hclLen hlit'Lt
      dsimp only at hLR; change _ = ((pmrClausePQs _ _ _ cl).getD _ _).1 at hEq; omega
    have hvEq : v = pmrRot x.initial.length eb cib :=
      pmr_inj hm1 hv' (pmrRot_lt_numVerts heb hcib) (hmvR.trans hmrV'.symm)
    subst hvEq; rw [hmrV'] at he1; rw [hmiEq] at he2
    exact False.elim (no_lit_rot_swap hv hlen he hlt
      (show t < ((edgeClauses x.graph e).getD ci []).length by change t < cl.length; omega)
      heb hcib he1 he2)

/-- Locked sub-case C: exit vertex `i = xe` swapping with a non-priority idle cycle vertex `v`. -/
private theorem step_from_locked_xe {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    {s : Fin x.graph.edgeCount → Bool}
    (hReach : x.graph.graph.Reachable (x.graph.config x.initial) s)
    {e : ℕ} (he : e < x.initial.length)
    {ci : ℕ} (hlt : ci < (edgeClauses x.graph e).length)
    {j : ℕ} (hj : j ≤ ((edgeClauses x.graph e).getD ci []).length)
    (hSat : ∀ k < j,
      let lit := ((edgeClauses x.graph e).getD ci []).getD k (0, false)
      ∃ h : lit.1 < x.graph.edgeCount, s ⟨lit.1, h⟩ = lit.2)
    {m m' : List ℕ}
    (hm1 : (buildPMRInst x).IsPerfectMatching m)
    (hLen2 : m'.length = pmrNumVerts x.initial.length)
    (hmEq : ∀ a < pmrNumVerts x.initial.length,
      m.getD a 0 = pmrLockedFn x.initial.length (finOfCfg hlen s) e he ci
        ((edgeClauses x.graph e).getD ci []) j a)
    {ev rv : ℕ} (hev : ev < x.initial.length) (hrv : rv < pmrCycleLen x.initial.length)
    (hi : pmrExitVertex x.initial.length e (finOfCfg hlen s ⟨e, he⟩) <
      pmrNumVerts x.initial.length)
    (hv' : pmrBase x.initial.length ev + rv < pmrNumVerts x.initial.length)
    (hiv : pmrExitVertex x.initial.length e (finOfCfg hlen s ⟨e, he⟩) ≠
      pmrBase x.initial.length ev + rv)
    (hmvIdle : m.getD (pmrBase x.initial.length ev + rv) 0 =
      pmrIdleFn x.initial.length (finOfCfg hlen s) (pmrBase x.initial.length ev + rv))
    (he1 : (pmrExitVertex x.initial.length e (finOfCfg hlen s ⟨e, he⟩),
      m.getD (pmrBase x.initial.length ev + rv) 0) ∈ (buildPMRInst x).edges)
    (he2 : (pmrBase x.initial.length ev + rv,
      m.getD (pmrExitVertex x.initial.length e (finOfCfg hlen s ⟨e, he⟩)) 0) ∈
      (buildPMRInst x).edges)
    (hsw1 : m'.getD (pmrExitVertex x.initial.length e (finOfCfg hlen s ⟨e, he⟩)) 0 =
      m.getD (pmrBase x.initial.length ev + rv) 0)
    (hsw2 : m'.getD (pmrBase x.initial.length ev + rv) 0 =
      m.getD (pmrExitVertex x.initial.length e (finOfCfg hlen s ⟨e, he⟩)) 0)
    (hrest : ∀ k < pmrNumVerts x.initial.length,
      k ≠ pmrExitVertex x.initial.length e (finOfCfg hlen s ⟨e, he⟩) →
      k ≠ pmrBase x.initial.length ev + rv → m'.getD k 0 = m.getD k 0) :
    ValidPMRState x hlen m' := by
  let sf := finOfCfg hlen s
  have hL := pmrCycleLen_pos x.initial.length
  obtain ⟨hci, _, hclLen, hclProp⟩ := locked_clause_props hv hlen he hlt
  set cl := (edgeClauses x.graph e).getD ci []
  let pqs := pmrClausePQs x.initial.length e ci cl
  let xe := pmrExitVertex x.initial.length e (finOfCfg hlen s ⟨e, he⟩)
  let gV := pmrGuard x.initial.length e ci
  have hxeR := pmrExitVertex_range he (finOfCfg hlen s ⟨e, he⟩)
  have hxeNe0 : pmrExitVertex x.initial.length e (finOfCfg hlen s ⟨e, he⟩) ≠ 0 := by omega
  have hgVR := pmrGuard_range he hci
  have hmxe : m.getD xe 0 = (pqs.getD j (0, 0)).2 := by
    rw [hmEq xe hi, pmrLockedFn_eq, ite_eq_right hxeNe0, ite_eq_left rfl]
  have hxeOff : ∃ rx < pmrCycleLen x.initial.length,
      pmrExitVertex x.initial.length e (finOfCfg hlen s ⟨e, he⟩) =
        pmrBase x.initial.length e + rx ∧
      (rx = 0 ∨ rx = pmrCycleLen x.initial.length - 1) := by
    rw [pmrExitVertex_eq]; split_ifs
    · exact ⟨pmrCycleLen x.initial.length - 1, by omega, rfl, Or.inr rfl⟩
    · exact ⟨0, by omega, by simp, Or.inl rfl⟩
  obtain ⟨rx, hrx, hxeEq, hrxEnd⟩ := hxeOff
  rw [hmvIdle, pmrIdleFn_cycle sf hev hrv, hxeEq] at he1
  let rv' := if sf ⟨ev, hev⟩ then
    (if rv + 1 < pmrCycleLen x.initial.length then rv + 1 else 0) else rv
  have hrv' : rv' < pmrCycleLen x.initial.length := by dsimp only [rv']; split_ifs <;> omega
  have he1' : (pmrBase x.initial.length e + rx, pmrBase x.initial.length ev + rv') ∈
      (buildPMRInst x).edges := by
    dsimp only [rv'] at he1 ⊢; split_ifs at he1 ⊢ <;> exact he1
  rw [edge_cycle_cycle x hv hlen he hev hrx hrv'] at he1'
  rcases he1' with ⟨hevEqE, hSame⟩ | ⟨hevNe, ⟨ci', hlt', k', hk', _, _, hrv'Eq⟩ |
      ⟨e1, he1L, ci1, hlt1, k1, hk1, _, hrxEq, _, _⟩⟩
  · subst ev
    exfalso
    have hrvMid : rv = 1 ∨ rv = pmrCycleLen x.initial.length - 2 := by
      dsimp only [rv'] at hSame
      cases hdir : sf ⟨e, he⟩
      · have hdir' : finOfCfg hlen s ⟨e, he⟩ = false := hdir
        have hdirV : sf ⟨e, hev⟩ = false := hdir
        have hrx0 : rx = 0 := by
          rw [pmrExitVertex_eq, hdir'] at hxeEq
          exact (pmrBase_eq_add_inj hrx hxeEq).2
        simp only [hdirV, Bool.false_eq_true, ↓reduceIte, hrx0] at hSame
        have hrvNe0 : rv ≠ 0 := fun h => hiv (by rw [hxeEq, hrx0, h])
        split_ifs at hSame <;> omega
      · have hdir' : finOfCfg hlen s ⟨e, he⟩ = true := hdir
        have hdirV : sf ⟨e, hev⟩ = true := hdir
        have hrxL : rx = pmrCycleLen x.initial.length - 1 := by
          rw [pmrExitVertex_eq, hdir'] at hxeEq
          exact (pmrBase_add_inj (by omega) hrx hxeEq).2.symm
        simp only [hdirV, ite_true, hrxL] at hSame
        have hrvNeL : rv ≠ pmrCycleLen x.initial.length - 1 := fun h =>
          hiv (by rw [hxeEq, hrxL, h])
        rcases hSame with hSame | hSame <;> (split_ifs at hSame <;> omega)
    rw [hmxe] at he2
    cases hj0 : j with
    | zero =>
      rw [hj0, pmrClausePQs_getD_zero] at he2
      have hToG := edge_to_guard x hv hlen he hci _ he2
      have hvR := pmrBase_add_range he hrv
      rcases hToG with h | ⟨_, h | h | h⟩
      · omega
      · have := (pmrBase_add_inj hrv (by omega) (h.trans (Nat.add_zero _).symm)).2; omega
      · have := (pmrBase_add_inj hrv (by omega) h).2; omega
      · cases hclL : cl.length with
        | zero =>
          have h1 : ((pmrClausePQs x.initial.length e ci cl).getD 1 (0, 0)).1 =
              pmrRot x.initial.length e ci := by
            rw [show (1 : ℕ) = cl.length + 1 by omega, pmrClausePQs_getD_last]
          change _ = ((pmrClausePQs _ _ _ cl).getD 1 _).1 at h
          rw [h1] at h; have := pmrRot_range he hci; omega
        | succ k =>
          change _ = ((pmrClausePQs _ _ _ cl).getD 1 _).1 at h
          rw [show (1 : ℕ) = 0 + 1 from rfl,
            pmrClausePQs_getD_lit x.initial.length e ci cl (by omega)] at h
          dsimp only at h
          have hPos0 :=
            pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : 0 < 4)
          have := (pmrBase_add_inj hrv (by omega) h).2; omega
    | succ j' =>
      rw [hj0] at he2 hj
      rw [pmrClausePQs_getD_lit x.initial.length e ci cl (by omega)] at he2
      dsimp only at he2
      have hlitMem : cl.getD j' (0, false) ∈ cl := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
      have hlitLt : (cl.getD j' (0, false)).1 < x.initial.length := by
        have := (hclProp _ hlitMem).1; omega
      have hlitNe : (cl.getD j' (0, false)).1 ≠ e := (hclProp _ hlitMem).2.1
      have hPosJ :=
        pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : j' < 4)
      have he2' : (pmrBase x.initial.length e + rv,
          pmrBase x.initial.length (cl.getD j' (0, false)).1 +
            (pmrLitPos e ci j' + if (cl.getD j' (0, false)).2 then 1 else 0)) ∈
          (buildPMRInst x).edges := by
        split_ifs at he2 ⊢ <;> simpa only [Nat.add_assoc, Nat.add_zero] using he2
      rw [edge_cycle_cycle x hv hlen he hlitLt hrv (by split_ifs <;> omega)] at he2'
      rcases he2' with ⟨hEq, _⟩ | ⟨_, ⟨_, _, _, _, hEnd, _, _⟩ |
          ⟨e1, he1L, ci1, hlt1, k1, hk1, _, hP1, _, _⟩⟩
      · exact hlitNe hEq.symm
      · rcases hEnd with h | h <;> omega
      · have hci1 : ci1 < 16 := lt_of_lt_of_le hlt1 (edgeClauses_length_le x.graph e1)
        have hcl1Len : ((edgeClauses x.graph e1).getD ci1 []).length ≤ 4 := by
          have hmem : (edgeClauses x.graph e1).getD ci1 [] ∈ edgeClauses x.graph e1 := by
            rw [List.getD_eq_getElem _ _ hlt1]; exact List.getElem_mem hlt1
          exact (edgeClauses_clause_props hv (by omega) hmem).1
        have hB :=
          pmrLitPos_strict_bounds (ne := x.initial.length) he1L hci1 (by omega : k1 + 1 < 4)
        omega
  · have hci' : ci' < 16 := lt_of_lt_of_le hlt' (edgeClauses_length_le x.graph e)
    have hcl'Len : ((edgeClauses x.graph e).getD ci' []).length ≤ 4 := by
      have hmem : (edgeClauses x.graph e).getD ci' [] ∈ edgeClauses x.graph e := by
        rw [List.getD_eq_getElem _ _ hlt']; exact List.getElem_mem hlt'
      exact (edgeClauses_clause_props hv (by omega) hmem).1
    have hB' := pmrLitPos_strict_bounds (ne := x.initial.length) he hci' (by omega : k' < 4)
    rw [hmxe] at he2
    have hNextLit : j < cl.length ∧
        ev = (cl.getD j (0, false)).1 ∧ rv = pmrLitPos e ci j := by
      cases hj0 : j with
      | zero =>
        rw [hj0, pmrClausePQs_getD_zero] at he2
        have hToG := edge_to_guard x hv hlen he hci _ he2
        have hvR := pmrBase_add_range hev hrv
        rcases hToG with h | ⟨_, h | h | h⟩
        · omega
        · exact absurd (pmrBase_add_inj hrv (by omega) (h.trans (Nat.add_zero _).symm)).1
            hevNe.symm
        · exact absurd (pmrBase_add_inj hrv (by omega) h).1 hevNe.symm
        · cases hclL : cl.length with
          | zero =>
            have h1 : ((pmrClausePQs x.initial.length e ci cl).getD 1 (0, 0)).1 =
                pmrRot x.initial.length e ci := by
              rw [show (1 : ℕ) = cl.length + 1 by omega, pmrClausePQs_getD_last]
            change _ = ((pmrClausePQs _ _ _ cl).getD 1 _).1 at h
            rw [h1] at h; have := pmrRot_range he hci; omega
          | succ k =>
            change _ = ((pmrClausePQs _ _ _ cl).getD 1 _).1 at h
            rw [show (1 : ℕ) = 0 + 1 from rfl,
              pmrClausePQs_getD_lit x.initial.length e ci cl (by omega)] at h
            dsimp only at h
            have hPos0 :=
              pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : 0 < 4)
            obtain ⟨h1, h2⟩ := pmrBase_add_inj hrv (by omega) h
            exact ⟨by omega, h1, h2⟩
      | succ j' =>
        rw [hj0] at he2 hj
        rw [pmrClausePQs_getD_lit x.initial.length e ci cl (by omega)] at he2
        dsimp only at he2
        have hlitMem : cl.getD j' (0, false) ∈ cl := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
        have hlitLt : (cl.getD j' (0, false)).1 < x.initial.length := by
          have := (hclProp _ hlitMem).1; omega
        have hPosJ :=
          pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : j' < 4)
        have he2' : (pmrBase x.initial.length ev + rv,
            pmrBase x.initial.length (cl.getD j' (0, false)).1 +
              (pmrLitPos e ci j' + if (cl.getD j' (0, false)).2 then 1 else 0)) ∈
            (buildPMRInst x).edges := by
          split_ifs at he2 ⊢ <;> simpa only [Nat.add_assoc, Nat.add_zero] using he2
        rw [edge_cycle_cycle x hv hlen hev hlitLt hrv (by split_ifs <;> omega)] at he2'
        rcases he2' with ⟨hevEq', hSame⟩ | ⟨_, ⟨_, _, _, _, hEnd, _, _⟩ |
            ⟨e2, he2L, ci2, hlt2, k2, hk2, hEv2, hRv2, _, hPos2⟩⟩
        · exfalso
          have hPosMod := pmrLitPos_mod3 e ci j'
          have hPos'Mod := pmrLitPos_mod3 e ci' k'
          have hrv'Range : rv' = pmrLitPos e ci j' ∨ rv' = pmrLitPos e ci j' + 1 := by
            have hrv'Def : rv' = if sf ⟨ev, hev⟩ then
                (if rv + 1 < pmrCycleLen x.initial.length then rv + 1 else 0) else rv := rfl
            rcases hSame with hSame | hSame <;>
              (split_ifs at hSame hrv'Def hrv'Eq <;> omega)
          have hEqN : pmrLitPos e ci' k' +
              (if (((edgeClauses x.graph e).getD ci' []).getD k' (0, false)).2 then 1 else 0) =
              pmrLitPos e ci j' + (if rv' = pmrLitPos e ci j' then 0 else 1) := by
            rcases hrv'Range with h | h <;> (rw [h] at hrv'Eq ⊢; split_ifs at hrv'Eq ⊢ <;> omega)
          obtain ⟨_, hci'Eq, hk'Eq, _⟩ := pmrLitPos_near_inj hci' hci (by omega) (by omega)
            (by split_ifs <;> omega) (by split_ifs <;> omega) hEqN
          subst ci'; subst k'
          have hmvQt : m.getD (pmrBase x.initial.length ev + rv) 0 = (pqs.getD j (0, 0)).2 := by
            rw [hmvIdle, pmrIdleFn_cycle sf hev hrv, hj0,
              pmrClausePQs_getD_lit x.initial.length e ci cl (by omega)]
            have hStepRv : (if sf ⟨ev, hev⟩ then
                pmrBase x.initial.length ev +
                  if rv + 1 < pmrCycleLen x.initial.length then rv + 1 else 0
                else pmrBase x.initial.length ev + rv) =
                pmrBase x.initial.length ev + rv' := by
              dsimp only [rv']; split_ifs <;> rfl
            dsimp only [cl] at hevEq' hrv'Eq ⊢
            rw [hStepRv, hrv'Eq, hevEq']; split_ifs <;> omega
          exact absurd (pmr_inj hm1 hi hv' (hmxe.trans hmvQt.symm)) hiv
        · exfalso
          have hrv'Def : rv' = if sf ⟨ev, hev⟩ then
              (if rv + 1 < pmrCycleLen x.initial.length then rv + 1 else 0) else rv := rfl
          rcases hEnd with rfl | rfl <;> (rw [hrv'Eq] at hrv'Def; split_ifs at hrv'Def <;> omega)
        · have hci2 : ci2 < 16 := lt_of_lt_of_le hlt2 (edgeClauses_length_le x.graph e2)
          have hcl2Len : ((edgeClauses x.graph e2).getD ci2 []).length ≤ 4 := by
            have hmem : (edgeClauses x.graph e2).getD ci2 [] ∈ edgeClauses x.graph e2 := by
              rw [List.getD_eq_getElem _ _ hlt2]; exact List.getElem_mem hlt2
            exact (edgeClauses_clause_props hv (by omega) hmem).1
          obtain ⟨he2Eq, hci2Eq, hkEq, _⟩ := pmrLitPos_near_inj hci hci2 (by omega) (by omega)
            (by split_ifs <;> omega) (by split_ifs <;> omega) hPos2
          subst e2; subst ci2; subst k2
          change _ < cl.length at hk2
          change _ = ev at hEv2
          exact ⟨by omega, hEv2.symm, hRv2⟩
    obtain ⟨hjLt, hevLit, hrvLit⟩ := hNextLit
    have hPosJ := pmrLitPos_strict_bounds (ne := x.initial.length) he hci (by omega : j < 4)
    have hEqNear : pmrLitPos e ci j + (if sf ⟨ev, hev⟩ then 1 else 0) =
        pmrLitPos e ci' k' +
          (if (((edgeClauses x.graph e).getD ci' []).getD k' (0, false)).2 then 1 else 0) := by
      dsimp only [rv'] at hrv'Eq; rw [hrvLit] at hrv'Eq
      split_ifs at hrv'Eq ⊢ <;> omega
    obtain ⟨_, hci'Eq, hk'Eq, hdirEq⟩ := pmrLitPos_near_inj hci hci' (by omega) (by omega)
      (by split_ifs <;> omega) (by split_ifs <;> omega) hEqNear
    subst ci'; subst k'
    have hSfDir : sf ⟨ev, hev⟩ = (cl.getD j (0, false)).2 := by
      change (if sf ⟨ev, hev⟩ = true then 1 else 0) =
        (if (cl.getD j (0, false)).2 = true then 1 else 0) at hdirEq
      cases h1 : sf ⟨ev, hev⟩ <;> cases h2 : (cl.getD j (0, false)).2 <;>
        simp_all only [Bool.false_eq_true, ↓reduceIte, zero_ne_one, one_ne_zero]
    have hLitDir : s ⟨(cl.getD j (0, false)).1, by omega⟩ = (cl.getD j (0, false)).2 := by
      have hFin : (⟨ev, by omega⟩ : Fin x.graph.edgeCount) =
          ⟨(cl.getD j (0, false)).1, by omega⟩ := Fin.ext hevLit
      rw [← hFin]; exact hSfDir
    have hvEqP : pmrBase x.initial.length ev + rv = (pqs.getD (j + 1) (0, 0)).1 := by
      dsimp only [pqs]; rw [pmrClausePQs_getD_lit x.initial.length e ci cl hjLt]
      dsimp only; rw [hevLit, hrvLit]
    have hmvQnext : m.getD (pmrBase x.initial.length ev + rv) 0 =
        (pqs.getD (j + 1) (0, 0)).2 := by
      rw [hmvIdle, pmrIdleFn_cycle sf hev hrv]
      dsimp only [pqs]; rw [pmrClausePQs_getD_lit x.initial.length e ci cl hjLt]
      dsimp only; rw [hSfDir, hevLit, hrvLit]
      have hlt1 : pmrLitPos e ci j + 1 < pmrCycleLen x.initial.length := by omega
      cases (cl.getD j (0, false)).2 <;> simp [hlt1]; omega
    refine ValidPMRState.locked s hReach e he ci hlt (j + 1)
      (show j + 1 ≤ ((edgeClauses x.graph e).getD ci []).length by change j + 1 ≤ cl.length; omega)
      (fun k hk => by
        by_cases hkj : k < j
        · exact hSat k hkj
        · have hEq : k = j := by omega
          subst hEq; exact ⟨by omega, hLitDir⟩)
      m' hLen2 (swap_eq_fn hmEq hsw1 hsw2 hrest hi hv' ?_ ?_ ?_)
    · rw [← hmEq _ hv', hmvQnext, pmrLockedFn_eq]
      rw [ite_eq_right hxeNe0, ite_eq_left rfl]
    · rw [← hmEq xe hi, hmxe, pmrLockedFn_eq]
      have hvR := pmrBase_add_range hev hrv
      rw [ite_eq_right (by omega), ite_eq_right hiv.symm, ite_eq_right (by omega)]
      change (match pmrChainLookup pqs (j + 1) _ with | some val => val | none => _) = _
      rw [pmrChainLookup_succ, ite_eq_left hvEqP]
    · intro k _ hkxe hkv
      simp_rw [pmrLockedFn_eq]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [ite_eq_right hk0, ite_eq_right hk0, ite_eq_right hkxe, ite_eq_right hkxe]
        by_cases hkG : k = gV
        · rw [ite_eq_left hkG, ite_eq_left hkG]
        · rw [ite_eq_right hkG, ite_eq_right hkG]
          change (match pmrChainLookup pqs (j + 1) k with | some val => val | none => _) =
            match pmrChainLookup pqs j k with | some val => val | none => _
          simp only [pmrChainLookup_succ, ite_eq_right (hvEqP ▸ hkv)]
  · exfalso
    have hci1 : ci1 < 16 := lt_of_lt_of_le hlt1 (edgeClauses_length_le x.graph e1)
    have hcl1Len : ((edgeClauses x.graph e1).getD ci1 []).length ≤ 4 := by
      have hmem : (edgeClauses x.graph e1).getD ci1 [] ∈ edgeClauses x.graph e1 := by
        rw [List.getD_eq_getElem _ _ hlt1]; exact List.getElem_mem hlt1
      exact (edgeClauses_clause_props hv (by omega) hmem).1
    have hB :=
      pmrLitPos_strict_bounds (ne := x.initial.length) he1L hci1 (by omega : k1 + 1 < 4)
    rcases hrxEnd with rfl | rfl <;> omega

/-- Soundness Case 3: from `locked s e ci j`, the only valid flips unlock `j - 1` (or `entered`
if `j = 0`), lock literal `j` (proving `s` satisfies literal `j`), or lock `rot` (when
`j = cl.length`, entering `rotating`). -/
theorem step_from_locked {x : AndOrNCL.Instance} (hv : x.graph.Valid)
    (hlen : x.initial.length = x.graph.edgeCount)
    (hLeg0 : x.graph.graph.Legal (x.graph.config x.initial))
    {s : Fin x.graph.edgeCount → Bool}
    (hReach : x.graph.graph.Reachable (x.graph.config x.initial) s)
    {e : ℕ} (he : e < x.initial.length)
    {ci : ℕ} (hlt : ci < (edgeClauses x.graph e).length)
    {j : ℕ} (hj : j ≤ ((edgeClauses x.graph e).getD ci []).length)
    (hSat : ∀ k < j,
      let lit := ((edgeClauses x.graph e).getD ci []).getD k (0, false)
      ∃ h : lit.1 < x.graph.edgeCount, s ⟨lit.1, h⟩ = lit.2)
    {m m' : List ℕ}
    (hmEq : ∀ a < pmrNumVerts x.initial.length,
      m.getD a 0 = pmrLockedFn x.initial.length (finOfCfg hlen s) e he ci
        ((edgeClauses x.graph e).getD ci []) j a)
    (hStep : (buildPMRInst x).PMRStep m m') :
    ValidPMRState x hlen m' := by
  have hm1 := hStep.1
  have hLen2 : m'.length = pmrNumVerts x.initial.length := hStep.2.1.length_eq
  let sf := finOfCfg hlen s
  have hci : ci < 16 := lt_of_lt_of_le hlt (edgeClauses_length_le x.graph e)
  set cl := (edgeClauses x.graph e).getD ci []
  let pqs := pmrClausePQs x.initial.length e ci cl
  let xe := pmrExitVertex x.initial.length e (sf ⟨e, he⟩)
  let gV := pmrGuard x.initial.length e ci
  have hgVR := pmrGuard_range he hci
  have hmIdleOf : ∀ a < pmrNumVerts x.initial.length,
      a ≠ 0 → a ≠ xe → a ≠ gV → (∀ t < j, a ≠ (pqs.getD (t + 1) (0, 0)).1) →
      m.getD a 0 = pmrIdleFn x.initial.length sf a :=
    fun _ ha h0 hxe hg hp => pmrLockedFn_idle_of_ne hmEq ha h0 hxe hg hp
  let IsPriority : ℕ → Prop := fun a =>
    a = 0 ∨
    (∃ ea < x.initial.length, ∃ cia < 16, a = pmrGuard x.initial.length ea cia) ∨
    (∃ ea < x.initial.length, ∃ cia < 16, a = pmrRot x.initial.length ea cia) ∨
    (∃ t < j, a = (pqs.getD (t + 1) (0, 0)).1)
  have hPri : ∀ i v, i < pmrNumVerts x.initial.length → v < pmrNumVerts x.initial.length →
      i ≠ v → IsPriority i →
      (i, m.getD v 0) ∈ (buildPMRInst x).edges → (v, m.getD i 0) ∈ (buildPMRInst x).edges →
      m'.getD i 0 = m.getD v 0 → m'.getD v 0 = m.getD i 0 →
      (∀ k < pmrNumVerts x.initial.length, k ≠ i → k ≠ v → m'.getD k 0 = m.getD k 0) →
      ValidPMRState x hlen m' := by
    intro i v hi hv' hiv hP he1 he2 hsw1 hsw2 hrest
    rcases hP with rfl | hG | hR | ⟨t, ht, rfl⟩
    · exact step_from_locked_nonlit_pri hv hlen hLeg0 hReach he hlt hj hSat hm1 hLen2 hmEq
        hi hv' hiv (Or.inl rfl) he1 he2 hsw1 hsw2 hrest
    · exact step_from_locked_nonlit_pri hv hlen hLeg0 hReach he hlt hj hSat hm1 hLen2 hmEq
        hi hv' hiv (Or.inr (Or.inl hG)) he1 he2 hsw1 hsw2 hrest
    · exact step_from_locked_nonlit_pri hv hlen hLeg0 hReach he hlt hj hSat hm1 hLen2 hmEq
        hi hv' hiv (Or.inr (Or.inr hR)) he1 he2 hsw1 hsw2 hrest
    · exact step_from_locked_lit hv hlen hReach he hlt hj hSat hm1 hLen2 hmEq
        ht hi hv' hiv he1 he2 hsw1 hsw2 hrest
  refine wlog_active_swap hStep
    (fun a => IsPriority a ∨ a = xe)
    (fun i j hi hj hij hiN hjN he1 he2 => by
      have hIdle (a : ℕ) (ha : a < pmrNumVerts x.initial.length) (hN : ¬(IsPriority a ∨ a = xe)) :
          ∃ ea < x.initial.length, ∃ ra < pmrCycleLen x.initial.length,
            a = pmrBase x.initial.length ea + ra ∧
            m.getD a 0 = pmrIdleFn x.initial.length sf a := by
        rcases pmr_vertex_cases ha with rfl | ⟨ea, hea, ra, hra, rfl⟩ |
            ⟨ea, hea, cia, hcia, rfl⟩ | ⟨ea, hea, cia, hcia, rfl⟩
        · exact absurd (Or.inl (Or.inl rfl)) hN
        · refine ⟨ea, hea, ra, hra, rfl, hmIdleOf _ ha ?_ ?_ ?_ ?_⟩
          · have := pmrBase_add_range hea hra; omega
          · exact fun h => hN (Or.inr h)
          · have := pmrBase_add_range hea hra; omega
          · intro t ht h; exact hN (Or.inl (Or.inr (Or.inr (Or.inr ⟨t, ht, h⟩))))
        · exact absurd (Or.inl (Or.inr (Or.inl ⟨ea, hea, cia, hcia, rfl⟩))) hN
        · exact absurd (Or.inl (Or.inr (Or.inr (Or.inl ⟨ea, hea, cia, hcia, rfl⟩)))) hN
      exact no_both_idle_cycle hv hlen sf hij (hIdle i hi hiN) (hIdle j hj hjN) he1 he2)
    (fun i v hi hv' hiv hiAct he1 he2 hsw1 hsw2 hrest => ?_)
  rcases hiAct with hiP | rfl
  · exact hPri i v hi hv' hiv hiP he1 he2 hsw1 hsw2 hrest
  · by_cases hvP : IsPriority v
    · exact hPri v xe hv' hi hiv.symm hvP he2 he1 hsw2 hsw1
        (fun k hk hkv hkx => hrest k hk hkx hkv)
    · rcases pmr_vertex_cases hv' with rfl | ⟨ev, hev, rv, hrv, rfl⟩ |
          ⟨ev, hev, civ, hciv, rfl⟩ | ⟨ev, hev, civ, hciv, rfl⟩
      · exact absurd (Or.inl rfl) hvP
      · have hmvIdle : m.getD (pmrBase x.initial.length ev + rv) 0 =
            pmrIdleFn x.initial.length sf (pmrBase x.initial.length ev + rv) := by
          refine hmIdleOf _ hv' ?_ hiv.symm ?_ ?_
          · have := pmrBase_add_range hev hrv; omega
          · have := pmrBase_add_range hev hrv; omega
          · intro t ht h; exact hvP (Or.inr (Or.inr (Or.inr ⟨t, ht, h⟩)))
        exact step_from_locked_xe hv hlen hReach he hlt hj hSat hm1 hLen2 hmEq
          hev hrv hi hv' hiv hmvIdle he1 he2 hsw1 hsw2 hrest
      · exact absurd (Or.inr (Or.inl ⟨ev, hev, civ, hciv, rfl⟩)) hvP
      · exact absurd (Or.inr (Or.inr (Or.inl ⟨ev, hev, civ, hciv, rfl⟩))) hvP

end Papers.arxiv_2410_14421
