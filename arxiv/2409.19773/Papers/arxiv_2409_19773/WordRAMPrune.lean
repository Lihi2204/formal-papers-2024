module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, Reham Mansour, "The problem of
   computing a $2$-T-connected spanning subgraph with minimum number of edges in directed
   graphs", arXiv:2409.19773, https://arxiv.org/abs/2409.19773. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19773.WordRAMCopy
import Papers.arxiv_2409_19773.MinimalBounds
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import Mathlib.Tactic.Linarith

/-!
# Concrete Word-RAM Edge-Pruning Routines ($2$-Edge- and $2$-$T$-Connectivity)

This module implements and verifies the greedy edge-pruning routines used in Algorithm 2.1
(lines 2 and 6), Lemma 3.1, and Algorithm 4.1 (lines 2–5) of `arXiv:2409.19773` on the concrete
`Cslib.WordRAM` standard-basis machine, charging every instruction:

* `Papers.arxiv_2409_19773.pruneTwoEdgeCode`, `pruneTwoEdgeCode_spec`: greedy $O(m(n+m))$
  $2$-edge-connected pruning over the input graph, outputting a minimal $2$-edge-connected edge
  list (`≤ 4n` edges) at `rResBase`.
* `Papers.arxiv_2409_19773.pruneTwoTLoopCode`, `pruneTwoTLoopCode_spec`: unified greedy
  $2$-$T$-connected pruning parametrized by source buffer (`fromInput : Bool`), yielding both
  Lemma 3.1's $O(m(n+m))$ pruning (`minimalTwoTLoopCode`) and Algorithm 4.1 lines 2–5's
  $O(n(n+m))$ pruning over `rResBase` (`pruneTwoTOnResCode`).
-/

open Cslib.WordRAM Relation Set TauCeti

namespace Papers.arxiv_2409_19773

public section

section PruneCode

open MainReg

/-- Greedy $2$-edge-connected edge pruning over the input graph (`O(m(n+m))` instructions),
writing the resulting minimal $2$-edge-connected subgraph into `rResBase`. -/
def pruneTwoEdgeCode (sub : M2TCWordRAMSubroutines) : Code .standard 40 :=
  ram[
    ⟪fillRangeConstCode rActBase rM cOne⟫;
    rI ← cZero;
    while rI < rM do [
      *rWb ← rN;
      ⟪copyActiveExceptCode true rActBase rM cTwo⟫;
      rPtr ← rWb + cOne;
      *rPtr ← rK;
      sWb ← rWb;
      ⟪sub.testTwoEdge.rename subEmbed⟫;
      if sRet = cOne then [
        rPtr ← rActBase + rI;
        *rPtr ← cZero
      ] else [
        rTmp3 ← cZero
      ];
      rI ← rI + cOne
    ];
    ⟪copyInputActiveToResCode⟫
  ]

private def pruneTwoTBody (fromInput : Bool) (rFlagBase rLen : Fin 40)
    (sub : M2TCWordRAMSubroutines) : Code .standard 40 :=
  ram[
    *rWb ← rN;
    ⟪copyBoolVecToWbCode⟫;
    ⟪copyActiveExceptCode fromInput rFlagBase rLen rTmp4⟫;
    rPtr ← rWb + cOne;
    *rPtr ← rK;
    sWb ← rWb;
    ⟪sub.testTwoT.rename subEmbed⟫;
    if sRet = cOne then [
      rPtr ← rFlagBase + rI;
      *rPtr ← cZero
    ] else [
      rTmp3 ← cZero
    ];
    rI ← rI + cOne
  ]

/-- Unified greedy $2$-$T$-connected edge pruning loop: when `fromInput = true`, prunes the
input edge list (`O(m(n+m))` instructions, Lemma 3.1); when `fromInput = false`, prunes the
edge buffer at `rResBase` (`O(n(n+m))` instructions, Algorithm 4.1 lines 2–5). Both write
`encodeEdgeList` to `rOutBase`. -/
def pruneTwoTLoopCode (fromInput : Bool) (sub : M2TCWordRAMSubroutines) : Code .standard 40 :=
  let rFlagBase := if fromInput then rActBase else rAct2Base
  let rLen := if fromInput then rM else rCntT
  let loadLen := if fromInput then ram[ rTmp3 ← cZero ] else ram[ rCntT ← *rResBase ]
  ram[
    ⟪loadLen⟫;
    ⟪fillRangeConstCode rFlagBase rLen cOne⟫;
    rTmp4 ← rN + cTwo;
    rI ← cZero;
    while rI < rLen do [
      ⟪pruneTwoTBody fromInput rFlagBase rLen sub⟫
    ];
    ⟪copyActiveToOutCode fromInput rFlagBase rLen⟫
  ]

/-- Concrete Word-RAM program for Lemma 3.1: greedy $2$-$T$-connected pruning of the input. -/
@[expose] def minimalTwoTLoopCode (sub : M2TCWordRAMSubroutines) : Code .standard 40 :=
  pruneTwoTLoopCode true sub

/-- Concrete Word-RAM program for Algorithm 4.1 lines 2–5: greedy $2$-$T$-connected pruning of
`rResBase`. -/
@[expose] def pruneTwoTOnResCode (sub : M2TCWordRAMSubroutines) : Code .standard 40 :=
  pruneTwoTLoopCode false sub

theorem minimalTwoTLoopCode_def (sub : M2TCWordRAMSubroutines) :
    minimalTwoTLoopCode sub = pruneTwoTLoopCode true sub := rfl

theorem pruneTwoTOnResCode_def (sub : M2TCWordRAMSubroutines) :
    pruneTwoTOnResCode sub = pruneTwoTLoopCode false sub := rfl

theorem pruneTwoEdgeCode_spec {w n m C : ℕ} {W : ℕ → ℕ → ℕ}
    {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W) (hW : WorkspaceMono W)
    {es : List (ℕ × ℕ)} {x : Data 40}
    (hes : ValidEdges n es) (hlen : es.length = m)
    (h2e : IsTwoEdgeConnected (edgesToDigraph n es))
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2) (h3 : x.regs cThree = 3)
    (hn : x.regs rN = n) (hm : x.regs rM = m)
    (hab : x.regs rActBase = actBaseAddr n m)
    (hrb : x.regs rResBase = resBaseAddr n m)
    (hwb : x.regs rWb = workBaseAddr n m)
    (hed : HoldsEdges (3 + n) es x.mem)
    (hfit : Fits w (workBaseAddr n m + 3 + n + 2 * m + W n m)) :
    ∃ (y : Data 40) (es₀ : List (ℕ × ℕ)),
      ExecWithin w (pruneTwoEdgeCode sub) x y
        (m * (21 * m + C * (n + m + 1) + 14) + 24 * m + 11) ∧
      ValidEdges n es₀ ∧
      edgesToDigraph n es₀ ≤ edgesToDigraph n es ∧
      IsMinimalTwoEdgeConnected (edgesToDigraph n es₀) ∧
      es₀.length ≤ 4 * n ∧
      y.mem (resBaseAddr n m) = es₀.length ∧
      HoldsEdges (resBaseAddr n m + 1) es₀ y.mem ∧
      (∀ a < actBaseAddr n m, y.mem a = x.mem a) ∧
      (∀ r : Fin 40, 16 ≤ r.val → r ≠ rI → r ≠ rJ → r ≠ rK → r ≠ rPtr →
        r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → y.regs r = x.regs r) := by
  suffices h : ∃ y : Data 40,
      ExecWithin w (pruneTwoEdgeCode sub) x y
        (m * (21 * m + C * (n + m + 1) + 14) + 24 * m + 11) ∧
      ∃ es₀ : List (ℕ × ℕ),
        ValidEdges n es₀ ∧
        edgesToDigraph n es₀ ≤ edgesToDigraph n es ∧
        IsMinimalTwoEdgeConnected (edgesToDigraph n es₀) ∧
        es₀.length ≤ 4 * n ∧
        y.mem (resBaseAddr n m) = es₀.length ∧
        HoldsEdges (resBaseAddr n m + 1) es₀ y.mem ∧
        (∀ a < actBaseAddr n m, y.mem a = x.mem a) ∧
        (∀ r : Fin 40, 16 ≤ r.val → r ≠ rI → r ≠ rJ → r ≠ rK → r ≠ rPtr →
          r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → y.regs r = x.regs r) by
    obtain ⟨y, hy, es₀, hrest⟩ := h
    exact ⟨y, es₀, hy, hrest⟩
  have hfit_act : Fits w (actBaseAddr n m + m) := by
    refine hfit.of_le ?_
    simp only [actBaseAddr_eq, workBaseAddr_eq]
    omega
  have hfit_res : Fits w (resBaseAddr n m + 1 + 2 * m) := by
    refine hfit.of_le ?_
    simp only [resBaseAddr_eq, workBaseAddr_eq]
    omega
  have hfit_wb : Fits w (workBaseAddr n m + 2 + 2 * m) := hfit.of_le (by omega)
  refine WP.exists_execWithin (w := w) (c := pruneTwoEdgeCode sub) ?_
  unfold pruneTwoEdgeCode
  wram_call (fillRangeConstCode_spec (w := w) (base := actBaseAddr n m) (len := m) (val := 1)
    (rBase := rActBase) (rLen := rM) (rVal := cOne)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    h0 h1 hab hm h1 hfit_act) with x₁ ⟨hx1_mem, hx1_frame, hx1_regs⟩
  have hx1_regs' : x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧ x₁.regs cTwo = 2 ∧
      x₁.regs cThree = 3 ∧ x₁.regs rN = n ∧ x₁.regs rM = m ∧
      x₁.regs rActBase = actBaseAddr n m ∧ x₁.regs rResBase = resBaseAddr n m ∧
      x₁.regs rWb = workBaseAddr n m := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hx1_regs, h0, h1, h2, h3, hn, hm, hab, hrb, hwb]
  wram_exec [hx1_regs'.1]
  let body : Code .standard 40 :=
    ram[
      *rWb ← rN;
      ⟪copyActiveExceptCode true rActBase rM cTwo⟫;
      rPtr ← rWb + cOne;
      *rPtr ← rK;
      sWb ← rWb;
      ⟪sub.testTwoEdge.rename subEmbed⟫;
      if sRet = cOne then [
        rPtr ← rActBase + rI;
        *rPtr ← cZero
      ] else [
        rTmp3 ← cZero
      ];
      rI ← rI + cOne
    ]
  let P (i : ℕ) (z : Data 40) : Prop :=
    ∃ act : ℕ → ℕ,
      z.regs cZero = 0 ∧ z.regs cOne = 1 ∧ z.regs cTwo = 2 ∧ z.regs cThree = 3 ∧
      z.regs rN = n ∧ z.regs rM = m ∧
      z.regs rActBase = actBaseAddr n m ∧ z.regs rResBase = resBaseAddr n m ∧
      z.regs rWb = workBaseAddr n m ∧
      (∀ j < m, z.mem (actBaseAddr n m + j) = act j) ∧
      (∀ j, i ≤ j → j < m → act j = 1) ∧
      (∀ a < actBaseAddr n m, z.mem a = x.mem a) ∧
      IsTwoEdgeConnected (edgesToDigraph n (activeSublist es act es.length)) ∧
      (∀ j < i, ∀ hj : j < es.length, act j = 1 →
        ¬ IsTwoEdgeConnected (edgesToDigraph n (activeSublist es act es.length) \
          edgeDigraph ⟨es[j].1, (hes.1 _ (List.getElem_mem hj)).1⟩
            ⟨es[j].2, (hes.1 _ (List.getElem_mem hj)).2⟩)) ∧
      (∀ r : Fin 40, 16 ≤ r.val → r ≠ rI → r ≠ rJ → r ≠ rK → r ≠ rPtr →
        r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → z.regs r = x.regs r)
  have hP0 : P 0 (x₁.set rI 0) := by
    refine ⟨fun _ ↦ 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [hx1_regs'.1]
    · wram_simp [hx1_regs'.2.1]
    · wram_simp [hx1_regs'.2.2.1]
    · wram_simp [hx1_regs'.2.2.2.1]
    · wram_simp [hx1_regs'.2.2.2.2.1]
    · wram_simp [hx1_regs'.2.2.2.2.2.1]
    · wram_simp [hx1_regs'.2.2.2.2.2.2.1]
    · wram_simp [hx1_regs'.2.2.2.2.2.2.2.1]
    · wram_simp [hx1_regs'.2.2.2.2.2.2.2.2]
    · intro j hj; wram_simp [hx1_mem j hj]
    · intro _ _ _; rfl
    · intro a ha; wram_simp [hx1_frame a (by omega)]
    · rwa [activeSublist_all_one (fun _ _ ↦ rfl)]
    · intro j hj; exact absurd hj (Nat.not_lt_zero _)
    · intro r _ hrI _ _ hrP _ _ _; wram_simp [hx1_regs r hrI hrP]
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := m)
    (T := 21 * m + C * (n + m + 1) + 12) (index := rI) (limit := rM) (body := body) P
    (fun z ⟨_, _, _, _, _, _, hzm, _⟩ ↦ hzm)
    (fun z ⟨act, hz0, hz1, hz2, hz3, hzn, hzm, hzab, hzrb, hzwb, hzact, h1ge, hframe,
        hz2e, hzmin, hregs⟩ hlt ↦ by
      set i := z.regs rI
      have hi_eq : z.regs rI = i := rfl
      have hi_lt : i < es.length := hlen.symm ▸ hlt
      have hacti : act i = 1 := h1ge i le_rfl hlt
      have hzed : HoldsEdges (3 + n) es z.mem := fun j hj ↦ by
        have hlt1 : 3 + n + 2 * j < actBaseAddr n m := by simp [actBaseAddr_eq]; omega
        have hlt2 : 3 + n + 2 * j + 1 < actBaseAddr n m := by simp [actBaseAddr_eq]; omega
        rw [hframe _ hlt1, hframe _ hlt2]
        exact hed j hj
      have hdisj_src : 3 + n + 2 * es.length ≤ workBaseAddr n m + 2 := by
        simp only [workBaseAddr_eq]; omega
      have hdisj_flag : actBaseAddr n m + es.length ≤ workBaseAddr n m + 2 := by
        simp only [actBaseAddr_eq, workBaseAddr_eq]; omega
      refine WP.exists_execWithin (w := w) (c := body) ?_
      dsimp only [body]
      wram_exec [hzwb, hzn]
      have hz_act' : ∀ j < es.length,
          (z.write (workBaseAddr n m) n).mem (actBaseAddr n m + j) = act j := fun j hj ↦ by
        rw [Data.write_mem,
          Function.update_of_ne (by simp [actBaseAddr_eq, workBaseAddr_eq]; omega)]
        exact hzact j (hlen ▸ hj)
      have hz_ed' : HoldsEdges (3 + n) es (z.write (workBaseAddr n m) n).mem :=
        fun j hj ↦ by
          have hne1 : 3 + n + 2 * j ≠ workBaseAddr n m := by simp [workBaseAddr_eq]; omega
          have hne2 : 3 + n + 2 * j + 1 ≠ workBaseAddr n m := by simp [workBaseAddr_eq]; omega
          simp only [Data.write_mem, Function.update_of_ne hne1, Function.update_of_ne hne2]
          exact hzed j hj
      have hcae := copyActiveExceptCode_spec (w := w) (n := n) (resBase := resBaseAddr n m)
        (flagBase := actBaseAddr n m) (dstOff := 2) (wb := workBaseAddr n m) (skip := i)
        true (rFlagBase := rActBase) (rLen := rM) (rDstOff := cTwo)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (x := z.write (workBaseAddr n m) n)
        hz0 hz1 hz3 hzn hzrb hzab (by simpa [hlen] using hzm) hz2 hzwb hi_eq
        hz_ed' hz_act' hdisj_src hdisj_flag (by simpa [hlen] using hfit_wb)
      wram_call hcae with y₁ ⟨hy1_k, hy1_ed, hy1_frame, hy1_regs⟩
      let es_exc := activeSublistExcept es act i es.length
      have hes_exc_len : es_exc.length ≤ m :=
        (activeSublistExcept_length_le es act i es.length).trans hlen.le
      have hy1_wb0 : y₁.mem (workBaseAddr n m) = n := by
        rw [hy1_frame (workBaseAddr n m) (by omega)]
        simp
      have hy1_regs' : y₁.regs cZero = 0 ∧ y₁.regs cOne = 1 ∧ y₁.regs cTwo = 2 ∧
          y₁.regs cThree = 3 ∧ y₁.regs rN = n ∧ y₁.regs rM = m ∧
          y₁.regs rActBase = actBaseAddr n m ∧ y₁.regs rResBase = resBaseAddr n m ∧
          y₁.regs rWb = workBaseAddr n m ∧ y₁.regs rI = i := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [hy1_regs, hz0, hz1, hz2, hz3, hzn, hzm, hzab, hzrb, hzwb, hi_eq]
      have hfit_wb1 : Fits w (workBaseAddr n m + 1) := hfit.of_le (by omega)
      wram_exec [hy1_regs'.2.2.2.2.2.2.2.2.1, hy1_regs'.2.1, hy1_k]
      let x_sub := ((((y₁.set rPtr (workBaseAddr n m + 1)).write (workBaseAddr n m + 1)
        es_exc.length).set sWb (workBaseAddr n m))).comap subEmbed
      have hx_sub_wb : x_sub.regs SubReg.wb = workBaseAddr n m := by simp [x_sub, MainReg.sWb_eq]
      have hx_sub_0 : x_sub.mem (workBaseAddr n m) = n := by
        simp [x_sub, Function.update_of_ne, hy1_wb0]
      have hx_sub_1 : x_sub.mem (workBaseAddr n m + 1) = es_exc.length := by
        simp [x_sub]
      have hx_sub_ed : HoldsEdges (workBaseAddr n m + 2) es_exc x_sub.mem := fun j hj ↦ by
        have hne1 : workBaseAddr n m + 2 + 2 * j ≠ workBaseAddr n m + 1 := by omega
        have hne2 : workBaseAddr n m + 2 + 2 * j + 1 ≠ workBaseAddr n m + 1 := by omega
        obtain ⟨h0j, h1j⟩ := hy1_ed j hj
        simp only [x_sub, Data.comap_mem, Data.set_mem, Data.write_mem,
          Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact ⟨h0j, h1j⟩
      have hfit_sub : Fits w (workBaseAddr n m + W n es_exc.length) :=
        hfit.of_le (Nat.add_le_add_left (hW le_rfl hes_exc_len) _ |>.trans (by omega))
      have hcall := hsub.1 w (workBaseAddr n m) es_exc.length es_exc x_sub
        (validEdges_activeSublistExcept hes act i es.length) rfl
        hx_sub_wb hx_sub_0 hx_sub_1 hx_sub_ed hfit_sub
      wram_call hcall renamed subEmbed_injective with y₂ ⟨⟨hy2_iff, hy2_le1, hy2_mem⟩, hy2_regs⟩
      have hy2_regs' : ∀ r : Fin 40, 16 ≤ r.val → r ≠ rPtr → y₂.regs r = y₁.regs r :=
        fun r hr hrp ↦ by
          have hne : ∀ j : Fin 16, subEmbed j ≠ r := fun j ↦ subEmbed_ne_of_le hr
          have hne_wb : r ≠ sWb := fun h ↦ hne SubReg.wb h.symm
          rw [hy2_regs r hne]
          simp [Data.set_regs, Data.write_regs, Function.update_of_ne hne_wb,
            Function.update_of_ne hrp]
      have hy2_0 : y₂.regs cZero = 0 := by
        rw [hy2_regs' cZero (by decide) (by decide), hy1_regs'.1]
      have hy2_1 : y₂.regs cOne = 1 := by
        rw [hy2_regs' cOne (by decide) (by decide), hy1_regs'.2.1]
      have hy2_ab : y₂.regs rActBase = actBaseAddr n m := by
        rw [hy2_regs' rActBase (by decide) (by decide), hy1_regs'.2.2.2.2.2.2.1]
      have hy2_i : y₂.regs rI = i := by
        rw [hy2_regs' rI (by decide) (by decide), hy1_regs'.2.2.2.2.2.2.2.2.2]
      have hy2_sret : y₂.regs sRet = (y₂.comap subEmbed).regs SubReg.ret := rfl
      have hy2_2e_iff : y₂.regs sRet = 1 ↔ IsTwoEdgeConnected (edgesToDigraph n es_exc) := by
        simpa [hy2_sret] using hy2_iff
      have hy2_frame : ∀ a < workBaseAddr n m, y₂.mem a = y₁.mem a := fun a ha ↦ by
        have hne1 : a ≠ workBaseAddr n m + 1 := by omega
        have hm := hy2_mem a ha
        simp only [x_sub, Data.comap_mem, Data.set_mem, Data.write_mem,
          Function.update_of_ne hne1] at hm
        exact hm
      have hy2_mem_act : ∀ j < m, y₂.mem (actBaseAddr n m + j) = act j := fun j hj ↦ by
        have hlt_wb : actBaseAddr n m + j < workBaseAddr n m := by
          simp [actBaseAddr_eq, workBaseAddr_eq]; omega
        have hne_wb : actBaseAddr n m + j ≠ workBaseAddr n m := by omega
        have hnot_dst : ¬(workBaseAddr n m + 2 ≤ actBaseAddr n m + j ∧
            actBaseAddr n m + j < workBaseAddr n m + 2 + 2 * es.length) := by omega
        rw [hy2_frame _ hlt_wb, hy1_frame _ hnot_dst, Data.write_mem,
          Function.update_of_ne hne_wb]
        exact hzact j hj
      have hfit_ai : Fits w (actBaseAddr n m + i) := hfit.of_le (by
        simp [actBaseAddr_eq, workBaseAddr_eq]; omega)
      have hfit_i1 : Fits w (i + 1) := hfit.of_le (by simp [workBaseAddr_eq]; omega)
      have he_exc_eq : edgesToDigraph n es_exc =
          edgesToDigraph n (activeSublist es act es.length) \
            edgeDigraph ⟨es[i].1, (hes.1 _ (List.getElem_mem hi_lt)).1⟩
              ⟨es[i].2, (hes.1 _ (List.getElem_mem hi_lt)).2⟩ :=
        edgesToDigraph_activeSublistExcept hes hi_lt hacti
      have hsub_len_exc : C * (n + es_exc.length + 1) ≤ C * (n + m + 1) :=
        Nat.mul_le_mul_left C (by omega)
      by_cases hsret1 : y₂.regs sRet = 1
      · have h2e_exc : IsTwoEdgeConnected (edgesToDigraph n es_exc) := hy2_2e_iff.mp hsret1
        wram_exec [hy2_0, hy2_1, hy2_ab, hy2_i, hsret1, hlen]
        let act' := Function.update act i 0
        have hsub_eq : edgesToDigraph n (activeSublist es act' es.length) =
            edgesToDigraph n es_exc := by
          rw [edgesToDigraph_activeSublist_update_zero hes hi_lt hacti, he_exc_eq]
        refine ⟨⟨act', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          by wram_simp⟩
        · wram_simp [hy2_0]
        · wram_simp [hy2_1]
        · wram_simp [hy2_regs' cTwo (by decide) (by decide), hy1_regs'.2.2.1]
        · wram_simp [hy2_regs' cThree (by decide) (by decide), hy1_regs'.2.2.2.1]
        · wram_simp [hy2_regs' rN (by decide) (by decide), hy1_regs'.2.2.2.2.1]
        · wram_simp [hy2_regs' rM (by decide) (by decide), hy1_regs'.2.2.2.2.2.1]
        · wram_simp [hy2_ab]
        · wram_simp [hy2_regs' rResBase (by decide) (by decide), hy1_regs'.2.2.2.2.2.2.2.1]
        · wram_simp [hy2_regs' rWb (by decide) (by decide), hy1_regs'.2.2.2.2.2.2.2.2.1]
        · intro j hj
          wram_simp
          by_cases hji : j = i
          · subst hji; simp [act']
          · have haddr : actBaseAddr n m + j ≠ actBaseAddr n m + i := by omega
            simp [act', Function.update_of_ne haddr, Function.update_of_ne hji, hy2_mem_act j hj]
        · intro j hj1 hj2
          have hne : j ≠ i := by omega
          simp [act', Function.update_of_ne hne, h1ge j (by omega) hj2]
        · intro a ha
          wram_simp
          have hne_wb : a ≠ workBaseAddr n m := by
            simp only [actBaseAddr_eq, workBaseAddr_eq] at ha ⊢; omega
          have ha_wb : a < workBaseAddr n m := by
            simp only [actBaseAddr_eq, workBaseAddr_eq] at ha ⊢; omega
          have ha_dst : ¬(workBaseAddr n m + 2 ≤ a ∧
              a < workBaseAddr n m + 2 + 2 * es.length) := by
            simp only [actBaseAddr_eq, workBaseAddr_eq] at ha ⊢; omega
          rw [hy2_frame a ha_wb, hy1_frame a ha_dst, Data.write_mem,
            Function.update_of_ne hne_wb, hframe a ha]
        · rwa [hsub_eq]
        · intro j hj hj_lt hact'j
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
          · have hactj : act j = 1 := by
              simpa [act', Function.update_of_ne (Nat.ne_of_lt hjlt)] using hact'j
            intro h2e_del
            apply hzmin j hjlt hj_lt hactj
            refine h2e_del.mono (sdiff_le_sdiff_right ?_)
            exact edgesToDigraph_activeSublist_mono_act fun k _ hk ↦ by
              by_cases hki : k = i
              · subst hki; simp [act'] at hk
              · simpa [act', Function.update_of_ne hki] using hk
          · simp [act'] at hact'j
        · intro r hr16 hrI hrJ hrK hrP hr1 hr2 hr3
          wram_simp
          rw [hy2_regs' r hr16 hrP, hy1_regs r hrK hrJ hrP hr1 hr2 hr3]
          simp only [Data.write_regs]
          exact hregs r hr16 hrI hrJ hrK hrP hr1 hr2 hr3
      · have hnot2e_exc : ¬ IsTwoEdgeConnected (edgesToDigraph n es_exc) := fun h ↦
          hsret1 (hy2_2e_iff.mpr h)
        wram_exec [hy2_0, hy2_1, hy2_i, hsret1, hlen]
        refine ⟨⟨act, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          by wram_simp⟩
        · wram_simp [hy2_0]
        · wram_simp [hy2_1]
        · wram_simp [hy2_regs' cTwo (by decide) (by decide), hy1_regs'.2.2.1]
        · wram_simp [hy2_regs' cThree (by decide) (by decide), hy1_regs'.2.2.2.1]
        · wram_simp [hy2_regs' rN (by decide) (by decide), hy1_regs'.2.2.2.2.1]
        · wram_simp [hy2_regs' rM (by decide) (by decide), hy1_regs'.2.2.2.2.2.1]
        · wram_simp [hy2_ab]
        · wram_simp [hy2_regs' rResBase (by decide) (by decide), hy1_regs'.2.2.2.2.2.2.2.1]
        · wram_simp [hy2_regs' rWb (by decide) (by decide), hy1_regs'.2.2.2.2.2.2.2.2.1]
        · intro j hj; wram_simp [hy2_mem_act j hj]
        · intro j hj1 hj2; exact h1ge j (by omega) hj2
        · intro a ha
          wram_simp
          have hne_wb : a ≠ workBaseAddr n m := by
            simp only [actBaseAddr_eq, workBaseAddr_eq] at ha ⊢; omega
          have ha_wb : a < workBaseAddr n m := by
            simp only [actBaseAddr_eq, workBaseAddr_eq] at ha ⊢; omega
          have ha_dst : ¬(workBaseAddr n m + 2 ≤ a ∧
              a < workBaseAddr n m + 2 + 2 * es.length) := by
            simp only [actBaseAddr_eq, workBaseAddr_eq] at ha ⊢; omega
          rw [hy2_frame a ha_wb, hy1_frame a ha_dst, Data.write_mem,
            Function.update_of_ne hne_wb, hframe a ha]
        · exact hz2e
        · intro j hj hj_lt hactj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
          · exact hzmin j hjlt hj_lt hactj
          · rwa [← he_exc_eq]
        · intro r hr16 hrI hrJ hrK hrP hr1 hr2 hr3
          wram_simp
          rw [hy2_regs' r hr16 hrP, hy1_regs r hrK hrJ hrP hr1 hr2 hr3]
          simp only [Data.write_regs]
          exact hregs r hr16 hrI hrJ hrK hrP hr1 hr2 hr3)
    (by wram_simp [hx1_regs']; omega) hP0
  refine WP.of_spec hloop ?_
  rintro z ⟨⟨act, hz0, hz1, hz2, hz3, hzn, hzm, hzab, hzrb, hzwb, hzact, _, hframe,
    hz2e, hzmin, hregs⟩, _⟩
  have hzed : HoldsEdges (3 + n) es z.mem := fun j hj ↦ by
    rw [hframe _ (by simp [actBaseAddr_eq]; omega), hframe _ (by simp [actBaseAddr_eq]; omega)]
    exact hed j hj
  have hdisj_src : 3 + n + 2 * es.length ≤ resBaseAddr n m := by
    simp [resBaseAddr_eq]; omega
  have hdisj_act : actBaseAddr n m + es.length ≤ resBaseAddr n m := by
    simp [actBaseAddr_eq, resBaseAddr_eq]; omega
  wram_call (copyInputActiveToResCode_spec (w := w) (n := n) (actBase := actBaseAddr n m)
    (resBase := resBaseAddr n m) hz0 hz1 hz3 hzn (by simpa [hlen] using hzm) hzab hzrb
    hzed (by simpa [hlen] using hzact) hdisj_src hdisj_act (by simpa [hlen] using hfit_res))
    with y ⟨hy_len, hy_ed, hy_frame, hy_regs⟩
  let es₀ := activeSublist es act es.length
  have hvalid0 : ValidEdges n es₀ := validEdges_activeSublist hes act es.length
  have hmin0 : IsMinimalTwoEdgeConnected (edgesToDigraph n es₀) := by
    refine isMinimalTwoEdgeConnected_iff.mpr ⟨hz2e, fun u v huv ↦ ?_⟩
    obtain ⟨j, hj1, hj2, hactj, hje⟩ := mem_activeSublist_iff.mp huv
    have hj_eq : ⟨es[j].1, (hes.1 _ (List.getElem_mem hj2)).1⟩ = u ∧
        ⟨es[j].2, (hes.1 _ (List.getElem_mem hj2)).2⟩ = v := by
      constructor <;> ext <;> simp [hje]
    rw [← hj_eq.1, ← hj_eq.2]
    exact hzmin j (hlen ▸ hj2) hj2 hactj
  have harcs0 : es₀.length ≤ 4 * n := by
    rw [← arcCount_edgesToDigraph hvalid0]
    simpa using arcCount_le_four_mul_of_isMinimalTwoEdgeConnected hmin0
  refine ⟨by wram_simp; ring_nf; omega, es₀, hvalid0,
    edgesToDigraph_activeSublist_le act es.length, hmin0,
    harcs0, hy_len, hy_ed, ?_, ?_⟩
  · intro a ha
    have hnot : ¬(resBaseAddr n m ≤ a ∧ a < resBaseAddr n m + 1 + 2 * es.length) := by
      simp [actBaseAddr_eq, resBaseAddr_eq] at ha ⊢; omega
    rw [hy_frame a hnot, hframe a ha]
  · intro r hr16 hrI hrJ hrK hrP hr1 hr2 hr3
    rw [hy_regs r hrI hrK hrP hr1 hr2 hr3]
    exact hregs r hr16 hrI hrJ hrK hrP hr1 hr2 hr3

private def PruneTwoTInv (rFlagBase rLen : Fin 40)
    (flagBase resBase outBase wb n : ℕ) (T : Fin n → Bool) (es : List (ℕ × ℕ))
    (hes : ValidEdges n es) (x : Data 40) (i : ℕ) (z : Data 40) : Prop :=
  ∃ act : ℕ → ℕ,
    z.regs cZero = 0 ∧ z.regs cOne = 1 ∧ z.regs cTwo = 2 ∧ z.regs cThree = 3 ∧
    z.regs rN = n ∧ z.regs rResBase = resBase ∧
    z.regs rOutBase = outBase ∧ z.regs rWb = wb ∧
    z.regs rFlagBase = flagBase ∧ z.regs rLen = es.length ∧ z.regs rTmp4 = n + 2 ∧
    (∀ j < es.length, z.mem (flagBase + j) = act j) ∧
    (∀ j, i ≤ j → j < es.length → act j = 1) ∧
    (∀ a < flagBase, z.mem a = x.mem a) ∧
    IsTwoTConnected (edgesToDigraph n (activeSublist es act es.length)) (targetSet T) ∧
    (∀ j < i, ∀ hj : j < es.length, act j = 1 →
      ¬ IsTwoTConnected (edgesToDigraph n (activeSublist es act es.length) \
        edgeDigraph ⟨es[j].1, (hes.1 _ (List.getElem_mem hj)).1⟩
          ⟨es[j].2, (hes.1 _ (List.getElem_mem hj)).2⟩) (targetSet T)) ∧
    (∀ r : Fin 40, 16 ≤ r.val → r ≠ rCntT → r ≠ rI → r ≠ rJ → r ≠ rK → r ≠ rPtr →
      r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → z.regs r = x.regs r)

private theorem pruneTwoTBody_spec {w n m flagBase C : ℕ} {W : ℕ → ℕ → ℕ}
    (fromInput : Bool) (rFlagBase rLen : Fin 40)
    {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W) (hW : WorkspaceMono W)
    {T : Fin n → Bool} {es : List (ℕ × ℕ)} (hes : ValidEdges n es)
    {x z : Data 40}
    (hrFI : rFlagBase ≠ rI) (hrFJ : rFlagBase ≠ rJ) (hrFK : rFlagBase ≠ rK)
    (hrFP : rFlagBase ≠ rPtr) (hrF1 : rFlagBase ≠ rTmp1) (hrF2 : rFlagBase ≠ rTmp2)
    (hrF3 : rFlagBase ≠ rTmp3) (hrFb : 16 ≤ rFlagBase.val)
    (hrLI : rLen ≠ rI) (hrLJ : rLen ≠ rJ) (hrLK : rLen ≠ rK)
    (hrLP : rLen ≠ rPtr) (hrL1 : rLen ≠ rTmp1) (hrL2 : rLen ≠ rTmp2)
    (hrL3 : rLen ≠ rTmp3) (hrLb : 16 ≤ rLen.val)
    (hlen_le_m : es.length ≤ m)
    (hT_lt : 3 + n ≤ flagBase)
    (hsrc_lt : (if fromInput then 3 + n else resBaseAddr n m + 1) + 2 * es.length ≤ flagBase)
    (hflag_end : flagBase + es.length ≤ outBaseAddr n m)
    (hT : HoldsBoolVec 3 T x.mem)
    (hed : HoldsEdges (if fromInput then 3 + n else resBaseAddr n m + 1) es x.mem)
    (hfit : Fits w (workBaseAddr n m + 3 + n + 2 * m + W n m))
    (hz : PruneTwoTInv rFlagBase rLen flagBase (resBaseAddr n m) (outBaseAddr n m)
      (workBaseAddr n m) n T es hes x (z.regs rI) z)
    (hlt : z.regs rI < es.length) :
    ∃ z', ExecWithin w (pruneTwoTBody fromInput rFlagBase rLen sub) z z'
        (8 * n + 21 * es.length + C * (n + es.length + 1) + 15) ∧
      PruneTwoTInv rFlagBase rLen flagBase (resBaseAddr n m) (outBaseAddr n m)
        (workBaseAddr n m) n T es hes x (z.regs rI + 1) z' ∧
      z'.regs rI = z.regs rI + 1 := by
  rcases hz with ⟨act, hz0, hz1, hz2, hz3, hzn, hzrb, hzob, hzwb, hzfb, hzl, hzt4, hzact, h1ge,
    hframe, hz2t, hzmin, hregs⟩
  set i := z.regs rI
  have hi_eq : z.regs rI = i := rfl
  have hi_lt : i < es.length := hlt
  have hacti : act i = 1 := h1ge i le_rfl hi_lt
  have hz_T : HoldsBoolVec 3 T z.mem := fun v ↦ by
    rw [hframe _ (by omega)]
    exact hT v
  have hdisj_T : 3 + n ≤ workBaseAddr n m := by simp [workBaseAddr_eq]; omega
  have hfb_wb : flagBase + es.length ≤ workBaseAddr n m :=
    hflag_end.trans (by simp [outBaseAddr_eq, workBaseAddr_eq]; omega)
  have hfit_wb_T : Fits w (workBaseAddr n m + 2 + n) := hfit.of_le (by omega)
  have hfit_wb_edges : Fits w (workBaseAddr n m + (n + 2) + 2 * es.length) :=
    hfit.of_le (by omega)
  refine WP.exists_execWithin (w := w) (c := pruneTwoTBody fromInput rFlagBase rLen sub) ?_
  unfold pruneTwoTBody
  wram_exec [hzwb, hzn]
  have hz_T' : HoldsBoolVec 3 T (z.write (workBaseAddr n m) n).mem := fun v ↦ by
    rw [Data.write_mem, Function.update_of_ne (by simp [workBaseAddr_eq]; omega)]
    exact hz_T v
  wram_call (copyBoolVecToWbCode_spec (w := w) (n := n) (wb := workBaseAddr n m)
    hz0 hz1 hz2 hz3 hzn hzwb hz_T' hdisj_T hfit_wb_T) with y₀ ⟨hy0_T, hy0_frame, hy0_regs⟩
  have hy0_regs' : y₀.regs cZero = 0 ∧ y₀.regs cOne = 1 ∧ y₀.regs cTwo = 2 ∧
      y₀.regs cThree = 3 ∧ y₀.regs rN = n ∧ y₀.regs rResBase = resBaseAddr n m ∧
      y₀.regs rOutBase = outBaseAddr n m ∧ y₀.regs rWb = workBaseAddr n m ∧
      y₀.regs rFlagBase = flagBase ∧ y₀.regs rLen = es.length ∧ y₀.regs rTmp4 = n + 2 ∧
      y₀.regs rI = i := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hy0_regs _ (by decide) (by decide) (by decide), Data.write_regs]; exact hz0
    · rw [hy0_regs _ (by decide) (by decide) (by decide), Data.write_regs]; exact hz1
    · rw [hy0_regs _ (by decide) (by decide) (by decide), Data.write_regs]; exact hz2
    · rw [hy0_regs _ (by decide) (by decide) (by decide), Data.write_regs]; exact hz3
    · rw [hy0_regs _ (by decide) (by decide) (by decide), Data.write_regs]; exact hzn
    · rw [hy0_regs _ (by decide) (by decide) (by decide), Data.write_regs]; exact hzrb
    · rw [hy0_regs _ (by decide) (by decide) (by decide), Data.write_regs]; exact hzob
    · rw [hy0_regs _ (by decide) (by decide) (by decide), Data.write_regs]; exact hzwb
    · rw [hy0_regs _ hrFJ hrFP hrF1, Data.write_regs]; exact hzfb
    · rw [hy0_regs _ hrLJ hrLP hrL1, Data.write_regs]; exact hzl
    · rw [hy0_regs _ (by decide) (by decide) (by decide), Data.write_regs]; exact hzt4
    · rw [hy0_regs _ (by decide) (by decide) (by decide), Data.write_regs]
  have hy0_ed : HoldsEdges (if fromInput then 3 + n else resBaseAddr n m + 1) es y₀.mem :=
    fun j hj ↦ by
      have h1_fb : (if fromInput then 3 + n else resBaseAddr n m + 1) + 2 * j < flagBase := by
        omega
      have h2_fb :
          (if fromInput then 3 + n else resBaseAddr n m + 1) + 2 * j + 1 < flagBase := by
        omega
      have h1_not : ¬(workBaseAddr n m + 2 ≤
          (if fromInput then 3 + n else resBaseAddr n m + 1) + 2 * j ∧
          (if fromInput then 3 + n else resBaseAddr n m + 1) + 2 * j <
            workBaseAddr n m + 2 + n) := by omega
      have h2_not : ¬(workBaseAddr n m + 2 ≤
          (if fromInput then 3 + n else resBaseAddr n m + 1) + 2 * j + 1 ∧
          (if fromInput then 3 + n else resBaseAddr n m + 1) + 2 * j + 1 <
            workBaseAddr n m + 2 + n) := by omega
      have h1_ne : (if fromInput then 3 + n else resBaseAddr n m + 1) + 2 * j ≠
          workBaseAddr n m := by omega
      have h2_ne : (if fromInput then 3 + n else resBaseAddr n m + 1) + 2 * j + 1 ≠
          workBaseAddr n m := by omega
      rw [hy0_frame _ h1_not, hy0_frame _ h2_not]
      simp only [Data.write_mem, Function.update_of_ne h1_ne, Function.update_of_ne h2_ne]
      rw [hframe _ h1_fb, hframe _ h2_fb]
      exact hed j hj
  have hy0_act : ∀ j < es.length, y₀.mem (flagBase + j) = act j := fun j hj ↦ by
    have hlt_wb : flagBase + j < workBaseAddr n m := by omega
    rw [hy0_frame _ (by omega), Data.write_mem, Function.update_of_ne (by omega)]
    exact hzact j hj
  have hdisj_src' : (if fromInput then 3 + n else resBaseAddr n m + 1) + 2 * es.length ≤
      workBaseAddr n m + (n + 2) := by omega
  have hdisj_flag' : flagBase + es.length ≤ workBaseAddr n m + (n + 2) := by omega
  have hcae := copyActiveExceptCode_spec (w := w) (n := n) (resBase := resBaseAddr n m)
    (rFlagBase := rFlagBase) (rLen := rLen) (rDstOff := rTmp4)
    (flagBase := flagBase) (dstOff := n + 2) (wb := workBaseAddr n m) (skip := i)
    fromInput hrFK hrFJ hrFP hrF1 hrF2 hrF3 hrLK hrLJ hrLP hrL1 hrL2 hrL3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hy0_regs'.1 hy0_regs'.2.1 hy0_regs'.2.2.2.1 hy0_regs'.2.2.2.2.1
    hy0_regs'.2.2.2.2.2.1 hy0_regs'.2.2.2.2.2.2.2.2.1 hy0_regs'.2.2.2.2.2.2.2.2.2.1
    hy0_regs'.2.2.2.2.2.2.2.2.2.2.1 hy0_regs'.2.2.2.2.2.2.2.1 hy0_regs'.2.2.2.2.2.2.2.2.2.2.2
    hy0_ed hy0_act hdisj_src' hdisj_flag' hfit_wb_edges
  wram_call hcae with y₁ ⟨hy1_k, hy1_ed, hy1_frame, hy1_regs⟩
  let es_exc := activeSublistExcept es act i es.length
  have hes_exc_len : es_exc.length ≤ m :=
    (activeSublistExcept_length_le es act i es.length).trans hlen_le_m
  have hy1_wb0 : y₁.mem (workBaseAddr n m) = n := by
    rw [hy1_frame _ (by omega), hy0_frame _ (by omega)]
    simp
  have hy1_T : HoldsBoolVec (workBaseAddr n m + 2) T y₁.mem := fun v ↦ by
    rw [hy1_frame _ (by omega)]
    exact hy0_T v
  have hy1_regs' : y₁.regs cZero = 0 ∧ y₁.regs cOne = 1 ∧ y₁.regs cTwo = 2 ∧
      y₁.regs cThree = 3 ∧ y₁.regs rN = n ∧ y₁.regs rResBase = resBaseAddr n m ∧
      y₁.regs rOutBase = outBaseAddr n m ∧ y₁.regs rWb = workBaseAddr n m ∧
      y₁.regs rFlagBase = flagBase ∧ y₁.regs rLen = es.length ∧ y₁.regs rTmp4 = n + 2 ∧
      y₁.regs rI = i := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hy1_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hy0_regs'.1]
    · rw [hy1_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hy0_regs'.2.1]
    · rw [hy1_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hy0_regs'.2.2.1]
    · rw [hy1_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hy0_regs'.2.2.2.1]
    · rw [hy1_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hy0_regs'.2.2.2.2.1]
    · rw [hy1_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hy0_regs'.2.2.2.2.2.1]
    · rw [hy1_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hy0_regs'.2.2.2.2.2.2.1]
    · rw [hy1_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hy0_regs'.2.2.2.2.2.2.2.1]
    · rw [hy1_regs _ hrFK hrFJ hrFP hrF1 hrF2 hrF3, hy0_regs'.2.2.2.2.2.2.2.2.1]
    · rw [hy1_regs _ hrLK hrLJ hrLP hrL1 hrL2 hrL3, hy0_regs'.2.2.2.2.2.2.2.2.2.1]
    · rw [hy1_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hy0_regs'.2.2.2.2.2.2.2.2.2.2.1]
    · rw [hy1_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hy0_regs'.2.2.2.2.2.2.2.2.2.2.2]
  have hfit_wb1 : Fits w (workBaseAddr n m + 1) := hfit.of_le (by omega)
  wram_exec [hy1_regs'.2.2.2.2.2.2.2.1, hy1_regs'.2.1, hy1_k]
  let x_sub := ((((y₁.set rPtr (workBaseAddr n m + 1)).write
    (workBaseAddr n m + 1) es_exc.length).set sWb (workBaseAddr n m))).comap subEmbed
  have hx_sub_wb : x_sub.regs SubReg.wb = workBaseAddr n m := by simp [x_sub, MainReg.sWb_eq]
  have hx_sub_0 : x_sub.mem (workBaseAddr n m) = n := by
    have hne : workBaseAddr n m ≠ workBaseAddr n m + 1 := by omega
    dsimp only [x_sub]
    simp only [Data.comap_mem, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
    exact hy1_wb0
  have hx_sub_1 : x_sub.mem (workBaseAddr n m + 1) = es_exc.length := by
    dsimp only [x_sub]
    simp [Data.comap_mem, Data.set_mem, Data.write_mem]
  have hx_sub_T : HoldsBoolVec (workBaseAddr n m + 2) T x_sub.mem := fun v ↦ by
    have hne : workBaseAddr n m + 2 + v.val ≠ workBaseAddr n m + 1 := by omega
    dsimp only [x_sub]
    simp only [Data.comap_mem, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
    exact hy1_T v
  have hx_sub_ed : HoldsEdges (workBaseAddr n m + 2 + n) es_exc x_sub.mem := fun j hj ↦ by
    have hne1 : workBaseAddr n m + 2 + n + 2 * j ≠ workBaseAddr n m + 1 := by omega
    have hne2 : workBaseAddr n m + 2 + n + 2 * j + 1 ≠ workBaseAddr n m + 1 := by omega
    obtain ⟨h0j, h1j⟩ := hy1_ed j hj
    dsimp only [x_sub]
    simp only [Data.comap_mem, Data.set_mem, Data.write_mem,
      Function.update_of_ne hne1, Function.update_of_ne hne2]
    exact ⟨by convert h0j using 2; omega, by convert h1j using 2; omega⟩
  have hfit_sub : Fits w (workBaseAddr n m + W n es_exc.length) :=
    hfit.of_le (Nat.add_le_add_left (hW le_rfl hes_exc_len) _ |>.trans (by omega))
  have hcall := hsub.2.1 w (workBaseAddr n m) es_exc.length T es_exc x_sub
    (validEdges_activeSublistExcept hes act i es.length) rfl
    hx_sub_wb hx_sub_0 hx_sub_1 hx_sub_T hx_sub_ed hfit_sub
  wram_call hcall renamed subEmbed_injective with y₂ ⟨⟨hy2_iff, hy2_le1, hy2_mem⟩, hy2_regs⟩
  have hy2_regs' : ∀ r : Fin 40, 16 ≤ r.val → r ≠ rPtr → y₂.regs r = y₁.regs r :=
    fun r hr hrp ↦ by
      have hne : ∀ j : Fin 16, subEmbed j ≠ r := fun j ↦ subEmbed_ne_of_le hr
      have hne_wb : r ≠ sWb := fun h ↦ hne SubReg.wb h.symm
      rw [hy2_regs r hne]
      simp [Data.set_regs, Data.write_regs, Function.update_of_ne hne_wb,
        Function.update_of_ne hrp]
  have hy2_0 : y₂.regs cZero = 0 := by
    rw [hy2_regs' cZero (by decide) (by decide), hy1_regs'.1]
  have hy2_1 : y₂.regs cOne = 1 := by
    rw [hy2_regs' cOne (by decide) (by decide), hy1_regs'.2.1]
  have hy2_fb : y₂.regs rFlagBase = flagBase := by
    rw [hy2_regs' rFlagBase hrFb hrFP, hy1_regs'.2.2.2.2.2.2.2.2.1]
  have hy2_i : y₂.regs rI = i := by
    rw [hy2_regs' rI (by decide) (by decide), hy1_regs'.2.2.2.2.2.2.2.2.2.2.2]
  have hy2_sret : y₂.regs sRet = (y₂.comap subEmbed).regs SubReg.ret := rfl
  have hy2_2t_iff :
      y₂.regs sRet = 1 ↔ IsTwoTConnected (edgesToDigraph n es_exc) (targetSet T) := by
    simpa [hy2_sret] using hy2_iff
  have hy2_frame : ∀ a < workBaseAddr n m, y₂.mem a = y₁.mem a := fun a ha ↦ by
    have hne1 : a ≠ workBaseAddr n m + 1 := by omega
    have hm := hy2_mem a ha
    simp only [x_sub, Data.comap_mem, Data.set_mem, Data.write_mem,
      Function.update_of_ne hne1] at hm
    exact hm
  have hy2_mem_act : ∀ j < es.length, y₂.mem (flagBase + j) = act j := fun j hj ↦ by
    have hlt_wb : flagBase + j < workBaseAddr n m := by omega
    rw [hy2_frame _ hlt_wb, hy1_frame _ (by omega), hy0_frame _ (by omega),
      Data.write_mem, Function.update_of_ne (by omega)]
    exact hzact j hj
  have hfit_fi : Fits w (flagBase + i) := hfit.of_le (by omega)
  have hfit_i1 : Fits w (i + 1) := hfit.of_le (by simp [workBaseAddr_eq]; omega)
  have he_exc_eq : edgesToDigraph n es_exc =
      edgesToDigraph n (activeSublist es act es.length) \
        edgeDigraph ⟨es[i].1, (hes.1 _ (List.getElem_mem hi_lt)).1⟩
          ⟨es[i].2, (hes.1 _ (List.getElem_mem hi_lt)).2⟩ :=
    edgesToDigraph_activeSublistExcept hes hi_lt hacti
  have hsub_len_exc : C * (n + es_exc.length + 1) ≤ C * (n + es.length + 1) := by
    have h_exc := activeSublistExcept_length_le es act i es.length
    change es_exc.length ≤ es.length at h_exc
    exact Nat.mul_le_mul_left C (by omega)
  by_cases hsret1 : y₂.regs sRet = 1
  · have h2t_exc : IsTwoTConnected (edgesToDigraph n es_exc) (targetSet T) :=
      hy2_2t_iff.mp hsret1
    wram_exec [hy2_0, hy2_1, hy2_fb, hy2_i, hsret1]
    let act' := Function.update act i 0
    have hsub_eq : edgesToDigraph n (activeSublist es act' es.length) =
        edgesToDigraph n es_exc := by
      rw [edgesToDigraph_activeSublist_update_zero hes hi_lt hacti, he_exc_eq]
    refine ⟨⟨act', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by wram_simp⟩
    · wram_simp [hy2_0]
    · wram_simp [hy2_1]
    · wram_simp [hy2_regs' cTwo (by decide) (by decide), hy1_regs'.2.2.1]
    · wram_simp [hy2_regs' cThree (by decide) (by decide), hy1_regs'.2.2.2.1]
    · wram_simp [hy2_regs' rN (by decide) (by decide), hy1_regs'.2.2.2.2.1]
    · wram_simp [hy2_regs' rResBase (by decide) (by decide), hy1_regs'.2.2.2.2.2.1]
    · wram_simp [hy2_regs' rOutBase (by decide) (by decide), hy1_regs'.2.2.2.2.2.2.1]
    · wram_simp [hy2_regs' rWb (by decide) (by decide), hy1_regs'.2.2.2.2.2.2.2.1]
    · wram_simp [hrFI, hrFP, hy2_fb]
    · wram_simp [hrLI, hrLP, hy2_regs' rLen hrLb hrLP, hy1_regs'.2.2.2.2.2.2.2.2.2.1]
    · wram_simp [hy2_regs' rTmp4 (by decide) (by decide), hy1_regs'.2.2.2.2.2.2.2.2.2.2.1]
    · intro j hj
      wram_simp
      by_cases hji : j = i
      · subst hji; simp [act']
      · have haddr : flagBase + j ≠ flagBase + i := by omega
        simp [act', Function.update_of_ne haddr, Function.update_of_ne hji, hy2_mem_act j hj]
    · intro j hj1 hj2
      have hne : j ≠ i := by omega
      simp [act', Function.update_of_ne hne, h1ge j (by omega) hj2]
    · intro a ha
      wram_simp
      have ha_wb : a < workBaseAddr n m := by omega
      rw [hy2_frame a ha_wb, hy1_frame a (by omega), hy0_frame a (by omega), Data.write_mem,
        Function.update_of_ne (by omega), hframe a ha]
    · rwa [hsub_eq]
    · intro j hj hj_lt hact'j
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
      · have hactj : act j = 1 := by
          simpa [act', Function.update_of_ne (Nat.ne_of_lt hjlt)] using hact'j
        intro h2t_del
        apply hzmin j hjlt hj_lt hactj
        refine h2t_del.mono (sdiff_le_sdiff_right ?_)
        exact edgesToDigraph_activeSublist_mono_act fun k _ hk ↦ by
          by_cases hki : k = i
          · subst hki; simp [act'] at hk
          · simpa [act', Function.update_of_ne hki] using hk
      · simp [act'] at hact'j
    · intro r hr16 hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4
      wram_simp
      rw [hy2_regs' r hr16 hrP, hy1_regs r hrK hrJ hrP hr1 hr2 hr3, hy0_regs r hrJ hrP hr1,
        Data.write_regs]
      exact hregs r hr16 hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4
  · have hnot2t_exc : ¬ IsTwoTConnected (edgesToDigraph n es_exc) (targetSet T) := fun h ↦
      hsret1 (hy2_2t_iff.mpr h)
    wram_exec [hy2_0, hy2_1, hy2_i, hsret1]
    refine ⟨⟨act, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by wram_simp⟩
    · wram_simp [hy2_0]
    · wram_simp [hy2_1]
    · wram_simp [hy2_regs' cTwo (by decide) (by decide), hy1_regs'.2.2.1]
    · wram_simp [hy2_regs' cThree (by decide) (by decide), hy1_regs'.2.2.2.1]
    · wram_simp [hy2_regs' rN (by decide) (by decide), hy1_regs'.2.2.2.2.1]
    · wram_simp [hy2_regs' rResBase (by decide) (by decide), hy1_regs'.2.2.2.2.2.1]
    · wram_simp [hy2_regs' rOutBase (by decide) (by decide), hy1_regs'.2.2.2.2.2.2.1]
    · wram_simp [hy2_regs' rWb (by decide) (by decide), hy1_regs'.2.2.2.2.2.2.2.1]
    · wram_simp [hrFI, hrFP, hy2_fb]
    · wram_simp [hrLI, hrLP, hy2_regs' rLen hrLb hrLP, hy1_regs'.2.2.2.2.2.2.2.2.2.1]
    · wram_simp [hy2_regs' rTmp4 (by decide) (by decide), hy1_regs'.2.2.2.2.2.2.2.2.2.2.1]
    · intro j hj; wram_simp [hy2_mem_act j hj]
    · intro j hj1 hj2; exact h1ge j (by omega) hj2
    · intro a ha
      wram_simp
      have ha_wb : a < workBaseAddr n m := by omega
      rw [hy2_frame a ha_wb, hy1_frame a (by omega), hy0_frame a (by omega),
        Data.write_mem, Function.update_of_ne (by omega), hframe a ha]
    · exact hz2t
    · intro j hj hj_lt hactj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
      · exact hzmin j hjlt hj_lt hactj
      · rwa [← he_exc_eq]
    · intro r hr16 hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4
      wram_simp
      rw [hy2_regs' r hr16 hrP, hy1_regs r hrK hrJ hrP hr1 hr2 hr3, hy0_regs r hrJ hrP hr1,
        Data.write_regs]
      exact hregs r hr16 hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4

theorem pruneTwoTLoopCode_spec {w n m cap C : ℕ} {W : ℕ → ℕ → ℕ}
    (fromInput : Bool)
    {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W) (hW : WorkspaceMono W)
    {T : Fin n → Bool} {es : List (ℕ × ℕ)} {x : Data 40}
    (hes : ValidEdges n es) (hcap : es.length ≤ cap)
    (hcap_le : cap ≤ m) (hcap_res : !fromInput → cap ≤ 8 * n)
    (h2t : IsTwoTConnected (edgesToDigraph n es) (targetSet T))
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2) (h3 : x.regs cThree = 3)
    (hn : x.regs rN = n) (hm : x.regs rM = m)
    (hab : x.regs rActBase = actBaseAddr n m)
    (hrb : x.regs rResBase = resBaseAddr n m)
    (ha2b : x.regs rAct2Base = act2BaseAddr n m)
    (hob : x.regs rOutBase = outBaseAddr n m)
    (hwb : x.regs rWb = workBaseAddr n m)
    (hT : HoldsBoolVec 3 T x.mem)
    (hed : HoldsEdges (if fromInput then 3 + n else resBaseAddr n m + 1) es x.mem)
    (hlen_mem : !fromInput → x.mem (resBaseAddr n m) = es.length)
    (hlen_eq : fromInput → es.length = m)
    (hfit : Fits w (workBaseAddr n m + 3 + n + 2 * m + W n m)) :
    ∃ (y : Data 40) (es_out : List (ℕ × ℕ)),
      ExecWithin w (pruneTwoTLoopCode fromInput sub) x y
        (es.length * (8 * n + 21 * es.length + C * (n + es.length + 1) + 17) +
          25 * es.length + 22) ∧
      ValidEdges n es_out ∧
      edgesToDigraph n es_out ≤ edgesToDigraph n es ∧
      IsMinimalTwoTConnected (edgesToDigraph n es_out) (targetSet T) ∧
      es_out.length ≤ es.length ∧
      outputList y.mem (outBaseAddr n m) = encodeEdgeList es_out ∧
      (∀ a < (if fromInput then actBaseAddr n m else act2BaseAddr n m), y.mem a = x.mem a) ∧
      (∀ r : Fin 40, 16 ≤ r.val → r ≠ rCntT → r ≠ rI → r ≠ rJ → r ≠ rK → r ≠ rPtr →
        r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → y.regs r = x.regs r) := by
  suffices h : ∃ y : Data 40,
      ExecWithin w (pruneTwoTLoopCode fromInput sub) x y
        (es.length * (8 * n + 21 * es.length + C * (n + es.length + 1) + 17) +
          25 * es.length + 22) ∧
      ∃ es_out : List (ℕ × ℕ),
        ValidEdges n es_out ∧
        edgesToDigraph n es_out ≤ edgesToDigraph n es ∧
        IsMinimalTwoTConnected (edgesToDigraph n es_out) (targetSet T) ∧
        es_out.length ≤ es.length ∧
        outputList y.mem (outBaseAddr n m) = encodeEdgeList es_out ∧
        (∀ a < (if fromInput then actBaseAddr n m else act2BaseAddr n m), y.mem a = x.mem a) ∧
        (∀ r : Fin 40, 16 ≤ r.val → r ≠ rCntT → r ≠ rI → r ≠ rJ → r ≠ rK → r ≠ rPtr →
          r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → y.regs r = x.regs r) by
    obtain ⟨y, hy, es_out, hrest⟩ := h
    exact ⟨y, es_out, hy, hrest⟩
  let flagBase := if fromInput then actBaseAddr n m else act2BaseAddr n m
  let rFlagBase := if fromInput then rActBase else rAct2Base
  let rLen := if fromInput then rM else rCntT
  have hlen_le_m : es.length ≤ m := hcap.trans hcap_le
  have hlen_res_le : !fromInput → es.length ≤ 8 * n := fun h ↦ hcap.trans (hcap_res h)
  have hflag_end : flagBase + es.length ≤ outBaseAddr n m := by
    cases fromInput
    · simp only [Bool.not_false, forall_true_left] at hlen_res_le
      dsimp only [flagBase]
      simp only [Bool.false_eq_true, ↓reduceIte, act2BaseAddr_eq, outBaseAddr_eq]; omega
    · dsimp only [flagBase]
      simp only [↓reduceIte, actBaseAddr_eq, outBaseAddr_eq]; omega
  have hsrc_end : (if fromInput then 3 + n else resBaseAddr n m + 1) + 2 * es.length ≤
      outBaseAddr n m := by
    cases fromInput
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, forall_true_left] at hlen_res_le ⊢
      simp only [resBaseAddr_eq, outBaseAddr_eq]; omega
    · simp only [↓reduceIte]; simp only [outBaseAddr_eq]; omega
  have hT_lt : 3 + n ≤ flagBase := by
    cases fromInput <;> simp only [flagBase, act2BaseAddr_eq, actBaseAddr_eq, ↓reduceIte,
      Bool.false_eq_true] <;> omega
  have hsrc_lt : (if fromInput then 3 + n else resBaseAddr n m + 1) + 2 * es.length ≤ flagBase := by
    cases fromInput
    · simp only [Bool.not_false, forall_true_left] at hlen_res_le
      simp only [flagBase, resBaseAddr_eq, act2BaseAddr_eq, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [flagBase, actBaseAddr_eq, ↓reduceIte]; omega
  have hfit_rb : Fits w (resBaseAddr n m) :=
    hfit.of_le (by simp [resBaseAddr_eq, workBaseAddr_eq]; omega)
  have hfit_flag : Fits w (flagBase + es.length) :=
    hfit.of_le (hflag_end.trans (by simp [outBaseAddr_eq, workBaseAddr_eq]; omega))
  have hfit_out : Fits w (outBaseAddr n m + 2 + 2 * es.length) := by
    refine hfit.of_le ?_
    cases fromInput
    · simp only [Bool.not_false, forall_true_left] at hlen_res_le
      simp only [outBaseAddr_eq, workBaseAddr_eq]; omega
    · simp only [outBaseAddr_eq, workBaseAddr_eq]; omega
  have hfit_n2 : Fits w (n + 2) := hfit.of_le (by simp [workBaseAddr_eq]; omega)
  refine WP.exists_execWithin (w := w) (c := pruneTwoTLoopCode fromInput sub) ?_
  unfold pruneTwoTLoopCode
  dsimp only
  have hstep1 : ∃ x₀, ExecWithin (B := .standard) w
      (if fromInput then ram[ rTmp3 ← cZero ] else ram[ rCntT ← *rResBase ]) x x₀ 1 ∧
      x₀.mem = x.mem ∧ x₀.regs rLen = es.length ∧ x₀.regs rFlagBase = flagBase ∧
      (∀ r, r ≠ rCntT → r ≠ rTmp3 → x₀.regs r = x.regs r) := by
    cases fromInput
    · refine ⟨x.set rCntT (x.mem (resBaseAddr n m)), ?_, rfl, ?_, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        wram_exec [hrb]
      · simp [rLen, hlen_mem]
      · simp [rFlagBase, flagBase, ha2b]
      · intro r hrC _; wram_simp
    · refine ⟨x.set rTmp3 0, ?_, rfl, ?_, ?_, ?_⟩
      · simp only [↓reduceIte]
        wram_exec [h0]
      · simp [rLen, hm, hlen_eq rfl]
      · simp [rFlagBase, flagBase, hab]
      · intro r _ hr3; wram_simp
  wram_call hstep1 with x₀ ⟨hx0_mem, hx0_len, hx0_fb, hx0_regs⟩
  have hx0_0 : x₀.regs cZero = 0 := by rw [hx0_regs _ (by decide) (by decide), h0]
  have hx0_1 : x₀.regs cOne = 1 := by rw [hx0_regs _ (by decide) (by decide), h1]
  have hx0_2 : x₀.regs cTwo = 2 := by rw [hx0_regs _ (by decide) (by decide), h2]
  have hx0_3 : x₀.regs cThree = 3 := by rw [hx0_regs _ (by decide) (by decide), h3]
  have hx0_n : x₀.regs rN = n := by rw [hx0_regs _ (by decide) (by decide), hn]
  have hx0_rb : x₀.regs rResBase = resBaseAddr n m := by
    rw [hx0_regs _ (by decide) (by decide), hrb]
  have hx0_ob : x₀.regs rOutBase = outBaseAddr n m := by
    rw [hx0_regs _ (by decide) (by decide), hob]
  have hx0_wb : x₀.regs rWb = workBaseAddr n m := by
    rw [hx0_regs _ (by decide) (by decide), hwb]
  have hrFI : rFlagBase ≠ rI := by cases fromInput <;> decide
  have hrFJ : rFlagBase ≠ rJ := by cases fromInput <;> decide
  have hrFK : rFlagBase ≠ rK := by cases fromInput <;> decide
  have hrFP : rFlagBase ≠ rPtr := by cases fromInput <;> decide
  have hrF1 : rFlagBase ≠ rTmp1 := by cases fromInput <;> decide
  have hrF2 : rFlagBase ≠ rTmp2 := by cases fromInput <;> decide
  have hrF3 : rFlagBase ≠ rTmp3 := by cases fromInput <;> decide
  have hrF4 : rFlagBase ≠ rTmp4 := by cases fromInput <;> decide
  have hrFb : 16 ≤ rFlagBase.val := by cases fromInput <;> decide
  have hrLI : rLen ≠ rI := by cases fromInput <;> decide
  have hrLJ : rLen ≠ rJ := by cases fromInput <;> decide
  have hrLK : rLen ≠ rK := by cases fromInput <;> decide
  have hrLP : rLen ≠ rPtr := by cases fromInput <;> decide
  have hrL1 : rLen ≠ rTmp1 := by cases fromInput <;> decide
  have hrL2 : rLen ≠ rTmp2 := by cases fromInput <;> decide
  have hrL3 : rLen ≠ rTmp3 := by cases fromInput <;> decide
  have hrL4 : rLen ≠ rTmp4 := by cases fromInput <;> decide
  have hrLb : 16 ≤ rLen.val := by cases fromInput <;> decide
  wram_call (fillRangeConstCode_spec (w := w) (base := flagBase) (len := es.length) (val := 1)
    hrFI hrFP hrLI hrLP (by decide) (by decide)
    hx0_0 hx0_1 hx0_fb hx0_len hx0_1 hfit_flag) with x₁ ⟨hx1_mem, hx1_frame, hx1_regs⟩
  have hx1_regs' : x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧ x₁.regs cTwo = 2 ∧
      x₁.regs cThree = 3 ∧ x₁.regs rN = n ∧ x₁.regs rResBase = resBaseAddr n m ∧
      x₁.regs rOutBase = outBaseAddr n m ∧ x₁.regs rWb = workBaseAddr n m ∧
      x₁.regs rFlagBase = flagBase ∧ x₁.regs rLen = es.length := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hx1_regs _ (by decide) (by decide), hx0_0]
    · rw [hx1_regs _ (by decide) (by decide), hx0_1]
    · rw [hx1_regs _ (by decide) (by decide), hx0_2]
    · rw [hx1_regs _ (by decide) (by decide), hx0_3]
    · rw [hx1_regs _ (by decide) (by decide), hx0_n]
    · rw [hx1_regs _ (by decide) (by decide), hx0_rb]
    · rw [hx1_regs _ (by decide) (by decide), hx0_ob]
    · rw [hx1_regs _ (by decide) (by decide), hx0_wb]
    · rw [hx1_regs _ hrFI hrFP, hx0_fb]
    · rw [hx1_regs _ hrLI hrLP, hx0_len]
  wram_exec [hx1_regs'.2.2.2.2.1, hx1_regs'.2.2.1, hx1_regs'.1]
  let P := PruneTwoTInv rFlagBase rLen flagBase (resBaseAddr n m) (outBaseAddr n m)
    (workBaseAddr n m) n T es hes x
  have hP0 : P 0 ((x₁.set rTmp4 (n + 2)).set rI 0) := by
    refine ⟨fun _ ↦ 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [hx1_regs'.1]
    · wram_simp [hx1_regs'.2.1]
    · wram_simp [hx1_regs'.2.2.1]
    · wram_simp [hx1_regs'.2.2.2.1]
    · wram_simp [hx1_regs'.2.2.2.2.1]
    · wram_simp [hx1_regs'.2.2.2.2.2.1]
    · wram_simp [hx1_regs'.2.2.2.2.2.2.1]
    · wram_simp [hx1_regs'.2.2.2.2.2.2.2.1]
    · wram_simp [hrFI, hrF4, hx1_regs'.2.2.2.2.2.2.2.2.1]
    · wram_simp [hrLI, hrL4, hx1_regs'.2.2.2.2.2.2.2.2.2]
    · wram_simp
    · intro j hj; wram_simp [hx1_mem j hj]
    · intro _ _ _; rfl
    · intro a ha; wram_simp [hx1_frame a (by omega), hx0_mem]
    · rwa [activeSublist_all_one (fun _ _ ↦ rfl)]
    · intro j hj; exact absurd hj (Nat.not_lt_zero _)
    · intro r _ hrC hrI _ _ hrP _ _ hr3 _
      wram_simp [hx1_regs r hrI hrP, hx0_regs r hrC hr3]
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := es.length)
    (T := 8 * n + 21 * es.length + C * (n + es.length + 1) + 15)
    (index := rI) (limit := rLen) (body := pruneTwoTBody fromInput rFlagBase rLen sub) P
    (fun z ⟨_, _, _, _, _, _, _, _, _, _, hzl, _⟩ ↦ hzl)
    (fun z hz hlt ↦ pruneTwoTBody_spec fromInput rFlagBase rLen hsub hW hes hrFI hrFJ hrFK hrFP
      hrF1 hrF2 hrF3 hrFb hrLI hrLJ hrLK hrLP hrL1 hrL2 hrL3 hrLb hlen_le_m hT_lt
      hsrc_lt hflag_end hT hed hfit hz hlt)
    (by wram_simp [hx1_regs']; omega) hP0
  refine WP.of_spec hloop ?_
  rintro z ⟨⟨act, hz0, hz1, hz2, hz3, hzn, hzrb, hzob, hzwb, hzfb, hzl, hzt4, hzact, _,
    hframe, hz2t, hzmin, hregs⟩, _⟩
  have hzed : HoldsEdges (if fromInput then 3 + n else resBaseAddr n m + 1) es z.mem :=
    fun j hj ↦ by
      have h1_lt : (if fromInput then 3 + n else resBaseAddr n m + 1) + 2 * j < flagBase := by
        omega
      have h2_lt :
          (if fromInput then 3 + n else resBaseAddr n m + 1) + 2 * j + 1 < flagBase := by
        omega
      rw [hframe _ h1_lt, hframe _ h2_lt]
      exact hed j hj
  wram_call (copyActiveToOutCode_spec (w := w) (n := n) (resBase := resBaseAddr n m)
    (flagBase := flagBase) (outBase := outBaseAddr n m) fromInput
    hrFI hrFK hrFP hrF1 hrF2 hrF3 hrLI hrLK hrLP hrL1 hrL2 hrL3
    hz0 hz1 hz2 hz3 hzn hzrb hzob hzfb hzl hzed hzact hsrc_end hflag_end hfit_out)
    with y ⟨hy_out, hy_frame, hy_regs⟩
  let es_out := activeSublist es act es.length
  have hvalid_out : ValidEdges n es_out := validEdges_activeSublist hes act es.length
  have hmin_out : IsMinimalTwoTConnected (edgesToDigraph n es_out) (targetSet T) := by
    refine isMinimalTwoTConnected_iff.mpr ⟨hz2t, fun u v huv ↦ ?_⟩
    obtain ⟨j, hj1, hj2, hactj, hje⟩ := mem_activeSublist_iff.mp huv
    have hj_eq : ⟨es[j].1, (hes.1 _ (List.getElem_mem hj2)).1⟩ = u ∧
        ⟨es[j].2, (hes.1 _ (List.getElem_mem hj2)).2⟩ = v := by
      constructor <;> ext <;> simp [hje]
    rw [← hj_eq.1, ← hj_eq.2]
    exact hzmin j hj2 hj2 hactj
  refine ⟨by wram_simp; ring_nf; omega, es_out, hvalid_out,
    edgesToDigraph_activeSublist_le act es.length, hmin_out,
    activeSublist_length_le es act es.length, hy_out, ?_, ?_⟩
  · intro a ha
    have ha_out : a < outBaseAddr n m := ha.trans_le (by dsimp only [flagBase] at hflag_end; omega)
    have hnot : ¬(outBaseAddr n m ≤ a ∧ a < outBaseAddr n m + 2 + 2 * es.length) := by omega
    rw [hy_frame a hnot, hframe a ha]
  · intro r hr16 hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4
    rw [hy_regs r hrI hrK hrP hr1 hr2 hr3]
    exact hregs r hr16 hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4

end PruneCode

end

end Papers.arxiv_2409_19773
