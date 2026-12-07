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
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import Mathlib.Tactic.Linarith

/-!
# Concrete Word-RAM Edge-List Appending and Transfer Specifications

This module proves `ExecWithin` correctness and step-count specifications for edge-list appending
(with optional reversal and Case 3(a) `skipIdx` endpoint lifting) and buffer-to-output transfer
(`appendEdgeListCode_spec`, `appendSkipEdgeListCode_spec`, `copyEdgeListToResCode_spec`,
`copyResToOutCode_spec`), used by Algorithm 2.1 (`WordRAMAlgos.lean`).
-/

open Cslib.WordRAM Relation Set TauCeti

namespace Papers.arxiv_2409_19773

public section

section AppendCode

open MainReg

private theorem readPairCode_spec {w addr a b : ℕ} (rev : Bool) {z : Data 40}
    (h1 : z.regs cOne = 1) (hp : z.regs rPtr = addr)
    (ha : z.mem addr = a) (hb : z.mem (addr + 1) = b)
    (hfit : Fits w (addr + 1)) :
    ∃ y, ExecWithin w
        (if rev then
          ram[
            rTmp2 ← *rPtr;
            rPtr ← rPtr + cOne;
            rTmp1 ← *rPtr
          ]
        else
          ram[
            rTmp1 ← *rPtr;
            rPtr ← rPtr + cOne;
            rTmp2 ← *rPtr
          ]) z y 3 ∧
      y.mem = z.mem ∧
      y.regs rTmp1 = (if rev then b else a) ∧
      y.regs rTmp2 = (if rev then a else b) ∧
      (∀ r, r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → y.regs r = z.regs r) := by
  cases rev
  · refine WP.exists_execWithin (w := w) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    wram_exec [h1, hp, ha, hb]
    refine ⟨rfl, by wram_simp, by wram_simp, fun r hrP hr1 hr2 ↦ by wram_simp⟩
  · refine WP.exists_execWithin (w := w) ?_
    simp only [↓reduceIte]
    wram_exec [h1, hp, ha, hb]
    refine ⟨rfl, by wram_simp, by wram_simp, fun r hrP hr1 hr2 ↦ by wram_simp⟩

private theorem skipRegCode_spec {w u y₀ : ℕ} (r : Fin 40)
    (hr3 : r ≠ rTmp3)
    {z : Data 40} (h0 : z.regs cZero = 0) (h1 : z.regs cOne = 1)
    (hy0 : z.regs rY0 = y₀) (hu : z.regs r = u) (hf : Fits w (u + 1)) :
    ∃ y, ExecWithin w
        ram[ if r < rY0 then [ rTmp3 ← cZero ] else [ r ← r + cOne ] ] z y 3 ∧
      y.mem = z.mem ∧ y.regs r = skipIdx y₀ u ∧
      (∀ r', r' ≠ r → r' ≠ rTmp3 → y.regs r' = z.regs r') := by
  refine WP.exists_execWithin (w := w) ?_
  by_cases hlt : u < y₀
  · wram_exec [h0, hy0, hu, hlt]
    exact ⟨rfl, by wram_simp [skipIdx, hlt, hu], fun r' hr' hr3' ↦ by wram_simp⟩
  · wram_exec [h1, hy0, hu, hlt]
    exact ⟨rfl, by wram_simp [skipIdx, hlt], fun r' hr' hr3' ↦ by wram_simp⟩

theorem appendEdgeListCode_spec {w resBase srcBase : ℕ} (rev : Bool)
    {src init : List (ℕ × ℕ)} {x : Data 40}
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1)
    (hrb : x.regs rResBase = resBase) (hy1 : x.regs rY1 = srcBase)
    (hlen_src : x.mem srcBase = src.length) (hed_src : HoldsEdges (srcBase + 1) src x.mem)
    (hlen_init : x.mem resBase = init.length) (hed_init : HoldsEdges (resBase + 1) init x.mem)
    (hdisj : resBase + 1 + 2 * (init.length + src.length) ≤ srcBase)
    (hfit_src : Fits w (srcBase + 2 * src.length))
    (hfit_res : Fits w (resBase + 2 + 2 * (init.length + src.length))) :
    ∃ y, ExecWithin w (appendEdgeListCode rev) x y
        (src.length * (13 * (init.length + src.length) + 23) + 4) ∧
      y.mem resBase = (appendEdges rev src init).length ∧
      HoldsEdges (resBase + 1) (appendEdges rev src init) y.mem ∧
      (∀ a, ¬(resBase ≤ a ∧ a < resBase + 1 + 2 * (init.length + src.length)) →
        y.mem a = x.mem a) ∧
      (∀ r, r ≠ rCntT → r ≠ rI → r ≠ rJ → r ≠ rK → r ≠ rPtr →
        r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 → y.regs r = x.regs r) := by
  refine WP.exists_execWithin (w := w) (c := appendEdgeListCode rev) ?_
  rw [appendEdgeListCode_def]
  wram_exec [h0, hy1, hlen_src]
  let readPair :=
    if rev then ram[ rTmp2 ← *rPtr; rPtr ← rPtr + cOne; rTmp1 ← *rPtr ]
    else ram[ rTmp1 ← *rPtr; rPtr ← rPtr + cOne; rTmp2 ← *rPtr ]
  let body : Code .standard 40 :=
    ram[
      rPtr ← rI + rI;
      rPtr ← rPtr + cOne;
      rPtr ← rY1 + rPtr;
      ⟪readPair⟫;
      ⟪insertEdgeUniqueCode⟫;
      rI ← rI + cOne
    ]
  let P (j : ℕ) (z : Data 40) : Prop :=
    let cur := appendEdges rev (src.take j) init
    z.regs cZero = 0 ∧ z.regs cOne = 1 ∧ z.regs rResBase = resBase ∧
    z.regs rY1 = srcBase ∧ z.regs rCntT = src.length ∧
    z.mem resBase = cur.length ∧ HoldsEdges (resBase + 1) cur z.mem ∧
    (∀ a, ¬(resBase ≤ a ∧ a < resBase + 1 + 2 * (init.length + j)) → z.mem a = x.mem a) ∧
    (∀ r, r ≠ rCntT → r ≠ rI → r ≠ rJ → r ≠ rK → r ≠ rPtr →
      r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 → z.regs r = x.regs r)
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := src.length)
    (T := 13 * (init.length + src.length) + 21) (index := rI) (limit := rCntT)
    (body := body) P
    (fun z hz ↦ hz.2.2.2.2.1)
    (fun z hz hlt ↦ by
      rcases hz with ⟨hz0, hz1, hzrb, hzy1, hzcnt, hzlen, hzed, hframe, hregs⟩
      set j := z.regs rI
      have hj_eq : z.regs rI = j := rfl
      have hj_lt : j < src.length := hlt
      let cur := appendEdges rev (src.take j) init
      have hcur_len : cur.length ≤ init.length + j := by
        simpa [cur, List.length_take_of_le hj_lt.le] using
          length_appendEdges_le rev (src.take j) init
      have hfit_jj : Fits w (j + j) := hfit_src.of_le (by omega)
      have hfit_2j1 : Fits w (j + j + 1) := hfit_src.of_le (by omega)
      have hfit_s1 : Fits w (srcBase + (j + j + 1)) := hfit_src.of_le (by omega)
      have hfit_s2 : Fits w (srcBase + (j + j + 1) + 1) := hfit_src.of_le (by omega)
      have hfit_j1 : Fits w (j + 1) := hfit_src.of_le (by omega)
      have hfit_ins : Fits w (resBase + 2 + 2 * cur.length) := hfit_res.of_le (by omega)
      obtain ⟨hs1, hs2⟩ := hed_src j hj_lt
      have hs1' : z.mem (srcBase + (j + j + 1)) = src[j].1 := by
        have hnot : ¬(resBase ≤ srcBase + (j + j + 1) ∧
            srcBase + (j + j + 1) < resBase + 1 + 2 * (init.length + j)) := by omega
        rw [hframe _ hnot, show srcBase + (j + j + 1) = srcBase + 1 + 2 * j by omega]
        exact hs1
      have hs2' : z.mem (srcBase + (j + j + 1) + 1) = src[j].2 := by
        have hnot : ¬(resBase ≤ srcBase + (j + j + 1) + 1 ∧
            srcBase + (j + j + 1) + 1 < resBase + 1 + 2 * (init.length + j)) := by omega
        rw [hframe _ hnot, show srcBase + (j + j + 1) + 1 = srcBase + 1 + 2 * j + 1 by omega]
        exact hs2
      have htake : src.take (j + 1) = src.take j ++ [src[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some]
      have happ : appendEdges rev (src.take (j + 1)) init =
          insertEdge (if rev then (src[j].2, src[j].1) else src[j]) cur := by
        dsimp only [cur]
        rw [appendEdges_def, htake, List.foldl_append]
        rfl
      refine WP.exists_execWithin (w := w) (c := body) ?_
      dsimp only [body, readPair]
      wram_exec [hz1, hzy1, hj_eq]
      wram_call (readPairCode_spec rev (by wram_simp [hz1]) (by wram_simp) hs1' hs2' hfit_s2)
        with z₁ ⟨hz1_mem, hz1_t1, hz1_t2, hz1_regs⟩
      wram_call (insertEdgeUniqueCode_spec (w := w) (resBase := resBase)
        (u := if rev then src[j].2 else src[j].1)
        (v := if rev then src[j].1 else src[j].2) (es := cur)
        (x := z₁) (by rw [hz1_regs cZero (by decide) (by decide) (by decide)]; wram_simp [hz0])
        (by rw [hz1_regs cOne (by decide) (by decide) (by decide)]; wram_simp [hz1])
        (by rw [hz1_regs rResBase (by decide) (by decide) (by decide)]; wram_simp [hzrb])
        hz1_t1 hz1_t2 (by simpa [hz1_mem] using hzlen) (by simpa [hz1_mem] using hzed) hfit_ins)
        with y ⟨hy_len, hy_ed, hy_frame, hy_regs⟩
      have hy_i : y.regs rI = j := by
        rw [hy_regs rI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hz1_regs rI (by decide) (by decide) (by decide)]
        wram_simp [hj_eq]
      have hy_1 : y.regs cOne = 1 := by
        rw [hy_regs cOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hz1_regs cOne (by decide) (by decide) (by decide)]
        wram_simp [hz1]
      wram_exec [hy_i, hy_1]
      have happ' : (if rev then (src[j].2, src[j].1) else src[j]) =
          (if rev then src[j].2 else src[j].1, if rev then src[j].1 else src[j].2) := by
        cases rev <;> rfl
      rw [happ'] at happ
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, by simpa [happ] using hy_len,
        by simpa [happ] using hy_ed, ?_, ?_⟩, by wram_simp⟩
      · wram_simp
        rw [hy_regs cZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hz1_regs cZero (by decide) (by decide) (by decide)]
        wram_simp [hz0]
      · wram_simp; exact hy_1
      · wram_simp
        rw [hy_regs rResBase (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), hz1_regs rResBase (by decide) (by decide) (by decide)]
        wram_simp [hzrb]
      · wram_simp
        rw [hy_regs rY1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hz1_regs rY1 (by decide) (by decide) (by decide)]
        wram_simp [hzy1]
      · wram_simp
        rw [hy_regs rCntT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hz1_regs rCntT (by decide) (by decide) (by decide)]
        wram_simp [hzcnt]
      · intro a ha
        have ha0 : a ≠ resBase := by omega
        have ha1 : a ≠ resBase + 1 + 2 * cur.length := by omega
        have ha2 : a ≠ resBase + 2 + 2 * cur.length := by omega
        have ha_prev : ¬(resBase ≤ a ∧ a < resBase + 1 + 2 * (init.length + j)) := by omega
        wram_simp
        rw [hy_frame a ha0 ha1 ha2, hz1_mem]
        exact hframe a ha_prev
      · intro r hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5
        wram_simp
        rw [hy_regs r hrK hrJ hrP hr3 hr4 hr5, hz1_regs r hrP hr1 hr2]
        wram_simp [hregs r hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5])
    (x := (x.set rI 0).set rCntT src.length) (by wram_simp [hlen_src]; omega)
    ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [hrb], by wram_simp [hy1],
      by wram_simp, by simpa [appendEdges_def] using hlen_init,
      by simpa [appendEdges_def] using hed_init, fun _ _ ↦ rfl,
      fun r hrC hrI _ _ _ _ _ _ _ _ ↦ by wram_simp⟩
  refine WP.of_spec hloop ?_
  rintro y ⟨⟨-, -, -, -, -, hylen, hyed, hframe, hregs⟩, _⟩
  rw [List.take_length] at hylen hyed
  refine ⟨by wram_simp; ring_nf; omega, hylen, hyed, hframe,
    fun r hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5 ↦ ?_⟩
  rw [hregs r hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5]

theorem appendSkipEdgeListCode_spec {w y₀ resBase srcBase : ℕ} (rev : Bool)
    {src init : List (ℕ × ℕ)} {x : Data 40}
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1)
    (hrb : x.regs rResBase = resBase) (hy0 : x.regs rY0 = y₀) (hy1 : x.regs rY1 = srcBase)
    (hlen_src : x.mem srcBase = src.length) (hed_src : HoldsEdges (srcBase + 1) src x.mem)
    (hlen_init : x.mem resBase = init.length) (hed_init : HoldsEdges (resBase + 1) init x.mem)
    (hdisj : resBase + 1 + 2 * (init.length + src.length) ≤ srcBase)
    (hfit_src : Fits w (srcBase + 2 * src.length))
    (hfit_skip : ∀ e ∈ src, Fits w (e.1 + 1) ∧ Fits w (e.2 + 1))
    (hfit_res : Fits w (resBase + 2 + 2 * (init.length + src.length))) :
    ∃ y, ExecWithin w (appendSkipEdgeListCode rev) x y
        (src.length * (13 * (init.length + src.length) + 29) + 4) ∧
      y.mem resBase = (appendSkipEdges rev y₀ src init).length ∧
      HoldsEdges (resBase + 1) (appendSkipEdges rev y₀ src init) y.mem ∧
      (∀ a, ¬(resBase ≤ a ∧ a < resBase + 1 + 2 * (init.length + src.length)) →
        y.mem a = x.mem a) ∧
      (∀ r, r ≠ rCntT → r ≠ rI → r ≠ rJ → r ≠ rK → r ≠ rPtr →
        r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 → y.regs r = x.regs r) := by
  refine WP.exists_execWithin (w := w) (c := appendSkipEdgeListCode rev) ?_
  rw [appendSkipEdgeListCode_def]
  wram_exec [h0, hy1, hlen_src]
  let readPair :=
    if rev then ram[ rTmp2 ← *rPtr; rPtr ← rPtr + cOne; rTmp1 ← *rPtr ]
    else ram[ rTmp1 ← *rPtr; rPtr ← rPtr + cOne; rTmp2 ← *rPtr ]
  let body : Code .standard 40 :=
    ram[
      rPtr ← rI + rI;
      rPtr ← rPtr + cOne;
      rPtr ← rY1 + rPtr;
      ⟪readPair⟫;
      if rTmp1 < rY0 then [ rTmp3 ← cZero ] else [ rTmp1 ← rTmp1 + cOne ];
      if rTmp2 < rY0 then [ rTmp3 ← cZero ] else [ rTmp2 ← rTmp2 + cOne ];
      ⟪insertEdgeUniqueCode⟫;
      rI ← rI + cOne
    ]
  let P (j : ℕ) (z : Data 40) : Prop :=
    let cur := appendSkipEdges rev y₀ (src.take j) init
    z.regs cZero = 0 ∧ z.regs cOne = 1 ∧ z.regs rResBase = resBase ∧
    z.regs rY0 = y₀ ∧ z.regs rY1 = srcBase ∧ z.regs rCntT = src.length ∧
    z.mem resBase = cur.length ∧ HoldsEdges (resBase + 1) cur z.mem ∧
    (∀ a, ¬(resBase ≤ a ∧ a < resBase + 1 + 2 * (init.length + j)) → z.mem a = x.mem a) ∧
    (∀ r, r ≠ rCntT → r ≠ rI → r ≠ rJ → r ≠ rK → r ≠ rPtr →
      r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 → z.regs r = x.regs r)
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := src.length)
    (T := 13 * (init.length + src.length) + 27) (index := rI) (limit := rCntT)
    (body := body) P
    (fun z hz ↦ hz.2.2.2.2.2.1)
    (fun z hz hlt ↦ by
      rcases hz with ⟨hz0, hz1, hzrb, hzy0, hzy1, hzcnt, hzlen, hzed, hframe, hregs⟩
      set j := z.regs rI
      have hj_eq : z.regs rI = j := rfl
      have hj_lt : j < src.length := hlt
      let cur := appendSkipEdges rev y₀ (src.take j) init
      have hcur_len : cur.length ≤ init.length + j := by
        simpa [cur, List.length_take_of_le hj_lt.le] using
          length_appendSkipEdges_le rev y₀ (src.take j) init
      have hfit_jj : Fits w (j + j) := hfit_src.of_le (by omega)
      have hfit_2j1 : Fits w (j + j + 1) := hfit_src.of_le (by omega)
      have hfit_s1 : Fits w (srcBase + (j + j + 1)) := hfit_src.of_le (by omega)
      have hfit_s2 : Fits w (srcBase + (j + j + 1) + 1) := hfit_src.of_le (by omega)
      have hfit_j1 : Fits w (j + 1) := hfit_src.of_le (by omega)
      have hfit_ins : Fits w (resBase + 2 + 2 * cur.length) := hfit_res.of_le (by omega)
      obtain ⟨hfit_e1, hfit_e2⟩ := hfit_skip src[j] (List.getElem_mem hj_lt)
      obtain ⟨hs1, hs2⟩ := hed_src j hj_lt
      have hs1' : z.mem (srcBase + (j + j + 1)) = src[j].1 := by
        have hnot : ¬(resBase ≤ srcBase + (j + j + 1) ∧
            srcBase + (j + j + 1) < resBase + 1 + 2 * (init.length + j)) := by omega
        rw [hframe _ hnot, show srcBase + (j + j + 1) = srcBase + 1 + 2 * j by omega]
        exact hs1
      have hs2' : z.mem (srcBase + (j + j + 1) + 1) = src[j].2 := by
        have hnot : ¬(resBase ≤ srcBase + (j + j + 1) + 1 ∧
            srcBase + (j + j + 1) + 1 < resBase + 1 + 2 * (init.length + j)) := by omega
        rw [hframe _ hnot, show srcBase + (j + j + 1) + 1 = srcBase + 1 + 2 * j + 1 by omega]
        exact hs2
      have htake : src.take (j + 1) = src.take j ++ [src[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some]
      let p₁ := if rev then src[j].2 else src[j].1
      let p₂ := if rev then src[j].1 else src[j].2
      have hf_p1 : Fits w (p₁ + 1) := by
        cases rev
        · simpa [p₁] using hfit_e1
        · simpa [p₁] using hfit_e2
      have hf_p2 : Fits w (p₂ + 1) := by
        cases rev
        · simpa [p₂] using hfit_e2
        · simpa [p₂] using hfit_e1
      have happ : appendSkipEdges rev y₀ (src.take (j + 1)) init =
          insertEdge (skipIdx y₀ p₁, skipIdx y₀ p₂) cur := by
        dsimp only [cur, p₁, p₂]
        rw [appendSkipEdges_def, htake, List.foldl_append]
        cases rev <;> rfl
      refine WP.exists_execWithin (w := w) (c := body) ?_
      dsimp only [body, readPair]
      wram_exec [hz1, hzy1, hj_eq]
      wram_call (readPairCode_spec rev (by wram_simp [hz1]) (by wram_simp) hs1' hs2' hfit_s2)
        with z₁ ⟨hz1_mem, hz1_t1, hz1_t2, hz1_regs⟩
      have hskip1 := skipRegCode_spec (w := w) (u := p₁) (y₀ := y₀) rTmp1 (by decide)
        (by rw [hz1_regs cZero (by decide) (by decide) (by decide)]; wram_simp [hz0])
        (by rw [hz1_regs cOne (by decide) (by decide) (by decide)]; wram_simp [hz1])
        (by rw [hz1_regs rY0 (by decide) (by decide) (by decide)]; wram_simp [hzy0])
        hz1_t1 hf_p1
      wram_call hskip1 with z₁b ⟨hz1b_mem, hz1b_t1, hz1b_regs⟩
      have hskip2 := skipRegCode_spec (w := w) (u := p₂) (y₀ := y₀) rTmp2 (by decide)
        (by rw [hz1b_regs cZero (by decide) (by decide),
          hz1_regs cZero (by decide) (by decide) (by decide)]; wram_simp [hz0])
        (by rw [hz1b_regs cOne (by decide) (by decide),
          hz1_regs cOne (by decide) (by decide) (by decide)]; wram_simp [hz1])
        (by rw [hz1b_regs rY0 (by decide) (by decide),
          hz1_regs rY0 (by decide) (by decide) (by decide)]; wram_simp [hzy0])
        (by rw [hz1b_regs rTmp2 (by decide) (by decide)]; exact hz1_t2) hf_p2
      wram_call hskip2 with z₂ ⟨hz2_mem, hz2_t2, hz2_regs⟩
      have hz2_t1 : z₂.regs rTmp1 = skipIdx y₀ p₁ := by
        rw [hz2_regs rTmp1 (by decide) (by decide)]; exact hz1b_t1
      wram_call (insertEdgeUniqueCode_spec (w := w) (resBase := resBase)
        (u := skipIdx y₀ p₁) (v := skipIdx y₀ p₂) (es := cur) (x := z₂)
        (by rw [hz2_regs cZero (by decide) (by decide), hz1b_regs cZero (by decide) (by decide),
          hz1_regs cZero (by decide) (by decide) (by decide)]; wram_simp [hz0])
        (by rw [hz2_regs cOne (by decide) (by decide), hz1b_regs cOne (by decide) (by decide),
          hz1_regs cOne (by decide) (by decide) (by decide)]; wram_simp [hz1])
        (by rw [hz2_regs rResBase (by decide) (by decide),
          hz1b_regs rResBase (by decide) (by decide),
          hz1_regs rResBase (by decide) (by decide) (by decide)]; wram_simp [hzrb])
        hz2_t1 hz2_t2 (by simpa [hz2_mem, hz1b_mem, hz1_mem] using hzlen)
        (by simpa [hz2_mem, hz1b_mem, hz1_mem] using hzed) hfit_ins)
        with y ⟨hy_len, hy_ed, hy_frame, hy_regs⟩
      have hy_i : y.regs rI = j := by
        rw [hy_regs rI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hz2_regs rI (by decide) (by decide), hz1b_regs rI (by decide) (by decide),
          hz1_regs rI (by decide) (by decide) (by decide)]
        wram_simp [hj_eq]
      have hy_1 : y.regs cOne = 1 := by
        rw [hy_regs cOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hz2_regs cOne (by decide) (by decide), hz1b_regs cOne (by decide) (by decide),
          hz1_regs cOne (by decide) (by decide) (by decide)]
        wram_simp [hz1]
      wram_exec [hy_i, hy_1]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by simpa [happ] using hy_len,
        by simpa [happ] using hy_ed, ?_, ?_⟩, by wram_simp⟩
      · wram_simp
        rw [hy_regs cZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hz2_regs cZero (by decide) (by decide), hz1b_regs cZero (by decide) (by decide),
          hz1_regs cZero (by decide) (by decide) (by decide)]
        wram_simp [hz0]
      · wram_simp; exact hy_1
      · wram_simp
        rw [hy_regs rResBase (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), hz2_regs rResBase (by decide) (by decide),
          hz1b_regs rResBase (by decide) (by decide),
          hz1_regs rResBase (by decide) (by decide) (by decide)]
        wram_simp [hzrb]
      · wram_simp
        rw [hy_regs rY0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hz2_regs rY0 (by decide) (by decide), hz1b_regs rY0 (by decide) (by decide),
          hz1_regs rY0 (by decide) (by decide) (by decide)]
        wram_simp [hzy0]
      · wram_simp
        rw [hy_regs rY1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hz2_regs rY1 (by decide) (by decide), hz1b_regs rY1 (by decide) (by decide),
          hz1_regs rY1 (by decide) (by decide) (by decide)]
        wram_simp [hzy1]
      · wram_simp
        rw [hy_regs rCntT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hz2_regs rCntT (by decide) (by decide), hz1b_regs rCntT (by decide) (by decide),
          hz1_regs rCntT (by decide) (by decide) (by decide)]
        wram_simp [hzcnt]
      · intro a ha
        have ha0 : a ≠ resBase := by omega
        have ha1 : a ≠ resBase + 1 + 2 * cur.length := by omega
        have ha2 : a ≠ resBase + 2 + 2 * cur.length := by omega
        have ha_prev : ¬(resBase ≤ a ∧ a < resBase + 1 + 2 * (init.length + j)) := by omega
        wram_simp
        rw [hy_frame a ha0 ha1 ha2, hz2_mem, hz1b_mem, hz1_mem]
        exact hframe a ha_prev
      · intro r hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5
        wram_simp
        rw [hy_regs r hrK hrJ hrP hr3 hr4 hr5, hz2_regs r hr2 hr3, hz1b_regs r hr1 hr3,
          hz1_regs r hrP hr1 hr2]
        wram_simp [hregs r hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5])
    (x := (x.set rI 0).set rCntT src.length) (by wram_simp [hlen_src]; omega)
    ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [hrb], by wram_simp [hy0],
      by wram_simp [hy1], by wram_simp, by simpa [appendSkipEdges_def] using hlen_init,
      by simpa [appendSkipEdges_def] using hed_init, fun _ _ ↦ rfl,
      fun r hrC hrI _ _ _ _ _ _ _ _ ↦ by wram_simp⟩
  refine WP.of_spec hloop ?_
  rintro y ⟨⟨-, -, -, -, -, -, hylen, hyed, hframe, hregs⟩, _⟩
  rw [List.take_length] at hylen hyed
  refine ⟨by wram_simp; ring_nf; omega, hylen, hyed, hframe,
    fun r hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5 ↦ ?_⟩
  rw [hregs r hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5]

theorem copyEdgeListToResCode_spec {w resBase srcBase : ℕ} {src : List (ℕ × ℕ)} {x : Data 40}
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1)
    (hrb : x.regs rResBase = resBase) (hy1 : x.regs rY1 = srcBase)
    (hlen : x.mem srcBase = src.length) (hed : HoldsEdges (srcBase + 1) src x.mem)
    (hdisj : resBase + 1 + 2 * src.length ≤ srcBase)
    (hfit : Fits w (srcBase + 2 * src.length)) :
    ∃ y, ExecWithin w copyEdgeListToResCode x y (13 * src.length + 5) ∧
      y.mem resBase = src.length ∧ HoldsEdges (resBase + 1) src y.mem ∧
      (∀ a, ¬(resBase ≤ a ∧ a < resBase + 1 + 2 * src.length) → y.mem a = x.mem a) ∧
      (∀ r, r ≠ rCntT → r ≠ rI → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 →
        r ≠ rTmp4 → y.regs r = x.regs r) := by
  refine WP.exists_execWithin (w := w) (c := copyEdgeListToResCode) ?_
  rw [copyEdgeListToResCode_def]
  wram_exec [h0, hrb, hy1, hlen]
  let body : Code .standard 40 :=
    ram[
      rPtr ← rI + rI;
      rPtr ← rPtr + cOne;
      rTmp3 ← rY1 + rPtr;
      rTmp1 ← *rTmp3;
      rTmp3 ← rTmp3 + cOne;
      rTmp2 ← *rTmp3;
      rTmp4 ← rResBase + rPtr;
      *rTmp4 ← rTmp1;
      rTmp4 ← rTmp4 + cOne;
      *rTmp4 ← rTmp2;
      rI ← rI + cOne
    ]
  let P (j : ℕ) (z : Data 40) : Prop :=
    z.regs cZero = 0 ∧ z.regs cOne = 1 ∧ z.regs rResBase = resBase ∧
    z.regs rY1 = srcBase ∧ z.regs rCntT = src.length ∧
    z.mem resBase = src.length ∧ HoldsEdges (resBase + 1) (src.take j) z.mem ∧
    (∀ a, ¬(resBase ≤ a ∧ a < resBase + 1 + 2 * j) → z.mem a = x.mem a) ∧
    (∀ r, r ≠ rCntT → r ≠ rI → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 →
      r ≠ rTmp4 → z.regs r = x.regs r)
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := src.length) (T := 11)
    (index := rI) (limit := rCntT) (body := body) P
    (fun z hz ↦ hz.2.2.2.2.1)
    (fun z hz hlt ↦ by
      rcases hz with ⟨hz0, hz1, hzrb, hzy1, hzcnt, hzlen, hzed, hframe, hregs⟩
      set j := z.regs rI
      have hj_eq : z.regs rI = j := rfl
      have hj_lt : j < src.length := hlt
      have hfit_jj : Fits w (j + j) := hfit.of_le (by omega)
      have hfit_2j1 : Fits w (j + j + 1) := hfit.of_le (by omega)
      have hfit_s1 : Fits w (srcBase + (j + j + 1)) := hfit.of_le (by omega)
      have hfit_s2 : Fits w (srcBase + (j + j + 1) + 1) := hfit.of_le (by omega)
      have hfit_d1 : Fits w (resBase + (j + j + 1)) := hfit.of_le (by omega)
      have hfit_d2 : Fits w (resBase + (j + j + 1) + 1) := hfit.of_le (by omega)
      have hfit_j1 : Fits w (j + 1) := hfit.of_le (by omega)
      obtain ⟨hs1, hs2⟩ := hed j hj_lt
      have hs1' : z.mem (srcBase + (j + j + 1)) = src[j].1 := by
        rw [hframe _ (by omega), show srcBase + (j + j + 1) = srcBase + 1 + 2 * j by omega]
        exact hs1
      have hs2' : z.mem (srcBase + (j + j + 1) + 1) = src[j].2 := by
        rw [hframe _ (by omega), show srcBase + (j + j + 1) + 1 = srcBase + 1 + 2 * j + 1 by omega]
        exact hs2
      have htake : src.take (j + 1) = src.take j ++ [src[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some]
      refine WP.exists_execWithin (w := w) (c := body) ?_
      dsimp only [body]
      wram_exec [hz1, hzy1, hzrb, hj_eq, hs1', hs2']
      refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hzrb], by wram_simp [hzy1],
        by wram_simp [hzcnt], ?_, ?_, ?_, ?_⟩, by wram_simp⟩
      · have hne1 : resBase ≠ resBase + (j + j + 1) := by omega
        have hne2 : resBase ≠ resBase + (j + j + 1) + 1 := by omega
        wram_simp [hne1, hne2, hzlen]
      · rw [htake]
        intro i hi
        rw [List.length_append, List.length_singleton, List.length_take_of_le hj_lt.le] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
        · obtain ⟨h0i, h1i⟩ := hzed i (by simpa [List.length_take_of_le hj_lt.le] using hilt)
          rw [List.getElem_append_left (by simpa [List.length_take_of_le hj_lt.le] using hilt)]
          have hne1 : resBase + 1 + 2 * i ≠ resBase + (j + j + 1) := by omega
          have hne2 : resBase + 1 + 2 * i ≠ resBase + (j + j + 1) + 1 := by omega
          have hne3 : resBase + 1 + 2 * i + 1 ≠ resBase + (j + j + 1) := by omega
          have hne4 : resBase + 1 + 2 * i + 1 ≠ resBase + (j + j + 1) + 1 := by omega
          wram_simp [hne1, hne2, hne3, hne4]
          exact ⟨h0i, h1i⟩
        · rw [List.getElem_append_right (by simp [hj_lt.le])]
          simp only [List.length_take_of_le hj_lt.le, Nat.sub_self, List.getElem_cons_zero]
          have hne1 : resBase + (j + j + 1) ≠ resBase + (j + j + 1) + 1 := by omega
          have h1eq : resBase + 1 + 2 * j = resBase + (j + j + 1) := by omega
          rw [h1eq]
          wram_simp [hne1]
      · intro a ha
        have hne1 : a ≠ resBase + (j + j + 1) := by omega
        have hne2 : a ≠ resBase + (j + j + 1) + 1 := by omega
        wram_simp [hne1, hne2, hframe a (by omega)]
      · intro r hrC hrI hrP hr1 hr2 hr3 hr4
        wram_simp [hregs r hrC hrI hrP hr1 hr2 hr3 hr4])
    (x := (((x.set rCntT src.length).write resBase src.length).set rI 0))
    (by wram_simp; omega)
    ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [hrb], by wram_simp [hy1], by wram_simp,
      by wram_simp, fun _ h ↦ by simp at h,
      fun a ha ↦ by
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by omega)],
      fun r hrC hrI _ _ _ _ _ ↦ by wram_simp⟩
  refine WP.of_spec hloop ?_
  rintro y ⟨⟨-, -, -, -, -, hylen, hyed, hframe, hregs⟩, _⟩
  rw [List.take_length] at hyed
  refine ⟨by omega, hylen, hyed, hframe, fun r hrC hrI hrP hr1 hr2 hr3 hr4 ↦ ?_⟩
  rw [hregs r hrC hrI hrP hr1 hr2 hr3 hr4]

theorem copyResToOutCode_spec {w resBase outBase : ℕ} {es : List (ℕ × ℕ)} {x : Data 40}
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2)
    (hrb : x.regs rResBase = resBase) (hob : x.regs rOutBase = outBase)
    (hlen : x.mem resBase = es.length) (hed : HoldsEdges (resBase + 1) es x.mem)
    (hdisj : resBase + 1 + 2 * es.length ≤ outBase)
    (hfit : Fits w (outBase + 2 + 2 * es.length)) :
    ∃ y, ExecWithin w copyResToOutCode x y (14 * es.length + 9) ∧
      outputList y.mem outBase = encodeEdgeList es ∧
      (∀ a, ¬(outBase ≤ a ∧ a < outBase + 2 + 2 * es.length) → y.mem a = x.mem a) ∧
      (∀ r, r ≠ rCntT → r ≠ rI → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 →
        r ≠ rTmp4 → y.regs r = x.regs r) := by
  refine WP.exists_execWithin (w := w) (c := copyResToOutCode) ?_
  rw [copyResToOutCode_def]
  have hfit_k : Fits w (es.length + es.length) := hfit.of_le (by omega)
  have hfit_2k1 : Fits w (es.length + es.length + 1) := hfit.of_le (by omega)
  have hfit_ob1 : Fits w (outBase + 1) := hfit.of_le (by omega)
  wram_exec [h0, h1, hrb, hob, hlen]
  let body : Code .standard 40 :=
    ram[
      rPtr ← rI + rI;
      rTmp3 ← rPtr + cOne;
      rTmp3 ← rResBase + rTmp3;
      rTmp1 ← *rTmp3;
      rTmp3 ← rTmp3 + cOne;
      rTmp2 ← *rTmp3;
      rTmp4 ← rPtr + cTwo;
      rTmp4 ← rOutBase + rTmp4;
      *rTmp4 ← rTmp1;
      rTmp4 ← rTmp4 + cOne;
      *rTmp4 ← rTmp2;
      rI ← rI + cOne
    ]
  let P (j : ℕ) (z : Data 40) : Prop :=
    z.regs cZero = 0 ∧ z.regs cOne = 1 ∧ z.regs cTwo = 2 ∧
    z.regs rResBase = resBase ∧ z.regs rOutBase = outBase ∧ z.regs rCntT = es.length ∧
    z.mem outBase = 1 + 2 * es.length ∧ z.mem (outBase + 1) = es.length ∧
    HoldsEdges (outBase + 2) (es.take j) z.mem ∧
    (∀ a, ¬(outBase ≤ a ∧ a < outBase + 2 + 2 * j) → z.mem a = x.mem a) ∧
    (∀ r, r ≠ rCntT → r ≠ rI → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 →
      r ≠ rTmp4 → z.regs r = x.regs r)
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := es.length) (T := 12)
    (index := rI) (limit := rCntT) (body := body) P
    (fun z hz ↦ hz.2.2.2.2.2.1)
    (fun z hz hlt ↦ by
      rcases hz with ⟨hz0, hz1, hz2, hzrb, hzob, hzcnt, hzo0, hzo1, hzed, hframe, hregs⟩
      set j := z.regs rI
      have hj_eq : z.regs rI = j := rfl
      have hj_lt : j < es.length := hlt
      have hfit_jj : Fits w (j + j) := hfit.of_le (by omega)
      have hfit_2j1 : Fits w (j + j + 1) := hfit.of_le (by omega)
      have hfit_2j2 : Fits w (j + j + 2) := hfit.of_le (by omega)
      have hfit_s1 : Fits w (resBase + (j + j + 1)) := hfit.of_le (by omega)
      have hfit_s2 : Fits w (resBase + (j + j + 1) + 1) := hfit.of_le (by omega)
      have hfit_d1 : Fits w (outBase + (j + j + 2)) := hfit.of_le (by omega)
      have hfit_d2 : Fits w (outBase + (j + j + 2) + 1) := hfit.of_le (by omega)
      have hfit_j1 : Fits w (j + 1) := hfit.of_le (by omega)
      obtain ⟨hs1, hs2⟩ := hed j hj_lt
      have hs1' : z.mem (resBase + (j + j + 1)) = es[j].1 := by
        rw [hframe _ (by omega), show resBase + (j + j + 1) = resBase + 1 + 2 * j by omega]
        exact hs1
      have hs2' : z.mem (resBase + (j + j + 1) + 1) = es[j].2 := by
        rw [hframe _ (by omega), show resBase + (j + j + 1) + 1 = resBase + 1 + 2 * j + 1 by omega]
        exact hs2
      have htake : es.take (j + 1) = es.take j ++ [es[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some]
      refine WP.exists_execWithin (w := w) (c := body) ?_
      dsimp only [body]
      wram_exec [hz1, hz2, hzrb, hzob, hj_eq, hs1', hs2']
      refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2],
        by wram_simp [hzrb], by wram_simp [hzob], by wram_simp [hzcnt], ?_, ?_, ?_, ?_, ?_⟩,
        by wram_simp⟩
      · have hne1 : outBase ≠ outBase + (j + j + 2) := by omega
        have hne2 : outBase ≠ outBase + (j + j + 2) + 1 := by omega
        wram_simp [hne1, hne2, hzo0]
      · have hne1 : outBase + 1 ≠ outBase + (j + j + 2) := by omega
        have hne2 : outBase + 1 ≠ outBase + (j + j + 2) + 1 := by omega
        wram_simp [hne1, hne2, hzo1]
      · rw [htake]
        intro i hi
        rw [List.length_append, List.length_singleton, List.length_take_of_le hj_lt.le] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
        · obtain ⟨h0i, h1i⟩ := hzed i (by simpa [List.length_take_of_le hj_lt.le] using hilt)
          rw [List.getElem_append_left (by simpa [List.length_take_of_le hj_lt.le] using hilt)]
          have hne1 : outBase + 2 + 2 * i ≠ outBase + (j + j + 2) := by omega
          have hne2 : outBase + 2 + 2 * i ≠ outBase + (j + j + 2) + 1 := by omega
          have hne3 : outBase + 2 + 2 * i + 1 ≠ outBase + (j + j + 2) := by omega
          have hne4 : outBase + 2 + 2 * i + 1 ≠ outBase + (j + j + 2) + 1 := by omega
          wram_simp [hne1, hne2, hne3, hne4]
          exact ⟨h0i, h1i⟩
        · rw [List.getElem_append_right (by simp [hj_lt.le])]
          simp only [List.length_take_of_le hj_lt.le, Nat.sub_self, List.getElem_cons_zero]
          have hne1 : outBase + (j + j + 2) ≠ outBase + (j + j + 2) + 1 := by omega
          have h1eq : outBase + 2 + 2 * j = outBase + (j + j + 2) := by omega
          rw [h1eq]
          wram_simp [hne1]
      · intro a ha
        have hne1 : a ≠ outBase + (j + j + 2) := by omega
        have hne2 : a ≠ outBase + (j + j + 2) + 1 := by omega
        wram_simp [hne1, hne2, hframe a (by omega)]
      · intro r hrC hrI hrP hr1 hr2 hr3 hr4
        wram_simp [hregs r hrC hrI hrP hr1 hr2 hr3 hr4])
    (x := (((((((x.set rCntT es.length).set rPtr (es.length + es.length)).set rPtr
      (es.length + es.length + 1)).write outBase (es.length + es.length + 1)).set
      rPtr (outBase + 1)).write (outBase + 1) es.length).set rI 0))
    (by wram_simp; omega)
    ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [hrb],
      by wram_simp [hob], by wram_simp,
      by
        have hne : outBase ≠ outBase + 1 := by omega
        wram_simp [hne]
        omega,
      by wram_simp, fun _ h ↦ by simp at h,
      fun a ha ↦ by
        have hne1 : a ≠ outBase := by omega
        have hne2 : a ≠ outBase + 1 := by omega
        wram_simp [hne1, hne2],
      fun r hrC hrI hrP _ _ _ _ ↦ by wram_simp⟩
  refine WP.of_spec hloop ?_
  rintro y ⟨⟨-, -, -, -, -, -, hyo0, hyo1, hyed, hframe, hregs⟩, _⟩
  rw [List.take_length] at hyed
  refine ⟨by omega, outputList_encodeEdgeList hyo0 hyo1 hyed, hframe,
    fun r hrC hrI hrP hr1 hr2 hr3 hr4 ↦ ?_⟩
  rw [hregs r hrC hrI hrP hr1 hr2 hr3 hr4]

end AppendCode

end

end Papers.arxiv_2409_19773
