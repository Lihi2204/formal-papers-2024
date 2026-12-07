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

public import Papers.arxiv_2409_19773.WordRAMHelpers
import Papers.arxiv_2409_19773.Dominators
import Papers.arxiv_2409_19773.WordRAMAppend
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Word-RAM Case 3(a) and Case 3(b) Subroutines of Algorithm 2.1

This module implements and verifies the two non-degenerate subcases of Case 3 (`T ≠ ∅` and
`T ≠ V`) of repaired Algorithm 2.1 (`arXiv:2409.19773`, lines 7–24) on `Cslib.WordRAM`:

* `Papers.arxiv_2409_19773.case3aOneVertexCode`, `case3aOneVertexCode_spec`: lines 9–15 for a
  single target vertex `y₀ ∈ T` (`O(C(n + m) + n^2 + m)` instructions).
* `Papers.arxiv_2409_19773.case3aCode`, `case3aCode_spec`: scans `T`, records its `≤ 2` target
  vertices, and runs `case3aOneVertexCode` once per target vertex (`O(C(n + m) + n^2 + m)`).
* `Papers.arxiv_2409_19773.case3bCode`, `case3bCode_spec`: lines 17–24 (omitting the stray
  overwrite on line 22 so `G₀` is preserved, `O(C(n + m) + n^2 + m)` instructions).
-/

open Cslib.WordRAM Relation Set TauCeti

namespace Papers.arxiv_2409_19773

public section

section CasesCode

open MainReg

private theorem list_take_succ_elem {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

private theorem mul_append_cost_le {a s c n : ℕ} (ha : a ≤ n) (hs : s ≤ 8 * n) :
    a * (13 * s + c) ≤ 104 * n ^ 2 + c * n := by
  calc
    a * (13 * s + c) ≤ n * (13 * (8 * n) + c) :=
      Nat.mul_le_mul ha (Nat.add_le_add_right (Nat.mul_le_mul_left 13 hs) c)
    _ = 104 * n ^ 2 + c * n := by ring

/-! ### `case3aOneVertexCode`: single vertex `y₀ ∈ T` (Algorithm 2.1 lines 9–15) -/

/-- Execute Algorithm 2.1 lines 9–15 for the single target vertex `y₀ = regs rY0`, appending
spanning out-arborescences of `G \ {y₀}` and `(G^R \ {y₀})^R` rooted at `unskipIdx y₀ rW0`
into `rResBase`. -/
@[expose] def case3aOneVertexCode (sub : M2TCWordRAMSubroutines) : Code .standard 40 :=
  ram[
    ⟪copyComplToWbCode false⟫;
    sWb ← rWb;
    ⟪sub.spanningTreeCompl.rename subEmbed⟫;
    rY1 ← sRet;
    ⟪appendSkipEdgeListCode false⟫;
    ⟪copyComplToWbCode true⟫;
    sWb ← rWb;
    ⟪sub.spanningTreeCompl.rename subEmbed⟫;
    rY1 ← sRet;
    ⟪appendSkipEdgeListCode true⟫
  ]

theorem case3aOneVertexCode_spec {w n y₀ w₀ : ℕ} {C : ℕ} {W : ℕ → ℕ → ℕ}
    {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W) (hW : WorkspaceMono W)
    {es init : List (ℕ × ℕ)} {x : Data 40}
    (hy0_lt : y₀ < n) (hw0_lt : w₀ < n) (hne : w₀ ≠ y₀)
    (hes : ValidEdges n es) (hes_init : ValidEdges n init)
    (hinit_le : edgesToDigraph n init ≤ edgesToDigraph n es)
    (hinit_len : init.length + 2 * (n - 2) ≤ 8 * n)
    (hSCy : IsStronglyConnected ((edgesToDigraph n es).induce ({⟨y₀, hy0_lt⟩}ᶜ : Set (Fin n))))
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2) (h3 : x.regs cThree = 3)
    (hn : x.regs rN = n) (hm : x.regs rM = es.length)
    (hrb : x.regs rResBase = resBaseAddr n es.length)
    (hwb : x.regs rWb = workBaseAddr n es.length)
    (hw0 : x.regs rW0 = w₀) (hy0 : x.regs rY0 = y₀)
    (hed : HoldsEdges (3 + n) es x.mem)
    (hlen_init : x.mem (resBaseAddr n es.length) = init.length)
    (hed_init : HoldsEdges (resBaseAddr n es.length + 1) init x.mem)
    (hfit : Fits w (workBaseAddr n es.length + 3 + n + 2 * es.length + W n es.length)) :
    ∃ (y : Data 40) (init' : List (ℕ × ℕ)),
      ExecWithin w (case3aOneVertexCode sub) x y
        (2 * C * (n + es.length + 1) + 52 * es.length + 208 * n ^ 2 + 58 * n + 38) ∧
      ValidEdges n init' ∧
      edgesToDigraph n init ≤ edgesToDigraph n init' ∧
      edgesToDigraph n init' ≤ edgesToDigraph n es ∧
      IsStronglyConnected ((edgesToDigraph n init').induce ({⟨y₀, hy0_lt⟩}ᶜ : Set (Fin n))) ∧
      init'.length ≤ init.length + 2 * (n - 2) ∧
      y.mem (resBaseAddr n es.length) = init'.length ∧
      HoldsEdges (resBaseAddr n es.length + 1) init' y.mem ∧
      (∀ a < resBaseAddr n es.length, y.mem a = x.mem a) ∧
      (∀ a, act2BaseAddr n es.length ≤ a → a < workBaseAddr n es.length → y.mem a = x.mem a) ∧
      (∀ r : Fin 40, 16 ≤ r.val → r ≠ rCntT → r ≠ rY1 → r ≠ rI → r ≠ rJ → r ≠ rK →
        r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 →
        y.regs r = x.regs r) := by
  suffices h : ∃ y : Data 40,
      ExecWithin w (case3aOneVertexCode sub) x y
        (2 * C * (n + es.length + 1) + 52 * es.length + 208 * n ^ 2 + 58 * n + 38) ∧
      ∃ init' : List (ℕ × ℕ),
        ValidEdges n init' ∧
        edgesToDigraph n init ≤ edgesToDigraph n init' ∧
        edgesToDigraph n init' ≤ edgesToDigraph n es ∧
        IsStronglyConnected ((edgesToDigraph n init').induce ({⟨y₀, hy0_lt⟩}ᶜ : Set (Fin n))) ∧
        init'.length ≤ init.length + 2 * (n - 2) ∧
        y.mem (resBaseAddr n es.length) = init'.length ∧
        HoldsEdges (resBaseAddr n es.length + 1) init' y.mem ∧
        (∀ a < resBaseAddr n es.length, y.mem a = x.mem a) ∧
        (∀ a, act2BaseAddr n es.length ≤ a → a < workBaseAddr n es.length → y.mem a = x.mem a) ∧
        (∀ r : Fin 40, 16 ≤ r.val → r ≠ rCntT → r ≠ rY1 → r ≠ rI → r ≠ rJ → r ≠ rK →
          r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 →
          y.regs r = x.regs r) by
    obtain ⟨y, hy, init', hrest⟩ := h
    exact ⟨y, init', hy, hrest⟩
  have hn1 : 1 ≤ n := by omega
  let yfin : Fin n := ⟨y₀, hy0_lt⟩
  let wfin : Fin n := ⟨w₀, hw0_lt⟩
  let q' : Fin (n - 1) := (complFinEquiv yfin).symm ⟨wfin, by simp [yfin, wfin, Fin.ext_iff, hne]⟩
  have hq'_val : q'.val = unskipIdx y₀ w₀ := complFinEquiv_symm_apply yfin _
  have hdisj_wb : 3 + n + 2 * es.length ≤ workBaseAddr n es.length := by
    simp [workBaseAddr_eq]; omega
  have hfit_wb : Fits w (workBaseAddr n es.length + 3 + 2 * es.length) := hfit.of_le (by omega)
  let es' := filterUnskipEdges y₀ es
  have hes'_len : es'.length ≤ es.length := filterUnskipEdges_length_le y₀ es
  have hvalid_es' : ValidEdges (n - 1) es' := validEdges_filterUnskipEdges hy0_lt hes
  have hreach1 : ∀ v : Fin (n - 1), ReflTransGen (edgesToDigraph (n - 1) es').Adj q' v := by
    intro v
    have hsc := isStronglyConnected_iff.mp hSCy (complFinEquiv yfin q') (complFinEquiv yfin v)
    have hlift : ∀ u w : ({yfin}ᶜ : Set (Fin n)),
        ReflTransGen ((edgesToDigraph n es).induce ({yfin}ᶜ : Set (Fin n))).Adj u w →
        ReflTransGen (edgesToDigraph (n - 1) es').Adj
          ((complFinEquiv yfin).symm u) ((complFinEquiv yfin).symm w) := by
      intro u w h
      induction h with
      | refl => exact ReflTransGen.refl
      | tail _ hstep ih =>
        exact ih.tail ((edgesToDigraph_filterUnskip_adj yfin es _ _).mpr (by simpa using hstep))
    simpa using hlift _ _ hsc
  let esR := es.map (fun e ↦ (e.2, e.1))
  let esR' := filterUnskipEdges y₀ esR
  have hesR_len : esR.length = es.length := by simp [esR]
  have hesR'_len : esR'.length ≤ es.length := by
    simpa [esR'] using (filterUnskipEdges_length_le y₀ esR).trans_eq hesR_len
  have hvalid_esR' : ValidEdges (n - 1) esR' :=
    validEdges_filterUnskipEdges hy0_lt (validEdges_reverse hes)
  have hSCyR : IsStronglyConnected ((edgesToDigraph n esR).induce ({yfin}ᶜ : Set (Fin n))) := by
    have hind : (edgesToDigraph n esR).induce ({yfin}ᶜ : Set (Fin n)) =
        ((edgesToDigraph n es).induce ({yfin}ᶜ : Set (Fin n))).reverse := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [Digraph.induce_adj, Digraph.reverse_adj, ← edgesToDigraph_reverse es, esR]
    rw [hind]
    exact hSCy.reverse
  have hreach2 : ∀ v : Fin (n - 1), ReflTransGen (edgesToDigraph (n - 1) esR').Adj q' v := by
    intro v
    have hsc := isStronglyConnected_iff.mp hSCyR (complFinEquiv yfin q') (complFinEquiv yfin v)
    have hlift : ∀ u w : ({yfin}ᶜ : Set (Fin n)),
        ReflTransGen ((edgesToDigraph n esR).induce ({yfin}ᶜ : Set (Fin n))).Adj u w →
        ReflTransGen (edgesToDigraph (n - 1) esR').Adj
          ((complFinEquiv yfin).symm u) ((complFinEquiv yfin).symm w) := by
      intro u w h
      induction h with
      | refl => exact ReflTransGen.refl
      | tail _ hstep ih =>
        exact ih.tail ((edgesToDigraph_filterUnskip_adj yfin esR _ _).mpr (by simpa using hstep))
    simpa using hlift _ _ hsc
  refine WP.exists_execWithin (w := w) (c := case3aOneVertexCode sub) ?_
  unfold case3aOneVertexCode
  -- Part 1: forward spanning out-arborescence T¹ of G \ {y₀}
  wram_call (copyComplToWbCode_spec (w := w) (n := n) (y₀ := y₀) (w₀ := w₀)
    (wb := workBaseAddr n es.length) false hn1 hw0_lt h0 h1 h2 h3 hn hm hwb hw0 hy0 hes.1 hed
    hdisj_wb hfit_wb)
    with x₁ ⟨hx1_0, hx1_1, hx1_2, hx1_ed, hx1_frame, hx1_regs⟩
  have hx1_regs' : x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧ x₁.regs cTwo = 2 ∧
      x₁.regs cThree = 3 ∧ x₁.regs rN = n ∧ x₁.regs rM = es.length ∧
      x₁.regs rResBase = resBaseAddr n es.length ∧ x₁.regs rWb = workBaseAddr n es.length ∧
      x₁.regs rW0 = w₀ ∧ x₁.regs rY0 = y₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hx1_regs, h0, h1, h2, h3, hn, hm, hrb, hwb, hw0, hy0]
  wram_exec [hx1_regs'.2.2.2.2.2.2.2.1]
  let x1_sub := (x₁.set sWb (workBaseAddr n es.length)).comap subEmbed
  have hW1 : W (n - 1) es'.length ≤ W n es.length := hW (Nat.sub_le n 1) hes'_len
  have hfit_sub1 : Fits w (workBaseAddr n es.length + W (n - 1) es'.length) :=
    hfit.of_le (by omega)
  have hcall1' : ∃ y, ExecWithin w sub.spanningTreeCompl x1_sub y
        (C * ((n - 1) + es'.length + 1)) ∧
      ∃ es_out, workBaseAddr n es.length ≤ y.regs SubReg.ret ∧ ValidEdges (n - 1) es_out ∧
        y.mem (y.regs SubReg.ret) = es_out.length ∧
        HoldsEdges (y.regs SubReg.ret + 1) es_out y.mem ∧
        y.regs SubReg.ret + 1 + 2 * es_out.length ≤
          workBaseAddr n es.length + W (n - 1) es'.length ∧
        edgesToDigraph (n - 1) es_out ≤ edgesToDigraph (n - 1) es' ∧
        (edgesToDigraph (n - 1) es_out).IsOutArborescence q' ∧
        ∀ a < workBaseAddr n es.length, y.mem a = x1_sub.mem a := by
    obtain ⟨y, es_out, he, hp⟩ := hsub.2.2.2.1 w (workBaseAddr n es.length) q' es' x1_sub
      hvalid_es' hreach1 rfl (by simpa [x1_sub] using hx1_0) (by simpa [x1_sub] using hx1_1)
      (by simpa [x1_sub, hq'_val] using hx1_2)
      (fun j hj ↦ by simpa [x1_sub] using hx1_ed j hj) hfit_sub1
    exact ⟨y, he, es_out, hp⟩
  wram_call hcall1' renamed subEmbed_injective with x₂
    ⟨⟨es_t1, hx2_wb, hvalid_t1, hx2_len, hx2_ed, hx2_end, hle_t1, harb_t1, hx2_mem⟩, hx2_regs⟩
  have hlen_t1 : es_t1.length = n - 2 := by
    rw [← arcCount_edgesToDigraph hvalid_t1, arcCount_of_isOutArborescence harb_t1,
      Fintype.card_fin]
    omega
  have hx2_regs' : ∀ r : Fin 40, 16 ≤ r.val → x₂.regs r = x₁.regs r := fun r hr ↦ by
    have hne_s : ∀ j : Fin 16, subEmbed j ≠ r := fun j ↦ subEmbed_ne_of_le hr
    have hne_wb : sWb ≠ r := hne_s SubReg.wb
    simpa [hne_wb.symm] using hx2_regs r hne_s
  have hx2_frame : ∀ a < workBaseAddr n es.length, x₂.mem a = x.mem a := fun a ha ↦ by
    have ha' : ¬(workBaseAddr n es.length ≤ a ∧ a < workBaseAddr n es.length + 3 + 2 * es.length) :=
      by omega
    have hm := hx2_mem a ha
    simpa [x1_sub] using hm.trans (hx1_frame a ha')
  let t1Addr := x₂.regs sRet
  have hx2_sret : x₂.regs sRet = t1Addr := rfl
  wram_exec [hx2_sret]
  have hinit1_le_8n : init.length + es_t1.length ≤ 8 * n := by omega
  have hdisj_t1 : resBaseAddr n es.length + 1 + 2 * (init.length + es_t1.length) ≤ t1Addr := by
    have : resBaseAddr n es.length + 1 + 2 * (init.length + es_t1.length) ≤
        act2BaseAddr n es.length := by
      simp only [resBaseAddr_eq, act2BaseAddr_eq]; omega
    exact this.trans (by
      have : act2BaseAddr n es.length ≤ workBaseAddr n es.length := by
        simp [act2BaseAddr_eq, workBaseAddr_eq]; omega
      exact this.trans hx2_wb)
  have hle_end1 : t1Addr + 2 * es_t1.length ≤ workBaseAddr n es.length + W (n - 1) es'.length := by
    have h := hx2_end
    change t1Addr + 1 + 2 * es_t1.length ≤ _ at h
    omega
  have hfit_t1_src : Fits w (t1Addr + 2 * es_t1.length) :=
    hfit.of_le (by omega)
  have hfit_t1_skip : ∀ e ∈ es_t1, Fits w (e.1 + 1) ∧ Fits w (e.2 + 1) := fun e he ↦ by
    obtain ⟨he1, he2⟩ := hvalid_t1.1 e he
    exact ⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩
  have hfit_res1 : Fits w (resBaseAddr n es.length + 2 + 2 * (init.length + es_t1.length)) := by
    refine hfit.of_le ?_
    simp only [resBaseAddr_eq, workBaseAddr_eq]; omega
  have hx2'_len_init : (x₂.set rY1 t1Addr).mem (resBaseAddr n es.length) = init.length := by
    rw [Data.set_mem, hx2_frame _ (by simp [resBaseAddr_eq, workBaseAddr_eq]; omega)]
    exact hlen_init
  have hx2'_ed_init : HoldsEdges (resBaseAddr n es.length + 1) init (x₂.set rY1 t1Addr).mem :=
    fun j hj ↦ by
      have ha1 : resBaseAddr n es.length + 1 + 2 * j < workBaseAddr n es.length := by
        simp only [resBaseAddr_eq, workBaseAddr_eq]; omega
      have ha2 : resBaseAddr n es.length + 1 + 2 * j + 1 < workBaseAddr n es.length := by
        simp only [resBaseAddr_eq, workBaseAddr_eq]; omega
      simp only [Data.set_mem, hx2_frame _ ha1, hx2_frame _ ha2]
      exact hed_init j hj
  have hx2'_0 : (x₂.set rY1 t1Addr).regs cZero = 0 := by
    rw [Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide), hx1_regs'.1]
  have hx2'_1 : (x₂.set rY1 t1Addr).regs cOne = 1 := by
    rw [Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide), hx1_regs'.2.1]
  have hx2'_rb : (x₂.set rY1 t1Addr).regs rResBase = resBaseAddr n es.length := by
    rw [Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide), hx1_regs'.2.2.2.2.2.2.1]
  have hx2'_y0 : (x₂.set rY1 t1Addr).regs rY0 = y₀ := by
    rw [Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide), hx1_regs'.2.2.2.2.2.2.2.2.2]
  have hx2'_y1 : (x₂.set rY1 t1Addr).regs rY1 = t1Addr := Data.set_regs_self _ _ _
  have happ1 := appendSkipEdgeListCode_spec (w := w) (y₀ := y₀) (resBase := resBaseAddr n es.length)
    (srcBase := t1Addr) false (src := es_t1) (init := init) (x := x₂.set rY1 t1Addr)
    hx2'_0 hx2'_1 hx2'_rb hx2'_y0 hx2'_y1 hx2_len hx2_ed hx2'_len_init hx2'_ed_init
    hdisj_t1 hfit_t1_src hfit_t1_skip hfit_res1
  wram_call happ1 with x₃ ⟨hx3_len, hx3_ed, hx3_frame, hx3_regs⟩
  let init₁ := appendSkipEdges false y₀ es_t1 init
  have hvalid_init1 : ValidEdges n init₁ :=
    validEdges_appendSkipEdges false y₀ hvalid_t1.1 hes_init
  have hlen_init1 : init₁.length ≤ init.length + (n - 2) := by
    simpa [init₁, hlen_t1] using length_appendSkipEdges_le false y₀ es_t1 init
  have hx3_regs' : x₃.regs cZero = 0 ∧ x₃.regs cOne = 1 ∧ x₃.regs cTwo = 2 ∧
      x₃.regs cThree = 3 ∧ x₃.regs rN = n ∧ x₃.regs rM = es.length ∧
      x₃.regs rResBase = resBaseAddr n es.length ∧ x₃.regs rWb = workBaseAddr n es.length ∧
      x₃.regs rW0 = w₀ ∧ x₃.regs rY0 = y₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hx3_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hx2'_0]
    · rw [hx3_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hx2'_1]
    · rw [hx3_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), Data.set_regs_of_ne (by decide),
        hx2_regs' _ (by decide), hx1_regs'.2.2.1]
    · rw [hx3_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), Data.set_regs_of_ne (by decide),
        hx2_regs' _ (by decide), hx1_regs'.2.2.2.1]
    · rw [hx3_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), Data.set_regs_of_ne (by decide),
        hx2_regs' _ (by decide), hx1_regs'.2.2.2.2.1]
    · rw [hx3_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), Data.set_regs_of_ne (by decide),
        hx2_regs' _ (by decide), hx1_regs'.2.2.2.2.2.1]
    · rw [hx3_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hx2'_rb]
    · rw [hx3_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), Data.set_regs_of_ne (by decide),
        hx2_regs' _ (by decide), hx1_regs'.2.2.2.2.2.2.2.1]
    · rw [hx3_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), Data.set_regs_of_ne (by decide),
        hx2_regs' _ (by decide), hx1_regs'.2.2.2.2.2.2.2.2.1]
    · rw [hx3_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hx2'_y0]
  have hx3_frame_lt : ∀ a < resBaseAddr n es.length, x₃.mem a = x.mem a := fun a ha ↦ by
    have hnot : ¬(resBaseAddr n es.length ≤ a ∧
        a < resBaseAddr n es.length + 1 + 2 * (init.length + es_t1.length)) := by omega
    have ha_wb : a < workBaseAddr n es.length :=
      ha.trans_le (by simp [resBaseAddr_eq, workBaseAddr_eq]; omega)
    rw [hx3_frame a hnot, Data.set_mem, hx2_frame a ha_wb]
  have hx3_frame_mid :
      ∀ a, act2BaseAddr n es.length ≤ a → a < workBaseAddr n es.length → x₃.mem a = x.mem a :=
    fun a ha1 ha2 ↦ by
      have hnot : ¬(resBaseAddr n es.length ≤ a ∧
          a < resBaseAddr n es.length + 1 + 2 * (init.length + es_t1.length)) := by
        simp only [resBaseAddr_eq, act2BaseAddr_eq] at ha1 ⊢; omega
      rw [hx3_frame a hnot, Data.set_mem, hx2_frame a ha2]
  have hx3_ed_es : HoldsEdges (3 + n) es x₃.mem := fun j hj ↦ by
    have h1 : 3 + n + 2 * j < resBaseAddr n es.length := by simp [resBaseAddr_eq]; omega
    have h2 : 3 + n + 2 * j + 1 < resBaseAddr n es.length := by simp [resBaseAddr_eq]; omega
    rw [hx3_frame_lt _ h1, hx3_frame_lt _ h2]
    exact hed j hj
  -- Part 2: backward spanning out-arborescence T² of G^R \ {y₀}
  wram_call (copyComplToWbCode_spec (w := w) (n := n) (y₀ := y₀) (w₀ := w₀)
    (wb := workBaseAddr n es.length) true hn1 hw0_lt hx3_regs'.1 hx3_regs'.2.1 hx3_regs'.2.2.1
    hx3_regs'.2.2.2.1 hx3_regs'.2.2.2.2.1 hx3_regs'.2.2.2.2.2.1
    hx3_regs'.2.2.2.2.2.2.2.1 hx3_regs'.2.2.2.2.2.2.2.2.1 hx3_regs'.2.2.2.2.2.2.2.2.2
    hes.1 hx3_ed_es hdisj_wb hfit_wb) with x₄ ⟨hx4_0, hx4_1, hx4_2, hx4_ed, hx4_frame, hx4_regs⟩
  have hx4_regs' : x₄.regs cZero = 0 ∧ x₄.regs cOne = 1 ∧ x₄.regs cTwo = 2 ∧
      x₄.regs cThree = 3 ∧ x₄.regs rN = n ∧ x₄.regs rM = es.length ∧
      x₄.regs rResBase = resBaseAddr n es.length ∧ x₄.regs rWb = workBaseAddr n es.length ∧
      x₄.regs rW0 = w₀ ∧ x₄.regs rY0 = y₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hx4_regs, hx3_regs']
  wram_exec [hx4_regs'.2.2.2.2.2.2.2.1]
  let x4_sub := (x₄.set sWb (workBaseAddr n es.length)).comap subEmbed
  have hW2 : W (n - 1) esR'.length ≤ W n es.length := hW (Nat.sub_le n 1) hesR'_len
  have hfit_sub2 : Fits w (workBaseAddr n es.length + W (n - 1) esR'.length) :=
    hfit.of_le (by omega)
  have hcall2' : ∃ y, ExecWithin w sub.spanningTreeCompl x4_sub y
        (C * ((n - 1) + esR'.length + 1)) ∧
      ∃ es_out, workBaseAddr n es.length ≤ y.regs SubReg.ret ∧ ValidEdges (n - 1) es_out ∧
        y.mem (y.regs SubReg.ret) = es_out.length ∧
        HoldsEdges (y.regs SubReg.ret + 1) es_out y.mem ∧
        y.regs SubReg.ret + 1 + 2 * es_out.length ≤
          workBaseAddr n es.length + W (n - 1) esR'.length ∧
        edgesToDigraph (n - 1) es_out ≤ edgesToDigraph (n - 1) esR' ∧
        (edgesToDigraph (n - 1) es_out).IsOutArborescence q' ∧
        ∀ a < workBaseAddr n es.length, y.mem a = x4_sub.mem a := by
    obtain ⟨y, es_out, he, hp⟩ := hsub.2.2.2.1 w (workBaseAddr n es.length) q' esR' x4_sub
      hvalid_esR' hreach2 rfl (by simpa [x4_sub] using hx4_0)
      (by simpa [x4_sub, esR'] using hx4_1)
      (by simpa [x4_sub, hq'_val] using hx4_2)
      (fun j hj ↦ by simpa [x4_sub, esR'] using hx4_ed j hj) hfit_sub2
    exact ⟨y, he, es_out, hp⟩
  wram_call hcall2' renamed subEmbed_injective with x₅
    ⟨⟨es_t2, hx5_wb, hvalid_t2, hx5_len, hx5_ed, hx5_end, hle_t2, harb_t2, hx5_mem⟩, hx5_regs⟩
  have hlen_t2 : es_t2.length = n - 2 := by
    rw [← arcCount_edgesToDigraph hvalid_t2, arcCount_of_isOutArborescence harb_t2,
      Fintype.card_fin]
    omega
  have hx5_regs' : ∀ r : Fin 40, 16 ≤ r.val → x₅.regs r = x₄.regs r := fun r hr ↦ by
    have hne_s : ∀ j : Fin 16, subEmbed j ≠ r := fun j ↦ subEmbed_ne_of_le hr
    have hne_wb : sWb ≠ r := hne_s SubReg.wb
    simpa [hne_wb.symm] using hx5_regs r hne_s
  have hx5_frame : ∀ a < workBaseAddr n es.length, x₅.mem a = x₃.mem a := fun a ha ↦ by
    have ha' : ¬(workBaseAddr n es.length ≤ a ∧ a < workBaseAddr n es.length + 3 + 2 * es.length) :=
      by omega
    have hm := hx5_mem a ha
    simpa [x4_sub] using hm.trans (hx4_frame a ha')
  let t2Addr := x₅.regs sRet
  have hx5_sret : x₅.regs sRet = t2Addr := rfl
  wram_exec [hx5_sret]
  have hinit2_le_8n : init₁.length + es_t2.length ≤ 8 * n := by omega
  have hdisj_t2 : resBaseAddr n es.length + 1 + 2 * (init₁.length + es_t2.length) ≤ t2Addr := by
    have : resBaseAddr n es.length + 1 + 2 * (init₁.length + es_t2.length) ≤
        act2BaseAddr n es.length := by
      simp only [resBaseAddr_eq, act2BaseAddr_eq]; omega
    exact this.trans (by
      have : act2BaseAddr n es.length ≤ workBaseAddr n es.length := by
        simp [act2BaseAddr_eq, workBaseAddr_eq]; omega
      exact this.trans hx5_wb)
  have hle_end2 : t2Addr + 2 * es_t2.length ≤ workBaseAddr n es.length + W (n - 1) esR'.length := by
    have h := hx5_end
    change t2Addr + 1 + 2 * es_t2.length ≤ _ at h
    omega
  have hfit_t2_src : Fits w (t2Addr + 2 * es_t2.length) :=
    hfit.of_le (by omega)
  have hfit_t2_skip : ∀ e ∈ es_t2, Fits w (e.1 + 1) ∧ Fits w (e.2 + 1) := fun e he ↦ by
    obtain ⟨he1, he2⟩ := hvalid_t2.1 e he
    exact ⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩
  have hfit_res2 : Fits w (resBaseAddr n es.length + 2 + 2 * (init₁.length + es_t2.length)) := by
    refine hfit.of_le ?_
    simp only [resBaseAddr_eq, workBaseAddr_eq]; omega
  have hx5'_len_init : (x₅.set rY1 t2Addr).mem (resBaseAddr n es.length) = init₁.length := by
    have hlt_wb : resBaseAddr n es.length < workBaseAddr n es.length := by
      simp [resBaseAddr_eq, workBaseAddr_eq]; omega
    rw [Data.set_mem, hx5_frame _ hlt_wb]
    exact hx3_len
  have hx5'_ed_init : HoldsEdges (resBaseAddr n es.length + 1) init₁ (x₅.set rY1 t2Addr).mem :=
    fun j hj ↦ by
      have ha1 : resBaseAddr n es.length + 1 + 2 * j < workBaseAddr n es.length := by
        simp only [resBaseAddr_eq, workBaseAddr_eq]; omega
      have ha2 : resBaseAddr n es.length + 1 + 2 * j + 1 < workBaseAddr n es.length := by
        simp only [resBaseAddr_eq, workBaseAddr_eq]; omega
      simp only [Data.set_mem, hx5_frame _ ha1, hx5_frame _ ha2]
      exact hx3_ed j hj
  have hx5'_0 : (x₅.set rY1 t2Addr).regs cZero = 0 := by
    rw [Data.set_regs_of_ne (by decide), hx5_regs' _ (by decide), hx4_regs'.1]
  have hx5'_1 : (x₅.set rY1 t2Addr).regs cOne = 1 := by
    rw [Data.set_regs_of_ne (by decide), hx5_regs' _ (by decide), hx4_regs'.2.1]
  have hx5'_rb : (x₅.set rY1 t2Addr).regs rResBase = resBaseAddr n es.length := by
    rw [Data.set_regs_of_ne (by decide), hx5_regs' _ (by decide), hx4_regs'.2.2.2.2.2.2.1]
  have hx5'_y0 : (x₅.set rY1 t2Addr).regs rY0 = y₀ := by
    rw [Data.set_regs_of_ne (by decide), hx5_regs' _ (by decide), hx4_regs'.2.2.2.2.2.2.2.2.2]
  have hx5'_y1 : (x₅.set rY1 t2Addr).regs rY1 = t2Addr := Data.set_regs_self _ _ _
  have happ2 := appendSkipEdgeListCode_spec (w := w) (y₀ := y₀) (resBase := resBaseAddr n es.length)
    (srcBase := t2Addr) true (src := es_t2) (init := init₁) (x := x₅.set rY1 t2Addr)
    hx5'_0 hx5'_1 hx5'_rb hx5'_y0 hx5'_y1 hx5_len hx5_ed hx5'_len_init hx5'_ed_init
    hdisj_t2 hfit_t2_src hfit_t2_skip hfit_res2
  wram_call happ2 with x₆ ⟨hx6_len, hx6_ed, hx6_frame, hx6_regs⟩
  let init₂ := appendSkipEdges true y₀ es_t2 init₁
  have hvalid_init2 : ValidEdges n init₂ :=
    validEdges_appendSkipEdges true y₀ hvalid_t2.1 hvalid_init1
  have hlen_init2 : init₂.length ≤ init.length + 2 * (n - 2) := by
    have h2 : init₂.length ≤ init₁.length + (n - 2) := by
      simpa [init₂, hlen_t2] using length_appendSkipEdges_le true y₀ es_t2 init₁
    omega
  -- Graph containment and strong connectivity of G₂ \ {y₀}
  let T1_lift := edgesToDigraph n (es_t1.map fun e ↦ (skipIdx y₀ e.1, skipIdx y₀ e.2))
  let T2_lift := edgesToDigraph n (es_t2.map fun e ↦ (skipIdx y₀ e.1, skipIdx y₀ e.2))
  have hinit_le_1 : edgesToDigraph n init ≤ edgesToDigraph n init₁ := by
    rw [edgesToDigraph_appendSkipEdges false y₀ es_t1 init]
    exact le_sup_left
  have h1_le_2 : edgesToDigraph n init₁ ≤ edgesToDigraph n init₂ := by
    rw [edgesToDigraph_appendSkipEdges true y₀ es_t2 init₁]
    exact le_sup_left
  have hT1_le_G : T1_lift ≤ edgesToDigraph n es :=
    lift_skip_le_of_le_filterUnskip (y := yfin) hle_t1 hvalid_t1.1
  have hT2_le_GR : T2_lift ≤ (edgesToDigraph n es).reverse := by
    rw [edgesToDigraph_reverse es]
    exact lift_skip_le_of_le_filterUnskip (y := yfin) hle_t2 hvalid_t2.1
  have hT2rev_le_G : T2_lift.reverse ≤ edgesToDigraph n es := fun u v huv ↦ hT2_le_GR huv
  have hinit1_le_G : edgesToDigraph n init₁ ≤ edgesToDigraph n es := by
    rw [edgesToDigraph_appendSkipEdges false y₀ es_t1 init]
    exact sup_le hinit_le hT1_le_G
  have hinit2_le_G : edgesToDigraph n init₂ ≤ edgesToDigraph n es := by
    rw [edgesToDigraph_appendSkipEdges true y₀ es_t2 init₁]
    exact sup_le hinit1_le_G hT2rev_le_G
  have hT1_le_2 : T1_lift ≤ edgesToDigraph n init₂ := by
    refine le_trans ?_ h1_le_2
    rw [edgesToDigraph_appendSkipEdges false y₀ es_t1 init]
    exact le_sup_right
  have hT2rev_le_2 : T2_lift.reverse ≤ edgesToDigraph n init₂ := by
    rw [edgesToDigraph_appendSkipEdges true y₀ es_t2 init₁]
    exact le_sup_right
  have hSC_init2 :
      IsStronglyConnected ((edgesToDigraph n init₂).induce ({yfin}ᶜ : Set (Fin n))) := by
    have ht1 := (lift_skip_isOutArborescence_transport (y := yfin) hvalid_t1.1 harb_t1).1
    have ht2 := (lift_skip_isOutArborescence_transport (y := yfin) hvalid_t2.1 harb_t2).1
    let q_compl : ({yfin}ᶜ : Set (Fin n)) := complFinEquiv yfin q'
    refine isStronglyConnected_iff.mpr fun a b ↦ ?_
    have haq : ReflTransGen (T2_lift.induce ({yfin}ᶜ : Set (Fin n))).reverse.Adj a q_compl :=
      Relation.reflTransGen_swap.mpr ((Digraph.isOutArborescence_iff.mp ht2).2.2 a)
    have hqb : ReflTransGen (T1_lift.induce ({yfin}ᶜ : Set (Fin n))).Adj q_compl b :=
      (Digraph.isOutArborescence_iff.mp ht1).2.2 b
    have hstep2 : ∀ u v : ({yfin}ᶜ : Set (Fin n)),
        (T2_lift.induce ({yfin}ᶜ : Set (Fin n))).reverse.Adj u v →
        ((edgesToDigraph n init₂).induce ({yfin}ᶜ : Set (Fin n))).Adj u v :=
      fun u v huv ↦ by
        have huv' : T2_lift.Adj v.1 u.1 := Digraph.induce_adj.mp huv
        exact Digraph.induce_adj.mpr (hT2rev_le_2 huv')
    have hstep1 : ∀ u v : ({yfin}ᶜ : Set (Fin n)),
        (T1_lift.induce ({yfin}ᶜ : Set (Fin n))).Adj u v →
        ((edgesToDigraph n init₂).induce ({yfin}ᶜ : Set (Fin n))).Adj u v :=
      fun _ _ huv ↦ Digraph.induce_adj.mpr (hT1_le_2 (Digraph.induce_adj.mp huv))
    exact (ReflTransGen.mono hstep2 a q_compl haq).trans
      (ReflTransGen.mono hstep1 q_compl b hqb)
  refine ⟨by
      have hsc1 : C * (n - 1 + es'.length + 1) ≤ C * (n + es.length + 1) :=
        Nat.mul_le_mul_left C (by omega)
      have hsc2 : C * (n - 1 + esR'.length + 1) ≤ C * (n + es.length + 1) :=
        Nat.mul_le_mul_left C (by omega)
      have hmulC : 2 * C * (n + es.length + 1) =
          C * (n + es.length + 1) + C * (n + es.length + 1) := by ring
      have hmul1 : es_t1.length * (13 * (init.length + es_t1.length) + 29) ≤
          104 * n ^ 2 + 29 * n :=
        mul_append_cost_le (by omega) hinit1_le_8n
      have hmul2 : es_t2.length * (13 * (init₁.length + es_t2.length) + 29) ≤
          104 * n ^ 2 + 29 * n :=
        mul_append_cost_le (by omega) hinit2_le_8n
      omega,
    init₂, hvalid_init2, hinit_le_1.trans h1_le_2, hinit2_le_G, hSC_init2, hlen_init2,
    hx6_len, hx6_ed, ?_, ?_, ?_⟩
  · intro a ha
    have hnot : ¬(resBaseAddr n es.length ≤ a ∧
        a < resBaseAddr n es.length + 1 + 2 * (init₁.length + es_t2.length)) := by omega
    have ha_wb : a < workBaseAddr n es.length :=
      ha.trans_le (by simp [resBaseAddr_eq, workBaseAddr_eq]; omega)
    rw [hx6_frame a hnot, Data.set_mem, hx5_frame a ha_wb, hx3_frame_lt a ha]
  · intro a ha1 ha2
    have hnot : ¬(resBaseAddr n es.length ≤ a ∧
        a < resBaseAddr n es.length + 1 + 2 * (init₁.length + es_t2.length)) := by
      simp only [resBaseAddr_eq, act2BaseAddr_eq] at ha1 ⊢; omega
    rw [hx6_frame a hnot, Data.set_mem, hx5_frame a ha2, hx3_frame_mid a ha1 ha2]
  · intro r hr16 hrC hrY1 hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5
    rw [hx6_regs r hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5,
      Data.set_regs_of_ne hrY1, hx5_regs' r hr16, hx4_regs r hrI hrK hrP hr1 hr2 hr3,
      hx3_regs r hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5, Data.set_regs_of_ne hrY1,
      hx2_regs' r hr16, hx1_regs r hrI hrK hrP hr1 hr2 hr3]

/-! ### `case3aCode`: Algorithm 2.1 lines 7–15 (`1 ≤ |T| ≤ 2`) -/

/-- Execute Case 3(a) of Algorithm 2.1 (`1 ≤ |T| ≤ 2`): scan `mem[3..3 + n)` to record the
first two target vertices into `mem[rAct2Base .. rAct2Base + 1]`, save `rCntT` at
`mem[rAct2Base + 2]`, and invoke `case3aOneVertexCode sub` on each vertex of `T`. -/
@[expose] def case3aCode (sub : M2TCWordRAMSubroutines) : Code .standard 40 :=
  ram[
    rK ← cZero;
    rI ← cZero;
    while rI < rN do [
      rPtr ← cThree + rI;
      rTmp1 ← *rPtr;
      if rTmp1 = cOne then [
        rPtr ← rAct2Base + rK;
        *rPtr ← rI;
        rK ← rK + cOne
      ] else [
        rTmp3 ← cZero
      ];
      rI ← rI + cOne
    ];
    rPtr ← rAct2Base + cTwo;
    *rPtr ← rCntT;
    rY0 ← *rAct2Base;
    ⟪case3aOneVertexCode sub⟫;
    rPtr ← rAct2Base + cTwo;
    rTmp1 ← *rPtr;
    if rTmp1 = cTwo then [
      rPtr ← rAct2Base + cOne;
      rY0 ← *rPtr;
      ⟪case3aOneVertexCode sub⟫
    ] else [
      rTmp3 ← cZero
    ]
  ]

theorem case3aCode_spec {w n w₀ : ℕ} {C : ℕ} {W : ℕ → ℕ → ℕ}
    {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W) (hW : WorkspaceMono W)
    {T : Fin n → Bool} {es init : List (ℕ × ℕ)} {x : Data 40}
    (hT_ge1 : 1 ≤ targetCount T) (hT_le2 : targetCount T ≤ 2)
    (hw0_lt : w₀ < n) (hw0_T : T ⟨w₀, hw0_lt⟩ = false)
    (hes : ValidEdges n es) (hes_init : ValidEdges n init)
    (hinit_le : edgesToDigraph n init ≤ edgesToDigraph n es)
    (hinit_2e : IsTwoEdgeConnected (edgesToDigraph n init))
    (hinit_len : init.length ≤ 4 * n)
    (h2t : IsTwoTConnected (edgesToDigraph n es) (targetSet T))
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2) (h3 : x.regs cThree = 3)
    (hn : x.regs rN = n) (hm : x.regs rM = es.length)
    (hrb : x.regs rResBase = resBaseAddr n es.length)
    (ha2b : x.regs rAct2Base = act2BaseAddr n es.length)
    (hwb : x.regs rWb = workBaseAddr n es.length)
    (hcnt : x.regs rCntT = targetCount T)
    (hw0 : x.regs rW0 = w₀)
    (hT : HoldsBoolVec 3 T x.mem)
    (hed : HoldsEdges (3 + n) es x.mem)
    (hlen_init : x.mem (resBaseAddr n es.length) = init.length)
    (hed_init : HoldsEdges (resBaseAddr n es.length + 1) init x.mem)
    (hfit : Fits w (workBaseAddr n es.length + 3 + n + 2 * es.length + W n es.length)) :
    ∃ (y : Data 40) (init' : List (ℕ × ℕ)),
      ExecWithin w (case3aCode sub) x y
        (4 * C * (n + es.length + 1) + 104 * es.length + 416 * n ^ 2 + 125 * n + 91) ∧
      ValidEdges n init' ∧
      edgesToDigraph n init ≤ edgesToDigraph n init' ∧
      edgesToDigraph n init' ≤ edgesToDigraph n es ∧
      IsTwoTConnected (edgesToDigraph n init') (targetSet T) ∧
      init'.length ≤ init.length + 4 * n ∧
      y.mem (resBaseAddr n es.length) = init'.length ∧
      HoldsEdges (resBaseAddr n es.length + 1) init' y.mem ∧
      (∀ a < resBaseAddr n es.length, y.mem a = x.mem a) ∧
      (∀ r : Fin 40, 16 ≤ r.val → r ≠ rCntT → r ≠ rY0 → r ≠ rY1 → r ≠ rI → r ≠ rJ →
        r ≠ rK → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 →
        y.regs r = x.regs r) := by
  suffices h : ∃ y : Data 40,
      ExecWithin w (case3aCode sub) x y
        (4 * C * (n + es.length + 1) + 104 * es.length + 416 * n ^ 2 + 125 * n + 91) ∧
      ∃ init' : List (ℕ × ℕ),
        ValidEdges n init' ∧
        edgesToDigraph n init ≤ edgesToDigraph n init' ∧
        edgesToDigraph n init' ≤ edgesToDigraph n es ∧
        IsTwoTConnected (edgesToDigraph n init') (targetSet T) ∧
        init'.length ≤ init.length + 4 * n ∧
        y.mem (resBaseAddr n es.length) = init'.length ∧
        HoldsEdges (resBaseAddr n es.length + 1) init' y.mem ∧
        (∀ a < resBaseAddr n es.length, y.mem a = x.mem a) ∧
        (∀ r : Fin 40, 16 ≤ r.val → r ≠ rCntT → r ≠ rY0 → r ≠ rY1 → r ≠ rI → r ≠ rJ →
          r ≠ rK → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 →
          y.regs r = x.regs r) by
    obtain ⟨y, hy, init', hrest⟩ := h
    exact ⟨y, init', hy, hrest⟩
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hle1 : n ≤ 1 := by omega
    have hT0 : targetCount T = 0 := by
      rw [targetCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _
      have hv0 : v = ⟨w₀, hw0_lt⟩ := Fin.ext (by omega)
      rw [hv0, hw0_T]
      decide
    omega
  have ha2b_end : act2BaseAddr n es.length + 3 ≤ workBaseAddr n es.length := by
    simp [act2BaseAddr_eq, workBaseAddr_eq]; omega
  have hfit_a2b2 : Fits w (act2BaseAddr n es.length + 2) := hfit.of_le (by omega)
  refine WP.exists_execWithin (w := w) (c := case3aCode sub) ?_
  unfold case3aCode
  wram_exec [h0]
  let loopScan : Code .standard 40 :=
    ram[
      rPtr ← cThree + rI;
      rTmp1 ← *rPtr;
      if rTmp1 = cOne then [
        rPtr ← rAct2Base + rK;
        *rPtr ← rI;
        rK ← rK + cOne
      ] else [
        rTmp3 ← cZero
      ];
      rI ← rI + cOne
    ]
  let P (i : ℕ) (z : Data 40) : Prop :=
    let pref := targetPrefixList T i
    z.regs cZero = 0 ∧ z.regs cOne = 1 ∧ z.regs cTwo = 2 ∧ z.regs cThree = 3 ∧
    z.regs rN = n ∧ z.regs rM = es.length ∧ z.regs rResBase = resBaseAddr n es.length ∧
    z.regs rAct2Base = act2BaseAddr n es.length ∧ z.regs rWb = workBaseAddr n es.length ∧
    z.regs rCntT = targetCount T ∧ z.regs rW0 = w₀ ∧
    z.regs rK = pref.length ∧
    (∀ idx (hidx : idx < pref.length),
      z.mem (act2BaseAddr n es.length + idx) = pref[idx].val) ∧
    (∀ a, a < act2BaseAddr n es.length → z.mem a = x.mem a) ∧
    (∀ r, r ≠ rI → r ≠ rK → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp3 → z.regs r = x.regs r)
  have hpref_le : ∀ i ≤ n, (targetPrefixList T i).length ≤ 2 := fun i hi ↦ by
    rw [length_targetPrefixList]
    have : targetCountPrefix T i ≤ targetCountPrefix T n := targetCountPrefix_mono T hi
    rw [targetCountPrefix_full] at this
    omega
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := n) (T := 7)
    (index := rI) (limit := rN) (body := loopScan) P (x := (x.set rK 0).set rI 0)
    (fun z hz ↦ hz.2.2.2.2.1)
    (fun z hz hlt ↦ by
      rcases hz with ⟨hz0, hz1, hz2, hz3, hzn, hzm, hzrb, hza2b, hzwb, hzcnt, hzw0, hzk,
        hzmem, hframe, hregs⟩
      set i := z.regs rI
      have hi_eq : z.regs rI = i := rfl
      have hi_lt : i < n := hlt
      have hfit_3i : Fits w (3 + i) := hfit.of_le (by simp [workBaseAddr_eq]; omega)
      have hfit_i1 : Fits w (i + 1) := hfit.of_le (by simp [workBaseAddr_eq]; omega)
      have hz_Ti : z.mem (3 + i) = (T ⟨i, hi_lt⟩).toNat := by
        rw [hframe (3 + i) (by simp [act2BaseAddr_eq]; omega)]
        exact hT ⟨i, hi_lt⟩
      refine WP.exists_execWithin (w := w) (c := loopScan) ?_
      dsimp only [loopScan]
      by_cases hTi : T ⟨i, hi_lt⟩ = true
      · have hpref_next : targetPrefixList T (i + 1) = targetPrefixList T i ++ [⟨i, hi_lt⟩] :=
          targetPrefixList_succ_true T hi_lt hTi
        have hlen_i : (targetPrefixList T i).length < 2 := by
          have : (targetPrefixList T (i + 1)).length ≤ 2 := hpref_le (i + 1) hi_lt
          rw [hpref_next, List.length_append, List.length_singleton] at this
          omega
        have hfit_a2k : Fits w (act2BaseAddr n es.length + (targetPrefixList T i).length) :=
          hfit.of_le (by omega)
        have hfit_k1 : Fits w ((targetPrefixList T i).length + 1) := hfit.of_le (by omega)
        have hm1 : z.mem (3 + i) = 1 := by simp [hz_Ti, hTi]
        wram_exec [hz3, hz1, hza2b, hzk, hi_eq, hm1]
        refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2],
          by wram_simp [hz3], by wram_simp [hzn], by wram_simp [hzm],
          by wram_simp [hzrb], by wram_simp [hza2b], by wram_simp [hzwb],
          by wram_simp [hzcnt], by wram_simp [hzw0],
          by wram_simp [hzk, hpref_next, List.length_append, List.length_singleton],
          ?_, ?_, ?_⟩, by wram_simp⟩
        · intro idx hidx
          have hidx' : idx < (targetPrefixList T i).length + 1 := by
            simpa [hpref_next] using hidx
          rcases Nat.lt_succ_iff_lt_or_eq.mp hidx' with hlt_idx | rfl
          · simp only [hpref_next, List.getElem_append_left hlt_idx]
            have hne : act2BaseAddr n es.length + idx ≠
                act2BaseAddr n es.length + (targetPrefixList T i).length := by omega
            wram_simp
            exact hzmem idx hlt_idx
          · simp only [hpref_next, List.getElem_append_right le_rfl, Nat.sub_self,
              List.getElem_cons_zero]
            wram_simp
        · intro a ha
          have hne : a ≠ act2BaseAddr n es.length + (targetPrefixList T i).length := by omega
          wram_simp
          exact hframe a ha
        · intro r hrI hrK hrP hr1 hr3
          wram_simp [hregs r hrI hrK hrP hr1 hr3]
      · have hfalse : T ⟨i, hi_lt⟩ = false := Bool.eq_false_iff.mpr hTi
        have hpref_next : targetPrefixList T (i + 1) = targetPrefixList T i :=
          targetPrefixList_succ_false T hi_lt hfalse
        have hm0 : z.mem (3 + i) = 0 := by simp [hz_Ti, hfalse]
        wram_exec [hz0, hz3, hz1, hi_eq, hm0]
        refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2],
          by wram_simp [hz3], by wram_simp [hzn], by wram_simp [hzm],
          by wram_simp [hzrb], by wram_simp [hza2b], by wram_simp [hzwb],
          by wram_simp [hzcnt], by wram_simp [hzw0],
          by wram_simp [hzk, hpref_next],
          fun idx hidx ↦ by simpa [hpref_next] using hzmem idx (by simpa [hpref_next] using hidx),
          hframe,
          fun r hrI hrK hrP hr1 hr3 ↦ by wram_simp [hregs r hrI hrK hrP hr1 hr3]⟩,
          by wram_simp⟩)
    (by wram_simp; omega)
    ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
      by wram_simp [hn], by wram_simp [hm], by wram_simp [hrb], by wram_simp [ha2b],
      by wram_simp [hwb], by wram_simp [hcnt], by wram_simp [hw0],
      by wram_simp; simp [targetPrefixList_zero],
      fun idx hidx ↦ by wram_simp at hidx; simp [targetPrefixList_zero] at hidx,
      fun _ _ ↦ rfl,
      fun r hrI hrK _ _ _ ↦ by simp [Data.set_regs_of_ne hrI, Data.set_regs_of_ne hrK]⟩
  have hloop' : ∃ y, ExecWithin w (Code.loop (Cond.lt rI rN) loopScan) ((x.set rK 0).set rI 0) y
      ((n - ((x.set rK 0).set rI 0).regs rI) * (7 + 2) + 2) ∧ P n y := by
    obtain ⟨y, he, hp, _⟩ := hloop
    exact ⟨y, he, hp⟩
  wram_call hloop' with x₁ ⟨hx1_0, hx1_1, hx1_2, hx1_3, hx1_n, hx1_m, hx1_rb, hx1_a2b, hx1_wb,
    hx1_cnt, hx1_w0, hx1_k, hx1_mem, hx1_frame, hx1_regs⟩
  have hpref_len : (targetPrefixList T n).length = targetCount T := by
    rw [length_targetPrefixList, targetCountPrefix_full]
  have hy0_0_lt : 0 < (targetPrefixList T n).length := by omega
  let y1fin := (targetPrefixList T n)[0]'hy0_0_lt
  have hy1_mem_T : T y1fin = true :=
    (mem_targetPrefixList_iff T n y1fin).mp (List.getElem_mem hy0_0_lt) |>.2
  have hy1_ne_w0 : w₀ ≠ y1fin.val := by
    intro heq
    have hfin : (⟨w₀, hw0_lt⟩ : Fin n) = y1fin := Fin.ext heq
    rw [← hfin, hw0_T] at hy1_mem_T
    exact Bool.false_ne_true hy1_mem_T
  have hx1_y1 : x₁.mem (act2BaseAddr n es.length) = y1fin.val := by
    simpa using hx1_mem 0 hy0_0_lt
  have hx1_lt_rb : ∀ a < resBaseAddr n es.length, x₁.mem a = x.mem a := fun a ha ↦
    hx1_frame a (ha.trans_le (by simp [resBaseAddr_eq, act2BaseAddr_eq]; omega))
  have hx1_ed : HoldsEdges (3 + n) es x₁.mem := fun j hj ↦ by
    have h1 : 3 + n + 2 * j < resBaseAddr n es.length := by simp [resBaseAddr_eq]; omega
    have h2 : 3 + n + 2 * j + 1 < resBaseAddr n es.length := by simp [resBaseAddr_eq]; omega
    rw [hx1_lt_rb _ h1, hx1_lt_rb _ h2]
    exact hed j hj
  have hx1_len_init : x₁.mem (resBaseAddr n es.length) = init.length := by
    rw [hx1_frame _ (by simp [resBaseAddr_eq, act2BaseAddr_eq]; omega)]
    exact hlen_init
  have hx1_ed_init : HoldsEdges (resBaseAddr n es.length + 1) init x₁.mem := fun j hj ↦ by
    have h1 : resBaseAddr n es.length + 1 + 2 * j < act2BaseAddr n es.length := by
      simp [resBaseAddr_eq, act2BaseAddr_eq]; omega
    have h2 : resBaseAddr n es.length + 1 + 2 * j + 1 < act2BaseAddr n es.length := by
      simp [resBaseAddr_eq, act2BaseAddr_eq]; omega
    rw [hx1_frame _ h1, hx1_frame _ h2]
    exact hed_init j hj
  wram_exec [hx1_2, hx1_a2b, hx1_cnt, hx1_y1]
  have hSC_G : IsStronglyConnected (edgesToDigraph n es) :=
    (isTwoEdgeConnected_iff.mp (isTwoTConnected_iff.mp h2t).1).1
  have hSC_y1 : IsStronglyConnected ((edgesToDigraph n es).induce ({y1fin}ᶜ : Set (Fin n))) := by
    by_contra hnot
    exact (isTwoTConnected_iff.mp h2t).2 y1fin hy1_mem_T
      (isStrongArticulationPoint_iff.mpr ⟨hSC_G, hnot⟩)
  have hlen1_le : init.length + 2 * (n - 2) ≤ 8 * n := by omega
  let x1_call := ((x₁.set rPtr (act2BaseAddr n es.length + 2)).write
    (act2BaseAddr n es.length + 2) (targetCount T)).set rY0 y1fin.val
  have hx1c_a2b : ∀ a < resBaseAddr n es.length, x1_call.mem a = x.mem a := fun a ha ↦ by
    have hne : a ≠ act2BaseAddr n es.length + 2 := by
      simp [resBaseAddr_eq, act2BaseAddr_eq] at ha ⊢; omega
    dsimp only [x1_call]
    simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hne, hx1_lt_rb a ha]
  have hx1c_len_init : x1_call.mem (resBaseAddr n es.length) = init.length := by
    have hne : resBaseAddr n es.length ≠ act2BaseAddr n es.length + 2 := by
      simp [resBaseAddr_eq, act2BaseAddr_eq]; omega
    dsimp only [x1_call]
    simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hne, hx1_len_init]
  have hx1c_ed_init : HoldsEdges (resBaseAddr n es.length + 1) init x1_call.mem := fun j hj ↦ by
    have hne1 : resBaseAddr n es.length + 1 + 2 * j ≠ act2BaseAddr n es.length + 2 := by
      simp [resBaseAddr_eq, act2BaseAddr_eq]; omega
    have hne2 : resBaseAddr n es.length + 1 + 2 * j + 1 ≠ act2BaseAddr n es.length + 2 := by
      simp [resBaseAddr_eq, act2BaseAddr_eq]; omega
    dsimp only [x1_call]
    simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hne1, Function.update_of_ne hne2]
    exact hx1_ed_init j hj
  have hx1c_ed : HoldsEdges (3 + n) es x1_call.mem := fun j hj ↦ by
    have h1 : 3 + n + 2 * j < resBaseAddr n es.length := by simp [resBaseAddr_eq]; omega
    have h2 : 3 + n + 2 * j + 1 < resBaseAddr n es.length := by simp [resBaseAddr_eq]; omega
    rw [hx1c_a2b _ h1, hx1c_a2b _ h2]
    exact hed j hj
  have hcall1 := case3aOneVertexCode_spec hsub hW y1fin.isLt hw0_lt hy1_ne_w0 hes hes_init
    hinit_le hlen1_le hSC_y1
    (by wram_simp [x1_call, hx1_0]) (by wram_simp [x1_call, hx1_1])
    (by wram_simp [x1_call, hx1_2]) (by wram_simp [x1_call, hx1_3])
    (by wram_simp [x1_call, hx1_n]) (by wram_simp [x1_call, hx1_m])
    (by wram_simp [x1_call, hx1_rb]) (by wram_simp [x1_call, hx1_wb])
    (by wram_simp [x1_call, hx1_w0]) (by wram_simp [x1_call])
    hx1c_ed hx1c_len_init hx1c_ed_init hfit
  have hcall1' : ∃ y, ExecWithin w (case3aOneVertexCode sub) x1_call y
        (2 * C * (n + es.length + 1) + 52 * es.length + 208 * n ^ 2 + 58 * n + 38) ∧
      ∃ init', ValidEdges n init' ∧ edgesToDigraph n init ≤ edgesToDigraph n init' ∧
        edgesToDigraph n init' ≤ edgesToDigraph n es ∧
        IsStronglyConnected ((edgesToDigraph n init').induce ({y1fin}ᶜ : Set (Fin n))) ∧
        init'.length ≤ init.length + 2 * (n - 2) ∧
        y.mem (resBaseAddr n es.length) = init'.length ∧
        HoldsEdges (resBaseAddr n es.length + 1) init' y.mem ∧
        (∀ a < resBaseAddr n es.length, y.mem a = x1_call.mem a) ∧
        (∀ a, act2BaseAddr n es.length ≤ a → a < workBaseAddr n es.length →
          y.mem a = x1_call.mem a) ∧
        (∀ r : Fin 40, 16 ≤ r.val → r ≠ rCntT → r ≠ rY1 → r ≠ rI → r ≠ rJ → r ≠ rK →
          r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 →
          y.regs r = x1_call.regs r) := by
    obtain ⟨y, init', he, hr⟩ := hcall1
    exact ⟨y, he, init', hr⟩
  wram_call hcall1' with x₂ ⟨init₁, hx2_valid, hx2_ge, hx2_le, hx2_SC1, hx2_len_le,
    hx2_mem_len, hx2_mem_ed, hx2_frame_lt, hx2_frame_mid, hx2_regs⟩
  have hx2_2 : x₂.regs cTwo = 2 := by
    rw [hx2_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    wram_simp [x1_call, hx1_2]
  have hx2_a2b : x₂.regs rAct2Base = act2BaseAddr n es.length := by
    rw [hx2_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    wram_simp [x1_call, hx1_a2b]
  have hx2_cnt_mem : x₂.mem (act2BaseAddr n es.length + 2) = targetCount T := by
    rw [hx2_frame_mid _ (by omega) (by omega)]
    wram_simp [x1_call]
  by_cases hT2 : targetCount T = 2
  · have hy1_1_lt : 1 < (targetPrefixList T n).length := by omega
    let y2fin := (targetPrefixList T n)[1]'hy1_1_lt
    have hy2_mem_T : T y2fin = true :=
      (mem_targetPrefixList_iff T n y2fin).mp (List.getElem_mem hy1_1_lt) |>.2
    have hy2_ne_w0 : w₀ ≠ y2fin.val := by
      intro heq
      have hfin : (⟨w₀, hw0_lt⟩ : Fin n) = y2fin := Fin.ext heq
      rw [← hfin, hw0_T] at hy2_mem_T
      exact Bool.false_ne_true hy2_mem_T
    have hx2_y2 : x₂.mem (act2BaseAddr n es.length + 1) = y2fin.val := by
      rw [hx2_frame_mid _ (by omega) (by omega)]
      have hne1 : act2BaseAddr n es.length + 1 ≠ act2BaseAddr n es.length + 2 := by omega
      dsimp only [x1_call]
      simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hne1]
      exact hx1_mem 1 hy1_1_lt
    have hx2_c1 : x₂.regs cOne = 1 := by
      rw [hx2_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      wram_simp [x1_call, hx1_1]
    have hfit_a2b1 : Fits w (act2BaseAddr n es.length + 1) := hfit.of_le (by omega)
    wram_exec [hx2_c1, hx2_2, hx2_a2b, hx2_cnt_mem, hT2, hx2_y2]
    have hSC_y2 : IsStronglyConnected ((edgesToDigraph n es).induce ({y2fin}ᶜ : Set (Fin n))) := by
      by_contra hnot
      exact (isTwoTConnected_iff.mp h2t).2 y2fin hy2_mem_T
        (isStrongArticulationPoint_iff.mpr ⟨hSC_G, hnot⟩)
    have hlen2_le : init₁.length + 2 * (n - 2) ≤ 8 * n := by omega
    let x2_call := (((x₂.set rPtr (act2BaseAddr n es.length + 2)).set rTmp1 2).set rPtr
      (act2BaseAddr n es.length + 1)).set rY0 y2fin.val
    have hx2c_0 : x2_call.regs cZero = 0 := by
      rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
        Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
        hx2_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      wram_simp [x1_call, hx1_0]
    have hx2c_1 : x2_call.regs cOne = 1 := by
      rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
        Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide), hx2_c1]
    have hx2c_2 : x2_call.regs cTwo = 2 := by
      rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
        Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide), hx2_2]
    have hx2c_3 : x2_call.regs cThree = 3 := by
      rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
        Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
        hx2_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      wram_simp [x1_call, hx1_3]
    have hx2c_n : x2_call.regs rN = n := by
      rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
        Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
        hx2_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      wram_simp [x1_call, hx1_n]
    have hx2c_m : x2_call.regs rM = es.length := by
      rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
        Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
        hx2_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      wram_simp [x1_call, hx1_m]
    have hx2c_rb : x2_call.regs rResBase = resBaseAddr n es.length := by
      rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
        Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
        hx2_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      wram_simp [x1_call, hx1_rb]
    have hx2c_wb : x2_call.regs rWb = workBaseAddr n es.length := by
      rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
        Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
        hx2_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      wram_simp [x1_call, hx1_wb]
    have hx2c_w0 : x2_call.regs rW0 = w₀ := by
      rw [Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
        Data.set_regs_of_ne (by decide), Data.set_regs_of_ne (by decide),
        hx2_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      wram_simp [x1_call, hx1_w0]
    have hx2c_ed : HoldsEdges (3 + n) es x2_call.mem := fun j hj ↦ by
      have h1 : 3 + n + 2 * j < resBaseAddr n es.length := by simp [resBaseAddr_eq]; omega
      have h2 : 3 + n + 2 * j + 1 < resBaseAddr n es.length := by simp [resBaseAddr_eq]; omega
      simp only [x2_call, Data.set_mem, hx2_frame_lt _ h1, hx2_frame_lt _ h2,
        hx1c_a2b _ h1, hx1c_a2b _ h2]
      exact hed j hj
    have hcall2 := case3aOneVertexCode_spec hsub hW y2fin.isLt hw0_lt hy2_ne_w0 hes hx2_valid
      hx2_le hlen2_le hSC_y2 hx2c_0 hx2c_1 hx2c_2 hx2c_3 hx2c_n hx2c_m hx2c_rb hx2c_wb
      hx2c_w0 (by wram_simp [x2_call]) hx2c_ed (by wram_simp [x2_call, hx2_mem_len])
      (fun j hj ↦ by wram_simp [x2_call, hx2_mem_ed j hj]) hfit
    have hcall2' : ∃ y, ExecWithin w (case3aOneVertexCode sub) x2_call y
          (2 * C * (n + es.length + 1) + 52 * es.length + 208 * n ^ 2 + 58 * n + 38) ∧
        ∃ init', ValidEdges n init' ∧ edgesToDigraph n init₁ ≤ edgesToDigraph n init' ∧
          edgesToDigraph n init' ≤ edgesToDigraph n es ∧
          IsStronglyConnected ((edgesToDigraph n init').induce ({y2fin}ᶜ : Set (Fin n))) ∧
          init'.length ≤ init₁.length + 2 * (n - 2) ∧
          y.mem (resBaseAddr n es.length) = init'.length ∧
          HoldsEdges (resBaseAddr n es.length + 1) init' y.mem ∧
          (∀ a < resBaseAddr n es.length, y.mem a = x2_call.mem a) ∧
          (∀ a, act2BaseAddr n es.length ≤ a → a < workBaseAddr n es.length →
            y.mem a = x2_call.mem a) ∧
          (∀ r : Fin 40, 16 ≤ r.val → r ≠ rCntT → r ≠ rY1 → r ≠ rI → r ≠ rJ → r ≠ rK →
            r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 →
            y.regs r = x2_call.regs r) := by
      obtain ⟨y, init', he, hr⟩ := hcall2
      exact ⟨y, he, init', hr⟩
    wram_call hcall2' with x₃ ⟨init₂, hx3_valid, hx3_ge, hx3_le, hx3_SC2, hx3_len_le,
      hx3_mem_len, hx3_mem_ed, hx3_frame_lt, _, hx3_regs⟩
    have h2t_out : IsTwoTConnected (edgesToDigraph n init₂) (targetSet T) := by
      refine isTwoTConnected_iff.mpr ⟨hinit_2e.mono (hx2_ge.trans hx3_ge), fun v hv ↦ ?_⟩
      have hv_mem : v ∈ targetPrefixList T n := (mem_targetPrefixList_iff T n v).mpr
        ⟨v.isLt, hv⟩
      have hlen_2 : (targetPrefixList T n).length = 2 := by rw [hpref_len, hT2]
      rcases List.mem_iff_getElem.mp hv_mem with ⟨k, hk, hkv⟩
      have hk2 : k = 0 ∨ k = 1 := by omega
      have hscv : IsStronglyConnected ((edgesToDigraph n init₂).induce ({v}ᶜ : Set (Fin n))) := by
        rcases hk2 with rfl | rfl
        · have hv_eq : y1fin = v := hkv
          rw [← hv_eq]
          exact hx2_SC1.mono fun _ _ hab ↦
            Digraph.induce_adj.mpr (hx3_ge (Digraph.induce_adj.mp hab))
        · have hv_eq : y2fin = v := hkv
          rw [← hv_eq]
          exact hx3_SC2
      intro hsap
      exact (isStrongArticulationPoint_iff.mp hsap).2 hscv
    have hlen_out : init₂.length ≤ init.length + 4 * n := by omega
    have hC4 : 2 * C * (n + es.length + 1) + 2 * C * (n + es.length + 1) =
        4 * C * (n + es.length + 1) := by ring
    refine ⟨by wram_simp; omega, init₂, hx3_valid, hx2_ge.trans hx3_ge, hx3_le, h2t_out,
      hlen_out, hx3_mem_len, hx3_mem_ed, ?_, ?_⟩
    · intro a ha
      rw [hx3_frame_lt a ha]
      simp only [x2_call, Data.set_mem, hx2_frame_lt a ha, hx1c_a2b a ha]
    · intro r hr16 hrC hrY0 hrY1 hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5
      rw [hx3_regs r hr16 hrC hrY1 hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5]
      simp only [x2_call, Data.set_regs_of_ne hrY0, Data.set_regs_of_ne hrP,
        Data.set_regs_of_ne hr1]
      rw [hx2_regs r hr16 hrC hrY1 hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5]
      simp only [x1_call, Data.set_regs_of_ne hrY0, Data.write_regs, Data.set_regs_of_ne hrP]
      exact hx1_regs r hrI hrK hrP hr1 hr3
  · have hx2_0 : x₂.regs cZero = 0 := by
      rw [hx2_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      wram_simp [x1_call, hx1_0]
    wram_exec [hx2_0, hx2_2, hx2_a2b, hx2_cnt_mem, hT2]
    have hT1 : targetCount T = 1 := by omega
    have h2t_out : IsTwoTConnected (edgesToDigraph n init₁) (targetSet T) := by
      refine isTwoTConnected_iff.mpr ⟨hinit_2e.mono hx2_ge, fun v hv ↦ ?_⟩
      have hv_mem : v ∈ targetPrefixList T n := (mem_targetPrefixList_iff T n v).mpr
        ⟨v.isLt, hv⟩
      have hlen_1 : (targetPrefixList T n).length = 1 := by rw [hpref_len, hT1]
      rcases List.mem_iff_getElem.mp hv_mem with ⟨k, hk, hkv⟩
      have hk0 : k = 0 := by omega
      subst hk0
      have hv_eq : y1fin = v := hkv
      intro hsap
      exact (isStrongArticulationPoint_iff.mp hsap).2 (by rw [← hv_eq]; exact hx2_SC1)
    have hlen_out : init₁.length ≤ init.length + 4 * n := by omega
    have hC4 : 2 * C * (n + es.length + 1) ≤ 4 * C * (n + es.length + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    refine ⟨by wram_simp; omega, init₁, hx2_valid, hx2_ge, hx2_le, h2t_out,
      hlen_out, by wram_simp [hx2_mem_len], fun j hj ↦ by wram_simp [hx2_mem_ed j hj],
      ?_, ?_⟩
    · intro a ha
      wram_simp
      rw [hx2_frame_lt a ha, hx1c_a2b a ha]
    · intro r hr16 hrC hrY0 hrY1 hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5
      wram_simp
      rw [hx2_regs r hr16 hrC hrY1 hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5]
      simp only [x1_call, Data.set_regs_of_ne hrY0, Data.write_regs, Data.set_regs_of_ne hrP]
      exact hx1_regs r hrI hrK hrP hr1 hr3

/-! ### `case3bCode`: Algorithm 2.1 lines 17–24 (`3 ≤ |T| < n`) -/

/-- One half of Case 3(b): copy `G` (`rev = false`) or `G^R` (`rev = true`) to `rWb`, compute two
independent spanning out-arborescences rooted at `w₀`, and append both trees (reversing their
edges when `rev = true`) into `rResBase`. -/
@[expose] def case3bHalfCode (sub : M2TCWordRAMSubroutines) (rev : Bool) : Code .standard 40 :=
  ram[
    ⟪copyInputToWbCode rev⟫;
    sWb ← rWb;
    ⟪sub.independentTrees.rename subEmbed⟫;
    rY1 ← sRet;
    ⟪appendEdgeListCode rev⟫;
    rY1 ← sRet2;
    ⟪appendEdgeListCode rev⟫
  ]

/-- Execute Case 3(b) of Algorithm 2.1 (lines 17–24, without the stray overwrite on line 22):
computes two independent spanning trees of `G(w₀)` and two independent spanning trees of `G^R(w₀)`
and appends all four trees (with reversed orientations for `G^R(w₀)`) into `rResBase`. -/
@[expose] def case3bCode (sub : M2TCWordRAMSubroutines) : Code .standard 40 :=
  ram[
    ⟪case3bHalfCode sub false⟫;
    ⟪case3bHalfCode sub true⟫
  ]

private theorem case3bHalfCode_spec {w n w₀ : ℕ} {C : ℕ} {W : ℕ → ℕ → ℕ}
    {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W) (hW : WorkspaceMono W)
    (rev : Bool) {es init : List (ℕ × ℕ)} {x : Data 40}
    (hw0_lt : w₀ < n) (hes : ValidEdges n es) (hes_init : ValidEdges n init)
    (hinit_len : init.length + 2 * (n - 1) ≤ 8 * n)
    (hreach : ∀ v : Fin n, ReflTransGen
      (edgesToDigraph n (if rev then es.map (fun e ↦ (e.2, e.1)) else es)).Adj
      ⟨w₀, hw0_lt⟩ v)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2) (h3 : x.regs cThree = 3)
    (hn : x.regs rN = n) (hm : x.regs rM = es.length)
    (hrb : x.regs rResBase = resBaseAddr n es.length)
    (hwb : x.regs rWb = workBaseAddr n es.length)
    (hw0 : x.regs rW0 = w₀)
    (hed : HoldsEdges (3 + n) es x.mem)
    (hlen_init : x.mem (resBaseAddr n es.length) = init.length)
    (hed_init : HoldsEdges (resBaseAddr n es.length + 1) init x.mem)
    (hfit : Fits w (workBaseAddr n es.length + 3 + n + 2 * es.length + W n es.length)) :
    ∃ (y : Data 40),
      ExecWithin w (case3bHalfCode sub rev) x y
        (C * (n + es.length + 1) + 14 * es.length + 208 * n ^ 2 + 46 * n + 19) ∧
      ∃ (init' es₁ es₂ : List (ℕ × ℕ)),
        ValidEdges n init' ∧ ValidEdges n es₁ ∧ ValidEdges n es₂ ∧
        AreIndependentSpanningTrees
          (edgesToDigraph n (if rev then es.map (fun e ↦ (e.2, e.1)) else es))
          ⟨w₀, hw0_lt⟩ (edgesToDigraph n es₁) (edgesToDigraph n es₂) ∧
        edgesToDigraph n init' = edgesToDigraph n init ⊔
          ((if rev then (edgesToDigraph n es₁).reverse else edgesToDigraph n es₁) ⊔
           (if rev then (edgesToDigraph n es₂).reverse else edgesToDigraph n es₂)) ∧
        init'.length ≤ init.length + 2 * (n - 1) ∧
        y.mem (resBaseAddr n es.length) = init'.length ∧
        HoldsEdges (resBaseAddr n es.length + 1) init' y.mem ∧
        (∀ a < resBaseAddr n es.length, y.mem a = x.mem a) ∧
        (∀ r : Fin 40, 16 ≤ r.val → r ≠ rCntT → r ≠ rY1 → r ≠ rI → r ≠ rJ →
          r ≠ rK → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 →
          y.regs r = x.regs r) := by
  let wfin : Fin n := ⟨w₀, hw0_lt⟩
  let esSrc := if rev then es.map (fun e ↦ (e.2, e.1)) else es
  have hesSrc_len : esSrc.length = es.length := by cases rev <;> simp [esSrc]
  have hvalid_esSrc : ValidEdges n esSrc := by
    cases rev
    · exact hes
    · exact validEdges_reverse hes
  have hdisj_wb : 3 + n + 2 * es.length ≤ workBaseAddr n es.length := by
    simp [workBaseAddr_eq]; omega
  have hfit_wb : Fits w (workBaseAddr n es.length + 3 + 2 * es.length) := hfit.of_le (by omega)
  have hfit_sub : Fits w (workBaseAddr n es.length + W n es.length) :=
    hfit.of_le ((Nat.add_le_add_left (hW le_rfl le_rfl) _).trans (by omega))
  refine WP.exists_execWithin (w := w) (c := case3bHalfCode sub rev) ?_
  unfold case3bHalfCode
  wram_call (copyInputToWbCode_spec (w := w) (n := n) (w₀ := w₀) (wb := workBaseAddr n es.length)
    rev h0 h1 h2 h3 hn hm hwb hw0 hed hdisj_wb hfit_wb)
    with x₁ ⟨hx1_0, hx1_1, hx1_2, hx1_ed, hx1_frame, hx1_regs⟩
  have hx1_regs' : x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧ x₁.regs cTwo = 2 ∧
      x₁.regs cThree = 3 ∧ x₁.regs rN = n ∧ x₁.regs rM = es.length ∧
      x₁.regs rResBase = resBaseAddr n es.length ∧ x₁.regs rWb = workBaseAddr n es.length ∧
      x₁.regs rW0 = w₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hx1_regs, h0, h1, h2, h3, hn, hm, hrb, hwb, hw0]
  wram_exec [hx1_regs'.2.2.2.2.2.2.2.1]
  let x1_sub := (x₁.set sWb (workBaseAddr n es.length)).comap subEmbed
  have hcall' : ∃ y, ExecWithin w sub.independentTrees x1_sub y (C * (n + esSrc.length + 1)) ∧
      ∃ es₁ es₂, workBaseAddr n es.length ≤ y.regs SubReg.ret ∧
        workBaseAddr n es.length ≤ y.regs SubReg.ret2 ∧
        ValidEdges n es₁ ∧ ValidEdges n es₂ ∧
        y.mem (y.regs SubReg.ret) = es₁.length ∧
        HoldsEdges (y.regs SubReg.ret + 1) es₁ y.mem ∧
        y.mem (y.regs SubReg.ret2) = es₂.length ∧
        HoldsEdges (y.regs SubReg.ret2 + 1) es₂ y.mem ∧
        y.regs SubReg.ret + 1 + 2 * es₁.length ≤ workBaseAddr n es.length + W n esSrc.length ∧
        y.regs SubReg.ret2 + 1 + 2 * es₂.length ≤ workBaseAddr n es.length + W n esSrc.length ∧
        AreIndependentSpanningTrees (edgesToDigraph n esSrc) wfin
          (edgesToDigraph n es₁) (edgesToDigraph n es₂) ∧
        ∀ a < workBaseAddr n es.length, y.mem a = x1_sub.mem a := by
    obtain ⟨y, es₁, es₂, he, hp⟩ := hsub.2.2.2.2 w (workBaseAddr n es.length) wfin esSrc x1_sub
      hvalid_esSrc hreach rfl (by simpa [x1_sub] using hx1_0)
      (by simpa [x1_sub] using hx1_1) (by simpa [x1_sub] using hx1_2)
      (fun j hj ↦ by simpa [x1_sub] using hx1_ed j hj) (by simpa [hesSrc_len] using hfit_sub)
    exact ⟨y, he, es₁, es₂, hp⟩
  wram_call hcall' renamed subEmbed_injective with x₂
    ⟨⟨es₁, es₂, hx2_wb1, hx2_wb2, hvalid_1, hvalid_2, hx2_len1, hx2_ed1, hx2_len2, hx2_ed2,
      hx2_end1, hx2_end2, hind, hx2_mem⟩, hx2_regs⟩
  have hlen_1 : es₁.length = n - 1 := by
    rw [← arcCount_edgesToDigraph hvalid_1,
      arcCount_of_isOutArborescence (areIndependentSpanningTrees_iff.mp hind).2.2.1]
    simp [Fintype.card_fin]
  have hlen_2 : es₂.length = n - 1 := by
    rw [← arcCount_edgesToDigraph hvalid_2,
      arcCount_of_isOutArborescence (areIndependentSpanningTrees_iff.mp hind).2.2.2.1]
    simp [Fintype.card_fin]
  have hx2_regs' : ∀ r : Fin 40, 16 ≤ r.val → x₂.regs r = x₁.regs r := fun r hr ↦ by
    have hne_s : ∀ j : Fin 16, subEmbed j ≠ r := fun j ↦ subEmbed_ne_of_le hr
    have hne_wb : sWb ≠ r := hne_s SubReg.wb
    simpa [hne_wb.symm] using hx2_regs r hne_s
  have hx2_frame : ∀ a < workBaseAddr n es.length, x₂.mem a = x.mem a := fun a ha ↦ by
    have ha' : ¬(workBaseAddr n es.length ≤ a ∧ a < workBaseAddr n es.length + 3 + 2 * es.length) :=
      by omega
    have hm := hx2_mem a ha
    simpa [x1_sub] using hm.trans (hx1_frame a ha')
  let t1Addr := x₂.regs sRet
  let t2Addr := x₂.regs sRet2
  have hx2_sret : x₂.regs sRet = t1Addr := rfl
  wram_exec [hx2_sret]
  have ht2_wb : workBaseAddr n es.length ≤ t2Addr := hx2_wb2
  have hdisj_t1 : resBaseAddr n es.length + 1 + 2 * (init.length + es₁.length) ≤ t1Addr := by
    have : resBaseAddr n es.length + 1 + 2 * (init.length + es₁.length) ≤
        workBaseAddr n es.length := by
      simp only [resBaseAddr_eq, workBaseAddr_eq]; omega
    exact this.trans hx2_wb1
  have ht1_end : t1Addr + 2 * es₁.length ≤ workBaseAddr n es.length + W n esSrc.length := by
    have h := hx2_end1; change t1Addr + 1 + 2 * es₁.length ≤ _ at h; omega
  have hfit_t1 : Fits w (t1Addr + 2 * es₁.length) :=
    hfit.of_le (ht1_end.trans (by rw [hesSrc_len]; omega))
  have hfit_res1 : Fits w (resBaseAddr n es.length + 2 + 2 * (init.length + es₁.length)) :=
    hfit.of_le (by simp only [resBaseAddr_eq, workBaseAddr_eq]; omega)
  have hx2'_len_init : (x₂.set rY1 t1Addr).mem (resBaseAddr n es.length) = init.length := by
    rw [Data.set_mem, hx2_frame _ (by simp [resBaseAddr_eq, workBaseAddr_eq]; omega)]
    exact hlen_init
  have hx2'_ed_init : HoldsEdges (resBaseAddr n es.length + 1) init (x₂.set rY1 t1Addr).mem :=
    fun j hj ↦ by
      have ha1 : resBaseAddr n es.length + 1 + 2 * j < workBaseAddr n es.length := by
        simp only [resBaseAddr_eq, workBaseAddr_eq]; omega
      have ha2 : resBaseAddr n es.length + 1 + 2 * j + 1 < workBaseAddr n es.length := by
        simp only [resBaseAddr_eq, workBaseAddr_eq]; omega
      simp only [Data.set_mem, hx2_frame _ ha1, hx2_frame _ ha2]
      exact hed_init j hj
  have hx2'_0 : (x₂.set rY1 t1Addr).regs cZero = 0 := by
    rw [Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide), hx1_regs'.1]
  have hx2'_1 : (x₂.set rY1 t1Addr).regs cOne = 1 := by
    rw [Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide), hx1_regs'.2.1]
  have hx2'_rb : (x₂.set rY1 t1Addr).regs rResBase = resBaseAddr n es.length := by
    rw [Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide), hx1_regs'.2.2.2.2.2.2.1]
  have hx2'_y1 : (x₂.set rY1 t1Addr).regs rY1 = t1Addr := Data.set_regs_self _ _ _
  have happ1 := appendEdgeListCode_spec (w := w) (resBase := resBaseAddr n es.length)
    (srcBase := t1Addr) rev (src := es₁) (init := init) (x := x₂.set rY1 t1Addr)
    hx2'_0 hx2'_1 hx2'_rb hx2'_y1 hx2_len1 hx2_ed1 hx2'_len_init hx2'_ed_init
    hdisj_t1 hfit_t1 hfit_res1
  wram_call happ1 with x₃ ⟨hx3_len, hx3_ed, hx3_frame, hx3_regs⟩
  let init₁ := appendEdges rev es₁ init
  have hvalid_init1 : ValidEdges n init₁ := validEdges_appendEdges rev hvalid_1.1 hes_init
  have hlen_init1 : init₁.length ≤ init.length + (n - 1) := by
    simpa [init₁, hlen_1] using length_appendEdges_le rev es₁ init
  have hx3_sret2 : x₃.regs sRet2 = t2Addr := by
    rw [hx3_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), Data.set_regs_of_ne (by decide)]
  wram_exec [hx3_sret2]
  have hdisj_t2 : resBaseAddr n es.length + 1 + 2 * (init₁.length + es₂.length) ≤ t2Addr := by
    have : resBaseAddr n es.length + 1 + 2 * (init₁.length + es₂.length) ≤
        workBaseAddr n es.length := by
      simp only [resBaseAddr_eq, workBaseAddr_eq]; omega
    exact this.trans hx2_wb2
  have ht2_end : t2Addr + 2 * es₂.length ≤ workBaseAddr n es.length + W n esSrc.length := by
    have h := hx2_end2; change t2Addr + 1 + 2 * es₂.length ≤ _ at h; omega
  have hfit_t2 : Fits w (t2Addr + 2 * es₂.length) :=
    hfit.of_le (ht2_end.trans (by rw [hesSrc_len]; omega))
  have hfit_res2 : Fits w (resBaseAddr n es.length + 2 + 2 * (init₁.length + es₂.length)) :=
    hfit.of_le (by simp only [resBaseAddr_eq, workBaseAddr_eq]; omega)
  have hx3_t2_not : ¬(resBaseAddr n es.length ≤ t2Addr ∧
      t2Addr < resBaseAddr n es.length + 1 + 2 * (init.length + es₁.length)) := by
    have : resBaseAddr n es.length + 1 + 2 * (init.length + es₁.length) ≤
        workBaseAddr n es.length := by
      simp only [resBaseAddr_eq, workBaseAddr_eq]; omega
    omega
  have hx3_len2 : (x₃.set rY1 t2Addr).mem t2Addr = es₂.length := by
    rw [Data.set_mem, hx3_frame _ hx3_t2_not]
    exact hx2_len2
  have hx3_ed2 : HoldsEdges (t2Addr + 1) es₂ (x₃.set rY1 t2Addr).mem := fun j hj ↦ by
    have hb : resBaseAddr n es.length + 1 + 2 * (init.length + es₁.length) ≤
        workBaseAddr n es.length := by
      simp only [resBaseAddr_eq, workBaseAddr_eq]; omega
    have h1n : ¬(resBaseAddr n es.length ≤ t2Addr + 1 + 2 * j ∧
        t2Addr + 1 + 2 * j < resBaseAddr n es.length + 1 + 2 * (init.length + es₁.length)) := by
      omega
    have h2n : ¬(resBaseAddr n es.length ≤ t2Addr + 1 + 2 * j + 1 ∧
        t2Addr + 1 + 2 * j + 1 < resBaseAddr n es.length + 1 + 2 * (init.length + es₁.length)) := by
      omega
    simp only [Data.set_mem, hx3_frame _ h1n, hx3_frame _ h2n]
    exact hx2_ed2 j hj
  have hx3'_0 : (x₃.set rY1 t2Addr).regs cZero = 0 := by
    rw [Data.set_regs_of_ne (by decide),
      hx3_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hx2'_0]
  have hx3'_1 : (x₃.set rY1 t2Addr).regs cOne = 1 := by
    rw [Data.set_regs_of_ne (by decide),
      hx3_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hx2'_1]
  have hx3'_rb : (x₃.set rY1 t2Addr).regs rResBase = resBaseAddr n es.length := by
    rw [Data.set_regs_of_ne (by decide),
      hx3_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), hx2'_rb]
  have hx3'_y1 : (x₃.set rY1 t2Addr).regs rY1 = t2Addr := Data.set_regs_self _ _ _
  have happ2 := appendEdgeListCode_spec (w := w) (resBase := resBaseAddr n es.length)
    (srcBase := t2Addr) rev (src := es₂) (init := init₁) (x := x₃.set rY1 t2Addr)
    hx3'_0 hx3'_1 hx3'_rb hx3'_y1 hx3_len2 hx3_ed2 (by simpa using hx3_len)
    (fun j hj ↦ by simpa using hx3_ed j hj) hdisj_t2 hfit_t2 hfit_res2
  wram_call happ2 with x₄ ⟨hx4_len, hx4_ed, hx4_frame, hx4_regs⟩
  let init₂ := appendEdges rev es₂ init₁
  have hvalid_init2 : ValidEdges n init₂ := validEdges_appendEdges rev hvalid_2.1 hvalid_init1
  have hlen_init2 : init₂.length ≤ init.length + 2 * (n - 1) := by
    have h : init₂.length ≤ init₁.length + (n - 1) := by
      simpa [init₂, hlen_2] using length_appendEdges_le rev es₂ init₁
    omega
  have hed_eq : edgesToDigraph n init₂ = edgesToDigraph n init ⊔
      ((if rev then (edgesToDigraph n es₁).reverse else edgesToDigraph n es₁) ⊔
       (if rev then (edgesToDigraph n es₂).reverse else edgesToDigraph n es₂)) := by
    simp only [init₂, init₁, edgesToDigraph_appendEdges]
    rw [sup_assoc]
  refine ⟨by
      have hmul1 : es₁.length * (13 * (init.length + es₁.length) + 23) ≤
          104 * n ^ 2 + 23 * n :=
        mul_append_cost_le (by omega) (by omega)
      have hmul2 : es₂.length * (13 * (init₁.length + es₂.length) + 23) ≤
          104 * n ^ 2 + 23 * n :=
        mul_append_cost_le (by omega) (by omega)
      rw [hesSrc_len]; omega,
    init₂, es₁, es₂, hvalid_init2, hvalid_1, hvalid_2, hind, hed_eq, hlen_init2,
    hx4_len, hx4_ed, ?_, ?_⟩
  · intro a ha
    have hnot2 : ¬(resBaseAddr n es.length ≤ a ∧
        a < resBaseAddr n es.length + 1 + 2 * (init₁.length + es₂.length)) := by omega
    have hnot1 : ¬(resBaseAddr n es.length ≤ a ∧
        a < resBaseAddr n es.length + 1 + 2 * (init.length + es₁.length)) := by omega
    have ha_wb : a < workBaseAddr n es.length :=
      ha.trans_le (by simp [resBaseAddr_eq, workBaseAddr_eq]; omega)
    rw [hx4_frame a hnot2, Data.set_mem, hx3_frame a hnot1, Data.set_mem, hx2_frame a ha_wb]
  · intro r hr16 hrC hrY1 hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5
    rw [hx4_regs r hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5, Data.set_regs_of_ne hrY1,
      hx3_regs r hrC hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5, Data.set_regs_of_ne hrY1,
      hx2_regs' r hr16, hx1_regs r hrI hrP hr1 hr2 hr3 hr4]

theorem case3bCode_spec {w n w₀ : ℕ} {C : ℕ} {W : ℕ → ℕ → ℕ}
    {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W) (hW : WorkspaceMono W)
    {T : Fin n → Bool} {es init : List (ℕ × ℕ)} {x : Data 40}
    (hw0_lt : w₀ < n) (hw0_T : T ⟨w₀, hw0_lt⟩ = false)
    (hes : ValidEdges n es) (hes_init : ValidEdges n init)
    (hinit_le : edgesToDigraph n init ≤ edgesToDigraph n es)
    (hinit_2e : IsTwoEdgeConnected (edgesToDigraph n init))
    (hinit_len : init.length ≤ 4 * n)
    (h2t : IsTwoTConnected (edgesToDigraph n es) (targetSet T))
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2) (h3 : x.regs cThree = 3)
    (hn : x.regs rN = n) (hm : x.regs rM = es.length)
    (hrb : x.regs rResBase = resBaseAddr n es.length)
    (hwb : x.regs rWb = workBaseAddr n es.length)
    (hw0 : x.regs rW0 = w₀)
    (hed : HoldsEdges (3 + n) es x.mem)
    (hlen_init : x.mem (resBaseAddr n es.length) = init.length)
    (hed_init : HoldsEdges (resBaseAddr n es.length + 1) init x.mem)
    (hfit : Fits w (workBaseAddr n es.length + 3 + n + 2 * es.length + W n es.length)) :
    ∃ (y : Data 40) (init' : List (ℕ × ℕ)),
      ExecWithin w (case3bCode sub) x y
        (2 * C * (n + es.length + 1) + 28 * es.length + 416 * n ^ 2 + 92 * n + 38) ∧
      ValidEdges n init' ∧
      edgesToDigraph n init ≤ edgesToDigraph n init' ∧
      edgesToDigraph n init' ≤ edgesToDigraph n es ∧
      IsTwoTConnected (edgesToDigraph n init') (targetSet T) ∧
      init'.length ≤ init.length + 4 * n ∧
      y.mem (resBaseAddr n es.length) = init'.length ∧
      HoldsEdges (resBaseAddr n es.length + 1) init' y.mem ∧
      (∀ a < resBaseAddr n es.length, y.mem a = x.mem a) ∧
      (∀ r : Fin 40, 16 ≤ r.val → r ≠ rCntT → r ≠ rY1 → r ≠ rI → r ≠ rJ →
        r ≠ rK → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 →
        y.regs r = x.regs r) := by
  suffices h : ∃ y : Data 40,
      ExecWithin w (case3bCode sub) x y
        (2 * C * (n + es.length + 1) + 28 * es.length + 416 * n ^ 2 + 92 * n + 38) ∧
      ∃ init' : List (ℕ × ℕ),
        ValidEdges n init' ∧
        edgesToDigraph n init ≤ edgesToDigraph n init' ∧
        edgesToDigraph n init' ≤ edgesToDigraph n es ∧
        IsTwoTConnected (edgesToDigraph n init') (targetSet T) ∧
        init'.length ≤ init.length + 4 * n ∧
        y.mem (resBaseAddr n es.length) = init'.length ∧
        HoldsEdges (resBaseAddr n es.length + 1) init' y.mem ∧
        (∀ a < resBaseAddr n es.length, y.mem a = x.mem a) ∧
        (∀ r : Fin 40, 16 ≤ r.val → r ≠ rCntT → r ≠ rY1 → r ≠ rI → r ≠ rJ →
          r ≠ rK → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 →
          y.regs r = x.regs r) by
    obtain ⟨y, hy, init', hrest⟩ := h
    exact ⟨y, init', hy, hrest⟩
  let wfin : Fin n := ⟨w₀, hw0_lt⟩
  have hSC_G : IsStronglyConnected (edgesToDigraph n es) :=
    (isTwoEdgeConnected_iff.mp (isTwoTConnected_iff.mp h2t).1).1
  have hreach1 : ∀ v : Fin n,
      ReflTransGen (edgesToDigraph n (if false then es.map (fun e ↦ (e.2, e.1)) else es)).Adj
        wfin v := fun v ↦ by
    simpa using isStronglyConnected_iff.mp hSC_G wfin v
  have hreach2 : ∀ v : Fin n,
      ReflTransGen (edgesToDigraph n (if true then es.map (fun e ↦ (e.2, e.1)) else es)).Adj
        wfin v := fun v ↦ by
    simp only [↓reduceIte, ← edgesToDigraph_reverse es]
    exact isStronglyConnected_iff.mp hSC_G.reverse wfin v
  refine WP.exists_execWithin (w := w) (c := case3bCode sub) ?_
  unfold case3bCode
  wram_call (case3bHalfCode_spec hsub hW false hw0_lt hes hes_init (by omega) hreach1
    h0 h1 h2 h3 hn hm hrb hwb hw0 hed hlen_init hed_init hfit)
    with x₁ ⟨init₁, es₁, es₂, hv1, hve1, hve2, hind1, hed1, hlen1, hx1_len, hx1_ed, hx1_frame,
      hx1_regs⟩
  have hx1_regs' : x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧ x₁.regs cTwo = 2 ∧
      x₁.regs cThree = 3 ∧ x₁.regs rN = n ∧ x₁.regs rM = es.length ∧
      x₁.regs rResBase = resBaseAddr n es.length ∧ x₁.regs rWb = workBaseAddr n es.length ∧
      x₁.regs rW0 = w₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hx1_regs, h0, h1, h2, h3, hn, hm, hrb, hwb, hw0]
  have hx1_ed_es : HoldsEdges (3 + n) es x₁.mem := fun j hj ↦ by
    have h1' : 3 + n + 2 * j < resBaseAddr n es.length := by simp [resBaseAddr_eq]; omega
    have h2' : 3 + n + 2 * j + 1 < resBaseAddr n es.length := by simp [resBaseAddr_eq]; omega
    rw [hx1_frame _ h1', hx1_frame _ h2']
    exact hed j hj
  wram_call (case3bHalfCode_spec hsub hW true hw0_lt hes hv1 (by omega) hreach2
    hx1_regs'.1 hx1_regs'.2.1 hx1_regs'.2.2.1 hx1_regs'.2.2.2.1 hx1_regs'.2.2.2.2.1
    hx1_regs'.2.2.2.2.2.1 hx1_regs'.2.2.2.2.2.2.1 hx1_regs'.2.2.2.2.2.2.2.1
    hx1_regs'.2.2.2.2.2.2.2.2 hx1_ed_es hx1_len hx1_ed hfit)
    with y ⟨init₂, es₁R, es₂R, hv2, _, _, hind2, hed2, hlen2, hy_len, hy_ed, hy_frame, hy_regs⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hind1 hed1
  simp only [↓reduceIte] at hind2 hed2
  have hle_init_1 : edgesToDigraph n init ≤ edgesToDigraph n init₁ := by
    rw [hed1]; exact le_sup_left
  have hle_1_2 : edgesToDigraph n init₁ ≤ edgesToDigraph n init₂ := by
    rw [hed2]; exact le_sup_left
  have hle_init_2 : edgesToDigraph n init ≤ edgesToDigraph n init₂ := hle_init_1.trans hle_1_2
  have h1_le_G : edgesToDigraph n init₁ ≤ edgesToDigraph n es := by
    rw [hed1]
    exact sup_le hinit_le (sup_le (areIndependentSpanningTrees_iff.mp hind1).1
      (areIndependentSpanningTrees_iff.mp hind1).2.1)
  have hind2' : AreIndependentSpanningTrees (edgesToDigraph n es).reverse wfin
      (edgesToDigraph n es₁R) (edgesToDigraph n es₂R) := by
    rwa [← edgesToDigraph_reverse es] at hind2
  have h1R_le_G : (edgesToDigraph n es₁R).reverse ≤ edgesToDigraph n es := fun u v huv ↦
    (areIndependentSpanningTrees_iff.mp hind2').1 huv
  have h2R_le_G : (edgesToDigraph n es₂R).reverse ≤ edgesToDigraph n es := fun u v huv ↦
    (areIndependentSpanningTrees_iff.mp hind2').2.1 huv
  have h2_le_G : edgesToDigraph n init₂ ≤ edgesToDigraph n es := by
    rw [hed2]
    exact sup_le h1_le_G (sup_le h1R_le_G h2R_le_G)
  have hT12_le_2 : edgesToDigraph n es₁ ⊔ edgesToDigraph n es₂ ≤ edgesToDigraph n init₂ := by
    refine le_trans ?_ hle_1_2
    rw [hed1]
    exact le_sup_right
  have hT12R_le_2R : edgesToDigraph n es₁R ⊔ edgesToDigraph n es₂R ≤
      (edgesToDigraph n init₂).reverse := by
    have hsubR : (edgesToDigraph n es₁R).reverse ⊔ (edgesToDigraph n es₂R).reverse ≤
        edgesToDigraph n init₂ := by
      rw [hed2]; exact le_sup_right
    intro u v huv
    exact hsubR huv
  have h2_2e : IsTwoEdgeConnected (edgesToDigraph n init₂) := hinit_2e.mono hle_init_2
  have h2t_out : IsTwoTConnected (edgesToDigraph n init₂) (targetSet T) := by
    refine isTwoTConnected_iff.mpr ⟨h2_2e, fun v hv ↦ ?_⟩
    have hvw : v ≠ wfin := by
      intro heq
      rw [heq] at hv
      change T wfin = true at hv
      rw [hw0_T] at hv
      exact Bool.false_ne_true hv
    rw [isStrongArticulationPoint_iff_isNontrivialDominator_or_reverse
        (isTwoEdgeConnected_iff.mp h2_2e).1 hvw,
      isNontrivialDominator_iff_of_independentSpanningTrees hind1 hT12_le_2 h2_le_G,
      isNontrivialDominator_iff_of_independentSpanningTrees hind2' hT12R_le_2R
        (fun u v huv ↦ h2_le_G huv),
      ← isStrongArticulationPoint_iff_isNontrivialDominator_or_reverse hSC_G hvw]
    exact (isTwoTConnected_iff.mp h2t).2 v hv
  have hmulC : 2 * C * (n + es.length + 1) =
      C * (n + es.length + 1) + C * (n + es.length + 1) := by ring
  refine ⟨by omega, init₂, hv2, hle_init_2, h2_le_G, h2t_out, by omega, hy_len, hy_ed,
    fun a ha ↦ (hy_frame a ha).trans (hx1_frame a ha),
    fun r hr16 hrC hrY1 hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5 ↦
      (hy_regs r hr16 hrC hrY1 hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5).trans
        (hx1_regs r hr16 hrC hrY1 hrI hrJ hrK hrP hr1 hr2 hr3 hr4 hr5)⟩

end CasesCode

end

end Papers.arxiv_2409_19773
