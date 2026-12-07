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

public import Papers.arxiv_2409_19773.WordRAMCases
public import Papers.arxiv_2409_19773.WordRAMPrune
import Papers.arxiv_2409_19773.MinimalBounds
import Papers.arxiv_2409_19773.WordRAMAppend
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Word-RAM Formalizations of Algorithm 2.1, Lemma 3.1, and Algorithm 4.1

This module constructs concrete computable `Cslib.WordRAM` standard-basis programs
(`Program .standard 40`) for the three algorithms of `arXiv:2409.19773` (Algorithm 2.1, Lemma 3.1,
and Algorithm 4.1), charging 100% of executed Word-RAM instructions (including input initialization,
boolean array scanning, edge copying, deduplication, greedy pruning loops, subroutine setup/calls,
output formatting, and `halt`).

## Main definitions and theorems

* `Papers.arxiv_2409_19773.algo1CoreCode`, `algo1WordRAMCode`, `algo1WordRAMProgram`:
  concrete Word-RAM implementation of repaired Algorithm 2.1 (`main.tex:288-324`).
* `Papers.arxiv_2409_19773.algo1WordRAM_execWithin_spec`,
  `algo1WordRAM_executesList_quadratic`, `algo1WordRAM_four_approximation`:
  **Theorem 2.4 (`main.tex:358-360`)** and **Theorem 2.3** on `Cslib.WordRAM`: `O((C + 1) * m^2)`
  total Word-RAM instructions and `≤ 8n` edges (`4`-approximation).
* `Papers.arxiv_2409_19773.minimalTwoTWordRAMCode`, `minimalTwoTWordRAMProgram`,
  `minimalTwoTWordRAM_executesList_quadratic`, `minimalTwoTWordRAM_approx_of_edge_bound`:
  **Lemma 3.1 (`main.tex:369-374`)** on `Cslib.WordRAM`: `O((C + 1) * m^2)` total Word-RAM
  instructions and `(r / 2)`-approximation under an `r * n` minimal-edge bound.
* `Papers.arxiv_2409_19773.algo2WordRAMCode`, `algo2WordRAMProgram`,
  `algo2_pruning_execWithin_n_nm`, `algo2WordRAM_execWithin_spec`,
  `algo2WordRAM_executesList_quadratic`, `algo2WordRAM_four_approximation`:
  **Algorithm 4.1 & Theorem 4.2 (`main.tex:382-401`)** on `Cslib.WordRAM`:
  `O((C + 1) * n * (n + m))` instructions for lines 2–5 and `O((C + 1) * m^2)` total instructions
  overall.
-/

open Cslib.WordRAM Relation Set TauCeti

namespace Papers.arxiv_2409_19773

public section

section AlgoCode

open MainReg

/-! ### `copyInputToWbNoRootCode`: input copy for `minTwoVertex` (`wb + 2`) -/

/-- Copy `(n, m, edges)` from input memory `3 + n` into `rWb` (without a root slot) for
`sub.minTwoVertex`. Takes `14 * m + 7` instructions. -/
@[expose] def copyInputToWbNoRootCode : Code .standard 40 :=
  ram[
    *rWb ← rN;
    rPtr ← rWb + cOne;
    *rPtr ← rM;
    rI ← cZero;
    while rI < rM do [
      rPtr ← rI + rI;
      rTmp3 ← rPtr + cThree;
      rTmp3 ← rTmp3 + rN;
      rTmp1 ← *rTmp3;
      rTmp3 ← rTmp3 + cOne;
      rTmp2 ← *rTmp3;
      rTmp4 ← rPtr + cTwo;
      rTmp4 ← rWb + rTmp4;
      *rTmp4 ← rTmp1;
      rTmp4 ← rTmp4 + cOne;
      *rTmp4 ← rTmp2;
      rI ← rI + cOne
    ]
  ]

theorem copyInputToWbNoRootCode_spec {w n wb : ℕ} {es : List (ℕ × ℕ)} {x : Data 40}
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2) (h3 : x.regs cThree = 3)
    (hn : x.regs rN = n) (hm : x.regs rM = es.length) (hwb : x.regs rWb = wb)
    (hed : HoldsEdges (3 + n) es x.mem)
    (hdisj : 3 + n + 2 * es.length ≤ wb)
    (hfit : Fits w (wb + 2 + 2 * es.length)) :
    ∃ y, ExecWithin w copyInputToWbNoRootCode x y (14 * es.length + 7) ∧
      y.mem wb = n ∧ y.mem (wb + 1) = es.length ∧ HoldsEdges (wb + 2) es y.mem ∧
      (∀ a, ¬(wb ≤ a ∧ a < wb + 2 + 2 * es.length) → y.mem a = x.mem a) ∧
      (∀ r, r ≠ rI → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 →
        y.regs r = x.regs r) := by
  have hfit_wb1 : Fits w (wb + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin (w := w) (c := copyInputToWbNoRootCode) ?_
  unfold copyInputToWbNoRootCode
  wram_exec [h0, h1, hn, hm, hwb]
  let body : Code .standard 40 :=
    ram[
      rPtr ← rI + rI;
      rTmp3 ← rPtr + cThree;
      rTmp3 ← rTmp3 + rN;
      rTmp1 ← *rTmp3;
      rTmp3 ← rTmp3 + cOne;
      rTmp2 ← *rTmp3;
      rTmp4 ← rPtr + cTwo;
      rTmp4 ← rWb + rTmp4;
      *rTmp4 ← rTmp1;
      rTmp4 ← rTmp4 + cOne;
      *rTmp4 ← rTmp2;
      rI ← rI + cOne
    ]
  let P (j : ℕ) (z : Data 40) : Prop :=
    z.regs cZero = 0 ∧ z.regs cOne = 1 ∧ z.regs cTwo = 2 ∧ z.regs cThree = 3 ∧
    z.regs rN = n ∧ z.regs rM = es.length ∧ z.regs rWb = wb ∧
    z.mem wb = n ∧ z.mem (wb + 1) = es.length ∧
    HoldsEdges (wb + 2) (es.take j) z.mem ∧
    (∀ a, ¬(wb ≤ a ∧ a < wb + 2 + 2 * j) → z.mem a = x.mem a) ∧
    (∀ r, r ≠ rI → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 →
      z.regs r = x.regs r)
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := es.length) (T := 12)
    (index := rI) (limit := rM) (body := body) P
    (x := (((x.write wb n).set rPtr (wb + 1)).write (wb + 1) es.length).set rI 0)
    (fun z hz ↦ hz.2.2.2.2.2.1)
    (fun z hz hlt ↦ by
      rcases hz with ⟨hz0, hz1, hz2, hz3, hzn, hzm, hzwb, hzm0, hzm1, hzed, hframe, hregs⟩
      set j := z.regs rI
      have hj_eq : z.regs rI = j := rfl
      have hj_lt : j < es.length := hlt
      have hfit_jj : Fits w (j + j) := hfit.of_le (by omega)
      have hfit_jj3 : Fits w (j + j + 3) := hfit.of_le (by omega)
      have hfit_s1 : Fits w (j + j + 3 + n) := hfit.of_le (by omega)
      have hfit_s2 : Fits w (j + j + 3 + n + 1) := hfit.of_le (by omega)
      have hfit_jj2 : Fits w (j + j + 2) := hfit.of_le (by omega)
      have hfit_d1 : Fits w (wb + (j + j + 2)) := hfit.of_le (by omega)
      have hfit_d2 : Fits w (wb + (j + j + 2) + 1) := hfit.of_le (by omega)
      have hfit_j1 : Fits w (j + 1) := hfit.of_le (by omega)
      obtain ⟨hs1, hs2⟩ := hed j hj_lt
      have hnots1 : ¬(wb ≤ j + j + 3 + n ∧ j + j + 3 + n < wb + 2 + 2 * j) := by omega
      have hnots2 : ¬(wb ≤ j + j + 3 + n + 1 ∧ j + j + 3 + n + 1 < wb + 2 + 2 * j) := by omega
      have hs1' : z.mem (j + j + 3 + n) = es[j].1 := by
        rw [hframe _ hnots1, show j + j + 3 + n = 3 + n + 2 * j by omega]; exact hs1
      have hs2' : z.mem (j + j + 3 + n + 1) = es[j].2 := by
        rw [hframe _ hnots2, show j + j + 3 + n + 1 = 3 + n + 2 * j + 1 by omega]; exact hs2
      have htake_len : (es.take j).length = j := List.length_take_of_le hj_lt.le
      refine WP.exists_execWithin (w := w) (c := body) ?_
      dsimp only [body]
      wram_exec [hz1, hz2, hz3, hzn, hzwb, hj_eq, hs1', hs2']
      refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2], by wram_simp [hz3],
        by wram_simp [hzn], by wram_simp [hzm], by wram_simp [hzwb], by wram_simp [hzm0],
        by wram_simp [hzm1], ?_, ?_, ?_⟩, by wram_simp⟩
      · intro k hk
        have hk' : k < j + 1 := by
          simpa [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hj_lt)] using hk
        simp only [List.getElem_take]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hklt | rfl
        · obtain ⟨hk1, hk2⟩ := hzed k (by omega)
          simp only [List.getElem_take] at hk1 hk2
          have hne1 : wb + 2 + 2 * k ≠ wb + (j + j + 2) := by omega
          have hne2 : wb + 2 + 2 * k ≠ wb + (j + j + 2) + 1 := by omega
          have hne3 : wb + 2 + 2 * k + 1 ≠ wb + (j + j + 2) := by omega
          have hne4 : wb + 2 + 2 * k + 1 ≠ wb + (j + j + 2) + 1 := by omega
          wram_simp
          exact ⟨hk1, hk2⟩
        · have heq1 : wb + 2 + 2 * j = wb + (j + j + 2) := by omega
          have heq2 : wb + 2 + 2 * j + 1 = wb + (j + j + 2) + 1 := by omega
          have hne1 : wb + (j + j + 2) ≠ wb + (j + j + 2) + 1 := by omega
          wram_simp [heq1, heq2, hne1]
      · intro a ha
        have ha1 : a ≠ wb + (j + j + 2) := by omega
        have ha2 : a ≠ wb + (j + j + 2) + 1 := by omega
        wram_simp
        exact hframe a (by omega)
      · intro r hrI hrP hr1 hr2 hr3 hr4
        wram_simp [hregs r hrI hrP hr1 hr2 hr3 hr4])
    (by wram_simp; omega)
    ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h2], by wram_simp [h3],
      by wram_simp [hn], by wram_simp [hm], by wram_simp [hwb],
      by have hwb_ne : wb ≠ wb + 1 := by omega
         simp only [Data.set_mem, Data.write_mem, Function.update_of_ne hwb_ne,
           Function.update_self],
      by simp only [Data.set_mem, Data.write_mem, Function.update_self],
      fun k hk ↦ by simp at hk,
      fun a ha ↦ by
        have ha0 : a ≠ wb := by omega
        have ha1 : a ≠ wb + 1 := by omega
        wram_simp,
      fun r hrI hrP _ _ _ _ ↦ by wram_simp⟩
  refine WP.of_spec hloop ?_
  rintro y ⟨⟨-, -, -, -, -, -, -, hym0, hym1, hyed, hframe, hregs⟩, _⟩
  rw [List.take_length] at hyed
  refine ⟨by wram_simp; omega, hym0, hym1, hyed, hframe, fun r hrI hrP hr1 hr2 hr3 hr4 ↦ ?_⟩
  rw [hregs r hrI hrP hr1 hr2 hr3 hr4]

/-! ### Top-level Word-RAM programs for Algorithm 2.1, Lemma 3.1, and Algorithm 4.1 -/

/-- Core computation of repaired Algorithm 2.1 leaving `es_α` in the result buffer at
`rResBase` (`mem[rResBase] = es_α.length`, edges at `rResBase + 1..`), ready either for output
copying (`algo1WordRAMCode`) or greedy $2$-$T$-pruning (`algo2WordRAMCode`). -/
@[expose] def algo1CoreCode (sub : M2TCWordRAMSubroutines) : Code .standard 40 :=
  ram[
    if rCntT = cZero then [
      ⟪pruneTwoEdgeCode sub⟫
    ] else [
      if rCntT = rN then [
        if rN < cThree then [
          ⟪pruneTwoEdgeCode sub⟫
        ] else [
          ⟪copyInputToWbNoRootCode⟫;
          sWb ← rWb;
          ⟪sub.minTwoVertex.rename subEmbed⟫;
          rY1 ← sRet;
          ⟪copyEdgeListToResCode⟫
        ]
      ] else [
        ⟪pruneTwoEdgeCode sub⟫;
        rTmp1 ← cZero;
        if rCntT = cOne then [ rTmp1 ← cOne ] else [ rTmp3 ← cZero ];
        if rCntT = cTwo then [ rTmp1 ← cOne ] else [ rTmp3 ← cZero ];
        if rTmp1 = cOne then [
          ⟪case3aCode sub⟫
        ] else [
          ⟪case3bCode sub⟫
        ]
      ]
    ]
  ]

/-- Concrete standard-basis Word-RAM code for repaired **Algorithm 2.1**. -/
@[expose] def algo1WordRAMCode (sub : M2TCWordRAMSubroutines) : Code .standard 40 :=
  ram[
    ⟪setupAlgoCode⟫;
    ⟪algo1CoreCode sub⟫;
    ⟪copyResToOutCode⟫
  ]

/-- Concrete computable Word-RAM program for repaired **Algorithm 2.1**, returning `encodeEdgeList`
at address `regs rOutBase`. -/
@[expose] def algo1WordRAMProgram (sub : M2TCWordRAMSubroutines) : Program .standard 40 :=
  (algo1WordRAMCode sub).program rOutBase

/-- Concrete standard-basis Word-RAM code for **Lemma 3.1** (`minimalTwoT`). -/
@[expose] def minimalTwoTWordRAMCode (sub : M2TCWordRAMSubroutines) : Code .standard 40 :=
  ram[
    ⟪setupAlgoCode⟫;
    ⟪minimalTwoTLoopCode sub⟫
  ]

/-- Concrete computable Word-RAM program for **Lemma 3.1**, returning `encodeEdgeList` at address
`regs rOutBase`. -/
@[expose] def minimalTwoTWordRAMProgram (sub : M2TCWordRAMSubroutines) : Program .standard 40 :=
  (minimalTwoTWordRAMCode sub).program rOutBase

/-- Concrete standard-basis Word-RAM code for **Algorithm 4.1** (`algo2`). -/
@[expose] def algo2WordRAMCode (sub : M2TCWordRAMSubroutines) : Code .standard 40 :=
  ram[
    ⟪setupAlgoCode⟫;
    ⟪algo1CoreCode sub⟫;
    ⟪pruneTwoTOnResCode sub⟫
  ]

/-- Concrete computable Word-RAM program for **Algorithm 4.1**, returning `encodeEdgeList` at
address `regs rOutBase`. -/
@[expose] def algo2WordRAMProgram (sub : M2TCWordRAMSubroutines) : Program .standard 40 :=
  (algo2WordRAMCode sub).program rOutBase

/-! ### Correctness and exact instruction-level time bounds -/

private theorem two_mul_le_length_of_isTwoTConnected {n : ℕ} [Nontrivial (Fin n)]
    {es : List (ℕ × ℕ)} {T : Set (Fin n)} (hes : ValidEdges n es)
    (h2t : IsTwoTConnected (edgesToDigraph n es) T) :
    3 ≤ n ∧ 2 * n ≤ es.length := by
  have h2e := (isTwoTConnected_iff.mp h2t).1
  have h3 : 3 ≤ n := by
    simpa [Fintype.card_fin] using three_le_card_of_isTwoEdgeConnected h2e
  have h2n : 2 * n ≤ es.length := by
    rw [← arcCount_edgesToDigraph hes]
    simpa [Fintype.card_fin] using two_mul_card_le_arcCount_of_isTwoEdgeConnected h2e
  exact ⟨h3, h2n⟩

private theorem isTwoTConnected_of_isTwoEdgeConnected_of_le_one {n : ℕ} (hn : n ≤ 1)
    {G : Digraph (Fin n)} (h2e : IsTwoEdgeConnected G) (T : Set (Fin n)) :
    IsTwoTConnected G T := by
  refine isTwoTConnected_iff.mpr ⟨h2e, fun w _ hsap ↦ ?_⟩
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
  have : IsEmpty ({w}ᶜ : Set (Fin n)) := ⟨fun ⟨u, hu⟩ ↦ hu (Subsingleton.elim u w)⟩
  exact (isStrongArticulationPoint_iff.mp hsap).2
    (isStronglyConnected_iff.mpr fun a _ ↦ False.elim (IsEmpty.false a))

private theorem algo1CoreCode_spec' {w n : ℕ} {C : ℕ} {W : ℕ → ℕ → ℕ}
    {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W) (hW : WorkspaceMono W)
    {T : Fin n → Bool} {es : List (ℕ × ℕ)} {x : Data 40}
    (hes : ValidEdges n es) (h2t : IsTwoTConnected (edgesToDigraph n es) (targetSet T))
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2) (h3 : x.regs cThree = 3)
    (hn : x.regs rN = n) (hm : x.regs rM = es.length)
    (hab : x.regs rActBase = actBaseAddr n es.length)
    (hrb : x.regs rResBase = resBaseAddr n es.length)
    (ha2b : x.regs rAct2Base = act2BaseAddr n es.length)
    (hob : x.regs rOutBase = outBaseAddr n es.length)
    (hwb : x.regs rWb = workBaseAddr n es.length)
    (hcnt : x.regs rCntT = targetCount T)
    (hw0 : targetCount T < n → ∃ w0 : Fin n, x.regs rW0 = w0.val ∧ T w0 = false)
    (hT : HoldsBoolVec 3 T x.mem)
    (hed : HoldsEdges (3 + n) es x.mem)
    (hfit : Fits w (workBaseAddr n es.length + 3 + n + 2 * es.length + W n es.length)) :
    ∃ y : Data 40,
      ExecWithin w (algo1CoreCode sub) x y
        (C * (es.length + 4) * (n + es.length + 1) + 21 * es.length ^ 2 +
          142 * es.length + 416 * n ^ 2 + 125 * n + 114) ∧
      ∃ es_α : List (ℕ × ℕ),
        ValidEdges n es_α ∧
        edgesToDigraph n es_α ≤ edgesToDigraph n es ∧
        IsTwoTConnected (edgesToDigraph n es_α) (targetSet T) ∧
        es_α.length ≤ 8 * n ∧
        y.mem (resBaseAddr n es.length) = es_α.length ∧
        HoldsEdges (resBaseAddr n es.length + 1) es_α y.mem ∧
        (∀ a < actBaseAddr n es.length, y.mem a = x.mem a) ∧
        y.regs cZero = 0 ∧ y.regs cOne = 1 ∧ y.regs cTwo = 2 ∧ y.regs cThree = 3 ∧
        y.regs rN = n ∧ y.regs rM = es.length ∧
        y.regs rActBase = actBaseAddr n es.length ∧
        y.regs rResBase = resBaseAddr n es.length ∧
        y.regs rAct2Base = act2BaseAddr n es.length ∧
        y.regs rOutBase = outBaseAddr n es.length ∧
        y.regs rWb = workBaseAddr n es.length := by
  refine WP.exists_execWithin (w := w) (c := algo1CoreCode sub) ?_
  unfold algo1CoreCode
  by_cases hT0 : targetCount T = 0
  · wram_exec [h0, hcnt, hT0]
    have hprune0 : ∃ y, ExecWithin w (pruneTwoEdgeCode sub) x y
          (es.length * (21 * es.length + C * (n + es.length + 1) + 14) + 24 * es.length + 11) ∧
        ∃ es₀, ValidEdges n es₀ ∧ edgesToDigraph n es₀ ≤ edgesToDigraph n es ∧
          IsMinimalTwoEdgeConnected (edgesToDigraph n es₀) ∧ es₀.length ≤ 4 * n ∧
          y.mem (resBaseAddr n es.length) = es₀.length ∧
          HoldsEdges (resBaseAddr n es.length + 1) es₀ y.mem ∧
          (∀ a < actBaseAddr n es.length, y.mem a = x.mem a) ∧
          (∀ r : Fin 40, 16 ≤ r.val → r ≠ rI → r ≠ rJ → r ≠ rK → r ≠ rPtr → r ≠ rTmp1 →
            r ≠ rTmp2 → r ≠ rTmp3 → y.regs r = x.regs r) := by
      obtain ⟨y, es₀, he, hr⟩ := pruneTwoEdgeCode_spec hsub hW hes rfl
        (isTwoTConnected_iff.mp h2t).1 h0 h1 h2 h3 hn hm hab hrb hwb hed hfit
      exact ⟨y, he, es₀, hr⟩
    wram_call hprune0 with y ⟨es₀, hv0, hle0, hmin0, hlen0, hy_len, hy_ed, hy_frame, hy_regs⟩
    have hT_empty : targetSet T = ∅ := by
      ext v
      simp only [mem_targetSet_iff, mem_empty_iff_false, iff_false, Bool.not_eq_true]
      by_contra htv
      have hpos : 0 < targetCount T :=
        Finset.card_pos.mpr ⟨v, by simpa [targetCount_def] using htv⟩
      omega
    have h2t0 : IsTwoTConnected (edgesToDigraph n es₀) (targetSet T) := by
      rw [hT_empty]
      exact isTwoTConnected_iff.mpr ⟨(isMinimalTwoEdgeConnected_iff.mp hmin0).1,
        fun _ hw ↦ False.elim hw⟩
    have htime : es.length * (21 * es.length + C * (n + es.length + 1) + 14) +
          24 * es.length + 11 + 1 ≤
        C * (es.length + 4) * (n + es.length + 1) + 21 * es.length ^ 2 +
          142 * es.length + 416 * n ^ 2 + 125 * n + 114 := by
      have hmul : es.length * (21 * es.length + C * (n + es.length + 1) + 14) =
          21 * es.length ^ 2 + C * es.length * (n + es.length + 1) + 14 * es.length := by ring
      have hc : C * es.length * (n + es.length + 1) ≤ C * (es.length + 4) * (n + es.length + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      omega
    refine ⟨htime, es₀, hv0, hle0, h2t0, by omega, hy_len, hy_ed, hy_frame,
      hy_regs cZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) ▸ h0,
      hy_regs cOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) ▸ h1,
      hy_regs cTwo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) ▸ h2,
      hy_regs cThree (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) ▸ h3,
      hy_regs rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) ▸ hn,
      hy_regs rM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) ▸ hm,
      hy_regs rActBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) ▸ hab,
      hy_regs rResBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) ▸ hrb,
      hy_regs rAct2Base (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) ▸ ha2b,
      hy_regs rOutBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) ▸ hob,
      hy_regs rWb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) ▸ hwb⟩
  · by_cases hTn : targetCount T = n
    · wram_exec -split [h0, hn, hcnt, hT0, hTn]
      by_cases hn3 : n < 3
      · wram_exec [h3, hn, hn3]
        have hn1 : n ≤ 1 := by
          by_contra hge2
          have hn2 : n = 2 := by omega
          subst hn2
          have : Nontrivial (Fin 2) := ⟨⟨0, 1, by decide⟩⟩
          have h3le := three_le_card_of_isTwoEdgeConnected (isTwoTConnected_iff.mp h2t).1
          simp at h3le
        have hprune1 : ∃ y, ExecWithin w (pruneTwoEdgeCode sub) x y
              (es.length * (21 * es.length + C * (n + es.length + 1) + 14) +
                24 * es.length + 11) ∧
            ∃ es₀, ValidEdges n es₀ ∧ edgesToDigraph n es₀ ≤ edgesToDigraph n es ∧
              IsMinimalTwoEdgeConnected (edgesToDigraph n es₀) ∧ es₀.length ≤ 4 * n ∧
              y.mem (resBaseAddr n es.length) = es₀.length ∧
              HoldsEdges (resBaseAddr n es.length + 1) es₀ y.mem ∧
              (∀ a < actBaseAddr n es.length, y.mem a = x.mem a) ∧
              (∀ r : Fin 40, 16 ≤ r.val → r ≠ rI → r ≠ rJ → r ≠ rK → r ≠ rPtr → r ≠ rTmp1 →
                r ≠ rTmp2 → r ≠ rTmp3 → y.regs r = x.regs r) := by
          obtain ⟨y, es₀, he, hr⟩ := pruneTwoEdgeCode_spec hsub hW hes rfl
            (isTwoTConnected_iff.mp h2t).1 h0 h1 h2 h3 hn hm hab hrb hwb hed hfit
          exact ⟨y, he, es₀, hr⟩
        wram_call hprune1 with y ⟨es₀, hv0, hle0, hmin0, hlen0, hy_len, hy_ed, hy_frame, hy_regs⟩
        have h2t0 := isTwoTConnected_of_isTwoEdgeConnected_of_le_one hn1
          (isMinimalTwoEdgeConnected_iff.mp hmin0).1 (targetSet T)
        have htime : es.length * (21 * es.length + C * (n + es.length + 1) + 14) +
              24 * es.length + 11 + 1 + 1 + 2 ≤
            C * (es.length + 4) * (n + es.length + 1) + 21 * es.length ^ 2 +
              142 * es.length + 416 * n ^ 2 + 125 * n + 114 := by
          have hmul : es.length * (21 * es.length + C * (n + es.length + 1) + 14) =
              21 * es.length ^ 2 + C * es.length * (n + es.length + 1) + 14 * es.length := by ring
          have hc : C * es.length * (n + es.length + 1) ≤
              C * (es.length + 4) * (n + es.length + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
          omega
        refine ⟨htime, es₀, hv0, hle0, h2t0, by omega, hy_len, hy_ed, hy_frame,
          hy_regs cZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) ▸ h0,
          hy_regs cOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) ▸ h1,
          hy_regs cTwo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) ▸ h2,
          hy_regs cThree (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) ▸ h3,
          hy_regs rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) ▸ hn,
          hy_regs rM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) ▸ hm,
          hy_regs rActBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) ▸ hab,
          hy_regs rResBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) ▸ hrb,
          hy_regs rAct2Base (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) ▸ ha2b,
          hy_regs rOutBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) ▸ hob,
          hy_regs rWb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) ▸ hwb⟩
      · have hn_ge3 : 3 ≤ n := by omega
        wram_exec [h3, hn, hn3]
        have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
        have hm_ge2n : 2 * n ≤ es.length := (two_mul_le_length_of_isTwoTConnected hes h2t).2
        have hT_univ : targetSet T = Set.univ := by
          ext v
          simp only [mem_targetSet_iff, mem_univ, iff_true]
          by_contra hv
          have hlt : targetCount T < n := by
            have hss : (Finset.univ.filter fun u : Fin n ↦ T u = true) ⊂ Finset.univ :=
              Finset.ssubset_univ_iff.mpr fun heq ↦ by
                have hmem : v ∈ Finset.univ.filter (fun u : Fin n ↦ T u = true) := by
                  rw [heq]; exact Finset.mem_univ v
                exact hv (Finset.mem_filter.mp hmem).2
            simpa [targetCount_def, Fintype.card_fin] using Finset.card_lt_card hss
          omega
        have hV3 : (3 : ℕ∞) ≤ ENat.card (Fin n) := by
          rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
          exact_mod_cast hn_ge3
        have h2v : IsTwoVertexConnected (edgesToDigraph n es) :=
          (isTwoTConnected_univ_iff hV3).mp (hT_univ ▸ h2t)
        have hdisj_wb : 3 + n + 2 * es.length ≤ workBaseAddr n es.length := by
          simp [workBaseAddr_eq]; omega
        have hfit_wb : Fits w (workBaseAddr n es.length + 2 + 2 * es.length) :=
          hfit.of_le (by omega)
        wram_call (copyInputToWbNoRootCode_spec h0 h1 h2 h3 hn hm hwb hed hdisj_wb hfit_wb)
          with x₁ ⟨hx1_0, hx1_1, hx1_ed, hx1_frame, hx1_regs⟩
        have hx1_regs' : x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧ x₁.regs cTwo = 2 ∧
            x₁.regs cThree = 3 ∧ x₁.regs rN = n ∧ x₁.regs rM = es.length ∧
            x₁.regs rActBase = actBaseAddr n es.length ∧
            x₁.regs rResBase = resBaseAddr n es.length ∧
            x₁.regs rAct2Base = act2BaseAddr n es.length ∧
            x₁.regs rOutBase = outBaseAddr n es.length ∧
            x₁.regs rWb = workBaseAddr n es.length := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [hx1_regs, h0, h1, h2, h3, hn, hm, hab, hrb, ha2b, hob, hwb]
        wram_exec [hx1_regs'.2.2.2.2.2.2.2.2.2.2]
        let x1_sub := (x₁.set sWb (workBaseAddr n es.length)).comap subEmbed
        have hfit_sub : Fits w (workBaseAddr n es.length + W n es.length) :=
          hfit.of_le (Nat.add_le_add_left (hW le_rfl le_rfl) _ |>.trans (by omega))
        have hcall' : ∃ y, ExecWithin w sub.minTwoVertex x1_sub y (C * (n ^ 2 + 1)) ∧
            ∃ es_out, workBaseAddr n es.length ≤ y.regs SubReg.ret ∧ ValidEdges n es_out ∧
              y.mem (y.regs SubReg.ret) = es_out.length ∧
              HoldsEdges (y.regs SubReg.ret + 1) es_out y.mem ∧
              y.regs SubReg.ret + 1 + 2 * es_out.length ≤
                workBaseAddr n es.length + W n es.length ∧
              edgesToDigraph n es_out ≤ edgesToDigraph n es ∧
              IsMinimalTwoVertexConnected (edgesToDigraph n es_out) ∧
              ∀ a < workBaseAddr n es.length, y.mem a = x1_sub.mem a := by
          obtain ⟨y, es_out, he, hp⟩ :=
            hsub.2.2.1 w (workBaseAddr n es.length) es x1_sub hes h2v rfl
            (by simpa [x1_sub] using hx1_0) (by simpa [x1_sub] using hx1_1)
            (fun j hj ↦ by simpa [x1_sub] using hx1_ed j hj) hfit_sub
          exact ⟨y, he, es_out, hp⟩
        wram_call hcall' renamed subEmbed_injective with x₂
          ⟨⟨es_out, hx2_wb, hvalid_out, hx2_len, hx2_ed, hx2_end, hle_out, hmin_2v, hx2_mem⟩,
            hx2_regs⟩
        have harcs_out : es_out.length ≤ 4 * n := by
          rw [← arcCount_edgesToDigraph hvalid_out]
          simpa using arcCount_le_four_mul_of_isMinimalTwoVertexConnected hmin_2v
        have hx2_regs' : ∀ r : Fin 40, 16 ≤ r.val → x₂.regs r = x₁.regs r := fun r hr ↦ by
          have hne_s : ∀ j : Fin 16, subEmbed j ≠ r := fun j ↦ subEmbed_ne_of_le hr
          have hne_wb : sWb ≠ r := hne_s SubReg.wb
          simpa [hne_wb.symm] using hx2_regs r hne_s
        have hx2_frame : ∀ a < workBaseAddr n es.length, x₂.mem a = x.mem a := fun a ha ↦ by
          have ha' : ¬(workBaseAddr n es.length ≤ a ∧
              a < workBaseAddr n es.length + 2 + 2 * es.length) := by omega
          have hm' := hx2_mem a ha
          simpa [x1_sub] using hm'.trans (hx1_frame a ha')
        let outAddr := x₂.regs sRet
        have hout_eq : outAddr = x₂.regs (subEmbed SubReg.ret) := rfl
        have hx2_sret : x₂.regs sRet = outAddr := rfl
        wram_exec [hx2_sret]
        have hdisj_res : resBaseAddr n es.length + 1 + 2 * es_out.length ≤ outAddr := by
          have : resBaseAddr n es.length + 1 + 2 * es_out.length ≤ workBaseAddr n es.length := by
            simp only [resBaseAddr_eq, workBaseAddr_eq]; omega
          exact this.trans hx2_wb
        have hx2_end' :
            outAddr + 1 + 2 * es_out.length ≤ workBaseAddr n es.length + W n es.length :=
          hout_eq ▸ hx2_end
        have hfit_src : Fits w (outAddr + 2 * es_out.length) :=
          hfit.of_le (le_trans (by omega) (hx2_end'.trans (by omega)))
        have hx2'_0 : (x₂.set rY1 outAddr).regs cZero = 0 := by
          rw [Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide), hx1_regs'.1]
        have hx2'_1 : (x₂.set rY1 outAddr).regs cOne = 1 := by
          rw [Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide), hx1_regs'.2.1]
        have hx2'_rb : (x₂.set rY1 outAddr).regs rResBase = resBaseAddr n es.length := by
          rw [Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide),
            hx1_regs'.2.2.2.2.2.2.2.1]
        have hx2'_y1 : (x₂.set rY1 outAddr).regs rY1 = outAddr := Data.set_regs_self _ _ _
        have hx2'_len : (x₂.set rY1 outAddr).mem outAddr = es_out.length := by
          simpa [hout_eq] using hx2_len
        have hx2'_ed : HoldsEdges (outAddr + 1) es_out (x₂.set rY1 outAddr).mem := fun j hj ↦ by
          simpa [hout_eq] using hx2_ed j hj
        wram_call (copyEdgeListToResCode_spec hx2'_0 hx2'_1 hx2'_rb hx2'_y1 hx2'_len hx2'_ed
          hdisj_res hfit_src) with y ⟨hy_len, hy_ed, hy_frame, hy_regs⟩
        have h2t_out : IsTwoTConnected (edgesToDigraph n es_out) (targetSet T) := by
          rw [hT_univ, isTwoTConnected_univ_iff hV3]
          exact (isMinimalTwoVertexConnected_iff.mp hmin_2v).1
        have htime : 13 * es_out.length + 5 + 1 + C * (n ^ 2 + 1) + 1 +
            (14 * es.length + 7) + 2 + 1 + 2 ≤
            C * (es.length + 4) * (n + es.length + 1) + 21 * es.length ^ 2 +
              142 * es.length + 416 * n ^ 2 + 125 * n + 114 := by
          have hn2_le : n ^ 2 + 1 ≤ (es.length + 4) * (n + es.length + 1) := by
            nlinarith only [hm_ge2n, hn_ge3]
          have hc : C * (n ^ 2 + 1) ≤ C * (es.length + 4) * (n + es.length + 1) := by
            calc C * (n ^ 2 + 1) ≤ C * ((es.length + 4) * (n + es.length + 1)) :=
                  Nat.mul_le_mul_left C hn2_le
              _ = C * (es.length + 4) * (n + es.length + 1) := by ring
          omega
        refine ⟨htime, es_out, hvalid_out, hle_out, h2t_out, by omega, hy_len, hy_ed,
          fun a ha ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hnot : ¬(resBaseAddr n es.length ≤ a ∧
              a < resBaseAddr n es.length + 1 + 2 * es_out.length) := by
            simp only [actBaseAddr_eq, resBaseAddr_eq] at ha ⊢; omega
          have ha_wb : a < workBaseAddr n es.length := ha.trans_le (by
            simp only [actBaseAddr_eq, workBaseAddr_eq]; omega)
          rw [hy_frame a hnot, Data.set_mem, hx2_frame a ha_wb]
        · rw [hy_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hx2'_0]
        · rw [hy_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hx2'_1]
        · rw [hy_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide), hx1_regs'.2.2.1]
        · rw [hy_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide),
            hx1_regs'.2.2.2.1]
        · rw [hy_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide),
            hx1_regs'.2.2.2.2.1]
        · rw [hy_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide),
            hx1_regs'.2.2.2.2.2.1]
        · rw [hy_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide),
            hx1_regs'.2.2.2.2.2.2.1]
        · rw [hy_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hx2'_rb]
        · rw [hy_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide),
            hx1_regs'.2.2.2.2.2.2.2.2.1]
        · rw [hy_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide),
            hx1_regs'.2.2.2.2.2.2.2.2.2.1]
        · rw [hy_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), Data.set_regs_of_ne (by decide), hx2_regs' _ (by decide),
            hx1_regs'.2.2.2.2.2.2.2.2.2.2]
    · have hT_lt_n : targetCount T < n := by
        have hle := targetCount_le_card T
        omega
      obtain ⟨wfin, hxw0, hw0_T⟩ := hw0 hT_lt_n
      wram_exec [h0, hn, hcnt, hT0, hTn]
      have hprune2 : ∃ y, ExecWithin w (pruneTwoEdgeCode sub) x y
            (es.length * (21 * es.length + C * (n + es.length + 1) + 14) +
              24 * es.length + 11) ∧
          ∃ es₀, ValidEdges n es₀ ∧ edgesToDigraph n es₀ ≤ edgesToDigraph n es ∧
            IsMinimalTwoEdgeConnected (edgesToDigraph n es₀) ∧ es₀.length ≤ 4 * n ∧
            y.mem (resBaseAddr n es.length) = es₀.length ∧
            HoldsEdges (resBaseAddr n es.length + 1) es₀ y.mem ∧
            (∀ a < actBaseAddr n es.length, y.mem a = x.mem a) ∧
            (∀ r : Fin 40, 16 ≤ r.val → r ≠ rI → r ≠ rJ → r ≠ rK → r ≠ rPtr → r ≠ rTmp1 →
              r ≠ rTmp2 → r ≠ rTmp3 → y.regs r = x.regs r) := by
        obtain ⟨y, es₀, he, hr⟩ := pruneTwoEdgeCode_spec hsub hW hes rfl
          (isTwoTConnected_iff.mp h2t).1 h0 h1 h2 h3 hn hm hab hrb hwb hed hfit
        exact ⟨y, he, es₀, hr⟩
      wram_call hprune2
        with x₁ ⟨es₀, hv0, hle0, hmin0, hlen0, hx1_len, hx1_ed, hx1_frame, hx1_regs⟩
      have hx1_regs' : x₁.regs cZero = 0 ∧ x₁.regs cOne = 1 ∧ x₁.regs cTwo = 2 ∧
          x₁.regs cThree = 3 ∧ x₁.regs rN = n ∧ x₁.regs rM = es.length ∧
          x₁.regs rActBase = actBaseAddr n es.length ∧
          x₁.regs rResBase = resBaseAddr n es.length ∧
          x₁.regs rAct2Base = act2BaseAddr n es.length ∧
          x₁.regs rOutBase = outBaseAddr n es.length ∧
          x₁.regs rWb = workBaseAddr n es.length ∧ x₁.regs rCntT = targetCount T ∧
          x₁.regs rW0 = wfin.val := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [hx1_regs, h0, h1, h2, h3, hn, hm, hab, hrb, ha2b, hob, hwb, hcnt, hxw0]
      have hx1_T : HoldsBoolVec 3 T x₁.mem := fun v ↦ by
        rw [hx1_frame _ (by simp [actBaseAddr_eq]; omega)]
        exact hT v
      have hx1_eds : HoldsEdges (3 + n) es x₁.mem := fun j hj ↦ by
        have h1' : 3 + n + 2 * j < actBaseAddr n es.length := by simp [actBaseAddr_eq]; omega
        have h2' : 3 + n + 2 * j + 1 < actBaseAddr n es.length := by simp [actBaseAddr_eq]; omega
        rw [hx1_frame _ h1', hx1_frame _ h2']
        exact hed j hj
      wram_exec -split [hx1_regs'.1]
      have hflag1 : ∃ x₁', ExecWithin (B := .standard) w
          ram[ if rCntT = cOne then [ rTmp1 ← cOne ] else [ rTmp3 ← cZero ] ]
          (x₁.set rTmp1 0) x₁' 3 ∧
          x₁'.mem = x₁.mem ∧
          x₁'.regs rTmp1 = (if targetCount T = 1 then 1 else 0) ∧
          (∀ r, r ≠ rTmp1 → r ≠ rTmp3 → x₁'.regs r = x₁.regs r) := by
        by_cases h1eq : targetCount T = 1
        · refine ⟨(x₁.set rTmp1 0).set rTmp1 1, ?_, rfl, ?_, fun r _ _ ↦ by wram_simp⟩
          · wram_exec [hx1_regs'.2.1, hx1_regs'.2.2.2.2.2.2.2.2.2.2.2.1, h1eq]
          · simp [h1eq]
        · refine ⟨(x₁.set rTmp1 0).set rTmp3 0, ?_, rfl, ?_, fun r _ _ ↦ by wram_simp⟩
          · wram_exec [hx1_regs'.2.1, hx1_regs'.1, hx1_regs'.2.2.2.2.2.2.2.2.2.2.2.1, h1eq]
          · simp [h1eq]
      wram_call hflag1 with x₁' ⟨hx1'_mem, hx1'_t1, hx1'_regs⟩
      have hx1'_cnt : x₁'.regs rCntT = targetCount T := by
        rw [hx1'_regs rCntT (by decide) (by decide), hx1_regs'.2.2.2.2.2.2.2.2.2.2.2.1]
      have hx1'_0 : x₁'.regs cZero = 0 := by
        rw [hx1'_regs cZero (by decide) (by decide), hx1_regs'.1]
      have hx1'_1 : x₁'.regs cOne = 1 := by
        rw [hx1'_regs cOne (by decide) (by decide), hx1_regs'.2.1]
      have hx1'_2 : x₁'.regs cTwo = 2 := by
        rw [hx1'_regs cTwo (by decide) (by decide), hx1_regs'.2.2.1]
      have hflag2 : ∃ x₂, ExecWithin (B := .standard) w
          ram[ if rCntT = cTwo then [ rTmp1 ← cOne ] else [ rTmp3 ← cZero ] ]
          x₁' x₂ 3 ∧
          x₂.mem = x₁'.mem ∧
          x₂.regs rTmp1 = (if targetCount T ≤ 2 then 1 else 0) ∧
          (∀ r, r ≠ rTmp1 → r ≠ rTmp3 → x₂.regs r = x₁'.regs r) := by
        by_cases h2eq : targetCount T = 2
        · refine ⟨x₁'.set rTmp1 1, ?_, rfl, ?_, fun r _ _ ↦ by wram_simp⟩
          · wram_exec [hx1'_1, hx1'_2, hx1'_cnt, h2eq]
          · simp [h2eq]
        · refine ⟨x₁'.set rTmp3 0, ?_, rfl, ?_, fun r _ _ ↦ by wram_simp⟩
          · wram_exec [hx1'_0, hx1'_2, hx1'_cnt, h2eq]
          · have hgt2 : (if targetCount T ≤ 2 then 1 else 0) =
                if targetCount T = 1 then 1 else 0 := by
              by_cases h1eq : targetCount T = 1 <;> simp [h1eq]; omega
            rw [hgt2, Data.set_regs_of_ne (by decide), hx1'_t1]
      wram_call hflag2 with x₂ ⟨hx2_mem', hx2_t1, hx2_reg_eq⟩
      have hx2_mem : x₂.mem = x₁.mem := hx2_mem'.trans hx1'_mem
      have hx2_regs : ∀ r, r ≠ rTmp1 → r ≠ rTmp3 → x₂.regs r = x₁.regs r := fun r hr1 hr3 ↦
        (hx2_reg_eq r hr1 hr3).trans (hx1'_regs r hr1 hr3)
      have hx2_regs' : x₂.regs cZero = 0 ∧ x₂.regs cOne = 1 ∧ x₂.regs cTwo = 2 ∧
          x₂.regs cThree = 3 ∧ x₂.regs rN = n ∧ x₂.regs rM = es.length ∧
          x₂.regs rActBase = actBaseAddr n es.length ∧
          x₂.regs rResBase = resBaseAddr n es.length ∧
          x₂.regs rAct2Base = act2BaseAddr n es.length ∧
          x₂.regs rOutBase = outBaseAddr n es.length ∧
          x₂.regs rWb = workBaseAddr n es.length ∧ x₂.regs rCntT = targetCount T ∧
          x₂.regs rW0 = wfin.val := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [hx2_regs, hx1_regs']
      by_cases hle2 : targetCount T ≤ 2
      · have hx2_t1' : x₂.regs rTmp1 = 1 := by simpa [hle2] using hx2_t1
        wram_exec [hx2_regs'.2.1, hx2_t1']
        have h3a : ∃ y, ExecWithin w (case3aCode sub) x₂ y
              (4 * C * (n + es.length + 1) + 104 * es.length + 416 * n ^ 2 + 125 * n + 91) ∧
            ∃ init', ValidEdges n init' ∧ edgesToDigraph n es₀ ≤ edgesToDigraph n init' ∧
              edgesToDigraph n init' ≤ edgesToDigraph n es ∧
              IsTwoTConnected (edgesToDigraph n init') (targetSet T) ∧
              init'.length ≤ es₀.length + 4 * n ∧
              y.mem (resBaseAddr n es.length) = init'.length ∧
              HoldsEdges (resBaseAddr n es.length + 1) init' y.mem ∧
              (∀ a < resBaseAddr n es.length, y.mem a = x₂.mem a) ∧
              (∀ r : Fin 40, 16 ≤ r.val → r ≠ rCntT → r ≠ rY0 → r ≠ rY1 → r ≠ rI → r ≠ rJ →
                r ≠ rK → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 →
                y.regs r = x₂.regs r) := by
          obtain ⟨y, init', he, hr⟩ := case3aCode_spec hsub hW (by omega) hle2 wfin.isLt hw0_T
            hes hv0 hle0 (isMinimalTwoEdgeConnected_iff.mp hmin0).1 hlen0 h2t hx2_regs'.1
            hx2_regs'.2.1 hx2_regs'.2.2.1 hx2_regs'.2.2.2.1 hx2_regs'.2.2.2.2.1
            hx2_regs'.2.2.2.2.2.1 hx2_regs'.2.2.2.2.2.2.2.1 hx2_regs'.2.2.2.2.2.2.2.2.1
            hx2_regs'.2.2.2.2.2.2.2.2.2.2.1 hx2_regs'.2.2.2.2.2.2.2.2.2.2.2.1
            hx2_regs'.2.2.2.2.2.2.2.2.2.2.2.2 (hx2_mem ▸ hx1_T) (hx2_mem ▸ hx1_eds)
            (hx2_mem ▸ hx1_len) (hx2_mem ▸ hx1_ed) hfit
          exact ⟨y, he, init', hr⟩
        wram_call h3a
          with y ⟨init', hv', _, hle', h2t', hlen', hy_len, hy_ed, hy_frame, hy_regs⟩
        have htime : 4 * C * (n + es.length + 1) + 104 * es.length + 416 * n ^ 2 + 125 * n + 91 +
            1 + 3 + 3 + 1 +
            (es.length * (21 * es.length + C * (n + es.length + 1) + 14) + 24 * es.length + 11) +
            2 + 2 ≤
            C * (es.length + 4) * (n + es.length + 1) + 21 * es.length ^ 2 +
              142 * es.length + 416 * n ^ 2 + 125 * n + 114 := by
          have hmul : es.length * (21 * es.length + C * (n + es.length + 1) + 14) =
              21 * es.length ^ 2 + C * es.length * (n + es.length + 1) + 14 * es.length := by ring
          have hcm : C * (es.length + 4) * (n + es.length + 1) =
              C * es.length * (n + es.length + 1) + 4 * C * (n + es.length + 1) := by ring
          omega
        refine ⟨htime, init', hv', hle', h2t', by omega, hy_len, hy_ed, fun a ha ↦ ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have ha_res : a < resBaseAddr n es.length :=
            ha.trans_le (by simp [actBaseAddr_eq, resBaseAddr_eq]; omega)
          rw [hy_frame a ha_res, hx2_mem, hx1_frame a ha]
        · rw [hy_regs cZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx2_regs'.1]
        · rw [hy_regs cOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx2_regs'.2.1]
        · rw [hy_regs cTwo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx2_regs'.2.2.1]
        · rw [hy_regs cThree (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hx2_regs'.2.2.2.1]
        · rw [hy_regs rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx2_regs'.2.2.2.2.1]
        · rw [hy_regs rM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx2_regs'.2.2.2.2.2.1]
        · rw [hy_regs rActBase (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hx2_regs'.2.2.2.2.2.2.1]
        · rw [hy_regs rResBase (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hx2_regs'.2.2.2.2.2.2.2.1]
        · rw [hy_regs rAct2Base (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hx2_regs'.2.2.2.2.2.2.2.2.1]
        · rw [hy_regs rOutBase (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hx2_regs'.2.2.2.2.2.2.2.2.2.1]
        · rw [hy_regs rWb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx2_regs'.2.2.2.2.2.2.2.2.2.2.1]
      · have hx2_t1' : x₂.regs rTmp1 = 0 := by simpa [hle2] using hx2_t1
        wram_exec [hx2_regs'.2.1, hx2_t1']
        have h3b : ∃ y, ExecWithin w (case3bCode sub) x₂ y
              (2 * C * (n + es.length + 1) + 28 * es.length + 416 * n ^ 2 + 92 * n + 38) ∧
            ∃ init', ValidEdges n init' ∧ edgesToDigraph n es₀ ≤ edgesToDigraph n init' ∧
              edgesToDigraph n init' ≤ edgesToDigraph n es ∧
              IsTwoTConnected (edgesToDigraph n init') (targetSet T) ∧
              init'.length ≤ es₀.length + 4 * n ∧
              y.mem (resBaseAddr n es.length) = init'.length ∧
              HoldsEdges (resBaseAddr n es.length + 1) init' y.mem ∧
              (∀ a < resBaseAddr n es.length, y.mem a = x₂.mem a) ∧
              (∀ r : Fin 40, 16 ≤ r.val → r ≠ rCntT → r ≠ rY1 → r ≠ rI → r ≠ rJ → r ≠ rK →
                r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → r ≠ rTmp5 →
                y.regs r = x₂.regs r) := by
          obtain ⟨y, init', he, hr⟩ := case3bCode_spec hsub hW wfin.isLt hw0_T hes hv0 hle0
            (isMinimalTwoEdgeConnected_iff.mp hmin0).1 hlen0 h2t
            hx2_regs'.1 hx2_regs'.2.1 hx2_regs'.2.2.1 hx2_regs'.2.2.2.1 hx2_regs'.2.2.2.2.1
            hx2_regs'.2.2.2.2.2.1 hx2_regs'.2.2.2.2.2.2.2.1 hx2_regs'.2.2.2.2.2.2.2.2.2.2.1
            hx2_regs'.2.2.2.2.2.2.2.2.2.2.2.2 (hx2_mem ▸ hx1_eds) (hx2_mem ▸ hx1_len)
            (hx2_mem ▸ hx1_ed) hfit
          exact ⟨y, he, init', hr⟩
        wram_call h3b
          with y ⟨init', hv', _, hle', h2t', hlen', hy_len, hy_ed, hy_frame, hy_regs⟩
        have htime : 2 * C * (n + es.length + 1) + 28 * es.length + 416 * n ^ 2 + 92 * n + 38 +
            2 + 3 + 3 + 1 +
            (es.length * (21 * es.length + C * (n + es.length + 1) + 14) + 24 * es.length + 11) +
            2 + 2 ≤
            C * (es.length + 4) * (n + es.length + 1) + 21 * es.length ^ 2 +
              142 * es.length + 416 * n ^ 2 + 125 * n + 114 := by
          have hmul : es.length * (21 * es.length + C * (n + es.length + 1) + 14) =
              21 * es.length ^ 2 + C * es.length * (n + es.length + 1) + 14 * es.length := by ring
          have hcm : C * (es.length + 4) * (n + es.length + 1) =
              C * es.length * (n + es.length + 1) + 4 * C * (n + es.length + 1) := by ring
          have hc2 : 2 * C * (n + es.length + 1) ≤ 4 * C * (n + es.length + 1) := by
            have : 2 * C ≤ 4 * C := by omega
            exact Nat.mul_le_mul_right _ this
          omega
        refine ⟨htime, init', hv', hle', h2t', by omega, hy_len, hy_ed, fun a ha ↦ ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have ha_res : a < resBaseAddr n es.length :=
            ha.trans_le (by simp [actBaseAddr_eq, resBaseAddr_eq]; omega)
          rw [hy_frame a ha_res, hx2_mem, hx1_frame a ha]
        · rw [hy_regs cZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx2_regs'.1]
        · rw [hy_regs cOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx2_regs'.2.1]
        · rw [hy_regs cTwo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx2_regs'.2.2.1]
        · rw [hy_regs cThree (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx2_regs'.2.2.2.1]
        · rw [hy_regs rN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx2_regs'.2.2.2.2.1]
        · rw [hy_regs rM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx2_regs'.2.2.2.2.2.1]
        · rw [hy_regs rActBase (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx2_regs'.2.2.2.2.2.2.1]
        · rw [hy_regs rResBase (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx2_regs'.2.2.2.2.2.2.2.1]
        · rw [hy_regs rAct2Base (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx2_regs'.2.2.2.2.2.2.2.2.1]
        · rw [hy_regs rOutBase (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx2_regs'.2.2.2.2.2.2.2.2.2.1]
        · rw [hy_regs rWb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hx2_regs'.2.2.2.2.2.2.2.2.2.2.1]

theorem algo1CoreCode_spec {w n : ℕ} {C : ℕ} {W : ℕ → ℕ → ℕ}
    {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W) (hW : WorkspaceMono W)
    {T : Fin n → Bool} {es : List (ℕ × ℕ)} {x : Data 40}
    (hes : ValidEdges n es) (h2t : IsTwoTConnected (edgesToDigraph n es) (targetSet T))
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2) (h3 : x.regs cThree = 3)
    (hn : x.regs rN = n) (hm : x.regs rM = es.length)
    (hab : x.regs rActBase = actBaseAddr n es.length)
    (hrb : x.regs rResBase = resBaseAddr n es.length)
    (ha2b : x.regs rAct2Base = act2BaseAddr n es.length)
    (hob : x.regs rOutBase = outBaseAddr n es.length)
    (hwb : x.regs rWb = workBaseAddr n es.length)
    (hcnt : x.regs rCntT = targetCount T)
    (hw0 : targetCount T < n → ∃ w0 : Fin n, x.regs rW0 = w0.val ∧ T w0 = false)
    (hT : HoldsBoolVec 3 T x.mem)
    (hed : HoldsEdges (3 + n) es x.mem)
    (hfit : Fits w (workBaseAddr n es.length + 3 + n + 2 * es.length + W n es.length)) :
    ∃ (y : Data 40) (es_α : List (ℕ × ℕ)),
      ExecWithin w (algo1CoreCode sub) x y
        (C * (es.length + 4) * (n + es.length + 1) + 21 * es.length ^ 2 +
          142 * es.length + 416 * n ^ 2 + 125 * n + 114) ∧
      ValidEdges n es_α ∧
      edgesToDigraph n es_α ≤ edgesToDigraph n es ∧
      IsTwoTConnected (edgesToDigraph n es_α) (targetSet T) ∧
      es_α.length ≤ 8 * n ∧
      y.mem (resBaseAddr n es.length) = es_α.length ∧
      HoldsEdges (resBaseAddr n es.length + 1) es_α y.mem ∧
      (∀ a < actBaseAddr n es.length, y.mem a = x.mem a) ∧
      y.regs cZero = 0 ∧ y.regs cOne = 1 ∧ y.regs cTwo = 2 ∧ y.regs cThree = 3 ∧
      y.regs rN = n ∧ y.regs rM = es.length ∧
      y.regs rActBase = actBaseAddr n es.length ∧
      y.regs rResBase = resBaseAddr n es.length ∧
      y.regs rAct2Base = act2BaseAddr n es.length ∧
      y.regs rOutBase = outBaseAddr n es.length ∧
      y.regs rWb = workBaseAddr n es.length :=
  let ⟨y, hy, es_α, hrest⟩ := algo1CoreCode_spec' hsub hW hes h2t h0 h1 h2 h3 hn hm hab hrb ha2b
    hob hwb hcnt hw0 hT hed hfit
  ⟨y, es_α, hy, hrest⟩

/-- Concrete Word-RAM `ExecWithin` specification for **Algorithm 2.1**. -/
theorem algo1WordRAM_execWithin_spec {w n C : ℕ} {W : ℕ → ℕ → ℕ}
    {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W) (hW : WorkspaceMono W)
    {T : Fin n → Bool} {es : List (ℕ × ℕ)}
    (hes : ValidEdges n es) (h2t : IsTwoTConnected (edgesToDigraph n es) (targetSet T))
    (hfit : Fits w (workBaseAddr n es.length + 3 + n + 2 * es.length + W n es.length)) :
    ∃ (y : Data 40) (es_α : List (ℕ × ℕ)),
      ExecWithin w (algo1WordRAMCode sub) (Data.init (encodeInstance n T es)) y
        (C * (es.length + 4) * (n + es.length + 1) + 21 * es.length ^ 2 +
          156 * es.length + 416 * n ^ 2 + 245 * n + 147) ∧
      ValidEdges n es_α ∧
      edgesToDigraph n es_α ≤ edgesToDigraph n es ∧
      IsTwoTConnected (edgesToDigraph n es_α) (targetSet T) ∧
      es_α.length ≤ 8 * n ∧
      y.regs rOutBase = outBaseAddr n es.length ∧
      outputList y.mem (outBaseAddr n es.length) = encodeEdgeList es_α := by
  suffices h : ∃ y : Data 40,
      ExecWithin w (algo1WordRAMCode sub) (Data.init (encodeInstance n T es)) y
        (C * (es.length + 4) * (n + es.length + 1) + 21 * es.length ^ 2 +
          156 * es.length + 416 * n ^ 2 + 245 * n + 147) ∧
      ∃ es_α : List (ℕ × ℕ),
        ValidEdges n es_α ∧
        edgesToDigraph n es_α ≤ edgesToDigraph n es ∧
        IsTwoTConnected (edgesToDigraph n es_α) (targetSet T) ∧
        es_α.length ≤ 8 * n ∧
        y.regs rOutBase = outBaseAddr n es.length ∧
        outputList y.mem (outBaseAddr n es.length) = encodeEdgeList es_α by
    obtain ⟨y, hy, es_α, hrest⟩ := h
    exact ⟨y, es_α, hy, hrest⟩
  let m := es.length
  refine WP.exists_execWithin (w := w) (c := algo1WordRAMCode sub) ?_
  unfold algo1WordRAMCode
  wram_call (setupAlgoCode_spec (w := w) (n := n) (T := T) (es := es) (hfit.of_le (by omega)))
    with x₁ ⟨hx1_mem, hx1_0, hx1_1, hx1_2, hx1_3, hx1_n, hx1_m, hx1_ab, hx1_rb, hx1_a2b,
      hx1_ob, hx1_wb, hx1_cnt, hx1_w0⟩
  have hx1_T : HoldsBoolVec 3 T x₁.mem := hx1_mem ▸ holdsBoolVec_init n T es
  have hx1_ed : HoldsEdges (3 + n) es x₁.mem := hx1_mem ▸ holdsEdges_init n T es
  wram_call (algo1CoreCode_spec' hsub hW hes h2t hx1_0 hx1_1 hx1_2 hx1_3 hx1_n
      hx1_m hx1_ab hx1_rb hx1_a2b hx1_ob hx1_wb hx1_cnt hx1_w0 hx1_T hx1_ed hfit)
    with x₂ ⟨es_α, hv, hle, h2t', hlen, hx2_len, hx2_ed, _, hx2_0, hx2_1, hx2_2, _, _, _, _,
      hx2_rb, _, hx2_ob, _⟩
  have hdisj_out : resBaseAddr n m + 1 + 2 * es_α.length ≤ outBaseAddr n m := by
    simp only [resBaseAddr_eq, outBaseAddr_eq]; omega
  have hfit_out : Fits w (outBaseAddr n m + 2 + 2 * es_α.length) :=
    hfit.of_le (by simp only [outBaseAddr_eq, workBaseAddr_eq]; omega)
  wram_call (copyResToOutCode_spec (w := w) (resBase := resBaseAddr n m)
    (outBase := outBaseAddr n m) hx2_0 hx2_1 hx2_2 hx2_rb hx2_ob hx2_len hx2_ed hdisj_out
    hfit_out) with y ⟨hy_out, _, hy_regs⟩
  refine ⟨by omega, es_α, hv, hle, h2t', hlen, ?_, hy_out⟩
  rw [hy_regs rOutBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), hx2_ob]

private lemma executesList_of_outList {w n m W_extra k : ℕ} {c : Code .standard 40}
    {input : List ℕ} {y : Data 40} {es_out : List (ℕ × ℕ)}
    (hexec : Exec w c (Data.init input) y k)
    (hy_ob : y.regs rOutBase = outBaseAddr n m)
    (hy_out : outputList y.mem (outBaseAddr n m) = encodeEdgeList es_out)
    (hbound : es_out.length ≤ 8 * n ∨ es_out.length ≤ m)
    (hfit : Fits w (workBaseAddr n m + 3 + n + 2 * m + W_extra)) :
    ExecutesList w (c.program rOutBase) (State.init input) (encodeEdgeList es_out) (k + 1) := by
  have hfit_out : Fits w (y.regs rOutBase + (outputList y.mem (y.regs rOutBase)).length) := by
    rw [hy_ob, hy_out, length_encodeEdgeList]
    refine hfit.of_le ?_
    simp only [outBaseAddr_eq, workBaseAddr_eq]
    rcases hbound with h | h <;> omega
  have hex := hexec.executesList rOutBase hfit_out
  rwa [hy_ob, hy_out] at hex

/-- **Theorem 2.4 (`main.tex:358-360`)** on `Cslib.WordRAM`: `algo1WordRAMProgram sub` halts on
`encodeInstance n T es` and outputs `encodeEdgeList es_α` for a `≤ 8n`-edge $2$-$T$-connected
spanning subgraph in at most `(6 * C + 200) * es.length ^ 2` Word-RAM instructions (charging
every step, including the final `halt`). -/
theorem algo1WordRAM_executesList_quadratic {w n C : ℕ} [Nontrivial (Fin n)] {W : ℕ → ℕ → ℕ}
    {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W) (hW : WorkspaceMono W)
    {T : Fin n → Bool} {es : List (ℕ × ℕ)}
    (hes : ValidEdges n es) (h2t : IsTwoTConnected (edgesToDigraph n es) (targetSet T))
    (hfit : Fits w (workBaseAddr n es.length + 3 + n + 2 * es.length + W n es.length)) :
    ∃ es_α t,
      ValidEdges n es_α ∧
      edgesToDigraph n es_α ≤ edgesToDigraph n es ∧
      IsTwoTConnected (edgesToDigraph n es_α) (targetSet T) ∧
      es_α.length ≤ 8 * n ∧
      ExecutesList w (algo1WordRAMProgram sub) (State.init (encodeInstance n T es))
        (encodeEdgeList es_α) t ∧
      t ≤ (6 * C + 200) * es.length ^ 2 := by
  obtain ⟨h3, h2n⟩ := two_mul_le_length_of_isTwoTConnected hes h2t
  obtain ⟨y, es_α, ⟨k, hk, hexec⟩, hv, hle, h2t', hlen, hy_ob, hy_out⟩ :=
    algo1WordRAM_execWithin_spec hsub hW hes h2t hfit
  have hex := executesList_of_outList hexec hy_ob hy_out (Or.inl hlen) hfit
  let m := es.length
  have hm6 : 6 ≤ m := by omega
  have hquad : k + 1 ≤ (6 * C + 200) * m ^ 2 := by
    have hc : C * (m + 4) * (n + m + 1) ≤ 6 * C * m ^ 2 := by
      have h1 : (m + 4) * (n + m + 1) ≤ 6 * m ^ 2 := by nlinarith
      calc C * (m + 4) * (n + m + 1) = C * ((m + 4) * (n + m + 1)) := by ring
        _ ≤ C * (6 * m ^ 2) := Nat.mul_le_mul_left C h1
        _ = 6 * C * m ^ 2 := by ring
    nlinarith
  exact ⟨es_α, k + 1, hv, hle, h2t', hlen, hex, hquad⟩

/-- **4-approximation guarantee (Theorem 2.3 + Theorem 2.4)** on `Cslib.WordRAM`: the subgraph
output by `algo1WordRAMProgram sub` in `O((C + 1) * m^2)` steps has at most `4 * arcCount E_O`
edges for any optimal M2TC solution `E_O`. -/
theorem algo1WordRAM_four_approximation {w n C : ℕ} [Nontrivial (Fin n)] {W : ℕ → ℕ → ℕ}
    {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W) (hW : WorkspaceMono W)
    {T : Fin n → Bool} {es : List (ℕ × ℕ)} {E_O : Digraph (Fin n)}
    (hes : ValidEdges n es) (h2t : IsTwoTConnected (edgesToDigraph n es) (targetSet T))
    (hOpt : IsOptimalM2TC (edgesToDigraph n es) E_O (targetSet T))
    (hfit : Fits w (workBaseAddr n es.length + 3 + n + 2 * es.length + W n es.length)) :
    ∃ es_α t,
      ValidEdges n es_α ∧
      edgesToDigraph n es_α ≤ edgesToDigraph n es ∧
      IsTwoTConnected (edgesToDigraph n es_α) (targetSet T) ∧
      es_α.length ≤ 4 * arcCount E_O ∧
      ExecutesList w (algo1WordRAMProgram sub) (State.init (encodeInstance n T es))
        (encodeEdgeList es_α) t ∧
      t ≤ (6 * C + 200) * es.length ^ 2 := by
  obtain ⟨es_α, t, hv, hle, h2t', hlen, hex, ht⟩ :=
    algo1WordRAM_executesList_quadratic hsub hW hes h2t hfit
  have h2n_opt : 2 * n ≤ arcCount E_O := by
    simpa [Fintype.card_fin] using
      two_mul_card_le_arcCount_of_isTwoTConnected (isOptimalM2TC_iff.mp hOpt).2.1
  exact ⟨es_α, t, hv, hle, h2t', by omega, hex, ht⟩

/-- Concrete Word-RAM `ExecWithin` specification for **Lemma 3.1** (`minimalTwoT`). -/
theorem minimalTwoTWordRAM_execWithin_spec {w n C : ℕ} {W : ℕ → ℕ → ℕ}
    {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W) (hW : WorkspaceMono W)
    {T : Fin n → Bool} {es : List (ℕ × ℕ)}
    (hes : ValidEdges n es) (h2t : IsTwoTConnected (edgesToDigraph n es) (targetSet T))
    (hfit : Fits w (workBaseAddr n es.length + 3 + n + 2 * es.length + W n es.length)) :
    ∃ (y : Data 40) (es_out : List (ℕ × ℕ)),
      ExecWithin w (minimalTwoTWordRAMCode sub) (Data.init (encodeInstance n T es)) y
        (es.length * (8 * n + 21 * es.length + C * (n + es.length + 1) + 17) +
          25 * es.length + 8 * n + 46) ∧
      ValidEdges n es_out ∧
      edgesToDigraph n es_out ≤ edgesToDigraph n es ∧
      IsMinimalTwoTConnected (edgesToDigraph n es_out) (targetSet T) ∧
      es_out.length ≤ es.length ∧
      y.regs rOutBase = outBaseAddr n es.length ∧
      outputList y.mem (outBaseAddr n es.length) = encodeEdgeList es_out := by
  suffices h : ∃ y : Data 40,
      ExecWithin w (minimalTwoTWordRAMCode sub) (Data.init (encodeInstance n T es)) y
        (es.length * (8 * n + 21 * es.length + C * (n + es.length + 1) + 17) +
          25 * es.length + 8 * n + 46) ∧
      ∃ es_out : List (ℕ × ℕ),
        ValidEdges n es_out ∧
        edgesToDigraph n es_out ≤ edgesToDigraph n es ∧
        IsMinimalTwoTConnected (edgesToDigraph n es_out) (targetSet T) ∧
        es_out.length ≤ es.length ∧
        y.regs rOutBase = outBaseAddr n es.length ∧
        outputList y.mem (outBaseAddr n es.length) = encodeEdgeList es_out by
    obtain ⟨y, hy, es_out, hrest⟩ := h
    exact ⟨y, es_out, hy, hrest⟩
  refine WP.exists_execWithin (w := w) (c := minimalTwoTWordRAMCode sub) ?_
  unfold minimalTwoTWordRAMCode
  rw [minimalTwoTLoopCode_def]
  wram_call (setupAlgoCode_spec (w := w) (n := n) (T := T) (es := es) (hfit.of_le (by omega)))
    with x₁ ⟨hx1_mem, hx1_0, hx1_1, hx1_2, hx1_3, hx1_n, hx1_m, hx1_ab, hx1_rb, hx1_a2b,
      hx1_ob, hx1_wb, _, _⟩
  have hx1_T : HoldsBoolVec 3 T x₁.mem := hx1_mem ▸ holdsBoolVec_init n T es
  have hx1_ed : HoldsEdges (3 + n) es x₁.mem := hx1_mem ▸ holdsEdges_init n T es
  have hloop3 : ∃ y, ExecWithin w (pruneTwoTLoopCode true sub) x₁ y
        (es.length * (8 * n + 21 * es.length + C * (n + es.length + 1) + 17) +
          25 * es.length + 22) ∧
      ∃ es_out, ValidEdges n es_out ∧ edgesToDigraph n es_out ≤ edgesToDigraph n es ∧
        IsMinimalTwoTConnected (edgesToDigraph n es_out) (targetSet T) ∧
        es_out.length ≤ es.length ∧
        outputList y.mem (outBaseAddr n es.length) = encodeEdgeList es_out ∧
        (∀ a < actBaseAddr n es.length, y.mem a = x₁.mem a) ∧
        (∀ r : Fin 40, 16 ≤ r.val → r ≠ rCntT → r ≠ rI → r ≠ rJ → r ≠ rK → r ≠ rPtr →
          r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → y.regs r = x₁.regs r) := by
    obtain ⟨y, es_out, he, hr⟩ := pruneTwoTLoopCode_spec (w := w) (n := n) (m := es.length)
      (cap := es.length) (C := C) true hsub hW hes le_rfl le_rfl (fun h ↦ by simp at h) h2t
      hx1_0 hx1_1 hx1_2 hx1_3 hx1_n hx1_m hx1_ab hx1_rb hx1_a2b hx1_ob hx1_wb hx1_T hx1_ed
      (fun h ↦ by simp at h) (fun _ ↦ rfl) hfit
    exact ⟨y, he, es_out, hr⟩
  wram_call hloop3
    with y ⟨es_out, hv, hle, hmin, hlen, hy_out, _, hy_regs⟩
  refine ⟨by omega, es_out, hv, hle, hmin, hlen, ?_, hy_out⟩
  rw [hy_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), hx1_ob]

/-- Quadratic `O((C + 1) * m^2)` Word-RAM running time for **Lemma 3.1** (`minimalTwoT`). -/
theorem minimalTwoTWordRAM_executesList_quadratic {w n C : ℕ} [Nontrivial (Fin n)]
    {W : ℕ → ℕ → ℕ} {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W)
    (hW : WorkspaceMono W) {T : Fin n → Bool} {es : List (ℕ × ℕ)}
    (hes : ValidEdges n es) (h2t : IsTwoTConnected (edgesToDigraph n es) (targetSet T))
    (hfit : Fits w (workBaseAddr n es.length + 3 + n + 2 * es.length + W n es.length)) :
    ∃ es_out t,
      ValidEdges n es_out ∧
      edgesToDigraph n es_out ≤ edgesToDigraph n es ∧
      IsMinimalTwoTConnected (edgesToDigraph n es_out) (targetSet T) ∧
      ExecutesList w (minimalTwoTWordRAMProgram sub) (State.init (encodeInstance n T es))
        (encodeEdgeList es_out) t ∧
      t ≤ (2 * C + 40) * es.length ^ 2 := by
  obtain ⟨h3, h2n⟩ := two_mul_le_length_of_isTwoTConnected hes h2t
  obtain ⟨y, es_out, ⟨k, hk, hexec⟩, hv, hle, hmin, hlen, hy_ob, hy_out⟩ :=
    minimalTwoTWordRAM_execWithin_spec hsub hW hes h2t hfit
  have hex := executesList_of_outList hexec hy_ob hy_out (Or.inr hlen) hfit
  let m := es.length
  have hm6 : 6 ≤ m := by omega
  have hquad : k + 1 ≤ (2 * C + 40) * m ^ 2 := by
    have hc : m * (C * (n + m + 1)) ≤ 2 * C * m ^ 2 := by
      have h1 : n + m + 1 ≤ 2 * m := by omega
      calc m * (C * (n + m + 1)) = C * (m * (n + m + 1)) := by ring
        _ ≤ C * (m * (2 * m)) := Nat.mul_le_mul_left C (Nat.mul_le_mul_left m h1)
        _ = 2 * C * m ^ 2 := by ring
    have hexp : m * (8 * n + 21 * m + C * (n + m + 1) + 17) =
        8 * m * n + 21 * m ^ 2 + m * (C * (n + m + 1)) + 17 * m := by ring
    nlinarith
  exact ⟨es_out, k + 1, hv, hle, hmin, hex, hquad⟩

/-- **Lemma 3.1 (`def:minimal2tappalgorithm`, `main.tex:369-374`)** on `Cslib.WordRAM`: if every
minimal $2$-$T$-connected digraph on `Fin n` has at most `r * n` edges (`1 < r`), then
`minimalTwoTWordRAMProgram sub` outputs an `(r / 2)`-approximate minimal $2$-$T$-connected spanning
subgraph in `≤ (2 * C + 40) * es.length ^ 2` Word-RAM instructions. -/
theorem minimalTwoTWordRAM_approx_of_edge_bound {w n C : ℕ} [Nontrivial (Fin n)]
    {W : ℕ → ℕ → ℕ} {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W)
    (hW : WorkspaceMono W) {T : Fin n → Bool} {r : ℝ} (hr : 1 < r)
    (hbound : ∀ H : Digraph (Fin n), IsMinimalTwoTConnected H (targetSet T) →
      (arcCount H : ℝ) ≤ r * (n : ℝ))
    {es : List (ℕ × ℕ)} {E_O : Digraph (Fin n)}
    (hes : ValidEdges n es) (h2t : IsTwoTConnected (edgesToDigraph n es) (targetSet T))
    (hOpt : IsOptimalM2TC (edgesToDigraph n es) E_O (targetSet T))
    (hfit : Fits w (workBaseAddr n es.length + 3 + n + 2 * es.length + W n es.length)) :
    ∃ es_out t,
      ValidEdges n es_out ∧
      edgesToDigraph n es_out ≤ edgesToDigraph n es ∧
      IsMinimalTwoTConnected (edgesToDigraph n es_out) (targetSet T) ∧
      (es_out.length : ℝ) ≤ (r / 2) * (arcCount E_O : ℝ) ∧
      ExecutesList w (minimalTwoTWordRAMProgram sub) (State.init (encodeInstance n T es))
        (encodeEdgeList es_out) t ∧
      t ≤ (2 * C + 40) * es.length ^ 2 := by
  obtain ⟨es_out, t, hv, hle, hmin, hex, ht⟩ :=
    minimalTwoTWordRAM_executesList_quadratic hsub hW hes h2t hfit
  have h1 : (es_out.length : ℝ) ≤ r * (n : ℝ) := by
    rw [← arcCount_edgesToDigraph hv]
    exact hbound (edgesToDigraph n es_out) hmin
  have h2_nat : 2 * n ≤ arcCount E_O := by
    simpa [Fintype.card_fin] using
      two_mul_card_le_arcCount_of_isTwoTConnected (isOptimalM2TC_iff.mp hOpt).2.1
  have h2 : 2 * (n : ℝ) ≤ (arcCount E_O : ℝ) := by exact_mod_cast h2_nat
  have hr_nonneg : 0 ≤ r := by linarith
  have happrox : (es_out.length : ℝ) ≤ (r / 2) * (arcCount E_O : ℝ) := by nlinarith
  exact ⟨es_out, t, hv, hle, hmin, happrox, hex, ht⟩

/-- **Lines 2–5 of Algorithm 4.1 (`main.tex:400`)** on `Cslib.WordRAM`: running `pruneTwoTOnResCode`
on a `≤ 8n`-edge $2$-$T$-connected subgraph buffer takes `O((C + 1) * n * (n + m))` instructions
(specifically `≤ (72 * C + 1800) * n * (n + m + 1)`). -/
theorem algo2_pruning_execWithin_n_nm {w n m C : ℕ} {W : ℕ → ℕ → ℕ}
    {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W) (hW : WorkspaceMono W)
    {T : Fin n → Bool} {es_α : List (ℕ × ℕ)} {x : Data 40}
    (hes_α : ValidEdges n es_α) (hlen_α : es_α.length ≤ 8 * n) (hle_m : es_α.length ≤ m)
    (h2t_α : IsTwoTConnected (edgesToDigraph n es_α) (targetSet T))
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2) (h3 : x.regs cThree = 3)
    (hn : x.regs rN = n) (hm : x.regs rM = m)
    (hab : x.regs rActBase = actBaseAddr n m)
    (hrb : x.regs rResBase = resBaseAddr n m)
    (ha2b : x.regs rAct2Base = act2BaseAddr n m)
    (hob : x.regs rOutBase = outBaseAddr n m)
    (hwb : x.regs rWb = workBaseAddr n m)
    (hT : HoldsBoolVec 3 T x.mem)
    (hlen_mem : x.mem (resBaseAddr n m) = es_α.length)
    (hed : HoldsEdges (resBaseAddr n m + 1) es_α x.mem)
    (hfit : Fits w (workBaseAddr n m + 3 + n + 2 * m + W n m)) :
    ∃ (y : Data 40) (es_out : List (ℕ × ℕ)),
      ExecWithin w (pruneTwoTOnResCode sub) x y
        ((72 * C + 1800) * n * (n + m + 1) + 22) ∧
      ValidEdges n es_out ∧
      edgesToDigraph n es_out ≤ edgesToDigraph n es_α ∧
      IsMinimalTwoTConnected (edgesToDigraph n es_out) (targetSet T) ∧
      es_out.length ≤ 8 * n ∧
      y.regs rOutBase = outBaseAddr n m ∧
      outputList y.mem (outBaseAddr n m) = encodeEdgeList es_out := by
  suffices h : ∃ y : Data 40,
      ExecWithin w (pruneTwoTOnResCode sub) x y
        ((72 * C + 1800) * n * (n + m + 1) + 22) ∧
      ∃ es_out : List (ℕ × ℕ),
        ValidEdges n es_out ∧
        edgesToDigraph n es_out ≤ edgesToDigraph n es_α ∧
        IsMinimalTwoTConnected (edgesToDigraph n es_out) (targetSet T) ∧
        es_out.length ≤ 8 * n ∧
        y.regs rOutBase = outBaseAddr n m ∧
        outputList y.mem (outBaseAddr n m) = encodeEdgeList es_out by
    obtain ⟨y, hy, es_out, hrest⟩ := h
    exact ⟨y, es_out, hy, hrest⟩
  rw [pruneTwoTOnResCode_def]
  obtain ⟨y, es_out, hex, hv, hle, hmin, hlen, hy_out, _, hy_regs⟩ :=
    pruneTwoTLoopCode_spec (w := w) (n := n) (m := m) (cap := min m (8 * n)) (C := C) false hsub
      hW hes_α (le_min hle_m hlen_α) (Nat.min_le_left _ _) (fun _ ↦ Nat.min_le_right _ _) h2t_α
      h0 h1 h2 h3 hn hm hab hrb ha2b hob hwb hT hed (fun _ ↦ hlen_mem) (fun h ↦ by simp at h) hfit
  have htime : es_α.length * (8 * n + 21 * es_α.length + C * (n + es_α.length + 1) + 17) +
      25 * es_α.length + 22 ≤ (72 * C + 1800) * n * (n + m + 1) + 22 := by
    have hc : es_α.length * (C * (n + es_α.length + 1)) ≤ 72 * C * n * (n + m + 1) := by
      have h1' : n + es_α.length + 1 ≤ 9 * (n + m + 1) := by omega
      have h2' : es_α.length * (n + es_α.length + 1) ≤ 72 * n * (n + m + 1) := by
        nlinarith only [hlen_α, hle_m]
      calc es_α.length * (C * (n + es_α.length + 1)) =
            C * (es_α.length * (n + es_α.length + 1)) := by ring
        _ ≤ C * (72 * n * (n + m + 1)) := Nat.mul_le_mul_left C h2'
        _ = 72 * C * n * (n + m + 1) := by ring
    have hpoly : es_α.length * (8 * n + 21 * es_α.length + 17) + 25 * es_α.length ≤
        1800 * n * (n + m + 1) := by nlinarith only [hlen_α, hle_m]
    have hexp : es_α.length * (8 * n + 21 * es_α.length + C * (n + es_α.length + 1) + 17) +
        25 * es_α.length =
        es_α.length * (8 * n + 21 * es_α.length + 17) + 25 * es_α.length +
        es_α.length * (C * (n + es_α.length + 1)) := by ring
    have hfull : (72 * C + 1800) * n * (n + m + 1) =
        72 * C * n * (n + m + 1) + 1800 * n * (n + m + 1) := by ring
    omega
  refine ⟨y, hex.mono htime, es_out, hv, hle, hmin, hlen.trans hlen_α, ?_, hy_out⟩
  rw [hy_regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), hob]

/-- Concrete Word-RAM `ExecWithin` specification for **Algorithm 4.1** (`algo2`). -/
theorem algo2WordRAM_execWithin_spec {w n C : ℕ} {W : ℕ → ℕ → ℕ}
    {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W) (hW : WorkspaceMono W)
    {T : Fin n → Bool} {es : List (ℕ × ℕ)}
    (hes : ValidEdges n es) (h2t : IsTwoTConnected (edgesToDigraph n es) (targetSet T))
    (hfit : Fits w (workBaseAddr n es.length + 3 + n + 2 * es.length + W n es.length)) :
    ∃ (y : Data 40) (es_out : List (ℕ × ℕ)),
      ExecWithin w (algo2WordRAMCode sub) (Data.init (encodeInstance n T es)) y
        (C * (es.length + 4) * (n + es.length + 1) + (72 * C + 1800) * n * (n + es.length + 1) +
          21 * es.length ^ 2 + 142 * es.length + 416 * n ^ 2 + 133 * n + 160) ∧
      ValidEdges n es_out ∧
      edgesToDigraph n es_out ≤ edgesToDigraph n es ∧
      IsMinimalTwoTConnected (edgesToDigraph n es_out) (targetSet T) ∧
      es_out.length ≤ 8 * n ∧
      y.regs rOutBase = outBaseAddr n es.length ∧
      outputList y.mem (outBaseAddr n es.length) = encodeEdgeList es_out := by
  suffices h : ∃ y : Data 40,
      ExecWithin w (algo2WordRAMCode sub) (Data.init (encodeInstance n T es)) y
        (C * (es.length + 4) * (n + es.length + 1) + (72 * C + 1800) * n * (n + es.length + 1) +
          21 * es.length ^ 2 + 142 * es.length + 416 * n ^ 2 + 133 * n + 160) ∧
      ∃ es_out : List (ℕ × ℕ),
        ValidEdges n es_out ∧
        edgesToDigraph n es_out ≤ edgesToDigraph n es ∧
        IsMinimalTwoTConnected (edgesToDigraph n es_out) (targetSet T) ∧
        es_out.length ≤ 8 * n ∧
        y.regs rOutBase = outBaseAddr n es.length ∧
        outputList y.mem (outBaseAddr n es.length) = encodeEdgeList es_out by
    obtain ⟨y, hy, es_out, hrest⟩ := h
    exact ⟨y, es_out, hy, hrest⟩
  let m := es.length
  refine WP.exists_execWithin (w := w) (c := algo2WordRAMCode sub) ?_
  unfold algo2WordRAMCode
  wram_call (setupAlgoCode_spec (w := w) (n := n) (T := T) (es := es) (hfit.of_le (by omega)))
    with x₁ ⟨hx1_mem, hx1_0, hx1_1, hx1_2, hx1_3, hx1_n, hx1_m, hx1_ab, hx1_rb, hx1_a2b,
      hx1_ob, hx1_wb, hx1_cnt, hx1_w0⟩
  have hx1_T : HoldsBoolVec 3 T x₁.mem := hx1_mem ▸ holdsBoolVec_init n T es
  have hx1_ed : HoldsEdges (3 + n) es x₁.mem := hx1_mem ▸ holdsEdges_init n T es
  wram_call (algo1CoreCode_spec' hsub hW hes h2t hx1_0 hx1_1 hx1_2 hx1_3 hx1_n
      hx1_m hx1_ab hx1_rb hx1_a2b hx1_ob hx1_wb hx1_cnt hx1_w0 hx1_T hx1_ed hfit)
    with x₂ ⟨es_α, hvα, hleα, h2tα, hlenα, hx2_len, hx2_ed, hx2_frame, hx2_0, hx2_1, hx2_2,
      hx2_3, hx2_n, hx2_m, hx2_ab, hx2_rb, hx2_a2b, hx2_ob, hx2_wb⟩
  have hx2_T : HoldsBoolVec 3 T x₂.mem := fun v ↦ by
    rw [hx2_frame _ (by simp [actBaseAddr_eq]; omega)]
    exact hx1_T v
  have hlen_le_m : es_α.length ≤ m := by
    calc es_α.length ≤ arcCount (edgesToDigraph n es_α) := by rw [arcCount_edgesToDigraph hvα]
      _ ≤ arcCount (edgesToDigraph n es) := arcCount_mono hleα
      _ = m := arcCount_edgesToDigraph hes
  have hloop4 : ∃ y, ExecWithin w (pruneTwoTLoopCode false sub) x₂ y
        (es_α.length * (8 * n + 21 * es_α.length + C * (n + es_α.length + 1) + 17) +
          25 * es_α.length + 22) ∧
      ∃ es_out, ValidEdges n es_out ∧ edgesToDigraph n es_out ≤ edgesToDigraph n es_α ∧
        IsMinimalTwoTConnected (edgesToDigraph n es_out) (targetSet T) ∧
        es_out.length ≤ es_α.length ∧
        outputList y.mem (outBaseAddr n m) = encodeEdgeList es_out ∧
        (∀ a < if false = true then actBaseAddr n m else act2BaseAddr n m,
          y.mem a = x₂.mem a) ∧
        (∀ r : Fin 40, 16 ≤ r.val → r ≠ rCntT → r ≠ rI → r ≠ rJ → r ≠ rK → r ≠ rPtr →
          r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 → y.regs r = x₂.regs r) := by
    obtain ⟨y, es_out, he, hr⟩ := pruneTwoTLoopCode_spec (w := w) (n := n) (m := m)
      (cap := min m (8 * n)) (C := C) false hsub hW hvα (le_min hlen_le_m hlenα)
      (Nat.min_le_left _ _) (fun _ ↦ Nat.min_le_right _ _) h2tα hx2_0 hx2_1 hx2_2 hx2_3
      hx2_n hx2_m hx2_ab hx2_rb hx2_a2b hx2_ob hx2_wb hx2_T hx2_ed (fun _ ↦ hx2_len)
      (fun h ↦ by simp at h) hfit
    exact ⟨y, he, es_out, hr⟩
  wram_call hloop4
    with y ⟨es_out, hv, hle, hmin, hlen, hy_out, _, hy_regs⟩
  have hprune_time :
      es_α.length * (8 * n + 21 * es_α.length + C * (n + es_α.length + 1) + 17) +
        25 * es_α.length + 22 ≤ (72 * C + 1800) * n * (n + m + 1) + 22 := by
    have hc : es_α.length * (C * (n + es_α.length + 1)) ≤ 72 * C * n * (n + m + 1) := by
      have h1' : n + es_α.length + 1 ≤ 9 * (n + m + 1) := by omega
      have h2' : es_α.length * (n + es_α.length + 1) ≤ 72 * n * (n + m + 1) := by
        nlinarith only [hlenα, hlen_le_m]
      calc es_α.length * (C * (n + es_α.length + 1)) =
            C * (es_α.length * (n + es_α.length + 1)) := by ring
        _ ≤ C * (72 * n * (n + m + 1)) := Nat.mul_le_mul_left C h2'
        _ = 72 * C * n * (n + m + 1) := by ring
    have hpoly : es_α.length * (8 * n + 21 * es_α.length + 17) + 25 * es_α.length ≤
        1800 * n * (n + m + 1) := by
      nlinarith only [hlenα, hlen_le_m]
    have hexp : es_α.length * (8 * n + 21 * es_α.length + C * (n + es_α.length + 1) + 17) +
        25 * es_α.length =
        es_α.length * (8 * n + 21 * es_α.length + 17) + 25 * es_α.length +
        es_α.length * (C * (n + es_α.length + 1)) := by ring
    have hfull : (72 * C + 1800) * n * (n + m + 1) =
        72 * C * n * (n + m + 1) + 1800 * n * (n + m + 1) := by ring
    omega
  dsimp only [m] at hprune_time
  refine ⟨by omega, es_out, hv, hle.trans hleα, hmin, hlen.trans hlenα, ?_, hy_out⟩
  rw [hy_regs rOutBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), hx2_ob]

/-- **Theorem 4.2 (`main.tex:396-398`)** on `Cslib.WordRAM`: `algo2WordRAMProgram sub` halts on
`encodeInstance n T es` and outputs `encodeEdgeList es_out` for a minimal `≤ 8n`-edge
$2$-$T$-connected spanning subgraph in at most `(78 * C + 2000) * es.length ^ 2` Word-RAM
instructions (charging 100% of steps, including lines 2–5 in `O((C + 1) * n * (n + m))` and the
final `halt`). -/
theorem algo2WordRAM_executesList_quadratic {w n C : ℕ} [Nontrivial (Fin n)] {W : ℕ → ℕ → ℕ}
    {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W) (hW : WorkspaceMono W)
    {T : Fin n → Bool} {es : List (ℕ × ℕ)}
    (hes : ValidEdges n es) (h2t : IsTwoTConnected (edgesToDigraph n es) (targetSet T))
    (hfit : Fits w (workBaseAddr n es.length + 3 + n + 2 * es.length + W n es.length)) :
    ∃ es_out t,
      ValidEdges n es_out ∧
      edgesToDigraph n es_out ≤ edgesToDigraph n es ∧
      IsMinimalTwoTConnected (edgesToDigraph n es_out) (targetSet T) ∧
      es_out.length ≤ 8 * n ∧
      ExecutesList w (algo2WordRAMProgram sub) (State.init (encodeInstance n T es))
        (encodeEdgeList es_out) t ∧
      t ≤ (78 * C + 2000) * es.length ^ 2 := by
  obtain ⟨h3, h2n⟩ := two_mul_le_length_of_isTwoTConnected hes h2t
  obtain ⟨y, es_out, ⟨k, hk, hexec⟩, hv, hle, hmin, hlen, hy_ob, hy_out⟩ :=
    algo2WordRAM_execWithin_spec hsub hW hes h2t hfit
  have hex := executesList_of_outList hexec hy_ob hy_out (Or.inl hlen) hfit
  let m := es.length
  have hm6 : 6 ≤ m := by omega
  have hquad : k + 1 ≤ (78 * C + 2000) * m ^ 2 := by
    have hc1 : C * (m + 4) * (n + m + 1) ≤ 6 * C * m ^ 2 := by
      have h1 : (m + 4) * (n + m + 1) ≤ 6 * m ^ 2 := by nlinarith
      calc C * (m + 4) * (n + m + 1) = C * ((m + 4) * (n + m + 1)) := by ring
        _ ≤ C * (6 * m ^ 2) := Nat.mul_le_mul_left C h1
        _ = 6 * C * m ^ 2 := by ring
    have hc2 : 72 * C * n * (n + m + 1) ≤ 72 * C * m ^ 2 := by
      have h2 : n * (n + m + 1) ≤ m ^ 2 := by nlinarith
      calc 72 * C * n * (n + m + 1) = 72 * C * (n * (n + m + 1)) := by ring
        _ ≤ 72 * C * m ^ 2 := Nat.mul_le_mul_left (72 * C) h2
    have hsplit : (72 * C + 1800) * n * (n + m + 1) =
        72 * C * n * (n + m + 1) + 1800 * n * (n + m + 1) := by ring
    nlinarith
  exact ⟨es_out, k + 1, hv, hle, hmin, hlen, hex, hquad⟩

/-- **4-approximation guarantee for Algorithm 4.1** on `Cslib.WordRAM`: `algo2WordRAMProgram sub`
outputs a minimal $2$-$T$-connected spanning subgraph of at most `4 * arcCount E_O` edges in at
most `(78 * C + 2000) * es.length ^ 2` Word-RAM instructions. -/
theorem algo2WordRAM_four_approximation {w n C : ℕ} [Nontrivial (Fin n)] {W : ℕ → ℕ → ℕ}
    {sub : M2TCWordRAMSubroutines} (hsub : SubroutineSpecFor sub n C W) (hW : WorkspaceMono W)
    {T : Fin n → Bool} {es : List (ℕ × ℕ)} {E_O : Digraph (Fin n)}
    (hes : ValidEdges n es) (h2t : IsTwoTConnected (edgesToDigraph n es) (targetSet T))
    (hOpt : IsOptimalM2TC (edgesToDigraph n es) E_O (targetSet T))
    (hfit : Fits w (workBaseAddr n es.length + 3 + n + 2 * es.length + W n es.length)) :
    ∃ es_out t,
      ValidEdges n es_out ∧
      edgesToDigraph n es_out ≤ edgesToDigraph n es ∧
      IsMinimalTwoTConnected (edgesToDigraph n es_out) (targetSet T) ∧
      es_out.length ≤ 4 * arcCount E_O ∧
      ExecutesList w (algo2WordRAMProgram sub) (State.init (encodeInstance n T es))
        (encodeEdgeList es_out) t ∧
      t ≤ (78 * C + 2000) * es.length ^ 2 := by
  obtain ⟨es_out, t, hv, hle, hmin, hlen, hex, ht⟩ :=
    algo2WordRAM_executesList_quadratic hsub hW hes h2t hfit
  have h2n_opt : 2 * n ≤ arcCount E_O := by
    simpa [Fintype.card_fin] using
      two_mul_card_le_arcCount_of_isTwoTConnected (isOptimalM2TC_iff.mp hOpt).2.1
  exact ⟨es_out, t, hv, hle, hmin, by omega, hex, ht⟩

end AlgoCode

end

end Papers.arxiv_2409_19773
