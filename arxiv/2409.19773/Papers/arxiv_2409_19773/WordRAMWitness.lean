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

public import Papers.arxiv_2409_19773.WordRAMAlgos
import Papers.arxiv_2409_19773.Algorithms
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Word-RAM Joint Non-Vacuity Witness on `K₃`

This module constructs an explicit, computable `M2TCWordRAMSubroutines` realization `sub3` on
`3`-vertex digraphs (`Fin 3`, satisfying `[Nontrivial (Fin 3)]` and `3 ≤ |V|`) and proves
`SubroutineSpecFor sub3 3 30 (fun _ m' ↦ 2 * m' + 16)`. It thereby instantiates all headline
Word-RAM theorems of `WordRAMAlgos.lean` (`algo1WordRAM_executesList_quadratic`,
`algo1WordRAM_four_approximation`, `minimalTwoTWordRAM_executesList_quadratic`,
`minimalTwoTWordRAM_approx_of_edge_bound`, `algo2_pruning_execWithin_n_nm`,
`algo2WordRAM_executesList_quadratic`, and `algo2WordRAM_four_approximation`) non-vacuously on
`K₃` across all target sets `T : Fin 3 → Bool`.
-/

open Cslib.WordRAM Relation Set TauCeti

namespace Papers.arxiv_2409_19773

public section

section WitnessK3

private def k3Edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]

private theorem validEdges_k3Edges : ValidEdges 3 k3Edges := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [k3Edges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · decide

private theorem isTwoVertexConnected_k3 :
    IsTwoVertexConnected (edgesToDigraph 3 k3Edges) := by
  have hsc : IsStronglyConnected (edgesToDigraph 3 k3Edges) :=
    isStronglyConnected_iff.mpr fun u v ↦ by
      by_cases huv : u = v
      · subst huv; exact ReflTransGen.refl
      · refine ReflTransGen.single ?_
        fin_cases u <;> fin_cases v <;> simp_all [edgesToDigraph_adj, k3Edges]
  refine isTwoVertexConnected_iff.mpr ⟨hsc, by simp, fun w hsap ↦ ?_⟩
  have hnot := (isStrongArticulationPoint_iff.mp hsap).2
  refine hnot (isStronglyConnected_iff.mpr fun a b ↦ ?_)
  by_cases hab : a = b
  · subst hab; exact ReflTransGen.refl
  · refine ReflTransGen.single (Digraph.induce_adj.mpr ?_)
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    have hne : a ≠ b := fun h ↦ hab (Subtype.ext h)
    fin_cases a <;> fin_cases b <;> simp_all [edgesToDigraph_adj, k3Edges]

private theorem isMinimalTwoVertexConnected_k3 :
    IsMinimalTwoVertexConnected (edgesToDigraph 3 k3Edges) := by
  refine isMinimalTwoVertexConnected_iff.mpr ⟨isTwoVertexConnected_k3, fun u v huv hdel ↦ ?_⟩
  have huv_ne : u ≠ v := by
    fin_cases u <;> fin_cases v <;> simp_all [edgesToDigraph_adj, k3Edges]
  have ⟨w, hwu, hwv⟩ : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
    fin_cases u <;> fin_cases v <;> first
      | contradiction
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
  have hnot := (isTwoVertexConnected_iff.mp hdel).2.2 w
  have hsc := (isTwoVertexConnected_iff.mp hdel).1
  apply hnot
  refine isStrongArticulationPoint_iff.mpr ⟨hsc, fun hsc_w ↦ ?_⟩
  have hreach : ReflTransGen
      ((edgesToDigraph 3 k3Edges \ edgeDigraph u v).induce ({w}ᶜ : Set (Fin 3))).Adj
      ⟨u, hwu.symm⟩ ⟨v, hwv.symm⟩ :=
    isStronglyConnected_iff.mp hsc_w ⟨u, hwu.symm⟩ ⟨v, hwv.symm⟩
  have hstep : ∃ z : ↑({w}ᶜ : Set (Fin 3)),
      z ≠ ⟨u, hwu.symm⟩ ∧
      ((edgesToDigraph 3 k3Edges \ edgeDigraph u v).induce ({w}ᶜ : Set (Fin 3))).Adj
        ⟨u, hwu.symm⟩ z := by
    have hne_uv : (⟨u, hwu.symm⟩ : ↑({w}ᶜ : Set (Fin 3))) ≠ ⟨v, hwv.symm⟩ := fun h ↦
      huv_ne (congrArg Subtype.val h)
    have haux : ∀ d : ↑({w}ᶜ : Set (Fin 3)), d ≠ ⟨u, hwu.symm⟩ →
        ReflTransGen
          ((edgesToDigraph 3 k3Edges \ edgeDigraph u v).induce ({w}ᶜ : Set (Fin 3))).Adj
          ⟨u, hwu.symm⟩ d →
        ∃ z : ↑({w}ᶜ : Set (Fin 3)), z ≠ ⟨u, hwu.symm⟩ ∧
          ((edgesToDigraph 3 k3Edges \ edgeDigraph u v).induce ({w}ᶜ : Set (Fin 3))).Adj
            ⟨u, hwu.symm⟩ z := by
      intro d hdu hr
      induction hr with
      | refl => exact absurd rfl hdu
      | @tail b c _ hbc ih =>
        by_cases hbu : b = ⟨u, hwu.symm⟩
        · subst hbu; exact ⟨c, hdu, hbc⟩
        · exact ih hbu
    exact haux ⟨v, hwv.symm⟩ hne_uv.symm hreach
  obtain ⟨z, hz_ne, hz_adj⟩ := hstep
  have hzw : z.1 ≠ w := z.2
  have hzu : z.1 ≠ u := fun h ↦ hz_ne (Subtype.ext h)
  have hz_v : z.1 = v := by
    have h1 : z.1.1 ≠ w.1 := fun h ↦ z.2 (Fin.ext h)
    have h2 : z.1.1 ≠ u.1 := fun h ↦ hzu (Fin.ext h)
    have h3 : w.1 ≠ u.1 := fun h ↦ hwu (Fin.ext h)
    have h4 : w.1 ≠ v.1 := fun h ↦ hwv (Fin.ext h)
    have h5 : u.1 ≠ v.1 := fun h ↦ huv_ne (Fin.ext h)
    have hzlt := z.1.isLt; have hult := u.isLt; have hvlt := v.isLt; have hwlt := w.isLt
    exact Fin.ext (by omega)
  have hadj : (edgesToDigraph 3 k3Edges \ edgeDigraph u v).Adj u v :=
    hz_v ▸ Digraph.induce_adj.mp hz_adj
  exact hadj.2 ⟨rfl, rfl⟩

private theorem adj_of_isTwoEdgeConnected_fin3 {es : List (ℕ × ℕ)}
    (h2e : IsTwoEdgeConnected (edgesToDigraph 3 es)) {u v : Fin 3} (huv : u ≠ v) :
    (u.val, v.val) ∈ es := by
  obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by
    fin_cases u <;> fin_cases v <;> first
      | contradiction
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
  have hsc := (isTwoEdgeConnected_iff.mp h2e).1
  have hdel := (isTwoEdgeConnected_iff.mp h2e).2
  have hreach : ReflTransGen (edgesToDigraph 3 es \ edgeDigraph u w).Adj u v := by
    by_cases huw : (edgesToDigraph 3 es).Adj u w
    · exact isStronglyConnected_iff.mp (hdel u w huw) u v
    · exact ReflTransGen.mono (fun a b hab ↦ ⟨hab, fun ⟨ha, hb⟩ ↦ huw (ha ▸ hb ▸ hab)⟩)
        u v (isStronglyConnected_iff.mp hsc u v)
  have hstep : ∃ x : Fin 3, x ≠ u ∧ (edgesToDigraph 3 es \ edgeDigraph u w).Adj u x := by
    clear hwu hwv hsc hdel
    induction hreach with
    | refl => exact absurd rfl huv
    | @tail b c _ hbc ih =>
      by_cases hbu : b = u
      · subst hbu; exact ⟨c, fun h ↦ huv h.symm, hbc⟩
      · exact ih (Ne.symm hbu)
  obtain ⟨x, hxu, hx_adj⟩ := hstep
  have hxw : x ≠ w := fun h ↦ hx_adj.2 ⟨rfl, h⟩
  have hxv : x = v := by
    fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases w <;> simp_all
  exact hxv ▸ hx_adj.1

private theorem isTwoEdgeConnected_fin3_iff (es : List (ℕ × ℕ)) :
    IsTwoEdgeConnected (edgesToDigraph 3 es) ↔ ∀ p ∈ k3Edges, p ∈ es := by
  constructor
  · intro h2e p hp
    simp only [k3Edges, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact adj_of_isTwoEdgeConnected_fin3 h2e (u := 0) (v := 1) (by decide)
    · exact adj_of_isTwoEdgeConnected_fin3 h2e (u := 0) (v := 2) (by decide)
    · exact adj_of_isTwoEdgeConnected_fin3 h2e (u := 1) (v := 0) (by decide)
    · exact adj_of_isTwoEdgeConnected_fin3 h2e (u := 1) (v := 2) (by decide)
    · exact adj_of_isTwoEdgeConnected_fin3 h2e (u := 2) (v := 0) (by decide)
    · exact adj_of_isTwoEdgeConnected_fin3 h2e (u := 2) (v := 1) (by decide)
  · intro hall
    have hle : edgesToDigraph 3 k3Edges ≤ edgesToDigraph 3 es := fun u v huv ↦
      hall (u.val, v.val) huv
    exact (isTwoVertexConnected_k3.mono hle).isTwoEdgeConnected

private theorem isTwoTConnected_fin3_iff (es : List (ℕ × ℕ)) (T : Set (Fin 3)) :
    IsTwoTConnected (edgesToDigraph 3 es) T ↔ ∀ p ∈ k3Edges, p ∈ es := by
  constructor
  · intro h2t
    exact (isTwoEdgeConnected_fin3_iff es).mp (isTwoTConnected_iff.mp h2t).1
  · intro hall
    have hle : edgesToDigraph 3 k3Edges ≤ edgesToDigraph 3 es := fun u v huv ↦
      hall (u.val, v.val) huv
    have h2v := isTwoVertexConnected_k3.mono hle
    exact isTwoTConnected_iff.mpr
      ⟨h2v.isTwoEdgeConnected, fun w _ ↦ (isTwoVertexConnected_iff.mp h2v).2.2 w⟩

namespace Sub3Reg
private abbrev rZero : Fin 16 := ⟨3, by decide⟩
private abbrev rOne : Fin 16 := ⟨4, by decide⟩
private abbrev rTwo : Fin 16 := ⟨5, by decide⟩
private abbrev rLen : Fin 16 := ⟨6, by decide⟩
private abbrev rI : Fin 16 := ⟨7, by decide⟩
private abbrev rPtr : Fin 16 := ⟨8, by decide⟩
private abbrev rU : Fin 16 := ⟨9, by decide⟩
private abbrev r01 : Fin 16 := ⟨10, by decide⟩
private abbrev r02 : Fin 16 := ⟨11, by decide⟩
private abbrev r10 : Fin 16 := ⟨12, by decide⟩
private abbrev r12 : Fin 16 := ⟨13, by decide⟩
private abbrev r20 : Fin 16 := ⟨14, by decide⟩
private abbrev r21 : Fin 16 := ⟨15, by decide⟩
end Sub3Reg

open Sub3Reg in
private def scanAdj3Code (off : ℕ) : Code .standard 16 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rTwo ← #2;
    rPtr ← SubReg.wb + rOne;
    rLen ← *rPtr;
    rI ← #0;
    r01 ← #0; r02 ← #0; r10 ← #0; r12 ← #0; r20 ← #0; r21 ← #0;
    while rI < rLen do [
      rPtr ← #off;
      rPtr ← SubReg.wb + rPtr;
      rPtr ← rPtr + rI;
      rPtr ← rPtr + rI;
      rU ← *rPtr;
      rPtr ← rPtr + rOne;
      rPtr ← *rPtr;
      if rU = rZero then [
        if rPtr = rOne then [ r01 ← rOne ] else [
          if rPtr = rTwo then [ r02 ← rOne ] else [ rPtr ← rZero ]
        ]
      ] else [
        if rU = rOne then [
          if rPtr = rZero then [ r10 ← rOne ] else [
            if rPtr = rTwo then [ r12 ← rOne ] else [ rPtr ← rZero ]
          ]
        ] else [
          if rU = rTwo then [
            if rPtr = rZero then [ r20 ← rOne ] else [
              if rPtr = rOne then [ r21 ← rOne ] else [ rPtr ← rZero ]
            ]
          ] else [ rPtr ← rZero ]
        ]
      ];
      rI ← rI + rOne
    ]
  ]

open Sub3Reg in
private theorem scanAdj3Code_spec {w wb off : ℕ} {es : List (ℕ × ℕ)} {x : Data 16}
    (hoff : 2 ≤ off) (hwb : x.regs SubReg.wb = wb)
    (hlen : x.mem (wb + 1) = es.length)
    (hed : HoldsEdges (wb + off) es x.mem)
    (hfit : Fits w (wb + off + 2 * es.length)) :
    ∃ y, ExecWithin w (scanAdj3Code off) x y (20 * es.length + 14) ∧
      y.mem = x.mem ∧
      y.regs SubReg.wb = wb ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧
      y.regs rLen = es.length ∧
      (y.regs r01 = 1 ↔ (0, 1) ∈ es) ∧
      (y.regs r02 = 1 ↔ (0, 2) ∈ es) ∧
      (y.regs r10 = 1 ↔ (1, 0) ∈ es) ∧
      (y.regs r12 = 1 ↔ (1, 2) ∈ es) ∧
      (y.regs r20 = 1 ↔ (2, 0) ∈ es) ∧
      (y.regs r21 = 1 ↔ (2, 1) ∈ es) ∧
      y.regs r01 ≤ 1 ∧ y.regs r02 ≤ 1 ∧
      y.regs r10 ≤ 1 ∧ y.regs r12 ≤ 1 ∧
      y.regs r20 ≤ 1 ∧ y.regs r21 ≤ 1 := by
  have hfit_2 : Fits w 2 := hfit.of_le (by omega)
  have hfit_off : Fits w off := hfit.of_le (by omega)
  have hfit_wb1 : Fits w (wb + 1) := hfit.of_le (by omega)
  refine WP.exists_execWithin (w := w) (c := scanAdj3Code off) ?_
  unfold scanAdj3Code
  wram_exec [hwb, hlen]
  let P (i : ℕ) (z : Data 16) : Prop :=
    z.mem = x.mem ∧ z.regs SubReg.wb = wb ∧
    z.regs rZero = 0 ∧ z.regs rOne = 1 ∧ z.regs rTwo = 2 ∧
    z.regs rLen = es.length ∧
    (z.regs r01 = 1 ↔ (0, 1) ∈ es.take i) ∧
    (z.regs r02 = 1 ↔ (0, 2) ∈ es.take i) ∧
    (z.regs r10 = 1 ↔ (1, 0) ∈ es.take i) ∧
    (z.regs r12 = 1 ↔ (1, 2) ∈ es.take i) ∧
    (z.regs r20 = 1 ↔ (2, 0) ∈ es.take i) ∧
    (z.regs r21 = 1 ↔ (2, 1) ∈ es.take i) ∧
    z.regs r01 ≤ 1 ∧ z.regs r02 ≤ 1 ∧ z.regs r10 ≤ 1 ∧
    z.regs r12 ≤ 1 ∧ z.regs r20 ≤ 1 ∧ z.regs r21 ≤ 1
  let body : Code .standard 16 := ram[
    rPtr ← #off;
    rPtr ← SubReg.wb + rPtr;
    rPtr ← rPtr + rI;
    rPtr ← rPtr + rI;
    rU ← *rPtr;
    rPtr ← rPtr + rOne;
    rPtr ← *rPtr;
    if rU = rZero then [
      if rPtr = rOne then [ r01 ← rOne ] else [
        if rPtr = rTwo then [ r02 ← rOne ] else [ rPtr ← rZero ]
      ]
    ] else [
      if rU = rOne then [
        if rPtr = rZero then [ r10 ← rOne ] else [
          if rPtr = rTwo then [ r12 ← rOne ] else [ rPtr ← rZero ]
        ]
      ] else [
        if rU = rTwo then [
          if rPtr = rZero then [ r20 ← rOne ] else [
            if rPtr = rOne then [ r21 ← rOne ] else [ rPtr ← rZero ]
          ]
        ] else [ rPtr ← rZero ]
      ]
    ];
    rI ← rI + rOne
  ]
  refine WP.of_spec (ExecWithin.loop_count (B := .standard) (w := w) (N := es.length)
    (T := 18) (index := rI) (limit := rLen) (body := body) P
    (fun z hz ↦ hz.2.2.2.2.2.1)
    (fun z hz hlt ↦ by
      rcases hz with ⟨hzmem, hzwb, hz0, hz1, hz2, hzlen, h01, h02, h10, h12, h20, h21,
        b01, b02, b10, b12, b20, b21⟩
      set i := z.regs rI
      have hi_eq : z.regs rI = i := rfl
      have hfit_wo : Fits w (wb + off) := hfit.of_le (by omega)
      have hfit_woi : Fits w (wb + off + i) := hfit.of_le (by omega)
      have hfit_wo2i : Fits w (wb + off + i + i) := hfit.of_le (by omega)
      have hfit_wo2i1 : Fits w (wb + off + i + i + 1) := hfit.of_le (by omega)
      have hfit_i1 : Fits w (i + 1) := hfit.of_le (by omega)
      have hu_mem : z.mem (wb + off + i + i) = es[i].1 := by
        rw [hzmem, show wb + off + i + i = wb + off + 2 * i by omega]
        exact (hed i hlt).1
      have hv_mem : z.mem (wb + off + i + i + 1) = es[i].2 := by
        rw [hzmem, show wb + off + i + i + 1 = wb + off + 2 * i + 1 by omega]
        exact (hed i hlt).2
      refine WP.exists_execWithin (w := w) (c := body) ?_
      dsimp only [body]
      have htake : es.take (i + 1) = es.take i ++ [es[i]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      wram_exec [hzwb, hz0, hz1, hz2, hi_eq, hu_mem, hv_mem]
      all_goals
        refine ⟨⟨hzmem, by wram_simp [hzwb], by wram_simp [hz0], by wram_simp [hz1],
          by wram_simp [hz2], by wram_simp [hzlen], ?_, ?_, ?_, ?_, ?_, ?_,
          by first | wram_simp [hz1]; done | (wram_simp [hz1]; omega),
          by first | wram_simp [hz1]; done | (wram_simp [hz1]; omega),
          by first | wram_simp [hz1]; done | (wram_simp [hz1]; omega),
          by first | wram_simp [hz1]; done | (wram_simp [hz1]; omega),
          by first | wram_simp [hz1]; done | (wram_simp [hz1]; omega),
          by first | wram_simp [hz1]; done | (wram_simp [hz1]; omega)⟩,
          by wram_simp [hi_eq]⟩ <;>
        (wram_simp [hz1]; rw [htake, List.mem_append, List.mem_singleton, Prod.ext_iff];
         simp only [h01, h02, h10, h12, h20, h21];
         constructor <;> intro h' <;>
           first | exact Or.inl h' | exact Or.inr ⟨by omega, by omega⟩ |
             (rcases h' with h' | ⟨_, _⟩; exact h'; omega) | trivial))
    (by wram_simp; omega)
    ⟨rfl, by wram_simp [hwb], by wram_simp, by wram_simp, by wram_simp, by wram_simp [hlen],
      by wram_simp [List.take_zero, List.not_mem_nil],
      by wram_simp [List.take_zero, List.not_mem_nil],
      by wram_simp [List.take_zero, List.not_mem_nil],
      by wram_simp [List.take_zero, List.not_mem_nil],
      by wram_simp [List.take_zero, List.not_mem_nil],
      by wram_simp [List.take_zero, List.not_mem_nil],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩) ?_
  rintro y ⟨⟨hymem, hywb, hy0, hy1, hy2, hylen, h01, h02, h10, h12, h20, h21,
    b01, b02, b10, b12, b20, b21⟩, _⟩
  rw [List.take_length] at h01 h02 h10 h12 h20 h21
  refine ⟨?_, hymem, hywb, hy0, hy1, hy2, hylen,
    h01, h02, h10, h12, h20, h21, b01, b02, b10, b12, b20, b21⟩
  have h20 : (18 + 2) * es.length = 20 * es.length := by ring
  omega

open Sub3Reg in
private def testTwoEdge3Code : Code .standard 16 :=
  ram[
    ⟪scanAdj3Code 2⟫;
    SubReg.ret ← r01;
    if r02 = rZero then [ SubReg.ret ← rZero ] else [ rPtr ← rZero ];
    if r10 = rZero then [ SubReg.ret ← rZero ] else [ rPtr ← rZero ];
    if r12 = rZero then [ SubReg.ret ← rZero ] else [ rPtr ← rZero ];
    if r20 = rZero then [ SubReg.ret ← rZero ] else [ rPtr ← rZero ];
    if r21 = rZero then [ SubReg.ret ← rZero ] else [ rPtr ← rZero ]
  ]

open Sub3Reg in
private def testTwoT3Code : Code .standard 16 :=
  ram[
    ⟪scanAdj3Code 5⟫;
    SubReg.ret ← r01;
    if r02 = rZero then [ SubReg.ret ← rZero ] else [ rPtr ← rZero ];
    if r10 = rZero then [ SubReg.ret ← rZero ] else [ rPtr ← rZero ];
    if r12 = rZero then [ SubReg.ret ← rZero ] else [ rPtr ← rZero ];
    if r20 = rZero then [ SubReg.ret ← rZero ] else [ rPtr ← rZero ];
    if r21 = rZero then [ SubReg.ret ← rZero ] else [ rPtr ← rZero ]
  ]

open Sub3Reg in
private def minTwoVertex3Code : Code .standard 16 :=
  ram[
    rOne ← #1; rTwo ← #2; rZero ← #0;
    rPtr ← SubReg.wb + rOne;
    rLen ← *rPtr;
    SubReg.ret ← SubReg.wb + rTwo;
    SubReg.ret ← SubReg.ret + rLen;
    SubReg.ret ← SubReg.ret + rLen;
    rLen ← #6;
    *SubReg.ret ← rLen;
    rPtr ← SubReg.ret + rOne; *rPtr ← rZero; rPtr ← rPtr + rOne; *rPtr ← rOne;
    rPtr ← rPtr + rOne; *rPtr ← rZero; rPtr ← rPtr + rOne; *rPtr ← rTwo;
    rPtr ← rPtr + rOne; *rPtr ← rOne; rPtr ← rPtr + rOne; *rPtr ← rZero;
    rPtr ← rPtr + rOne; *rPtr ← rOne; rPtr ← rPtr + rOne; *rPtr ← rTwo;
    rPtr ← rPtr + rOne; *rPtr ← rTwo; rPtr ← rPtr + rOne; *rPtr ← rZero;
    rPtr ← rPtr + rOne; *rPtr ← rTwo; rPtr ← rPtr + rOne; *rPtr ← rOne
  ]

open Sub3Reg in
private def spanningTreeCompl3Code : Code .standard 16 :=
  ram[
    rZero ← #0; rOne ← #1; rTwo ← #2;
    rPtr ← SubReg.wb + rOne; rLen ← *rPtr;
    rPtr ← SubReg.wb + rTwo; rU ← *rPtr;
    if rU = rZero then [ r01 ← rOne ] else [ r01 ← rZero ];
    rTwo ← #3;
    SubReg.ret ← SubReg.wb + rTwo;
    SubReg.ret ← SubReg.ret + rLen;
    SubReg.ret ← SubReg.ret + rLen;
    *SubReg.ret ← rOne;
    rPtr ← SubReg.ret + rOne; *rPtr ← rU;
    rPtr ← rPtr + rOne; *rPtr ← r01
  ]

open Sub3Reg in
private def selectTree3Code : Code .standard 16 :=
  ram[
    rPtr ← #3;
    SubReg.ret ← SubReg.wb + rPtr;
    SubReg.ret ← SubReg.ret + rLen;
    SubReg.ret ← SubReg.ret + rLen;
    SubReg.ret2 ← SubReg.ret;
    rPtr ← SubReg.wb + rTwo;
    rPtr ← *rPtr;
    if rPtr = rZero then [
      if r01 = rOne then [
        rLen ← rZero; rI ← rOne;
        if r02 = rOne then [ rPtr ← rZero; rU ← rTwo ] else [ rPtr ← rOne; rU ← rTwo ]
      ] else [
        rLen ← rZero; rI ← rTwo; rPtr ← rTwo; rU ← rOne
      ]
    ] else [
      if rPtr = rOne then [
        if r10 = rOne then [
          rLen ← rOne; rI ← rZero;
          if r12 = rOne then [ rPtr ← rOne; rU ← rTwo ] else [ rPtr ← rZero; rU ← rTwo ]
        ] else [
          rLen ← rOne; rI ← rTwo; rPtr ← rTwo; rU ← rZero
        ]
      ] else [
        if r20 = rOne then [
          rLen ← rTwo; rI ← rZero;
          if r21 = rOne then [ rPtr ← rTwo; rU ← rOne ] else [ rPtr ← rZero; rU ← rOne ]
        ] else [
          rLen ← rTwo; rI ← rOne; rPtr ← rOne; rU ← rZero
        ]
      ]
    ]
  ]

open Sub3Reg in
private def writeTree3Code : Code .standard 16 :=
  ram[
    *SubReg.ret ← rTwo;
    r01 ← SubReg.ret + rOne; *r01 ← rLen;
    r01 ← r01 + rOne; *r01 ← rI;
    r01 ← r01 + rOne; *r01 ← rPtr;
    r01 ← r01 + rOne; *r01 ← rU
  ]

open Sub3Reg in
private def independentTrees3Code : Code .standard 16 :=
  ram[
    ⟪scanAdj3Code 3⟫;
    ⟪selectTree3Code⟫;
    ⟪writeTree3Code⟫
  ]

open Sub3Reg in
private theorem writeTree3Code_spec {w retAddr u0 v0 u1 v1 : ℕ} {z : Data 16}
    (hret : z.regs SubReg.ret = retAddr)
    (h1 : z.regs rOne = 1) (h2 : z.regs rTwo = 2)
    (hu0 : z.regs rLen = u0) (hv0 : z.regs rI = v0)
    (hu1 : z.regs rPtr = u1) (hv1 : z.regs rU = v1)
    (hfit : Fits w (retAddr + 4)) :
    ∃ y, ExecWithin w writeTree3Code z y 9 ∧
      y.regs SubReg.ret = retAddr ∧
      y.regs SubReg.ret2 = z.regs SubReg.ret2 ∧
      y.mem retAddr = 2 ∧
      HoldsEdges (retAddr + 1) [(u0, v0), (u1, v1)] y.mem ∧
      (∀ c < retAddr, y.mem c = z.mem c) := by
  have hfit_r1 : Fits w (retAddr + 1) := hfit.of_le (by omega)
  have hfit_r2 : Fits w (retAddr + 2) := hfit.of_le (by omega)
  have hfit_r3 : Fits w (retAddr + 3) := hfit.of_le (by omega)
  refine WP.exists_execWithin (w := w) (c := writeTree3Code) ?_
  dsimp only [writeTree3Code]
  wram_exec [hret, h1, h2, hu0, hv0, hu1, hv1]
  refine ⟨by wram_simp [hret], by wram_simp, by wram_simp, fun i hi ↦ ?_,
    fun c hc ↦ by wram_simp [hc]⟩
  have hi2 : i < 2 := hi
  interval_cases i <;> wram_simp <;>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, and_self]

open Sub3Reg in
private theorem selectTree3Code_spec {w wb : ℕ} {w₀ : Fin 3} {es : List (ℕ × ℕ)} {z : Data 16}
    (hwb : z.regs SubReg.wb = wb)
    (h0 : z.regs rZero = 0) (h1 : z.regs rOne = 1) (h2 : z.regs rTwo = 2)
    (hlen : z.regs rLen = es.length)
    (h01 : z.regs r01 = 1 ↔ (0, 1) ∈ es) (h02 : z.regs r02 = 1 ↔ (0, 2) ∈ es)
    (h10 : z.regs r10 = 1 ↔ (1, 0) ∈ es) (h12 : z.regs r12 = 1 ↔ (1, 2) ∈ es)
    (h20 : z.regs r20 = 1 ↔ (2, 0) ∈ es) (h21 : z.regs r21 = 1 ↔ (2, 1) ∈ es)
    (hw0 : z.mem (wb + 2) = w₀.val)
    (hfit : Fits w (wb + 3 + 2 * es.length)) :
    let a : Fin 3 := if w₀ = 0 then 1 else 0
    let b : Fin 3 := if w₀ = 2 then 1 else 2
    let esT : List (ℕ × ℕ) :=
      if (w₀.val, a.val) ∈ es then
        if (w₀.val, b.val) ∈ es then [(w₀.val, a.val), (w₀.val, b.val)]
        else [(w₀.val, a.val), (a.val, b.val)]
      else [(w₀.val, b.val), (b.val, a.val)]
    ∃ y u0 v0 u1 v1,
      ExecWithin w selectTree3Code z y 22 ∧
      esT = [(u0, v0), (u1, v1)] ∧
      y.mem = z.mem ∧
      y.regs SubReg.ret = wb + 3 + 2 * es.length ∧
      y.regs SubReg.ret2 = wb + 3 + 2 * es.length ∧
      y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧
      y.regs rLen = u0 ∧ y.regs rI = v0 ∧
      y.regs rPtr = u1 ∧ y.regs rU = v1 := by
  intro a b esT
  have hfit_3 : Fits w 3 := hfit.of_le (by omega)
  have hfit_wb2 : Fits w (wb + 2) := hfit.of_le (by omega)
  have hfit_wb3 : Fits w (wb + 3) := hfit.of_le (by omega)
  have hfit_wb3l : Fits w (wb + 3 + es.length) := hfit.of_le (by omega)
  have hfit_wb3ll : Fits w (wb + 3 + es.length + es.length) := hfit.of_le (by omega)
  have hw0_lt : w₀.val < 3 := w₀.isLt
  have hesT_0_tt : w₀.val = 0 → z.regs r01 = 1 → z.regs r02 = 1 →
      esT = [(0, 1), (0, 2)] := fun hw hr1 hr2 ↦ by
    have : w₀ = 0 := Fin.ext hw
    simp [esT, a, b, this, h01.mp hr1, h02.mp hr2]
  have hesT_0_tf : w₀.val = 0 → z.regs r01 = 1 → ¬z.regs r02 = 1 →
      esT = [(0, 1), (1, 2)] := fun hw hr1 hr2 ↦ by
    have : w₀ = 0 := Fin.ext hw
    simp [esT, a, b, this, h01.mp hr1, mt h02.mpr hr2]
  have hesT_0_f : w₀.val = 0 → ¬z.regs r01 = 1 →
      esT = [(0, 2), (2, 1)] := fun hw hr1 ↦ by
    have : w₀ = 0 := Fin.ext hw
    simp [esT, a, b, this, mt h01.mpr hr1]
  have hesT_1_tt : w₀.val = 1 → z.regs r10 = 1 → z.regs r12 = 1 →
      esT = [(1, 0), (1, 2)] := fun hw hr1 hr2 ↦ by
    have : w₀ = 1 := Fin.ext hw
    simp [esT, a, b, this, h10.mp hr1, h12.mp hr2]
  have hesT_1_tf : w₀.val = 1 → z.regs r10 = 1 → ¬z.regs r12 = 1 →
      esT = [(1, 0), (0, 2)] := fun hw hr1 hr2 ↦ by
    have : w₀ = 1 := Fin.ext hw
    simp [esT, a, b, this, h10.mp hr1, mt h12.mpr hr2]
  have hesT_1_f : w₀.val = 1 → ¬z.regs r10 = 1 →
      esT = [(1, 2), (2, 0)] := fun hw hr1 ↦ by
    have : w₀ = 1 := Fin.ext hw
    simp [esT, a, b, this, mt h10.mpr hr1]
  have hesT_2_tt : w₀.val = 2 → z.regs r20 = 1 → z.regs r21 = 1 →
      esT = [(2, 0), (2, 1)] := fun hw hr1 hr2 ↦ by
    have : w₀ = 2 := Fin.ext hw
    simp [esT, a, b, this, h20.mp hr1, h21.mp hr2]
  have hesT_2_tf : w₀.val = 2 → z.regs r20 = 1 → ¬z.regs r21 = 1 →
      esT = [(2, 0), (0, 1)] := fun hw hr1 hr2 ↦ by
    have : w₀ = 2 := Fin.ext hw
    simp [esT, a, b, this, h20.mp hr1, mt h21.mpr hr2]
  have hesT_2_f : w₀.val = 2 → ¬z.regs r20 = 1 →
      esT = [(2, 1), (1, 0)] := fun hw hr1 ↦ by
    have : w₀ = 2 := Fin.ext hw
    simp [esT, a, b, this, mt h20.mpr hr1]
  have hexec : ∃ y, ExecWithin w selectTree3Code z y 22 ∧
      y.mem = z.mem ∧
      y.regs SubReg.ret = wb + 3 + 2 * es.length ∧
      y.regs SubReg.ret2 = wb + 3 + 2 * es.length ∧
      y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧
      esT = [(y.regs rLen, y.regs rI), (y.regs rPtr, y.regs rU)] := by
    refine WP.exists_execWithin (w := w) (c := selectTree3Code) ?_
    dsimp only [selectTree3Code]
    wram_exec [hwb, h0, h1, h2, hlen, hw0]
    all_goals
      refine ⟨rfl, by wram_simp; omega, by wram_simp; omega,
        by wram_simp [h1], by wram_simp [h2], ?_⟩
      wram_simp [h0, h1, h2]
      first
      | exact hesT_0_tt (by assumption) (by assumption) (by assumption)
      | exact hesT_0_tf (by assumption) (by assumption) (by assumption)
      | exact hesT_0_f (by assumption) (by assumption)
      | exact hesT_1_tt (by assumption) (by assumption) (by assumption)
      | exact hesT_1_tf (by assumption) (by assumption) (by assumption)
      | exact hesT_1_f (by assumption) (by assumption)
      | exact hesT_2_tt (by omega) (by assumption) (by assumption)
      | exact hesT_2_tf (by omega) (by assumption) (by assumption)
      | exact hesT_2_f (by omega) (by assumption)
  obtain ⟨y, hy, hymem, hyret, hyret2, hy1, hy2, hesT_eq⟩ := hexec
  exact ⟨y, y.regs rLen, y.regs rI, y.regs rPtr, y.regs rU,
    hy, hesT_eq, hymem, hyret, hyret2, hy1, hy2, rfl, rfl, rfl, rfl⟩

private def sub3 : M2TCWordRAMSubroutines where
  testTwoEdge := testTwoEdge3Code
  testTwoT := testTwoT3Code
  minTwoVertex := minTwoVertex3Code
  spanningTreeCompl := spanningTreeCompl3Code
  independentTrees := independentTrees3Code

private theorem adj_of_reach_fin2 {es' : List (ℕ × ℕ)} {q' other : Fin 2}
    (hne : other ≠ q') (hreach : ReflTransGen (edgesToDigraph 2 es').Adj q' other) :
    (q'.val, other.val) ∈ es' := by
  have hstep : ∃ z : Fin 2, z ≠ q' ∧ (edgesToDigraph 2 es').Adj q' z := by
    induction hreach with
    | refl => exact absurd rfl hne.symm
    | @tail b c _ hbc ih =>
      by_cases hbq : b = q'
      · subst hbq; exact ⟨c, fun h ↦ hne.symm (by simp [h]), hbc⟩
      · exact ih hbq
  obtain ⟨z, hzq, hadj⟩ := hstep
  have hz : z = other := by fin_cases q' <;> fin_cases other <;> fin_cases z <;> simp_all
  exact hz ▸ hadj

private theorem isOutArborescence_pair_fin2 {q' other : Fin 2} (hne : other ≠ q') :
    (edgesToDigraph 2 [(q'.val, other.val)]).IsOutArborescence q' := by
  refine Digraph.isOutArborescence_iff.mpr ⟨fun u hu ↦ ?_, fun v hv ↦ ?_, fun v ↦ ?_⟩
  · simp only [edgesToDigraph_adj, List.mem_singleton, Prod.ext_iff] at hu
    exact hne.symm (Fin.ext hu.2)
  · have hv' : v = other := by fin_cases q' <;> fin_cases other <;> fin_cases v <;> simp_all
    subst hv'
    refine ⟨q', ?_, fun u hu ↦ ?_⟩
    · simp [edgesToDigraph_adj]
    · simp only [edgesToDigraph_adj, List.mem_singleton, Prod.ext_iff] at hu
      exact Fin.ext hu.1
  · by_cases hvq : v = q'
    · subst hvq; exact ReflTransGen.refl
    · have hv' : v = other := by fin_cases q' <;> fin_cases other <;> fin_cases v <;> simp_all
      subst hv'
      exact ReflTransGen.single (by simp [edgesToDigraph_adj])

private theorem fin3_indTrees_branch {es : List (ℕ × ℕ)} (w₀ a b : Fin 3)
    (hwa : w₀ ≠ a) (hwb : w₀ ≠ b) (hab : a ≠ b)
    (hreach : ∀ v : Fin 3, ReflTransGen (edgesToDigraph 3 es).Adj w₀ v) :
    ((w₀.val, a.val) ∈ es ∧ (w₀.val, b.val) ∈ es) ∨
    ((w₀.val, a.val) ∈ es ∧ (w₀.val, b.val) ∉ es ∧ (a.val, b.val) ∈ es) ∨
    ((w₀.val, a.val) ∉ es ∧ (w₀.val, b.val) ∈ es ∧ (b.val, a.val) ∈ es) := by
  let G := edgesToDigraph 3 es
  have hfirst : ∀ v : Fin 3, v ≠ w₀ → ReflTransGen G.Adj w₀ v →
      ∃ z : Fin 3, z ≠ w₀ ∧ G.Adj w₀ z := by
    intro v hvw hr
    induction hr with
    | refl => exact absurd rfl hvw
    | @tail x y _ hxy ih =>
      by_cases hxw : x = w₀
      · by_cases hyw : y = w₀
        · exact absurd hyw hvw
        · exact ⟨y, hyw, hxw ▸ hxy⟩
      · exact ih hxw
  have hstep_to : ∀ d : Fin 3, d ≠ w₀ → ReflTransGen G.Adj w₀ d →
      ∃ u : Fin 3, u ≠ d ∧ G.Adj u d := by
    intro d hdw hr
    induction hr with
    | refl => exact absurd rfl hdw
    | @tail x y _ hxy ih =>
      by_cases hxy_eq : x = y
      · subst hxy_eq; exact ih hdw
      · exact ⟨x, hxy_eq, hxy⟩
  by_cases ha : (w₀.val, a.val) ∈ es <;> by_cases hb : (w₀.val, b.val) ∈ es
  · exact Or.inl ⟨ha, hb⟩
  · refine Or.inr (Or.inl ⟨ha, hb, ?_⟩)
    obtain ⟨u, hub, hu_adj⟩ := hstep_to b hwb.symm (hreach b)
    have hua : u = a := by
      have huw : u ≠ w₀ := fun h ↦ hb (h ▸ hu_adj)
      rcases w₀ with ⟨w1, _⟩; rcases a with ⟨a1, _⟩
      rcases b with ⟨b1, _⟩; rcases u with ⟨u1, _⟩
      simp only [Fin.ext_iff, Ne] at hwa hwb hab hub huw ⊢
      omega
    exact hua ▸ hu_adj
  · refine Or.inr (Or.inr ⟨ha, hb, ?_⟩)
    obtain ⟨u, hua, hu_adj⟩ := hstep_to a hwa.symm (hreach a)
    have hub : u = b := by
      have huw : u ≠ w₀ := fun h ↦ ha (h ▸ hu_adj)
      rcases w₀ with ⟨w1, _⟩; rcases a with ⟨a1, _⟩
      rcases b with ⟨b1, _⟩; rcases u with ⟨u1, _⟩
      simp only [Fin.ext_iff, Ne] at hwa hwb hab hua huw ⊢
      omega
    exact hub ▸ hu_adj
  · obtain ⟨z, hzw, hz_adj⟩ := hfirst a hwa.symm (hreach a)
    have hzab : z = a ∨ z = b := by
      rcases w₀ with ⟨w1, _⟩; rcases a with ⟨a1, _⟩
      rcases b with ⟨b1, _⟩; rcases z with ⟨z1, _⟩
      simp only [Fin.ext_iff, Ne] at hwa hwb hab hzw ⊢
      omega
    rcases hzab with rfl | rfl
    · exact absurd hz_adj ha
    · exact absurd hz_adj hb

private theorem fin3_isOutArb_star {w₀ a b : Fin 3} (hwa : w₀ ≠ a) (hwb : w₀ ≠ b) (hab : a ≠ b) :
    (edgesToDigraph 3 [(w₀.val, a.val), (w₀.val, b.val)]).IsOutArborescence w₀ := by
  refine Digraph.isOutArborescence_iff.mpr ⟨fun u hu ↦ ?_, fun v hv ↦ ?_, fun v ↦ ?_⟩
  · simp only [edgesToDigraph_adj, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at hu
    rcases hu with ⟨_, h⟩ | ⟨_, h⟩
    · exact hwa (Fin.ext h)
    · exact hwb (Fin.ext h)
  · have hvab : v = a ∨ v = b := by
      fin_cases w₀ <;> fin_cases a <;> fin_cases b <;> fin_cases v <;> simp_all
    refine ⟨w₀, ?_, fun u hu ↦ ?_⟩
    · rcases hvab with rfl | rfl <;> simp [edgesToDigraph_adj]
    · simp only [edgesToDigraph_adj, List.mem_cons, List.not_mem_nil, or_false,
        Prod.ext_iff] at hu
      rcases hu with ⟨huw, _⟩ | ⟨huw, _⟩ <;> exact Fin.ext huw
  · by_cases hvw : v = w₀
    · subst hvw; exact ReflTransGen.refl
    · have hvab : v = a ∨ v = b := by
        fin_cases w₀ <;> fin_cases a <;> fin_cases b <;> fin_cases v <;> simp_all
      rcases hvab with rfl | rfl <;> exact ReflTransGen.single (by simp [edgesToDigraph_adj])

private theorem fin3_isOutArb_path {w₀ a b : Fin 3} (hwa : w₀ ≠ a) (hwb : w₀ ≠ b) (hab : a ≠ b) :
    (edgesToDigraph 3 [(w₀.val, a.val), (a.val, b.val)]).IsOutArborescence w₀ := by
  refine Digraph.isOutArborescence_iff.mpr ⟨fun u hu ↦ ?_, fun v hv ↦ ?_, fun v ↦ ?_⟩
  · simp only [edgesToDigraph_adj, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at hu
    rcases hu with ⟨_, h⟩ | ⟨_, h⟩
    · exact hwa (Fin.ext h)
    · exact hwb (Fin.ext h)
  · have hvab : v = a ∨ v = b := by
      fin_cases w₀ <;> fin_cases a <;> fin_cases b <;> fin_cases v <;> simp_all
    rcases hvab with rfl | rfl
    · refine ⟨w₀, by simp [edgesToDigraph_adj], fun u hu ↦ ?_⟩
      simp only [edgesToDigraph_adj, List.mem_cons, List.not_mem_nil, or_false,
        Prod.ext_iff] at hu
      rcases hu with ⟨huw, _⟩ | ⟨_, hba⟩
      · exact Fin.ext huw
      · exact absurd (Fin.ext hba) hab
    · refine ⟨a, by simp [edgesToDigraph_adj], fun u hu ↦ ?_⟩
      simp only [edgesToDigraph_adj, List.mem_cons, List.not_mem_nil, or_false,
        Prod.ext_iff] at hu
      rcases hu with ⟨_, hab'⟩ | ⟨hua, _⟩
      · exact absurd (Fin.ext hab') hab.symm
      · exact Fin.ext hua
  · by_cases hvw : v = w₀
    · subst hvw; exact ReflTransGen.refl
    · have hvab : v = a ∨ v = b := by
        fin_cases w₀ <;> fin_cases a <;> fin_cases b <;> fin_cases v <;> simp_all
      rcases hvab with rfl | rfl
      · exact ReflTransGen.single (by simp [edgesToDigraph_adj])
      · exact ReflTransGen.tail (b := a)
          (ReflTransGen.single (by simp [edgesToDigraph_adj])) (by simp [edgesToDigraph_adj])

private theorem fin3_areIndep_star {es : List (ℕ × ℕ)} {w₀ a b : Fin 3}
    (hwa : w₀ ≠ a) (hwb : w₀ ≠ b) (hab : a ≠ b)
    (ha : (w₀.val, a.val) ∈ es) (hb : (w₀.val, b.val) ∈ es) :
    let T := edgesToDigraph 3 [(w₀.val, a.val), (w₀.val, b.val)]
    AreIndependentSpanningTrees (edgesToDigraph 3 es) w₀ T T := by
  intro T
  have hle : T ≤ edgesToDigraph 3 es := fun u v huv ↦ by
    simp only [T, edgesToDigraph_adj, List.mem_cons, List.not_mem_nil, or_false,
      Prod.ext_iff] at huv
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← Fin.ext h1, ← Fin.ext h2] at ha; exact ha
    · rw [← Fin.ext h1, ← Fin.ext h2] at hb; exact hb
  have harb := fin3_isOutArb_star hwa hwb hab
  refine areIndependentSpanningTrees_iff.mpr ⟨hle, hle, harb, harb, fun x _ p₁ _ z hz1 _ ↦ ?_⟩
  have hsub : ∀ {y : Fin 3} (p : ArrowWalk T.AdjHom w₀ y) (u : Fin 3),
      u ∈ p.vertices → u = w₀ ∨ u = y := by
    intro y p u hu
    induction p with
    | nil =>
      simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hu
      exact Or.inl hu
    | @cons y₁ y₂ p' e ih =>
      simp only [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hu
      rcases hu with hu | hlast
      · have hadj : T.Adj y₁ y₂ := e.down
        simp only [T, edgesToDigraph_adj, List.mem_cons, List.not_mem_nil, or_false,
          Prod.ext_iff] at hadj
        rcases ih hu with rfl | rfl
        · exact Or.inl rfl
        · rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Or.inl (Fin.ext h1)
      · exact Or.inr hlast
  rcases hsub p₁ z hz1 with hzw | hzx
  · rw [hzw]; exact dominates_root _ w₀ x
  · rw [hzx]; exact dominates_refl _ w₀ x

private theorem arrowWalk_target_mem {V : Type*} {G : Digraph V} {s t : V}
    (p : ArrowWalk G.AdjHom s t) : t ∈ p.vertices := by
  cases p <;> simp

private theorem fin3_areIndep_path {es : List (ℕ × ℕ)} {w₀ a b : Fin 3}
    (hwa : w₀ ≠ a) (hwb : w₀ ≠ b) (hab : a ≠ b)
    (ha : (w₀.val, a.val) ∈ es) (hnb : (w₀.val, b.val) ∉ es) (hab_mem : (a.val, b.val) ∈ es) :
    let T := edgesToDigraph 3 [(w₀.val, a.val), (a.val, b.val)]
    AreIndependentSpanningTrees (edgesToDigraph 3 es) w₀ T T := by
  intro T
  have hle : T ≤ edgesToDigraph 3 es := fun u v huv ↦ by
    simp only [T, edgesToDigraph_adj, List.mem_cons, List.not_mem_nil, or_false,
      Prod.ext_iff] at huv
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← Fin.ext h1, ← Fin.ext h2] at ha; exact ha
    · rw [← Fin.ext h1, ← Fin.ext h2] at hab_mem; exact hab_mem
  have harb := fin3_isOutArb_path hwa hwb hab
  have hdom_a_b : Dominates (edgesToDigraph 3 es) w₀ a b := by
    have haux : ∀ {y : Fin 3} (p : ArrowWalk (edgesToDigraph 3 es).AdjHom w₀ y),
        y = b → a ∈ p.vertices := by
      intro y p hy
      induction p with
      | nil => exact absurd hy hwb
      | @cons u z p' e ih =>
        rw [ArrowWalk.vertices_cons, List.concat_eq_append]
        by_cases hub : u = b
        · exact List.mem_append_left _ (ih hub)
        · have hadj : (edgesToDigraph 3 es).Adj u b := hy ▸ e.down
          have huw : u ≠ w₀ := fun h ↦ hnb (h ▸ hadj)
          have hua : u = a := by
            fin_cases w₀ <;> fin_cases a <;> fin_cases b <;> fin_cases u <;> simp_all
          exact List.mem_append_left _ (hua ▸ arrowWalk_target_mem p')
    exact dominates_iff.mpr fun p ↦ haux p rfl
  refine areIndependentSpanningTrees_iff.mpr ⟨hle, hle, harb, harb, fun x hxw p₁ _ z hz1 _ ↦ ?_⟩
  have hne_b : ∀ {y : Fin 3} (p : ArrowWalk T.AdjHom w₀ y),
      (y = w₀ ∨ y = a) → ∀ u ∈ p.vertices, u ≠ b := by
    intro y p hy u hu
    induction p with
    | nil =>
      simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hu
      exact hu ▸ hwb
    | @cons y₁ y₂ p' e ih =>
      have hadj : T.Adj y₁ y₂ := e.down
      simp only [T, edgesToDigraph_adj, List.mem_cons, List.not_mem_nil, or_false,
        Prod.ext_iff] at hadj
      rcases hadj with ⟨h1, h2⟩ | ⟨_, h2⟩
      · simp only [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hu
        rcases hu with hu | hlast
        · exact ih (Or.inl (Fin.ext h1)) hu
        · exact hlast ▸ (Fin.ext h2).symm ▸ hab
      · rcases hy with hyw | hya
        · exact absurd (hyw.symm.trans (Fin.ext h2)) hwb
        · exact absurd (hya.symm.trans (Fin.ext h2)) hab
  have hxab : x = a ∨ x = b := by
    rcases w₀ with ⟨w1, _⟩; rcases a with ⟨a1, _⟩
    rcases b with ⟨b1, _⟩; rcases x with ⟨x1, _⟩
    simp only [Fin.ext_iff, Ne] at hwa hwb hab hxw ⊢
    omega
  rcases hxab with hxa | hxb
  · have hzb : z ≠ b := hne_b p₁ (Or.inr hxa) z hz1
    have hza : z = w₀ ∨ z = a := by
      rcases w₀ with ⟨w1, _⟩; rcases a with ⟨a1, _⟩
      rcases b with ⟨b1, _⟩; rcases z with ⟨z1, _⟩
      simp only [Fin.ext_iff, Ne] at hwa hwb hab hzb ⊢
      omega
    rw [hxa]
    rcases hza with hzw | hza
    · rw [hzw]; exact dominates_root _ w₀ a
    · rw [hza]; exact dominates_refl _ w₀ a
  · rw [hxb]
    have hz_cases : z = w₀ ∨ z = a ∨ z = b := by
      rcases w₀ with ⟨w1, _⟩; rcases a with ⟨a1, _⟩
      rcases b with ⟨b1, _⟩; rcases z with ⟨z1, _⟩
      simp only [Fin.ext_iff, Ne] at hwa hwb hab ⊢
      omega
    rcases hz_cases with hzw | hza | hzb
    · rw [hzw]; exact dominates_root _ w₀ b
    · rw [hza]; exact hdom_a_b
    · rw [hzb]; exact dominates_refl _ w₀ b

private theorem sub3_spec :
    SubroutineSpecFor sub3 3 30 (fun _ m' ↦ 2 * m' + 16) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- TestTwoEdgeSpec
    intro w wb m' es x hes hm hwb hn hm_mem hed hfit
    subst hm
    obtain ⟨y₁, hy₁, hy₁_mem, hy₁_wb, hy₁_0, _, _, _, h01, h02, h10, h12, h20, h21,
      b01, b02, b10, b12, b20, b21⟩ :=
      scanAdj3Code_spec (w := w) (wb := wb) (off := 2) (by decide) hwb hm_mem hed
        (hfit.of_le (by dsimp only; omega))
    refine WP.exists_execWithin (w := w) (c := sub3.testTwoEdge) ?_
    dsimp only [sub3, testTwoEdge3Code]
    refine WP.seq (WP.of_execWithin hy₁ ?_)
    wram_exec [hy₁_0]
    all_goals
      refine ⟨?_, by first | wram_simp; done | (wram_simp; exact b01),
        fun a _ ↦ by wram_simp [hy₁_mem]⟩
      rw [isTwoEdgeConnected_fin3_iff]
      simp only [k3Edges, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, ← h01, ← h02, ← h10, ← h12, ← h20, ← h21]
      wram_simp
      constructor
      · intro h
        first | exact False.elim h | exact ⟨h, by omega, by omega, by omega, by omega, by omega⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        first | exact False.elim (by omega) | exact h1
  · -- TestTwoTSpec
    intro w wb m' T es x hes hm hwb hn hm_mem _ hed hfit
    subst hm
    obtain ⟨y₁, hy₁, hy₁_mem, hy₁_wb, hy₁_0, _, _, _, h01, h02, h10, h12, h20, h21,
      b01, b02, b10, b12, b20, b21⟩ :=
      scanAdj3Code_spec (w := w) (wb := wb) (off := 5) (by decide) hwb hm_mem hed
        (hfit.of_le (by dsimp only; omega))
    refine WP.exists_execWithin (w := w) (c := sub3.testTwoT) ?_
    dsimp only [sub3, testTwoT3Code]
    refine WP.seq (WP.of_execWithin hy₁ ?_)
    wram_exec [hy₁_0]
    all_goals
      refine ⟨?_, by first | wram_simp; done | (wram_simp; exact b01),
        fun a _ ↦ by wram_simp [hy₁_mem]⟩
      rw [isTwoTConnected_fin3_iff]
      simp only [k3Edges, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, ← h01, ← h02, ← h10, ← h12, ← h20, ← h21]
      wram_simp
      constructor
      · intro h
        first | exact False.elim h | exact ⟨h, by omega, by omega, by omega, by omega, by omega⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        first | exact False.elim (by omega) | exact h1
  · -- MinTwoVertexSpec
    intro w wb es x hes h2v hwb _ hm_mem _ hfit
    have hfit_6 : Fits w 6 := hfit.of_le (by dsimp only; omega)
    have hfit_wb1 : Fits w (wb + 1) := hfit.of_le (by dsimp only; omega)
    have hfit_end : Fits w (wb + 2 + es.length + es.length + 12) :=
      hfit.of_le (by dsimp only; omega)
    have hle : edgesToDigraph 3 k3Edges ≤ edgesToDigraph 3 es := by
      have hall := (isTwoEdgeConnected_fin3_iff es).mp h2v.isTwoEdgeConnected
      exact fun u v huv ↦ hall (u.val, v.val) huv
    have hexec : ∃ y, ExecWithin w sub3.minTwoVertex x y (30 * (3 ^ 2 + 1)) ∧
        wb ≤ y.regs SubReg.ret ∧
        y.mem (y.regs SubReg.ret) = k3Edges.length ∧
        HoldsEdges (y.regs SubReg.ret + 1) k3Edges y.mem ∧
        y.regs SubReg.ret + 1 + 2 * k3Edges.length ≤ wb + (2 * es.length + 16) ∧
        (∀ a < wb, y.mem a = x.mem a) := by
      refine WP.exists_execWithin (w := w) (c := sub3.minTwoVertex) ?_
      dsimp only [sub3, minTwoVertex3Code]
      wram_exec [hwb, hm_mem]
      refine ⟨by wram_simp; omega, by wram_simp; rfl, fun i hi ↦ ?_,
        by wram_simp; simp only [k3Edges, List.length_cons, List.length_nil]; omega,
        fun a ha ↦ by wram_simp [ha]⟩
      have hi6 : i < 6 := hi
      interval_cases i <;> wram_simp <;>
        simp only [k3Edges, List.getElem_cons_zero, List.getElem_cons_succ, and_self]
    obtain ⟨y, hy, hy_wb, hy_len, hy_ed, hy_end, hy_frame⟩ := hexec
    exact ⟨y, k3Edges, hy, hy_wb, validEdges_k3Edges, hy_len, hy_ed, hy_end, hle,
      isMinimalTwoVertexConnected_k3, hy_frame⟩
  · -- SpanningTreeSpec
    intro w wb q' es' x hes' hreach hwb _ hm_mem hq_mem _ hfit
    let other : Fin 2 := if q' = 0 then 1 else 0
    have hne : other ≠ q' := by fin_cases q' <;> decide
    have hmem : (q'.val, other.val) ∈ es' := adj_of_reach_fin2 hne (hreach other)
    have hfit_3 : Fits w 3 := hfit.of_le (by dsimp only; omega)
    have hfit_wb1 : Fits w (wb + 1) := hfit.of_le (by dsimp only; omega)
    have hfit_wb2 : Fits w (wb + 2) := hfit.of_le (by dsimp only; omega)
    have hfit_q : Fits w q'.val := hfit.of_le (by dsimp only; omega)
    have hfit_end : Fits w (wb + 3 + es'.length + es'.length + 2) :=
      hfit.of_le (by dsimp only; omega)
    have hle : edgesToDigraph 2 [(q'.val, other.val)] ≤ edgesToDigraph 2 es' := by
      intro u v huv
      simp only [edgesToDigraph_adj, List.mem_singleton, Prod.ext_iff] at huv ⊢
      rcases huv with ⟨h1, h2⟩
      rw [← Fin.ext h1, ← Fin.ext h2] at hmem
      exact hmem
    have hexec : ∃ y, ExecWithin w sub3.spanningTreeCompl x y (30 * (3 - 1 + es'.length + 1)) ∧
        wb ≤ y.regs SubReg.ret ∧
        y.mem (y.regs SubReg.ret) = [(q'.val, other.val)].length ∧
        HoldsEdges (y.regs SubReg.ret + 1) [(q'.val, other.val)] y.mem ∧
        y.regs SubReg.ret + 1 + 2 * [(q'.val, other.val)].length ≤ wb + (2 * es'.length + 16) ∧
        (∀ a < wb, y.mem a = x.mem a) := by
      refine WP.exists_execWithin (w := w) (c := sub3.spanningTreeCompl) ?_
      dsimp only [sub3, spanningTreeCompl3Code]
      wram_exec [hwb, hm_mem, hq_mem]
      all_goals
        refine ⟨by wram_simp; omega, by wram_simp; rfl, fun i hi ↦ ?_,
          by wram_simp; simp only [List.length_singleton]; omega,
          fun a ha ↦ by wram_simp [ha]⟩
        have hi0 : i = 0 := by simpa using hi
        subst hi0
        fin_cases q' <;> wram_simp <;>
          first
          | (simp at hc; done)
          | simp [other]
    obtain ⟨y, hy, hy_wb, hy_len, hy_ed, hy_end, hy_frame⟩ := hexec
    exact ⟨y, [(q'.val, other.val)], hy, hy_wb,
      ⟨fun e he ↦ by
        simp only [List.mem_singleton] at he; subst he; exact ⟨q'.isLt, other.isLt⟩,
       List.nodup_singleton _⟩,
      hy_len, hy_ed, hy_end, hle, isOutArborescence_pair_fin2 hne, hy_frame⟩
  · -- IndependentTreesSpec
    intro w wb w₀ es x hes hreach hwb _ hm_mem hw0_mem hed hfit
    obtain ⟨y₁, hy₁, hy₁_mem, hy₁_wb, hy₁_0, hy₁_1, hy₁_2, hy₁_len,
      h01, h02, h10, h12, h20, h21, _⟩ :=
      scanAdj3Code_spec (w := w) (wb := wb) (off := 3) (by decide) hwb hm_mem hed
        (hfit.of_le (by dsimp only; omega))
    have hw0_mem' : y₁.mem (wb + 2) = w₀.val := hy₁_mem ▸ hw0_mem
    let a : Fin 3 := if w₀ = 0 then 1 else 0
    let b : Fin 3 := if w₀ = 2 then 1 else 2
    have hwa : w₀ ≠ a := by fin_cases w₀ <;> decide
    have hwb_ne : w₀ ≠ b := by fin_cases w₀ <;> decide
    have hab : a ≠ b := by fin_cases w₀ <;> decide
    let esT : List (ℕ × ℕ) :=
      if (w₀.val, a.val) ∈ es then
        if (w₀.val, b.val) ∈ es then [(w₀.val, a.val), (w₀.val, b.val)]
        else [(w₀.val, a.val), (a.val, b.val)]
      else [(w₀.val, b.val), (b.val, a.val)]
    have hvalid_esT : ValidEdges 3 esT := by
      refine ⟨fun e he ↦ ?_, ?_⟩
      · dsimp only [esT] at he
        split_ifs at he <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
          rcases he with rfl | rfl <;> exact ⟨Fin.isLt _, Fin.isLt _⟩
      · dsimp only [esT]
        split_ifs <;> rw [List.nodup_cons, List.mem_singleton] <;>
          refine ⟨?_, List.nodup_singleton _⟩ <;> dsimp only [a, b] <;>
          fin_cases w₀ <;> decide
    have hind : AreIndependentSpanningTrees (edgesToDigraph 3 es) w₀
        (edgesToDigraph 3 esT) (edgesToDigraph 3 esT) := by
      rcases fin3_indTrees_branch w₀ a b hwa hwb_ne hab hreach with
        ⟨ha, hb⟩ | ⟨ha, hnb, hab_m⟩ | ⟨hna, hb, hba_m⟩
      · simpa [esT, ha, hb] using fin3_areIndep_star hwa hwb_ne hab ha hb
      · simpa [esT, ha, hnb] using fin3_areIndep_path hwa hwb_ne hab ha hnb hab_m
      · simpa [esT, hna] using fin3_areIndep_path hwb_ne hwa hab.symm hb hna hba_m
    obtain ⟨y₂, u0, v0, u1, v1, hy₂, hesT_eq, hy₂_mem, hy₂_ret, hy₂_ret2, hy₂_1, hy₂_2,
      hy₂_len, hy₂_I, hy₂_ptr, hy₂_U⟩ :=
      selectTree3Code_spec (w := w) (wb := wb) (w₀ := w₀) (es := es)
        hy₁_wb hy₁_0 hy₁_1 hy₁_2 hy₁_len h01 h02 h10 h12 h20 h21 hw0_mem'
        (hfit.of_le (by dsimp only; omega))
    have hesT_eq' : esT = [(u0, v0), (u1, v1)] := hesT_eq
    obtain ⟨y, hy₃, hy_ret, hy_ret2, hy_len_mem, hy_ed, hy_frame⟩ :=
      writeTree3Code_spec (w := w) (retAddr := wb + 3 + 2 * es.length)
        hy₂_ret hy₂_1 hy₂_2 hy₂_len hy₂_I hy₂_ptr hy₂_U
        (hfit.of_le (by dsimp only; omega))
    obtain ⟨t_tot, ht_tot, hex_tot⟩ := ExecWithin.seq hy₁ (ExecWithin.seq hy₂ hy₃)
    have hy : ExecWithin w sub3.independentTrees x y (30 * (3 + es.length + 1)) := by
      dsimp only [sub3, independentTrees3Code]
      exact ⟨t_tot, by omega, hex_tot⟩
    have hy_wb1 : wb ≤ y.regs SubReg.ret := by rw [hy_ret]; omega
    have hy_wb2 : wb ≤ y.regs SubReg.ret2 := by rw [hy_ret2, hy₂_ret2]; omega
    have hy_len1 : y.mem (y.regs SubReg.ret) = esT.length := by
      rw [hy_ret, hy_len_mem, hesT_eq']; rfl
    have hy_ed1 : HoldsEdges (y.regs SubReg.ret + 1) esT y.mem := by
      rw [hy_ret, hesT_eq']; exact hy_ed
    have hy_len2 : y.mem (y.regs SubReg.ret2) = esT.length := by
      rw [hy_ret2, hy₂_ret2, hy_len_mem, hesT_eq']; rfl
    have hy_ed2 : HoldsEdges (y.regs SubReg.ret2 + 1) esT y.mem := by
      rw [hy_ret2, hy₂_ret2, hesT_eq']; exact hy_ed
    have hesT_len : esT.length = 2 := by rw [hesT_eq']; rfl
    have hy_end1 : y.regs SubReg.ret + 1 + 2 * esT.length ≤ wb + (2 * es.length + 16) := by
      rw [hy_ret, hesT_len]; omega
    have hy_end2 : y.regs SubReg.ret2 + 1 + 2 * esT.length ≤ wb + (2 * es.length + 16) := by
      rw [hy_ret2, hy₂_ret2, hesT_len]; omega
    have hy_frame' : ∀ c < wb, y.mem c = x.mem c := fun c hc ↦ by
      rw [hy_frame c (by omega), hy₂_mem, hy₁_mem]
    exact ⟨y, esT, esT, hy, hy_wb1, hy_wb2, hvalid_esT, hvalid_esT, hy_len1, hy_ed1,
      hy_len2, hy_ed2, hy_end1, hy_end2, hind, hy_frame'⟩

/-- Unconditional non-degenerate joint non-vacuity witness on `K₃` (`Fin 3`,
`[Nontrivial (Fin 3)]`, `3 ≤ |V|`) instantiating all headline Word-RAM theorems of
`WordRAMAlgos.lean` (Theorems 2.3, 2.4, and 4.2, and Lemma 3.1 with `r = 8`) across all target
sets `T : Fin 3 → Bool` (`|T| ∈ {0, 1, 2, 3}`). -/
theorem joint_nonvacuity_witness_K3_wordRAM :
    ∃ (sub : M2TCWordRAMSubroutines) (W : ℕ → ℕ → ℕ) (es : List (ℕ × ℕ)),
      SubroutineSpecFor sub 3 30 W ∧ WorkspaceMono W ∧ ValidEdges 3 es ∧
      Fits 12 (workBaseAddr 3 es.length + 3 + 3 + 2 * es.length + W 3 es.length) ∧
      ∀ (T : Fin 3 → Bool),
        IsTwoTConnected (edgesToDigraph 3 es) (targetSet T) ∧
        (∃ E_O : Digraph (Fin 3), IsOptimalM2TC (edgesToDigraph 3 es) E_O (targetSet T)) ∧
        ∀ (E_O : Digraph (Fin 3)),
          IsOptimalM2TC (edgesToDigraph 3 es) E_O (targetSet T) →
          (∃ es_α t, ValidEdges 3 es_α ∧
            es_α.length ≤ 4 * arcCount E_O ∧
            ExecutesList 12 (algo1WordRAMProgram sub) (State.init (encodeInstance 3 T es))
              (encodeEdgeList es_α) t ∧
            t ≤ (6 * 30 + 200) * es.length ^ 2) ∧
          (∃ es_out t, ValidEdges 3 es_out ∧
            IsMinimalTwoTConnected (edgesToDigraph 3 es_out) (targetSet T) ∧
            (es_out.length : ℝ) ≤ ((8 : ℝ) / 2) * (arcCount E_O : ℝ) ∧
            ExecutesList 12 (minimalTwoTWordRAMProgram sub) (State.init (encodeInstance 3 T es))
              (encodeEdgeList es_out) t ∧
            t ≤ (2 * 30 + 40) * es.length ^ 2) ∧
          (∃ es_out t, ValidEdges 3 es_out ∧
            IsMinimalTwoTConnected (edgesToDigraph 3 es_out) (targetSet T) ∧
            es_out.length ≤ 4 * arcCount E_O ∧
            ExecutesList 12 (algo2WordRAMProgram sub) (State.init (encodeInstance 3 T es))
              (encodeEdgeList es_out) t ∧
            t ≤ (78 * 30 + 2000) * es.length ^ 2) := by
  let W : ℕ → ℕ → ℕ := fun _ m' ↦ 2 * m' + 16
  have hW : WorkspaceMono W := fun _ _ _ _ _ hm ↦ by simp only [W]; omega
  have hfit : Fits 12 (workBaseAddr 3 k3Edges.length + 3 + 3 + 2 * k3Edges.length +
      W 3 k3Edges.length) := by
    simp [Fits, workBaseAddr_eq, W, k3Edges]
  refine ⟨sub3, W, k3Edges, sub3_spec, hW, validEdges_k3Edges, hfit, fun T ↦ ?_⟩
  have h2t : IsTwoTConnected (edgesToDigraph 3 k3Edges) (targetSet T) :=
    (isTwoTConnected_fin3_iff k3Edges (targetSet T)).mpr fun _ h ↦ h
  refine ⟨h2t, exists_isOptimalM2TC h2t, fun E_O hOpt ↦ ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨es_α, t, hv, _, _, h4, hex, ht⟩ :=
      algo1WordRAM_four_approximation sub3_spec hW validEdges_k3Edges h2t hOpt hfit
    exact ⟨es_α, t, hv, h4, hex, ht⟩
  · have hbound : ∀ H : Digraph (Fin 3), IsMinimalTwoTConnected H (targetSet T) →
        (arcCount H : ℝ) ≤ (8 : ℝ) * (3 : ℝ) := fun H hH ↦ by
      have h8 := arcCount_le_eight_mul_of_isMinimalTwoTConnected hH
      have hc : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
      rw [hc] at h8
      exact_mod_cast h8
    obtain ⟨es_out, t, hv, _, hmin, hr, hex, ht⟩ :=
      minimalTwoTWordRAM_approx_of_edge_bound sub3_spec hW (by norm_num : (1 : ℝ) < 8)
        hbound validEdges_k3Edges h2t hOpt hfit
    exact ⟨es_out, t, hv, hmin, hr, hex, ht⟩
  · obtain ⟨es_out, t, hv, _, hmin, h4, hex, ht⟩ :=
      algo2WordRAM_four_approximation sub3_spec hW validEdges_k3Edges h2t hOpt hfit
    exact ⟨es_out, t, hv, hmin, h4, hex, ht⟩

end WitnessK3

end

end Papers.arxiv_2409_19773
