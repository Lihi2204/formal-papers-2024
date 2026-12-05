module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Allocation of
   Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction",
   arXiv:2402.00921, https://arxiv.org/abs/2402.00921. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2402_00921.Defs
public import Papers.arxiv_2402_00921.Preliminaries
public import Papers.arxiv_2402_00921.OutTree
public import Papers.arxiv_2402_00921.Polytree
public import Papers.arxiv_2402_00921.LinearTime
public import Papers.arxiv_2402_00921.PolytreeAtomic
import CslibFrontier.Algorithms.WordRAM.DFS.CSR
import CslibFrontier.Algorithms.WordRAM.DFS.Transpose
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.List.GetD

/-!
# Linear-Time Word-RAM Solver for Polytrees (Claim 8 / Theorem 13)

Formalizes the `O(|V|)` linear-time Word-RAM implementation of Algorithm 1 (`MINSUM oriented
trees`, Section 4, Claim `lem:linear-time` and Theorem `thm:forests` of `arXiv:2402.00921`).
Calls `Cslib.Algorithms.WordRAM.DFS.transposeCSRCode` at base `wb = 4` to build the incoming CSR
adjacency lists in linear time, initializes per-vertex scan pointers and a contiguous `2|V|`-word
deque inside `kStkAddr`, and executes the 3-branch atomic deque loop matching `atomicPTStep`
step-for-step.

## Main definitions

* `Papers.arxiv_2402_00921.polytreeCode`, `polytreeProgram`: flat linear-time Word-RAM
  implementation of Algorithm 1 on CSR-plus-`k` inputs `encodeCSRK (G, k)`.

## Main results

* `Papers.arxiv_2402_00921.polytreeCode_spec`, `computesListInTime_polytreeProgram`:
  `polytreeProgram` computes `polytreeWords (G, k)` in `≤ 120 * (G.n + G.m + 1)` instructions
  (`O(|V| + |A|)`).
* `Papers.arxiv_2402_00921.executesList_polytreeProgram_linear`: on any duplicate-free CSR
  polytree (`G.m + 1 = G.n`), `polytreeProgram` runs in `≤ 240 * (G.n + 1)` instructions
  (`O(|V|)`), proving **Claim `lem:linear-time`**.

## References

* N. Chiarelli, C. Dallard, A. Darmann, S. Lendl, M. Milanič, P. Muršič, U. Pferschy,
  *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total
  Dissatisfaction*, arXiv:2402.00921, Section 4 (Algorithm 1, Claim 8, Theorem 13).
-/

namespace Papers.arxiv_2402_00921

open Cslib.WordRAM Cslib.Algorithms.WordRAM.DFS Cslib.Algorithms.WordRAM.DFS.Reg
open Cslib.Algorithms.Lean.DFS

private abbrev rM : Fin 28 := ⟨2, by decide⟩
private abbrev rK : Fin 28 := ⟨4, by decide⟩

public section

/-! ### Word-RAM code for Algorithm 1 -/

private def polytreeSetup : Code .standard 28 := ram[
  cZero ← #0; cOne ← #1;
  rK ← *cOne; addr ← cOne + cOne; nVerts ← *addr; addr ← addr + cOne; rM ← *addr;
  offB ← #4; edgeB ← offB + nVerts; edgeB ← edgeB + cOne;
  revOffB ← edgeB + rM; revEdgeB ← revOffB + nVerts; revEdgeB ← revEdgeB + cOne;
  curB ← revEdgeB + rM; visB ← curB + nVerts; visB ← visB + cOne;
  ordB ← visB + nVerts; finB ← ordB + nVerts; stkB ← finB + nVerts;
  compB ← stkB + nVerts; compB ← compB + nVerts; compB ← compB + nVerts;
  outReg ← compB + nVerts ]

private def polytreeZeroOutBody : Code .standard 28 := ram[
  addr ← outReg + cOne; addr ← addr + iReg; *addr ← cZero; iReg ← iReg + cOne ]

private def polytreeInitBody : Code .standard 28 := ram[
  addr ← revOffB + iReg; jReg ← *addr; addr ← curB + iReg; *addr ← jReg;
  addr ← offB + iReg; jReg ← *addr; addr ← visB + iReg; *addr ← jReg;
  addr ← ordB + iReg; *addr ← cZero;
  addr ← outReg + cOne; addr ← addr + iReg; *addr ← cZero;
  iReg ← iReg + cOne ]

private def polytreePrepCode : Code .standard 28 :=
  transposeCSRCode.seq
    ((ram[ offB ← #4; edgeB ← offB + nVerts; edgeB ← edgeB + cOne; iReg ← cZero ]).seq
      ((Code.loop (.lt iReg nVerts) polytreeInitBody).seq
        (ram[ *outReg ← nVerts; *ordB ← rK; pReg ← nVerts; finCnt ← nVerts + cOne;
              addr ← stkB + pReg; *addr ← cZero ])))

private def polytreeBranch1Code : Code .standard 28 :=
  (ram[ addr ← revEdgeB + jReg; uReg ← *addr; jReg ← jReg + cOne;
        addr ← curB + vReg; *addr ← jReg;
        addr ← ordB + uReg; compIdxReg ← *addr ]).seq
    (Code.branch (.eq compIdxReg cZero)
      (ram[ addr ← ordB + vReg; oldFinReg ← *addr;
            addr ← ordB + uReg; *addr ← oldFinReg;
            pReg ← pReg - cOne; addr ← stkB + pReg; *addr ← uReg ])
      (ram[ uReg ← uReg ]))

private def polytreeBranch2Code : Code .standard 28 :=
  (ram[ addr ← edgeB + jReg; uReg ← *addr; jReg ← jReg + cOne;
        addr ← visB + vReg; *addr ← jReg;
        addr ← ordB + vReg; oldFinReg ← *addr ]).seq
    ((Code.branch (.eq oldFinReg rK)
        (ram[ oldFinReg ← cOne ])
        (ram[ oldFinReg ← oldFinReg + cOne ])).seq
      ((ram[ addr ← ordB + uReg; compIdxReg ← *addr; *addr ← oldFinReg ]).seq
        (Code.branch (.eq compIdxReg cZero)
          (ram[ addr ← stkB + finCnt; *addr ← uReg; finCnt ← finCnt + cOne ])
          (ram[ uReg ← uReg ]))))

private def polytreeBranch3Code : Code .standard 28 := ram[
  addr ← ordB + vReg; oldFinReg ← *addr;
  addr ← outReg + cOne; addr ← addr + vReg; *addr ← oldFinReg;
  pReg ← pReg + cOne ]

private def polytreeLoopBody : Code .standard 28 :=
  (ram[ addr ← stkB + pReg; vReg ← *addr;
        addr ← curB + vReg; jReg ← *addr;
        addr ← revOffB + vReg; addr ← addr + cOne; jEndReg ← *addr ]).seq
    (Code.branch (.lt jReg jEndReg)
      polytreeBranch1Code
      ((ram[ addr ← visB + vReg; jReg ← *addr;
             addr ← offB + vReg; addr ← addr + cOne; jEndReg ← *addr ]).seq
        (Code.branch (.lt jReg jEndReg)
          polytreeBranch2Code
          polytreeBranch3Code)))

/-- Linear-time `O(|V| + |A|)` Word-RAM code for Algorithm 1 (Claim `lem:linear-time`). -/
def polytreeCode : Code .standard 28 :=
  polytreeSetup.seq
    (Code.branch (.eq nVerts cZero)
      (ram[ *outReg ← cZero ])
      (Code.branch (.eq rK cZero)
        ((ram[ *outReg ← nVerts; iReg ← cZero ]).seq
          (Code.loop (.lt iReg nVerts) polytreeZeroOutBody))
        (polytreePrepCode.seq
          (Code.loop (.lt pReg finCnt) polytreeLoopBody))))

/-- Flat linear-time Word-RAM program for Algorithm 1 (**Claim `lem:linear-time`**). -/
def polytreeProgram : Program .standard 28 := polytreeCode.program outReg

/-! ### Base register frame and modular phase specifications -/

private structure PTBase (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k : ℕ)
    (x : Data 28) : Prop where
  c0 : x.regs cZero = 0
  c1 : x.regs cOne = 1
  rk : x.regs rK = k
  nv : x.regs nVerts = G.n
  rm : x.regs rM = G.m
  off : x.regs offB = kOffAddr 4
  edge : x.regs edgeB = kEdgeAddr 4 G.n
  roff : x.regs revOffB = kRevOffAddr 4 G.n G.m
  redge : x.regs revEdgeB = kRevEdgeAddr 4 G.n G.m
  cur : x.regs curB = kCurAddr 4 G.n G.m
  vis : x.regs visB = kVisAddr 4 G.n G.m
  ord : x.regs ordB = kOrdAddr 4 G.n G.m
  stk : x.regs stkB = kStkAddr 4 G.n G.m
  out : x.regs outReg = kTopAddr 4 G.n G.m

private theorem PTBase.of_eq {G : Cslib.Algorithms.WordRAM.DFS.Graph} {k : ℕ}
    {x y : Data 28} (hx : PTBase G k x)
    (h : ∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) : PTBase G k y where
  c0 := (h cZero (by decide)).trans hx.c0
  c1 := (h cOne (by decide)).trans hx.c1
  rk := (h rK (by decide)).trans hx.rk
  nv := (h nVerts (by decide)).trans hx.nv
  rm := (h rM (by decide)).trans hx.rm
  off := (h offB (by decide)).trans hx.off
  edge := (h edgeB (by decide)).trans hx.edge
  roff := (h revOffB (by decide)).trans hx.roff
  redge := (h revEdgeB (by decide)).trans hx.redge
  cur := (h curB (by decide)).trans hx.cur
  vis := (h visB (by decide)).trans hx.vis
  ord := (h ordB (by decide)).trans hx.ord
  stk := (h stkB (by decide)).trans hx.stk
  out := (h outReg (by decide)).trans hx.out

private theorem PTBase.st {G : Cslib.Algorithms.WordRAM.DFS.Graph} {k : ℕ}
    {x : Data 28} {r : Fin 28} {v : ℕ} (hx : PTBase G k x) (hr : 18 ≤ r.val := by decide) :
    PTBase G k (x.set r v) :=
  hx.of_eq fun q hq => by
    have hqr : q ≠ r := fun h => by subst h; omega
    simp [Data.set, Function.update_of_ne hqr]

private theorem PTBase.wr {G : Cslib.Algorithms.WordRAM.DFS.Graph} {k : ℕ}
    {x : Data 28} {a v : ℕ} (hx : PTBase G k x) : PTBase G k (x.write a v) :=
  hx.of_eq fun _ _ => rfl

private theorem csrAt_fwd_of_lt_cur (G : Cslib.Algorithms.WordRAM.DFS.Graph) {m₁ m₂ : ℕ → ℕ}
    (h : CSRAt G.adj (kOffAddr 4) (kEdgeAddr 4 G.n) m₁)
    (heq : ∀ a, a < kCurAddr 4 G.n G.m → m₂ a = m₁ a) :
    CSRAt G.adj (kOffAddr 4) (kEdgeAddr 4 G.n) m₂ := by
  refine ⟨fun u hu => ?_, fun u j hj => ?_⟩
  · rw [heq _ (by simp only [kOffAddr, kCurAddr]; omega)]; exact h.1 u hu
  · have hlt : csrOffset G.adj u.val + j < G.m := by
      have h1 := csrOffset_succ G.adj u.isLt; simp only [Fin.eta] at h1
      have h2 := csrOffset_mono G.adj (by omega : u.val + 1 ≤ G.n)
      unfold Cslib.Algorithms.WordRAM.DFS.Graph.m; omega
    rw [heq _ (by simp only [kEdgeAddr, kCurAddr]; omega)]; exact h.2 u j hj

private theorem csrAt_rev_of_lt_cur (G : Cslib.Algorithms.WordRAM.DFS.Graph) {m₁ m₂ : ℕ → ℕ}
    (h : CSRAt (transposeAdj G.adj (List.finRange G.n))
      (kRevOffAddr 4 G.n G.m) (kRevEdgeAddr 4 G.n G.m) m₁)
    (heq : ∀ a, a < kCurAddr 4 G.n G.m → m₂ a = m₁ a) :
    CSRAt (transposeAdj G.adj (List.finRange G.n))
      (kRevOffAddr 4 G.n G.m) (kRevEdgeAddr 4 G.n G.m) m₂ := by
  set revAdj := transposeAdj G.adj (List.finRange G.n)
  refine ⟨fun u hu => ?_, fun u j hj => ?_⟩
  · rw [heq _ (by simp only [kRevOffAddr, kCurAddr]; omega)]; exact h.1 u hu
  · have hlt : csrOffset revAdj u.val + j < G.m := by
      have h1 := csrOffset_succ revAdj u.isLt; simp only [Fin.eta] at h1
      have h2 := csrOffset_mono revAdj (by omega : u.val + 1 ≤ G.n)
      have h3 : csrOffset revAdj G.n = G.m := csrOffset_rev_eq_m G; omega
    rw [heq _ (by simp only [kRevEdgeAddr, kCurAddr]; omega)]; exact h.2 u j hj

/-- Memory-and-register coupling between a Word-RAM state `x` and pure-Lean `AtomicPTState`. -/
private def PTMemRel (G : Cslib.Algorithms.WordRAM.DFS.Graph) (st : AtomicPTState G.n)
    (mem : ℕ → ℕ) : Prop :=
  CSRAt G.adj (kOffAddr 4) (kEdgeAddr 4 G.n) mem ∧
  CSRAt (transposeAdj G.adj (List.finRange G.n))
    (kRevOffAddr 4 G.n G.m) (kRevEdgeAddr 4 G.n G.m) mem ∧
  mem (kTopAddr 4 G.n G.m) = G.n ∧
  (∀ v : Fin G.n, mem (kCurAddr 4 G.n G.m + v.val) = st.inPtr v) ∧
  (∀ v : Fin G.n, mem (kVisAddr 4 G.n G.m + v.val) = st.outPtr v) ∧
  (∀ v : Fin G.n, mem (kOrdAddr 4 G.n G.m + v.val) = st.q v) ∧
  (∀ v : Fin G.n, mem (kTopAddr 4 G.n G.m + 1 + v.val) = st.lab v) ∧
  (∀ i, st.head ≤ i → i < st.tail → mem (kStkAddr 4 G.n G.m + i) = (st.deq i).val)

private theorem ptPrepPhase_spec (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k w : ℕ)
    (hN : 0 < G.n) (hfit : Fits w (wordBoundK (G, k))) {s₀ : Data 28}
    (hb0 : PTBase G k s₀)
    (hcsr0 : CSRAt G.adj (kOffAddr 4) (kEdgeAddr 4 G.n) s₀.mem) :
    ∃ s₃, ExecWithin w polytreePrepCode s₀ s₃ (47 * G.n + 20 * G.m + 34) ∧
      PTBase G k s₃ ∧
      s₃.regs pReg = (atomicPTInit G k hN).head ∧
      s₃.regs finCnt = (atomicPTInit G k hN).tail ∧
      PTMemRel G (atomicPTInit G k hN) s₃.mem := by
  set revAdj := transposeAdj G.adj (List.finRange G.n)
  have hfitTop : Fits w (kTopAddr 4 G.n G.m + G.n + G.m + k + 4) := fits_of_fits_wordBoundK hfit (by
    simp only [kTopAddr]; omega)
  -- Step 1: run `transposeCSRCode` at `wb = 4`, `Mc = G.m`
  obtain ⟨s₁, hs₁_ex, hs₁_rcsr, -, -, hs₁_mem, hs₁_regs⟩ :=
    transposeCSRCode_spec G.adj 4 G.m le_rfl (hfitTop.of_le (by omega))
      hb0.c0 hb0.c1 hb0.nv hb0.off hb0.edge hb0.cur hb0.roff hb0.redge hcsr0
  have hs₁_fcsr : CSRAt G.adj (kOffAddr 4) (kEdgeAddr 4 G.n) s₁.mem :=
    ⟨fun u hu => by
      rw [hs₁_mem _ (by simp only [kOffAddr, kRevOffAddr, kRevEdgeAddr, kCurAddr]; omega)]
      exact hcsr0.1 u hu,
     fun u j hj => by
      have hlt : csrOffset G.adj u.val + j < G.m := by
        have h1 := csrOffset_succ G.adj u.isLt; simp only [Fin.eta] at h1
        have h2 := csrOffset_mono G.adj (by omega : u.val + 1 ≤ G.n)
        unfold Cslib.Algorithms.WordRAM.DFS.Graph.m; omega
      rw [hs₁_mem _ (by simp only [kEdgeAddr, kRevOffAddr, kRevEdgeAddr, kCurAddr]; omega)]
      exact hcsr0.2 u j hj⟩
  -- Step 2: restore `offB`, `edgeB`, and zero `iReg`
  obtain ⟨s₂, hs₂_ex, hb2, hs₂_i, hs₂_mem⟩ :
      ∃ s₂, ExecWithin (B := .standard) w
          (ram[ offB ← #4; edgeB ← offB + nVerts; edgeB ← edgeB + cOne; iReg ← cZero ])
          s₁ s₂ 4 ∧
        PTBase G k s₂ ∧ s₂.regs iReg = 0 ∧ s₂.mem = s₁.mem := by
    have hc0 : s₁.regs cZero = 0 :=
      (hs₁_regs cZero (by decide) (by decide) (by decide)).trans hb0.c0
    have hc1 : s₁.regs cOne = 1 := (hs₁_regs cOne (by decide) (by decide) (by decide)).trans hb0.c1
    have hnv : s₁.regs nVerts = G.n :=
      (hs₁_regs nVerts (by decide) (by decide) (by decide)).trans hb0.nv
    wram_exec [hc0, hc1, hnv]
    · refine ⟨⟨by wram_simp [hc0], by wram_simp [hc1],
          by wram_simp [hs₁_regs rK (by decide) (by decide) (by decide), hb0.rk],
          by wram_simp [hnv],
          by wram_simp [hs₁_regs rM (by decide) (by decide) (by decide), hb0.rm],
          by wram_simp; rfl, by wram_simp; simp [kEdgeAddr],
          by wram_simp [hs₁_regs revOffB (by decide) (by decide) (by decide), hb0.roff],
          by wram_simp [hs₁_regs revEdgeB (by decide) (by decide) (by decide), hb0.redge],
          by wram_simp [hs₁_regs curB (by decide) (by decide) (by decide), hb0.cur],
          by wram_simp [hs₁_regs visB (by decide) (by decide) (by decide), hb0.vis],
          by wram_simp [hs₁_regs ordB (by decide) (by decide) (by decide), hb0.ord],
          by wram_simp [hs₁_regs stkB (by decide) (by decide) (by decide), hb0.stk],
          by wram_simp [hs₁_regs outReg (by decide) (by decide) (by decide), hb0.out]⟩,
        by wram_simp, rfl⟩
    · exact hfitTop.of_le (by simp only [kTopAddr]; omega)
  -- Step 3: initialize `inPtr`, `outPtr`, `qArr`, `out[1..N]`
  let PInit (j : ℕ) (x : Data 28) : Prop :=
    PTBase G k x ∧
    CSRAt G.adj (kOffAddr 4) (kEdgeAddr 4 G.n) x.mem ∧
    CSRAt revAdj (kRevOffAddr 4 G.n G.m) (kRevEdgeAddr 4 G.n G.m) x.mem ∧
    (∀ i < j, x.mem (kCurAddr 4 G.n G.m + i) = csrOffset revAdj i ∧
      x.mem (kVisAddr 4 G.n G.m + i) = csrOffset G.adj i ∧
      x.mem (kOrdAddr 4 G.n G.m + i) = 0 ∧
      x.mem (kTopAddr 4 G.n G.m + 1 + i) = 0)
  obtain ⟨s₂', hs₂'_ex, hs₂'_P, -⟩ := ExecWithin.loop_count (w := w) (body := polytreeInitBody)
    (T := 14) (index := iReg) (limit := nVerts) PInit (fun z hz => hz.1.nv)
    (fun z hz hlt => by
      obtain ⟨hb, hfcsr, hrcsr, hdone⟩ := hz
      have hro : z.mem (kRevOffAddr 4 G.n G.m + z.regs iReg) = csrOffset revAdj (z.regs iReg) :=
        hrcsr.1 _ (le_of_lt hlt)
      have hfo : z.mem (kOffAddr 4 + z.regs iReg) = csrOffset G.adj (z.regs iReg) :=
        hfcsr.1 _ (le_of_lt hlt)
      have hro_le : csrOffset revAdj (z.regs iReg) ≤ G.m := by
        rw [← csrOffset_rev_eq_m G]; exact csrOffset_mono revAdj (le_of_lt hlt)
      have hfo_le : csrOffset G.adj (z.regs iReg) ≤ G.m := csrOffset_mono G.adj (le_of_lt hlt)
      have hfo_upd : Function.update z.mem (kCurAddr 4 G.n G.m + z.regs iReg)
          (csrOffset revAdj (z.regs iReg)) (kOffAddr 4 + z.regs iReg) =
          csrOffset G.adj (z.regs iReg) := by
        rw [Function.update_of_ne (by simp only [kOffAddr, kCurAddr]; omega), hfo]
      unfold polytreeInitBody
      wram_exec [hb.c0, hb.c1, hb.off, hb.roff, hb.cur, hb.vis, hb.ord, hb.out, hro,
        Data.set_mem, Data.write_mem, hfo_upd]
      · refine ⟨⟨by repeat first | exact hb | apply PTBase.wr | apply PTBase.st | decide,
            ?_, ?_, ?_⟩, by wram_simp⟩
        · refine csrAt_fwd_of_lt_cur G hfcsr fun a ha => ?_
          simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne (by simp only [kCurAddr, kTopAddr] at ha ⊢; omega),
            Function.update_of_ne (by simp only [kCurAddr, kOrdAddr] at ha ⊢; omega),
            Function.update_of_ne (by simp only [kCurAddr, kVisAddr] at ha ⊢; omega),
            Function.update_of_ne (by omega)]
        · refine csrAt_rev_of_lt_cur G hrcsr fun a ha => ?_
          simp only [Data.set_mem, Data.write_mem]
          rw [Function.update_of_ne (by simp only [kCurAddr, kTopAddr] at ha ⊢; omega),
            Function.update_of_ne (by simp only [kCurAddr, kOrdAddr] at ha ⊢; omega),
            Function.update_of_ne (by simp only [kCurAddr, kVisAddr] at ha ⊢; omega),
            Function.update_of_ne (by omega)]
        · intro i hi
          simp only [Data.set_mem, Data.write_mem]
          by_cases hij : i = z.regs iReg
          · subst hij
            refine ⟨?_, ?_, ?_, Function.update_self _ _ _⟩
            · rw [Function.update_of_ne (by simp only [kCurAddr, kTopAddr]; omega),
                Function.update_of_ne (by simp only [kCurAddr, kOrdAddr]; omega),
                Function.update_of_ne (by simp only [kCurAddr, kVisAddr]; omega),
                Function.update_self]
            · rw [Function.update_of_ne (by simp only [kVisAddr, kTopAddr]; omega),
                Function.update_of_ne (by simp only [kVisAddr, kOrdAddr]; omega),
                Function.update_self]
            · rw [Function.update_of_ne (by simp only [kOrdAddr, kTopAddr]; omega),
                Function.update_self]
          · refine ⟨?_, ?_, ?_, ?_⟩
            · rw [Function.update_of_ne (by simp only [kCurAddr, kTopAddr]; omega),
                Function.update_of_ne (by simp only [kCurAddr, kOrdAddr]; omega),
                Function.update_of_ne (by simp only [kCurAddr, kVisAddr]; omega),
                Function.update_of_ne (by omega)]
              exact (hdone i (by omega)).1
            · rw [Function.update_of_ne (by simp only [kVisAddr, kTopAddr]; omega),
                Function.update_of_ne (by simp only [kVisAddr, kOrdAddr]; omega),
                Function.update_of_ne (by omega),
                Function.update_of_ne (by simp only [kCurAddr, kVisAddr]; omega)]
              exact (hdone i (by omega)).2.1
            · rw [Function.update_of_ne (by simp only [kOrdAddr, kTopAddr]; omega),
                Function.update_of_ne (by omega),
                Function.update_of_ne (by simp only [kVisAddr, kOrdAddr]; omega),
                Function.update_of_ne (by simp only [kCurAddr, kOrdAddr]; omega)]
              exact (hdone i (by omega)).2.2.1
            · rw [Function.update_of_ne (by omega),
                Function.update_of_ne (by simp only [kOrdAddr, kTopAddr]; omega),
                Function.update_of_ne (by simp only [kVisAddr, kTopAddr]; omega),
                Function.update_of_ne (by simp only [kCurAddr, kTopAddr]; omega)]
              exact (hdone i (by omega)).2.2.2
      all_goals exact hfitTop.of_le (by
        simp only [kOffAddr, kRevOffAddr, kCurAddr, kVisAddr, kOrdAddr, kTopAddr]; omega))
    (x := s₂) (by omega)
    ⟨hb2, hs₂_mem ▸ hs₁_fcsr, hs₂_mem ▸ hs₁_rcsr, fun _ hi => by omega⟩
  -- Step 4: seed vertex `0`
  obtain ⟨s₃, hs₃_ex, hb3, hs₃_p, hs₃_t, hs₃_rel⟩ :
      ∃ s₃, ExecWithin (B := .standard) w
          (ram[ *outReg ← nVerts; *ordB ← rK; pReg ← nVerts; finCnt ← nVerts + cOne;
                addr ← stkB + pReg; *addr ← cZero ]) s₂' s₃ 6 ∧
        PTBase G k s₃ ∧ s₃.regs pReg = (atomicPTInit G k hN).head ∧
        s₃.regs finCnt = (atomicPTInit G k hN).tail ∧
        PTMemRel G (atomicPTInit G k hN) s₃.mem := by
    obtain ⟨hb, hfcsr, hrcsr, hdone⟩ := hs₂'_P
    wram_exec [hb.c0, hb.c1, hb.rk, hb.nv, hb.ord, hb.stk, hb.out]
    · refine ⟨by repeat first | exact hb | apply PTBase.wr | apply PTBase.st | decide,
        by wram_simp [atomicPTInit], by wram_simp [atomicPTInit], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine csrAt_fwd_of_lt_cur G hfcsr fun a ha => ?_
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by simp only [kCurAddr, kStkAddr] at ha ⊢; omega),
          Function.update_of_ne (by simp only [kCurAddr, kOrdAddr] at ha ⊢; omega),
          Function.update_of_ne (by simp only [kCurAddr, kTopAddr] at ha ⊢; omega)]
      · refine csrAt_rev_of_lt_cur G hrcsr fun a ha => ?_
        simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by simp only [kCurAddr, kStkAddr] at ha ⊢; omega),
          Function.update_of_ne (by simp only [kCurAddr, kOrdAddr] at ha ⊢; omega),
          Function.update_of_ne (by simp only [kCurAddr, kTopAddr] at ha ⊢; omega)]
      · simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by simp only [kStkAddr, kTopAddr]; omega),
          Function.update_of_ne (by simp only [kOrdAddr, kTopAddr]; omega), Function.update_self]
      · intro v; simp only [Data.set_mem, Data.write_mem, atomicPTInit_inPtr]
        rw [Function.update_of_ne (by simp only [kCurAddr, kStkAddr]; have := v.isLt; omega),
          Function.update_of_ne (by simp only [kCurAddr, kOrdAddr]; have := v.isLt; omega),
          Function.update_of_ne (by simp only [kCurAddr, kTopAddr]; have := v.isLt; omega)]
        exact (hdone v.val v.isLt).1
      · intro v; simp only [Data.set_mem, Data.write_mem, atomicPTInit_outPtr]
        rw [Function.update_of_ne (by simp only [kVisAddr, kStkAddr]; have := v.isLt; omega),
          Function.update_of_ne (by simp only [kVisAddr, kOrdAddr]; have := v.isLt; omega),
          Function.update_of_ne (by simp only [kVisAddr, kTopAddr]; have := v.isLt; omega)]
        exact (hdone v.val v.isLt).2.1
      · intro v; simp only [Data.set_mem, Data.write_mem, atomicPTInit_q]
        rw [Function.update_of_ne (by simp only [kOrdAddr, kStkAddr]; have := v.isLt; omega)]
        by_cases hv : v = ⟨0, hN⟩
        · rw [hv]; simp [Function.update_self]
        · have hne : kOrdAddr 4 G.n G.m + v.val ≠ kOrdAddr 4 G.n G.m := by
            intro h; exact hv (Fin.ext (by dsimp only; omega))
          rw [Function.update_of_ne hne,
            Function.update_of_ne (by simp only [kOrdAddr, kTopAddr]; have := v.isLt; omega),
            Function.update_of_ne hv]
          exact (hdone v.val v.isLt).2.2.1
      · intro v; simp only [Data.set_mem, Data.write_mem, atomicPTInit_lab]
        rw [Function.update_of_ne (by simp only [kStkAddr, kTopAddr]; omega),
          Function.update_of_ne (by simp only [kOrdAddr, kTopAddr]; omega),
          Function.update_of_ne (by have := v.isLt; omega)]
        exact (hdone v.val v.isLt).2.2.2
      · intro i h1 h2; simp only [atomicPTInit_head, atomicPTInit_tail, atomicPTInit_deq] at h1 h2 ⊢
        have hi : i = G.n := by omega
        subst hi; simp only [Data.set_mem, Data.write_mem, Function.update_self]
    · exact hfitTop.of_le (by simp only [kStkAddr, kTopAddr]; omega)
  have hchain := hs₁_ex.seq (hs₂_ex.seq (hs₂'_ex.seq hs₃_ex))
  rw [hs₂_i] at hchain
  exact ⟨s₃, hchain.mono (by omega), hb3, hs₃_p, hs₃_t, hs₃_rel⟩

private theorem ptLoopPhase_spec (G : Cslib.Algorithms.WordRAM.DFS.Graph) (k w : ℕ)
    (hN : 0 < G.n) (hk : 0 < k) (hfit : Fits w (wordBoundK (G, k))) {s₃ : Data 28}
    (hb3 : PTBase G k s₃) (hp3 : s₃.regs pReg = (atomicPTInit G k hN).head)
    (ht3 : s₃.regs finCnt = (atomicPTInit G k hN).tail)
    (hrel3 : PTMemRel G (atomicPTInit G k hN) s₃.mem) :
    ∃ y, ExecWithin w (Code.loop (.lt pReg finCnt) polytreeLoopBody) s₃ y
        (36 * (G.n + 2 * G.m) + 2) ∧
      PTBase G k y ∧
      y.mem (kTopAddr 4 G.n G.m) = G.n ∧
      (∀ v : Fin G.n, y.mem (kTopAddr 4 G.n G.m + 1 + v.val) = (atomicPTFinal G k hN).lab v) := by
  set revAdj := transposeAdj G.adj (List.finRange G.n) with hrev_def
  have hfitTop : Fits w (kTopAddr 4 G.n G.m + G.n + G.m + k + 4) := fits_of_fits_wordBoundK hfit (by
    simp only [kTopAddr]; omega)
  let I_pt (st : AtomicPTState G.n) (x : Data 28) : Prop :=
    PTBase G k x ∧ AtomicPTInv G k st ∧
    (∃ t : ℕ, st = (atomicPTStep G k)^[t] (atomicPTInit G k hN)) ∧
    x.regs pReg = st.head ∧ x.regs finCnt = st.tail ∧ PTMemRel G st x.mem
  obtain ⟨stF, y, hy_ex, hy_I, hy_stop⟩ :=
    ExecWithin.loop_potential_state I_pt (fun st => 36 * atomicRank G st)
      (cond := .lt pReg finCnt) (body := polytreeLoopBody)
      (fun st x hI hcond => by
        obtain ⟨hb, hinv, ⟨t, ht⟩, hp, htl, hfcsr, hrcsr, hmp, hinM, houtM, hqM, hlabM, hdeqM⟩ := hI
        have hlt : st.head < st.tail := by rw [Cond.holds_lt, hp, htl] at hcond; exact hcond
        set v := st.deq st.head with hv_def
        have hv_lt := v.isLt
        have hvis_le := visitedCount_le st
        have hhead_le_2n : st.head < 2 * G.n := by have := hinv.tail_le; omega
        have htail_le_2n : st.tail ≤ 2 * G.n := by have := hinv.tail_le; omega
        have hqv_pos : 0 < st.q v := hinv.active_q_pos st.head le_rfl hlt
        have hqv_le : st.q v ≤ k := hinv.q_le v
        have hmem_v : x.mem (kStkAddr 4 G.n G.m + st.head) = v.val := hdeqM st.head le_rfl hlt
        have hmem_in : x.mem (kCurAddr 4 G.n G.m + v.val) = st.inPtr v := hinM v
        have hmem_rend : x.mem (kRevOffAddr 4 G.n G.m + v.val + 1) =
            csrOffset revAdj (v.val + 1) := by
          rw [Nat.add_assoc]; exact hrcsr.1 (v.val + 1) hv_lt
        have ⟨hinv', hrank'⟩ := atomicPTStep_preserves G hk hinv hlt
        -- Prelude (7 ops)
        obtain ⟨x₁, hx₁_ex, hb1, hx₁_p, hx₁_t, hx₁_v, hx₁_j, hx₁_je, hx₁_mem⟩ :
            ∃ x₁, ExecWithin (B := .standard) w
                (ram[ addr ← stkB + pReg; vReg ← *addr;
                      addr ← curB + vReg; jReg ← *addr;
                      addr ← revOffB + vReg; addr ← addr + cOne; jEndReg ← *addr ]) x x₁ 7 ∧
              PTBase G k x₁ ∧ x₁.regs pReg = st.head ∧ x₁.regs finCnt = st.tail ∧
              x₁.regs vReg = v.val ∧ x₁.regs jReg = st.inPtr v ∧
              x₁.regs jEndReg = csrOffset revAdj (v.val + 1) ∧ x₁.mem = x.mem := by
          wram_exec [hb.c1, hb.stk, hb.cur, hb.roff, hp, hmem_v, hmem_in, hmem_rend]
          · exact ⟨by repeat first | exact hb | apply PTBase.st | decide,
              by wram_simp [hp], by wram_simp [htl], by wram_simp, by wram_simp, by wram_simp, rfl⟩
          all_goals exact hfitTop.of_le (by
            simp only [kRevOffAddr, kCurAddr, kStkAddr, kTopAddr]; omega)
        by_cases hin : st.inPtr v < csrOffset revAdj (v.val + 1)
        · -- Branch 1: scan next incoming neighbor `u`
          have hbr1 : (Cond.lt jReg jEndReg).Holds x₁ := by
            rw [Cond.holds_lt, hx₁_j, hx₁_je]; exact hin
          set idx := st.inPtr v - csrOffset revAdj v.val
          have hin_b : csrOffset revAdj v.val ≤ st.inPtr v ∧
              st.inPtr v ≤ csrOffset revAdj (v.val + 1) := hinv.in_bounds v
          have hro_succ : csrOffset revAdj (v.val + 1) =
              csrOffset revAdj v.val + (revAdj v).length := by
            simpa [Fin.eta] using csrOffset_succ revAdj hv_lt
          have hidx_lt : idx < (revAdj v).length := by omega
          set u := (revAdj v).getD idx v
          have hu_eq : u = (revAdj v)[idx] := List.getD_eq_getElem _ _ hidx_lt
          have hu_lt := u.isLt
          have hin_lt_m : st.inPtr v < G.m := by
            rw [← csrOffset_rev_eq_m G]; exact lt_of_lt_of_le hin (csrOffset_mono revAdj hv_lt)
          have hx₁_redge : x₁.mem (kRevEdgeAddr 4 G.n G.m + st.inPtr v) = u.val := by
            have heq : kRevEdgeAddr 4 G.n G.m + st.inPtr v =
                kRevEdgeAddr 4 G.n G.m + csrOffset revAdj v.val + idx := by omega
            rw [hx₁_mem, heq, hu_eq]; exact hrcsr.2 v idx hidx_lt
          have hx₁_qu : Function.update x₁.mem (kCurAddr 4 G.n G.m + v.val) (st.inPtr v + 1)
              (kOrdAddr 4 G.n G.m + u.val) = st.q u := by
            rw [Function.update_of_ne (by simp only [kCurAddr, kOrdAddr]; omega), hx₁_mem, hqM u]
          obtain ⟨x₂, hx₂_ex, hb2, hx₂_p, hx₂_t, hx₂_v, hx₂_u, hx₂_ci, hx₂_mem⟩ :
              ∃ x₂, ExecWithin (B := .standard) w
                  (ram[ addr ← revEdgeB + jReg; uReg ← *addr; jReg ← jReg + cOne;
                        addr ← curB + vReg; *addr ← jReg;
                        addr ← ordB + uReg; compIdxReg ← *addr ]) x₁ x₂ 7 ∧
                PTBase G k x₂ ∧ x₂.regs pReg = st.head ∧ x₂.regs finCnt = st.tail ∧
                x₂.regs vReg = v.val ∧ x₂.regs uReg = u.val ∧ x₂.regs compIdxReg = st.q u ∧
                x₂.mem = Function.update x.mem (kCurAddr 4 G.n G.m + v.val) (st.inPtr v + 1) := by
            wram_exec [hb1.c1, hb1.redge, hb1.cur, hb1.ord, hx₁_v, hx₁_j, hx₁_redge,
              Data.set_mem, Data.write_mem, hx₁_qu]
            · exact ⟨by repeat first | exact hb1 | apply PTBase.wr | apply PTBase.st | decide,
                by wram_simp [hx₁_p], by wram_simp [hx₁_t], by wram_simp [hx₁_v],
                by wram_simp, by wram_simp, by simp [Data.set_mem, Data.write_mem, hx₁_mem]⟩
            all_goals exact hfitTop.of_le (by
              simp only [kRevEdgeAddr, kCurAddr, kOrdAddr, kTopAddr]; omega)
          by_cases hqu : st.q u = 0
          · have hbr1a : (Cond.eq compIdxReg cZero).Holds x₂ := by
              rw [Cond.holds_eq, hx₂_ci, hb2.c0, hqu]
            have hx₂_qv : x₂.mem (kOrdAddr 4 G.n G.m + v.val) = st.q v := by
              rw [hx₂_mem, Function.update_of_ne (by simp only [kCurAddr, kOrdAddr]; omega), hqM v]
            have hhead2 : 2 ≤ st.head := by
              have := hinv.head_plus_vis; have := visitedCount_lt_of_zero st u hqu; omega
            obtain ⟨y', hy'_ex, hby', hy'_p, hy'_t, hy'_mem⟩ :
                ∃ y', ExecWithin (B := .standard) w
                    (ram[ addr ← ordB + vReg; oldFinReg ← *addr;
                          addr ← ordB + uReg; *addr ← oldFinReg;
                          pReg ← pReg - cOne; addr ← stkB + pReg; *addr ← uReg ]) x₂ y' 7 ∧
                  PTBase G k y' ∧ y'.regs pReg = st.head - 1 ∧ y'.regs finCnt = st.tail ∧
                  y'.mem = Function.update (Function.update x₂.mem (kOrdAddr 4 G.n G.m + u.val)
                    (st.q v)) (kStkAddr 4 G.n G.m + (st.head - 1)) u.val := by
              wram_exec [hb2.c1, hb2.ord, hb2.stk, hx₂_p, hx₂_v, hx₂_u, hx₂_qv]
              · exact ⟨by repeat first | exact hb2 | apply PTBase.wr | apply PTBase.st | decide,
                  by wram_simp, by wram_simp [hx₂_t], by simp [Data.set_mem, Data.write_mem]⟩
              all_goals exact hfitTop.of_le (by simp only [kOrdAddr, kStkAddr, kTopAddr]; omega)
            have hst' : atomicPTStep G k st =
                { st with
                  deq := Function.update st.deq (st.head - 1) u
                  head := st.head - 1
                  inPtr := Function.update st.inPtr v (st.inPtr v + 1)
                  q := Function.update st.q u (st.q v) } :=
              atomicPTStep_of_in_zero hlt hv_def (hrev_def ▸ hin) (by rw [← hrev_def]) hqu
            refine ⟨atomicPTStep G k st, y', 34,
              (hx₁_ex.seq ((hx₂_ex.seq (hy'_ex.branch_pos hbr1a)).branch_pos hbr1)).mono (by omega),
              ?_, by omega⟩
            refine ⟨hby', hinv', ⟨t + 1, by rw [Function.iterate_succ_apply', ht]⟩,
              by rw [hst']; exact hy'_p, by rw [hst']; exact hy'_t, ?_⟩
            rw [hst', hy'_mem, hx₂_mem]
            refine ⟨csrAt_fwd_of_lt_cur G hfcsr fun a ha => ?_,
                csrAt_rev_of_lt_cur G hrcsr fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [Function.update_of_ne (by simp only [kCurAddr, kStkAddr] at ha ⊢; omega),
                Function.update_of_ne (by simp only [kCurAddr, kOrdAddr] at ha ⊢; omega),
                Function.update_of_ne (by omega)]
            · rw [Function.update_of_ne (by simp only [kCurAddr, kStkAddr] at ha ⊢; omega),
                Function.update_of_ne (by simp only [kCurAddr, kOrdAddr] at ha ⊢; omega),
                Function.update_of_ne (by omega)]
            · rw [Function.update_of_ne (by simp only [kStkAddr, kTopAddr]; omega),
                Function.update_of_ne (by simp only [kOrdAddr, kTopAddr]; omega),
                Function.update_of_ne (by simp only [kCurAddr, kTopAddr]; omega), hmp]
            · intro w'; dsimp only
              rw [Function.update_of_ne (by simp only [kCurAddr, kStkAddr]; have := w'.isLt; omega),
                Function.update_of_ne (by simp only [kCurAddr, kOrdAddr]; have := w'.isLt; omega)]
              by_cases hwv : w' = v
              · subst hwv; simp
              · rw [Function.update_of_ne (fun h => hwv (Fin.ext (by omega))),
                  Function.update_of_ne hwv, hinM w']
            · intro w'; dsimp only
              rw [Function.update_of_ne (by simp only [kVisAddr, kStkAddr]; have := w'.isLt; omega),
                Function.update_of_ne (by simp only [kVisAddr, kOrdAddr]; have := w'.isLt; omega),
                Function.update_of_ne (by simp only [kCurAddr, kVisAddr]; have := w'.isLt; omega),
                houtM w']
            · intro w'; dsimp only
              rw [Function.update_of_ne (by simp only [kOrdAddr, kStkAddr]; have := w'.isLt; omega)]
              by_cases hwu : w' = u
              · subst hwu; simp
              · rw [Function.update_of_ne (fun h => hwu (Fin.ext (by omega))),
                  Function.update_of_ne (by simp only [kCurAddr, kOrdAddr]; omega),
                  Function.update_of_ne hwu, hqM w']
            · intro w'; dsimp only
              rw [Function.update_of_ne (by simp only [kStkAddr, kTopAddr]; omega),
                Function.update_of_ne (by simp only [kOrdAddr, kTopAddr]; omega),
                Function.update_of_ne (by simp only [kCurAddr, kTopAddr]; omega), hlabM w']
            · intro i h1 h2; dsimp only at h1 h2 ⊢
              by_cases hi : i = st.head - 1
              · subst hi; simp
              · rw [Function.update_of_ne (by omega),
                  Function.update_of_ne (by simp only [kOrdAddr, kStkAddr]; omega),
                  Function.update_of_ne (by simp only [kCurAddr, kStkAddr]; omega),
                  Function.update_of_ne hi]
                exact hdeqM i (by omega) h2
          · have hbr1a : ¬ (Cond.eq compIdxReg cZero).Holds x₂ := by
              rw [Cond.holds_eq, hx₂_ci, hb2.c0]; exact hqu
            let y' := x₂.set uReg (x₂.regs uReg)
            have hy'_ex : ExecWithin (B := .standard) w (ram[ uReg ← uReg ]) x₂ y' 1 := by wram_exec
            have hst' : atomicPTStep G k st =
                { st with inPtr := Function.update st.inPtr v (st.inPtr v + 1) } :=
              atomicPTStep_of_in_ne_zero hlt hv_def (hrev_def ▸ hin) (by rw [← hrev_def]) hqu
            refine ⟨atomicPTStep G k st, y', 34,
              (hx₁_ex.seq ((hx₂_ex.seq (hy'_ex.branch_neg hbr1a)).branch_pos hbr1)).mono (by omega),
              ?_, by omega⟩
            refine ⟨hb2.st, hinv', ⟨t + 1, by rw [Function.iterate_succ_apply', ht]⟩,
              by rw [hst']; wram_simp [y', hx₂_p], by rw [hst']; wram_simp [y', hx₂_t], ?_⟩
            rw [hst', show y'.mem = Function.update x.mem (kCurAddr 4 G.n G.m + v.val)
              (st.inPtr v + 1) from hx₂_mem]
            refine ⟨csrAt_fwd_of_lt_cur G hfcsr
                (fun a ha => Function.update_of_ne (by omega) _ _),
              csrAt_rev_of_lt_cur G hrcsr (fun a ha => Function.update_of_ne (by omega) _ _),
              by rw [Function.update_of_ne (by simp only [kCurAddr, kTopAddr]; omega), hmp],
              fun w' => by
                dsimp only
                by_cases hwv : w' = v
                · subst hwv; simp
                · rw [Function.update_of_ne (fun h => hwv (Fin.ext (by omega))),
                    Function.update_of_ne hwv, hinM w'],
              fun w' => by
                rw [Function.update_of_ne (by simp only [kCurAddr, kVisAddr]; omega), houtM w'],
              fun w' => by
                rw [Function.update_of_ne (by simp only [kCurAddr, kOrdAddr]; omega), hqM w'],
              fun w' => by
                rw [Function.update_of_ne (by simp only [kCurAddr, kTopAddr]; omega), hlabM w'],
              fun i h1 h2 => by
                rw [Function.update_of_ne (by simp only [kCurAddr, kStkAddr]; omega)]
                exact hdeqM i h1 h2⟩
        · -- Else: load `outPtr[v]` and `off[v + 1]`
          have hbr1 : ¬ (Cond.lt jReg jEndReg).Holds x₁ := by
            rw [Cond.holds_lt, hx₁_j, hx₁_je]; exact hin
          have hx₁_out : x₁.mem (kVisAddr 4 G.n G.m + v.val) = st.outPtr v := by
            rw [hx₁_mem]; exact houtM v
          have hx₁_fend : x₁.mem (kOffAddr 4 + v.val + 1) = csrOffset G.adj (v.val + 1) := by
            rw [hx₁_mem, Nat.add_assoc]; exact hfcsr.1 (v.val + 1) hv_lt
          obtain ⟨x₂, hx₂_ex, hb2, hx₂_p, hx₂_t, hx₂_v, hx₂_j, hx₂_je, hx₂_mem⟩ :
              ∃ x₂, ExecWithin (B := .standard) w
                  (ram[ addr ← visB + vReg; jReg ← *addr;
                        addr ← offB + vReg; addr ← addr + cOne; jEndReg ← *addr ]) x₁ x₂ 5 ∧
                PTBase G k x₂ ∧ x₂.regs pReg = st.head ∧ x₂.regs finCnt = st.tail ∧
                x₂.regs vReg = v.val ∧ x₂.regs jReg = st.outPtr v ∧
                x₂.regs jEndReg = csrOffset G.adj (v.val + 1) ∧ x₂.mem = x.mem := by
            wram_exec [hb1.c1, hb1.vis, hb1.off, hx₁_v, hx₁_out, hx₁_fend]
            · exact ⟨by repeat first | exact hb1 | apply PTBase.st | decide,
                by wram_simp [hx₁_p], by wram_simp [hx₁_t], by wram_simp [hx₁_v],
                by wram_simp, by wram_simp, hx₁_mem⟩
            all_goals exact hfitTop.of_le (by simp only [kOffAddr, kVisAddr, kTopAddr]; omega)
          by_cases hout : st.outPtr v < csrOffset G.adj (v.val + 1)
          · -- Branch 2: scan next outgoing neighbor `u`
            have hbr2 : (Cond.lt jReg jEndReg).Holds x₂ := by
              rw [Cond.holds_lt, hx₂_j, hx₂_je]; exact hout
            set idx := st.outPtr v - csrOffset G.adj v.val
            have hout_b := hinv.out_bounds v
            have hfo_succ : csrOffset G.adj (v.val + 1) =
                csrOffset G.adj v.val + (G.adj v).length := by
              simpa [Fin.eta] using csrOffset_succ G.adj hv_lt
            have hidx_lt : idx < (G.adj v).length := by omega
            set u := (G.adj v).getD idx v
            have hu_eq : u = (G.adj v)[idx] := List.getD_eq_getElem _ _ hidx_lt
            have hu_lt := u.isLt
            have hout_lt_m : st.outPtr v < G.m :=
              lt_of_lt_of_le hout (csrOffset_mono G.adj hv_lt)
            have hx₂_fedge : x₂.mem (kEdgeAddr 4 G.n + st.outPtr v) = u.val := by
              have heq : kEdgeAddr 4 G.n + st.outPtr v =
                  kEdgeAddr 4 G.n + csrOffset G.adj v.val + idx := by omega
              rw [hx₂_mem, heq, hu_eq]; exact hfcsr.2 v idx hidx_lt
            have hx₂_qv : Function.update x₂.mem (kVisAddr 4 G.n G.m + v.val) (st.outPtr v + 1)
                (kOrdAddr 4 G.n G.m + v.val) = st.q v := by
              rw [Function.update_of_ne (by simp only [kVisAddr, kOrdAddr]; omega), hx₂_mem, hqM v]
            obtain ⟨x₃, hx₃_ex, hb3', hx₃_p, hx₃_t, hx₃_u, hx₃_of, hx₃_mem⟩ :
                ∃ x₃, ExecWithin (B := .standard) w
                    (ram[ addr ← edgeB + jReg; uReg ← *addr; jReg ← jReg + cOne;
                          addr ← visB + vReg; *addr ← jReg;
                          addr ← ordB + vReg; oldFinReg ← *addr ]) x₂ x₃ 7 ∧
                  PTBase G k x₃ ∧ x₃.regs pReg = st.head ∧ x₃.regs finCnt = st.tail ∧
                  x₃.regs uReg = u.val ∧ x₃.regs oldFinReg = st.q v ∧
                  x₃.mem =
                    Function.update x.mem (kVisAddr 4 G.n G.m + v.val) (st.outPtr v + 1) := by
              wram_exec [hb2.c1, hb2.edge, hb2.vis, hb2.ord, hx₂_v, hx₂_j, hx₂_fedge,
                Data.set_mem, Data.write_mem, hx₂_qv]
              · exact ⟨by repeat first | exact hb2 | apply PTBase.wr | apply PTBase.st | decide,
                  by wram_simp [hx₂_p], by wram_simp [hx₂_t], by wram_simp, by wram_simp,
                  by simp [Data.set_mem, Data.write_mem, hx₂_mem]⟩
              all_goals exact hfitTop.of_le (by
                simp only [kEdgeAddr, kVisAddr, kOrdAddr, kTopAddr]; omega)
            set nq := nextCyclic k (st.q v)
            obtain ⟨x₄, hx₄_ex, hb4, hx₄_p, hx₄_t, hx₄_u, hx₄_of, hx₄_mem⟩ :
                ∃ x₄, ExecWithin (B := .standard) w
                    (Code.branch (.eq oldFinReg rK)
                      (ram[ oldFinReg ← cOne ])
                      (ram[ oldFinReg ← oldFinReg + cOne ])) x₃ x₄ 3 ∧
                  PTBase G k x₄ ∧ x₄.regs pReg = st.head ∧ x₄.regs finCnt = st.tail ∧
                  x₄.regs uReg = u.val ∧ x₄.regs oldFinReg = nq ∧ x₄.mem = x₃.mem := by
              by_cases hqk : st.q v = k
              · have hc : (Cond.eq oldFinReg rK).Holds x₃ := by
                  rw [Cond.holds_eq, hx₃_of, hb3'.rk, hqk]
                let x₄ := x₃.set oldFinReg 1
                have hx₄ : ExecWithin (B := .standard) w (ram[ oldFinReg ← cOne ]) x₃ x₄ 1 := by
                  wram_exec [hb3'.c1]
                exact ⟨x₄, (hx₄.branch_pos hc).mono (by omega), hb3'.st,
                  by wram_simp [x₄, hx₃_p], by wram_simp [x₄, hx₃_t], by wram_simp [x₄, hx₃_u],
                  by wram_simp [x₄, nq, nextCyclic, hqk], rfl⟩
              · have hc : ¬ (Cond.eq oldFinReg rK).Holds x₃ := by
                  rw [Cond.holds_eq, hx₃_of, hb3'.rk]; exact hqk
                let x₄ := x₃.set oldFinReg (st.q v + 1)
                have hx₄ : ExecWithin (B := .standard) w
                    (ram[ oldFinReg ← oldFinReg + cOne ]) x₃ x₄ 1 := by
                  wram_exec [hb3'.c1, hx₃_of]
                exact ⟨x₄, (hx₄.branch_neg hc).mono (by omega), hb3'.st,
                  by wram_simp [x₄, hx₃_p], by wram_simp [x₄, hx₃_t], by wram_simp [x₄, hx₃_u],
                  by wram_simp [x₄, nq, nextCyclic, hqk], rfl⟩
            have hx₄_qu : x₄.mem (kOrdAddr 4 G.n G.m + u.val) = st.q u := by
              rw [hx₄_mem, hx₃_mem,
                Function.update_of_ne (by simp only [kVisAddr, kOrdAddr]; omega), hqM u]
            obtain ⟨x₅, hx₅_ex, hb5, hx₅_p, hx₅_t, hx₅_u, hx₅_ci, hx₅_mem⟩ :
                ∃ x₅, ExecWithin (B := .standard) w
                    (ram[ addr ← ordB + uReg; compIdxReg ← *addr; *addr ← oldFinReg ]) x₄ x₅ 3 ∧
                  PTBase G k x₅ ∧ x₅.regs pReg = st.head ∧ x₅.regs finCnt = st.tail ∧
                  x₅.regs uReg = u.val ∧ x₅.regs compIdxReg = st.q u ∧
                  x₅.mem = Function.update x₃.mem (kOrdAddr 4 G.n G.m + u.val) nq := by
              wram_exec [hb4.ord, hx₄_u, hx₄_of, hx₄_qu]
              · exact ⟨by repeat first | exact hb4 | apply PTBase.wr | apply PTBase.st | decide,
                  by wram_simp [hx₄_p], by wram_simp [hx₄_t], by wram_simp [hx₄_u],
                  by wram_simp, by simp [Data.set_mem, Data.write_mem, hx₄_mem]⟩
              · exact hfitTop.of_le (by simp only [kOrdAddr, kTopAddr]; omega)
            by_cases hqu : st.q u = 0
            · have hbr2a : (Cond.eq compIdxReg cZero).Holds x₅ := by
                rw [Cond.holds_eq, hx₅_ci, hb5.c0, hqu]
              have htail_lt_2n : st.tail < 2 * G.n := by
                have := hinv.tail_le; have := visitedCount_lt_of_zero st u hqu; omega
              obtain ⟨y', hy'_ex, hby', hy'_p, hy'_t, hy'_mem⟩ :
                  ∃ y', ExecWithin (B := .standard) w
                      (ram[ addr ← stkB + finCnt; *addr ← uReg; finCnt ← finCnt + cOne ])
                      x₅ y' 3 ∧
                    PTBase G k y' ∧ y'.regs pReg = st.head ∧ y'.regs finCnt = st.tail + 1 ∧
                    y'.mem = Function.update x₅.mem (kStkAddr 4 G.n G.m + st.tail) u.val := by
                wram_exec [hb5.c1, hb5.stk, hx₅_t, hx₅_u]
                · exact ⟨by repeat first | exact hb5 | apply PTBase.wr | apply PTBase.st | decide,
                    by wram_simp [hx₅_p], by wram_simp, by simp [Data.set_mem, Data.write_mem]⟩
                all_goals exact hfitTop.of_le (by simp only [kStkAddr, kTopAddr]; omega)
              have hst' : atomicPTStep G k st =
                  { st with
                    deq := Function.update st.deq st.tail u
                    tail := st.tail + 1
                    outPtr := Function.update st.outPtr v (st.outPtr v + 1)
                    q := Function.update st.q u nq } :=
                atomicPTStep_of_out_zero hlt hv_def (hrev_def ▸ hin) hout rfl hqu
              refine ⟨atomicPTStep G k st, y', 34,
                (hx₁_ex.seq ((hx₂_ex.seq ((hx₃_ex.seq (hx₄_ex.seq (hx₅_ex.seq
                  (hy'_ex.branch_pos hbr2a)))).branch_pos hbr2)).branch_neg hbr1)).mono (by omega),
                ?_, by omega⟩
              refine ⟨hby', hinv', ⟨t + 1, by rw [Function.iterate_succ_apply', ht]⟩,
                by rw [hst']; exact hy'_p, by rw [hst']; exact hy'_t, ?_⟩
              rw [hst', hy'_mem, hx₅_mem, hx₃_mem]
              refine ⟨csrAt_fwd_of_lt_cur G hfcsr fun a ha => ?_,
                  csrAt_rev_of_lt_cur G hrcsr fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [Function.update_of_ne (by simp only [kCurAddr, kStkAddr] at ha ⊢; omega),
                  Function.update_of_ne (by simp only [kCurAddr, kOrdAddr] at ha ⊢; omega),
                  Function.update_of_ne (by simp only [kCurAddr, kVisAddr] at ha ⊢; omega)]
              · rw [Function.update_of_ne (by simp only [kCurAddr, kStkAddr] at ha ⊢; omega),
                  Function.update_of_ne (by simp only [kCurAddr, kOrdAddr] at ha ⊢; omega),
                  Function.update_of_ne (by simp only [kCurAddr, kVisAddr] at ha ⊢; omega)]
              · rw [Function.update_of_ne (by simp only [kStkAddr, kTopAddr]; omega),
                  Function.update_of_ne (by simp only [kOrdAddr, kTopAddr]; omega),
                  Function.update_of_ne (by simp only [kVisAddr, kTopAddr]; omega), hmp]
              · intro w'; dsimp only
                rw [Function.update_of_ne (by
                    simp only [kCurAddr, kStkAddr]; have := w'.isLt; omega),
                  Function.update_of_ne (by simp only [kCurAddr, kOrdAddr]; have := w'.isLt; omega),
                  Function.update_of_ne (by simp only [kCurAddr, kVisAddr]; have := w'.isLt; omega),
                  hinM w']
              · intro w'; dsimp only
                rw [Function.update_of_ne (by
                    simp only [kVisAddr, kStkAddr]; have := w'.isLt; omega),
                  Function.update_of_ne (by simp only [kVisAddr, kOrdAddr]; have := w'.isLt; omega)]
                by_cases hwv : w' = v
                · subst hwv; simp
                · rw [Function.update_of_ne (fun h => hwv (Fin.ext (by omega))),
                    Function.update_of_ne hwv, houtM w']
              · intro w'; dsimp only
                rw [Function.update_of_ne (by
                    simp only [kOrdAddr, kStkAddr]; have := w'.isLt; omega)]
                by_cases hwu : w' = u
                · subst hwu; simp
                · rw [Function.update_of_ne (fun h => hwu (Fin.ext (by omega))),
                    Function.update_of_ne (by simp only [kVisAddr, kOrdAddr]; omega),
                    Function.update_of_ne hwu, hqM w']
              · intro w'; dsimp only
                rw [Function.update_of_ne (by simp only [kStkAddr, kTopAddr]; omega),
                  Function.update_of_ne (by simp only [kOrdAddr, kTopAddr]; omega),
                  Function.update_of_ne (by simp only [kVisAddr, kTopAddr]; omega), hlabM w']
              · intro i h1 h2; dsimp only at h1 h2 ⊢
                by_cases hi : i = st.tail
                · subst hi; simp
                · rw [Function.update_of_ne (by omega),
                    Function.update_of_ne (by simp only [kOrdAddr, kStkAddr]; omega),
                    Function.update_of_ne (by simp only [kVisAddr, kStkAddr]; omega),
                    Function.update_of_ne hi]
                  exact hdeqM i h1 (by omega)
            · have hbr2a : ¬ (Cond.eq compIdxReg cZero).Holds x₅ := by
                rw [Cond.holds_eq, hx₅_ci, hb5.c0]; exact hqu
              let y' := x₅.set uReg (x₅.regs uReg)
              have hy'_ex : ExecWithin (B := .standard) w (ram[ uReg ← uReg ]) x₅ y' 1 := by
                wram_exec
              have hst' : atomicPTStep G k st =
                  { st with
                    outPtr := Function.update st.outPtr v (st.outPtr v + 1)
                    q := Function.update st.q u nq } :=
                atomicPTStep_of_out_ne_zero hlt hv_def (hrev_def ▸ hin) hout rfl hqu
              refine ⟨atomicPTStep G k st, y', 34,
                (hx₁_ex.seq ((hx₂_ex.seq ((hx₃_ex.seq (hx₄_ex.seq (hx₅_ex.seq
                  (hy'_ex.branch_neg hbr2a)))).branch_pos hbr2)).branch_neg hbr1)).mono (by omega),
                ?_, by omega⟩
              refine ⟨hb5.st, hinv', ⟨t + 1, by rw [Function.iterate_succ_apply', ht]⟩,
                by rw [hst']; wram_simp [y', hx₅_p], by rw [hst']; wram_simp [y', hx₅_t], ?_⟩
              rw [hst', show y'.mem = Function.update (Function.update x.mem
                (kVisAddr 4 G.n G.m + v.val) (st.outPtr v + 1))
                (kOrdAddr 4 G.n G.m + u.val) nq from hx₃_mem ▸ hx₅_mem]
              refine ⟨csrAt_fwd_of_lt_cur G hfcsr fun a ha => ?_,
                  csrAt_rev_of_lt_cur G hrcsr fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [Function.update_of_ne (by simp only [kCurAddr, kOrdAddr] at ha ⊢; omega),
                  Function.update_of_ne (by simp only [kCurAddr, kVisAddr] at ha ⊢; omega)]
              · rw [Function.update_of_ne (by simp only [kCurAddr, kOrdAddr] at ha ⊢; omega),
                  Function.update_of_ne (by simp only [kCurAddr, kVisAddr] at ha ⊢; omega)]
              · rw [Function.update_of_ne (by simp only [kOrdAddr, kTopAddr]; omega),
                  Function.update_of_ne (by simp only [kVisAddr, kTopAddr]; omega), hmp]
              · intro w'; dsimp only
                rw [Function.update_of_ne (by
                    simp only [kCurAddr, kOrdAddr]; have := w'.isLt; omega),
                  Function.update_of_ne (by simp only [kCurAddr, kVisAddr]; have := w'.isLt; omega),
                  hinM w']
              · intro w'; dsimp only
                rw [Function.update_of_ne (by
                    simp only [kVisAddr, kOrdAddr]; have := w'.isLt; omega)]
                by_cases hwv : w' = v
                · subst hwv; simp
                · rw [Function.update_of_ne (fun h => hwv (Fin.ext (by omega))),
                    Function.update_of_ne hwv, houtM w']
              · intro w'; dsimp only
                by_cases hwu : w' = u
                · subst hwu; simp
                · rw [Function.update_of_ne (fun h => hwu (Fin.ext (by omega))),
                    Function.update_of_ne (by simp only [kVisAddr, kOrdAddr]; omega),
                    Function.update_of_ne hwu, hqM w']
              · intro w'; dsimp only
                rw [Function.update_of_ne (by simp only [kOrdAddr, kTopAddr]; omega),
                  Function.update_of_ne (by simp only [kVisAddr, kTopAddr]; omega), hlabM w']
              · intro i h1 h2; dsimp only at h1 h2 ⊢
                rw [Function.update_of_ne (by simp only [kOrdAddr, kStkAddr]; omega),
                  Function.update_of_ne (by simp only [kVisAddr, kStkAddr]; omega)]
                exact hdeqM i h1 h2
          · -- Branch 3: pop `v` and record `out[1 + v] := q[v]`
            have hbr2 : ¬ (Cond.lt jReg jEndReg).Holds x₂ := by
              rw [Cond.holds_lt, hx₂_j, hx₂_je]; exact hout
            have hx₂_qv : x₂.mem (kOrdAddr 4 G.n G.m + v.val) = st.q v := by
              rw [hx₂_mem]; exact hqM v
            obtain ⟨y', hy'_ex, hby', hy'_p, hy'_t, hy'_mem⟩ :
                ∃ y', ExecWithin (B := .standard) w polytreeBranch3Code x₂ y' 6 ∧
                  PTBase G k y' ∧ y'.regs pReg = st.head + 1 ∧ y'.regs finCnt = st.tail ∧
                  y'.mem = Function.update x.mem (kTopAddr 4 G.n G.m + 1 + v.val) (st.q v) := by
              unfold polytreeBranch3Code
              wram_exec [hb2.c1, hb2.ord, hb2.out, hx₂_p, hx₂_v, hx₂_qv]
              · exact ⟨by repeat first | exact hb2 | apply PTBase.wr | apply PTBase.st | decide,
                  by wram_simp, by wram_simp [hx₂_t],
                  by simp [Data.set_mem, Data.write_mem, hx₂_mem]⟩
              all_goals exact hfitTop.of_le (by simp only [kOrdAddr, kTopAddr]; omega)
            have hst' : atomicPTStep G k st =
                { st with head := st.head + 1, lab := Function.update st.lab v (st.q v) } :=
              atomicPTStep_of_pop hlt hv_def (hrev_def ▸ hin) hout
            refine ⟨atomicPTStep G k st, y', 34,
              (hx₁_ex.seq ((hx₂_ex.seq (hy'_ex.branch_neg hbr2)).branch_neg hbr1)).mono (by omega),
              ?_, by omega⟩
            refine ⟨hby', hinv', ⟨t + 1, by rw [Function.iterate_succ_apply', ht]⟩,
              by rw [hst']; exact hy'_p, by rw [hst']; exact hy'_t, ?_⟩
            rw [hst', hy'_mem]
            refine ⟨csrAt_fwd_of_lt_cur G hfcsr (fun a ha =>
                  Function.update_of_ne (by simp only [kCurAddr, kTopAddr] at ha ⊢; omega) _ _),
              csrAt_rev_of_lt_cur G hrcsr (fun a ha =>
                  Function.update_of_ne (by simp only [kCurAddr, kTopAddr] at ha ⊢; omega) _ _),
              by rw [Function.update_of_ne (by omega), hmp],
              fun w' => by
                rw [Function.update_of_ne (by
                    simp only [kCurAddr, kTopAddr]; have := w'.isLt; omega),
                  hinM w'],
              fun w' => by
                rw [Function.update_of_ne (by
                    simp only [kVisAddr, kTopAddr]; have := w'.isLt; omega),
                  houtM w'],
              fun w' => by
                rw [Function.update_of_ne (by
                    simp only [kOrdAddr, kTopAddr]; have := w'.isLt; omega),
                  hqM w'],
              fun w' => by
                dsimp only
                by_cases hwv : w' = v
                · subst hwv; simp
                · rw [Function.update_of_ne (fun h => hwv (Fin.ext (by omega))),
                    Function.update_of_ne hwv, hlabM w'],
              fun i h1 h2 => by
                dsimp only at h1 h2
                rw [Function.update_of_ne (by simp only [kStkAddr, kTopAddr]; omega)]
                exact hdeqM i (by omega) h2⟩)
      (s := atomicPTInit G k hN) (x := s₃)
      ⟨hb3, atomicPTInit_inv G hk hN, ⟨0, rfl⟩, hp3, ht3, hrel3⟩
  have hstF_eq : stF = atomicPTFinal G k hN := by
    obtain ⟨t, ht⟩ := hy_I.2.2.1
    have hstop : stF.head = stF.tail := by
      have h1 := hy_I.2.1.head_le
      rw [Cond.holds_lt, hy_I.2.2.2.1, hy_I.2.2.2.2.1] at hy_stop
      omega
    have hfix1 : ∀ d, (atomicPTStep G k)^[d] stF = stF := by
      intro d; induction d with
      | zero => rfl
      | succ d ih =>
        rw [Function.iterate_succ_apply', ih]
        exact atomicPTStep_of_not_lt (by omega)
    have hfix2 : ∀ d, (atomicPTStep G k)^[d] (atomicPTFinal G k hN) = atomicPTFinal G k hN := by
      intro d; induction d with
      | zero => rfl
      | succ d ih =>
        rw [Function.iterate_succ_apply', ih]
        have hterm := atomicPT_terminates G hk hN
        exact atomicPTStep_of_not_lt (by omega)
    by_cases hle : t ≤ G.n + 2 * G.m
    · have h1 := hfix1 (G.n + 2 * G.m - t)
      rw [ht, ← Function.iterate_add_apply,
        show G.n + 2 * G.m - t + t = G.n + 2 * G.m by omega] at h1
      exact ht.trans (atomicPTFinal_eq_iterate G k hN ▸ h1).symm
    · have h1 := hfix2 (t - (G.n + 2 * G.m))
      rw [atomicPTFinal_eq_iterate G k hN, ← Function.iterate_add_apply,
        show t - (G.n + 2 * G.m) + (G.n + 2 * G.m) = t by omega, ← ht] at h1
      exact h1.trans (atomicPTFinal_eq_iterate G k hN).symm
  have hrank0 := atomicRank_init_le G hk hN
  refine ⟨y, hy_ex.mono (by omega), hy_I.1, hy_I.2.2.2.2.2.2.2.1, ?_⟩
  intro v; rw [← hstF_eq]; exact hy_I.2.2.2.2.2.2.2.2.2.2.2.1 v

/-- Correctness and linear-time bound (`≤ 120 * (G.n + G.m + 1) - 1` instructions) for
`polytreeCode`. -/
theorem polytreeCode_spec (p : Cslib.Algorithms.WordRAM.DFS.Graph × ℕ) {w : ℕ}
    (hfit : Fits w (wordBoundK p)) :
    ∃ y, ExecWithin w polytreeCode (Data.init (encodeCSRK p)) y
        (120 * (p.1.n + p.1.m + 1) - 1) ∧
      outputList y.mem (y.regs outReg) = polytreeWords p ∧
      Fits w (y.regs outReg + (polytreeWords p).length) := by
  rcases p with ⟨G, k⟩
  have hm1 : (Data.init (encodeCSRK (G, k)) : Data 28).mem 1 = k := rfl
  have hm2 : (Data.init (encodeCSRK (G, k)) : Data 28).mem 2 = G.n := rfl
  have hm3 : (Data.init (encodeCSRK (G, k)) : Data 28).mem 3 = G.m := rfl
  have hfitTop : Fits w (kTopAddr 4 G.n G.m + G.n + G.m + k + 4) := fits_of_fits_wordBoundK hfit (by
    simp only [kTopAddr]; omega)
  obtain ⟨s₀, hs₀_ex, hb0, hs₀_mem⟩ :
      ∃ s₀, ExecWithin w polytreeSetup (Data.init (encodeCSRK (G, k))) s₀ 23 ∧
        PTBase G k s₀ ∧
        s₀.mem = (Data.init (encodeCSRK (G, k)) : Data 28).mem := by
    unfold polytreeSetup
    wram_exec [Data.init_regs, hm1, hm2, hm3]
    · refine ⟨⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp; rfl, by wram_simp; simp [kEdgeAddr],
        by wram_simp; simp [kRevOffAddr],
        by wram_simp; simp [kRevEdgeAddr]; omega,
        by wram_simp; simp [kCurAddr]; omega,
        by wram_simp; simp [kVisAddr]; omega,
        by wram_simp; simp [kOrdAddr]; omega,
        by wram_simp; simp [kStkAddr]; omega,
        by wram_simp; simp [kTopAddr]; omega⟩, rfl⟩
    all_goals exact hfitTop.of_le (by simp only [kTopAddr]; omega)
  by_cases hn0 : G.n = 0
  · have hcond : (Cond.eq nVerts cZero).Holds s₀ := by rw [Cond.holds_eq, hb0.nv, hb0.c0, hn0]
    let y := s₀.write (kTopAddr 4 G.n G.m) 0
    have hy_ex : ExecWithin (B := .standard) w (ram[ *outReg ← cZero ]) s₀ y 1 := by
      wram_exec [hb0.out, hb0.c0]
    refine ⟨y, (hs₀_ex.seq (hy_ex.branch_pos hcond)).mono (by dsimp only; omega), ?_, ?_⟩
    · have hout : polytreeWords (G, k) = [] := polytreeWords_of_zero_n hn0
      rw [hout, show y.regs outReg = kTopAddr 4 G.n G.m from hb0.out, outputList_eq_iff]
      exact ⟨Data.write_mem_self _ _ _, Block.holdsList_nil _ _⟩
    · rw [length_polytreeWords, hn0, Nat.add_zero,
        show y.regs outReg = kTopAddr 4 G.n G.m from hb0.out]
      exact hfitTop.of_le (by omega)
  have hN : 0 < G.n := Nat.pos_of_ne_zero hn0
  have hncond : ¬ (Cond.eq nVerts cZero).Holds s₀ := by
    rw [Cond.holds_eq, hb0.nv, hb0.c0]; exact hn0
  by_cases hk0 : k = 0
  · have hkcond : (Cond.eq rK cZero).Holds s₀ := by rw [Cond.holds_eq, hb0.rk, hb0.c0, hk0]
    let s₁ := (s₀.write (kTopAddr 4 G.n G.m) G.n).set iReg 0
    have hs₁_ex :
        ExecWithin (B := .standard) w (ram[ *outReg ← nVerts; iReg ← cZero ]) s₀ s₁ 2 := by
      wram_exec [hb0.c0, hb0.nv, hb0.out]
    let PZ (j : ℕ) (x : Data 28) : Prop :=
      PTBase G k x ∧ x.mem (kTopAddr 4 G.n G.m) = G.n ∧
      (∀ i < j, x.mem (kTopAddr 4 G.n G.m + 1 + i) = 0)
    obtain ⟨y, hy_ex, hy_P, -⟩ := ExecWithin.loop_count (w := w) (body := polytreeZeroOutBody)
      (T := 4) (index := iReg) (limit := nVerts) PZ (fun z hz => hz.1.nv)
      (fun z hz hlt => by
        obtain ⟨hb, hmp, hz0⟩ := hz
        unfold polytreeZeroOutBody
        wram_exec [hb.c0, hb.c1, hb.out]
        · refine ⟨⟨by repeat first | exact hb | apply PTBase.wr | apply PTBase.st | decide,
              ?_, ?_⟩, by wram_simp⟩
          · simp only [Data.set_mem, Data.write_mem]; rw [Function.update_of_ne (by omega), hmp]
          · intro i hi; simp only [Data.set_mem, Data.write_mem]
            by_cases hij : i = z.regs iReg
            · subst hij; exact Function.update_self _ _ _
            · rw [Function.update_of_ne (by omega)]; exact hz0 i (by omega))
      (x := s₁) (by simp [s₁])
      ⟨hb0.wr.st, by simp [s₁, Data.set_mem, Data.write_mem], fun _ hi => by simp [s₁] at hi⟩
    have hs1_i : s₁.regs iReg = 0 := by wram_simp [s₁]
    have hlen : (polytreeWords (G, k)).length = G.n := length_polytreeWords (G, k)
    refine ⟨y, (hs₀_ex.seq (((hs₁_ex.seq hy_ex).branch_pos hkcond).branch_neg hncond)).mono
        (by rw [hs1_i]; dsimp only; omega), ?_, ?_⟩
    · rw [hy_P.1.out, outputList_eq_iff]
      refine ⟨by rw [hy_P.2.1, hlen], fun i => ?_⟩
      have hin : i.val < G.n := by simpa [hlen] using i.isLt
      change y.mem (kTopAddr 4 G.n G.m + 1 + i.val) = (polytreeWords (G, k))[i.val]
      rw [hy_P.2.2 i.val hin, polytreeWords_getElem_of_zero_k hN hk0]
    · rw [hy_P.1.out, hlen]; exact hfitTop.of_le (by omega)
  have hk : 0 < k := Nat.pos_of_ne_zero hk0
  have hnkcond : ¬ (Cond.eq rK cZero).Holds s₀ := by rw [Cond.holds_eq, hb0.rk, hb0.c0]; exact hk0
  obtain ⟨s₃, hs₃_ex, hb3, hp3, ht3, hrel3⟩ :=
    ptPrepPhase_spec G k w hN hfit hb0 (hs₀_mem ▸ csrAt_initK (G, k))
  obtain ⟨y, hy_ex, hby, hymp, hylab⟩ :=
    ptLoopPhase_spec G k w hN hk hfit hb3 hp3 ht3 hrel3
  have hlen : (polytreeWords (G, k)).length = G.n := length_polytreeWords (G, k)
  refine ⟨y, (hs₀_ex.seq (((hs₃_ex.seq hy_ex).branch_neg hnkcond).branch_neg hncond)).mono
      (by dsimp only; omega), ?_, ?_⟩
  · rw [hby.out, outputList_eq_iff]
    refine ⟨by rw [hymp, hlen], fun i => ?_⟩
    have hin : i.val < G.n := by simpa [hlen] using i.isLt
    change y.mem (kTopAddr 4 G.n G.m + 1 + i.val) = (polytreeWords (G, k))[i.val]
    rw [hylab ⟨i.val, hin⟩, polytreeWords_getElem_of_pos hN hk]
  · rw [hby.out, hlen]; exact hfitTop.of_le (by omega)

/-- **Theorem `thm:forests` & Claim `lem:linear-time` (linear-time Word RAM)**: `polytreeProgram`
computes `polytreeWords (G, k)` in `120 * (G.n + G.m + 1)` instructions (`O(|V| + |A|)`). -/
theorem computesListInTime_polytreeProgram :
    polytreeProgram.ComputesListInTime (fun _ p => encodeCSRK p)
      (fun p _ => 120 * (p.1.n + p.1.m + 1)) (fun p w => Fits w (wordBoundK p)) polytreeWords := by
  intro p w hfit _
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, hylist, hyfit⟩ := polytreeCode_spec p hfit
  exact ⟨steps + 1, hylist ▸ hexec.executesList outReg (by rwa [hylist]), by dsimp only; omega⟩

/-- **Claim `lem:linear-time` (`O(|V|)` on polytrees)**: on any duplicate-free CSR polytree `G`,
`polytreeProgram` computes the good (hence optimal) allocation `polytreeWords (G, k)` in
`≤ 240 * (G.n + 1)` Word-RAM instructions. -/
theorem executesList_polytreeProgram_linear (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (hnodup : ∀ u : Fin G.n, (G.adj u).Nodup) (hT : IsPolytree (csrDigraph G))
    (k w : ℕ) (hfit : Fits w (wordBoundK (G, k))) :
    ∃ steps, ExecutesList w polytreeProgram (.init (encodeCSRK (G, k)))
        (polytreeWords (G, k)) steps ∧
      steps ≤ 240 * (G.n + 1) := by
  obtain ⟨steps, hex, hle⟩ := computesListInTime_polytreeProgram (G, k) w hfit
    (inputFits_encodeCSRK (G, k) hfit)
  have hm := isPolytree_csr_m_eq_pred G hnodup hT
  exact ⟨steps, hex, by dsimp only at hle; omega⟩

end

end Papers.arxiv_2402_00921
