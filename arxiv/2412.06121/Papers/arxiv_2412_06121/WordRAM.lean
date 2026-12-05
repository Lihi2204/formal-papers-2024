module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Shokry, Amr Elmasry, Ayman
   Khalafallah, Amr Aly, "Verifying Shortest Paths in Linear Time", arXiv:2412.06121,
   https://arxiv.org/abs/2412.06121. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06121.WordRAMLayout
public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Word-RAM Implementation of `Certify`

Machine-level `O(n + m)` formalization of Algorithm 1 (`Certify(G, s, D[v])`,
`main.tex:174-206`) and Complexity Lemma 1 (`main.tex:279-285`) of Shokry, Elmasry, Khalafallah,
and Aly, *Verifying Shortest Paths in Linear Time* (`arXiv:2412.06121`,
`main.tex`), on the standard-basis Word RAM
(`Cslib.WordRAM.Basis.standard`).

The fixed, width-independent, deterministic Word-RAM program `certifyProgram` decides whether
`I.cert` gives the exact shortest-path distances for `I.graph` within
`128 * (I.graph.n + I.graph.m + 1)` instructions at every admissible word width `w`
(`Fits w I.wordBound`), yielding an `O(n)` speedup over Word-RAM Bellman–Ford
(`64 * n * (n + m)` instructions in `CslibFrontier.Algorithms.WordRAM.BellmanFord`).

## Main definitions

* `Papers.arxiv_2412_06121.CertReg.ok`: acceptance output register (`1` = accept, `0` = reject).
* `Papers.arxiv_2412_06121.certifyCode`, `Papers.arxiv_2412_06121.certifyProgram`:
  structured and flat standard-basis Word-RAM implementations of Algorithm 1.

## Main results

* `Papers.arxiv_2412_06121.certifyCode_spec`, `Papers.arxiv_2412_06121.certifyProgram_spec`:
  exact correctness and `128 * (I.graph.n + I.graph.m + 1)` instruction bound for `certifyProgram`.
* `Papers.arxiv_2412_06121.decidesInTime_certifyProgram`: fixed-program
  `Cslib.WordRAM.Program.DecidesInTime` certificate for shortest-path verification.
* `Papers.arxiv_2412_06121.complexity_lemma1_uniformDecidableInO`: Complexity Lemma 1
  (`main.tex:279-285`) as `Cslib.WordRAM.UniformDecidableInO` in `O(n + m)` time.
* `Papers.arxiv_2412_06121.not_readsWidth_certifyProgram`,
  `Papers.arxiv_2412_06121.isRandFree_certifyProgram`: width-independence and determinism
  certificates.
* `Papers.arxiv_2412_06121.witness_wordRAM_certify`: concrete non-degenerate Word-RAM
  acceptance and rejection witnesses on a 5-vertex graph with positive, negative, and zero arc
  weights, a zero-weight cycle, and an unreachable vertex.
-/

public section

namespace Papers.arxiv_2412_06121

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.Lean.BellmanFord
open Cslib.Algorithms.WordRAM
open Cslib.Algorithms.WordRAM.BellmanFord

/-! ### Registers and structured Word-RAM program -/

namespace CertReg

/-- Constant `0` (`= encodeDist 0`). -/
private abbrev cZero : Fin (22 + 9) := ⟨9, by decide⟩
/-- Constant `1` (`= encodeDist ⊤`). -/
private abbrev cOne : Fin (22 + 9) := ⟨10, by decide⟩
/-- Constant `2`. -/
private abbrev cTwo : Fin (22 + 9) := ⟨11, by decide⟩
/-- Constant `3` (base of the offset array). -/
private abbrev cThree : Fin (22 + 9) := ⟨12, by decide⟩
/-- Vertex count `n`. -/
private abbrev nv : Fin (22 + 9) := ⟨13, by decide⟩
/-- Source vertex `source`. -/
private abbrev src : Fin (22 + 9) := ⟨14, by decide⟩
/-- Base address `n + 4` of the edge array. -/
private abbrev ebase : Fin (22 + 9) := ⟨15, by decide⟩
/-- Base address `n + 2 * m + 4` of the certificate table. -/
private abbrev dbase : Fin (22 + 9) := ⟨16, by decide⟩
/-- Base address `2 * n + 2 * m + 4` of the visited array. -/
private abbrev vbase : Fin (22 + 9) := ⟨17, by decide⟩
/-- Base address `3 * n + 2 * m + 4` of the DFS stack. -/
private abbrev sbase : Fin (22 + 9) := ⟨18, by decide⟩
/-- Acceptance flag (`1` = valid so far, `0` = rejected); also the program output register. -/
abbrev ok : Fin (22 + 9) := ⟨19, by decide⟩
/-- Current stack size `sp`. -/
private abbrev sp : Fin (22 + 9) := ⟨20, by decide⟩
/-- Current vertex `u` (popped vertex during DFS, cursor during final check). -/
private abbrev u : Fin (22 + 9) := ⟨21, by decide⟩
/-- Encoded certificate value `encodeDist (D u)`. -/
private abbrev du : Fin (22 + 9) := ⟨22, by decide⟩
/-- Current edge cursor `j`. -/
private abbrev j : Fin (22 + 9) := ⟨23, by decide⟩
/-- End of `u`'s edges `offset (u + 1)`. -/
private abbrev jEnd : Fin (22 + 9) := ⟨24, by decide⟩
/-- Current edge target `v`. -/
private abbrev vReg : Fin (22 + 9) := ⟨25, by decide⟩
/-- Encoded edge weight `Signed.encode w`. -/
private abbrev wc : Fin (22 + 9) := ⟨26, by decide⟩
/-- Encoded certificate value `encodeDist (D v)`. -/
private abbrev dv : Fin (22 + 9) := ⟨27, by decide⟩
/-- Encoded sum `Signed.encode (a + w)`. -/
private abbrev sumReg : Fin (22 + 9) := ⟨28, by decide⟩
/-- Visited flag `vis[v]`. -/
private abbrev visV : Fin (22 + 9) := ⟨29, by decide⟩
/-- Scratch memory address. -/
private abbrev addr : Fin (22 + 9) := ⟨30, by decide⟩

end CertReg

open CertReg

/-- Load constants, graph dimensions, and array base addresses from `Data.init I.encode`. -/
private def setupCode : Code .standard (22 + 9) := ram[
  cZero ← #0; cOne ← #1; cTwo ← #2; cThree ← #3;
  nv ← *cOne; src ← *cTwo;
  ebase ← nv + cThree; ebase ← ebase + cOne;
  vbase ← *cZero; vbase ← vbase + cOne;
  dbase ← vbase - nv;
  sbase ← vbase + nv;
  ok ← cOne ]

/-- Lines 178–182 of `main.tex`: check `D[s] = 0`; if so, mark `s` visited and push `s` onto
the stack, otherwise clear `ok` and set `sp := 0`. -/
private def initCheckCode : Code .standard (22 + 9) := ram[
  addr ← dbase + src; du ← *addr;
  if du = cZero then [
    addr ← vbase + src; *addr ← cOne;
    *sbase ← src; sp ← cOne ]
  else [ ok ← cZero; sp ← cZero ] ]

/-- Lines 187–194 of `main.tex`: inspect one outgoing arc `j` from `u` (when `ok = 1`).
Clears `ok` if `D[u] + l(u, v) < D[v]`, and otherwise marks and pushes `v` when
`vis[v] = 0` and `D[v] = D[u] + l(u, v)`. -/
private def certifyEdgeCode : Code .standard (22 + 9) := ram[
  if ok = cOne then [
    addr ← cTwo * j; addr ← ebase + addr; vReg ← *addr;
    addr ← addr + cOne; wc ← *addr;
    left ← du; right ← wc; ⟪Signed.add⟫; sumReg ← result;
    addr ← dbase + vReg; dv ← *addr;
    if dv = cOne then [ ok ← cZero ]
    else [
      left ← sumReg; right ← dv; ⟪Signed.less⟫;
      if result = cOne then [ ok ← cZero ]
      else [
        if dv = sumReg then [
          addr ← vbase + vReg; visV ← *addr;
          if visV = cZero then [
            *addr ← cOne;
            addr ← sbase + sp; *addr ← vReg;
            sp ← sp + cOne ]
          else [ visV ← visV ] ]
        else [ visV ← visV ] ] ] ]
  else [ visV ← visV ] ]

/-- Inner `for` loop (`main.tex:186-195`) scanning `j ∈ [offset u, offset (u + 1))`. -/
private def certifyEdgeLoop : Code .standard (22 + 9) :=
  .loop (.lt j jEnd) (ram[ ⟪certifyEdgeCode⟫; j ← j + cOne ])

/-- Preparation prefix of one DFS pop iteration: pop `u`, load `D[u]` and
`[offset u, offset (u + 1))`. -/
private def dfsPrepCode : Code .standard (22 + 9) := ram[
  sp ← sp - cOne;
  addr ← sbase + sp; u ← *addr;
  addr ← dbase + u; du ← *addr;
  addr ← cThree + u; j ← *addr;
  addr ← addr + cOne; jEnd ← *addr ]

/-- Tail of one DFS pop iteration: clear `sp` if a relaxation violation cleared `ok`. -/
private def dfsTailCode : Code .standard (22 + 9) := ram[
  if ok = cZero then [ sp ← cZero ] else [ sp ← sp ] ]

/-- One iteration of the DFS `while` loop (`main.tex:184-196`): pop `u`, load `D[u]` and its
adjacency range `[j, jEnd)`, run `certifyEdgeLoop`, and clear `sp` if a violation occurred. -/
private def dfsBodyCode : Code .standard (22 + 9) :=
  dfsPrepCode.seq (certifyEdgeLoop.seq dfsTailCode)

/-- Full DFS `while` loop (`main.tex:184-196`). -/
private def dfsWhileCode : Code .standard (22 + 9) :=
  .loop (.lt cZero sp) dfsBodyCode

/-- One iteration of the final unreachability check (`main.tex:198-202`). -/
private def finalCheckBody : Code .standard (22 + 9) := ram[
  addr ← vbase + u; visV ← *addr;
  if visV = cZero then [
    addr ← dbase + u; dv ← *addr;
    if dv = cOne then [ dv ← dv ] else [ ok ← cZero ] ]
  else [ visV ← visV ];
  u ← u + cOne ]

/-- Final `for` loop (`main.tex:198-202`): when `ok = 1`, verify every unvisited vertex has
`D[v] = ∞`. -/
private def finalCheckCode : Code .standard (22 + 9) := ram[
  if ok = cOne then [
    u ← cZero;
    ⟪.loop (.lt u nv) finalCheckBody⟫ ]
  else [ u ← u ] ]

/-- Complete structured Word-RAM implementation of Algorithm 1 (`Certify(G, s, D[v])`,
`main.tex:174-206`), leaving the acceptance bit (`1` or `0`) in `CertReg.ok`. -/
def certifyCode : Code .standard (22 + 9) := ram[
  ⟪setupCode⟫;
  ⟪initCheckCode⟫;
  ⟪dfsWhileCode⟫;
  ⟪finalCheckCode⟫ ]

/-- Flat standard-basis Word-RAM program implementing Algorithm 1 (`Certify(G, s, D[v])`). -/
def certifyProgram : Program .standard (22 + 9) :=
  certifyCode.program CertReg.ok

/-! ### Machine state invariants and phase specifications -/

/-- Immutable context registers and preserved input memory `[0, I.visBase)` maintained after
`setupCode`. -/
private structure CertCtx (I : CertInstance) (x : Data (22 + 9)) : Prop where
  czero : x.regs cZero = 0
  cone : x.regs cOne = 1
  ctwo : x.regs cTwo = 2
  cthree : x.regs cThree = 3
  hnv : x.regs nv = I.graph.n
  hsrc : x.regs src = I.graph.source
  hebase : x.regs ebase = I.graph.n + 4
  hdbase : x.regs dbase = I.distBase
  hvbase : x.regs vbase = I.visBase
  hsbase : x.regs sbase = I.stkBase
  mem_input : ∀ a < I.visBase, x.mem a = (Data.init I.encode : Data (22 + 9)).mem a

/-- Workspace representation: `vis[v]` encodes membership in `reachable`, and `stk[0 .. sp-1]`
holds `stack.reverse` (so the top of the stack `stk[sp - 1]` is the head of `stack`). -/
private structure StateRep (I : CertInstance) (stack : List (Fin I.graph.n))
    (reachable : Finset (Fin I.graph.n)) (x : Data (22 + 9)) : Prop where
  hsp : x.regs sp = stack.length
  hvis : ∀ v : Fin I.graph.n, x.mem (I.visBase + v.val) = if v ∈ reachable then 1 else 0
  hstk : ∀ k (hk : k < stack.length),
    x.mem (I.stkBase + k) = (stack.reverse[k]'(by simpa using hk)).val

private theorem CertCtx.of_regs_mem_eq {I : CertInstance} {x y : Data (22 + 9)}
    (hx : CertCtx I x) (hm : ∀ a < I.visBase, y.mem a = x.mem a)
    (hr : ∀ q : Fin (22 + 9), 9 ≤ q.val → q.val < 19 → y.regs q = x.regs q) :
    CertCtx I y where
  czero := (hr cZero (by decide) (by decide)).trans hx.czero
  cone := (hr cOne (by decide) (by decide)).trans hx.cone
  ctwo := (hr cTwo (by decide) (by decide)).trans hx.ctwo
  cthree := (hr cThree (by decide) (by decide)).trans hx.cthree
  hnv := (hr nv (by decide) (by decide)).trans hx.hnv
  hsrc := (hr src (by decide) (by decide)).trans hx.hsrc
  hebase := (hr ebase (by decide) (by decide)).trans hx.hebase
  hdbase := (hr dbase (by decide) (by decide)).trans hx.hdbase
  hvbase := (hr vbase (by decide) (by decide)).trans hx.hvbase
  hsbase := (hr sbase (by decide) (by decide)).trans hx.hsbase
  mem_input a ha := (hm a ha).trans (hx.mem_input a ha)

private theorem CertCtx.of_frame {I : CertInstance} {x y : Data (22 + 9)}
    (hx : CertCtx I x) (hf : Signed.Frame x y) : CertCtx I y :=
  hx.of_regs_mem_eq (fun a _ => congrFun hf.1 a) fun q h9 _ => hf.2 q (Or.inr h9)

private theorem CertCtx.set {I : CertInstance} {x : Data (22 + 9)} (hx : CertCtx I x)
    {r : Fin (22 + 9)} (hr : r.val < 9 ∨ 19 ≤ r.val) {val : ℕ} :
    CertCtx I (x.set r val) :=
  hx.of_regs_mem_eq (fun _ _ => rfl) fun _ h9 h19 =>
    Data.set_regs_of_ne (Fin.ne_of_val_ne (by omega)) val

private theorem CertCtx.write_ge {I : CertInstance} {x : Data (22 + 9)} (hx : CertCtx I x)
    {a : ℕ} (ha : I.visBase ≤ a) {val : ℕ} :
    CertCtx I (x.write a val) :=
  hx.of_regs_mem_eq (fun _ hq => Data.write_mem_of_ne (by omega) val) fun _ _ _ => rfl

private theorem CertCtx.offset_eq {I : CertInstance} {x : Data (22 + 9)} (hx : CertCtx I x)
    {u₀ : ℕ} (hu₀ : u₀ ≤ I.graph.n) : x.mem (3 + u₀) = I.graph.offset u₀ := by
  rw [hx.mem_input (3 + u₀) (I.csr_lt_visBase (by omega))]
  exact I.init_offset hu₀

private theorem CertCtx.target_eq {I : CertInstance} {x : Data (22 + 9)} (hx : CertCtx I x)
    (u₀ : Fin I.graph.n) {i : ℕ} (hi : i < (I.graph.adj u₀).length) :
    x.mem ((I.graph.n + 4) + 2 * (I.graph.offset u₀ + i)) = ((I.graph.adj u₀)[i].1 : ℕ) := by
  have hlt := CSR.offset_add_lt_m I.graph.n I.graph.adj u₀ hi
  rw [hx.mem_input _ (I.csr_lt_visBase (by unfold Instance.m Instance.offset at *; omega))]
  exact I.init_target u₀ hi

private theorem CertCtx.weight_eq {I : CertInstance} {x : Data (22 + 9)} (hx : CertCtx I x)
    (u₀ : Fin I.graph.n) {i : ℕ} (hi : i < (I.graph.adj u₀).length) :
    x.mem ((I.graph.n + 4) + 2 * (I.graph.offset u₀ + i) + 1) =
      Signed.encode (I.graph.adj u₀)[i].2 := by
  have hlt := CSR.offset_add_lt_m I.graph.n I.graph.adj u₀ hi
  rw [hx.mem_input _ (I.csr_lt_visBase (by unfold Instance.m Instance.offset at *; omega))]
  exact I.init_weight u₀ hi

private theorem CertCtx.cert_eq {I : CertInstance} {x : Data (22 + 9)} (hx : CertCtx I x)
    (v : Fin I.graph.n) : x.mem (I.distBase + v.val) = encodeDist (I.cert v) := by
  rw [hx.mem_input _ (I.distBase_add_lt_visBase v.isLt)]
  exact I.init_cert v

private theorem StateRep.of_eq {I : CertInstance} {stack : List (Fin I.graph.n)}
    {reachable : Finset (Fin I.graph.n)} {x y : Data (22 + 9)}
    (hs : StateRep I stack reachable x) (hsp : y.regs sp = x.regs sp)
    (hmem : y.mem = x.mem) : StateRep I stack reachable y where
  hsp := hsp.trans hs.hsp
  hvis v := by rw [hmem]; exact hs.hvis v
  hstk k hk := by rw [hmem]; exact hs.hstk k hk

private theorem StateRep.push {I : CertInstance} {stack : List (Fin I.graph.n)}
    {reachable : Finset (Fin I.graph.n)} {x : Data (22 + 9)}
    (hs : StateRep I stack reachable x) (v : Fin I.graph.n)
    (y : Data (22 + 9)) (hsp : y.regs sp = stack.length + 1)
    (hmem : y.mem = Function.update (Function.update x.mem (I.visBase + v.val) 1)
      (I.stkBase + stack.length) v.val) :
    StateRep I (v :: stack) (insert v reachable) y := by
  refine ⟨by simp [hsp], ?_, ?_⟩
  · intro w
    rw [hmem]
    have hne_stk : I.visBase + w.val ≠ I.stkBase + stack.length := by
      have := I.visBase_add_lt_stkBase w.isLt
      omega
    rw [Function.update_of_ne hne_stk]
    by_cases hwv : w = v
    · subst hwv
      simp
    · have hne_vis : I.visBase + w.val ≠ I.visBase + v.val := by
        intro heq
        exact hwv (Fin.ext (by omega))
      rw [Function.update_of_ne hne_vis, hs.hvis w]
      simp [hwv]
  · intro k hk
    rw [hmem]
    simp only [List.length_cons] at hk
    by_cases hkl : k = stack.length
    · subst hkl
      rw [Function.update_self]
      simp [List.reverse_cons]
    · have hklt : k < stack.length := by omega
      have hne_stk : I.stkBase + k ≠ I.stkBase + stack.length := by omega
      have hne_vis : I.stkBase + k ≠ I.visBase + v.val := by
        have := I.visBase_add_lt_stkBase v.isLt
        omega
      rw [Function.update_of_ne hne_stk, Function.update_of_ne hne_vis, hs.hstk k hklt]
      simp only [List.reverse_cons]
      exact congrArg Fin.val (List.getElem_append_left (by simpa using hklt)).symm

/-- `setupCode` establishes `CertCtx I` and `ok = 1` in `13` instructions without modifying
memory. -/
private theorem setupCode_spec (I : CertInstance) {w : ℕ} (hfit : Fits w I.wordBound) :
    ∃ y, ExecWithin w setupCode (Data.init I.encode) y 13 ∧ CertCtx I y ∧
      y.regs ok = 1 ∧ y.mem = (Data.init I.encode : Data (22 + 9)).mem := by
  obtain ⟨_, h3, _⟩ := I.signed_fits_of_wordBound hfit
  have h1 : Fits w 1 := h3.of_le (by decide)
  have h2 : Fits w 2 := h3.of_le (by decide)
  have hf_eb1 : Fits w (I.graph.n + 3) := I.fits_of_linear hfit (by omega)
  have hf_eb2 : Fits w (I.graph.n + 3 + 1) := I.fits_of_linear hfit (by omega)
  have hf_vb : Fits w (2 * I.graph.n + 2 * I.graph.m + 3 + 1) := I.fits_of_linear hfit (by omega)
  have hf_db : Fits w (2 * I.graph.n + 2 * I.graph.m + 3 + 1 - I.graph.n) :=
    I.fits_of_linear hfit (by omega)
  have hf_sb : Fits w (2 * I.graph.n + 2 * I.graph.m + 3 + 1 + I.graph.n) :=
    I.fits_of_linear hfit (by omega)
  have hm0 := I.init_len (r := 22 + 9)
  have hm1 := I.init_n (r := 22 + 9)
  have hm2 := I.init_source (r := 22 + 9)
  unfold setupCode
  wram_exec [Data.init_regs, hm0, hm1, hm2, h1, h2, h3, hf_eb1, hf_eb2, hf_vb, hf_db, hf_sb]
  refine ⟨⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, ?_, ?_, ?_, fun _ _ => rfl⟩, by wram_simp, rfl⟩
  · wram_simp; have := I.visBase_eq_encode_length_succ; have := I.encode_length
    have := I.distBase_add_n; omega
  · wram_simp; have := I.visBase_eq_encode_length_succ; have := I.encode_length; omega
  · wram_simp; have := I.visBase_eq_encode_length_succ; have := I.encode_length
    have := I.stkBase_eq_visBase_add_n; omega

/-- `initCheckCode` executes lines 178–182 of `main.tex` in at most `8` instructions. -/
private theorem initCheckCode_spec (I : CertInstance) {w : ℕ} (hfit : Fits w I.wordBound)
    {x : Data (22 + 9)} (hx : CertCtx I x) (hok : x.regs ok = 1)
    (hmem : x.mem = (Data.init I.encode : Data (22 + 9)).mem) :
    ∃ y, ExecWithin w initCheckCode x y 8 ∧ CertCtx I y ∧
      if I.cert I.graph.source = 0 then
        y.regs ok = 1 ∧ StateRep I [I.graph.source] {I.graph.source} y
      else
        y.regs ok = 0 ∧ y.regs sp = 0 := by
  have hs_lt := I.graph.source.isLt
  have hf_ds : Fits w (I.distBase + I.graph.source.val) :=
    I.fits_distBase_add hfit (le_of_lt hs_lt)
  have hf_vs : Fits w (I.visBase + I.graph.source.val) :=
    I.fits_visBase_add hfit (le_of_lt hs_lt)
  have hcert_s : x.mem (I.distBase + I.graph.source.val) = encodeDist (I.cert I.graph.source) :=
    hx.cert_eq I.graph.source
  by_cases h0 : I.cert I.graph.source = 0
  · have hcode0 : encodeDist (I.cert I.graph.source) = 0 := by
      rw [h0]; rfl
    unfold initCheckCode
    wram_exec [hx.hdbase, hx.hsrc, hcert_s, hcode0, hx.czero, hx.hvbase, hx.cone, hx.hsbase,
      hf_ds, hf_vs]
    refine ⟨((((((hx.set (by decide)).set (by decide)).set (by decide)).write_ge
        (by omega)).write_ge (by have := I.stkBase_eq_visBase_add_n; omega)).set
          (by decide)), ?_⟩
    simp only [h0, ↓reduceIte]
    refine ⟨by wram_simp [hok], by wram_simp; rfl, ?_, ?_⟩
    · intro v
      change (Function.update (Function.update x.mem (I.visBase + I.graph.source.val) 1)
        I.stkBase I.graph.source.val) (I.visBase + v.val) = _
      have hne_stk : I.visBase + v.val ≠ I.stkBase := by
        have := I.visBase_add_lt_stkBase v.isLt; omega
      rw [Function.update_of_ne hne_stk]
      by_cases hvs : v = I.graph.source
      · subst hvs; simp
      · have hne_v : I.visBase + v.val ≠ I.visBase + I.graph.source.val := by
          intro h; exact hvs (Fin.ext (by omega))
        rw [Function.update_of_ne hne_v, hmem, I.init_past (by omega)]
        simp [hvs]
    · intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      change (Function.update (Function.update x.mem (I.visBase + I.graph.source.val) 1)
        I.stkBase I.graph.source.val) (I.stkBase + 0) = _
      simp
  · have hne0 : encodeDist (I.cert I.graph.source) ≠ 0 := by
      intro heq
      have hdec := decodeDist_encodeDist (I.cert I.graph.source)
      rw [heq] at hdec
      exact h0 hdec.symm
    unfold initCheckCode
    wram_exec [hx.hdbase, hx.hsrc, hcert_s, hx.czero, hf_ds, hne0]
    refine ⟨(((hx.set (by decide)).set (by decide)).set (by decide)).set (by decide), ?_⟩
    simp only [h0, ↓reduceIte]
    exact ⟨by wram_simp, by wram_simp⟩

/-- One edge inspection `certifyEdgeCode` matches a single step of `scanEdges` in at most `60`
instructions. -/
private theorem certifyEdgeCode_spec (I : CertInstance) {w : ℕ} (hfit : Fits w I.wordBound)
    (u₀ : Fin I.graph.n) {a : ℤ} (hdu_eq : I.cert u₀ = a)
    {i : ℕ} (hi : i < (I.graph.adj u₀).length)
    {stack : List (Fin I.graph.n)} {reachable : Finset (Fin I.graph.n)}
    (hlen_le : stack.length ≤ I.graph.n)
    {x : Data (22 + 9)} (hx : CertCtx I x) (hrep : StateRep I stack reachable x)
    (hok : x.regs ok = 1) (hu : x.regs u = u₀.val) (hdu : x.regs du = Signed.encode a)
    (hj : x.regs j = I.graph.offset u₀ + i) :
    let e := (I.graph.adj u₀)[i]
    ∃ y, ExecWithin w certifyEdgeCode x y 60 ∧ CertCtx I y ∧
      y.regs u = u₀.val ∧ y.regs du = Signed.encode a ∧
      y.regs j = I.graph.offset u₀ + i ∧ y.regs jEnd = x.regs jEnd ∧
      if I.cert u₀ + (e.2 : WithTop ℤ) < I.cert e.1 then
        y.regs ok = 0
      else if e.1 ∉ reachable ∧ I.cert e.1 = I.cert u₀ + (e.2 : WithTop ℤ) then
        y.regs ok = 1 ∧ StateRep I (e.1 :: stack) (insert e.1 reachable) y
      else
        y.regs ok = 1 ∧ StateRep I stack reachable y := by
  dsimp only
  obtain ⟨hw2, h3, hSfit⟩ := I.signed_fits_of_wordBound hfit
  have h2 : Fits w 2 := h3.of_le (by decide)
  have hw_eq : (w - 2) + 2 = w := by omega
  set v₀ := (I.graph.adj u₀)[i].1
  set c₀ := (I.graph.adj u₀)[i].2
  have hj_lt := CSR.offset_add_lt_m I.graph.n I.graph.adj u₀ hi
  have htarget_mem : x.mem ((I.graph.n + 4) + 2 * (I.graph.offset u₀ + i)) = v₀.val :=
    hx.target_eq u₀ hi
  have hweight_mem : x.mem ((I.graph.n + 4) + 2 * (I.graph.offset u₀ + i) + 1) =
      Signed.encode c₀ := hx.weight_eq u₀ hi
  have hf_2j : Fits w (2 * (I.graph.offset u₀ + i)) :=
    I.fits_of_linear hfit (by unfold Instance.m Instance.offset at *; omega)
  have hf_et : Fits w ((I.graph.n + 4) + 2 * (I.graph.offset u₀ + i)) :=
    I.fits_of_linear hfit (by unfold Instance.m Instance.offset at *; omega)
  have hf_ew : Fits w ((I.graph.n + 4) + 2 * (I.graph.offset u₀ + i) + 1) :=
    I.fits_of_linear hfit (by unfold Instance.m Instance.offset at *; omega)
  have hv_lt := v₀.isLt
  have hf_dv : Fits w (I.distBase + v₀.val) := I.fits_distBase_add hfit (le_of_lt hv_lt)
  have hf_vv : Fits w (I.visBase + v₀.val) := I.fits_visBase_add hfit (le_of_lt hv_lt)
  have hf_sp_addr : Fits w (I.stkBase + stack.length) := I.fits_stkBase_add hfit (by omega)
  have hf_sp1 : Fits w (stack.length + 1) :=
    I.fits_of_linear hfit (by omega)
  have ha_sfit : Cslib.GenericRAM.Signed.Fits (w - 2) a :=
    hSfit.of_natAbs_le ((I.natAbs_le_maxAbsCert hdu_eq).trans (Nat.le_add_left _ _))
  have hc_sfit : Cslib.GenericRAM.Signed.Fits (w - 2) c₀ :=
    hSfit.of_natAbs_le ((I.graph.natAbs_le_maxAbsWeight (List.getElem_mem hi)).trans
      (Nat.le_add_right _ _))
  unfold certifyEdgeCode
  wram_exec [hok, hx.cone, hx.ctwo, hj, hx.hebase, htarget_mem, hweight_mem, hdu,
    hf_2j, hf_et, hf_ew]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁_l : x₁.regs Signed.left = Signed.encode a := by rw [hx₁]; wram_simp
  have hx₁_r : x₁.regs Signed.right = Signed.encode c₀ := by rw [hx₁]; wram_simp
  obtain ⟨y₁, hy₁_ex, hy₁_res, hy₁_fr⟩ := Signed.exec_add ha_sfit hc_sfit x₁ hx₁_l hx₁_r
  rw [hw_eq] at hy₁_ex
  dsimp only [Cslib.GenericRAM.Signed.Arithmetic.eval] at hy₁_res
  have hx₁_ctx : CertCtx I x₁ := by
    rw [hx₁]
    exact (((((((hx.set (by decide)).set (by decide)).set (by decide)).set (by decide)).set
      (by decide)).set (by decide)).set (by decide))
  have hy₁_ctx : CertCtx I y₁ := hx₁_ctx.of_frame hy₁_fr
  have hy₁_mem : y₁.mem = x.mem := hy₁_fr.1.trans (by rw [hx₁]; rfl)
  have hy₁_u : y₁.regs u = u₀.val :=
    (hy₁_fr.2 u (Or.inr (by decide))).trans (by rw [hx₁]; wram_simp [hu])
  have hy₁_du : y₁.regs du = Signed.encode a :=
    (hy₁_fr.2 du (Or.inr (by decide))).trans (by rw [hx₁]; wram_simp [hdu])
  have hy₁_j : y₁.regs j = I.graph.offset u₀ + i :=
    (hy₁_fr.2 j (Or.inr (by decide))).trans (by rw [hx₁]; wram_simp [hj])
  have hy₁_jEnd : y₁.regs jEnd = x.regs jEnd :=
    (hy₁_fr.2 jEnd (Or.inr (by decide))).trans (by rw [hx₁]; wram_simp)
  have hy₁_ok : y₁.regs ok = 1 :=
    (hy₁_fr.2 ok (Or.inr (by decide))).trans (by rw [hx₁]; wram_simp [hok])
  have hy₁_sp : y₁.regs sp = stack.length :=
    (hy₁_fr.2 sp (Or.inr (by decide))).trans (by rw [hx₁]; wram_simp [hrep.hsp])
  have hy₁_v : y₁.regs vReg = v₀.val :=
    (hy₁_fr.2 vReg (Or.inr (by decide))).trans (by rw [hx₁]; wram_simp)
  have hdv_mem : y₁.mem (I.distBase + v₀.val) = encodeDist (I.cert v₀) := hy₁_ctx.cert_eq v₀
  refine WP.of_execWithin hy₁_ex ?_
  cases hdv_eq : I.cert v₀ with
  | top =>
    have hlt_true : I.cert u₀ + (c₀ : WithTop ℤ) < (⊤ : WithTop ℤ) := by
      rw [hdu_eq, ← WithTop.coe_add]
      exact WithTop.coe_lt_top _
    wram_exec [hy₁_res, hy₁_ctx.hdbase, hy₁_v, hdv_mem, hdv_eq, encodeDist_top, hy₁_ctx.cone,
      hy₁_ctx.czero, hf_dv]
    refine ⟨(((hy₁_ctx.set (by decide)).set (by decide)).set (by decide)).set (by decide),
      by wram_simp [hy₁_u], by wram_simp [hy₁_du], by wram_simp [hy₁_j],
      by wram_simp [hy₁_jEnd], ?_⟩
    simp only [hlt_true, ↓reduceIte]
    wram_simp
  | coe b =>
    have hne1_b : Signed.encode b ≠ 1 := encode_ne_one b
    wram_exec [hy₁_res, hy₁_ctx.hdbase, hy₁_v, hdv_mem, hdv_eq, encodeDist_coe, hy₁_ctx.cone,
      hf_dv, hne1_b]
    refine WP.name fun x₂ hx₂ => ?_
    have hx₂_l : x₂.regs Signed.left = Signed.encode (a + c₀) := by rw [hx₂]; wram_simp
    have hx₂_r : x₂.regs Signed.right = Signed.encode b := by rw [hx₂]; wram_simp
    obtain ⟨y₂, hy₂_ex, hy₂_res, hy₂_fr⟩ := Signed.exec_less h2 x₂ hx₂_l hx₂_r
    have hx₂_ctx : CertCtx I x₂ := by
      rw [hx₂]
      exact ((((hy₁_ctx.set (by decide)).set (by decide)).set (by decide)).set
        (by decide)).set (by decide)
    have hy₂_ctx : CertCtx I y₂ := hx₂_ctx.of_frame hy₂_fr
    have hy₂_mem : y₂.mem = x.mem := hy₂_fr.1.trans (by rw [hx₂]; exact hy₁_mem)
    have hy₂_u : y₂.regs u = u₀.val :=
      (hy₂_fr.2 u (Or.inr (by decide))).trans (by rw [hx₂]; wram_simp [hy₁_u])
    have hy₂_du : y₂.regs du = Signed.encode a :=
      (hy₂_fr.2 du (Or.inr (by decide))).trans (by rw [hx₂]; wram_simp [hy₁_du])
    have hy₂_j : y₂.regs j = I.graph.offset u₀ + i :=
      (hy₂_fr.2 j (Or.inr (by decide))).trans (by rw [hx₂]; wram_simp [hy₁_j])
    have hy₂_jEnd : y₂.regs jEnd = x.regs jEnd :=
      (hy₂_fr.2 jEnd (Or.inr (by decide))).trans (by rw [hx₂]; wram_simp [hy₁_jEnd])
    have hy₂_ok : y₂.regs ok = 1 :=
      (hy₂_fr.2 ok (Or.inr (by decide))).trans (by rw [hx₂]; wram_simp [hy₁_ok])
    have hy₂_sp : y₂.regs sp = stack.length :=
      (hy₂_fr.2 sp (Or.inr (by decide))).trans (by rw [hx₂]; wram_simp [hy₁_sp])
    have hy₂_v : y₂.regs vReg = v₀.val :=
      (hy₂_fr.2 vReg (Or.inr (by decide))).trans (by rw [hx₂]; wram_simp [hy₁_v])
    have hy₂_dv : y₂.regs dv = Signed.encode b :=
      (hy₂_fr.2 dv (Or.inr (by decide))).trans (by rw [hx₂]; wram_simp)
    have hy₂_sum : y₂.regs sumReg = Signed.encode (a + c₀) :=
      (hy₂_fr.2 sumReg (Or.inr (by decide))).trans (by rw [hx₂]; wram_simp)
    refine WP.of_execWithin hy₂_ex ?_
    by_cases hlt : a + c₀ < b
    · have hlt_wt : I.cert u₀ + (c₀ : WithTop ℤ) < (b : WithTop ℤ) := by
        rw [hdu_eq, ← WithTop.coe_add]
        exact WithTop.coe_lt_coe.2 hlt
      have hres1 : y₂.regs Signed.result = 1 := by simp [hy₂_res, hlt]
      wram_exec [hres1, hy₂_ctx.cone, hy₂_ctx.czero]
      refine ⟨hy₂_ctx.set (by decide), by wram_simp [hy₂_u], by wram_simp [hy₂_du],
        by wram_simp [hy₂_j], by wram_simp [hy₂_jEnd], ?_⟩
      simp only [hlt_wt, ↓reduceIte]
      wram_simp
    · have hnot_lt_wt : ¬ (I.cert u₀ + (c₀ : WithTop ℤ) < (b : WithTop ℤ)) := by
        rw [hdu_eq, ← WithTop.coe_add, WithTop.coe_lt_coe]
        exact hlt
      have hres0 : y₂.regs Signed.result = 0 := by simp [hy₂_res, hlt]
      by_cases heq_ab : b = a + c₀
      · have heq_enc : Signed.encode b = Signed.encode (a + c₀) := congrArg Signed.encode heq_ab
        have heq_wt : (b : WithTop ℤ) = I.cert u₀ + (c₀ : WithTop ℤ) := by
          rw [hdu_eq, ← WithTop.coe_add, heq_ab]
        have hvis_mem : y₂.mem (I.visBase + v₀.val) = if v₀ ∈ reachable then 1 else 0 := by
          rw [hy₂_mem]; exact hrep.hvis v₀
        by_cases hv_mem : v₀ ∈ reachable
        · have hvis1 : y₂.mem (I.visBase + v₀.val) = 1 := by simp [hvis_mem, hv_mem]
          wram_exec [hres0, hy₂_ctx.cone, hy₂_dv, hy₂_sum, heq_enc, hy₂_ctx.hvbase, hy₂_v,
            hvis1, hy₂_ctx.czero, hf_vv]
          refine ⟨((hy₂_ctx.set (by decide)).set (by decide)).set (by decide),
            by wram_simp [hy₂_u], by wram_simp [hy₂_du], by wram_simp [hy₂_j],
            by wram_simp [hy₂_jEnd], ?_⟩
          simp only [hnot_lt_wt, hv_mem, not_true_eq_false, false_and, ↓reduceIte]
          exact ⟨by wram_simp [hy₂_ok], hrep.of_eq (by wram_simp [hy₂_sp, hrep.hsp]) hy₂_mem⟩
        · have hvis0 : y₂.mem (I.visBase + v₀.val) = 0 := by simp [hvis_mem, hv_mem]
          wram_exec [hres0, hy₂_ctx.cone, hy₂_dv, hy₂_sum, heq_enc, hy₂_ctx.hvbase, hy₂_v,
            hvis0, hy₂_ctx.czero, hy₂_ctx.hsbase, hy₂_sp, hf_vv, hf_sp_addr, hf_sp1]
          refine ⟨((((((hy₂_ctx.set (by decide)).set (by decide)).write_ge (by omega)).set
              (by decide)).write_ge (by
                have := I.stkBase_eq_visBase_add_n; omega)).set
                (by decide)),
            by wram_simp [hy₂_u], by wram_simp [hy₂_du], by wram_simp [hy₂_j],
            by wram_simp [hy₂_jEnd], ?_⟩
          simp only [hnot_lt_wt, ↓reduceIte]
          have hcond_push :
              v₀ ∉ reachable ∧ (b : WithTop ℤ) = I.cert u₀ + (c₀ : WithTop ℤ) :=
            ⟨hv_mem, heq_wt⟩
          simp only [hcond_push]
          refine ⟨by wram_simp [hy₂_ok], ?_⟩
          exact hrep.push v₀ _ (by wram_simp) (by
            simp only [Data.set_mem, Data.write_mem, hy₂_mem])
      · have hne_enc : Signed.encode b ≠ Signed.encode (a + c₀) := by
          intro h
          have hd := congrArg Signed.decode h
          rw [Signed.decode_encode, Signed.decode_encode] at hd
          exact heq_ab hd
        have hne_wt : (b : WithTop ℤ) ≠ I.cert u₀ + (c₀ : WithTop ℤ) := by
          rw [hdu_eq, ← WithTop.coe_add, ne_eq, WithTop.coe_eq_coe]
          exact heq_ab
        wram_exec [hres0, hy₂_ctx.cone, hy₂_dv, hy₂_sum, hne_enc]
        refine ⟨hy₂_ctx.set (by decide), by wram_simp [hy₂_u], by wram_simp [hy₂_du],
          by wram_simp [hy₂_j], by wram_simp [hy₂_jEnd], ?_⟩
        simp only [hnot_lt_wt, ↓reduceIte]
        have hcond_no : ¬ (v₀ ∉ reachable ∧ (b : WithTop ℤ) = I.cert u₀ + (c₀ : WithTop ℤ)) :=
          fun h => hne_wt h.2
        simp only [hcond_no, ↓reduceIte]
        exact ⟨by wram_simp [hy₂_ok], hrep.of_eq (by wram_simp [hy₂_sp, hrep.hsp]) hy₂_mem⟩

/-- When `ok = 0`, `certifyEdgeCode` is a no-op taking at most `3` instructions. -/
private theorem certifyEdgeCode_noop (I : CertInstance) {w : ℕ}
    {x : Data (22 + 9)} (hx : CertCtx I x) (hok : x.regs ok = 0) :
    ∃ y, ExecWithin w certifyEdgeCode x y 3 ∧ CertCtx I y ∧
      y.regs ok = 0 ∧ y.regs j = x.regs j ∧ y.regs jEnd = x.regs jEnd := by
  unfold certifyEdgeCode
  wram_exec [hok, hx.cone]
  exact ⟨hx.set (by decide), by wram_simp [hok], by wram_simp, by wram_simp⟩

/-- When `ok = 0`, `certifyEdgeLoop` drains the remaining suffix of edges in `6 * rem + 2`
instructions while preserving `ok = 0`. -/
private theorem certifyEdgeLoop_noop (I : CertInstance) {w : ℕ} (hfit : Fits w I.wordBound) :
    ∀ (rem j₀ : ℕ) (x : Data (22 + 9)),
      j₀ + rem ≤ I.graph.m →
      CertCtx I x → x.regs ok = 0 → x.regs j = j₀ → x.regs jEnd = j₀ + rem →
      ∃ y, ExecWithin w certifyEdgeLoop x y (6 * rem + 2) ∧ CertCtx I y ∧ y.regs ok = 0
  | 0, j₀, x, _, hx, hok, hj, hjEnd => by
    have hexit : ¬(Cond.lt j jEnd).Holds x := by
      simp [Cond.holds_lt, hj, hjEnd]
    exact ⟨x, (Exec.loop_exit hexit).within.mono (by omega), hx, hok⟩
  | rem + 1, j₀, x, hle, hx, hok, hj, hjEnd => by
    have hcond : (Cond.lt j jEnd).Holds x := by
      simp only [Cond.holds_lt, hj, hjEnd]; omega
    obtain ⟨y₁, hy₁_ex, hy₁_ctx, hy₁_ok, hy₁_j, hy₁_jEnd⟩ := certifyEdgeCode_noop I hx hok
    have hf_j1 : Fits w (j₀ + 1) := I.fits_of_linear hfit (by omega)
    have hinc : ExecWithin w (ram[ j ← j + cOne ]) y₁ (y₁.set j (j₀ + 1)) 1 := by
      ram_eval [hy₁_j.trans hj, hy₁_ctx.cone, hf_j1]
    set y₂ := y₁.set j (j₀ + 1)
    obtain ⟨z, hz_ex, hz_ctx, hz_ok⟩ := certifyEdgeLoop_noop I hfit rem (j₀ + 1) y₂
      (by omega) (hy₁_ctx.set (by decide)) (by simpa [y₂] using hy₁_ok) (by simp [y₂])
      (by simp only [y₂, Data.set_regs_of_ne (by decide : jEnd ≠ j), hy₁_jEnd, hjEnd]; omega)
    exact ⟨z, (ExecWithin.loop_iter hcond (hy₁_ex.seq hinc) hz_ex).mono (by omega), hz_ctx, hz_ok⟩

/-- `certifyEdgeLoop` executes `scanEdges I.cert u₀ es stack reachable` exactly within
`64 * es.length + 2` instructions. -/
private theorem certifyEdgeLoop_spec (I : CertInstance) {w : ℕ} (hfit : Fits w I.wordBound)
    (u₀ : Fin I.graph.n) {a : ℤ} (hdu_eq : I.cert u₀ = a) :
    ∀ (es : List (Fin I.graph.n × ℤ)) (i : ℕ)
      (stack : List (Fin I.graph.n)) (reachable : Finset (Fin I.graph.n))
      (x : Data (22 + 9))
      (hlen : i + es.length = (I.graph.adj u₀).length),
      (∀ k (hk : k < es.length), (I.graph.adj u₀)[i + k]'(by omega) = es[k]) →
      stack.Nodup → (∀ v ∈ stack, v ∈ reachable) →
      CertCtx I x → StateRep I stack reachable x → x.regs ok = 1 →
      x.regs u = u₀.val → x.regs du = Signed.encode a →
      x.regs j = I.graph.offset u₀ + i →
      x.regs jEnd = I.graph.offset u₀ + (I.graph.adj u₀).length →
      ∃ y, ExecWithin w certifyEdgeLoop x y (64 * es.length + 2) ∧ CertCtx I y ∧
        match (scanEdges I.cert u₀ es stack reachable 0).1 with
        | none => y.regs ok = 0
        | some (stack', reachable') => y.regs ok = 1 ∧ StateRep I stack' reachable' y
  | [], i, stack, reachable, x, hlen, _, _, _, hx, hrep, hok, _, _, hj, hjEnd => by
    have hexit : ¬(Cond.lt j jEnd).Holds x := by
      simp [Cond.holds_lt, hj, hjEnd, ← hlen]
    refine ⟨x, (Exec.loop_exit hexit).within.mono (by omega), hx, ?_⟩
    rw [scanEdges_nil]
    exact ⟨hok, hrep⟩
  | e :: es, i, stack, reachable, x, hlen, hget, hnd, hsub, hx, hrep, hok, hu, hdu, hj, hjEnd => by
    have hlen' : i + (es.length + 1) = (I.graph.adj u₀).length := by
      simpa only [List.length_cons] using hlen
    have hi_lt : i < (I.graph.adj u₀).length := by omega
    have he0 : (I.graph.adj u₀)[i]'hi_lt = e := hget 0 (Nat.zero_lt_succ _)
    have hstack_le : stack.length ≤ I.graph.n := by
      have h1 : stack.length = stack.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      have h2 : stack.toFinset.card ≤ (Finset.univ : Finset (Fin I.graph.n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at h2
      omega
    have hcond : (Cond.lt j jEnd).Holds x := by
      simp only [Cond.holds_lt, hj, hjEnd]; omega
    obtain ⟨y₁, hy₁_ex, hy₁_ctx, hy₁_u, hy₁_du, hy₁_j, hy₁_jEnd, hy₁_post⟩ :=
      certifyEdgeCode_spec I hfit u₀ hdu_eq hi_lt hstack_le hx hrep hok hu hdu hj
    rw [he0] at hy₁_post
    have hj_lt := CSR.offset_add_lt_m I.graph.n I.graph.adj u₀ hi_lt
    have hf_j1 : Fits w (I.graph.offset u₀ + i + 1) :=
      I.fits_of_linear hfit (by unfold Instance.m Instance.offset at *; omega)
    have hinc : ExecWithin w (ram[ j ← j + cOne ]) y₁ (y₁.set j (I.graph.offset u₀ + i + 1)) 1 := by
      ram_eval [hy₁_j, hy₁_ctx.cone, hf_j1]
    set y₂ := y₁.set j (I.graph.offset u₀ + i + 1)
    have hy₂_ctx : CertCtx I y₂ := hy₁_ctx.set (by decide)
    have hget' : ∀ k (hk : k < es.length), (I.graph.adj u₀)[(i + 1) + k]'(by omega) = es[k] := by
      intro k hk
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hget (k + 1) (Nat.succ_lt_succ hk)
    have hjEnd_eq : I.graph.offset u₀ + (I.graph.adj u₀).length =
        (I.graph.offset u₀ + i + 1) + es.length := by omega
    rcases e with ⟨v₀, c₀⟩
    rw [scanEdges_cons]
    dsimp only at hy₁_post ⊢
    split_ifs with hlt htight
    · simp only [hlt, ↓reduceIte] at hy₁_post
      have hrem_le : (I.graph.offset u₀ + i + 1) + es.length ≤ I.graph.m := by
        rw [← hjEnd_eq]
        have hsucc := I.graph.offset_succ u₀.isLt
        have hmono := I.graph.offset_mono (Nat.add_one_le_iff.2 u₀.isLt)
        rw [I.graph.offset_n] at hmono
        change I.graph.offset u₀.val + (I.graph.adj ⟨u₀.val, u₀.isLt⟩).length ≤ I.graph.m
        omega
      obtain ⟨z, hz_ex, hz_ctx, hz_ok⟩ := certifyEdgeLoop_noop I hfit es.length
        (I.graph.offset u₀ + i + 1) y₂ hrem_le hy₂_ctx (by simpa [y₂] using hy₁_post)
        (by simp [y₂]) (by simp only [y₂, Data.set_regs_of_ne (by decide : jEnd ≠ j), hy₁_jEnd,
          hjEnd, hjEnd_eq])
      refine ⟨z, (ExecWithin.loop_iter hcond (hy₁_ex.seq hinc) hz_ex).mono ?_, hz_ctx, hz_ok⟩
      simp only [List.length_cons]
      omega
    · simp only [hlt, ↓reduceIte] at hy₁_post
      simp only [htight] at hy₁_post
      obtain ⟨hy₁_ok, hy₁_rep⟩ := hy₁_post
      have hnd' : (v₀ :: stack).Nodup :=
        List.nodup_cons.2 ⟨fun hvs => htight.1 (hsub v₀ hvs), hnd⟩
      have hsub' : ∀ v ∈ v₀ :: stack, v ∈ insert v₀ reachable := by
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hvs
        · exact Finset.mem_insert_self v reachable
        · exact Finset.mem_insert_of_mem (hsub v hvs)
      rw [scanEdges_fst_step_indep I.cert u₀ es (v₀ :: stack) (insert v₀ reachable) 1 0]
      obtain ⟨z, hz_ex, hz_ctx, hz_post⟩ := certifyEdgeLoop_spec I hfit u₀ hdu_eq es (i + 1)
        (v₀ :: stack) (insert v₀ reachable) y₂ (by omega) hget' hnd' hsub' hy₂_ctx
        (hy₁_rep.of_eq (by simp [y₂]) rfl) (by simpa [y₂] using hy₁_ok)
        (by simpa [y₂] using hy₁_u) (by simpa [y₂] using hy₁_du)
        (by simp [y₂]; omega)
        (by simp only [y₂, Data.set_regs_of_ne (by decide : jEnd ≠ j), hy₁_jEnd, hjEnd])
      refine ⟨z, (ExecWithin.loop_iter hcond (hy₁_ex.seq hinc) hz_ex).mono ?_, hz_ctx, hz_post⟩
      simp only [List.length_cons]
      omega
    · simp only [hlt, ↓reduceIte] at hy₁_post
      simp only [htight] at hy₁_post
      obtain ⟨hy₁_ok, hy₁_rep⟩ := hy₁_post
      rw [scanEdges_fst_step_indep I.cert u₀ es stack reachable 1 0]
      obtain ⟨z, hz_ex, hz_ctx, hz_post⟩ := certifyEdgeLoop_spec I hfit u₀ hdu_eq es (i + 1)
        stack reachable y₂ (by omega) hget' hnd hsub hy₂_ctx
        (hy₁_rep.of_eq (by simp [y₂]) rfl) (by simpa [y₂] using hy₁_ok)
        (by simpa [y₂] using hy₁_u) (by simpa [y₂] using hy₁_du)
        (by simp [y₂]; omega)
        (by simp only [y₂, Data.set_regs_of_ne (by decide : jEnd ≠ j), hy₁_jEnd, hjEnd])
      refine ⟨z, (ExecWithin.loop_iter hcond (hy₁_ex.seq hinc) hz_ex).mono ?_, hz_ctx, hz_post⟩
      simp only [List.length_cons]
      omega

/-- Loop invariant for `dfsWhileCode`, mirroring `DfsInv` from `Correctness.lean` on
`Fin I.graph.n`. -/
private structure WramDfsInv (I : CertInstance) (fuel : ℕ)
    (stack : List (Fin I.graph.n)) (reachable popped : Finset (Fin I.graph.n)) : Prop where
  nodup : stack.Nodup
  stack_sub : ∀ v ∈ stack, v ∈ reachable
  popped_sub : popped ⊆ reachable
  partition : ∀ v ∈ reachable, v ∈ popped ↔ v ∉ stack
  fuel_ok : I.graph.n ≤ popped.card + fuel
  finite : ∀ v ∈ reachable, I.cert v ≠ ⊤

/-- `dfsWhileCode` matches `dfsLoop I.graph.adj I.cert` exactly in linear time
`∑ u ∈ univ \ popped, (16 + 64 * (adj u).length) + 2`. -/
private theorem dfsWhileCode_spec (I : CertInstance) {w : ℕ} (hfit : Fits w I.wordBound) :
    ∀ (fuel : ℕ) (stack : List (Fin I.graph.n)) (reachable popped : Finset (Fin I.graph.n))
      (x : Data (22 + 9)),
      WramDfsInv I fuel stack reachable popped →
      CertCtx I x → StateRep I stack reachable x → x.regs ok = 1 →
      ∃ y, ExecWithin w dfsWhileCode x y
          ((∑ u ∈ (Finset.univ : Finset (Fin I.graph.n)) \ popped,
            (16 + 64 * (I.graph.adj u).length)) + 2) ∧
        CertCtx I y ∧
        match (dfsLoop I.graph.adj I.cert fuel stack reachable 0).1 with
        | none => y.regs ok = 0
        | some R => y.regs ok = 1 ∧ StateRep I [] R y
  | 0, stack, reachable, popped, x, hinv, hx, hrep, hok => by
    cases stack with
    | nil =>
      have hexit : ¬(Cond.lt cZero sp).Holds x := by
        simp [Cond.holds_lt, hx.czero, hrep.hsp]
      refine ⟨x, (Exec.loop_exit hexit).within.mono (by omega), hx, ?_⟩
      rw [dfsLoop_nil]
      exact ⟨hok, hrep⟩
    | cons u₀ rest =>
      have hu_reach : u₀ ∈ reachable := hinv.stack_sub u₀ List.mem_cons_self
      have hu_not_pop : u₀ ∉ popped := fun hp =>
        ((hinv.partition u₀ hu_reach).1 hp) List.mem_cons_self
      have hsub : popped ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun heq =>
          hu_not_pop (heq ▸ Finset.mem_univ u₀)⟩
      have hlt : popped.card < (Finset.univ : Finset (Fin I.graph.n)).card :=
        Finset.card_lt_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hlt
      have hok_f := hinv.fuel_ok
      omega
  | fuel + 1, stack, reachable, popped, x, hinv, hx, hrep, hok => by
    cases stack with
    | nil =>
      have hexit : ¬(Cond.lt cZero sp).Holds x := by
        simp [Cond.holds_lt, hx.czero, hrep.hsp]
      refine ⟨x, (Exec.loop_exit hexit).within.mono (by omega), hx, ?_⟩
      rw [dfsLoop_nil]
      exact ⟨hok, hrep⟩
    | cons u₀ rest =>
      rw [dfsLoop_cons_succ]
      have hu_reach : u₀ ∈ reachable := hinv.stack_sub u₀ List.mem_cons_self
      have hu_not_pop : u₀ ∉ popped := fun hp =>
        ((hinv.partition u₀ hu_reach).1 hp) List.mem_cons_self
      have hu_sdiff : u₀ ∈ (Finset.univ : Finset (Fin I.graph.n)) \ popped :=
        Finset.mem_sdiff.2 ⟨Finset.mem_univ u₀, hu_not_pop⟩
      have hsum_split :
          ∑ u ∈ (Finset.univ : Finset (Fin I.graph.n)) \ popped,
            (16 + 64 * (I.graph.adj u).length) =
            (16 + 64 * (I.graph.adj u₀).length) +
              ∑ u ∈ (Finset.univ : Finset (Fin I.graph.n)) \ insert u₀ popped,
                (16 + 64 * (I.graph.adj u).length) := by
        have hsdiff_eq : (Finset.univ : Finset (Fin I.graph.n)) \ insert u₀ popped =
            ((Finset.univ : Finset (Fin I.graph.n)) \ popped).erase u₀ := by
          ext v
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase]
          tauto
        rw [hsdiff_eq, ← Finset.add_sum_erase _ _ hu_sdiff]
      obtain ⟨a, ha_eq⟩ := WithTop.ne_top_iff_exists.1 (hinv.finite u₀ hu_reach)
      have hcond : (Cond.lt cZero sp).Holds x := by
        simp only [Cond.holds_lt, hx.czero, hrep.hsp, List.length_cons]
        omega
      have hrest_le : rest.length < I.graph.n := by
        have hnd := hinv.nodup
        have h1 : (u₀ :: rest).length = (u₀ :: rest).toFinset.card :=
          (List.toFinset_card_of_nodup hnd).symm
        have h2 : (u₀ :: rest).toFinset.card ≤ (Finset.univ : Finset (Fin I.graph.n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        rw [Finset.card_univ, Fintype.card_fin] at h2
        rw [List.length_cons] at h1
        omega
      have hstk_top : x.mem (I.stkBase + rest.length) = u₀.val := by
        have h := hrep.hstk rest.length (by simp)
        simpa [List.reverse_cons] using h
      have hdu_mem : x.mem (I.distBase + u₀.val) = Signed.encode a := by
        rw [hx.cert_eq u₀, ha_eq.symm, encodeDist_coe]
      have hoff0 : x.mem (3 + u₀.val) = I.graph.offset u₀.val := hx.offset_eq (le_of_lt u₀.isLt)
      have hoff1 : x.mem (3 + u₀.val + 1) = I.graph.offset (u₀.val + 1) := by
        rw [show 3 + u₀.val + 1 = 3 + (u₀.val + 1) by omega]
        exact hx.offset_eq (Nat.succ_le_of_lt u₀.isLt)
      have hf_stk : Fits w (I.stkBase + rest.length) := I.fits_stkBase_add hfit (by omega)
      have hf_du : Fits w (I.distBase + u₀.val) := I.fits_distBase_add hfit (le_of_lt u₀.isLt)
      have hf_off0 : Fits w (3 + u₀.val) := by
        have := u₀.isLt; exact I.fits_of_linear hfit (by omega)
      have hf_off1 : Fits w (3 + u₀.val + 1) := by
        have := u₀.isLt; exact I.fits_of_linear hfit (by omega)
      have hf_rest : Fits w rest.length := I.fits_of_linear hfit (by omega)
      have hprep : ∃ x₁, ExecWithin w dfsPrepCode x x₁ 9 ∧
          CertCtx I x₁ ∧ StateRep I rest reachable x₁ ∧ x₁.regs ok = 1 ∧
          x₁.regs u = u₀.val ∧ x₁.regs du = Signed.encode a ∧
          x₁.regs j = I.graph.offset u₀ + 0 ∧
          x₁.regs jEnd = I.graph.offset u₀ + (I.graph.adj u₀).length := by
        have hsub_len : (u₀ :: rest).length - 1 = rest.length := by simp
        unfold dfsPrepCode
        wram_exec [hrep.hsp, hx.cone, hsub_len, hx.hsbase, hstk_top, hx.hdbase, hdu_mem,
          hx.cthree, hoff0, hoff1, hf_stk, hf_du, hf_off0, hf_off1, hf_rest]
        refine ⟨((((((((hx.set (by decide)).set (by decide)).set (by decide)).set (by decide)).set
            (by decide)).set (by decide)).set (by decide)).set (by decide)).set (by decide),
          ?_, by wram_simp [hok], by wram_simp, by wram_simp, by wram_simp, ?_⟩
        · refine ⟨by wram_simp, fun v => hrep.hvis v, fun k hk => ?_⟩
          have hk' : k < (u₀ :: rest).length := by simp only [List.length_cons]; omega
          have h := hrep.hstk k hk'
          have hrev : (u₀ :: rest).reverse[k]'(by simpa using hk') =
              rest.reverse[k]'(by simpa using hk) := by
            simp only [List.reverse_cons]
            exact List.getElem_append_left (by simpa using hk)
          rw [hrev] at h
          exact h
        · wram_simp
          exact I.graph.offset_succ u₀.isLt
      obtain ⟨x₁, hx₁_ex, hx₁_ctx, hx₁_rep, hx₁_ok, hx₁_u, hx₁_du, hx₁_j, hx₁_jEnd⟩ := hprep
      have hrest_nd : rest.Nodup := (List.nodup_cons.1 hinv.nodup).2
      have hu_not_rest : u₀ ∉ rest := (List.nodup_cons.1 hinv.nodup).1
      have hrest_sub : ∀ v ∈ rest, v ∈ reachable :=
        fun v hv => hinv.stack_sub v (List.mem_cons_of_mem u₀ hv)
      obtain ⟨x₂, hx₂_ex, hx₂_ctx, hx₂_post⟩ := certifyEdgeLoop_spec I hfit u₀ ha_eq.symm
        (I.graph.adj u₀) 0 rest reachable x₁ (by simp) (fun k _ => by simp) hrest_nd hrest_sub
        hx₁_ctx hx₁_rep hx₁_ok hx₁_u hx₁_du hx₁_j hx₁_jEnd
      have hscan_indep := scanEdges_fst_step_indep I.cert u₀ (I.graph.adj u₀) rest reachable 1 0
      obtain ⟨_, hscan_spec⟩ := scanEdges_spec I.cert u₀ (I.graph.adj u₀) rest reachable 0
      cases hres1 : scanEdges I.cert u₀ (I.graph.adj u₀) rest reachable 1 with
      | mk ores1 steps1 =>
        rw [hres1] at hscan_indep
        dsimp only at hscan_indep ⊢
        rw [← hscan_indep] at hx₂_post hscan_spec
        cases ores1 with
        | none =>
          dsimp only at hx₂_post ⊢
          have htail : ∃ x₃, ExecWithin w dfsTailCode x₂ x₃ 3 ∧
              CertCtx I x₃ ∧ x₃.regs ok = 0 ∧ x₃.regs sp = 0 := by
            unfold dfsTailCode
            wram_exec [hx₂_post, hx₂_ctx.czero]
            exact ⟨hx₂_ctx.set (by decide), by wram_simp [hx₂_post], by wram_simp⟩
          obtain ⟨x₃, hx₃_ex, hx₃_ctx, hx₃_ok, hx₃_sp⟩ := htail
          have hbody_ex : ExecWithin w dfsBodyCode x x₃ (64 * (I.graph.adj u₀).length + 14) :=
            (hx₁_ex.seq (hx₂_ex.seq hx₃_ex)).mono (by omega)
          have hexit : ¬(Cond.lt cZero sp).Holds x₃ := by
            simp [Cond.holds_lt, hx₃_ctx.czero, hx₃_sp]
          refine ⟨x₃, (ExecWithin.loop_iter hcond hbody_ex (Exec.loop_exit hexit).within).mono ?_,
            hx₃_ctx, hx₃_ok⟩
          rw [hsum_split]
          omega
        | some p =>
          rcases p with ⟨stack', reachable'⟩
          dsimp only at hx₂_post hscan_spec ⊢
          obtain ⟨hx₂_ok, hx₂_rep⟩ := hx₂_post
          obtain ⟨_, hsub_r, hmem_r, _, hmem_s, hcard_nd⟩ := hscan_spec
          have htail : ∃ x₃, ExecWithin w dfsTailCode x₂ x₃ 3 ∧
              CertCtx I x₃ ∧ StateRep I stack' reachable' x₃ ∧ x₃.regs ok = 1 := by
            unfold dfsTailCode
            wram_exec [hx₂_ok, hx₂_ctx.czero]
            exact ⟨hx₂_ctx.set (by decide), hx₂_rep.of_eq (by wram_simp) rfl,
              by wram_simp [hx₂_ok]⟩
          obtain ⟨x₃, hx₃_ex, hx₃_ctx, hx₃_rep, hx₃_ok⟩ := htail
          have hbody_ex : ExecWithin w dfsBodyCode x x₃ (64 * (I.graph.adj u₀).length + 14) :=
            (hx₁_ex.seq (hx₂_ex.seq hx₃_ex)).mono (by omega)
          have hinv' : WramDfsInv I fuel stack' reachable' (insert u₀ popped) := by
            refine ⟨(hcard_nd hrest_sub).2 hrest_nd, ?_, ?_, ?_, ?_, ?_⟩
            · intro v hv
              rcases (hmem_s v).1 hv with hvrest | ⟨hvr', _⟩
              · exact hsub_r (hrest_sub v hvrest)
              · exact hvr'
            · intro v hv
              rcases Finset.mem_insert.1 hv with rfl | hvp
              · exact hsub_r hu_reach
              · exact hsub_r (hinv.popped_sub hvp)
            · intro v hv
              rw [Finset.mem_insert, hmem_s v]
              by_cases hvr : v ∈ reachable
              · constructor
                · rintro (rfl | hvp)
                  · rintro (hrest | ⟨_, hnot⟩)
                    · exact hu_not_rest hrest
                    · exact hnot hu_reach
                  · rintro (hrest | ⟨_, hnot⟩)
                    · exact ((hinv.partition v hvr).1 hvp) (List.mem_cons_of_mem u₀ hrest)
                    · exact hnot hvr
                · intro hnot
                  by_cases hvu : v = u₀
                  · exact Or.inl hvu
                  · right
                    refine (hinv.partition v hvr).2 ?_
                    intro hvcons
                    rcases List.mem_cons.1 hvcons with rfl | hvrest
                    · exact hvu rfl
                    · exact hnot (Or.inl hvrest)
              · constructor
                · rintro (rfl | hvp)
                  · exact absurd hu_reach hvr
                  · exact absurd (hinv.popped_sub hvp) hvr
                · intro hnot
                  exact absurd (Or.inr ⟨hv, hvr⟩) hnot
            · rw [Finset.card_insert_of_notMem hu_not_pop]
              have hok_f := hinv.fuel_ok
              omega
            · intro v hv
              rcases hmem_r v hv with hvr | ⟨w₀, _, hteq⟩
              · exact hinv.finite v hvr
              · rw [hteq, ha_eq.symm, ← WithTop.coe_add]
                exact WithTop.coe_ne_top
          obtain ⟨y, hy_ex, hy_ctx, hy_post⟩ :=
            dfsWhileCode_spec I hfit fuel stack' reachable' (insert u₀ popped) x₃
              hinv' hx₃_ctx hx₃_rep hx₃_ok
          rw [dfsLoop_fst_step_indep I.graph.adj I.cert fuel stack' reachable' steps1 0]
          refine ⟨y, (ExecWithin.loop_iter hcond hbody_ex hy_ex).mono ?_, hy_ctx, hy_post⟩
          rw [hsum_split]
          omega

/-- `finalCheckCode` executes lines 198–202 of `main.tex` in at most `14 * n + 6` instructions. -/
private theorem finalCheckCode_spec (I : CertInstance) {w : ℕ} (hfit : Fits w I.wordBound)
    {reachable : Finset (Fin I.graph.n)} {x : Data (22 + 9)} (hx : CertCtx I x)
    (hok : x.regs ok = 1) (hvis : ∀ v : Fin I.graph.n, x.mem (I.visBase + v.val) =
      if v ∈ reachable then 1 else 0) :
    ∃ y, ExecWithin w finalCheckCode x y (14 * I.graph.n + 6) ∧
      y.regs ok = (checkUnreachable I.cert reachable (List.finRange I.graph.n) 0).1.toNat := by
  let P (k : ℕ) (y : Data (22 + 9)) : Prop :=
    CertCtx I y ∧ y.mem = x.mem ∧
      y.regs ok = (decide (∀ v : Fin I.graph.n, v.val < k → v ∉ reachable → I.cert v = ⊤)).toNat
  have hbody (y : Data (22 + 9)) (hy : P (y.regs u) y) (hlt : y.regs u < I.graph.n) :
      ∃ z, ExecWithin w finalCheckBody y z 12 ∧ P (y.regs u + 1) z ∧ z.regs u = y.regs u + 1 := by
    obtain ⟨hy_ctx, hy_mem, hy_ok⟩ := hy
    set k := y.regs u with hk_eq
    set v₀ : Fin I.graph.n := ⟨k, hlt⟩
    have hf_vv : Fits w (I.visBase + k) := I.fits_visBase_add hfit (le_of_lt hlt)
    have hf_dv : Fits w (I.distBase + k) := I.fits_distBase_add hfit (le_of_lt hlt)
    have hf_k1 : Fits w (k + 1) := I.fits_of_linear hfit (by omega)
    have hvm : y.mem (I.visBase + k) = if v₀ ∈ reachable then 1 else 0 := by
      rw [hy_mem]; exact hvis v₀
    have hdm : y.mem (I.distBase + k) = encodeDist (I.cert v₀) := hy_ctx.cert_eq v₀
    have hstep_prop :
        (∀ v : Fin I.graph.n, v.val < k + 1 → v ∉ reachable → I.cert v = ⊤) ↔
          (∀ v : Fin I.graph.n, v.val < k → v ∉ reachable → I.cert v = ⊤) ∧
            (v₀ ∉ reachable → I.cert v₀ = ⊤) := by
      constructor
      · intro h
        exact ⟨fun v hv => h v (by omega), h v₀ (by simp [v₀])⟩
      · rintro ⟨hprev, hcurr⟩ v hv hnr
        by_cases hvk : v.val = k
        · have heqv : v = v₀ := Fin.ext hvk
          exact heqv ▸ hcurr (heqv ▸ hnr)
        · exact hprev v (by omega) hnr
    unfold finalCheckBody
    by_cases hv_mem : v₀ ∈ reachable
    · have hvm1 : y.mem (I.visBase + k) = 1 := by simp [hvm, hv_mem]
      wram_exec [hy_ctx.hvbase, hk_eq.symm, hvm1, hy_ctx.czero, hy_ctx.cone, hf_vv, hf_k1]
      refine ⟨⟨(((hy_ctx.set (by decide)).set (by decide)).set (by decide)).set (by decide),
        hy_mem, ?_⟩, by wram_simp⟩
      wram_simp [hy_ok]
      apply congrArg Bool.toNat
      rw [decide_eq_decide]
      have hdrop :
          ((∀ v : Fin I.graph.n, v.val < k → v ∉ reachable → I.cert v = ⊤) ∧
            (v₀ ∉ reachable → I.cert v₀ = ⊤)) ↔
          (∀ v : Fin I.graph.n, v.val < k → v ∉ reachable → I.cert v = ⊤) := by
        simp [hv_mem]
      exact (hstep_prop.trans hdrop).symm
    · have hvm0 : y.mem (I.visBase + k) = 0 := by simp [hvm, hv_mem]
      by_cases htop : I.cert v₀ = ⊤
      · have hdm1 : y.mem (I.distBase + k) = 1 := by rw [hdm, htop, encodeDist_top]
        wram_exec [hy_ctx.hvbase, hk_eq.symm, hvm0, hy_ctx.czero, hy_ctx.hdbase, hdm1, hy_ctx.cone,
          hf_vv, hf_dv, hf_k1]
        refine ⟨⟨(((((hy_ctx.set (by decide)).set (by decide)).set (by decide)).set
          (by decide)).set (by decide)).set (by decide), hy_mem, ?_⟩, by wram_simp⟩
        wram_simp [hy_ok]
        apply congrArg Bool.toNat
        rw [decide_eq_decide]
        have hdrop :
            ((∀ v : Fin I.graph.n, v.val < k → v ∉ reachable → I.cert v = ⊤) ∧
              (v₀ ∉ reachable → I.cert v₀ = ⊤)) ↔
            (∀ v : Fin I.graph.n, v.val < k → v ∉ reachable → I.cert v = ⊤) := by
          simp [htop]
        exact (hstep_prop.trans hdrop).symm
      · have hdm_ne1 : y.mem (I.distBase + k) ≠ 1 := by
          rw [hdm, ne_eq, encodeDist_eq_one_iff]
          exact htop
        wram_exec [hy_ctx.hvbase, hk_eq.symm, hvm0, hy_ctx.czero, hy_ctx.hdbase, hy_ctx.cone,
          hf_vv, hf_dv, hf_k1, hdm_ne1]
        refine ⟨⟨(((((hy_ctx.set (by decide)).set (by decide)).set (by decide)).set
          (by decide)).set (by decide)).set (by decide), hy_mem, ?_⟩, by wram_simp⟩
        wram_simp
        have hfalse : ¬ (∀ v : Fin I.graph.n, v.val ≤ k → v ∉ reachable → I.cert v = ⊤) := by
          intro h
          exact htop (h v₀ (by simp [v₀]) hv_mem)
        simp [hfalse]
  have hu0 : ExecWithin (B := .standard) w (ram[ u ← cZero ]) x (x.set u 0) 1 := by
    ram_eval [hx.czero]
  have hx0_P : P ((x.set u 0).regs u) (x.set u 0) := by
    rw [Data.set_regs_self]
    refine ⟨hx.set (by decide), rfl, ?_⟩
    simp [hok]
  have hx0_le : (x.set u 0).regs u ≤ I.graph.n := by
    rw [Data.set_regs_self]; exact Nat.zero_le _
  obtain ⟨y, hy_loop, ⟨_, _, hy_ok⟩, _⟩ :=
    ExecWithin.loop_count P (fun y hy => hy.1.hnv) hbody hx0_le hx0_P
  rw [Data.set_regs_self, Nat.sub_zero] at hy_loop
  have hcond : (Cond.eq ok cOne).Holds x := by simp [Cond.holds_eq, hok, hx.cone]
  refine ⟨y, ((hu0.seq hy_loop).branch_pos hcond).mono (by omega), ?_⟩
  rw [hy_ok]
  apply congrArg Bool.toNat
  have hiff := (checkUnreachable_spec I.cert reachable (List.finRange I.graph.n) 0).1
  cases hchk : (checkUnreachable I.cert reachable (List.finRange I.graph.n) 0).1 with
  | true =>
    have hall : ∀ v : Fin I.graph.n, v.val < I.graph.n → v ∉ reachable → I.cert v = ⊤ :=
      fun v _ hv => (hiff.1 hchk) v (List.mem_finRange v) hv
    exact decide_eq_true hall
  | false =>
    have hnot : ¬ (∀ v : Fin I.graph.n, v.val < I.graph.n → v ∉ reachable → I.cert v = ⊤) := by
      intro hall
      have htrue := hiff.2 (fun v _ hv => hall v v.isLt hv)
      rw [hchk] at htrue
      exact Bool.false_ne_true htrue
    exact decide_eq_false hnot

/-! ### Main Word-RAM Complexity Lemma 1 theorems (`main.tex:279-285`) -/

/-- Structured execution of `certifyCode` computes `(certify ...).toNat` in at most
`128 * (I.graph.n + I.graph.m + 1) - 1` instructions at every word width `w` with
`Fits w I.wordBound`. -/
theorem certifyCode_spec (I : CertInstance) {w : ℕ} (hfit : Fits w I.wordBound) :
    ∃ y, ExecWithin w certifyCode (Data.init I.encode) y
        (128 * (I.graph.n + I.graph.m + 1) - 1) ∧
      y.regs CertReg.ok =
        (certify I.graph.adj (List.finRange I.graph.n) I.graph.source I.cert).toNat := by
  obtain ⟨y₁, hy₁_ex, hy₁_ctx, hy₁_ok, hy₁_mem⟩ := setupCode_spec I hfit
  obtain ⟨y₂, hy₂_ex, hy₂_ctx, hy₂_post⟩ := initCheckCode_spec I hfit hy₁_ctx hy₁_ok hy₁_mem
  by_cases h0 : I.cert I.graph.source = 0
  · simp only [h0, ↓reduceIte] at hy₂_post
    obtain ⟨hy₂_ok, hy₂_rep⟩ := hy₂_post
    have hinv0 : WramDfsInv I I.graph.n [I.graph.source] {I.graph.source} ∅ := by
      refine ⟨List.nodup_singleton _, ?_, Finset.empty_subset _, ?_, by simp, ?_⟩
      · intro v hv
        rw [List.mem_singleton.1 hv]
        exact Finset.mem_singleton_self _
      · intro v hv
        rw [Finset.mem_singleton.1 hv]
        simp
      · intro v hv
        rw [Finset.mem_singleton.1 hv, h0]
        exact WithTop.zero_ne_top
    obtain ⟨y₃, hy₃_ex, hy₃_ctx, hy₃_post⟩ :=
      dfsWhileCode_spec I hfit I.graph.n [I.graph.source] {I.graph.source} ∅ y₂
        hinv0 hy₂_ctx hy₂_rep hy₂_ok
    have hsum_bound :
        ∑ u ∈ (Finset.univ : Finset (Fin I.graph.n)) \ ∅,
          (16 + 64 * (I.graph.adj u).length) = 16 * I.graph.n + 64 * I.graph.m := by
      simp only [Finset.sdiff_empty, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
      change I.graph.n * 16 + 64 * I.graph.m = 16 * I.graph.n + 64 * I.graph.m
      ring
    rw [hsum_bound] at hy₃_ex
    rw [← certifyWithCost_fst, certifyWithCost_of_start_eq_zero h0]
    have hlen_fr : (List.finRange I.graph.n).length = I.graph.n := List.length_finRange
    have hstep_indep := dfsLoop_fst_step_indep I.graph.adj I.cert I.graph.n
      [I.graph.source] {I.graph.source} 1 0
    cases hdfs : dfsLoop I.graph.adj I.cert (List.finRange I.graph.n).length
        [I.graph.source] {I.graph.source} 1 with
    | mk odfs steps_dfs =>
      have hodfs : odfs = (dfsLoop I.graph.adj I.cert I.graph.n
          [I.graph.source] {I.graph.source} 0).1 := by
        rw [← hstep_indep]
        have h1 := (congrArg Prod.fst hdfs).symm
        simpa only [hlen_fr] using h1
      rw [← hodfs] at hy₃_post
      cases odfs with
      | none =>
        dsimp only at hy₃_post ⊢
        have hy₄_ex : ExecWithin w finalCheckCode y₃ (y₃.set u (y₃.regs u)) 3 := by
          unfold finalCheckCode
          wram_exec [hy₃_post, hy₃_ctx.cone]
        refine ⟨y₃.set u (y₃.regs u),
          (hy₁_ex.seq (hy₂_ex.seq (hy₃_ex.seq hy₄_ex))).mono (by omega), ?_⟩
        simp [hy₃_post]
      | some R =>
        dsimp only at hy₃_post ⊢
        obtain ⟨hy₃_ok, hy₃_rep⟩ := hy₃_post
        obtain ⟨y₄, hy₄_ex, hy₄_ok⟩ :=
          finalCheckCode_spec I hfit hy₃_ctx hy₃_ok hy₃_rep.hvis
        have hchk_indep : (checkUnreachable I.cert R (List.finRange I.graph.n) steps_dfs).1 =
            (checkUnreachable I.cert R (List.finRange I.graph.n) 0).1 := by
          have h1 := (checkUnreachable_spec I.cert R (List.finRange I.graph.n) steps_dfs).1
          have h2 := (checkUnreachable_spec I.cert R (List.finRange I.graph.n) 0).1
          exact Bool.eq_iff_iff.2 (h1.trans h2.symm)
        rw [hchk_indep]
        exact ⟨y₄, (hy₁_ex.seq (hy₂_ex.seq (hy₃_ex.seq hy₄_ex))).mono (by omega), hy₄_ok⟩
  · simp only [h0, ↓reduceIte] at hy₂_post
    obtain ⟨hy₂_ok, hy₂_sp⟩ := hy₂_post
    have hexit_dfs : ¬(Cond.lt cZero sp).Holds y₂ := by
      simp [Cond.holds_lt, hy₂_ctx.czero, hy₂_sp]
    have hy₃_ex : ExecWithin w dfsWhileCode y₂ y₂ 2 := (Exec.loop_exit hexit_dfs).within
    have hy₄_ex : ExecWithin w finalCheckCode y₂ (y₂.set u (y₂.regs u)) 3 := by
      unfold finalCheckCode
      wram_exec [hy₂_ok, hy₂_ctx.cone]
    rw [certify_eq_false_of_start_ne_zero h0]
    refine ⟨y₂.set u (y₂.regs u),
      (hy₁_ex.seq (hy₂_ex.seq (hy₃_ex.seq hy₄_ex))).mono (by omega), ?_⟩
    simp [hy₂_ok]

/-- **Complexity Lemma 1 on the Word RAM (`O(n + m)`, `main.tex:279-285`)**: at every word width
`w` with `Fits w I.wordBound`, `certifyProgram` halts within `128 * (I.graph.n + I.graph.m + 1)`
instructions and returns `1` if and only if `I.cert` equals the true shortest-path distances
from `I.graph.source` at every vertex (and `0` otherwise). -/
theorem certifyProgram_spec (I : CertInstance) {w : ℕ} (hfit : Fits w I.wordBound) :
    certifyProgram.Answers w I.encode (I ∈ validCertSet)
      (128 * (I.graph.n + I.graph.m + 1)) := by
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, hyok⟩ := certifyCode_spec I hfit
  have hb_le : (certify I.graph.adj (List.finRange I.graph.n) I.graph.source I.cert).toNat ≤ 1 := by
    cases certify I.graph.adj (List.finRange I.graph.n) I.graph.source I.cert <;> decide
  refine ⟨y.regs CertReg.ok, steps + 1, hexec.executes CertReg.ok, by omega,
    hyok ▸ hb_le, ?_⟩
  rw [hyok, mem_validCertSet_iff_certify]
  cases certify I.graph.adj (List.finRange I.graph.n) I.graph.source I.cert <;> simp

/-- Fixed-program `Program.DecidesInTime` certificate for linear-time shortest-path verification. -/
theorem decidesInTime_certifyProgram :
    certifyProgram.DecidesInTime (fun _ I => I.encode) validCertSet
      (fun I _ => 128 * (I.graph.n + I.graph.m + 1))
      (fun I w => Fits w I.wordBound) := by
  intro I w hfit _
  exact certifyProgram_spec I hfit

/-- **Complexity Lemma 1 (`UniformDecidableInO`, `main.tex:279-285`)**: shortest-path
verification is uniformly decidable on the standard-basis Word RAM in `O(n + m)` time. -/
theorem complexity_lemma1_uniformDecidableInO :
    UniformDecidableInO .standard validCertSet (fun _ I => I.encode)
      (fun I => I.graph.n + I.graph.m + 1) (fun s _ => s)
      (fun I w => Fits w I.wordBound) :=
  ⟨fun I _ => 128 * (I.graph.n + I.graph.m + 1),
    ⟨22 + 9, certifyProgram, decidesInTime_certifyProgram, inputAdmissible_certInstance⟩,
    128, 0, by decide, fun _ _ _ _ => le_rfl⟩

/-- `certifyProgram` does not read the word width (`width%`). -/
theorem not_readsWidth_certifyProgram : ¬ certifyProgram.ReadsWidth := by
  apply Code.not_readsWidth_program
  decide +kernel

/-- `certifyProgram` is deterministic (`rand`-free). -/
theorem isRandFree_certifyProgram : certifyProgram.IsRandFree := by
  rw [certifyProgram, Code.isRandFree_program]
  decide +kernel

/-! ### Non-degenerate Word-RAM witnesses -/

/-- Adjacency lists for the 5-vertex integer-weighted witness graph with positive (`3`, `1`),
negative (`-5`), and zero (`0`, `0`) arc weights, zero-weight cycle `2 ↔ 3`, and unreachable
vertex `4`. -/
def witnessWramAdj : Fin 5 → List (Fin 5 × ℤ)
  | ⟨0, _⟩ => [(⟨1, by decide⟩, 3), (⟨2, by decide⟩, 1)]
  | ⟨1, _⟩ => [(⟨2, by decide⟩, -5)]
  | ⟨2, _⟩ => [(⟨3, by decide⟩, 0)]
  | ⟨3, _⟩ => [(⟨2, by decide⟩, 0)]
  | ⟨4, _⟩ => []

/-- True shortest-path distance vector on `witnessWramAdj`. -/
def witnessWramValidCert : Fin 5 → WithTop ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (3 : ℤ)
  | ⟨2, _⟩ => (-2 : ℤ)
  | ⟨3, _⟩ => (-2 : ℤ)
  | ⟨4, _⟩ => ⊤

/-- Incorrect certificate on `witnessWramAdj` (perturbing vertex `2` from `-2` to `1`). -/
def witnessWramInvalidCert : Fin 5 → WithTop ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (3 : ℤ)
  | ⟨2, _⟩ => (1 : ℤ)
  | ⟨3, _⟩ => (-2 : ℤ)
  | ⟨4, _⟩ => ⊤

/-- Integer-weighted 5-vertex graph packaged as a Word-RAM Bellman–Ford `Instance`. -/
def witnessWramGraph : Cslib.Algorithms.WordRAM.BellmanFord.Instance :=
  ⟨5, witnessWramAdj, 0⟩

/-- Valid `CertInstance` pairing `witnessWramGraph` with `witnessWramValidCert`. -/
def witnessWramValid : CertInstance :=
  ⟨witnessWramGraph, witnessWramValidCert⟩

/-- Invalid `CertInstance` pairing `witnessWramGraph` with `witnessWramInvalidCert`. -/
def witnessWramInvalid : CertInstance :=
  ⟨witnessWramGraph, witnessWramInvalidCert⟩

/-- **Unconditional non-degenerate Word-RAM witness**: at every admissible word width `w` (in
particular `w = 16`), `certifyProgram` executes on `witnessWramValid` and `witnessWramInvalid`
within `1408` instructions (`128 * (5 + 5 + 1)`), accepting the valid certificate
(`∈ validCertSet`) and rejecting the invalid certificate (`∉ validCertSet`). -/
theorem witness_wordRAM_certify :
    witnessWramValid ∈ validCertSet ∧
    witnessWramInvalid ∉ validCertSet ∧
    Fits 16 witnessWramValid.wordBound ∧
    Fits 16 witnessWramInvalid.wordBound ∧
    (∀ w, Fits w witnessWramValid.wordBound →
      certifyProgram.Answers w witnessWramValid.encode True 1408) ∧
    (∀ w, Fits w witnessWramInvalid.wordBound →
      certifyProgram.Answers w witnessWramInvalid.encode False 1408) := by
  have hvalid_sat : SatisfiesConstraints witnessWramAdj 0 witnessWramValidCert := by
    have h01 : ((1 : Fin 5), (3 : ℤ)) ∈ witnessWramAdj 0 := by simp [witnessWramAdj]
    have h12 : ((2 : Fin 5), (-5 : ℤ)) ∈ witnessWramAdj 1 := by simp [witnessWramAdj]
    have h23 : ((3 : Fin 5), (0 : ℤ)) ∈ witnessWramAdj 2 := by simp [witnessWramAdj]
    have hnot4 : ¬ Reachable witnessWramAdj 0 4 := by
      intro hr
      obtain ⟨p⟩ := reachable_iff_nonempty_walk.1 hr
      have hinv : ∀ {v : Fin 5}, Walk witnessWramAdj 0 v → v ≠ 4 := by
        intro v q
        induction q using Walk.induction with
        | nil => decide
        | @snoc u _ _ q h _ =>
          intro h4
          subst h4
          fin_cases u <;> simp [witnessWramAdj] at h
      exact hinv p rfl
    have ht0 : TightReachable witnessWramAdj witnessWramValidCert 0 0 :=
      TightReachable.refl _ _ _
    have ht1 : TightReachable witnessWramAdj witnessWramValidCert 0 1 :=
      ht0.snoc h01 (by decide)
    have ht2 : TightReachable witnessWramAdj witnessWramValidCert 0 2 :=
      ht1.snoc h12 (by decide)
    have ht3 : TightReachable witnessWramAdj witnessWramValidCert 0 3 :=
      ht2.snoc h23 (by decide)
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro u v w huv
      fin_cases u
      · simp only [witnessWramAdj, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      · simp only [witnessWramAdj, List.mem_singleton, Prod.mk.injEq] at huv
        rcases huv with ⟨rfl, rfl⟩; decide
      · simp only [witnessWramAdj, List.mem_singleton, Prod.mk.injEq] at huv
        rcases huv with ⟨rfl, rfl⟩; decide
      · simp only [witnessWramAdj, List.mem_singleton, Prod.mk.injEq] at huv
        rcases huv with ⟨rfl, rfl⟩; decide
      · simp only [witnessWramAdj, List.not_mem_nil] at huv
    · intro v hr
      fin_cases v
      · exact ht0
      · exact ht1
      · exact ht2
      · exact ht3
      · exact absurd hr hnot4
    · intro v hnr
      fin_cases v
      · exact absurd ht0.reachable hnr
      · exact absurd ht1.reachable hnr
      · exact absurd ht2.reachable hnr
      · exact absurd ht3.reachable hnr
      · rfl
  have hvalid : witnessWramValid ∈ validCertSet := by
    rw [mem_validCertSet_iff_certify,
      certify_eq_true_iff_satisfiesConstraints List.mem_finRange]
    exact hvalid_sat
  have hinvalid : witnessWramInvalid ∉ validCertSet := by
    intro hmem
    have hdist_val : ∀ v : Fin 5, IsShortestDist witnessWramAdj 0 v (witnessWramValidCert v) :=
      (satisfiesConstraints_implies_isShortestDist hvalid_sat).2
    have hdist_inv : ∀ v : Fin 5, IsShortestDist witnessWramAdj 0 v (witnessWramInvalidCert v) :=
      (mem_validCertSet_iff witnessWramInvalid).1 hmem
    have heq : witnessWramInvalidCert 2 = witnessWramValidCert 2 :=
      (hdist_inv 2).unique (hdist_val 2)
    exact (by decide : witnessWramInvalidCert 2 ≠ witnessWramValidCert 2) heq
  have hm : witnessWramGraph.m = 5 := by
    change ∑ u : Fin 5, (witnessWramAdj u).length = 5
    simp [Fin.sum_univ_five, witnessWramAdj]
  have hbound : 128 * (witnessWramGraph.n + witnessWramGraph.m + 1) = 1408 := by
    rw [hm]; rfl
  have hmaxW : witnessWramGraph.maxAbsWeight ≤ 5 := by
    change Finset.univ.sup (fun u : Fin 5 =>
      ((witnessWramAdj u).map fun e => e.2.natAbs).foldr max 0) ≤ 5
    refine Finset.sup_le fun u _ => ?_
    fin_cases u <;> simp [witnessWramAdj]
  have hmaxV : witnessWramValid.maxAbsCert ≤ 3 :=
    witnessWramValid.maxAbsCert_le fun v z hz => by
      fin_cases v
      · have h0 : z = 0 := (WithTop.coe_eq_coe.mp hz).symm; subst h0; decide
      · have h1 : z = 3 := (WithTop.coe_eq_coe.mp hz).symm; subst h1; decide
      · have h2 : z = -2 := (WithTop.coe_eq_coe.mp hz).symm; subst h2; decide
      · have h3 : z = -2 := (WithTop.coe_eq_coe.mp hz).symm; subst h3; decide
      · exact absurd hz (by simp [witnessWramValid, witnessWramValidCert])
  have hmaxI : witnessWramInvalid.maxAbsCert ≤ 3 :=
    witnessWramInvalid.maxAbsCert_le fun v z hz => by
      fin_cases v
      · have h0 : z = 0 := (WithTop.coe_eq_coe.mp hz).symm; subst h0; decide
      · have h1 : z = 3 := (WithTop.coe_eq_coe.mp hz).symm; subst h1; decide
      · have h2 : z = 1 := (WithTop.coe_eq_coe.mp hz).symm; subst h2; decide
      · have h3 : z = -2 := (WithTop.coe_eq_coe.mp hz).symm; subst h3; decide
      · exact absurd hz (by simp [witnessWramInvalid, witnessWramInvalidCert])
  have hfitV : Fits 16 witnessWramValid.wordBound :=
    witnessWramValid.fits_wordBound_of_le (B := 432) (by
      change 8 * (4 * 5 + 2 * witnessWramGraph.m + witnessWramGraph.maxAbsWeight +
        witnessWramValid.maxAbsCert + 16) ≤ 432
      omega) (by decide)
  have hfitI : Fits 16 witnessWramInvalid.wordBound :=
    witnessWramInvalid.fits_wordBound_of_le (B := 432) (by
      change 8 * (4 * 5 + 2 * witnessWramGraph.m + witnessWramGraph.maxAbsWeight +
        witnessWramInvalid.maxAbsCert + 16) ≤ 432
      omega) (by decide)
  refine ⟨hvalid, hinvalid, hfitV, hfitI, fun w hw => ?_, fun w hw => ?_⟩
  · have h := certifyProgram_spec witnessWramValid hw
    rw [show 128 * (witnessWramValid.graph.n + witnessWramValid.graph.m + 1) = 1408 from hbound]
      at h
    exact h.congr (iff_true_intro hvalid)
  · have h := certifyProgram_spec witnessWramInvalid hw
    rw [show 128 * (witnessWramInvalid.graph.n + witnessWramInvalid.graph.m + 1) = 1408 from hbound]
      at h
    exact h.congr (iff_false_intro hinvalid)

end Papers.arxiv_2412_06121
