module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.DenseMatMulCallable
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandRead
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Positivity

/-!
# Reusable Word-RAM Realization Combinators and Matrix-Multiplication Bridge

This module provides shared Word-RAM composition infrastructure used by Fast Polynomial Evaluation
(Lemma 2.2) and the average-case OV and Closest Pair solvers (Theorems 1.3 and 1.5):

1. `compose_realizes_denseMatMul`: composes any `Realizes .exact` memory-client preparation phase
   (returning `(b, S)`) with the callable `DenseMatMul.code` subroutine into a single uniform,
   width-blind, deterministic `Program .standard R`.
2. `iterate_spec_full`: a reusable loop-invariant combinator for `Realization.iterate`
   simultaneously yielding `iterationSafe`, `ValidHistory`, `memoryCost`, `iterationWork`, and the
   final state and result.
3. `clog4Prog` and `fillQueriesProg`: realized `Memory.Prog` subroutines computing
   `(Nat.clog 4 M, 4 ^ Nat.clog 4 M)` and populating the `allPairs N` query array in memory.

## Main definitions

* `clog4Prog`: computes `(Nat.clog 4 M, 4 ^ Nat.clog 4 M)` in `M` pure iterations.
* `fillQueriesProg`: writes the interleaved row-major `allPairs N` coordinates at `qBase`.

## Main results

* `compose_realizes_denseMatMul`: lifts a `Realizes .exact` Phase 1 + `DenseMatMul.code` Phase 2
  to a width-blind, rand-free `Program .standard R`.
* `iterate_spec_full`: unified invariant/cost/safety theorem for `Realization.iterate`.
* `clog4Prog_realizes`, `clog4Prog_spec`: realization and correctness of `clog4Prog`.
* `fillQueriesProg_realizes`, `fillQueriesProg_spec`: realization and correctness of
  `fillQueriesProg`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage

/-! ### Reusable `Realization.iterate` invariant & cost combinator -/

/-- Unified invariant, safety, validity, and cost combinator for `Realization.iterate`. -/
theorem iterate_spec_full {δ σ : Type} {w : ℕ}
    (body : δ × σ → Memory.Prog σ)
    (safe : ℕ → δ × σ → Memory.State → Prop)
    (work : δ × σ → Memory.State → ℕ)
    (d : δ) (stepMem stepWork : ℕ) (n : ℕ)
    (Inv : ℕ → σ → Memory.State → Prop)
    (hstep : ∀ k < n, ∀ a s, Inv k a s →
      safe w (d, a) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (body (d, a))) ∧
      memoryCost (body (d, a)) s ≤ stepMem ∧
      work (d, a) s ≤ stepWork ∧
      Inv (k + 1) ((Memory.spec 0).clientResult s (body (d, a)))
        ((Memory.spec 0).clientState s (body (d, a))))
    (a₀ : σ) (s₀ : Memory.State) (h0 : Inv 0 a₀ s₀) :
    iterationSafe body safe w d n a₀ s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (iterate body d n a₀)) ∧
    memoryCost (iterate body d n a₀) s₀ ≤ n * stepMem ∧
    iterationWork body work d n a₀ s₀ ≤ n * (stepWork + 1) ∧
    Inv n ((Memory.spec 0).clientResult s₀ (iterate body d n a₀))
      ((Memory.spec 0).clientState s₀ (iterate body d n a₀)) := by
  have hgen : ∀ m i₀ a s, i₀ + m = n → Inv i₀ a s →
      iterationSafe body safe w d m a s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (iterate body d m a)) ∧
      memoryCost (iterate body d m a) s ≤ m * stepMem ∧
      iterationWork body work d m a s ≤ m * (stepWork + 1) ∧
      Inv n ((Memory.spec 0).clientResult s (iterate body d m a))
        ((Memory.spec 0).clientState s (iterate body d m a)) := by
    intro m
    induction m with
    | zero =>
      intro i₀ a s hsum hinv
      have hi : i₀ = n := by omega
      subst hi
      refine ⟨trivial, validHistory_pure w s a, by simp [iterate], by simp [iterationWork], hinv⟩
    | succ m ih =>
      intro i₀ a s hsum hinv
      obtain ⟨hs, hv, hmc, hwk, hinv'⟩ := hstep i₀ (by omega) a s hinv
      obtain ⟨hs', hv', hmc', hwk', hfin⟩ :=
        ih (i₀ + 1) ((Memory.spec 0).clientResult s (body (d, a)))
          ((Memory.spec 0).clientState s (body (d, a))) (by omega) hinv'
      have hiter : iterate body d (m + 1) a = (body (d, a) >>= iterate body d m) := rfl
      refine ⟨⟨hs, hs'⟩, ?_, ?_, ?_, ?_⟩
      · rw [hiter]
        exact validHistory_bind_step hv hv'
      · rw [hiter, memoryCost_bind']
        have hmul : (m + 1) * stepMem = stepMem + m * stepMem := by ring
        omega
      · simp only [iterationWork]
        have hmul : (m + 1) * (stepWork + 1) = stepWork + m * (stepWork + 1) + 1 := by ring
        omega
      · rw [hiter, StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind]
        exact hfin
  exact hgen n 0 a₀ s₀ (Nat.zero_add n) h0

/-! ### Composing a `Realizes .exact` Phase 1 with `DenseMatMul.code` -/

private theorem inputLoads_not_readsWidth {r k : ℕ} (ptr : Fin r) (src : Fin k → Fin r)
    (offset : ℕ) : ¬(inputLoads ptr src offset).ReadsWidth := by
  induction k generalizing offset with
  | zero => simp [inputLoads, Code.ReadsWidth, Op.ReadsWidth]
  | succ k ih => simp [inputLoads, Code.ReadsWidth, Op.ReadsWidth, ih]

private theorem inputPrefix_not_readsWidth {r k : ℕ} (frontier ptr : Fin r)
    (src : Fin k → Fin r) : ¬(inputPrefix frontier ptr src).ReadsWidth := by
  simp [inputPrefix, Code.ReadsWidth, Op.ReadsWidth, Op.exactBin, Basis.exact,
    inputLoads_not_readsWidth]

/-- Given a `Realizes .exact` Phase 1 client `p : δ → Memory.Prog (ℕ × ℕ)` returning `(b, S)`
(encoded as two words), compose it with `DenseMatMul.code` to obtain ONE fixed uniform width-blind
deterministic standard-basis `Program .standard R` that runs Phase 1 from `State.init words`,
hands `(b, S)` to `DenseMatMul.code`, and halts returning the exact `b + outputBase` pointer. -/
theorem compose_realizes_denseMatMul {k : ℕ} {δ : Type}
    {p : δ → Memory.Prog (ℕ × ℕ)} {input : δ ↪ (Fin k → ℕ)}
    {safe : ℕ → δ → Memory.State → Prop} {work : δ → Memory.State → ℕ}
    (h : Realizes .exact p input (appendWords wordWords wordWords) safe work) :
    ∃ R C : ℕ, ∃ prog : Program .standard R, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (W : ℕ) (d : δ) (words : List ℕ) {N M A : ℕ}
        (X : Matrix (Fin N) (Fin M) ℤ) (Y : Matrix (Fin M) (Fin N) ℤ),
        (∀ j : Fin k, words.getD j.val 0 = input d j) →
        k ≤ words.length → Fits W (words.length + 1) → InputFits W words →
        safe W d (Memory.State.init words) →
        (Memory.spec W).ValidHistory (Memory.State.init words)
          ((Memory.spec W).clientHistory (Memory.State.init words) (p d)) →
        let res := (Memory.spec 0).clientResult (Memory.State.init words) (p d)
        let st := (Memory.spec 0).clientState (Memory.State.init words) (p d)
        let b := res.1
        let S := res.2
        let m := Nat.clog 4 M
        M ^ 10 ≤ N → 10 ^ 50 ≤ N →
        (∀ i t, |X i t| ≤ (A : ℤ)) → (∀ t j, |Y t j| ≤ (A : ℤ)) →
        N + N ^ 2 + A + 2 ≤ S →
        Fits W (b + 4 * MemoryWindow.dynamicWindowSize 128 S) →
        (∀ a < QueriedProduct.inputEnd m N (N ^ 2),
          st.mem (b + a) =
            (State.init (QueriedProduct.input false (10 * m)
              (padInnerLeft (D' := D m) X)
              (padInnerRight (D' := D m) Y) (allPairs N)) : State 160).data.mem a) →
        ∃ y t,
          Executes W prog (State.init words)
            (b + QueriedProduct.outputBase (10 * m) m N (N ^ 2)) t ∧
          Runs W prog (State.init words) ⟨prog.length - 1, y⟩ (t - 1) ∧
          t ≤ C * (memoryCost (p d) (Memory.State.init words) +
            work d (Memory.State.init words) + 1) + DenseMatMul.timeBound N S + 3 ∧
          (∀ i j : Fin N,
            y.mem (b + QueriedProduct.outputBase (10 * m) m N (N ^ 2) + (i.val * N + j.val)) =
              Signed.encode ((X * Y) i j)) := by
  obtain ⟨n, C, emit, he⟩ := h
  let r : ℕ := 1 + (k + (2 + n + 1))
  let frontier : Fin r := ⟨0, by omega⟩
  let src : Fin k → Fin r := fun i => ⟨1 + i.val, by omega⟩
  let tmp : Fin (2 + n + 1) → Fin r := fun j => ⟨1 + k + j.val, by omega⟩
  have hsrc_inj : Function.Injective src := by
    intro a b hab; have := congrArg Fin.val hab; simp [src] at this; exact Fin.ext (by omega)
  have htmp_inj : Function.Injective tmp := by
    intro a b hab; have := congrArg Fin.val hab; simp [tmp] at this; exact Fin.ext (by omega)
  have hd : ∀ i j, src i ≠ tmp j := by
    intro i j hab; have := congrArg Fin.val hab; simp [src, tmp] at this; omega
  have hf : ∀ j, tmp j ≠ frontier := by
    intro j hab; have := congrArg Fin.val hab; simp [tmp, frontier] at this
  have hs : ∀ i, src i ≠ frontier := by
    intro i hab; have := congrArg Fin.val hab; simp [src, frontier] at this
  let ptr : Fin r := tmp (Fin.last (2 + n))
  let outB : Fin r := tmp (Fin.castAdd (n + 1) (0 : Fin 2))
  let outS : Fin r := tmp (Fin.castAdd (n + 1) (1 : Fin 2))
  let phase1Exact : Code .exact r := Code.seq (inputPrefix frontier ptr src) (emit frontier src tmp)
  let phase1Std : Code .standard r := phase1Exact.mapSimulates .exactStandard
  let R : ℕ := r + 170
  let leftBank : Fin r → Fin R := fun i => ⟨i.val, by omega⟩
  let rightBank : Fin 170 → Fin R := fun i => ⟨r + i.val, by omega⟩
  have hleft_inj : Function.Injective leftBank := by
    intro a b hab; exact Fin.ext (by simpa [leftBank] using congrArg Fin.val hab)
  have hright_inj : Function.Injective rightBank := by
    intro a b hab
    have := congrArg Fin.val hab; simp [rightBank] at this; exact Fin.ext (by omega)
  let copyArgs : Code .standard R :=
    .seq (.op (.copy (rightBank DenseMatMul.baseReg) (leftBank outB)))
         (.op (.copy (rightBank DenseMatMul.sizeParam) (leftBank outS)))
  let fullCode : Code .standard R :=
    .seq (phase1Std.rename leftBank) (.seq copyArgs (DenseMatMul.code.rename rightBank))
  let prog : Program .standard R := stripRand (fullCode.program (rightBank DenseMatMul.outReg))
  have hnw_p1 : ¬phase1Exact.ReadsWidth := by
    simp only [phase1Exact, Code.ReadsWidth, not_or]
    exact ⟨inputPrefix_not_readsWidth _ _ _, (he frontier src tmp htmp_inj hd hf hs).1⟩
  have hnw_p1std : ¬phase1Std.ReadsWidth := fun hr =>
    hnw_p1 (Code.readsWidth_of_mapSimulates .exactStandard hr)
  have hnw_copy : ¬copyArgs.ReadsWidth := by simp [copyArgs, Code.ReadsWidth, Op.ReadsWidth]
  have hnw_full : ¬fullCode.ReadsWidth := by
    simp [fullCode, Code.ReadsWidth, Code.readsWidth_rename, hnw_p1std, hnw_copy,
      DenseMatMul.not_readsWidth]
  have hnw_prog : ¬prog.ReadsWidth :=
    not_readsWidth_stripRand (Code.not_readsWidth_program hnw_full _)
  refine ⟨R, C + (2 * k + 5), prog, hnw_prog, isRandFree_stripRand _, ?_⟩
  intro W d words N M A X Y hlayout hk hlen_fit hin hsafe hv res st b S m hM hN hX hY hS hwin_fit
    hinput
  obtain ⟨x1, ex1, hx1_bd, hx1_mem, hx1_words, _⟩ :=
    inputPrefix_exec frontier ptr src words hsrc_inj (hf _) (fun i => hd i _) hs hk hlen_fit hin
  have harg : x1.regs ∘ src = input d := funext fun j => (hx1_words j).trans (hlayout j)
  obtain ⟨y1, ey1, hy1_mem, hy1_out, _⟩ :=
    (he frontier src tmp htmp_inj hd hf hs).2 W d x1 hx1_bd harg
      (hx1_mem.symm ▸ hsafe) (hx1_mem.symm ▸ hv)
  rw [hx1_mem] at ey1 hy1_mem hy1_out
  rw [clientState_width W] at hy1_mem
  rw [clientResult_width W] at hy1_out
  have hp1_exec : ExecWithin W phase1Std (Data.init words) y1
      ((C + (2 * k + 5)) * (memoryCost (p d) (Memory.State.init words) +
        work d (Memory.State.init words) + 1)) := by
    have hseq := (ex1.seq ey1).mapSimulates .exactStandard
    have hbound : 2 * k + 5 + C * (memoryCost (p d) (Memory.State.init words) +
        work d (Memory.State.init words) + 1) ≤
        (C + (2 * k + 5)) * (memoryCost (p d) (Memory.State.init words) +
        work d (Memory.State.init words) + 1) := by
      have h1 := Nat.mul_le_mul_left (2 * k + 5) (Nat.le_add_left 1
        (memoryCost (p d) (Memory.State.init words) + work d (Memory.State.init words)))
      rw [Nat.add_mul]
      omega
    exact hseq.mono hbound
  have hinit_comap : ((Data.init words : Data R).comap leftBank) = (Data.init words : Data r) := by
    ext i <;> rfl
  obtain ⟨z1, hz1, hz1_mem_eq, hz1_regs⟩ :=
    ExecWithin.rename_post_of_exec hleft_inj (hinit_comap ▸ hp1_exec)
  have hcomap_z1 : z1.comap leftBank = y1 := hz1_mem_eq
  have hz1_mem : z1.mem = st.mem := by
    have h1 : (z1.comap leftBank).mem = y1.mem := congrArg Data.mem hcomap_z1
    exact h1.trans (congrArg Memory.State.mem hy1_mem)
  have hz1_outB : z1.regs (leftBank outB) = b := by
    have h1 : (z1.comap leftBank).regs outB = y1.regs outB :=
      congrArg (fun d => d.regs outB) hcomap_z1
    have h0 : appendWords wordWords wordWords res 0 = b := by
      change appendWords wordWords wordWords res (Fin.castAdd 1 (0 : Fin 1)) = b
      rw [appendWords_castAdd]; rfl
    exact (h1.trans (hy1_out 0)).trans h0
  have hz1_outS : z1.regs (leftBank outS) = S := by
    have h1 : (z1.comap leftBank).regs outS = y1.regs outS :=
      congrArg (fun d => d.regs outS) hcomap_z1
    have h0 : appendWords wordWords wordWords res 1 = S := by
      change appendWords wordWords wordWords res (Fin.natAdd 1 (0 : Fin 1)) = S
      rw [appendWords_natAdd]; rfl
    exact (h1.trans (hy1_out 1)).trans h0
  have hcopy1 : ExecWithin (B := .standard) W
      (.op (.copy (rightBank DenseMatMul.baseReg) (leftBank outB)))
      z1 (z1.set (rightBank DenseMatMul.baseReg) b) 1 := by
    rw [← hz1_outB]; exact ExecWithin.copy
  let z2 := z1.set (rightBank DenseMatMul.baseReg) b
  have hz2_outS : z2.regs (leftBank outS) = S := by
    have hne : leftBank outS ≠ rightBank DenseMatMul.baseReg := by
      intro hab; have := congrArg Fin.val hab; simp [leftBank, rightBank] at this; omega
    simp [z2, Data.set, hne, hz1_outS]
  have hcopy2 : ExecWithin (B := .standard) W
      (.op (.copy (rightBank DenseMatMul.sizeParam) (leftBank outS)))
      z2 (z2.set (rightBank DenseMatMul.sizeParam) S) 1 := by
    rw [← hz2_outS]; exact ExecWithin.copy
  let z3 := z2.set (rightBank DenseMatMul.sizeParam) S
  have hz3_base : (z3.comap rightBank).regs DenseMatMul.baseReg = b := by
    have hne : rightBank DenseMatMul.baseReg ≠ rightBank DenseMatMul.sizeParam := fun hab => by
      have := hright_inj hab; revert this; decide
    simp [Data.comap, z3, z2, Data.set, hne]
  have hz3_S : (z3.comap rightBank).regs DenseMatMul.sizeParam = S := by
    simp [Data.comap, z3, Data.set]
  have hz3_in : ∀ a < QueriedProduct.inputEnd m N (N ^ 2),
      (z3.comap rightBank).mem (b + a) =
        (State.init (QueriedProduct.input false (10 * m)
          (padInnerLeft (D' := D m) X)
          (padInnerRight (D' := D m) Y) (allPairs N)) : State 160).data.mem a := fun a ha => by
    change z1.mem (b + a) = _
    rw [hz1_mem]
    exact hinput a ha
  obtain ⟨z4, hz4, ⟨_, hz4_out, _, hz4_vals, _, _⟩, _⟩ := ExecWithin.rename_post hright_inj
    (DenseMatMul.exec X Y hM hN hX hY hS (z3.comap rightBank) hz3_base hz3_S hwin_fit hz3_in)
  have hfull : ExecWithin W fullCode (Data.init words) z4
      ((C + (2 * k + 5)) * (memoryCost (p d) (Memory.State.init words) +
        work d (Memory.State.init words) + 1) + (2 + DenseMatMul.timeBound N S)) :=
    hz1.seq ((hcopy1.seq hcopy2).seq hz4)
  obtain ⟨steps, hsteps, hrun_code⟩ := hfull
  have hrun_prog : Runs W prog (State.init words) ⟨fullCode.size, z4⟩ steps := by
    have hr := hrun_code.runs (pc := 0)
      (p := fullCode.program (rightBank DenseMatMul.outReg)) (Program.Contains.self _).append_left
    simpa only [Nat.zero_add, State.init] using runs_stripRand hr
  have hhalt : step W prog ⟨fullCode.size, z4⟩ =
      .halt (b + QueriedProduct.outputBase (10 * m) m N (N ^ 2)) := by
    have hreg : z4.regs (rightBank DenseMatMul.outReg) =
        b + QueriedProduct.outputBase (10 * m) m N (N ^ 2) := hz4_out
    rw [← hreg]
    exact step_stripRand_of_halt (step_halt (by simp [Code.program]))
  have hlen_prog : prog.length - 1 = fullCode.size := by
    simp [prog, stripRand, Code.program, Code.length_assemble]
  refine ⟨z4, steps + 1, ⟨⟨fullCode.size, z4⟩, steps, hrun_prog, hhalt, rfl⟩,
    by rw [hlen_prog, Nat.add_sub_cancel]; exact hrun_prog, by omega, hz4_vals⟩

/-! ### Realized `clog4Prog`: computes `(Nat.clog 4 M, 4 ^ Nat.clog 4 M)` -/

/-- One step of computing `(Nat.clog 4 M, 4 ^ Nat.clog 4 M)`: multiply by 4 while `< M`. -/
def clog4Step (x : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let M := Prod.fst x
  let m := Prod.fst (Prod.snd x)
  let d4 := Prod.snd (Prod.snd x)
  if d4 < M then pure (m + 1, 4 * d4) else pure (m, d4)

/-- Domain for one step of `clog4Step`. -/
abbrev Clog4StepSafe (w : ℕ) (x : ℕ × (ℕ × ℕ)) (_ : Memory.State) : Prop :=
  let M := Prod.fst x
  let m := Prod.fst (Prod.snd x)
  let d4 := Prod.snd (Prod.snd x)
  d4 < M → Fits w (m + 1) ∧ Fits w (4 * d4) ∧ Fits w 4

theorem clog4Step_realizes :
    Realizes .exact clog4Step
      (appendWords wordWords (appendWords wordWords wordWords))
      (appendWords wordWords wordWords)
      Clog4StepSafe (fun _ _ => 0) := by
  unfold clog4Step
  realize
  · exact (h hc).1
  · exact (h hc).2.1
  · exact (h hc).2.2

/-- Compute `(Nat.clog 4 M, 4 ^ Nat.clog 4 M)` in `M` pure iterations. -/
def clog4Prog (M : ℕ) : Memory.Prog (ℕ × ℕ) :=
  iterate clog4Step M M (0, 1)

/-- Domain for `clog4Prog`. -/
abbrev Clog4ProgSafe (w M : ℕ) (s : Memory.State) : Prop :=
  Fits w 1 ∧ iterationSafe clog4Step Clog4StepSafe w M M (0, 1) s

theorem clog4Prog_realizes :
    Realizes .exact clog4Prog wordWords (appendWords wordWords wordWords)
      Clog4ProgSafe (fun M _ => M) := by
  unfold clog4Prog
  realize [clog4Step_realizes]
  · exact h.1
  · exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)
  · simp only [iterationWork_zero]; exact le_rfl

/-- Exact specification of `clog4Prog`: returns `(Nat.clog 4 M, 4 ^ Nat.clog 4 M)` with zero
memory cost and `M` local iterations whenever `4 * (4 ^ Nat.clog 4 M)` fits in `w` bits. -/
theorem clog4Prog_spec {w : ℕ} (M : ℕ) (s₀ : Memory.State)
    (hfit : Fits w (4 * 4 ^ Nat.clog 4 M + M + 1)) :
    Clog4ProgSafe w M s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (clog4Prog M)) ∧
    memoryCost (clog4Prog M) s₀ = 0 ∧
    (Memory.spec 0).clientState s₀ (clog4Prog M) = s₀ ∧
    (Memory.spec 0).clientResult s₀ (clog4Prog M) = (Nat.clog 4 M, 4 ^ Nat.clog 4 M) := by
  have hclog_le : Nat.clog 4 M ≤ M := by
    by_cases hM : M ≤ 1
    · interval_cases M <;> simp
    · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).mpr
        (Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self))
          (Nat.pow_le_pow_left (by decide : 2 ≤ 4) M))
  let Inv : ℕ → ℕ × ℕ → Memory.State → Prop := fun k p s =>
    s₀ = s ∧ (min k (Nat.clog 4 M), 4 ^ min k (Nat.clog 4 M)) = p
  have hit := iterate_spec_full clog4Step Clog4StepSafe (fun _ _ => 0) M 0 0 M Inv
    (fun k hk p s hinv => by
      rcases hinv with ⟨rfl, rfl⟩
      by_cases hlt : k < Nat.clog 4 M
      · have hmin : min k (Nat.clog 4 M) = k := Nat.min_eq_left hlt.le
        have hlt4 : 4 ^ k < M := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mp hlt
        have hpow_le : 4 * 4 ^ k ≤ 4 ^ Nat.clog 4 M := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by decide) hlt
        have hmin1 : min (k + 1) (Nat.clog 4 M) = k + 1 := Nat.min_eq_left hlt
        have h1_le : 1 ≤ 4 ^ Nat.clog 4 M := Nat.one_le_pow _ _ (by decide)
        refine ⟨fun _ => ⟨hfit.of_le (by dsimp only; rw [hmin]; omega),
            hfit.of_le (by dsimp only; rw [hmin]; omega),
            hfit.of_le (by omega)⟩, ?_, ?_, le_rfl, ?_⟩
        · simp only [clog4Step, hmin, ite_eq_left hlt4]; exact validHistory_pure w s₀ _
        · simp only [clog4Step, hmin, ite_eq_left hlt4, memoryCost_pure]; exact le_rfl
        · simp only [clog4Step, hmin, ite_eq_left hlt4, StateTransitionSpec.clientResult_pure]
          refine ⟨rfl, ?_⟩
          rw [hmin1, pow_succ']
      · have hge : Nat.clog 4 M ≤ k := by omega
        have hmin : min k (Nat.clog 4 M) = Nat.clog 4 M := Nat.min_eq_right hge
        have hmin1 : min (k + 1) (Nat.clog 4 M) = Nat.clog 4 M :=
          Nat.min_eq_right (by omega)
        have hnotlt : ¬(4 ^ Nat.clog 4 M < M) :=
          not_lt.mpr (Nat.le_pow_clog (by decide : 1 < 4) M)
        refine ⟨fun h => absurd h (by dsimp only; rw [hmin]; exact hnotlt), ?_, ?_, le_rfl, ?_⟩
        · simp only [clog4Step, hmin, ite_eq_right hnotlt]; exact validHistory_pure w s₀ _
        · simp only [clog4Step, hmin, ite_eq_right hnotlt, memoryCost_pure]; exact le_rfl
        · simp only [clog4Step, hmin, ite_eq_right hnotlt, StateTransitionSpec.clientResult_pure]
          refine ⟨rfl, ?_⟩
          rw [hmin1])
    (0, 1) s₀ ⟨rfl, by simp⟩
  have hminM : min M (Nat.clog 4 M) = Nat.clog 4 M := Nat.min_eq_right hclog_le
  refine ⟨⟨hfit.of_le (by omega), hit.1⟩, hit.2.1,
    Nat.eq_zero_of_le_zero (by simpa [clog4Prog] using hit.2.2.1),
    hit.2.2.2.2.1.symm, ?_⟩
  change (Memory.spec 0).clientResult s₀ (iterate clog4Step M M (0, 1)) = _
  rw [← hminM]
  exact hit.2.2.2.2.2.symm

/-! ### Realized `fillQueriesProg`: writes `allPairs N` at `qBase` -/

/-- Environment for the inner loop of `fillQueriesProg`: `(N, qBase, i)`. -/
structure FillQueryInnerEnv where
  /-- Matrix dimension `N`. -/ N : ℕ
  /-- Base address of the query array. -/ qBase : ℕ
  /-- Current row index `i < N`. -/ i : ℕ

/-- Word encoding of `FillQueryInnerEnv`. -/
word_enc_structure encFillQueryInnerEnv : FillQueryInnerEnv where
  N : wordWords, qBase : wordWords, i : wordWords

/-- Inner loop step of `fillQueriesProg`: write `(i, j)` at `qBase + 2 * (i * N + j)`. -/
def fillQueryInnerStep (x : FillQueryInnerEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let j := Prod.snd x
  let pos := env.qBase + 2 * (env.i * env.N + j)
  Memory.write pos env.i
  Memory.write (pos + 1) j
  pure (j + 1)

/-- Domain for `fillQueryInnerStep`. -/
abbrev FillQueryInnerStepSafe (w : ℕ) (x : FillQueryInnerEnv × ℕ)
    (_ : Memory.State) : Prop :=
  let env := Prod.fst x
  let j := Prod.snd x
  let pos := env.qBase + 2 * (env.i * env.N + j)
  Fits w (pos + 1) ∧ Fits w (j + 1) ∧ Fits w 2

theorem fillQueryInnerStep_realizes :
    Realizes .exact fillQueryInnerStep (appendWords encFillQueryInnerEnv wordWords) wordWords
      FillQueryInnerStepSafe (fun _ _ => 0) := by
  unfold fillQueryInnerStep
  realize
  · exact h.1.of_le (by omega)
  · exact h.2.2
  · exact h.1.of_le (by omega)
  · exact h.1
  · exact h.2.1

/-- Outer loop step of `fillQueriesProg`: write row `i` of `allPairs N`. -/
def fillQueryOuterStep (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let N := Prod.fst (Prod.fst x)
  let qBase := Prod.snd (Prod.fst x)
  let i := Prod.snd x
  let _ ← iterate fillQueryInnerStep ⟨N, qBase, i⟩ N 0
  pure (i + 1)

/-- Domain for `fillQueryOuterStep`. -/
abbrev FillQueryOuterStepSafe (w : ℕ) (x : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let N := Prod.fst (Prod.fst x)
  let qBase := Prod.snd (Prod.fst x)
  let i := Prod.snd x
  Fits w (i + 1) ∧
    iterationSafe fillQueryInnerStep FillQueryInnerStepSafe w ⟨N, qBase, i⟩ N 0 s

theorem fillQueryOuterStep_realizes :
    Realizes .exact fillQueryOuterStep
      (appendWords (appendWords wordWords wordWords) wordWords) wordWords
      FillQueryOuterStepSafe (fun x _ => Prod.fst (Prod.fst x)) := by
  unfold fillQueryOuterStep
  realize [fillQueryInnerStep_realizes]
  · exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)
  · exact h.1

/-- Populate `[qBase, qBase + 2 * N ^ 2)` with the interleaved row-major `allPairs N` coordinates.
-/
def fillQueriesProg (p : ℕ × ℕ) : Memory.Prog ℕ :=
  iterate fillQueryOuterStep p (Prod.fst p) 0

/-- Domain for `fillQueriesProg`. -/
abbrev FillQueriesSafe (w : ℕ) (p : ℕ × ℕ) (s : Memory.State) : Prop :=
  iterationSafe fillQueryOuterStep FillQueryOuterStepSafe w p (Prod.fst p) 0 s

theorem fillQueriesProg_realizes :
    Realizes .exact fillQueriesProg (appendWords wordWords wordWords) wordWords
      FillQueriesSafe (fun p _ => Prod.fst p * (Prod.fst p + 1)) := by
  unfold fillQueriesProg
  realize [fillQueryOuterStep_realizes]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
  · have hwk : ∀ m a s,
        iterationWork fillQueryOuterStep (fun x _ => Prod.fst (Prod.fst x)) d m a s =
          m * (d.1 + 1) := by
      intro m
      induction m with
      | zero => intro _ _; simp [iterationWork]
      | succ m ih =>
        intro a s
        simp only [iterationWork, ih]
        ring
    dsimp only
    rw [hwk]

/-- Exact specification of `fillQueriesProg`: writes `(i, j)` at `qBase + 2 * (i * N + j)` and
`+ 1` for all `i, j < N`, preserves all cells outside `[qBase, qBase + 2 * N ^ 2)`, preserves the
frontier, and costs at most `2 * N ^ 2` memory operations. -/
theorem fillQueriesProg_spec {w : ℕ} (N qBase : ℕ) (s₀ : Memory.State)
    (hfr : qBase + 2 * N ^ 2 ≤ s₀.frontier)
    (hfit : Fits w (qBase + 2 * N ^ 2 + N + 2)) :
    FillQueriesSafe w (N, qBase) s₀ ∧
    (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (fillQueriesProg (N, qBase))) ∧
    memoryCost (fillQueriesProg (N, qBase)) s₀ ≤ 2 * N ^ 2 ∧
    let s' := (Memory.spec 0).clientState s₀ (fillQueriesProg (N, qBase))
    s'.frontier = s₀.frontier ∧
    (∀ a, a < qBase ∨ qBase + 2 * N ^ 2 ≤ a → s'.mem a = s₀.mem a) ∧
    (∀ i j : Fin N,
      s'.mem (qBase + 2 * (i.val * N + j.val)) = i.val ∧
      s'.mem (qBase + 2 * (i.val * N + j.val) + 1) = j.val) := by
  let InvOuter : ℕ → ℕ → Memory.State → Prop := fun iDone iCur s =>
    iDone = iCur ∧ s.frontier = s₀.frontier ∧
    (∀ a, a < qBase ∨ qBase + 2 * N ^ 2 ≤ a → s.mem a = s₀.mem a) ∧
    (∀ i < iDone, ∀ j < N,
      s.mem (qBase + 2 * (i * N + j)) = i ∧
      s.mem (qBase + 2 * (i * N + j) + 1) = j)
  have houter := iterate_spec_full fillQueryOuterStep FillQueryOuterStepSafe
    (fun x _ => Prod.fst (Prod.fst x)) (N, qBase) (2 * N) N N InvOuter
    (fun i hi iCur s ⟨rfl, hsfr, hsout, hsfill⟩ => by
      let InvInner : ℕ → ℕ → Memory.State → Prop := fun jDone jCur t =>
        jDone = jCur ∧ t.frontier = s₀.frontier ∧
        (∀ a, a < qBase ∨ qBase + 2 * N ^ 2 ≤ a → t.mem a = s₀.mem a) ∧
        (∀ i' < i, ∀ j' < N,
          t.mem (qBase + 2 * (i' * N + j')) = i' ∧
          t.mem (qBase + 2 * (i' * N + j') + 1) = j') ∧
        (∀ j' < jDone,
          t.mem (qBase + 2 * (i * N + j')) = i ∧
          t.mem (qBase + 2 * (i * N + j') + 1) = j')
      have hinner := iterate_spec_full fillQueryInnerStep FillQueryInnerStepSafe
        (fun _ _ => 0) ⟨N, qBase, i⟩ 2 0 N InvInner
        (fun j hj jCur t ⟨rfl, htfr, htout, htprev, htcur⟩ => by
          have hmul : (i + 1) * N ≤ N * N := Nat.mul_le_mul_right N hi
          rw [Nat.add_one_mul] at hmul
          have hidx_lt : i * N + j < N ^ 2 := by rw [sq]; omega
          have hpos_lt : qBase + 2 * (i * N + j) + 1 < t.frontier := by rw [htfr]; omega
          have hstep_eq : fillQueryInnerStep (⟨N, qBase, i⟩, j) =
              (Memory.write (qBase + 2 * (i * N + j)) i >>= fun _ =>
                Memory.write (qBase + 2 * (i * N + j) + 1) j >>= fun _ => pure (j + 1)) := rfl
          refine ⟨⟨hfit.of_le (by dsimp only; omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩,
            ?_, ?_, le_rfl, ?_⟩
          · rw [hstep_eq]
            exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
              (validHistory_write_bind hpos_lt
                (hfit.of_le (by omega)) (validHistory_pure w _ _))
          · rw [hstep_eq, memoryCost_bind', memoryCost_write, memoryCost_bind',
              memoryCost_write, memoryCost_pure]
          · have hres : (Memory.spec 0).clientResult t (fillQueryInnerStep (⟨N, qBase, i⟩, j)) =
                j + 1 := by
              rw [hstep_eq, StateTransitionSpec.clientResult_bind, clientState_write,
                StateTransitionSpec.clientResult_bind, clientState_write,
                StateTransitionSpec.clientResult_pure]
            have hst : (Memory.spec 0).clientState t (fillQueryInnerStep (⟨N, qBase, i⟩, j)) =
                ⟨Function.update (Function.update t.mem (qBase + 2 * (i * N + j)) i)
                  (qBase + 2 * (i * N + j) + 1) j, t.frontier⟩ := by
              rw [hstep_eq, StateTransitionSpec.clientState_bind, clientState_write,
                StateTransitionSpec.clientState_bind, clientState_write,
                StateTransitionSpec.clientState_pure]
            rw [hres, hst]
            refine ⟨rfl, htfr, fun a ha => ?_, fun i' hi' j' hj' => ?_, fun j' hj' => ?_⟩
            · simp only [Function.update_of_ne (show a ≠ qBase + 2 * (i * N + j) + 1 by omega),
                Function.update_of_ne (show a ≠ qBase + 2 * (i * N + j) by omega)]
              exact htout a ha
            · have hne_idx : i' * N + j' < i * N + j := by
                have hm1 : (i' + 1) * N ≤ i * N := Nat.mul_le_mul_right N hi'
                rw [Nat.add_one_mul] at hm1; omega
              constructor
              · simp only [
                  Function.update_of_ne (show qBase + 2 * (i' * N + j') ≠
                    qBase + 2 * (i * N + j) + 1 by omega),
                  Function.update_of_ne (show qBase + 2 * (i' * N + j') ≠
                    qBase + 2 * (i * N + j) by omega)]
                exact (htprev i' hi' j' hj').1
              · simp only [
                  Function.update_of_ne (show qBase + 2 * (i' * N + j') + 1 ≠
                    qBase + 2 * (i * N + j) + 1 by omega),
                  Function.update_of_ne (show qBase + 2 * (i' * N + j') + 1 ≠
                    qBase + 2 * (i * N + j) by omega)]
                exact (htprev i' hi' j' hj').2
            · by_cases hjeq : j' = j
              · subst hjeq
                constructor
                · simp only [Function.update_of_ne (by omega :
                      qBase + 2 * (i * N + j') ≠ qBase + 2 * (i * N + j') + 1),
                    Function.update_self]
                · simp only [Function.update_self]
              · constructor
                · simp only [
                    Function.update_of_ne (show qBase + 2 * (i * N + j') ≠
                      qBase + 2 * (i * N + j) + 1 by omega),
                    Function.update_of_ne (show qBase + 2 * (i * N + j') ≠
                      qBase + 2 * (i * N + j) by omega)]
                  exact (htcur j' (by omega)).1
                · simp only [
                    Function.update_of_ne (show qBase + 2 * (i * N + j') + 1 ≠
                      qBase + 2 * (i * N + j) + 1 by omega),
                    Function.update_of_ne (show qBase + 2 * (i * N + j') + 1 ≠
                      qBase + 2 * (i * N + j) by omega)]
                  exact (htcur j' (by omega)).2)
        0 s ⟨rfl, hsfr, hsout, hsfill, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      have hbody_eq : fillQueryOuterStep ((N, qBase), i) =
          (iterate fillQueryInnerStep ⟨N, qBase, i⟩ N 0 >>= fun _ => pure (i + 1)) := rfl
      refine ⟨⟨hfit.of_le (by omega), hinner.1⟩, ?_, ?_, le_rfl, ?_⟩
      · rw [hbody_eq]
        exact validHistory_bind_step hinner.2.1 (validHistory_pure w _ _)
      · rw [hbody_eq, memoryCost_bind', memoryCost_pure, Nat.add_zero]
        have hm := hinner.2.2.1
        rw [Nat.mul_comm] at hm
        exact hm
      · rw [hbody_eq, StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
          StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
        obtain ⟨_, hfr', hout', hprev', hcur'⟩ := hinner.2.2.2.2
        refine ⟨rfl, hfr', hout', fun i' hi' j' hj' => ?_⟩
        by_cases hieq : i' = i
        · subst hieq; exact hcur' j' hj'
        · exact hprev' i' (by omega) j' hj')
    0 s₀ ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hmc : memoryCost (fillQueriesProg (N, qBase)) s₀ ≤ 2 * N ^ 2 := by
    have h1 := houter.2.2.1
    calc memoryCost (fillQueriesProg (N, qBase)) s₀ ≤ N * (2 * N) := h1
      _ = 2 * N ^ 2 := by ring
  obtain ⟨_, hfr', hout', hfill'⟩ := houter.2.2.2.2
  exact ⟨houter.1, houter.2.1, hmc, hfr', hout',
    fun i j => hfill' i.val i.isLt j.val j.isLt⟩

/-! ### Realized `zeroFillProg`: writes `0` across `[base, base + len)` -/

/-- One step writing `0` at `base + j`. -/
def zeroFillStep (x : ℕ × ℕ) : Memory.Prog ℕ := do
  Memory.write (Prod.fst x + Prod.snd x) 0
  pure (Prod.snd x + 1)

/-- Safety predicate for `zeroFillStep`. -/
abbrev ZeroFillStepSafe (w : ℕ) (x : ℕ × ℕ) (_ : Memory.State) : Prop :=
  Fits w (Prod.fst x + Prod.snd x) ∧ Fits w (Prod.snd x + 1)

theorem zeroFillStep_realizes :
    Realizes .exact zeroFillStep (appendWords wordWords wordWords) wordWords
      ZeroFillStepSafe (fun _ _ => 0) := by
  unfold zeroFillStep
  realize
  · exact h.1
  · exact h.2

/-- Write `0` to `[base, base + len)`. -/
def zeroFillProg (p : ℕ × ℕ) : Memory.Prog ℕ :=
  iterate zeroFillStep (Prod.fst p) (Prod.snd p) 0

/-- Safety predicate for `zeroFillProg`. -/
abbrev ZeroFillSafe (w : ℕ) (p : ℕ × ℕ) (s : Memory.State) : Prop :=
  iterationSafe zeroFillStep ZeroFillStepSafe w (Prod.fst p) (Prod.snd p) 0 s

theorem zeroFillProg_realizes :
    Realizes .exact zeroFillProg (appendWords wordWords wordWords) wordWords
      ZeroFillSafe (fun p _ => Prod.snd p) := by
  unfold zeroFillProg
  realize [zeroFillStep_realizes]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)

/-- Exact specification of `zeroFillProg`. -/
theorem zeroFillProg_spec {w : ℕ} (base len : ℕ) (s₀ : Memory.State)
    (hfr : base + len ≤ s₀.frontier) (hfit : Fits w (base + len + 1)) :
    ZeroFillSafe w (base, len) s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (zeroFillProg (base, len))) ∧
    memoryCost (zeroFillProg (base, len)) s₀ ≤ len ∧
    let s' := (Memory.spec 0).clientState s₀ (zeroFillProg (base, len))
    s'.frontier = s₀.frontier ∧
    (∀ a, a < base ∨ base + len ≤ a → s'.mem a = s₀.mem a) ∧
    (∀ j < len, s'.mem (base + j) = 0) := by
  let Inv : ℕ → ℕ → Memory.State → Prop := fun jDone jCur s =>
    jDone = jCur ∧ s.frontier = s₀.frontier ∧
    (∀ a, a < base ∨ base + len ≤ a → s.mem a = s₀.mem a) ∧
    (∀ j < jDone, s.mem (base + j) = 0)
  have hit := iterate_spec_full zeroFillStep ZeroFillStepSafe (fun _ _ => 0) base 1 0 len Inv
    (fun j hj jCur s ⟨rfl, hsfr, hsout, hsfill⟩ => by
      have hstep_eq : zeroFillStep (base, j) =
          (Memory.write (base + j) 0 >>= fun _ => pure (j + 1)) := rfl
      refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩, ?_, ?_, le_rfl, ?_⟩
      · rw [hstep_eq]
        exact validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure w _ _)
      · rw [hstep_eq, memoryCost_bind', memoryCost_write, memoryCost_pure]
      · rw [hstep_eq, StateTransitionSpec.clientResult_bind, clientState_write,
          StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_bind,
          clientState_write, StateTransitionSpec.clientState_pure]
        refine ⟨rfl, hsfr, fun a ha => ?_, fun j' hj' => ?_⟩
        · simp only [Function.update_of_ne (show a ≠ base + j by omega)]; exact hsout a ha
        · by_cases hjeq : j' = j
          · subst hjeq; simp only [Function.update_self]
          · simp only [Function.update_of_ne (show base + j' ≠ base + j by omega)]
            exact hsfill j' (by omega))
    0 s₀ ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨_, hfr', hout', hfill'⟩ := hit.2.2.2.2
  exact ⟨hit.1, hit.2.1, by simpa [zeroFillProg] using hit.2.2.1, hfr', hout', hfill'⟩

/-! ### Five-word header write & universal `QueriedProduct.input` bridge -/

/-- Exact specification for writing the 5-word `QueriedProduct.input` header at `[b, b + 5)`. -/
theorem mem_write_five_spec {w : ℕ} (s : Memory.State) (b v0 v1 v2 v3 v4 : ℕ)
    (hfr : b + 5 ≤ s.frontier)
    (hf0 : Fits w v0) (hf1 : Fits w v1) (hf2 : Fits w v2) (hf3 : Fits w v3) (hf4 : Fits w v4) :
    let prog : Memory.Prog Unit :=
      Memory.write b v0 >>= fun _ =>
        Memory.write (b + 1) v1 >>= fun _ =>
        Memory.write (b + 2) v2 >>= fun _ =>
        Memory.write (b + 3) v3 >>= fun _ =>
        Memory.write (b + 4) v4
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s = 5 ∧
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    s'.mem b = v0 ∧ s'.mem (b + 1) = v1 ∧ s'.mem (b + 2) = v2 ∧
    s'.mem (b + 3) = v3 ∧ s'.mem (b + 4) = v4 ∧
    (∀ a, a < b ∨ b + 5 ≤ a → s'.mem a = s.mem a) := by
  dsimp only
  have hst : (Memory.spec 0).clientState s
      (Memory.write b v0 >>= fun _ => Memory.write (b + 1) v1 >>= fun _ =>
        Memory.write (b + 2) v2 >>= fun _ => Memory.write (b + 3) v3 >>= fun _ =>
        Memory.write (b + 4) v4) =
      ⟨Function.update (Function.update (Function.update (Function.update
        (Function.update s.mem b v0) (b + 1) v1) (b + 2) v2) (b + 3) v3) (b + 4) v4,
        s.frontier⟩ := by
    rw [StateTransitionSpec.clientState_bind, clientState_write,
      StateTransitionSpec.clientState_bind, clientState_write,
      StateTransitionSpec.clientState_bind, clientState_write,
      StateTransitionSpec.clientState_bind, clientState_write, clientState_write]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact validHistory_write_bind (by omega) hf0
      (validHistory_write_bind (by dsimp only; omega) hf1
      (validHistory_write_bind (by dsimp only; omega) hf2
      (validHistory_write_bind (by dsimp only; omega) hf3
      ⟨⟨by dsimp only; omega, hf4⟩, trivial⟩)))
  · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
      memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write, memoryCost_write]
  · rw [hst]
  · rw [hst]; dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  · rw [hst]; dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]
  · rw [hst]; dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  · rw [hst]; dsimp only
    rw [Function.update_of_ne (by omega), Function.update_self]
  · rw [hst]; dsimp only
    exact Function.update_self _ _ _
  · intro a ha
    rw [hst]; dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]

/-- If memory starting at `b` holds the 5-word header, row-major `Signed.encode` entries of
`padInnerLeft X` and `padInnerRight Y`, and interleaved row-major `allPairs N` coordinates, then
`mem (b + a)` matches `(State.init (QueriedProduct.input false (10 * m) ...)).data.mem a` for every
`a < QueriedProduct.inputEnd m N (N ^ 2)`. -/
theorem queriedProduct_input_mem_eq {m N M : ℕ}
    (X : Matrix (Fin N) (Fin M) ℤ) (Y : Matrix (Fin M) (Fin N) ℤ)
    (mem : ℕ → ℕ) (b : ℕ)
    (h0 : mem b = 4 + 2 * (N * D m) + 2 * N ^ 2)
    (h1 : mem (b + 1) = 10 * m)
    (h2 : mem (b + 2) = m)
    (h3 : mem (b + 3) = N)
    (h4 : mem (b + 4) = N ^ 2)
    (hX : ∀ (i : Fin N) (k : Fin (D m)),
      mem (b + 5 + i.val * D m + k.val) = Signed.encode (padInnerLeft (D' := D m) X i k))
    (hY : ∀ (k : Fin (D m)) (j : Fin N),
      mem (b + 5 + N * D m + k.val * N + j.val) = Signed.encode (padInnerRight (D' := D m) Y k j))
    (hQ : ∀ (i j : Fin N),
      mem (b + 5 + 2 * (N * D m) + 2 * (i.val * N + j.val)) = i.val ∧
      mem (b + 5 + 2 * (N * D m) + 2 * (i.val * N + j.val) + 1) = j.val) :
    ∀ a < QueriedProduct.inputEnd m N (N ^ 2),
      mem (b + a) = (State.init (QueriedProduct.input false (10 * m)
        (padInnerLeft (D' := D m) X) (padInnerRight (D' := D m) Y)
        (allPairs N)) : State 160).data.mem a := by
  intro a ha
  let X' := padInnerLeft (D' := D m) X
  let Y' := padInnerRight (D' := D m) Y
  let inp := QueriedProduct.input false (10 * m) X' Y' (allPairs N)
  have hlen : inp.length = 4 + 2 * (N * D m) + 2 * N ^ 2 := by
    have h := QueriedProduct.input_length false (10 * m) X' Y' (allPairs N)
    rw [length_allPairs, QueriedProduct.inputEnd] at h
    change inp.length + 1 = 5 + 2 * (N * D m) + 2 * N ^ 2 at h
    omega
  change mem (b + a) = (Data.init inp : Data 160).mem a
  by_cases ha0 : a = 0
  · subst ha0; simp only [Nat.add_zero, Data.init_mem_zero]; exact h0.trans hlen.symm
  · by_cases ha1 : a = 1
    · subst ha1; rw [Data.init_mem_succ]; simp [inp, QueriedProduct.input, h1]
    · by_cases ha2 : a = 2
      · subst ha2; rw [Data.init_mem_succ]; simp [inp, QueriedProduct.input, h2]
      · by_cases ha3 : a = 3
        · subst ha3; rw [Data.init_mem_succ]; simp [inp, QueriedProduct.input, h3]
        · by_cases ha4 : a = 4
          · subst ha4; rw [Data.init_mem_succ]
            simp [inp, QueriedProduct.input, h4, length_allPairs]
          · have ha5 : 5 ≤ a := by omega
            have hDm_pos : 0 < D m := by
              change 0 < 4 ^ m; exact Nat.pos_of_ne_zero (by positivity)
            have hN_pos : 0 < N := by
              by_contra hN0
              have hN' : N = 0 := by omega
              subst hN'
              simp only [QueriedProduct.inputEnd, Nat.zero_mul, Nat.mul_zero, sq,
                Nat.add_zero] at ha
              omega
            by_cases haX : a < 5 + N * D m
            · let off := a - 5
              have hoff : off < N * D m := by omega
              let i : ℕ := off / D m
              let k : ℕ := off % D m
              have hi : i < N := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
              have hk : k < D m := Nat.mod_lt _ hDm_pos
              have hdiv : i * D m + k = off := by
                have := Nat.div_add_mod off (D m); rw [mul_comm] at this; exact this
              have ha_eq : a = BandPreparation.matrixOffset m N false i k + 5 := by
                simp only [BandPreparation.matrixOffset, Bool.false_eq_true, ↓reduceIte]; omega
              rw [ha_eq]
              have hmw := QueriedProduct.input_matrix_word (L := 10 * m) false X' Y'
                (allPairs N) false i k hi hk
              simp only [BandPreparation.matrixValues, Bool.false_eq_true, ↓reduceIte,
                QueriedProduct.entryWord, hi, hk] at hmw
              have haddr : b + (BandPreparation.matrixOffset m N false i k + 5) =
                  b + 5 + i * D m + k := by
                simp only [BandPreparation.matrixOffset, Bool.false_eq_true, ↓reduceIte]; omega
              change mem (b + (BandPreparation.matrixOffset m N false i k + 5)) =
                (State.init inp : State 160).data.mem
                  (BandPreparation.matrixOffset m N false i k + 5)
              rw [haddr, hmw]
              exact hX ⟨i, hi⟩ ⟨k, hk⟩
            · by_cases haY : a < 5 + 2 * (N * D m)
              · let off := a - (5 + N * D m)
                have hoff : off < D m * N := by rw [mul_comm]; omega
                let k : ℕ := off / N
                let j : ℕ := off % N
                have hk : k < D m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
                have hj : j < N := Nat.mod_lt _ hN_pos
                have hdiv : k * N + j = off := by
                  have := Nat.div_add_mod off N; rw [mul_comm] at this; exact this
                have ha_eq : a = BandPreparation.matrixOffset m N true j k + 5 := by
                  simp only [BandPreparation.matrixOffset, ↓reduceIte]; omega
                rw [ha_eq]
                have hmw := QueriedProduct.input_matrix_word (L := 10 * m) false X' Y'
                  (allPairs N) true j k hj hk
                simp only [BandPreparation.matrixValues, Bool.false_eq_true, ↓reduceIte,
                  QueriedProduct.entryWord, hj, hk] at hmw
                have haddr : b + (BandPreparation.matrixOffset m N true j k + 5) =
                    b + 5 + N * D m + k * N + j := by
                  simp only [BandPreparation.matrixOffset, ↓reduceIte]; omega
                change mem (b + (BandPreparation.matrixOffset m N true j k + 5)) =
                  (State.init inp : State 160).data.mem
                    (BandPreparation.matrixOffset m N true j k + 5)
                rw [haddr, hmw]
                exact hY ⟨k, hk⟩ ⟨j, hj⟩
              · have ha_end : a < 5 + 2 * (N * D m) + 2 * N ^ 2 := by
                  simpa only [QueriedProduct.inputEnd] using ha
                let off := a - (5 + 2 * (N * D m))
                let q := off / 2
                let s := off % 2
                have hq_lt : q < N ^ 2 := by omega
                have hs_lt : s < 2 := Nat.mod_lt _ (by decide)
                have hoff_eq : 2 * q + s = off := Nat.div_add_mod off 2
                let i : ℕ := q / N
                let j : ℕ := q % N
                have hi : i < N := Nat.div_lt_of_lt_mul (by rw [← sq]; exact hq_lt)
                have hj : j < N := Nat.mod_lt _ hN_pos
                have hq_eq : i * N + j = q := by
                  have := Nat.div_add_mod q N; rw [mul_comm] at this; exact this
                have ha_eq : a = QueriedProduct.queryInputBase m N + 2 * q + s := by
                  simp only [QueriedProduct.queryInputBase]; omega
                rw [ha_eq]
                have hqw := QueriedProduct.input_query_word (L := 10 * m) false X' Y'
                  (allPairs N) ⟨q, by rw [length_allPairs]; exact hq_lt⟩ ⟨s, hs_lt⟩
                have hpair : (allPairs N).get ⟨q, by rw [length_allPairs]; exact hq_lt⟩ =
                    (⟨i, hi⟩, ⟨j, hj⟩) := by
                  convert get_allPairs N ⟨i, hi⟩ ⟨j, hj⟩ using 2
                  exact Fin.ext hq_eq.symm
                rw [hpair] at hqw
                change mem (b + (QueriedProduct.queryInputBase m N + 2 * q + s)) =
                  (State.init inp : State 160).data.mem
                    (QueriedProduct.queryInputBase m N + 2 * q + s)
                rw [hqw]
                rcases (show s = 0 ∨ s = 1 by omega) with hs0 | hs1
                · have hfin : (⟨s, hs_lt⟩ : Fin 2) = 0 := Fin.ext hs0
                  have haddr : b + (QueriedProduct.queryInputBase m N + 2 * q + s) =
                      b + 5 + 2 * (N * D m) + 2 * (i * N + j) := by
                    simp only [QueriedProduct.queryInputBase]; omega
                  rw [haddr, hfin]; simp only [↓reduceIte]; exact (hQ ⟨i, hi⟩ ⟨j, hj⟩).1
                · have hne : (⟨s, hs_lt⟩ : Fin 2) ≠ 0 := fun h => by
                    have := congrArg Fin.val h; simp at this; omega
                  have haddr : b + (QueriedProduct.queryInputBase m N + 2 * q + s) =
                      b + 5 + 2 * (N * D m) + 2 * (i * N + j) + 1 := by
                    simp only [QueriedProduct.queryInputBase]; omega
                  rw [haddr, ite_eq_right hne]
                  exact (hQ ⟨i, hi⟩ ⟨j, hj⟩).2

end Papers.arxiv_2410_22477
