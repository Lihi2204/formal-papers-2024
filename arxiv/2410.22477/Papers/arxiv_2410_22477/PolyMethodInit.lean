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

public import Papers.arxiv_2410_22477.PolyMethodParams
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Phase A Matrix-Buffer Allocation and Initialization (`initPolyProg`)

This module completes Phase A initialization for the Word-RAM polynomial-method engine:

1. `allocPolyHeaderProg` and `allocMatBufProg`: allocate the Pascal scratch buffers (`bufBase`,
   `uAccBase`) and the Schönhage dense-matrix-multiplication input buffer at `b` with its 5-word
   header.
2. `allocPolyBufsProg`: combines `allocMetaProg`, `allocTablesProg`, and `allocMatBufProg` into a
   single 3-bind client returning `AllBufsInfo`.
3. `populateInitMatsProg`: fills `X'` (`fillXMatProg`) and `allPairs N` (`fillQueriesProg`).
4. `initPolyProg`: combines `computePolyParamsProg`, `allocPolyBufsProg`, and
   `populateInitMatsProg` into a 3-bind client returning the 15-word `LoopState`.

## Main definitions

* `AllBufsInfo`, `PopInitMatsEnv`.
* `allocPolyHeaderProg`, `allocMatBufProg`, `allocPolyBufsProg`, `populateInitMatsProg`,
  `initPolyProg`, `expectedLoopState`.

## Main results

* `initPolyProg_realizes`, `initPolyProg_spec`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage
open scoped BigOperators

/-! ### 1. Realized `allocPolyHeaderProg` and `allocMatBufProg` -/

/-- Allocates the Schönhage dense-matrix input buffer of length `5 + 2 * (N * d4) + 2 * N2` and
writes its 5-word header, returning the base pointer `b`. -/
def allocPolyHeaderProg (x : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let N := Prod.fst (Prod.fst x)
  let m := Prod.snd (Prod.fst x)
  let d4 := Prod.fst (Prod.snd x)
  let N2 := Prod.snd (Prod.snd x)
  let Nd4 := N * d4
  let inputLen := 5 + 2 * Nd4 + 2 * N2
  let b ← Memory.allocDirty inputLen
  Memory.write b (4 + 2 * Nd4 + 2 * N2)
  Memory.write (b + 1) (10 * m)
  Memory.write (b + 2) m
  Memory.write (b + 3) N
  Memory.write (b + 4) N2
  pure b

/-- Safety predicate for `allocPolyHeaderProg`. -/
abbrev AllocPolyHeaderSafe (w : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let N := Prod.fst (Prod.fst x)
  let m := Prod.snd (Prod.fst x)
  let d4 := Prod.fst (Prod.snd x)
  let N2 := Prod.snd (Prod.snd x)
  let inputLen := 5 + 2 * (N * d4) + 2 * N2
  Fits w 10 ∧ Fits w (10 * m) ∧ Fits w (s.frontier + inputLen + 5)

theorem allocPolyHeaderProg_realizes :
    Realizes .exact allocPolyHeaderProg
      (appendWords (appendWords wordWords wordWords) (appendWords wordWords wordWords))
      wordWords AllocPolyHeaderSafe (fun _ _ => 0) := by
  unfold allocPolyHeaderProg
  realize
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.of_le (by omega)

/-- Computes `(m, d4) ← clog4Prog M_tot`, allocates `bufBase` and `uAccBase`, and allocates + writes
the 5-word Schönhage matrix buffer header at `b`. -/
def allocMatBufProg (x : ℕ × (ℕ × ℕ)) : Memory.Prog MatBufInfo := do
  let N := Prod.fst x
  let q := Prod.fst (Prod.snd x)
  let M_tot := Prod.snd (Prod.snd x)
  let md ← clog4Prog M_tot
  let m := Prod.fst md
  let d4 := Prod.snd md
  let bufBase ← Memory.allocDirty ((q + 1) * M_tot)
  let uAccBase ← Memory.allocDirty M_tot
  let b ← allocPolyHeaderProg ((N, m), (d4, N * N))
  pure ⟨bufBase, uAccBase, m, d4, b⟩

/-- Safety predicate for `allocMatBufProg`. -/
abbrev AllocMatBufSafe (w : ℕ) (x : ℕ × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let N := Prod.fst x
  let q := Prod.fst (Prod.snd x)
  let M_tot := Prod.snd (Prod.snd x)
  let md := (Memory.spec 0).clientResult s (clog4Prog M_tot)
  let s1 := (Memory.spec 0).clientState s (clog4Prog M_tot)
  let s2 := (Memory.spec 0).clientState s1 (Memory.allocDirty ((q + 1) * M_tot))
  let s3 := (Memory.spec 0).clientState s2 (Memory.allocDirty M_tot)
  Clog4ProgSafe w M_tot s ∧ Fits w (q + 1) ∧ Fits w ((q + 1) * M_tot) ∧ Fits w (N * N) ∧
  AllocPolyHeaderSafe w ((N, md.1), (md.2, N * N)) s3

theorem allocMatBufProg_realizes :
    Realizes .exact allocMatBufProg
      (appendWords wordWords (appendWords wordWords wordWords)) encMatBufInfo
      AllocMatBufSafe (fun x _ => Prod.snd (Prod.snd x)) := by
  unfold allocMatBufProg
  realize [clog4Prog_realizes, allocPolyHeaderProg_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.2

/-- Exact specification of `allocMatBufProg`. -/
theorem allocMatBufProg_spec {w N q M_tot : ℕ} (s₀ : Memory.State)
    (hfit : Fits w (s₀.frontier + (q + 2) * M_tot + (5 + 2 * (N * 4 ^ Nat.clog 4 M_tot) +
      2 * (N * N)) + 10 * Nat.clog 4 M_tot + 4 * 4 ^ Nat.clog 4 M_tot + N + q + 16)) :
    let m := Nat.clog 4 M_tot
    let d4 := 4 ^ m
    let bufBase := s₀.frontier
    let uAccBase := bufBase + (q + 1) * M_tot
    let b := uAccBase + M_tot
    let inputLen := 5 + 2 * (N * d4) + 2 * (N * N)
    AllocMatBufSafe w (N, (q, M_tot)) s₀ ∧
    (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (allocMatBufProg (N, (q, M_tot)))) ∧
    memoryCost (allocMatBufProg (N, (q, M_tot))) s₀ = 8 ∧
    (Memory.spec 0).clientResult s₀ (allocMatBufProg (N, (q, M_tot))) =
      ⟨bufBase, uAccBase, m, d4, b⟩ ∧
    let s' := (Memory.spec 0).clientState s₀ (allocMatBufProg (N, (q, M_tot)))
    s'.frontier = b + inputLen ∧
    (∀ a < bufBase, s'.mem a = s₀.mem a) ∧
    s'.mem b = 4 + 2 * (N * d4) + 2 * (N * N) ∧
    s'.mem (b + 1) = 10 * m ∧ s'.mem (b + 2) = m ∧ s'.mem (b + 3) = N ∧
    s'.mem (b + 4) = N * N := by
  dsimp only
  set m := Nat.clog 4 M_tot
  set d4 := 4 ^ m
  set bufBase := s₀.frontier
  set uAccBase := bufBase + (q + 1) * M_tot
  set b := uAccBase + M_tot
  set inputLen := 5 + 2 * (N * d4) + 2 * (N * N)
  have hM_mul : (q + 1) * M_tot + M_tot = (q + 2) * M_tot := by ring
  have hM_le : M_tot ≤ (q + 2) * M_tot := by
    have : 1 * M_tot ≤ (q + 2) * M_tot := Nat.mul_le_mul_right M_tot (by omega)
    simpa using this
  have hcl := clog4Prog_spec (w := w) M_tot s₀ (hfit.of_le (by dsimp only [m, d4]; omega))
  let s2 := (Memory.spec 0).clientState s₀ (Memory.allocDirty ((q + 1) * M_tot))
  have hs2 : s2 = ⟨s₀.mem, uAccBase⟩ := clientState_allocDirty 0 s₀ ((q + 1) * M_tot)
  have hs2_fr : s2.frontier = uAccBase := congrArg Memory.State.frontier hs2
  let s3 := (Memory.spec 0).clientState s2 (Memory.allocDirty M_tot)
  have hs3 : s3 = ⟨s₀.mem, b⟩ := by
    change (Memory.spec 0).clientState s2 (Memory.allocDirty M_tot) = _
    rw [clientState_allocDirty, hs2]
  have hs3_fr : s3.frontier = b := congrArg Memory.State.frontier hs3
  let s4 := (Memory.spec 0).clientState s3 (Memory.allocDirty inputLen)
  have hs4 : s4 = ⟨s₀.mem, b + inputLen⟩ := by
    change (Memory.spec 0).clientState s3 (Memory.allocDirty inputLen) = _
    rw [clientState_allocDirty, hs3]
  have hs4_fr : s4.frontier = b + inputLen := congrArg Memory.State.frontier hs4
  have hs4_mem : ∀ a, s4.mem a = s₀.mem a := fun a => congrFun (congrArg Memory.State.mem hs4) a
  have hw5 := mem_write_five_spec (w := w) s4 b (4 + 2 * (N * d4) + 2 * (N * N)) (10 * m) m
    N (N * N) (by rw [hs4_fr]; omega) (hfit.of_le (by omega)) (hfit.of_le (by omega))
    (hfit.of_le (by omega)) (hfit.of_le (by omega)) (hfit.of_le (by omega))
  let write5 : Memory.Prog Unit :=
    Memory.write b (4 + 2 * (N * d4) + 2 * (N * N)) >>= fun _ =>
      Memory.write (b + 1) (10 * m) >>= fun _ =>
      Memory.write (b + 2) m >>= fun _ =>
      Memory.write (b + 3) N >>= fun _ =>
      Memory.write (b + 4) (N * N)
  have halloc_eq : allocPolyHeaderProg ((N, m), (d4, N * N)) =
      (Memory.allocDirty inputLen >>= fun b' =>
        (Memory.write b' (4 + 2 * (N * d4) + 2 * (N * N)) >>= fun _ =>
          Memory.write (b' + 1) (10 * m) >>= fun _ =>
          Memory.write (b' + 2) m >>= fun _ =>
          Memory.write (b' + 3) N >>= fun _ =>
          Memory.write (b' + 4) (N * N)) >>= fun _ => pure b') := rfl
  have halloc_vh : (Memory.spec w).ValidHistory s3
      ((Memory.spec w).clientHistory s3 (allocPolyHeaderProg ((N, m), (d4, N * N)))) := by
    rw [halloc_eq]
    refine validHistory_allocDirty_bind (by rw [hs3_fr]; exact hfit.of_le (by omega)) ?_
    rw [hs3_fr]
    exact validHistory_bind_step hw5.1 (validHistory_pure w _ _)
  have halloc_mc : memoryCost (allocPolyHeaderProg ((N, m), (d4, N * N))) s3 = 6 := by
    rw [halloc_eq, memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, hs3_fr]
    change 1 + memoryCost (write5 >>= fun _ => pure b) s4 = 6
    rw [memoryCost_bind', hw5.2.1, memoryCost_pure]
  have halloc_res : (Memory.spec 0).clientResult s3 (allocPolyHeaderProg ((N, m), (d4, N * N))) =
      b := by
    rw [halloc_eq, StateTransitionSpec.clientResult_bind, clientResult_allocDirty, hs3_fr]
    change (Memory.spec 0).clientResult s4 (write5 >>= fun _ => pure b) = b
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  have halloc_st : (Memory.spec 0).clientState s3 (allocPolyHeaderProg ((N, m), (d4, N * N))) =
      (Memory.spec 0).clientState s4 write5 := by
    rw [halloc_eq, StateTransitionSpec.clientState_bind, clientResult_allocDirty, hs3_fr]
    change (Memory.spec 0).clientState s4 (write5 >>= fun _ => pure b) = _
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  have hprog_eq : allocMatBufProg (N, (q, M_tot)) =
      (clog4Prog M_tot >>= fun md =>
        Memory.allocDirty ((q + 1) * M_tot) >>= fun bb =>
        Memory.allocDirty M_tot >>= fun ub =>
        allocPolyHeaderProg ((N, md.1), (md.2, N * N)) >>= fun bp =>
        pure (MatBufInfo.mk bb ub md.1 md.2 bp)) := rfl
  have hst_eq : (Memory.spec 0).clientState s₀ (allocMatBufProg (N, (q, M_tot))) =
      (Memory.spec 0).clientState s4 write5 := by
    rw [hprog_eq, StateTransitionSpec.clientState_bind, hcl.2.2.2.1, hcl.2.2.2.2,
      StateTransitionSpec.clientState_bind, clientResult_allocDirty]
    change (Memory.spec 0).clientState s2 _ = _
    rw [StateTransitionSpec.clientState_bind, clientResult_allocDirty, hs2_fr]
    change (Memory.spec 0).clientState s3 _ = _
    rw [StateTransitionSpec.clientState_bind, halloc_st, StateTransitionSpec.clientState_pure]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [AllocMatBufSafe]
    rw [hcl.2.2.2.1, hcl.2.2.2.2]
    dsimp only [AllocPolyHeaderSafe]
    change Clog4ProgSafe w M_tot s₀ ∧ Fits w (q + 1) ∧ Fits w ((q + 1) * M_tot) ∧
      Fits w (N * N) ∧ Fits w 10 ∧ Fits w (10 * m) ∧ Fits w (s3.frontier + inputLen + 5)
    rw [hs3_fr]
    exact ⟨hcl.1, hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
      hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩
  · rw [hprog_eq]
    refine validHistory_bind_step hcl.2.1 ?_
    rw [clientState_width, clientResult_width, hcl.2.2.2.1, hcl.2.2.2.2]
    refine validHistory_allocDirty_bind (hfit.of_le (by omega)) ?_
    change (Memory.spec w).ValidHistory s2 _
    refine validHistory_allocDirty_bind (by rw [hs2_fr]; exact hfit.of_le (by omega)) ?_
    change (Memory.spec w).ValidHistory s3 _
    exact validHistory_bind_step halloc_vh (validHistory_pure w _ _)
  · rw [hprog_eq, memoryCost_bind', hcl.2.2.1, clientState_width 0, hcl.2.2.2.1, hcl.2.2.2.2,
      memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty]
    change 0 + (1 + memoryCost _ s2) = 8
    rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty]
    change 0 + (1 + (1 + memoryCost _ s3)) = 8
    rw [memoryCost_bind', halloc_mc, memoryCost_pure]
  · rw [hprog_eq, StateTransitionSpec.clientResult_bind, hcl.2.2.2.1, hcl.2.2.2.2,
      StateTransitionSpec.clientResult_bind, clientResult_allocDirty]
    change (Memory.spec 0).clientResult s2 _ = _
    rw [StateTransitionSpec.clientResult_bind, clientResult_allocDirty, hs2_fr]
    change (Memory.spec 0).clientResult s3 _ = _
    rw [StateTransitionSpec.clientResult_bind, halloc_res, StateTransitionSpec.clientResult_pure]
  · rw [hst_eq]; exact hw5.2.2.1.trans hs4_fr
  · intro a ha; rw [hst_eq]; exact (hw5.2.2.2.2.2.2.2.2 a (Or.inl (by omega))).trans (hs4_mem a)
  · rw [hst_eq]; exact hw5.2.2.2.1
  · rw [hst_eq]; exact hw5.2.2.2.2.1
  · rw [hst_eq]; exact hw5.2.2.2.2.2.1
  · rw [hst_eq]; exact hw5.2.2.2.2.2.2.1
  · rw [hst_eq]; exact hw5.2.2.2.2.2.2.2.1

/-! ### 2. Realized `allocPolyBufsProg` (3-bind allocation combiner) -/

/-- All allocated buffer addresses and monomial counts produced by `allocPolyBufsProg`. -/
structure AllBufsInfo where
  /-- Base address of the 5-word metadata block. -/ metaBase : ℕ
  /-- Base address of the Newton coefficient array. -/ coeffBase : ℕ
  /-- Base address of the row-length table. -/ lenBase : ℕ
  /-- Base address of the prefix offset table. -/ offBase : ℕ
  /-- Total monomial count `M_tot`. -/ M_tot : ℕ
  /-- Base address of the Pascal DP buffer. -/ bufBase : ℕ
  /-- Base address of the group-sum accumulator. -/ uAccBase : ℕ
  /-- Padding exponent `m = clog 4 M_tot`. -/ m : ℕ
  /-- Padded inner dimension `d4 = 4 ^ m`. -/ d4 : ℕ
  /-- Base address of the matrix-multiplication window. -/ b : ℕ

/-- Word encoding of `AllBufsInfo`. -/
word_enc_structure encAllBufsInfo : AllBufsInfo where
  metaBase : wordWords, coeffBase : wordWords, lenBase : wordWords, offBase : wordWords,
  M_tot : wordWords, bufBase : wordWords, uAccBase : wordWords, m : wordWords,
  d4 : wordWords, b : wordWords

/-- Allocates and initializes metadata, Newton/binomial tables, scratch buffers, and Schönhage
header in 3 binds. -/
def allocPolyBufsProg (p : ℕ × PolyRunParams) : Memory.Prog AllBufsInfo := do
  let d := Prod.fst p
  let pr := Prod.snd p
  let metaBase ← allocMetaProg (d, pr.budget)
  let ti ← allocTablesProg ((pr.D, pr.q), (pr.aNat, pr.bNat))
  let mb ← allocMatBufProg (pr.N, (pr.q, ti.M_tot))
  pure ⟨metaBase, ti.coeffBase, ti.lenBase, ti.offBase, ti.M_tot,
    mb.bufBase, mb.uAccBase, mb.m, mb.d4, mb.b⟩

/-- Safety predicate for `allocPolyBufsProg`. -/
abbrev AllocPolyBufsSafe (w : ℕ) (p : ℕ × PolyRunParams) (s : Memory.State) : Prop :=
  let d := Prod.fst p
  let pr := Prod.snd p
  let s1 := (Memory.spec 0).clientState s (allocMetaProg (d, pr.budget))
  let ti := (Memory.spec 0).clientResult s1 (allocTablesProg ((pr.D, pr.q), (pr.aNat, pr.bNat)))
  let s2 := (Memory.spec 0).clientState s1 (allocTablesProg ((pr.D, pr.q), (pr.aNat, pr.bNat)))
  AllocMetaSafe w (d, pr.budget) s ∧
  AllocTablesSafe w ((pr.D, pr.q), (pr.aNat, pr.bNat)) s1 ∧
  AllocMatBufSafe w (pr.N, (pr.q, ti.M_tot)) s2

/-- Work function for `allocPolyBufsProg`. -/
def allocPolyBufsWork (p : ℕ × PolyRunParams) (s : Memory.State) : ℕ :=
  let d := Prod.fst p
  let pr := Prod.snd p
  let s1 := (Memory.spec 0).clientState s (allocMetaProg (d, pr.budget))
  let ti := (Memory.spec 0).clientResult s1 (allocTablesProg ((pr.D, pr.q), (pr.aNat, pr.bNat)))
  (pr.q + 1 + pr.q * (pr.q + 1)) + ((pr.q + 1) + pr.D * (pr.q + 1) + (pr.q + 1)) + ti.M_tot

theorem allocPolyBufsProg_realizes :
    Realizes .exact allocPolyBufsProg (appendWords wordWords encPolyRunParams) encAllBufsInfo
      AllocPolyBufsSafe allocPolyBufsWork := by
  unfold allocPolyBufsProg
  realize [allocMetaProg_realizes, allocTablesProg_realizes, allocMatBufProg_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2

/-! ### 3. Realized `populateInitMatsProg` and `initPolyProg` -/

/-- Environment for `populateInitMatsProg`. -/
structure PopInitMatsEnv where
  /-- Ambient vector dimension `d`. -/ d : ℕ
  /-- Feature dimension `D`. -/ D : ℕ
  /-- Feature mode for `X` (`0` OV, `1` CP). -/ modeX : ℕ
  /-- Polynomial degree `q`. -/ q : ℕ
  /-- Total monomial count `M_tot`. -/ M_tot : ℕ
  /-- Padded inner dimension `d4 = 4 ^ m`. -/ d4 : ℕ
  /-- Number of groups `N = n / s`. -/ N : ℕ
  /-- Group size `s`. -/ s : ℕ
  /-- Base address of the Newton coefficient array. -/ coeffBase : ℕ
  /-- Base address of the row-length table. -/ lenBase : ℕ
  /-- Base address of the prefix offset table. -/ offBase : ℕ
  /-- Base address of the Pascal DP buffer. -/ bufBase : ℕ
  /-- Base address of the group-sum accumulator. -/ uAccBase : ℕ
  /-- Base address of the matrix-multiplication window. -/ b : ℕ

/-- Word encoding of `PopInitMatsEnv`. -/
word_enc_structure encPopInitMatsEnv : PopInitMatsEnv where
  d : wordWords, D : wordWords, modeX : wordWords, q : wordWords, M_tot : wordWords,
  d4 : wordWords, N : wordWords, s : wordWords, coeffBase : wordWords, lenBase : wordWords,
  offBase : wordWords, bufBase : wordWords, uAccBase : wordWords, b : wordWords

/-- Populates `X'` at `b + 5` and `allPairs N` at `b + 5 + 2 * (N * d4)`. -/
def populateInitMatsProg (env : PopInitMatsEnv) : Memory.Prog ℕ := do
  let _ ← fillXMatProg ⟨env.d, env.D, env.modeX, env.q, env.M_tot, env.d4, env.N, env.s,
    env.coeffBase, env.lenBase, env.offBase, env.bufBase, env.uAccBase, env.b + 5⟩
  let _ ← fillQueriesProg (env.N, env.b + 5 + 2 * (env.N * env.d4))
  pure 0

/-- Safety predicate for `populateInitMatsProg`. -/
abbrev PopInitMatsSafe (w : ℕ) (env : PopInitMatsEnv) (s : Memory.State) : Prop :=
  let fxEnv : FillXMatEnv := ⟨env.d, env.D, env.modeX, env.q, env.M_tot, env.d4, env.N, env.s,
    env.coeffBase, env.lenBase, env.offBase, env.bufBase, env.uAccBase, env.b + 5⟩
  let s1 := (Memory.spec 0).clientState s (fillXMatProg fxEnv)
  Fits w 5 ∧ Fits w (env.b + 5 + 2 * (env.N * env.d4)) ∧
  FillXMatSafe w fxEnv s ∧ FillQueriesSafe w (env.N, env.b + 5 + 2 * (env.N * env.d4)) s1

/-- Work function for `populateInitMatsProg`. -/
def popInitMatsWork (env : PopInitMatsEnv) (s : Memory.State) : ℕ :=
  fillXMatWork ⟨env.d, env.D, env.modeX, env.q, env.M_tot, env.d4, env.N, env.s,
    env.coeffBase, env.lenBase, env.offBase, env.bufBase, env.uAccBase, env.b + 5⟩ s +
    env.N * (env.N + 1)

theorem populateInitMatsProg_realizes :
    Realizes .exact populateInitMatsProg encPopInitMatsEnv wordWords
      PopInitMatsSafe popInitMatsWork := by
  unfold populateInitMatsProg
  realize [fillXMatProg_realizes, fillQueriesProg_realizes]
  all_goals first
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2
    | exact h.1.of_le (by decide)
    | exact h.2.1.of_le (by omega)

/-- Complete 3-bind Phase A initialization client returning the 15-word `LoopState`. -/
def initPolyProg (K_q K_s K_b tNum tDen : ℕ) :
    Bool → (ℕ × (ℕ × ℕ)) → Memory.Prog LoopState
  | false, inp => do
    let n := Prod.fst inp
    let d := Prod.fst (Prod.snd inp)
    let pr ← computePolyParamsProg K_q K_s K_b tNum tDen false inp
    let ab ← allocPolyBufsProg (d, pr)
    let _ ← populateInitMatsProg ⟨d, pr.D, 0, pr.q, ab.M_tot, ab.d4, pr.N, pr.s,
      ab.coeffBase, ab.lenBase, ab.offBase, ab.bufBase, ab.uAccBase, ab.b⟩
    pure ⟨n, d, pr.D, pr.q, ab.M_tot, ab.d4, pr.N, pr.s,
      ab.lenBase, ab.offBase, ab.bufBase, ab.b, pr.S_param, pr.thresh2, ab.metaBase⟩
  | true, inp => do
    let n := Prod.fst inp
    let d := Prod.fst (Prod.snd inp)
    let pr ← computePolyParamsProg K_q K_s K_b tNum tDen true inp
    let ab ← allocPolyBufsProg (d, pr)
    let _ ← populateInitMatsProg ⟨d, pr.D, 1, pr.q, ab.M_tot, ab.d4, pr.N, pr.s,
      ab.coeffBase, ab.lenBase, ab.offBase, ab.bufBase, ab.uAccBase, ab.b⟩
    pure ⟨n, d, pr.D, pr.q, ab.M_tot, ab.d4, pr.N, pr.s,
      ab.lenBase, ab.offBase, ab.bufBase, ab.b, pr.S_param, pr.thresh2, ab.metaBase⟩

/-- Safety predicate for `initPolyProg`. -/
abbrev InitPolySafe (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) (w : ℕ)
    (inp : ℕ × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let d := Prod.fst (Prod.snd inp)
  let pr := (Memory.spec 0).clientResult s
    (computePolyParamsProg K_q K_s K_b tNum tDen isCP inp)
  let s1 := (Memory.spec 0).clientState s
    (computePolyParamsProg K_q K_s K_b tNum tDen isCP inp)
  let ab := (Memory.spec 0).clientResult s1 (allocPolyBufsProg (d, pr))
  let s2 := (Memory.spec 0).clientState s1 (allocPolyBufsProg (d, pr))
  Fits w 1 ∧
  PolyParamsSafe K_q K_s K_b tNum tDen isCP w inp s ∧
  AllocPolyBufsSafe w (d, pr) s1 ∧
  PopInitMatsSafe w ⟨d, pr.D, if isCP then 1 else 0, pr.q, ab.M_tot, ab.d4, pr.N, pr.s,
    ab.coeffBase, ab.lenBase, ab.offBase, ab.bufBase, ab.uAccBase, ab.b⟩ s2

/-- Work function for `initPolyProg`. -/
def initPolyWork (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool)
    (inp : ℕ × (ℕ × ℕ)) (s : Memory.State) : ℕ :=
  let d := Prod.fst (Prod.snd inp)
  let pr := (Memory.spec 0).clientResult s
    (computePolyParamsProg K_q K_s K_b tNum tDen isCP inp)
  let s1 := (Memory.spec 0).clientState s
    (computePolyParamsProg K_q K_s K_b tNum tDen isCP inp)
  let ab := (Memory.spec 0).clientResult s1 (allocPolyBufsProg (d, pr))
  let s2 := (Memory.spec 0).clientState s1 (allocPolyBufsProg (d, pr))
  polyParamsWork K_q K_s K_b inp s + allocPolyBufsWork (d, pr) s1 +
    popInitMatsWork ⟨d, pr.D, if isCP then 1 else 0, pr.q, ab.M_tot, ab.d4, pr.N, pr.s,
      ab.coeffBase, ab.lenBase, ab.offBase, ab.bufBase, ab.uAccBase, ab.b⟩ s2

theorem initPolyProg_realizes (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) :
    Realizes .exact (initPolyProg K_q K_s K_b tNum tDen isCP)
      (appendWords wordWords (appendWords wordWords wordWords)) encLoopState
      (InitPolySafe K_q K_s K_b tNum tDen isCP) (initPolyWork K_q K_s K_b tNum tDen isCP) := by
  cases isCP
  · unfold initPolyProg
    realize [computePolyParamsProg_realizes K_q K_s K_b tNum tDen false,
      allocPolyBufsProg_realizes, populateInitMatsProg_realizes]
    all_goals first
      | exact h.2.1
      | exact h.2.2.1
      | exact h.2.2.2
      | (simp only [initPolyWork, Bool.false_eq_true, ↓reduceIte, Prod.mk.eta]; omega)
  · unfold initPolyProg
    realize [computePolyParamsProg_realizes K_q K_s K_b tNum tDen true,
      allocPolyBufsProg_realizes, populateInitMatsProg_realizes]
    all_goals first
      | exact h.1
      | exact h.2.1
      | exact h.2.2.1
      | exact h.2.2.2
      | (simp only [initPolyWork, ↓reduceIte, Prod.mk.eta]; omega)

/-- Expected 15-word `LoopState` produced by `initPolyProg` starting from `fr₀`. -/
def expectedLoopState (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) (n d sX fr₀ : ℕ) : LoopState :=
  let ep := expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX
  let metaBase := fr₀
  let coeffBase := metaBase + 8
  let lenBase := coeffBase + (ep.q + 1)
  let offBase := lenBase + (ep.q + 1)
  let M_tot := pascalTotalLen ep.D ep.q
  let bufBase := offBase + (ep.q + 1)
  let uAccBase := bufBase + (ep.q + 1) * M_tot
  let b := uAccBase + M_tot
  let d4 := 4 ^ Nat.clog 4 M_tot
  ⟨n, d, ep.D, ep.q, M_tot, d4, ep.N, ep.s, lenBase, offBase, bufBase, b,
    ep.S_param, ep.thresh2, metaBase⟩

/-- Field equations for `expectedLoopState`. -/
theorem expectedLoopState_fields (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) (n d sX fr₀ : ℕ) :
    let ep := expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX
    let st := expectedLoopState K_q K_s K_b tNum tDen isCP n d sX fr₀
    st.n = n ∧ st.d = d ∧ st.D = ep.D ∧ st.q = ep.q ∧
    st.M_tot = pascalTotalLen ep.D ep.q ∧ st.d4 = 4 ^ Nat.clog 4 st.M_tot ∧
    st.N = ep.N ∧ st.s = ep.s ∧ st.metaBase = fr₀ ∧
    st.lenBase = fr₀ + 8 + (ep.q + 1) ∧
    st.offBase = st.lenBase + (ep.q + 1) ∧
    st.bufBase = st.offBase + (ep.q + 1) ∧
    st.b = st.bufBase + (ep.q + 1) * st.M_tot + st.M_tot ∧
    st.S_param = ep.S_param ∧ st.thresh2 = ep.thresh2 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `expectedLoopState.N` equals `n / expectedLoopState.s`. -/
theorem expectedLoopState_N_eq (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) (n d sX fr₀ : ℕ) :
    (expectedLoopState K_q K_s K_b tNum tDen isCP n d sX fr₀).N =
      n / (expectedLoopState K_q K_s K_b tNum tDen isCP n d sX fr₀).s := by
  change (expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX).N =
    n / (expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX).s
  rw [expectedPolyParams_N, expectedPolyParams_s]

/-- `expectedLoopState.N * expectedLoopState.s ≤ n`. -/
theorem expectedLoopState_N_mul_s_le (K_q K_s K_b tNum tDen : ℕ) (isCP : Bool) (n d sX fr₀ : ℕ) :
    (expectedLoopState K_q K_s K_b tNum tDen isCP n d sX fr₀).N *
      (expectedLoopState K_q K_s K_b tNum tDen isCP n d sX fr₀).s ≤ n := by
  rw [expectedLoopState_N_eq]; exact Nat.div_mul_le_self n _

/-- Standalone specification of `allocPolyBufsProg`, factored out to keep `initPolyProg_spec`
fast. -/
private theorem allocPolyBufsProg_spec {w d : ℕ} (ep : PolyRunParams) (s₀ : Memory.State)
    (hfit :
      let M_tot := pascalTotalLen ep.D ep.q
      let m := Nat.clog 4 M_tot
      let d4 := 4 ^ m
      let b := s₀.frontier + 8 + 3 * (ep.q + 1) + (ep.q + 1) * M_tot + M_tot
      let B := 2 * ep.aNat * ep.q + ep.bNat + 1
      Fits w (b + (5 + 2 * (ep.N * d4) + 2 * (ep.N * ep.N)) + 4 * B ^ (ep.q + 1) +
        10 * m + 4 * d4 + ep.N + ep.D + d + ep.budget + 4 * ep.q + 64)) :
    let metaBase := s₀.frontier
    let coeffBase := metaBase + 8
    let lenBase := coeffBase + (ep.q + 1)
    let offBase := lenBase + (ep.q + 1)
    let bufBase := offBase + (ep.q + 1)
    let M_tot := pascalTotalLen ep.D ep.q
    let uAccBase := bufBase + (ep.q + 1) * M_tot
    let b := uAccBase + M_tot
    let m := Nat.clog 4 M_tot
    let d4 := 4 ^ m
    let abExp : AllBufsInfo :=
      ⟨metaBase, coeffBase, lenBase, offBase, M_tot, bufBase, uAccBase, m, d4, b⟩
    AllocPolyBufsSafe w (d, ep) s₀ ∧
    (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (allocPolyBufsProg (d, ep))) ∧
    memoryCost (allocPolyBufsProg (d, ep)) s₀ ≤
      14 + 3 + ((ep.q + 1) + ep.q * (3 * ep.q + 2) + 1) +
        ((ep.q + 1) + 1 + ep.D * (3 * ep.q) + 2 * (ep.q + 1)) ∧
    allocPolyBufsWork (d, ep) s₀ =
      (ep.q + 1 + ep.q * (ep.q + 1)) + ((ep.q + 1) + ep.D * (ep.q + 1) + (ep.q + 1)) + M_tot ∧
    (Memory.spec 0).clientResult s₀ (allocPolyBufsProg (d, ep)) = abExp ∧
    let s4 := (Memory.spec 0).clientState s₀ (allocPolyBufsProg (d, ep))
    s4.frontier = b + (5 + 2 * (ep.N * d4) + 2 * (ep.N * ep.N)) ∧
    (∀ a < metaBase, s4.mem a = s₀.mem a) ∧
    s4.mem metaBase = 0 ∧ s4.mem (metaBase + 1) = d + 1 ∧ s4.mem (metaBase + 4) = ep.budget ∧
    (∀ t ≤ ep.q, s4.mem (coeffBase + t) =
      Signed.encode (newtonCoeff (ep.aNat : ℤ) (ep.bNat : ℤ) ep.q t)) ∧
    (∀ t ≤ ep.q, s4.mem (lenBase + t) = ep.D.choose t) ∧
    (∀ t ≤ ep.q, s4.mem (offBase + t) = pascalPrefixLen ep.D t) ∧
    s4.mem b = 4 + 2 * (ep.N * d4) + 2 * (ep.N * ep.N) ∧
    s4.mem (b + 1) = 10 * m ∧ s4.mem (b + 2) = m ∧ s4.mem (b + 3) = ep.N ∧
    s4.mem (b + 4) = ep.N * ep.N := by
  intro metaBase coeffBase lenBase offBase bufBase M_tot uAccBase b m d4 abExp
  set B := 2 * ep.aNat * ep.q + ep.bNat + 1
  change Fits w ((s₀.frontier + 8 + 3 * (ep.q + 1) + (ep.q + 1) * M_tot + M_tot) +
    (5 + 2 * (ep.N * d4) + 2 * (ep.N * ep.N)) + 4 * B ^ (ep.q + 1) +
    10 * m + 4 * d4 + ep.N + ep.D + d + ep.budget + 4 * ep.q + 64) at hfit
  have hb_sum : b = s₀.frontier + 8 + 3 * (ep.q + 1) + (ep.q + 1) * M_tot + M_tot := by
    dsimp only [b, uAccBase, bufBase, offBase, lenBase, coeffBase, metaBase]; omega
  have ham := allocMetaProg_spec (w := w) (d := d) (budget := ep.budget) s₀
    (hfit.of_le (by omega))
  let s2 := (Memory.spec 0).clientState s₀ (allocMetaProg (d, ep.budget))
  have hs2_fr : s2.frontier = coeffBase := ham.2.2.2.2.1
  have hat := allocTablesProg_spec (w := w) (D := ep.D) (q := ep.q) (aNat := ep.aNat)
    (bNat := ep.bNat) s2 (hfit.of_le (by
      rw [hs2_fr]
      change coeffBase + 3 * (ep.q + 1) + 4 * B ^ (ep.q + 1) + M_tot + ep.D + 24 ≤ _
      have hM_le : M_tot ≤ b := by omega
      dsimp only [coeffBase, metaBase]; omega))
  let s3 := (Memory.spec 0).clientState s2 (allocTablesProg ((ep.D, ep.q), (ep.aNat, ep.bNat)))
  have hs3_fr : s3.frontier = bufBase := by
    have := hat.2.2.2.2.1; rw [hs2_fr] at this; exact this
  have hamb := allocMatBufProg_spec (w := w) (N := ep.N) (q := ep.q) (M_tot := M_tot) s3
    (hfit.of_le (by
      rw [hs3_fr]
      have hmul : (ep.q + 2) * M_tot = (ep.q + 1) * M_tot + M_tot := by ring
      change bufBase + (ep.q + 2) * M_tot + (5 + 2 * (ep.N * d4) + 2 * (ep.N * ep.N)) +
        10 * m + 4 * d4 + ep.N + ep.q + 16 ≤ _
      have hbuf : bufBase + (ep.q + 2) * M_tot = b := by
        dsimp only [b, uAccBase]; omega
      omega))
  let s4 := (Memory.spec 0).clientState s3 (allocMatBufProg (ep.N, (ep.q, M_tot)))
  have hs4_fr : s4.frontier = b + (5 + 2 * (ep.N * d4) + 2 * (ep.N * ep.N)) := by
    have := hamb.2.2.2.2.1; rw [hs3_fr] at this; exact this
  have hs4_lt_buf : ∀ a < bufBase, s4.mem a = s3.mem a := fun a ha =>
    hamb.2.2.2.2.2.1 a (by rw [hs3_fr]; exact ha)
  have hs4_lt_coeff : ∀ a < coeffBase, s4.mem a = s2.mem a := fun a ha => by
    rw [hs4_lt_buf a (by dsimp only [bufBase, offBase, lenBase]; omega),
      hat.2.2.2.2.2.1 a (by rw [hs2_fr]; exact ha)]
  have hs4_lt_meta : ∀ a < metaBase, s4.mem a = s₀.mem a := fun a ha => by
    rw [hs4_lt_coeff a (by dsimp only [coeffBase]; omega), ham.2.2.2.2.2.2.2.2.2.2 a ha]
  have hab_eq : allocPolyBufsProg (d, ep) =
      (allocMetaProg (d, ep.budget) >>= fun mb =>
        allocTablesProg ((ep.D, ep.q), (ep.aNat, ep.bNat)) >>= fun ti =>
        allocMatBufProg (ep.N, (ep.q, ti.M_tot)) >>= fun mbi =>
        pure (AllBufsInfo.mk mb ti.coeffBase ti.lenBase ti.offBase ti.M_tot
          mbi.bufBase mbi.uAccBase mbi.m mbi.d4 mbi.b)) := rfl
  have hab_st : (Memory.spec 0).clientState s₀ (allocPolyBufsProg (d, ep)) = s4 := by
    rw [hab_eq, StateTransitionSpec.clientState_bind, ham.2.2.2.1]
    change (Memory.spec 0).clientState s2 _ = _
    rw [StateTransitionSpec.clientState_bind, hat.2.2.2.1, hs2_fr]
    change (Memory.spec 0).clientState s3
      (allocMatBufProg (ep.N, (ep.q, M_tot)) >>= fun mbi =>
        pure (AllBufsInfo.mk metaBase coeffBase lenBase offBase M_tot
          mbi.bufBase mbi.uAccBase mbi.m mbi.d4 mbi.b)) = _
    rw [StateTransitionSpec.clientState_bind, hamb.2.2.2.1, hs3_fr,
      StateTransitionSpec.clientState_pure]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [AllocPolyBufsSafe]
    change AllocMetaSafe w (d, ep.budget) s₀ ∧
      AllocTablesSafe w ((ep.D, ep.q), (ep.aNat, ep.bNat)) s2 ∧
      AllocMatBufSafe w (ep.N, (ep.q,
        ((Memory.spec 0).clientResult s2
          (allocTablesProg ((ep.D, ep.q), (ep.aNat, ep.bNat)))).M_tot)) s3
    rw [hat.2.2.2.1]; exact ⟨ham.1, hat.1, hamb.1⟩
  · rw [hab_eq]
    refine validHistory_bind_step ham.2.1 ?_
    rw [clientState_width, clientResult_width, ham.2.2.2.1]
    change (Memory.spec w).ValidHistory s2 _
    refine validHistory_bind_step hat.2.1 ?_
    rw [clientState_width, clientResult_width, hat.2.2.2.1, hs2_fr]
    change (Memory.spec w).ValidHistory s3 _
    exact validHistory_bind_step hamb.2.1 (validHistory_pure w _ _)
  · rw [hab_eq, memoryCost_bind', ham.2.2.1, clientState_width 0, ham.2.2.2.1]
    change 6 + memoryCost _ s2 ≤ _
    rw [memoryCost_bind', clientState_width 0, hat.2.2.2.1, hs2_fr]
    change 6 + (memoryCost (allocTablesProg ((ep.D, ep.q), (ep.aNat, ep.bNat))) s2 +
      memoryCost (allocMatBufProg (ep.N, (ep.q, M_tot)) >>= fun mbi =>
        pure (AllBufsInfo.mk metaBase coeffBase lenBase offBase M_tot
          mbi.bufBase mbi.uAccBase mbi.m mbi.d4 mbi.b)) s3) ≤ _
    rw [memoryCost_bind', hamb.2.2.1, memoryCost_pure, Nat.add_zero]
    have h1 := hat.2.2.1; omega
  · dsimp only [allocPolyBufsWork]
    change (ep.q + 1 + ep.q * (ep.q + 1)) + ((ep.q + 1) + ep.D * (ep.q + 1) + (ep.q + 1)) +
      ((Memory.spec 0).clientResult s2
        (allocTablesProg ((ep.D, ep.q), (ep.aNat, ep.bNat)))).M_tot = _
    rw [hat.2.2.2.1]
  · rw [hab_eq, StateTransitionSpec.clientResult_bind, ham.2.2.2.1]
    change (Memory.spec 0).clientResult s2 _ = _
    rw [StateTransitionSpec.clientResult_bind, hat.2.2.2.1, hs2_fr]
    change (Memory.spec 0).clientResult s3
      (allocMatBufProg (ep.N, (ep.q, M_tot)) >>= fun mbi =>
        pure (AllBufsInfo.mk metaBase coeffBase lenBase offBase M_tot
          mbi.bufBase mbi.uAccBase mbi.m mbi.d4 mbi.b)) = _
    rw [StateTransitionSpec.clientResult_bind, hamb.2.2.2.1, hs3_fr,
      StateTransitionSpec.clientResult_pure]
  · rw [hab_st]; exact hs4_fr
  · intro a ha; rw [hab_st]; exact hs4_lt_meta a ha
  · rw [hab_st, hs4_lt_coeff _ (by dsimp only [coeffBase]; omega)]; exact ham.2.2.2.2.2.1
  · rw [hab_st, hs4_lt_coeff _ (by dsimp only [coeffBase]; omega)]; exact ham.2.2.2.2.2.2.1
  · rw [hab_st, hs4_lt_coeff _ (by dsimp only [coeffBase]; omega)]; exact ham.2.2.2.2.2.2.2.2.2.1
  · intro t ht
    rw [hab_st, hs4_lt_buf _ (by dsimp only [bufBase, offBase, lenBase]; omega)]
    have h := hat.2.2.2.2.2.2.1 t ht; rw [hs2_fr] at h; exact h
  · intro t ht
    rw [hab_st, hs4_lt_buf _ (by dsimp only [bufBase, offBase, lenBase]; omega)]
    have h := hat.2.2.2.2.2.2.2.1 t ht; rw [hs2_fr] at h; exact h
  · intro t ht
    rw [hab_st, hs4_lt_buf _ (by dsimp only [bufBase, offBase, lenBase]; omega)]
    have h := hat.2.2.2.2.2.2.2.2 t ht; rw [hs2_fr] at h; exact h
  · rw [hab_st]; have h := hamb.2.2.2.2.2.2.1; rw [hs3_fr] at h; exact h
  · rw [hab_st]; have h := hamb.2.2.2.2.2.2.2.1; rw [hs3_fr] at h; exact h
  · rw [hab_st]; have h := hamb.2.2.2.2.2.2.2.2.1; rw [hs3_fr] at h; exact h
  · rw [hab_st]; have h := hamb.2.2.2.2.2.2.2.2.2.1; rw [hs3_fr] at h; exact h
  · rw [hab_st]; have h := hamb.2.2.2.2.2.2.2.2.2.2; rw [hs3_fr] at h; exact h

/-- Exact specification of `initPolyProg`. -/
theorem initPolyProg_spec {w K_q K_s K_b tNum tDen n d sX : ℕ} (isCP : Bool)
    (X Y : Fin n → Fin d → Bool) (s₀ : Memory.State)
    (hKq : 0 < K_q) (hKs : 0 < K_s) (hKb : 0 < K_b) (htDen : 0 < tDen)
    (hfr0 : s₀.frontier = 3 + 2 * (n * d))
    (hX_mem : ∀ (i : Fin n) (k : Fin d), s₀.mem (3 + i.val * d + k.val) = if X i k then 1 else 0)
    (hfit :
      let ep := expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX
      let st := expectedLoopState K_q K_s K_b tNum tDen isCP n d sX s₀.frontier
      let B := 2 * ep.aNat * ep.q + ep.bNat + 1
      Fits w (2 * st.b + (5 + 2 * (st.N * st.d4) + 2 * (st.N * st.N)) +
        16 * (st.s + 1) * B ^ (st.q + 1) + 10 * Nat.clog 4 st.M_tot + 4 * st.d4 +
        2 * sX * sX + 2 * sX + 2 * (n * n * d) + n * n + 2 * (tNum * d) + tNum + tDen +
        4 * n + 4 * d + 4 * st.N + 4 * st.q + K_q + K_s + K_b + 64)) :
    let ep := expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX
    let st := expectedLoopState K_q K_s K_b tNum tDen isCP n d sX s₀.frontier
    let m := Nat.clog 4 st.M_tot
    let modeX := if isCP then 1 else 0
    let grp : Fin st.N → Fin st.s → Fin (if modeX = 0 then d else d + d) → Bool := fun i l =>
      modeVec modeX (X ⟨i.val * st.s + l.val, by
        have hNs : st.N * st.s ≤ n :=
          expectedLoopState_N_mul_s_le K_q K_s K_b tNum tDen isCP n d sX s₀.frontier
        have h1 : (i.val + 1) * st.s ≤ st.N * st.s := Nat.mul_le_mul_right st.s i.isLt
        rw [Nat.add_one_mul] at h1; omega⟩)
    InitPolySafe K_q K_s K_b tNum tDen isCP w (n, (d, sX)) s₀ ∧
    (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀
        (initPolyProg K_q K_s K_b tNum tDen isCP (n, (d, sX)))) ∧
    memoryCost (initPolyProg K_q K_s K_b tNum tDen isCP (n, (d, sX))) s₀ ≤
      32 + 4 * (st.q + 1) ^ 2 + 4 * st.D * (st.q + 1) + 2 * st.N ^ 2 +
        st.N * (st.M_tot + st.s * ((st.q + 1) + 2 + st.D * (1 + st.q * (2 * st.M_tot + 3)) +
          (st.q + 1) * (2 + 3 * st.M_tot)) + st.d4 + (st.q + 1) * (3 + 2 * st.M_tot)) ∧
    initPolyWork K_q K_s K_b tNum tDen isCP (n, (d, sX)) s₀ ≤
      3 * n + 4 * (st.q + 1) ^ 2 + st.D * (st.q + 1) + st.M_tot + st.N * (st.N + 1) +
        st.N * (st.M_tot + st.s * ((st.q + 1) + st.D * (st.q * (st.M_tot + 1) + 1) +
          (st.q + 1) * (st.M_tot + 1) + 1) + st.d4 + (st.q + 1) * (st.M_tot + 1) + 1) ∧
    (Memory.spec 0).clientResult s₀
      (initPolyProg K_q K_s K_b tNum tDen isCP (n, (d, sX))) = st ∧
    let s' := (Memory.spec 0).clientState s₀
      (initPolyProg K_q K_s K_b tNum tDen isCP (n, (d, sX)))
    s'.frontier = st.b + QueriedProduct.inputEnd m st.N (st.N ^ 2) ∧
    (∀ a < 3 + 2 * (n * d), s'.mem a = s₀.mem a) ∧
    BestInv isCP X Y st.metaBase (fun _ _ => False) s'.mem ∧
    s'.mem (st.metaBase + 4) = ep.budget ∧
    (∀ t ≤ st.q, s'.mem (st.offBase + t) = pascalPrefixLen st.D t) ∧
    s'.mem st.b = 4 + 2 * (st.N * D m) + 2 * st.N ^ 2 ∧
    s'.mem (st.b + 1) = 10 * m ∧ s'.mem (st.b + 2) = m ∧ s'.mem (st.b + 3) = st.N ∧
    s'.mem (st.b + 4) = st.N ^ 2 ∧
    (∀ (i : Fin st.N) (c : Fin (D m)),
      s'.mem (st.b + 5 + i.val * D m + c.val) =
        Signed.encode (padInnerLeft (D' := D m)
          (pascalLeftMat (ep.aNat : ℤ) (ep.bNat : ℤ) st.q grp) i c)) ∧
    (∀ (i j : Fin st.N),
      s'.mem (st.b + 5 + 2 * (st.N * D m) + 2 * (i.val * st.N + j.val)) = i.val ∧
      s'.mem (st.b + 5 + 2 * (st.N * D m) + 2 * (i.val * st.N + j.val) + 1) = j.val) := by
  intro ep st m modeX grp
  set B := 2 * ep.aNat * ep.q + ep.bNat + 1
  change Fits w (2 * st.b + (5 + 2 * (st.N * st.d4) + 2 * (st.N * st.N)) +
    16 * (st.s + 1) * B ^ (st.q + 1) + 10 * m + 4 * st.d4 +
    2 * sX * sX + 2 * sX + 2 * (n * n * d) + n * n + 2 * (tNum * d) + tNum + tDen +
    4 * n + 4 * d + 4 * st.N + 4 * st.q + K_q + K_s + K_b + 64) at hfit
  have hD_mode : ep.D = (if modeX = 0 then d else d + d) := by
    rw [expectedPolyParams_D]; cases isCP <;> simp [modeX]
  have hB1 : 1 ≤ B := by omega
  have hBq_le : B ^ ep.q ≤ B ^ (ep.q + 1) := Nat.pow_le_pow_right hB1 (Nat.le_succ _)
  have hq_eq : st.q = ep.q := rfl
  have hs_eq : st.s = ep.s := rfl
  have hN_eq : st.N = ep.N := rfl
  have hD_eq : st.D = ep.D := rfl
  have hM_eq : st.M_tot = pascalTotalLen ep.D ep.q := rfl
  have hd4_eq : st.d4 = 4 ^ m := rfl
  have hDm_eq : D m = st.d4 := rfl
  have hmb_eq : st.metaBase = s₀.frontier := rfl
  set coeffBase := st.metaBase + 8
  have hlen_eq : st.lenBase = coeffBase + (st.q + 1) := rfl
  have hoff_eq : st.offBase = st.lenBase + (st.q + 1) := rfl
  have hbuf_eq : st.bufBase = st.offBase + (st.q + 1) := rfl
  set uAccBase := st.bufBase + (st.q + 1) * st.M_tot
  have hb_eq : st.b = uAccBase + st.M_tot := rfl
  have hNs : st.N * st.s ≤ n :=
    expectedLoopState_N_mul_s_le K_q K_s K_b tNum tDen isCP n d sX s₀.frontier
  have hN_le : st.N ≤ n := by
    rw [expectedLoopState_N_eq]; exact Nat.div_le_self _ _
  have hNsq : st.N * st.N = st.N ^ 2 := (sq st.N).symm
  have hbud_le : ep.budget ≤ n * n + 1 := by
    rw [expectedPolyParams_budget]
    have hN' : n / 2 ^ (Nat.log 2 n / K_s) ≤ n := Nat.div_le_self _ _
    have h1 : (n / 2 ^ (Nat.log 2 n / K_s)) * n ≤ n * n := Nat.mul_le_mul_right n hN'
    have h2 : ((n / 2 ^ (Nat.log 2 n / K_s)) * n) / 2 ^ (Nat.log 2 n / K_b) ≤
        (n / 2 ^ (Nat.log 2 n / K_s)) * n := Nat.div_le_self _ _
    omega
  have hsBq_le : st.s * B ^ st.q ≤ (st.s + 1) * B ^ (st.q + 1) := by
    calc st.s * B ^ st.q ≤ (st.s + 1) * B ^ st.q := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ (st.s + 1) * B ^ (st.q + 1) := Nat.mul_le_mul_left _ hBq_le
  have hBq_le_prod : B ^ st.q ≤ (st.s + 1) * B ^ (st.q + 1) := by
    have h1 : 1 * B ^ st.q ≤ (st.s + 1) * B ^ (st.q + 1) :=
      Nat.mul_le_mul (Nat.succ_pos st.s) hBq_le
    simpa using h1
  have hBq1_le_prod : B ^ (st.q + 1) ≤ (st.s + 1) * B ^ (st.q + 1) := by
    have h1 : 1 * B ^ (st.q + 1) ≤ (st.s + 1) * B ^ (st.q + 1) :=
      Nat.mul_le_mul_right _ (Nat.succ_pos st.s)
    simpa using h1
  have hs_le_prod : st.s ≤ (st.s + 1) * B ^ (st.q + 1) := by
    have h1 : 1 ≤ B ^ (st.q + 1) := Nat.one_le_pow _ _ hB1
    have h2 : st.s * 1 ≤ (st.s + 1) * B ^ (st.q + 1) := Nat.mul_le_mul (Nat.le_succ _) h1
    simpa using h2
  have h1M_le : st.M_tot ≤ st.b := by omega
  have hD_le_2d : st.D ≤ 2 * d := by
    rw [hD_eq, expectedPolyParams_D]; split_ifs <;> omega
  have hM_st : st.M_tot = pascalTotalLen st.D st.q := rfl
  have hD_st : st.D = (if modeX = 0 then d else d + d) := hD_eq.trans hD_mode
  have h16 : 16 * (st.s + 1) * B ^ (st.q + 1) = 16 * ((st.s + 1) * B ^ (st.q + 1)) :=
    Nat.mul_assoc _ _ _
  -- Step 1: computePolyParamsProg
  have hpp := computePolyParamsProg_spec (w := w) (K_q := K_q) (K_s := K_s) (K_b := K_b)
    (tNum := tNum) (tDen := tDen) (n := n) (d := d) (sX := sX) isCP s₀ hKq hKs hKb htDen
    (hfit.of_le (by
      change ep.N * ep.N + ep.s * B ^ ep.q + 2 * B ^ ep.q + 2 * sX * sX + 2 * sX +
        2 * (n * n * d) + n * n + 2 * (tNum * d) + tNum + tDen +
        4 * n + 4 * d + 4 * ep.q + K_q + K_s + K_b + 32 ≤ _
      rw [← hN_eq, ← hs_eq, ← hq_eq, h16]
      omega))
  -- Step 2: allocPolyBufsProg (via factored `allocPolyBufsProg_spec`)
  have hab := allocPolyBufsProg_spec (w := w) (d := d) ep s₀ (hfit.of_le (by
    have hb_sum : st.b = s₀.frontier + 8 + 3 * (st.q + 1) + (st.q + 1) * st.M_tot + st.M_tot := by
      omega
    change (s₀.frontier + 8 + 3 * (st.q + 1) + (st.q + 1) * st.M_tot + st.M_tot) +
      (5 + 2 * (st.N * st.d4) + 2 * (st.N * st.N)) + 4 * B ^ (st.q + 1) +
      10 * m + 4 * st.d4 + st.N + st.D + d + ep.budget + 4 * st.q + 64 ≤ _
    rw [h16]; omega))
  dsimp only at hab
  let s4 := (Memory.spec 0).clientState s₀ (allocPolyBufsProg (d, ep))
  have hs4_fr : s4.frontier = st.b + (5 + 2 * (st.N * st.d4) + 2 * (st.N * st.N)) :=
    hab.2.2.2.2.2.1
  let abExp : AllBufsInfo :=
    ⟨st.metaBase, coeffBase, st.lenBase, st.offBase, st.M_tot, st.bufBase, uAccBase, m, st.d4, st.b⟩
  have hab_safe : AllocPolyBufsSafe w (d, ep) s₀ := hab.1
  have hab_vh : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (allocPolyBufsProg (d, ep))) := hab.2.1
  have hab_mc : memoryCost (allocPolyBufsProg (d, ep)) s₀ ≤
      14 + 3 + ((st.q + 1) + st.q * (3 * st.q + 2) + 1) +
        ((st.q + 1) + 1 + st.D * (3 * st.q) + 2 * (st.q + 1)) := hab.2.2.1
  have hab_wk : allocPolyBufsWork (d, ep) s₀ =
      (st.q + 1 + st.q * (st.q + 1)) + ((st.q + 1) + st.D * (st.q + 1) + (st.q + 1)) + st.M_tot :=
    hab.2.2.2.1
  have hab_res : (Memory.spec 0).clientResult s₀ (allocPolyBufsProg (d, ep)) = abExp :=
    hab.2.2.2.2.1
  have hab_st : (Memory.spec 0).clientState s₀ (allocPolyBufsProg (d, ep)) = s4 := rfl
  -- Step 3: populateInitMatsProg
  have hM_le_d4 : st.M_tot ≤ st.d4 := Nat.le_pow_clog (by decide) st.M_tot
  have hcf_abs : ∀ t ≤ st.q, (newtonCoeff (ep.aNat : ℤ) (ep.bNat : ℤ) st.q t).natAbs ≤
    B ^ st.q := by
    intro t _
    have h1 := abs_newtonCoeff_le (ep.aNat : ℤ) (ep.bNat : ℤ) st.q t
    have h2 : (2 * |(ep.aNat : ℤ)| * (st.q : ℤ) + |(ep.bNat : ℤ)|) ^ st.q ≤ (B : ℤ) ^ st.q := by
      gcongr
      rw [abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast (by rw [hq_eq]; omega : 2 * ep.aNat * st.q + ep.bNat ≤ B)
    have h3 : |newtonCoeff (ep.aNat : ℤ) (ep.bNat : ℤ) st.q t| ≤ (B : ℤ) ^ st.q := h1.trans h2
    rw [← Int.natCast_natAbs, ← Nat.cast_pow] at h3
    exact Int.ofNat_le.mp h3
  have hfit_fq : Fits w (st.b + 5 + 2 * (st.N * st.d4) + 2 * st.N ^ 2 + st.N + 2) :=
    hfit.of_le (by rw [← hNsq]; omega)
  have hfit_pop1 : Fits w 5 := hfit.of_le (by omega)
  have hfit_pop2 : Fits w (st.b + 5 + 2 * (st.N * st.d4)) := hfit.of_le (by omega)
  have hfx := fillXMatProg_spec (w := w) (n := n) (d := d) (modeX := modeX) (q := st.q)
    (d4 := st.d4) (N := st.N) (s := st.s) (coeffBase := coeffBase) (lenBase := st.lenBase)
    (offBase := st.offBase) (bufBase := st.bufBase) (uAccBase := uAccBase) (xBase := st.b + 5)
    (cBound := B ^ st.q) (ep.aNat : ℤ) (ep.bNat : ℤ) X s4
    (by dsimp only [modeX]; split_ifs <;> omega)
    (by rw [← hD_st, ← hM_st]; exact hM_le_d4)
    hNs (by omega) (by omega) (by omega) (by omega)
    (by rw [← hD_st, ← hM_st])
    (by rw [← hD_st, ← hM_st]; omega)
    (by rw [hs4_fr]; omega)
    (fun i k => by
      have hi_mul : (i.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d i.isLt
      rw [Nat.add_one_mul] at hi_mul
      rw [hab.2.2.2.2.2.2.1 _ (by omega)]; exact hX_mem i k)
    hab.2.2.2.2.2.2.2.2.2.2.1
    hcf_abs
    (fun t ht => by rw [← hD_st]; exact hab.2.2.2.2.2.2.2.2.2.2.2.1 t ht)
    (fun t ht => by rw [← hD_st]; exact hab.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht)
    (hfit.of_le (by
      rw [← hD_st, ← hM_st, h16]
      have hnd_qM : (st.q + 1) * st.M_tot + n * d ≤ st.b := by omega
      have hsum_le : st.s * B ^ st.q + B ^ st.q ≤ (st.s + 1) * B ^ (st.q + 1) := by
        calc st.s * B ^ st.q + B ^ st.q = (st.s + 1) * B ^ st.q := by ring
          _ ≤ (st.s + 1) * B ^ (st.q + 1) := Nat.mul_le_mul_left _ hBq_le
      have h8 : 8 * (B ^ st.q * st.s + B ^ st.q + st.s + 2) ≤
          16 * ((st.s + 1) * B ^ (st.q + 1)) + 16 := by
        have hm : B ^ st.q * st.s = st.s * B ^ st.q := Nat.mul_comm _ _
        rw [hm]; omega
      omega))
  dsimp only at hfx
  let fxEnv : FillXMatEnv := ⟨d, st.D, modeX, st.q, st.M_tot, st.d4, st.N, st.s,
    coeffBase, st.lenBase, st.offBase, st.bufBase, uAccBase, st.b + 5⟩
  have hfxEnv_eq : fxEnv = ⟨d, if modeX = 0 then d else d + d, modeX, st.q,
      pascalTotalLen (if modeX = 0 then d else d + d) st.q, st.d4, st.N, st.s,
      coeffBase, st.lenBase, st.offBase, st.bufBase, uAccBase, st.b + 5⟩ := by
    dsimp only [fxEnv]; rw [hM_st, hD_st]
  rw [← hfxEnv_eq] at hfx
  let s5 := (Memory.spec 0).clientState s4 (fillXMatProg fxEnv)
  have hs5_fr : s5.frontier = st.b + (5 + 2 * (st.N * st.d4) + 2 * (st.N * st.N)) :=
    hfx.2.2.2.2.1.trans hs4_fr
  have hfq := fillQueriesProg_spec (w := w) st.N (st.b + 5 + 2 * (st.N * st.d4)) s5
    (by rw [hs5_fr, ← hNsq]; linarith only) hfit_fq
  let popEnv : PopInitMatsEnv := ⟨d, st.D, modeX, st.q, st.M_tot, st.d4, st.N, st.s,
    coeffBase, st.lenBase, st.offBase, st.bufBase, uAccBase, st.b⟩
  have hpop_eq : populateInitMatsProg popEnv =
      (fillXMatProg fxEnv >>= fun _ =>
        fillQueriesProg (st.N, st.b + 5 + 2 * (st.N * st.d4)) >>= fun _ => pure 0) := rfl
  have hpop_safe : PopInitMatsSafe w popEnv s4 := by
    dsimp only [PopInitMatsSafe, popEnv]
    exact ⟨hfit_pop1, hfit_pop2, hfx.1, hfq.1⟩
  have hpop_vh : (Memory.spec w).ValidHistory s4
      ((Memory.spec w).clientHistory s4 (populateInitMatsProg popEnv)) := by
    rw [hpop_eq]
    refine validHistory_bind_step hfx.2.1 ?_
    rw [clientState_width]
    exact validHistory_bind_step hfq.2.1 (validHistory_pure w _ _)
  have hpop_mc : memoryCost (populateInitMatsProg popEnv) s4 ≤
      st.N * (st.M_tot + st.s * ((st.q + 1) + 2 + st.D * (1 + st.q * (2 * st.M_tot + 3)) +
        (st.q + 1) * (2 + 3 * st.M_tot)) + st.d4 + (st.q + 1) * (3 + 2 * st.M_tot)) +
      2 * st.N ^ 2 := by
    rw [hpop_eq, memoryCost_bind', clientState_width 0, memoryCost_bind', memoryCost_pure,
      Nat.add_zero]
    change memoryCost (fillXMatProg fxEnv) s4 +
      memoryCost (fillQueriesProg (st.N, st.b + 5 + 2 * (st.N * st.d4))) s5 ≤ _
    have h1 := hfx.2.2.1; rw [← hD_st, ← hM_st] at h1
    have h2 := hfq.2.2.1; exact Nat.add_le_add h1 h2
  have hpop_wk : popInitMatsWork popEnv s4 ≤
      st.N * (st.M_tot + st.s * ((st.q + 1) + st.D * (st.q * (st.M_tot + 1) + 1) +
        (st.q + 1) * (st.M_tot + 1) + 1) + st.d4 + (st.q + 1) * (st.M_tot + 1) + 1) +
      st.N * (st.N + 1) := by
    change fillXMatWork fxEnv s4 + st.N * (st.N + 1) ≤ _
    have h1 := hfx.2.2.2.1; rw [← hD_st, ← hM_st] at h1
    exact Nat.add_le_add h1 le_rfl
  let s6 := (Memory.spec 0).clientState s5 (fillQueriesProg (st.N, st.b + 5 + 2 * (st.N * st.d4)))
  have hpop_st : (Memory.spec 0).clientState s4 (populateInitMatsProg popEnv) = s6 := by
    rw [hpop_eq, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure]
  have hinit_eq : initPolyProg K_q K_s K_b tNum tDen isCP (n, (d, sX)) =
      (computePolyParamsProg K_q K_s K_b tNum tDen isCP (n, (d, sX)) >>= fun pr =>
        allocPolyBufsProg (d, pr) >>= fun ab =>
        populateInitMatsProg ⟨d, pr.D, modeX, pr.q, ab.M_tot, ab.d4, pr.N, pr.s,
          ab.coeffBase, ab.lenBase, ab.offBase, ab.bufBase, ab.uAccBase, ab.b⟩ >>= fun _ =>
        pure (LoopState.mk n d pr.D pr.q ab.M_tot ab.d4 pr.N pr.s
          ab.lenBase ab.offBase ab.bufBase ab.b pr.S_param pr.thresh2 ab.metaBase)) := by
    cases isCP <;> rfl
  have hs_out : (Memory.spec 0).clientState s₀
      (initPolyProg K_q K_s K_b tNum tDen isCP (n, (d, sX))) = s6 := by
    rw [hinit_eq, StateTransitionSpec.clientState_bind, hpp.2.2.2.2.1, hpp.2.2.2.2.2,
      StateTransitionSpec.clientState_bind, hab_st, hab_res,
      StateTransitionSpec.clientState_bind]
    change (Memory.spec 0).clientState
      ((Memory.spec 0).clientState s4 (populateInitMatsProg popEnv)) (pure st) = s6
    rw [hpop_st, StateTransitionSpec.clientState_pure]
  have hbuf_le_b : st.bufBase ≤ st.b := by
    rw [hb_eq]; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hlen_le_buf : st.lenBase ≤ st.bufBase := by
    rw [hbuf_eq, hoff_eq]; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hs6_lt_len : ∀ a < st.lenBase, s6.mem a = s4.mem a := fun a ha => by
    have ha_b : a < st.b + 5 + 2 * (st.N * st.d4) :=
      lt_of_lt_of_le (lt_of_lt_of_le ha (hlen_le_buf.trans hbuf_le_b))
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    rw [hfq.2.2.2.2.1 a (Or.inl ha_b)]
    exact hfx.2.2.2.2.2.1 a (Or.inl ha)
  have hs6_off : ∀ t ≤ st.q, s6.mem (st.offBase + t) = pascalPrefixLen st.D t := fun t ht => by
    have hlt_buf : st.offBase + t < st.bufBase := by
      rw [hbuf_eq]; exact Nat.add_lt_add_left (Nat.lt_succ_of_le ht) _
    have hlt_q : st.offBase + t < st.b + 5 + 2 * (st.N * st.d4) :=
      lt_of_lt_of_le (lt_of_lt_of_le hlt_buf hbuf_le_b)
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have hge_len : st.lenBase + st.q + 1 ≤ st.offBase + t := by
      rw [hoff_eq]; linarith only
    rw [hfq.2.2.2.2.1 _ (Or.inl hlt_q),
      hfx.2.2.2.2.2.1 _ (Or.inr (Or.inl ⟨hge_len, hlt_buf⟩))]
    exact hab.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht
  have hs6_hdr : ∀ a, st.b ≤ a → a < st.b + 5 → s6.mem a = s4.mem a := fun a ha1 ha2 => by
    rw [hfq.2.2.2.2.1 a (Or.inl (lt_of_lt_of_le ha2 (Nat.le_add_right _ _)))]
    have h1 := hfx.2.2.2.2.2.1; rw [← hD_st, ← hM_st] at h1
    exact h1 a (Or.inr (Or.inr (Or.inl ⟨hb_eq ▸ ha1, ha2⟩)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun t ht => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [InitPolySafe]
    rw [hpp.2.2.2.2.1, hpp.2.2.2.2.2, hab_st, hab_res]
    exact ⟨hfit.of_le (Nat.le_trans (by decide : 1 ≤ 64) (Nat.le_add_left 64 _)),
      hpp.1, hab_safe, hpop_safe⟩
  · rw [hinit_eq]
    refine validHistory_bind_step hpp.2.1 ?_
    rw [clientState_width, clientResult_width, hpp.2.2.2.2.1, hpp.2.2.2.2.2]
    refine validHistory_bind_step hab_vh ?_
    rw [clientState_width, clientResult_width, hab_st, hab_res]
    change (Memory.spec w).ValidHistory s4 ((Memory.spec w).clientHistory s4
      (populateInitMatsProg popEnv >>= fun _ => pure st))
    exact validHistory_bind_step hpop_vh (validHistory_pure w _ _)
  · rw [hinit_eq, memoryCost_bind', hpp.2.2.1, clientState_width 0, hpp.2.2.2.2.1, hpp.2.2.2.2.2,
      memoryCost_bind', clientState_width 0, hab_st, hab_res,
      memoryCost_bind', memoryCost_pure, Nat.add_zero]
    change 0 + (memoryCost (allocPolyBufsProg (d, ep)) s₀ +
      memoryCost (populateInitMatsProg popEnv) s4) ≤ _
    have hq_sq : st.q * (3 * st.q + 2) + 4 * (st.q + 1) ≤ 4 * (st.q + 1) ^ 2 := by nlinarith only
    have hDq : st.D * (3 * st.q) ≤ 4 * st.D * (st.q + 1) := by nlinarith only
    linarith only [hab_mc, hpop_mc, hq_sq, hDq]
  · dsimp only [initPolyWork]
    rw [hpp.2.2.2.2.1, hpp.2.2.2.2.2, hab_st, hab_res]
    change polyParamsWork K_q K_s K_b (n, (d, sX)) s₀ + allocPolyBufsWork (d, ep) s₀ +
      popInitMatsWork popEnv s4 ≤ _
    rw [hab_wk]
    have h1 := hpp.2.2.2.1
    rw [← hq_eq] at h1
    have hq_sq : 2 * st.q + (st.q + 1 + st.q * (st.q + 1)) + 2 * (st.q + 1) ≤
        4 * (st.q + 1) ^ 2 := by nlinarith only
    linarith only [h1, hpop_wk, hq_sq]
  · rw [hinit_eq, StateTransitionSpec.clientResult_bind, hpp.2.2.2.2.1, hpp.2.2.2.2.2,
      StateTransitionSpec.clientResult_bind, hab_st, hab_res,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
    rfl
  · rw [hs_out, hfq.2.2.2.1, hs5_fr]
    simp only [QueriedProduct.inputEnd, hDm_eq, hNsq]
  · intro a ha
    have ha1 : a < st.metaBase := by rw [hmb_eq, hfr0]; exact ha
    have ha2 : a < st.lenBase :=
      lt_of_lt_of_le (lt_of_lt_of_le ha1 (Nat.le_add_right _ 8))
        (hlen_eq ▸ Nat.le_add_right coeffBase (st.q + 1))
    rw [hs_out, hs6_lt_len a ha2, hab.2.2.2.2.2.2.1 a ha1]
  · rw [hs_out]
    have hc_le : coeffBase ≤ st.lenBase := hlen_eq ▸ Nat.le_add_right coeffBase (st.q + 1)
    have h0 : st.metaBase < coeffBase := Nat.lt_add_of_pos_right (by decide)
    have h1 : st.metaBase + 1 < coeffBase := Nat.add_lt_add_left (by decide) _
    refine BestInv_init isCP X Y st.metaBase s6.mem ?_ ?_
    · rw [hs6_lt_len _ (lt_of_lt_of_le h0 hc_le)]; exact hab.2.2.2.2.2.2.2.1
    · rw [hs6_lt_len _ (lt_of_lt_of_le h1 hc_le)]; exact hab.2.2.2.2.2.2.2.2.1
  · have h4 : st.metaBase + 4 < coeffBase := Nat.add_lt_add_left (by decide) _
    rw [hs_out, hs6_lt_len _ (lt_of_lt_of_le h4 (hlen_eq ▸ Nat.le_add_right _ _))]
    exact hab.2.2.2.2.2.2.2.2.2.1
  · rw [hs_out]; exact hs6_off t ht
  · rw [hs_out, hs6_hdr _ le_rfl (Nat.lt_add_of_pos_right (by decide)), hDm_eq, ← hNsq]
    exact hab.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hs_out, hs6_hdr _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (by decide) _)]
    exact hab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hs_out, hs6_hdr _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (by decide) _)]
    exact hab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hs_out, hs6_hdr _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (by decide) _)]
    exact hab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hs_out, hs6_hdr _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (by decide) _), ← hNsq]
    exact hab.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · intro i c
    rw [hs_out]
    have hc_lt : i.val * D m + c.val < st.N * st.d4 := by
      have h1 : (i.val + 1) * st.d4 ≤ st.N * st.d4 := Nat.mul_le_mul_right st.d4 i.isLt
      rw [Nat.add_one_mul] at h1
      have h2 : c.val < st.d4 := hDm_eq ▸ c.isLt
      have hmul : i.val * D m = i.val * st.d4 := congrArg (i.val * ·) hDm_eq
      linarith only [h1, h2, hmul]
    have hlt_q : st.b + 5 + i.val * D m + c.val < st.b + 5 + 2 * (st.N * st.d4) := by
      rw [Nat.add_assoc (st.b + 5)]
      exact Nat.add_lt_add_left
        (lt_of_lt_of_le hc_lt (Nat.le_mul_of_pos_left _ (by decide))) (st.b + 5)
    rw [hfq.2.2.2.2.1 _ (Or.inl hlt_q)]
    exact hfx.2.2.2.2.2.2.2 i c
  · intro i j; rw [hs_out, hDm_eq]; exact hfq.2.2.2.2.2 i j

end Papers.arxiv_2410_22477
