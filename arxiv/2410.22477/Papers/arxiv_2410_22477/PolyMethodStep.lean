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

public import Papers.arxiv_2410_22477.PolyMethodInit
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Per-Block Loop Wrappers and Remainder-Strip Finalizer (`PolyMethodStep`)

This module wraps the three `Memory.Prog` subroutines executed inside and after the `s`-block
Schönhage matrix-multiplication loop of the polynomial-method engine:

1. `blockFillYProg`: populates the right matrix `Y_blk'` at `st.b + 5 + st.N * st.d4` for block
   `blk`.
2. `blockScanProg`: scans the `N × N` matrix product at `outPtr` with exact telescoping budget
   accounting on `st.metaBase + 4`.
3. `finishPolyProg`: verifies the two remainder strips `[N*s, n) × [0, n)` and `[0, N*s) × [N*s, n)`
   and reads the final halt word from `[st.metaBase, st.metaBase + 4)`.

## Main definitions

* `blockFillYProg`, `blockScanProg`, `finishPolyProg`.

## Main results

* `blockFillYProg_realizes`, `blockFillYProg_spec`.
* `blockScanProg_realizes`, `blockScanProg_spec`.
* `finishPolyProg_realizes`, `finishPolyProg_spec`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open scoped BigOperators

/-! ### 1. Realized `blockFillYProg` -/

/-- Populates `Y_blk'` at `st.b + 5 + st.N * st.d4` for block `blk`. -/
def blockFillYProg : Bool → (LoopState × ℕ) → Memory.Prog ℕ
  | false, x =>
    let st := Prod.fst x
    let blk := Prod.snd x
    fillYBlockProg ⟨st.d, st.D, 0, st.q, st.M_tot, st.d4, st.N,
      3 + st.n * st.d + (blk * st.N) * st.d, st.lenBase, st.offBase, st.bufBase,
      st.b + 5 + st.N * st.d4⟩
  | true, x =>
    let st := Prod.fst x
    let blk := Prod.snd x
    fillYBlockProg ⟨st.d, st.D, 2, st.q, st.M_tot, st.d4, st.N,
      3 + st.n * st.d + (blk * st.N) * st.d, st.lenBase, st.offBase, st.bufBase,
      st.b + 5 + st.N * st.d4⟩

/-- Safety predicate for `blockFillYProg`. -/
abbrev BlockFillYSafe (isCP : Bool) (w : ℕ) (x : LoopState × ℕ) (s : Memory.State) : Prop :=
  let st := Prod.fst x
  let blk := Prod.snd x
  let modeY := if isCP then 2 else 0
  Fits w 5 ∧ Fits w (blk * st.N) ∧ Fits w (3 + st.n * st.d + (blk * st.N) * st.d) ∧
  Fits w (st.b + 5 + st.N * st.d4) ∧
  FillYBlockSafe w ⟨st.d, st.D, modeY, st.q, st.M_tot, st.d4, st.N,
    3 + st.n * st.d + (blk * st.N) * st.d, st.lenBase, st.offBase, st.bufBase,
    st.b + 5 + st.N * st.d4⟩ s

/-- Work function for `blockFillYProg`. -/
def blockFillYWork (isCP : Bool) (x : LoopState × ℕ) (s : Memory.State) : ℕ :=
  let st := Prod.fst x
  let blk := Prod.snd x
  let modeY := if isCP then 2 else 0
  fillYBlockWork ⟨st.d, st.D, modeY, st.q, st.M_tot, st.d4, st.N,
    3 + st.n * st.d + (blk * st.N) * st.d, st.lenBase, st.offBase, st.bufBase,
    st.b + 5 + st.N * st.d4⟩ s

theorem blockFillYProg_realizes (isCP : Bool) :
    Realizes .exact (blockFillYProg isCP) (appendWords encLoopState wordWords) wordWords
      (BlockFillYSafe isCP) (blockFillYWork isCP) := by
  cases isCP
  · unfold blockFillYProg
    realize [fillYBlockProg_realizes]
    all_goals first
      | exact h.2.1
      | exact h.2.2.1
      | exact h.2.2.2.1
      | exact h.2.2.2.2
  · unfold blockFillYProg
    realize [fillYBlockProg_realizes]
    all_goals first
      | exact h.2.1
      | exact h.2.2.1
      | exact h.2.2.2.1
      | exact h.2.2.2.2
      | exact h.1.of_le (by decide)

/-- Exact specification of `blockFillYProg`. -/
theorem blockFillYProg_spec (isCP : Bool) {w : ℕ} (st : LoopState) (blk : ℕ)
    (Y : Fin st.n → Fin st.d → Bool) (s₀ : Memory.State)
    (hD : st.D = if isCP then st.d + st.d else st.d)
    (hM : st.M_tot = pascalTotalLen st.D st.q)
    (hd4 : st.M_tot ≤ st.d4)
    (hblk : (blk + 1) * st.N ≤ st.n)
    (hXY_len : 3 + 2 * (st.n * st.d) ≤ st.lenBase)
    (hlen_off : st.lenBase + st.q + 1 ≤ st.offBase)
    (hoff_buf : st.offBase + st.q + 1 ≤ st.bufBase)
    (hbuf_b : st.bufBase + (st.q + 1) * st.M_tot ≤ st.b)
    (hfr : st.b + 5 + 2 * (st.N * st.d4) ≤ s₀.frontier)
    (hY_mem : ∀ (j : Fin st.n) (k : Fin st.d),
      s₀.mem (3 + st.n * st.d + j.val * st.d + k.val) = if Y j k then 1 else 0)
    (hoff_mem : ∀ t ≤ st.q, s₀.mem (st.offBase + t) = pascalPrefixLen st.D t)
    (hfit : Fits w (st.b + 5 + 2 * (st.N * st.d4) + (st.q + 1) * st.M_tot +
      st.N * st.d + st.n + st.N + 2 * st.d + st.q + 16)) :
    let modeY := if isCP then 2 else 0
    let Y_blk : Fin st.N → Fin (if modeY = 0 then st.d else st.d + st.d) → Bool := fun j =>
      modeVec modeY (Y ⟨blk * st.N + j.val, by rw [Nat.add_one_mul] at hblk; omega⟩)
    BlockFillYSafe isCP w (st, blk) s₀ ∧
    (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (blockFillYProg isCP (st, blk))) ∧
    memoryCost (blockFillYProg isCP (st, blk)) s₀ ≤
      st.d4 * st.N + st.N * ((st.q + 1) + 2 + st.D * (1 + st.q * (2 * st.M_tot + 3)) +
        (st.q + 1) * (2 + 2 * st.M_tot)) ∧
    blockFillYWork isCP (st, blk) s₀ ≤
      st.d4 * st.N + st.N * ((st.q + 1) + st.D * (st.q * (st.M_tot + 1) + 1) +
        (st.q + 1) * (st.M_tot + 1) + 1) ∧
    let s' := (Memory.spec 0).clientState s₀ (blockFillYProg isCP (st, blk))
    s'.frontier = s₀.frontier ∧
    (∀ addr, addr < st.lenBase ∨ (st.lenBase + st.q + 1 ≤ addr ∧ addr < st.bufBase) ∨
        (st.bufBase + (st.q + 1) * st.M_tot ≤ addr ∧ addr < st.b + 5 + st.N * st.d4) ∨
        st.b + 5 + 2 * (st.N * st.d4) ≤ addr → s'.mem addr = s₀.mem addr) ∧
    (∀ (c : Fin st.d4) (j : Fin st.N),
      s'.mem (st.b + 5 + st.N * st.d4 + c.val * st.N + j.val) =
        Signed.encode (padInnerRight (D' := st.d4) (pascalRightMat st.q Y_blk) c j)) := by
  dsimp only
  set modeY := if isCP then 2 else 0
  have hD_mode : st.D = (if modeY = 0 then st.d else st.d + st.d) := by
    cases isCP <;> simpa [modeY] using hD
  have hblk_nd : (blk * st.N) * st.d + st.N * st.d ≤ st.n * st.d := by
    have h1 : ((blk + 1) * st.N) * st.d ≤ st.n * st.d := Nat.mul_le_mul_right st.d hblk
    rw [Nat.add_one_mul, Nat.add_mul] at h1; exact h1
  have hcomm : st.d4 * st.N = st.N * st.d4 := Nat.mul_comm st.d4 st.N
  let Y_slice : Fin st.N → Fin st.d → Bool := fun j =>
    Y ⟨blk * st.N + j.val, by rw [Nat.add_one_mul] at hblk; omega⟩
  have hfy := fillYBlockProg_spec (w := w) (d := st.d) (modeY := modeY) (q := st.q)
    (d4 := st.d4) (N := st.N) (yVecBase := 3 + st.n * st.d + (blk * st.N) * st.d)
    (lenBase := st.lenBase) (offBase := st.offBase) (bufBase := st.bufBase)
    (yBase := st.b + 5 + st.N * st.d4) Y_slice s₀
    (by dsimp only [modeY]; split_ifs <;> omega)
    (by rw [← hD_mode, ← hM]; exact hd4)
    (by omega) hlen_off hoff_buf (by rw [← hD_mode, ← hM]; omega)
    (by rw [hcomm]; omega)
    (fun j k => by
      have haddr : 3 + st.n * st.d + (blk * st.N) * st.d + j.val * st.d + k.val =
          3 + st.n * st.d + (blk * st.N + j.val) * st.d + k.val := by
        rw [Nat.add_mul]; omega
      rw [haddr]; exact hY_mem ⟨blk * st.N + j.val, by rw [Nat.add_one_mul] at hblk; omega⟩ k)
    (fun t ht => by rw [← hD_mode]; exact hoff_mem t ht)
    (hfit.of_le (by rw [← hD_mode, ← hM, hcomm]; omega))
  dsimp only at hfy
  let fyEnv : FillYBlockEnv := ⟨st.d, st.D, modeY, st.q, st.M_tot, st.d4, st.N,
    3 + st.n * st.d + (blk * st.N) * st.d, st.lenBase, st.offBase, st.bufBase,
    st.b + 5 + st.N * st.d4⟩
  have hfy_eq : fyEnv = ⟨st.d, if modeY = 0 then st.d else st.d + st.d, modeY, st.q,
      pascalTotalLen (if modeY = 0 then st.d else st.d + st.d) st.q, st.d4, st.N,
      3 + st.n * st.d + (blk * st.N) * st.d, st.lenBase, st.offBase, st.bufBase,
      st.b + 5 + st.N * st.d4⟩ := by
    dsimp only [fyEnv]; rw [hM, hD_mode]
  have hprog_eq : blockFillYProg isCP (st, blk) = fillYBlockProg fyEnv := by
    cases isCP <;> rfl
  rw [hprog_eq]
  rw [← hfy_eq] at hfy
  have hblkN_le : blk * st.N ≤ st.n := by rw [Nat.add_one_mul] at hblk; omega
  refine ⟨by
      dsimp only [BlockFillYSafe]
      exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
        hfit.of_le (by omega), hfy.1⟩,
    hfy.2.1, ?_, ?_, hfy.2.2.2.2.1, ?_, hfy.2.2.2.2.2.2⟩
  · have h1 := hfy.2.2.1; rw [← hD_mode, ← hM] at h1; exact h1
  · dsimp only [blockFillYWork]
    have h1 := hfy.2.2.2.1; rw [← hD_mode, ← hM] at h1; exact h1
  · intro addr ha
    exact hfy.2.2.2.2.2.1 addr (by
      rw [← hD_mode, ← hM, hcomm]
      rcases ha with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (by omega))))

/-! ### 2. Realized `blockScanProg` -/

/-- Wrapper calling `scanBlockProg` from `(st, (blk, outPtr))`. -/
def blockScanProg (isCP : Bool) (x : LoopState × (ℕ × ℕ)) : Memory.Prog ℕ :=
  let st := Prod.fst x
  let blk := Prod.fst (Prod.snd x)
  let outPtr := Prod.snd (Prod.snd x)
  scanBlockProg isCP ⟨st.n, st.d, st.N, st.s, blk, outPtr, st.thresh2,
    st.metaBase, st.metaBase + 4⟩

/-- Safety predicate for `blockScanProg`. -/
abbrev BlockScanSafe (isCP : Bool) (w : ℕ) (x : LoopState × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let st := Prod.fst x
  let blk := Prod.fst (Prod.snd x)
  let outPtr := Prod.snd (Prod.snd x)
  Fits w 4 ∧ Fits w (st.metaBase + 4) ∧
  ScanBlockSafe isCP w ⟨st.n, st.d, st.N, st.s, blk, outPtr, st.thresh2,
    st.metaBase, st.metaBase + 4⟩ s

/-- Work function for `blockScanProg`. -/
def blockScanWork (isCP : Bool) (x : LoopState × (ℕ × ℕ)) (s : Memory.State) : ℕ :=
  let st := Prod.fst x
  let blk := Prod.fst (Prod.snd x)
  let outPtr := Prod.snd (Prod.snd x)
  scanBlockWork isCP ⟨st.n, st.d, st.N, st.s, blk, outPtr, st.thresh2,
    st.metaBase, st.metaBase + 4⟩ s

theorem blockScanProg_realizes (isCP : Bool) :
    Realizes .exact (blockScanProg isCP)
      (appendWords encLoopState (appendWords wordWords wordWords)) wordWords
      (BlockScanSafe isCP) (blockScanWork isCP) := by
  unfold blockScanProg
  realize [scanBlockProg_realizes isCP]
  all_goals first
    | exact h.2.1
    | exact h.2.2

/-- Exact specification of `blockScanProg`. -/
theorem blockScanProg_spec (isCP : Bool) {w : ℕ} (st : LoopState) (blk outPtr : ℕ)
    (X Y : Fin st.n → Fin st.d → Bool) (Checked : Fin st.n → Fin st.n → Prop) (s₀ : Memory.State)
    (hNs : st.N * st.s ≤ st.n) (hblk : (blk + 1) * st.N ≤ st.n)
    (hXY_meta : 3 + 2 * (st.n * st.d) ≤ st.metaBase)
    (hmeta_out : st.metaBase + 5 ≤ outPtr)
    (hfr : outPtr + st.N * st.N ≤ s₀.frontier)
    (hX_mem : ∀ (a : Fin st.n) (k : Fin st.d),
      s₀.mem (3 + a.val * st.d + k.val) = if X a k then 1 else 0)
    (hY_mem : ∀ (b : Fin st.n) (k : Fin st.d),
      s₀.mem (3 + st.n * st.d + b.val * st.d + k.val) = if Y b k then 1 else 0)
    (hbest : BestInv isCP X Y st.metaBase Checked s₀.mem)
    (hfit : Fits w (2 * outPtr + 2 * (st.N * st.N) + st.N + st.n + st.d +
      s₀.mem (st.metaBase + 4) + 16)) :
    let hits : ℕ := ((Finset.univ : Finset (Fin st.N × Fin st.N)).filter fun ij =>
      st.thresh2 ≤ s₀.mem (outPtr + ij.1.val * st.N + ij.2.val)).card
    let rem₀ := s₀.mem (st.metaBase + 4)
    BlockScanSafe isCP w (st, (blk, outPtr)) s₀ ∧
    (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (blockScanProg isCP (st, (blk, outPtr)))) ∧
    let s' := (Memory.spec 0).clientState s₀ (blockScanProg isCP (st, (blk, outPtr)))
    s'.frontier = s₀.frontier ∧
    s'.mem (st.metaBase + 4) = rem₀ - hits ∧
    memoryCost (blockScanProg isCP (st, (blk, outPtr))) s₀ ≤
      2 * (st.N * st.N) + (rem₀ - s'.mem (st.metaBase + 4)) * (1 + st.s * (2 * st.d + 4)) ∧
    blockScanWork isCP (st, (blk, outPtr)) s₀ ≤
      st.N * (st.N + 1) + (rem₀ - s'.mem (st.metaBase + 4)) * (st.s * (st.d + 1)) ∧
    (∀ a, a < st.metaBase ∨ st.metaBase + 5 ≤ a → s'.mem a = s₀.mem a) ∧
    BestInv isCP X Y st.metaBase
      (fun a b => Checked a b ∨
        (hits ≤ rem₀ ∧ ∃ (i j : Fin st.N),
          st.thresh2 ≤ s₀.mem (outPtr + i.val * st.N + j.val) ∧
          b.val = blk * st.N + j.val ∧ i.val * st.s ≤ a.val ∧ a.val < (i.val + 1) * st.s))
      s'.mem := by
  have hsc := scanBlockProg_spec isCP (w := w) (n := st.n) (d := st.d) (N := st.N) (s := st.s)
    (blk := blk) (outPtr := outPtr) (thresh2 := st.thresh2) (bestPtr := st.metaBase)
    (remPtr := st.metaBase + 4) X Y Checked s₀ hNs hblk hXY_meta le_rfl hmeta_out hfr
    hX_mem hY_mem hbest hfit
  refine ⟨by dsimp only [BlockScanSafe]; exact ⟨hfit.of_le (by omega), hfit.of_le (by omega),
    hsc.1⟩,
    hsc.2.1, hsc.2.2.1, hsc.2.2.2.1,
    hsc.2.2.2.2.1, hsc.2.2.2.2.2.1, fun a ha => hsc.2.2.2.2.2.2.1 a (by
      rcases ha with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩), hsc.2.2.2.2.2.2.2⟩

/-! ### 3. Realized `finishPolyProg`: remainder strips and final halt word -/

/-- Verifies the two remainder strips `[N*s, n) × [0, n)` and `[0, N*s) × [N*s, n)` and reads the
final OV or CP halt word from `[st.metaBase, st.metaBase + 4)`. -/
def finishPolyProg : Bool → LoopState → Memory.Prog ℕ
  | false, st => do
    let ns := st.N * st.s
    let rem := st.n - ns
    let _ ← bruteRectProg false ⟨st.n, st.d, ns, rem, 0, st.n, st.metaBase⟩
    let _ ← bruteRectProg false ⟨st.n, st.d, 0, ns, ns, rem, st.metaBase⟩
    let flag ← Memory.read st.metaBase
    let bi ← Memory.read (st.metaBase + 2)
    let bj ← Memory.read (st.metaBase + 3)
    pure (if flag = 0 then 0 else 1 + bi * st.n + bj)
  | true, st => do
    let ns := st.N * st.s
    let rem := st.n - ns
    let _ ← bruteRectProg true ⟨st.n, st.d, ns, rem, 0, st.n, st.metaBase⟩
    let _ ← bruteRectProg true ⟨st.n, st.d, 0, ns, ns, rem, st.metaBase⟩
    let bd ← Memory.read (st.metaBase + 1)
    let bi ← Memory.read (st.metaBase + 2)
    let bj ← Memory.read (st.metaBase + 3)
    pure (if bd ≤ st.d then bi * st.n + bj else 0)

/-- Safety predicate for `finishPolyProg`. -/
abbrev FinishPolySafe (isCP : Bool) (w : ℕ) (st : LoopState) (s : Memory.State) : Prop :=
  let ns := st.N * st.s
  let rem := st.n - ns
  let s1 := (Memory.spec 0).clientState s
    (bruteRectProg isCP ⟨st.n, st.d, ns, rem, 0, st.n, st.metaBase⟩)
  let s2 := (Memory.spec 0).clientState s1
    (bruteRectProg isCP ⟨st.n, st.d, 0, ns, ns, rem, st.metaBase⟩)
  let flag := s2.mem st.metaBase
  let bd := s2.mem (st.metaBase + 1)
  let bi := s2.mem (st.metaBase + 2)
  let bj := s2.mem (st.metaBase + 3)
  ns ≤ st.n ∧ Fits w st.n ∧ Fits w (st.metaBase + 3) ∧
  (if isCP then bd ≤ st.d → Fits w (bi * st.n + bj)
   else flag ≠ 0 → Fits w (1 + bi * st.n + bj)) ∧
  BruteRectSafe isCP w ⟨st.n, st.d, ns, rem, 0, st.n, st.metaBase⟩ s ∧
  BruteRectSafe isCP w ⟨st.n, st.d, 0, ns, ns, rem, st.metaBase⟩ s1

/-- Work function for `finishPolyProg`. -/
def finishPolyWork (st : LoopState) (_ : Memory.State) : ℕ :=
  let ns := st.N * st.s
  let rem := st.n - ns
  rem * (st.n * (st.d + 1) + 1) + ns * (rem * (st.d + 1) + 1)

theorem finishPolyProg_realizes (isCP : Bool) :
    Realizes .exact (finishPolyProg isCP) encLoopState wordWords
      (FinishPolySafe isCP) finishPolyWork := by
  cases isCP
  · unfold finishPolyProg
    realize [bruteRectProg_realizes false]
    all_goals first
      | exact h.1
      | exact h.2.2.1
      | exact h.2.2.2.2.1
      | exact h.2.2.2.2.2
      | exact h.2.1.of_le h.1
      | exact h.2.2.1.of_le (by omega)
      | (have hf := h.2.2.2.1 (by omega); exact hf.of_le (by omega))
  · unfold finishPolyProg
    realize [bruteRectProg_realizes true]
    all_goals first
      | exact h.1
      | exact h.2.2.1
      | exact h.2.2.2.2.1
      | exact h.2.2.2.2.2
      | exact h.2.1.of_le h.1
      | exact h.2.2.1.of_le (by omega)
      | (have hf := h.2.2.2.1 (by omega); exact hf.of_le (by omega))

/-- Exact specification of `finishPolyProg`: verifies both remainder strips and returns the exact
OV (`0` or `1 + bi * n + bj`) or CP (`bi * n + bj` when `bestDist ≤ d`, else `0`) halt word while
propagating `BestInv`. -/
theorem finishPolyProg_spec (isCP : Bool) {w : ℕ} (st : LoopState)
    (X Y : Fin st.n → Fin st.d → Bool) (Checked : Fin st.n → Fin st.n → Prop) (s₀ : Memory.State)
    (hNs : st.N * st.s ≤ st.n)
    (hXY_meta : 3 + 2 * (st.n * st.d) ≤ st.metaBase)
    (hfr : st.metaBase + 4 ≤ s₀.frontier)
    (hX_mem : ∀ (a : Fin st.n) (k : Fin st.d),
      s₀.mem (3 + a.val * st.d + k.val) = if X a k then 1 else 0)
    (hY_mem : ∀ (b : Fin st.n) (k : Fin st.d),
      s₀.mem (3 + st.n * st.d + b.val * st.d + k.val) = if Y b k then 1 else 0)
    (hbest : BestInv isCP X Y st.metaBase Checked s₀.mem)
    (hfit : Fits w (2 * st.metaBase + st.n * st.n + 2 * st.n + st.d + 16)) :
    let ns := st.N * st.s
    let rem := st.n - ns
    FinishPolySafe isCP w st s₀ ∧
    (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (finishPolyProg isCP st)) ∧
    memoryCost (finishPolyProg isCP st) s₀ ≤ 2 * (rem * (st.n * (2 * st.d + 4))) + 3 ∧
    finishPolyWork st s₀ ≤ 2 * (rem * (st.n * (st.d + 1) + 1)) + st.n ∧
    let s' := (Memory.spec 0).clientState s₀ (finishPolyProg isCP st)
    let ret := (Memory.spec 0).clientResult s₀ (finishPolyProg isCP st)
    s'.frontier = s₀.frontier ∧
    BestInv isCP X Y st.metaBase
      (fun a b => Checked a b ∨ ns ≤ a.val ∨ ns ≤ b.val) s'.mem ∧
    (if isCP then
        ret = if s'.mem (st.metaBase + 1) ≤ st.d then
                s'.mem (st.metaBase + 2) * st.n + s'.mem (st.metaBase + 3)
              else 0
     else
        ret = if s'.mem st.metaBase = 0 then 0
              else 1 + s'.mem (st.metaBase + 2) * st.n + s'.mem (st.metaBase + 3)) := by
  dsimp only
  set ns := st.N * st.s
  set rem := st.n - ns
  have hr1 := bruteRectProg_spec isCP (w := w) (n := st.n) (d := st.d) (iStart := ns)
    (iLen := rem) (jStart := 0) (jLen := st.n) (bestPtr := st.metaBase) X Y Checked s₀
    (by omega) (by omega) hXY_meta hfr hX_mem hY_mem hbest (hfit.of_le (by omega))
  let s1 := (Memory.spec 0).clientState s₀
    (bruteRectProg isCP ⟨st.n, st.d, ns, rem, 0, st.n, st.metaBase⟩)
  have hs1_fr : s1.frontier = s₀.frontier := hr1.2.2.2.1
  have hr2 := bruteRectProg_spec isCP (w := w) (n := st.n) (d := st.d) (iStart := 0)
    (iLen := ns) (jStart := ns) (jLen := rem) (bestPtr := st.metaBase) X Y _ s1
    (by omega) (by omega) hXY_meta (by rw [hs1_fr]; exact hfr)
    (fun a k => by
      have ha_mul : (a.val + 1) * st.d ≤ st.n * st.d := Nat.mul_le_mul_right st.d a.isLt
      rw [Nat.add_one_mul] at ha_mul
      rw [hr1.2.2.2.2.1 _ (Or.inl (by omega))]; exact hX_mem a k)
    (fun b k => by
      have hb_mul : (b.val + 1) * st.d ≤ st.n * st.d := Nat.mul_le_mul_right st.d b.isLt
      rw [Nat.add_one_mul] at hb_mul
      rw [hr1.2.2.2.2.1 _ (Or.inl (by omega))]; exact hY_mem b k)
    hr1.2.2.2.2.2 (hfit.of_le (by omega))
  let s2 := (Memory.spec 0).clientState s1
    (bruteRectProg isCP ⟨st.n, st.d, 0, ns, ns, rem, st.metaBase⟩)
  have hs2_fr : s2.frontier = s₀.frontier := hr2.2.2.2.1.trans hs1_fr
  have hbest2 : BestInv isCP X Y st.metaBase
      (fun a b => Checked a b ∨ ns ≤ a.val ∨ ns ≤ b.val) s2.mem := by
    refine BestInv_mono ?_ hr2.2.2.2.2.2
    intro a b hab
    rcases hab with hc | ha | hb
    · exact Or.inl (Or.inl hc)
    · exact Or.inl (Or.inr ⟨ha, by omega, Nat.zero_le _, by have := b.isLt; omega⟩)
    · by_cases ha' : a.val < ns
      · exact Or.inr ⟨Nat.zero_le _, by omega, hb, by omega⟩
      · exact Or.inl (Or.inr ⟨by omega, by omega, Nat.zero_le _, by have := b.isLt; omega⟩)
  have hmc_mul : ns * (rem * (2 * st.d + 4)) ≤ rem * (st.n * (2 * st.d + 4)) := by
    have h1 : ns * rem ≤ rem * st.n := by
      rw [Nat.mul_comm ns rem]; exact Nat.mul_le_mul_left rem hNs
    calc ns * (rem * (2 * st.d + 4)) = (ns * rem) * (2 * st.d + 4) := (Nat.mul_assoc _ _ _).symm
      _ ≤ (rem * st.n) * (2 * st.d + 4) := Nat.mul_le_mul_right _ h1
      _ = rem * (st.n * (2 * st.d + 4)) := Nat.mul_assoc _ _ _
  have hwk_mul : ns * (rem * (st.d + 1) + 1) ≤ rem * (st.n * (st.d + 1) + 1) + st.n := by
    have h1 : ns * rem ≤ rem * st.n := by
      rw [Nat.mul_comm ns rem]; exact Nat.mul_le_mul_left rem hNs
    have h2 : ns * (rem * (st.d + 1)) ≤ rem * (st.n * (st.d + 1)) := by
      calc ns * (rem * (st.d + 1)) = (ns * rem) * (st.d + 1) := (Nat.mul_assoc _ _ _).symm
        _ ≤ (rem * st.n) * (st.d + 1) := Nat.mul_le_mul_right _ h1
        _ = rem * (st.n * (st.d + 1)) := Nat.mul_assoc _ _ _
    have hns_le : ns ≤ st.n := hNs
    have hL : ns * (rem * (st.d + 1) + 1) = ns * (rem * (st.d + 1)) + ns := by ring
    have hR : rem * (st.n * (st.d + 1) + 1) = rem * (st.n * (st.d + 1)) + rem := by ring
    omega
  cases isCP
  · have hret_fit : s2.mem st.metaBase ≠ 0 →
        Fits w (1 + s2.mem (st.metaBase + 2) * st.n + s2.mem (st.metaBase + 3)) := by
      intro hne
      rw [BestInv_false_iff] at hbest2
      have h1 : s2.mem st.metaBase = 1 := by
        rcases hbest2.1 with h0 | h1 <;> [exact absurd h0 hne; exact h1]
      obtain ⟨bi, bj, hbi, hbj, _⟩ := hbest2.2.1 h1
      rw [hbi, hbj]
      have hm : bi.val * st.n ≤ st.n * st.n := Nat.mul_le_mul_right st.n bi.isLt.le
      exact hfit.of_le (by have := bj.isLt; omega)
    have hprog_eq : finishPolyProg false st =
        (bruteRectProg false ⟨st.n, st.d, ns, rem, 0, st.n, st.metaBase⟩ >>= fun _ =>
          bruteRectProg false ⟨st.n, st.d, 0, ns, ns, rem, st.metaBase⟩ >>= fun _ =>
          Memory.read st.metaBase >>= fun flag =>
          Memory.read (st.metaBase + 2) >>= fun bi =>
          Memory.read (st.metaBase + 3) >>= fun bj =>
          pure (if flag = 0 then 0 else 1 + bi * st.n + bj)) := rfl
    refine ⟨⟨hNs, hfit.of_le (by omega), hfit.of_le (by omega), hret_fit, hr1.1, hr2.1⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hprog_eq]
      refine validHistory_bind_step hr1.2.1 ?_
      rw [clientState_width]
      refine validHistory_bind_step hr2.2.1 ?_
      rw [clientState_width]
      exact validHistory_read_bind (by rw [hs2_fr]; omega)
        (validHistory_read_bind (by rw [hs2_fr]; omega)
        (validHistory_read_bind (by rw [hs2_fr]; omega) (validHistory_pure w _ _)))
    · rw [hprog_eq, memoryCost_bind', clientState_width 0, memoryCost_bind', clientState_width 0,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_pure]
      change memoryCost (bruteRectProg false ⟨st.n, st.d, ns, rem, 0, st.n, st.metaBase⟩) s₀ +
        (memoryCost (bruteRectProg false ⟨st.n, st.d, 0, ns, ns, rem, st.metaBase⟩) s1 +
          (1 + (1 + (1 + 0)))) ≤ _
      have h1 := hr1.2.2.1; have h2 := hr2.2.2.1; omega
    · change rem * (st.n * (st.d + 1) + 1) + ns * (rem * (st.d + 1) + 1) ≤ _; omega
    · rw [hprog_eq, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_pure]
      exact hs2_fr
    · rw [hprog_eq, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_pure]
      exact hbest2
    · rw [hprog_eq, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_pure,
        StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
        StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientResult_pure]
      rfl
  · have hret_fit : s2.mem (st.metaBase + 1) ≤ st.d →
        Fits w (s2.mem (st.metaBase + 2) * st.n + s2.mem (st.metaBase + 3)) := by
      intro hle
      rw [BestInv_true_iff] at hbest2
      obtain ⟨bi, bj, hbi, hbj, _⟩ := hbest2.2.1 hle
      rw [hbi, hbj]
      have hm : bi.val * st.n ≤ st.n * st.n := Nat.mul_le_mul_right st.n bi.isLt.le
      exact hfit.of_le (by have := bj.isLt; omega)
    have hprog_eq : finishPolyProg true st =
        (bruteRectProg true ⟨st.n, st.d, ns, rem, 0, st.n, st.metaBase⟩ >>= fun _ =>
          bruteRectProg true ⟨st.n, st.d, 0, ns, ns, rem, st.metaBase⟩ >>= fun _ =>
          Memory.read (st.metaBase + 1) >>= fun bd =>
          Memory.read (st.metaBase + 2) >>= fun bi =>
          Memory.read (st.metaBase + 3) >>= fun bj =>
          pure (if bd ≤ st.d then bi * st.n + bj else 0)) := rfl
    refine ⟨⟨hNs, hfit.of_le (by omega), hfit.of_le (by omega), hret_fit, hr1.1, hr2.1⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hprog_eq]
      refine validHistory_bind_step hr1.2.1 ?_
      rw [clientState_width]
      refine validHistory_bind_step hr2.2.1 ?_
      rw [clientState_width]
      exact validHistory_read_bind (by rw [hs2_fr]; omega)
        (validHistory_read_bind (by rw [hs2_fr]; omega)
        (validHistory_read_bind (by rw [hs2_fr]; omega) (validHistory_pure w _ _)))
    · rw [hprog_eq, memoryCost_bind', clientState_width 0, memoryCost_bind', clientState_width 0,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_pure]
      change memoryCost (bruteRectProg true ⟨st.n, st.d, ns, rem, 0, st.n, st.metaBase⟩) s₀ +
        (memoryCost (bruteRectProg true ⟨st.n, st.d, 0, ns, ns, rem, st.metaBase⟩) s1 +
          (1 + (1 + (1 + 0)))) ≤ _
      have h1 := hr1.2.2.1; have h2 := hr2.2.2.1; omega
    · change rem * (st.n * (st.d + 1) + 1) + ns * (rem * (st.d + 1) + 1) ≤ _; omega
    · rw [hprog_eq, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_pure]
      exact hs2_fr
    · rw [hprog_eq, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_pure]
      exact hbest2
    · rw [hprog_eq, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientState_pure,
        StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
        StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
        StateTransitionSpec.clientResult_pure]
      rfl

end Papers.arxiv_2410_22477
