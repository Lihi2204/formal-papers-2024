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

public import Papers.arxiv_2410_22477.PolyMethodPrep
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Realized Word-RAM Pair Verification, Rectangle Brute-Force, and Block-Scan Subroutines

This module implements and verifies the `Realizes .exact` (width-blind, deterministic) Word-RAM
verification subroutines shared by the average-case OV (Theorem 1.3) and Closest Pair (Theorem 1.5)
algorithms:

1. `BestInv`: unified invariant on a 4-word best-answer record `[bestPtr, bestPtr + 4)` tracking
   whether an orthogonal pair has been found (`isCP = false`) or the closest checked pair so far
   (`isCP = true`).
2. `pairMetricProg`: computes `bitInnerProd` (`isCP = false`) or `hammingDist` (`isCP = true`) in
   `O(d)` steps.
3. `checkPairProg`, `bruteGroupProg`, `bruteRectProg`: verify a single pair, an `s`-vector group
   against one `Y` vector, or an arbitrary `[iStart, iStart+iLen) × [jStart, jStart+jLen)` block.
4. `scanBlockProg`: scans an `(N × N)` matrix-product output block `[outPtr, outPtr + N^2)` and
   verifies every entry `≥ thresh2` via `bruteGroupProg` while the remaining budget at `remPtr` is
   positive, spending exact amortized cost `O(N^2 + (rem₀ - rem') · s · d)` with
   `rem' = rem₀ - #{flagged pairs in block}`.

## Main definitions

* `BestInv`, `pairMetricProg`, `checkPairProg`, `bruteGroupProg`, `bruteRectProg`, `scanBlockProg`.

## Main results

* `BestInv_init`, `BestInv_congr`, `BestInv_mono`.
* `pairMetricProg_realizes`, `pairMetricProg_spec`.
* `checkPairProg_realizes`, `checkPairProg_spec`.
* `bruteGroupProg_realizes`, `bruteGroupProg_spec`.
* `bruteRectProg_realizes`, `bruteRectProg_spec`.
* `scanBlockProg_realizes`, `scanBlockProg_spec`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped BigOperators

/-- `iterationWork` with a constant per-step work `c` equals `n * (c + 1)`. -/
theorem iterationWork_const {δ σ : Type} {body : δ × σ → Memory.Prog σ}
    (c : ℕ) (d : δ) (n : ℕ) (a : σ) (s : Memory.State) :
    iterationWork body (fun _ _ => c) d n a s = n * (c + 1) := by
  induction n generalizing a s with
  | zero => simp [iterationWork]
  | succ n ih =>
    simp only [iterationWork, ih]
    ring

/-! ### 0. Unified Best-Answer Record Invariant -/

/-- Unified invariant on `[bestPtr, bestPtr + 4)` storing `(foundFlag, bestDist, bestI, bestJ)`
after checking all pairs satisfying `Checked`. -/
def BestInv (isCP : Bool) {n d : ℕ} (X Y : Fin n → Fin d → Bool) (bestPtr : ℕ)
    (Checked : Fin n → Fin n → Prop) (mem : ℕ → ℕ) : Prop :=
  if isCP then
    mem (bestPtr + 1) ≤ d + 1 ∧
    (mem (bestPtr + 1) ≤ d →
      ∃ i j : Fin n, mem (bestPtr + 2) = i.val ∧ mem (bestPtr + 3) = j.val ∧
        mem (bestPtr + 1) = hammingDist (X i) (Y j)) ∧
    (∀ i j : Fin n, Checked i j → mem (bestPtr + 1) ≤ hammingDist (X i) (Y j))
  else
    (mem bestPtr = 0 ∨ mem bestPtr = 1) ∧
    (mem bestPtr = 1 →
      ∃ i j : Fin n, mem (bestPtr + 2) = i.val ∧ mem (bestPtr + 3) = j.val ∧
        bitInnerProd (X i) (Y j) = 0) ∧
    (∀ i j : Fin n, Checked i j → bitInnerProd (X i) (Y j) = 0 → mem bestPtr = 1)

/-- Initial `BestInv` with empty checked set once `mem bestPtr = 0` and
`mem (bestPtr + 1) = d + 1`. -/
theorem BestInv_init (isCP : Bool) {n d : ℕ} (X Y : Fin n → Fin d → Bool) (bestPtr : ℕ)
    (mem : ℕ → ℕ) (h0 : mem bestPtr = 0) (h1 : mem (bestPtr + 1) = d + 1) :
    BestInv isCP X Y bestPtr (fun _ _ => False) mem := by
  cases isCP <;> simp [BestInv, h0, h1]

/-- `BestInv` depends only on the 4 words `[bestPtr, bestPtr + 4)`. -/
theorem BestInv_congr {isCP : Bool} {n d : ℕ} {X Y : Fin n → Fin d → Bool} {bestPtr : ℕ}
    {Checked : Fin n → Fin n → Prop} {m1 m2 : ℕ → ℕ}
    (heq : ∀ k < 4, m1 (bestPtr + k) = m2 (bestPtr + k))
    (h : BestInv isCP X Y bestPtr Checked m1) :
    BestInv isCP X Y bestPtr Checked m2 := by
  have h0 : m2 bestPtr = m1 bestPtr := by simpa using (heq 0 (by omega)).symm
  have h1 : m2 (bestPtr + 1) = m1 (bestPtr + 1) := (heq 1 (by omega)).symm
  have h2 : m2 (bestPtr + 2) = m1 (bestPtr + 2) := (heq 2 (by omega)).symm
  have h3 : m2 (bestPtr + 3) = m1 (bestPtr + 3) := (heq 3 (by omega)).symm
  cases isCP <;> simpa [BestInv, h0, h1, h2, h3] using h

/-- `BestInv` is contravariant in `Checked`. -/
theorem BestInv_mono {isCP : Bool} {n d : ℕ} {X Y : Fin n → Fin d → Bool} {bestPtr : ℕ}
    {C1 C2 : Fin n → Fin n → Prop} {mem : ℕ → ℕ}
    (hsub : ∀ i j, C1 i j → C2 i j) (h : BestInv isCP X Y bestPtr C2 mem) :
    BestInv isCP X Y bestPtr C1 mem := by
  cases isCP
  · simp only [BestInv, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact ⟨h.1, h.2.1, fun i j hc => h.2.2 i j (hsub i j hc)⟩
  · simp only [BestInv, ↓reduceIte] at h ⊢
    exact ⟨h.1, h.2.1, fun i j hc => h.2.2 i j (hsub i j hc)⟩

/-- Explicit characterization of `BestInv false` (OV mode). -/
theorem BestInv_false_iff {n d : ℕ} {X Y : Fin n → Fin d → Bool} {bestPtr : ℕ}
    {Checked : Fin n → Fin n → Prop} {mem : ℕ → ℕ} :
    BestInv false X Y bestPtr Checked mem ↔
      (mem bestPtr = 0 ∨ mem bestPtr = 1) ∧
      (mem bestPtr = 1 →
        ∃ i j : Fin n, mem (bestPtr + 2) = i.val ∧ mem (bestPtr + 3) = j.val ∧
          bitInnerProd (X i) (Y j) = 0) ∧
      (∀ i j : Fin n, Checked i j → bitInnerProd (X i) (Y j) = 0 → mem bestPtr = 1) :=
  Iff.rfl

/-- Explicit characterization of `BestInv true` (CP mode). -/
theorem BestInv_true_iff {n d : ℕ} {X Y : Fin n → Fin d → Bool} {bestPtr : ℕ}
    {Checked : Fin n → Fin n → Prop} {mem : ℕ → ℕ} :
    BestInv true X Y bestPtr Checked mem ↔
      mem (bestPtr + 1) ≤ d + 1 ∧
      (mem (bestPtr + 1) ≤ d →
        ∃ i j : Fin n, mem (bestPtr + 2) = i.val ∧ mem (bestPtr + 3) = j.val ∧
          mem (bestPtr + 1) = hammingDist (X i) (Y j)) ∧
      (∀ i j : Fin n, Checked i j → mem (bestPtr + 1) ≤ hammingDist (X i) (Y j)) :=
  Iff.rfl

/-! ### 1. Realized `pairMetricProg`: computes `bitInnerProd` or `hammingDist` in `O(d)` steps -/

/-- One coordinate step computing either `a * b` (OV) or `[a ≠ b]` (CP). -/
def pairMetricStep : Bool → (ℕ × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | false, x => do
    let xAddr := Prod.fst (Prod.fst x)
    let yAddr := Prod.snd (Prod.fst x)
    let k := Prod.fst (Prod.snd x)
    let acc := Prod.snd (Prod.snd x)
    let a ← Memory.read (xAddr + k)
    let b ← Memory.read (yAddr + k)
    pure (k + 1, acc + a * b)
  | true, x => do
    let xAddr := Prod.fst (Prod.fst x)
    let yAddr := Prod.snd (Prod.fst x)
    let k := Prod.fst (Prod.snd x)
    let acc := Prod.snd (Prod.snd x)
    let a ← Memory.read (xAddr + k)
    let b ← Memory.read (yAddr + k)
    pure (k + 1, acc + if a = b then 0 else 1)

/-- Safety predicate for `pairMetricStep`. -/
abbrev PairMetricStepSafe (isCP : Bool) (w : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let xAddr := Prod.fst (Prod.fst x)
  let yAddr := Prod.snd (Prod.fst x)
  let k := Prod.fst (Prod.snd x)
  let acc := Prod.snd (Prod.snd x)
  let a := s.mem (xAddr + k)
  let b := s.mem (yAddr + k)
  Fits w (xAddr + k) ∧ Fits w (yAddr + k) ∧ Fits w (k + 1) ∧ Fits w 1 ∧
  if isCP then Fits w (acc + if a = b then 0 else 1)
  else Fits w (a * b) ∧ Fits w (acc + a * b)

theorem pairMetricStep_realizes (isCP : Bool) :
    Realizes .exact (pairMetricStep isCP)
      (appendWords (appendWords wordWords wordWords) (appendWords wordWords wordWords))
      (appendWords wordWords wordWords) (PairMetricStepSafe isCP) (fun _ _ => 0) := by
  cases isCP
  · unfold pairMetricStep
    realize
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.2.2
  · unfold pairMetricStep
    realize
    all_goals first
      | exact h.1
      | exact h.2.1
      | exact h.2.2.1
      | (have := h.2.2.2.2; simp_all)

/-- Computes `bitInnerProd` (`isCP = false`) or `hammingDist` (`isCP = true`) of two `d`-bit
vectors stored at `xAddr` and `yAddr`. -/
def pairMetricProg (isCP : Bool) (p : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let res ← iterate (pairMetricStep isCP) (Prod.fst p) (Prod.snd p) (0, 0)
  pure (Prod.snd res)

/-- Safety predicate for `pairMetricProg`. -/
abbrev PairMetricSafe (isCP : Bool) (w : ℕ) (p : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  iterationSafe (pairMetricStep isCP) (PairMetricStepSafe isCP) w (Prod.fst p) (Prod.snd p) (0, 0) s

theorem pairMetricProg_realizes (isCP : Bool) :
    Realizes .exact (pairMetricProg isCP)
      (appendWords (appendWords wordWords wordWords) wordWords) wordWords
      (PairMetricSafe isCP) (fun p _ => Prod.snd p) := by
  unfold pairMetricProg
  realize [pairMetricStep_realizes isCP]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
  · rw [iterationWork_zero]

/-- Exact specification of `pairMetricProg`. -/
theorem pairMetricProg_spec (isCP : Bool) {w d : ℕ} (xAddr yAddr : ℕ)
    (u v : Fin d → Bool) (s₀ : Memory.State)
    (hfrX : xAddr + d ≤ s₀.frontier) (hfrY : yAddr + d ≤ s₀.frontier)
    (hu : ∀ k : Fin d, s₀.mem (xAddr + k.val) = if u k then 1 else 0)
    (hv : ∀ k : Fin d, s₀.mem (yAddr + k.val) = if v k then 1 else 0)
    (hfit : Fits w (xAddr + yAddr + d + 4)) :
    PairMetricSafe isCP w ((xAddr, yAddr), d) s₀ ∧
    (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (pairMetricProg isCP ((xAddr, yAddr), d))) ∧
    memoryCost (pairMetricProg isCP ((xAddr, yAddr), d)) s₀ ≤ 2 * d ∧
    (Memory.spec 0).clientState s₀ (pairMetricProg isCP ((xAddr, yAddr), d)) = s₀ ∧
    (Memory.spec 0).clientResult s₀ (pairMetricProg isCP ((xAddr, yAddr), d)) =
      if isCP then hammingDist u v else bitInnerProd u v := by
  let term : ℕ → ℕ := fun k =>
    if hk : k < d then
      if isCP then (if u ⟨k, hk⟩ != v ⟨k, hk⟩ then 1 else 0)
      else (if u ⟨k, hk⟩ && v ⟨k, hk⟩ then 1 else 0)
    else 0
  have hterm_le : ∀ k, term k ≤ 1 := fun k => by
    dsimp only [term]; split_ifs <;> omega
  let Inv : ℕ → ℕ × ℕ → Memory.State → Prop := fun kDone p st =>
    s₀ = st ∧ (kDone, ∑ k ∈ Finset.range kDone, term k) = p
  have hit := iterate_spec_full (pairMetricStep isCP) (PairMetricStepSafe isCP) (fun _ _ => 0)
    (xAddr, yAddr) 2 0 d Inv
    (fun k hk p st hinv => by
      rcases hinv with ⟨rfl, rfl⟩
      have ha : s₀.mem (xAddr + k) = if u ⟨k, hk⟩ then 1 else 0 := hu ⟨k, hk⟩
      have hb : s₀.mem (yAddr + k) = if v ⟨k, hk⟩ then 1 else 0 := hv ⟨k, hk⟩
      have hacc_le : ∑ i ∈ Finset.range k, term i ≤ k := by
        calc ∑ i ∈ Finset.range k, term i ≤ ∑ _i ∈ Finset.range k, 1 :=
              Finset.sum_le_sum fun i _ => hterm_le i
          _ = k := by simp
      have hinc_eq :
          (if isCP then (if s₀.mem (xAddr + k) = s₀.mem (yAddr + k) then 0 else 1)
            else s₀.mem (xAddr + k) * s₀.mem (yAddr + k)) = term k := by
        dsimp only [term]
        rw [dite_eq_left hk, ha, hb]
        cases isCP <;> cases u ⟨k, hk⟩ <;> cases v ⟨k, hk⟩ <;> decide
      have hmul_le : s₀.mem (xAddr + k) * s₀.mem (yAddr + k) ≤ 1 := by
        rw [ha, hb]; cases u ⟨k, hk⟩ <;> cases v ⟨k, hk⟩ <;> decide
      have hsafe : PairMetricStepSafe isCP w ((xAddr, yAddr), (k, ∑ i ∈ Finset.range k, term i))
          s₀ := by
        dsimp only [PairMetricStepSafe]
        refine ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), ?_⟩
        cases isCP
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩
        · simp only [↓reduceIte]
          split_ifs <;> exact hfit.of_le (by omega)
      have hstep_eq : pairMetricStep isCP ((xAddr, yAddr), (k, ∑ i ∈ Finset.range k, term i)) =
          (Memory.read (xAddr + k) >>= fun a =>
            Memory.read (yAddr + k) >>= fun b =>
            if isCP then pure (k + 1, (∑ i ∈ Finset.range k, term i) + if a = b then 0 else 1)
            else pure (k + 1, (∑ i ∈ Finset.range k, term i) + a * b)) := by
        cases isCP <;> rfl
      refine ⟨hsafe, ?_, ?_, le_rfl, ?_⟩
      · rw [hstep_eq]
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
        cases isCP <;> exact validHistory_pure w _ _
      · rw [hstep_eq, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
        cases isCP <;> simp [memoryCost_pure]
      · rw [hstep_eq, StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
          StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
          StateTransitionSpec.clientState_bind, clientResult_read, clientState_read,
          StateTransitionSpec.clientState_bind, clientResult_read, clientState_read]
        cases isCP
        · simp only [Bool.false_eq_true, ↓reduceIte] at hinc_eq ⊢
          rw [StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure,
            hinc_eq]
          dsimp only [Inv]; rw [Finset.sum_range_succ]; exact ⟨rfl, rfl⟩
        · simp only [↓reduceIte] at hinc_eq ⊢
          rw [StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure,
            hinc_eq]
          dsimp only [Inv]; rw [Finset.sum_range_succ]; exact ⟨rfl, rfl⟩)
    (0, 0) s₀ ⟨rfl, by simp⟩
  have hsum_eq : ∑ k ∈ Finset.range d, term k =
      if isCP then hammingDist u v else bitInnerProd u v := by
    rw [← Fin.sum_univ_eq_sum_range]
    cases isCP
    · simp only [Bool.false_eq_true, ↓reduceIte, term, Fin.is_lt, dite_true, bitInnerProd_eq_sum]
    · simp only [↓reduceIte, term, Fin.is_lt, dite_true]
      have hcast : ((∑ x : Fin d, if u x != v x then (1 : ℕ) else 0 : ℕ) : ℝ) =
          (hammingDist u v : ℝ) := by
        rw [hammingDist_cast, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      exact_mod_cast hcast
  have hprog_eq : pairMetricProg isCP ((xAddr, yAddr), d) =
      (iterate (pairMetricStep isCP) (xAddr, yAddr) d (0, 0) >>= fun res => pure (Prod.snd res)) :=
    rfl
  refine ⟨hit.1, ?_, ?_, ?_, ?_⟩
  · rw [hprog_eq]; exact validHistory_bind_step hit.2.1 (validHistory_pure w _ _)
  · rw [hprog_eq, memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have h1 := hit.2.2.1; omega
  · rw [hprog_eq, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    exact hit.2.2.2.2.1.symm
  · rw [hprog_eq, StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
      ← hit.2.2.2.2.2, hsum_eq]

/-! ### 2. Realized `checkPairProg`: checks `(iAbs, jAbs)` and updates `[bestPtr, bestPtr + 4)` -/

/-- Environment for checking pairs against `X` and `Y` and updating `[bestPtr, bestPtr + 4)`. -/
structure CheckPairEnv where
  /-- Number of input vectors `n`. -/ n : ℕ
  /-- Ambient vector dimension `d`. -/ d : ℕ
  /-- Base address of the 4-word best-pair metadata block. -/ bestPtr : ℕ

/-- Word encoding of `CheckPairEnv`. -/
word_enc_structure encCheckPairEnv : CheckPairEnv where
  n : wordWords, d : wordWords, bestPtr : wordWords

/-- Computes the metric of `(X[iAbs], Y[jAbs])` and updates `[bestPtr, bestPtr + 4)`. -/
def checkPairProg : Bool → CheckPairEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | false, x => do
    let env := Prod.fst x
    let iAbs := Prod.fst (Prod.snd x)
    let jAbs := Prod.snd (Prod.snd x)
    let m ← pairMetricProg false ((3 + iAbs * env.d, 3 + env.n * env.d + jAbs * env.d), env.d)
    if m = 0 then
      Memory.write env.bestPtr 1
      Memory.write (env.bestPtr + 2) iAbs
      Memory.write (env.bestPtr + 3) jAbs
      pure 1
    else pure 0
  | true, x => do
    let env := Prod.fst x
    let iAbs := Prod.fst (Prod.snd x)
    let jAbs := Prod.snd (Prod.snd x)
    let m ← pairMetricProg true ((3 + iAbs * env.d, 3 + env.n * env.d + jAbs * env.d), env.d)
    let cur ← Memory.read (env.bestPtr + 1)
    if m < cur then
      Memory.write (env.bestPtr + 1) m
      Memory.write (env.bestPtr + 2) iAbs
      Memory.write (env.bestPtr + 3) jAbs
      pure 1
    else pure 0

/-- Safety predicate for `checkPairProg`. -/
abbrev CheckPairSafe (isCP : Bool) (w : ℕ) (x : CheckPairEnv × (ℕ × ℕ)) (s : Memory.State) :
    Prop :=
  let env := Prod.fst x
  let iAbs := Prod.fst (Prod.snd x)
  let jAbs := Prod.snd (Prod.snd x)
  Fits w 3 ∧ Fits w 2 ∧ Fits w 1 ∧
  Fits w (iAbs * env.d) ∧ Fits w (3 + iAbs * env.d) ∧
  Fits w (env.n * env.d) ∧ Fits w (3 + env.n * env.d) ∧
  Fits w (jAbs * env.d) ∧ Fits w (3 + env.n * env.d + jAbs * env.d) ∧
  Fits w (env.bestPtr + 3) ∧
  PairMetricSafe isCP w ((3 + iAbs * env.d, 3 + env.n * env.d + jAbs * env.d), env.d) s

theorem checkPairProg_realizes (isCP : Bool) :
    Realizes .exact (checkPairProg isCP)
      (appendWords encCheckPairEnv (appendWords wordWords wordWords)) wordWords
      (CheckPairSafe isCP) (fun x _ => (Prod.fst x).d) := by
  cases isCP
  · unfold checkPairProg
    realize [pairMetricProg_realizes false]
    all_goals first
      | exact h.2.2.1
      | exact h.2.2.2.2.1
      | exact h.2.2.2.2.2.2.2.2.1
      | exact h.2.2.2.2.2.2.2.2.2.1
      | exact h.2.2.2.2.2.2.2.2.2.1.of_le (by omega)
      | exact h.2.2.2.2.2.2.2.2.2.2
  · unfold checkPairProg
    realize [pairMetricProg_realizes true]
    all_goals first
      | exact h.2.2.1
      | exact h.2.2.2.2.1
      | exact h.2.2.2.2.2.2.2.2.1
      | exact h.2.2.2.2.2.2.2.2.2.1
      | exact h.2.2.2.2.2.2.2.2.2.1.of_le (by omega)
      | exact h.2.2.2.2.2.2.2.2.2.2

/-- Exact specification of `checkPairProg`. -/
theorem checkPairProg_spec (isCP : Bool) {w n d bestPtr : ℕ}
    (X Y : Fin n → Fin d → Bool) (i₀ j₀ : Fin n)
    (Checked : Fin n → Fin n → Prop) (s₀ : Memory.State)
    (hXY_disj : 3 + 2 * (n * d) ≤ bestPtr)
    (hfr : bestPtr + 4 ≤ s₀.frontier)
    (hX_mem : ∀ (i : Fin n) (k : Fin d), s₀.mem (3 + i.val * d + k.val) = if X i k then 1 else 0)
    (hY_mem : ∀ (j : Fin n) (k : Fin d),
      s₀.mem (3 + n * d + j.val * d + k.val) = if Y j k then 1 else 0)
    (hbest : BestInv isCP X Y bestPtr Checked s₀.mem)
    (hfit : Fits w (2 * bestPtr + n + d + 16)) :
    let env : CheckPairEnv := ⟨n, d, bestPtr⟩
    CheckPairSafe isCP w (env, (i₀.val, j₀.val)) s₀ ∧
    (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (checkPairProg isCP (env, (i₀.val, j₀.val)))) ∧
    memoryCost (checkPairProg isCP (env, (i₀.val, j₀.val))) s₀ ≤ 2 * d + 4 ∧
    let s' := (Memory.spec 0).clientState s₀ (checkPairProg isCP (env, (i₀.val, j₀.val)))
    s'.frontier = s₀.frontier ∧
    (∀ a, a < bestPtr ∨ bestPtr + 4 ≤ a → s'.mem a = s₀.mem a) ∧
    BestInv isCP X Y bestPtr (fun i j => Checked i j ∨ (i = i₀ ∧ j = j₀)) s'.mem := by
  dsimp only
  let env : CheckPairEnv := ⟨n, d, bestPtr⟩
  have hi_mul : (i₀.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d i₀.isLt
  have hj_mul : (j₀.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d j₀.isLt
  rw [Nat.add_one_mul] at hi_mul hj_mul
  have hpm := pairMetricProg_spec isCP (3 + i₀.val * d) (3 + n * d + j₀.val * d)
    (X i₀) (Y j₀) s₀ (by omega) (by omega) (hX_mem i₀) (hY_mem j₀) (hfit.of_le (by omega))
  have hsafe : CheckPairSafe isCP w (env, (i₀.val, j₀.val)) s₀ := by
    dsimp only [CheckPairSafe, env]
    exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
      hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
      hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
      hfit.of_le (by omega), hpm.1⟩
  cases isCP
  · have hprog_eq : checkPairProg false (env, (i₀.val, j₀.val)) =
        (pairMetricProg false ((3 + i₀.val * d, 3 + n * d + j₀.val * d), d) >>= fun m =>
          if m = 0 then
            Memory.write bestPtr 1 >>= fun _ =>
            Memory.write (bestPtr + 2) i₀.val >>= fun _ =>
            Memory.write (bestPtr + 3) j₀.val >>= fun _ => pure 1
          else pure 0) := rfl
    have hpm_res : (Memory.spec 0).clientResult s₀
        (pairMetricProg false ((3 + i₀.val * d, 3 + n * d + j₀.val * d), d)) =
        bitInnerProd (X i₀) (Y j₀) := by simpa using hpm.2.2.2.2
    refine ⟨hsafe, ?_, ?_, ?_⟩
    · rw [hprog_eq]
      refine validHistory_bind_step hpm.2.1 ?_
      rw [clientState_width, hpm.2.2.2.1, clientResult_width, hpm_res]
      split_ifs
      · exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
          (validHistory_pure w _ _)))
      · exact validHistory_pure w _ _
    · rw [hprog_eq, memoryCost_bind', clientState_width 0, hpm.2.2.2.1, clientResult_width,
        hpm_res]
      have h1 := hpm.2.2.1
      split_ifs
      · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
          memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
      · rw [memoryCost_pure]; omega
    · rw [hprog_eq, StateTransitionSpec.clientState_bind, hpm.2.2.2.1, hpm_res]
      simp only [BestInv, Bool.false_eq_true, ↓reduceIte] at hbest ⊢
      by_cases hz : bitInnerProd (X i₀) (Y j₀) = 0
      · rw [ite_eq_left hz, StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
        refine ⟨rfl, fun a ha => ?_, Or.inr (by
            dsimp only
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self]),
          fun _ => ⟨i₀, j₀, by
            dsimp only
            rw [Function.update_of_ne (by omega), Function.update_self], by
            dsimp only; exact Function.update_self _ _ _, hz⟩,
          fun _ _ _ _ => by
            dsimp only
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self]⟩
        dsimp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      · rw [ite_eq_right hz, StateTransitionSpec.clientState_pure]
        refine ⟨rfl, fun _ _ => rfl, hbest.1, hbest.2.1, fun i j hc hbip => ?_⟩
        rcases hc with hc | ⟨rfl, rfl⟩
        · exact hbest.2.2 i j hc hbip
        · exact absurd hbip hz
  · have hprog_eq : checkPairProg true (env, (i₀.val, j₀.val)) =
        (pairMetricProg true ((3 + i₀.val * d, 3 + n * d + j₀.val * d), d) >>= fun m =>
          Memory.read (bestPtr + 1) >>= fun cur =>
          if m < cur then
            Memory.write (bestPtr + 1) m >>= fun _ =>
            Memory.write (bestPtr + 2) i₀.val >>= fun _ =>
            Memory.write (bestPtr + 3) j₀.val >>= fun _ => pure 1
          else pure 0) := rfl
    have hpm_res : (Memory.spec 0).clientResult s₀
        (pairMetricProg true ((3 + i₀.val * d, 3 + n * d + j₀.val * d), d)) =
        hammingDist (X i₀) (Y j₀) := by simpa using hpm.2.2.2.2
    have hhd_le : hammingDist (X i₀) (Y j₀) ≤ d := hammingDist_le (X i₀) (Y j₀)
    refine ⟨hsafe, ?_, ?_, ?_⟩
    · rw [hprog_eq]
      refine validHistory_bind_step hpm.2.1 ?_
      rw [clientState_width, hpm.2.2.2.1, clientResult_width, hpm_res]
      refine validHistory_read_bind (by omega) ?_
      split_ifs
      · exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
          (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
          (validHistory_pure w _ _)))
      · exact validHistory_pure w _ _
    · rw [hprog_eq, memoryCost_bind', clientState_width 0, hpm.2.2.2.1, clientResult_width,
        hpm_res, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
      have h1 := hpm.2.2.1
      split_ifs
      · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
          memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
      · rw [memoryCost_pure]; omega
    · rw [hprog_eq, StateTransitionSpec.clientState_bind, hpm.2.2.2.1, hpm_res,
        StateTransitionSpec.clientState_bind, clientResult_read, clientState_read]
      simp only [BestInv, ↓reduceIte] at hbest ⊢
      by_cases hlt : hammingDist (X i₀) (Y j₀) < s₀.mem (bestPtr + 1)
      · rw [ite_eq_left hlt, StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
        have hm1 : (Function.update (Function.update (Function.update s₀.mem (bestPtr + 1)
            (hammingDist (X i₀) (Y j₀))) (bestPtr + 2) i₀.val) (bestPtr + 3) j₀.val)
            (bestPtr + 1) = hammingDist (X i₀) (Y j₀) := by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
        refine ⟨rfl, fun a ha => ?_, by dsimp only; rw [hm1]; omega, fun _ => ⟨i₀, j₀, by
            dsimp only; rw [Function.update_of_ne (by omega), Function.update_self], by
            dsimp only; exact Function.update_self _ _ _, by dsimp only; exact hm1⟩,
          fun i j hc => ?_⟩
        · dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
        · dsimp only; rw [hm1]
          rcases hc with hc | ⟨rfl, rfl⟩
          · have := hbest.2.2 i j hc; omega
          · exact le_rfl
      · rw [ite_eq_right hlt, StateTransitionSpec.clientState_pure]
        refine ⟨rfl, fun _ _ => rfl, hbest.1, hbest.2.1, fun i j hc => ?_⟩
        rcases hc with hc | ⟨rfl, rfl⟩
        · exact hbest.2.2 i j hc
        · omega

/-! ### 3. Realized `bruteGroupProg`: verifies one `s`-vector group against `Y[jAbs]` -/

/-- Environment for `bruteGroupProg`. -/
structure BruteGroupEnv where
  /-- Number of input vectors `n`. -/ n : ℕ
  /-- Ambient vector dimension `d`. -/ d : ℕ
  /-- Group size `s`. -/ s : ℕ
  /-- Group index `i < N`. -/ i : ℕ
  /-- Absolute `Y`-vector index `jAbs < n`. -/ jAbs : ℕ
  /-- Base address of the best-pair metadata block. -/ bestPtr : ℕ

/-- Word encoding of `BruteGroupEnv`. -/
word_enc_structure encBruteGroupEnv : BruteGroupEnv where
  n : wordWords, d : wordWords, s : wordWords, i : wordWords, jAbs : wordWords, bestPtr : wordWords

/-- One step checking `(i * s + l, jAbs)`. -/
def bruteGroupStep (isCP : Bool) (x : BruteGroupEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let l := Prod.snd x
  let _ ← checkPairProg isCP (⟨env.n, env.d, env.bestPtr⟩, (env.i * env.s + l, env.jAbs))
  pure (l + 1)

/-- Safety predicate for `bruteGroupStep`. -/
abbrev BruteGroupStepSafe (isCP : Bool) (w : ℕ) (x : BruteGroupEnv × ℕ) (s : Memory.State) :
    Prop :=
  let env := Prod.fst x
  let l := Prod.snd x
  Fits w (env.i * env.s) ∧ Fits w (env.i * env.s + l) ∧ Fits w (l + 1) ∧
  CheckPairSafe isCP w (⟨env.n, env.d, env.bestPtr⟩, (env.i * env.s + l, env.jAbs)) s

theorem bruteGroupStep_realizes (isCP : Bool) :
    Realizes .exact (bruteGroupStep isCP) (appendWords encBruteGroupEnv wordWords) wordWords
      (BruteGroupStepSafe isCP) (fun x _ => (Prod.fst x).d) := by
  unfold bruteGroupStep
  realize [checkPairProg_realizes isCP]
  all_goals first
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2

/-- Verifies all `s` vectors in group `i` against `Y[jAbs]`. -/
def bruteGroupProg (isCP : Bool) (env : BruteGroupEnv) : Memory.Prog ℕ :=
  iterate (bruteGroupStep isCP) env env.s 0

/-- Safety predicate for `bruteGroupProg`. -/
abbrev BruteGroupSafe (isCP : Bool) (w : ℕ) (env : BruteGroupEnv) (s : Memory.State) : Prop :=
  iterationSafe (bruteGroupStep isCP) (BruteGroupStepSafe isCP) w env env.s 0 s

theorem bruteGroupProg_realizes (isCP : Bool) :
    Realizes .exact (bruteGroupProg isCP) encBruteGroupEnv wordWords
      (BruteGroupSafe isCP) (fun env _ => env.s * (env.d + 1)) := by
  unfold bruteGroupProg
  realize [bruteGroupStep_realizes isCP]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
  · dsimp only
    rw [iterationWork_congr_env (w2 := fun _ _ => d.d) (fun _ _ => rfl), iterationWork_const]

/-- Exact specification of `bruteGroupProg`. -/
theorem bruteGroupProg_spec (isCP : Bool) {w n d s i jAbs bestPtr : ℕ}
    (X Y : Fin n → Fin d → Bool) (Checked : Fin n → Fin n → Prop) (s₀ : Memory.State)
    (hi_end : (i + 1) * s ≤ n) (hj : jAbs < n)
    (hXY_disj : 3 + 2 * (n * d) ≤ bestPtr)
    (hfr : bestPtr + 4 ≤ s₀.frontier)
    (hX_mem : ∀ (a : Fin n) (k : Fin d), s₀.mem (3 + a.val * d + k.val) = if X a k then 1 else 0)
    (hY_mem : ∀ (b : Fin n) (k : Fin d),
      s₀.mem (3 + n * d + b.val * d + k.val) = if Y b k then 1 else 0)
    (hbest : BestInv isCP X Y bestPtr Checked s₀.mem)
    (hfit : Fits w (2 * bestPtr + n + d + 16)) :
    let env : BruteGroupEnv := ⟨n, d, s, i, jAbs, bestPtr⟩
    BruteGroupSafe isCP w env s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (bruteGroupProg isCP env)) ∧
    memoryCost (bruteGroupProg isCP env) s₀ ≤ s * (2 * d + 4) ∧
    let s' := (Memory.spec 0).clientState s₀ (bruteGroupProg isCP env)
    s'.frontier = s₀.frontier ∧
    (∀ a, a < bestPtr ∨ bestPtr + 4 ≤ a → s'.mem a = s₀.mem a) ∧
    BestInv isCP X Y bestPtr
      (fun a b => Checked a b ∨ (b.val = jAbs ∧ i * s ≤ a.val ∧ a.val < (i + 1) * s)) s'.mem := by
  dsimp only
  let env : BruteGroupEnv := ⟨n, d, s, i, jAbs, bestPtr⟩
  rw [Nat.add_one_mul] at hi_end
  let Inv : ℕ → ℕ → Memory.State → Prop := fun lDone lCur st =>
    lDone = lCur ∧ st.frontier = s₀.frontier ∧
    (∀ a, a < bestPtr ∨ bestPtr + 4 ≤ a → st.mem a = s₀.mem a) ∧
    BestInv isCP X Y bestPtr
      (fun a b => Checked a b ∨ (b.val = jAbs ∧ i * s ≤ a.val ∧ a.val < i * s + lDone)) st.mem
  have hit := iterate_spec_full (bruteGroupStep isCP) (BruteGroupStepSafe isCP)
    (fun x _ => (Prod.fst x).d) env (2 * d + 4) d s Inv
    (fun l hl lCur st ⟨rfl, hfr', hout', hbest'⟩ => by
      have hcp := checkPairProg_spec isCP X Y ⟨i * s + l, by omega⟩ ⟨jAbs, hj⟩
        (fun a b => Checked a b ∨ (b.val = jAbs ∧ i * s ≤ a.val ∧ a.val < i * s + l)) st
        hXY_disj (by omega)
        (fun a k => by
          have ha_mul : (a.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d a.isLt
          rw [Nat.add_one_mul] at ha_mul
          rw [hout' _ (Or.inl (by omega))]; exact hX_mem a k)
        (fun b k => by
          have hb_mul : (b.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d b.isLt
          rw [Nat.add_one_mul] at hb_mul
          rw [hout' _ (Or.inl (by omega))]; exact hY_mem b k)
        hbest' hfit
      have hstep_eq : bruteGroupStep isCP (env, l) =
          (checkPairProg isCP (⟨n, d, bestPtr⟩, (i * s + l, jAbs)) >>= fun _ => pure (l + 1)) := rfl
      refine ⟨⟨hfit.of_le (by dsimp only [env]; omega), hfit.of_le (by dsimp only [env]; omega),
          hfit.of_le (by omega), hcp.1⟩, ?_, ?_, le_rfl, ?_⟩
      · rw [hstep_eq]; exact validHistory_bind_step hcp.2.1 (validHistory_pure w _ _)
      · rw [hstep_eq, memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hcp.2.2.1
      · rw [hstep_eq, StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
          StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
        refine ⟨rfl, hcp.2.2.2.1.trans hfr',
          fun a ha => (hcp.2.2.2.2.1 a ha).trans (hout' a ha), ?_⟩
        refine BestInv_mono ?_ hcp.2.2.2.2.2
        intro a b hab
        rcases hab with hc | ⟨hb, ha1, ha2⟩
        · exact Or.inl (Or.inl hc)
        · by_cases heq : a.val = i * s + l
          · exact Or.inr ⟨Fin.ext heq, Fin.ext hb⟩
          · exact Or.inl (Or.inr ⟨hb, ha1, by omega⟩))
    0 s₀ ⟨rfl, rfl, fun _ _ => rfl, BestInv_mono (fun a b h => by
      rcases h with h | ⟨_, h1, h2⟩
      · exact h
      · omega) hbest⟩
  obtain ⟨_, hfr', hout', hbest'⟩ := hit.2.2.2.2
  refine ⟨hit.1, hit.2.1, hit.2.2.1, hfr', hout', ?_⟩
  refine BestInv_mono (fun a b hab => ?_) hbest'
  rcases hab with hc | ⟨hb, ha1, ha2⟩
  · exact Or.inl hc
  · rw [Nat.add_one_mul] at ha2; exact Or.inr ⟨hb, ha1, ha2⟩

/-! ### 4. Realized `bruteRectProg`: verifies `[iStart, iStart+iLen) × [jStart, jStart+jLen)` -/

/-- Environment for the inner loop of `bruteRectProg`. -/
structure BruteRectRowEnv where
  /-- Number of input vectors `n`. -/ n : ℕ
  /-- Ambient vector dimension `d`. -/ d : ℕ
  /-- Base address of the best-pair metadata block. -/ bestPtr : ℕ
  /-- Fixed `X`-vector index `iAbs < n`. -/ iAbs : ℕ
  /-- Starting `Y`-vector index `jStart`. -/ jStart : ℕ

/-- Word encoding of `BruteRectRowEnv`. -/
word_enc_structure encBruteRectRowEnv : BruteRectRowEnv where
  n : wordWords, d : wordWords, bestPtr : wordWords, iAbs : wordWords, jStart : wordWords

/-- One inner step checking `(iAbs, jStart + dj)`. -/
def bruteRectInnerStep (isCP : Bool) (x : BruteRectRowEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let dj := Prod.snd x
  let _ ← checkPairProg isCP (⟨env.n, env.d, env.bestPtr⟩, (env.iAbs, env.jStart + dj))
  pure (dj + 1)

/-- Safety predicate for `bruteRectInnerStep`. -/
abbrev BruteRectInnerSafe (isCP : Bool) (w : ℕ) (x : BruteRectRowEnv × ℕ) (s : Memory.State) :
    Prop :=
  let env := Prod.fst x
  let dj := Prod.snd x
  Fits w (env.jStart + dj) ∧ Fits w (dj + 1) ∧
  CheckPairSafe isCP w (⟨env.n, env.d, env.bestPtr⟩, (env.iAbs, env.jStart + dj)) s

theorem bruteRectInnerStep_realizes (isCP : Bool) :
    Realizes .exact (bruteRectInnerStep isCP) (appendWords encBruteRectRowEnv wordWords) wordWords
      (BruteRectInnerSafe isCP) (fun x _ => (Prod.fst x).d) := by
  unfold bruteRectInnerStep
  realize [checkPairProg_realizes isCP]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2

/-- Environment for `bruteRectProg`. -/
structure BruteRectEnv where
  /-- Number of input vectors `n`. -/ n : ℕ
  /-- Ambient vector dimension `d`. -/ d : ℕ
  /-- Starting `X`-vector index `iStart`. -/ iStart : ℕ
  /-- Number of `X` indices to scan. -/ iLen : ℕ
  /-- Starting `Y`-vector index `jStart`. -/ jStart : ℕ
  /-- Number of `Y` indices to scan. -/ jLen : ℕ
  /-- Base address of the best-pair metadata block. -/ bestPtr : ℕ

/-- Word encoding of `BruteRectEnv`. -/
word_enc_structure encBruteRectEnv : BruteRectEnv where
  n : wordWords, d : wordWords, iStart : wordWords, iLen : wordWords,
  jStart : wordWords, jLen : wordWords, bestPtr : wordWords

/-- One outer row step checking row `iStart + di` against `[jStart, jStart + jLen)`. -/
def bruteRectOuterStep (isCP : Bool) (x : BruteRectEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let di := Prod.snd x
  let _ ← iterate (bruteRectInnerStep isCP)
    ⟨env.n, env.d, env.bestPtr, env.iStart + di, env.jStart⟩ env.jLen 0
  pure (di + 1)

/-- Safety predicate for `bruteRectOuterStep`. -/
abbrev BruteRectOuterSafe (isCP : Bool) (w : ℕ) (x : BruteRectEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let di := Prod.snd x
  Fits w (env.iStart + di) ∧ Fits w (di + 1) ∧
  iterationSafe (bruteRectInnerStep isCP) (BruteRectInnerSafe isCP) w
    ⟨env.n, env.d, env.bestPtr, env.iStart + di, env.jStart⟩ env.jLen 0 s

theorem bruteRectOuterStep_realizes (isCP : Bool) :
    Realizes .exact (bruteRectOuterStep isCP) (appendWords encBruteRectEnv wordWords) wordWords
      (BruteRectOuterSafe isCP) (fun x _ => (Prod.fst x).jLen * ((Prod.fst x).d + 1)) := by
  unfold bruteRectOuterStep
  realize [bruteRectInnerStep_realizes isCP]
  · exact iterationSafe_imp h.2.2 (fun _ => rfl) (fun _ _ hs => ⟨h.1, hs⟩)
  · exact h.2.1
  · rw [iterationWork_const]

/-- Verifies all pairs in `[iStart, iStart + iLen) × [jStart, jStart + jLen)`. -/
def bruteRectProg (isCP : Bool) (env : BruteRectEnv) : Memory.Prog ℕ :=
  iterate (bruteRectOuterStep isCP) env env.iLen 0

/-- Safety predicate for `bruteRectProg`. -/
abbrev BruteRectSafe (isCP : Bool) (w : ℕ) (env : BruteRectEnv) (s : Memory.State) : Prop :=
  iterationSafe (bruteRectOuterStep isCP) (BruteRectOuterSafe isCP) w env env.iLen 0 s

theorem bruteRectProg_realizes (isCP : Bool) :
    Realizes .exact (bruteRectProg isCP) encBruteRectEnv wordWords
      (BruteRectSafe isCP) (fun env _ => env.iLen * (env.jLen * (env.d + 1) + 1)) := by
  unfold bruteRectProg
  realize [bruteRectOuterStep_realizes isCP]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
  · dsimp only
    rw [iterationWork_congr_env (w2 := fun _ _ => d.jLen * (d.d + 1)) (fun _ _ => rfl),
      iterationWork_const]

/-- Exact specification of `bruteRectProg`. -/
theorem bruteRectProg_spec (isCP : Bool) {w n d iStart iLen jStart jLen bestPtr : ℕ}
    (X Y : Fin n → Fin d → Bool) (Checked : Fin n → Fin n → Prop) (s₀ : Memory.State)
    (hi : iStart + iLen ≤ n) (hj : jStart + jLen ≤ n)
    (hXY_disj : 3 + 2 * (n * d) ≤ bestPtr)
    (hfr : bestPtr + 4 ≤ s₀.frontier)
    (hX_mem : ∀ (a : Fin n) (k : Fin d), s₀.mem (3 + a.val * d + k.val) = if X a k then 1 else 0)
    (hY_mem : ∀ (b : Fin n) (k : Fin d),
      s₀.mem (3 + n * d + b.val * d + k.val) = if Y b k then 1 else 0)
    (hbest : BestInv isCP X Y bestPtr Checked s₀.mem)
    (hfit : Fits w (2 * bestPtr + n + d + 16)) :
    let env : BruteRectEnv := ⟨n, d, iStart, iLen, jStart, jLen, bestPtr⟩
    BruteRectSafe isCP w env s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (bruteRectProg isCP env)) ∧
    memoryCost (bruteRectProg isCP env) s₀ ≤ iLen * (jLen * (2 * d + 4)) ∧
    let s' := (Memory.spec 0).clientState s₀ (bruteRectProg isCP env)
    s'.frontier = s₀.frontier ∧
    (∀ a, a < bestPtr ∨ bestPtr + 4 ≤ a → s'.mem a = s₀.mem a) ∧
    BestInv isCP X Y bestPtr
      (fun a b => Checked a b ∨
        (iStart ≤ a.val ∧ a.val < iStart + iLen ∧ jStart ≤ b.val ∧ b.val < jStart + jLen))
      s'.mem := by
  dsimp only
  let env : BruteRectEnv := ⟨n, d, iStart, iLen, jStart, jLen, bestPtr⟩
  let InvOut : ℕ → ℕ → Memory.State → Prop := fun diDone diCur st =>
    diDone = diCur ∧ st.frontier = s₀.frontier ∧
    (∀ a, a < bestPtr ∨ bestPtr + 4 ≤ a → st.mem a = s₀.mem a) ∧
    BestInv isCP X Y bestPtr
      (fun a b => Checked a b ∨
        (iStart ≤ a.val ∧ a.val < iStart + diDone ∧ jStart ≤ b.val ∧ b.val < jStart + jLen))
      st.mem
  have houter := iterate_spec_full (bruteRectOuterStep isCP) (BruteRectOuterSafe isCP)
    (fun x _ => (Prod.fst x).jLen * ((Prod.fst x).d + 1)) env (jLen * (2 * d + 4))
    (jLen * (d + 1)) iLen InvOut
    (fun di hdi diCur st ⟨rfl, hfr', hout', hbest'⟩ => by
      let rowEnv : BruteRectRowEnv := ⟨n, d, bestPtr, iStart + di, jStart⟩
      let InvIn : ℕ → ℕ → Memory.State → Prop := fun djDone djCur st1 =>
        djDone = djCur ∧ st1.frontier = s₀.frontier ∧
        (∀ a, a < bestPtr ∨ bestPtr + 4 ≤ a → st1.mem a = s₀.mem a) ∧
        BestInv isCP X Y bestPtr
          (fun a b => Checked a b ∨
            (iStart ≤ a.val ∧ a.val < iStart + di ∧ jStart ≤ b.val ∧ b.val < jStart + jLen) ∨
            (a.val = iStart + di ∧ jStart ≤ b.val ∧ b.val < jStart + djDone)) st1.mem
      have hinner := iterate_spec_full (bruteRectInnerStep isCP) (BruteRectInnerSafe isCP)
        (fun x _ => (Prod.fst x).d) rowEnv (2 * d + 4) d jLen InvIn
        (fun dj hdj djCur st1 ⟨rfl, hfr1, hout1, hbest1⟩ => by
          have hcp := checkPairProg_spec isCP X Y ⟨iStart + di, by omega⟩ ⟨jStart + dj, by omega⟩
            _ st1 hXY_disj (by omega)
            (fun a k => by
              have ha_mul : (a.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d a.isLt
              rw [Nat.add_one_mul] at ha_mul
              rw [hout1 _ (Or.inl (by omega))]; exact hX_mem a k)
            (fun b k => by
              have hb_mul : (b.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d b.isLt
              rw [Nat.add_one_mul] at hb_mul
              rw [hout1 _ (Or.inl (by omega))]; exact hY_mem b k)
            hbest1 hfit
          have hstep_i : bruteRectInnerStep isCP (rowEnv, dj) =
              (checkPairProg isCP (⟨n, d, bestPtr⟩, (iStart + di, jStart + dj)) >>= fun _ =>
                pure (dj + 1)) := rfl
          refine ⟨⟨hfit.of_le (by dsimp only [rowEnv]; omega), hfit.of_le (by omega), hcp.1⟩,
            ?_, ?_, le_rfl, ?_⟩
          · rw [hstep_i]; exact validHistory_bind_step hcp.2.1 (validHistory_pure w _ _)
          · rw [hstep_i, memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hcp.2.2.1
          · rw [hstep_i, StateTransitionSpec.clientResult_bind,
              StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_bind,
              StateTransitionSpec.clientState_pure]
            refine ⟨rfl, hcp.2.2.2.1.trans hfr1,
              fun a ha => (hcp.2.2.2.2.1 a ha).trans (hout1 a ha), ?_⟩
            refine BestInv_mono ?_ hcp.2.2.2.2.2
            intro a b hab
            rcases hab with hc | hrect | ⟨ha, hb1, hb2⟩
            · exact Or.inl (Or.inl hc)
            · exact Or.inl (Or.inr (Or.inl hrect))
            · by_cases heq : b.val = jStart + dj
              · exact Or.inr ⟨Fin.ext ha, Fin.ext heq⟩
              · exact Or.inl (Or.inr (Or.inr ⟨ha, hb1, by omega⟩)))
        0 st ⟨rfl, hfr', hout', BestInv_mono (fun a b h => by
          rcases h with hc | hrect | ⟨_, h1, h2⟩
          · exact Or.inl hc
          · exact Or.inr hrect
          · omega) hbest'⟩
      have hstep_o : bruteRectOuterStep isCP (env, di) =
          (iterate (bruteRectInnerStep isCP) rowEnv jLen 0 >>= fun _ => pure (di + 1)) := rfl
      refine ⟨⟨hfit.of_le (by dsimp only [env]; omega), hfit.of_le (by omega), hinner.1⟩,
        ?_, ?_, le_rfl, ?_⟩
      · rw [hstep_o]; exact validHistory_bind_step hinner.2.1 (validHistory_pure w _ _)
      · rw [hstep_o, memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hinner.2.2.1
      · rw [hstep_o, StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
          StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
        obtain ⟨_, hfr1, hout1, hbest1⟩ := hinner.2.2.2.2
        refine ⟨rfl, hfr1, hout1, BestInv_mono (fun a b hab => ?_) hbest1⟩
        rcases hab with hc | ⟨ha1, ha2, hb1, hb2⟩
        · exact Or.inl hc
        · by_cases heq : a.val = iStart + di
          · exact Or.inr (Or.inr ⟨heq, hb1, hb2⟩)
          · exact Or.inr (Or.inl ⟨ha1, by omega, hb1, hb2⟩))
    0 s₀ ⟨rfl, rfl, fun _ _ => rfl, BestInv_mono (fun a b h => by
      rcases h with hc | ⟨h1, h2, _, _⟩
      · exact hc
      · omega) hbest⟩
  obtain ⟨_, hfr', hout', hbest'⟩ := houter.2.2.2.2
  exact ⟨houter.1, houter.2.1, houter.2.2.1, hfr', hout', hbest'⟩

/-! ### 5. Realized `scanBlockProg`: scans `[outPtr, outPtr + N^2)` with exact budget accounting -/

/-- Environment for `scanBlockProg`. -/
structure ScanBlockEnv where
  /-- Number of input vectors `n`. -/ n : ℕ
  /-- Ambient vector dimension `d`. -/ d : ℕ
  /-- Block dimension `N`. -/ N : ℕ
  /-- Group size `s`. -/ s : ℕ
  /-- Current block index `blk < s`. -/ blk : ℕ
  /-- Base address of the `N × N` output matrix. -/ outPtr : ℕ
  /-- Encoded threshold `2 * thresh` for hit detection. -/ thresh2 : ℕ
  /-- Base address of the best-pair metadata block. -/ bestPtr : ℕ
  /-- Address storing the remaining verification budget. -/ remPtr : ℕ

/-- Word encoding of `ScanBlockEnv`. -/
word_enc_structure encScanBlockEnv : ScanBlockEnv where
  n : wordWords, d : wordWords, N : wordWords, s : wordWords, blk : wordWords,
  outPtr : wordWords, thresh2 : wordWords, bestPtr : wordWords, remPtr : wordWords

/-- Scans entry `(i, j)` of the block output matrix and verifies group `i` against `Y[blk*N + j]`
when `thresh2 ≤ val` and `0 < rem`. -/
def scanInnerStep (isCP : Bool) (x : (ScanBlockEnv × ℕ) × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst (Prod.fst x)
  let i := Prod.snd (Prod.fst x)
  let j := Prod.snd x
  let val ← Memory.read (env.outPtr + i * env.N + j)
  let rem ← Memory.read env.remPtr
  if env.thresh2 ≤ val then
    if 0 < rem then
      Memory.write env.remPtr (rem - 1)
      let _ ← bruteGroupProg isCP ⟨env.n, env.d, env.s, i, env.blk * env.N + j, env.bestPtr⟩
      pure (j + 1)
    else pure (j + 1)
  else pure (j + 1)

/-- Safety predicate for `scanInnerStep`. -/
abbrev ScanInnerSafe (isCP : Bool) (w : ℕ) (x : (ScanBlockEnv × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst (Prod.fst x)
  let i := Prod.snd (Prod.fst x)
  let j := Prod.snd x
  let val := s.mem (env.outPtr + i * env.N + j)
  let rem := s.mem env.remPtr
  Fits w 1 ∧ Fits w (i * env.N) ∧ Fits w (env.outPtr + i * env.N) ∧
  Fits w (env.outPtr + i * env.N + j) ∧ Fits w (j + 1) ∧
  (env.thresh2 ≤ val → 0 < rem →
    Fits w (env.blk * env.N) ∧ Fits w (env.blk * env.N + j) ∧
    BruteGroupSafe isCP w ⟨env.n, env.d, env.s, i, env.blk * env.N + j, env.bestPtr⟩
      { s with mem := Function.update s.mem env.remPtr (rem - 1) })

/-- Exact work function for `scanInnerStep`. -/
def scanInnerWork (x : (ScanBlockEnv × ℕ) × ℕ) (s : Memory.State) : ℕ :=
  let env := Prod.fst (Prod.fst x)
  let i := Prod.snd (Prod.fst x)
  let j := Prod.snd x
  if env.thresh2 ≤ s.mem (env.outPtr + i * env.N + j) then
    if 0 < s.mem env.remPtr then env.s * (env.d + 1) else 0
  else 0

theorem scanInnerStep_realizes (isCP : Bool) :
    Realizes .exact (scanInnerStep isCP)
      (appendWords (appendWords encScanBlockEnv wordWords) wordWords) wordWords
      (ScanInnerSafe isCP) scanInnerWork := by
  unfold scanInnerStep
  realize [bruteGroupProg_realizes isCP]
  all_goals first
    | exact h.2.2.2.1
    | exact h.2.2.2.2.1
    | (dsimp only [scanInnerWork]; split_ifs <;> omega)
    | omega
    | exact (h.2.2.2.2.2 (by omega) (by assumption)).2.1
    | exact (h.2.2.2.2.2 (by omega) (by assumption)).2.2

/-- One outer row step of `scanBlockProg`. -/
def scanOuterStep (isCP : Bool) (x : ScanBlockEnv × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let i := Prod.snd x
  let _ ← iterate (scanInnerStep isCP) (env, i) env.N 0
  pure (i + 1)

/-- Safety predicate for `scanOuterStep`. -/
abbrev ScanOuterSafe (isCP : Bool) (w : ℕ) (x : ScanBlockEnv × ℕ) (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let i := Prod.snd x
  Fits w (i + 1) ∧
  iterationSafe (scanInnerStep isCP) (ScanInnerSafe isCP) w (env, i) env.N 0 s

/-- Exact work function for `scanOuterStep`. -/
def scanOuterWork (isCP : Bool) (x : ScanBlockEnv × ℕ) (s : Memory.State) : ℕ :=
  let env := Prod.fst x
  let i := Prod.snd x
  iterationWork (scanInnerStep isCP) scanInnerWork (env, i) env.N 0 s

theorem scanOuterStep_realizes (isCP : Bool) :
    Realizes .exact (scanOuterStep isCP) (appendWords encScanBlockEnv wordWords) wordWords
      (ScanOuterSafe isCP) (scanOuterWork isCP) := by
  unfold scanOuterStep
  realize [scanInnerStep_realizes isCP]
  · exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)
  · exact h.1
  · dsimp only [scanOuterWork]
    apply le_of_eq
    apply iterationWork_congr_env; intro _ _; rfl

/-- Scans all `N × N` entries of `[outPtr, outPtr + N^2)` and verifies flagged groups while
`mem[remPtr] > 0`. -/
def scanBlockProg (isCP : Bool) (env : ScanBlockEnv) : Memory.Prog ℕ :=
  iterate (scanOuterStep isCP) env env.N 0

/-- Safety predicate for `scanBlockProg`. -/
abbrev ScanBlockSafe (isCP : Bool) (w : ℕ) (env : ScanBlockEnv) (s : Memory.State) : Prop :=
  iterationSafe (scanOuterStep isCP) (ScanOuterSafe isCP) w env env.N 0 s

/-- Exact work function for `scanBlockProg`. -/
def scanBlockWork (isCP : Bool) (env : ScanBlockEnv) (s : Memory.State) : ℕ :=
  iterationWork (scanOuterStep isCP) (scanOuterWork isCP) env env.N 0 s

theorem scanBlockProg_realizes (isCP : Bool) :
    Realizes .exact (scanBlockProg isCP) encScanBlockEnv wordWords
      (ScanBlockSafe isCP) (scanBlockWork isCP) := by
  unfold scanBlockProg
  realize [scanOuterStep_realizes isCP]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)

/-- Exact specification of `scanBlockProg` with telescoping remaining-budget accounting:
`rem' = rem₀ - hitsInBlock`, total memory cost `≤ 2 * N^2 + (rem₀ - rem') * (1 + s * (2 * d + 4))`,
total work `≤ N * (N + 1) + (rem₀ - rem') * (s * (d + 1))`, and whenever `hitsInBlock ≤ rem₀`,
every flagged `(i, j)` pair has its entire `s`-vector group verified. -/
theorem scanBlockProg_spec (isCP : Bool) {w n d N s blk outPtr thresh2 bestPtr remPtr : ℕ}
    (X Y : Fin n → Fin d → Bool) (Checked : Fin n → Fin n → Prop) (s₀ : Memory.State)
    (hNs : N * s ≤ n) (hblk : (blk + 1) * N ≤ n)
    (hXY_disj : 3 + 2 * (n * d) ≤ bestPtr)
    (hbest_rem : bestPtr + 4 ≤ remPtr)
    (hrem_out : remPtr + 1 ≤ outPtr)
    (hfr : outPtr + N * N ≤ s₀.frontier)
    (hX_mem : ∀ (a : Fin n) (k : Fin d), s₀.mem (3 + a.val * d + k.val) = if X a k then 1 else 0)
    (hY_mem : ∀ (b : Fin n) (k : Fin d),
      s₀.mem (3 + n * d + b.val * d + k.val) = if Y b k then 1 else 0)
    (hbest : BestInv isCP X Y bestPtr Checked s₀.mem)
    (hfit : Fits w (2 * outPtr + 2 * (N * N) + N + n + d + s₀.mem remPtr + 16)) :
    let env : ScanBlockEnv := ⟨n, d, N, s, blk, outPtr, thresh2, bestPtr, remPtr⟩
    let hits : ℕ := ((Finset.univ : Finset (Fin N × Fin N)).filter fun ij =>
      thresh2 ≤ s₀.mem (outPtr + ij.1.val * N + ij.2.val)).card
    let rem₀ := s₀.mem remPtr
    ScanBlockSafe isCP w env s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (scanBlockProg isCP env)) ∧
    let s' := (Memory.spec 0).clientState s₀ (scanBlockProg isCP env)
    s'.frontier = s₀.frontier ∧
    s'.mem remPtr = rem₀ - hits ∧
    memoryCost (scanBlockProg isCP env) s₀ ≤
      2 * (N * N) + (rem₀ - s'.mem remPtr) * (1 + s * (2 * d + 4)) ∧
    scanBlockWork isCP env s₀ ≤
      N * (N + 1) + (rem₀ - s'.mem remPtr) * (s * (d + 1)) ∧
    (∀ a, a < bestPtr ∨ (bestPtr + 4 ≤ a ∧ a ≠ remPtr) → s'.mem a = s₀.mem a) ∧
    BestInv isCP X Y bestPtr
      (fun a b => Checked a b ∨
        (hits ≤ rem₀ ∧ ∃ (i j : Fin N), thresh2 ≤ s₀.mem (outPtr + i.val * N + j.val) ∧
          b.val = blk * N + j.val ∧ i.val * s ≤ a.val ∧ a.val < (i.val + 1) * s))
      s'.mem := by
  dsimp only
  let env : ScanBlockEnv := ⟨n, d, N, s, blk, outPtr, thresh2, bestPtr, remPtr⟩
  set rem₀ := s₀.mem remPtr
  let isHit : ℕ → ℕ → Prop := fun i j => thresh2 ≤ s₀.mem (outPtr + i * N + j)
  let rowHits : ℕ → ℕ → ℕ := fun i m =>
    ((Finset.range m).filter fun j => isHit i j).card
  let prefHits : ℕ → ℕ := fun iDone =>
    ∑ i ∈ Finset.range iDone, rowHits i N
  have hhits_eq : ((Finset.univ : Finset (Fin N × Fin N)).filter fun ij =>
      thresh2 ≤ s₀.mem (outPtr + ij.1.val * N + ij.2.val)).card = prefHits N := by
    classical
    simp only [prefHits, rowHits, isHit, Finset.card_filter]
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
  have hrow_step : ∀ i j, rowHits i (j + 1) = rowHits i j + if isHit i j then 1 else 0 := by
    intro i j
    classical
    simp only [rowHits, Finset.card_filter, Finset.sum_range_succ]
  have hinner_gen : ∀ (i : ℕ) (hi : i < N) (st : Memory.State) (C_cur : Fin n → Fin n → Prop),
      st.frontier = s₀.frontier →
      st.mem remPtr ≤ rem₀ →
      (∀ a, a < bestPtr ∨ (bestPtr + 4 ≤ a ∧ a ≠ remPtr) → st.mem a = s₀.mem a) →
      BestInv isCP X Y bestPtr C_cur st.mem →
      let remIn := st.mem remPtr
      let stOut := (Memory.spec 0).clientState st (iterate (scanInnerStep isCP) (env, i) N 0)
      iterationSafe (scanInnerStep isCP) (ScanInnerSafe isCP) w (env, i) N 0 st ∧
      (Memory.spec w).ValidHistory st
        ((Memory.spec w).clientHistory st (iterate (scanInnerStep isCP) (env, i) N 0)) ∧
      stOut.frontier = s₀.frontier ∧
      stOut.mem remPtr = remIn - rowHits i N ∧
      memoryCost (iterate (scanInnerStep isCP) (env, i) N 0) st ≤
        2 * N + (remIn - stOut.mem remPtr) * (1 + s * (2 * d + 4)) ∧
      iterationWork (scanInnerStep isCP) scanInnerWork (env, i) N 0 st ≤
        N + (remIn - stOut.mem remPtr) * (s * (d + 1)) ∧
      (∀ a, a < bestPtr ∨ (bestPtr + 4 ≤ a ∧ a ≠ remPtr) → stOut.mem a = s₀.mem a) ∧
      BestInv isCP X Y bestPtr
        (fun a b => C_cur a b ∨
          (rowHits i N ≤ remIn ∧ ∃ j : Fin N, isHit i j.val ∧
            b.val = blk * N + j.val ∧ i * s ≤ a.val ∧ a.val < (i + 1) * s))
        stOut.mem := by
    intro i hi st C_cur hfr_st hrem_st hout_st hbest_st
    have hi_end : (i + 1) * s ≤ n := (Nat.mul_le_mul_right s (by omega)).trans hNs
    have hiN : (i + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega)
    rw [Nat.add_one_mul] at hiN
    have hrem_ge : ∀ m j₀ (st1 : Memory.State) (C1 : Fin n → Fin n → Prop),
        j₀ + m = N →
        st1.frontier = s₀.frontier →
        st1.mem remPtr ≤ rem₀ →
        (∀ a, a < bestPtr ∨ (bestPtr + 4 ≤ a ∧ a ≠ remPtr) → st1.mem a = s₀.mem a) →
        BestInv isCP X Y bestPtr C1 st1.mem →
        let st2 := (Memory.spec 0).clientState st1 (iterate (scanInnerStep isCP) (env, i) m j₀)
        let dh := rowHits i N - rowHits i j₀
        iterationSafe (scanInnerStep isCP) (ScanInnerSafe isCP) w (env, i) m j₀ st1 ∧
        (Memory.spec w).ValidHistory st1
          ((Memory.spec w).clientHistory st1 (iterate (scanInnerStep isCP) (env, i) m j₀)) ∧
        st2.frontier = s₀.frontier ∧
        st2.mem remPtr = st1.mem remPtr - dh ∧
        memoryCost (iterate (scanInnerStep isCP) (env, i) m j₀) st1 ≤
          2 * m + (st1.mem remPtr - st2.mem remPtr) * (1 + s * (2 * d + 4)) ∧
        iterationWork (scanInnerStep isCP) scanInnerWork (env, i) m j₀ st1 ≤
          m + (st1.mem remPtr - st2.mem remPtr) * (s * (d + 1)) ∧
        (∀ a, a < bestPtr ∨ (bestPtr + 4 ≤ a ∧ a ≠ remPtr) → st2.mem a = s₀.mem a) ∧
        BestInv isCP X Y bestPtr
          (fun a b => C1 a b ∨
            (dh ≤ st1.mem remPtr ∧ ∃ j : Fin N, j₀ ≤ j.val ∧ isHit i j.val ∧
              b.val = blk * N + j.val ∧ i * s ≤ a.val ∧ a.val < (i + 1) * s))
          st2.mem := by
      intro m
      induction m with
      | zero =>
        intro j₀ st1 C1 hsum hfr1 _ hout1 hbest1
        have hjN : j₀ = N := by omega
        subst hjN
        simp only [iterate, iterationSafe, iterationWork, memoryCost_pure,
          Nat.sub_self, Nat.sub_zero, Nat.mul_zero]
        exact ⟨trivial, validHistory_pure w _ _, hfr1, rfl, Nat.zero_le _, Nat.zero_le _, hout1,
          BestInv_mono (fun a b h => by
            rcases h with h | ⟨_, j, hj1, _⟩
            · exact h
            · omega) hbest1⟩
      | succ m ih =>
        intro j₀ st1 C1 hsum hfr1 hrem1 hout1 hbest1
        have hj₀ : j₀ < N := by omega
        have hblk_j : blk * N + j₀ < n := by rw [Nat.add_one_mul] at hblk; omega
        have hval_eq : st1.mem (outPtr + i * N + j₀) = s₀.mem (outPtr + i * N + j₀) :=
          hout1 _ (Or.inr ⟨by omega, by omega⟩)
        have hrow_mono : rowHits i (j₀ + 1) ≤ rowHits i N := by
          classical
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
        have hrow_j : rowHits i (j₀ + 1) = rowHits i j₀ + if isHit i j₀ then 1 else 0 :=
          hrow_step i j₀
        have hstep_eq : scanInnerStep isCP ((env, i), j₀) =
            (Memory.read (outPtr + i * N + j₀) >>= fun val =>
              Memory.read remPtr >>= fun rem =>
              if thresh2 ≤ val then
                if 0 < rem then
                  Memory.write remPtr (rem - 1) >>= fun _ =>
                  bruteGroupProg isCP ⟨n, d, s, i, blk * N + j₀, bestPtr⟩ >>= fun _ =>
                  pure (j₀ + 1)
                else pure (j₀ + 1)
              else pure (j₀ + 1)) := rfl
        have hiter_eq : iterate (scanInnerStep isCP) (env, i) (m + 1) j₀ =
            (scanInnerStep isCP ((env, i), j₀) >>= iterate (scanInnerStep isCP) (env, i) m) := rfl
        by_cases hhit : isHit i j₀
        · have hrow_j' : rowHits i (j₀ + 1) = rowHits i j₀ + 1 := by
            rw [hrow_j, ite_eq_left hhit]
          by_cases hpos : 0 < st1.mem remPtr
          · let st1' : Memory.State :=
              { st1 with mem := Function.update st1.mem remPtr (st1.mem remPtr - 1) }
            have hbest1' : BestInv isCP X Y bestPtr C1 st1'.mem :=
              BestInv_congr (fun k hk => by
                dsimp only [st1']; rw [Function.update_of_ne (by omega)]) hbest1
            have hbg := bruteGroupProg_spec isCP X Y C1 st1' hi_end hblk_j hXY_disj
              (by dsimp only [st1']; omega)
              (fun a k => by
                have ha_mul : (a.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d a.isLt
                rw [Nat.add_one_mul] at ha_mul
                dsimp only [st1']
                rw [Function.update_of_ne (by omega), hout1 _ (Or.inl (by omega))]
                exact hX_mem a k)
              (fun b k => by
                have hb_mul : (b.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d b.isLt
                rw [Nat.add_one_mul] at hb_mul
                dsimp only [st1']
                rw [Function.update_of_ne (by omega), hout1 _ (Or.inl (by omega))]
                exact hY_mem b k)
              hbest1' (hfit.of_le (by omega))
            set stMid := (Memory.spec 0).clientState st1'
              (bruteGroupProg isCP ⟨n, d, s, i, blk * N + j₀, bestPtr⟩)
            have hstep_res : (Memory.spec 0).clientResult st1
                (scanInnerStep isCP ((env, i), j₀)) = j₀ + 1 := by
              rw [hstep_eq, StateTransitionSpec.clientResult_bind, clientResult_read,
                clientState_read, StateTransitionSpec.clientResult_bind, clientResult_read,
                clientState_read, hval_eq, ite_eq_left hhit, ite_eq_left hpos,
                StateTransitionSpec.clientResult_bind, clientState_write,
                StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
            have hstep_st : (Memory.spec 0).clientState st1
                (scanInnerStep isCP ((env, i), j₀)) = stMid := by
              rw [hstep_eq, StateTransitionSpec.clientState_bind, clientResult_read,
                clientState_read, StateTransitionSpec.clientState_bind, clientResult_read,
                clientState_read, hval_eq, ite_eq_left hhit, ite_eq_left hpos,
                StateTransitionSpec.clientState_bind, clientState_write,
                StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
            have hmid_rem : stMid.mem remPtr = st1.mem remPtr - 1 := by
              rw [hbg.2.2.2.2.1 remPtr (Or.inr (by omega))]
              dsimp only [st1']; exact Function.update_self _ _ _
            have hmid_out : ∀ a, a < bestPtr ∨ (bestPtr + 4 ≤ a ∧ a ≠ remPtr) →
                stMid.mem a = s₀.mem a := fun a ha => by
              rw [hbg.2.2.2.2.1 a (by rcases ha with h | ⟨h, _⟩ <;> [left; right] <;> omega)]
              dsimp only [st1']
              rw [Function.update_of_ne (by rcases ha with h | ⟨_, h⟩ <;> omega)]
              exact hout1 a ha
            have htail := ih (j₀ + 1) stMid _ (by omega)
              (hbg.2.2.2.1.trans hfr1) (by omega) hmid_out hbg.2.2.2.2.2
            have hsafe_s : ScanInnerSafe isCP w ((env, i), j₀) st1 := by
              dsimp only [ScanInnerSafe, env]
              exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
                hfit.of_le (by omega), hfit.of_le (by omega), fun _ _ =>
                  ⟨hfit.of_le (by rw [Nat.add_one_mul] at hblk; omega),
                   hfit.of_le (by omega), hbg.1⟩⟩
            have hv_step : (Memory.spec w).ValidHistory st1
                ((Memory.spec w).clientHistory st1 (scanInnerStep isCP ((env, i), j₀))) := by
              rw [hstep_eq]
              refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
              rw [hval_eq, ite_eq_left hhit, ite_eq_left hpos]
              exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
                (validHistory_bind_step hbg.2.1 (validHistory_pure w _ _))
            have hmc_step : memoryCost (scanInnerStep isCP ((env, i), j₀)) st1 ≤
                2 + (1 + s * (2 * d + 4)) := by
              rw [hstep_eq, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
                memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
                hval_eq, ite_eq_left hhit, ite_eq_left hpos, memoryCost_bind', memoryCost_write,
                clientState_write, memoryCost_bind', memoryCost_pure, Nat.add_zero]
              have h1 := hbg.2.2.1; dsimp only [st1'] at h1; omega
            have hwk_step : scanInnerWork ((env, i), j₀) st1 = s * (d + 1) := by
              dsimp only [scanInnerWork, env]
              rw [hval_eq, ite_eq_left hhit, ite_eq_left hpos]
            have hst_eq : (Memory.spec 0).clientState st1
                (iterate (scanInnerStep isCP) (env, i) (m + 1) j₀) =
                (Memory.spec 0).clientState stMid
                  (iterate (scanInnerStep isCP) (env, i) m (j₀ + 1)) := by
              rw [hiter_eq, StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
            have hrem_end : ((Memory.spec 0).clientState st1
                (iterate (scanInnerStep isCP) (env, i) (m + 1) j₀)).mem remPtr =
                st1.mem remPtr - (rowHits i N - rowHits i j₀) := by
              rw [hst_eq, htail.2.2.2.1, hmid_rem, Nat.sub_sub]; congr 1; omega
            have hdiff_eq : st1.mem remPtr - ((Memory.spec 0).clientState st1
                (iterate (scanInnerStep isCP) (env, i) (m + 1) j₀)).mem remPtr =
                1 + (stMid.mem remPtr - ((Memory.spec 0).clientState stMid
                  (iterate (scanInnerStep isCP) (env, i) m (j₀ + 1))).mem remPtr) := by
              rw [hst_eq, htail.2.2.2.1, hmid_rem]; omega
            refine ⟨⟨hsafe_s, by rw [hstep_st, hstep_res]; exact htail.1⟩, ?_, ?_, hrem_end, ?_,
              ?_, ?_, ?_⟩
            · rw [hiter_eq]
              refine validHistory_bind_step hv_step ?_
              rw [clientState_width, clientResult_width, hstep_st, hstep_res]
              exact htail.2.1
            · rw [hst_eq]; exact htail.2.2.1
            · rw [hdiff_eq, hiter_eq, memoryCost_bind', clientState_width 0, hstep_st, hstep_res]
              have h1 := htail.2.2.2.2.1
              rw [Nat.add_mul, Nat.one_mul]
              omega
            · rw [hdiff_eq]
              simp only [iterationWork, hwk_step, hstep_st, hstep_res]
              rw [Nat.add_mul, Nat.one_mul]
              have h1 := htail.2.2.2.2.2.1
              omega
            · rw [hst_eq]; exact htail.2.2.2.2.2.2.1
            · rw [hst_eq]
              refine BestInv_mono ?_ htail.2.2.2.2.2.2.2
              intro a b hab
              rcases hab with hc | ⟨hle, j, hj1, hhj, hbj, ha1, ha2⟩
              · exact Or.inl (Or.inl hc)
              · by_cases hjeq : j.val = j₀
                · exact Or.inl (Or.inr ⟨by rw [← hjeq]; exact hbj, ha1, ha2⟩)
                · exact Or.inr ⟨by omega, j, by omega, hhj, hbj, ha1, ha2⟩
          · have hrem0 : st1.mem remPtr = 0 := by omega
            have hstep_res : (Memory.spec 0).clientResult st1
                (scanInnerStep isCP ((env, i), j₀)) = j₀ + 1 := by
              rw [hstep_eq, StateTransitionSpec.clientResult_bind, clientResult_read,
                clientState_read, StateTransitionSpec.clientResult_bind, clientResult_read,
                clientState_read, hval_eq, ite_eq_left hhit, ite_eq_right hpos,
                StateTransitionSpec.clientResult_pure]
            have hstep_st : (Memory.spec 0).clientState st1
                (scanInnerStep isCP ((env, i), j₀)) = st1 := by
              rw [hstep_eq, StateTransitionSpec.clientState_bind, clientResult_read,
                clientState_read, StateTransitionSpec.clientState_bind, clientResult_read,
                clientState_read, hval_eq, ite_eq_left hhit, ite_eq_right hpos,
                StateTransitionSpec.clientState_pure]
            have htail := ih (j₀ + 1) st1 C1 (by omega) hfr1 hrem1 hout1 hbest1
            have hsafe_s : ScanInnerSafe isCP w ((env, i), j₀) st1 := by
              dsimp only [ScanInnerSafe, env]
              exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
                hfit.of_le (by omega), hfit.of_le (by omega), fun _ h => absurd h hpos⟩
            have hv_step : (Memory.spec w).ValidHistory st1
                ((Memory.spec w).clientHistory st1 (scanInnerStep isCP ((env, i), j₀))) := by
              rw [hstep_eq]
              refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
              rw [hval_eq, ite_eq_left hhit, ite_eq_right hpos]
              exact validHistory_pure w _ _
            have hmc_step : memoryCost (scanInnerStep isCP ((env, i), j₀)) st1 = 2 := by
              rw [hstep_eq, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
                memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
                hval_eq, ite_eq_left hhit, ite_eq_right hpos, memoryCost_pure]
            have hwk_step : scanInnerWork ((env, i), j₀) st1 = 0 := by
              dsimp only [scanInnerWork, env]
              rw [hval_eq, ite_eq_left hhit, ite_eq_right hpos]
            have hst_eq : (Memory.spec 0).clientState st1
                (iterate (scanInnerStep isCP) (env, i) (m + 1) j₀) =
                (Memory.spec 0).clientState st1
                  (iterate (scanInnerStep isCP) (env, i) m (j₀ + 1)) := by
              rw [hiter_eq, StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
            refine ⟨⟨hsafe_s, by rw [hstep_st, hstep_res]; exact htail.1⟩, ?_, ?_, ?_, ?_, ?_, ?_,
              ?_⟩
            · rw [hiter_eq]
              refine validHistory_bind_step hv_step ?_
              rw [clientState_width, clientResult_width, hstep_st, hstep_res]; exact htail.2.1
            · rw [hst_eq]; exact htail.2.2.1
            · rw [hst_eq, htail.2.2.2.1, hrem0]; simp
            · rw [hst_eq, hiter_eq, memoryCost_bind', hmc_step, clientState_width 0, hstep_st,
                hstep_res]
              have h1 := htail.2.2.2.2.1; omega
            · rw [hst_eq]
              simp only [iterationWork, hwk_step, hstep_st, hstep_res]
              have h1 := htail.2.2.2.2.2.1; omega
            · rw [hst_eq]; exact htail.2.2.2.2.2.2.1
            · rw [hst_eq]
              refine BestInv_mono ?_ htail.2.2.2.2.2.2.2
              intro a b hab
              rcases hab with hc | ⟨hle, _⟩
              · exact Or.inl hc
              · omega
        · have hrow_j' : rowHits i (j₀ + 1) = rowHits i j₀ := by
            rw [hrow_j, ite_eq_right hhit, Nat.add_zero]
          have hstep_res : (Memory.spec 0).clientResult st1
              (scanInnerStep isCP ((env, i), j₀)) = j₀ + 1 := by
            rw [hstep_eq, StateTransitionSpec.clientResult_bind, clientResult_read,
              clientState_read, StateTransitionSpec.clientResult_bind, clientResult_read,
              clientState_read, hval_eq, ite_eq_right hhit, StateTransitionSpec.clientResult_pure]
          have hstep_st : (Memory.spec 0).clientState st1
              (scanInnerStep isCP ((env, i), j₀)) = st1 := by
            rw [hstep_eq, StateTransitionSpec.clientState_bind, clientResult_read,
              clientState_read, StateTransitionSpec.clientState_bind, clientResult_read,
              clientState_read, hval_eq, ite_eq_right hhit, StateTransitionSpec.clientState_pure]
          have htail := ih (j₀ + 1) st1 C1 (by omega) hfr1 hrem1 hout1 hbest1
          have hsafe_s : ScanInnerSafe isCP w ((env, i), j₀) st1 := by
            dsimp only [ScanInnerSafe, env]
            exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
              hfit.of_le (by omega), hfit.of_le (by omega),
              fun h _ => absurd (by rwa [hval_eq] at h) hhit⟩
          have hv_step : (Memory.spec w).ValidHistory st1
              ((Memory.spec w).clientHistory st1 (scanInnerStep isCP ((env, i), j₀))) := by
            rw [hstep_eq]
            refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
            rw [hval_eq, ite_eq_right hhit]
            exact validHistory_pure w _ _
          have hmc_step : memoryCost (scanInnerStep isCP ((env, i), j₀)) st1 = 2 := by
            rw [hstep_eq, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
              memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
              hval_eq, ite_eq_right hhit, memoryCost_pure]
          have hwk_step : scanInnerWork ((env, i), j₀) st1 = 0 := by
            dsimp only [scanInnerWork, env]
            rw [hval_eq, ite_eq_right hhit]
          have hst_eq : (Memory.spec 0).clientState st1
              (iterate (scanInnerStep isCP) (env, i) (m + 1) j₀) =
              (Memory.spec 0).clientState st1
                (iterate (scanInnerStep isCP) (env, i) m (j₀ + 1)) := by
            rw [hiter_eq, StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
          refine ⟨⟨hsafe_s, by rw [hstep_st, hstep_res]; exact htail.1⟩, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_⟩
          · rw [hiter_eq]
            refine validHistory_bind_step hv_step ?_
            rw [clientState_width, clientResult_width, hstep_st, hstep_res]; exact htail.2.1
          · rw [hst_eq]; exact htail.2.2.1
          · rw [hst_eq, htail.2.2.2.1, hrow_j']
          · rw [hst_eq, hiter_eq, memoryCost_bind', hmc_step, clientState_width 0, hstep_st,
              hstep_res]
            have h1 := htail.2.2.2.2.1; omega
          · rw [hst_eq]
            simp only [iterationWork, hwk_step, hstep_st, hstep_res]
            have h1 := htail.2.2.2.2.2.1; omega
          · rw [hst_eq]; exact htail.2.2.2.2.2.2.1
          · rw [hst_eq]
            refine BestInv_mono ?_ htail.2.2.2.2.2.2.2
            intro a b hab
            rcases hab with hc | ⟨hle, j, hj1, hhj, hbj, ha1, ha2⟩
            · exact Or.inl hc
            · have hne : j.val ≠ j₀ := fun heq => hhit (heq ▸ hhj)
              exact Or.inr ⟨by omega, j, by omega, hhj, hbj, ha1, ha2⟩
    have h0 := hrem_ge N 0 st C_cur (Nat.zero_add N) hfr_st hrem_st hout_st hbest_st
    have hr0 : rowHits i 0 = 0 := by simp [rowHits]
    rw [hr0, Nat.sub_zero] at h0
    refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1,
      h0.2.2.2.2.2.2.1, BestInv_mono (fun a b hab => ?_) h0.2.2.2.2.2.2.2⟩
    rcases hab with hc | ⟨hle, j, hhj, hbj, ha1, ha2⟩
    · exact Or.inl hc
    · exact Or.inr ⟨hle, j, Nat.zero_le _, hhj, hbj, ha1, ha2⟩
  have houter_gen : ∀ m i₀ (st : Memory.State) (C_cur : Fin n → Fin n → Prop),
      i₀ + m = N →
      st.frontier = s₀.frontier →
      st.mem remPtr ≤ rem₀ →
      (∀ a, a < bestPtr ∨ (bestPtr + 4 ≤ a ∧ a ≠ remPtr) → st.mem a = s₀.mem a) →
      BestInv isCP X Y bestPtr C_cur st.mem →
      let stOut := (Memory.spec 0).clientState st (iterate (scanOuterStep isCP) env m i₀)
      let dh := prefHits N - prefHits i₀
      iterationSafe (scanOuterStep isCP) (ScanOuterSafe isCP) w env m i₀ st ∧
      (Memory.spec w).ValidHistory st
        ((Memory.spec w).clientHistory st (iterate (scanOuterStep isCP) env m i₀)) ∧
      stOut.frontier = s₀.frontier ∧
      stOut.mem remPtr = st.mem remPtr - dh ∧
      memoryCost (iterate (scanOuterStep isCP) env m i₀) st ≤
        2 * (m * N) + (st.mem remPtr - stOut.mem remPtr) * (1 + s * (2 * d + 4)) ∧
      iterationWork (scanOuterStep isCP) (scanOuterWork isCP) env m i₀ st ≤
        m * (N + 1) + (st.mem remPtr - stOut.mem remPtr) * (s * (d + 1)) ∧
      (∀ a, a < bestPtr ∨ (bestPtr + 4 ≤ a ∧ a ≠ remPtr) → stOut.mem a = s₀.mem a) ∧
      BestInv isCP X Y bestPtr
        (fun a b => C_cur a b ∨
          (dh ≤ st.mem remPtr ∧ ∃ (i j : Fin N), i₀ ≤ i.val ∧ isHit i.val j.val ∧
            b.val = blk * N + j.val ∧ i.val * s ≤ a.val ∧ a.val < (i.val + 1) * s))
        stOut.mem := by
    intro m
    induction m with
    | zero =>
      intro i₀ st C_cur hsum hfr_st _ hout_st hbest_st
      have hiN : i₀ = N := by omega
      subst hiN
      simp only [iterate, iterationSafe, iterationWork, memoryCost_pure,
        Nat.sub_self, Nat.sub_zero, Nat.zero_mul]
      exact ⟨trivial, validHistory_pure w _ _, hfr_st, rfl, Nat.zero_le _, Nat.zero_le _, hout_st,
        BestInv_mono (fun a b h => by
          rcases h with h | ⟨_, i, _, hi1, _⟩
          · exact h
          · omega) hbest_st⟩
    | succ m ih =>
      intro i₀ st C_cur hsum hfr_st hrem_st hout_st hbest_st
      have hi₀ : i₀ < N := by omega
      have hrow := hinner_gen i₀ hi₀ st C_cur hfr_st hrem_st hout_st hbest_st
      have hpref_step : prefHits (i₀ + 1) = prefHits i₀ + rowHits i₀ N :=
        Finset.sum_range_succ _ i₀
      have hpref_mono : prefHits (i₀ + 1) ≤ prefHits N :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => Nat.zero_le _)
      set stMid := (Memory.spec 0).clientState st (iterate (scanInnerStep isCP) (env, i₀) N 0)
      have hstep_o : scanOuterStep isCP (env, i₀) =
          (iterate (scanInnerStep isCP) (env, i₀) N 0 >>= fun _ => pure (i₀ + 1)) := rfl
      have hiter_o : iterate (scanOuterStep isCP) env (m + 1) i₀ =
          (scanOuterStep isCP (env, i₀) >>= iterate (scanOuterStep isCP) env m) := rfl
      have hstep_res : (Memory.spec 0).clientResult st (scanOuterStep isCP (env, i₀)) = i₀ + 1 := by
        rw [hstep_o, StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      have hstep_st : (Memory.spec 0).clientState st (scanOuterStep isCP (env, i₀)) = stMid := by
        rw [hstep_o, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
      have hmid_rem : stMid.mem remPtr = st.mem remPtr - rowHits i₀ N := hrow.2.2.2.1
      have htail := ih (i₀ + 1) stMid _ (by omega) hrow.2.2.1 (by omega)
        hrow.2.2.2.2.2.2.1 hrow.2.2.2.2.2.2.2
      have hst_eq : (Memory.spec 0).clientState st
          (iterate (scanOuterStep isCP) env (m + 1) i₀) =
          (Memory.spec 0).clientState stMid (iterate (scanOuterStep isCP) env m (i₀ + 1)) := by
        rw [hiter_o, StateTransitionSpec.clientState_bind, hstep_st, hstep_res]
      have hrem_end : ((Memory.spec 0).clientState st
          (iterate (scanOuterStep isCP) env (m + 1) i₀)).mem remPtr =
          st.mem remPtr - (prefHits N - prefHits i₀) := by
        rw [hst_eq, htail.2.2.2.1, hmid_rem, Nat.sub_sub]; congr 1; omega
      have hdiff_split : st.mem remPtr - ((Memory.spec 0).clientState st
          (iterate (scanOuterStep isCP) env (m + 1) i₀)).mem remPtr =
          (st.mem remPtr - stMid.mem remPtr) +
            (stMid.mem remPtr - ((Memory.spec 0).clientState stMid
              (iterate (scanOuterStep isCP) env m (i₀ + 1))).mem remPtr) := by
        rw [hst_eq, htail.2.2.2.1, hmid_rem]; omega
      refine ⟨⟨⟨hfit.of_le (by omega), hrow.1⟩, by rw [hstep_st, hstep_res]; exact htail.1⟩,
        ?_, ?_, hrem_end, ?_, ?_, ?_, ?_⟩
      · rw [hiter_o]
        refine validHistory_bind_step (by
            rw [hstep_o]; exact validHistory_bind_step hrow.2.1 (validHistory_pure w _ _)) ?_
        rw [clientState_width, clientResult_width, hstep_st, hstep_res]; exact htail.2.1
      · rw [hst_eq]; exact htail.2.2.1
      · rw [hdiff_split, Nat.add_mul (st.mem remPtr - stMid.mem remPtr), hiter_o,
          memoryCost_bind', hstep_o, memoryCost_bind', memoryCost_pure, Nat.add_zero,
          clientState_width 0, ← hstep_o, hstep_st, hstep_res]
        have h1 := hrow.2.2.2.2.1; have h2 := htail.2.2.2.2.1
        have hmul : 2 * ((m + 1) * N) = 2 * N + 2 * (m * N) := by ring
        rw [hmul]; omega
      · rw [hdiff_split, Nat.add_mul (st.mem remPtr - stMid.mem remPtr)]
        simp only [iterationWork, hstep_st, hstep_res]
        have h1 : scanOuterWork isCP (env, i₀) st ≤
            N + (st.mem remPtr - stMid.mem remPtr) * (s * (d + 1)) := hrow.2.2.2.2.2.1
        have h2 := htail.2.2.2.2.2.1
        have hmul : (m + 1) * (N + 1) = N + m * (N + 1) + 1 := by ring
        rw [hmul]; omega
      · rw [hst_eq]; exact htail.2.2.2.2.2.2.1
      · rw [hst_eq]
        refine BestInv_mono ?_ htail.2.2.2.2.2.2.2
        intro a b hab
        rcases hab with hc | ⟨hle, i, j, hi1, hhit, hbj, ha1, ha2⟩
        · exact Or.inl (Or.inl hc)
        · by_cases hieq : i.val = i₀
          · subst hieq
            exact Or.inl (Or.inr ⟨by omega, j, hhit, hbj, ha1, ha2⟩)
          · exact Or.inr ⟨by omega, i, j, by omega, hhit, hbj, ha1, ha2⟩
  have hfin := houter_gen N 0 s₀ Checked (Nat.zero_add N) rfl le_rfl (fun _ _ => rfl) hbest
  have hp0 : prefHits 0 = 0 := by simp [prefHits]
  rw [hp0, Nat.sub_zero, ← hhits_eq] at hfin
  refine ⟨hfin.1, hfin.2.1, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2.1, hfin.2.2.2.2.2.1,
    hfin.2.2.2.2.2.2.1, BestInv_mono (fun a b hab => ?_) hfin.2.2.2.2.2.2.2⟩
  rcases hab with hc | ⟨hle, i, j, hhit, hbj, ha1, ha2⟩
  · exact Or.inl hc
  · exact Or.inr ⟨hle, i, j, Nat.zero_le _, hhit, hbj, ha1, ha2⟩

end Papers.arxiv_2410_22477
