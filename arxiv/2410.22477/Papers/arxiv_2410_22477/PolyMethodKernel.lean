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

public import Papers.arxiv_2410_22477.OVAnalysis
public import Papers.arxiv_2410_22477.PolyMethodStep
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Word-RAM Polynomial-Method Combinators and Post-Conditions (`PolyMethodKernel`)

This module provides the reusable Word-RAM bank-execution combinators, signed-encoding and
polynomial-positivity lemmas, window-span inequalities, runtime-envelope bounds, and OV/CP
correctness post-conditions shared by the polynomial-method driver (`PolyMethodDriver.lean`).

## Main definitions

* `copyVec`: copies a register vector `src : Fin k → Fin R` into `dst : Fin k → Fin R` in `k`
  standard-basis instructions.
* `polyMethodTime`: explicit worst-case instruction-count envelope of the polynomial-method engine.
* `ovTotalHits`, `cpTotalHits`: exact counts of flagged `(group, query)` pairs across
  `Fin N × Fin n`.

## Main results

* `exec_copyVec`, `exec_realized_bank`: exact register-copy and bank-mapped execution combinators.
* `polyMethodTime_envelope`: algebraic total-step envelope bounding Phase A, Phase B, and Phase C.
* `ov_accepts_of_finishPoly`, `cp_accepts_of_finishPoly`: correctness deduction from `BestInv`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage
open scoped BigOperators

/-! ### 1. Reusable Register-Vector Copy and Realized-Bank Execution Combinators -/

/-- Copies `k + 1` registers `src i` into `dst i` in `k + 1` standard-basis instructions. -/
def copyVec {R : ℕ} : {k : ℕ} → (dst src : Fin (k + 1) → Fin R) → Code .standard R
  | 0, dst, src => .op (.copy (dst 0) (src 0))
  | _ + 1, dst, src =>
    .seq (copyVec (fun i => dst i.castSucc) (fun i => src i.castSucc))
      (.op (.copy (dst (Fin.last _)) (src (Fin.last _))))

/-- `copyVec` never reads the physical word width. -/
theorem copyVec_not_readsWidth {R : ℕ} :
    ∀ {k : ℕ} (dst src : Fin (k + 1) → Fin R), ¬(copyVec dst src).ReadsWidth
  | 0, _, _ => by simp [copyVec, Code.ReadsWidth, Op.ReadsWidth]
  | _ + 1, dst, src => by
    simp [copyVec, Code.ReadsWidth, Op.ReadsWidth, copyVec_not_readsWidth]

/-- Exact execution of `copyVec` when `dst` is injective and disjoint from `src`. -/
theorem exec_copyVec {W R : ℕ} :
    ∀ {k : ℕ} (dst src : Fin (k + 1) → Fin R) (x : Data R),
      dst.Injective → (∀ i j, dst i ≠ src j) →
      ∃ y, ExecWithin W (copyVec dst src) x y (k + 1) ∧
        y.mem = x.mem ∧
        (∀ i, y.regs (dst i) = x.regs (src i)) ∧
        (∀ r, (∀ i, dst i ≠ r) → y.regs r = x.regs r)
  | 0, dst, src, x, _, _ => by
    refine ⟨x.set (dst 0) (x.regs (src 0)), ExecWithin.copy, rfl, fun i => ?_, fun r hr => ?_⟩
    · fin_cases i; simp [Data.set]
    · simp [Data.set, (hr 0).symm]
  | k + 1, dst, src, x, hinj, hdisj => by
    have hinj' : Function.Injective (fun i : Fin (k + 1) => dst i.castSucc) := fun a b hab =>
      Fin.castSucc_inj.mp (hinj hab)
    have hdisj' : ∀ i j : Fin (k + 1), dst i.castSucc ≠ src j.castSucc := fun i j =>
      hdisj i.castSucc j.castSucc
    obtain ⟨y1, hy1, hy1_mem, hy1_dst, hy1_other⟩ :=
      exec_copyVec (fun i => dst i.castSucc) (fun i => src i.castSucc) x hinj' hdisj'
    have hsrc_last : y1.regs (src (Fin.last (k + 1))) = x.regs (src (Fin.last (k + 1))) :=
      hy1_other _ (fun i => hdisj i.castSucc (Fin.last (k + 1)))
    have hstep : ExecWithin (B := .standard) W
        (.op (.copy (dst (Fin.last (k + 1))) (src (Fin.last (k + 1)))))
        y1 (y1.set (dst (Fin.last (k + 1))) (x.regs (src (Fin.last (k + 1))))) 1 := by
      rw [← hsrc_last]; exact ExecWithin.copy
    refine ⟨y1.set (dst (Fin.last (k + 1))) (x.regs (src (Fin.last (k + 1)))),
      hy1.seq hstep, hy1_mem, fun i => ?_, fun r hr => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Data.set]
      · have hne : dst j.castSucc ≠ dst (Fin.last (k + 1)) := fun h =>
          (Fin.castSucc_ne_last j) (hinj h)
        simp [Data.set, hne, hy1_dst j]
    · have hne : r ≠ dst (Fin.last (k + 1)) := (hr (Fin.last (k + 1))).symm
      simp [Data.set, hne, hy1_other r (fun j => hr j.castSucc)]

/-- Generic bank execution for any `Realizes .exact` client mapped into an injective bank `emb`. -/
theorem exec_realized_bank {k m n C R W : ℕ} {δ α : Type}
    {p : δ → Memory.Prog α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin m → ℕ)}
    {safe : ℕ → δ → Memory.State → Prop} {work : δ → Memory.State → ℕ}
    (emit : ∀ {r}, (frontier : Fin r) → (Fin k → Fin r) → (Fin (m + n + 1) → Fin r) →
      Code .exact r)
    (he : ∀ {r} (frontier : Fin r) (src : Fin k → Fin r) (tmp : Fin (m + n + 1) → Fin r),
      tmp.Injective → (∀ i j, src i ≠ tmp j) → (∀ j, tmp j ≠ frontier) →
      (∀ i, src i ≠ frontier) →
      ¬(emit frontier src tmp).ReadsWidth ∧
      ∀ (w : ℕ) (d : δ) (x : Data r), x.Bounded w → x.regs ∘ src = input d →
        safe w d ⟨x.mem, x.regs frontier⟩ →
        (Memory.spec w).ValidHistory ⟨x.mem, x.regs frontier⟩
          ((Memory.spec w).clientHistory ⟨x.mem, x.regs frontier⟩ (p d)) →
        ∃ y, ExecWithin w (emit frontier src tmp) x y
          (C * (memoryCost (p d) ⟨x.mem, x.regs frontier⟩ +
            work d ⟨x.mem, x.regs frontier⟩ + 1)) ∧
          ⟨y.mem, y.regs frontier⟩ = (Memory.spec w).clientState ⟨x.mem, x.regs frontier⟩ (p d) ∧
          (∀ i : Fin m, y.regs (tmp (Fin.castAdd (n + 1) i)) =
            output ((Memory.spec w).clientResult ⟨x.mem, x.regs frontier⟩ (p d)) i) ∧
          (∀ i, i ≠ frontier → (∀ j, tmp j ≠ i) → y.regs i = x.regs i))
    (emb : Fin (1 + k + (m + n + 1)) → Fin R) (hemb : emb.Injective)
    (d : δ) (x : Data R) (hx : x.Bounded W) (fr : ℕ)
    (hfr : x.regs (emb ⟨0, by omega⟩) = fr)
    (hsrc : ∀ i : Fin k, x.regs (emb ⟨1 + i.val, by omega⟩) = input d i)
    (hsafe : safe W d ⟨x.mem, fr⟩)
    (hv : (Memory.spec W).ValidHistory ⟨x.mem, fr⟩
      ((Memory.spec W).clientHistory ⟨x.mem, fr⟩ (p d))) :
    let rB := 1 + k + (m + n + 1)
    let bFr : Fin rB := ⟨0, by omega⟩
    let bSrc : Fin k → Fin rB := fun i => ⟨1 + i.val, by omega⟩
    let bTmp : Fin (m + n + 1) → Fin rB := fun j => ⟨1 + k + j.val, by omega⟩
    let bCode : Code .standard rB := (emit bFr bSrc bTmp).mapSimulates .exactStandard
    ∃ y, ExecWithin W (bCode.rename emb) x y
      (C * (memoryCost (p d) ⟨x.mem, fr⟩ + work d ⟨x.mem, fr⟩ + 1)) ∧
      y.Bounded W ∧
      ⟨y.mem, y.regs (emb bFr)⟩ = (Memory.spec 0).clientState ⟨x.mem, fr⟩ (p d) ∧
      (∀ i : Fin m, y.regs (emb (bTmp (Fin.castAdd (n + 1) i))) =
        output ((Memory.spec 0).clientResult ⟨x.mem, fr⟩ (p d)) i) ∧
      (∀ r, (∀ j, emb j ≠ r) → y.regs r = x.regs r) := by
  dsimp only
  let bFr : Fin (1 + k + (m + n + 1)) := ⟨0, by omega⟩
  let bSrc : Fin k → Fin (1 + k + (m + n + 1)) := fun i => ⟨1 + i.val, by omega⟩
  let bTmp : Fin (m + n + 1) → Fin (1 + k + (m + n + 1)) := fun j => ⟨1 + k + j.val, by omega⟩
  have htmp_inj : bTmp.Injective := fun a b hab =>
    Fin.ext (by have := congrArg Fin.val hab; simp [bTmp] at this; omega)
  have hd : ∀ i j, bSrc i ≠ bTmp j := fun i j hab => by
    have := congrArg Fin.val hab; simp [bSrc, bTmp] at this; omega
  have hf : ∀ j, bTmp j ≠ bFr := fun j hab => by
    have := congrArg Fin.val hab; simp [bTmp, bFr] at this
  have hs : ∀ i, bSrc i ≠ bFr := fun i hab => by
    have := congrArg Fin.val hab; simp [bSrc, bFr] at this
  have hbd : (x.comap emb).Bounded W := ⟨fun i => hx.1 (emb i), hx.2⟩
  have harg : (x.comap emb).regs ∘ bSrc = input d := funext fun i => hsrc i
  have hfr' : (x.comap emb).regs bFr = fr := hfr
  have hmem_eq : (⟨(x.comap emb).mem, (x.comap emb).regs bFr⟩ : Memory.State) = ⟨x.mem, fr⟩ := by
    rw [hfr']; rfl
  obtain ⟨y1, ey1, hy1_st, hy1_out, _⟩ :=
    (he bFr bSrc bTmp htmp_inj hd hf hs).2 W d (x.comap emb) hbd harg
      (hmem_eq.symm ▸ hsafe) (hmem_eq.symm ▸ hv)
  rw [hmem_eq] at ey1 hy1_st hy1_out
  rw [clientState_width W] at hy1_st
  rw [clientResult_width W] at hy1_out
  obtain ⟨z, hz, hz_comap, hz_other⟩ :=
    ExecWithin.rename_post_of_exec hemb (ey1.mapSimulates .exactStandard)
  refine ⟨z, hz, hz.bounded hx, ?_, fun i => ?_, hz_other⟩
  · have hm : z.mem = y1.mem := congrArg Data.mem hz_comap
    have hr : z.regs (emb bFr) = y1.regs bFr := congrArg (fun d => d.regs bFr) hz_comap
    rw [hm, hr]; exact hy1_st
  · have hr : z.regs (emb (bTmp (Fin.castAdd (n + 1) i))) =
        y1.regs (bTmp (Fin.castAdd (n + 1) i)) :=
      congrArg (fun d => d.regs (bTmp (Fin.castAdd (n + 1) i))) hz_comap
    rw [hr]; exact hy1_out i

/-! ### 2. Signed Encoding, Polynomial Nonnegativity, and Window Span Lemmas -/

/-- For nonnegative integers `z`, `2 * t ≤ Signed.encode z ↔ (t : ℤ) ≤ z`. -/
theorem two_mul_le_signed_encode_iff {z : ℤ} (hz : 0 ≤ z) (t : ℕ) :
    2 * t ≤ Signed.encode z ↔ (t : ℤ) ≤ z := by
  simp only [signed_encode_eq, not_lt.mpr hz, ↓reduceIte, add_zero]
  have hnat : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz
  constructor
  · intro h
    have h1 : t ≤ z.natAbs := by omega
    rw [← hnat]; exact_mod_cast h1
  · intro h
    have h1 : t ≤ z.natAbs := by
      have : (t : ℤ) ≤ (z.natAbs : ℤ) := by rw [hnat]; exact h
      exact_mod_cast this
    omega

/-- For even `q`, `ovGroupSumInt r q grp y ≥ 0`. -/
theorem ovGroupSumInt_nonneg {s d : ℕ} (r q : ℕ) (hq : Even q)
    (grp : Fin s → Fin d → Bool) (y : Fin d → Bool) :
    0 ≤ ovGroupSumInt r q grp y := by
  rw [ovGroupSumInt_eq_sum]
  exact Finset.sum_nonneg fun l _ => hq.pow_nonneg _

/-- For even `q`, `cpGroupSumInt q grp y ≥ 0`. -/
theorem cpGroupSumInt_nonneg {s d : ℕ} (q : ℕ) (hq : Even q)
    (grp : Fin s → Fin d → Bool) (y : Fin d → Bool) :
    0 ≤ cpGroupSumInt q grp y := by
  rw [cpGroupSumInt_eq_sum]
  exact Finset.sum_nonneg fun l _ => hq.pow_nonneg _

/-- If `grp l` is orthogonal to `y` and `q` is even, `ovGroupSumInt r q grp y ≥ r ^ q`. -/
theorem ovGroupSumInt_ge_of_orth {s d : ℕ} (r q : ℕ) (hq : Even q)
    (grp : Fin s → Fin d → Bool) (y : Fin d → Bool) (l : Fin s)
    (horth : bitInnerProd (grp l) y = 0) :
    (r : ℤ) ^ q ≤ ovGroupSumInt r q grp y := by
  rw [ovGroupSumInt_eq_sum]
  have hterm : ((bitInnerProd (grp l) y : ℤ) - (r : ℤ)) ^ q = (r : ℤ) ^ q := by
    rw [horth, Nat.cast_zero, zero_sub, hq.neg_pow]
  rw [← hterm]
  exact Finset.single_le_sum
    (f := fun i => ((bitInnerProd (grp i) y : ℤ) - (r : ℤ)) ^ q)
    (fun i _ => hq.pow_nonneg _) (Finset.mem_univ l)

/-- If `hammingDist (grp l) y ≤ tMax`, `2 * tMax ≤ d`, and `q` is even, then
`cpGroupSumInt q grp y ≥ (d - 2 * tMax) ^ q`. -/
theorem cpGroupSumInt_ge_of_close {s d : ℕ} (q tMax : ℕ) (hq : Even q) (ht : 2 * tMax ≤ d)
    (grp : Fin s → Fin d → Bool) (y : Fin d → Bool) (l : Fin s)
    (hclose : hammingDist (grp l) y ≤ tMax) :
    ((d - 2 * tMax : ℕ) : ℤ) ^ q ≤ cpGroupSumInt q grp y := by
  rw [cpGroupSumInt_eq_sum]
  have h1 : ((d - 2 * tMax : ℕ) : ℤ) ≤ (d : ℤ) - 2 * (hammingDist (grp l) y : ℤ) := by
    omega
  have hpow : ((d - 2 * tMax : ℕ) : ℤ) ^ q ≤
      ((d : ℤ) - 2 * (hammingDist (grp l) y : ℤ)) ^ q :=
    pow_le_pow_left₀ (Int.natCast_nonneg _) h1 q
  have hneg : ((d : ℤ) - 2 * (hammingDist (grp l) y : ℤ)) ^ q =
      (2 * (hammingDist (grp l) y : ℤ) - (d : ℤ)) ^ q := by
    rw [← hq.neg_pow]; ring_nf
  rw [hneg] at hpow
  exact hpow.trans (Finset.single_le_sum
    (f := fun i => (2 * (hammingDist (grp i) y : ℤ) - (d : ℤ)) ^ q)
    (fun i _ => hq.pow_nonneg _) (Finset.mem_univ l))

/-- Output buffer of `DenseMatMul` lies past `inputEnd` and strictly inside the dynamic window. -/
theorem output_spans_lt_window {M N A S : ℕ}
    (hM : M ^ 10 ≤ N) (hN : 10 ^ 50 ≤ N) (hS : N + N ^ 2 + A + 2 ≤ S) :
    let m := Nat.clog 4 M
    QueriedProduct.inputEnd m N (N ^ 2) ≤ QueriedProduct.outputBase (10 * m) m N (N ^ 2) ∧
    QueriedProduct.outputBase (10 * m) m N (N ^ 2) + N ^ 2 <
      MemoryWindow.dynamicWindowSize 128 S := by
  dsimp only
  set m := Nat.clog 4 M
  have hsep : QueriedProduct.inputEnd m N (N ^ 2) ≤
      QueriedProduct.outputBase (10 * m) m N (N ^ 2) := by
    unfold QueriedProduct.outputBase QueriedProduct.groupedBase QueriedProduct.originalBase
      QueriedProduct.codeBase QueriedProduct.offsetBase QueriedProduct.snapshotBase
    omega
  have hend : QueriedProduct.outputBase (10 * m) m N (N ^ 2) + N ^ 2 ≤
      QueriedProduct.wordBudget (10 * m) m N (N ^ 2) := by
    unfold QueriedProduct.wordBudget QueriedProduct.memoryEnd QueriedProduct.stampBase
      QueriedProduct.scratchBase
    have := Nat.zero_le (2 * (10 * m + 1) * 10 ^ (10 * m))
    have := Nat.zero_le (10 ^ (10 * m))
    omega
  obtain ⟨_, h10⟩ := ten_pow_clog_le_of_pow_ten_le hM hN
  have hW₀ : QueriedProduct.admissionWidth (10 * m) m N (N ^ 2) A ≤
      MemoryWindow.dynamicWidth 128 S :=
    (dense_admissionWidth_le h10).trans (Nat.mul_le_mul_left 128 (Nat.clog_mono_right 2 hS))
  obtain ⟨_, _, hbudget⟩ := QueriedProduct.admission_bounds hW₀
  have hlt : QueriedProduct.wordBudget (10 * m) m N (N ^ 2) <
      MemoryWindow.dynamicWindowSize 128 S := hbudget
  exact ⟨hsep, lt_of_le_of_lt hend hlt⟩

/-- `4 ^ Nat.clog 4 M ≤ 4 * M + 1`. -/
theorem four_pow_clog_four_le' (M : ℕ) : 4 ^ Nat.clog 4 M ≤ 4 * M + 1 := by
  by_cases hM : M ≤ 1
  · interval_cases M <;> decide
  · have hpos : 0 < Nat.clog 4 M := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mpr (by omega)
    have hlt : 4 ^ (Nat.clog 4 M - 1) < M :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mp (by omega)
    have hpow : 4 ^ Nat.clog 4 M = 4 * 4 ^ (Nat.clog 4 M - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    omega

/-! ### 3. Explicit Worst-Case Runtime Envelope and Total Hit Counters -/

/-- Worst-case instruction-count envelope for the polynomial-method engine (up to a universal
constant factor independent of all parameters). -/
def polyMethodTime (n d D q M_tot N s budget S_param : ℕ) : ℕ :=
  n * (D + 1) * (q + 1) * (M_tot + 1) +
    s * ((Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.clog 2 S_param + 1) +
    budget * s * (d + 1) + s * n * (d + 1) + (q + 1) ^ 2 + 1

/-- Explicit formula for `polyMethodTime`. -/
theorem polyMethodTime_eq (n d D q M_tot N s budget S_param : ℕ) :
    polyMethodTime n d D q M_tot N s budget S_param =
      n * (D + 1) * (q + 1) * (M_tot + 1) +
        s * ((Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.clog 2 S_param + 1) +
        budget * s * (d + 1) + s * n * (d + 1) + (q + 1) ^ 2 + 1 := by rfl

/-- `polyMethodTime` is always at least `1`. -/
theorem one_le_polyMethodTime (n d D q M_tot N s budget S_param : ℕ) :
    1 ≤ polyMethodTime n d D q M_tot N s budget S_param := by
  rw [polyMethodTime_eq]; omega

/-- Total number of flagged `(group, query)` pairs in `Fin N × Fin n` for OV with shift `r` and
degree `q`. -/
def ovTotalHits {n d : ℕ} (s r q : ℕ) (X Y : Fin n → Fin d → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin (n / s) × Fin n)).filter fun ij =>
    (r : ℤ) ^ q ≤ ovGroupSumInt r q (groupSlice s X ij.1) (Y ij.2)).card

/-- Total number of flagged `(group, query)` pairs in `Fin N × Fin n` for CP with threshold `tMax`
and degree `q`. -/
def cpTotalHits {n d : ℕ} (s q tMax : ℕ) (X Y : Fin n → Fin d → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin (n / s) × Fin n)).filter fun ij =>
    ((d - 2 * tMax : ℕ) : ℤ) ^ q ≤ cpGroupSumInt q (groupSlice s X ij.1) (Y ij.2)).card

/-- Explicit cardinality characterization of `ovTotalHits`. -/
theorem ovTotalHits_eq_card {n d : ℕ} (s r q : ℕ) (X Y : Fin n → Fin d → Bool) :
    ovTotalHits s r q X Y =
      ((Finset.univ : Finset (Fin (n / s) × Fin n)).filter fun ij =>
        (r : ℤ) ^ q ≤ ovGroupSumInt r q (groupSlice s X ij.1) (Y ij.2)).card := by
  rfl

/-- Explicit cardinality characterization of `cpTotalHits`. -/
theorem cpTotalHits_eq_card {n d : ℕ} (s q tMax : ℕ) (X Y : Fin n → Fin d → Bool) :
    cpTotalHits s q tMax X Y =
      ((Finset.univ : Finset (Fin (n / s) × Fin n)).filter fun ij =>
        ((d - 2 * tMax : ℕ) : ℤ) ^ q ≤ cpGroupSumInt q (groupSlice s X ij.1) (Y ij.2)).card := by
  rfl

private theorem block_end_le_of_mem_range {n N s blk : ℕ} (hNs : N * s ≤ n)
    (hblk : blk ∈ Finset.range s) : (blk + 1) * N ≤ n := by
  have h1 : (blk + 1) * N ≤ s * N := Nat.mul_le_mul_right N (Finset.mem_range.mp hblk)
  rw [Nat.mul_comm s N] at h1
  exact h1.trans hNs

/-- Summing hits over `s` disjoint `N`-blocks never exceeds the total hits over `Fin N × Fin n`. -/
theorem block_sum_le_total {n N s : ℕ} (hNs : N * s ≤ n) (P : Fin N → Fin n → Prop)
    [∀ i j, Decidable (P i j)] :
    ∑ blk ∈ Finset.range s,
      ((Finset.univ : Finset (Fin N × Fin N)).filter fun ij =>
        if h : blk * N + ij.2.val < n then P ij.1 ⟨blk * N + ij.2.val, h⟩ else False).card ≤
      ((Finset.univ : Finset (Fin N × Fin n)).filter fun ij => P ij.1 ij.2).card := by
  have hcard : ∀ blk ∈ Finset.range s,
      ((Finset.univ : Finset (Fin N × Fin N)).filter fun ij =>
        if h : blk * N + ij.2.val < n then P ij.1 ⟨blk * N + ij.2.val, h⟩ else False).card =
      ((Finset.univ : Finset (Fin N × Fin n)).filter fun ij =>
        P ij.1 ij.2 ∧ blk * N ≤ ij.2.val ∧ ij.2.val < (blk + 1) * N).card := by
    intro blk hblk
    have hblk_end : (blk + 1) * N ≤ n := block_end_le_of_mem_range hNs hblk
    refine Finset.card_bij
      (fun ij _ => (ij.1, ⟨blk * N + ij.2.val, by rw [Nat.add_one_mul] at hblk_end; omega⟩))
      ?_ ?_ ?_
    · intro ij hij
      have hp := (Finset.mem_filter.mp hij).2
      have hlt : blk * N + ij.2.val < n := by rw [Nat.add_one_mul] at hblk_end; omega
      simp only [hlt, ↓reduceDIte] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, ?_, ?_⟩
      · dsimp only; omega
      · dsimp only; rw [Nat.add_one_mul]; omega
    · intro a _ b _ hab
      have h1 : a.1 = b.1 := congrArg (fun p : Fin N × Fin n => p.1) hab
      have h2 : blk * N + a.2.val = blk * N + b.2.val :=
        congrArg (fun p : Fin N × Fin n => p.2.val) hab
      exact Prod.ext h1 (Fin.ext (by omega))
    · intro ij hij
      obtain ⟨_, hp, hlo, hhi⟩ := Finset.mem_filter.mp hij
      have hj_lt : ij.2.val - blk * N < N := by rw [Nat.add_one_mul] at hhi; omega
      refine ⟨(ij.1, ⟨ij.2.val - blk * N, hj_lt⟩), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have heq : blk * N + (ij.2.val - blk * N) = ij.2.val := by omega
        have hlt : blk * N + (ij.2.val - blk * N) < n := by rw [heq]; exact ij.2.isLt
        simp only [hlt, ↓reduceDIte]
        have hfin : (⟨blk * N + (ij.2.val - blk * N), hlt⟩ : Fin n) = ij.2 := Fin.ext heq
        rw [hfin]; exact hp
      · exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
  rw [Finset.sum_congr rfl hcard, ← Finset.card_biUnion]
  · refine Finset.card_le_card fun ij hij => ?_
    obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hij
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2.1⟩
  · intro b1 _ b2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ij h1 h2
    obtain ⟨_, _, h1lo, h1hi⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, h2lo, h2hi⟩ := Finset.mem_filter.mp h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (b1 + 1) * N ≤ b2 * N := Nat.mul_le_mul_right N hlt; omega
    · have : (b2 + 1) * N ≤ b1 * N := Nat.mul_le_mul_right N hgt; omega

/-! ### 4. Algebraic Total-Runtime Envelope Lemma -/

/-- Combines the step budgets of Phase A (`initPolyProg`), Phase B (`s` blocks of `fillY` +
`DenseMatMul` + `blockScan`), and Phase C (`finishPolyProg`) into a single multiple of
`polyMethodTime`. -/
theorem polyMethodTime_envelope
    {CInit CFill CScan CFin n d D q M_tot d4 N s budget S_param : ℕ}
    {mcInit wkInit mcFin wkFin : ℕ}
    (hNs : N * s ≤ n) (hN_pos : 0 < N) (hs_pos : 0 < s) (hrem_lt : n - N * s < s)
    (hd4_le : d4 ≤ 4 * M_tot + 1)
    (hmcInit : mcInit ≤
      32 + 4 * (q + 1) ^ 2 + 4 * D * (q + 1) + 2 * N ^ 2 +
        N * (M_tot + s * ((q + 1) + 2 + D * (1 + q * (2 * M_tot + 3)) +
          (q + 1) * (2 + 3 * M_tot)) + d4 + (q + 1) * (3 + 2 * M_tot)))
    (hwkInit : wkInit ≤
      3 * n + 4 * (q + 1) ^ 2 + D * (q + 1) + M_tot + N * (N + 1) +
        N * (M_tot + s * ((q + 1) + D * (q * (M_tot + 1) + 1) +
          (q + 1) * (M_tot + 1) + 1) + d4 + (q + 1) * (M_tot + 1) + 1))
    (hmcFin : mcFin ≤ 4 + 2 * (n - N * s) * (n * (2 * d + 4)) + 4 * n)
    (hwkFin : wkFin ≤ 2 * (n - N * s) * (n * (d + 1) + 1)) :
    let T_fill := CFill * ((d4 * N + N * ((q + 1) + 2 +
      D * (1 + q * (2 * M_tot + 3)) + (q + 1) * (2 + 2 * M_tot))) +
      (d4 * N + N * ((q + 1) + D * (q * (M_tot + 1) + 1) +
      (q + 1) * (M_tot + 1) + 1)) + 1)
    let T_dm := DenseMatMul.timeBound N S_param
    let T_scan_base := CScan * (2 * (N * N) + N * (N + 1) + 1)
    let T_hit := CScan * (1 + s * (2 * d + 4) + s * (d + 1))
    let C_tot := 1400000000 + 200 * (CInit + CFill + CScan + CFin + 1)
    (7 + CInit * (mcInit + wkInit + 1) + 18) +
      ((s * (T_fill + T_dm + T_scan_base + 42) + budget * T_hit + 2) +
        (1 + (15 + (CFin * (mcFin + wkFin + 1) + 1)))) ≤
      C_tot * polyMethodTime n d D q M_tot N s budget S_param := by
  intro T_fill T_dm T_scan_base T_hit C_tot
  set PT := polyMethodTime n d D q M_tot N s budget S_param
  have hNsq : N * N = N ^ 2 := (sq N).symm
  have hn_pos : 0 < n := by
    have : 1 * 1 ≤ N * s := Nat.mul_le_mul hN_pos hs_pos
    omega
  have hA_term : mcInit + wkInit + 1 ≤ 80 * PT := by
    have hNsq_le : N ^ 2 ≤ s * ((Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.clog 2 S_param + 1) := by
      have h1 : 1 ≤ (Nat.log 2 N + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
      have h2 : N ^ 2 ≤ (Nat.log 2 N + 1) ^ 2 * N ^ 2 := Nat.le_mul_of_pos_left _ h1
      have h3 : 1 * N ^ 2 ≤ s * ((Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.clog 2 S_param + 1) :=
        Nat.mul_le_mul hs_pos (by omega)
      simpa using h3
    have hprod_ge : N * s * (D + 1) * (q + 1) * (M_tot + 1) ≤
        n * (D + 1) * (q + 1) * (M_tot + 1) := by gcongr
    have h1_le : n ≤ n * (D + 1) * (q + 1) * (M_tot + 1) := by
      have : n * 1 * 1 * 1 ≤ n * (D + 1) * (q + 1) * (M_tot + 1) := by gcongr <;> omega
      simpa using this
    have hD_q_le : D * (q + 1) ≤ n * (D + 1) * (q + 1) * (M_tot + 1) := by
      have : 1 * D * (q + 1) * 1 ≤ n * (D + 1) * (q + 1) * (M_tot + 1) := by gcongr <;> omega
      simpa using this
    have hM_le : M_tot ≤ n * (D + 1) * (q + 1) * (M_tot + 1) := by
      have : 1 * 1 * 1 * M_tot ≤ n * (D + 1) * (q + 1) * (M_tot + 1) := by gcongr <;> omega
      simpa using this
    have hinner_m : N * (M_tot + s * ((q + 1) + 2 + D * (1 + q * (2 * M_tot + 3)) +
          (q + 1) * (2 + 3 * M_tot)) + d4 + (q + 1) * (3 + 2 * M_tot)) ≤
        20 * (n * (D + 1) * (q + 1) * (M_tot + 1)) := by
      have hstep : M_tot + s * ((q + 1) + 2 + D * (1 + q * (2 * M_tot + 3)) +
            (q + 1) * (2 + 3 * M_tot)) + d4 + (q + 1) * (3 + 2 * M_tot) ≤
          20 * (s * (D + 1) * (q + 1) * (M_tot + 1)) := by
        have hP : (D + 1) * (q + 1) * (M_tot + 1) =
            D * q * M_tot + D * q + D * M_tot + q * M_tot + D + q + M_tot + 1 := by ring
        have h1 : (q + 1) + 2 + D * (1 + q * (2 * M_tot + 3)) +
            (q + 1) * (2 + 3 * M_tot) ≤ 10 * ((D + 1) * (q + 1) * (M_tot + 1)) := by
          have hL : (q + 1) + 2 + D * (1 + q * (2 * M_tot + 3)) +
              (q + 1) * (2 + 3 * M_tot) =
              2 * (D * q * M_tot) + 3 * (D * q) + D + 3 * (q * M_tot) +
                3 * M_tot + 3 * q + 5 := by ring
          rw [hL, hP]; omega
        have h2 : M_tot + d4 + (q + 1) * (3 + 2 * M_tot) ≤
            10 * ((D + 1) * (q + 1) * (M_tot + 1)) := by
          have hL : (q + 1) * (3 + 2 * M_tot) = 2 * (q * M_tot) + 2 * M_tot + 3 * q + 3 := by ring
          rw [hL, hP]; omega
        have h3 : 10 * ((D + 1) * (q + 1) * (M_tot + 1)) ≤
            10 * (s * (D + 1) * (q + 1) * (M_tot + 1)) := by
          have : 1 * ((D + 1) * (q + 1) * (M_tot + 1)) ≤
              s * ((D + 1) * (q + 1) * (M_tot + 1)) := Nat.mul_le_mul_right _ hs_pos
          have ha : s * (D + 1) * (q + 1) * (M_tot + 1) =
              s * ((D + 1) * (q + 1) * (M_tot + 1)) := by ring
          rw [ha]; omega
        have hs1 : s * ((q + 1) + 2 + D * (1 + q * (2 * M_tot + 3)) +
            (q + 1) * (2 + 3 * M_tot)) ≤
            10 * (s * (D + 1) * (q + 1) * (M_tot + 1)) := by
          calc _ ≤ s * (10 * ((D + 1) * (q + 1) * (M_tot + 1))) := Nat.mul_le_mul_left s h1
            _ = _ := by ring
        omega
      calc _ ≤ N * (20 * (s * (D + 1) * (q + 1) * (M_tot + 1))) := Nat.mul_le_mul_left N hstep
        _ = 20 * (N * s * (D + 1) * (q + 1) * (M_tot + 1)) := by ring
        _ ≤ 20 * (n * (D + 1) * (q + 1) * (M_tot + 1)) := Nat.mul_le_mul_left 20 hprod_ge
    have hinner_w : N * (M_tot + s * ((q + 1) + D * (q * (M_tot + 1) + 1) +
          (q + 1) * (M_tot + 1) + 1) + d4 + (q + 1) * (M_tot + 1) + 1) ≤
        20 * (n * (D + 1) * (q + 1) * (M_tot + 1)) := by
      have hstep : M_tot + s * ((q + 1) + D * (q * (M_tot + 1) + 1) +
            (q + 1) * (M_tot + 1) + 1) + d4 + (q + 1) * (M_tot + 1) + 1 ≤
          20 * (s * (D + 1) * (q + 1) * (M_tot + 1)) := by
        have hP : (D + 1) * (q + 1) * (M_tot + 1) =
            D * q * M_tot + D * q + D * M_tot + q * M_tot + D + q + M_tot + 1 := by ring
        have h1 : (q + 1) + D * (q * (M_tot + 1) + 1) + (q + 1) * (M_tot + 1) + 1 ≤
            10 * ((D + 1) * (q + 1) * (M_tot + 1)) := by
          have hL : (q + 1) + D * (q * (M_tot + 1) + 1) + (q + 1) * (M_tot + 1) + 1 =
              D * q * M_tot + D * q + D + q * M_tot + 2 * q + M_tot + 3 := by ring
          rw [hL, hP]; omega
        have h2 : M_tot + d4 + (q + 1) * (M_tot + 1) + 1 ≤
            10 * ((D + 1) * (q + 1) * (M_tot + 1)) := by
          have hL : (q + 1) * (M_tot + 1) = q * M_tot + q + M_tot + 1 := by ring
          rw [hL, hP]; omega
        have h3 : 10 * ((D + 1) * (q + 1) * (M_tot + 1)) ≤
            10 * (s * (D + 1) * (q + 1) * (M_tot + 1)) := by
          have : 1 * ((D + 1) * (q + 1) * (M_tot + 1)) ≤
              s * ((D + 1) * (q + 1) * (M_tot + 1)) := Nat.mul_le_mul_right _ hs_pos
          have ha : s * (D + 1) * (q + 1) * (M_tot + 1) =
              s * ((D + 1) * (q + 1) * (M_tot + 1)) := by ring
          rw [ha]; omega
        have hs1 : s * ((q + 1) + D * (q * (M_tot + 1) + 1) + (q + 1) * (M_tot + 1) + 1) ≤
            10 * (s * (D + 1) * (q + 1) * (M_tot + 1)) := by
          calc _ ≤ s * (10 * ((D + 1) * (q + 1) * (M_tot + 1))) := Nat.mul_le_mul_left s h1
            _ = _ := by ring
        omega
      calc _ ≤ N * (20 * (s * (D + 1) * (q + 1) * (M_tot + 1))) := Nat.mul_le_mul_left N hstep
        _ = 20 * (N * s * (D + 1) * (q + 1) * (M_tot + 1)) := by ring
        _ ≤ 20 * (n * (D + 1) * (q + 1) * (M_tot + 1)) := Nat.mul_le_mul_left 20 hprod_ge
    have hN_N1 : N * (N + 1) ≤ 2 * N ^ 2 := by rw [sq]; nlinarith only [hN_pos]
    have h4D : 4 * D * (q + 1) = 4 * (D * (q + 1)) := Nat.mul_assoc _ _ _
    dsimp only [PT, polyMethodTime]; omega
  have hB_fill : s * T_fill ≤ 30 * CFill * PT := by
    have hstep : (d4 * N + N * ((q + 1) + 2 + D * (1 + q * (2 * M_tot + 3)) +
          (q + 1) * (2 + 2 * M_tot))) +
        (d4 * N + N * ((q + 1) + D * (q * (M_tot + 1) + 1) +
          (q + 1) * (M_tot + 1) + 1)) + 1 ≤
        30 * (N * (D + 1) * (q + 1) * (M_tot + 1)) := by
      have hP : (D + 1) * (q + 1) * (M_tot + 1) =
          D * q * M_tot + D * q + D * M_tot + q * M_tot + D + q + M_tot + 1 := by ring
      have h1 : d4 * N ≤ 5 * (N * (D + 1) * (q + 1) * (M_tot + 1)) := by
        have h4m : d4 ≤ 5 * ((D + 1) * (q + 1) * (M_tot + 1)) := by rw [hP]; omega
        calc d4 * N = N * d4 := Nat.mul_comm _ _
          _ ≤ N * (5 * ((D + 1) * (q + 1) * (M_tot + 1))) := Nat.mul_le_mul_left N h4m
          _ = _ := by ring
      have h2 : ((q + 1) + 2 + D * (1 + q * (2 * M_tot + 3)) + (q + 1) * (2 + 2 * M_tot)) +
          ((q + 1) + D * (q * (M_tot + 1) + 1) + (q + 1) * (M_tot + 1) + 1) ≤
          15 * ((D + 1) * (q + 1) * (M_tot + 1)) := by
        have hL : ((q + 1) + 2 + D * (1 + q * (2 * M_tot + 3)) + (q + 1) * (2 + 2 * M_tot)) +
            ((q + 1) + D * (q * (M_tot + 1) + 1) + (q + 1) * (M_tot + 1) + 1) =
            3 * (D * q * M_tot) + 4 * (D * q) + 2 * D + 3 * (q * M_tot) +
              3 * M_tot + 5 * q + 8 := by ring
        rw [hL, hP]; omega
      have h3 : N * (((q + 1) + 2 + D * (1 + q * (2 * M_tot + 3)) + (q + 1) * (2 + 2 * M_tot)) +
          ((q + 1) + D * (q * (M_tot + 1) + 1) + (q + 1) * (M_tot + 1) + 1)) ≤
          15 * (N * (D + 1) * (q + 1) * (M_tot + 1)) := by
        calc _ ≤ N * (15 * ((D + 1) * (q + 1) * (M_tot + 1))) := Nat.mul_le_mul_left N h2
          _ = _ := by ring
      have h4 : 1 ≤ N * (D + 1) * (q + 1) * (M_tot + 1) := by
        have : 1 * 1 * 1 * 1 ≤ N * (D + 1) * (q + 1) * (M_tot + 1) := by gcongr <;> omega
        simpa using this
      have hdist : N * ((q + 1) + 2 + D * (1 + q * (2 * M_tot + 3)) + (q + 1) * (2 + 2 * M_tot)) +
          N * ((q + 1) + D * (q * (M_tot + 1) + 1) + (q + 1) * (M_tot + 1) + 1) =
          N * (((q + 1) + 2 + D * (1 + q * (2 * M_tot + 3)) + (q + 1) * (2 + 2 * M_tot)) +
            ((q + 1) + D * (q * (M_tot + 1) + 1) + (q + 1) * (M_tot + 1) + 1)) :=
        (Nat.mul_add _ _ _).symm
      omega
    have hprod : s * (N * (D + 1) * (q + 1) * (M_tot + 1)) ≤ PT := by
      have h1 : s * (N * (D + 1) * (q + 1) * (M_tot + 1)) =
          (N * s) * (D + 1) * (q + 1) * (M_tot + 1) := by ring
      have h2 : (N * s) * (D + 1) * (q + 1) * (M_tot + 1) ≤
          n * (D + 1) * (q + 1) * (M_tot + 1) := by gcongr
      dsimp only [PT, polyMethodTime]; omega
    calc s * T_fill ≤ s * (CFill * (30 * (N * (D + 1) * (q + 1) * (M_tot + 1)))) :=
          Nat.mul_le_mul_left s (Nat.mul_le_mul_left CFill hstep)
      _ = 30 * CFill * (s * (N * (D + 1) * (q + 1) * (M_tot + 1))) := by ring
      _ ≤ 30 * CFill * PT := Nat.mul_le_mul_left _ hprod
  have hB_dm : s * T_dm ≤ 1400000000 * PT := by
    have hdm_le : T_dm ≤ 1400000000 * ((Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.clog 2 S_param + 1) := by
      dsimp only [T_dm]; rw [DenseMatMul.timeBound_eq]
      have hsq10 : (10 * Nat.log 2 N + 1) ^ 2 ≤ 100 * (Nat.log 2 N + 1) ^ 2 := by
        have hlin : 10 * Nat.log 2 N + 1 ≤ 10 * (Nat.log 2 N + 1) := by omega
        calc (10 * Nat.log 2 N + 1) ^ 2 ≤ (10 * (Nat.log 2 N + 1)) ^ 2 :=
              Nat.pow_le_pow_left hlin 2
          _ = 100 * (Nat.log 2 N + 1) ^ 2 := by ring
      have hmul : 13000000 * (10 * Nat.log 2 N + 1) ^ 2 * N ^ 2 ≤
          1300000000 * ((Nat.log 2 N + 1) ^ 2 * N ^ 2) := by
        calc _ ≤ 13000000 * (100 * (Nat.log 2 N + 1) ^ 2) * N ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 13000000 hsq10)
          _ = _ := by ring
      omega
    have hs_le : s * ((Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.clog 2 S_param + 1) ≤ PT := by
      dsimp only [PT, polyMethodTime]; omega
    calc s * T_dm ≤ s * (1400000000 * ((Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.clog 2 S_param + 1)) :=
          Nat.mul_le_mul_left s hdm_le
      _ = 1400000000 * (s * ((Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.clog 2 S_param + 1)) := by ring
      _ ≤ 1400000000 * PT := Nat.mul_le_mul_left _ hs_le
  have hB_scan : s * T_scan_base ≤ 4 * CScan * PT := by
    have h1 : 2 * (N * N) + N * (N + 1) + 1 ≤
        4 * ((Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.clog 2 S_param + 1) := by
      have hsq1 : 1 ≤ (Nat.log 2 N + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
      have hNsq1 : N ^ 2 ≤ (Nat.log 2 N + 1) ^ 2 * N ^ 2 := Nat.le_mul_of_pos_left _ hsq1
      have hN1 : N * (N + 1) ≤ 2 * N ^ 2 := by rw [sq]; nlinarith only [hN_pos]
      rw [hNsq]; omega
    have hs_le : s * ((Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.clog 2 S_param + 1) ≤ PT := by
      dsimp only [PT, polyMethodTime]; omega
    calc s * T_scan_base
        ≤ s * (CScan * (4 * ((Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.clog 2 S_param + 1))) :=
          Nat.mul_le_mul_left s (Nat.mul_le_mul_left CScan h1)
      _ = 4 * CScan * (s * ((Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.clog 2 S_param + 1)) := by ring
      _ ≤ 4 * CScan * PT := Nat.mul_le_mul_left _ hs_le
  have hB_hit : budget * T_hit ≤ 10 * CScan * PT := by
    have h1 : 1 + s * (2 * d + 4) + s * (d + 1) ≤ 10 * (s * (d + 1)) := by
      nlinarith only [hs_pos]
    have h2 : budget * (s * (d + 1)) ≤ PT := by
      dsimp only [PT, polyMethodTime]; rw [← Nat.mul_assoc]; omega
    calc budget * T_hit ≤ budget * (CScan * (10 * (s * (d + 1)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left CScan h1)
      _ = 10 * CScan * (budget * (s * (d + 1))) := by ring
      _ ≤ 10 * CScan * PT := Nat.mul_le_mul_left _ h2
  have hB_42 : s * 42 ≤ 42 * PT := by
    have h1 : s ≤ PT := by
      have h2 : s * 1 ≤ s * ((Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.clog 2 S_param + 1) :=
        Nat.mul_le_mul_left s (by omega)
      dsimp only [PT, polyMethodTime]; omega
    omega
  have hC_term : mcFin + wkFin + 1 ≤ 30 * PT := by
    have h1 : (n - N * s) * (n * (2 * d + 4)) ≤ 4 * (s * n * (d + 1)) := by
      have hle1 : (n - N * s) * (n * (2 * d + 4)) ≤ s * (n * (4 * (d + 1))) :=
        Nat.mul_le_mul hrem_lt.le (Nat.mul_le_mul_left n (by omega))
      calc _ ≤ s * (n * (4 * (d + 1))) := hle1
        _ = 4 * (s * n * (d + 1)) := by ring
    have h2 : (n - N * s) * (n * (d + 1) + 1) ≤ 2 * (s * n * (d + 1)) + s := by
      rw [Nat.mul_add, Nat.mul_one]
      have hle1 : (n - N * s) * (n * (d + 1)) ≤ s * (n * (d + 1)) :=
        Nat.mul_le_mul_right _ hrem_lt.le
      have hle2 : s * (n * (d + 1)) = s * n * (d + 1) := (Nat.mul_assoc _ _ _).symm
      omega
    have h3 : n ≤ s * n * (d + 1) := by
      have : 1 * n * 1 ≤ s * n * (d + 1) := by gcongr <;> omega
      simpa using this
    have h4 : s ≤ PT := by
      have : s * 1 ≤ s * ((Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.clog 2 S_param + 1) :=
        Nat.mul_le_mul_left s (by omega)
      dsimp only [PT, polyMethodTime]; omega
    have h5 : 1 ≤ PT := by dsimp only [PT, polyMethodTime]; omega
    have h6 : s * n * (d + 1) ≤ PT := by dsimp only [PT, polyMethodTime]; omega
    have h2a : 2 * (n - N * s) * (n * (2 * d + 4)) = 2 * ((n - N * s) * (n * (2 * d + 4))) :=
      Nat.mul_assoc _ _ _
    have h2b : 2 * (n - N * s) * (n * (d + 1) + 1) = 2 * ((n - N * s) * (n * (d + 1) + 1)) :=
      Nat.mul_assoc _ _ _
    omega
  have hPT1 : 1 ≤ PT := by dsimp only [PT, polyMethodTime]; omega
  have hPhi_bound : s * (T_fill + T_dm + T_scan_base + 42) + budget * T_hit ≤
      (1400000000 + 30 * CFill + 14 * CScan + 42) * PT := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have : (1400000000 + 30 * CFill + 14 * CScan + 42) * PT =
        1400000000 * PT + 30 * CFill * PT + 4 * CScan * PT + 10 * CScan * PT + 42 * PT := by ring
    omega
  have hInit_bound : CInit * (mcInit + wkInit + 1) ≤ 80 * CInit * PT := by
    calc _ ≤ CInit * (80 * PT) := Nat.mul_le_mul_left CInit hA_term
      _ = 80 * CInit * PT := by ring
  have hFin_bound : CFin * (mcFin + wkFin + 1) ≤ 30 * CFin * PT := by
    calc _ ≤ CFin * (30 * PT) := Nat.mul_le_mul_left CFin hC_term
      _ = 30 * CFin * PT := by ring
  have hsum_coef : (1400000000 + 30 * CFill + 14 * CScan + 42) * PT + 80 * CInit * PT +
      30 * CFin * PT + 44 * PT ≤ C_tot * PT := by
    have hl : (1400000000 + 30 * CFill + 14 * CScan + 42) * PT + 80 * CInit * PT +
        30 * CFin * PT + 44 * PT =
        (1400000000 + 80 * CInit + 30 * CFill + 14 * CScan + 30 * CFin + 86) * PT := by ring
    rw [hl]
    exact Nat.mul_le_mul_right PT (by dsimp only [C_tot]; omega)
  omega

/-! ### 5. OV and CP Correctness Deductions from Final `BestInv` -/

/-- Deduces `ovAccepts` from the final `BestInv false` invariant when total hits fit in `budget`. -/
theorem ov_accepts_of_finishPoly {n d N s q r budget metaBase : ℕ}
    {X Y : Fin n → Fin d → Bool} {mem : ℕ → ℕ} {retVal : ℕ}
    (hN_eq : N = n / s) (hNs : N * s ≤ n) (hN_pos : 0 < N) (hs_pos : 0 < s) (hq_even : Even q)
    (isBlkHit : ℕ → Fin N → Fin N → Prop) [∀ blk i j, Decidable (isBlkHit blk i j)]
    (hHit_iff : ∀ (blk : ℕ) (hblk : blk < s) (i j : Fin N),
      isBlkHit blk i j ↔
        (r : ℤ) ^ q ≤ ovGroupSumInt r q
          (groupSlice s X ⟨i.val, by rw [← hN_eq]; exact i.isLt⟩)
          (Y ⟨blk * N + j.val, by
            have h1 : (blk + 1) * N ≤ s * N := Nat.mul_le_mul_right N hblk
            rw [Nat.mul_comm s N, Nat.add_one_mul] at h1; omega⟩))
    (hbest : BestInv false X Y metaBase
      (fun a b =>
        ((∑ blk ∈ Finset.range s,
            ((Finset.univ : Finset (Fin N × Fin N)).filter fun ij =>
              isBlkHit blk ij.1 ij.2).card) ≤ budget ∧
          ∃ blk' < s, ∃ (i j : Fin N), isBlkHit blk' i j ∧ b.val = blk' * N + j.val ∧
            i.val * s ≤ a.val ∧ a.val < (i.val + 1) * s) ∨
        N * s ≤ a.val ∨ N * s ≤ b.val) mem)
    (hret : retVal = if mem metaBase =
      0 then 0 else 1 + mem (metaBase + 2) * n + mem (metaBase + 3))
    (htot : ovTotalHits s r q X Y ≤ budget) :
    ovAccepts (X, Y) (decodeOVOutput n retVal) := by
  rw [BestInv_false_iff] at hbest
  rw [hret]
  set prefHits := ∑ blk ∈ Finset.range s,
    ((Finset.univ : Finset (Fin N × Fin N)).filter fun ij => isBlkHit blk ij.1 ij.2).card
  by_cases hflag : mem metaBase = 0
  · simp only [hflag, ↓reduceIte, decodeOVOutput_zero, ovAccepts_none]
    intro a b horth
    have hpref_le : prefHits ≤ budget := by
      have hle : prefHits ≤ ovTotalHits s r q X Y := by
        have hblk_eq : ∀ blk ∈ Finset.range s,
            ((Finset.univ : Finset (Fin N × Fin N)).filter fun ij => isBlkHit blk ij.1 ij.2).card =
            ((Finset.univ : Finset (Fin N × Fin N)).filter fun ij =>
              if h : blk * N + ij.2.val < n then
                (r : ℤ) ^ q ≤ ovGroupSumInt r q
                  (groupSlice s X ⟨ij.1.val, by rw [← hN_eq]; exact ij.1.isLt⟩)
                  (Y ⟨blk * N + ij.2.val, h⟩)
              else False).card := by
          intro blk hblk
          have hblk_end : (blk + 1) * N ≤ n := block_end_le_of_mem_range hNs hblk
          congr 1; ext ij
          have hlt : blk * N + ij.2.val < n := by rw [Nat.add_one_mul] at hblk_end; omega
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt, ↓reduceDIte]
          exact hHit_iff blk (Finset.mem_range.mp hblk) ij.1 ij.2
        have hsum := block_sum_le_total hNs (fun (i : Fin N) (j : Fin n) =>
          (r : ℤ) ^ q ≤ ovGroupSumInt r q
            (groupSlice s X ⟨i.val, by rw [← hN_eq]; exact i.isLt⟩) (Y j))
        dsimp only [prefHits]
        rw [Finset.sum_congr rfl hblk_eq]
        refine hsum.trans (le_of_eq ?_)
        unfold ovTotalHits
        refine Finset.card_bij
          (fun ij _ => (⟨ij.1.val, by rw [← hN_eq]; exact ij.1.isLt⟩, ij.2))
          (fun ij hij => by
            obtain ⟨_, hp⟩ := Finset.mem_filter.mp hij
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
          (fun x _ y _ h => Prod.ext
            (Fin.ext (congrArg (fun p : Fin (n / s) × Fin n => p.1.val) h))
            (congrArg (fun p : Fin (n / s) × Fin n => p.2) h))
          (fun ij hij => ⟨(⟨ij.1.val, by rw [hN_eq]; exact ij.1.isLt⟩, ij.2),
            by obtain ⟨_, hp⟩ :=
              Finset.mem_filter.mp hij; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
            rfl⟩)
      exact hle.trans htot
    have hchk : (prefHits ≤ budget ∧ ∃ blk' < s, ∃ (i j : Fin N), isBlkHit blk' i j ∧
          b.val = blk' * N + j.val ∧ i.val * s ≤ a.val ∧ a.val < (i.val + 1) * s) ∨
        N * s ≤ a.val ∨ N * s ≤ b.val := by
      by_cases ha_strip : N * s ≤ a.val
      · exact Or.inr (Or.inl ha_strip)
      · by_cases hb_strip : N * s ≤ b.val
        · exact Or.inr (Or.inr hb_strip)
        · left
          have hblk_lt : b.val / N < s :=
            (Nat.div_lt_iff_lt_mul hN_pos).mpr (by rw [Nat.mul_comm]; omega)
          refine ⟨hpref_le, b.val / N, hblk_lt,
            ⟨a.val / s, (Nat.div_lt_iff_lt_mul hs_pos).mpr (by omega)⟩,
            ⟨b.val % N, Nat.mod_lt _ hN_pos⟩, ?_, ?_, ?_, ?_⟩
          · rw [hHit_iff _ hblk_lt]
            have hbe : (b.val / N) * N + b.val % N = b.val := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod b.val N
            have hae : (a.val / s) * s + a.val % s = a.val := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod a.val s
            refine ovGroupSumInt_ge_of_orth r q hq_even _ _ ⟨a.val % s, Nat.mod_lt _ hs_pos⟩ ?_
            have hax : groupSlice s X
                ⟨a.val / s, by rw [← hN_eq]; exact (Nat.div_lt_iff_lt_mul hs_pos).mpr (by omega)⟩
                ⟨a.val % s, Nat.mod_lt _ hs_pos⟩ = X a := by
              rw [groupSlice_apply s X _ _ (by dsimp only; omega)]
              congr 1; exact Fin.ext hae
            have hby : Y ⟨b.val / N * N + b.val % N, by omega⟩ = Y b := by
              congr 1; exact Fin.ext hbe
            rw [hax, hby]; exact horth
          · rw [Nat.mul_comm]; exact (Nat.div_add_mod b.val N).symm
          · exact Nat.div_mul_le_self a.val s
          · dsimp only; rw [Nat.add_one_mul]
            have h1 := Nat.div_add_mod a.val s; rw [Nat.mul_comm] at h1
            have h2 := Nat.mod_lt a.val hs_pos; omega
    have h1 := hbest.2.2 a b hchk horth
    omega
  · simp only [hflag, ↓reduceIte]
    have h1 : mem metaBase = 1 := by
      rcases hbest.1 with h0 | h1
      · exact absurd h0 hflag
      · exact h1
    obtain ⟨bi, bj, hbi, hbj, horth⟩ := hbest.2.1 h1
    rw [hbi, hbj, decodeOVOutput_pair, ovAccepts_some]
    exact horth

/-- Deduces `cpAccepts` from the final `BestInv true` invariant when total hits fit in `budget`
and some pair has Hamming distance `≤ tMax`. -/
theorem cp_accepts_of_finishPoly {n d N s q tMax budget metaBase : ℕ}
    {X Y : Fin n → Fin d → Bool} {mem : ℕ → ℕ} {retVal : ℕ}
    (hn : 0 < n) (hN_eq : N = n / s) (hNs : N * s ≤ n) (hN_pos : 0 < N) (hs_pos : 0 < s)
    (hq_even : Even q) (htMax_le : 2 * tMax ≤ d)
    (isBlkHit : ℕ → Fin N → Fin N → Prop) [∀ blk i j, Decidable (isBlkHit blk i j)]
    (hHit_iff : ∀ (blk : ℕ) (hblk : blk < s) (i j : Fin N),
      isBlkHit blk i j ↔
        ((d - 2 * tMax : ℕ) : ℤ) ^ q ≤ cpGroupSumInt q
          (groupSlice s X ⟨i.val, by rw [← hN_eq]; exact i.isLt⟩)
          (Y ⟨blk * N + j.val, by
            have h1 : (blk + 1) * N ≤ s * N := Nat.mul_le_mul_right N hblk
            rw [Nat.mul_comm s N, Nat.add_one_mul] at h1; omega⟩))
    (hbest : BestInv true X Y metaBase
      (fun a b =>
        ((∑ blk ∈ Finset.range s,
            ((Finset.univ : Finset (Fin N × Fin N)).filter fun ij =>
              isBlkHit blk ij.1 ij.2).card) ≤ budget ∧
          ∃ blk' < s, ∃ (i j : Fin N), isBlkHit blk' i j ∧ b.val = blk' * N + j.val ∧
            i.val * s ≤ a.val ∧ a.val < (i.val + 1) * s) ∨
        N * s ≤ a.val ∨ N * s ≤ b.val) mem)
    (hret : retVal =
      if mem (metaBase + 1) ≤ d then mem (metaBase + 2) * n + mem (metaBase + 3) else 0)
    (htot : cpTotalHits s q tMax X Y ≤ budget)
    (hex_close : ∃ i j : Fin n, hammingDist (X i) (Y j) ≤ tMax) :
    cpAccepts (X, Y) (decodeCPOutput hn retVal) := by
  rw [BestInv_true_iff] at hbest
  set prefHits := ∑ blk ∈ Finset.range s,
    ((Finset.univ : Finset (Fin N × Fin N)).filter fun ij => isBlkHit blk ij.1 ij.2).card
  have hnonempty : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  obtain ⟨⟨aStar, bStar⟩, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin n × Fin n))
      (fun p => hammingDist (X p.1) (Y p.2)) hnonempty
  obtain ⟨i0, j0, hclose0⟩ := hex_close
  have hstar_le : hammingDist (X aStar) (Y bStar) ≤ tMax :=
    (hmin (i0, j0) (Finset.mem_univ _)).trans hclose0
  have hpref_le : prefHits ≤ budget := by
    have hle : prefHits ≤ cpTotalHits s q tMax X Y := by
      have hblk_eq : ∀ blk ∈ Finset.range s,
          ((Finset.univ : Finset (Fin N × Fin N)).filter fun ij => isBlkHit blk ij.1 ij.2).card =
          ((Finset.univ : Finset (Fin N × Fin N)).filter fun ij =>
            if h : blk * N + ij.2.val < n then
              ((d - 2 * tMax : ℕ) : ℤ) ^ q ≤ cpGroupSumInt q
                (groupSlice s X ⟨ij.1.val, by rw [← hN_eq]; exact ij.1.isLt⟩)
                (Y ⟨blk * N + ij.2.val, h⟩)
            else False).card := by
        intro blk hblk
        have hblk_end : (blk + 1) * N ≤ n := block_end_le_of_mem_range hNs hblk
        congr 1; ext ij
        have hlt : blk * N + ij.2.val < n := by rw [Nat.add_one_mul] at hblk_end; omega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt, ↓reduceDIte]
        exact hHit_iff blk (Finset.mem_range.mp hblk) ij.1 ij.2
      have hsum := block_sum_le_total hNs (fun (i : Fin N) (j : Fin n) =>
        ((d - 2 * tMax : ℕ) : ℤ) ^ q ≤ cpGroupSumInt q
          (groupSlice s X ⟨i.val, by rw [← hN_eq]; exact i.isLt⟩) (Y j))
      dsimp only [prefHits]
      rw [Finset.sum_congr rfl hblk_eq]
      refine hsum.trans (le_of_eq ?_)
      unfold cpTotalHits
      refine Finset.card_bij
        (fun ij _ => (⟨ij.1.val, by rw [← hN_eq]; exact ij.1.isLt⟩, ij.2))
        (fun ij hij => by
          obtain ⟨_, hp⟩ := Finset.mem_filter.mp hij
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
        (fun x _ y _ h => Prod.ext
          (Fin.ext (congrArg (fun p : Fin (n / s) × Fin n => p.1.val) h))
          (congrArg (fun p : Fin (n / s) × Fin n => p.2) h))
        (fun ij hij => ⟨(⟨ij.1.val, by rw [hN_eq]; exact ij.1.isLt⟩, ij.2),
          by obtain ⟨_, hp⟩ :=
            Finset.mem_filter.mp hij; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
          rfl⟩)
    exact hle.trans htot
  have hchk : (prefHits ≤ budget ∧ ∃ blk' < s, ∃ (i j : Fin N), isBlkHit blk' i j ∧
        bStar.val = blk' * N + j.val ∧ i.val * s ≤ aStar.val ∧ aStar.val < (i.val + 1) * s) ∨
      N * s ≤ aStar.val ∨ N * s ≤ bStar.val := by
    by_cases ha_strip : N * s ≤ aStar.val
    · exact Or.inr (Or.inl ha_strip)
    · by_cases hb_strip : N * s ≤ bStar.val
      · exact Or.inr (Or.inr hb_strip)
      · left
        have hblk_lt : bStar.val / N < s :=
          (Nat.div_lt_iff_lt_mul hN_pos).mpr (by rw [Nat.mul_comm]; omega)
        refine ⟨hpref_le, bStar.val / N, hblk_lt,
          ⟨aStar.val / s, (Nat.div_lt_iff_lt_mul hs_pos).mpr (by omega)⟩,
          ⟨bStar.val % N, Nat.mod_lt _ hN_pos⟩, ?_, ?_, ?_, ?_⟩
        · rw [hHit_iff _ hblk_lt]
          have hbe : (bStar.val / N) * N + bStar.val % N = bStar.val := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod bStar.val N
          have hae : (aStar.val / s) * s + aStar.val % s = aStar.val := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod aStar.val s
          refine cpGroupSumInt_ge_of_close q tMax hq_even htMax_le _ _
            ⟨aStar.val % s, Nat.mod_lt _ hs_pos⟩ ?_
          have hax : groupSlice s X
              ⟨aStar.val / s, by rw [← hN_eq]; exact (Nat.div_lt_iff_lt_mul hs_pos).mpr (by omega)⟩
              ⟨aStar.val % s, Nat.mod_lt _ hs_pos⟩ =
              X aStar := by
            rw [groupSlice_apply s X _ _ (by dsimp only; omega)]
            congr 1; exact Fin.ext hae
          have hby : Y ⟨bStar.val / N * N + bStar.val % N, by omega⟩ = Y bStar := by
            congr 1; exact Fin.ext hbe
          rw [hax, hby]; exact hstar_le
        · rw [Nat.mul_comm]; exact (Nat.div_add_mod bStar.val N).symm
        · exact Nat.div_mul_le_self aStar.val s
        · dsimp only; rw [Nat.add_one_mul]
          have h1 := Nat.div_add_mod aStar.val s; rw [Nat.mul_comm] at h1
          have h2 := Nat.mod_lt aStar.val hs_pos; omega
  have hbd_le : mem (metaBase + 1) ≤ hammingDist (X aStar) (Y bStar) :=
    hbest.2.2 aStar bStar hchk
  have hbd_le_d : mem (metaBase + 1) ≤ d := hbd_le.trans (hammingDist_le _ _)
  obtain ⟨bi, bj, hbi, hbj, hdist_eq⟩ := hbest.2.1 hbd_le_d
  rw [hret]
  simp only [hbd_le_d, ↓reduceIte, hbi, hbj, decodeCPOutput_pair, cpAccepts_iff]
  intro a b
  rw [← hdist_eq]
  exact hbd_le.trans (hmin (a, b) (Finset.mem_univ _))

end Papers.arxiv_2410_22477
