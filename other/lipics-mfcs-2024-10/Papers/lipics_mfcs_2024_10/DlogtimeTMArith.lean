module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and
   Juha Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary
   Differential Equations", lipics-mfcs-2024-10, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.CircuitModel
public import «Papers».lipics_mfcs_2024_10.DlogtimeSearch

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Linear-in-`binLen n` Work-Tape Primitives and `dclInput` Parsing

Provides reusable multi-tape `TMBlock` subroutines running in `O(binLen n)` steps:
- Tape invariants `IsBinTape`, `IsUnaryTape`, `IsBlankTape`, and `haltsWith_while_budget`.
- Work-tape cursor/copy/clear/strip/unary primitives.
- Amortized `O(m + binLen N)` total time bound for `m` consecutive binary increments
  (`idxIncBlock ; rewindIdx`).
- Linear-time parser `readDclInput` extracting `(n, binLen n, tag, e, a, b)` from
  `F.dclInput n tag e a b` in `O(binLen n + 1)` steps.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

namespace TMBlock

/-! ### Generic `HaltsWith` Combinators and Budgeted Loops -/

/-- Sequential composition for `HaltsWith` when the second block halts from any start time `t₁`.
-/
theorem haltsWith_seq_any {k : ℕ} {A B : TMBlock k} {inp : ℕ → RATMSym} {t₀ b₁ b₂ : ℕ}
    {ts ts₁ ts₂ : RATMTapes k}
    (hA : A.HaltsWith inp t₀ ts b₁ ts₁)
    (hB : ∀ t₁, B.HaltsWith inp t₁ ts₁ b₂ ts₂) :
    (seq A B).HaltsWith inp t₀ ts (b₁ + b₂) ts₂ :=
  haltsWith_seq_of hA (fun s₁ _ _ ↦ hB (t₀ + s₁))

theorem haltsWith_ifElse_true {k : ℕ}
    {cond : RATMSym → (Fin k → RATMSym) → RATMSym → Bool}
    {A B : TMBlock k} {inp : ℕ → RATMSym} {t₀ b : ℕ} {ts ts' : RATMTapes k}
    (hc : cond (inp (readIdxAddr (t₀ + 1) ts.idxTape))
      (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead) = true)
    (hA : A.HaltsWith inp (t₀ + 1) ts b ts') :
    (ifElse cond A B).HaltsWith inp t₀ ts (1 + b) ts' :=
  let ⟨s, hs, ha⟩ := hA
  ⟨1 + s, by omega, haltsAt_ifElse_true hc ha⟩

theorem haltsWith_ifElse_false {k : ℕ}
    {cond : RATMSym → (Fin k → RATMSym) → RATMSym → Bool}
    {A B : TMBlock k} {inp : ℕ → RATMSym} {t₀ b : ℕ} {ts ts' : RATMTapes k}
    (hc : cond (inp (readIdxAddr (t₀ + 1) ts.idxTape))
      (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead) = false)
    (hB : B.HaltsWith inp (t₀ + 1) ts b ts') :
    (ifElse cond A B).HaltsWith inp t₀ ts (1 + b) ts' :=
  let ⟨s, hs, ha⟩ := hB
  ⟨1 + s, by omega, haltsAt_ifElse_false hc ha⟩

/-- Budgeted `whileLoop` induction: proves `HaltsWith ... (budget + 1)` cleanly for both
fixed-cost and amortized-cost loops. -/
theorem haltsWith_while_budget {k : ℕ}
    {cond : RATMSym → (Fin k → RATMSym) → RATMSym → Bool}
    {body : TMBlock k} {inp : ℕ → RATMSym}
    (inv : ℕ → ℕ → ℕ → RATMTapes k → Prop)
    (post : RATMTapes k → Prop)
    (hdone : ∀ budget t₀ ts, inv 0 budget t₀ ts →
      cond (inp (readIdxAddr (t₀ + 1) ts.idxTape))
        (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead) = false ∧ post ts)
    (hstep : ∀ m budget t₀ ts, inv (m + 1) budget t₀ ts →
      cond (inp (readIdxAddr (t₀ + 1) ts.idxTape))
        (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead) = true ∧
      ∃ s₁ ts₁ budget', 1 + s₁ + budget' ≤ budget ∧
        body.HaltsAt inp (t₀ + 1) ts s₁ ts₁ ∧ inv m budget' (t₀ + 1 + s₁) ts₁) :
    ∀ m budget t₀ ts, inv m budget t₀ ts →
      ∃ ts', post ts' ∧ (whileLoop cond body).HaltsWith inp t₀ ts (budget + 1) ts' := by
  intro m
  induction m with
  | zero =>
    intro budget t₀ ts hinv
    rcases hdone budget t₀ ts hinv with ⟨hc, hp⟩
    exact ⟨ts, hp, 1, by omega, haltsAt_whileLoop_false hc⟩
  | succ m ih =>
    intro budget t₀ ts hinv
    rcases hstep m budget t₀ ts hinv with ⟨hc, s₁, ts₁, budget', hbd, hb, hinv'⟩
    rcases ih budget' (t₀ + 1 + s₁) ts₁ hinv' with ⟨ts', hp, s₂, hs₂, hw⟩
    exact ⟨ts', hp, 1 + s₁ + s₂, by omega, haltsAt_whileLoop_step hc hb hw⟩

/-- Repeat a block `n` times sequentially. -/
@[expose] def repeatBlock {k : ℕ} (A : TMBlock k) : ℕ → TMBlock k
  | 0 => noop k
  | m + 1 => seq (repeatBlock A m) A

/-- Wait `m` stay steps (ensures `t₀` dominates index address length even when `n = 0`). -/
@[expose] def staySteps (k m : ℕ) : TMBlock k :=
  repeatBlock (act (stayAct k)) m

theorem haltsAt_staySteps {k : ℕ} (m : ℕ) (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes k) :
    (staySteps k m).HaltsAt inp t₀ ts m ts := by
  induction m generalizing t₀ with
  | zero => exact haltsAt_noop inp t₀ ts
  | succ m ih =>
    have hact : (act (stayAct k)).HaltsAt inp (t₀ + m) ts 1 ts := by
      have h := haltsAt_act (stayAct k) inp (t₀ + m) ts
      have heq :
          ({ workTapes := fun i ↦ Function.update (ts.workTapes i) (ts.workHeads i)
               ((stayAct k (inp (readIdxAddr (t₀ + m + 1) ts.idxTape))
                 (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead)).1 i).1
             workHeads := fun i ↦ ts.workHeads i +
               ((stayAct k (inp (readIdxAddr (t₀ + m + 1) ts.idxTape))
                 (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead)).1 i).2.delta
             idxTape := Function.update ts.idxTape ts.idxHead
               (stayAct k (inp (readIdxAddr (t₀ + m + 1) ts.idxTape))
                 (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead)).2.1
             idxHead := ts.idxHead +
               (stayAct k (inp (readIdxAddr (t₀ + m + 1) ts.idxTape))
                 (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead)).2.2.delta } :
            RATMTapes k) = ts := by
        simpa [stayAct] using update_tapes_stay ts
      dsimp only at h
      rwa [heq] at h
    exact haltsAt_seq (ih t₀) hact

/-- Update only work tape `i` (leaving all other work tapes and the index tape unchanged). -/
@[expose] def workAct {k : ℕ} (i : Fin k)
    (fn : RATMSym → RATMSym → RATMSym × TapeMove) : TMBlock k :=
  act (fun inpSym ws ix ↦
    (fun j ↦ if j = i then fn inpSym (ws i) else (ws j, .stay), (ix, .stay)))

/-- Move head on work tape `i` right without modifying any cell. -/
@[expose] def workMoveRight {k : ℕ} (i : Fin k) : TMBlock k :=
  workAct i (fun _ sym ↦ (sym, .right))

/-- Move head on work tape `i` left without modifying any cell. -/
@[expose] def workMoveLeft {k : ℕ} (i : Fin k) : TMBlock k :=
  workAct i (fun _ sym ↦ (sym, .left))

/-- Write `sym` on work tape `i` and move by `mv`. -/
@[expose] def workWrite {k : ℕ} (i : Fin k) (sym : RATMSym) (mv : TapeMove) : TMBlock k :=
  workAct i (fun _ _ ↦ (sym, mv))

/-- Update two work tapes `i, j` simultaneously in 1 step (`i ≠ j`). -/
@[expose] def workAct2 {k : ℕ} (i j : Fin k)
    (fn : RATMSym → RATMSym → RATMSym → (RATMSym × TapeMove) × (RATMSym × TapeMove)) :
    TMBlock k :=
  act (fun inpSym ws ix ↦
    let res := fn inpSym (ws i) (ws j)
    (fun l ↦ if l = i then res.1 else if l = j then res.2 else (ws l, .stay), (ix, .stay)))

/-- Update work tape `i` and the index tape simultaneously in 1 step. -/
@[expose] def workIdxAct {k : ℕ} (i : Fin k)
    (fn : RATMSym → RATMSym → RATMSym → (RATMSym × TapeMove) × (RATMSym × TapeMove)) :
    TMBlock k :=
  act (fun inpSym ws ix ↦
    let res := fn inpSym (ws i) ix
    (fun l ↦ if l = i then res.1 else (ws l, .stay), res.2))

/-- Helper updating a single work tape `i` in `RATMTapes k`. -/
@[expose] def setWorkTape {k : ℕ} (ts : RATMTapes k) (i : Fin k)
    (t' : ℤ → RATMSym) (hd' : ℤ) : RATMTapes k where
  workTapes := Function.update ts.workTapes i t'
  workHeads := Function.update ts.workHeads i hd'
  idxTape := ts.idxTape
  idxHead := ts.idxHead

theorem haltsAt_workAct {k : ℕ} (i : Fin k)
    (fn : RATMSym → RATMSym → RATMSym × TapeMove)
    (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes k) :
    let res := fn (inp (readIdxAddr (t₀ + 1) ts.idxTape)) (ts.workTapes i (ts.workHeads i))
    (workAct i fn).HaltsAt inp t₀ ts 1
      (setWorkTape ts i
        (Function.update (ts.workTapes i) (ts.workHeads i) res.1)
        (ts.workHeads i + res.2.delta)) := by
  have h := haltsAt_act (fun inpSym ws ix ↦
    (fun j ↦ if j = i then fn inpSym (ws i) else (ws j, .stay), (ix, .stay))) inp t₀ ts
  have heq :
      ({ workTapes := fun l ↦ Function.update (ts.workTapes l) (ts.workHeads l)
          (if l = i then
            fn (inp (readIdxAddr (t₀ + 1) ts.idxTape)) (ts.workTapes i (ts.workHeads i))
            else (ts.workTapes l (ts.workHeads l), TapeMove.stay)).1
         workHeads := fun l ↦ ts.workHeads l +
          (if l = i then
            fn (inp (readIdxAddr (t₀ + 1) ts.idxTape)) (ts.workTapes i (ts.workHeads i))
            else (ts.workTapes l (ts.workHeads l), TapeMove.stay)).2.delta
         idxTape := Function.update ts.idxTape ts.idxHead (ts.idxTape ts.idxHead)
         idxHead := ts.idxHead + TapeMove.stay.delta } : RATMTapes k) =
      setWorkTape ts i
        (Function.update (ts.workTapes i) (ts.workHeads i)
          (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape)) (ts.workTapes i (ts.workHeads i))).1)
        (ts.workHeads i + (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
          (ts.workTapes i (ts.workHeads i))).2.delta) := by
    refine RATMTapes.ext ?_ ?_ ?_ ?_
    · funext l z
      by_cases hl : l = i
      · subst hl; simp [setWorkTape]
      · simp [setWorkTape, hl]
    · funext l
      by_cases hl : l = i
      · subst hl; simp [setWorkTape]
      · simp [setWorkTape, hl, TapeMove.delta]
    · simp [setWorkTape]
    · simp [setWorkTape, TapeMove.delta]
  dsimp only [workAct]
  dsimp only at h
  rwa [heq] at h

/-! ### Tape Representation Invariants -/

/-- LSB-first binary tape representation of `x` in `w` bits (`0 .. w - 1`). -/
@[expose] def IsBinTape (t : ℤ → RATMSym) (w x : ℕ) : Prop :=
  (∀ i : ℕ, i < w → t i = .zero ∨ t i = .one) ∧
  (∀ z : ℤ, z < 0 ∨ (w : ℤ) ≤ z → t z = .blank) ∧
  ∑ i ∈ Finset.range w, (if t i = .one then 1 else 0) * 2 ^ i = x

/-- Unary tape representation of `m` (`.one` at `0 .. m - 1`, `.blank` elsewhere). -/
@[expose] def IsUnaryTape (t : ℤ → RATMSym) (m : ℕ) : Prop :=
  (∀ i : ℕ, i < m → t i = .one) ∧
  (∀ z : ℤ, z < 0 ∨ (m : ℤ) ≤ z → t z = .blank)

/-- Blank tape (`∀ z, t z = .blank`). -/
@[expose] def IsBlankTape (t : ℤ → RATMSym) : Prop :=
  ∀ z : ℤ, t z = .blank

theorem sum_two_pow_lt (w : ℕ) (f : ℕ → ℕ) (hf : ∀ i < w, f i ≤ 1) :
    ∑ i ∈ Finset.range w, f i * 2 ^ i < 2 ^ w := by
  calc
    ∑ i ∈ Finset.range w, f i * 2 ^ i
      ≤ ∑ i ∈ Finset.range w, 2 ^ i := Finset.sum_le_sum fun i hi ↦ by
        have := hf i (Finset.mem_range.mp hi); nlinarith [Nat.one_le_two_pow (n := i)]
    _ = 2 ^ w - 1 := by
      clear hf
      induction w with
      | zero => simp
      | succ w ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
        omega
    _ < 2 ^ w := Nat.sub_lt (@Nat.two_pow_pos w) Nat.zero_lt_one

theorem isBinTape_lt {t : ℤ → RATMSym} {w x : ℕ} (h : IsBinTape t w x) : x < 2 ^ w := by
  rw [← h.2.2]
  exact sum_two_pow_lt w _ fun i _ ↦ by split_ifs <;> omega

theorem bitOf_eq_isBinTape {t : ℤ → RATMSym} {w x i : ℕ} (h : IsBinTape t w x) (hi : i < w) :
    bitOf x i = if t i = .one then 1 else 0 := by
  rw [← h.2.2, bitOf_eq_div_mod]
  have hs1 := (Finset.sum_range_add_sum_Ico (fun j ↦ (if t j = .one then 1 else 0) * 2 ^ j)
    (Nat.le_of_lt hi)).symm
  rw [Finset.sum_eq_sum_Ico_succ_bot hi] at hs1
  have hlow : ∑ j ∈ Finset.range i, (if t j = .one then 1 else 0) * 2 ^ j < 2 ^ i :=
    sum_two_pow_lt i _ fun j _ ↦ by split_ifs <;> omega
  have hhigh : ∑ j ∈ Finset.Ico (i + 1) w, (if t j = .one then 1 else 0) * 2 ^ j =
      2 ^ (i + 1) * ∑ j ∈ Finset.Ico (i + 1) w,
        (if t j = .one then 1 else 0) * 2 ^ (j - (i + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : i + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    rw [show (if t j = .one then 1 else 0) * 2 ^ j =
        2 ^ (i + 1) * ((if t j = .one then 1 else 0) * 2 ^ (j - (i + 1))) by
      rw [← mul_left_comm, ← pow_add, Nat.add_sub_of_le hji]]
  let H := ∑ j ∈ Finset.Ico (i + 1) w, (if t j = .one then 1 else 0) * 2 ^ (j - (i + 1))
  let L := ∑ j ∈ Finset.range i, (if t j = .one then 1 else 0) * 2 ^ j
  let B := if t i = .one then 1 else 0
  have heq : ∑ j ∈ Finset.range w, (if t j = .one then 1 else 0) * 2 ^ j =
      L + (B * 2 ^ i + 2 ^ (i + 1) * H) := by
    rw [hs1, hhigh]
  rw [heq]
  have hdiv : (L + (B * 2 ^ i + 2 ^ (i + 1) * H)) / 2 ^ i = B + 2 * H := by
    rw [pow_succ', mul_right_comm 2 (2 ^ i) H, ← add_mul, mul_comm (B + 2 * H) (2 ^ i),
      Nat.add_mul_div_left _ _ (@Nat.two_pow_pos i), Nat.div_eq_of_lt hlow, zero_add]
  rw [hdiv]
  have hB : B < 2 := by dsimp [B]; split_ifs <;> omega
  rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hB]

theorem bitOf_ge_isBinTape {t : ℤ → RATMSym} {w x i : ℕ} (h : IsBinTape t w x) (hi : w ≤ i) :
    bitOf x i = 0 :=
  bitOf_eq_zero_of_ge (binLen_le_iff.mpr (lt_of_lt_of_le (isBinTape_lt h)
    (Nat.pow_le_pow_right (by omega) hi)))

theorem readIdxAddr_of_isBinTape {t : ℤ → RATMSym} {w x b : ℕ} (h : IsBinTape t w x)
    (hwb : w ≤ b) :
    readIdxAddr b t = x := by
  rw [readIdxAddr_eq_of_blank hwb (h.2.1 w (Or.inr le_rfl)), readIdxAddr]
  have hlen : idxLenAux t w 0 = w := by
    clear hwb
    suffices ∀ m j : ℕ, j + m = w → idxLenAux t m j = m from this w 0 (zero_add w)
    intro m
    induction m with
    | zero => intro j _; rfl
    | succ m ih =>
      intro j hjm
      simp only [idxLenAux]
      rcases h.1 j (by omega) with hj | hj
      · rw [hj]; simp [ih (j + 1) (by omega), Nat.add_comm 1 m]
      · rw [hj]; simp [ih (j + 1) (by omega), Nat.add_comm 1 m]
  rw [hlen, h.2.2]

theorem isBinTape_blank_ext {t : ℤ → RATMSym} {w x : ℕ} (h : IsBinTape t w x) :
    IsBinTape (Function.update t w .zero) (w + 1) x := by
  refine ⟨fun i hi ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · by_cases hiw : i = w
    · subst hiw; simp
    · rw [Function.update_of_ne (by exact_mod_cast hiw)]; exact h.1 i (by omega)
  · rw [Function.update_of_ne (by omega)]; exact h.2.1 z (by omega)
  · rw [Finset.sum_range_succ]
    have hsum : ∑ i ∈ Finset.range w,
        (if Function.update t (w : ℤ) .zero i = .one then 1 else 0) * 2 ^ i = x := by
      rw [← h.2.2]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiw := Finset.mem_range.mp hi
      rw [Function.update_of_ne (by omega)]
    rw [hsum]; simp

/-! ### Work-Tape Cursor, Copy, Clear, and Strip Primitives -/

/-- Rewind `workHeads i` leftwards from `r < w` back to `0`, assuming `0 .. w - 1` are
non-`.blank` and `-1` is `.blank`. -/
@[expose] def rewindWork {k : ℕ} (i : Fin k) : TMBlock k :=
  seq (whileLoop (fun _ ws _ ↦ decide (ws i ≠ .blank)) (workMoveLeft i)) (workMoveRight i)

theorem setWorkTape_self {k : ℕ} (ts : RATMTapes k) (i : Fin k)
    (t' : ℤ → RATMSym) (ht : t' = ts.workTapes i) (hd' : ℤ) (hh : hd' = ts.workHeads i) :
    setWorkTape ts i t' hd' = ts := by
  rcases ts with ⟨wt, wh, it, ih⟩
  dsimp only at ht hh; subst ht; subst hh
  refine RATMTapes.ext ?_ ?_ rfl rfl
  · funext l z
    by_cases hl : l = i <;> simp [setWorkTape, hl]
  · funext l
    by_cases hl : l = i <;> simp [setWorkTape, hl]

@[simp] theorem setWorkTape_setWorkTape {k : ℕ} (ts : RATMTapes k) (i : Fin k)
    (t1 t2 : ℤ → RATMSym) (h1 h2 : ℤ) :
    setWorkTape (setWorkTape ts i t1 h1) i t2 h2 = setWorkTape ts i t2 h2 := by
  rcases ts with ⟨wt, wh, it, ih⟩
  refine RATMTapes.ext ?_ ?_ rfl rfl
  · funext l z
    by_cases hl : l = i <;> simp [setWorkTape, hl]
  · funext l
    by_cases hl : l = i <;> simp [setWorkTape, hl]

theorem haltsWith_rewindWork {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym) (t₀ w : ℕ)
    (ts : RATMTapes k) (hnon : ∀ j : ℕ, j < w → ts.workTapes i j ≠ .blank)
    (hleft : ts.workTapes i (-1) = .blank) (r : ℕ) (hr : r < w)
    (hhd : ts.workHeads i = r) :
    (rewindWork i).HaltsWith inp t₀ ts (2 * r + 4) (setWorkTape ts i (ts.workTapes i) 0) := by
  have hloop := haltsWith_while_budget
    (cond := fun _ ws _ ↦ decide (ws i ≠ .blank)) (body := workMoveLeft i) (inp := inp)
    (inv := fun rem bud _ ts1 ↦ ts1 = setWorkTape ts i (ts.workTapes i) ((rem : ℤ) - 1) ∧
      rem ≤ r + 1 ∧ 2 * rem ≤ bud)
    (post := fun ts1 ↦ ts1 = setWorkTape ts i (ts.workTapes i) (-1))
    (hdone := fun bud _ ts1 ⟨hts1, _, _⟩ ↦ by
      subst hts1
      refine ⟨by simp [setWorkTape, hleft], rfl⟩)
    (hstep := fun m bud t ts1 ⟨hts1, hm, hbud⟩ ↦ by
      subst hts1
      have hm_lt : m < w := by omega
      have hnb : ts.workTapes i (m : ℕ) ≠ .blank := hnon m hm_lt
      have hm_eq : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      refine ⟨by simp [setWorkTape, hnb], 1, setWorkTape ts i (ts.workTapes i) ((m : ℤ) - 1),
        bud - 2, by omega, ?_, ?_⟩
      · rw [hm_eq]
        have hact := haltsAt_workAct i (fun _ sym ↦ (sym, .left)) inp (t + 1)
          (setWorkTape ts i (ts.workTapes i) (m : ℤ))
        dsimp only at hact
        have heq :
            setWorkTape (setWorkTape ts i (ts.workTapes i) (m : ℤ)) i
              (Function.update ((setWorkTape ts i (ts.workTapes i) (m : ℤ)).workTapes i)
                ((setWorkTape ts i (ts.workTapes i) (m : ℤ)).workHeads i)
                ((setWorkTape ts i (ts.workTapes i) (m : ℤ)).workTapes i
                  ((setWorkTape ts i (ts.workTapes i) (m : ℤ)).workHeads i)))
              ((setWorkTape ts i (ts.workTapes i) (m : ℤ)).workHeads i + TapeMove.left.delta) =
            setWorkTape ts i (ts.workTapes i) ((m : ℤ) - 1) := by
          rw [setWorkTape_setWorkTape]
          refine RATMTapes.ext ?_ ?_ rfl rfl
          · funext l z
            by_cases hl : l = i
            · subst hl; simp [setWorkTape]
            · simp [setWorkTape]
          · funext l
            by_cases hl : l = i
            · subst hl; simp [setWorkTape, TapeMove.delta]; omega
            · simp [setWorkTape, hl]
        dsimp only [workMoveLeft]
        rwa [heq] at hact
      · exact ⟨rfl, by omega, by omega⟩)
    (r + 1) (2 * (r + 1)) t₀ ts (by
      have hhd' : ((r + 1 : ℕ) : ℤ) - 1 = ts.workHeads i := by rw [hhd]; omega
      exact ⟨(setWorkTape_self ts i _ rfl _ hhd').symm, le_rfl, le_rfl⟩)
  rcases hloop with ⟨ts1, rfl, hw⟩
  have hmv : ∀ t₁, (workMoveRight i).HaltsWith inp t₁
      (setWorkTape ts i (ts.workTapes i) (-1)) 1 (setWorkTape ts i (ts.workTapes i) 0) := by
    intro t₁
    have hact := haltsAt_workAct i (fun _ sym ↦ (sym, .right)) inp t₁
      (setWorkTape ts i (ts.workTapes i) (-1))
    dsimp only at hact
    have heq :
        setWorkTape (setWorkTape ts i (ts.workTapes i) (-1)) i
          (Function.update ((setWorkTape ts i (ts.workTapes i) (-1)).workTapes i)
            ((setWorkTape ts i (ts.workTapes i) (-1)).workHeads i)
            ((setWorkTape ts i (ts.workTapes i) (-1)).workTapes i
              ((setWorkTape ts i (ts.workTapes i) (-1)).workHeads i)))
          ((setWorkTape ts i (ts.workTapes i) (-1)).workHeads i + TapeMove.right.delta) =
        setWorkTape ts i (ts.workTapes i) 0 := by
      rw [setWorkTape_setWorkTape]
      refine RATMTapes.ext ?_ ?_ rfl rfl
      · funext l z
        by_cases hl : l = i
        · subst hl; simp [setWorkTape]
        · simp [setWorkTape]
      · funext l
        by_cases hl : l = i
        · subst hl; simp [setWorkTape, TapeMove.delta]
        · simp [setWorkTape, hl]
    refine ⟨1, le_rfl, ?_⟩
    dsimp only [workMoveRight]
    rwa [heq] at hact
  have hseq := haltsWith_seq_any hw hmv
  exact haltsWith_mono hseq (by omega)

/-- Rewind `workHeads i` from cell `w` (`.blank`) past non-`.blank` `0 .. w - 1` back to `0`
(valid for all `w ≥ 0` including `w = 0`, provided cell `-1` is `.blank`). -/
@[expose] def rewindFromEndWork {k : ℕ} (i : Fin k) : TMBlock k :=
  seq (workMoveLeft i) (rewindWork i)

/-- Rewind `idxHead` from cell `w` (`.blank`) past non-`.blank` `0 .. w - 1` back to `0`
(valid for all `w ≥ 0` including `w = 0`, provided cell `-1` is `.blank`). -/
@[expose] def rewindFromEndIdx (k : ℕ) : TMBlock k :=
  seq (idxMoveLeft k) (rewindIdx k)

/-- Copy `idxTape` (`0 .. w - 1` non-`.blank`, `w` `.blank`) onto blank work tape `i`, rewinding
both heads to `0`. -/
@[expose] def copyIdxToWork {k : ℕ} (i : Fin k) : TMBlock k :=
  seq
    (whileLoop (fun _ _ ix ↦ decide (ix ≠ .blank))
      (workIdxAct i (fun _ _ ix ↦ ((ix, .right), (ix, .right)))))
    (seq (rewindFromEndIdx k) (rewindFromEndWork i))

/-- Strip trailing `.zero` bits on work tape `i` so `IsBinTape t w x` becomes
`IsBinTape t' (binLen x) x`, leaving `workHeads i = 0`. -/
@[expose] def stripZeroWork {k : ℕ} (i : Fin k) : TMBlock k :=
  seq (whileLoop (fun _ ws _ ↦ decide (ws i ≠ .blank)) (workMoveRight i))
    (seq (workMoveLeft i)
      (seq (whileLoop (fun _ ws _ ↦ decide (ws i = .zero)) (workWrite i .blank .left))
        (rewindWork i)))

/-- Make a unary tape on blank `dst` of length equal to the non-blank prefix of `src` (`src ≠ dst`),
rewinding both heads to `0`. -/
@[expose] def makeUnaryOfLenWork {k : ℕ} (src dst : Fin k) : TMBlock k :=
  seq
    (whileLoop (fun _ ws _ ↦ decide (ws src ≠ .blank))
      (workAct2 src dst (fun _ s _ ↦ ((s, .right), (.one, .right)))))
    (seq (rewindFromEndWork src) (rewindFromEndWork dst))

/-- Append `c` `.one`s at the end of unary tape `dst` (from head `0`) and rewind to `0`. -/
@[expose] def appendUnaryConst {k : ℕ} (dst : Fin k) (c : ℕ) : TMBlock k :=
  seq (whileLoop (fun _ ws _ ↦ decide (ws dst ≠ .blank)) (workMoveRight dst))
    (seq (repeatBlock (workWrite dst .one .right) c) (rewindFromEndWork dst))

/-- Append a unary copy of `src` onto `dst` (`src ≠ dst`, heads at `0`), rewinding both to `0`.
-/
@[expose] def appendUnaryFromWork {k : ℕ} (src dst : Fin k) : TMBlock k :=
  seq (whileLoop (fun _ ws _ ↦ decide (ws dst ≠ .blank)) (workMoveRight dst))
    (seq
      (whileLoop (fun _ ws _ ↦ decide (ws src ≠ .blank))
        (workAct2 src dst (fun _ s _ ↦ ((s, .right), (.one, .right)))))
      (seq (rewindFromEndWork src) (rewindFromEndWork dst)))

/-- Clear unary/binary tape `i` (`0 .. w - 1` non-`.blank`, head at `0`) back to all-`.blank` with
head at `0`. -/
@[expose] def clearWork {k : ℕ} (i : Fin k) : TMBlock k :=
  seq (whileLoop (fun _ ws _ ↦ decide (ws i ≠ .blank)) (workMoveRight i))
    (seq (workMoveLeft i)
      (seq (whileLoop (fun _ ws _ ↦ decide (ws i ≠ .blank)) (workWrite i .blank .left))
        (workMoveRight i)))

/-! ### Amortized Binary Increment Bound -/

/-- Number of trailing `.one` cells on `f` starting at `0` (up to `fuel`). -/
@[expose] def trailingOnes (f : ℤ → RATMSym) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, r => if f r = .one then 1 + trailingOnes f fuel (r + 1) else 0

private theorem sum_range_two_pow_add_one (n : ℕ) :
    ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem two_pow_dvd_succ_of_trailingOnes {f : ℤ → RATMSym} {w x : ℕ}
    (h : IsBinTape f w x) :
    ∀ s ≤ trailingOnes f (w + 1) 0, 2 ^ s ∣ (x + 1) := by
  have hrec : ∀ m r, r + m = w → ∀ s ≤ trailingOnes f (m + 1) r,
      (∀ i < r, f i = .one) → 2 ^ (r + s) ∣ (x + 1) := by
    intro m
    induction m with
    | zero =>
      intro r hr s hs hall
      have hrw : r = w := by omega
      subst hrw
      have h0 : trailingOnes f 1 r = 0 := by
        simp only [trailingOnes]
        have hb := h.2.1 r (Or.inr le_rfl)
        rw [hb]; simp
      rw [h0] at hs
      have hs0 : s = 0 := by omega
      subst hs0
      have hpow : x + 1 = 2 ^ r := by
        have hx : x = ∑ i ∈ Finset.range r, 2 ^ i := by
          rw [← h.2.2]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hall i (Finset.mem_range.mp hi)]; simp
        rw [hx]
        exact sum_range_two_pow_add_one r
      rw [add_zero, hpow]
    | succ m ih =>
      intro r hr s hs hall
      cases s with
      | zero =>
        rw [add_zero]
        have hx : ∑ i ∈ Finset.range w, (if f i = .one then 1 else 0) * 2 ^ i =
            (∑ i ∈ Finset.range r, 2 ^ i) +
            2 ^ r * ∑ j ∈ Finset.Ico r w, (if f j = .one then 1 else 0) * 2 ^ (j - r) := by
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : r ≤ w)]
          congr 1
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [hall i (Finset.mem_range.mp hi)]; simp
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hrj := (Finset.mem_Ico.mp hj).1
            rw [← mul_left_comm, ← pow_add, Nat.add_sub_of_le hrj]
        rw [← h.2.2, hx, add_assoc, add_comm (2 ^ r * _), ← add_assoc, sum_range_two_pow_add_one r]
        exact ⟨1 + ∑ j ∈ Finset.Ico r w, (if f j = .one then 1 else 0) * 2 ^ (j - r), by ring⟩
      | succ s =>
        rw [trailingOnes] at hs
        by_cases hfr : f r = .one
        · simp only [hfr, ↓reduceIte] at hs
          have hs' : s ≤ trailingOnes f (m + 1) (r + 1) := by omega
          have hgoal := ih (r + 1) (by omega) s hs' fun i hi ↦ by
            by_cases hir : i = r
            · subst hir; exact hfr
            · exact hall i (by omega)
          rwa [show r + 1 + s = r + (s + 1) by omega] at hgoal
        · simp only [hfr, ↓reduceIte] at hs
          omega
  intro s hs
  simpa using hrec w 0 (zero_add w) s hs (fun _ hi ↦ absurd hi (Nat.not_lt_zero _))

theorem card_filter_dvd_Ico_le (a L d : ℕ) (hd : 0 < d) :
    ((Finset.Ico a (a + L)).filter (fun y ↦ d ∣ y)).card ≤ L / d + 1 := by
  induction L using Nat.strongRecOn generalizing a with
  | ind L ih =>
    by_cases hL : L < d
    · have hsub : ((Finset.Ico a (a + L)).filter (fun y ↦ d ∣ y)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        rw [Finset.mem_filter, Finset.mem_Ico] at hx hy
        rcases hx.2 with ⟨kx, rfl⟩
        rcases hy.2 with ⟨ky, rfl⟩
        by_contra hne
        have hkne : kx ≠ ky := fun h ↦ hne (congrArg (d * ·) h)
        rcases Nat.lt_or_gt.mp hkne with hlt | hlt
        · have h1 : d * kx + d ≤ d * ky := by nlinarith
          omega
        · have h1 : d * ky + d ≤ d * kx := by nlinarith
          omega
      have hdiv : L / d = 0 := Nat.div_eq_of_lt hL
      omega
    · have hLd : d ≤ L := Nat.le_of_not_lt hL
      have hsplit : Finset.Ico a (a + L) = Finset.Ico a (a + d) ∪ Finset.Ico (a + d) (a + L) := by
        ext y; simp only [Finset.mem_union, Finset.mem_Ico]; omega
      rw [hsplit, Finset.filter_union]
      have hle := Finset.card_union_le ((Finset.Ico a (a + d)).filter (fun y ↦ d ∣ y))
        ((Finset.Ico (a + d) (a + L)).filter (fun y ↦ d ∣ y))
      have hfirst : ((Finset.Ico a (a + d)).filter (fun y ↦ d ∣ y)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        rw [Finset.mem_filter, Finset.mem_Ico] at hx hy
        rcases hx.2 with ⟨kx, rfl⟩
        rcases hy.2 with ⟨ky, rfl⟩
        by_contra hne
        have hkne : kx ≠ ky := fun h ↦ hne (congrArg (d * ·) h)
        rcases Nat.lt_or_gt.mp hkne with hlt | hlt
        · have h1 : d * kx + d ≤ d * ky := by nlinarith
          omega
        · have h1 : d * ky + d ≤ d * kx := by nlinarith
          omega
      have hrec := ih (L - d) (by omega) (a + d)
      rw [show a + d + (L - d) = a + L by omega] at hrec
      have hdiv : (L - d) / d + 1 = L / d := by
        conv_rhs => rw [show L = (L - d) + d by omega]
        rw [Nat.add_div_right _ hd]
      omega

theorem sum_div_two_pow_le (L B : ℕ) :
    ∑ s ∈ Finset.range B, L / 2 ^ (s + 1) ≤ L := by
  induction B generalizing L with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ', Nat.pow_one]
    have hrest : ∑ s ∈ Finset.range B, L / 2 ^ (s + 1 + 1) =
        ∑ s ∈ Finset.range B, (L / 2) / 2 ^ (s + 1) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [pow_succ, Nat.div_div_eq_div_mul, mul_comm (2 ^ (s + 1)) 2]
    rw [hrest]
    have hih := ih (L / 2)
    omega

theorem sum_trailingOnes_le {B L x₀ : ℕ} (r : ℕ → ℕ)
    (hr_le : ∀ j < L, r j ≤ B)
    (hdvd : ∀ j < L, ∀ s ≤ r j, 2 ^ s ∣ (x₀ + 1 + j)) :
    ∑ j ∈ Finset.range L, r j ≤ L + B := by
  have h1 : ∀ j < L, r j = ∑ s ∈ Finset.range B, if s < r j then 1 else 0 := fun j hj ↦ by
    have hrB := hr_le j hj
    suffices ∀ m, r j ≤ m → r j = ∑ s ∈ Finset.range m, if s < r j then 1 else 0 from
      this B hrB
    intro m hm
    induction m with
    | zero =>
      have : r j = 0 := by omega
      simp [this]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      by_cases hlt : m < r j
      · have hm_eq : r j = m + 1 := by omega
        rw [hm_eq]
        have hsum : ∑ s ∈ Finset.range m, (if s < m + 1 then (1 : ℕ) else 0) = m := by
          trans ∑ _s ∈ Finset.range m, (1 : ℕ)
          · refine Finset.sum_congr rfl fun s hs ↦ ?_
            have := Finset.mem_range.mp hs
            simp [show s < m + 1 by omega]
          · simp
        rw [hsum]; simp
      · have hle : r j ≤ m := by omega
        rw [← ih hle]
        simp [hlt]
  calc
    ∑ j ∈ Finset.range L, r j
      = ∑ j ∈ Finset.range L, ∑ s ∈ Finset.range B, if s < r j then 1 else 0 :=
        Finset.sum_congr rfl fun j hj ↦ h1 j (Finset.mem_range.mp hj)
    _ = ∑ s ∈ Finset.range B, ∑ j ∈ Finset.range L, if s < r j then 1 else 0 :=
        Finset.sum_comm
    _ ≤ ∑ s ∈ Finset.range B, (L / 2 ^ (s + 1) + 1) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hmap : ∑ j ∈ Finset.range L, (if s < r j then 1 else 0) ≤
            ((Finset.Ico (x₀ + 1) (x₀ + 1 + L)).filter (fun y ↦ 2 ^ (s + 1) ∣ y)).card := by
          rw [Finset.sum_boole]
          have hsub : ((Finset.range L).filter (fun j ↦ s < r j)).image (fun j ↦ x₀ + 1 + j) ⊆
              (Finset.Ico (x₀ + 1) (x₀ + 1 + L)).filter (fun y ↦ 2 ^ (s + 1) ∣ y) := by
            intro y hy
            rw [Finset.mem_image] at hy
            rcases hy with ⟨j, hj, rfl⟩
            rw [Finset.mem_filter, Finset.mem_range] at hj
            rw [Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨by omega, by omega⟩, hdvd j hj.1 (s + 1) hj.2⟩
          have hcard := Finset.card_le_card hsub
          rwa [Finset.card_image_of_injective _ (fun a b h ↦ by omega)] at hcard
        exact le_trans hmap
          (card_filter_dvd_Ico_le (x₀ + 1) L (2 ^ (s + 1)) (@Nat.two_pow_pos (s + 1)))
    _ = (∑ s ∈ Finset.range B, L / 2 ^ (s + 1)) + B := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    _ ≤ L + B := Nat.add_le_add_right (sum_div_two_pow_le L B) B

/-! ### Part 2: `setIdxTape`, Multi-Tape Action Specs, and Amortized Input Slicing -/

/-- Update only `idxTape` and `idxHead` in `RATMTapes k`. -/
@[expose] def setIdxTape {k : ℕ} (ts : RATMTapes k)
    (t' : ℤ → RATMSym) (hd' : ℤ) : RATMTapes k where
  workTapes := ts.workTapes
  workHeads := ts.workHeads
  idxTape := t'
  idxHead := hd'

theorem setIdxTape_self {k : ℕ} (ts : RATMTapes k)
    (t' : ℤ → RATMSym) (ht : t' = ts.idxTape) (hd' : ℤ) (hh : hd' = ts.idxHead) :
    setIdxTape ts t' hd' = ts := by
  rcases ts with ⟨wt, wh, it, ih⟩
  dsimp only at ht hh; subst ht; subst hh
  rfl

@[simp] theorem setIdxTape_setIdxTape {k : ℕ} (ts : RATMTapes k)
    (t1 t2 : ℤ → RATMSym) (h1 h2 : ℤ) :
    setIdxTape (setIdxTape ts t1 h1) t2 h2 = setIdxTape ts t2 h2 :=
  rfl

theorem setWorkTape_setIdxTape_comm {k : ℕ} (ts : RATMTapes k) (i : Fin k)
    (tw : ℤ → RATMSym) (hw : ℤ) (ti : ℤ → RATMSym) (hi : ℤ) :
    setWorkTape (setIdxTape ts ti hi) i tw hw =
      setIdxTape (setWorkTape ts i tw hw) ti hi :=
  rfl

theorem haltsAt_workAct2 {k : ℕ} {i j : Fin k} (hij : i ≠ j)
    (fn : RATMSym → RATMSym → RATMSym → (RATMSym × TapeMove) × (RATMSym × TapeMove))
    (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes k) :
    let res := fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
      (ts.workTapes i (ts.workHeads i)) (ts.workTapes j (ts.workHeads j))
    (workAct2 i j fn).HaltsAt inp t₀ ts 1
      (setWorkTape
        (setWorkTape ts i
          (Function.update (ts.workTapes i) (ts.workHeads i) res.1.1)
          (ts.workHeads i + res.1.2.delta))
        j
        (Function.update (ts.workTapes j) (ts.workHeads j) res.2.1)
        (ts.workHeads j + res.2.2.delta)) := by
  have h := haltsAt_act (fun inpSym ws ix ↦
    let res := fn inpSym (ws i) (ws j)
    (fun l ↦ if l = i then res.1 else if l = j then res.2 else (ws l, .stay), (ix, .stay)))
    inp t₀ ts
  have hne : j ≠ i := hij.symm
  have heq :
      ({ workTapes := fun l ↦ Function.update (ts.workTapes l) (ts.workHeads l)
          ((fun l ↦ if l = i then
              (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
                (ts.workTapes i (ts.workHeads i)) (ts.workTapes j (ts.workHeads j))).1
            else if l = j then
              (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
                (ts.workTapes i (ts.workHeads i)) (ts.workTapes j (ts.workHeads j))).2
            else (ts.workTapes l (ts.workHeads l), TapeMove.stay)) l).1
         workHeads := fun l ↦ ts.workHeads l +
          ((fun l ↦ if l = i then
              (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
                (ts.workTapes i (ts.workHeads i)) (ts.workTapes j (ts.workHeads j))).1
            else if l = j then
              (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
                (ts.workTapes i (ts.workHeads i)) (ts.workTapes j (ts.workHeads j))).2
            else (ts.workTapes l (ts.workHeads l), TapeMove.stay)) l).2.delta
         idxTape := Function.update ts.idxTape ts.idxHead (ts.idxTape ts.idxHead)
         idxHead := ts.idxHead + TapeMove.stay.delta } : RATMTapes k) =
      setWorkTape
        (setWorkTape ts i
          (Function.update (ts.workTapes i) (ts.workHeads i)
            (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
              (ts.workTapes i (ts.workHeads i)) (ts.workTapes j (ts.workHeads j))).1.1)
          (ts.workHeads i + (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
            (ts.workTapes i (ts.workHeads i)) (ts.workTapes j (ts.workHeads j))).1.2.delta))
        j
        (Function.update (ts.workTapes j) (ts.workHeads j)
          (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
            (ts.workTapes i (ts.workHeads i)) (ts.workTapes j (ts.workHeads j))).2.1)
        (ts.workHeads j + (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
          (ts.workTapes i (ts.workHeads i)) (ts.workTapes j (ts.workHeads j))).2.2.delta) := by
    refine RATMTapes.ext ?_ ?_ ?_ ?_
    · funext l z
      by_cases hl : l = i
      · subst hl; simp [setWorkTape, Function.update_of_ne hij]
      · by_cases hlj : l = j
        · subst hlj; simp [setWorkTape, hij.symm]
        · simp [setWorkTape, hl, hlj]
    · funext l
      by_cases hl : l = i
      · subst hl; simp [setWorkTape, Function.update_of_ne hij]
      · by_cases hlj : l = j
        · subst hlj; simp [setWorkTape, hij.symm]
        · simp [setWorkTape, hl, hlj, TapeMove.delta]
    · simp [setWorkTape]
    · simp [setWorkTape, TapeMove.delta]
  dsimp only [workAct2]
  dsimp only at h
  rwa [heq] at h

theorem haltsAt_workIdxAct {k : ℕ} (i : Fin k)
    (fn : RATMSym → RATMSym → RATMSym → (RATMSym × TapeMove) × (RATMSym × TapeMove))
    (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes k) :
    let res := fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
      (ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead)
    (workIdxAct i fn).HaltsAt inp t₀ ts 1
      (setIdxTape
        (setWorkTape ts i
          (Function.update (ts.workTapes i) (ts.workHeads i) res.1.1)
          (ts.workHeads i + res.1.2.delta))
        (Function.update ts.idxTape ts.idxHead res.2.1)
        (ts.idxHead + res.2.2.delta)) := by
  have h := haltsAt_act (fun inpSym ws ix ↦
    let res := fn inpSym (ws i) ix
    (fun l ↦ if l = i then res.1 else (ws l, .stay), res.2)) inp t₀ ts
  have heq :
      ({ workTapes := fun l ↦ Function.update (ts.workTapes l) (ts.workHeads l)
          (if l = i then
            (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
              (ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead)).1
            else (ts.workTapes l (ts.workHeads l), TapeMove.stay)).1
         workHeads := fun l ↦ ts.workHeads l +
          (if l = i then
            (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
              (ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead)).1
            else (ts.workTapes l (ts.workHeads l), TapeMove.stay)).2.delta
         idxTape := Function.update ts.idxTape ts.idxHead
          (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
            (ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead)).2.1
         idxHead := ts.idxHead +
          (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
            (ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead)).2.2.delta } :
        RATMTapes k) =
      setIdxTape
        (setWorkTape ts i
          (Function.update (ts.workTapes i) (ts.workHeads i)
            (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
              (ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead)).1.1)
          (ts.workHeads i + (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
            (ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead)).1.2.delta))
        (Function.update ts.idxTape ts.idxHead
          (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
            (ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead)).2.1)
        (ts.idxHead + (fn (inp (readIdxAddr (t₀ + 1) ts.idxTape))
          (ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead)).2.2.delta) := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z
      by_cases hl : l = i
      · subst hl; simp [setIdxTape, setWorkTape]
      · simp [setIdxTape, setWorkTape, hl]
    · funext l
      by_cases hl : l = i
      · subst hl; simp [setIdxTape, setWorkTape]
      · simp [setIdxTape, setWorkTape, hl, TapeMove.delta]
  dsimp only [workIdxAct]
  dsimp only at h
  rwa [heq] at h

theorem haltsWith_rewindFromEndWork {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym) (t₀ w : ℕ)
    (ts : RATMTapes k) (hnon : ∀ j : ℕ, j < w → ts.workTapes i j ≠ .blank)
    (hleft : ts.workTapes i (-1) = .blank) (hhd : ts.workHeads i = w) :
    (rewindFromEndWork i).HaltsWith inp t₀ ts (2 * w + 4)
      (setWorkTape ts i (ts.workTapes i) 0) := by
  have hmvL : (workMoveLeft i).HaltsAt inp t₀ ts 1
      (setWorkTape ts i (ts.workTapes i) ((w : ℤ) - 1)) := by
    have hact := haltsAt_workAct i (fun _ sym ↦ (sym, .left)) inp t₀ ts
    dsimp only at hact
    have heq :
        setWorkTape ts i (Function.update (ts.workTapes i) (ts.workHeads i)
          (ts.workTapes i (ts.workHeads i))) (ts.workHeads i + TapeMove.left.delta) =
        setWorkTape ts i (ts.workTapes i) ((w : ℤ) - 1) := by
      refine RATMTapes.ext ?_ ?_ rfl rfl
      · funext l z; by_cases hl : l = i <;> simp [setWorkTape, hl]
      · funext l
        by_cases hl : l = i
        · subst hl; simp [setWorkTape, TapeMove.delta, hhd]; omega
        · simp [setWorkTape, hl]
    dsimp only [workMoveLeft]
    rwa [heq] at hact
  cases w with
  | zero =>
    have hzero : ((0 : ℕ) : ℤ) - 1 = (-1 : ℤ) := by omega
    rw [hzero] at hmvL
    have hloop : ∀ t₁, (rewindWork i).HaltsWith inp t₁
        (setWorkTape ts i (ts.workTapes i) (-1)) 2
        (setWorkTape ts i (ts.workTapes i) 0) := by
      intro t₁
      have hw : (whileLoop (fun _ ws _ ↦ decide (ws i ≠ .blank)) (workMoveLeft i)).HaltsAt
          inp t₁ (setWorkTape ts i (ts.workTapes i) (-1)) 1
          (setWorkTape ts i (ts.workTapes i) (-1)) :=
        haltsAt_whileLoop_false (by simp [setWorkTape, hleft])
      have hr : (workMoveRight i).HaltsAt inp (t₁ + 1)
          (setWorkTape ts i (ts.workTapes i) (-1)) 1
          (setWorkTape ts i (ts.workTapes i) 0) := by
        have hact := haltsAt_workAct i (fun _ sym ↦ (sym, .right)) inp (t₁ + 1)
          (setWorkTape ts i (ts.workTapes i) (-1))
        dsimp only at hact
        have heq :
            setWorkTape (setWorkTape ts i (ts.workTapes i) (-1)) i
              (Function.update ((setWorkTape ts i (ts.workTapes i) (-1)).workTapes i)
                ((setWorkTape ts i (ts.workTapes i) (-1)).workHeads i)
                ((setWorkTape ts i (ts.workTapes i) (-1)).workTapes i
                  ((setWorkTape ts i (ts.workTapes i) (-1)).workHeads i)))
              ((setWorkTape ts i (ts.workTapes i) (-1)).workHeads i + TapeMove.right.delta) =
            setWorkTape ts i (ts.workTapes i) 0 := by
          rw [setWorkTape_setWorkTape]
          refine RATMTapes.ext ?_ ?_ rfl rfl
          · funext l z; by_cases hl : l = i <;> simp [setWorkTape]
          · funext l; by_cases hl : l = i <;> simp [setWorkTape, hl, TapeMove.delta]
        dsimp only [workMoveRight]
        rwa [heq] at hact
      exact ⟨2, le_rfl, haltsAt_seq hw hr⟩
    exact haltsWith_mono (haltsWith_seq_any ⟨1, le_rfl, hmvL⟩ hloop) (by omega)
  | succ w' =>
    have hmvL' : (workMoveLeft i).HaltsWith inp t₀ ts 1
        (setWorkTape ts i (ts.workTapes i) (((w' + 1 : ℕ) : ℤ) - 1)) := ⟨1, le_rfl, hmvL⟩
    have hrew : ∀ t₁, (rewindWork i).HaltsWith inp t₁
        (setWorkTape ts i (ts.workTapes i) (((w' + 1 : ℕ) : ℤ) - 1))
        (2 * w' + 4) (setWorkTape ts i (ts.workTapes i) 0) := by
      intro t₁
      have h := haltsWith_rewindWork i inp t₁ (w' + 1)
        (setWorkTape ts i (ts.workTapes i) (((w' + 1 : ℕ) : ℤ) - 1))
        (fun j hj ↦ by simp [setWorkTape, hnon j hj]) (by simp [setWorkTape, hleft])
        w' (Nat.lt_succ_self w') (by simp [setWorkTape])
      rw [setWorkTape_setWorkTape] at h
      simpa [setWorkTape] using h
    have hseq := haltsWith_seq_any hmvL' hrew
    change (rewindFromEndWork i).HaltsWith inp t₀ ts (1 + (2 * w' + 4))
      (setWorkTape ts i (ts.workTapes i) 0) at hseq
    exact haltsWith_mono hseq (by omega)

theorem haltsWith_rewindIdx {k : ℕ} (inp : ℕ → RATMSym) (t₀ w : ℕ)
    (ts : RATMTapes k) (hnon : ∀ j : ℕ, j < w → ts.idxTape j ≠ .blank)
    (hleft : ts.idxTape (-1) = .blank) (r : ℕ) (hr : r < w)
    (hhd : ts.idxHead = r) :
    (rewindIdx k).HaltsWith inp t₀ ts (2 * r + 4) (setIdxTape ts ts.idxTape 0) := by
  have hloop := haltsWith_while_budget
    (cond := fun _ _ ix ↦ decide (ix ≠ .blank)) (body := idxMoveLeft k) (inp := inp)
    (inv := fun rem bud _ ts1 ↦ ts1 = setIdxTape ts ts.idxTape ((rem : ℤ) - 1) ∧
      rem ≤ r + 1 ∧ 2 * rem ≤ bud)
    (post := fun ts1 ↦ ts1 = setIdxTape ts ts.idxTape (-1))
    (hdone := fun bud _ ts1 ⟨hts1, _, _⟩ ↦ by
      subst hts1
      refine ⟨by simp [setIdxTape, hleft], rfl⟩)
    (hstep := fun m bud t ts1 ⟨hts1, hm, hbud⟩ ↦ by
      subst hts1
      have hm_lt : m < w := by omega
      have hnb : ts.idxTape (m : ℕ) ≠ .blank := hnon m hm_lt
      have hm_eq : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      refine ⟨by simp [setIdxTape, hnb], 1, setIdxTape ts ts.idxTape ((m : ℤ) - 1),
        bud - 2, by omega, ?_, ?_⟩
      · rw [hm_eq]
        have hact := haltsAt_idxMoveLeft (k := k) inp (t + 1)
          (setIdxTape ts ts.idxTape (m : ℤ))
        have heq :
            { workTapes := (setIdxTape ts ts.idxTape (m : ℤ)).workTapes
              workHeads := (setIdxTape ts ts.idxTape (m : ℤ)).workHeads
              idxTape := (setIdxTape ts ts.idxTape (m : ℤ)).idxTape
              idxHead := (setIdxTape ts ts.idxTape (m : ℤ)).idxHead + (-1) } =
            setIdxTape ts ts.idxTape ((m : ℤ) - 1) := by
          refine RATMTapes.ext rfl rfl rfl ?_
          simp [setIdxTape]; omega
        rwa [heq] at hact
      · exact ⟨rfl, by omega, by omega⟩)
    (r + 1) (2 * (r + 1)) t₀ ts (by
      have hhd' : ((r + 1 : ℕ) : ℤ) - 1 = ts.idxHead := by rw [hhd]; omega
      exact ⟨(setIdxTape_self ts _ rfl _ hhd').symm, le_rfl, le_rfl⟩)
  rcases hloop with ⟨ts1, rfl, hw⟩
  have hmv : ∀ t₁, (idxMoveRight k).HaltsWith inp t₁
      (setIdxTape ts ts.idxTape (-1)) 1 (setIdxTape ts ts.idxTape 0) := by
    intro t₁
    have hact := haltsAt_idxMoveRight (k := k) inp t₁ (setIdxTape ts ts.idxTape (-1))
    have heq :
        { workTapes := (setIdxTape ts ts.idxTape (-1)).workTapes
          workHeads := (setIdxTape ts ts.idxTape (-1)).workHeads
          idxTape := (setIdxTape ts ts.idxTape (-1)).idxTape
          idxHead := (setIdxTape ts ts.idxTape (-1)).idxHead + 1 } =
        setIdxTape ts ts.idxTape 0 := by
      refine RATMTapes.ext rfl rfl rfl ?_
      simp [setIdxTape]
    refine ⟨1, le_rfl, ?_⟩
    rwa [heq] at hact
  exact haltsWith_mono (haltsWith_seq_any hw hmv) (by omega)

theorem haltsWith_rewindFromEndIdx {k : ℕ} (inp : ℕ → RATMSym) (t₀ w : ℕ)
    (ts : RATMTapes k) (hnon : ∀ j : ℕ, j < w → ts.idxTape j ≠ .blank)
    (hleft : ts.idxTape (-1) = .blank) (hhd : ts.idxHead = w) :
    (rewindFromEndIdx k).HaltsWith inp t₀ ts (2 * w + 4)
      (setIdxTape ts ts.idxTape 0) := by
  have hmvL : (idxMoveLeft k).HaltsWith inp t₀ ts 1
      (setIdxTape ts ts.idxTape ((w : ℤ) - 1)) := by
    have hact := haltsAt_idxMoveLeft (k := k) inp t₀ ts
    have heq :
        { workTapes := ts.workTapes
          workHeads := ts.workHeads
          idxTape := ts.idxTape
          idxHead := ts.idxHead + (-1) } =
        setIdxTape ts ts.idxTape ((w : ℤ) - 1) := by
      refine RATMTapes.ext rfl rfl rfl ?_
      simp [setIdxTape, hhd]; omega
    exact ⟨1, le_rfl, by rwa [heq] at hact⟩
  cases w with
  | zero =>
    have hzero : ((0 : ℕ) : ℤ) - 1 = (-1 : ℤ) := by omega
    rw [hzero] at hmvL
    have hloop : ∀ t₁, (rewindIdx k).HaltsWith inp t₁
        (setIdxTape ts ts.idxTape (-1)) 2 (setIdxTape ts ts.idxTape 0) := by
      intro t₁
      have hw : (whileLoop (fun _ _ ix ↦ decide (ix ≠ .blank)) (idxMoveLeft k)).HaltsAt
          inp t₁ (setIdxTape ts ts.idxTape (-1)) 1 (setIdxTape ts ts.idxTape (-1)) :=
        haltsAt_whileLoop_false (by simp [setIdxTape, hleft])
      have hr : (idxMoveRight k).HaltsAt inp (t₁ + 1)
          (setIdxTape ts ts.idxTape (-1)) 1 (setIdxTape ts ts.idxTape 0) := by
        have hact := haltsAt_idxMoveRight (k := k) inp (t₁ + 1) (setIdxTape ts ts.idxTape (-1))
        have heq :
            { workTapes := (setIdxTape ts ts.idxTape (-1)).workTapes
              workHeads := (setIdxTape ts ts.idxTape (-1)).workHeads
              idxTape := (setIdxTape ts ts.idxTape (-1)).idxTape
              idxHead := (setIdxTape ts ts.idxTape (-1)).idxHead + 1 } =
            setIdxTape ts ts.idxTape 0 := by
          refine RATMTapes.ext rfl rfl rfl ?_; simp [setIdxTape]
        rwa [heq] at hact
      exact ⟨2, le_rfl, haltsAt_seq hw hr⟩
    exact haltsWith_mono (haltsWith_seq_any hmvL hloop) (by omega)
  | succ w' =>
    have hrew : ∀ t₁, (rewindIdx k).HaltsWith inp t₁
        (setIdxTape ts ts.idxTape (((w' + 1 : ℕ) : ℤ) - 1)) (2 * w' + 4)
        (setIdxTape ts ts.idxTape 0) := by
      intro t₁
      have h := haltsWith_rewindIdx inp t₁ (w' + 1)
        (setIdxTape ts ts.idxTape (((w' + 1 : ℕ) : ℤ) - 1))
        hnon hleft w' (Nat.lt_succ_self w') (by simp [setIdxTape])
      simpa [setIdxTape] using h
    exact haltsWith_mono (haltsWith_seq_any hmvL hrew) (by omega)

/-- Increment `idxTape` by 1 and rewind `idxHead` back to `0`. -/
@[expose] def idxIncAndRewind (k : ℕ) : TMBlock k :=
  seq (idxIncBlock k) (rewindIdx k)

theorem isBinTape_inc {f f' : ℤ → RATMSym} {w x s : ℕ}
    (hf : IsBinTape f w x) (hs_le : s ≤ w)
    (h1 : ∀ i < s, f i = .one ∧ f' i = .zero)
    (hs_ne : f s ≠ .one) (hfs' : f' s = .one)
    (hrest : ∀ z : ℤ, z < 0 ∨ (s + 1 : ℤ) ≤ z → f' z = f z) :
    IsBinTape f' (max w (s + 1)) (x + 1) := by
  let w' := max w (s + 1)
  refine ⟨fun i hi ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · by_cases his : i < s
    · left; exact (h1 i his).2
    · by_cases hie : i = s
      · right; subst hie; exact hfs'
      · have hiw : i < w := by omega
        rw [hrest i (Or.inr (by omega))]
        exact hf.1 i hiw
  · rw [hrest z (by rcases hz with hz | hz <;> [exact Or.inl hz; exact Or.inr (by omega)])]
    exact hf.2.1 z (by rcases hz with hz | hz <;> [exact Or.inl hz; exact Or.inr (by omega)])
  · by_cases hsw : s = w
    · subst hsw
      have hw' : max s (s + 1) = s + 1 := by omega
      have hx : x = ∑ i ∈ Finset.range s, 2 ^ i := by
        rw [← hf.2.2]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(h1 i (Finset.mem_range.mp hi)).1]; simp
      have hf'sum : ∑ i ∈ Finset.range (s + 1), (if f' i = .one then 1 else 0) * 2 ^ i = 2 ^ s := by
        rw [Finset.sum_range_succ, hfs']
        have h0 : ∑ i ∈ Finset.range s, (if f' i = .one then 1 else 0) * 2 ^ i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [(h1 i (Finset.mem_range.mp hi)).2]; simp
        rw [h0]; simp
      rw [hw', hf'sum, hx, sum_range_two_pow_add_one]
    · have hslt : s < w := by omega
      have hw' : max w (s + 1) = w := by omega
      have hfs0 : f (s : ℤ) = .zero := by
        rcases hf.1 s hslt with h | h
        · exact h
        · exact absurd h hs_ne
      have hsplit_f : x = (∑ i ∈ Finset.range s, 2 ^ i) +
          ∑ i ∈ Finset.Ico (s + 1) w, (if f i = .one then 1 else 0) * 2 ^ i := by
        rw [← hf.2.2, ← Finset.sum_range_add_sum_Ico _ (Nat.le_of_lt hslt),
          Finset.sum_eq_sum_Ico_succ_bot hslt, hfs0]
        simp only [reduceCtorEq, ↓reduceIte, zero_mul, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(h1 i (Finset.mem_range.mp hi)).1]; simp
      have hsplit_f' : ∑ i ∈ Finset.range w, (if f' i = .one then 1 else 0) * 2 ^ i =
          2 ^ s + ∑ i ∈ Finset.Ico (s + 1) w, (if f i = .one then 1 else 0) * 2 ^ i := by
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_of_lt hslt),
          Finset.sum_eq_sum_Ico_succ_bot hslt, hfs']
        have h0 : ∑ i ∈ Finset.range s, (if f' i = .one then 1 else 0) * 2 ^ i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [(h1 i (Finset.mem_range.mp hi)).2]; simp
        rw [h0, zero_add]
        simp only [↓reduceIte, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hsi := (Finset.mem_Ico.mp hi).1
        rw [hrest i (Or.inr (by omega))]
      rw [hw', hsplit_f', hsplit_f]
      have hsadd := sum_range_two_pow_add_one s
      omega

theorem haltsWith_idxIncAndRewind {k : ℕ} (inp : ℕ → RATMSym) (t₀ w x : ℕ)
    (ts : RATMTapes k) (hbin : IsBinTape ts.idxTape w x) (hhd : ts.idxHead = 0) :
    let s := trailingOnes ts.idxTape (w + 1) 0
    ∃ w' f',
      w' = max w (s + 1) ∧
      IsBinTape f' w' (x + 1) ∧
      s ≤ w ∧
      (∀ u ≤ s, 2 ^ u ∣ (x + 1)) ∧
      (idxIncAndRewind k).HaltsWith inp t₀ ts (4 * s + 7) (setIdxTape ts f' 0) := by
  have hwhile : ∀ m r t₁ (f : ℤ → RATMSym), r + m = w →
      (∀ i < r, f i = .zero ∧ ts.idxTape i = .one) →
      (∀ z : ℤ, z < 0 ∨ (r : ℤ) ≤ z → f z = ts.idxTape z) →
      ∃ s' f1,
        s' = trailingOnes ts.idxTape (m + 1) r ∧
        s' ≤ m ∧
        (∀ i < r + s', f1 i = .zero ∧ ts.idxTape i = .one) ∧
        (∀ z : ℤ, z < 0 ∨ ((r + s' : ℕ) : ℤ) ≤ z → f1 z = ts.idxTape z) ∧
        f1 (r + s' : ℕ) ≠ .one ∧
        (whileLoop (fun _ _ ix ↦ decide (ix = .one)) (idxAct .zero .right)).HaltsAt
          inp t₁ (setIdxTape ts f r) (2 * s' + 1) (setIdxTape ts f1 (r + s')) := by
    intro m
    induction m with
    | zero =>
      intro r t₁ f hr h0 hrest
      have hfw : f (r : ℤ) = .blank := by
        rw [hrest r (Or.inr le_rfl), hbin.2.1 r (Or.inr (by omega))]
      have htr : trailingOnes ts.idxTape 1 r = 0 := by
        simp only [trailingOnes]
        rw [hbin.2.1 r (Or.inr (by omega))]; simp
      have hcond : decide ((setIdxTape ts f r).idxTape (setIdxTape ts f r).idxHead = .one) =
          false := by
        simp [setIdxTape, hfw]
      refine ⟨0, f, htr.symm, le_rfl, by simpa using h0, by simpa using hrest, ?_,
        haltsAt_whileLoop_false hcond⟩
      simp [hfw]
    | succ m ih =>
      intro r t₁ f hr h0 hrest
      by_cases hfr : ts.idxTape (r : ℤ) = .one
      · have hf_r : f (r : ℤ) = .one := by rw [hrest r (Or.inr le_rfl), hfr]
        have hcond : decide ((setIdxTape ts f r).idxTape (setIdxTape ts f r).idxHead = .one) =
            true := by
          simp [setIdxTape, hf_r]
        let f' := Function.update f (r : ℤ) .zero
        have hbody : (idxAct (k := k) .zero .right).HaltsAt inp (t₁ + 1)
            (setIdxTape ts f r) 1 (setIdxTape ts f' ((r + 1 : ℕ) : ℤ)) := by
          have hact := haltsAt_idxAct (k := k) .zero .right inp (t₁ + 1) (setIdxTape ts f r)
          have heq :
              { workTapes := (setIdxTape ts f r).workTapes
                workHeads := (setIdxTape ts f r).workHeads
                idxTape := Function.update (setIdxTape ts f r).idxTape
                  (setIdxTape ts f r).idxHead .zero
                idxHead := (setIdxTape ts f r).idxHead + TapeMove.right.delta } =
              setIdxTape ts f' ((r + 1 : ℕ) : ℤ) := by
            refine RATMTapes.ext rfl rfl rfl ?_
            simp [setIdxTape, TapeMove.delta]
          rwa [heq] at hact
        obtain ⟨s', f1, hs', hs'm, h1', hrest', hne', hwh⟩ := ih (r + 1) (t₁ + 1 + 1) f' (by omega)
          (fun i hi ↦ by
            by_cases hir : i = r
            · subst hir; exact ⟨by simp [f'], hfr⟩
            · dsimp only [f']; rw [Function.update_of_ne (by omega)]; exact h0 i (by omega))
          (fun z hz ↦ by
            dsimp only [f']; rw [Function.update_of_ne (by omega)]
            exact hrest z (by omega))
        have htr : 1 + s' = trailingOnes ts.idxTape (m + 1 + 1) r := by
          rw [trailingOnes]; simp [hfr, hs']
        refine ⟨1 + s', f1, htr, by omega, ?_, ?_, ?_, ?_⟩
        · intro i hi; exact h1' i (by omega)
        · intro z hz
          exact hrest' z (by rcases hz with hz | hz <;> [exact Or.inl hz; exact Or.inr (by omega)])
        · convert hne' using 2; omega
        · have hwh' : (whileLoop (fun _ _ ix ↦ decide (ix = .one))
              (idxAct .zero .right)).HaltsAt inp (t₁ + 1 + 1)
              (setIdxTape ts f' ((r + 1 : ℕ) : ℤ)) (2 * s' + 1)
              (setIdxTape ts f1 ((r : ℤ) + (1 + (s' : ℤ)))) := by
            convert hwh using 2; omega
          have hstep := haltsAt_whileLoop_step hcond hbody hwh'
          have hst_eq : 1 + 1 + (2 * s' + 1) = 2 * (1 + s') + 1 := by omega
          have hpos_eq : (r : ℤ) + (1 + (s' : ℤ)) = (r : ℤ) + ((1 + s' : ℕ) : ℤ) := by omega
          rw [hst_eq, hpos_eq] at hstep
          exact hstep
      · have hf_r : f (r : ℤ) ≠ .one := by rw [hrest r (Or.inr le_rfl)]; exact hfr
        have htr : trailingOnes ts.idxTape (m + 1 + 1) r = 0 := by
          rw [trailingOnes]; simp [hfr]
        have hcond : decide ((setIdxTape ts f r).idxTape (setIdxTape ts f r).idxHead = .one) =
            false := by
          simp [setIdxTape, hf_r]
        exact ⟨0, f, htr.symm, Nat.zero_le _, by simpa using h0, by simpa using hrest,
          by simpa using hf_r, haltsAt_whileLoop_false hcond⟩
  obtain ⟨s, f1, hs, hsw, h1, hrest, hne, hwh⟩ := hwhile w 0 t₀ ts.idxTape (zero_add w)
    (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (fun _ _ ↦ rfl)
  simp only [Nat.cast_zero, zero_add] at h1 hrest hne hwh
  rw [setIdxTape_self ts _ rfl _ hhd.symm] at hwh
  let f' := Function.update f1 (s : ℤ) .one
  have hact1 : (idxAct (k := k) .one .stay).HaltsAt inp (t₀ + (2 * s + 1))
      (setIdxTape ts f1 s) 1 (setIdxTape ts f' s) := by
    have hact := haltsAt_idxAct (k := k) .one .stay inp (t₀ + (2 * s + 1)) (setIdxTape ts f1 s)
    have heq :
        { workTapes := (setIdxTape ts f1 s).workTapes
          workHeads := (setIdxTape ts f1 s).workHeads
          idxTape := Function.update (setIdxTape ts f1 s).idxTape
            (setIdxTape ts f1 s).idxHead .one
          idxHead := (setIdxTape ts f1 s).idxHead + TapeMove.stay.delta } =
        setIdxTape ts f' s := by
      refine RATMTapes.ext rfl rfl rfl ?_
      simp [setIdxTape, TapeMove.delta]
    rwa [heq] at hact
  have hinc := haltsAt_seq hwh hact1
  have hbin' : IsBinTape f' (max w (s + 1)) (x + 1) :=
    isBinTape_inc hbin hsw
      (fun i hi ↦ ⟨(h1 i hi).2, by
        dsimp [f']; rw [Function.update_of_ne (by omega)]; exact (h1 i hi).1⟩)
      (by rw [← hrest s (Or.inr le_rfl)]; exact hne)
      (by simp [f'])
      (fun z hz ↦ by dsimp [f']; rw [Function.update_of_ne (by omega)]; exact hrest z (by omega))
  have hrew := haltsWith_rewindIdx (k := k) inp (t₀ + (2 * s + 1 + 1)) (max w (s + 1))
    (setIdxTape ts f' s)
    (fun j hj ↦ by
      dsimp only [setIdxTape]
      rcases hbin'.1 j hj with hj0 | hj1
      · simp [hj0]
      · simp [hj1])
    (by dsimp only [setIdxTape]; exact hbin'.2.1 (-1) (Or.inl (by omega)))
    s (by omega) (by simp [setIdxTape])
  rw [setIdxTape_setIdxTape] at hrew
  rcases hrew with ⟨s₂, hs₂, harew⟩
  dsimp only
  rw [← hs]
  refine ⟨max w (s + 1), f', rfl, hbin', hsw,
    fun u hu ↦ two_pow_dvd_succ_of_trailingOnes hbin u (by rw [← hs]; exact hu),
    2 * s + 1 + 1 + s₂, by omega, haltsAt_seq hinc harew⟩

end TMBlock


end Papers.lipics_mfcs_2024_10
