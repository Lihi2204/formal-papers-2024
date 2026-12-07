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

public import «Papers».lipics_mfcs_2024_10.DlogtimeBitOps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Index-Tape Transfer, Subtraction, Integer Square Root, and Tile Arithmetic

Extends `DlogtimeBitOps` with verified `O(binLen n + 1)` `TMBlock` subroutines for parsing
`dclInput` headers and deciding small-block multiplication / tile-sum DNF predicates:
- `clearIdxBlock` and `copyWorkToIdx`: clearing `idxTape` and copying binary work tapes onto it.
- `writeBinConst` and `makeZeroBinWork`: constant binary and dynamic-width zero tape builders.
- `workBinSub`: single-pass `x - y` with borrow detection.
- `workUnarySqrt`: linear-time `O(L)` unary integer square root `Nat.sqrt L`.
- `workBinAddInPlace`, `workBinShiftLeft1`, `workBinMulSmall`, `workTileSum`: `O(b^2)` small-block
  multiplication and tile summation.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

namespace TMBlock

/-! ### Index-Tape Clear (`clearIdxBlock`) and Work-to-Index Copy (`copyWorkToIdx`) -/

/-- Clear binary/unary `idxTape` (`0 .. w - 1` non-`.blank`, head at `0`) back to all-`.blank`
with head at `0`. -/
@[expose] def clearIdxBlock (k : ℕ) : TMBlock k :=
  seq (whileLoop (fun _ _ ix ↦ decide (ix ≠ .blank)) (idxMoveRight k))
    (seq (idxMoveLeft k)
      (seq (whileLoop (fun _ _ ix ↦ decide (ix ≠ .blank)) (idxAct .blank .left))
        (idxMoveRight k)))

/-- Copy non-`.blank` prefix of work tape `i` (`0 .. w - 1` non-`.blank`, `w` `.blank`) onto blank
`idxTape`, rewinding both heads to `0`. -/
@[expose] def copyWorkToIdx {k : ℕ} (i : Fin k) : TMBlock k :=
  seq
    (whileLoop (fun _ ws _ ↦ decide (ws i ≠ .blank))
      (workIdxAct i (fun _ wi _ ↦ ((wi, .right), (wi, .right)))))
    (seq (rewindFromEndWork i) (rewindFromEndIdx k))

private theorem haltsWith_scanIdxRightBlank (k : ℕ) (inp : ℕ → RATMSym) (w : ℕ)
    (ts : RATMTapes k) (hnon : ∀ j : ℕ, j < w → ts.idxTape j ≠ .blank)
    (hend : ts.idxTape w = .blank) :
    ∀ m r t₁, r + m = w →
      (whileLoop (fun _ _ ix ↦ decide (ix ≠ .blank)) (idxMoveRight k)).HaltsAt
        inp t₁ (setIdxTape ts ts.idxTape r) (2 * m + 1) (setIdxTape ts ts.idxTape w) := by
  intro m
  induction m with
  | zero =>
    intro r t₁ hr
    have hrw : r = w := by omega
    subst hrw
    exact haltsAt_whileLoop_false (by simp [setIdxTape, hend])
  | succ m ih =>
    intro r t₁ hr
    have hrw : r < w := by omega
    have hcond : decide ((setIdxTape ts ts.idxTape r).idxTape
        (setIdxTape ts ts.idxTape r).idxHead ≠ .blank) = true := by
      simp [setIdxTape, hnon r hrw]
    have hbody : (idxMoveRight k).HaltsAt inp (t₁ + 1) (setIdxTape ts ts.idxTape r) 1
        (setIdxTape ts ts.idxTape ((r + 1 : ℕ) : ℤ)) := by
      have hact := haltsAt_idxMoveRight (k := k) inp (t₁ + 1) (setIdxTape ts ts.idxTape r)
      convert hact using 1
      refine RATMTapes.ext rfl rfl rfl ?_
      simp [setIdxTape]
    have hwh := ih (r + 1) (t₁ + 1 + 1) (by omega)
    have hstep := haltsAt_whileLoop_step hcond hbody hwh
    have hst : 1 + 1 + (2 * m + 1) = 2 * (m + 1) + 1 := by omega
    rwa [hst] at hstep

theorem haltsWith_clearIdxBlock {k : ℕ} (inp : ℕ → RATMSym) (t₀ w : ℕ) (ts : RATMTapes k)
    (hnon : ∀ j : ℕ, j < w → ts.idxTape j ≠ .blank)
    (hout : ∀ z : ℤ, z < 0 ∨ (w : ℤ) ≤ z → ts.idxTape z = .blank)
    (hihd : ts.idxHead = 0) :
    ∃ f', IsBlankTape f' ∧
      (clearIdxBlock k).HaltsWith inp t₀ ts (4 * w + 5) (setIdxTape ts f' 0) := by
  have h1 := haltsWith_scanIdxRightBlank k inp w ts hnon (hout w (Or.inr le_rfl)) w 0 t₀
    (zero_add w)
  simp only [Nat.cast_zero] at h1
  rw [setIdxTape_self ts _ rfl _ hihd.symm] at h1
  have h1' : (whileLoop (fun _ _ ix ↦ decide (ix ≠ .blank)) (idxMoveRight k)).HaltsWith
      inp t₀ ts (2 * w + 1) (setIdxTape ts ts.idxTape w) := ⟨2 * w + 1, le_rfl, h1⟩
  have h2' : ∀ t₁, (idxMoveLeft k).HaltsWith inp t₁
      (setIdxTape ts ts.idxTape w) 1 (setIdxTape ts ts.idxTape ((w : ℤ) - 1)) := by
    intro t₁
    have hact := haltsAt_idxMoveLeft (k := k) inp t₁ (setIdxTape ts ts.idxTape w)
    refine ⟨1, le_rfl, ?_⟩
    convert hact using 1
    refine RATMTapes.ext rfl rfl rfl ?_
    simp [setIdxTape]; omega
  let partClr : ℕ → ℤ → RATMSym := fun r z ↦
    if (r : ℤ) ≤ z then .blank else ts.idxTape z
  have h3' : ∀ t₁, (whileLoop (fun _ _ ix ↦ decide (ix ≠ .blank))
      (idxAct (k := k) .blank .left)).HaltsWith inp t₁
      (setIdxTape ts ts.idxTape ((w : ℤ) - 1)) (2 * w + 1)
      (setIdxTape ts (fun _ ↦ .blank) (-1)) := by
    intro t₁
    have h3 := haltsWith_while_budget
      (cond := fun _ _ ix ↦ decide (ix ≠ .blank)) (body := idxAct (k := k) .blank .left)
      (inp := inp)
      (inv := fun rem bud _ ts1 ↦
        ts1 = setIdxTape ts (partClr rem) ((rem : ℤ) - 1) ∧ rem ≤ w ∧ 2 * rem ≤ bud)
      (post := fun ts1 ↦ ts1 = setIdxTape ts (fun _ ↦ .blank) (-1))
      (hdone := fun bud _ ts1 ⟨hts1, _, _⟩ ↦ by
        subst hts1
        have hbl : partClr 0 (-1) = .blank := by
          simp only [partClr, show ¬((0 : ℕ) : ℤ) ≤ (-1 : ℤ) by omega, ↓reduceIte]
          exact hout (-1) (Or.inl (by omega))
        have hpeq : partClr 0 = fun _ ↦ .blank := by
          funext z
          by_cases hz : z < 0
          · simp only [partClr, show ¬((0 : ℕ) : ℤ) ≤ z by omega, ↓reduceIte]
            exact hout z (Or.inl hz)
          · simp only [partClr, show ((0 : ℕ) : ℤ) ≤ z by omega, ↓reduceIte]
        exact ⟨by simp [setIdxTape, hbl], by simp [hpeq]⟩)
      (hstep := fun m bud t ts1 ⟨hts1, hm, hbud⟩ ↦ by
        subst hts1
        have hm_lt : m < w := by omega
        have hcell : partClr (m + 1) m = ts.idxTape m := by
          simp only [partClr, show ¬((m + 1 : ℕ) : ℤ) ≤ (m : ℤ) by omega, ↓reduceIte]
        have hcond : decide ((setIdxTape ts (partClr (m + 1))
            (((m + 1 : ℕ) : ℤ) - 1)).idxTape
            ((setIdxTape ts (partClr (m + 1)) (((m + 1 : ℕ) : ℤ) - 1)).idxHead) ≠ .blank) =
            true := by
          simp [setIdxTape, hcell, hnon m hm_lt]
        have hbody : (idxAct (k := k) .blank .left).HaltsAt inp (t + 1)
            (setIdxTape ts (partClr (m + 1)) (((m + 1 : ℕ) : ℤ) - 1)) 1
            (setIdxTape ts (partClr m) ((m : ℤ) - 1)) := by
          have hact := haltsAt_idxAct (k := k) .blank .left inp (t + 1)
            (setIdxTape ts (partClr (m + 1)) (((m + 1 : ℕ) : ℤ) - 1))
          convert hact using 1
          refine RATMTapes.ext rfl rfl ?_ ?_
          · funext z
            have hidx : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
            simp only [setIdxTape, hidx, partClr]
            by_cases hzm : z = (m : ℤ)
            · subst hzm; simp
            · rw [Function.update_of_ne hzm]
              split_ifs with h1 h2 <;> first | rfl | omega
          · simp [setIdxTape, TapeMove.delta]; omega
        refine ⟨hcond, 1, _, bud - 2, by omega, hbody, rfl, by omega, by omega⟩)
      w (2 * w) t₁ (setIdxTape ts ts.idxTape ((w : ℤ) - 1)) (by
        have hpartw : partClr w = ts.idxTape := by
          funext z; simp only [partClr]
          split_ifs with hz
          · exact (hout z (Or.inr hz)).symm
          · rfl
        rw [hpartw]; exact ⟨rfl, le_rfl, le_rfl⟩)
    rcases h3 with ⟨ts1, rfl, hw3⟩; exact hw3
  have h4' : ∀ t₁, (idxMoveRight k).HaltsWith inp t₁
      (setIdxTape ts (fun _ ↦ .blank) (-1)) 1 (setIdxTape ts (fun _ ↦ .blank) 0) := by
    intro t₁
    have hact := haltsAt_idxMoveRight (k := k) inp t₁ (setIdxTape ts (fun _ ↦ .blank) (-1))
    refine ⟨1, le_rfl, ?_⟩
    convert hact using 1
    refine RATMTapes.ext rfl rfl rfl ?_
    simp [setIdxTape]
  have hfin := haltsWith_seq_any h1' (fun t₁ ↦ haltsWith_seq_any (h2' t₁)
    (fun t₂ ↦ haltsWith_seq_any (h3' t₂) h4'))
  exact ⟨fun _ ↦ .blank, fun _ ↦ rfl, haltsWith_mono hfin (by omega)⟩

theorem haltsWith_copyWorkToIdx {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym) (t₀ w x : ℕ)
    (ts : RATMTapes k) (hbin : IsBinTape (ts.workTapes i) w x) (hwhd : ts.workHeads i = 0)
    (hiblank : IsBlankTape ts.idxTape) (hihd : ts.idxHead = 0) :
    ∃ f', (∀ z : ℤ, f' z = if 0 ≤ z ∧ z < (w : ℤ) then ts.workTapes i z else .blank) ∧
      IsBinTape f' w x ∧
      (copyWorkToIdx i).HaltsWith inp t₀ ts (6 * w + 10) (setIdxTape ts f' 0) := by
  let prefixTape : ℕ → ℤ → RATMSym := fun r z ↦
    if 0 ≤ z ∧ z < (r : ℤ) then ts.workTapes i z else .blank
  have hwhile : ∀ m r t₁, r + m = w →
      (whileLoop (fun _ ws _ ↦ decide (ws i ≠ .blank))
        (workIdxAct i (fun _ wi _ ↦ ((wi, .right), (wi, .right))))).HaltsAt inp t₁
        (setWorkTape (setIdxTape ts (prefixTape r) r) i (ts.workTapes i) r) (2 * m + 1)
        (setWorkTape (setIdxTape ts (prefixTape w) w) i (ts.workTapes i) w) := by
    intro m
    induction m with
    | zero =>
      intro r t₁ hr
      have hrw : r = w := by omega
      subst hrw
      have hcond : decide ((setWorkTape (setIdxTape ts (prefixTape r) r) i (ts.workTapes i)
          r).workTapes i ((setWorkTape (setIdxTape ts (prefixTape r) r) i (ts.workTapes i)
          r).workHeads i) ≠ .blank) = false := by
        simp [hbin.2.1 r (Or.inr le_rfl)]
      exact haltsAt_whileLoop_false hcond
    | succ m ih =>
      intro r t₁ hr
      have hrw : r < w := by omega
      have hnb : ts.workTapes i r ≠ .blank := by
        rcases hbin.1 r hrw with h | h <;> simp [h]
      have hcond : decide ((setWorkTape (setIdxTape ts (prefixTape r) r) i (ts.workTapes i)
          r).workTapes i ((setWorkTape (setIdxTape ts (prefixTape r) r) i (ts.workTapes i)
          r).workHeads i) ≠ .blank) = true := by
        simp [hnb]
      have hbody : (workIdxAct i (fun _ wi _ ↦ ((wi, .right), (wi, .right)))).HaltsAt
          inp (t₁ + 1) (setWorkTape (setIdxTape ts (prefixTape r) r) i (ts.workTapes i) r) 1
          (setWorkTape (setIdxTape ts (prefixTape (r + 1)) (r + 1)) i (ts.workTapes i)
            (r + 1)) := by
        have hact := haltsAt_workIdxAct i (fun _ wi _ ↦ ((wi, .right), (wi, .right)))
          inp (t₁ + 1) (setWorkTape (setIdxTape ts (prefixTape r) r) i (ts.workTapes i) r)
        dsimp only at hact
        convert hact using 1
        refine RATMTapes.ext ?_ ?_ ?_ ?_
        · funext l z
          by_cases hl : l = i
          · subst hl
            simp only [setWorkTape, setIdxTape, Function.update_self, Function.update_eq_self]
          · simp only [setWorkTape, setIdxTape, Function.update_of_ne hl]
        · funext l
          by_cases hl : l = i
          · subst hl; simp [setWorkTape, setIdxTape, TapeMove.delta]
          · simp [setWorkTape, setIdxTape, hl]
        · funext z
          simp only [setIdxTape, setWorkTape, prefixTape]
          by_cases hzr : z = (r : ℤ)
          · subst hzr
            simp [show 0 ≤ (r : ℤ) ∧ (r : ℤ) < (r + 1 : ℕ) by omega]
          · rw [Function.update_of_ne hzr]; split_ifs <;> first | rfl | omega
        · simp [setIdxTape, setWorkTape, TapeMove.delta]
      have hwh := ih (r + 1) (t₁ + 1 + 1) (by omega)
      have hstep := haltsAt_whileLoop_step hcond hbody hwh
      have hst : 1 + 1 + (2 * m + 1) = 2 * (m + 1) + 1 := by omega
      rwa [hst] at hstep
  have hinit : setWorkTape (setIdxTape ts (prefixTape 0) 0) i (ts.workTapes i) 0 = ts := by
    refine RATMTapes.ext ?_ ?_ ?_ hihd.symm
    · funext l z; by_cases hl : l = i <;> simp [setWorkTape, setIdxTape, hl]
    · funext l; by_cases hl : l = i <;> simp [setWorkTape, setIdxTape, hl, hwhd]
    · funext z; simp [setWorkTape, setIdxTape, prefixTape, hiblank z]
  have h1 := hwhile w 0 t₀ (zero_add w)
  simp only [Nat.cast_zero] at h1
  rw [hinit] at h1
  let ts1 := setWorkTape (setIdxTape ts (prefixTape w) w) i (ts.workTapes i) w
  have hrewW := haltsWith_rewindFromEndWork i inp (t₀ + (2 * w + 1)) w ts1
    (fun j hj ↦ by
      dsimp only [ts1]; simp only [workTapes_setWorkTape_self]
      rcases hbin.1 j hj with h | h <;> simp [h])
    (by dsimp only [ts1]; simp only [workTapes_setWorkTape_self]
        exact hbin.2.1 (-1) (Or.inl (by omega)))
    (by simp [ts1])
  have hts2 : setWorkTape ts1 i (ts1.workTapes i) 0 = setIdxTape ts (prefixTape w) w := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = i <;> simp [ts1, setWorkTape, setIdxTape, hl]
    · funext l; by_cases hl : l = i <;> simp [ts1, setWorkTape, setIdxTape, hl, hwhd]
  rw [hts2] at hrewW
  rcases hrewW with ⟨s₂, hs₂, harewW⟩
  have hrewIdx := haltsWith_rewindFromEndIdx (k := k) inp (t₀ + (2 * w + 1) + s₂) w
    (setIdxTape ts (prefixTape w) w)
    (fun j hj ↦ by
      simp only [setIdxTape, prefixTape, show 0 ≤ (j : ℤ) ∧ (j : ℤ) < (w : ℤ) by omega]
      rcases hbin.1 j hj with h | h <;> simp [h])
    (by simp [setIdxTape, prefixTape])
    (by simp [setIdxTape])
  have hidxT : (setIdxTape ts (prefixTape w) w).idxTape = prefixTape w := rfl
  rw [hidxT, setIdxTape_setIdxTape] at hrewIdx
  rcases hrewIdx with ⟨s₃, hs₃, harewIdx⟩
  have hbin' : IsBinTape (prefixTape w) w x := by
    refine ⟨fun j hj ↦ ?_, fun z hz ↦ ?_, ?_⟩
    · simp only [prefixTape, show 0 ≤ (j : ℤ) ∧ (j : ℤ) < (w : ℤ) by omega]; exact hbin.1 j hj
    · simp [prefixTape, show ¬(0 ≤ z ∧ z < (w : ℤ)) by omega]
    · rw [← hbin.2.2]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjw := Finset.mem_range.mp hj
      simp [prefixTape, show 0 ≤ (j : ℤ) ∧ (j : ℤ) < (w : ℤ) by omega]
  exact ⟨prefixTape w, fun z ↦ rfl, hbin', 2 * w + 1 + (s₂ + s₃), by omega,
    haltsAt_seq h1 (by simpa [Nat.add_assoc] using haltsAt_seq harewW harewIdx)⟩

/-! ### Constant Binary Tape (`writeBinConst`) and Zero Tape (`makeZeroBinWork`) -/

/-- Write `w` LSB-first bits of `c` starting at the current head of `dst`. -/
@[expose] def writeBinConstBits {k : ℕ} (dst : Fin k) : ℕ → ℕ → TMBlock k
  | _, 0 => noop k
  | c, w + 1 => seq (workWrite dst (if c % 2 = 1 then .one else .zero) .right)
      (writeBinConstBits dst (c / 2) w)

/-- Write `w`-bit LSB-first binary representation of `c` onto blank work tape `dst` and rewind
`dst` to `0`. -/
@[expose] def writeBinConst {k : ℕ} (dst : Fin k) (c w : ℕ) : TMBlock k :=
  seq (writeBinConstBits dst c w) (rewindFromEndWork dst)

theorem haltsWith_writeBinConst {k : ℕ} (dst : Fin k) (c w : ℕ) (hc : c < 2 ^ w)
    (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes k)
    (hblank : IsBlankTape (ts.workTapes dst)) (hwhd : ts.workHeads dst = 0) :
    ∃ f', IsBinTape f' w c ∧
      (writeBinConst dst c w).HaltsWith inp t₀ ts (3 * w + 5) (setWorkTape ts dst f' 0) := by
  have hbits : ∀ m r x t₁ (f : ℤ → RATMSym),
      (∀ i : ℕ, i < r → f i = .zero ∨ f i = .one) →
      (∀ z : ℤ, z < 0 ∨ (r : ℤ) ≤ z → f z = .blank) →
      x < 2 ^ m →
      ∃ f' : ℤ → RATMSym,
        (∀ i : ℕ, i < r → f' i = f i) ∧
        (∀ i : ℕ, i < m → f' (r + i : ℕ) = if bitOf x i = 1 then .one else .zero) ∧
        (∀ z : ℤ, z < 0 ∨ ((r + m : ℕ) : ℤ) ≤ z → f' z = .blank) ∧
        (writeBinConstBits dst x m).HaltsAt inp t₁ (setWorkTape ts dst f r) m
          (setWorkTape ts dst f' (r + m : ℕ)) := by
    intro m
    induction m with
    | zero =>
      intro r x t₁ f hf01 hfbl hx
      have hx0 : x = 0 := Nat.lt_one_iff.mp hx
      subst hx0
      exact ⟨f, fun _ _ ↦ rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _),
        by simpa using hfbl, haltsAt_noop _ _ _⟩
    | succ m ih =>
      intro r x t₁ f hf01 hfbl hx
      let sym : RATMSym := if x % 2 = 1 then .one else .zero
      let f1 : ℤ → RATMSym := Function.update f (r : ℤ) sym
      have hact : (workWrite dst sym .right).HaltsAt inp t₁ (setWorkTape ts dst f r) 1
          (setWorkTape ts dst f1 (r + 1 : ℕ)) := by
        have ha := haltsAt_workAct dst (fun _ _ ↦ (sym, .right)) inp t₁
          (setWorkTape ts dst f r)
        dsimp only [workWrite]; dsimp only at ha
        convert ha using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z; by_cases hl : l = dst <;> simp [setWorkTape, hl, f1]
        · funext l; by_cases hl : l = dst <;> simp [setWorkTape, hl, TapeMove.delta]
      have hdiv : x / 2 < 2 ^ m := by rw [pow_succ'] at hx; omega
      obtain ⟨f', hkeep, hnew, hbl', hrun⟩ := ih (r + 1) (x / 2) (t₁ + 1) f1
        (fun i hi ↦ by
          by_cases hir : i = r
          · subst hir; simp only [f1, Function.update_self, sym]; split_ifs <;> simp
          · dsimp only [f1]; rw [Function.update_of_ne (by omega)]; exact hf01 i (by omega))
        (fun z hz ↦ by
          dsimp only [f1]; rw [Function.update_of_ne (by omega)]
          exact hfbl z (by rcases hz with hz | hz <;> [exact Or.inl hz; exact Or.inr (by omega)]))
        hdiv
      refine ⟨f', fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
      · rw [hkeep i (by omega)]
        dsimp only [f1]; rw [Function.update_of_ne (by omega)]
      · cases i with
        | zero =>
          have h0 : ((r + 0 : ℕ) : ℤ) = (r : ℤ) := by omega
          rw [h0, hkeep r (by omega)]
          simp only [f1, Function.update_self, sym, bitOf_eq_div_mod, pow_zero, Nat.div_one]
        | succ i =>
          have hidx : ((r + (i + 1) : ℕ) : ℤ) = ((r + 1 + i : ℕ) : ℤ) := by omega
          have hbs : bitOf (x / 2) i = bitOf x (i + 1) := by
            rw [bitOf_eq_div_mod, bitOf_eq_div_mod, pow_succ', Nat.div_div_eq_div_mul]
          rw [hidx, hnew i (by omega), hbs]
      · intro z hz
        exact hbl' z (by rcases hz with hz | hz <;> [exact Or.inl hz; exact Or.inr (by omega)])
      · have hseq := haltsAt_seq hact hrun
        convert hseq using 1
        · rfl
        · omega
        · rw [show r + 1 + m = r + (m + 1) by omega]
  obtain ⟨f', _, hnew, hbl', hrun⟩ := hbits w 0 c t₀ (ts.workTapes dst)
    (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (fun z _ ↦ hblank z) hc
  simp only [Nat.zero_add, Nat.cast_zero] at hnew hbl' hrun
  rw [setWorkTape_self ts dst _ rfl _ hwhd.symm] at hrun
  have hbin : IsBinTape f' w c := by
    refine ⟨fun i hi ↦ ?_, hbl', ?_⟩
    · rw [hnew i hi]; split_ifs <;> simp
    · calc ∑ i ∈ Finset.range w, (if f' i = .one then 1 else 0) * 2 ^ i
          = ∑ i ∈ Finset.range w, bitOf c i * 2 ^ i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [hnew i (Finset.mem_range.mp hi)]
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (bitOf_le_one c i) with hb | hb <;>
              simp [hb]
        _ = ∑ i ∈ Finset.range (binLen c), bitOf c i * 2 ^ i := by
          symm
          apply Finset.sum_subset (Finset.range_mono (binLen_le_iff.mpr hc))
          intro i hi1 hi2
          rw [Finset.mem_range] at hi1 hi2
          rw [bitOf_eq_zero_of_ge (by omega), zero_mul]
        _ = c := sum_bitOf_mul_two_pow c
  have hrew := haltsWith_rewindFromEndWork dst inp (t₀ + w) w (setWorkTape ts dst f' w)
    (fun j hj ↦ by
      simp only [workTapes_setWorkTape_self]; rcases hbin.1 j hj with h | h <;> simp [h])
    (by simp only [workTapes_setWorkTape_self]; exact hbin.2.1 (-1) (Or.inl (by omega)))
    (by simp)
  rw [workTapes_setWorkTape_self, setWorkTape_setWorkTape] at hrew
  rcases hrew with ⟨sr, hsr, harew⟩
  exact ⟨f', hbin, w + sr, by omega, haltsAt_seq hrun harew⟩

/-- Fill `dst` with `w` `.zero` cells matching the length `w` of unary tape `ctr`, rewinding both
to `0`. -/
@[expose] def makeZeroBinWork {k : ℕ} (ctr dst : Fin k) : TMBlock k :=
  seq
    (whileLoop (fun _ ws _ ↦ decide (ws ctr ≠ .blank))
      (workAct2 ctr dst (fun _ c _ ↦ ((c, .right), (.zero, .right)))))
    (seq (rewindFromEndWork ctr) (rewindFromEndWork dst))

theorem haltsWith_makeZeroBinWork {k : ℕ} {ctr dst : Fin k} (hne : ctr ≠ dst)
    (inp : ℕ → RATMSym) (t₀ w : ℕ) (ts : RATMTapes k)
    (hctr : IsUnaryTape (ts.workTapes ctr) w) (hchd : ts.workHeads ctr = 0)
    (hdblank : IsBlankTape (ts.workTapes dst)) (hdhd : ts.workHeads dst = 0) :
    ∃ f_d, IsBinTape f_d w 0 ∧
      (makeZeroBinWork ctr dst).HaltsWith inp t₀ ts (6 * w + 10)
        (setWorkTape (setWorkTape ts dst f_d 0) ctr (ts.workTapes ctr) 0) := by
  let partF : ℕ → ℤ → RATMSym := fun r z ↦ if 0 ≤ z ∧ z < (r : ℤ) then .zero else .blank
  have hwhile : ∀ m r t₁, r + m = w →
      (whileLoop (fun _ ws _ ↦ decide (ws ctr ≠ .blank))
        (workAct2 ctr dst (fun _ c _ ↦ ((c, .right), (.zero, .right))))).HaltsAt
        inp t₁ (setWorkTape (setWorkTape ts dst (partF r) r) ctr (ts.workTapes ctr) r)
        (2 * m + 1)
        (setWorkTape (setWorkTape ts dst (partF w) w) ctr (ts.workTapes ctr) w) := by
    intro m
    induction m with
    | zero =>
      intro r t₁ hr
      have hrw : r = w := by omega
      subst hrw
      exact haltsAt_whileLoop_false (by simp [hctr.2 r (Or.inr (Nat.cast_le.mpr le_rfl))])
    | succ m ih =>
      intro r t₁ hr; have hrw : r < w := by omega
      have hcond : decide ((setWorkTape (setWorkTape ts dst (partF r) r) ctr
          (ts.workTapes ctr) r).workTapes ctr
          ((setWorkTape (setWorkTape ts dst (partF r) r) ctr (ts.workTapes ctr) r).workHeads ctr) ≠
          .blank) = true := by
        simp [hctr.1 r hrw]
      have hbody : (workAct2 ctr dst (fun _ c _ ↦ ((c, .right), (.zero, .right)))).HaltsAt
          inp (t₁ + 1) (setWorkTape (setWorkTape ts dst (partF r) r) ctr (ts.workTapes ctr) r) 1
          (setWorkTape (setWorkTape ts dst (partF (r + 1)) (r + 1)) ctr
            (ts.workTapes ctr) (r + 1)) := by
        have hact := haltsAt_workAct2 hne (fun _ c _ ↦ ((c, .right), (.zero, .right)))
          inp (t₁ + 1) (setWorkTape (setWorkTape ts dst (partF r) r) ctr (ts.workTapes ctr) r)
        dsimp only at hact; convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hlc : l = ctr
          · subst hlc
            simp only [workTapes_setWorkTape_self, workTapes_setWorkTape_ne hne,
              workHeads_setWorkTape_self, Function.update_eq_self]
          · by_cases hld : l = dst
            · subst hld
              simp only [workTapes_setWorkTape_ne hne.symm, workTapes_setWorkTape_self,
                workHeads_setWorkTape_ne hne.symm, workHeads_setWorkTape_self, partF]
              by_cases hzr : z = (r : ℤ)
              · subst hzr; simp
              · rw [Function.update_of_ne hzr]; split_ifs <;> first | rfl | omega
            · simp only [workTapes_setWorkTape_ne hlc, workTapes_setWorkTape_ne hld]
        · funext l
          by_cases hlc : l = ctr
          · subst hlc
            simp only [workHeads_setWorkTape_ne hne, workHeads_setWorkTape_ne hne.symm,
              workHeads_setWorkTape_self, TapeMove.delta]
          · by_cases hld : l = dst
            · subst hld
              simp only [workHeads_setWorkTape_self, workHeads_setWorkTape_ne hne.symm,
                TapeMove.delta]
            · simp only [workHeads_setWorkTape_ne hlc, workHeads_setWorkTape_ne hld]
      have hwh := ih (r + 1) (t₁ + 1 + 1) (by omega)
      have hstep := haltsAt_whileLoop_step hcond hbody hwh
      have hst : 1 + 1 + (2 * m + 1) = 2 * (m + 1) + 1 := by omega
      rwa [hst] at hstep
  have hinit : setWorkTape (setWorkTape ts dst (partF 0) 0) ctr (ts.workTapes ctr) 0 = ts := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hlc : l = ctr
      · subst hlc; simp only [workTapes_setWorkTape_self]
      · by_cases hld : l = dst
        · subst hld
          simp only [workTapes_setWorkTape_ne hlc, workTapes_setWorkTape_self, partF,
            show ¬(0 ≤ z ∧ z < ((0 : ℕ) : ℤ)) by omega, ↓reduceIte, hdblank z]
        · simp only [workTapes_setWorkTape_ne hlc, workTapes_setWorkTape_ne hld]
    · funext l; by_cases hlc : l = ctr
      · subst hlc; simp only [workHeads_setWorkTape_self, hchd]
      · by_cases hld : l = dst
        · subst hld; simp only [workHeads_setWorkTape_ne hlc, workHeads_setWorkTape_self, hdhd]
        · simp only [workHeads_setWorkTape_ne hlc, workHeads_setWorkTape_ne hld]
  have h1 := hwhile w 0 t₀ (zero_add w)
  simp only [Nat.cast_zero] at h1; rw [hinit] at h1
  let ts1 := setWorkTape (setWorkTape ts dst (partF w) w) ctr (ts.workTapes ctr) w
  have hrewC := haltsWith_rewindFromEndWork ctr inp (t₀ + (2 * w + 1)) w ts1
    (fun j hj ↦ by simp [ts1, hctr.1 j hj])
    (by simp [ts1, hctr.2 (-1) (Or.inl (by omega))]) (by simp [ts1])
  have hts2 : setWorkTape ts1 ctr (ts1.workTapes ctr) 0 =
      setWorkTape (setWorkTape ts dst (partF w) w) ctr (ts.workTapes ctr) 0 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = ctr <;> simp [ts1, hl]
    · funext l; by_cases hl : l = ctr <;> simp [ts1, hl]
  rw [hts2] at hrewC
  rcases hrewC with ⟨s₂, hs₂, harewC⟩
  have hrewD := haltsWith_rewindFromEndWork dst inp (t₀ + (2 * w + 1) + s₂) w
    (setWorkTape (setWorkTape ts dst (partF w) w) ctr (ts.workTapes ctr) 0)
    (fun j hj ↦ by simp [hne.symm, partF, show 0 ≤ (j : ℤ) ∧ (j : ℤ) < (w : ℤ) by omega])
    (by simp [hne.symm, partF]) (by simp [hne.symm])
  have hts3 : setWorkTape (setWorkTape (setWorkTape ts dst (partF w) w) ctr
        (ts.workTapes ctr) 0) dst (partF w) 0 =
      setWorkTape (setWorkTape ts dst (partF w) 0) ctr (ts.workTapes ctr) 0 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hlc : l = ctr
      · subst hlc
        simp only [workTapes_setWorkTape_ne hne, workTapes_setWorkTape_self]
      · by_cases hld : l = dst
        · subst hld
          simp only [workTapes_setWorkTape_self, workTapes_setWorkTape_ne hlc]
        · simp only [workTapes_setWorkTape_ne hld, workTapes_setWorkTape_ne hlc]
    · funext l; by_cases hlc : l = ctr
      · subst hlc
        simp only [workHeads_setWorkTape_ne hne, workHeads_setWorkTape_self]
      · by_cases hld : l = dst
        · subst hld
          simp only [workHeads_setWorkTape_self, workHeads_setWorkTape_ne hlc]
        · simp only [workHeads_setWorkTape_ne hld, workHeads_setWorkTape_ne hlc]
  have hrewD' : (rewindFromEndWork dst).HaltsWith inp (t₀ + (2 * w + 1) + s₂)
      (setWorkTape (setWorkTape ts dst (partF w) w) ctr (ts.workTapes ctr) 0) (2 * w + 4)
      (setWorkTape (setWorkTape ts dst (partF w) 0) ctr (ts.workTapes ctr) 0) := by
    convert hrewD using 1; rw [← hts3]; simp [hne.symm]
  rcases hrewD' with ⟨s₃, hs₃, harewD⟩
  have hbin : IsBinTape (partF w) w 0 := by
    refine ⟨fun j hj ↦ by simp [partF, show 0 ≤ (j : ℤ) ∧ (j : ℤ) < (w : ℤ) by omega],
      fun z hz ↦ by simp [partF, show ¬(0 ≤ z ∧ z < (w : ℤ)) by omega], ?_⟩
    exact Finset.sum_eq_zero fun i hi ↦ by
      have := Finset.mem_range.mp hi
      simp [partF, show 0 ≤ (i : ℤ) ∧ (i : ℤ) < (w : ℤ) by omega]
  exact ⟨partF w, hbin, 2 * w + 1 + (s₂ + s₃), by omega,
    haltsAt_seq h1 (by simpa [Nat.add_assoc] using haltsAt_seq harewC harewD)⟩

/-! ### Single-Pass Binary Subtraction (`workBinSub`) -/

/-- One LSB-to-MSB step computing `x - y` onto `dst` while storing borrow (`true` iff `.one`)
in `flag 0`. -/
@[expose] def workBinSubStep {k : ℕ} (a b dst flag : Fin k) : TMBlock k :=
  act (fun _ ws ix ↦
    let b1 : ℕ := if ws a = .one then 1 else 0
    let b2 : ℕ := if ws b = .one then 1 else 0
    let bor : ℕ := if ws flag = .one then 1 else 0
    let bout : Bool := decide (b1 < b2 + bor)
    let diff : ℕ := if b1 < b2 + bor then 2 + b1 - (b2 + bor) else b1 - (b2 + bor)
    let outSym : RATMSym := if diff % 2 = 1 then .one else .zero
    let mvA := if ws a = .blank then TapeMove.stay else .right
    let mvB := if ws b = .blank then TapeMove.stay else .right
    (fun l ↦
      if l = a then (ws a, mvA)
      else if l = b then (ws b, mvB)
      else if l = dst then (outSym, .right)
      else if l = flag then (if bout then .one else .blank, .stay)
      else (ws l, .stay), (ix, .stay)))

/-- Subtract `IsBinTape` `b` (`y`) from `IsBinTape` `a` (`x`) onto blank `dst`, leaving
`flag 0 = .blank` iff `y ≤ x` (in which case `dst` is `IsBinTape _ (max wa wb) (x - y)`), and
rewinding `a, b, dst` to `0`. Always writes `max wa wb` non-blank bits onto `dst`. -/
@[expose] def workBinSub {k : ℕ} (a b dst flag : Fin k) : TMBlock k :=
  seq
    (whileLoop (fun _ ws _ ↦ decide (ws a ≠ .blank) || decide (ws b ≠ .blank))
      (workBinSubStep a b dst flag))
    (seq (rewindAnyWork a) (seq (rewindAnyWork b) (rewindFromEndWork dst)))

private theorem subStep_arith {X Y r b1 b2 : ℕ} {bor : Bool}
    (hX : X < 2 ^ r) (hY : Y < 2 ^ r) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) :
    let borN := if bor then 1 else 0
    let bout := decide (b1 < b2 + borN)
    let diff := if b1 < b2 + borN then 2 + b1 - (b2 + borN) else b1 - (b2 + borN)
    let X' := X + b1 * 2 ^ r
    let Y' := Y + b2 * 2 ^ r
    let D := (if X < Y then 2 ^ r + X - Y else X - Y)
    let D' := (if X' < Y' then 2 ^ (r + 1) + X' - Y' else X' - Y')
    (X < Y ↔ bor = true) →
    ((X' < Y' ↔ bout = true) ∧
     D' = D + (diff % 2) * 2 ^ r ∧
     diff ≤ 1) := by
  intro borN bout diff X' Y' D D' hinv
  have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
  have hb1_cases : b1 = 0 ∨ b1 = 1 := by omega
  have hb2_cases : b2 = 0 ∨ b2 = 1 := by omega
  have hXY : (bor = true → X < Y) ∧ (bor = false → Y ≤ X) := by
    constructor <;> intro hb
    · exact hinv.mpr hb
    · by_contra hlt; exact Bool.false_ne_true (hb ▸ hinv.mp (not_le.mp hlt))
  rcases hb1_cases with rfl | rfl <;> rcases hb2_cases with rfl | rfl <;> cases bor
  all_goals
    simp only [borN, bout, diff, X', Y', D, D', hp, ↓reduceIte, zero_mul, one_mul, add_zero,
      decide_eq_true_eq, Bool.false_eq_true]
    first
    | (have hlt : X < Y := hXY.1 rfl
       exact ⟨by omega, by split_ifs <;> omega, by split_ifs <;> omega⟩)
    | (have hge : Y ≤ X := hXY.2 rfl
       exact ⟨by omega, by split_ifs <;> omega, by split_ifs <;> omega⟩)

theorem haltsWith_workBinSub {k : ℕ} {a b dst flag : Fin k}
    (hab : a ≠ b) (had : a ≠ dst) (haf : a ≠ flag)
    (hbd : b ≠ dst) (hbf : b ≠ flag) (hdf : dst ≠ flag)
    (inp : ℕ → RATMSym) (t₀ wa wb x y : ℕ) (ts : RATMTapes k)
    (ha : IsBinTape (ts.workTapes a) wa x) (hahd : ts.workHeads a = 0)
    (hb : IsBinTape (ts.workTapes b) wb y) (hbhd : ts.workHeads b = 0)
    (hdblank : IsBlankTape (ts.workTapes dst)) (hdhd : ts.workHeads dst = 0)
    (hfl : IsBlankTape (ts.workTapes flag)) (hflhd : ts.workHeads flag = 0) :
    ∃ f_d res,
      (∀ j : ℕ, j < max wa wb → f_d j = .zero ∨ f_d j = .one) ∧
      (∀ z : ℤ, z < 0 ∨ (max wa wb : ℤ) ≤ z → f_d z = .blank) ∧
      (res = .blank ↔ y ≤ x) ∧
      (y ≤ x → IsBinTape f_d (max wa wb) (x - y)) ∧
      (workBinSub a b dst flag).HaltsWith inp t₀ ts (4 * max wa wb + 2 * wa + 2 * wb + 18)
        (setWorkTape (setWorkTape ts dst f_d 0) flag
          (Function.update (ts.workTapes flag) 0 res) 0) := by
  let W := max wa wb
  let X : ℕ → ℕ := fun r ↦
    ∑ i ∈ Finset.range r, (if ts.workTapes a i = .one then 1 else 0) * 2 ^ i
  let Y : ℕ → ℕ := fun r ↦
    ∑ i ∈ Finset.range r, (if ts.workTapes b i = .one then 1 else 0) * 2 ^ i
  have hX_lt : ∀ r, X r < 2 ^ r := fun r ↦ sum_two_pow_lt r _ (fun i _ ↦ by split_ifs <;> omega)
  have hY_lt : ∀ r, Y r < 2 ^ r := fun r ↦ sum_two_pow_lt r _ (fun i _ ↦ by split_ifs <;> omega)
  have ha_non : ∀ j < wa, ts.workTapes a j ≠ .blank := fun j hj ↦ by
    rcases ha.1 j hj with h | h <;> simp [h]
  have hb_non : ∀ j < wb, ts.workTapes b j ≠ .blank := fun j hj ↦ by
    rcases hb.1 j hj with h | h <;> simp [h]
  let borSt : ℕ → Bool := fun r ↦ decide (X r < Y r)
  let outBit : ℕ → RATMSym := fun j ↦
    let b1 : ℕ := if ts.workTapes a j = .one then 1 else 0
    let b2 : ℕ := if ts.workTapes b j = .one then 1 else 0
    let borN : ℕ := if borSt j then 1 else 0
    let diff : ℕ := if b1 < b2 + borN then 2 + b1 - (b2 + borN) else b1 - (b2 + borN)
    if diff % 2 = 1 then .one else .zero
  let diffVal : ℕ → ℕ := fun r ↦ if X r < Y r then 2 ^ r + X r - Y r else X r - Y r
  let diffTape : ℕ → ℤ → RATMSym := fun r z ↦
    if 0 ≤ z ∧ z < (r : ℤ) then outBit z.toNat else .blank
  have hdiff_spec : ∀ r, IsBinTape (diffTape r) r (diffVal r) := by
    intro r
    induction r with
    | zero =>
      refine ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _),
        fun z hz ↦ by simp [diffTape, show ¬(0 ≤ z ∧ z < 0) by omega], by simp [diffVal, X, Y]⟩
    | succ r ih =>
      obtain ⟨hbout, hD', hdiff_le⟩ := subStep_arith (hX_lt r) (hY_lt r)
        (b1 := if ts.workTapes a r = .one then 1 else 0)
        (b2 := if ts.workTapes b r = .one then 1 else 0)
        (bor := borSt r) (by split_ifs <;> omega) (by split_ifs <;> omega) (by simp [borSt])
      have hXs : X (r + 1) = X r + (if ts.workTapes a r = .one then 1 else 0) * 2 ^ r := by
        simp [X, Finset.sum_range_succ]
      have hYs : Y (r + 1) = Y r + (if ts.workTapes b r = .one then 1 else 0) * 2 ^ r := by
        simp [Y, Finset.sum_range_succ]
      have hD_eq : diffVal (r + 1) = diffVal r + (if outBit r = .one then 1 else 0) * 2 ^ r := by
        dsimp only [diffVal] at *
        rw [hXs, hYs, hD']
        congr 2
        dsimp only [outBit]
        set d := if (if ts.workTapes a r = .one then 1 else 0) <
            (if ts.workTapes b r = .one then 1 else 0) + (if borSt r then 1 else 0)
          then 2 + (if ts.workTapes a r = .one then 1 else 0) -
            ((if ts.workTapes b r = .one then 1 else 0) + (if borSt r then 1 else 0))
          else (if ts.workTapes a r = .one then 1 else 0) -
            ((if ts.workTapes b r = .one then 1 else 0) + (if borSt r then 1 else 0))
        rcases Nat.mod_two_eq_zero_or_one d with hmod | hmod <;> simp [d, hmod]
      refine ⟨fun i hi ↦ ?_, fun z hz ↦ ?_, ?_⟩
      · have hdt : diffTape (r + 1) i = outBit i := by
          dsimp only [diffTape]; split_ifs with h
          · simp
          · omega
        rw [hdt]; dsimp only [outBit]; split_ifs <;> simp
      · dsimp only [diffTape]; split_ifs with h
        · omega
        · rfl
      · rw [Finset.sum_range_succ, hD_eq]
        have hsum_eq : ∑ i ∈ Finset.range r, (if diffTape (r + 1) i = .one then 1 else 0) * 2 ^ i =
            diffVal r := by
          rw [← ih.2.2]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hir := Finset.mem_range.mp hi
          have h1 : diffTape (r + 1) i = outBit i := by
            dsimp only [diffTape]; split_ifs <;> first | simp | omega
          have h2 : diffTape r i = outBit i := by
            dsimp only [diffTape]; split_ifs <;> first | simp | omega
          rw [h1, h2]
        have hdr : diffTape (r + 1) r = outBit r := by
          dsimp only [diffTape]; split_ifs <;> first | simp | omega
        rw [hsum_eq, hdr]
  let mkSt : ℕ → RATMTapes k := fun r ↦
    setWorkTape (setWorkTape (setWorkTape (setWorkTape ts flag
      (Function.update (ts.workTapes flag) 0 (if borSt r then .one else .blank)) 0)
      dst (diffTape r) r)
      b (ts.workTapes b) (min r wb : ℕ))
      a (ts.workTapes a) (min r wa : ℕ)
  have hma : min W wa = wa := Nat.min_eq_right (le_max_left wa wb)
  have hmb : min W wb = wb := Nat.min_eq_right (le_max_right wa wb)
  have hloop := haltsWith_while_budget
    (cond := fun _ ws _ ↦ decide (ws a ≠ .blank) || decide (ws b ≠ .blank))
    (body := workBinSubStep a b dst flag)
    (inp := inp)
    (inv := fun rem bud _ ts1 ↦ ts1 = mkSt (W - rem) ∧ rem ≤ W ∧ 2 * rem ≤ bud)
    (post := fun ts1 ↦ ts1 = mkSt W)
    (hdone := fun bud _ ts1 ⟨hts1, _, _⟩ ↦ by
      subst hts1; simp only [Nat.sub_zero]
      have haW : (mkSt W).workTapes a ((mkSt W).workHeads a) = .blank := by
        simp only [mkSt, workTapes_setWorkTape_self, workHeads_setWorkTape_self,
          hma, ha.2.1 wa (Or.inr le_rfl)]
      have hbW : (mkSt W).workTapes b ((mkSt W).workHeads b) = .blank := by
        simp only [mkSt, workTapes_setWorkTape_ne hab.symm, workTapes_setWorkTape_self,
          workHeads_setWorkTape_ne hab.symm, workHeads_setWorkTape_self,
          hmb, hb.2.1 wb (Or.inr le_rfl)]
      exact ⟨by simp [haW, hbW], trivial⟩)
    (hstep := fun rem bud t ts1 ⟨hts1, hrem, hbud⟩ ↦ by
      subst hts1
      set r := W - (rem + 1)
      have hrW : r < W := by omega
      have hrs : r + 1 = W - rem := by omega
      have hcond : decide ((mkSt r).workTapes a ((mkSt r).workHeads a) ≠ .blank) ||
          decide ((mkSt r).workTapes b ((mkSt r).workHeads b) ≠ .blank) = true := by
        simp only [mkSt, workTapes_setWorkTape_self, workHeads_setWorkTape_self,
          workTapes_setWorkTape_ne hab.symm, workHeads_setWorkTape_ne hab.symm]
        rcases Nat.lt_or_ge r wa with hra | hra
        · simp [Nat.min_eq_left (Nat.le_of_lt hra), ha_non r hra]
        · have hrb : r < wb := by omega
          simp [Nat.min_eq_left (Nat.le_of_lt hrb), hb_non r hrb]
      have hbody : (workBinSubStep a b dst flag).HaltsAt inp (t + 1) (mkSt r) 1
          (mkSt (r + 1)) := by
        have hact := haltsAt_act (k := k)
          (fun _ ws ix ↦
            let b1 : ℕ := if ws a = .one then 1 else 0
            let b2 : ℕ := if ws b = .one then 1 else 0
            let bor : ℕ := if ws flag = .one then 1 else 0
            let bout : Bool := decide (b1 < b2 + bor)
            let diff : ℕ := if b1 < b2 + bor then 2 + b1 - (b2 + bor) else b1 - (b2 + bor)
            let outSym : RATMSym := if diff % 2 = 1 then .one else .zero
            let mvA := if ws a = .blank then TapeMove.stay else .right
            let mvB := if ws b = .blank then TapeMove.stay else .right
            (fun l ↦
              if l = a then (ws a, mvA)
              else if l = b then (ws b, mvB)
              else if l = dst then (outSym, .right)
              else if l = flag then (if bout then .one else .blank, .stay)
              else (ws l, .stay), (ix, .stay)))
          inp (t + 1) (mkSt r)
        dsimp only [workBinSubStep]; convert hact using 1
        have ha_head : (mkSt r).workHeads a = (min r wa : ℕ) := by simp [mkSt]
        have hb_head : (mkSt r).workHeads b = (min r wb : ℕ) := by simp [mkSt, hab.symm]
        have hd_head : (mkSt r).workHeads dst = (r : ℤ) := by simp [mkSt, had.symm, hbd.symm]
        have hfl_head : (mkSt r).workHeads flag = 0 := by simp [mkSt, haf.symm, hbf.symm, hdf.symm]
        have ha_sym : (mkSt r).workTapes a ((mkSt r).workHeads a) = ts.workTapes a r := by
          rw [ha_head]; simp only [mkSt, workTapes_setWorkTape_self]
          rcases Nat.lt_or_ge r wa with hra | hra
          · simp [Nat.min_eq_left (Nat.le_of_lt hra)]
          · simp [Nat.min_eq_right hra, ha.2.1 wa (Or.inr le_rfl), ha.2.1 r (Or.inr (by omega))]
        have hb_sym : (mkSt r).workTapes b ((mkSt r).workHeads b) = ts.workTapes b r := by
          rw [hb_head]; simp only [mkSt, workTapes_setWorkTape_ne hab.symm,
            workTapes_setWorkTape_self]
          rcases Nat.lt_or_ge r wb with hrb | hrb
          · simp [Nat.min_eq_left (Nat.le_of_lt hrb)]
          · simp [Nat.min_eq_right hrb, hb.2.1 wb (Or.inr le_rfl), hb.2.1 r (Or.inr (by omega))]
        have hfl_sym : (mkSt r).workTapes flag ((mkSt r).workHeads flag) =
            if borSt r then .one else .blank := by
          simp [mkSt, haf.symm, hbf.symm, hdf.symm]
        obtain ⟨hbout, _, _⟩ := subStep_arith (hX_lt r) (hY_lt r)
          (b1 := if ts.workTapes a r = .one then 1 else 0)
          (b2 := if ts.workTapes b r = .one then 1 else 0)
          (bor := borSt r) (by split_ifs <;> omega) (by split_ifs <;> omega) (by simp [borSt])
        have hXs : X (r + 1) = X r + (if ts.workTapes a r = .one then 1 else 0) * 2 ^ r := by
          simp [X, Finset.sum_range_succ]
        have hYs : Y (r + 1) = Y r + (if ts.workTapes b r = .one then 1 else 0) * 2 ^ r := by
          simp [Y, Finset.sum_range_succ]
        have hbor_next : borSt (r + 1) =
            decide ((if ts.workTapes a r = .one then 1 else 0) <
              (if ts.workTapes b r = .one then 1 else 0) + (if borSt r then 1 else 0)) := by
          dsimp only [borSt]; rw [hXs, hYs]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_iff, borSt] at hbout ⊢; exact hbout
        have hfl_one : (if (if borSt r then RATMSym.one else .blank) = .one then 1 else 0) =
            if borSt r then 1 else 0 := by cases borSt r <;> simp
        refine RATMTapes.ext ?_ ?_ (by simp [mkSt, setWorkTape])
          (by simp [mkSt, setWorkTape, TapeMove.delta])
        · dsimp only; funext l z
          by_cases hla : l = a
          · subst hla; simp only [ha_sym]; rw [ha_head]
            simp only [mkSt, workTapes_setWorkTape_self, ↓reduceIte]
            by_cases hzm : z = (min r wa : ℕ)
            · subst hzm; rw [Function.update_self]
              rcases Nat.lt_or_ge r wa with hra | hra
              · simp [Nat.min_eq_left (Nat.le_of_lt hra)]
              · simp [Nat.min_eq_right hra, ha.2.1 wa (Or.inr le_rfl), ha.2.1 r (Or.inr (by omega))]
            · rw [Function.update_of_ne hzm]
          · by_cases hlb : l = b
            · subst hlb; simp only [hb_sym]; rw [hb_head]
              simp only [mkSt, workTapes_setWorkTape_ne hab.symm, workTapes_setWorkTape_self,
                hab.symm, ↓reduceIte]
              by_cases hzm : z = (min r wb : ℕ)
              · subst hzm; rw [Function.update_self]
                rcases Nat.lt_or_ge r wb with hrb | hrb
                · simp [Nat.min_eq_left (Nat.le_of_lt hrb)]
                · simp [Nat.min_eq_right hrb, hb.2.1 wb (Or.inr le_rfl),
                    hb.2.1 r (Or.inr (by omega))]
              · rw [Function.update_of_ne hzm]
            · by_cases hld : l = dst
              · subst hld
                simp only [ha_sym, hb_sym, hfl_sym]
                rw [hd_head]
                simp only [mkSt, workTapes_setWorkTape_ne had.symm,
                  workTapes_setWorkTape_ne hbd.symm, workTapes_setWorkTape_self,
                  had.symm, hbd.symm, ↓reduceIte, hfl_one]
                by_cases hzm : z = (r : ℤ)
                · subst hzm
                  simp [Function.update_self, diffTape, outBit,
                    show 0 ≤ (r : ℤ) ∧ (r : ℤ) < (r + 1 : ℕ) by omega]
                · rw [Function.update_of_ne hzm]
                  simp only [diffTape]
                  split_ifs with h1 h2 <;> first | rfl | omega
              · by_cases hlf : l = flag
                · subst hlf
                  simp only [ha_sym, hb_sym, hfl_sym]
                  simp only [hfl_head, hfl_one, ← hbor_next,
                    mkSt, workTapes_setWorkTape_ne haf.symm, workTapes_setWorkTape_ne hbf.symm,
                    workTapes_setWorkTape_ne hdf.symm, workTapes_setWorkTape_self,
                    haf.symm, hbf.symm, hdf.symm, ↓reduceIte, Function.update_idem]
                · simp [mkSt, hla, hlb, hld, hlf]
        · dsimp only; funext l
          by_cases hla : l = a
          · subst hla
            simp only [ha_sym]
            simp only [ha_head, mkSt, workHeads_setWorkTape_self, ↓reduceIte]
            rcases Nat.lt_or_ge r wa with hra | hra
            · have : min (r + 1) wa = min r wa + 1 := by omega
              simp [ha_non r hra, TapeMove.delta, this]
            · have : min (r + 1) wa = min r wa := by omega
              simp [ha.2.1 r (Or.inr (Nat.cast_le.mpr hra)), TapeMove.delta, this]
          · by_cases hlb : l = b
            · subst hlb
              simp only [hb_sym]
              simp only [hb_head, mkSt, workHeads_setWorkTape_ne hab.symm,
                workHeads_setWorkTape_self, hab.symm, ↓reduceIte]
              rcases Nat.lt_or_ge r wb with hrb | hrb
              · have : min (r + 1) wb = min r wb + 1 := by omega
                simp [hb_non r hrb, TapeMove.delta, this]
              · have : min (r + 1) wb = min r wb := by omega
                simp [hb.2.1 r (Or.inr (Nat.cast_le.mpr hrb)), TapeMove.delta, this]
            · by_cases hld : l = dst
              · subst hld; simp [mkSt, had.symm, hbd.symm, TapeMove.delta]
              · by_cases hlf : l = flag
                · subst hlf; simp [mkSt, haf.symm, hbf.symm, hdf.symm, TapeMove.delta]
                · simp [mkSt, hla, hlb, hld, hlf, TapeMove.delta]
      refine ⟨hcond, 1, _, bud - 2, by omega, hbody, ?_, by omega, by omega⟩
      rw [hrs])
    W (2 * W) t₀ ts (by
      have hbor0 : borSt 0 = false := by simp [borSt, X, Y]
      have hdiff0 : diffTape 0 = ts.workTapes dst := funext fun z ↦ by
        simp [diffTape, hdblank z]
      have hfl0 : Function.update (ts.workTapes flag) 0 .blank = ts.workTapes flag := by
        funext z; by_cases hz : z = 0
        · subst hz; simp [hfl 0]
        · simp [Function.update_of_ne hz]
      refine ⟨?_, le_rfl, le_rfl⟩
      refine RATMTapes.ext ?_ ?_ rfl rfl
      · funext l z
        by_cases hla : l = a
        · subst hla; simp [mkSt]
        · by_cases hlb : l = b
          · subst hlb; simp [mkSt, hab.symm]
          · by_cases hld : l = dst
            · subst hld; simp [mkSt, had.symm, hbd.symm, hdiff0]
            · by_cases hlf : l = flag
              · subst hlf; simp [mkSt, haf.symm, hbf.symm, hdf.symm, hbor0, hfl0]
              · simp [mkSt, hla, hlb, hld, hlf]
      · funext l
        by_cases hla : l = a
        · subst hla; simp [mkSt, hahd]
        · by_cases hlb : l = b
          · subst hlb; simp [mkSt, hab.symm, hbhd]
          · by_cases hld : l = dst
            · subst hld; simp [mkSt, had.symm, hbd.symm, hdhd]
            · by_cases hlf : l = flag
              · subst hlf; simp [mkSt, haf.symm, hbf.symm, hdf.symm, hflhd]
              · simp [mkSt, hla, hlb, hld, hlf])
  rcases hloop with ⟨ts1, rfl, hwloop⟩
  have hrewA : ∀ t₁, (rewindAnyWork a).HaltsWith inp t₁ (mkSt W) (2 * wa + 5)
      (setWorkTape (mkSt W) a (ts.workTapes a) 0) := by
    intro t₁
    have hr := haltsWith_rewindAnyWork a inp t₁ wa wa le_rfl (mkSt W)
      (by simpa [mkSt] using ha_non)
      (by simpa [mkSt] using ha.2.1 (-1) (Or.inl (by omega)))
      (by simpa [mkSt] using ha.2.1 wa (Or.inr le_rfl))
      (by simp only [mkSt, workHeads_setWorkTape_self, hma])
    simpa [mkSt] using hr
  have hrewB : ∀ t₁, (rewindAnyWork b).HaltsWith inp t₁
      (setWorkTape (mkSt W) a (ts.workTapes a) 0) (2 * wb + 5)
      (setWorkTape (setWorkTape (mkSt W) a (ts.workTapes a) 0) b (ts.workTapes b) 0) := by
    intro t₁
    have hr := haltsWith_rewindAnyWork b inp t₁ wb wb le_rfl
      (setWorkTape (mkSt W) a (ts.workTapes a) 0)
      (by simpa [mkSt, hab.symm] using hb_non)
      (by simpa [mkSt, hab.symm] using hb.2.1 (-1) (Or.inl (by omega)))
      (by simpa [mkSt, hab.symm] using hb.2.1 wb (Or.inr le_rfl))
      (by simp only [mkSt, workHeads_setWorkTape_ne hab.symm, workHeads_setWorkTape_self, hmb])
    simpa [mkSt, hab.symm] using hr
  have hrewD : ∀ t₁, (rewindFromEndWork dst).HaltsWith inp t₁
      (setWorkTape (setWorkTape (mkSt W) a (ts.workTapes a) 0) b (ts.workTapes b) 0) (2 * W + 4)
      (setWorkTape (setWorkTape ts dst (diffTape W) 0) flag
        (Function.update (ts.workTapes flag) 0 (if borSt W then .one else .blank)) 0) := by
    intro t₁
    have hD_non : ∀ j < W, (diffTape W) j ≠ .blank := fun j hj ↦ by
      rcases (hdiff_spec W).1 j hj with h | h <;> simp [h]
    have hr := haltsWith_rewindFromEndWork dst inp t₁ W
      (setWorkTape (setWorkTape (mkSt W) a (ts.workTapes a) 0) b (ts.workTapes b) 0)
      (by simpa [mkSt, had.symm, hbd.symm] using hD_non)
      (by simpa [mkSt, had.symm, hbd.symm] using (hdiff_spec W).2.1 (-1) (Or.inl (by omega)))
      (by simp [mkSt, had.symm, hbd.symm])
    convert hr using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z
      by_cases hla : l = a
      · subst hla
        simp only [workTapes_setWorkTape_ne haf, workTapes_setWorkTape_ne had,
          workTapes_setWorkTape_ne hab, workTapes_setWorkTape_self]
      · by_cases hlb : l = b
        · subst hlb
          simp only [workTapes_setWorkTape_ne hbf, workTapes_setWorkTape_ne hbd,
            workTapes_setWorkTape_self]
        · by_cases hld : l = dst
          · subst hld
            simp only [mkSt, workTapes_setWorkTape_ne hdf, workTapes_setWorkTape_self,
              workTapes_setWorkTape_ne hbd.symm, workTapes_setWorkTape_ne had.symm]
          · by_cases hlf : l = flag
            · subst hlf
              simp only [mkSt, workTapes_setWorkTape_self, workTapes_setWorkTape_ne hdf.symm,
                workTapes_setWorkTape_ne hbf.symm, workTapes_setWorkTape_ne haf.symm]
            · simp only [mkSt, workTapes_setWorkTape_ne hlf, workTapes_setWorkTape_ne hld,
                workTapes_setWorkTape_ne hlb, workTapes_setWorkTape_ne hla]
    · funext l
      by_cases hla : l = a
      · subst hla
        simp only [workHeads_setWorkTape_ne haf, workHeads_setWorkTape_ne had,
          workHeads_setWorkTape_ne hab, workHeads_setWorkTape_self, hahd]
      · by_cases hlb : l = b
        · subst hlb
          simp only [workHeads_setWorkTape_ne hbf, workHeads_setWorkTape_ne hbd,
            workHeads_setWorkTape_self, hbhd]
        · by_cases hld : l = dst
          · subst hld
            simp only [workHeads_setWorkTape_ne hdf, workHeads_setWorkTape_self]
          · by_cases hlf : l = flag
            · subst hlf
              simp only [mkSt, workHeads_setWorkTape_self, workHeads_setWorkTape_ne hdf.symm,
                workHeads_setWorkTape_ne hbf.symm, workHeads_setWorkTape_ne haf.symm]
            · simp only [mkSt, workHeads_setWorkTape_ne hlf, workHeads_setWorkTape_ne hld,
                workHeads_setWorkTape_ne hlb, workHeads_setWorkTape_ne hla]
  have hXW : X W = x := by
    rw [← ha.2.2]
    refine (Finset.sum_subset (Finset.range_mono (le_max_left wa wb)) fun i hi1 hi2 ↦ ?_).symm
    rw [Finset.mem_range] at hi1 hi2
    rw [ha.2.1 i (Or.inr (by omega))]; simp
  have hYW : Y W = y := by
    rw [← hb.2.2]
    refine (Finset.sum_subset (Finset.range_mono (le_max_right wa wb)) fun i hi1 hi2 ↦ ?_).symm
    rw [Finset.mem_range] at hi1 hi2
    rw [hb.2.1 i (Or.inr (by omega))]; simp
  let res : RATMSym := if borSt W then .one else .blank
  refine ⟨diffTape W, res, (hdiff_spec W).1,
    fun z hz ↦ (hdiff_spec W).2.1 z (by simpa [W] using hz), ?_, ?_, ?_⟩
  · simp only [res, borSt, hXW, hYW]; by_cases h : x < y <;> simp [h]; omega
  · intro hyx
    have hd_eq : diffVal W = x - y := by
      simp only [diffVal, hXW, hYW]; simp [show ¬(x < y) by omega]
    rw [← hd_eq]; exact hdiff_spec W
  · exact haltsWith_mono (haltsWith_seq_any hwloop (fun t₁ ↦
      haltsWith_seq_any (hrewA t₁) (fun t₂ ↦ haltsWith_seq_any (hrewB t₂) hrewD))) (by omega)

end TMBlock
end Papers.lipics_mfcs_2024_10
