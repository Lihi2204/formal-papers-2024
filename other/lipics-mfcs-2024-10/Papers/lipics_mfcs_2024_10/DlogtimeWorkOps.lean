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

public import «Papers».lipics_mfcs_2024_10.DlogtimeTMArith

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Work-Tape Subroutines and Input Slicing (`DlogtimeWorkOps`)

Provides verified `O(binLen n)` `TMBlock` subroutines on `k` work tapes:
- `haltsWith_copyIdxToWork`, `haltsWith_stripZeroWork`, `haltsWith_makeUnaryOfLenWork`,
  `haltsWith_appendUnaryConst`, `haltsWith_appendUnaryFromWork`, `haltsWith_clearWork`.
- `copyInpSlice` and `haltsWith_copyInpSlice` (amortized `O(L + B)` input-tape reading).
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

namespace TMBlock

/-! ### Prefix-Copy Invariants -/

theorem binLen_sub_one_bit {x : ℕ} (hx : 0 < x) : bitOf x (binLen x - 1) = 1 := by
  have hpos : 0 < binLen x := binLen_pos_iff.mpr hx
  have h1 : 2 ^ (binLen x - 1) ≤ x := two_pow_pred_le_of_pos hx
  have h2 : x < 2 ^ binLen x := lt_two_pow_binLen x
  have hpow : 2 ^ binLen x = 2 * 2 ^ (binLen x - 1) := by
    conv_lhs => rw [show binLen x = (binLen x - 1) + 1 by omega, pow_succ']
  have hdiv : x / 2 ^ (binLen x - 1) = 1 := by
    have hlt : x / 2 ^ (binLen x - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hge : 1 ≤ x / 2 ^ (binLen x - 1) := Nat.div_pos h1 (@Nat.two_pow_pos _)
    omega
  rw [bitOf_eq_div_mod, hdiv]

theorem isBinTape_stripZero_of {t : ℤ → RATMSym} {w x : ℕ} (h : IsBinTape t w x) :
    binLen x ≤ w ∧
    (∀ i, binLen x ≤ i → i < w → t i = .zero) ∧
    (0 < x → t (binLen x - 1 : ℕ) = .one) ∧
    IsBinTape (fun z ↦ if (0 ≤ z ∧ z < (binLen x : ℤ)) then t z else .blank) (binLen x) x := by
  have hlen : binLen x ≤ w := binLen_le_iff.mpr (isBinTape_lt h)
  have hzero : ∀ i, binLen x ≤ i → i < w → t i = .zero := fun i hlo hhi ↦ by
    have hb0 : bitOf x i = 0 := bitOf_eq_zero_of_ge hlo
    rw [bitOf_eq_isBinTape h hhi] at hb0
    rcases h.1 i hhi with ht | ht
    · exact ht
    · rw [ht] at hb0; simp at hb0
  have hmsb : 0 < x → t (binLen x - 1 : ℕ) = .one := fun hx ↦ by
    have hlt : binLen x - 1 < binLen x := Nat.sub_lt (binLen_pos_iff.mpr hx) Nat.zero_lt_one
    have hb1 : bitOf x (binLen x - 1) = 1 := binLen_sub_one_bit hx
    rw [bitOf_eq_isBinTape h (lt_of_lt_of_le hlt hlen)] at hb1
    by_contra hne
    simp [hne] at hb1
  refine ⟨hlen, hzero, hmsb, fun i hi ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · simp only [Nat.cast_nonneg, Nat.cast_lt, true_and, hi, ↓reduceIte]
    exact h.1 i (lt_of_lt_of_le hi hlen)
  · have hneg : ¬(0 ≤ z ∧ z < (binLen x : ℤ)) := by omega
    simp [hneg]
  · have hs1 : ∑ i ∈ Finset.range (binLen x),
        (if (if (0 ≤ (i : ℤ) ∧ (i : ℤ) < (binLen x : ℤ)) then t i else .blank) = .one
          then 1 else 0) * 2 ^ i =
        ∑ i ∈ Finset.range (binLen x), (if t i = .one then 1 else 0) * 2 ^ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have := Finset.mem_range.mp hi
      simp [show 0 ≤ (i : ℤ) ∧ (i : ℤ) < (binLen x : ℤ) by omega]
    have hs2 : ∑ i ∈ Finset.Ico (binLen x) w,
        (if t i = .one then 1 else 0) * 2 ^ i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hmem := Finset.mem_Ico.mp hi
      rw [hzero i hmem.1 hmem.2]; simp
    rw [hs1]
    conv_rhs => rw [← h.2.2, ← Finset.sum_range_add_sum_Ico _ hlen]
    rw [hs2, add_zero]

theorem isBinTape_padZero {t : ℤ → RATMSym} {w m x : ℕ} (h : IsBinTape t w x) (hwm : w ≤ m) :
    IsBinTape (fun z ↦ if 0 ≤ z ∧ z < (w : ℤ) then t z else
      if (w : ℤ) ≤ z ∧ z < (m : ℤ) then .zero else .blank) m x := by
  refine ⟨fun i hi ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · by_cases hiw : i < w
    · have h1 : 0 ≤ (i : ℤ) ∧ (i : ℤ) < (w : ℤ) := by omega
      simp only [h1]; exact h.1 i hiw
    · have h2 : (w : ℤ) ≤ (i : ℤ) ∧ (i : ℤ) < (m : ℤ) := by omega
      simp [show ¬ i < w from hiw, h2]
  · have h1 : ¬(0 ≤ z ∧ z < (w : ℤ)) := by omega
    have h2 : ¬((w : ℤ) ≤ z ∧ z < (m : ℤ)) := by omega
    simp [h1, h2]
  · have hs1 : ∑ i ∈ Finset.range w,
        (if (if 0 ≤ (i : ℤ) ∧ (i : ℤ) < (w : ℤ) then t i
          else if (w : ℤ) ≤ (i : ℤ) ∧ (i : ℤ) < (m : ℤ) then .zero else .blank) = .one
          then 1 else 0) * 2 ^ i =
        ∑ i ∈ Finset.range w, (if t i = .one then 1 else 0) * 2 ^ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiw := Finset.mem_range.mp hi
      have h1 : 0 ≤ (i : ℤ) ∧ (i : ℤ) < (w : ℤ) := by omega
      simp [h1]
    have hs2 : ∑ i ∈ Finset.Ico w m,
        (if (if 0 ≤ (i : ℤ) ∧ (i : ℤ) < (w : ℤ) then t i
          else if (w : ℤ) ≤ (i : ℤ) ∧ (i : ℤ) < (m : ℤ) then .zero else .blank) = .one
          then 1 else 0) * 2 ^ i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hmem := Finset.mem_Ico.mp hi
      have h2 : (w : ℤ) ≤ (i : ℤ) ∧ (i : ℤ) < (m : ℤ) := by omega
      simp [show ¬ i < w by omega, h2]
    rw [← Finset.sum_range_add_sum_Ico _ hwm, hs1, hs2, add_zero, h.2.2]

/-! ### `copyIdxToWork`, `stripZeroWork`, Unary Builders, and `clearWork` -/

theorem haltsWith_copyIdxToWork {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym) (t₀ w x : ℕ)
    (ts : RATMTapes k) (hbin : IsBinTape ts.idxTape w x) (hihd : ts.idxHead = 0)
    (hiblank : IsBlankTape (ts.workTapes i)) (hwhd : ts.workHeads i = 0) :
    ∃ f', (∀ z : ℤ, f' z = if 0 ≤ z ∧ z < (w : ℤ) then ts.idxTape z else .blank) ∧
      IsBinTape f' w x ∧
      (copyIdxToWork i).HaltsWith inp t₀ ts (6 * w + 10) (setWorkTape ts i f' 0) := by
  let prefixTape : ℕ → ℤ → RATMSym := fun r z ↦
    if 0 ≤ z ∧ z < (r : ℤ) then ts.idxTape z else .blank
  have hwhile : ∀ m r t₁, r + m = w →
      (whileLoop (fun _ _ ix ↦ decide (ix ≠ .blank))
        (workIdxAct i (fun _ _ ix ↦ ((ix, .right), (ix, .right))))).HaltsAt inp t₁
        (setIdxTape (setWorkTape ts i (prefixTape r) r) ts.idxTape r) (2 * m + 1)
        (setIdxTape (setWorkTape ts i (prefixTape w) w) ts.idxTape w) := by
    intro m
    induction m with
    | zero =>
      intro r t₁ hr
      have hrw : r = w := by omega
      subst hrw
      have hcond : decide ((setIdxTape (setWorkTape ts i (prefixTape r) r) ts.idxTape r).idxTape
          (setIdxTape (setWorkTape ts i (prefixTape r) r) ts.idxTape r).idxHead ≠ .blank) =
          false := by
        simp [setIdxTape, hbin.2.1 r (Or.inr le_rfl)]
      exact haltsAt_whileLoop_false hcond
    | succ m ih =>
      intro r t₁ hr
      have hrw : r < w := by omega
      have hnb : ts.idxTape r ≠ .blank := by
        rcases hbin.1 r hrw with h0 | h1
        · simp [h0]
        · simp [h1]
      have hcond : decide ((setIdxTape (setWorkTape ts i (prefixTape r) r) ts.idxTape r).idxTape
          (setIdxTape (setWorkTape ts i (prefixTape r) r) ts.idxTape r).idxHead ≠ .blank) =
          true := by
        simp [setIdxTape, hnb]
      have hbody : (workIdxAct i (fun _ _ ix ↦ ((ix, .right), (ix, .right)))).HaltsAt
          inp (t₁ + 1) (setIdxTape (setWorkTape ts i (prefixTape r) r) ts.idxTape r) 1
          (setIdxTape (setWorkTape ts i (prefixTape (r + 1)) (r + 1)) ts.idxTape (r + 1)) := by
        have hact := haltsAt_workIdxAct i (fun _ _ ix ↦ ((ix, .right), (ix, .right)))
          inp (t₁ + 1) (setIdxTape (setWorkTape ts i (prefixTape r) r) ts.idxTape r)
        dsimp only at hact
        convert hact using 1
        refine RATMTapes.ext ?_ ?_ ?_ ?_
        · funext l z
          by_cases hl : l = i
          · subst hl
            simp only [setIdxTape, setWorkTape, Function.update_self, Function.update_apply,
              prefixTape]
            split_ifs with h1 h2 <;> simp_all <;> omega
          · simp [setIdxTape, setWorkTape, hl]
        · funext l
          by_cases hl : l = i
          · subst hl; simp [setIdxTape, setWorkTape, TapeMove.delta]
          · simp [setIdxTape, setWorkTape, hl]
        · funext z; simp [setIdxTape]
        · simp [setIdxTape, TapeMove.delta]
      have hwh := ih (r + 1) (t₁ + 1 + 1) (by omega)
      have hstep := haltsAt_whileLoop_step hcond hbody hwh
      have hst : 1 + 1 + (2 * m + 1) = 2 * (m + 1) + 1 := by omega
      rwa [hst] at hstep
  have hinit : setIdxTape (setWorkTape ts i (prefixTape 0) 0) ts.idxTape 0 = ts := by
    refine RATMTapes.ext ?_ ?_ rfl hihd.symm
    · funext l z
      by_cases hl : l = i
      · subst hl; simp [setIdxTape, setWorkTape, prefixTape, hiblank z]
      · simp [setIdxTape, setWorkTape, hl]
    · funext l
      by_cases hl : l = i
      · subst hl; simp [setIdxTape, setWorkTape, hwhd]
      · simp [setIdxTape, setWorkTape, hl]
  have h1 := hwhile w 0 t₀ (zero_add w)
  simp only [Nat.cast_zero] at h1
  rw [hinit] at h1
  let ts1 := setIdxTape (setWorkTape ts i (prefixTape w) w) ts.idxTape w
  have hrewIdx := haltsWith_rewindFromEndIdx (k := k) inp (t₀ + (2 * w + 1)) w ts1
    (fun j hj ↦ by
      dsimp only [ts1, setIdxTape]
      rcases hbin.1 j hj with h0 | h1
      · simp [h0]
      · simp [h1])
    (by dsimp only [ts1, setIdxTape]; exact hbin.2.1 (-1) (Or.inl (by omega)))
    (by simp [ts1, setIdxTape])
  have hts2 : setIdxTape ts1 ts1.idxTape 0 = setWorkTape ts i (prefixTape w) w := by
    refine RATMTapes.ext rfl rfl rfl ?_
    simp only [ts1, setIdxTape]
    exact hihd.symm
  rw [hts2] at hrewIdx
  rcases hrewIdx with ⟨s₂, hs₂, harewIdx⟩
  have hrewWork := haltsWith_rewindFromEndWork i inp (t₀ + (2 * w + 1) + s₂) w
    (setWorkTape ts i (prefixTape w) w)
    (fun j hj ↦ by
      simp only [setWorkTape, Function.update_self, prefixTape,
        show 0 ≤ (j : ℤ) ∧ (j : ℤ) < (w : ℤ) by omega]
      rcases hbin.1 j hj with h0 | h1
      · simp [h0]
      · simp [h1])
    (by simp [setWorkTape, prefixTape])
    (by simp [setWorkTape])
  rw [setWorkTape_setWorkTape] at hrewWork
  have hrewWork' : (rewindFromEndWork i).HaltsWith inp (t₀ + (2 * w + 1) + s₂)
      (setWorkTape ts i (prefixTape w) w) (2 * w + 4) (setWorkTape ts i (prefixTape w) 0) := by
    simpa [setWorkTape] using hrewWork
  rcases hrewWork' with ⟨s₃, hs₃, harewW⟩
  have hbin' : IsBinTape (prefixTape w) w x := by
    refine ⟨fun j hj ↦ ?_, fun z hz ↦ ?_, ?_⟩
    · simp only [prefixTape, show 0 ≤ (j : ℤ) ∧ (j : ℤ) < (w : ℤ) by omega]
      exact hbin.1 j hj
    · simp [prefixTape, show ¬(0 ≤ z ∧ z < (w : ℤ)) by omega]
    · rw [← hbin.2.2]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjw := Finset.mem_range.mp hj
      simp [prefixTape, show 0 ≤ (j : ℤ) ∧ (j : ℤ) < (w : ℤ) by omega]
  exact ⟨prefixTape w, fun z ↦ rfl, hbin', 2 * w + 1 + (s₂ + s₃), by omega,
    haltsAt_seq h1 (by simpa [Nat.add_assoc] using haltsAt_seq harewIdx harewW)⟩

private theorem haltsWith_scanRightBlank {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym)
    (w : ℕ) (ts : RATMTapes k)
    (hnon : ∀ j : ℕ, j < w → ts.workTapes i j ≠ .blank)
    (hend : ts.workTapes i w = .blank) :
    ∀ m r t₁, r + m = w →
      (whileLoop (fun _ ws _ ↦ decide (ws i ≠ .blank)) (workMoveRight i)).HaltsAt
        inp t₁ (setWorkTape ts i (ts.workTapes i) r) (2 * m + 1)
        (setWorkTape ts i (ts.workTapes i) w) := by
  intro m
  induction m with
  | zero =>
    intro r t₁ hr
    have hrw : r = w := by omega
    subst hrw
    exact haltsAt_whileLoop_false (by simp [setWorkTape, hend])
  | succ m ih =>
    intro r t₁ hr
    have hcond : decide ((setWorkTape ts i (ts.workTapes i) r).workTapes i
        ((setWorkTape ts i (ts.workTapes i) r).workHeads i) ≠ .blank) = true := by
      simp [setWorkTape, hnon r (by omega)]
    have hbody : (workMoveRight i).HaltsAt inp (t₁ + 1)
        (setWorkTape ts i (ts.workTapes i) r) 1
        (setWorkTape ts i (ts.workTapes i) (r + 1)) := by
      have hact := haltsAt_workAct i (fun _ sym ↦ (sym, .right)) inp (t₁ + 1)
        (setWorkTape ts i (ts.workTapes i) r)
      dsimp only [workMoveRight]; dsimp only at hact
      convert hact using 1
      refine RATMTapes.ext ?_ ?_ rfl rfl
      · funext l z; by_cases hl : l = i <;> simp [setWorkTape]
      · funext l; by_cases hl : l = i
        · subst hl; simp [setWorkTape, TapeMove.delta]
        · simp [setWorkTape, hl]
    have hwh := ih (r + 1) (t₁ + 1 + 1) (by omega)
    have hstep := haltsAt_whileLoop_step hcond hbody hwh
    have hst : 1 + 1 + (2 * m + 1) = 2 * (m + 1) + 1 := by omega
    rwa [hst] at hstep

theorem haltsWith_stripZeroWork {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym) (t₀ w x : ℕ)
    (ts : RATMTapes k) (hbin : IsBinTape (ts.workTapes i) w x) (hwhd : ts.workHeads i = 0) :
    ∃ f', IsBinTape f' (binLen x) x ∧
      (stripZeroWork i).HaltsWith inp t₀ ts (6 * w + 10) (setWorkTape ts i f' 0) := by
  have hs := isBinTape_stripZero_of hbin
  let f' : ℤ → RATMSym := fun z ↦
    if 0 ≤ z ∧ z < (binLen x : ℤ) then ts.workTapes i z else .blank
  have h1 := haltsWith_scanRightBlank i inp w ts
    (fun j hj ↦ by rcases hbin.1 j hj with h0 | h1 <;> [simp [h0]; simp [h1]])
    (hbin.2.1 w (Or.inr le_rfl)) w 0 t₀ (zero_add w)
  simp only [Nat.cast_zero] at h1
  rw [setWorkTape_self ts i _ rfl _ hwhd.symm] at h1
  have h2 : (workMoveLeft i).HaltsAt inp (t₀ + (2 * w + 1))
      (setWorkTape ts i (ts.workTapes i) w) 1
      (setWorkTape ts i (ts.workTapes i) ((w : ℤ) - 1)) := by
    have hact := haltsAt_workAct i (fun _ sym ↦ (sym, .left)) inp (t₀ + (2 * w + 1))
      (setWorkTape ts i (ts.workTapes i) w)
    dsimp only [workMoveLeft]; dsimp only at hact
    convert hact using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = i <;> simp [setWorkTape]
    · funext l; by_cases hl : l = i
      · subst hl; simp [setWorkTape, TapeMove.delta]; omega
      · simp [setWorkTape, hl]
  let partTape : ℕ → ℤ → RATMSym := fun p z ↦
    if (p : ℤ) ≤ z then .blank else ts.workTapes i z
  have hwhileErase : ∀ d t₁, binLen x + d ≤ w →
      (whileLoop (fun _ ws _ ↦ decide (ws i = .zero)) (workWrite i .blank .left)).HaltsAt
        inp t₁ (setWorkTape ts i (partTape (binLen x + d)) (((binLen x + d : ℕ) : ℤ) - 1))
        (2 * d + 1) (setWorkTape ts i f' ((binLen x : ℤ) - 1)) := by
    intro d
    induction d with
    | zero =>
      intro t₁ _
      have hpeq : f' = partTape (binLen x + 0) := by
        funext z
        simp only [f', partTape, Nat.add_zero]
        by_cases hz0 : z < 0
        · simp [show ¬(0 ≤ z ∧ z < (binLen x : ℤ)) by omega,
            show ¬((binLen x : ℤ) ≤ z) by omega, hbin.2.1 z (Or.inl hz0)]
        · by_cases hzb : z < (binLen x : ℤ)
          · simp [show 0 ≤ z ∧ z < (binLen x : ℤ) by omega, show ¬((binLen x : ℤ) ≤ z) by omega]
          · simp [show ¬(0 ≤ z ∧ z < (binLen x : ℤ)) by omega, show (binLen x : ℤ) ≤ z by omega]
      rw [← hpeq]
      have hcond : decide ((setWorkTape ts i f' ((binLen x : ℤ) - 1)).workTapes i
          ((setWorkTape ts i f' ((binLen x : ℤ) - 1)).workHeads i) = .zero) = false := by
        simp only [setWorkTape, Function.update_self]
        by_cases hx0 : x = 0
        · subst hx0; simp [f']
        · have hpos : 0 < x := Nat.pos_of_ne_zero hx0
          have hmsb := hs.2.2.1 hpos
          have hlt : 0 ≤ (binLen x : ℤ) - 1 ∧ (binLen x : ℤ) - 1 < (binLen x : ℤ) := by
            have := binLen_pos_iff.mpr hpos; omega
          have heq : (binLen x : ℤ) - 1 = ((binLen x - 1 : ℕ) : ℤ) := by
            have := binLen_pos_iff.mpr hpos; omega
          simp only [f', hlt]
          rw [heq, hmsb]; decide
      simpa using haltsAt_whileLoop_false (A := workWrite i .blank .left) hcond
    | succ d ih =>
      intro t₁ hle
      have hidx : ((binLen x + (d + 1) : ℕ) : ℤ) - 1 = ((binLen x + d : ℕ) : ℤ) := by omega
      have hlt : binLen x + d < w := by omega
      have hcell : partTape (binLen x + (d + 1)) ((binLen x + d : ℕ) : ℤ) = .zero := by
        simp only [partTape, show ¬((binLen x + (d + 1) : ℕ) : ℤ) ≤ ((binLen x + d : ℕ) : ℤ)
          by omega, ↓reduceIte]
        exact hs.2.1 (binLen x + d) (by omega) hlt
      have hcond : decide ((setWorkTape ts i (partTape (binLen x + (d + 1)))
          (((binLen x + (d + 1) : ℕ) : ℤ) - 1)).workTapes i
          ((setWorkTape ts i (partTape (binLen x + (d + 1)))
          (((binLen x + (d + 1) : ℕ) : ℤ) - 1)).workHeads i) = .zero) = true := by
        simp only [setWorkTape, Function.update_self, hidx, hcell, decide_true]
      have hbody : (workWrite i .blank .left).HaltsAt inp (t₁ + 1)
          (setWorkTape ts i (partTape (binLen x + (d + 1)))
            (((binLen x + (d + 1) : ℕ) : ℤ) - 1)) 1
          (setWorkTape ts i (partTape (binLen x + d)) (((binLen x + d : ℕ) : ℤ) - 1)) := by
        have hact := haltsAt_workAct i (fun _ _ ↦ (.blank, .left)) inp (t₁ + 1)
          (setWorkTape ts i (partTape (binLen x + (d + 1))) (((binLen x + (d + 1) : ℕ) : ℤ) - 1))
        dsimp only [workWrite]; dsimp only at hact
        convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hl : l = i
          · subst hl
            simp only [setWorkTape, Function.update_self, hidx, partTape]
            by_cases hzd : z = ((binLen x + d : ℕ) : ℤ)
            · subst hzd; simp
            · rw [Function.update_of_ne hzd]
              split_ifs with h1 h2 <;> first | rfl | omega
          · simp [setWorkTape, hl]
        · funext l
          by_cases hl : l = i
          · subst hl; simp [setWorkTape, TapeMove.delta]; omega
          · simp [setWorkTape, hl]
      have hwh := ih (t₁ + 1 + 1) (by omega)
      have hstep := haltsAt_whileLoop_step hcond hbody hwh
      have hst : 1 + 1 + (2 * d + 1) = 2 * (d + 1) + 1 := by omega
      rwa [hst] at hstep
  have h3 := hwhileErase (w - binLen x) (t₀ + (2 * w + 1) + 1) (by omega)
  have hpartw : partTape (binLen x + (w - binLen x)) = ts.workTapes i := by
    funext z
    simp only [partTape, show binLen x + (w - binLen x) = w by omega]
    split_ifs with hz
    · exact (hbin.2.1 z (Or.inr hz)).symm
    · rfl
  have hwadd : ((binLen x + (w - binLen x) : ℕ) : ℤ) - 1 = (w : ℤ) - 1 := by omega
  rw [hpartw, hwadd] at h3
  have hrew : (rewindWork i).HaltsWith inp (t₀ + (2 * w + 1) + 1 + (2 * (w - binLen x) + 1))
      (setWorkTape ts i f' ((binLen x : ℤ) - 1)) (2 * w + 4) (setWorkTape ts i f' 0) := by
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : (binLen 0 : ℤ) - 1 = -1 := by simp
      rw [h0]
      have hw : (whileLoop (fun _ ws _ ↦ decide (ws i ≠ .blank)) (workMoveLeft i)).HaltsAt
          inp (t₀ + (2 * w + 1) + 1 + (2 * (w - binLen 0) + 1))
          (setWorkTape ts i f' (-1)) 1 (setWorkTape ts i f' (-1)) :=
        haltsAt_whileLoop_false (by simp [setWorkTape, f'])
      have hr : (workMoveRight i).HaltsAt
          inp (t₀ + (2 * w + 1) + 1 + (2 * (w - binLen 0) + 1) + 1)
          (setWorkTape ts i f' (-1)) 1 (setWorkTape ts i f' 0) := by
        have hact := haltsAt_workAct i (fun _ sym ↦ (sym, .right))
          inp (t₀ + (2 * w + 1) + 1 + (2 * (w - binLen 0) + 1) + 1) (setWorkTape ts i f' (-1))
        dsimp only [workMoveRight]; dsimp only at hact
        convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z; by_cases hl : l = i <;> simp [setWorkTape]
        · funext l; by_cases hl : l = i
          · subst hl; simp [setWorkTape, TapeMove.delta]
          · simp [setWorkTape, hl]
      exact ⟨2, by omega, haltsAt_seq hw hr⟩
    · have hpos : 0 < x := Nat.pos_of_ne_zero hx0
      have hblpos : 0 < binLen x := binLen_pos_iff.mpr hpos
      have hrew1 := haltsWith_rewindWork i inp (t₀ + (2 * w + 1) + 1 + (2 * (w - binLen x) + 1))
        (binLen x) (setWorkTape ts i f' ((binLen x : ℤ) - 1))
        (fun j hj ↦ by
          dsimp only [setWorkTape]; rw [Function.update_self]
          rcases hs.2.2.2.1 j hj with h0 | h1
          · simp [f', h0]
          · simp [f', h1])
        (by simp [setWorkTape, f']) (binLen x - 1) (by omega)
        (by simp [setWorkTape]; omega)
      rw [setWorkTape_setWorkTape] at hrew1
      have hrew2 : (rewindWork i).HaltsWith inp
          (t₀ + (2 * w + 1) + 1 + (2 * (w - binLen x) + 1))
          (setWorkTape ts i f' ((binLen x : ℤ) - 1)) (2 * (binLen x - 1) + 4)
          (setWorkTape ts i f' 0) := by
        simpa [setWorkTape] using hrew1
      exact haltsWith_mono hrew2 (by omega)
  rcases hrew with ⟨s₄, hs₄, harew⟩
  refine ⟨f', hs.2.2.2, 2 * w + 1 + (1 + (2 * (w - binLen x) + 1 + s₄)), by omega,
    haltsAt_seq h1 (haltsAt_seq h2 (by simpa [Nat.add_assoc] using haltsAt_seq h3 harew))⟩

@[simp] theorem workTapes_setWorkTape_self {k : ℕ} {ts : RATMTapes k} (i : Fin k)
    (t : ℤ → RATMSym) (hd : ℤ) :
    (setWorkTape ts i t hd).workTapes i = t := by
  simp [setWorkTape]

@[simp] theorem workHeads_setWorkTape_self {k : ℕ} {ts : RATMTapes k} (i : Fin k)
    (t : ℤ → RATMSym) (hd : ℤ) :
    (setWorkTape ts i t hd).workHeads i = hd := by
  simp [setWorkTape]

@[simp] theorem workTapes_setWorkTape_ne {k : ℕ} {ts : RATMTapes k} {i j : Fin k} (h : j ≠ i)
    (t : ℤ → RATMSym) (hd : ℤ) :
    (setWorkTape ts i t hd).workTapes j = ts.workTapes j := by
  simp [setWorkTape, h]

@[simp] theorem workHeads_setWorkTape_ne {k : ℕ} {ts : RATMTapes k} {i j : Fin k} (h : j ≠ i)
    (t : ℤ → RATMSym) (hd : ℤ) :
    (setWorkTape ts i t hd).workHeads j = ts.workHeads j := by
  simp [setWorkTape, h]

@[simp] theorem workTapes_setIdxTape {k : ℕ} {ts : RATMTapes k} (t : ℤ → RATMSym) (hd : ℤ) :
    (setIdxTape ts t hd).workTapes = ts.workTapes := rfl

@[simp] theorem workHeads_setIdxTape {k : ℕ} {ts : RATMTapes k} (t : ℤ → RATMSym) (hd : ℤ) :
    (setIdxTape ts t hd).workHeads = ts.workHeads := rfl

theorem haltsWith_makeUnaryOfLenWork {k : ℕ} {src dst : Fin k} (hne : src ≠ dst)
    (inp : ℕ → RATMSym) (t₀ w : ℕ) (ts : RATMTapes k)
    (hnon : ∀ j : ℕ, j < w → ts.workTapes src j ≠ .blank)
    (hleft : ts.workTapes src (-1) = .blank)
    (hend : ts.workTapes src w = .blank) (hshd : ts.workHeads src = 0)
    (hdblank : IsBlankTape (ts.workTapes dst)) (hdhd : ts.workHeads dst = 0) :
    ∃ f_d, IsUnaryTape f_d w ∧
      (makeUnaryOfLenWork src dst).HaltsWith inp t₀ ts (6 * w + 10)
        (setWorkTape (setWorkTape ts dst f_d 0) src (ts.workTapes src) 0) := by
  let partDst : ℕ → ℤ → RATMSym := fun r z ↦ if 0 ≤ z ∧ z < (r : ℤ) then .one else .blank
  have hloop := haltsWith_while_budget
    (cond := fun _ ws _ ↦ decide (ws src ≠ .blank))
    (body := workAct2 src dst (fun _ s _ ↦ ((s, .right), (.one, .right))))
    (inp := inp)
    (inv := fun rem bud _ ts1 ↦
      ts1 = setWorkTape (setWorkTape ts dst (partDst (w - rem)) (w - rem : ℕ))
        src (ts.workTapes src) (w - rem : ℕ) ∧ rem ≤ w ∧ 2 * rem ≤ bud)
    (post := fun ts1 ↦
      ts1 = setWorkTape (setWorkTape ts dst (partDst w) w) src (ts.workTapes src) w)
    (hdone := fun bud _ ts1 ⟨hts1, _, _⟩ ↦ by
      subst hts1
      exact ⟨by simp [hend], by simp⟩)
    (hstep := fun m bud t ts1 ⟨hts1, hm, hbud⟩ ↦ by
      subst hts1
      set r := w - (m + 1)
      have hrw : r < w := by omega
      have hrs : r + 1 = w - m := by omega
      have hcond : decide ((setWorkTape (setWorkTape ts dst (partDst r) r)
          src (ts.workTapes src) r).workTapes src
          ((setWorkTape (setWorkTape ts dst (partDst r) r)
          src (ts.workTapes src) r).workHeads src) ≠ .blank) = true := by
        simp [hnon r hrw]
      have hbody : (workAct2 src dst (fun _ s _ ↦ ((s, .right), (.one, .right)))).HaltsAt
          inp (t + 1) (setWorkTape (setWorkTape ts dst (partDst r) r) src (ts.workTapes src) r) 1
          (setWorkTape (setWorkTape ts dst (partDst (r + 1)) (r + 1 : ℕ))
            src (ts.workTapes src) (r + 1 : ℕ)) := by
        have hact := haltsAt_workAct2 hne
          (fun _ s _ ↦ ((s, .right), (.one, .right))) inp (t + 1)
          (setWorkTape (setWorkTape ts dst (partDst r) r) src (ts.workTapes src) r)
        dsimp only at hact
        convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hls : l = src
          · subst hls; simp [hne]
          · by_cases hld : l = dst
            · subst hld
              simp only [workTapes_setWorkTape_ne hne.symm, workTapes_setWorkTape_self,
                workHeads_setWorkTape_ne hne.symm, workHeads_setWorkTape_self, partDst]
              by_cases hzr : z = (r : ℤ)
              · subst hzr; simp
              · rw [Function.update_of_ne hzr]
                split_ifs <;> first | rfl | omega
            · simp [hls, hld]
        · funext l
          by_cases hls : l = src
          · subst hls; simp [hne, TapeMove.delta]
          · by_cases hld : l = dst
            · subst hld; simp [hne.symm, TapeMove.delta]
            · simp [hls, hld]
      refine ⟨hcond, 1, _, bud - 2, by omega, hbody, ?_⟩
      rw [← hrs]
      exact ⟨rfl, by omega, by omega⟩)
    w (2 * w) t₀ ts (by
      refine ⟨?_, le_rfl, le_rfl⟩
      simp only [Nat.sub_self, Nat.cast_zero]
      refine RATMTapes.ext ?_ ?_ rfl rfl
      · funext l z
        by_cases hls : l = src
        · subst hls; simp
        · by_cases hld : l = dst
          · subst hld; simp [hne.symm, partDst, hdblank z]
          · simp [hls, hld]
      · funext l
        by_cases hls : l = src
        · subst hls; simp [hshd]
        · by_cases hld : l = dst
          · subst hld; simp [hne.symm, hdhd]
          · simp [hls, hld])
  rcases hloop with ⟨ts1, rfl, h1⟩
  have hrewS : ∀ t₁, (rewindFromEndWork src).HaltsWith inp t₁
      (setWorkTape (setWorkTape ts dst (partDst w) w) src (ts.workTapes src) w) (2 * w + 4)
      (setWorkTape (setWorkTape ts dst (partDst w) w) src (ts.workTapes src) 0) := by
    intro t₁
    have hr := haltsWith_rewindFromEndWork src inp t₁ w
      (setWorkTape (setWorkTape ts dst (partDst w) w) src (ts.workTapes src) w)
      (fun j hj ↦ by simp [hnon j hj]) (by simp [hleft]) (by simp)
    rw [setWorkTape_setWorkTape] at hr
    simpa [setWorkTape] using hr
  have hrewD : ∀ t₁, (rewindFromEndWork dst).HaltsWith inp t₁
      (setWorkTape (setWorkTape ts dst (partDst w) w) src (ts.workTapes src) 0) (2 * w + 4)
      (setWorkTape (setWorkTape ts dst (partDst w) 0) src (ts.workTapes src) 0) := by
    intro t₁
    have hr := haltsWith_rewindFromEndWork dst inp t₁ w
      (setWorkTape (setWorkTape ts dst (partDst w) w) src (ts.workTapes src) 0)
      (fun j hj ↦ by simp [hne.symm, partDst, show 0 ≤ (j : ℤ) ∧ (j : ℤ) < (w : ℤ) by omega])
      (by simp [hne.symm, partDst]) (by simp [hne.symm])
    convert hr using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z
      by_cases hls : l = src
      · subst hls; simp [hne]
      · by_cases hld : l = dst
        · subst hld; simp [hne.symm]
        · simp [hls, hld]
    · funext l
      by_cases hls : l = src
      · subst hls; simp [hne]
      · by_cases hld : l = dst
        · subst hld; simp [hne.symm]
        · simp [hls, hld]
  have hun : IsUnaryTape (partDst w) w :=
    ⟨fun j hj ↦ by simp [partDst, show 0 ≤ (j : ℤ) ∧ (j : ℤ) < (w : ℤ) by omega],
     fun z hz ↦ by simp [partDst, show ¬(0 ≤ z ∧ z < (w : ℤ)) by omega]⟩
  exact ⟨partDst w, hun,
    haltsWith_mono (haltsWith_seq_any h1 (fun t₁ ↦ haltsWith_seq_any (hrewS t₁) hrewD)) (by omega)⟩

theorem haltsWith_appendUnaryConst {k : ℕ} (dst : Fin k) (c : ℕ) (inp : ℕ → RATMSym)
    (t₀ m : ℕ) (ts : RATMTapes k) (hun : IsUnaryTape (ts.workTapes dst) m)
    (hwhd : ts.workHeads dst = 0) :
    ∃ f_d, IsUnaryTape f_d (m + c) ∧
      (appendUnaryConst dst c).HaltsWith inp t₀ ts (4 * m + 3 * c + 5)
        (setWorkTape ts dst f_d 0) := by
  have h1 := haltsWith_scanRightBlank dst inp m ts
    (fun j hj ↦ by rw [hun.1 j hj]; decide) (hun.2 m (Or.inr le_rfl)) m 0 t₀ (zero_add m)
  simp only [Nat.cast_zero] at h1
  rw [setWorkTape_self ts dst _ rfl _ hwhd.symm] at h1
  let partTap : ℕ → ℤ → RATMSym := fun r z ↦
    if 0 ≤ z ∧ z < (r : ℤ) then .one else .blank
  have hrep : ∀ r t₁,
      (repeatBlock (workWrite dst .one .right) r).HaltsAt inp t₁
        (setWorkTape ts dst (partTap m) m) r
        (setWorkTape ts dst (partTap (m + r)) (m + r : ℕ)) := by
    intro r
    induction r with
    | zero =>
      intro t₁
      dsimp only [repeatBlock]
      exact haltsAt_noop (k := k) inp t₁ (setWorkTape ts dst (partTap m) m)
    | succ r ih =>
      intro t₁
      have hst : (workWrite dst .one .right).HaltsAt inp (t₁ + r)
          (setWorkTape ts dst (partTap (m + r)) (m + r : ℕ)) 1
          (setWorkTape ts dst (partTap (m + (r + 1))) (m + (r + 1) : ℕ)) := by
        have hact := haltsAt_workAct dst (fun _ _ ↦ (.one, .right)) inp (t₁ + r)
          (setWorkTape ts dst (partTap (m + r)) (m + r : ℕ))
        dsimp only [workWrite]; dsimp only at hact
        convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hl : l = dst
          · subst hl
            simp only [workTapes_setWorkTape_self, workHeads_setWorkTape_self, partTap]
            by_cases hzr : z = ((m + r : ℕ) : ℤ)
            · subst hzr; simp; omega
            · rw [Function.update_of_ne (by simpa using hzr)]
              split_ifs <;> first | rfl | omega
          · simp [hl]
        · funext l
          by_cases hl : l = dst
          · subst hl; simp [TapeMove.delta]; omega
          · simp [hl]
      exact haltsAt_seq (ih t₁) hst
  have hpartm : partTap m = ts.workTapes dst := by
    funext z
    dsimp only [partTap]
    split_ifs with hz
    · have : z = ((z.toNat : ℕ) : ℤ) := by omega
      rw [this]; exact (hun.1 z.toNat (by omega)).symm
    · exact (hun.2 z (by omega)).symm
  have h1' : (whileLoop (fun _ ws _ ↦ decide (ws dst ≠ .blank)) (workMoveRight dst)).HaltsWith
      inp t₀ ts (2 * m + 1) (setWorkTape ts dst (partTap m) m) := by
    rw [hpartm]; exact ⟨2 * m + 1, le_rfl, h1⟩
  have h2' : ∀ t₁, (repeatBlock (workWrite dst .one .right) c).HaltsWith inp t₁
      (setWorkTape ts dst (partTap m) m) c (setWorkTape ts dst (partTap (m + c)) (m + c : ℕ)) :=
    fun t₁ ↦ ⟨c, le_rfl, hrep c t₁⟩
  have hrew : ∀ t₁, (rewindFromEndWork dst).HaltsWith inp t₁
      (setWorkTape ts dst (partTap (m + c)) (m + c : ℕ)) (2 * (m + c) + 4)
      (setWorkTape ts dst (partTap (m + c)) 0) := by
    intro t₁
    have hr := haltsWith_rewindFromEndWork dst inp t₁ (m + c)
      (setWorkTape ts dst (partTap (m + c)) (m + c : ℕ))
      (fun j hj ↦ by
        simp only [workTapes_setWorkTape_self, partTap]
        split_ifs <;> first | decide | omega)
      (by simp [partTap]) (by simp)
    rw [setWorkTape_setWorkTape] at hr
    simpa [setWorkTape] using hr
  have hun' : IsUnaryTape (partTap (m + c)) (m + c) :=
    ⟨fun j hj ↦ by simp only [partTap]; split_ifs <;> first | rfl | omega,
     fun z hz ↦ by simp only [partTap]; split_ifs <;> first | rfl | omega⟩
  have hfin := haltsWith_seq_any h1' (fun t₁ ↦ haltsWith_seq_any (h2' t₁) hrew)
  exact ⟨partTap (m + c), hun', haltsWith_mono hfin (by omega)⟩

theorem haltsWith_appendUnaryFromWork {k : ℕ} {src dst : Fin k} (hne : src ≠ dst)
    (inp : ℕ → RATMSym) (t₀ m w : ℕ) (ts : RATMTapes k)
    (hnon : ∀ j : ℕ, j < w → ts.workTapes src j ≠ .blank)
    (hleft : ts.workTapes src (-1) = .blank)
    (hend : ts.workTapes src w = .blank) (hshd : ts.workHeads src = 0)
    (hun : IsUnaryTape (ts.workTapes dst) m) (hdhd : ts.workHeads dst = 0) :
    ∃ f_d, IsUnaryTape f_d (m + w) ∧
      (appendUnaryFromWork src dst).HaltsWith inp t₀ ts (4 * m + 6 * w + 10)
        (setWorkTape (setWorkTape ts dst f_d 0) src (ts.workTapes src) 0) := by
  have h1 := haltsWith_scanRightBlank dst inp m ts
    (fun j hj ↦ by rw [hun.1 j hj]; decide) (hun.2 m (Or.inr le_rfl)) m 0 t₀ (zero_add m)
  simp only [Nat.cast_zero] at h1
  rw [setWorkTape_self ts dst _ rfl _ hdhd.symm] at h1
  let partDst : ℕ → ℤ → RATMSym := fun r z ↦
    if 0 ≤ z ∧ z < ((m + r : ℕ) : ℤ) then .one else .blank
  have hpartm : partDst 0 = ts.workTapes dst := by
    funext z; dsimp only [partDst, Nat.add_zero]
    split_ifs with hz
    · have : z = ((z.toNat : ℕ) : ℤ) := by omega
      rw [this]; exact (hun.1 z.toNat (by omega)).symm
    · exact (hun.2 z (by omega)).symm
  have hw2 : ∀ t₁, (whileLoop (fun _ ws _ ↦ decide (ws src ≠ .blank))
      (workAct2 src dst (fun _ s _ ↦ ((s, .right), (.one, .right))))).HaltsWith inp t₁
      (setWorkTape ts dst (ts.workTapes dst) m) (2 * w + 1)
      (setWorkTape (setWorkTape ts dst (partDst w) (m + w : ℕ)) src (ts.workTapes src) w) := by
    intro t₁
    have h2 := haltsWith_while_budget
      (cond := fun _ ws _ ↦ decide (ws src ≠ .blank))
      (body := workAct2 src dst (fun _ s _ ↦ ((s, .right), (.one, .right))))
      (inp := inp)
      (inv := fun rem bud _ ts1 ↦
        ts1 = setWorkTape (setWorkTape ts dst (partDst (w - rem)) (m + (w - rem) : ℕ))
          src (ts.workTapes src) (w - rem : ℕ) ∧ rem ≤ w ∧ 2 * rem ≤ bud)
      (post := fun ts1 ↦
        ts1 = setWorkTape (setWorkTape ts dst (partDst w) (m + w : ℕ)) src (ts.workTapes src) w)
      (hdone := fun bud _ ts1 ⟨hts1, _, _⟩ ↦ by
        subst hts1
        exact ⟨by simp [hend], by simp⟩)
      (hstep := fun rem bud t ts1 ⟨hts1, hrem, hbud⟩ ↦ by
        subst hts1
        set r := w - (rem + 1)
        have hrw : r < w := by omega
        have hrs : r + 1 = w - rem := by omega
        have hcond : decide ((setWorkTape (setWorkTape ts dst (partDst r) (m + r : ℕ))
            src (ts.workTapes src) r).workTapes src
            ((setWorkTape (setWorkTape ts dst (partDst r) (m + r : ℕ))
            src (ts.workTapes src) r).workHeads src) ≠ .blank) = true := by
          simp [hnon r hrw]
        have hbody : (workAct2 src dst (fun _ s _ ↦ ((s, .right), (.one, .right)))).HaltsAt
            inp (t + 1) (setWorkTape (setWorkTape ts dst (partDst r) (m + r : ℕ))
              src (ts.workTapes src) r) 1
            (setWorkTape (setWorkTape ts dst (partDst (r + 1)) (m + (r + 1) : ℕ))
              src (ts.workTapes src) (r + 1 : ℕ)) := by
          have hact := haltsAt_workAct2 hne
            (fun _ s _ ↦ ((s, .right), (.one, .right))) inp (t + 1)
            (setWorkTape (setWorkTape ts dst (partDst r) (m + r : ℕ)) src (ts.workTapes src) r)
          dsimp only at hact
          convert hact using 1
          refine RATMTapes.ext ?_ ?_ rfl rfl
          · funext l z
            by_cases hls : l = src
            · subst hls; simp [hne]
            · by_cases hld : l = dst
              · subst hld
                simp only [workTapes_setWorkTape_ne hne.symm, workTapes_setWorkTape_self,
                  workHeads_setWorkTape_ne hne.symm, workHeads_setWorkTape_self, partDst]
                by_cases hzr : z = ((m + r : ℕ) : ℤ)
                · subst hzr; simp; omega
                · rw [Function.update_of_ne (by simpa using hzr)]
                  split_ifs <;> first | rfl | omega
              · simp [hls, hld]
          · funext l
            by_cases hls : l = src
            · subst hls; simp [hne, TapeMove.delta]
            · by_cases hld : l = dst
              · subst hld; simp [hne.symm, TapeMove.delta]; omega
              · simp [hls, hld]
        refine ⟨hcond, 1, _, bud - 2, by omega, hbody, ?_⟩
        rw [← hrs]
        exact ⟨rfl, by omega, by omega⟩)
      w (2 * w) t₁ (setWorkTape ts dst (ts.workTapes dst) m) (by
        refine ⟨?_, le_rfl, le_rfl⟩
        simp only [Nat.sub_self, Nat.add_zero, Nat.cast_zero, hpartm]
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hls : l = src
          · subst hls; simp [hne]
          · by_cases hld : l = dst
            · subst hld; simp [hne.symm]
            · simp [hls, hld]
        · funext l
          by_cases hls : l = src
          · subst hls; simp [hne, hshd]
          · by_cases hld : l = dst
            · subst hld; simp [hne.symm]
            · simp [hls, hld])
    rcases h2 with ⟨ts1, rfl, hhw⟩
    exact hhw
  have h1' : (whileLoop (fun _ ws _ ↦ decide (ws dst ≠ .blank)) (workMoveRight dst)).HaltsWith
      inp t₀ ts (2 * m + 1) (setWorkTape ts dst (ts.workTapes dst) m) :=
    ⟨2 * m + 1, le_rfl, h1⟩
  have hrewS : ∀ t₁, (rewindFromEndWork src).HaltsWith inp t₁
      (setWorkTape (setWorkTape ts dst (partDst w) (m + w : ℕ)) src (ts.workTapes src) w)
      (2 * w + 4)
      (setWorkTape (setWorkTape ts dst (partDst w) (m + w : ℕ)) src (ts.workTapes src) 0) := by
    intro t₁
    have hr := haltsWith_rewindFromEndWork src inp t₁ w
      (setWorkTape (setWorkTape ts dst (partDst w) (m + w : ℕ)) src (ts.workTapes src) w)
      (fun j hj ↦ by simp [hnon j hj]) (by simp [hleft]) (by simp)
    rw [setWorkTape_setWorkTape] at hr
    simpa [setWorkTape] using hr
  have hrewD : ∀ t₁, (rewindFromEndWork dst).HaltsWith inp t₁
      (setWorkTape (setWorkTape ts dst (partDst w) (m + w : ℕ)) src (ts.workTapes src) 0)
      (2 * (m + w) + 4)
      (setWorkTape (setWorkTape ts dst (partDst w) 0) src (ts.workTapes src) 0) := by
    intro t₁
    have hr := haltsWith_rewindFromEndWork dst inp t₁ (m + w)
      (setWorkTape (setWorkTape ts dst (partDst w) (m + w : ℕ)) src (ts.workTapes src) 0)
      (fun j hj ↦ by
        simp only [workTapes_setWorkTape_ne hne.symm, workTapes_setWorkTape_self, partDst]
        split_ifs <;> first | decide | omega)
      (by simp [hne.symm, partDst]) (by simp [hne.symm])
    convert hr using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z
      by_cases hls : l = src
      · subst hls; simp [hne]
      · by_cases hld : l = dst
        · subst hld; simp [hne.symm]
        · simp [hls, hld]
    · funext l
      by_cases hls : l = src
      · subst hls; simp [hne]
      · by_cases hld : l = dst
        · subst hld; simp [hne.symm]
        · simp [hls, hld]
  have hun' : IsUnaryTape (partDst w) (m + w) :=
    ⟨fun j hj ↦ by simp only [partDst]; split_ifs <;> first | rfl | omega,
     fun z hz ↦ by simp only [partDst]; split_ifs <;> first | rfl | omega⟩
  have hfin := haltsWith_seq_any h1' (fun t₁ ↦ haltsWith_seq_any (hw2 t₁)
    (fun t₂ ↦ haltsWith_seq_any (hrewS t₂) hrewD))
  exact ⟨partDst w, hun', haltsWith_mono hfin (by omega)⟩

theorem haltsWith_clearWork {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym) (t₀ w : ℕ)
    (ts : RATMTapes k) (hnon : ∀ j : ℕ, j < w → ts.workTapes i j ≠ .blank)
    (hout : ∀ z : ℤ, z < 0 ∨ (w : ℤ) ≤ z → ts.workTapes i z = .blank)
    (hwhd : ts.workHeads i = 0) :
    ∃ f', IsBlankTape f' ∧
      (clearWork i).HaltsWith inp t₀ ts (4 * w + 5) (setWorkTape ts i f' 0) := by
  have h1 := haltsWith_scanRightBlank i inp w ts hnon (hout w (Or.inr le_rfl)) w 0 t₀ (zero_add w)
  simp only [Nat.cast_zero] at h1
  rw [setWorkTape_self ts i _ rfl _ hwhd.symm] at h1
  have h1' : (whileLoop (fun _ ws _ ↦ decide (ws i ≠ .blank)) (workMoveRight i)).HaltsWith
      inp t₀ ts (2 * w + 1) (setWorkTape ts i (ts.workTapes i) w) := ⟨2 * w + 1, le_rfl, h1⟩
  have h2' : ∀ t₁, (workMoveLeft i).HaltsWith inp t₁
      (setWorkTape ts i (ts.workTapes i) w) 1
      (setWorkTape ts i (ts.workTapes i) ((w : ℤ) - 1)) := by
    intro t₁
    have hact := haltsAt_workAct i (fun _ sym ↦ (sym, .left)) inp t₁
      (setWorkTape ts i (ts.workTapes i) w)
    dsimp only [workMoveLeft]; dsimp only at hact
    refine ⟨1, le_rfl, ?_⟩
    convert hact using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = i <;> simp [setWorkTape]
    · funext l; by_cases hl : l = i
      · subst hl; simp [TapeMove.delta]; omega
      · simp [hl]
  let partClr : ℕ → ℤ → RATMSym := fun r z ↦
    if (r : ℤ) ≤ z then .blank else ts.workTapes i z
  have h3' : ∀ t₁, (whileLoop (fun _ ws _ ↦ decide (ws i ≠ .blank))
      (workWrite i .blank .left)).HaltsWith inp t₁
      (setWorkTape ts i (ts.workTapes i) ((w : ℤ) - 1)) (2 * w + 1)
      (setWorkTape ts i (fun _ ↦ .blank) (-1)) := by
    intro t₁
    have h3 := haltsWith_while_budget
      (cond := fun _ ws _ ↦ decide (ws i ≠ .blank)) (body := workWrite i .blank .left) (inp := inp)
      (inv := fun rem bud _ ts1 ↦
        ts1 = setWorkTape ts i (partClr rem) ((rem : ℤ) - 1) ∧ rem ≤ w ∧ 2 * rem ≤ bud)
      (post := fun ts1 ↦ ts1 = setWorkTape ts i (fun _ ↦ .blank) (-1))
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
          · have hge : ((0 : ℕ) : ℤ) ≤ z := by omega
            simp only [partClr, hge, ↓reduceIte]
        exact ⟨by simp [hbl], by simp [hpeq]⟩)
      (hstep := fun m bud t ts1 ⟨hts1, hm, hbud⟩ ↦ by
        subst hts1
        have hm_lt : m < w := by omega
        have hcell : partClr (m + 1) m = ts.workTapes i m := by
          have hnot : ¬((m + 1 : ℕ) : ℤ) ≤ (m : ℤ) := by omega
          simp only [partClr, hnot, ↓reduceIte]
        have hcond : decide ((setWorkTape ts i (partClr (m + 1))
            (((m + 1 : ℕ) : ℤ) - 1)).workTapes i
            ((setWorkTape ts i (partClr (m + 1)) (((m + 1 : ℕ) : ℤ) - 1)).workHeads i) ≠ .blank) =
            true := by
          simp [hcell, hnon m hm_lt]
        have hbody : (workWrite i .blank .left).HaltsAt inp (t + 1)
            (setWorkTape ts i (partClr (m + 1)) (((m + 1 : ℕ) : ℤ) - 1)) 1
            (setWorkTape ts i (partClr m) ((m : ℤ) - 1)) := by
          have hact := haltsAt_workAct i (fun _ _ ↦ (.blank, .left)) inp (t + 1)
            (setWorkTape ts i (partClr (m + 1)) (((m + 1 : ℕ) : ℤ) - 1))
          dsimp only [workWrite]; dsimp only at hact
          convert hact using 1
          refine RATMTapes.ext ?_ ?_ rfl rfl
          · funext l z
            by_cases hl : l = i
            · subst hl
              have hidx : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
              simp only [workTapes_setWorkTape_self, workHeads_setWorkTape_self, hidx, partClr]
              by_cases hzm : z = (m : ℤ)
              · subst hzm; simp
              · rw [Function.update_of_ne hzm]
                split_ifs with h1 h2 <;> first | rfl | omega
            · simp [hl]
          · funext l
            by_cases hl : l = i
            · subst hl; simp [TapeMove.delta]; omega
            · simp [hl]
        refine ⟨hcond, 1, _, bud - 2, by omega, hbody, rfl, by omega, by omega⟩)
      w (2 * w) t₁ (setWorkTape ts i (ts.workTapes i) ((w : ℤ) - 1)) (by
        have hpartw : partClr w = ts.workTapes i := by
          funext z
          simp only [partClr]
          split_ifs with hz
          · exact (hout z (Or.inr hz)).symm
          · rfl
        rw [hpartw]
        exact ⟨rfl, le_rfl, le_rfl⟩)
    rcases h3 with ⟨ts1, rfl, hw3⟩
    exact hw3
  have h4' : ∀ t₁, (workMoveRight i).HaltsWith inp t₁
      (setWorkTape ts i (fun _ ↦ .blank) (-1)) 1
      (setWorkTape ts i (fun _ ↦ .blank) 0) := by
    intro t₁
    have hact := haltsAt_workAct i (fun _ sym ↦ (sym, .right)) inp t₁
      (setWorkTape ts i (fun _ ↦ .blank) (-1))
    dsimp only [workMoveRight]; dsimp only at hact
    refine ⟨1, le_rfl, ?_⟩
    convert hact using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = i <;> simp [setWorkTape]
    · funext l; by_cases hl : l = i <;> simp [hl, TapeMove.delta]
  have hfin := haltsWith_seq_any h1' (fun t₁ ↦ haltsWith_seq_any (h2' t₁)
    (fun t₂ ↦ haltsWith_seq_any (h3' t₂) h4'))
  exact ⟨fun _ ↦ .blank, fun _ ↦ rfl, haltsWith_mono hfin (by omega)⟩

/-! ### Amortized Input-Slice Reader (`copyInpSlice`) -/

/-- Copy `L` consecutive symbols from `inp (x₀ .. x₀ + L - 1)` onto blank work tape `dst`, where
`ctr` holds `1^L` (`IsUnaryTape`) and `idxTape` initially holds `x₀` (`IsBinTape`, `idxHead = 0`).
Runs in amortized `O(L + binLen (x₀ + L))` steps. -/
@[expose] def copyInpSlice {k : ℕ} (ctr dst : Fin k) : TMBlock k :=
  seq
    (whileLoop (fun _ ws _ ↦ decide (ws ctr ≠ .blank))
      (seq (workAct2 ctr dst (fun inpSym c _ ↦ ((c, .right), (inpSym, .right))))
        (idxIncAndRewind k)))
    (seq (rewindFromEndWork ctr) (rewindFromEndWork dst))

private theorem two_pow_le_of_trailingOnes {f : ℤ → RATMSym} {w x : ℕ} (hf : IsBinTape f w x) :
    ∀ s ≤ trailingOnes f (w + 1) 0, 2 ^ s ≤ x + 1 := by
  intro s hs
  exact Nat.le_of_dvd (Nat.succ_pos x) (two_pow_dvd_succ_of_trailingOnes hf s hs)

theorem haltsWith_copyInpSlice {k : ℕ} {ctr dst : Fin k} (hne : ctr ≠ dst)
    (inp : ℕ → RATMSym) (t₀ L w₀ x₀ : ℕ) (ts : RATMTapes k)
    (hctr : IsUnaryTape (ts.workTapes ctr) L) (hchd : ts.workHeads ctr = 0)
    (hdblank : IsBlankTape (ts.workTapes dst)) (hdhd : ts.workHeads dst = 0)
    (hidx : IsBinTape ts.idxTape w₀ x₀) (hihd : ts.idxHead = 0)
    (hinp : ∀ j < L, inp (x₀ + j) ≠ .blank)
    (ht0 : max w₀ (binLen (x₀ + L)) ≤ t₀) :
    ∃ f_idx' w_idx' f_d,
      IsBinTape f_idx' w_idx' (x₀ + L) ∧
      w_idx' ≤ max w₀ (binLen (x₀ + L)) ∧
      (∀ j : ℕ, j < L → f_d j = inp (x₀ + j)) ∧
      (∀ z : ℤ, z < 0 ∨ (L : ℤ) ≤ z → f_d z = .blank) ∧
      (copyInpSlice ctr dst).HaltsWith inp t₀ ts
        (17 * L + 4 * max w₀ (binLen (x₀ + L)) + 15)
        (setIdxTape (setWorkTape (setWorkTape ts dst f_d 0) ctr (ts.workTapes ctr) 0)
          f_idx' 0) := by
  let B := max w₀ (binLen (x₀ + L))
  let partDst : ℕ → ℤ → RATMSym := fun r z ↦
    if 0 ≤ z ∧ z < (r : ℤ) then inp (x₀ + z.toNat) else .blank
  have hloop := haltsWith_while_budget
    (cond := fun _ ws _ ↦ decide (ws ctr ≠ .blank))
    (body := seq (workAct2 ctr dst (fun inpSym c _ ↦ ((c, .right), (inpSym, .right))))
      (idxIncAndRewind k))
    (inp := inp)
    (inv := fun rem bud t ts1 ↦
      ∃ (f_i : ℤ → RATMSym) (w_i : ℕ) (s_seq : ℕ → ℕ),
        rem ≤ L ∧
        w_i ≤ B ∧
        t₀ ≤ t ∧
        IsBinTape f_i w_i (x₀ + (L - rem)) ∧
        ts1 = setIdxTape (setWorkTape (setWorkTape ts dst (partDst (L - rem)) (L - rem : ℕ))
          ctr (ts.workTapes ctr) (L - rem : ℕ)) f_i 0 ∧
        (∀ j < L - rem, s_seq j ≤ B ∧ ∀ u ≤ s_seq j, 2 ^ u ∣ (x₀ + 1 + j)) ∧
        9 * rem + 4 * (L + B - ∑ j ∈ Finset.range (L - rem), s_seq j) ≤ bud)
    (post := fun ts1 ↦
      ∃ f_i w_i,
        w_i ≤ B ∧
        IsBinTape f_i w_i (x₀ + L) ∧
        ts1 = setIdxTape (setWorkTape (setWorkTape ts dst (partDst L) L)
          ctr (ts.workTapes ctr) L) f_i 0)
    (hdone := fun bud t ts1 ⟨f_i, w_i, s_seq, _, hwi, _, hbin, hts1, _, _⟩ ↦ by
      subst hts1
      have hcond : decide ((setIdxTape (setWorkTape (setWorkTape ts dst (partDst (L - 0))
          (L - 0 : ℕ)) ctr (ts.workTapes ctr) (L - 0 : ℕ)) f_i 0).workTapes ctr
          ((setIdxTape (setWorkTape (setWorkTape ts dst (partDst (L - 0))
          (L - 0 : ℕ)) ctr (ts.workTapes ctr) (L - 0 : ℕ)) f_i 0).workHeads ctr) ≠ .blank) =
          false := by
        simp [hctr.2 L (Or.inr le_rfl)]
      refine ⟨hcond, f_i, w_i, hwi, ?_, ?_⟩
      · simpa using hbin
      · simp)
    (hstep := fun rem bud t ts1 ⟨f_i, w_i, s_seq, hrem, hwi, ht, hbin, hts1, hsseq, hbud⟩ ↦ by
      subst hts1
      set r := L - (rem + 1)
      have hrL : r < L := by omega
      have hrs : r + 1 = L - rem := by omega
      have hcond : decide ((setIdxTape (setWorkTape (setWorkTape ts dst (partDst r) r)
          ctr (ts.workTapes ctr) r) f_i 0).workTapes ctr
          ((setIdxTape (setWorkTape (setWorkTape ts dst (partDst r) r)
          ctr (ts.workTapes ctr) r) f_i 0).workHeads ctr) ≠ .blank) = true := by
        simp [hctr.1 r hrL]
      have haddr : readIdxAddr (t + 1 + 1) f_i = x₀ + r := by
        refine readIdxAddr_of_isBinTape hbin ?_
        have hB_t0 : B ≤ t₀ := ht0
        omega
      let tsA := setIdxTape (setWorkTape (setWorkTape ts dst (partDst r) r)
        ctr (ts.workTapes ctr) r) f_i 0
      let tsB := setIdxTape (setWorkTape (setWorkTape ts dst (partDst (r + 1)) (r + 1 : ℕ))
        ctr (ts.workTapes ctr) (r + 1 : ℕ)) f_i 0
      have hact : (workAct2 ctr dst (fun inpSym c _ ↦ ((c, .right), (inpSym, .right)))).HaltsAt
          inp (t + 1) tsA 1 tsB := by
        have ha := haltsAt_workAct2 hne
          (fun inpSym c _ ↦ ((c, .right), (inpSym, .right))) inp (t + 1) tsA
        dsimp only at ha
        convert ha using 1
        have haddr' : readIdxAddr (t + 1 + 1) tsA.idxTape = x₀ + r := haddr
        rw [haddr']
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hlc : l = ctr
          · subst hlc
            simp only [tsA, tsB, workTapes_setIdxTape, workHeads_setIdxTape,
              workTapes_setWorkTape_ne hne, workTapes_setWorkTape_self, workHeads_setWorkTape_self]
            by_cases hzr : z = (r : ℤ)
            · subst hzr; simp
            · rw [Function.update_of_ne hzr]
          · by_cases hld : l = dst
            · subst hld
              simp only [tsA, tsB, workTapes_setIdxTape, workHeads_setIdxTape,
                workTapes_setWorkTape_ne hne.symm, workHeads_setWorkTape_ne hne.symm,
                workTapes_setWorkTape_self, workHeads_setWorkTape_self, partDst]
              by_cases hzr : z = (r : ℤ)
              · subst hzr; simp
              · rw [Function.update_of_ne (by simpa using hzr)]
                split_ifs <;> first | rfl | omega
            · simp [tsA, tsB, hlc, hld]
        · funext l
          by_cases hlc : l = ctr
          · subst hlc; simp [tsA, tsB, hne, TapeMove.delta]
          · by_cases hld : l = dst
            · subst hld; simp [tsA, tsB, hne.symm, TapeMove.delta]
            · simp [tsA, tsB, hlc, hld]
      obtain ⟨w', f_i', hw', hbin', hs_le, hdvd', hinc⟩ :=
        haltsWith_idxIncAndRewind inp (t + 1 + 1) w_i (x₀ + r) tsB hbin (by simp [tsB, setIdxTape])
      rcases hinc with ⟨s2, hs2, hainc⟩
      have htsB_idx : tsB.idxTape = f_i := rfl
      simp only [htsB_idx] at hw' hdvd' hs_le hs2
      set s := trailingOnes f_i (w_i + 1) 0
      have hs_pow : 2 ^ s ≤ x₀ + r + 1 := by
        simpa [s] using two_pow_le_of_trailingOnes hbin s le_rfl
      have hlt_pow : x₀ + r + 1 < 2 ^ binLen (x₀ + L) := by
        have h1 := lt_two_pow_binLen (x₀ + L)
        omega
      have hs_lt_B : s < binLen (x₀ + L) := by
        by_contra hge
        have hnot : binLen (x₀ + L) ≤ s := Nat.le_of_not_lt hge
        have hpow_le : 2 ^ binLen (x₀ + L) ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hnot
        omega
      have hw'_le : w' ≤ B := by
        rw [hw']; exact max_le hwi (by omega)
      let s_seq' := Function.update s_seq r s
      have hsseq' : ∀ j < r + 1, s_seq' j ≤ B ∧ ∀ u ≤ s_seq' j, 2 ^ u ∣ (x₀ + 1 + j) := by
        intro j hj
        by_cases hjr : j = r
        · subst hjr
          simp only [s_seq', Function.update_self]
          refine ⟨by omega, fun u hu ↦ ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm r 1] using hdvd' u hu
        · have hjlt : j < r := by omega
          simp only [s_seq', Function.update_of_ne hjr]
          exact hsseq j hjlt
      have hsum_eq : ∑ j ∈ Finset.range (r + 1), s_seq' j =
          (∑ j ∈ Finset.range r, s_seq j) + s := by
        rw [Finset.sum_range_succ]
        have hcongr : ∑ j ∈ Finset.range r, s_seq' j = ∑ j ∈ Finset.range r, s_seq j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjr := Finset.mem_range.mp hj
          simp [s_seq', Function.update_of_ne (by omega : j ≠ r)]
        rw [hcongr]
        simp [s_seq']
      have hsum_le : ∑ j ∈ Finset.range (r + 1), s_seq' j ≤ (r + 1) + B :=
        sum_trailingOnes_le s_seq' (fun j hj ↦ (hsseq' j hj).1) (fun j hj ↦ (hsseq' j hj).2)
      have hle_LB : (∑ j ∈ Finset.range r, s_seq j) + s ≤ L + B := by omega
      have hseq_body : (seq (workAct2 ctr dst (fun inpSym c _ ↦ ((c, .right), (inpSym, .right))))
          (idxIncAndRewind k)).HaltsAt inp (t + 1) tsA (1 + s2) (setIdxTape tsB f_i' 0) :=
        haltsAt_seq hact (by simpa [tsB, setIdxTape] using hainc)
      refine ⟨hcond, 1 + s2, setIdxTape tsB f_i' 0, bud - (1 + (1 + s2)), ?_, hseq_body, ?_⟩
      · omega
      · refine ⟨f_i', w', s_seq', by omega, hw'_le, by omega, ?_, ?_, ?_, ?_⟩
        · simpa [← hrs, Nat.add_assoc] using hbin'
        · simp [tsB, setIdxTape, hrs]
        · simpa [hrs] using hsseq'
        · rw [← hrs, hsum_eq]; omega)
    L (13 * L + 4 * B) t₀ ts (by
      refine ⟨ts.idxTape, w₀, fun _ ↦ 0, le_rfl, le_max_left _ _, le_rfl, ?_, ?_, ?_, ?_⟩
      · simpa using hidx
      · simp only [Nat.sub_self, Nat.cast_zero]
        refine RATMTapes.ext ?_ ?_ rfl hihd
        · funext l z
          by_cases hlc : l = ctr
          · subst hlc; simp
          · by_cases hld : l = dst
            · subst hld; simp [hne.symm, partDst, hdblank z]
            · simp [hlc, hld]
        · funext l
          by_cases hlc : l = ctr
          · subst hlc; simp [hchd]
          · by_cases hld : l = dst
            · subst hld; simp [hne.symm, hdhd]
            · simp [hlc, hld]
      · intro j hj; simp at hj
      · simp; omega)
  rcases hloop with ⟨ts1, ⟨f_i, w_i, hwi, hbin', rfl⟩, hwloop⟩
  let f_d := partDst L
  have hrewC : ∀ t₁, (rewindFromEndWork ctr).HaltsWith inp t₁
      (setIdxTape (setWorkTape (setWorkTape ts dst f_d L) ctr (ts.workTapes ctr) L) f_i 0)
      (2 * L + 4)
      (setIdxTape (setWorkTape (setWorkTape ts dst f_d L) ctr (ts.workTapes ctr) 0) f_i 0) := by
    intro t₁
    have hr := haltsWith_rewindFromEndWork ctr inp t₁ L
      (setIdxTape (setWorkTape (setWorkTape ts dst f_d L) ctr (ts.workTapes ctr) L) f_i 0)
      (fun j hj ↦ by simp [hctr.1 j hj])
      (by simp [hctr.2 (-1) (Or.inl (by omega))]) (by simp)
    convert hr using 1
    simp [setIdxTape, setWorkTape]
  have hrewD : ∀ t₁, (rewindFromEndWork dst).HaltsWith inp t₁
      (setIdxTape (setWorkTape (setWorkTape ts dst f_d L) ctr (ts.workTapes ctr) 0) f_i 0)
      (2 * L + 4)
      (setIdxTape (setWorkTape (setWorkTape ts dst f_d 0) ctr (ts.workTapes ctr) 0) f_i 0) := by
    intro t₁
    have hr := haltsWith_rewindFromEndWork dst inp t₁ L
      (setIdxTape (setWorkTape (setWorkTape ts dst f_d L) ctr (ts.workTapes ctr) 0) f_i 0)
      (fun j hj ↦ by
        simp only [workTapes_setIdxTape, workTapes_setWorkTape_ne hne.symm,
          workTapes_setWorkTape_self, f_d, partDst]
        split_ifs
        · simpa using hinp j hj
        · omega)
      (by simp [hne.symm, f_d, partDst]) (by simp [hne.symm])
    convert hr using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z
      by_cases hlc : l = ctr
      · subst hlc; simp [hne]
      · by_cases hld : l = dst
        · subst hld; simp [hne.symm]
        · simp [hlc, hld]
    · funext l
      by_cases hlc : l = ctr
      · subst hlc; simp [hne]
      · by_cases hld : l = dst
        · subst hld; simp [hne.symm]
        · simp [hlc, hld]
  have hfd_in : ∀ j : ℕ, j < L → f_d j = inp (x₀ + j) := fun j hj ↦ by
    have hlt : 0 ≤ (j : ℤ) ∧ (j : ℤ) < (L : ℤ) := by omega
    simp [f_d, partDst, hlt]
  have hfd_out : ∀ z : ℤ, z < 0 ∨ (L : ℤ) ≤ z → f_d z = .blank := fun z hz ↦ by
    have hno : ¬(0 ≤ z ∧ z < (L : ℤ)) := by omega
    simp [f_d, partDst, hno]
  have hfin := haltsWith_seq_any hwloop (fun t₁ ↦ haltsWith_seq_any (hrewC t₁) hrewD)
  exact ⟨f_i, w_i, f_d, hbin', hwi, hfd_in, hfd_out, haltsWith_mono hfin (by omega)⟩

end TMBlock

end Papers.lipics_mfcs_2024_10


