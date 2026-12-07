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

public import «Papers».lipics_mfcs_2024_10.Basic
public import «Papers».lipics_mfcs_2024_10.DlogtimeTM

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Logarithmic-Time Binary Search (`binSearch1n`)

Implements and verifies `binSearch1n`, which recovers `n` in LSB-first binary on the index tape
from any input oracle `inp` satisfying `inp j = .one ↔ j < n` (such as `1^n # ...`) in
`≤ 12 * binLen n + 15` steps while leaving all `k` work tapes untouched.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

namespace TMBlock

/-- Phase 1 of `binSearchPrefix`: starting with `2^0` (`1` at cell `0`), doubles `2^j → 2^{j+1}`
while `pred (inp (2^j)) = true`. -/
@[expose] def binSearchPhase1 (pred : RATMSym → Bool) (k : ℕ) : TMBlock k :=
  whileLoop (fun inpSym _ _ ↦ pred inpSym)
    (seq (idxAct .zero .right) (idxAct .one .stay))

/-- Phase 2 of `binSearchPrefix`: walks left from `m - 1` down to `0` (`-1` hits `.blank`), trying
to set each bit to `1` while keeping `pred (inp addr) = true`. -/
@[expose] def binSearchPhase2 (pred : RATMSym → Bool) (k : ℕ) : TMBlock k :=
  whileLoop (fun _ _ ix ↦ decide (ix ≠ .blank))
    (seq (idxAct .one .stay)
      (ifElse (fun inpSym _ _ ↦ pred inpSym)
        (idxAct .one .left)
        (idxAct .zero .left)))

/-- Ripple-add `1` on the LSB-first index tape starting from `idxHead = 0`. -/
@[expose] def idxIncBlock (k : ℕ) : TMBlock k :=
  seq (whileLoop (fun _ _ ix ↦ decide (ix = .one)) (idxAct .zero .right))
    (idxAct .one .stay)

/-- Rewind `idxHead` leftwards to cell `0` assuming cell `-1` is `.blank` and cells `0..hd` are
non-`.blank`. -/
@[expose] def rewindIdx (k : ℕ) : TMBlock k :=
  seq (whileLoop (fun _ _ ix ↦ decide (ix ≠ .blank)) (idxMoveLeft k)) (idxMoveRight k)

/-- Recover `n` in binary on the LSB-first index tape from any input `inp` satisfying
`∀ j, pred (inp j) = true ↔ j < n`, leaving all `k` work tapes untouched and `idxHead` at `0`. -/
@[expose] def binSearchPrefix (pred : RATMSym → Bool) (k : ℕ) : TMBlock k :=
  ifElse (fun inpSym _ _ ↦ pred inpSym)
    (seq (idxAct .one .stay)
      (seq (binSearchPhase1 pred k)
        (seq (idxAct .blank .left)
          (seq (binSearchPhase2 pred k)
            (seq (idxMoveRight k)
              (seq (idxIncBlock k) (rewindIdx k)))))))
    (noop k)

/-- Recover `n` on `1^n # ...` inputs (`inp j = .one ↔ j < n`). -/
@[expose] def binSearch1n (k : ℕ) : TMBlock k :=
  binSearchPrefix (fun s ↦ decide (s = .one)) k

/-- Recover total non-blank input length `N` (`inp j ≠ .blank ↔ j < N`). -/
@[expose] def binSearchLen (k : ℕ) : TMBlock k :=
  binSearchPrefix (fun s ↦ decide (s ≠ .blank)) k

private def mkIdxTapes {k : ℕ} (base : RATMTapes k) (f : ℤ → RATMSym) (hd : ℤ) : RATMTapes k :=
  { workTapes := base.workTapes
    workHeads := base.workHeads
    idxTape := f
    idxHead := hd }

private theorem idxLenAux_exact {t : ℤ → RATMSym} :
    ∀ k j : ℕ, (∀ i : ℕ, j ≤ i → i < j + k → t i = .zero ∨ t i = .one) →
      t (j + k : ℕ) = .blank → idxLenAux t (k + 1) j = k := by
  intro k
  induction k with
  | zero =>
    intro j _ hb
    have hb' : t j = .blank := by simpa using hb
    simp [idxLenAux, hb']
  | succ k ih =>
    intro j h01 hb
    have hjk : t j = .zero ∨ t j = .one := h01 j le_rfl (by omega)
    have hrec : idxLenAux t (k + 1) (j + 1) = k := by
      apply ih (j + 1) (fun i hi1 hi2 ↦ h01 i (by omega) (by omega))
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hb
    conv_lhs => unfold idxLenAux
    rcases hjk with hj | hj <;> rw [hj] <;> dsimp only <;> rw [hrec] <;> omega

private theorem readIdxAddr_two_pow {t : ℤ → RATMSym} {m b : ℕ}
    (hm : m < b) (h0 : ∀ i : ℕ, i < m → t i = .zero) (h1 : t m = .one)
    (hb : t (m + 1 : ℕ) = .blank) :
    readIdxAddr b t = 2 ^ m := by
  have hcongr : readIdxAddr b t = readIdxAddr (m + 2) t := by
    rw [readIdxAddr_eq_of_blank (b₁ := m + 1) (b₂ := b) (by omega) (by simpa using hb)]
    rw [readIdxAddr_eq_of_blank (b₁ := m + 1) (b₂ := m + 2) (by omega) (by simpa using hb)]
  rw [hcongr]
  have h01 : ∀ i : ℕ, 0 ≤ i → i < 0 + (m + 1) → t i = .zero ∨ t i = .one := by
    intro i _ hi
    by_cases him : i < m
    · left; exact h0 i him
    · right; rw [show i = m by omega]; exact h1
  have hl : idxLenAux t (m + 1 + 1) 0 = m + 1 :=
    idxLenAux_exact (m + 1) 0 h01 (by simpa using hb)
  dsimp only [readIdxAddr]
  rw [hl, Finset.sum_range_succ]
  have hzero : ∑ x ∈ Finset.range m, (if t ↑x = .one then 1 else 0) * 2 ^ x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_range] at hx
    rw [h0 x hx]
    simp
  rw [hzero, zero_add, h1]
  simp

private def bitSliceVal (f : ℤ → RATMSym) (j m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, if j ≤ i then (if f i = .one then 1 else 0) * 2 ^ i else 0

private theorem bitSliceVal_congr {f₁ f₂ : ℤ → RATMSym} {j m : ℕ}
    (h : ∀ i : ℕ, j ≤ i → i < m → f₁ i = f₂ i) :
    bitSliceVal f₁ j m = bitSliceVal f₂ j m := by
  dsimp only [bitSliceVal]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  by_cases hji : j ≤ i
  · simp [hji, h i hji hi]
  · simp [hji]

private theorem bitSliceVal_ge {f : ℤ → RATMSym} {j m : ℕ} (h : m ≤ j) :
    bitSliceVal f j m = 0 := by
  dsimp only [bitSliceVal]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hnot : ¬(j ≤ i) := by omega
  simp [hnot]

private theorem bitSliceVal_succ {f : ℤ → RATMSym} {r m : ℕ} (hrm : r < m) :
    bitSliceVal f r m = (if f r = .one then 1 else 0) * 2 ^ r + bitSliceVal f (r + 1) m := by
  dsimp only [bitSliceVal]
  have hsplit : ∀ i ∈ Finset.range m,
      (if r ≤ i then (if f i = .one then 1 else 0) * 2 ^ i else 0) =
      (if i = r then (if f r = .one then 1 else 0) * 2 ^ r else 0) +
      (if r + 1 ≤ i then (if f i = .one then 1 else 0) * 2 ^ i else 0) := by
    intro i _
    by_cases hir : i = r
    · subst hir; simp
    · by_cases hge : r + 1 ≤ i
      · have hrle : r ≤ i := by omega
        simp [hir, hge, hrle]
      · have hnle : ¬(r ≤ i) := by omega
        simp [hir, hge, hnle]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq' (Finset.range m) r]
  simp [Finset.mem_range, hrm]

private theorem bitSliceVal_split {f : ℤ → RATMSym} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    bitSliceVal f a c = bitSliceVal f a b + bitSliceVal f b c := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; rw [bitSliceVal_ge le_rfl, zero_add]
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; rw [bitSliceVal_ge le_rfl, zero_add]
    · have hab' : a ≤ b := by omega
      have hbc' : b ≤ c := by omega
      have hltc : b < c := by omega
      have hsplit2 : bitSliceVal f a (b + 1) =
          bitSliceVal f a b + (if f b = .one then 1 else 0) * 2 ^ b := by
        dsimp only [bitSliceVal]
        rw [Finset.sum_range_succ]
        simp [hab']
      rw [ih hab' hbc', bitSliceVal_succ hltc, hsplit2]
      omega

private theorem bitSliceVal_zero_eq {f : ℤ → RATMSym} {r : ℕ}
    (h0 : ∀ i < r, f i = .zero) :
    bitSliceVal f 0 r = 0 := by
  dsimp only [bitSliceVal]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  simp [h0 i hi]

private theorem readIdxAddr_prefix {f : ℤ → RATMSym} {m b : ℕ}
    (hm : m ≤ b)
    (h01 : ∀ i < m, f i = .zero ∨ f i = .one)
    (hblank : f m = .blank) :
    readIdxAddr b f = bitSliceVal f 0 m := by
  have hcongr : readIdxAddr b f = readIdxAddr m f :=
    readIdxAddr_eq_of_blank (b₁ := m) (b₂ := b) hm (by simpa using hblank)
  rw [hcongr]
  have hlen : idxLenAux f (m + 1) 0 = m :=
    idxLenAux_exact m 0 (fun i _ hi ↦ h01 i (by simpa using hi)) (by simpa using hblank)
  have hlenm : idxLenAux f m 0 = m := by
    have heq : idxLenAux f (m + 1) 0 = idxLenAux f m 0 :=
      idxLenAux_ge_eq m (m + 1) 0 (by omega) (by simpa using hblank)
    omega
  dsimp only [readIdxAddr, bitSliceVal]
  rw [hlenm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private theorem binSearchPhase1_spec {k : ℕ} (pred : RATMSym → Bool) {inp : ℕ → RATMSym}
    {n : ℕ} (hinp : ∀ j, pred (inp j) = true ↔ j < n) (_hn : 1 ≤ n)
    (base : RATMTapes k) :
    ∀ d j t₀ (f : ℤ → RATMSym),
      binLen n - j = d →
      j ≤ binLen n →
      (∀ i : ℕ, i < j → f i = .zero) →
      f j = .one →
      (∀ z : ℤ, z < 0 ∨ (j : ℤ) < z → f z = .blank) →
      j + 1 ≤ t₀ + 1 →
      ∃ m f' steps,
        j ≤ m ∧ m ≤ binLen n ∧ n ≤ 2 ^ m ∧
        (∀ i : ℕ, i < m → f' i = .zero) ∧
        f' m = .one ∧
        (∀ z : ℤ, z < 0 ∨ (m : ℤ) < z → f' z = .blank) ∧
        m - j ≤ steps ∧ steps ≤ 3 * (m - j) + 1 ∧
        (binSearchPhase1 pred k).HaltsAt inp t₀ (mkIdxTapes base f j) steps
          (mkIdxTapes base f' m) := by
  intro d
  induction d with
  | zero =>
    intro j t₀ f hd hjle h0 h1 hblank ht
    have hj_eq : j = binLen n := by omega
    have hnot : ¬(2 ^ j < n) := by
      rw [hj_eq]; exact Nat.not_lt.mpr (Nat.le_of_lt (lt_two_pow_binLen n))
    have hfb : f (j + 1 : ℕ) = .blank := hblank ((j + 1 : ℕ) : ℤ) (Or.inr (by omega))
    have haddr : readIdxAddr (t₀ + 1) f = 2 ^ j :=
      readIdxAddr_two_pow (by omega) h0 h1 hfb
    have hcond : pred (inp (readIdxAddr (t₀ + 1) f)) = false := by
      rw [haddr, Bool.eq_false_iff, ne_eq, hinp]
      exact hnot
    refine ⟨j, f, 1, le_rfl, hjle, Nat.le_of_not_lt hnot, h0, h1, hblank, by omega, by omega, ?_⟩
    exact haltsAt_whileLoop_false hcond
  | succ d ih =>
    intro j t₀ f hd hjle h0 h1 hblank ht
    have hfb : f (j + 1 : ℕ) = .blank := hblank ((j + 1 : ℕ) : ℤ) (Or.inr (by omega))
    have haddr : readIdxAddr (t₀ + 1) f = 2 ^ j :=
      readIdxAddr_two_pow (by omega) h0 h1 hfb
    by_cases hlt : 2 ^ j < n
    · have hcond : pred (inp (readIdxAddr (t₀ + 1) f)) = true := by
        rw [haddr, hinp]; exact hlt
      let f₁ := Function.update f (j : ℤ) .zero
      let f₂ := Function.update f₁ ((j : ℤ) + 1) .one
      have hs1 : (idxAct .zero .right (k := k)).HaltsAt inp (t₀ + 1) (mkIdxTapes base f j) 1
          (mkIdxTapes base f₁ (j + 1)) := by
        simpa [mkIdxTapes, TapeMove.delta] using haltsAt_idxAct .zero .right inp (t₀ + 1)
          (mkIdxTapes base f j)
      have hs2 : (idxAct .one .stay (k := k)).HaltsAt inp (t₀ + 1 + 1)
          (mkIdxTapes base f₁ (j + 1)) 1 (mkIdxTapes base f₂ (j + 1)) := by
        simpa [mkIdxTapes, TapeMove.delta] using haltsAt_idxAct .one .stay inp (t₀ + 2)
          (mkIdxTapes base f₁ (j + 1))
      have hbody : (seq (idxAct .zero .right) (idxAct .one .stay (k := k))).HaltsAt
          inp (t₀ + 1) (mkIdxTapes base f j) 2 (mkIdxTapes base f₂ (j + 1)) :=
        haltsAt_seq hs1 hs2
      have h0' : ∀ i : ℕ, i < j + 1 → f₂ i = .zero := by
        intro i hi
        dsimp only [f₂, f₁]
        rw [Function.update_of_ne (by omega)]
        by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne (by omega)]; exact h0 i (by omega)
      have h1' : f₂ (j + 1) = .one := by
        dsimp only [f₂]; simp
      have hblank' : ∀ z : ℤ, z < 0 ∨ ((j + 1 : ℕ) : ℤ) < z → f₂ z = .blank := by
        intro z hz
        dsimp only [f₂, f₁]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hblank z (by omega)
      have hj1_le : j + 1 ≤ binLen n := by
        by_contra hcon
        have hge : binLen n ≤ j := by omega
        have hltp : n < 2 ^ j :=
          (lt_two_pow_binLen n).trans_le (Nat.pow_le_pow_right (by omega) hge)
        omega
      obtain ⟨m, f', steps, hjm, hmle, hpow, hf0, hf1, hfb', hst_lo, hst, hwh⟩ :=
        ih (j + 1) (t₀ + 1 + 2) f₂ (by omega) hj1_le h0' h1' hblank' (by omega)
      refine ⟨m, f', 1 + 2 + steps, by omega, hmle, hpow, hf0, hf1, hfb',
        by omega, by omega, ?_⟩
      exact haltsAt_whileLoop_step hcond hbody
        (by simpa only [binSearchPhase1, Nat.add_assoc, Nat.cast_add, Nat.cast_one] using hwh)
    · have hcond : pred (inp (readIdxAddr (t₀ + 1) f)) = false := by
        rw [haddr, Bool.eq_false_iff, ne_eq, hinp]; exact hlt
      refine ⟨j, f, 1, le_rfl, hjle, Nat.le_of_not_lt hlt, h0, h1, hblank, by omega, by omega, ?_⟩
      exact haltsAt_whileLoop_false hcond

private theorem binSearchPhase2_spec {k : ℕ} (pred : RATMSym → Bool) {inp : ℕ → RATMSym}
    {n m : ℕ} (hinp : ∀ j, pred (inp j) = true ↔ j < n)
    (base : RATMTapes k) :
    ∀ j t₀ (f : ℤ → RATMSym),
      j ≤ m →
      (∀ i : ℕ, i < j → f i = .zero) →
      (∀ i : ℕ, j ≤ i → i < m → f i = .zero ∨ f i = .one) →
      (∀ z : ℤ, z < 0 ∨ (m : ℤ) ≤ z → f z = .blank) →
      bitSliceVal f j m < n →
      n ≤ bitSliceVal f j m + 2 ^ j →
      m ≤ t₀ + 1 →
      ∃ f' steps,
        (∀ i : ℕ, i < m → f' i = .zero ∨ f' i = .one) ∧
        (∀ z : ℤ, z < 0 ∨ (m : ℤ) ≤ z → f' z = .blank) ∧
        bitSliceVal f' 0 m = n - 1 ∧
        steps ≤ 4 * j + 1 ∧
        (binSearchPhase2 pred k).HaltsAt inp t₀ (mkIdxTapes base f ((j : ℤ) + (-1))) steps
          (mkIdxTapes base f' (-1)) := by
  intro j
  induction j with
  | zero =>
    intro t₀ f _ _ h01 hblank hlt hle _
    have hfz : f (-1) = .blank := hblank (-1) (Or.inl (by omega))
    have hcond : decide (f ((0 : ℤ) + (-1)) ≠ .blank) = false := by
      have : (0 : ℤ) + (-1) = -1 := by omega
      rw [this, hfz]; simp
    have hcur : bitSliceVal f 0 m = n - 1 := by
      simp only [pow_zero] at hle; omega
    refine ⟨f, 1, fun i hi ↦ h01 i (Nat.zero_le _) hi, hblank, hcur, by omega, ?_⟩
    exact haltsAt_whileLoop_false (A := _) (k := k) (inp := inp)
      (t₀ := t₀) (ts := mkIdxTapes base f ((0 : ℤ) + (-1))) hcond
  | succ r ih =>
    intro t₀ f hr h0 h01 hblank hlt hle ht
    have hfr0 : f (r : ℤ) = .zero := h0 r (Nat.lt_succ_self r)
    have hidxhd : ((r + 1 : ℕ) : ℤ) + (-1) = (r : ℤ) := by omega
    have hcond : decide ((mkIdxTapes base f r).idxTape (mkIdxTapes base f r).idxHead ≠ .blank) =
        true := by
      simp [mkIdxTapes, hfr0]
    let f1 := Function.update f (r : ℤ) .one
    have hs1 : (idxAct .one .stay (k := k)).HaltsAt inp (t₀ + 1)
        (mkIdxTapes base f r) 1 (mkIdxTapes base f1 r) := by
      simpa [mkIdxTapes, TapeMove.delta] using haltsAt_idxAct .one .stay inp (t₀ + 1)
        (mkIdxTapes base f r)
    have hf1_01 : ∀ i < m, f1 i = .zero ∨ f1 i = .one := by
      intro i hi
      by_cases hil : i < r
      · left; dsimp only [f1]; rw [Function.update_of_ne (by omega)]; exact h0 i (by omega)
      · by_cases hir : i = r
        · right; subst hir; simp [f1]
        · dsimp only [f1]; rw [Function.update_of_ne (by omega)]; exact h01 i (by omega) hi
    have hf1_b : f1 (m : ℤ) = .blank := by
      dsimp only [f1]; rw [Function.update_of_ne (by omega)]; exact hblank m (Or.inr le_rfl)
    have haddr : readIdxAddr (t₀ + 1 + 1 + 1) f1 = bitSliceVal f (r + 1) m + 2 ^ r := by
      rw [readIdxAddr_prefix (by omega) hf1_01 hf1_b]
      rw [bitSliceVal_split (Nat.zero_le r) (by omega)]
      have hlow : bitSliceVal f1 0 r = 0 := bitSliceVal_zero_eq fun i hi ↦ by
        dsimp only [f1]; rw [Function.update_of_ne (by omega)]; exact h0 i (by omega)
      rw [hlow, zero_add, bitSliceVal_succ (by omega)]
      have hf1r : f1 (r : ℤ) = .one := by simp [f1]
      rw [hf1r]
      have hcon : bitSliceVal f1 (r + 1) m = bitSliceVal f (r + 1) m :=
        bitSliceVal_congr fun i hri _ ↦ by dsimp only [f1]; rw [Function.update_of_ne (by omega)]
      rw [hcon]
      simp [add_comm]
    by_cases hlt' : bitSliceVal f (r + 1) m + 2 ^ r < n
    · have hc_br : pred (inp (readIdxAddr (t₀ + 1 + 1 + 1) f1)) = true := by
        rw [haddr, hinp]; exact hlt'
      let f2 := Function.update f1 (r : ℤ) .one
      have hs2_br : (ifElse (fun inpSym _ _ ↦ pred inpSym)
          (idxAct .one .left) (idxAct .zero .left (k := k))).HaltsAt inp (t₀ + 1 + 1)
          (mkIdxTapes base f1 r) 2 (mkIdxTapes base f2 ((r : ℤ) + (-1))) := by
        have h1step := haltsAt_idxAct .one .left (k := k) inp (t₀ + 1 + 1 + 1)
          (mkIdxTapes base f1 r)
        simpa [mkIdxTapes, TapeMove.delta] using
          haltsAt_ifElse_true (A := idxAct .one .left) (B := idxAct .zero .left)
            (t₀ := t₀ + 1 + 1) (ts := mkIdxTapes base f1 r) hc_br h1step
      have hbody := haltsAt_seq hs1 hs2_br
      have hf2_0 : ∀ i < r, f2 i = .zero := by
        intro i hi
        dsimp only [f2, f1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact h0 i (by omega)
      have hf2_01 : ∀ i : ℕ, r ≤ i → i < m → f2 i = .zero ∨ f2 i = .one := by
        intro i hri him
        by_cases hir : i = r
        · right; subst hir; simp [f2]
        · dsimp only [f2, f1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact h01 i (by omega) him
      have hf2_blank : ∀ z : ℤ, z < 0 ∨ (m : ℤ) ≤ z → f2 z = .blank := by
        intro z hz
        dsimp only [f2, f1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hblank z hz
      have hf2_val : bitSliceVal f2 r m = bitSliceVal f (r + 1) m + 2 ^ r := by
        rw [bitSliceVal_succ (by omega)]
        have hf2r : f2 (r : ℤ) = .one := by simp [f2]
        rw [hf2r]
        have hcon : bitSliceVal f2 (r + 1) m = bitSliceVal f (r + 1) m :=
          bitSliceVal_congr fun i _ _ ↦ by
            dsimp only [f2, f1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        rw [hcon]; simp [add_comm]
      have hpow2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; omega
      obtain ⟨f', steps, hf'01, hf'b, hf'val, hst, hwh⟩ :=
        ih (t₀ + 1 + 3) f2 (by omega) hf2_0 hf2_01 hf2_blank
          (by rw [hf2_val]; exact hlt')
          (by rw [hf2_val, add_assoc, ← hpow2]; exact hle) (by omega)
      refine ⟨f', 1 + 3 + steps, hf'01, hf'b, hf'val, by omega, ?_⟩
      rw [hidxhd]
      exact haltsAt_whileLoop_step hcond hbody
        (by simpa only [binSearchPhase2, Nat.add_assoc] using hwh)
    · have hc_br : pred (inp (readIdxAddr (t₀ + 1 + 1 + 1) f1)) = false := by
        rw [haddr, Bool.eq_false_iff, ne_eq, hinp]; exact hlt'
      let f2 := Function.update f1 (r : ℤ) .zero
      have hs2_br : (ifElse (fun inpSym _ _ ↦ pred inpSym)
          (idxAct .one .left) (idxAct .zero .left (k := k))).HaltsAt inp (t₀ + 1 + 1)
          (mkIdxTapes base f1 r) 2 (mkIdxTapes base f2 ((r : ℤ) + (-1))) := by
        have h1step := haltsAt_idxAct .zero .left (k := k) inp (t₀ + 1 + 1 + 1)
          (mkIdxTapes base f1 r)
        simpa [mkIdxTapes, TapeMove.delta] using
          haltsAt_ifElse_false (A := idxAct .one .left) (B := idxAct .zero .left)
            (t₀ := t₀ + 1 + 1) (ts := mkIdxTapes base f1 r) hc_br h1step
      have hbody := haltsAt_seq hs1 hs2_br
      have hf2_0 : ∀ i < r, f2 i = .zero := by
        intro i hi
        dsimp only [f2, f1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact h0 i (by omega)
      have hf2_01 : ∀ i : ℕ, r ≤ i → i < m → f2 i = .zero ∨ f2 i = .one := by
        intro i hri him
        by_cases hir : i = r
        · left; subst hir; simp [f2]
        · dsimp only [f2, f1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact h01 i (by omega) him
      have hf2_blank : ∀ z : ℤ, z < 0 ∨ (m : ℤ) ≤ z → f2 z = .blank := by
        intro z hz
        dsimp only [f2, f1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hblank z hz
      have hf2_val : bitSliceVal f2 r m = bitSliceVal f (r + 1) m := by
        rw [bitSliceVal_succ (by omega)]
        have hf2r : f2 (r : ℤ) = .zero := by simp [f2]
        rw [hf2r]
        have hcon : bitSliceVal f2 (r + 1) m = bitSliceVal f (r + 1) m :=
          bitSliceVal_congr fun i _ _ ↦ by
            dsimp only [f2, f1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        rw [hcon]; simp
      obtain ⟨f', steps, hf'01, hf'b, hf'val, hst, hwh⟩ :=
        ih (t₀ + 1 + 3) f2 (by omega) hf2_0 hf2_01 hf2_blank
          (by rw [hf2_val]; exact hlt)
          (by rw [hf2_val]; exact Nat.le_of_not_lt hlt') (by omega)
      refine ⟨f', 1 + 3 + steps, hf'01, hf'b, hf'val, by omega, ?_⟩
      rw [hidxhd]
      exact haltsAt_whileLoop_step hcond hbody
        (by simpa only [binSearchPhase2, Nat.add_assoc] using hwh)

private theorem idxIncWhile_spec {k : ℕ} (inp : ℕ → RATMSym) (m : ℕ)
    (base : RATMTapes k) :
    ∀ d r t₀ (f : ℤ → RATMSym),
      m - r = d →
      r ≤ m →
      (∀ i : ℕ, i < r → f i = .zero) →
      (∀ i : ℕ, r ≤ i → i < m → f i = .zero ∨ f i = .one) →
      (∀ z : ℤ, z < 0 ∨ (m : ℤ) ≤ z → f z = .blank) →
      ∃ r' f1 steps,
        r ≤ r' ∧ r' ≤ m ∧
        (∀ i : ℕ, i < r' → f1 i = .zero) ∧
        (∀ i : ℕ, r' + 1 ≤ i → i < m → f1 i = f i) ∧
        (∀ z : ℤ, z < 0 ∨ (m : ℤ) ≤ z → f1 z = .blank) ∧
        bitSliceVal f r m + 2 ^ r = bitSliceVal f1 (r' + 1) m + 2 ^ r' ∧
        steps ≤ 2 * (r' - r) + 1 ∧
        (whileLoop (fun _ _ ix ↦ decide (ix = .one)) (idxAct .zero .right (k := k))).HaltsAt
          inp t₀ (mkIdxTapes base f r) steps (mkIdxTapes base f1 r') := by
  intro d
  induction d with
  | zero =>
    intro r t₀ f hdr hrm h0 h01 hblank
    have hreq : r = m := by omega
    subst hreq
    have hfb : f (r : ℤ) = .blank := hblank r (Or.inr le_rfl)
    have hcond : decide (f (r : ℤ) = .one) = false := by rw [hfb]; simp
    refine ⟨r, f, 1, le_rfl, le_rfl, h0, fun _ _ _ ↦ rfl, hblank, ?_, by omega,
      haltsAt_whileLoop_false hcond⟩
    rw [bitSliceVal_ge le_rfl, bitSliceVal_ge (by omega)]
  | succ d ih =>
    intro r t₀ f hdr hrm h0 h01 hblank
    by_cases hfr : f (r : ℤ) = .one
    · have hcond : decide (f (r : ℤ) = .one) = true := by rw [hfr]; simp
      let f1 := Function.update f (r : ℤ) .zero
      have hbody : (idxAct .zero .right (k := k)).HaltsAt inp (t₀ + 1)
          (mkIdxTapes base f r) 1 (mkIdxTapes base f1 (r + 1)) := by
        simpa [mkIdxTapes, TapeMove.delta] using haltsAt_idxAct .zero .right inp (t₀ + 1)
          (mkIdxTapes base f r)
      have hf1_0 : ∀ i < r + 1, f1 i = .zero := by
        intro i hi
        by_cases hir : i = r
        · subst hir; simp [f1]
        · dsimp only [f1]; rw [Function.update_of_ne (by omega)]; exact h0 i (by omega)
      have hf1_01 : ∀ i : ℕ, r + 1 ≤ i → i < m → f1 i = .zero ∨ f1 i = .one := by
        intro i hri him
        dsimp only [f1]; rw [Function.update_of_ne (by omega)]; exact h01 i (by omega) him
      have hf1_blank : ∀ z : ℤ, z < 0 ∨ (m : ℤ) ≤ z → f1 z = .blank := by
        intro z hz
        dsimp only [f1]; rw [Function.update_of_ne (by omega)]; exact hblank z hz
      obtain ⟨r', f', steps', hrr', hr'm, hf'0, hf'eq, hf'b, hval, hst', hwh⟩ :=
        ih (r + 1) (t₀ + 1 + 1) f1 (by omega) (by omega) hf1_0 hf1_01 hf1_blank
      have hcon1 : bitSliceVal f (r + 1) m = bitSliceVal f1 (r + 1) m :=
        bitSliceVal_congr fun i _ _ ↦ by dsimp only [f1]; rw [Function.update_of_ne (by omega)]
      have hval' : bitSliceVal f r m + 2 ^ r = bitSliceVal f' (r' + 1) m + 2 ^ r' := by
        rw [bitSliceVal_succ (by omega), hfr]
        simp only [↓reduceIte, one_mul, hcon1]
        have hpow : 2 ^ r + bitSliceVal f1 (r + 1) m + 2 ^ r =
            bitSliceVal f1 (r + 1) m + 2 ^ (r + 1) := by
          rw [pow_succ]; omega
        rw [hpow]
        exact hval
      refine ⟨r', f', 1 + 1 + steps', by omega, hr'm, hf'0, ?_, hf'b, hval', by omega,
        haltsAt_whileLoop_step hcond hbody (by simpa [Nat.add_assoc] using hwh)⟩
      intro i hri him
      rw [hf'eq i hri him]
      dsimp only [f1]; rw [Function.update_of_ne (by omega)]
    · have hcond : decide (f (r : ℤ) = .one) = false := by
        rw [decide_eq_false_iff_not]; exact hfr
      refine ⟨r, f, 1, le_rfl, by omega, h0, fun _ _ _ ↦ rfl, hblank, ?_, by omega,
        haltsAt_whileLoop_false hcond⟩
      rw [bitSliceVal_succ (by omega)]
      simp [hfr]

private theorem idxIncBlock_spec {k : ℕ} (inp : ℕ → RATMSym) (m t₀ : ℕ) (base : RATMTapes k)
    (f : ℤ → RATMSym)
    (h01 : ∀ i : ℕ, i < m → f i = .zero ∨ f i = .one)
    (hblank : ∀ z : ℤ, z < 0 ∨ (m : ℤ) ≤ z → f z = .blank) :
    ∃ r' w f' steps,
      r' ≤ m ∧ w ≤ m + 1 ∧ r' < w ∧
      (∀ i : ℕ, i < w → f' i = .zero ∨ f' i = .one) ∧
      (∀ z : ℤ, z < 0 ∨ (w : ℤ) ≤ z → f' z = .blank) ∧
      readIdxAddr w f' = bitSliceVal f 0 m + 1 ∧
      steps ≤ 2 * m + 2 ∧
      (idxIncBlock k).HaltsAt inp t₀ (mkIdxTapes base f 0) steps (mkIdxTapes base f' r') := by
  obtain ⟨r', f1, steps1, _, hr'm, hf1_0, hf1_eq, hf1_b, hval, hst1, hwh⟩ :=
    idxIncWhile_spec inp m base m 0 t₀ f (by omega) (Nat.zero_le _)
      (fun _ hi ↦ absurd hi (Nat.not_lt_zero _))
      (fun i _ hi ↦ h01 i hi) hblank
  let f' := Function.update f1 (r' : ℤ) .one
  let w := max m (r' + 1)
  have hact : (idxAct .one .stay (k := k)).HaltsAt inp (t₀ + steps1)
      (mkIdxTapes base f1 r') 1 (mkIdxTapes base f' r') := by
    simpa [mkIdxTapes, TapeMove.delta] using haltsAt_idxAct .one .stay inp (t₀ + steps1)
      (mkIdxTapes base f1 r')
  have h01' : ∀ i : ℕ, i < w → f' i = .zero ∨ f' i = .one := by
    intro i hi
    by_cases hir : i = r'
    · right; subst hir; simp [f']
    · dsimp only [f']
      rw [Function.update_of_ne (by omega)]
      by_cases hil : i < r'
      · left; exact hf1_0 i hil
      · have him : i < m := by omega
        rw [hf1_eq i (by omega) him]
        exact h01 i him
  have hb' : ∀ z : ℤ, z < 0 ∨ (w : ℤ) ≤ z → f' z = .blank := by
    intro z hz
    dsimp only [f']
    rw [Function.update_of_ne (by omega)]
    exact hf1_b z (by omega)
  have haddr : readIdxAddr w f' = bitSliceVal f 0 m + 1 := by
    rw [readIdxAddr_prefix (m := w) (b := w) le_rfl h01' (hb' w (Or.inr le_rfl))]
    rw [bitSliceVal_split (Nat.zero_le r') (by omega : r' ≤ w)]
    rw [bitSliceVal_split (by omega : r' ≤ r' + 1) (by omega : r' + 1 ≤ w)]
    have hlow : bitSliceVal f' 0 r' = 0 := bitSliceVal_zero_eq fun i hi ↦ by
      dsimp only [f']; rw [Function.update_of_ne (by omega)]; exact hf1_0 i hi
    have hmid : bitSliceVal f' r' (r' + 1) = 2 ^ r' := by
      rw [bitSliceVal_succ (Nat.lt_succ_self r'), bitSliceVal_ge le_rfl]
      have hfr : f' (r' : ℤ) = .one := by simp [f']
      rw [hfr]; simp
    have hhigh : bitSliceVal f' (r' + 1) w = bitSliceVal f1 (r' + 1) m := by
      by_cases hr'eq : r' = m
      · have hw : w = m + 1 := by omega
        rw [hr'eq, hw, bitSliceVal_ge le_rfl, bitSliceVal_ge (by omega)]
      · have hw : w = m := by omega
        rw [hw]
        exact bitSliceVal_congr fun i _ _ ↦ by
          dsimp only [f']; rw [Function.update_of_ne (by omega)]
    rw [hlow, zero_add, hmid, hhigh]
    have hval0 : bitSliceVal f 0 m + 1 = bitSliceVal f1 (r' + 1) m + 2 ^ r' := by
      simpa using hval
    omega
  refine ⟨r', w, f', steps1 + 1, hr'm, by omega, by omega, h01', hb', haddr, by omega,
    haltsAt_seq hwh hact⟩

private theorem rewindIdx_spec {k : ℕ} (inp : ℕ → RATMSym) (w : ℕ) (base : RATMTapes k)
    (f : ℤ → RATMSym)
    (hnonblank : ∀ i : ℕ, i < w → f i = .zero ∨ f i = .one)
    (hleft : f (-1) = .blank) :
    ∀ r t₀, r < w →
      ∃ steps, steps ≤ 2 * r + 4 ∧
        (rewindIdx k).HaltsAt inp t₀ (mkIdxTapes base f r) steps (mkIdxTapes base f 0) := by
  have hloop : ∀ r t₀, r ≤ w → (∀ i : ℕ, i < r → f i = .zero ∨ f i = .one) →
      ∃ steps, steps ≤ 2 * r + 1 ∧
        (whileLoop (fun _ _ ix ↦ decide (ix ≠ .blank)) (idxMoveLeft k)).HaltsAt
          inp t₀ (mkIdxTapes base f ((r : ℤ) + (-1))) steps (mkIdxTapes base f (-1)) := by
    intro r
    induction r with
    | zero =>
      intro t₀ _ _
      have hcond : decide (f ((0 : ℤ) + (-1)) ≠ .blank) = false := by
        have : (0 : ℤ) + (-1) = -1 := by omega
        rw [this, hleft]; simp
      exact ⟨1, by omega, haltsAt_whileLoop_false hcond⟩
    | succ r ih =>
      intro t₀ hrw hnb
      have hrne : f (r : ℤ) ≠ .blank := by
        rcases hnb r (Nat.lt_succ_self r) with h | h <;> rw [h] <;> decide
      have hidx : ((r + 1 : ℕ) : ℤ) + (-1) = (r : ℤ) := by omega
      have hcond : decide ((mkIdxTapes base f r).idxTape (mkIdxTapes base f r).idxHead ≠ .blank) =
          true := by
        dsimp only [mkIdxTapes]; simp [hrne]
      have hbody : (idxMoveLeft k).HaltsAt inp (t₀ + 1) (mkIdxTapes base f r) 1
          (mkIdxTapes base f ((r : ℤ) + (-1))) := by
        simpa [mkIdxTapes] using haltsAt_idxMoveLeft inp (t₀ + 1) (mkIdxTapes base f r)
      obtain ⟨steps, hst, hwh⟩ := ih (t₀ + 1 + 1) (by omega) (fun i hi ↦ hnb i (by omega))
      refine ⟨1 + 1 + steps, by omega, ?_⟩
      change (whileLoop (fun _ _ ix ↦ decide (ix ≠ .blank)) (idxMoveLeft k)).HaltsAt
        inp t₀ (mkIdxTapes base f (((r + 1 : ℕ) : ℤ) + (-1))) (1 + 1 + steps)
        (mkIdxTapes base f (-1))
      rw [hidx]
      exact haltsAt_whileLoop_step hcond hbody (by simpa only [Nat.add_assoc] using hwh)
  intro r t₀ hrw
  obtain ⟨steps1, hst1, hw1⟩ := hloop (r + 1) t₀ (by omega) (fun i hi ↦ hnonblank i (by omega))
  have hidx : ((r + 1 : ℕ) : ℤ) + (-1) = (r : ℤ) := by omega
  rw [hidx] at hw1
  have hright : (idxMoveRight k).HaltsAt inp (t₀ + steps1) (mkIdxTapes base f (-1)) 1
      (mkIdxTapes base f 0) := by
    simpa [mkIdxTapes] using haltsAt_idxMoveRight inp (t₀ + steps1) (mkIdxTapes base f (-1))
  exact ⟨steps1 + 1, by omega, haltsAt_seq hw1 hright⟩

theorem binSearchPrefix_spec {k : ℕ} (pred : RATMSym → Bool) {inp : ℕ → RATMSym} {n : ℕ}
    (hinp : ∀ j, pred (inp j) = true ↔ j < n) (base : RATMTapes k)
    (hb : ∀ z : ℤ, base.idxTape z = .blank) (hh : base.idxHead = 0) (t₀ : ℕ) :
    ∃ ts' w,
      w ≤ binLen n + 1 ∧
      ts'.workTapes = base.workTapes ∧
      ts'.workHeads = base.workHeads ∧
      ts'.idxHead = 0 ∧
      (∀ i : ℕ, i < w → ts'.idxTape i = .zero ∨ ts'.idxTape i = .one) ∧
      (∀ z : ℤ, z < 0 ∨ (w : ℤ) ≤ z → ts'.idxTape z = .blank) ∧
      readIdxAddr (binLen n + 1) ts'.idxTape = n ∧
      (binSearchPrefix pred k).HaltsWith inp t₀ base (12 * binLen n + 15) ts' := by
  by_cases hn0 : n = 0
  · subst hn0
    have haddr0 : readIdxAddr (t₀ + 1) base.idxTape = 0 := by
      have hh0 := hb 0
      rw [readIdxAddr_eq_of_blank (b₁ := 0) (b₂ := t₀ + 1) (Nat.zero_le _) (by simpa using hh0)]
      simp [readIdxAddr, idxLenAux]
    have hcond : pred (inp (readIdxAddr (t₀ + 1) base.idxTape)) = false := by
      rw [haddr0, Bool.eq_false_iff, ne_eq, hinp]; omega
    have hnoop := haltsAt_noop (k := k) inp (t₀ + 1) base
    refine ⟨base, 0, by simp, rfl, rfl, hh, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun z _ ↦ hb z, ?_, ⟨1 + 0, by simp, haltsAt_ifElse_false hcond hnoop⟩⟩
    rw [readIdxAddr_eq_of_blank (b₁ := 0) (b₂ := binLen 0 + 1) (Nat.zero_le _)
      (by simpa using hb 0)]
    simp [readIdxAddr, idxLenAux]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have haddr0 : readIdxAddr (t₀ + 1) base.idxTape = 0 := by
      rw [readIdxAddr_eq_of_blank (b₁ := 0) (b₂ := t₀ + 1) (Nat.zero_le _) (by simpa using hb 0)]
      simp [readIdxAddr, idxLenAux]
    have hcond : pred (inp (readIdxAddr (t₀ + 1) base.idxTape)) = true := by
      rw [haddr0, hinp]; exact hn
    let f0 := Function.update base.idxTape 0 .one
    have hinit : (idxAct .one .stay (k := k)).HaltsAt inp (t₀ + 1) base 1
        (mkIdxTapes base f0 0) := by
      have hact := haltsAt_idxAct .one .stay (k := k) inp (t₀ + 1) base
      simpa [mkIdxTapes, hh, TapeMove.delta] using hact
    obtain ⟨m, f1, st1, _, hmle, hpow, hf1_0, hf1_1, hf1_b, hst1_lo, hst1, hp1⟩ :=
      binSearchPhase1_spec pred hinp hn base (binLen n) 0 (t₀ + 1 + 1) f0 rfl (Nat.zero_le _)
        (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (by simp [f0])
        (fun z hz ↦ by
          dsimp only [f0]
          rw [Function.update_of_ne (by omega)]
          exact hb z)
        (by omega)
    let f2 := Function.update f1 (m : ℤ) .blank
    have herase : (idxAct .blank .left (k := k)).HaltsAt inp (t₀ + 1 + 1 + st1)
        (mkIdxTapes base f1 m) 1 (mkIdxTapes base f2 ((m : ℤ) + (-1))) := by
      simpa [mkIdxTapes, TapeMove.delta] using
        haltsAt_idxAct .blank .left inp (t₀ + 1 + 1 + st1) (mkIdxTapes base f1 m)
    have hf2_0 : ∀ i < m, f2 i = .zero := by
      intro i hi; dsimp only [f2]; rw [Function.update_of_ne (by omega)]; exact hf1_0 i hi
    have hf2_b : ∀ z : ℤ, z < 0 ∨ (m : ℤ) ≤ z → f2 z = .blank := by
      intro z hz
      by_cases hzm : z = m
      · subst hzm; simp [f2]
      · dsimp only [f2]; rw [Function.update_of_ne hzm]; exact hf1_b z (by omega)
    have hval2 : bitSliceVal f2 m m = 0 := bitSliceVal_ge le_rfl
    obtain ⟨f3, st2, hf3_01, hf3_b, hf3_val, hst2, hp2⟩ :=
      binSearchPhase2_spec pred hinp base m (t₀ + 1 + 1 + st1 + 1) f2 le_rfl hf2_0
        (fun i hmi him ↦ by omega) hf2_b
        (by rw [hval2]; exact hn) (by rw [hval2, zero_add]; exact hpow) (by omega)
    have hmvr : (idxMoveRight k).HaltsAt inp (t₀ + 1 + 1 + st1 + 1 + st2)
        (mkIdxTapes base f3 (-1)) 1 (mkIdxTapes base f3 0) := by
      simpa [mkIdxTapes] using
        haltsAt_idxMoveRight inp (t₀ + 1 + 1 + st1 + 1 + st2) (mkIdxTapes base f3 (-1))
    obtain ⟨r', w, f4, st3, hr'm, hwm, hr'w, hf4_01, hf4_b, haddr4, hst3, hp3⟩ :=
      idxIncBlock_spec inp m (t₀ + 1 + 1 + st1 + 1 + st2 + 1) base f3 hf3_01 hf3_b
    obtain ⟨st4, hst4, hp4⟩ :=
      rewindIdx_spec inp w base f4 hf4_01 (hf4_b (-1) (Or.inl (by omega)))
        r' (t₀ + 1 + 1 + st1 + 1 + st2 + 1 + st3) hr'w
    have hall := haltsAt_ifElse_true (cond := fun inpSym _ _ ↦ pred inpSym)
      (B := noop k) hcond
      (haltsAt_seq hinit (haltsAt_seq hp1 (haltsAt_seq herase (haltsAt_seq hp2
        (haltsAt_seq hmvr (haltsAt_seq hp3 hp4))))))
    have haddr_fin : readIdxAddr (binLen n + 1) f4 = n := by
      rw [readIdxAddr_eq_of_blank (b₁ := w) (b₂ := binLen n + 1) (by omega)
        (by simpa using hf4_b w (Or.inr le_rfl))]
      rw [haddr4, hf3_val]
      omega
    refine ⟨mkIdxTapes base f4 0, w, by omega, rfl, rfl, rfl, hf4_01, hf4_b, haddr_fin,
      ⟨_, ?_, by simpa only [binSearchPrefix, Nat.add_assoc] using hall⟩⟩
    omega

theorem binSearch1n_spec {k : ℕ} {inp : ℕ → RATMSym} {n : ℕ}
    (hinp : ∀ j, inp j = .one ↔ j < n) (base : RATMTapes k)
    (hb : ∀ z : ℤ, base.idxTape z = .blank) (hh : base.idxHead = 0) (t₀ : ℕ) :
    ∃ ts' w,
      w ≤ binLen n + 1 ∧
      ts'.workTapes = base.workTapes ∧
      ts'.workHeads = base.workHeads ∧
      ts'.idxHead = 0 ∧
      (∀ i : ℕ, i < w → ts'.idxTape i = .zero ∨ ts'.idxTape i = .one) ∧
      (∀ z : ℤ, z < 0 ∨ (w : ℤ) ≤ z → ts'.idxTape z = .blank) ∧
      readIdxAddr (binLen n + 1) ts'.idxTape = n ∧
      (binSearch1n k).HaltsWith inp t₀ base (12 * binLen n + 15) ts' :=
  binSearchPrefix_spec (fun s ↦ decide (s = .one))
    (fun j ↦ by simp [hinp j]) base hb hh t₀

theorem binSearchLen_spec {k : ℕ} {inp : ℕ → RATMSym} {N : ℕ}
    (hinp : ∀ j, inp j ≠ .blank ↔ j < N) (base : RATMTapes k)
    (hb : ∀ z : ℤ, base.idxTape z = .blank) (hh : base.idxHead = 0) (t₀ : ℕ) :
    ∃ ts' w,
      w ≤ binLen N + 1 ∧
      ts'.workTapes = base.workTapes ∧
      ts'.workHeads = base.workHeads ∧
      ts'.idxHead = 0 ∧
      (∀ i : ℕ, i < w → ts'.idxTape i = .zero ∨ ts'.idxTape i = .one) ∧
      (∀ z : ℤ, z < 0 ∨ (w : ℤ) ≤ z → ts'.idxTape z = .blank) ∧
      readIdxAddr (binLen N + 1) ts'.idxTape = N ∧
      (binSearchLen k).HaltsWith inp t₀ base (12 * binLen N + 15) ts' :=
  binSearchPrefix_spec (fun s ↦ decide (s ≠ .blank))
    (fun j ↦ by simp [hinp j]) base hb hh t₀

end TMBlock
end Papers.lipics_mfcs_2024_10
