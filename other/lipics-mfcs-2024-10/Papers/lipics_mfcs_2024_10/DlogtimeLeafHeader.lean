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

public import «Papers».lipics_mfcs_2024_10.DlogtimeTileMulCheck

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `dclInput` Header Parser (`DlogtimeLeafHeader`)

Defines the `leafK = 36` work-tape layout extending `mtK = 25` and implements `parseDCLHeader`,
which parses `F.dclInput n tag e a b` in `O(binLen n + 1)` steps without relying on `binSearch1n`
(which fails on `dclInput` because `.one` appears after `#`):
- `binSearchLen` recovers `N = n + 1 + F.dclInfoLen n`;
- `waitUnary` advances time `t₀` past `2 * binLen N + 1` (satisfying `copyInpSlice`'s `ht0`);
- `findNFromLen` recovers exact `n` and `1^(binLen n)` via the arithmetic bound
  `binLen n ∈ {L, L - 1} ∪ {0, ..., K0 - 1}`;
- `copyInpSlice` extracts `tag`, `e`, `a`, `b`, and builds `1^B` (`B = fm * (binLen n + 2)`).
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

namespace TMBlock

/-! ### `leafK = 36` Work-Tape Layout -/

/-- Total work tapes used by the Dlogtime leaf decider (`mtK = 25` plus `11` header tapes). -/
abbrev leafK : ℕ := 36

/-- Embed a `mtK`-tape register into `Fin leafK`. -/
abbrev toLeaf (i : Fin mtK) : Fin leafK := i.castLE (by decide)

/-- Work tape holding unary/binary `N` or recovered input length `n`. -/
abbrev lfNT : Fin leafK := 25
/-- Work tape holding unary `binLen n`. -/
abbrev lfULen : Fin leafK := 26
/-- Work tape holding unary `B = fm * (binLen n + 2)`. -/
abbrev lfUB : Fin leafK := 27
/-- Work tape holding the parsed DCL tag (`3` bits). -/
abbrev lfTag : Fin leafK := 28
/-- Work tape holding the parsed DCL layer index `e`. -/
abbrev lfE : Fin leafK := 29
/-- Work tape holding the parsed DCL first gate index `a`. -/
abbrev lfA : Fin leafK := 30
/-- Work tape holding the parsed DCL second gate index `b`. -/
abbrev lfB : Fin leafK := 31
/-- Work tape holding unpacked index-`a` sub-coordinates. -/
abbrev lfIdA : Fin leafK := 32
/-- Work tape holding unpacked index-`b` sub-coordinates. -/
abbrev lfIdB : Fin leafK := 33
/-- First leaf-level scratch work tape (`34`). -/
abbrev lfTmp1 : Fin leafK := 34
/-- Second leaf-level scratch work tape (`35`). -/
abbrev lfTmp2 : Fin leafK := 35
/-- Leaf output flag tape (embedded `mtOutF`). -/
abbrev lfOutF : Fin leafK := toLeaf mtOutF
/-- Leaf validity/found flag tape (embedded `mtOkF`). -/
abbrev lfOkF : Fin leafK := toLeaf mtOkF
/-- Leaf comparison flag tape (embedded `mtCmpF`). -/
abbrev lfCmpF : Fin leafK := toLeaf mtCmpF

theorem toLeaf_inj {i j : Fin mtK} (h : toLeaf i = toLeaf j) : i = j :=
  Fin.ext (congrArg (Fin.val : Fin leafK → ℕ) h)

theorem toLeaf_ne_of_ne {i j : Fin mtK} (h : i ≠ j) : toLeaf i ≠ toLeaf j :=
  fun heq ↦ h (toLeaf_inj heq)

theorem toLeaf_lt_25 (i : Fin mtK) : (toLeaf i).1 < 25 := i.isLt

/-! ### Arithmetic Bound for Header Length Recovery -/

private theorem two_mul_add_eleven_lt_pow : ∀ M : ℕ, (M + 1) * (M + 11) < 2 ^ (M + 9)
  | 0 => by decide
  | 1 => by decide
  | M + 2 => by
      have ih := two_mul_add_eleven_lt_pow (M + 1)
      have hpow : 2 ^ (M + 2 + 9) = 2 * 2 ^ (M + 1 + 9) := by ring
      nlinarith

theorem linear_lt_pow_pred {c0 c1 t : ℕ} (ht : c0 + c1 + 10 ≤ t) :
    c0 + c1 * t < 2 ^ (t - 1) := by
  let M := c0 + c1
  have h1 : c0 + c1 * t ≤ M * (t + 1) := by
    have : c0 ≤ M := Nat.le_add_right _ _; have : c1 ≤ M := Nat.le_add_left _ _; nlinarith
  have h2 : ∀ d : ℕ, (M + 1) * (M + 10 + d + 1) < 2 ^ (M + 9 + d) := by
    intro d; induction d with
    | zero => simpa using two_mul_add_eleven_lt_pow M
    | succ d ih =>
        have hpow : 2 ^ (M + 9 + (d + 1)) = 2 * 2 ^ (M + 9 + d) := by ring
        nlinarith
  have h3 := h2 (t - (M + 10))
  rw [show M + 10 + (t - (M + 10)) = t by omega,
    show M + 9 + (t - (M + 10)) = t - 1 by omega] at h3
  have : M * (t + 1) ≤ (M + 1) * (t + 1) := by nlinarith
  omega

theorem binLen_recover_cases {n c0 c1 N : ℕ} (hN : N = n + (c0 + c1 * binLen n)) :
    let L := binLen N
    let K0 := c0 + c1 + 10
    binLen n = L ∨ binLen n = L - 1 ∨ binLen n < K0 := by
  dsimp only
  by_cases hsmall : binLen n < c0 + c1 + 10
  · exact Or.inr (Or.inr hsmall)
  · have hge : c0 + c1 + 10 ≤ binLen n := by omega
    have hnpos : 0 < n := binLen_pos_iff.mp (by omega)
    have hlow := two_pow_pred_le_of_pos hnpos
    have hhigh := lt_two_pow_binLen n; have hlin := linear_lt_pow_pred hge
    have hpow2 : 2 ^ (binLen n - 1) ≤ 2 ^ binLen n := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow3 : 2 ^ (binLen n + 1) = 2 * 2 ^ binLen n := by ring
    have hL_low : binLen n - 1 < binLen N := lt_binLen_iff.mpr (by omega)
    have hL_high : binLen N ≤ binLen n + 1 := binLen_le_iff.mpr (by omega)
    omega

theorem binLen_add_linear_le {n c0 c1 : ℕ} :
    binLen (n + (c0 + c1 * binLen n)) ≤ binLen n + c0 + c1 + 2 := by
  have hpow : ∀ a b : ℕ, a ≤ b → 2 ^ a ≤ 2 ^ b := fun _ _ h ↦ Nat.pow_le_pow_right (by decide) h
  have h1 := lt_two_pow_binLen n; have hc0 : c0 < 2 ^ c0 := Nat.lt_two_pow_self
  have hprod : c1 * binLen n < 2 ^ (c1 + binLen n) := by
    rw [pow_add]; exact Nat.mul_lt_mul'' Nat.lt_two_pow_self Nat.lt_two_pow_self
  have hp1 := hpow (binLen n) (binLen n + c0 + c1) (by omega)
  have hp2 := hpow c0 (binLen n + c0 + c1) (by omega)
  have hp3 := hpow (c1 + binLen n) (binLen n + c0 + c1) (by omega)
  have hp4 : 2 ^ (binLen n + c0 + c1 + 2) = 4 * 2 ^ (binLen n + c0 + c1) := by ring
  exact binLen_le_iff.mpr (by omega)

/-! ### Binary Tape Reconstruction from Bitwise Input -/

theorem isBinTape_of_bits {f : ℤ → RATMSym} {w x : ℕ} (hx : x < 2 ^ w)
    (hbits : ∀ j : ℕ, j < w → f j = if bitOf x j = 1 then .one else .zero)
    (hout : ∀ z : ℤ, z < 0 ∨ (w : ℤ) ≤ z → f z = .blank) :
    IsBinTape f w x := by
  refine ⟨fun j hj ↦ by rw [hbits j hj]; split_ifs <;> simp, hout, ?_⟩
  have hsum_eq : ∑ i ∈ Finset.range w, (if f i = .one then 1 else 0) * 2 ^ i =
      ∑ i ∈ Finset.range w, bitOf x i * 2 ^ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hbits i (Finset.mem_range.mp hi)]
    rcases Nat.lt_or_ge (bitOf x i) 1 with h0 | h1
    · simp [show bitOf x i = 0 by omega]
    · have hle := bitOf_le_one x i; simp [show bitOf x i = 1 by omega]
  rw [hsum_eq, ← Finset.sum_range_add_sum_Ico _ (binLen_le_iff.mpr hx), sum_bitOf_mul_two_pow,
    Finset.sum_eq_zero fun i hi ↦ by
      rw [bitOf_eq_zero_of_ge (Finset.mem_Ico.mp hi).1, zero_mul], add_zero]

/-! ### Lower-Bounded Wait (`waitUnary`) and Unary Peel (`peelOneUnary`) -/

/-- Scan unary `1^L` on `u` to the end and rewind back to `0`. Runs in `s` steps with
`2 * L + 1 ≤ s ≤ 4 * L + 5`, advancing global clock `t₀` past `2 * L`. -/
@[expose] def waitUnary {k : ℕ} (u : Fin k) : TMBlock k :=
  seq (whileLoop (fun _ ws _ ↦ decide (ws u ≠ .blank)) (workMoveRight u)) (rewindFromEndWork u)

private theorem haltsAt_scanRightUnary {k : ℕ} (u : Fin k) (inp : ℕ → RATMSym) (L : ℕ)
    (ts : RATMTapes k) (hu : IsUnaryTape (ts.workTapes u) L) :
    ∀ m r t₁, r + m = L →
      (whileLoop (fun _ ws _ ↦ decide (ws u ≠ .blank)) (workMoveRight u)).HaltsAt
        inp t₁ (setWorkTape ts u (ts.workTapes u) r) (2 * m + 1)
        (setWorkTape ts u (ts.workTapes u) L)
  | 0, r, t₁, hrm => by
      have hr : r = L := by omega
      subst r
      exact haltsAt_whileLoop_false (by simp [hu.2 (L : ℤ) (Or.inr le_rfl)])
  | m + 1, r, t₁, hrm => by
      have hc : (fun _ (ws : Fin k → RATMSym) _ ↦ decide (ws u ≠ .blank))
          (inp (readIdxAddr (t₁ + 1) (setWorkTape ts u (ts.workTapes u) r).idxTape))
          (fun i ↦ (setWorkTape ts u (ts.workTapes u) r).workTapes i
            ((setWorkTape ts u (ts.workTapes u) r).workHeads i))
          ((setWorkTape ts u (ts.workTapes u) r).idxTape
            (setWorkTape ts u (ts.workTapes u) r).idxHead) = true := by simp [hu.1 r (by omega)]
      have hbody : (workMoveRight u).HaltsAt inp (t₁ + 1) (setWorkTape ts u (ts.workTapes u) r)
          1 (setWorkTape ts u (ts.workTapes u) (r + 1 : ℕ)) := by
        simpa [workMoveRight, setWorkTape, Function.update, TapeMove.delta, Nat.cast_add,
          add_comm, add_left_comm, add_assoc] using haltsAt_workAct u (fun _ sym ↦ (sym, .right))
          inp (t₁ + 1) (setWorkTape ts u (ts.workTapes u) r)
      have hstep := haltsAt_whileLoop_step hc hbody
        (haltsAt_scanRightUnary u inp L ts hu m (r + 1) (t₁ + 2) (by omega))
      rwa [show 2 + (2 * m + 1) = 2 * (m + 1) + 1 by omega] at hstep

theorem haltsAt_waitUnary_range {k : ℕ} (u : Fin k) (inp : ℕ → RATMSym) (t₀ L : ℕ)
    (ts : RATMTapes k) (hu : IsUnaryTape (ts.workTapes u) L) (huhd : ts.workHeads u = 0) :
    ∃ s, 2 * L + 1 ≤ s ∧ s ≤ 4 * L + 5 ∧ (waitUnary u).HaltsAt inp t₀ ts s ts := by
  have hscan := haltsAt_scanRightUnary u inp L ts hu L 0 t₀ (Nat.zero_add L)
  simp only [Nat.cast_zero] at hscan
  rw [setWorkTape_self ts u (ts.workTapes u) rfl 0 huhd.symm] at hscan
  rcases haltsWith_rewindFromEndWork u inp (t₀ + (2 * L + 1)) L
    (setWorkTape ts u (ts.workTapes u) L) (fun j hj ↦ by simp [hu.1 j hj])
    (by simp [hu.2 (-1) (Or.inl (by decide))]) (by simp) with ⟨s₂, hs₂_le, hs₂⟩
  simp only [workTapes_setWorkTape_self, setWorkTape_setWorkTape] at hs₂
  rw [setWorkTape_self ts u (ts.workTapes u) rfl 0 huhd.symm] at hs₂
  exact ⟨2 * L + 1 + s₂, by omega, by omega, haltsAt_seq hscan hs₂⟩

/-- Peel the last `.one` off a positive unary tape `1^(L + 1)` on `u` (head `0`) leaving `1^L`
(head `0`). Runs in `≤ 4 * L + 10` steps. -/
@[expose] def peelOneUnary {k : ℕ} (u : Fin k) : TMBlock k :=
  seq (whileLoop (fun _ ws _ ↦ decide (ws u ≠ .blank)) (workMoveRight u))
    (seq (workMoveLeft u) (seq (workWrite u .blank .stay) (rewindAnyWork u)))

theorem haltsWith_peelOneUnary {k : ℕ} (u : Fin k) (inp : ℕ → RATMSym) (t₀ L : ℕ)
    (ts : RATMTapes k) (hu : IsUnaryTape (ts.workTapes u) (L + 1)) (huhd : ts.workHeads u = 0) :
    ∃ f_u', IsUnaryTape f_u' L ∧
      (peelOneUnary u).HaltsWith inp t₀ ts (4 * L + 10) (setWorkTape ts u f_u' 0) := by
  let f' : ℤ → RATMSym := Function.update (ts.workTapes u) (L : ℤ) .blank
  have hf' : IsUnaryTape f' L :=
    ⟨fun j hj ↦ by simp [f', show (j : ℤ) ≠ L by omega, hu.1 j (by omega)], fun z hz ↦ by
      by_cases heq : z = L
      · simp [f', heq]
      · rw [show f' z = ts.workTapes u z from Function.update_of_ne heq _ _]
        exact hu.2 z (by rcases hz with hz | hz <;> [exact Or.inl hz; exact Or.inr (by omega)])⟩
  have h0 := haltsAt_scanRightUnary u inp (L + 1) ts hu (L + 1) 0 t₀ (Nat.zero_add _)
  simp only [Nat.cast_zero] at h0
  rw [setWorkTape_self ts u (ts.workTapes u) rfl 0 huhd.symm] at h0
  have hml : (workMoveLeft u).HaltsAt inp (t₀ + (2 * (L + 1) + 1))
      (setWorkTape ts u (ts.workTapes u) (L + 1 : ℕ)) 1
      (setWorkTape ts u (ts.workTapes u) (L : ℤ)) := by
    simpa [workMoveLeft, setWorkTape, TapeMove.delta, Nat.cast_add] using
      haltsAt_workAct u (fun _ sym ↦ (sym, .left)) inp (t₀ + (2 * (L + 1) + 1))
        (setWorkTape ts u (ts.workTapes u) (L + 1 : ℕ))
  have hwr : (workWrite u .blank .stay).HaltsAt inp (t₀ + (2 * (L + 1) + 1) + 1)
      (setWorkTape ts u (ts.workTapes u) (L : ℤ)) 1 (setWorkTape ts u f' (L : ℤ)) := by
    simpa [workWrite, f', setWorkTape, TapeMove.delta] using
      haltsAt_workAct u (fun _ _ ↦ (.blank, .stay)) inp (t₀ + (2 * (L + 1) + 1) + 1)
        (setWorkTape ts u (ts.workTapes u) (L : ℤ))
  rcases haltsWith_rewindAnyWork u inp (t₀ + (2 * (L + 1) + 1) + 1 + 1) L L le_rfl
    (setWorkTape ts u f' (L : ℤ)) (fun j hj ↦ by simp [hf'.1 j hj])
    (by simp [hf'.2 (-1) (Or.inl (by decide))]) (by simp [hf'.2 (L : ℤ) (Or.inr le_rfl)])
    (by simp) with ⟨s₃, hs₃_le, hs₃⟩
  rw [setWorkTape_setWorkTape] at hs₃
  exact ⟨f', hf', 2 * (L + 1) + 1 + (1 + (1 + s₃)), by omega, by
    simpa [peelOneUnary, Nat.add_assoc] using
      haltsAt_seq h0 (haltsAt_seq hml (haltsAt_seq hwr hs₃))⟩

/-! ### Candidate-Testing Header Recovery (`tryCandN`, `findNFromLen`, `parseDCLHeader`) -/

/-- Test candidate `k = |lfULen|` assuming `lfNT` holds `N`, `lfOkF` is `.blank` if not yet found,
and `lfTmp1, lfTmp2, lfCmpF, idxTape` are blank with heads `0`. If `k = binLen n`, updates
`lfOkF` to `.one` and replaces `lfNT` with `n`; leaves `lfULen` untouched and all scratch blank.
-/
@[expose] def tryCandN (c0 c1 : ℕ) : TMBlock leafK :=
  ifElse (fun _ ws _ ↦ decide (ws lfOkF = .blank))
    (seq (buildLinearUnary lfULen lfTmp1 c0 c1)
      (seq (workUnaryToBin lfTmp1 lfTmp2)
        (seq (clearWork lfTmp1)
          (seq (workBinSub lfNT lfTmp2 lfTmp1 lfCmpF)
            (ifElse (fun _ ws _ ↦ decide (ws lfCmpF = .blank))
              (seq (stripZeroWork lfTmp1)
                (seq (copyWorkToIdx lfTmp1)
                  (ifElse (fun inpSym _ _ ↦ decide (inpSym = .sep))
                    (seq (workWrite lfOkF .one .stay)
                      (seq (clearIdxBlock leafK)
                        (seq (clearWork lfTmp2) (moveWork lfTmp1 lfNT))))
                    (seq (clearIdxBlock leafK)
                      (seq (clearWork lfTmp1) (clearWork lfTmp2))))))
              (seq (workWrite lfCmpF .blank .stay)
                (seq (clearWork lfTmp1) (clearWork lfTmp2))))))))
    (noop leafK)

/-- Bounded search over small `k = 0 .. K0 - 1` when `binLen n < K0`. -/
@[expose] def trySmallCands (c0 c1 : ℕ) : ℕ → TMBlock leafK
  | 0 => noop leafK
  | m + 1 =>
      seq (trySmallCands c0 c1 m)
        (ifElse (fun _ ws _ ↦ decide (ws lfOkF = .blank))
          (seq (tryCandN c0 c1)
            (ifElse (fun _ ws _ ↦ decide (ws lfOkF = .blank))
              (appendUnaryConst lfULen 1) (noop leafK)))
          (noop leafK))

/-- Recover `(n, 1^(binLen n))` from `(N, 1^(binLen N))` in `O(binLen n + 1)` steps. -/
@[expose] def findNFromLen (c0 c1 : ℕ) : TMBlock leafK :=
  let K0 := c0 + c1 + 10
  seq (tryCandN c0 c1)
    (seq
      (ifElse (fun _ ws _ ↦ decide (ws lfOkF = .blank ∧ ws lfULen ≠ .blank))
        (seq (peelOneUnary lfULen) (tryCandN c0 c1)) (noop leafK))
      (seq
        (ifElse (fun _ ws _ ↦ decide (ws lfOkF = .blank))
          (seq (clearWork lfULen) (trySmallCands c0 c1 K0)) (noop leafK))
        (workWrite lfOkF .blank .stay)))

/-- Full DCL input header parser on `leafK = 36` work tapes, parameterized by `(wE, wA0, wA1, fm)`.
Recovers `n` (`lfNT`), `1^(binLen n)` (`lfULen`), `1^B` (`lfUB` with `B = fm * (binLen n + 2)`),
`tag` (`lfTag`), `e` (`lfE`), `a'` (`lfA`), `b'` (`lfB`), leaving all other tapes blank at head `0`.
-/
@[expose] def parseDCLHeader (wE wA0 wA1 fm : ℕ) : TMBlock leafK :=
  let c0 := 4 + wE + 2 * wA0
  let c1 := 2 * wA1
  seq (binSearchLen leafK) (seq (copyIdxToWork lfNT) (seq (clearIdxBlock leafK)
    (seq (stripZeroWork lfNT) (seq (makeUnaryOfLenWork lfNT lfULen) (seq (waitUnary lfULen)
      (seq (findNFromLen c0 c1) (seq (copyWorkToIdx lfNT) (seq (idxIncAndRewind leafK)
        (seq (appendUnaryConst lfTmp1 3) (seq (copyInpSlice lfTmp1 lfTag)
          (seq (clearWork lfTmp1) (seq (appendUnaryConst lfTmp1 wE)
            (seq (copyInpSlice lfTmp1 lfE) (seq (clearWork lfTmp1)
              (seq (buildLinearUnary lfULen lfTmp1 wA0 wA1) (seq (copyInpSlice lfTmp1 lfA)
                (seq (copyInpSlice lfTmp1 lfB) (seq (clearWork lfTmp1)
                  (seq (clearIdxBlock leafK)
                    (buildLinearUnary lfULen lfUB (2 * fm) fm))))))))))))))))))))

/-- Post-header tape state produced by `parseDCLHeader` on `dclInput`. -/
@[expose] def LeafHeaderState (n fm : ℕ) (tag : DCLTag) (e a' b' wA wE : ℕ)
    (ts : RATMTapes leafK) : Prop :=
  IsBinTape (ts.workTapes lfNT) (binLen n) n ∧ ts.workHeads lfNT = 0 ∧
  IsUnaryTape (ts.workTapes lfULen) (binLen n) ∧ ts.workHeads lfULen = 0 ∧
  IsUnaryTape (ts.workTapes lfUB) (fm * (binLen n + 2)) ∧ ts.workHeads lfUB = 0 ∧
  IsBinTape (ts.workTapes lfTag) 3 tag.code ∧ ts.workHeads lfTag = 0 ∧
  IsBinTape (ts.workTapes lfE) wE e ∧ ts.workHeads lfE = 0 ∧
  IsBinTape (ts.workTapes lfA) wA a' ∧ ts.workHeads lfA = 0 ∧
  IsBinTape (ts.workTapes lfB) wA b' ∧ ts.workHeads lfB = 0 ∧
  (∀ i : Fin mtK, IsBlankTape (ts.workTapes (toLeaf i)) ∧ ts.workHeads (toLeaf i) = 0) ∧
  (IsBlankTape (ts.workTapes lfIdA) ∧ ts.workHeads lfIdA = 0) ∧
  (IsBlankTape (ts.workTapes lfIdB) ∧ ts.workHeads lfIdB = 0) ∧
  (IsBlankTape (ts.workTapes lfTmp1) ∧ ts.workHeads lfTmp1 = 0) ∧
  (IsBlankTape (ts.workTapes lfTmp2) ∧ ts.workHeads lfTmp2 = 0) ∧
  (IsBlankTape ts.idxTape ∧ ts.idxHead = 0)

/-! ### Verification of `tryCandN`, `findNFromLen`, and `parseDCLHeader` -/

private lemma workWrite_one_okF (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes leafK)
    (hohd : ts.workHeads lfOkF = 0) :
    (workWrite lfOkF .one .stay).HaltsAt inp t₀ ts 1
      (setWorkTape ts lfOkF (Function.update (ts.workTapes lfOkF) 0 .one) 0) := by
  have ha := haltsAt_workAct lfOkF (fun _ _ ↦ (.one, .stay)) inp t₀ ts
  dsimp only [workWrite] at ha ⊢
  simpa [setWorkTape, hohd, TapeMove.delta] using ha

private lemma workWrite_blank_at0 {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym) (t₀ : ℕ)
    (ts : RATMTapes k) (hnon : ∀ z : ℤ, z ≠ 0 → ts.workTapes i z = .blank)
    (hhd : ts.workHeads i = 0) :
    ∃ f', IsBlankTape f' ∧
      (workWrite i .blank .stay).HaltsAt inp t₀ ts 1 (setWorkTape ts i f' 0) := by
  let f' := Function.update (ts.workTapes i) 0 .blank
  have hf' : IsBlankTape f' := fun z ↦ by
    by_cases hz : z = 0
    · simp [f', hz]
    · simp [f', hz, hnon z hz]
  refine ⟨f', hf', ?_⟩
  have ha := haltsAt_workAct i (fun _ _ ↦ (.blank, .stay)) inp t₀ ts
  dsimp only [workWrite] at ha ⊢
  simpa [f', setWorkTape, hhd, TapeMove.delta] using ha

private lemma candStep_arith {n c0 c1 k : ℕ} (hc1 : 1 ≤ c1)
    (h : n + (c0 + c1 * binLen n) - (c0 + c1 * k) = n)
    (hle : c0 + c1 * k ≤ n + (c0 + c1 * binLen n)) :
    k = binLen n := by
  have heq : c0 + c1 * k = c0 + c1 * binLen n := by omega
  have hmul : c1 * k = c1 * binLen n := by omega
  exact Nat.eq_of_mul_eq_mul_left hc1 hmul

private lemma isBinTape_nonblank {f : ℤ → RATMSym} {w x : ℕ} (h : IsBinTape f w x) :
    ∀ j : ℕ, j < w → f j ≠ .blank := by
  intro j hj
  rcases h.1 j hj with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma haltsWith_clearIdxBlock_to {k : ℕ} (inp : ℕ → RATMSym) (t₀ w : ℕ)
    (base : RATMTapes k) (f : ℤ → RATMSym)
    (hnon : ∀ j : ℕ, j < w → f j ≠ .blank)
    (hout : ∀ z : ℤ, z < 0 ∨ (w : ℤ) ≤ z → f z = .blank)
    (hiblank : IsBlankTape base.idxTape) (hihd : base.idxHead = 0) :
    (clearIdxBlock k).HaltsWith inp t₀ (setIdxTape base f 0) (4 * w + 5) base := by
  obtain ⟨f', hf', s, hs, ha⟩ := haltsWith_clearIdxBlock inp t₀ w (setIdxTape base f 0)
    (fun j hj ↦ by simpa [setIdxTape] using hnon j hj)
    (fun z hz ↦ by simpa [setIdxTape] using hout z hz) (by simp [setIdxTape])
  rw [setIdxTape_setIdxTape, setIdxTape_self base f' (isBlankTape_eq hf' hiblank) 0 hihd.symm] at ha
  exact ⟨s, hs, ha⟩

private lemma haltsWith_clearWork_blank {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym) (t₀ : ℕ)
    (base : RATMTapes k) (f : ℤ → RATMSym)
    (hf : ∀ z : ℤ, z ≠ 0 → f z = .blank)
    (hbase : IsBlankTape (base.workTapes i)) (hhd : base.workHeads i = 0) :
    (workWrite i .blank .stay).HaltsWith inp t₀ (setWorkTape base i f 0) 1 base := by
  obtain ⟨f', hf', ha⟩ := workWrite_blank_at0 i inp t₀ (setWorkTape base i f 0)
    (fun z hz ↦ by simp [setWorkTape, Function.update, hf z hz])
    (by simp [setWorkTape, Function.update])
  rw [setWorkTape_overwrite, setWorkTape_blank_eq base i f' hf' hbase hhd] at ha
  exact ⟨1, le_rfl, ha⟩

private def CandInv (inp : ℕ → RATMSym) (n c0 c1 wN N k : ℕ) (found : Bool)
    (ts : RATMTapes leafK) : Prop :=
  (if found then IsBinTape (ts.workTapes lfNT) (binLen n) n ∧ k = binLen n
    else IsBinTape (ts.workTapes lfNT) wN N) ∧
  ts.workHeads lfNT = 0 ∧
  IsUnaryTape (ts.workTapes lfULen) k ∧ ts.workHeads lfULen = 0 ∧
  (if found then ∀ z : ℤ, ts.workTapes lfOkF z = if z = 0 then .one else .blank
    else IsBlankTape (ts.workTapes lfOkF)) ∧
  ts.workHeads lfOkF = 0 ∧
  IsBlankTape (ts.workTapes lfCmpF) ∧ ts.workHeads lfCmpF = 0 ∧
  IsBlankTape (ts.workTapes lfTmp1) ∧ ts.workHeads lfTmp1 = 0 ∧
  IsBlankTape (ts.workTapes lfTmp2) ∧ ts.workHeads lfTmp2 = 0 ∧
  IsBlankTape ts.idxTape ∧ ts.idxHead = 0 ∧
  N = n + (c0 + c1 * binLen n) ∧ 1 ≤ c1 ∧
  (∀ j, inp j = .sep ↔ j = n)

/-- Explicit step bound for `tryCandN c0 c1`. -/
@[expose] def tryCandNBound (c0 c1 L k : ℕ) : ℕ :=
  60 * (L + c0 + c1 * k) + c1 * (4 * (c0 + c1 * k) + 6 * k + 10) + 130

private theorem haltsWith_tryCandN {inp : ℕ → RATMSym} {n c0 c1 wN N k : ℕ} {found : Bool}
    (t₀ : ℕ) (ht0 : binLen N ≤ t₀) (hwN : wN ≤ binLen N + 1) (ts : RATMTapes leafK)
    (hinv : CandInv inp n c0 c1 wN N k found ts) :
    ∃ ts',
      let found' := found || decide (k = binLen n)
      CandInv inp n c0 c1 wN N k found' ts' ∧
      (∀ i : Fin leafK, i ≠ lfNT → i ≠ lfOkF →
        ts'.workTapes i = ts.workTapes i ∧ ts'.workHeads i = ts.workHeads i) ∧
      (tryCandN c0 c1).HaltsWith inp t₀ ts (tryCandNBound c0 c1 (binLen N) k) ts' := by
  rcases hinv with ⟨hNT, hNThd, hUL, hULhd, hOkF, hOkFhd, hCmp, hCmphd, hT1, hT1hd, hT2, hT2hd,
    hIdx, hIdxhd, hN_eq, hc1_pos, hsep⟩
  by_cases hfd : found = true
  · subst hfd
    dsimp only [Bool.true_or]
    simp only [ite_true] at hOkF
    have hcond : (fun _ (ws : Fin leafK → RATMSym) _ ↦ decide (ws lfOkF = .blank))
        (inp (readIdxAddr (t₀ + 1) ts.idxTape))
        (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead) = false := by
      simp [hOkF 0, hOkFhd]
    refine ⟨ts, ⟨hNT, hNThd, hUL, hULhd, hOkF, hOkFhd, hCmp, hCmphd, hT1, hT1hd, hT2, hT2hd,
      hIdx, hIdxhd, hN_eq, hc1_pos, hsep⟩, fun _ _ _ ↦ ⟨rfl, rfl⟩, ?_⟩
    exact haltsWith_mono (haltsWith_ifElse_false hcond (haltsWith_noop inp (t₀ + 1) ts))
      (by dsimp [tryCandNBound]; omega)
  · have hfd' : found = false := Bool.eq_false_iff.mpr hfd
    subst hfd'
    dsimp only [Bool.false_or]
    simp only [Bool.false_eq_true, ite_false] at hNT hOkF
    have hcond : (fun _ (ws : Fin leafK → RATMSym) _ ↦ decide (ws lfOkF = .blank))
        (inp (readIdxAddr (t₀ + 1) ts.idxTape))
        (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead) = true := by
      simp [hOkF _]
    let S := c0 + c1 * k
    obtain ⟨f_u1, hf_u1, s1, hs1_le, ha1⟩ :=
      haltsWith_buildLinearUnary (by decide : lfULen ≠ lfTmp1) inp (t₀ + 1) c0 c1 k ts
        (fun j hj ↦ by simp [hUL.1 j hj])
        (by simp [hUL.2 (-1) (Or.inl (by decide))])
        (by simp [hUL.2 (k : ℤ) (Or.inr le_rfl)]) hULhd hT1 hT1hd
    rw [setWorkTape_swap_unchanged (by decide : lfTmp1 ≠ lfULen) ts f_u1 0 hULhd] at ha1
    let ts1 := setWorkTape ts lfTmp1 f_u1 0
    obtain ⟨wS, f_s, hwS_le, hf_s, s2, hs2_le, ha2⟩ :=
      haltsWith_workUnaryToBin (by decide : lfTmp1 ≠ lfTmp2) inp (t₀ + 1 + s1) S ts1 hf_u1
        (by simp [ts1])
        (by dsimp only [ts1]; rw [workTapes_setWorkTape_ne (by decide)]; exact hT2)
        (by dsimp only [ts1]; rw [workHeads_setWorkTape_ne (by decide)]; exact hT2hd)
    rw [setWorkTape_swap_unchanged (by decide : lfTmp2 ≠ lfTmp1) ts1 f_s 0
      (by dsimp only [ts1]; rw [workHeads_setWorkTape_self])] at ha2
    let ts3 := setWorkTape ts lfTmp2 f_s 0
    have hts2_eq : setWorkTape ts1 lfTmp2 f_s 0 = setWorkTape ts3 lfTmp1 f_u1 0 :=
      setWorkTape_comm (by decide : lfTmp1 ≠ lfTmp2) ts f_u1 0 f_s 0
    rw [hts2_eq] at ha2
    obtain ⟨s3, hs3_le, ha3⟩ := haltsWith_clearUnary lfTmp1 inp (t₀ + 1 + s1 + s2) S ts3 f_u1 hf_u1
      (by dsimp only [ts3]; rw [workTapes_setWorkTape_ne (by decide)]; exact hT1)
      (by dsimp only [ts3]; rw [workHeads_setWorkTape_ne (by decide)]; exact hT1hd)
    obtain ⟨f_d, res, hd_bits, hd_out, hres_iff, hsub_bin, s4, hs4_le, ha4⟩ :=
      haltsWith_workBinSub (by decide : lfNT ≠ lfTmp2) (by decide : lfNT ≠ lfTmp1)
        (by decide : lfNT ≠ lfCmpF) (by decide : lfTmp2 ≠ lfTmp1)
        (by decide : lfTmp2 ≠ lfCmpF) (by decide : lfTmp1 ≠ lfCmpF)
        inp (t₀ + 1 + s1 + s2 + s3) wN wS N S ts3
        (by dsimp only [ts3]; rw [workTapes_setWorkTape_ne (by decide)]; exact hNT)
        (by dsimp only [ts3]; rw [workHeads_setWorkTape_ne (by decide)]; exact hNThd)
        (by simp [ts3, hf_s]) (by simp [ts3])
        (by dsimp only [ts3]; rw [workTapes_setWorkTape_ne (by decide)]; exact hT1)
        (by dsimp only [ts3]; rw [workHeads_setWorkTape_ne (by decide)]; exact hT1hd)
        (by dsimp only [ts3]; rw [workTapes_setWorkTape_ne (by decide)]; exact hCmp)
        (by dsimp only [ts3]; rw [workHeads_setWorkTape_ne (by decide)]; exact hCmphd)
    by_cases hle : S ≤ N
    · have hres_b : res = .blank := hres_iff.mpr hle
      have hf_d_bin : IsBinTape f_d (max wN wS) (N - S) := hsub_bin hle
      let ts4' := setWorkTape ts3 lfTmp1 f_d 0
      have hts4_eq : setWorkTape ts4' lfCmpF (Function.update (ts3.workTapes lfCmpF) 0 res) 0 =
          ts4' := by
        rw [hres_b]
        have hcmp3 : IsBlankTape (ts3.workTapes lfCmpF) := by
          dsimp only [ts3]; rw [workTapes_setWorkTape_ne (by decide)]; exact hCmp
        have hupd : Function.update (ts3.workTapes lfCmpF) 0 .blank = ts3.workTapes lfCmpF := by
          funext z; by_cases hz : z = 0 <;> simp [hz, hcmp3 _]
        rw [hupd]
        exact setWorkTape_self ts4' lfCmpF (ts3.workTapes lfCmpF)
          (by dsimp only [ts4']
              rw [workTapes_setWorkTape_ne (by decide : lfCmpF ≠ lfTmp1)]) 0
          (by dsimp only [ts4', ts3]
              rw [workHeads_setWorkTape_ne (by decide : lfCmpF ≠ lfTmp1),
                workHeads_setWorkTape_ne (by decide : lfCmpF ≠ lfTmp2)]
              exact hCmphd.symm)
      rw [hts4_eq] at ha4
      have hc_eq : (fun _ (ws : Fin leafK → RATMSym) _ ↦ decide (ws lfCmpF = .blank))
          (inp (readIdxAddr (t₀ + 1 + s1 + s2 + s3 + s4 + 1) ts4'.idxTape))
          (fun i ↦ ts4'.workTapes i (ts4'.workHeads i)) (ts4'.idxTape ts4'.idxHead) = true := by
        simp [ts4', ts3, workTapes_setWorkTape_ne (by decide : lfCmpF ≠ lfTmp1),
          workTapes_setWorkTape_ne (by decide : lfCmpF ≠ lfTmp2),
          workHeads_setWorkTape_ne (by decide : lfCmpF ≠ lfTmp1),
          workHeads_setWorkTape_ne (by decide : lfCmpF ≠ lfTmp2), hCmphd, hCmp _]
      obtain ⟨f_cand, hf_cand, s5, hs5_le, ha5⟩ :=
        haltsWith_stripZeroWork lfTmp1 inp (t₀ + 1 + s1 + s2 + s3 + s4 + 1) (max wN wS) (N - S)
          ts4' (by simp [ts4', hf_d_bin]) (by simp [ts4'])
      rw [setWorkTape_setWorkTape] at ha5
      let ts5 := setWorkTape ts3 lfTmp1 f_cand 0
      obtain ⟨f_idx, _, hf_idx_bin, s6, hs6_le, ha6⟩ :=
        haltsWith_copyWorkToIdx lfTmp1 inp (t₀ + 1 + s1 + s2 + s3 + s4 + 1 + s5)
          (binLen (N - S)) (N - S) ts5
          (by simp [ts5, hf_cand]) (by simp [ts5]) hIdx hIdxhd
      let ts6 := setIdxTape ts5 f_idx 0
      have hbl_cand : binLen (N - S) ≤ binLen N := binLen_mono (Nat.sub_le N S)
      have hread : readIdxAddr (t₀ + 1 + s1 + s2 + s3 + s4 + 1 + s5 + s6 + 1) ts6.idxTape =
          N - S :=
        readIdxAddr_of_isBinTape hf_idx_bin (by omega)
      by_cases hcand_n : N - S = n
      · have hk_eq : k = binLen n := candStep_arith hc1_pos (by simpa [hN_eq] using hcand_n)
          (by omega)
        have hc_sep : (fun inpSym (_ : Fin leafK → RATMSym) _ ↦ decide (inpSym = .sep))
            (inp (readIdxAddr (t₀ + 1 + s1 + s2 + s3 + s4 + 1 + s5 + s6 + 1) ts6.idxTape))
            (fun i ↦ ts6.workTapes i (ts6.workHeads i)) (ts6.idxTape ts6.idxHead) = true := by
          rw [hread, hcand_n]; simp [(hsep n).mpr rfl]
        have ha7 := workWrite_one_okF inp (t₀ + 1 + s1 + s2 + s3 + s4 + 1 + s5 + s6 + 1) ts6
          (by simp only [ts6, ts5, ts3, workHeads_setIdxTape,
            workHeads_setWorkTape_ne (by decide : lfOkF ≠ lfTmp1),
            workHeads_setWorkTape_ne (by decide : lfOkF ≠ lfTmp2)]; exact hOkFhd)
        let f_ok1 : ℤ → RATMSym := Function.update (fun _ ↦ .blank) 0 .one
        have hok_upd : Function.update (ts6.workTapes lfOkF) 0 .one = f_ok1 := by
          have hok6 : IsBlankTape (ts6.workTapes lfOkF) := by
            simp only [ts6, ts5, ts3, workTapes_setIdxTape,
              workTapes_setWorkTape_ne (by decide : lfOkF ≠ lfTmp1),
              workTapes_setWorkTape_ne (by decide : lfOkF ≠ lfTmp2)]; exact hOkF
          funext z; by_cases hz : z = 0 <;> simp [f_ok1, hz, hok6 _]
        rw [hok_upd] at ha7
        let ts_base := setWorkTape ts lfOkF f_ok1 0
        let ts_ok := setWorkTape ts_base lfTmp1 f_cand 0
        have hts7_eq : setWorkTape ts6 lfOkF f_ok1 0 =
            setIdxTape (setWorkTape ts_ok lfTmp2 f_s 0) f_idx 0 := by
          dsimp only [ts6, ts5, ts3, ts_ok, ts_base]; rw [setWorkTape_setIdxTape_comm]; congr 1
          rw [setWorkTape_comm (by decide : lfTmp1 ≠ lfOkF),
            setWorkTape_comm (by decide : lfTmp2 ≠ lfOkF),
            setWorkTape_comm (by decide : lfTmp2 ≠ lfTmp1)]
        rw [hts7_eq] at ha7
        obtain ⟨s8, hs8_le, ha8⟩ := haltsWith_clearIdxBlock_to inp
          (t₀ + 1 + s1 + s2 + s3 + s4 + 1 + s5 + s6 + 1 + 1) (binLen (N - S))
          (setWorkTape ts_ok lfTmp2 f_s 0) f_idx
          (isBinTape_nonblank hf_idx_bin) hf_idx_bin.2.1 hIdx hIdxhd
        obtain ⟨s9, hs9_le, ha9⟩ := haltsWith_clearBin lfTmp2 inp
          (t₀ + 1 + s1 + s2 + s3 + s4 + 1 + s5 + s6 + 1 + 1 + s8) wS S ts_ok f_s hf_s
          (by simp [ts_ok, ts_base, hT2, show lfTmp2 ≠ lfTmp1 by decide,
            show lfTmp2 ≠ lfOkF by decide])
          (by simp [ts_ok, ts_base, hT2hd, show lfTmp2 ≠ lfTmp1 by decide,
            show lfTmp2 ≠ lfOkF by decide])
        have hf_cand_n : IsBinTape f_cand (binLen n) n := by simpa [hcand_n] using hf_cand
        obtain ⟨f_t1_clr, f_n_fin, ht1_clr, hn_fin, s10, hs10_le, ha10⟩ :=
          haltsWith_moveWork (by decide : lfTmp1 ≠ lfNT) inp
            (t₀ + 1 + s1 + s2 + s3 + s4 + 1 + s5 + s6 + 1 + 1 + s8 + s9)
            (binLen n) wN n ts_ok (by simp [ts_ok, hf_cand_n]) (by simp [ts_ok])
            (fun j hj ↦ by simp [ts_ok, ts_base, show lfNT ≠ lfTmp1 by decide,
              show lfNT ≠ lfOkF by decide, isBinTape_nonblank hNT j hj])
            (fun z hz ↦ by simp [ts_ok, ts_base, show lfNT ≠ lfTmp1 by decide,
              show lfNT ≠ lfOkF by decide, hNT.2.1 z hz])
            (by simp [ts_ok, ts_base, show lfNT ≠ lfTmp1 by decide,
              show lfNT ≠ lfOkF by decide, hNThd])
        have hfin_eq : setWorkTape (setWorkTape ts_ok lfNT f_n_fin 0) lfTmp1 f_t1_clr 0 =
            setWorkTape ts_base lfNT f_n_fin 0 := by
          dsimp only [ts_ok, ts_base]
          rw [setWorkTape_comm (by decide : lfNT ≠ lfTmp1), setWorkTape_setWorkTape,
            setWorkTape_blank_eq _ lfTmp1 f_t1_clr ht1_clr
              (by rw [workTapes_setWorkTape_ne (by decide)]; exact hT1)
              (by rw [workHeads_setWorkTape_ne (by decide)]; exact hT1hd)]
        rw [hfin_eq] at ha10
        let ts_fin := setWorkTape ts_base lfNT f_n_fin 0
        have hcond_eq : decide (k = binLen n) = true := by simp [hk_eq]
        rw [hcond_eq]
        refine ⟨ts_fin, ?_, ?_, ?_⟩
        · have hne2 : ∀ j : Fin leafK, j ≠ lfNT → j ≠ lfOkF →
              ts_fin.workTapes j = ts.workTapes j ∧ ts_fin.workHeads j = ts.workHeads j :=
            fun j hj1 hj2 ↦ by
              dsimp only [ts_fin, ts_base]
              rw [workTapes_setWorkTape_ne hj1, workTapes_setWorkTape_ne hj2,
                workHeads_setWorkTape_ne hj1, workHeads_setWorkTape_ne hj2]
              exact ⟨rfl, rfl⟩
          have hUL' := hne2 lfULen (by decide) (by decide)
          have hCmp' := hne2 lfCmpF (by decide) (by decide)
          have hT1' := hne2 lfTmp1 (by decide) (by decide)
          have hT2' := hne2 lfTmp2 (by decide) (by decide)
          refine ⟨⟨by simp [ts_fin, hn_fin], hk_eq⟩, by simp [ts_fin],
            hUL'.1 ▸ hUL, hUL'.2 ▸ hULhd,
            fun z ↦ by
              dsimp only [ts_fin, ts_base]; rw [workTapes_setWorkTape_ne (by decide)]
              simp [setWorkTape, Function.update, f_ok1],
            by dsimp only [ts_fin, ts_base]
               rw [workHeads_setWorkTape_ne (by decide), workHeads_setWorkTape_self],
            hCmp'.1 ▸ hCmp, hCmp'.2 ▸ hCmphd, hT1'.1 ▸ hT1, hT1'.2 ▸ hT1hd,
            hT2'.1 ▸ hT2, hT2'.2 ▸ hT2hd, hIdx, hIdxhd, hN_eq, hc1_pos, hsep⟩
        · intro i hi1 hi2
          dsimp only [ts_fin, ts_base]
          rw [workTapes_setWorkTape_ne hi1, workTapes_setWorkTape_ne hi2,
            workHeads_setWorkTape_ne hi1, workHeads_setWorkTape_ne hi2]
          exact ⟨rfl, rfl⟩
        · have hsep_if := haltsAt_ifElse_true
            (B := seq (clearIdxBlock leafK) (seq (clearWork lfTmp1) (clearWork lfTmp2)))
            (cond := fun inpSym _ _ ↦ decide (inpSym = .sep))
            hc_sep (haltsAt_seq ha7 (haltsAt_seq ha8 (haltsAt_seq ha9 ha10)))
          have hcmp_if := haltsAt_ifElse_true
            (B := seq (workWrite lfCmpF .blank .stay) (seq (clearWork lfTmp1) (clearWork lfTmp2)))
            (cond := fun _ ws _ ↦ decide (ws lfCmpF = .blank))
            hc_eq (haltsAt_seq ha5 (haltsAt_seq ha6 hsep_if))
          have htop := haltsAt_ifElse_true (B := noop leafK)
            (cond := fun _ ws _ ↦ decide (ws lfOkF = .blank))
            hcond (haltsAt_seq ha1 (haltsAt_seq ha2 (haltsAt_seq ha3 (haltsAt_seq ha4 hcmp_if))))
          refine ⟨_, ?_, htop⟩
          have hbl_n : binLen n ≤ binLen N := by rw [← hcand_n]; exact hbl_cand
          have hmax : max wN wS ≤ binLen N + 1 + S := by omega
          dsimp only [tryCandNBound]; omega
      · have hk_ne : k ≠ binLen n := by
          intro hk; apply hcand_n; dsimp only [S]; rw [hk, hN_eq]; omega
        have hc_sep : (fun inpSym (_ : Fin leafK → RATMSym) _ ↦ decide (inpSym = .sep))
            (inp (readIdxAddr (t₀ + 1 + s1 + s2 + s3 + s4 + 1 + s5 + s6 + 1) ts6.idxTape))
            (fun i ↦ ts6.workTapes i (ts6.workHeads i)) (ts6.idxTape ts6.idxHead) = false := by
          rw [hread]; simp [hsep (N - S), hcand_n]
        obtain ⟨s7, hs7_le, ha7⟩ := haltsWith_clearIdxBlock_to inp
          (t₀ + 1 + s1 + s2 + s3 + s4 + 1 + s5 + s6 + 1) (binLen (N - S)) ts5 f_idx
          (isBinTape_nonblank hf_idx_bin) hf_idx_bin.2.1 hIdx hIdxhd
        obtain ⟨s8, hs8_le, ha8⟩ := haltsWith_clearBin lfTmp1 inp
          (t₀ + 1 + s1 + s2 + s3 + s4 + 1 + s5 + s6 + 1 + s7) (binLen (N - S)) (N - S)
          ts3 f_cand hf_cand
          (by dsimp only [ts3]; rw [workTapes_setWorkTape_ne (by decide)]; exact hT1)
          (by dsimp only [ts3]; rw [workHeads_setWorkTape_ne (by decide)]; exact hT1hd)
        obtain ⟨s9, hs9_le, ha9⟩ := haltsWith_clearBin lfTmp2 inp
          (t₀ + 1 + s1 + s2 + s3 + s4 + 1 + s5 + s6 + 1 + s7 + s8) wS S
          ts f_s hf_s hT2 hT2hd
        have hcond_eq : decide (k = binLen n) = false := by simp [hk_ne]
        rw [hcond_eq]
        refine ⟨ts, ⟨hNT, hNThd, hUL, hULhd, hOkF, hOkFhd, hCmp, hCmphd, hT1, hT1hd, hT2, hT2hd,
          hIdx, hIdxhd, hN_eq, hc1_pos, hsep⟩, fun _ _ _ ↦ ⟨rfl, rfl⟩, ?_⟩
        have hsep_if := haltsAt_ifElse_false
          (A := seq (workWrite lfOkF .one .stay)
            (seq (clearIdxBlock leafK) (seq (clearWork lfTmp2) (moveWork lfTmp1 lfNT))))
          (cond := fun inpSym _ _ ↦ decide (inpSym = .sep))
          hc_sep (haltsAt_seq ha7 (haltsAt_seq ha8 ha9))
        have hcmp_if := haltsAt_ifElse_true
          (B := seq (workWrite lfCmpF .blank .stay) (seq (clearWork lfTmp1) (clearWork lfTmp2)))
          (cond := fun _ ws _ ↦ decide (ws lfCmpF = .blank))
          hc_eq (haltsAt_seq ha5 (haltsAt_seq ha6 hsep_if))
        have htop := haltsAt_ifElse_true (B := noop leafK)
          (cond := fun _ ws _ ↦ decide (ws lfOkF = .blank))
          hcond (haltsAt_seq ha1 (haltsAt_seq ha2 (haltsAt_seq ha3 (haltsAt_seq ha4 hcmp_if))))
        refine ⟨_, ?_, htop⟩
        have hmax : max wN wS ≤ binLen N + 1 + S := by omega
        dsimp only [tryCandNBound]; omega
    · have hS_gt : N < S := Nat.lt_of_not_le hle
      have hres_ne : res ≠ .blank := fun hb ↦ hle (hres_iff.mp hb)
      have hk_ne : k ≠ binLen n := by
        intro hk; dsimp only [S] at hS_gt; rw [hk] at hS_gt; omega
      let ts4 := setWorkTape (setWorkTape ts3 lfTmp1 f_d 0) lfCmpF
        (Function.update (ts3.workTapes lfCmpF) 0 res) 0
      have hc_eq : (fun _ (ws : Fin leafK → RATMSym) _ ↦ decide (ws lfCmpF = .blank))
          (inp (readIdxAddr (t₀ + 1 + s1 + s2 + s3 + s4 + 1) ts4.idxTape))
          (fun i ↦ ts4.workTapes i (ts4.workHeads i)) (ts4.idxTape ts4.idxHead) = false := by
        simp [ts4, setWorkTape, hres_ne]
      obtain ⟨s5, hs5_le, ha5⟩ := haltsWith_clearWork_blank lfCmpF inp
        (t₀ + 1 + s1 + s2 + s3 + s4 + 1) (setWorkTape ts3 lfTmp1 f_d 0)
        (Function.update (ts3.workTapes lfCmpF) 0 res)
        (fun z hz ↦ by
          dsimp only [ts3]; rw [Function.update_of_ne hz, workTapes_setWorkTape_ne (by decide)]
          exact hCmp z)
        (by dsimp only [ts3]
            rw [workTapes_setWorkTape_ne (by decide), workTapes_setWorkTape_ne (by decide)]
            exact hCmp)
        (by dsimp only [ts3]
            rw [workHeads_setWorkTape_ne (by decide), workHeads_setWorkTape_ne (by decide)]
            exact hCmphd)
      obtain ⟨s6, hs6_le, ha6⟩ := haltsWith_clearNonBlank lfTmp1 inp
        (t₀ + 1 + s1 + s2 + s3 + s4 + 1 + s5) (max wN wS) ts3 f_d
        (fun j hj ↦ by rcases hd_bits j hj with h | h <;> simp [h])
        (fun z hz ↦ hd_out z (by omega))
        (by dsimp only [ts3]; rw [workTapes_setWorkTape_ne (by decide)]; exact hT1)
        (by dsimp only [ts3]; rw [workHeads_setWorkTape_ne (by decide)]; exact hT1hd)
      obtain ⟨s7, hs7_le, ha7⟩ := haltsWith_clearBin lfTmp2 inp
        (t₀ + 1 + s1 + s2 + s3 + s4 + 1 + s5 + s6) wS S ts f_s hf_s hT2 hT2hd
      have hcond_eq : decide (k = binLen n) = false := by simp [hk_ne]
      rw [hcond_eq]
      refine ⟨ts, ⟨hNT, hNThd, hUL, hULhd, hOkF, hOkFhd, hCmp, hCmphd, hT1, hT1hd, hT2, hT2hd,
        hIdx, hIdxhd, hN_eq, hc1_pos, hsep⟩, fun _ _ _ ↦ ⟨rfl, rfl⟩, ?_⟩
      have hcmp_if := haltsAt_ifElse_false
        (A := seq (stripZeroWork lfTmp1) (seq (copyWorkToIdx lfTmp1)
          (ifElse (fun inpSym _ _ ↦ decide (inpSym = .sep))
            (seq (workWrite lfOkF .one .stay)
              (seq (clearIdxBlock leafK) (seq (clearWork lfTmp2) (moveWork lfTmp1 lfNT))))
            (seq (clearIdxBlock leafK) (seq (clearWork lfTmp1) (clearWork lfTmp2))))))
        (cond := fun _ ws _ ↦ decide (ws lfCmpF = .blank))
        hc_eq (haltsAt_seq ha5 (haltsAt_seq ha6 ha7))
      have htop := haltsAt_ifElse_true (B := noop leafK)
        (cond := fun _ ws _ ↦ decide (ws lfOkF = .blank))
        hcond (haltsAt_seq ha1 (haltsAt_seq ha2 (haltsAt_seq ha3 (haltsAt_seq ha4 hcmp_if))))
      refine ⟨_, ?_, htop⟩
      have hmax : max wN wS ≤ binLen N + 1 + S := by omega
      dsimp only [tryCandNBound]; omega

private theorem tryCandNBound_mono {c0 c1 L k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    tryCandNBound c0 c1 L k₁ ≤ tryCandNBound c0 c1 L k₂ := by
  dsimp only [tryCandNBound]; gcongr

private theorem smallCandsBound_step (c0 c1 L k : ℕ) :
    k * (tryCandNBound c0 c1 L k + 4 * k + 20) + (tryCandNBound c0 c1 L k + 4 * k + 20) ≤
      (k + 1) * (tryCandNBound c0 c1 L (k + 1) + 4 * (k + 1) + 20) := by
  have hm := tryCandNBound_mono (c0 := c0) (c1 := c1) (L := L) (by omega : k ≤ k + 1)
  have hle := Nat.mul_le_mul_left k (show tryCandNBound c0 c1 L k + 4 * k + 20 ≤
    tryCandNBound c0 c1 L (k + 1) + 4 * (k + 1) + 20 by omega)
  have hmul : (k + 1) * (tryCandNBound c0 c1 L (k + 1) + 4 * (k + 1) + 20) =
      k * (tryCandNBound c0 c1 L (k + 1) + 4 * (k + 1) + 20) +
      (tryCandNBound c0 c1 L (k + 1) + 4 * (k + 1) + 20) := by ring
  omega

private theorem haltsWith_trySmallCands {inp : ℕ → RATMSym} {n c0 c1 wN N : ℕ}
    (t₀ : ℕ) (ht0 : binLen N ≤ t₀) (hwN : wN ≤ binLen N + 1) :
    ∀ (m : ℕ) (found : Bool) (k : ℕ) (ts : RATMTapes leafK),
      (if found then k = binLen n else k = 0) →
      CandInv inp n c0 c1 wN N k found ts →
      ∃ found' k' ts',
        found' = (found || decide (binLen n < m)) ∧
        (if found' then k' = binLen n else k' = m) ∧
        CandInv inp n c0 c1 wN N k' found' ts' ∧
        (∀ i : Fin leafK, i ≠ lfNT → i ≠ lfULen → i ≠ lfOkF →
          ts'.workTapes i = ts.workTapes i ∧ ts'.workHeads i = ts.workHeads i) ∧
        (trySmallCands c0 c1 m).HaltsWith inp t₀ ts
          (m * (tryCandNBound c0 c1 (binLen N) m + 4 * m + 20)) ts'
  | 0, found, k, ts, hk, hinv => by
      refine ⟨found, k, ts, by simp, by simpa using hk, hinv, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, ?_⟩
      simpa [trySmallCands] using haltsWith_noop inp t₀ ts
  | m + 1, found, k, ts, hk, hinv => by
      obtain ⟨found1, k1, ts1, hfd1, hk1, hinv1, hpres1, s1, hs1_le, ha1⟩ :=
        haltsWith_trySmallCands t₀ ht0 hwN m found k ts hk hinv
      by_cases hfound1 : found1 = true
      · subst hfound1
        have hcond : (fun _ (ws : Fin leafK → RATMSym) _ ↦ decide (ws lfOkF = .blank))
            (inp (readIdxAddr (t₀ + s1 + 1) ts1.idxTape))
            (fun i ↦ ts1.workTapes i (ts1.workHeads i)) (ts1.idxTape ts1.idxHead) = false := by
          rcases hinv1 with ⟨_, _, _, _, hOkF, hOkFhd, _⟩
          simp only [ite_true] at hOkF; simp [hOkF 0, hOkFhd]
        have hif : (ifElse (fun _ ws _ ↦ decide (ws lfOkF = .blank))
            (seq (tryCandN c0 c1)
              (ifElse (fun _ ws _ ↦ decide (ws lfOkF = .blank))
                (appendUnaryConst lfULen 1) (noop leafK)))
            (noop leafK)).HaltsAt inp (t₀ + s1) ts1 1 ts1 :=
          haltsAt_ifElse_false hcond (haltsAt_noop inp (t₀ + s1 + 1) ts1)
        have hseq := haltsAt_seq ha1 hif
        have hfd' : found || decide (binLen n < m + 1) = true := by
          have : found = true ∨ binLen n < m := by
            simpa [Bool.or_eq_true, decide_eq_true_eq] using hfd1.symm
          rcases this with hf | hlt
          · simp [hf]
          · simp [Nat.lt_succ_of_lt hlt]
        refine ⟨true, k1, ts1, hfd'.symm, hk1, hinv1, hpres1, s1 + 1, ?_, hseq⟩
        have := smallCandsBound_step c0 c1 (binLen N) m
        have : 1 ≤ tryCandNBound c0 c1 (binLen N) m + 4 * m + 20 := by
          dsimp [tryCandNBound]; omega
        omega
      · have hfound1' : found1 = false := Bool.eq_false_iff.mpr hfound1
        subst hfound1'; have hk1_m : k1 = m := hk1; subst hk1_m
        have hcond1 : (fun _ (ws : Fin leafK → RATMSym) _ ↦ decide (ws lfOkF = .blank))
            (inp (readIdxAddr (t₀ + s1 + 1) ts1.idxTape))
            (fun i ↦ ts1.workTapes i (ts1.workHeads i)) (ts1.idxTape ts1.idxHead) = true := by
          rcases hinv1 with ⟨_, _, _, _, hOkF, hOkFhd, _⟩; simp [hOkF _]
        obtain ⟨ts2, hinv2, hpres2, s2, hs2_le, ha2⟩ :=
          haltsWith_tryCandN (t₀ + s1 + 1) (by omega) hwN ts1 hinv1
        by_cases hm_eq : k1 = binLen n
        · have hcond2 : (fun _ (ws : Fin leafK → RATMSym) _ ↦ decide (ws lfOkF = .blank))
              (inp (readIdxAddr (t₀ + s1 + 1 + s2 + 1) ts2.idxTape))
              (fun i ↦ ts2.workTapes i (ts2.workHeads i)) (ts2.idxTape ts2.idxHead) = false := by
            rcases hinv2 with ⟨_, _, _, _, hOkF, hOkFhd, _⟩
            simp [hm_eq] at hOkF; simp [hOkF, hOkFhd]
          have hif2 := haltsAt_ifElse_false (cond := fun _ ws _ ↦ decide (ws lfOkF = .blank))
            (A := appendUnaryConst lfULen 1) hcond2 (haltsAt_noop inp (t₀ + s1 + 1 + s2 + 1) ts2)
          have hif1 := haltsAt_ifElse_true (B := noop leafK)
            (cond := fun _ ws _ ↦ decide (ws lfOkF = .blank)) hcond1 (haltsAt_seq ha2 hif2)
          have hfd' : found || decide (binLen n < k1 + 1) = true := by simp [hm_eq]
          refine ⟨true, k1, ts2, hfd'.symm, by simp [hm_eq], by simpa [hm_eq] using hinv2,
            fun i hi1 hi2 hi3 ↦ ?_, s1 + (1 + (s2 + 1)), ?_, haltsAt_seq ha1 hif1⟩
          · exact ⟨(hpres2 i hi1 hi3).1.trans (hpres1 i hi1 hi2 hi3).1,
              (hpres2 i hi1 hi3).2.trans (hpres1 i hi1 hi2 hi3).2⟩
          · have := smallCandsBound_step c0 c1 (binLen N) k1
            have : 2 ≤ tryCandNBound c0 c1 (binLen N) k1 + 4 * k1 + 20 := by
              dsimp [tryCandNBound]; omega
            omega
        · have hcond2 : (fun _ (ws : Fin leafK → RATMSym) _ ↦ decide (ws lfOkF = .blank))
              (inp (readIdxAddr (t₀ + s1 + 1 + s2 + 1) ts2.idxTape))
              (fun i ↦ ts2.workTapes i (ts2.workHeads i)) (ts2.idxTape ts2.idxHead) = true := by
            rcases hinv2 with ⟨_, _, _, _, hOkF, hOkFhd, _⟩
            simp [hm_eq] at hOkF; simp [hOkF _]
          rcases hinv2 with ⟨hNT2, hNThd2, hUL2, hULhd2, hOkF2, hOkFhd2, hCmp2, hCmphd2,
            hT12, hT1hd2, hT22, hT2hd2, hIdx2, hIdxhd2, hN2, hc12, hsep2⟩
          simp only [decide_eq_false hm_eq, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            at hNT2 hOkF2
          obtain ⟨f_u', hf_u', s3, hs3_le, ha3⟩ := haltsWith_appendUnaryConst lfULen 1 inp
            (t₀ + s1 + 1 + s2 + 1) k1 ts2 hUL2 hULhd2
          let ts3 := setWorkTape ts2 lfULen f_u' 0
          have hk3 : ∀ j : Fin leafK, j ≠ lfULen →
              ts3.workTapes j = ts2.workTapes j ∧ ts3.workHeads j = ts2.workHeads j := fun j h ↦ by
            simp [ts3, h]
          have hinv3 : CandInv inp n c0 c1 wN N (k1 + 1) false ts3 :=
            ⟨(hk3 lfNT (by decide)).1 ▸ hNT2, (hk3 lfNT (by decide)).2 ▸ hNThd2,
              by simp [ts3, hf_u'], by simp [ts3],
              (hk3 lfOkF (by decide)).1 ▸ hOkF2, (hk3 lfOkF (by decide)).2 ▸ hOkFhd2,
              (hk3 lfCmpF (by decide)).1 ▸ hCmp2, (hk3 lfCmpF (by decide)).2 ▸ hCmphd2,
              (hk3 lfTmp1 (by decide)).1 ▸ hT12, (hk3 lfTmp1 (by decide)).2 ▸ hT1hd2,
              (hk3 lfTmp2 (by decide)).1 ▸ hT22, (hk3 lfTmp2 (by decide)).2 ▸ hT2hd2,
              hIdx2, hIdxhd2, hN2, hc12, hsep2⟩
          have hif2 := haltsAt_ifElse_true (B := noop leafK)
            (cond := fun _ ws _ ↦ decide (ws lfOkF = .blank)) hcond2 ha3
          have hif1 := haltsAt_ifElse_true (B := noop leafK)
            (cond := fun _ ws _ ↦ decide (ws lfOkF = .blank)) hcond1 (haltsAt_seq ha2 hif2)
          have hfd_not_lt : ¬ (binLen n < k1) := fun hlt ↦ hfound1 (by rw [hfd1]; simp [hlt])
          have hfd_not_lt' : ¬ (binLen n < k1 + 1) := by omega
          have hfd_false : found = false := by
            by_contra hf; exact hfound1 (by rw [hfd1, Bool.eq_true_of_not_eq_false hf]; simp)
          refine ⟨false, k1 + 1, ts3, by simp [hfd_false, hfd_not_lt'], rfl, hinv3,
            fun i hi1 hi2 hi3 ↦ ?_, s1 + (1 + (s2 + (1 + s3))), ?_, haltsAt_seq ha1 hif1⟩
          · dsimp only [ts3]; rw [workTapes_setWorkTape_ne hi2, workHeads_setWorkTape_ne hi2]
            exact ⟨(hpres2 i hi1 hi3).1.trans (hpres1 i hi1 hi2 hi3).1,
              (hpres2 i hi1 hi3).2.trans (hpres1 i hi1 hi2 hi3).2⟩
          · have := smallCandsBound_step c0 c1 (binLen N) k1
            have : 4 * k1 + 20 ≥ 20 := by omega
            omega

/-- Step-count coefficient for `findNFromLen` as a linear function of `binLen N`. -/
@[expose] def findNFromLenBound (c0 c1 L : ℕ) : ℕ :=
  (c0 + c1 + 12) * (tryCandNBound c0 c1 L (L + c0 + c1 + 10) + 4 * (L + c0 + c1 + 10) + 30) +
    10 * L + 20

private theorem haltsWith_findNFromLen {inp : ℕ → RATMSym} {n c0 c1 N : ℕ}
    (t₀ : ℕ) (ht0 : binLen N ≤ t₀) (hN : N = n + (c0 + c1 * binLen n)) (hc1 : 1 ≤ c1)
    (hsep : ∀ j, inp j = .sep ↔ j = n) (ts : RATMTapes leafK)
    (hNT : IsBinTape (ts.workTapes lfNT) (binLen N) N) (hNThd : ts.workHeads lfNT = 0)
    (hUL : IsUnaryTape (ts.workTapes lfULen) (binLen N)) (hULhd : ts.workHeads lfULen = 0)
    (hOkF : IsBlankTape (ts.workTapes lfOkF)) (hOkFhd : ts.workHeads lfOkF = 0)
    (hCmp : IsBlankTape (ts.workTapes lfCmpF)) (hCmphd : ts.workHeads lfCmpF = 0)
    (hT1 : IsBlankTape (ts.workTapes lfTmp1)) (hT1hd : ts.workHeads lfTmp1 = 0)
    (hT2 : IsBlankTape (ts.workTapes lfTmp2)) (hT2hd : ts.workHeads lfTmp2 = 0)
    (hIdx : IsBlankTape ts.idxTape) (hIdxhd : ts.idxHead = 0) :
    ∃ f_n f_ul,
      IsBinTape f_n (binLen n) n ∧ IsUnaryTape f_ul (binLen n) ∧
      (findNFromLen c0 c1).HaltsWith inp t₀ ts (findNFromLenBound c0 c1 (binLen N))
        (setWorkTape (setWorkTape ts lfNT f_n 0) lfULen f_ul 0) := by
  let K0 := c0 + c1 + 10
  have hinv0 : CandInv inp n c0 c1 (binLen N) N (binLen N) false ts :=
    ⟨hNT, hNThd, hUL, hULhd, hOkF, hOkFhd, hCmp, hCmphd, hT1, hT1hd, hT2, hT2hd,
      hIdx, hIdxhd, hN, hc1, hsep⟩
  obtain ⟨ts1, hinv1, hpres1, s1, hs1_le, ha1⟩ :=
    haltsWith_tryCandN t₀ ht0 (Nat.le_succ _) ts hinv0
  simp only [Bool.false_or] at hinv1
  have hstep2 : ∃ found2 k2 ts2,
      found2 = (decide (binLen n = binLen N) ||
        (decide (0 < binLen N) && decide (binLen n = binLen N - 1))) ∧
      (if found2 then k2 = binLen n else k2 = if 0 < binLen N then binLen N - 1 else 0) ∧
      CandInv inp n c0 c1 (binLen N) N k2 found2 ts2 ∧
      (∀ i : Fin leafK, i ≠ lfNT → i ≠ lfULen → i ≠ lfOkF →
        ts2.workTapes i = ts.workTapes i ∧ ts2.workHeads i = ts.workHeads i) ∧
      (ifElse (fun _ ws _ ↦ decide (ws lfOkF = .blank ∧ ws lfULen ≠ .blank))
        (seq (peelOneUnary lfULen) (tryCandN c0 c1)) (noop leafK)).HaltsWith inp (t₀ + s1) ts1
        (tryCandNBound c0 c1 (binLen N) (binLen N) + 4 * binLen N + 20) ts2 := by
    by_cases h1 : binLen n = binLen N
    · have hcond : (fun _ (ws : Fin leafK → RATMSym) _ ↦
          decide (ws lfOkF = .blank ∧ ws lfULen ≠ .blank))
          (inp (readIdxAddr (t₀ + s1 + 1) ts1.idxTape))
          (fun i ↦ ts1.workTapes i (ts1.workHeads i)) (ts1.idxTape ts1.idxHead) = false := by
        rcases hinv1 with ⟨_, _, _, _, hOkF1, hOkFhd1, _⟩
        simp [h1.symm] at hOkF1; simp [hOkF1 0, hOkFhd1]
      exact ⟨true, binLen N, ts1, by simp [h1], by simp [h1], by simpa [h1] using hinv1,
        fun i hi1 _ hi3 ↦ hpres1 i hi1 hi3, haltsWith_mono (haltsWith_ifElse_false
          (cond := fun _ ws _ ↦ decide (ws lfOkF = .blank ∧ ws lfULen ≠ .blank))
          hcond (haltsWith_noop inp (t₀ + s1 + 1) ts1)) (by omega)⟩
    · have h1' : decide (binLen N = binLen n) = false := by simp [Ne.symm h1]
      rw [h1'] at hinv1
      by_cases hpos : 0 < binLen N
      · obtain ⟨L', hL'⟩ : ∃ L', binLen N = L' + 1 := ⟨binLen N - 1, by omega⟩
        have hcond : (fun _ (ws : Fin leafK → RATMSym) _ ↦
            decide (ws lfOkF = .blank ∧ ws lfULen ≠ .blank))
            (inp (readIdxAddr (t₀ + s1 + 1) ts1.idxTape))
            (fun i ↦ ts1.workTapes i (ts1.workHeads i)) (ts1.idxTape ts1.idxHead) = true := by
          rcases hinv1 with ⟨_, _, hUL1, hULhd1, hOkF1, hOkFhd1, _⟩
          have h0 : ts1.workTapes lfULen 0 = RATMSym.one := hUL1.1 0 hpos
          simp [hOkF1 _, hULhd1, h0]
        rcases hinv1 with ⟨hNT1, hNThd1, hUL1, hULhd1, hOkF1, hOkFhd1, hCmp1, hCmphd1,
          hT11, hT1hd1, hT21, hT2hd1, hIdx1, hIdxhd1, hN1, hc11, hsep1⟩
        obtain ⟨f_ul', hf_ul', s2a, hs2a_le, ha2a⟩ := haltsWith_peelOneUnary lfULen inp
          (t₀ + s1 + 1) L' ts1 (by simpa [hL'] using hUL1) hULhd1
        let ts1' := setWorkTape ts1 lfULen f_ul' 0
        have hk1' : ∀ j : Fin leafK, j ≠ lfULen →
            ts1'.workTapes j = ts1.workTapes j ∧ ts1'.workHeads j = ts1.workHeads j := fun j h ↦ by
          simp [ts1', h]
        have hinv1' : CandInv inp n c0 c1 (binLen N) N L' false ts1' :=
          ⟨(hk1' lfNT (by decide)).1 ▸ hNT1, (hk1' lfNT (by decide)).2 ▸ hNThd1,
            by simp [ts1', hf_ul'], by simp [ts1'], (hk1' lfOkF (by decide)).1 ▸ hOkF1,
            (hk1' lfOkF (by decide)).2 ▸ hOkFhd1, (hk1' lfCmpF (by decide)).1 ▸ hCmp1,
            (hk1' lfCmpF (by decide)).2 ▸ hCmphd1, (hk1' lfTmp1 (by decide)).1 ▸ hT11,
            (hk1' lfTmp1 (by decide)).2 ▸ hT1hd1, (hk1' lfTmp2 (by decide)).1 ▸ hT21,
            (hk1' lfTmp2 (by decide)).2 ▸ hT2hd1, hIdx1, hIdxhd1, hN1, hc11, hsep1⟩
        obtain ⟨ts2, hinv2, hpres2, s2b, hs2b_le, ha2b⟩ :=
          haltsWith_tryCandN (t₀ + s1 + 1 + s2a) (by omega) (Nat.le_succ _) ts1' hinv1'
        have hif := haltsAt_ifElse_true (B := noop leafK)
          (cond := fun _ ws _ ↦ decide (ws lfOkF = .blank ∧ ws lfULen ≠ .blank))
          hcond (haltsAt_seq ha2a ha2b)
        have hfd2 : decide (L' = binLen n) = (decide (binLen n = binLen N) ||
            (decide (0 < binLen N) && decide (binLen n = binLen N - 1))) := by
          have h1'' : binLen n ≠ L' + 1 := hL' ▸ h1
          by_cases hbn : L' = binLen n <;> simp [hbn, hL', h1'', ne_comm]
        refine ⟨_, L', ts2, hfd2, ?_, hinv2, fun i hi1 hi2 hi3 ↦ ?_, 1 + (s2a + s2b), ?_, hif⟩
        · by_cases hbn : L' = binLen n <;> simp [hbn, hL']
        · dsimp only [ts1'] at hpres2; have hp2 := hpres2 i hi1 hi3
          rw [workTapes_setWorkTape_ne hi2, workHeads_setWorkTape_ne hi2] at hp2
          exact ⟨hp2.1.trans (hpres1 i hi1 hi3).1, hp2.2.trans (hpres1 i hi1 hi3).2⟩
        · have := tryCandNBound_mono (c0 := c0) (c1 := c1) (L := binLen N)
            (by omega : L' ≤ binLen N)
          omega
      · have hL0 : binLen N = 0 := by omega
        have hcond : (fun _ (ws : Fin leafK → RATMSym) _ ↦
            decide (ws lfOkF = .blank ∧ ws lfULen ≠ .blank))
            (inp (readIdxAddr (t₀ + s1 + 1) ts1.idxTape))
            (fun i ↦ ts1.workTapes i (ts1.workHeads i)) (ts1.idxTape ts1.idxHead) = false := by
          rcases hinv1 with ⟨_, _, hUL1, hULhd1, _, _⟩
          simp [hUL1.2 0 (Or.inr (by omega)), hULhd1]
        exact ⟨false, 0, ts1, by simp [hL0, show binLen n ≠ 0 from hL0 ▸ h1], by simp [hL0],
          by simpa [hL0] using hinv1, fun i hi1 _ hi3 ↦ hpres1 i hi1 hi3, haltsWith_mono
          (haltsWith_ifElse_false (cond := fun _ ws _ ↦ decide (ws lfOkF = .blank ∧
            ws lfULen ≠ .blank)) hcond (haltsWith_noop inp (t₀ + s1 + 1) ts1)) (by omega)⟩
  rcases hstep2 with ⟨found2, k2, ts2, hfd2_eq, hk2_eq, hinv2, hpres2, s2, hs2_le, ha2⟩
  have hcases := binLen_recover_cases hN
  have hstep3 : ∃ ts3,
      CandInv inp n c0 c1 (binLen N) N (binLen n) true ts3 ∧
      (∀ i : Fin leafK, i ≠ lfNT → i ≠ lfULen → i ≠ lfOkF →
        ts3.workTapes i = ts.workTapes i ∧ ts3.workHeads i = ts.workHeads i) ∧
      (ifElse (fun _ ws _ ↦ decide (ws lfOkF = .blank))
        (seq (clearWork lfULen) (trySmallCands c0 c1 K0)) (noop leafK)).HaltsWith
        inp (t₀ + s1 + s2) ts2
        (K0 * (tryCandNBound c0 c1 (binLen N) K0 + 4 * K0 + 20) + 4 * binLen N + 10) ts3 := by
    by_cases hfd2 : found2 = true
    · subst hfd2
      have hcond : (fun _ (ws : Fin leafK → RATMSym) _ ↦ decide (ws lfOkF = .blank))
          (inp (readIdxAddr (t₀ + s1 + s2 + 1) ts2.idxTape))
          (fun i ↦ ts2.workTapes i (ts2.workHeads i)) (ts2.idxTape ts2.idxHead) = false := by
        rcases hinv2 with ⟨_, _, _, _, hOkF2, hOkFhd2, _⟩
        simp only [ite_true] at hOkF2; simp [hOkF2 0, hOkFhd2]
      have hk2_bn : k2 = binLen n := by simpa using hk2_eq
      subst hk2_bn
      exact ⟨ts2, hinv2, hpres2, haltsWith_mono (haltsWith_ifElse_false
        (cond := fun _ ws _ ↦ decide (ws lfOkF = .blank))
        hcond (haltsWith_noop inp (t₀ + s1 + s2 + 1) ts2)) (by omega)⟩
    · have hfd2' : found2 = false := Bool.eq_false_iff.mpr hfd2
      subst hfd2'
      rcases hinv2 with ⟨hNT2, hNThd2, hUL2, hULhd2, hOkF2, hOkFhd2, hCmp2, hCmphd2,
        hT12, hT1hd2, hT22, hT2hd2, hIdx2, hIdxhd2, hN2, hc12, hsep2⟩
      simp only [Bool.false_eq_true, ite_false] at hNT2 hOkF2
      have hsmall : binLen n < K0 := by
        rcases hcases with h | h | h
        · exfalso; have : decide (binLen n = binLen N) = true := by simp [h]
          rw [this] at hfd2_eq; simp at hfd2_eq
        · exfalso
          by_cases hpos : 0 < binLen N
          · have : decide (binLen n = binLen N - 1) = true := by simp [h]
            rw [this] at hfd2_eq; simp [hpos] at hfd2_eq
          · have hL0 : binLen N = 0 := by omega
            have hbn0 : binLen n = 0 := by omega
            have : decide (binLen n = binLen N) = true := by simp [hL0, hbn0]
            rw [this] at hfd2_eq; simp at hfd2_eq
        · exact h
      have hcond : (fun _ (ws : Fin leafK → RATMSym) _ ↦ decide (ws lfOkF = .blank))
          (inp (readIdxAddr (t₀ + s1 + s2 + 1) ts2.idxTape))
          (fun i ↦ ts2.workTapes i (ts2.workHeads i)) (ts2.idxTape ts2.idxHead) = true := by
        simp [hOkF2 _]
      obtain ⟨f_clr, hf_clr, s3a, hs3a_le, ha3a⟩ := haltsWith_clearWork lfULen inp
        (t₀ + s1 + s2 + 1) k2 ts2 (fun j hj ↦ by simp [hUL2.1 j hj]) hUL2.2 hULhd2
      let ts2' := setWorkTape ts2 lfULen f_clr 0
      have hk2' : ∀ j : Fin leafK, j ≠ lfULen →
          ts2'.workTapes j = ts2.workTapes j ∧ ts2'.workHeads j = ts2.workHeads j := fun j h ↦ by
        simp [ts2', h]
      have hinv2' : CandInv inp n c0 c1 (binLen N) N 0 false ts2' :=
        ⟨(hk2' lfNT (by decide)).1 ▸ hNT2, (hk2' lfNT (by decide)).2 ▸ hNThd2,
          ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun z _ ↦ by simp [ts2', hf_clr z]⟩,
          by simp [ts2'], (hk2' lfOkF (by decide)).1 ▸ hOkF2, (hk2' lfOkF (by decide)).2 ▸ hOkFhd2,
          (hk2' lfCmpF (by decide)).1 ▸ hCmp2, (hk2' lfCmpF (by decide)).2 ▸ hCmphd2,
          (hk2' lfTmp1 (by decide)).1 ▸ hT12, (hk2' lfTmp1 (by decide)).2 ▸ hT1hd2,
          (hk2' lfTmp2 (by decide)).1 ▸ hT22, (hk2' lfTmp2 (by decide)).2 ▸ hT2hd2,
          hIdx2, hIdxhd2, hN2, hc12, hsep2⟩
      obtain ⟨found3, k3, ts3, hfd3, hk3, hinv3, hpres3, s3b, hs3b_le, ha3b⟩ :=
        haltsWith_trySmallCands (t₀ + s1 + s2 + 1 + s3a) (by omega) (Nat.le_succ _)
          K0 false 0 ts2' rfl hinv2'
      have hfd3_t : found3 = true := by rw [hfd3]; simp [hsmall]
      subst hfd3_t
      have hk3_bn : k3 = binLen n := by simpa using hk3
      subst hk3_bn
      have hif := haltsAt_ifElse_true (B := noop leafK)
        (cond := fun _ ws _ ↦ decide (ws lfOkF = .blank)) hcond (haltsAt_seq ha3a ha3b)
      refine ⟨ts3, hinv3, fun i hi1 hi2 hi3 ↦ ?_, 1 + (s3a + s3b), ?_, hif⟩
      · have hp3 := hpres3 i hi1 hi2 hi3; dsimp only [ts2'] at hp3
        rw [workTapes_setWorkTape_ne hi2, workHeads_setWorkTape_ne hi2] at hp3
        exact ⟨hp3.1.trans (hpres2 i hi1 hi2 hi3).1, hp3.2.trans (hpres2 i hi1 hi2 hi3).2⟩
      · simp only [Bool.false_eq_true, ↓reduceIte] at hk2_eq
        have hk2_le : k2 ≤ binLen N := by split_ifs at hk2_eq <;> omega
        omega
  rcases hstep3 with ⟨ts3, hinv3, hpres3, s3, hs3_le, ha3⟩
  rcases hinv3 with ⟨⟨hNT3, _⟩, hNThd3, hUL3, hULhd3, hOkF3, hOkFhd3, hCmp3, hCmphd3,
    hT13, hT1hd3, hT23, hT2hd3, hIdx3, hIdxhd3, _⟩
  obtain ⟨f_ok_clr, hf_ok_clr, ha4⟩ := workWrite_blank_at0 lfOkF inp (t₀ + s1 + s2 + s3) ts3
    (fun z hz ↦ by simp [hOkF3 z, hz]) hOkFhd3
  let f_n := ts3.workTapes lfNT; let f_ul := ts3.workTapes lfULen
  have hts3_eq : setWorkTape ts3 lfOkF f_ok_clr 0 =
      setWorkTape (setWorkTape ts lfNT f_n 0) lfULen f_ul 0 := by
    have hne1 : lfOkF ≠ lfULen := by decide
    have hne2 : lfOkF ≠ lfNT := by decide
    have hne3 : lfULen ≠ lfNT := by decide
    refine RATMTapes.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      (isBlankTape_eq hIdx3 hIdx) (hIdxhd3.trans hIdxhd.symm)
    · by_cases hi1 : i = lfOkF
      · subst hi1; simp [setWorkTape, hne1, hne2, isBlankTape_eq hf_ok_clr hOkF]
      · by_cases hi2 : i = lfULen
        · subst hi2; simp [f_ul, setWorkTape, hne1.symm]
        · by_cases hi3 : i = lfNT
          · subst hi3; simp [f_n, setWorkTape, hne2.symm, hne3.symm]
          · simp [setWorkTape, hi1, hi2, hi3, (hpres3 i hi3 hi2 hi1).1]
    · by_cases hi1 : i = lfOkF
      · subst hi1; simp [setWorkTape, hne1, hne2, hOkFhd.symm]
      · by_cases hi2 : i = lfULen
        · subst hi2; simp [setWorkTape, hne1.symm, hULhd3]
        · by_cases hi3 : i = lfNT
          · subst hi3; simp [setWorkTape, hne2.symm, hne3.symm, hNThd3]
          · simp [setWorkTape, hi1, hi2, hi3, (hpres3 i hi3 hi2 hi1).2]
  rw [hts3_eq] at ha4
  have hseq := haltsAt_seq ha1 (haltsAt_seq ha2 (haltsAt_seq ha3 ha4))
  refine ⟨f_n, f_ul, hNT3, hUL3, s1 + (s2 + (s3 + 1)), ?_, ?_⟩
  · have hm1 := tryCandNBound_mono (c0 := c0) (c1 := c1) (L := binLen N)
      (by omega : binLen N ≤ binLen N + K0)
    have hm2 := tryCandNBound_mono (c0 := c0) (c1 := c1) (L := binLen N)
      (by omega : K0 ≤ binLen N + K0)
    have hm3 : K0 * (tryCandNBound c0 c1 (binLen N) K0 + 4 * K0 + 20) ≤
        K0 * (tryCandNBound c0 c1 (binLen N) (binLen N + K0) + 4 * (binLen N + K0) + 30) := by
      gcongr <;> omega
    have hmul : (K0 + 2) * (tryCandNBound c0 c1 (binLen N) (binLen N + K0) +
          4 * (binLen N + K0) + 30) =
        2 * (tryCandNBound c0 c1 (binLen N) (binLen N + K0) + 4 * (binLen N + K0) + 30) +
        K0 * (tryCandNBound c0 c1 (binLen N) (binLen N + K0) + 4 * (binLen N + K0) + 30) := by ring
    have hK1 : K0 + 2 = c0 + c1 + 12 := by simp [K0]
    have hLK : binLen N + K0 = binLen N + c0 + c1 + 10 := by simp [K0]; ring
    rw [hK1, hLK] at hmul; rw [hLK] at hm1 hm2 hm3
    dsimp only [findNFromLenBound]; omega
  · simpa [findNFromLen, K0, Nat.add_assoc] using hseq

/-- Explicit linear constant factor for `parseDCLHeader` step count in `binLen n + 1`. -/
@[expose] def parseDCLHeaderConst (wE wA0 wA1 fm : ℕ) : ℕ :=
  let c0 := 4 + wE + 2 * wA0; let c1 := 2 * wA1
  let M := wE + wA0 + wA1 + fm + c0 + c1 + 10
  20 * M ^ 4 + 400 * M ^ 3 + 400 * M ^ 2 + 2000

private lemma parseDCLHeaderConst_coeff_le {M : ℕ} (hM : 10 ≤ M) :
    8 * M ^ 3 + 176 * M ^ 2 + 768 * M + 1282 ≤ 20 * M ^ 3 + 400 * M ^ 2 + 400 * M := by
  have h1 : 368 * M ≤ 37 * M ^ 2 := by nlinarith
  have h2 : 1282 ≤ 13 * M ^ 2 := by nlinarith
  nlinarith

private lemma parseDCLHeaderConst_arith (wE wA0 wA1 fm bn bN wA wb s1 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 : ℕ)
    (hbN : bN ≤ bn + (4 + wE + 2 * wA0) + 2 * wA1 + 2) (hwA : wA = wA0 + wA1 * bn)
    (h1 : s1 ≤ 12 * bN + 15) (h2 : s2 ≤ 6 * (bN + 1) + 10) (h3 : s3 ≤ 4 * (bN + 1) + 5)
    (h4 : s4 ≤ 6 * (bN + 1) + 10) (h5 : s5 ≤ 6 * bN + 10) (h6 : s6 ≤ 4 * bN + 5)
    (h7 : s7 ≤ findNFromLenBound (4 + wE + 2 * wA0) (2 * wA1) bN)
    (h8 : s8 ≤ 6 * bn + 10) (h9 : s9 ≤ 4 * bn + 7) (h10 : s10 ≤ 14)
    (h11 : s11 ≤ 51 + 4 * (bN + 1) + 15) (h12 : s12 ≤ 17) (h13 : s13 ≤ 3 * wE + 5)
    (h14 : s14 ≤ 17 * wE + 4 * (bN + 1) + 15) (h15 : s15 ≤ 4 * wE + 5)
    (h16 : s16 ≤ 4 * wA0 + 5 + wA1 * (4 * wA + 6 * bn + 10))
    (h17 : s17 ≤ 17 * wA + 4 * (bN + 1) + 15) (h18 : s18 ≤ 17 * wA + 4 * (bN + 1) + 15)
    (h19 : s19 ≤ 4 * wA + 5) (h20 : s20 ≤ 4 * wb + 5) (hwb : wb ≤ bN + 1)
    (h21 : s21 ≤ 4 * (2 * fm) + 5 + fm * (4 * (2 * fm + fm * bn) + 6 * bn + 10)) :
    s1 + (s2 + (s3 + (s4 + (s5 + (s6 + (s7 + (s8 + (s9 + (s10 + (s11 + (s12 + (s13 + (s14 +
      (s15 + (s16 + (s17 + (s18 + (s19 + (s20 + s21))))))))))))))))))) ≤
      parseDCLHeaderConst wE wA0 wA1 fm * (bn + 1) := by
  let c0 := 4 + wE + 2 * wA0; let c1 := 2 * wA1
  let M := wE + wA0 + wA1 + fm + c0 + c1 + 10; let B := M * (bn + 1)
  have h1' : 1 ≤ bn + 1 := Nat.succ_pos _
  have hM10 : 10 ≤ M ∧ c0 ≤ M ∧ c1 ≤ M ∧ wA0 ≤ M ∧ wA1 ≤ M ∧ wE ≤ M ∧ fm ≤ M := by omega
  have hB1 : bn + 1 ≤ B := Nat.le_mul_of_pos_left _ (by omega)
  have hM_B : M ≤ B := Nat.le_mul_of_pos_right M h1'
  have hc0_B : c0 ≤ B := hM10.2.1.trans hM_B; have hc1_B : c1 ≤ B := hM10.2.2.1.trans hM_B
  have hwA0_B : wA0 ≤ B := hM10.2.2.2.1.trans hM_B
  have hwE_B : wE ≤ B := hM10.2.2.2.2.2.1.trans hM_B
  have hfm_B : fm ≤ B := hM10.2.2.2.2.2.2.trans hM_B; have h1_B : 1 ≤ B := h1'.trans hB1
  have hbn_B : bn ≤ B := (Nat.le_succ bn).trans hB1
  have hbN_M : bN ≤ B := by
    have hbnM : bn ≤ M * bn := Nat.le_mul_of_pos_left bn (by omega)
    calc bN ≤ bn + M := by omega
      _ ≤ M * bn + M := Nat.add_le_add_right hbnM M
      _ = B := by ring
  have hwA_M : wA ≤ B := by
    have hm1 := Nat.mul_le_mul_right bn hM10.2.2.2.2.1
    calc wA = wA0 + wA1 * bn := hwA
      _ ≤ M + M * bn := Nat.add_le_add hM10.2.2.2.1 hm1
      _ = B := by ring
  have hK_M : bN + c0 + c1 + 10 ≤ 2 * B := by
    have h01 : c0 + c1 + 10 ≤ B := le_trans (by omega) hM_B
    linarith only [hbN_M, h01]
  have hc1K : c1 * (bN + c0 + c1 + 10) ≤ 2 * M * B := by
    calc c1 * (bN + c0 + c1 + 10) ≤ M * (2 * B) := Nat.mul_le_mul hM10.2.2.1 hK_M
      _ = 2 * M * B := by ring
  have hc1_sq : c1 * (c1 * (bN + c0 + c1 + 10)) ≤ 2 * M ^ 2 * B := by
    calc c1 * (c1 * (bN + c0 + c1 + 10)) ≤ M * (2 * M * B) := Nat.mul_le_mul hM10.2.2.1 hc1K
      _ = 2 * M ^ 2 * B := by ring
  have htry : tryCandNBound c0 c1 bN (bN + c0 + c1 + 10) + 4 * (bN + c0 + c1 + 10) + 30 ≤
      (8 * M ^ 2 + 160 * M + 400) * B := by
    dsimp only [tryCandNBound]
    have hc1c0 : c1 * c0 ≤ M * B :=
      (Nat.mul_le_mul hM10.2.2.1 hM10.2.1).trans (Nat.mul_le_mul_left M hM_B)
    calc 60 * (bN + c0 + c1 * (bN + c0 + c1 + 10)) +
          c1 * (4 * (c0 + c1 * (bN + c0 + c1 + 10)) + 6 * (bN + c0 + c1 + 10) + 10) + 130 +
          4 * (bN + c0 + c1 + 10) + 30
        = 60 * bN + 60 * c0 + 66 * (c1 * (bN + c0 + c1 + 10)) + 4 * (c1 * c0) +
          4 * (c1 * (c1 * (bN + c0 + c1 + 10))) + 10 * c1 + 4 * (bN + c0 + c1 + 10) + 160 := by ring
      _ ≤ 60 * B + 60 * B + 66 * (2 * M * B) + 4 * (M * B) + 4 * (2 * M ^ 2 * B) +
          10 * B + 4 * (2 * B) + 160 * B := by
          linarith only [hbN_M, hc0_B, hc1K, hc1c0, hc1_sq, hc1_B, hK_M, h1_B]
      _ ≤ (8 * M ^ 2 + 160 * M + 400) * B := by
          have : 0 ≤ 24 * (M * B) + 102 * B := Nat.zero_le _; linarith only [this]
  have hfind : s7 ≤ (8 * M ^ 3 + 176 * M ^ 2 + 720 * M + 830) * B := by
    have hmul : (c0 + c1 + 12) * (tryCandNBound c0 c1 bN (bN + c0 + c1 + 10) +
        4 * (bN + c0 + c1 + 10) + 30) ≤ (M + 2) * ((8 * M ^ 2 + 160 * M + 400) * B) :=
      Nat.mul_le_mul (by omega) htry
    calc s7 ≤ (c0 + c1 + 12) * (tryCandNBound c0 c1 bN (bN + c0 + c1 + 10) +
          4 * (bN + c0 + c1 + 10) + 30) + 10 * bN + 20 := h7
      _ ≤ (M + 2) * ((8 * M ^ 2 + 160 * M + 400) * B) + 10 * B + 20 * B := by
          linarith only [hmul, hbN_M, h1_B]
      _ = (8 * M ^ 3 + 176 * M ^ 2 + 720 * M + 830) * B := by ring
  have h16' : s16 ≤ (20 * M + 9) * B := by
    have hm1 := Nat.mul_le_mul hM10.2.2.2.2.1 (by linarith only [hwA_M, hbn_B, h1_B] :
      4 * wA + 6 * bn + 10 ≤ 20 * B)
    linarith only [h16, hwA0_B, h1_B, hm1]
  have h21' : s21 ≤ (28 * M + 13) * B := by
    have hfb : fm * bn ≤ B := (Nat.mul_le_mul_right bn hM10.2.2.2.2.2.2).trans
      (Nat.mul_le_mul_left M (Nat.le_succ bn))
    have hm2 := Nat.mul_le_mul hM10.2.2.2.2.2.2 (by linarith only [hfm_B, hfb, hbn_B, h1_B] :
      4 * (2 * fm + fm * bn) + 6 * bn + 10 ≤ 28 * B)
    linarith only [h21, hfm_B, h1_B, hm2]
  have hwb_B : wb ≤ 2 * B := by linarith only [hwb, hbN_M, h1_B]
  have h15_sum : s1 + s2 + s3 + s4 + s5 + s6 + s8 + s9 + s10 + s11 ≤ 230 * B := by
    linarith only [h1, h2, h3, h4, h5, h6, h8, h9, h10, h11, hbN_M, h1_B, hbn_B]
  have h12_sum : s12 + s13 + s14 + s15 + s17 + s18 + s19 + s20 ≤ 200 * B := by
    linarith only [h12, h13, h14, h15, h17, h18, h19, h20, hwb_B, hbN_M, hwA_M, hwE_B, h1_B]
  have hsum : s1 + (s2 + (s3 + (s4 + (s5 + (s6 + (s7 + (s8 + (s9 + (s10 + (s11 + (s12 + (s13 +
      (s14 + (s15 + (s16 + (s17 + (s18 + (s19 + (s20 + s21))))))))))))))))))) ≤
      (8 * M ^ 3 + 176 * M ^ 2 + 768 * M + 1282) * B := by
    linarith only [hfind, h16', h21', h15_sum, h12_sum]
  calc _ ≤ (8 * M ^ 3 + 176 * M ^ 2 + 768 * M + 1282) * B := hsum
    _ ≤ (20 * M ^ 3 + 400 * M ^ 2 + 400 * M) * B :=
        Nat.mul_le_mul_right B (parseDCLHeaderConst_coeff_le hM10.1)
    _ = (20 * M ^ 4 + 400 * M ^ 3 + 400 * M ^ 2) * (bn + 1) := by dsimp only [B]; ring
    _ ≤ parseDCLHeaderConst wE wA0 wA1 fm * (bn + 1) :=
        Nat.mul_le_mul_right (bn + 1) (Nat.le_add_right _ 2000)

theorem haltsWith_parseDCLHeader {p : ℕ} (F : LayeredCircuitFam p) (fm : ℕ)
    (n : ℕ) (tag : DCLTag) (e a' b' : ℕ)
    (he : e < 2 ^ F.dclDepthWidth)
    (ha : a' < 2 ^ F.dclArgWidth n) (hb : b' < 2 ^ F.dclArgWidth n) :
    ∃ ts',
      LeafHeaderState n fm tag e a' b' (F.dclArgWidth n) F.dclDepthWidth ts' ∧
      (parseDCLHeader F.dclDepthWidth (2 * (F.deg + 1) + binLen p + 2) (F.deg + 1) fm).HaltsWith
        (F.dclInput n tag e a' b') 1 (RATMTapes.init leafK)
        (parseDCLHeaderConst F.dclDepthWidth (2 * (F.deg + 1) + binLen p + 2) (F.deg + 1) fm *
          (binLen n + 1)) ts' := by
  let wE := F.dclDepthWidth; let wA0 := 2 * (F.deg + 1) + binLen p + 2; let wA1 := F.deg + 1
  let c0 := 4 + wE + 2 * wA0; let c1 := 2 * wA1; let wA := wA0 + wA1 * binLen n
  let N := n + (c0 + c1 * binLen n); let inp := F.dclInput n tag e a' b'
  have hwA_eq : wA = F.dclArgWidth n := by dsimp [wA, wA0, wA1, LayeredCircuitFam.dclArgWidth]; ring
  have hN_eq : N = n + 1 + F.dclInfoLen n := by
    dsimp [N, c0, c1, wA0, wA1, wE, LayeredCircuitFam.dclInfoLen, LayeredCircuitFam.dclArgWidth]
    ring
  have hN_wA : N = n + 4 + wE + 2 * wA := by dsimp [N, c0, c1, wA]; ring
  have hinp_ne : ∀ j, inp j ≠ .blank ↔ j < N := fun j ↦
    hN_eq ▸ F.dclInput_ne_blank_iff n tag e a' b' j
  have hinp_sep : ∀ j, inp j = .sep ↔ j = n := F.dclInput_eq_sep_iff n tag e a' b'
  obtain ⟨ts1, wN, hwN_le, hwt1, hwh1, hihd1, hbits1, hout1, hread1, s1, hs1_le, ha1⟩ :=
    binSearchLen_spec hinp_ne (RATMTapes.init leafK) (fun _ ↦ rfl) rfl 1
  have hts1_b : ∀ i : Fin leafK, IsBlankTape (ts1.workTapes i) ∧ ts1.workHeads i = 0 := fun i ↦
    ⟨fun _ ↦ by rw [hwt1]; rfl, by rw [hwh1]; rfl⟩
  have hidx1_bin : IsBinTape ts1.idxTape wN N :=
    isBinTape_of_readIdxAddr hbits1 hout1 hwN_le hread1
  obtain ⟨f_nt0, hf_nt0_eq, hf_nt0_bin, s2, hs2_le, ha2⟩ :=
    haltsWith_copyIdxToWork lfNT inp (1 + s1) wN N ts1 hidx1_bin hihd1
      (hts1_b lfNT).1 (hts1_b lfNT).2
  let ts2 := setWorkTape ts1 lfNT f_nt0 0
  have hts2_eq_idx : ts2 = setIdxTape { ts2 with idxTape := fun _ ↦ .blank, idxHead := 0 }
      ts1.idxTape 0 := by ext <;> simp [ts2, setWorkTape, setIdxTape, hihd1]
  have hclr_idx : (clearIdxBlock leafK).HaltsWith inp (1 + s1 + s2) ts2 (4 * wN + 5)
      { ts2 with idxTape := fun _ ↦ .blank, idxHead := 0 } := by
    rw [hts2_eq_idx]
    exact haltsWith_clearIdxBlock_to inp (1 + s1 + s2) wN _ ts1.idxTape
      (isBinTape_nonblank hidx1_bin) hout1 (fun _ ↦ rfl) rfl
  rcases hclr_idx with ⟨s3, hs3_le, ha3⟩
  let ts3 : RATMTapes leafK := { ts2 with idxTape := fun _ ↦ .blank, idxHead := 0 }
  obtain ⟨f_N, hf_N_bin, s4, hs4_le, ha4⟩ := haltsWith_stripZeroWork lfNT inp (1 + s1 + s2 + s3)
    wN N ts3 (by simp [ts3, ts2, hf_nt0_bin]) (by simp [ts3, ts2])
  let ts4 := setWorkTape ts3 lfNT f_N 0
  obtain ⟨f_uL, hf_uL, s5, hs5_le, ha5⟩ :=
    haltsWith_makeUnaryOfLenWork (by decide : lfNT ≠ lfULen) inp (1 + s1 + s2 + s3 + s4)
      (binLen N) ts4 (fun j hj ↦ by simp [ts4, isBinTape_nonblank hf_N_bin j hj])
      (by simp [ts4, hf_N_bin.2.1 (-1) (Or.inl (by decide))])
      (by simp [ts4, hf_N_bin.2.1 (binLen N : ℤ) (Or.inr le_rfl)]) (by simp [ts4])
      (by simp [ts4, ts3, ts2, workTapes_setWorkTape_ne (by decide : lfULen ≠ lfNT), hts1_b lfULen])
      (by simp [ts4, ts3, ts2, workHeads_setWorkTape_ne (by decide : lfULen ≠ lfNT), hts1_b lfULen])
  rw [setWorkTape_swap_unchanged (by decide : lfULen ≠ lfNT) ts4 f_uL 0 (by simp [ts4])] at ha5
  let ts5 := setWorkTape ts4 lfULen f_uL 0
  have h5_ne : ∀ {j : Fin leafK}, j ≠ lfNT → j ≠ lfULen →
      IsBlankTape (ts5.workTapes j) ∧ ts5.workHeads j = 0 := fun h1 h2 ↦ by
    simp [ts5, ts4, ts3, ts2, h1, h2, hts1_b]
  obtain ⟨s6, hs6_ge, hs6_le, ha6⟩ := haltsAt_waitUnary_range lfULen inp
    (1 + s1 + s2 + s3 + s4 + s5) (binLen N) ts5 (by simp [ts5, hf_uL]) (by simp [ts5])
  have ht6 : 2 * binLen N + 1 ≤ 1 + s1 + s2 + s3 + s4 + s5 + s6 := by omega
  obtain ⟨f_n, f_ul, hf_n, hf_ul, s7, hs7_le, ha7⟩ :=
    haltsWith_findNFromLen (N := N) (c0 := c0) (c1 := c1) (1 + s1 + s2 + s3 + s4 + s5 + s6)
      (by omega) rfl (by omega) hinp_sep ts5
      (by simp [ts5, ts4, workTapes_setWorkTape_ne (by decide : lfNT ≠ lfULen), hf_N_bin])
      (by simp [ts5, ts4, workHeads_setWorkTape_ne (by decide : lfNT ≠ lfULen)])
      (by simp [ts5, hf_uL]) (by simp [ts5])
      (h5_ne (by decide) (by decide)).1 (h5_ne (by decide) (by decide)).2
      (h5_ne (by decide) (by decide)).1 (h5_ne (by decide) (by decide)).2
      (h5_ne (by decide) (by decide)).1 (h5_ne (by decide) (by decide)).2
      (h5_ne (by decide) (by decide)).1 (h5_ne (by decide) (by decide)).2 (fun _ ↦ rfl) rfl
  let ts7 := setWorkTape (setWorkTape ts5 lfNT f_n 0) lfULen f_ul 0
  obtain ⟨f_idx_n, _, hf_idx_n, s8, hs8_le, ha8⟩ :=
    haltsWith_copyWorkToIdx lfNT inp (1 + s1 + s2 + s3 + s4 + s5 + s6 + s7) (binLen n) n ts7
      (by simp [ts7, workTapes_setWorkTape_ne (by decide : lfNT ≠ lfULen), hf_n])
      (by simp [ts7, workHeads_setWorkTape_ne (by decide : lfNT ≠ lfULen)]) (fun _ ↦ rfl) rfl
  let ts8 := setIdxTape ts7 f_idx_n 0
  obtain ⟨w_n1, f_idx_n1, hw_n1_eq, hf_idx_n1, hs_le_bn, _, s9, hs9_le, ha9⟩ :=
    haltsWith_idxIncAndRewind inp (1 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8) (binLen n) n ts8
      (by simpa [ts8, setIdxTape] using hf_idx_n) (by simp [ts8, setIdxTape])
  rw [setIdxTape_setIdxTape] at ha9
  let ts9 := setIdxTape ts7 f_idx_n1 0
  have h9_ne : ∀ {j : Fin leafK}, j ≠ lfNT → j ≠ lfULen →
      IsBlankTape (ts9.workTapes j) ∧ ts9.workHeads j = 0 := fun h1 h2 ↦ by
    simp [ts9, ts7, h1, h2, h5_ne h1 h2]
  have h9_ul : ts9.workTapes lfULen = f_ul ∧ ts9.workHeads lfULen = 0 := by simp [ts9, ts7]
  have hw_n1_le : w_n1 ≤ binLen n + 1 := by omega
  have hbn_le_N : binLen n ≤ binLen N := binLen_mono (by omega)
  have ht9 : 2 * binLen N + 1 ≤ 1 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 := by omega
  have hT1_b : IsBlankTape (ts9.workTapes lfTmp1) := (h9_ne (by decide) (by decide)).1
  have hT1_h : ts9.workHeads lfTmp1 = 0 := (h9_ne (by decide) (by decide)).2
  obtain ⟨f_u3, hf_u3, s10, hs10_le, ha10⟩ :=
    haltsWith_appendUnaryConst lfTmp1 3 inp (1 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9)
      0 ts9 ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun z _ ↦ hT1_b z⟩ hT1_h
  let ts10 := setWorkTape ts9 lfTmp1 f_u3 0
  have hbin_n4 : binLen (n + 1 + 3) ≤ binLen N := binLen_mono (by rw [hN_wA]; omega)
  have ht10 : max w_n1 (binLen (n + 1 + 3)) ≤
      1 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 := by omega
  obtain ⟨f_idx_tag, w_tag, f_tag, hf_idx_tag, hw_tag_le, htag_bits, htag_out, s11, hs11_le,
      ha11⟩ := haltsWith_copyInpSlice (by decide : lfTmp1 ≠ lfTag) inp
      (1 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) 3 w_n1 (n + 1) ts10
      (by simpa [ts10] using hf_u3) (by simp [ts10])
      (fun z ↦ by simp [ts10, workTapes_setWorkTape_ne (by decide : lfTag ≠ lfTmp1),
        (h9_ne (j := lfTag) (by decide) (by decide)).1 z])
      (by simp [ts10, workHeads_setWorkTape_ne (by decide : lfTag ≠ lfTmp1),
        (h9_ne (j := lfTag) (by decide) (by decide)).2])
      (by simpa [ts10, ts9, setWorkTape, setIdxTape] using hf_idx_n1)
      (by simp [ts10, ts9, setWorkTape, setIdxTape])
      (fun j hj ↦ (hinp_ne (n + 1 + j)).mpr (by rw [hN_wA]; omega)) ht10
  rw [setWorkTape_swap_unchanged (by decide : lfTag ≠ lfTmp1) ts10 f_tag 0 (by simp [ts10])] at ha11
  let ts11 := setIdxTape (setWorkTape ts10 lfTag f_tag 0) f_idx_tag 0
  have hf_tag_bin : IsBinTape f_tag 3 tag.code := by
    refine isBinTape_of_bits (lt_trans tag.code_lt (by decide)) (fun j hj ↦ ?_) htag_out
    rw [htag_bits j hj]; dsimp [inp, LayeredCircuitFam.dclInput]
    simp [show ¬ (n + 1 + j < n) by omega, show ¬ (n + 1 + j = n) by omega,
      show n + 1 + j - (n + 1) = j by omega, hj]
  obtain ⟨s12, hs12_le, ha12⟩ := haltsWith_clearUnary lfTmp1 inp
      (1 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11) 3
      (setIdxTape (setWorkTape ts9 lfTag f_tag 0) f_idx_tag 0) f_u3 hf_u3 hT1_b hT1_h
  have hts11_comm : setWorkTape (setIdxTape (setWorkTape ts9 lfTag f_tag 0) f_idx_tag 0)
      lfTmp1 f_u3 0 = ts11 := by
    dsimp only [ts11, ts10]
    rw [setWorkTape_setIdxTape_comm, setWorkTape_comm (by decide : lfTmp1 ≠ lfTag)]
  rw [hts11_comm] at ha12
  let ts12 := setIdxTape (setWorkTape ts9 lfTag f_tag 0) f_idx_tag 0
  obtain ⟨f_uE, hf_uE, s13, hs13_le, ha13⟩ := haltsWith_appendUnaryConst lfTmp1 wE inp
      (1 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12) 0 ts12
      ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _),
        fun z _ ↦ by simp [ts12, workTapes_setWorkTape_ne (by decide : lfTmp1 ≠ lfTag), hT1_b z]⟩
      (by simp [ts12, workHeads_setWorkTape_ne (by decide : lfTmp1 ≠ lfTag), hT1_h])
  let ts13 := setWorkTape ts12 lfTmp1 f_uE 0
  have hbin_nE : binLen (n + 1 + 3 + wE) ≤ binLen N := binLen_mono (by rw [hN_wA]; omega)
  have hw_tag_le' : w_tag ≤ binLen N + 1 := by omega
  have ht13 : max w_tag (binLen (n + 1 + 3 + wE)) ≤
      1 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13 := by omega
  obtain ⟨f_idx_e, w_e, f_e, hf_idx_e, hw_e_le, he_bits, he_out, s14, hs14_le, ha14⟩ :=
    haltsWith_copyInpSlice (by decide : lfTmp1 ≠ lfE) inp
      (1 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13)
      wE w_tag (n + 1 + 3) ts13 (by simpa [ts13] using hf_uE) (by simp [ts13])
      (fun z ↦ by simp [ts13, ts12, workTapes_setWorkTape_ne (by decide : lfE ≠ lfTmp1),
        workTapes_setWorkTape_ne (by decide : lfE ≠ lfTag),
        (h9_ne (j := lfE) (by decide) (by decide)).1 z])
      (by simp [ts13, ts12, workHeads_setWorkTape_ne (by decide : lfE ≠ lfTmp1),
        workHeads_setWorkTape_ne (by decide : lfE ≠ lfTag),
        (h9_ne (j := lfE) (by decide) (by decide)).2])
      (by simpa [ts13, ts12, setWorkTape, setIdxTape] using hf_idx_tag)
      (by simp [ts13, ts12, setWorkTape, setIdxTape])
      (fun j hj ↦ (hinp_ne (n + 1 + 3 + j)).mpr (by rw [hN_wA]; omega)) ht13
  rw [setWorkTape_swap_unchanged (by decide : lfE ≠ lfTmp1) ts13 f_e 0 (by simp [ts13])] at ha14
  let ts14 := setIdxTape (setWorkTape ts13 lfE f_e 0) f_idx_e 0
  have hf_e_bin : IsBinTape f_e wE e := isBinTape_of_bits he (fun j hj ↦ by
    rw [he_bits j hj]; dsimp [inp, LayeredCircuitFam.dclInput]
    have hj4 : n + 1 + 3 + j - (n + 1) < 3 + F.dclDepthWidth := by omega
    simp [show ¬ (n + 1 + 3 + j < n) by omega, show ¬ (n + 1 + 3 + j = n) by omega,
      show ¬ (n + 1 + 3 + j - (n + 1) < 3) by omega, hj4,
      show n + 1 + 3 + j - (n + 1) - 3 = j by omega]) he_out
  let ts14_base := setWorkTape (setWorkTape ts9 lfTag f_tag 0) lfE f_e 0
  have h14_ul : ts14_base.workTapes lfULen = f_ul ∧ ts14_base.workHeads lfULen = 0 := by
    simp [ts14_base, show lfULen ≠ lfE by decide, show lfULen ≠ lfTag by decide, h9_ul]
  have h14_ne : ∀ {j : Fin leafK}, j ≠ lfNT → j ≠ lfULen → j ≠ lfTag → j ≠ lfE →
      IsBlankTape (ts14_base.workTapes j) ∧ ts14_base.workHeads j = 0 := fun h1 h2 h3 h4 ↦ by
    simp [ts14_base, h3, h4, h9_ne h1 h2]
  obtain ⟨s15, hs15_le, ha15⟩ := haltsWith_clearUnary lfTmp1 inp
      (1 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13 + s14)
      wE (setIdxTape ts14_base f_idx_e 0) f_uE (by simpa using hf_uE)
      (h14_ne (j := lfTmp1) (by decide) (by decide) (by decide) (by decide)).1
      (h14_ne (j := lfTmp1) (by decide) (by decide) (by decide) (by decide)).2
  have hts14_comm : setWorkTape (setIdxTape ts14_base f_idx_e 0) lfTmp1 f_uE 0 = ts14 := by
    dsimp only [ts14, ts13, ts12, ts14_base]
    conv_lhs => rw [setWorkTape_setIdxTape_comm, setWorkTape_comm (by decide : lfE ≠ lfTmp1)]
    conv_rhs => rw [setWorkTape_setIdxTape_comm (setWorkTape ts9 lfTag f_tag 0) lfTmp1,
      setWorkTape_setIdxTape_comm _ lfE, setIdxTape_setIdxTape]
  rw [hts14_comm] at ha15
  let ts15 := setIdxTape ts14_base f_idx_e 0
  obtain ⟨f_uwA, hf_uwA, s16, hs16_le, ha16⟩ :=
    haltsWith_buildLinearUnary (by decide : lfULen ≠ lfTmp1) inp
      (1 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13 + s14 + s15)
      wA0 wA1 (binLen n) ts15 (fun j hj ↦ by simp [ts15, h14_ul.1, hf_ul.1 j hj])
      (by simp [ts15, h14_ul.1, hf_ul.2 (-1) (Or.inl (by decide))])
      (by simp [ts15, h14_ul.1, hf_ul.2 (binLen n : ℤ) (Or.inr le_rfl)]) (by simp [ts15, h14_ul.2])
      (h14_ne (j := lfTmp1) (by decide) (by decide) (by decide) (by decide)).1
      (h14_ne (j := lfTmp1) (by decide) (by decide) (by decide) (by decide)).2
  rw [setWorkTape_swap_unchanged (by decide : lfTmp1 ≠ lfULen) ts15 f_uwA 0
    (by simp [ts15, h14_ul.2])] at ha16
  let ts16 := setWorkTape ts15 lfTmp1 f_uwA 0
  have hbin_nA : binLen (n + 1 + 3 + wE + wA) ≤ binLen N := binLen_mono (by rw [hN_wA]; omega)
  have hw_e_le' : w_e ≤ binLen N + 1 := by omega
  have ht16 : max w_e (binLen (n + 1 + 3 + wE + wA)) ≤ 1 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 +
      s9 + s10 + s11 + s12 + s13 + s14 + s15 + s16 := by omega
  obtain ⟨f_idx_a, w_a, f_a, hf_idx_a, hw_a_le, ha_bits, ha_out, s17, hs17_le, ha17⟩ :=
    haltsWith_copyInpSlice (by decide : lfTmp1 ≠ lfA) inp
      (1 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13 + s14 + s15 + s16)
      wA w_e (n + 1 + 3 + wE) ts16 (by simpa [ts16] using hf_uwA) (by simp [ts16])
      (fun z ↦ by simp [ts16, ts15, workTapes_setWorkTape_ne (by decide : lfA ≠ lfTmp1),
        (h14_ne (j := lfA) (by decide) (by decide) (by decide) (by decide)).1 z])
      (by simp [ts16, ts15, workHeads_setWorkTape_ne (by decide : lfA ≠ lfTmp1),
        (h14_ne (j := lfA) (by decide) (by decide) (by decide) (by decide)).2])
      (by simpa [ts16, ts15, setWorkTape, setIdxTape] using hf_idx_e)
      (by simp [ts16, ts15, setWorkTape, setIdxTape])
      (fun j hj ↦ (hinp_ne (n + 1 + 3 + wE + j)).mpr (by rw [hN_wA]; omega)) ht16
  rw [setWorkTape_swap_unchanged (by decide : lfA ≠ lfTmp1) ts16 f_a 0 (by simp [ts16])] at ha17
  let ts17 := setIdxTape (setWorkTape ts16 lfA f_a 0) f_idx_a 0
  have hf_a_bin : IsBinTape f_a wA a' := isBinTape_of_bits (hwA_eq ▸ ha) (fun j hj ↦ by
    rw [ha_bits j hj]; dsimp [inp, LayeredCircuitFam.dclInput]
    have hj4 : ¬ (n + 1 + 3 + wE + j - (n + 1) < 3 + F.dclDepthWidth) := by dsimp [wE]; omega
    have hj5 : n + 1 + 3 + wE + j - (n + 1) < 3 + F.dclDepthWidth + F.dclArgWidth n := by
      dsimp [wE]; rw [← hwA_eq]; omega
    have hj6 : n + 1 + 3 + wE + j - (n + 1) - (3 + F.dclDepthWidth) = j := by dsimp [wE]; omega
    simp [show ¬ (n + 1 + 3 + wE + j < n) by omega, show ¬ (n + 1 + 3 + wE + j = n) by omega,
      show ¬ (n + 1 + 3 + wE + j - (n + 1) < 3) by omega, hj4, hj5, hj6]) ha_out
  have hbin_nB : binLen (n + 1 + 3 + wE + wA + wA) ≤ binLen N := binLen_mono (by rw [hN_wA]; omega)
  have hw_a_le' : w_a ≤ binLen N + 1 := by omega
  have ht17 : max w_a (binLen (n + 1 + 3 + wE + wA + wA)) ≤ 1 + s1 + s2 + s3 + s4 + s5 + s6 +
      s7 + s8 + s9 + s10 + s11 + s12 + s13 + s14 + s15 + s16 + s17 := by omega
  obtain ⟨f_idx_b, w_b, f_b, hf_idx_b, hw_b_le, hb_bits, hb_out, s18, hs18_le, ha18⟩ :=
    haltsWith_copyInpSlice (by decide : lfTmp1 ≠ lfB) inp
      (1 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13 + s14 + s15 +
        s16 + s17) wA w_a (n + 1 + 3 + wE + wA) ts17
      (by simpa [ts17, ts16, setIdxTape, workTapes_setWorkTape_ne (by decide : lfTmp1 ≠ lfA)]
        using hf_uwA)
      (by simp [ts17, ts16, setIdxTape, workHeads_setWorkTape_ne (by decide : lfTmp1 ≠ lfA)])
      (fun z ↦ by dsimp only [ts17, ts16, ts15]; simp [workTapes_setIdxTape,
        workTapes_setWorkTape_ne (by decide : lfB ≠ lfA),
        workTapes_setWorkTape_ne (by decide : lfB ≠ lfTmp1),
        (h14_ne (j := lfB) (by decide) (by decide) (by decide) (by decide)).1 z])
      (by simp [ts17, ts16, ts15, workHeads_setWorkTape_ne (by decide : lfB ≠ lfA),
        workHeads_setWorkTape_ne (by decide : lfB ≠ lfTmp1),
        (h14_ne (j := lfB) (by decide) (by decide) (by decide) (by decide)).2])
      (by simpa [ts17, setIdxTape] using hf_idx_a) (by simp [ts17, setIdxTape])
      (fun j hj ↦ (hinp_ne (n + 1 + 3 + wE + wA + j)).mpr (by rw [hN_wA]; omega)) ht17
  rw [setWorkTape_swap_unchanged (by decide : lfB ≠ lfTmp1) ts17 f_b 0
    (by simp [ts17, ts16, setIdxTape, workHeads_setWorkTape_ne (by decide : lfTmp1 ≠ lfA)])] at ha18
  let ts18 := setIdxTape (setWorkTape ts17 lfB f_b 0) f_idx_b 0
  have hf_b_bin : IsBinTape f_b wA b' := isBinTape_of_bits (hwA_eq ▸ hb) (fun j hj ↦ by
    rw [hb_bits j hj]; dsimp [inp, LayeredCircuitFam.dclInput]
    have hD : F.dclArgWidth n = wA := hwA_eq.symm
    have hj4 : ¬ (n + 1 + 3 + wE + wA + j - (n + 1) < 3 + F.dclDepthWidth) := by dsimp [wE]; omega
    have hj5 : ¬ (n + 1 + 3 + wE + wA + j - (n + 1) < 3 + F.dclDepthWidth + wA) := by
      dsimp [wE]; omega
    have hj6 : n + 1 + 3 + wE + wA + j - (n + 1) < 3 + F.dclDepthWidth + 2 * wA := by
      dsimp [wE]; omega
    have hj7 : n + 1 + 3 + wE + wA + j - (n + 1) - (3 + F.dclDepthWidth + wA) = j := by
      dsimp [wE]; omega
    simp [show ¬ (n + 1 + 3 + wE + wA + j < n) by omega,
      show ¬ (n + 1 + 3 + wE + wA + j = n) by omega,
      show ¬ (n + 1 + 3 + wE + wA + j - (n + 1) < 3) by omega, hD, hj4, hj5, hj6, hj7]) hb_out
  let ts18_base := setWorkTape (setWorkTape ts14_base lfA f_a 0) lfB f_b 0
  have h18_ul : ts18_base.workTapes lfULen = f_ul ∧ ts18_base.workHeads lfULen = 0 := by
    simp [ts18_base, show lfULen ≠ lfB by decide, show lfULen ≠ lfA by decide, h14_ul]
  have h18_ne : ∀ {j : Fin leafK}, j ≠ lfNT → j ≠ lfULen → j ≠ lfTag → j ≠ lfE →
      j ≠ lfA → j ≠ lfB → IsBlankTape (ts18_base.workTapes j) ∧ ts18_base.workHeads j = 0 :=
    fun h1 h2 h3 h4 h5 h6 ↦ by simp [ts18_base, h5, h6, h14_ne h1 h2 h3 h4]
  have h18_tmp := h18_ne (j := lfTmp1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨s19, hs19_le, ha19⟩ := haltsWith_clearUnary lfTmp1 inp
      (1 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13 + s14 + s15 +
        s16 + s17 + s18) wA (setIdxTape ts18_base f_idx_b 0) f_uwA hf_uwA h18_tmp.1 h18_tmp.2
  have hts18_comm : setWorkTape (setIdxTape ts18_base f_idx_b 0) lfTmp1 f_uwA 0 = ts18 := by
    dsimp only [ts18, ts17, ts16, ts15, ts18_base]
    conv_lhs => rw [setWorkTape_setIdxTape_comm, setWorkTape_comm (by decide : lfB ≠ lfTmp1),
      setWorkTape_comm (by decide : lfA ≠ lfTmp1)]
    conv_rhs => rw [setWorkTape_setIdxTape_comm ts14_base lfTmp1, setWorkTape_setIdxTape_comm _ lfA,
      setIdxTape_setIdxTape, setWorkTape_setIdxTape_comm _ lfB, setIdxTape_setIdxTape]
  rw [hts18_comm] at ha19
  let ts20 : RATMTapes leafK := { ts18_base with idxTape := fun _ ↦ .blank, idxHead := 0 }
  have hts19_eq : setIdxTape ts18_base f_idx_b 0 = setIdxTape ts20 f_idx_b 0 := by
    ext <;> simp [ts20, setIdxTape]
  obtain ⟨s20, hs20_le, ha20⟩ := haltsWith_clearIdxBlock_to inp
    (1 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13 + s14 + s15 + s16 +
      s17 + s18 + s19) w_b ts20 f_idx_b (isBinTape_nonblank hf_idx_b) hf_idx_b.2.1
    (fun _ ↦ rfl) rfl
  rw [← hts19_eq] at ha20
  have h18_ub := h18_ne (j := lfUB) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  obtain ⟨f_uB, hf_uB, s21, hs21_le, ha21⟩ :=
    haltsWith_buildLinearUnary (by decide : lfULen ≠ lfUB) inp
      (1 + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13 + s14 + s15 + s16 +
        s17 + s18 + s19 + s20) (2 * fm) fm (binLen n) ts20
      (fun j hj ↦ by simp [ts20, h18_ul.1, hf_ul.1 j hj])
      (by simp [ts20, h18_ul.1, hf_ul.2 (-1) (Or.inl (by decide))])
      (by simp [ts20, h18_ul.1, hf_ul.2 (binLen n : ℤ) (Or.inr le_rfl)]) (by simp [ts20, h18_ul.2])
      h18_ub.1 h18_ub.2
  rw [setWorkTape_swap_unchanged (by decide : lfUB ≠ lfULen) ts20 f_uB 0
    (by simp [ts20, h18_ul.2])] at ha21
  let ts_fin := setWorkTape ts20 lfUB f_uB 0
  have hf_uB' : IsUnaryTape f_uB (fm * (binLen n + 2)) := by
    rwa [show 2 * fm + fm * binLen n = fm * (binLen n + 2) by ring] at hf_uB
  have hblank_keep : ∀ i : Fin leafK,
      i ≠ lfNT → i ≠ lfULen → i ≠ lfUB → i ≠ lfTag → i ≠ lfE → i ≠ lfA → i ≠ lfB →
      IsBlankTape (ts_fin.workTapes i) ∧ ts_fin.workHeads i = 0 := fun i h1 h2 h3 h4 h5 h6 h7 ↦ by
    simp [ts_fin, ts20, h3, h18_ne h1 h2 h4 h5 h6 h7]
  have hmt_b : ∀ i : Fin mtK,
      IsBlankTape (ts_fin.workTapes (toLeaf i)) ∧ ts_fin.workHeads (toLeaf i) = 0 := fun i ↦ by
    have hne : ∀ {j : Fin leafK}, 25 ≤ j.1 → toLeaf i ≠ j := fun {j} hj heq ↦ by
      have hval := congrArg (Fin.val : Fin leafK → ℕ) heq
      rw [Fin.val_castLE] at hval; have hi : i.1 < 25 := i.isLt; omega
    exact hblank_keep (toLeaf i) (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide))
  have hscr_b : ∀ {j : Fin leafK}, 32 ≤ j.1 →
      IsBlankTape (ts_fin.workTapes j) ∧ ts_fin.workHeads j = 0 := fun {j} hj ↦ by
    have hne : ∀ x : Fin leafK, x.1 < 32 → j ≠ x := fun x hx h ↦ by subst h; omega
    exact hblank_keep j (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
      (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
  have hts_eq : ∀ j : Fin leafK, j ≠ lfUB →
      ts_fin.workTapes j = ts18_base.workTapes j ∧ ts_fin.workHeads j = ts18_base.workHeads j :=
    fun j hj ↦ by simp [ts_fin, ts20, hj]
  have hNT_f : ts_fin.workTapes lfNT = f_n ∧ ts_fin.workHeads lfNT = 0 := by
    simp [hts_eq lfNT (by decide), ts18_base, ts14_base, ts9, ts7, setWorkTape, setIdxTape,
      show lfNT ≠ lfULen by decide, show lfNT ≠ lfTag by decide, show lfNT ≠ lfE by decide,
      show lfNT ≠ lfA by decide, show lfNT ≠ lfB by decide]
  have hTag_f : ts_fin.workTapes lfTag = f_tag ∧ ts_fin.workHeads lfTag = 0 := by
    simp [hts_eq lfTag (by decide), ts18_base, ts14_base, setWorkTape,
      show lfTag ≠ lfE by decide, show lfTag ≠ lfA by decide, show lfTag ≠ lfB by decide]
  have hE_f : ts_fin.workTapes lfE = f_e ∧ ts_fin.workHeads lfE = 0 := by
    simp [hts_eq lfE (by decide), ts18_base, ts14_base, setWorkTape,
      show lfE ≠ lfA by decide, show lfE ≠ lfB by decide]
  have hA_f : ts_fin.workTapes lfA = f_a ∧ ts_fin.workHeads lfA = 0 := by
    simp [hts_eq lfA (by decide), ts18_base, setWorkTape, show lfA ≠ lfB by decide]
  have hB_f : ts_fin.workTapes lfB = f_b ∧ ts_fin.workHeads lfB = 0 := by
    simp [hts_eq lfB (by decide), ts18_base]
  refine ⟨ts_fin, ⟨hNT_f.1 ▸ hf_n, hNT_f.2, (hts_eq lfULen (by decide)).1 ▸ h18_ul.1 ▸ hf_ul,
    (hts_eq lfULen (by decide)).2 ▸ h18_ul.2, by simp [ts_fin, hf_uB'], by simp [ts_fin],
    hTag_f.1 ▸ hf_tag_bin, hTag_f.2, hE_f.1 ▸ hf_e_bin, hE_f.2, hA_f.1 ▸ hwA_eq ▸ hf_a_bin,
    hA_f.2, hB_f.1 ▸ hwA_eq ▸ hf_b_bin, hB_f.2, hmt_b, hscr_b (by decide), hscr_b (by decide),
    hscr_b (by decide), hscr_b (by decide), ⟨fun _ ↦ rfl, rfl⟩⟩, s1 + (s2 + (s3 + (s4 + (s5 +
    (s6 + (s7 + (s8 + (s9 + (s10 + (s11 + (s12 + (s13 + (s14 + (s15 + (s16 + (s17 + (s18 +
      (s19 + (s20 + s21))))))))))))))))))), ?_, ?_⟩
  · exact parseDCLHeaderConst_arith wE wA0 wA1 fm (binLen n) (binLen N) wA w_b s1 s2 s3 s4 s5 s6
      s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 binLen_add_linear_le rfl hs1_le
      (by omega) (by omega) (by omega) hs5_le hs6_le hs7_le hs8_le (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hs16_le (by omega) (by omega) hs19_le hs20_le
      (by omega) hs21_le
  · have hc := haltsAt_seq ha1 (haltsAt_seq ha2 (haltsAt_seq ha3 (haltsAt_seq ha4 (haltsAt_seq ha5
      (haltsAt_seq ha6 (haltsAt_seq ha7 (haltsAt_seq ha8 (haltsAt_seq ha9 (haltsAt_seq ha10
        (haltsAt_seq ha11 (haltsAt_seq ha12 (haltsAt_seq ha13 (haltsAt_seq ha14 (haltsAt_seq ha15
          (haltsAt_seq ha16 (haltsAt_seq ha17 (haltsAt_seq ha18 (haltsAt_seq ha19
            (haltsAt_seq ha20 ha21)))))))))))))))))))
    simpa [parseDCLHeader, c0, c1, wE, wA0, wA1, Nat.add_assoc] using hc
end TMBlock
end Papers.lipics_mfcs_2024_10
