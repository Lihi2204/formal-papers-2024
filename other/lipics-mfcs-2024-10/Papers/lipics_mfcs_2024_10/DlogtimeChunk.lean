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

public import «Papers».lipics_mfcs_2024_10.DlogtimeBinMul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Amortized Binary Chunk Extraction (`DlogtimeChunk`)

Extends `DlogtimeBinMul` with verified `TMBlock` subroutines for extracting `w`-bit chunks
`binChunk val w m` from arbitrary-width `IsBinTape` work tapes in `O(W + w + wm + 1)` amortized
time regardless of how large `m` is:
- `advanceByUOrEnd`: advances `src` by `min w (W_val - off)` cells using unary counter `u`.
- `copyChunkZeroPad`: copies `w` bits starting at `src`'s head (zero-padding past `.blank`).
- `extractBinChunk`: computes `binChunk val w m` via amortized `decBinCheck` in
  `O(W + w + wm + 1)` total steps.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

namespace TMBlock

private theorem workTapes_setWorkTape_eq {k : ℕ} (ts : RATMTapes k) (i : Fin k)
    (t : ℤ → RATMSym) (h : ℤ) (j : Fin k) :
    (setWorkTape ts i t h).workTapes j = if j = i then t else ts.workTapes j := by
  by_cases hj : j = i <;> simp [setWorkTape, hj]

private theorem workHeads_setWorkTape_eq {k : ℕ} (ts : RATMTapes k) (i : Fin k)
    (t : ℤ → RATMSym) (h : ℤ) (j : Fin k) :
    (setWorkTape ts i t h).workHeads j = if j = i then h else ts.workHeads j := by
  by_cases hj : j = i <;> simp [setWorkTape, hj]

/-! ### Chunk Algebra on `IsBinTape` -/

/-- Reading `w` bits starting at offset `off` (padded with `.zero` past `W_val`) equals
`(val / 2 ^ off) % 2 ^ w`. -/
theorem sum_binTape_shift_eq {f : ℤ → RATMSym} {W_val val off w : ℕ}
    (hf : IsBinTape f W_val val) :
    ∑ j ∈ Finset.range w,
        (if f ((off + j : ℕ) : ℤ) = .one then 1 else 0) * 2 ^ j =
      (val / 2 ^ off) % 2 ^ w := by
  let b : ℕ → ℕ := fun k ↦ if f (k : ℤ) = .one then 1 else 0
  have hb_zero : ∀ k ≥ W_val, b k = 0 := fun k hk ↦ by
    simp [b, hf.2.1 k (Or.inr (by omega))]
  let N := max W_val (off + w)
  have hvalN : val = ∑ k ∈ Finset.range N, b k * 2 ^ k := by
    rw [← hf.2.2, ← Finset.sum_range_add_sum_Ico _ (le_max_left W_val (off + w) : W_val ≤ N)]
    have hhi : ∑ k ∈ Finset.Ico W_val N, b k * 2 ^ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [hb_zero k (Finset.mem_Ico.mp hk).1]
    rw [hhi, Nat.add_zero]
  have hlo : ∑ k ∈ Finset.range off, b k * 2 ^ k < 2 ^ off := by
    have hle : ∑ k ∈ Finset.range off, b k * 2 ^ k ≤ ∑ k ∈ Finset.range off, 2 ^ k := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      dsimp only [b]; split_ifs <;> simp
    have hpow : ∑ k ∈ Finset.range off, 2 ^ k < 2 ^ off := by
      clear hle hvalN hb_zero
      induction off with
      | zero => simp
      | succ d ih => rw [Finset.sum_range_succ, pow_succ]; omega
    exact lt_of_le_of_lt hle hpow
  have hmid : ∑ k ∈ Finset.Ico off (off + w), b k * 2 ^ k =
      2 ^ off * ∑ j ∈ Finset.range w, b (off + j) * 2 ^ j := by
    rw [Finset.mul_sum]
    have hbij : ∑ k ∈ Finset.Ico off (off + w), b k * 2 ^ k =
        ∑ j ∈ Finset.range w, b (off + j) * 2 ^ (off + j) := by
      refine Finset.sum_bij (fun k _ ↦ k - off) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨off + j, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have hkk : off + (k - off) = k := by omega
        rw [hkk]
    rw [hbij]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add]; ring
  have hmid_lt : ∑ j ∈ Finset.range w, b (off + j) * 2 ^ j < 2 ^ w := by
    have hle : ∑ j ∈ Finset.range w, b (off + j) * 2 ^ j ≤ ∑ j ∈ Finset.range w, 2 ^ j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp only [b]; split_ifs <;> simp
    have hpow : ∑ j ∈ Finset.range w, 2 ^ j < 2 ^ w := by
      clear hle hvalN hb_zero hlo hmid
      induction w with
      | zero => simp
      | succ d ih => rw [Finset.sum_range_succ, pow_succ]; omega
    exact lt_of_le_of_lt hle hpow
  have hhi_eq : ∑ k ∈ Finset.Ico (off + w) N, b k * 2 ^ k =
      2 ^ off * (2 ^ w * ∑ j ∈ Finset.range (N - (off + w)), b (off + w + j) * 2 ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have hbij : ∑ k ∈ Finset.Ico (off + w) N, b k * 2 ^ k =
        ∑ j ∈ Finset.range (N - (off + w)), b (off + w + j) * 2 ^ (off + w + j) := by
      refine Finset.sum_bij (fun k _ ↦ k - (off + w)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨off + w + j, Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Ico] at hk
        have hkk : off + w + (k - (off + w)) = k := by omega
        rw [hkk]
    rw [hbij]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add, pow_add]; ring
  let lo := ∑ k ∈ Finset.range off, b k * 2 ^ k
  let C := ∑ j ∈ Finset.range w, b (off + j) * 2 ^ j
  let Q := ∑ j ∈ Finset.range (N - (off + w)), b (off + w + j) * 2 ^ j
  have hdecomp : val = lo + 2 ^ off * (C + 2 ^ w * Q) := by
    rw [hvalN, ← Finset.sum_range_add_sum_Ico _ (le_trans (Nat.le_add_right off w)
        (le_max_right W_val (off + w)) : off ≤ N),
      ← Finset.sum_Ico_consecutive _ (Nat.le_add_right off w)
        (le_max_right W_val (off + w) : off + w ≤ N)]
    rw [hmid, hhi_eq]
    ring
  rw [hdecomp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos off), Nat.div_eq_of_lt hlo,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmid_lt]

/-- At `off = min (m * w) W_val`, `(val / 2 ^ off) % 2 ^ w` equals `binChunk val w m`. -/
theorem binChunk_eq_of_min_off {f : ℤ → RATMSym} {W_val val m w : ℕ}
    (hf : IsBinTape f W_val val) :
    (val / 2 ^ min (m * w) W_val) % 2 ^ w = binChunk val w m := by
  by_cases hmw : m * w ≤ W_val
  · simp [Nat.min_eq_left hmw, binChunk]
  · have hlt : W_val < m * w := Nat.lt_of_not_le hmw
    have hval_lt : val < 2 ^ W_val := by
      rw [← hf.2.2]
      have hle : ∑ j ∈ Finset.range W_val, (if f j = .one then 1 else 0) * 2 ^ j ≤
          ∑ j ∈ Finset.range W_val, 2 ^ j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs <;> simp
      have hpow : ∑ j ∈ Finset.range W_val, 2 ^ j < 2 ^ W_val := by
        clear hle hf hmw hlt
        induction W_val with
        | zero => simp
        | succ d ih => rw [Finset.sum_range_succ, pow_succ]; omega
      exact lt_of_le_of_lt hle hpow
    have hval_lt2 : val < 2 ^ (m * w) :=
      lt_of_lt_of_le hval_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hlt))
    simp [Nat.min_eq_right (Nat.le_of_lt hlt), binChunk, Nat.div_eq_of_lt hval_lt,
      Nat.div_eq_of_lt hval_lt2]

/-! ### Bounded Advance (`advanceByUOrEnd`) -/

/-- Advance `src` right up to `w` cells (stopping early if `ws src = .blank`), using unary `u`
(`1^w`, head `0`) and rewinding `u` back to `0`. Runs in `≤ 4 * w + 6` steps. -/
@[expose] def advanceByUOrEnd {k : ℕ} (u src : Fin k) : TMBlock k :=
  seq
    (whileLoop (fun _ ws _ ↦ decide (ws u ≠ .blank ∧ ws src ≠ .blank))
      (workAct2 u src (fun _ cu cs ↦ ((cu, .right), (cs, .right)))))
    (rewindAnyWork u)

theorem haltsWith_advanceByUOrEnd {k : ℕ} {u src : Fin k} (hus : u ≠ src)
    (inp : ℕ → RATMSym) (t₀ w off W_val val : ℕ) (hoff : off ≤ W_val) (ts : RATMTapes k)
    (hu : IsUnaryTape (ts.workTapes u) w) (huhd : ts.workHeads u = 0)
    (hsrc : IsBinTape (ts.workTapes src) W_val val) (hshd : ts.workHeads src = off) :
    (advanceByUOrEnd u src).HaltsWith inp t₀ ts (4 * w + 6)
      (setWorkTape (setWorkTape ts src (ts.workTapes src) (min (off + w) W_val : ℕ))
        u (ts.workTapes u) 0) := by
  have hsrc_non : ∀ j : ℕ, j < W_val → ts.workTapes src j ≠ .blank := fun j hj ↦ by
    rcases hsrc.1 j hj with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  have hsrc_end : ts.workTapes src W_val = .blank := hsrc.2.1 W_val (Or.inr le_rfl)
  let d := min w (W_val - off)
  let mkS : ℕ → RATMTapes k := fun r ↦
    setWorkTape (setWorkTape ts src (ts.workTapes src) (off + r : ℕ)) u (ts.workTapes u) (r : ℤ)
  have hw : ∀ rem r t₁ : ℕ, r + rem = d →
      (whileLoop (fun _ ws _ ↦ decide (ws u ≠ .blank ∧ ws src ≠ .blank))
        (workAct2 u src (fun _ cu cs ↦ ((cu, .right), (cs, .right))))).HaltsAt
        inp t₁ (mkS r) (2 * rem + 1) (mkS d) := by
    intro rem; induction rem with
    | zero =>
      intro r t₁ hr
      have hrd : r = d := by omega
      subst hrd
      have hc : decide ((mkS d).workTapes u ((mkS d).workHeads u) ≠ .blank ∧
          (mkS d).workTapes src ((mkS d).workHeads src) ≠ .blank) = false := by
        simp only [mkS, workTapes_setWorkTape_eq, workHeads_setWorkTape_eq, ↓reduceIte,
          hus.symm]
        by_cases hdw : d = w
        · rw [hdw, hu.2 w (Or.inr le_rfl)]; simp
        · have hcast : (off : ℤ) + (d : ℤ) = (W_val : ℤ) := by omega
          rw [show ((off + d : ℕ) : ℤ) = (off : ℤ) + (d : ℤ) by push_cast; rfl, hcast, hsrc_end]
          simp
      exact haltsAt_whileLoop_false hc
    | succ rem ih =>
      intro r t₁ hr
      have hur : ts.workTapes u r ≠ .blank := by rw [hu.1 r (by omega)]; decide
      have hsr : ts.workTapes src ((off : ℤ) + (r : ℤ)) ≠ .blank := by
        rw [show (off : ℤ) + (r : ℤ) = ((off + r : ℕ) : ℤ) by omega]
        exact hsrc_non (off + r) (by omega)
      have hc : decide ((mkS r).workTapes u ((mkS r).workHeads u) ≠ .blank ∧
          (mkS r).workTapes src ((mkS r).workHeads src) ≠ .blank) = true := by
        simp [mkS, hus.symm, hur, hsr]
      have hbody : (workAct2 u src (fun _ cu cs ↦ ((cu, .right), (cs, .right)))).HaltsAt
          inp (t₁ + 1) (mkS r) 1 (mkS (r + 1)) := by
        have hact := haltsAt_workAct2 hus
          (fun _ cu cs ↦ ((cu, .right), (cs, .right))) inp (t₁ + 1) (mkS r)
        convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z; by_cases hlu : l = u
          · subst hlu; simp [mkS, hus, Function.update_eq_self]
          · by_cases hls : l = src
            · subst hls; simp [mkS, hus.symm, Function.update_eq_self]
            · simp [mkS, hlu, hls]
        · funext l; simp only [mkS, workHeads_setWorkTape_eq, TapeMove.delta]
          by_cases hlu : l = u
          · subst hlu; simp [hus]
          · by_cases hls : l = src
            · subst hls; simp [hus.symm]; ring
            · simp [hlu, hls]
      have hwh := ih (r + 1) (t₁ + 1 + 1) (by omega)
      have hstep := haltsAt_whileLoop_step hc hbody (by simpa [Nat.add_assoc] using hwh)
      have hst : 1 + 1 + (2 * rem + 1) = 2 * (rem + 1) + 1 := by omega
      rwa [hst] at hstep
  have hinit : mkS 0 = ts := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hlu : l = u
      · subst hlu; simp [mkS]
      · by_cases hls : l = src
        · subst hls; simp [mkS, hus.symm]
        · simp [mkS, hlu, hls]
    · funext l; by_cases hlu : l = u
      · subst hlu; simp [mkS, huhd]
      · by_cases hls : l = src
        · subst hls; simp [mkS, hus.symm, hshd]
        · simp [mkS, hlu, hls]
  have haw := hw d 0 t₀ (Nat.zero_add d)
  rw [hinit] at haw
  have hrew := haltsWith_rewindAnyWork u inp (t₀ + (2 * d + 1)) w d (by omega) (mkS d)
    (fun j hj ↦ by simp [mkS, hu.1 j hj])
    (by simp [mkS, hu.2 (-1) (Or.inl (by omega))])
    (by simp [mkS, hu.2 w (Or.inr le_rfl)])
    (by simp [mkS])
  rcases hrew with ⟨s₂, hs₂, harew⟩
  have hfin : setWorkTape (mkS d) u ((mkS d).workTapes u) 0 =
      setWorkTape (setWorkTape ts src (ts.workTapes src) (min (off + w) W_val : ℕ))
        u (ts.workTapes u) 0 := by
    have hmin : off + d = min (off + w) W_val := by omega
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = u
      · subst hl; simp [mkS]
      · by_cases hls : l = src
        · subst hls; simp [mkS, hus.symm]
        · simp [mkS, hl, hls]
    · funext l; by_cases hl : l = u
      · subst hl; simp [mkS]
      · by_cases hls : l = src
        · subst hls
          simp only [mkS, workHeads_setWorkTape_eq, hus.symm, ↓reduceIte]
          exact_mod_cast hmin
        · simp [mkS, hl, hls]
  rw [hfin] at harew
  refine ⟨(2 * d + 1) + s₂, by omega, ?_⟩
  unfold advanceByUOrEnd
  exact haltsAt_seq haw harew

/-! ### Zero-Padded Chunk Copy (`copyChunkZeroPad`) -/

/-- Copy `w` bits starting at `src`'s head `off ≤ W_val` onto blank `dst` (head `0`), padding with
`.zero` once `src` hits `.blank` (`W_val`), rewinding `u` and `dst` to `0` and leaving `src` head
at `min (off + w) W_val`. Runs in `≤ 11 * w + 10` steps. -/
@[expose] def copyChunkZeroPad {k : ℕ} (u src dst : Fin k) : TMBlock k :=
  seq
    (whileLoop (fun _ ws _ ↦ decide (ws u ≠ .blank))
      (seq
        (ifElse (fun _ ws _ ↦ decide (ws src = .one))
          (workWrite dst .one .right) (workWrite dst .zero .right))
        (seq
          (ifElse (fun _ ws _ ↦ decide (ws src ≠ .blank))
            (workMoveRight src) (noop k))
          (workMoveRight u))))
    (seq (rewindFromEndWork u) (rewindFromEndWork dst))

theorem haltsWith_copyChunkZeroPad {k : ℕ} {u src dst : Fin k}
    (hus : u ≠ src) (hud : u ≠ dst) (hsd : src ≠ dst)
    (inp : ℕ → RATMSym) (t₀ w off W_val val : ℕ) (hoff : off ≤ W_val) (ts : RATMTapes k)
    (hu : IsUnaryTape (ts.workTapes u) w) (huhd : ts.workHeads u = 0)
    (hsrc : IsBinTape (ts.workTapes src) W_val val) (hshd : ts.workHeads src = off)
    (hdblank : IsBlankTape (ts.workTapes dst)) (hdhd : ts.workHeads dst = 0) :
    ∃ f_d, IsBinTape f_d w ((val / 2 ^ off) % 2 ^ w) ∧
      (copyChunkZeroPad u src dst).HaltsWith inp t₀ ts (11 * w + 10)
        (setWorkTape (setWorkTape (setWorkTape ts dst f_d 0) src (ts.workTapes src)
          (min (off + w) W_val : ℕ)) u (ts.workTapes u) 0) := by
  let partD : ℕ → ℤ → RATMSym := fun r z ↦
    if 0 ≤ z ∧ z < (r : ℤ) then
      if ts.workTapes src ((off : ℤ) + z) = .one then .one else .zero
    else .blank
  let mkS : ℕ → RATMTapes k := fun r ↦
    setWorkTape (setWorkTape (setWorkTape ts dst (partD r) (r : ℤ))
      src (ts.workTapes src) (min (off + r) W_val : ℕ)) u (ts.workTapes u) (r : ℤ)
  have hw : ∀ rem r t₁ : ℕ, r + rem = w →
      (whileLoop (fun _ ws _ ↦ decide (ws u ≠ .blank))
        (seq
          (ifElse (fun _ ws _ ↦ decide (ws src = .one))
            (workWrite dst .one .right) (workWrite dst .zero .right))
          (seq (ifElse (fun _ ws _ ↦ decide (ws src ≠ .blank)) (workMoveRight src) (noop k))
            (workMoveRight u)))).HaltsWith inp t₁ (mkS r) (6 * rem + 1) (mkS w) := by
    intro rem; induction rem with
    | zero =>
      intro r t₁ hr
      have hrw : r = w := by omega
      have hc : decide ((mkS r).workTapes u ((mkS r).workHeads u) ≠ .blank) = false := by
        simp [mkS, hrw, hu.2 w (Or.inr le_rfl)]
      rw [← hrw]
      exact ⟨1, le_rfl, haltsAt_whileLoop_false hc⟩
    | succ rem ih =>
      intro r t₁ hr
      have hc : decide ((mkS r).workTapes u ((mkS r).workHeads u) ≠ .blank) = true := by
        simp [mkS, hu.1 r (by omega)]
      have hmin_eq : ts.workTapes src (min (off + r) W_val : ℕ) = .one ↔
          ts.workTapes src ((off + r : ℕ) : ℤ) = .one := by
        by_cases hlt : off + r < W_val
        · simp [Nat.min_eq_left (Nat.le_of_lt hlt)]
        · have hge : W_val ≤ off + r := Nat.le_of_not_lt hlt
          simp only [Nat.min_eq_right hge]
          rw [hsrc.2.1 W_val (Or.inr le_rfl), hsrc.2.1 (off + r : ℕ) (Or.inr (by omega))]
      have hif1 : (ifElse (fun _ ws _ ↦ decide (ws src = .one))
          (workWrite dst .one .right) (workWrite dst .zero .right)).HaltsAt inp (t₁ + 1)
          (mkS r) 2
          (setWorkTape (setWorkTape (setWorkTape ts dst (partD (r + 1)) (r + 1 : ℕ))
            src (ts.workTapes src) (min (off + r) W_val : ℕ)) u (ts.workTapes u) r) := by
        by_cases h1 : ts.workTapes src ((off + r : ℕ) : ℤ) = .one
        · have h1' : ts.workTapes src (min (off + r) W_val : ℕ) = .one := hmin_eq.mpr h1
          have hcs : decide ((mkS r).workTapes src ((mkS r).workHeads src) = .one) = true := by
            simp only [mkS, workTapes_setWorkTape_ne hus.symm, workHeads_setWorkTape_ne hus.symm,
              workTapes_setWorkTape_self, workHeads_setWorkTape_self, h1', decide_true]
          have hwr : (workWrite dst .one .right).HaltsAt inp (t₁ + 1 + 1) (mkS r) 1
              (setWorkTape (setWorkTape (setWorkTape ts dst (partD (r + 1)) (r + 1 : ℕ))
                src (ts.workTapes src) (min (off + r) W_val : ℕ)) u (ts.workTapes u) r) := by
            have hact := haltsAt_workAct dst (fun _ _ ↦ (.one, .right)) inp (t₁ + 1 + 1) (mkS r)
            dsimp only [workWrite]; dsimp only at hact; convert hact using 1
            refine RATMTapes.ext ?_ ?_ rfl rfl
            · funext l z; by_cases hlu : l = u
              · subst hlu; simp [mkS, hud]
              · by_cases hls : l = src
                · subst hls; simp [mkS, hlu, hsd]
                · by_cases hld : l = dst
                  · subst hld
                    simp only [mkS, workTapes_setWorkTape_eq, workHeads_setWorkTape_eq, hlu, hls,
                      ↓reduceIte]
                    by_cases hz : z = (r : ℤ)
                    · subst hz; rw [Function.update_self]; dsimp only [partD]
                      have h1z : ts.workTapes src ((off : ℤ) + (r : ℤ)) = .one := by
                        simpa [Nat.cast_add] using h1
                      simp [h1z]
                    · rw [Function.update_of_ne hz]; dsimp only [partD]
                      split_ifs <;> first | rfl | omega
                  · simp [mkS, hlu, hls, hld]
            · funext l; simp only [mkS, workHeads_setWorkTape_eq, TapeMove.delta]
              by_cases hlu : l = u
              · subst hlu; simp [hud]
              · by_cases hls : l = src
                · subst hls; simp [hlu, hsd]
                · by_cases hld : l = dst
                  · subst hld; simp [hlu, hls]
                  · simp [hlu, hls, hld]
          exact haltsAt_ifElse_true hcs hwr
        · have h1' : ts.workTapes src (min (off + r) W_val : ℕ) ≠ .one :=
            fun hx ↦ h1 (hmin_eq.mp hx)
          have hcs : decide ((mkS r).workTapes src ((mkS r).workHeads src) = .one) = false := by
            simp only [mkS, workTapes_setWorkTape_ne hus.symm, workHeads_setWorkTape_ne hus.symm,
              workTapes_setWorkTape_self, workHeads_setWorkTape_self, h1', decide_false]
          have hwr : (workWrite dst .zero .right).HaltsAt inp (t₁ + 1 + 1) (mkS r) 1
              (setWorkTape (setWorkTape (setWorkTape ts dst (partD (r + 1)) (r + 1 : ℕ))
                src (ts.workTapes src) (min (off + r) W_val : ℕ)) u (ts.workTapes u) r) := by
            have hact := haltsAt_workAct dst (fun _ _ ↦ (.zero, .right)) inp (t₁ + 1 + 1) (mkS r)
            dsimp only [workWrite]; dsimp only at hact; convert hact using 1
            refine RATMTapes.ext ?_ ?_ rfl rfl
            · funext l z; by_cases hlu : l = u
              · subst hlu; simp [mkS, hud]
              · by_cases hls : l = src
                · subst hls; simp [mkS, hlu, hsd]
                · by_cases hld : l = dst
                  · subst hld
                    simp only [mkS, workTapes_setWorkTape_eq, workHeads_setWorkTape_eq, hlu, hls,
                      ↓reduceIte]
                    by_cases hz : z = (r : ℤ)
                    · subst hz; rw [Function.update_self]; dsimp only [partD]
                      have h1z : ts.workTapes src ((off : ℤ) + (r : ℤ)) ≠ .one := by
                        simpa [Nat.cast_add] using h1
                      simp [h1z]
                    · rw [Function.update_of_ne hz]; dsimp only [partD]
                      split_ifs <;> first | rfl | omega
                  · simp [mkS, hlu, hls, hld]
            · funext l; simp only [mkS, workHeads_setWorkTape_eq, TapeMove.delta]
              by_cases hlu : l = u
              · subst hlu; simp [hud]
              · by_cases hls : l = src
                · subst hls; simp [hlu, hsd]
                · by_cases hld : l = dst
                  · subst hld; simp [hlu, hls]
                  · simp [hlu, hls, hld]
          exact haltsAt_ifElse_false hcs hwr
      let stA := setWorkTape (setWorkTape (setWorkTape ts dst (partD (r + 1)) (r + 1 : ℕ))
        src (ts.workTapes src) (min (off + r) W_val : ℕ)) u (ts.workTapes u) r
      let stB := setWorkTape (setWorkTape (setWorkTape ts dst (partD (r + 1)) (r + 1 : ℕ))
        src (ts.workTapes src) (min (off + (r + 1)) W_val : ℕ)) u (ts.workTapes u) r
      have hif2 : ∃ s_m, s_m ≤ 2 ∧
          (ifElse (fun _ ws _ ↦ decide (ws src ≠ .blank)) (workMoveRight src) (noop k)).HaltsAt
            inp (t₁ + 1 + 2) stA s_m stB := by
        by_cases hlt : off + r < W_val
        · have hne_b : ts.workTapes src (min (off + r) W_val : ℕ) ≠ .blank := by
            simp only [Nat.min_eq_left (Nat.le_of_lt hlt)]
            rcases hsrc.1 (off + r) hlt with h0 | h1
            · rw [h0]; decide
            · rw [h1]; decide
          have hcs : decide (stA.workTapes src (stA.workHeads src) ≠ .blank) = true := by
            simp only [stA, workTapes_setWorkTape_ne hus.symm, workHeads_setWorkTape_ne hus.symm,
              workTapes_setWorkTape_self, workHeads_setWorkTape_self, hne_b, ne_eq,
              not_false_eq_true, decide_true]
          have hmv : (workMoveRight src).HaltsAt inp (t₁ + 1 + 2 + 1) stA 1 stB := by
            have hact := haltsAt_workAct src (fun _ sym ↦ (sym, .right)) inp
              (t₁ + 1 + 2 + 1) stA
            dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
            refine RATMTapes.ext ?_ ?_ rfl rfl
            · funext l z; by_cases hlu : l = u
              · subst hlu; simp [stA, stB, hus, Function.update_eq_self]
              · by_cases hls : l = src
                · subst hls; simp [stA, stB, hus.symm, Function.update_eq_self]
                · by_cases hld : l = dst
                  · subst hld; simp [stA, stB, hlu, hls]
                  · simp [stA, stB, hlu, hls, hld]
            · funext l; simp only [stA, stB, workHeads_setWorkTape_eq, TapeMove.delta]
              by_cases hlu : l = u
              · subst hlu; simp [hus]
              · by_cases hls : l = src
                · subst hls; simp [hus.symm]; omega
                · by_cases hld : l = dst
                  · subst hld; simp [hlu, hls]
                  · simp [hlu, hls, hld]
          exact ⟨2, le_rfl, haltsAt_ifElse_true hcs hmv⟩
        · have hge : W_val ≤ off + r := Nat.le_of_not_lt hlt
          have hcs : decide (stA.workTapes src (stA.workHeads src) ≠ .blank) = false := by
            simp [stA, hus.symm, Nat.min_eq_right hge, hsrc.2.1 W_val (Or.inr le_rfl)]
          have hst_eq : stA = stB := by
            refine RATMTapes.ext ?_ ?_ rfl rfl
            · funext l z; by_cases hlu : l = u
              · subst hlu; simp [stA, stB]
              · by_cases hls : l = src
                · subst hls; simp [stA, stB, hus.symm]
                · simp [stA, stB, hlu, hls]
            · funext l; by_cases hlu : l = u
              · subst hlu; simp [stA, stB]
              · by_cases hls : l = src
                · subst hls
                  have hmin1 : min (off + r) W_val = W_val := Nat.min_eq_right hge
                  have hmin2 : min (off + (r + 1)) W_val = W_val := Nat.min_eq_right (by omega)
                  simp [stA, stB, hus.symm, hmin1, hmin2]
                · simp [stA, stB, hlu, hls]
          rw [← hst_eq]
          exact ⟨1, by omega, haltsAt_ifElse_false hcs (haltsAt_noop inp _ _)⟩
      rcases hif2 with ⟨s_m, hs_m, ha_if2⟩
      have hmu : (workMoveRight u).HaltsAt inp (t₁ + 1 + 2 + s_m) stB 1 (mkS (r + 1)) := by
        have hact := haltsAt_workAct u (fun _ sym ↦ (sym, .right)) inp
          (t₁ + 1 + 2 + s_m) stB
        dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z; by_cases hlu : l = u
          · subst hlu; simp [stB, mkS, Function.update_eq_self]
          · by_cases hls : l = src
            · subst hls; simp [stB, mkS, hlu]
            · by_cases hld : l = dst
              · subst hld; simp [stB, mkS, hlu, hls]
              · simp [stB, mkS, hlu, hls, hld]
        · funext l; simp only [stB, mkS, workHeads_setWorkTape_eq, TapeMove.delta]
          by_cases hlu : l = u
          · subst hlu; simp
          · by_cases hls : l = src
            · subst hls; simp [hlu]
            · by_cases hld : l = dst
              · subst hld; simp [hlu, hls]
              · simp [hlu, hls, hld]
      have hbody := haltsAt_seq hif1 (haltsAt_seq ha_if2 hmu)
      obtain ⟨s_rest, hs_rest, ha_rest⟩ := ih (r + 1) (t₁ + 1 + (2 + s_m + 1)) (by omega)
      exact ⟨1 + (2 + s_m + 1) + s_rest, by omega,
        haltsAt_whileLoop_step hc hbody (by simpa [Nat.add_assoc] using ha_rest)⟩
  have hinit : mkS 0 = ts := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hlu : l = u
      · subst hlu; simp [mkS]
      · by_cases hls : l = src
        · subst hls; simp [mkS, hlu]
        · by_cases hld : l = dst
          · subst hld
            have h0 : partD 0 z = .blank := by
              dsimp only [partD]; split_ifs <;> first | rfl | omega
            simpa [mkS, hlu, hls, h0] using (hdblank z).symm
          · simp [mkS, hlu, hls, hld]
    · funext l; by_cases hlu : l = u
      · subst hlu; simp [mkS, huhd]
      · by_cases hls : l = src
        · subst hls; simp [mkS, hlu, hshd]; omega
        · by_cases hld : l = dst
          · subst hld; simp [mkS, hlu, hls, hdhd]
          · simp [mkS, hlu, hls, hld]
  obtain ⟨s₁, hs₁, haw⟩ := hw w 0 t₀ (Nat.zero_add w)
  rw [hinit] at haw
  have hrewU := haltsWith_rewindFromEndWork u inp (t₀ + s₁) w (mkS w)
    (fun j hj ↦ by simp [mkS, hu.1 j hj])
    (by simp [mkS, hu.2 (-1) (Or.inl (by omega))])
    (by simp [mkS])
  rcases hrewU with ⟨s₂, hs₂, harewU⟩
  have hrewD := haltsWith_rewindFromEndWork dst inp (t₀ + s₁ + s₂) w
    (setWorkTape (mkS w) u ((mkS w).workTapes u) 0)
    (fun j hj ↦ by
      simp only [mkS, workTapes_setWorkTape_ne hud.symm, workTapes_setWorkTape_ne hsd.symm,
        workTapes_setWorkTape_self, partD]
      split_ifs <;> first | decide | omega)
    (by
      simp only [mkS, workTapes_setWorkTape_ne hud.symm, workTapes_setWorkTape_ne hsd.symm,
        workTapes_setWorkTape_self, partD]
      split_ifs <;> first | rfl | omega)
    (by simp [mkS, workHeads_setWorkTape_ne hud.symm, workHeads_setWorkTape_ne hsd.symm])
  rcases hrewD with ⟨s₃, hs₃, harewD⟩
  have hfin : setWorkTape (setWorkTape (mkS w) u ((mkS w).workTapes u) 0) dst
        ((setWorkTape (mkS w) u ((mkS w).workTapes u) 0).workTapes dst) 0 =
      setWorkTape (setWorkTape (setWorkTape ts dst (partD w) 0) src (ts.workTapes src)
        (min (off + w) W_val : ℕ)) u (ts.workTapes u) 0 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hld : l = dst
      · subst hld; simp [mkS, hud.symm, hsd.symm]
      · by_cases hlu : l = u
        · subst hlu; simp [mkS, hld]
        · by_cases hls : l = src
          · subst hls; simp [mkS, hld, hlu]
          · simp [mkS, hld, hlu, hls]
    · funext l; by_cases hld : l = dst
      · subst hld; simp [mkS, hud.symm, hsd.symm]
      · by_cases hlu : l = u
        · subst hlu; simp [mkS, hld]
        · by_cases hls : l = src
          · subst hls; simp [mkS, hld, hlu]
          · simp [mkS, hld, hlu, hls]
  rw [hfin] at harewD
  have hbin : IsBinTape (partD w) w ((val / 2 ^ off) % 2 ^ w) := by
    refine ⟨fun j hj ↦ ?_, fun z hz ↦ ?_, ?_⟩
    · dsimp only [partD]; split_ifs <;> first | (left; rfl) | (right; rfl) | omega
    · dsimp only [partD]; split_ifs <;> first | rfl | omega
    · rw [← sum_binTape_shift_eq hsrc]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjw : j < w := Finset.mem_range.mp hj
      have hpart_j : partD w (j : ℤ) = if ts.workTapes src ((off + j : ℕ) : ℤ) = .one
          then .one else .zero := by
        simp only [partD, Nat.cast_nonneg, Int.ofNat_lt.mpr hjw, and_self, ↓reduceIte,
          Nat.cast_add]
      rw [hpart_j]
      simp
  refine ⟨partD w, hbin, s₁ + (s₂ + s₃), by omega, ?_⟩
  unfold copyChunkZeroPad
  exact haltsAt_seq haw (by simpa [Nat.add_assoc] using haltsAt_seq harewU harewD)

/-! ### Full Chunk Extraction (`extractBinChunk`) -/

/-- Extract `binChunk val w m` from `src` (`IsBinTape _ W_val val`) using unary width `u` (`1^w`,
`w ≥ 1`), binary chunk index `mCtr` (`IsBinTape _ wm m`, cleared to blank afterward), flag `okFlag`
(blank before/after), and blank output `dst` (`IsBinTape _ w (binChunk val w m)`). Runs in
`≤ 4 * W_val + 4 * w + 10 * wm + 11 * w + ...` (`O(W_val + w + wm + 1)`) amortized steps. -/
@[expose] def extractBinChunk {k : ℕ} (src mCtr okFlag u dst : Fin k) : TMBlock k :=
  seq (decBinCheck mCtr okFlag)
    (seq
      (whileLoop (fun _ ws _ ↦ decide (ws okFlag = .one ∧ ws src ≠ .blank))
        (seq (advanceByUOrEnd u src) (decBinCheck mCtr okFlag)))
      (seq (copyChunkZeroPad u src dst)
        (seq (rewindAnyWork src)
          (seq (clearWork mCtr) (workWrite okFlag .blank .stay)))))

private theorem tz2_sum_le_pred {wm m L : ℕ} (hm : m < 2 ^ wm) (hLm : L ≤ m + 1) :
    ∑ j ∈ Finset.range L, tz2 (m - j) ≤ L + wm := by
  by_cases hle : L ≤ m
  · exact tz2_sum_le hm hle
  · have hLeq : L = m + 1 := by omega
    subst hLeq
    rw [Finset.sum_range_succ, Nat.sub_self, tz2, Nat.add_zero]
    exact le_trans (tz2_sum_le hm le_rfl) (by omega)

theorem haltsWith_extractBinChunk {k : ℕ} {src mCtr okFlag u dst : Fin k}
    (hsm : src ≠ mCtr) (hsf : src ≠ okFlag) (hsu : src ≠ u) (hsd : src ≠ dst)
    (hmf : mCtr ≠ okFlag) (hmu : mCtr ≠ u) (hmd : mCtr ≠ dst)
    (hfu : okFlag ≠ u) (hfd : okFlag ≠ dst) (hud : u ≠ dst)
    (inp : ℕ → RATMSym) (t₀ W_val val wm m w : ℕ) (hw_pos : 1 ≤ w) (ts : RATMTapes k)
    (hsrc : IsBinTape (ts.workTapes src) W_val val) (hshd : ts.workHeads src = 0)
    (hm : IsBinTape (ts.workTapes mCtr) wm m) (hmhd : ts.workHeads mCtr = 0)
    (hfblank : IsBlankTape (ts.workTapes okFlag)) (hfhd : ts.workHeads okFlag = 0)
    (hu : IsUnaryTape (ts.workTapes u) w) (huhd : ts.workHeads u = 0)
    (hdblank : IsBlankTape (ts.workTapes dst)) (hdhd : ts.workHeads dst = 0) :
    ∃ f_d f_m_clr, IsBinTape f_d w (binChunk val w m) ∧ IsBlankTape f_m_clr ∧
      (extractBinChunk src mCtr okFlag u dst).HaltsWith inp t₀ ts
        (25 * W_val + 22 * w + 18 * wm + 42)
        (setWorkTape (setWorkTape ts mCtr f_m_clr 0) dst f_d 0) := by
  have hm_lt : m < 2 ^ wm := by
    rw [← hm.2.2]
    have hle : ∑ j ∈ Finset.range wm, (if ts.workTapes mCtr j = .one then 1 else 0) * 2 ^ j ≤
        ∑ j ∈ Finset.range wm, 2 ^ j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs <;> simp
    have hpow : ∑ j ∈ Finset.range wm, 2 ^ j < 2 ^ wm := by
      clear hle hm
      induction wm with
      | zero => simp
      | succ d ih => rw [Finset.sum_range_succ, pow_succ]; omega
    exact lt_of_le_of_lt hle hpow
  have hdec0 : ∃ f_m0 ok0 s_d0,
      (ok0 = .blank → m = 0 ∧ f_m0 = ts.workTapes mCtr) ∧
      (ok0 = .one → 0 < m ∧ IsBinTape f_m0 wm (m - 1)) ∧
      (ok0 = .blank ∨ ok0 = .one) ∧
      s_d0 ≤ 4 * wm + 8 + 4 * tz2 m ∧
      (decBinCheck mCtr okFlag).HaltsAt inp t₀ ts s_d0
        (setWorkTape (setWorkTape ts okFlag (Function.update (ts.workTapes okFlag) 0 ok0) 0)
          mCtr f_m0 0) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · obtain ⟨s, hs, ha⟩ := haltsWith_decBinCheck_zero hmf inp t₀ wm ts hm hmhd hfhd
      refine ⟨ts.workTapes mCtr, .blank, s, fun _ ↦ ⟨rfl, rfl⟩,
        (fun h ↦ nomatch h), Or.inl rfl, by omega, ?_⟩
      convert ha using 1
      exact setWorkTape_self
        (setWorkTape ts okFlag (Function.update (ts.workTapes okFlag) 0 .blank) 0)
        mCtr (ts.workTapes mCtr) (workTapes_setWorkTape_ne hmf _ _).symm 0
        (by rw [workHeads_setWorkTape_ne hmf _ _, hmhd])
    · obtain ⟨f_m', _, _, hbin', s, hs, ha⟩ :=
        haltsWith_decBinCheck_pos hmf inp t₀ wm m hm_pos ts hm hmhd hfhd
      exact ⟨f_m', .one, s, (fun h ↦ nomatch h), fun _ ↦ ⟨hm_pos, hbin'⟩, Or.inr rfl,
        by omega, ha⟩
  rcases hdec0 with ⟨f_m0, ok0, s_d0, hok0_b, hok0_1, hok0_disj, hs_d0, ha_d0⟩
  let mkState : (ℤ → RATMSym) → RATMSym → ℕ → RATMTapes k := fun fm ok off ↦
    setWorkTape
      (setWorkTape
        (setWorkTape ts okFlag (Function.update (ts.workTapes okFlag) 0 ok) 0)
        mCtr fm 0)
      src (ts.workTapes src) (off : ℤ)
  have hst0_eq : mkState f_m0 ok0 0 =
      setWorkTape (setWorkTape ts okFlag (Function.update (ts.workTapes okFlag) 0 ok0) 0)
        mCtr f_m0 0 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = src
      · subst hl; simp [mkState, hsm, hsf]
      · simp [mkState, hl]
    · funext l; by_cases hl : l = src
      · subst hl; simp [mkState, hsm, hsf, hshd]
      · simp [mkState, hl]
  let inv : ℕ → ℕ → ℕ → RATMTapes k → Prop := fun rem budget _ ts' ↦
    ∃ fm ok done mRem,
      ts' = mkState fm ok (min (done * w) W_val) ∧
      (ok = .blank ∨ ok = .one) ∧
      done + (if ok = .one then 1 + mRem else 0) = m ∧
      IsBinTape fm wm mRem ∧
      (rem = 0 → (ok = .blank ∨ W_val ≤ min (done * w) W_val)) ∧
      (0 < rem → ok = .one ∧ min (done * w) W_val < W_val ∧
        rem = 1 + min mRem ((W_val - 1 - min (done * w) W_val) / w) ∧
        4 * (∑ j ∈ Finset.range rem, tz2 (mRem - j)) + (4 * w + 15) * rem + 4 * wm + 8 ≤
          budget)
  let post : RATMTapes k → Prop := fun ts' ↦
    ∃ fm ok mRem,
      ts' = mkState fm ok (min (m * w) W_val) ∧
      IsBinTape fm wm mRem ∧
      (ok = .blank ∨ ok = .one)
  have hdone : ∀ budget t₁ ts', inv 0 budget t₁ ts' →
      decide (ts'.workTapes okFlag (ts'.workHeads okFlag) = .one ∧
          ts'.workTapes src (ts'.workHeads src) ≠ .blank) = false ∧
        post ts' := by
    intro budget t₁ ts' ⟨fm, ok, done, mRem, hts', hok, hsum, hm', h0, _⟩
    have hexit := h0 rfl
    have hcond : decide (ts'.workTapes okFlag (ts'.workHeads okFlag) = .one ∧
        ts'.workTapes src (ts'.workHeads src) ≠ .blank) = false := by
      rw [hts']
      rcases hexit with rfl | hW
      · simp [mkState, hmf.symm, hsf.symm]
      · have hW' : W_val ≤ done * w := le_trans hW (Nat.min_le_left _ _)
        have hminW : min (done * w) W_val = W_val := Nat.min_eq_right hW'
        simp [mkState, hmf.symm, hsf.symm, hminW, hsrc.2.1 W_val (Or.inr le_rfl)]
    refine ⟨hcond, fm, ok, mRem, ?_, hm', hok⟩
    rw [hts']
    rcases hexit with rfl | hW
    · have hd : done = m := by simpa using hsum
      subst hd; rfl
    · have hW' : W_val ≤ done * w := le_trans hW (Nat.min_le_left _ _)
      have hdm : done ≤ m := by split_ifs at hsum <;> omega
      have hW2 : W_val ≤ m * w := le_trans hW' (Nat.mul_le_mul_right w hdm)
      simp [Nat.min_eq_right hW', Nat.min_eq_right hW2]
  have hstep : ∀ rem budget t₁ ts', inv (rem + 1) budget t₁ ts' →
      decide (ts'.workTapes okFlag (ts'.workHeads okFlag) = .one ∧
          ts'.workTapes src (ts'.workHeads src) ≠ .blank) = true ∧
        ∃ s₁ ts₁ budget', 1 + s₁ + budget' ≤ budget ∧
          (seq (advanceByUOrEnd u src) (decBinCheck mCtr okFlag)).HaltsAt
            inp (t₁ + 1) ts' s₁ ts₁ ∧
          inv rem budget' (t₁ + 1 + s₁) ts₁ := by
    intro rem budget t₁ ts' ⟨fm, ok, done, mRem, hts', hok, hsum, hm', _, hpos⟩
    obtain ⟨rfl, hoff_lt, hrem_eq, hbudget⟩ := hpos (Nat.succ_pos _)
    have hmin_lt : min (done * w) W_val = done * w := Nat.min_eq_left (by omega)
    have hdw_lt : done * w < W_val := by omega
    have hsrc_ne : ts.workTapes src (min (done * w) W_val : ℕ) ≠ .blank := by
      rw [hmin_lt]
      rcases hsrc.1 (done * w) hdw_lt with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
    have hcond : decide (ts'.workTapes okFlag (ts'.workHeads okFlag) = .one ∧
        ts'.workTapes src (ts'.workHeads src) ≠ .blank) = true := by
      rw [hts']
      simp only [mkState, workTapes_setWorkTape_ne hsf.symm, workHeads_setWorkTape_ne hsf.symm,
        workTapes_setWorkTape_ne hmf.symm, workHeads_setWorkTape_ne hmf.symm,
        workTapes_setWorkTape_self, workHeads_setWorkTape_self, Function.update_self,
        true_and, ne_eq, hsrc_ne, not_false_eq_true, decide_true]
    refine ⟨hcond, ?_⟩
    have hadv := haltsWith_advanceByUOrEnd hsu.symm inp (t₁ + 1) w (min (done * w) W_val)
      W_val val (Nat.min_le_right _ _) ts'
      (by
        rw [hts']
        simp only [mkState, workTapes_setWorkTape_ne hsu.symm, workTapes_setWorkTape_ne hmu.symm,
          workTapes_setWorkTape_ne hfu.symm]
        exact hu)
      (by rw [hts']; simp [mkState, hsu.symm, hmu.symm, hfu.symm, huhd])
      (by
        have hteq : ts'.workTapes src = ts.workTapes src := by rw [hts']; simp [mkState]
        rw [hteq]; exact hsrc)
      (by rw [hts']; simp [mkState])
    rcases hadv with ⟨s_adv, hs_adv, ha_adv⟩
    let off' := min (min (done * w) W_val + w) W_val
    have hoff'_eq : off' = min ((done + 1) * w) W_val := by
      dsimp only [off']; rw [hmin_lt, Nat.add_mul, Nat.one_mul]
    have hst_adv_eq : setWorkTape (setWorkTape ts' src (ts'.workTapes src) (off' : ℕ)) u
          (ts'.workTapes u) 0 =
        mkState fm .one off' := by
      rw [hts']
      refine RATMTapes.ext ?_ ?_ rfl rfl
      · funext l z; by_cases hl : l = u
        · subst hl; simp [mkState, hsu.symm, hmu.symm, hfu.symm]
        · by_cases hls : l = src
          · subst hls; simp [mkState, hl]
          · simp [mkState, hl, hls]
      · funext l; by_cases hl : l = u
        · subst hl; simp [mkState, hsu.symm, hmu.symm, hfu.symm, huhd]
        · by_cases hls : l = src
          · subst hls; simp [mkState, hl]
          · simp [mkState, hl, hls]
    rw [hst_adv_eq] at ha_adv
    rcases Nat.eq_zero_or_pos mRem with rfl | hmRem_pos
    · have hrem0 : rem = 0 := by omega
      subst hrem0
      obtain ⟨s_d, hs_d, ha_d⟩ := haltsWith_decBinCheck_zero hmf inp (t₁ + 1 + s_adv) wm
        (mkState fm .one off')
        (by simp only [mkState, workTapes_setWorkTape_ne hsm.symm,
              workTapes_setWorkTape_self]
            exact hm')
        (by simp [mkState, hsm.symm]) (by simp [mkState, hsf.symm, hmf.symm])
      have hst_dec_eq : setWorkTape (mkState fm .one off') okFlag
            (Function.update ((mkState fm .one off').workTapes okFlag) 0 .blank) 0 =
          mkState fm .blank off' := by
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hls : l = src
          · subst hls; simp [mkState, hsf]
          · by_cases hlm : l = mCtr
            · subst hlm; simp [mkState, hsm.symm, hmf]
            · by_cases hlf : l = okFlag
              · subst hlf
                by_cases hz : z = 0 <;> simp [mkState, hsf.symm, hmf.symm, hz]
              · simp [mkState, hls, hlm, hlf]
        · funext l
          by_cases hls : l = src
          · subst hls; simp [mkState, hsf]
          · by_cases hlm : l = mCtr
            · subst hlm; simp [mkState, hsm.symm, hmf]
            · by_cases hlf : l = okFlag
              · subst hlf; simp [mkState, hsf.symm, hmf.symm]
              · simp [mkState, hls, hlm, hlf]
      rw [hst_dec_eq] at ha_d
      refine ⟨s_adv + s_d, mkState fm .blank off', 0, by omega, haltsAt_seq ha_adv ha_d,
        fm, .blank, done + 1, 0, by rw [hoff'_eq], Or.inl rfl, by simpa using hsum, hm',
        fun _ ↦ Or.inl rfl, fun h ↦ by omega⟩
    · obtain ⟨fm', _, _, hbin', s_d, hs_d, ha_d⟩ := haltsWith_decBinCheck_pos hmf inp
        (t₁ + 1 + s_adv) wm mRem hmRem_pos (mkState fm .one off')
        (by simp only [mkState, workTapes_setWorkTape_ne hsm.symm,
              workTapes_setWorkTape_self]
            exact hm')
        (by simp [mkState, hsm.symm]) (by simp [mkState, hsf.symm, hmf.symm])
      have hst_dec_eq : setWorkTape (setWorkTape (mkState fm .one off') okFlag
            (Function.update ((mkState fm .one off').workTapes okFlag) 0 .one) 0)
            mCtr fm' 0 =
          mkState fm' .one off' := by
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hls : l = src
          · subst hls; simp [mkState, hsm, hsf]
          · by_cases hlm : l = mCtr
            · subst hlm; simp [mkState, hsm.symm]
            · by_cases hlf : l = okFlag
              · subst hlf
                by_cases hz : z = 0 <;> simp [mkState, hsf.symm, hmf.symm, hz]
              · simp [mkState, hls, hlm, hlf]
        · funext l
          by_cases hls : l = src
          · subst hls; simp [mkState, hsm, hsf]
          · by_cases hlm : l = mCtr
            · subst hlm; simp [mkState, hsm.symm]
            · by_cases hlf : l = okFlag
              · subst hlf; simp [mkState, hsf.symm, hmf.symm]
              · simp [mkState, hls, hlm, hlf]
      rw [hst_dec_eq] at ha_d
      by_cases hdone_W : W_val ≤ off'
      · have hrem0 : rem = 0 := by
          have : (W_val - 1 - min (done * w) W_val) / w = 0 := by
            apply Nat.div_eq_of_lt; rw [hmin_lt]; omega
          omega
        subst hrem0
        refine ⟨s_adv + s_d, mkState fm' .one off', 0, by omega, haltsAt_seq ha_adv ha_d,
          fm', .one, done + 1, mRem - 1, by rw [hoff'_eq], Or.inr rfl,
          by simp only [↓reduceIte] at hsum ⊢; omega, hbin',
          fun _ ↦ Or.inr (by rw [← hoff'_eq]; exact hdone_W), fun h ↦ by omega⟩
      · have hoff'_lt : off' < W_val := Nat.lt_of_not_le hdone_W
        have hdw1_lt : (done + 1) * w < W_val := by
          rw [hoff'_eq] at hoff'_lt
          exact (min_lt_iff.mp hoff'_lt).elim id (fun h ↦ absurd h (lt_irrefl _))
        have hdiv_step : (W_val - 1 - done * w) / w =
            (W_val - 1 - (done + 1) * w) / w + 1 := by
          have hsub : W_val - 1 - (done + 1) * w = (W_val - 1 - done * w) - w := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hwle : w ≤ W_val - 1 - done * w := by rw [Nat.add_mul, Nat.one_mul] at hdw1_lt; omega
          rw [hsub, Nat.div_eq_sub_div (by omega) hwle]
        have hrem_new : rem = 1 + min (mRem - 1) ((W_val - 1 - off') / w) := by
          have hdiv1 : (W_val - 1 - off') / w = (W_val - 1 - (done + 1) * w) / w := by
            rw [hoff'_eq, Nat.min_eq_left (Nat.le_of_lt hdw1_lt)]
          rw [hdiv1]
          rw [hmin_lt] at hrem_eq
          omega
        have hrem_pos : 0 < rem := by
          have h1 : 1 ≤ min mRem ((W_val - 1 - done * w) / w) :=
            le_min hmRem_pos (by rw [hdiv_step]; exact Nat.le_add_left 1 _)
          rw [hmin_lt] at hrem_eq
          omega
        have hsum_tz : ∑ j ∈ Finset.range (rem + 1), tz2 (mRem - j) =
            tz2 mRem + ∑ j ∈ Finset.range rem, tz2 ((mRem - 1) - j) := by
          rw [Finset.sum_range_succ', Nat.sub_zero, Nat.add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1; omega
        let budget' := 4 * (∑ j ∈ Finset.range rem, tz2 ((mRem - 1) - j)) +
          (4 * w + 15) * rem + 4 * wm + 8
        have hble : 1 + (s_adv + s_d) + budget' ≤ budget := by
          have hmul : (4 * w + 15) * (rem + 1) = (4 * w + 15) * rem + (4 * w + 15) := by ring
          have hs_le : 1 + (s_adv + s_d) ≤ (4 * w + 15) + 4 * tz2 mRem := by omega
          dsimp only [budget']
          rw [hsum_tz, hmul] at hbudget
          omega
        refine ⟨s_adv + s_d, mkState fm' .one off', budget', hble, haltsAt_seq ha_adv ha_d,
          fm', .one, done + 1, mRem - 1, by rw [hoff'_eq], Or.inr rfl,
          by simp only [↓reduceIte] at hsum ⊢; omega, hbin',
          fun h ↦ absurd h (Nat.ne_of_gt hrem_pos),
          fun _ ↦ ⟨rfl, by rwa [← hoff'_eq], by rwa [← hoff'_eq], le_rfl⟩⟩
  let rem₀ : ℕ := if ok0 = .blank ∨ W_val = 0 then 0 else 1 + min (m - 1) ((W_val - 1) / w)
  let mRem₀ : ℕ := if ok0 = .blank then 0 else m - 1
  let budget₀ : ℕ := if rem₀ = 0 then 0 else
    4 * (∑ j ∈ Finset.range rem₀, tz2 (mRem₀ - j)) + (4 * w + 15) * rem₀ + 4 * wm + 8
  have hinv0 : inv rem₀ budget₀ (t₀ + s_d0) (mkState f_m0 ok0 0) := by
    rcases hok0_disj with rfl | rfl
    · obtain ⟨rfl, hfm⟩ := hok0_b rfl
      refine ⟨f_m0, .blank, 0, 0, by simp, Or.inl rfl, rfl, ?_, fun _ ↦ Or.inl rfl,
        fun h ↦ by simp [rem₀] at h⟩
      rw [hfm]; exact hm
    · obtain ⟨hm_pos, hbin0⟩ := hok0_1 rfl
      rcases Nat.eq_zero_or_pos W_val with rfl | hW_pos
      · have hrem_z : rem₀ = 0 := by simp [rem₀]
        refine ⟨f_m0, .one, 0, m - 1, by simp, Or.inr rfl, by simp; omega, hbin0,
          fun _ ↦ Or.inr (Nat.zero_le _), fun h ↦ by omega⟩
      · have hrem0 : rem₀ = 1 + min (m - 1) ((W_val - 1) / w) := by
          simp [rem₀, Nat.ne_of_gt hW_pos]
        have hmRem0 : mRem₀ = m - 1 := rfl
        have hrem_ne : rem₀ ≠ 0 := by simp [hrem0]
        refine ⟨f_m0, .one, 0, m - 1, by simp, Or.inr rfl, by simp; omega, hbin0,
          fun h ↦ absurd h hrem_ne, fun _ ↦ ⟨rfl, by simpa using hW_pos, by simpa using hrem0, ?_⟩⟩
        simp [budget₀, hrem_ne, hmRem0]
  obtain ⟨ts_w, ⟨fm_w, ok_w, mRem_w, hts_w, hbin_w, _⟩, ha_w⟩ :=
    haltsWith_while_budget
      (cond := fun _ ws _ ↦ decide (ws okFlag = .one ∧ ws src ≠ .blank))
      (body := seq (advanceByUOrEnd u src) (decBinCheck mCtr okFlag))
      inv post hdone hstep rem₀ budget₀ (t₀ + s_d0)
      (mkState f_m0 ok0 0) hinv0
  rw [hst0_eq] at ha_w
  rcases ha_w with ⟨s_w, hs_w, ha_w⟩
  let offF := min (m * w) W_val
  have hcopy := haltsWith_copyChunkZeroPad hsu.symm hud hsd inp (t₀ + s_d0 + s_w) w
    offF W_val val (Nat.min_le_right _ _) ts_w
    (by
      rw [hts_w]
      simp only [mkState, workTapes_setWorkTape_ne hsu.symm, workTapes_setWorkTape_ne hmu.symm,
        workTapes_setWorkTape_ne hfu.symm]
      exact hu)
    (by rw [hts_w]; simp [mkState, hsu.symm, hmu.symm, hfu.symm, huhd])
    (by rw [hts_w]; simp only [mkState, workTapes_setWorkTape_self]; exact hsrc)
    (by rw [hts_w]; simp [mkState, offF])
    (by
      rw [hts_w]
      simp only [mkState, workTapes_setWorkTape_ne hsd.symm, workTapes_setWorkTape_ne hmd.symm,
        workTapes_setWorkTape_ne hfd.symm]
      exact hdblank)
    (by rw [hts_w]; simp [mkState, hsd.symm, hmd.symm, hfd.symm, hdhd])
  rcases hcopy with ⟨f_d, hfd_bin, s_c, hs_c, ha_c⟩
  have hfd_chunk : IsBinTape f_d w (binChunk val w m) := by
    simpa [offF, binChunk_eq_of_min_off hsrc] using hfd_bin
  let stC := setWorkTape (setWorkTape (setWorkTape ts_w dst f_d 0) src (ts_w.workTapes src)
      (min (offF + w) W_val : ℕ)) u (ts_w.workTapes u) 0
  have hrewS := haltsWith_rewindAnyWork src inp (t₀ + s_d0 + s_w + s_c) W_val
    (min (offF + w) W_val) (Nat.min_le_right _ _) stC
    (fun j hj ↦ by
      simp only [stC, workTapes_setWorkTape_ne hsu, workTapes_setWorkTape_self]
      rw [hts_w]; simp only [mkState, workTapes_setWorkTape_self]
      rcases hsrc.1 j hj with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide)
    (by
      simp only [stC, workTapes_setWorkTape_ne hsu, workTapes_setWorkTape_self]
      rw [hts_w]; simp only [mkState, workTapes_setWorkTape_self]
      exact hsrc.2.1 (-1) (Or.inl (by omega)))
    (by
      simp only [stC, workTapes_setWorkTape_ne hsu, workTapes_setWorkTape_self]
      rw [hts_w]; simp only [mkState, workTapes_setWorkTape_self]
      exact hsrc.2.1 W_val (Or.inr le_rfl))
    (by simp [stC, hsu])
  rcases hrewS with ⟨s_rs, hs_rs, ha_rs⟩
  let stRS := setWorkTape stC src (stC.workTapes src) 0
  have hclrM := haltsWith_clearWork mCtr inp (t₀ + s_d0 + s_w + s_c + s_rs) wm stRS
    (fun j hj ↦ by
      simp only [stRS, stC, workTapes_setWorkTape_ne hsm.symm, workTapes_setWorkTape_ne hmu,
        workTapes_setWorkTape_ne hmd]
      rw [hts_w]; simp only [mkState, workTapes_setWorkTape_ne hsm.symm, workTapes_setWorkTape_self]
      rcases hbin_w.1 j hj with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide)
    (fun z hz ↦ by
      simp only [stRS, stC, workTapes_setWorkTape_ne hsm.symm, workTapes_setWorkTape_ne hmu,
        workTapes_setWorkTape_ne hmd]
      rw [hts_w]; simp only [mkState, workTapes_setWorkTape_ne hsm.symm, workTapes_setWorkTape_self]
      exact hbin_w.2.1 z hz)
    (by
      simp only [stRS, stC, workHeads_setWorkTape_ne hsm.symm, workHeads_setWorkTape_ne hmu,
        workHeads_setWorkTape_ne hmd]
      rw [hts_w]; simp [mkState, hsm.symm])
  rcases hclrM with ⟨f_m_clr, hfm_blank, s_cm, hs_cm, ha_cm⟩
  let stCM := setWorkTape stRS mCtr f_m_clr 0
  have hwr_ok : (workWrite okFlag .blank .stay).HaltsAt inp
      (t₀ + s_d0 + s_w + s_c + s_rs + s_cm) stCM 1
      (setWorkTape (setWorkTape ts mCtr f_m_clr 0) dst f_d 0) := by
    have hact := haltsAt_workAct okFlag (fun _ _ ↦ (.blank, .stay)) inp
      (t₀ + s_d0 + s_w + s_c + s_rs + s_cm) stCM
    dsimp only [workWrite]; dsimp only at hact; convert hact using 1
    have hhd_ok : stCM.workHeads okFlag = 0 := by
      simp only [stCM, stRS, stC, workHeads_setWorkTape_eq, hmf.symm, hsf.symm, hfu, hfd,
        ↓reduceIte]
      rw [hts_w]; simp [mkState, hsf.symm, hmf.symm]
    refine RATMTapes.ext ?_ ?_
      (by simp [stCM, stRS, stC, hts_w, mkState, setWorkTape])
      (by simp [stCM, stRS, stC, hts_w, mkState, setWorkTape])
    · funext l z
      by_cases hld : l = dst
      · subst hld
        simp only [stCM, stRS, stC, workTapes_setWorkTape_eq, hfd.symm, hmd.symm, hsd.symm,
          hud.symm, ↓reduceIte]
      · by_cases hlm : l = mCtr
        · subst hlm
          simp only [stCM, workTapes_setWorkTape_eq, hmf, hld, ↓reduceIte]
        · by_cases hlf : l = okFlag
          · subst hlf
            simp only [workTapes_setWorkTape_eq, hld, hlm, hhd_ok, ↓reduceIte]
            by_cases hz0 : z = 0
            · subst hz0; simp [hfblank 0]
            · simp only [Function.update_of_ne hz0, stCM, stRS, stC, workTapes_setWorkTape_eq,
                hmf.symm, hsf.symm, hfu, hfd, ↓reduceIte]
              rw [hts_w]; simp [mkState, hsf.symm, hmf.symm, hz0]
          · by_cases hls : l = src
            · subst hls
              simp only [stCM, stRS, stC, workTapes_setWorkTape_eq, hlf, hlm, hld, hsu, ↓reduceIte]
              rw [hts_w]; simp [mkState]
            · by_cases hlu : l = u
              · subst hlu
                simp only [stCM, stRS, stC, workTapes_setWorkTape_eq, hlf, hlm, hld, hls,
                  ↓reduceIte]
                rw [hts_w]; simp [mkState, hsu.symm, hmu.symm, hfu.symm]
              · simp only [stCM, stRS, stC, workTapes_setWorkTape_eq, hlf, hlm, hld, hls, hlu,
                  ↓reduceIte]
                rw [hts_w]; simp [mkState, hls, hlm, hlf]
    · funext l
      by_cases hld : l = dst
      · subst hld
        simp only [stCM, stRS, stC, workHeads_setWorkTape_eq, hfd.symm, hmd.symm, hsd.symm,
          hud.symm, ↓reduceIte]
      · by_cases hlm : l = mCtr
        · subst hlm
          simp only [stCM, workHeads_setWorkTape_eq, hmf, hld, ↓reduceIte]
        · by_cases hlf : l = okFlag
          · subst hlf
            simp only [workHeads_setWorkTape_eq, hld, hlm, ↓reduceIte, hhd_ok, TapeMove.delta,
              add_zero, hfhd]
          · by_cases hls : l = src
            · subst hls
              simp only [stCM, stRS, workHeads_setWorkTape_eq, hlf, hlm, hld, hshd, ↓reduceIte]
            · by_cases hlu : l = u
              · subst hlu
                simp only [stCM, stRS, stC, workHeads_setWorkTape_eq, hlf, hlm, hld, hls, huhd,
                  ↓reduceIte]
              · simp only [stCM, stRS, stC, workHeads_setWorkTape_eq, hlf, hlm, hld, hls, hlu,
                  ↓reduceIte]
                rw [hts_w]; simp [mkState, hls, hlm, hlf]
  have hbudget_total : s_d0 + (s_w + (s_c + (s_rs + (s_cm + 1)))) ≤
      25 * W_val + 22 * w + 18 * wm + 42 := by
    by_cases hrem_z : rem₀ = 0
    · have htz_lt : tz2 m ≤ wm := by
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp [tz2]
        · exact Nat.le_of_lt (tz2_lt_width hm_pos hm_lt)
      dsimp only [budget₀] at hs_w
      simp only [hrem_z, ↓reduceIte] at hs_w
      omega
    · have hok_1 : ok0 = .one := by
        by_contra hne
        have hbk : ok0 = .blank := by rcases hok0_disj with h | h <;> simp_all
        simp [rem₀, hbk] at hrem_z
      have hW_pos : 0 < W_val := by
        by_contra h0
        have hW0 : W_val = 0 := by omega
        simp [rem₀, hW0] at hrem_z
      have hm_pos : 0 < m := (hok0_1 hok_1).1
      have hrem_eq0 : rem₀ = 1 + min (m - 1) ((W_val - 1) / w) := by
        simp [rem₀, hok_1, show W_val ≠ 0 by omega]
      have hrem_le_div : rem₀ ≤ 1 + (W_val - 1) / w := by omega
      have hrem_lt_W : rem₀ ≤ W_val := by
        have hdiv : (W_val - 1) / w ≤ W_val - 1 := Nat.div_le_self _ _
        omega
      have hrem_le_m : rem₀ ≤ m := by omega
      have hw_rem : w * rem₀ ≤ w + (W_val - 1) := by
        have hmul_div : w * ((W_val - 1) / w) ≤ W_val - 1 := Nat.mul_div_le (W_val - 1) w
        have := Nat.mul_le_mul_left w hrem_le_div
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      have htz_sum_all : tz2 m + ∑ j ∈ Finset.range rem₀, tz2 (mRem₀ - j) ≤
          (rem₀ + 1) + wm := by
        have hmrem : mRem₀ = m - 1 := by simp [mRem₀, hok_1]
        rw [hmrem]
        have hjoin : tz2 m + ∑ j ∈ Finset.range rem₀, tz2 (m - 1 - j) =
            ∑ j ∈ Finset.range (rem₀ + 1), tz2 (m - j) := by
          rw [Finset.sum_range_succ', Nat.sub_zero, Nat.add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1; omega
        rw [hjoin]
        exact tz2_sum_le_pred hm_lt (by omega)
      have hbud_sum : s_d0 + budget₀ ≤
          23 * W_val + 4 * w + 12 * wm + 16 := by
        dsimp only [budget₀]
        simp only [hrem_z, ↓reduceIte]
        have hmul : (4 * w + 15) * rem₀ = 4 * (w * rem₀) + 15 * rem₀ := by ring
        rw [hmul]
        omega
      omega
  refine ⟨f_d, f_m_clr, hfd_chunk, hfm_blank,
    s_d0 + (s_w + (s_c + (s_rs + (s_cm + 1)))), hbudget_total, ?_⟩
  unfold extractBinChunk
  exact haltsAt_seq ha_d0 (haltsAt_seq ha_w
    (haltsAt_seq ha_c (haltsAt_seq ha_rs (haltsAt_seq ha_cm hwr_ok))))

end TMBlock

end Papers.lipics_mfcs_2024_10
