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

public import «Papers».lipics_mfcs_2024_10.DlogtimePosFO
public import «Papers».lipics_mfcs_2024_10.DlogtimeTileAdd

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Multiplication, Decrement-Check, and Chunk Extraction (`DlogtimeBinMul`)

Extends `DlogtimeTileAdd` with verified `TMBlock` subroutines for tile-multiplication verification:
- `workIsZero`: tests `val = 0` on an `IsBinTape` work tape in `O(w + 1)` steps.
- `workShiftLeftByUnary`: multiplies an `IsBinTape` by `2 ^ b` (from unary `1^b`) in `O(b + w + 1)`.
- `workBinMul`: arbitrary-width shift-and-add multiplication in `O((wb + 1) * (wa + wb + 1))` steps.
- `decBinCheck`: single-pass decrement of an `IsBinTape` with amortized `O(1)` (`4 * tz2 m + 6`)
  time when `0 < m` and `O(wm + 1)` when `m = 0`.
- `extractBinChunk`: extracts `binChunk val w m` from `IsBinTape _ W val` in `O(W + w + wm + 1)`
  amortized steps regardless of how large `m` is.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

namespace TMBlock

/-! ### Tape Uniqueness and Blank-Tape Helpers -/

theorem isBlankTape_eq {f₁ f₂ : ℤ → RATMSym} (h₁ : IsBlankTape f₁) (h₂ : IsBlankTape f₂) :
    f₁ = f₂ :=
  funext fun z ↦ (h₁ z).trans (h₂ z).symm

theorem isBinTape_blank_zero {f : ℤ → RATMSym} (h : IsBlankTape f) : IsBinTape f 0 0 :=
  ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun z _ ↦ h z, rfl⟩

private theorem workTapes_setWorkTape_eq {k : ℕ} (ts : RATMTapes k) (i : Fin k)
    (t : ℤ → RATMSym) (h : ℤ) (j : Fin k) :
    (setWorkTape ts i t h).workTapes j = if j = i then t else ts.workTapes j := by
  by_cases hj : j = i <;> simp [setWorkTape, hj]

private theorem workHeads_setWorkTape_eq {k : ℕ} (ts : RATMTapes k) (i : Fin k)
    (t : ℤ → RATMSym) (h : ℤ) (j : Fin k) :
    (setWorkTape ts i t h).workHeads j = if j = i then h else ts.workHeads j := by
  by_cases hj : j = i <;> simp [setWorkTape, hj]

/-! ### Zero Test (`workIsZero`) -/

/-- Test whether binary work tape `t` (`IsBinTape _ w val`, head `0`) equals `0`, storing
`.blank` in `flag 0` iff `val = 0` (otherwise `.one`) and rewinding `t` to `0`.
Runs in `≤ 4 * w + 8` steps. -/
@[expose] def workIsZero {k : ℕ} (t flag : Fin k) : TMBlock k :=
  seq
    (whileLoop (fun _ ws _ ↦ decide (ws t = .zero)) (workMoveRight t))
    (seq
      (ifElse (fun _ ws _ ↦ decide (ws t = .blank))
        (workWrite flag .blank .stay) (workWrite flag .one .stay))
      (rewindAnyWork t))

theorem haltsWith_workIsZero {k : ℕ} {t flag : Fin k} (hne : t ≠ flag)
    (inp : ℕ → RATMSym) (t₀ w val : ℕ) (ts : RATMTapes k)
    (ht : IsBinTape (ts.workTapes t) w val) (hthd : ts.workHeads t = 0)
    (hfl : IsBlankTape (ts.workTapes flag)) (hflhd : ts.workHeads flag = 0) :
    ∃ res : RATMSym, (res = .blank ↔ val = 0) ∧
      (res = .blank ∨ res = .one) ∧
      (workIsZero t flag).HaltsWith inp t₀ ts (4 * w + 8)
        (setWorkTape ts flag (Function.update (ts.workTapes flag) 0 res) 0) := by
  have ht_non : ∀ j : ℕ, j < w → ts.workTapes t j ≠ .blank := fun j hj ↦ by
    rcases ht.1 j hj with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  let mkT : ℕ → RATMTapes k := fun r ↦ setWorkTape ts t (ts.workTapes t) (r : ℤ)
  have hwhile : ∀ rem r t₁ : ℕ, r + rem = w →
      (∀ j < r, ts.workTapes t j = .zero) →
      ∃ r', r ≤ r' ∧ r' ≤ w ∧ (∀ j < r', ts.workTapes t j = .zero) ∧
        (r' < w → ts.workTapes t r' = .one) ∧
        (whileLoop (fun _ ws _ ↦ decide (ws t = .zero)) (workMoveRight t)).HaltsWith
          inp t₁ (mkT r) (2 * (w - r) + 1) (mkT r') := by
    intro rem
    induction rem with
    | zero =>
      intro r t₁ hr hzr
      have hrw : r = w := by omega
      subst hrw
      have hc : decide ((mkT r).workTapes t ((mkT r).workHeads t) = .zero) = false := by
        simp [mkT, ht.2.1 r (Or.inr le_rfl)]
      refine ⟨r, le_rfl, le_rfl, hzr, fun hlt ↦ absurd hlt (Nat.lt_irrefl _),
        1, by omega, haltsAt_whileLoop_false hc⟩
    | succ rem ih =>
      intro r t₁ hr hzr
      have hrw : r < w := by omega
      rcases ht.1 r hrw with hs0 | hs1
      · have hc : decide ((mkT r).workTapes t ((mkT r).workHeads t) = .zero) = true := by
          simp [mkT, hs0]
        have hmv : (workMoveRight t).HaltsAt inp (t₁ + 1) (mkT r) 1 (mkT (r + 1)) := by
          have hact := haltsAt_workAct t (fun _ sym ↦ (sym, .right)) inp (t₁ + 1) (mkT r)
          dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
          refine RATMTapes.ext ?_ ?_ rfl rfl
          · funext l z; by_cases hl : l = t
            · subst hl; simp [mkT, Function.update_eq_self]
            · simp [mkT, hl]
          · funext l; simp only [mkT, workHeads_setWorkTape_eq, TapeMove.delta]
            by_cases hl : l = t
            · subst hl; simp
            · simp [hl]
        have hzr' : ∀ j < r + 1, ts.workTapes t j = .zero := fun j hj ↦ by
          by_cases hjr : j = r
          · subst hjr; exact hs0
          · exact hzr j (by omega)
        obtain ⟨r', hr1, hr2, hzr2, h12, s₂, hs₂, ha₂⟩ := ih (r + 1) (t₁ + 1 + 1) (by omega) hzr'
        have hstep := haltsAt_whileLoop_step hc hmv (by simpa [Nat.add_assoc] using ha₂)
        exact ⟨r', by omega, hr2, hzr2, h12, 1 + 1 + s₂, by omega, hstep⟩
      · have hc : decide ((mkT r).workTapes t ((mkT r).workHeads t) = .zero) = false := by
          simp [mkT, hs1]
        exact ⟨r, le_rfl, by omega, hzr, fun _ ↦ hs1, 1, by omega, haltsAt_whileLoop_false hc⟩
  have hinit : mkT 0 = ts := setWorkTape_self ts t _ rfl _ hthd.symm
  obtain ⟨r', _, hr'w, hzr', h1', s₁, hs₁, ha₁⟩ := hwhile w 0 t₀ (Nat.zero_add w)
    (fun j hj ↦ absurd hj (Nat.not_lt_zero _))
  rw [hinit] at ha₁
  have hr'_iff : r' = w ↔ val = 0 := by
    constructor
    · intro heq; subst heq; rw [← ht.2.2]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp [hzr' j (Finset.mem_range.mp hj)]
    · intro hval; by_contra hne_w
      have hlt : r' < w := Nat.lt_of_le_of_ne hr'w hne_w
      have hb := h1' hlt
      have hterm : 2 ^ r' ≤ val := by
        rw [← ht.2.2]
        have hmem : r' ∈ Finset.range w := Finset.mem_range.mpr hlt
        have hle := Finset.single_le_sum
          (f := fun j : ℕ ↦ (if ts.workTapes t (j : ℤ) = .one then 1 else 0) * 2 ^ j)
          (fun _ _ ↦ Nat.zero_le _) hmem
        simpa [hb] using hle
      have hpos : 0 < 2 ^ r' := Nat.two_pow_pos r'
      omega
  let res : RATMSym := if r' = w then .blank else .one
  have hif : (ifElse (fun _ ws _ ↦ decide (ws t = .blank))
      (workWrite flag .blank .stay) (workWrite flag .one .stay)).HaltsAt inp (t₀ + s₁) (mkT r') 2
      (setWorkTape (mkT r') flag (Function.update (ts.workTapes flag) 0 res) 0) := by
    by_cases heq : r' = w
    · subst heq
      have hres : res = .blank := by simp [res]
      have hc : decide ((mkT r').workTapes t ((mkT r').workHeads t) = .blank) = true := by
        simp [mkT, ht.2.1 r' (Or.inr le_rfl)]
      have hwr : (workWrite flag .blank .stay).HaltsAt inp (t₀ + s₁ + 1) (mkT r') 1
          (setWorkTape (mkT r') flag (Function.update (ts.workTapes flag) 0 res) 0) := by
        have hact := haltsAt_workAct flag (fun _ _ ↦ (.blank, .stay)) inp (t₀ + s₁ + 1) (mkT r')
        dsimp only [workWrite]; dsimp only at hact; convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z; by_cases hl : l = flag
          · subst hl; simp [mkT, hne.symm, hflhd, hres]
          · simp [mkT, hl]
        · funext l; simp only [mkT, workHeads_setWorkTape_eq, TapeMove.delta]
          by_cases hl : l = flag
          · subst hl; simp [hne.symm, hflhd]
          · simp [hl]
      exact haltsAt_ifElse_true hc hwr
    · have hlt : r' < w := Nat.lt_of_le_of_ne hr'w heq
      have h1r := h1' hlt
      have hres : res = .one := by simp [res, heq]
      have hc : decide ((mkT r').workTapes t ((mkT r').workHeads t) = .blank) = false := by
        simp [mkT, h1r]
      have hwr : (workWrite flag .one .stay).HaltsAt inp (t₀ + s₁ + 1) (mkT r') 1
          (setWorkTape (mkT r') flag (Function.update (ts.workTapes flag) 0 res) 0) := by
        have hact := haltsAt_workAct flag (fun _ _ ↦ (.one, .stay)) inp (t₀ + s₁ + 1) (mkT r')
        dsimp only [workWrite]; dsimp only at hact; convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z; by_cases hl : l = flag
          · subst hl; simp [mkT, hne.symm, hflhd, hres]
          · simp [mkT, hl]
        · funext l; simp only [mkT, workHeads_setWorkTape_eq, TapeMove.delta]
          by_cases hl : l = flag
          · subst hl; simp [hne.symm, hflhd]
          · simp [hl]
      exact haltsAt_ifElse_false hc hwr
  let mid := setWorkTape (mkT r') flag (Function.update (ts.workTapes flag) 0 res) 0
  have hrew := haltsWith_rewindAnyWork t inp (t₀ + s₁ + 2) w r' hr'w mid
    (fun j hj ↦ by simp [mid, mkT, hne, ht_non j hj])
    (by simp [mid, mkT, hne, ht.2.1 (-1) (Or.inl (by omega))])
    (by simp [mid, mkT, hne, ht.2.1 w (Or.inr le_rfl)])
    (by simp [mid, mkT, hne])
  rcases hrew with ⟨s₂, hs₂, harew⟩
  have hfin : setWorkTape mid t (mid.workTapes t) 0 =
      setWorkTape ts flag (Function.update (ts.workTapes flag) 0 res) 0 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = t
      · subst hl; simp [mid, mkT, hne]
      · by_cases hlf : l = flag
        · subst hlf; simp [mid, hne.symm]
        · simp [mid, mkT, hl, hlf]
    · funext l; simp only [mid, mkT, workHeads_setWorkTape_eq]
      by_cases hl : l = t
      · subst hl; simp [hne, hthd]
      · by_cases hlf : l = flag
        · subst hlf; simp [hne.symm]
        · simp [hl, hlf]
  rw [hfin] at harew
  refine ⟨res, by dsimp [res]; split_ifs with h <;> simp [h, hr'_iff.mp, mt hr'_iff.mpr],
    by dsimp [res]; split_ifs <;> simp, s₁ + (2 + s₂), by omega, ?_⟩
  unfold workIsZero
  exact haltsAt_seq ha₁ (haltsAt_seq hif harew)

/-! ### Left Shift by Unary Exponent (`workShiftLeftByUnary`) -/

/-- Multiply binary tape `src` (`ws` bits, value `x`, head `0`) by `2 ^ b` (where unary tape
`u` holds `1^b`, head `0`) onto blank `dst` (head `0`), rewinding `u`, `src`, `dst` to `0`.
Runs in `≤ 6 * b + 6 * ws + 14` steps. -/
@[expose] def workShiftLeftByUnary {k : ℕ} (u src dst : Fin k) : TMBlock k :=
  seq
    (whileLoop (fun _ ws _ ↦ decide (ws u ≠ .blank))
      (workAct2 u dst (fun _ cu _ ↦ ((cu, .right), (.zero, .right)))))
    (seq (rewindFromEndWork u)
      (seq
        (whileLoop (fun _ ws _ ↦ decide (ws src ≠ .blank))
          (workAct2 src dst (fun _ cs _ ↦ ((cs, .right), (cs, .right)))))
        (seq (rewindFromEndWork src) (rewindFromEndWork dst))))

theorem haltsWith_workShiftLeftByUnary {k : ℕ} {u src dst : Fin k}
    (hus : u ≠ src) (hud : u ≠ dst) (hsd : src ≠ dst)
    (inp : ℕ → RATMSym) (t₀ b ws x : ℕ) (ts : RATMTapes k)
    (hu : IsUnaryTape (ts.workTapes u) b) (huhd : ts.workHeads u = 0)
    (hsrc : IsBinTape (ts.workTapes src) ws x) (hshd : ts.workHeads src = 0)
    (hdblank : IsBlankTape (ts.workTapes dst)) (hdhd : ts.workHeads dst = 0) :
    ∃ f_d, IsBinTape f_d (b + ws) (x * 2 ^ b) ∧
      (workShiftLeftByUnary u src dst).HaltsWith inp t₀ ts (6 * b + 6 * ws + 14)
        (setWorkTape ts dst f_d 0) := by
  let part0 : ℕ → ℤ → RATMSym := fun r z ↦
    if 0 ≤ z ∧ z < (r : ℤ) then .zero else .blank
  let mkS0 : ℕ → RATMTapes k := fun r ↦
    setWorkTape (setWorkTape ts dst (part0 r) (r : ℤ)) u (ts.workTapes u) (r : ℤ)
  have hw0 : ∀ rem r t₁ : ℕ, r + rem = b →
      (whileLoop (fun _ ws _ ↦ decide (ws u ≠ .blank))
        (workAct2 u dst (fun _ cu _ ↦ ((cu, .right), (.zero, .right))))).HaltsAt
        inp t₁ (mkS0 r) (2 * rem + 1) (mkS0 b) := by
    intro rem; induction rem with
    | zero =>
      intro r t₁ hr
      have hrb : r = b := by omega
      subst hrb
      have hbk : ts.workTapes u (r : ℤ) = .blank := hu.2 (r : ℤ) (Or.inr (by omega))
      have hc : decide ((mkS0 r).workTapes u ((mkS0 r).workHeads u) ≠ .blank) = false := by
        simp [mkS0, hbk]
      exact haltsAt_whileLoop_false hc
    | succ rem ih =>
      intro r t₁ hr
      have hc : decide ((mkS0 r).workTapes u ((mkS0 r).workHeads u) ≠ .blank) = true := by
        simp [mkS0, hu.1 r (by omega)]
      have hbody : (workAct2 u dst (fun _ cu _ ↦ ((cu, .right), (.zero, .right)))).HaltsAt
          inp (t₁ + 1) (mkS0 r) 1 (mkS0 (r + 1)) := by
        have hact := haltsAt_workAct2 hud
          (fun _ cu _ ↦ ((cu, .right), (.zero, .right))) inp (t₁ + 1) (mkS0 r)
        convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hlu : l = u
          · subst hlu; simp [mkS0, hud, Function.update_eq_self]
          · by_cases hld : l = dst
            · subst hld; simp only [mkS0, workTapes_setWorkTape_eq, workHeads_setWorkTape_eq,
                hlu, ↓reduceIte]
              by_cases hz : z = (r : ℤ)
              · subst hz; rw [Function.update_self]; simp [part0]
              · rw [Function.update_of_ne hz]; dsimp only [part0]; split_ifs <;> first | rfl | omega
            · simp [mkS0, hlu, hld]
        · funext l; simp only [mkS0, workHeads_setWorkTape_eq, TapeMove.delta]
          by_cases hlu : l = u
          · subst hlu; simp [hud]
          · by_cases hld : l = dst
            · subst hld; simp [hlu]
            · simp [hlu, hld]
      have hwh := ih (r + 1) (t₁ + 1 + 1) (by omega)
      have hstep := haltsAt_whileLoop_step hc hbody (by simpa [Nat.add_assoc] using hwh)
      have hst : 1 + 1 + (2 * rem + 1) = 2 * (rem + 1) + 1 := by omega
      rwa [hst] at hstep
  have hinit0 : mkS0 0 = ts := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hlu : l = u
      · subst hlu; simp [mkS0]
      · by_cases hld : l = dst
        · subst hld; simp only [mkS0, workTapes_setWorkTape_eq, hlu, ↓reduceIte, part0]
          split_ifs with h
          · omega
          · exact (hdblank z).symm
        · simp [mkS0, hlu, hld]
    · funext l; by_cases hlu : l = u
      · subst hlu; simp [mkS0, huhd]
      · by_cases hld : l = dst
        · subst hld; simp [mkS0, hlu, hdhd]
        · simp [mkS0, hlu, hld]
  have ha0 := hw0 b 0 t₀ (Nat.zero_add b)
  rw [hinit0] at ha0
  have hrewU := haltsWith_rewindFromEndWork u inp (t₀ + (2 * b + 1)) b (mkS0 b)
    (fun j hj ↦ by simp [mkS0, hu.1 j hj])
    (by simp [mkS0, hu.2 (-1) (Or.inl (by omega))])
    (by simp [mkS0])
  rcases hrewU with ⟨s₂, hs₂, harewU⟩
  let st1 := setWorkTape ts dst (part0 b) (b : ℤ)
  have hst1_eq : setWorkTape (mkS0 b) u ((mkS0 b).workTapes u) 0 = st1 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hlu : l = u
      · subst hlu; simp [mkS0, st1, hud]
      · simp [mkS0, st1, hlu]
    · funext l; by_cases hlu : l = u
      · subst hlu; simp [mkS0, st1, hud, huhd]
      · simp [mkS0, st1, hlu]
  rw [hst1_eq] at harewU
  let part1 : ℕ → ℤ → RATMSym := fun r z ↦
    if 0 ≤ z ∧ z < (b : ℤ) then .zero
    else if (b : ℤ) ≤ z ∧ z < (b + r : ℤ) then ts.workTapes src (z - b)
    else .blank
  let mkS1 : ℕ → RATMTapes k := fun r ↦
    setWorkTape (setWorkTape ts dst (part1 r) (b + r : ℤ)) src (ts.workTapes src) (r : ℤ)
  have hs_non : ∀ j : ℕ, j < ws → ts.workTapes src j ≠ .blank := fun j hj ↦ by
    rcases hsrc.1 j hj with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  have hw1 : ∀ rem r t₁ : ℕ, r + rem = ws →
      (whileLoop (fun _ ws _ ↦ decide (ws src ≠ .blank))
        (workAct2 src dst (fun _ cs _ ↦ ((cs, .right), (cs, .right))))).HaltsAt
        inp t₁ (mkS1 r) (2 * rem + 1) (mkS1 ws) := by
    intro rem; induction rem with
    | zero =>
      intro r t₁ hr
      have hrw : r = ws := by omega
      subst hrw
      have hbk : ts.workTapes src (r : ℤ) = .blank := hsrc.2.1 (r : ℤ) (Or.inr (by omega))
      have hc : decide ((mkS1 r).workTapes src ((mkS1 r).workHeads src) ≠ .blank) = false := by
        simp [mkS1, hbk]
      exact haltsAt_whileLoop_false hc
    | succ rem ih =>
      intro r t₁ hr
      have hc : decide ((mkS1 r).workTapes src ((mkS1 r).workHeads src) ≠ .blank) = true := by
        simp [mkS1, hs_non r (by omega)]
      have hbody : (workAct2 src dst (fun _ cs _ ↦ ((cs, .right), (cs, .right)))).HaltsAt
          inp (t₁ + 1) (mkS1 r) 1 (mkS1 (r + 1)) := by
        have hact := haltsAt_workAct2 hsd
          (fun _ cs _ ↦ ((cs, .right), (cs, .right))) inp (t₁ + 1) (mkS1 r)
        convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hls : l = src
          · subst hls; simp [mkS1, hsd, Function.update_eq_self]
          · by_cases hld : l = dst
            · subst hld
              simp only [mkS1, workTapes_setWorkTape_eq, workHeads_setWorkTape_eq, hls, ↓reduceIte]
              by_cases hz : z = (b + r : ℤ)
              · subst hz; rw [Function.update_self]; dsimp only [part1]
                split_ifs <;> first | simp | omega
              · rw [Function.update_of_ne hz]; dsimp only [part1]
                split_ifs <;> first | rfl | omega
            · simp [mkS1, hls, hld]
        · funext l; simp only [mkS1, workHeads_setWorkTape_eq, TapeMove.delta]
          by_cases hls : l = src
          · subst hls; simp [hsd]
          · by_cases hld : l = dst
            · subst hld; simp [hls]; ring
            · simp [hls, hld]
      have hwh := ih (r + 1) (t₁ + 1 + 1) (by omega)
      have hstep := haltsAt_whileLoop_step hc hbody (by simpa [Nat.add_assoc] using hwh)
      have hst : 1 + 1 + (2 * rem + 1) = 2 * (rem + 1) + 1 := by omega
      rwa [hst] at hstep
  have hinit1 : mkS1 0 = st1 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hls : l = src
      · subst hls; simp [mkS1, st1, hsd]
      · by_cases hld : l = dst
        · subst hld; simp only [mkS1, st1, workTapes_setWorkTape_eq, hls, ↓reduceIte, part1, part0]
          split_ifs <;> first | rfl | omega
        · simp [mkS1, st1, hls, hld]
    · funext l; by_cases hls : l = src
      · subst hls; simp [mkS1, st1, hsd, hshd]
      · by_cases hld : l = dst
        · subst hld; simp [mkS1, st1, hls]
        · simp [mkS1, st1, hls, hld]
  have ha1 := hw1 ws 0 (t₀ + (2 * b + 1) + s₂) (Nat.zero_add ws)
  rw [hinit1] at ha1
  have hrewS := haltsWith_rewindFromEndWork src inp (t₀ + (2 * b + 1) + s₂ + (2 * ws + 1))
    ws (mkS1 ws)
    (fun j hj ↦ by simp [mkS1, hs_non j hj])
    (by simp [mkS1, hsrc.2.1 (-1) (Or.inl (by omega))])
    (by simp [mkS1])
  rcases hrewS with ⟨s₃, hs₃, harewS⟩
  let st2 := setWorkTape ts dst (part1 ws) (b + ws : ℤ)
  have hst2_eq : setWorkTape (mkS1 ws) src ((mkS1 ws).workTapes src) 0 = st2 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hls : l = src
      · subst hls; simp [mkS1, st2, hsd]
      · simp [mkS1, st2, hls]
    · funext l; by_cases hls : l = src
      · subst hls; simp [mkS1, st2, hsd, hshd]
      · simp [mkS1, st2, hls]
  rw [hst2_eq] at harewS
  have hp1_non : ∀ j : ℕ, j < b + ws → part1 ws j ≠ .blank := fun j hj ↦ by
    dsimp only [part1]
    split_ifs with h1 h2
    · decide
    · rw [show (j : ℤ) - (b : ℤ) = ((j - b : ℕ) : ℤ) by omega]
      exact hs_non (j - b) (by omega)
    · omega
  have hrewD := haltsWith_rewindFromEndWork dst inp
    (t₀ + (2 * b + 1) + s₂ + (2 * ws + 1) + s₃) (b + ws) st2
    (fun j hj ↦ by simp [st2, hp1_non j hj])
    (by
      dsimp only [st2]; rw [workTapes_setWorkTape_self]
      dsimp only [part1]; split_ifs <;> first | rfl | omega)
    (by simp [st2])
  rcases hrewD with ⟨s₄, hs₄, harewD⟩
  have hfin : setWorkTape st2 dst (st2.workTapes dst) 0 = setWorkTape ts dst (part1 ws) 0 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = dst <;> simp [st2, hl]
    · funext l; by_cases hl : l = dst <;> simp [st2, hl]
  rw [hfin] at harewD
  have hbin : IsBinTape (part1 ws) (b + ws) (x * 2 ^ b) := by
    refine ⟨fun j hj ↦ ?_, fun z hz ↦ ?_, ?_⟩
    · dsimp only [part1]
      split_ifs with h1 h2
      · exact Or.inl rfl
      · rw [show (j : ℤ) - (b : ℤ) = ((j - b : ℕ) : ℤ) by omega]
        exact hsrc.1 (j - b) (by omega)
      · omega
    · dsimp only [part1]; split_ifs <;> first | rfl | omega
    · rw [Finset.sum_range_add]
      have hlo : ∑ j ∈ Finset.range b, (if part1 ws j = .one then 1 else 0) * 2 ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjb : j < b := Finset.mem_range.mp hj
        have hpj : part1 ws j = .zero := by
          dsimp only [part1]; split_ifs <;> first | rfl | omega
        simp [hpj]
      have hhi : ∑ j ∈ Finset.range ws,
          (if part1 ws ((b + j : ℕ) : ℤ) = .one then 1 else 0) * 2 ^ (b + j) = x * 2 ^ b := by
        rw [← hsrc.2.2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjw : j < ws := Finset.mem_range.mp hj
        have hpj : part1 ws ((b + j : ℕ) : ℤ) = ts.workTapes src j := by
          dsimp only [part1]
          split_ifs with h1 h2
          · omega
          · congr 1; omega
          · omega
        rw [hpj, pow_add]; ring
      rw [hlo, Nat.zero_add, hhi]
  refine ⟨part1 ws, hbin, (2 * b + 1) + (s₂ + ((2 * ws + 1) + (s₃ + s₄))), by omega, ?_⟩
  unfold workShiftLeftByUnary
  exact haltsAt_seq ha0 (haltsAt_seq harewU (by
    simpa [Nat.add_assoc] using haltsAt_seq ha1 (haltsAt_seq harewS harewD)))

/-! ### Shift-and-Add Binary Multiplication (`workBinMul`) -/

/-- One step of `workBinMul`: if current bit of `b` is `1`, add `sh` to `dst` via `acc, carry`;
then double `sh` and advance `b` right. -/
@[expose] def workBinMulStep {k : ℕ} (b dst acc sh carry : Fin k) : TMBlock k :=
  seq
    (ifElse (fun _ ws _ ↦ decide (ws b = .one))
      (seq (workBinAdd dst sh acc carry) (moveWork acc dst))
      (noop k))
    (seq (workBinDouble sh acc)
      (seq (moveWork acc sh) (workMoveRight b)))

/-- Multiply `IsBinTape` work tapes `a` (`wa` bits, value `x`, head `0`) and `b` (`wb` bits,
value `y`, head `0`) onto blank `dst` (head `0`) using blank scratch tapes `acc, sh, carry`,
leaving `dst` with `≤ wa + wb` bits representing `x * y` (head `0`) and restoring all other tapes
to their initial contents and head `0`. Runs in `O((wb + 1) * (wa + wb + 1))` steps. -/
@[expose] def workBinMul {k : ℕ} (a b dst acc sh carry : Fin k) : TMBlock k :=
  seq (copyWork a sh)
    (seq
      (whileLoop (fun _ ws _ ↦ decide (ws b ≠ .blank))
        (workBinMulStep b dst acc sh carry))
      (seq (rewindFromEndWork b) (clearWork sh)))

theorem haltsWith_workBinMul {k : ℕ} {a b dst acc sh carry : Fin k}
    (hab : a ≠ b) (had : a ≠ dst) (haa : a ≠ acc) (has : a ≠ sh) (hac : a ≠ carry)
    (hbd : b ≠ dst) (hba : b ≠ acc) (hbs : b ≠ sh) (hbc : b ≠ carry)
    (hda : dst ≠ acc) (hds : dst ≠ sh) (hdc : dst ≠ carry)
    (has2 : acc ≠ sh) (hac2 : acc ≠ carry) (hsc : sh ≠ carry)
    (inp : ℕ → RATMSym) (t₀ wa wb x y : ℕ) (ts : RATMTapes k)
    (ha : IsBinTape (ts.workTapes a) wa x) (hahd : ts.workHeads a = 0)
    (hb : IsBinTape (ts.workTapes b) wb y) (hbhd : ts.workHeads b = 0)
    (hdblank : IsBlankTape (ts.workTapes dst)) (hdhd : ts.workHeads dst = 0)
    (hablank : IsBlankTape (ts.workTapes acc)) (hahd2 : ts.workHeads acc = 0)
    (hsblank : IsBlankTape (ts.workTapes sh)) (hshd : ts.workHeads sh = 0)
    (hcblank : IsBlankTape (ts.workTapes carry)) (hchd : ts.workHeads carry = 0) :
    ∃ f_d w_d, w_d ≤ wa + wb ∧ IsBinTape f_d w_d (x * y) ∧
      (workBinMul a b dst acc sh carry).HaltsWith inp t₀ ts
        (6 * wa + 10 + (wb * (60 * (wa + wb) + 120) + 1) + (4 * wa + 6 * wb + 10))
        (setWorkTape ts dst f_d 0) := by
  have hcopy := haltsWith_copyWork has inp t₀ wa x ts ha hahd hsblank hshd
  rcases hcopy with ⟨f_sh0, hf_sh0, _, s_cp, hs_cp, hacopy⟩
  have ha_eq : setWorkTape (setWorkTape ts sh f_sh0 0) a (ts.workTapes a) 0 =
      setWorkTape ts sh f_sh0 0 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = a
      · subst hl; simp [has]
      · simp [hl]
    · funext l; by_cases hl : l = a
      · subst hl; simp [has, hahd]
      · simp [hl]
  rw [ha_eq] at hacopy
  let ts1 := setWorkTape ts sh f_sh0 0
  let stepB := 60 * (wa + wb) + 120
  let mkM : (ℤ → RATMSym) → (ℤ → RATMSym) → ℕ → RATMTapes k := fun f_d f_sh r ↦
    setWorkTape (setWorkTape (setWorkTape ts sh f_sh 0) dst f_d 0) b (ts.workTapes b) (r : ℤ)
  let inv : ℕ → ℕ → ℕ → RATMTapes k → Prop := fun rem budget _ cur ↦
    ∃ r f_d w_d val_d f_sh,
      r + rem = wb ∧ w_d ≤ wa + r ∧ IsBinTape f_d w_d val_d ∧
      IsBinTape f_sh (wa + r) (x * 2 ^ r) ∧
      val_d = x * (∑ j ∈ Finset.range r, (if ts.workTapes b j = .one then 1 else 0) * 2 ^ j) ∧
      rem * stepB ≤ budget ∧ cur = mkM f_d f_sh r
  let post : RATMTapes k → Prop := fun cur ↦
    ∃ f_d w_d f_sh, w_d ≤ wa + wb ∧ IsBinTape f_d w_d (x * y) ∧
      IsBinTape f_sh (wa + wb) (x * 2 ^ wb) ∧ cur = mkM f_d f_sh wb
  have hdone : ∀ budget t₁ cur, inv 0 budget t₁ cur →
      decide (cur.workTapes b (cur.workHeads b) ≠ .blank) = false ∧ post cur := by
    rintro budget t₁ cur ⟨r, f_d, w_d, val_d, f_sh, hr, hwd, hfd, hfsh, hval, _, hcur⟩
    have hrw : r = wb := by omega
    subst hrw
    subst hcur
    refine ⟨by simp [mkM, hb.2.1 r (Or.inr le_rfl)], f_d, w_d, f_sh, hwd, ?_, hfsh, rfl⟩
    have hxy : val_d = x * y := by rw [hval, hb.2.2]
    rwa [← hxy]
  have hstep : ∀ rem budget t₁ cur, inv (rem + 1) budget t₁ cur →
      decide (cur.workTapes b (cur.workHeads b) ≠ .blank) = true ∧
      ∃ s₁ ts₁ budget', 1 + s₁ + budget' ≤ budget ∧
        (workBinMulStep b dst acc sh carry).HaltsAt inp (t₁ + 1) cur s₁ ts₁ ∧
        inv rem budget' (t₁ + 1 + s₁) ts₁ := by
    rintro rem budget t₁ cur ⟨r, f_d, w_d, val_d, f_sh, hr, hwd, hfd, hfsh, hval, hbud, hcur⟩
    subst hcur
    have hrw : r < wb := by omega
    have hbn : ts.workTapes b r ≠ .blank := by
      rcases hb.1 r hrw with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
    have hcond : decide ((mkM f_d f_sh r).workTapes b
        ((mkM f_d f_sh r).workHeads b) ≠ .blank) = true := by
      simp [mkM, hbn]
    have hfd_non : ∀ j : ℕ, j < w_d → f_d j ≠ .blank := fun j hj ↦ by
      rcases hfd.1 j hj with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
    have hfsh_non : ∀ j : ℕ, j < wa + r → f_sh j ≠ .blank := fun j hj ↦ by
      rcases hfsh.1 j hj with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
    have h_if : ∃ f_d1 w_d1 val_d1 s_if,
        w_d1 ≤ wa + (r + 1) ∧ IsBinTape f_d1 w_d1 val_d1 ∧
        val_d1 = val_d + (if ts.workTapes b r = .one then 1 else 0) * (x * 2 ^ r) ∧
        s_if ≤ 30 * (wa + wb) + 60 ∧
        (ifElse (fun _ ws _ ↦ decide (ws b = .one))
          (seq (workBinAdd dst sh acc carry) (moveWork acc dst)) (noop k)).HaltsAt
          inp (t₁ + 1) (mkM f_d f_sh r) s_if (mkM f_d1 f_sh r) := by
      rcases hb.1 r hrw with hb0 | hb1
      · have hcb : decide ((mkM f_d f_sh r).workTapes b
            ((mkM f_d f_sh r).workHeads b) = .one) = false := by
          simp [mkM, hb0]
        refine ⟨f_d, w_d, val_d, 1, by omega, hfd, by simp [hb0], by omega, ?_⟩
        exact haltsAt_ifElse_false hcb (haltsAt_noop inp (t₁ + 1 + 1) _)
      · have hcb : decide ((mkM f_d f_sh r).workTapes b
            ((mkM f_d f_sh r).workHeads b) = .one) = true := by
          simp [mkM, hb1]
        have hadd := haltsWith_workBinAdd hds hda hdc has2.symm hsc hac2 inp (t₁ + 1 + 1)
          w_d (wa + r) val_d (x * 2 ^ r) (mkM f_d f_sh r)
          (by simp [mkM, hbd.symm, hfd]) (by simp [mkM, hbd.symm])
          (by simp [mkM, hbs.symm, hds.symm, hfsh]) (by simp [mkM, hbs.symm, hds.symm])
          (by simp [mkM, hba.symm, hda.symm, has2, hablank])
          (by simp [mkM, hba.symm, hda.symm, has2, hahd2])
          (by simp [mkM, hbc.symm, hdc.symm, hsc.symm, hcblank])
          (by simp [mkM, hbc.symm, hdc.symm, hsc.symm, hchd])
        rcases hadd with ⟨f_acc1, f_c1, hfacc1, hfc1, s_add, hs_add, ha_add⟩
        have hc1_eq : f_c1 = ts.workTapes carry := isBlankTape_eq hfc1 hcblank
        have hadd_mid : setWorkTape (setWorkTape (setWorkTape
            (setWorkTape (mkM f_d f_sh r) carry f_c1 0) acc f_acc1 0)
            sh ((mkM f_d f_sh r).workTapes sh) 0) dst
            ((mkM f_d f_sh r).workTapes dst) 0 =
            setWorkTape (mkM f_d f_sh r) acc f_acc1 0 := by
          refine RATMTapes.ext ?_ ?_ rfl rfl
          · funext l z
            by_cases hld : l = dst
            · subst hld; simp [mkM, hbd.symm, hda]
            · by_cases hls : l = sh
              · subst hls; simp [mkM, hbs.symm, hds.symm, has2.symm]
              · by_cases hla : l = acc
                · subst hla; simp [hld, hls]
                · by_cases hlc : l = carry
                  · subst hlc; simp [mkM, hbc.symm, hdc.symm, hsc.symm, hac2.symm, hc1_eq]
                  · simp [hld, hls, hla, hlc]
          · funext l
            by_cases hld : l = dst
            · subst hld; simp [mkM, hbd.symm, hda]
            · by_cases hls : l = sh
              · subst hls; simp [mkM, hbs.symm, hds.symm, has2.symm]
              · by_cases hla : l = acc
                · subst hla; simp [hld, hls]
                · by_cases hlc : l = carry
                  · subst hlc; simp [mkM, hbc.symm, hdc.symm, hsc.symm, hac2.symm, hchd]
                  · simp [hld, hls, hla, hlc]
        rw [hadd_mid] at ha_add
        have hmax_w : max w_d (wa + r) + 1 = wa + (r + 1) := by omega
        rw [hmax_w] at hfacc1
        have hmv := haltsWith_moveWork hda.symm inp (t₁ + 1 + 1 + s_add)
          (wa + (r + 1)) w_d (val_d + x * 2 ^ r) (setWorkTape (mkM f_d f_sh r) acc f_acc1 0)
          (by simp [hfacc1]) (by simp)
          (fun j hj ↦ by simp [mkM, hda, hbd.symm, hfd_non j hj])
          (fun z hz ↦ by simp [mkM, hda, hbd.symm, hfd.2.1 z hz])
          (by simp [mkM, hda, hbd.symm])
        rcases hmv with ⟨f_a2, f_d2, hfa2, hfd2, s_mv, hs_mv, ha_mv⟩
        have ha2_eq : f_a2 = ts.workTapes acc := isBlankTape_eq hfa2 hablank
        have hmv_mid : setWorkTape (setWorkTape (setWorkTape (mkM f_d f_sh r) acc f_acc1 0)
            dst f_d2 0) acc f_a2 0 = mkM f_d2 f_sh r := by
          refine RATMTapes.ext ?_ ?_ rfl rfl
          · funext l z
            by_cases hla : l = acc
            · subst hla; simp [mkM, hba.symm, hda.symm, has2, ha2_eq]
            · by_cases hld : l = dst
              · subst hld; simp [mkM, hbd.symm, hla]
              · by_cases hlb : l = b
                · subst hlb; simp [mkM, hba, hbd]
                · simp [mkM, hla, hld, hlb]
          · funext l
            by_cases hla : l = acc
            · subst hla; simp [mkM, hba.symm, hda.symm, has2, hahd2]
            · by_cases hld : l = dst
              · subst hld; simp [mkM, hbd.symm, hla]
              · by_cases hlb : l = b
                · subst hlb; simp [mkM, hba, hbd]
                · simp [mkM, hla, hld, hlb]
        rw [hmv_mid] at ha_mv
        refine ⟨f_d2, wa + (r + 1), val_d + x * 2 ^ r, 1 + (s_add + s_mv), le_rfl, hfd2,
          by simp [hb1], ?_, haltsAt_ifElse_true hcb (haltsAt_seq ha_add ha_mv)⟩
        have : max w_d (wa + r) ≤ wa + wb := by omega
        omega
    rcases h_if with ⟨f_d1, w_d1, val_d1, s_if, hwd1, hfd1, hval1, hs_if, ha_if⟩
    have hdbl := haltsWith_workBinDouble has2.symm inp (t₁ + 1 + s_if) (wa + r) (x * 2 ^ r)
      (mkM f_d1 f_sh r) (by simp [mkM, hbs.symm, hds.symm, hfsh])
      (by simp [mkM, hbs.symm, hds.symm])
      (by simp [mkM, hba.symm, hda.symm, has2, hablank])
      (by simp [mkM, hba.symm, hda.symm, has2, hahd2])
    rcases hdbl with ⟨f_acc2, hfacc2, s_dbl, hs_dbl, ha_dbl⟩
    have hdbl_mid : setWorkTape (setWorkTape (mkM f_d1 f_sh r) acc f_acc2 0)
        sh ((mkM f_d1 f_sh r).workTapes sh) 0 =
        setWorkTape (mkM f_d1 f_sh r) acc f_acc2 0 := by
      refine RATMTapes.ext ?_ ?_ rfl rfl
      · funext l z
        by_cases hls : l = sh
        · subst hls; simp [has2.symm]
        · simp [hls]
      · funext l
        by_cases hls : l = sh
        · subst hls; simp [mkM, hbs.symm, hds.symm, has2.symm]
        · simp [hls]
    rw [hdbl_mid] at ha_dbl
    have hfacc2' : IsBinTape f_acc2 (wa + r + 1) (x * 2 ^ (r + 1)) := by
      rw [pow_succ, show x * (2 ^ r * 2) = 2 * (x * 2 ^ r) by ring]
      exact hfacc2
    have hmv2 := haltsWith_moveWork has2 inp (t₁ + 1 + s_if + s_dbl) (wa + r + 1) (wa + r)
      (x * 2 ^ (r + 1)) (setWorkTape (mkM f_d1 f_sh r) acc f_acc2 0)
      (by simp [hfacc2']) (by simp)
      (fun j hj ↦ by simp [mkM, hbs.symm, hds.symm, has2.symm, hfsh_non j hj])
      (fun z hz ↦ by simp [mkM, hbs.symm, hds.symm, has2.symm, hfsh.2.1 z hz])
      (by simp [mkM, hbs.symm, hds.symm, has2.symm])
    rcases hmv2 with ⟨f_a3, f_sh1, hfa3, hfsh1, s_mv2, hs_mv2, ha_mv2⟩
    have ha3_eq : f_a3 = ts.workTapes acc := isBlankTape_eq hfa3 hablank
    have hmv2_mid : setWorkTape (setWorkTape (setWorkTape (mkM f_d1 f_sh r) acc f_acc2 0)
        sh f_sh1 0) acc f_a3 0 = mkM f_d1 f_sh1 r := by
      refine RATMTapes.ext ?_ ?_ rfl rfl
      · funext l z
        by_cases hla : l = acc
        · subst hla; simp [mkM, hba.symm, hda.symm, has2, ha3_eq]
        · by_cases hls : l = sh
          · subst hls; simp [mkM, hbs.symm, hds.symm, hla]
          · by_cases hlb : l = b
            · subst hlb; simp [mkM, hba, hbs]
            · by_cases hld : l = dst
              · subst hld; simp [mkM, hda, hds, hbd.symm]
              · simp [mkM, hla, hls, hlb, hld]
      · funext l
        by_cases hla : l = acc
        · subst hla; simp [mkM, hba.symm, hda.symm, has2, hahd2]
        · by_cases hls : l = sh
          · subst hls; simp [mkM, hbs.symm, hds.symm, hla]
          · by_cases hlb : l = b
            · subst hlb; simp [mkM, hba, hbs]
            · by_cases hld : l = dst
              · subst hld; simp [mkM, hda, hds, hbd.symm]
              · simp [mkM, hla, hls, hlb, hld]
    rw [hmv2_mid] at ha_mv2
    have hmvb : (workMoveRight b).HaltsAt inp (t₁ + 1 + s_if + s_dbl + s_mv2)
        (mkM f_d1 f_sh1 r) 1 (mkM f_d1 f_sh1 (r + 1)) := by
      have hact := haltsAt_workAct b (fun _ sym ↦ (sym, .right)) inp
        (t₁ + 1 + s_if + s_dbl + s_mv2) (mkM f_d1 f_sh1 r)
      dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
      refine RATMTapes.ext ?_ ?_ rfl rfl
      · funext l z; by_cases hl : l = b
        · subst hl; simp [mkM, Function.update_eq_self]
        · simp [mkM, hl]
      · funext l; simp only [mkM, workHeads_setWorkTape_eq, TapeMove.delta]
        by_cases hl : l = b
        · subst hl; simp
        · simp [hl]
    have hbody : (workBinMulStep b dst acc sh carry).HaltsAt inp (t₁ + 1) (mkM f_d f_sh r)
        (s_if + (s_dbl + (s_mv2 + 1))) (mkM f_d1 f_sh1 (r + 1)) := by
      unfold workBinMulStep
      exact haltsAt_seq ha_if
        (by simpa [Nat.add_assoc] using haltsAt_seq ha_dbl (haltsAt_seq ha_mv2 hmvb))
    have hval' : val_d1 =
        x * ∑ j ∈ Finset.range (r + 1), (if ts.workTapes b j = .one then 1 else 0) * 2 ^ j := by
      rw [hval1, hval, Finset.sum_range_succ, mul_add]
      congr 1; ring
    have hs_tot : s_if + (s_dbl + (s_mv2 + 1)) + 1 ≤ stepB := by omega
    refine ⟨hcond, s_if + (s_dbl + (s_mv2 + 1)), mkM f_d1 f_sh1 (r + 1), rem * stepB,
      ?_, hbody, r + 1, f_d1, w_d1, val_d1, f_sh1, by omega, hwd1, hfd1, hfsh1, hval', le_rfl, rfl⟩
    have hstep_mul : (rem + 1) * stepB = rem * stepB + stepB := by ring
    omega
  have hinit : inv wb (wb * stepB) (t₀ + s_cp) ts1 := by
    refine ⟨0, ts.workTapes dst, 0, 0, f_sh0, Nat.zero_add wb, Nat.zero_le _,
      isBinTape_blank_zero hdblank, by simpa using hf_sh0, by simp, le_rfl, ?_⟩
    have hstD : setWorkTape ts1 dst (ts.workTapes dst) 0 = ts1 :=
      setWorkTape_self ts1 dst (ts.workTapes dst) (by simp [ts1, hds])
        0 (by simp [ts1, hds, hdhd])
    dsimp only [mkM, Nat.cast_zero]
    change ts1 = setWorkTape (setWorkTape ts1 dst (ts.workTapes dst) 0) b (ts.workTapes b) 0
    rw [hstD]
    exact (setWorkTape_self ts1 b (ts.workTapes b) (by simp [ts1, hbs])
      0 (by simp [ts1, hbs, hbhd])).symm
  obtain ⟨ts2, ⟨f_d, w_d, f_sh, hwd, hfd, hfsh, hts2⟩, s_w, hs_w, ha_w⟩ :=
    haltsWith_while_budget
      (cond := fun _ ws _ ↦ decide (ws b ≠ .blank))
      (body := workBinMulStep b dst acc sh carry)
      inv post hdone hstep wb (wb * stepB) (t₀ + s_cp) ts1 hinit
  subst hts2
  have hb_non : ∀ j : ℕ, j < wb → ts.workTapes b j ≠ .blank := fun j hj ↦ by
    rcases hb.1 j hj with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  have hrewB := haltsWith_rewindFromEndWork b inp (t₀ + s_cp + s_w) wb (mkM f_d f_sh wb)
    (fun j hj ↦ by simp [mkM, hb_non j hj])
    (by simp [mkM, hb.2.1 (-1) (Or.inl (by omega))])
    (by simp [mkM])
  rcases hrewB with ⟨s_rb, hs_rb, harewB⟩
  let st3 := setWorkTape (setWorkTape ts sh f_sh 0) dst f_d 0
  have hst3_eq : setWorkTape (mkM f_d f_sh wb) b ((mkM f_d f_sh wb).workTapes b) 0 = st3 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = b
      · subst hl; simp [mkM, st3, hbs, hbd]
      · simp [mkM, st3, hl]
    · funext l; by_cases hl : l = b
      · subst hl; simp [mkM, st3, hbs, hbd, hbhd]
      · simp [mkM, st3, hl]
  rw [hst3_eq] at harewB
  have hfsh_non : ∀ j : ℕ, j < wa + wb → f_sh j ≠ .blank := fun j hj ↦ by
    rcases hfsh.1 j hj with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  have hclrS := haltsWith_clearWork sh inp (t₀ + s_cp + s_w + s_rb) (wa + wb) st3
    (fun j hj ↦ by simp [st3, hds.symm, hfsh_non j hj])
    (fun z hz ↦ by simp [st3, hds.symm, hfsh.2.1 z hz])
    (by simp [st3, hds.symm])
  rcases hclrS with ⟨f_s', hfs', s_cs, hs_cs, ha_cs⟩
  have hfs'_eq : f_s' = ts.workTapes sh := isBlankTape_eq hfs' hsblank
  have hfin : setWorkTape st3 sh f_s' 0 = setWorkTape ts dst f_d 0 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = sh
      · subst hl; simp [st3, hfs'_eq, hds.symm]
      · by_cases hld : l = dst
        · subst hld; simp [st3, hds]
        · simp [st3, hl, hld]
    · funext l; by_cases hl : l = sh
      · subst hl; simp [st3, hshd, hds.symm]
      · by_cases hld : l = dst
        · subst hld; simp [st3, hds]
        · simp [st3, hl, hld]
  rw [hfin] at ha_cs
  have hs_w' : s_w ≤ wb * (60 * (wa + wb) + 120) + 1 := hs_w
  refine ⟨f_d, w_d, hwd, hfd, s_cp + (s_w + (s_rb + s_cs)), by omega, ?_⟩
  unfold workBinMul
  have htail := haltsAt_seq ha_w (haltsAt_seq harewB ha_cs)
  exact haltsAt_seq hacopy (by simpa [Nat.add_assoc] using htail)

/-! ### 2-adic Valuation & Amortized Decrement (`tz2`, `decBinCheck`) -/

/-- Exact 2-adic valuation on positive integers (`0` at `0`). -/
@[expose] def tz2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + tz2 ((n + 1) / 2) else 0
termination_by n => n

theorem tz2_dvd : ∀ n : ℕ, 0 < n → ∀ u ≤ tz2 n, 2 ^ u ∣ n
  | 0, hn, _, _ => absurd hn (Nat.lt_irrefl 0)
  | n + 1, _, u, hu => by
    unfold tz2 at hu
    split_ifs at hu with h2
    · cases u with
      | zero => exact one_dvd _
      | succ u =>
        have hpos : 0 < (n + 1) / 2 := Nat.div_pos (by omega) (by omega)
        have hd : 2 ^ u ∣ (n + 1) / 2 := tz2_dvd ((n + 1) / 2) hpos u (by omega)
        have hmul : (n + 1) = 2 * ((n + 1) / 2) := by omega
        rw [hmul, pow_succ']
        exact Nat.mul_dvd_mul_left 2 hd
    · have hu0 : u = 0 := by omega
      subst hu0; exact one_dvd _

theorem tz2_lt_width {w n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ w) : tz2 n < w := by
  by_contra hge
  have hle : w ≤ tz2 n := Nat.le_of_not_lt hge
  have hdvd : 2 ^ w ∣ n := tz2_dvd n hn w hle
  have hle2 : 2 ^ w ≤ n := Nat.le_of_dvd hn hdvd
  omega

theorem tz2_sum_le {wm m L : ℕ} (hm : m < 2 ^ wm) (hLm : L ≤ m) :
    ∑ j ∈ Finset.range L, tz2 (m - j) ≤ L + wm := by
  by_cases hL0 : L = 0
  · subst hL0; simp
  have hm_pos : 0 < m := by omega
  have hrefl := Finset.sum_range_reflect (fun j ↦ tz2 (m - j)) L
  have hcong : ∑ j ∈ Finset.range L, tz2 (m - (L - 1 - j)) =
      ∑ j ∈ Finset.range L, tz2 ((m - L) + 1 + j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjL : j < L := Finset.mem_range.mp hj
    congr 1; omega
  rw [← hrefl, hcong]
  exact sum_trailingOnes_le (B := wm) (L := L) (x₀ := m - L) (fun j ↦ tz2 ((m - L) + 1 + j))
    (fun j hj ↦ Nat.le_of_lt (tz2_lt_width (by omega) (by omega)))
    (fun j hj u hu ↦ tz2_dvd _ (by omega) u hu)

private theorem trailingZeros_eq_tz2 : ∀ (w : ℕ) (f : ℤ → RATMSym) (y : ℕ),
    IsBinTape f w y → 0 < y → trailingZeros f (w + 1) 0 = tz2 y
  | 0, _, y, hy, hpos => by
    have := isBinTape_lt hy; simp at this; omega
  | w + 1, f, y, hy, hpos => by
    have hsum : y = (if f 0 = .one then 1 else 0) +
        2 * ∑ j ∈ Finset.range w, (if f ((j + 1 : ℕ) : ℤ) = .one then 1 else 0) * 2 ^ j := by
      rw [← hy.2.2, Finset.sum_range_succ', Finset.mul_sum]
      rw [pow_zero, Nat.mul_one, Nat.add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ]; push_cast; ring
    have hf0 : f 0 = .zero ∨ f 0 = .one := hy.1 0 (Nat.zero_lt_succ w)
    rcases hf0 with h0 | h1
    · have hy2 : y % 2 = 0 := by
        simp [h0] at hsum; omega
      have hy_div : 0 < y / 2 := by omega
      let g : ℤ → RATMSym := fun z ↦ if z < 0 then .blank else f (z + 1)
      have hg : IsBinTape g w (y / 2) := by
        refine ⟨fun j hj ↦ ?_, fun z hz ↦ ?_, ?_⟩
        · simp only [g, show ¬((j : ℤ) < 0) by omega, ↓reduceIte,
            show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega]
          exact hy.1 (j + 1) (by omega)
        · dsimp only [g]
          by_cases hzn : z < 0
          · simp [hzn]
          · simp only [hzn, ↓reduceIte]
            exact hy.2.1 (z + 1) (Or.inr (by omega))
        · simp only [h0, reduceCtorEq, ↓reduceIte, Nat.zero_add] at hsum
          have hcast : ∑ j ∈ Finset.range w, (if g (j : ℤ) = .one then 1 else 0) * 2 ^ j =
              ∑ j ∈ Finset.range w, (if f ((j + 1 : ℕ) : ℤ) = .one then 1 else 0) * 2 ^ j :=
            Finset.sum_congr rfl fun j _ ↦ by
              simp only [g, show ¬((j : ℤ) < 0) by omega, ↓reduceIte]; push_cast; rfl
          rw [hcast, hsum, Nat.mul_div_cancel_left _ (by decide)]
      have hrec := trailingZeros_eq_tz2 w g (y / 2) hg hy_div
      have htz_eq : trailingZeros f (w + 1 + 1) 0 = 1 + trailingZeros g (w + 1) 0 := by
        have h0' : f ((0 : ℕ) : ℤ) = .zero := h0
        rw [trailingZeros.eq_2, ite_eq_left_of_eq_true _ _ (eq_true h0')]
        congr 1
        clear hrec hy hg hsum
        have : ∀ fuel (r : ℕ), trailingZeros f fuel (r + 1 : ℕ) = trailingZeros g fuel r := by
          intro fuel; induction fuel with
          | zero => intro _; rfl
          | succ fuel ihf =>
            intro r
            simp only [trailingZeros, g, show ¬((r : ℤ) < 0) by omega, ↓reduceIte,
              show ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 by omega]
            split_ifs
            · congr 1; exact ihf (r + 1)
            · rfl
        simpa using this (w + 1) 0
      have htz2 : tz2 y = 1 + tz2 (y / 2) := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0) with ⟨y', rfl⟩
        change tz2 (y' + 1) = _; rw [tz2.eq_2]; simp [hy2]
      rw [htz_eq, htz2, hrec]
    · have hy2 : y % 2 = 1 := by simp [h1] at hsum; omega
      have htz_eq : trailingZeros f (w + 1 + 1) 0 = 0 := by
        unfold trailingZeros; simp [h1]
      have htz2 : tz2 y = 0 := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0) with ⟨y', rfl⟩
        change tz2 (y' + 1) = _; rw [tz2.eq_2]; simp [hy2]
      rw [htz_eq, htz2]

private theorem trailingZeros_pos_spec' {f : ℤ → RATMSym} {w y : ℕ}
    (hy : IsBinTape f w y) (hpos : 0 < y) :
    let s := tz2 y
    s < w ∧ (∀ j < s, f j = .zero) ∧ f s = .one := by
  have heq := trailingZeros_eq_tz2 w f y hy hpos
  have hlt : tz2 y < w := tz2_lt_width hpos (isBinTape_lt hy)
  have hzeros : ∀ fuel r : ℕ,
      ∀ i, r ≤ i → i < r + trailingZeros f fuel r → f i = .zero := by
    intro fuel; induction fuel with
    | zero => intro r i h1 h2; unfold trailingZeros at h2; omega
    | succ fuel ihf =>
      intro r i h1 h2
      by_cases hz : f r = .zero
      · have htr : trailingZeros f (fuel + 1) r = 1 + trailingZeros f fuel (r + 1) := by
          rw [trailingZeros.eq_2, ite_eq_left_of_eq_true _ _ (eq_true hz)]
        rw [htr] at h2
        by_cases hir : i = r
        · subst hir; exact hz
        · exact ihf (r + 1) i (by omega) (by omega)
      · have htr : trailingZeros f (fuel + 1) r = 0 := by
          simp only [trailingZeros.eq_2, hz, ↓reduceIte]
        rw [htr] at h2; omega
  have hzero_le : ∀ j < tz2 y, f j = .zero := fun j hj ↦
    hzeros (w + 1) 0 j (Nat.zero_le _) (by rw [Nat.zero_add, heq]; exact hj)
  have hnot_zero : f (tz2 y : ℕ) ≠ .zero := by
    intro hz
    have hge : ∀ r fuel : ℕ, (∀ i < r, f i = .zero) →
        min r fuel ≤ trailingZeros f fuel 0 := by
      have : ∀ fuel k r : ℕ, (∀ i, k ≤ i → i < k + r → f i = .zero) →
          min r fuel ≤ trailingZeros f fuel k := by
        intro fuel; induction fuel with
        | zero => intro _ _ _; simp [trailingZeros]
        | succ fuel ihf =>
          intro k r hk
          rcases Nat.eq_zero_or_pos r with rfl | hr_pos
          · simp
          · have hfk : f k = .zero := hk k le_rfl (by omega)
            rw [trailingZeros.eq_2, ite_eq_left_of_eq_true _ _ (eq_true hfk)]
            have ih1 := ihf (k + 1) (r - 1) (fun i h1 h2 ↦ hk i (by omega) (by omega))
            omega
      intro r fuel hr; exact this fuel 0 r (fun i _ hi ↦ hr i (by omega))
    have hle := hge (tz2 y + 1) (w + 1) fun i hi ↦ by
      by_cases he : i = tz2 y
      · subst he; exact hz
      · exact hzero_le i (by omega)
    rw [heq] at hle; omega
  have hs1 : f (tz2 y : ℕ) = .one := by
    rcases hy.1 (tz2 y) hlt with hz | h1
    · exact absurd hz hnot_zero
    · exact h1
  exact ⟨hlt, hzero_le, hs1⟩

private theorem sum_range_two_pow_helper : ∀ n : ℕ, (∑ j ∈ Finset.range n, 2 ^ j) + 1 = 2 ^ n
  | 0 => by simp
  | k + 1 => by
    have ih := sum_range_two_pow_helper k
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem isBinTape_dec' {f f' : ℤ → RATMSym} {w y s : ℕ}
    (hf : IsBinTape f w y) (hsw : s < w)
    (h0 : ∀ i < s, f i = .zero ∧ f' i = .one)
    (hs1 : f s = .one) (hfs' : f' s = .zero)
    (hrest : ∀ z : ℤ, z < 0 ∨ (s + 1 : ℤ) ≤ z → f' z = f z) :
    0 < y ∧ IsBinTape f' w (y - 1) := by
  have hy_decomp : y = 2 ^ s + ∑ j ∈ Finset.Ico (s + 1) w,
      (if f j = .one then 1 else 0) * 2 ^ j := by
    rw [← hf.2.2, ← Finset.sum_range_add_sum_Ico _ (by omega : s ≤ w)]
    have hlo : ∑ j ∈ Finset.range s, (if f j = .one then 1 else 0) * 2 ^ j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hfj : f j = .zero := (h0 j (Finset.mem_range.mp hj)).1
      simp [hfj]
    rw [hlo, Nat.zero_add, Finset.sum_eq_sum_Ico_succ_bot hsw]
    simp [hs1]
  have hy_pos : 0 < y := by have := Nat.two_pow_pos s; omega
  have hpow : (∑ j ∈ Finset.range s, 2 ^ j) + 1 = 2 ^ s := sum_range_two_pow_helper s
  refine ⟨hy_pos, ⟨fun j hj ↦ ?_, fun z hz ↦ ?_, ?_⟩⟩
  · by_cases hjs : j < s
    · exact Or.inr (h0 j hjs).2
    · by_cases hje : j = s
      · subst hje; exact Or.inl hfs'
      · rw [hrest j (Or.inr (by omega))]; exact hf.1 j hj
  · rw [hrest z (by rcases hz with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])]
    exact hf.2.1 z hz
  · rw [← Finset.sum_range_add_sum_Ico _ (by omega : s ≤ w), Finset.sum_eq_sum_Ico_succ_bot hsw]
    have hlo' : ∑ j ∈ Finset.range s, (if f' j = .one then 1 else 0) * 2 ^ j = 2 ^ s - 1 := by
      have : ∑ j ∈ Finset.range s, (if f' j = .one then 1 else 0) * 2 ^ j =
          ∑ j ∈ Finset.range s, 2 ^ j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [(h0 j (Finset.mem_range.mp hj)).2]
      rw [this]; omega
    have hhi' : ∑ j ∈ Finset.Ico (s + 1) w, (if f' j = .one then 1 else 0) * 2 ^ j =
        ∑ j ∈ Finset.Ico (s + 1) w, (if f j = .one then 1 else 0) * 2 ^ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjs : s + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      rw [hrest j (Or.inr (by omega))]
    rw [hlo', hfs']
    simp only [reduceCtorEq, ↓reduceIte, Nat.zero_mul, Nat.zero_add, hhi', hy_decomp]
    have hpow_pos : 0 < 2 ^ s := Nat.two_pow_pos s
    omega

/-- Decrement `IsBinTape _ wm m` (`head = 0`): if `m > 0`, decreases `mCtr` to `m - 1` and sets
`okFlag 0 = .one` in `4 * tz2 m + 6` steps; if `m = 0`, leaves `mCtr` unchanged (`0`) and sets
`okFlag 0 = .blank` in `≤ 4 * wm + 8` steps. -/
@[expose] def decBinCheck {k : ℕ} (mCtr okFlag : Fin k) : TMBlock k :=
  seq
    (whileLoop (fun _ ws _ ↦ decide (ws mCtr = .zero)) (workMoveRight mCtr))
    (ifElse (fun _ ws _ ↦ decide (ws mCtr = .one))
      (seq (workWrite mCtr .zero .left)
        (seq (whileLoop (fun _ ws _ ↦ decide (ws mCtr ≠ .blank))
            (workWrite mCtr .one .left))
          (seq (workMoveRight mCtr) (workWrite okFlag .one .stay))))
      (seq (rewindAnyWork mCtr) (workWrite okFlag .blank .stay)))

theorem haltsWith_decBinCheck_zero {k : ℕ} {mCtr okFlag : Fin k} (hmf : mCtr ≠ okFlag)
    (inp : ℕ → RATMSym) (t₀ wm : ℕ) (ts : RATMTapes k)
    (hm : IsBinTape (ts.workTapes mCtr) wm 0) (hmhd : ts.workHeads mCtr = 0)
    (hfhd : ts.workHeads okFlag = 0) :
    (decBinCheck mCtr okFlag).HaltsWith inp t₀ ts (4 * wm + 8)
      (setWorkTape ts okFlag (Function.update (ts.workTapes okFlag) 0 .blank) 0) := by
  have hm0 : ∀ j : ℕ, j < wm → ts.workTapes mCtr j = .zero := fun j hj ↦ by
    rcases hm.1 j hj with hz | h1
    · exact hz
    · exfalso
      have hmem : j ∈ Finset.range wm := Finset.mem_range.mpr hj
      have hle := Finset.single_le_sum
        (f := fun i : ℕ ↦ (if ts.workTapes mCtr (i : ℤ) = .one then 1 else 0) * 2 ^ i)
        (fun _ _ ↦ Nat.zero_le _) hmem
      rw [hm.2.2] at hle; simp [h1] at hle
  let mkM : ℕ → RATMTapes k := fun r ↦ setWorkTape ts mCtr (ts.workTapes mCtr) (r : ℤ)
  have hscan : ∀ rem r t₁ : ℕ, r + rem = wm →
      (whileLoop (fun _ ws _ ↦ decide (ws mCtr = .zero)) (workMoveRight mCtr)).HaltsAt
        inp t₁ (mkM r) (2 * rem + 1) (mkM wm) := by
    intro rem; induction rem with
    | zero =>
      intro r t₁ hr
      have hrw : r = wm := by omega
      subst hrw
      have hbk : ts.workTapes mCtr (r : ℤ) = .blank := hm.2.1 (r : ℤ) (Or.inr (by omega))
      have hc : decide ((mkM r).workTapes mCtr ((mkM r).workHeads mCtr) = .zero) = false := by
        simp [mkM, hbk]
      exact haltsAt_whileLoop_false hc
    | succ rem ih =>
      intro r t₁ hr
      have hc : decide ((mkM r).workTapes mCtr ((mkM r).workHeads mCtr) = .zero) = true := by
        simp [mkM, hm0 r (by omega)]
      have hmv : (workMoveRight mCtr).HaltsAt inp (t₁ + 1) (mkM r) 1 (mkM (r + 1)) := by
        have hact := haltsAt_workAct mCtr (fun _ sym ↦ (sym, .right)) inp (t₁ + 1) (mkM r)
        dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z; by_cases hl : l = mCtr
          · subst hl; simp [mkM, Function.update_eq_self]
          · simp [mkM, hl]
        · funext l; simp only [mkM, workHeads_setWorkTape_eq, TapeMove.delta]
          by_cases hl : l = mCtr
          · subst hl; simp
          · simp [hl]
      have hwh := ih (r + 1) (t₁ + 1 + 1) (by omega)
      have hstep := haltsAt_whileLoop_step hc hmv (by simpa [Nat.add_assoc] using hwh)
      have hst : 1 + 1 + (2 * rem + 1) = 2 * (rem + 1) + 1 := by omega
      rwa [hst] at hstep
  have hinit : mkM 0 = ts := setWorkTape_self ts mCtr _ rfl _ hmhd.symm
  have hascan := hscan wm 0 t₀ (Nat.zero_add wm)
  rw [hinit] at hascan
  have hc_one : decide ((mkM wm).workTapes mCtr ((mkM wm).workHeads mCtr) = .one) = false := by
    simp [mkM, hm.2.1 wm (Or.inr le_rfl)]
  have hrew := haltsWith_rewindAnyWork mCtr inp (t₀ + (2 * wm + 1) + 1) wm wm le_rfl (mkM wm)
    (fun j hj ↦ by simp [mkM, hm0 j hj])
    (by simp [mkM, hm.2.1 (-1) (Or.inl (by omega))])
    (by simp [mkM, hm.2.1 wm (Or.inr le_rfl)])
    (by simp [mkM])
  rcases hrew with ⟨s₂, hs₂, harew⟩
  have hts_back : setWorkTape (mkM wm) mCtr ((mkM wm).workTapes mCtr) 0 = ts := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = mCtr <;> simp [mkM, hl]
    · funext l; by_cases hl : l = mCtr <;> simp [mkM, hl, hmhd]
  rw [hts_back] at harew
  have hwr : (workWrite okFlag .blank .stay).HaltsAt inp (t₀ + (2 * wm + 1) + 1 + s₂) ts 1
      (setWorkTape ts okFlag (Function.update (ts.workTapes okFlag) 0 .blank) 0) := by
    have hact := haltsAt_workAct okFlag (fun _ _ ↦ (.blank, .stay)) inp
      (t₀ + (2 * wm + 1) + 1 + s₂) ts
    dsimp only [workWrite]; dsimp only at hact; convert hact using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = okFlag
      · subst hl; simp [hfhd]
      · simp [hl]
    · funext l; simp only [workHeads_setWorkTape_eq, TapeMove.delta]
      by_cases hl : l = okFlag
      · subst hl; simp [hfhd]
      · simp [hl]
  refine ⟨(2 * wm + 1) + (1 + (s₂ + 1)), by omega, ?_⟩
  unfold decBinCheck
  exact haltsAt_seq hascan (haltsAt_ifElse_false hc_one (haltsAt_seq harew hwr))

theorem haltsWith_decBinCheck_pos {k : ℕ} {mCtr okFlag : Fin k} (hmf : mCtr ≠ okFlag)
    (inp : ℕ → RATMSym) (t₀ wm m : ℕ) (hm_pos : 0 < m) (ts : RATMTapes k)
    (hm : IsBinTape (ts.workTapes mCtr) wm m) (hmhd : ts.workHeads mCtr = 0)
    (hfhd : ts.workHeads okFlag = 0) :
    let s := tz2 m
    ∃ f_m', s < wm ∧ (∀ u ≤ s, 2 ^ u ∣ m) ∧ IsBinTape f_m' wm (m - 1) ∧
      (decBinCheck mCtr okFlag).HaltsWith inp t₀ ts (4 * s + 6)
        (setWorkTape (setWorkTape ts okFlag (Function.update (ts.workTapes okFlag) 0 .one) 0)
          mCtr f_m' 0) := by
  intro s
  obtain ⟨hsw, hzeros, hs1⟩ := trailingZeros_pos_spec' hm hm_pos
  have hdvd : ∀ u ≤ s, 2 ^ u ∣ m := tz2_dvd m hm_pos
  let mkM : ℕ → RATMTapes k := fun r ↦ setWorkTape ts mCtr (ts.workTapes mCtr) (r : ℤ)
  have hscan : ∀ rem r t₁ : ℕ, r + rem = s →
      (whileLoop (fun _ ws _ ↦ decide (ws mCtr = .zero)) (workMoveRight mCtr)).HaltsAt
        inp t₁ (mkM r) (2 * rem + 1) (mkM s) := by
    intro rem; induction rem with
    | zero =>
      intro r t₁ hr
      have hrs : r = s := by omega
      subst hrs
      have hc : decide ((mkM s).workTapes mCtr ((mkM s).workHeads mCtr) = .zero) = false := by
        simp only [mkM, workTapes_setWorkTape_self, workHeads_setWorkTape_self]
        rw [hs1]; decide
      exact haltsAt_whileLoop_false hc
    | succ rem ih =>
      intro r t₁ hr
      have hc : decide ((mkM r).workTapes mCtr ((mkM r).workHeads mCtr) = .zero) = true := by
        simp [mkM, hzeros r (by omega)]
      have hmv : (workMoveRight mCtr).HaltsAt inp (t₁ + 1) (mkM r) 1 (mkM (r + 1)) := by
        have hact := haltsAt_workAct mCtr (fun _ sym ↦ (sym, .right)) inp (t₁ + 1) (mkM r)
        dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z; by_cases hl : l = mCtr
          · subst hl; simp [mkM, Function.update_eq_self]
          · simp [mkM, hl]
        · funext l; simp only [mkM, workHeads_setWorkTape_eq, TapeMove.delta]
          by_cases hl : l = mCtr
          · subst hl; simp
          · simp [hl]
      have hwh := ih (r + 1) (t₁ + 1 + 1) (by omega)
      have hstep := haltsAt_whileLoop_step hc hmv (by simpa [Nat.add_assoc] using hwh)
      have hst : 1 + 1 + (2 * rem + 1) = 2 * (rem + 1) + 1 := by omega
      rwa [hst] at hstep
  have hinit : mkM 0 = ts := setWorkTape_self ts mCtr _ rfl _ hmhd.symm
  have hascan := hscan s 0 t₀ (Nat.zero_add s)
  rw [hinit] at hascan
  have hc_one : decide ((mkM s).workTapes mCtr ((mkM s).workHeads mCtr) = .one) = true := by
    simp only [mkM, workTapes_setWorkTape_self, workHeads_setWorkTape_self]
    rw [hs1]; decide
  let partF : ℕ → ℤ → RATMSym := fun k z ↦
    if (k : ℤ) ≤ z ∧ z < (s : ℤ) then .one
    else if z = (s : ℤ) then .zero
    else ts.workTapes mCtr z
  let mkF : ℕ → ℤ → RATMTapes k := fun k hd ↦ setWorkTape ts mCtr (partF k) hd
  have hstep_s : (workWrite mCtr .zero .left).HaltsAt inp (t₀ + (2 * s + 1) + 1) (mkM s) 1
      (mkF s ((s : ℤ) - 1)) := by
    have hact := haltsAt_workAct mCtr (fun _ _ ↦ (.zero, .left)) inp
      (t₀ + (2 * s + 1) + 1) (mkM s)
    dsimp only [workWrite]; dsimp only at hact; convert hact using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = mCtr
      · subst hl
        simp only [mkM, mkF, workTapes_setWorkTape_eq, workHeads_setWorkTape_eq, ↓reduceIte]
        by_cases hzs : z = (s : ℤ)
        · subst hzs; rw [Function.update_self]; dsimp only [partF]; simp
        · rw [Function.update_of_ne hzs]; dsimp only [partF]; split_ifs <;> first | rfl | omega
      · simp [mkM, mkF, hl]
    · funext l; simp only [mkM, mkF, workHeads_setWorkTape_eq, TapeMove.delta]
      by_cases hl : l = mCtr
      · subst hl; simp; ring
      · simp [hl]
  have hloop : ∀ k : ℕ, k ≤ s → ∀ t₁ : ℕ,
      (whileLoop (fun _ ws _ ↦ decide (ws mCtr ≠ .blank)) (workWrite mCtr .one .left)).HaltsAt
        inp t₁ (mkF k ((k : ℤ) - 1)) (2 * k + 1) (mkF 0 (-1)) := by
    intro k; induction k with
    | zero =>
      intro _ t₁
      have hc : decide ((mkF 0 (-1)).workTapes mCtr ((mkF 0 (-1)).workHeads mCtr) ≠ .blank) =
          false := by
        have hp1 : partF 0 (-1) = .blank := by
          dsimp only [partF]; split_ifs with h1 h2
          · omega
          · omega
          · exact hm.2.1 (-1) (Or.inl (by omega))
        simp [mkF, hp1]
      simpa using haltsAt_whileLoop_false hc
    | succ k ih =>
      intro hk t₁
      have hfk : partF (k + 1) (k : ℤ) = .zero := by
        dsimp only [partF]; split_ifs with h1 h2
        · omega
        · omega
        · exact hzeros k (by omega)
      have hc : decide ((mkF (k + 1) (((k + 1 : ℕ) : ℤ) - 1)).workTapes mCtr
          ((mkF (k + 1) (((k + 1 : ℕ) : ℤ) - 1)).workHeads mCtr) ≠ .blank) = true := by
        have hidx : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
        rw [hidx]; simp [mkF, hfk]
      have hwr : (workWrite mCtr .one .left).HaltsAt inp (t₁ + 1)
          (mkF (k + 1) (((k + 1 : ℕ) : ℤ) - 1)) 1 (mkF k ((k : ℤ) - 1)) := by
        have hact := haltsAt_workAct mCtr (fun _ _ ↦ (.one, .left)) inp (t₁ + 1)
          (mkF (k + 1) (((k + 1 : ℕ) : ℤ) - 1))
        dsimp only [workWrite]; dsimp only at hact; convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z; by_cases hl : l = mCtr
          · subst hl
            simp only [mkF, workTapes_setWorkTape_eq, workHeads_setWorkTape_eq, ↓reduceIte]
            have hidx : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
            rw [hidx]
            by_cases hzk : z = (k : ℤ)
            · subst hzk; rw [Function.update_self]; dsimp only [partF]
              split_ifs <;> first | rfl | omega
            · rw [Function.update_of_ne hzk]; dsimp only [partF]
              split_ifs <;> first | rfl | omega
          · simp [mkF, hl]
        · funext l; simp only [mkF, workHeads_setWorkTape_eq, TapeMove.delta]
          by_cases hl : l = mCtr
          · subst hl; simp; omega
          · simp [hl]
      have hwh := ih (by omega) (t₁ + 1 + 1)
      have hstep := haltsAt_whileLoop_step hc hwr (by simpa [Nat.add_assoc] using hwh)
      have hst : 1 + 1 + (2 * k + 1) = 2 * (k + 1) + 1 := by omega
      rwa [hst] at hstep
  have haloop := hloop s le_rfl (t₀ + (2 * s + 1) + 1 + 1)
  have hmvR : (workMoveRight mCtr).HaltsAt inp
      (t₀ + (2 * s + 1) + 1 + 1 + (2 * s + 1)) (mkF 0 (-1)) 1 (mkF 0 0) := by
    have hact := haltsAt_workAct mCtr (fun _ sym ↦ (sym, .right)) inp
      (t₀ + (2 * s + 1) + 1 + 1 + (2 * s + 1)) (mkF 0 (-1))
    dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = mCtr
      · subst hl; simp [mkF, Function.update_eq_self]
      · simp [mkF, hl]
    · funext l; simp only [mkF, workHeads_setWorkTape_eq, TapeMove.delta]
      by_cases hl : l = mCtr
      · subst hl; simp
      · simp [hl]
  have hwr_ok : (workWrite okFlag .one .stay).HaltsAt inp
      (t₀ + (2 * s + 1) + 1 + 1 + (2 * s + 1) + 1) (mkF 0 0) 1
      (setWorkTape (setWorkTape ts okFlag (Function.update (ts.workTapes okFlag) 0 .one) 0)
        mCtr (partF 0) 0) := by
    have hact := haltsAt_workAct okFlag (fun _ _ ↦ (.one, .stay)) inp
      (t₀ + (2 * s + 1) + 1 + 1 + (2 * s + 1) + 1) (mkF 0 0)
    dsimp only [workWrite]; dsimp only at hact; convert hact using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = mCtr
      · subst hl; simp [mkF, hmf]
      · by_cases hlf : l = okFlag
        · subst hlf; simp [mkF, hmf.symm, hfhd]
        · simp [mkF, hl, hlf]
    · funext l; simp only [mkF, workHeads_setWorkTape_eq, TapeMove.delta]
      by_cases hl : l = mCtr
      · subst hl; simp [hmf]
      · by_cases hlf : l = okFlag
        · subst hlf; simp [hmf.symm, hfhd]
        · simp [hl, hlf]
  have hdec : IsBinTape (partF 0) wm (m - 1) := (isBinTape_dec' hm hsw
    (fun i hi ↦ ⟨hzeros i hi, by dsimp only [partF]; split_ifs <;> first | rfl | omega⟩)
    hs1 (by dsimp only [partF]; split_ifs <;> first | rfl | omega)
    (fun z hz ↦ by dsimp only [partF]; split_ifs <;> first | rfl | omega)).2
  refine ⟨partF 0, hsw, hdvd, hdec, (2 * s + 1) + (1 + (1 + ((2 * s + 1) + (1 + 1)))),
    by omega, ?_⟩
  unfold decBinCheck
  exact haltsAt_seq hascan (haltsAt_ifElse_true hc_one
    (haltsAt_seq hstep_s (haltsAt_seq haloop (haltsAt_seq hmvR hwr_ok))))

end TMBlock

end Papers.lipics_mfcs_2024_10
