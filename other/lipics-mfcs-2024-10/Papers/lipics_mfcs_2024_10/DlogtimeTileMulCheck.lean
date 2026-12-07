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

public import «Papers».lipics_mfcs_2024_10.DlogtimeTileMul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tile-Multiplication Leaf Checker Completion (`DlogtimeTileMulCheck`)

Completes `DlogtimeTileMul` with Phase 4 (`mulTileComputeTerm`, `mulTileCheckTile`,
`mulTileTeardown`) and the top-level `mulTileCheck` block deciding `MulTilePred M x y z W k P i`
in `O(W_max + M + 1)` deterministic RATM steps.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

namespace TMBlock

/-! ### Phase 4: Computing `term`, Checking `P_{i+1} = P_i + term`, and Teardown -/

/-- Compute `term = if i ≤ k ∧ k - i < r then binChunk x b i * binChunk y b (k - i) else 0`
into `mtSC` (`width ≤ 2 * b`), leaving all scratch tapes `mtSA, mtSB, mtSF, mtSG, mtSCarry,
mtOkF, mtCmpF` blank. -/
@[expose] def mulTileComputeTerm : TMBlock mtK :=
  seq (workBinSub mtKT mtIT mtSA mtOkF)
    (ifElse (fun _ ws _ ↦ decide (ws mtOkF = .blank))
      (seq (workBinCmp mtSA mtTR mtCmpF)
        (ifElse (fun _ ws _ ↦ decide (ws mtCmpF = .zero))
          (seq (workWrite mtOkF .blank .stay)
            (seq (workWrite mtCmpF .blank .stay)
              (seq (extractBinChunk mtYT mtSA mtOkF mtUB mtSB)
                (seq (copyWork mtIT mtSA)
                  (seq (extractBinChunk mtXT mtSA mtOkF mtUB mtSF)
                    (seq (workBinMul mtSF mtSB mtSC mtSA mtSG mtSCarry)
                      (seq (clearWork mtSF) (clearWork mtSB))))))))
          (seq (workWrite mtOkF .blank .stay)
            (seq (workWrite mtCmpF .blank .stay)
              (seq (clearWork mtSA) (makeZeroBinWork mtUB mtSC))))))
      (seq (workWrite mtOkF .blank .stay)
        (seq (clearWork mtSA) (makeZeroBinWork mtUB mtSC))))

private theorem haltsWith_workWrite_blank_at0 {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym)
    (t₀ : ℕ) (base : RATMTapes k) (sym : RATMSym)
    (hb : IsBlankTape (base.workTapes i)) (hhd : base.workHeads i = 0) :
    (workWrite i .blank .stay).HaltsAt inp t₀
      (setWorkTape base i (Function.update (base.workTapes i) 0 sym) 0) 1 base := by
  have hact := haltsAt_workWrite' i .blank .stay inp t₀
    (setWorkTape base i (Function.update (base.workTapes i) 0 sym) 0)
  convert hact using 1
  refine RATMTapes.ext ?_ ?_ rfl rfl
  · funext l z; by_cases hl : l = i
    · subst hl
      simp only [workTapes_setWorkTape_self, workHeads_setWorkTape_self]
      by_cases hz : z = 0
      · subst hz; simp [hb 0]
      · simp [Function.update_of_ne hz, hb z]
    · simp [workTapes_setWorkTape_ne hl]
  · funext l; by_cases hl : l = i
    · subst hl; simp [TapeMove.delta, hhd]
    · simp [workHeads_setWorkTape_ne hl]

/-- Scratch blankness needed by `mulTileComputeTerm` (excludes `mtSD`, `mtSE` which hold
`P_i`, `P_{i+1}`). -/
@[expose] def TermScratchBlank (ts : RATMTapes mtK) : Prop :=
  (IsBlankTape (ts.workTapes mtSA) ∧ ts.workHeads mtSA = 0) ∧
  (IsBlankTape (ts.workTapes mtSB) ∧ ts.workHeads mtSB = 0) ∧
  (IsBlankTape (ts.workTapes mtSC) ∧ ts.workHeads mtSC = 0) ∧
  (IsBlankTape (ts.workTapes mtSF) ∧ ts.workHeads mtSF = 0) ∧
  (IsBlankTape (ts.workTapes mtSG) ∧ ts.workHeads mtSG = 0) ∧
  (IsBlankTape (ts.workTapes mtSCarry) ∧ ts.workHeads mtSCarry = 0) ∧
  (IsBlankTape (ts.workTapes mtOkF) ∧ ts.workHeads mtOkF = 0) ∧
  (IsBlankTape (ts.workTapes mtCmpF) ∧ ts.workHeads mtCmpF = 0)

theorem TermScratchBlank.sa {ts : RATMTapes mtK} (h : TermScratchBlank ts) :
    IsBlankTape (ts.workTapes mtSA) ∧ ts.workHeads mtSA = 0 := h.1
theorem TermScratchBlank.sb {ts : RATMTapes mtK} (h : TermScratchBlank ts) :
    IsBlankTape (ts.workTapes mtSB) ∧ ts.workHeads mtSB = 0 := h.2.1
theorem TermScratchBlank.sc {ts : RATMTapes mtK} (h : TermScratchBlank ts) :
    IsBlankTape (ts.workTapes mtSC) ∧ ts.workHeads mtSC = 0 := h.2.2.1
theorem TermScratchBlank.sf {ts : RATMTapes mtK} (h : TermScratchBlank ts) :
    IsBlankTape (ts.workTapes mtSF) ∧ ts.workHeads mtSF = 0 := h.2.2.2.1
theorem TermScratchBlank.sg {ts : RATMTapes mtK} (h : TermScratchBlank ts) :
    IsBlankTape (ts.workTapes mtSG) ∧ ts.workHeads mtSG = 0 := h.2.2.2.2.1
theorem TermScratchBlank.scarry {ts : RATMTapes mtK} (h : TermScratchBlank ts) :
    IsBlankTape (ts.workTapes mtSCarry) ∧ ts.workHeads mtSCarry = 0 := h.2.2.2.2.2.1
theorem TermScratchBlank.okf {ts : RATMTapes mtK} (h : TermScratchBlank ts) :
    IsBlankTape (ts.workTapes mtOkF) ∧ ts.workHeads mtOkF = 0 := h.2.2.2.2.2.2.1
theorem TermScratchBlank.cmpf {ts : RATMTapes mtK} (h : TermScratchBlank ts) :
    IsBlankTape (ts.workTapes mtCmpF) ∧ ts.workHeads mtCmpF = 0 := h.2.2.2.2.2.2.2

theorem haltsWith_mulTileComputeTerm (inp : ℕ → RATMSym) (t₀ M wx wy wk wi x y k i b wR : ℕ)
    (hb_def : b = max 1 (Nat.sqrt M)) (hwR : wR ≤ b + 3) (ts : RATMTapes mtK)
    (hXT : IsBinTape (ts.workTapes mtXT) wx x) (hXThd : ts.workHeads mtXT = 0)
    (hYT : IsBinTape (ts.workTapes mtYT) wy y) (hYThd : ts.workHeads mtYT = 0)
    (hKT : IsBinTape (ts.workTapes mtKT) wk k) (hKThd : ts.workHeads mtKT = 0)
    (hIT : IsBinTape (ts.workTapes mtIT) wi i) (hIThd : ts.workHeads mtIT = 0)
    (huB : IsUnaryTape (ts.workTapes mtUB) b) (huBhd : ts.workHeads mtUB = 0)
    (htr : IsBinTape (ts.workTapes mtTR) wR (b + 2)) (htrhd : ts.workHeads mtTR = 0)
    (hscr : TermScratchBlank ts) :
    let r := b + 2
    let term := if i ≤ k ∧ k - i < r then binChunk x b i * binChunk y b (k - i) else 0
    ∃ f_c w_c, w_c ≤ 2 * b ∧ IsBinTape f_c w_c term ∧
      mulTileComputeTerm.HaltsWith inp t₀ ts
        (25 * wx + 25 * wy + 30 * wk + 55 * wi + 200 * b + 120 * M + 350)
        (setWorkTape ts mtSC f_c 0) := by
  intro r term
  have hb_pos : 1 ≤ b := by rw [hb_def]; exact le_max_left _ _
  have hb_sq : b * b ≤ M + 1 := by
    rw [hb_def]
    rcases max_cases 1 (Nat.sqrt M) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; omega
    · rw [h]; exact le_trans (by simpa [Nat.pow_two] using Nat.sqrt_le' M) (Nat.le_succ M)
  have hsub := haltsWith_workBinSub (by decide : mtKT ≠ mtIT) (by decide : mtKT ≠ mtSA)
    (by decide : mtKT ≠ mtOkF) (by decide : mtIT ≠ mtSA) (by decide : mtIT ≠ mtOkF)
    (by decide : mtSA ≠ mtOkF) inp t₀ wk wi k i ts
    hKT hKThd hIT hIThd hscr.sa.1 hscr.sa.2 hscr.okf.1 hscr.okf.2
  rcases hsub with ⟨f_sub, resSub, hsub_01, hsub_out, hsub_ok, hsub_bin, s1, hs1, ha1⟩
  let st1 := setWorkTape (setWorkTape ts mtSA f_sub 0) mtOkF
    (Function.update (ts.workTapes mtOkF) 0 resSub) 0
  have hbranch : ∃ f_c w_c, w_c ≤ 2 * b ∧ IsBinTape f_c w_c term ∧
      (ifElse (fun _ ws _ ↦ decide (ws mtOkF = .blank))
        (seq (workBinCmp mtSA mtTR mtCmpF)
          (ifElse (fun _ ws _ ↦ decide (ws mtCmpF = .zero))
            (seq (workWrite mtOkF .blank .stay)
              (seq (workWrite mtCmpF .blank .stay)
                (seq (extractBinChunk mtYT mtSA mtOkF mtUB mtSB)
                  (seq (copyWork mtIT mtSA)
                    (seq (extractBinChunk mtXT mtSA mtOkF mtUB mtSF)
                      (seq (workBinMul mtSF mtSB mtSC mtSA mtSG mtSCarry)
                        (seq (clearWork mtSF) (clearWork mtSB))))))))
            (seq (workWrite mtOkF .blank .stay)
              (seq (workWrite mtCmpF .blank .stay)
                (seq (clearWork mtSA) (makeZeroBinWork mtUB mtSC))))))
        (seq (workWrite mtOkF .blank .stay)
          (seq (clearWork mtSA) (makeZeroBinWork mtUB mtSC)))).HaltsWith inp
            (t₀ + s1) st1 (25 * wx + 25 * wy + 24 * wk + 49 * wi + 200 * b + 120 * M + 320)
            (setWorkTape ts mtSC f_c 0) := by
    by_cases hik : i ≤ k
    · have hres_b : resSub = .blank := hsub_ok.mpr hik
      have hf_sub_bin : IsBinTape f_sub (max wk wi) (k - i) := hsub_bin hik
      have hcond1 : (fun (_ : RATMSym) (ws : Fin mtK → RATMSym) (_ : RATMSym) ↦
          decide (ws mtOkF = .blank)) (inp (readIdxAddr (t₀ + s1 + 1) st1.idxTape))
          (fun j ↦ st1.workTapes j (st1.workHeads j)) (st1.idxTape st1.idxHead) = true := by
        simp [st1, hres_b]
      have hst1_eq : st1 = setWorkTape ts mtSA f_sub 0 := by
        dsimp only [st1]
        have hok_fl : IsBlankTape (Function.update (ts.workTapes mtOkF) 0 resSub) := by
          intro z; by_cases hz : z = 0 <;> simp [Function.update, hz, hres_b, hscr.okf.1 z]
        rw [setWorkTape_blank_eq _ mtOkF _ hok_fl
          (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.okf.1)
          (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.okf.2)]
      have hcmp := haltsWith_workBinCmp (by decide : mtSA ≠ mtTR) (by decide : mtSA ≠ mtCmpF)
        (by decide : mtTR ≠ mtCmpF) inp (t₀ + s1 + 1) (max wk wi) wR (k - i) r
        (setWorkTape ts mtSA f_sub 0)
        (by rw [workTapes_setWorkTape_self]; exact hf_sub_bin)
        (by rw [workHeads_setWorkTape_self])
        (by rw [workTapes_setWorkTape_ne (by decide)]; exact htr)
        (by rw [workHeads_setWorkTape_ne (by decide)]; exact htrhd)
        (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.cmpf.1)
        (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.cmpf.2)
      rcases hcmp with ⟨s2a, hs2a, ha2a⟩
      let st2a := setWorkTape (setWorkTape ts mtSA f_sub 0) mtCmpF
        (Function.update ((setWorkTape ts mtSA f_sub 0).workTapes mtCmpF) 0 (cmpSym (k - i) r)) 0
      by_cases hkr : k - i < r
      · have hterm : term = binChunk x b i * binChunk y b (k - i) := by simp [term, hik, hkr]
        have hcmps : cmpSym (k - i) r = .zero := by
          dsimp only [cmpSym]; split_ifs <;> first | rfl | omega
        have hcond2 : (fun (_ : RATMSym) (ws : Fin mtK → RATMSym) (_ : RATMSym) ↦
            decide (ws mtCmpF = .zero))
            (inp (readIdxAddr (t₀ + s1 + 1 + s2a + 1) st2a.idxTape))
            (fun j ↦ st2a.workTapes j (st2a.workHeads j)) (st2a.idxTape st2a.idxHead) = true := by
          simp [st2a, hcmps]
        have hw_ok : (workWrite mtOkF .blank .stay).HaltsAt inp (t₀ + s1 + 1 + s2a + 1)
            st2a 1 st2a := by
          have hw := haltsAt_workWrite' mtOkF .blank .stay inp (t₀ + s1 + 1 + s2a + 1) st2a
          have hhd : st2a.workHeads mtOkF = 0 := by
            dsimp only [st2a]; repeat rw [workHeads_setWorkTape_ne (by decide)]
            exact hscr.okf.2
          have htp : st2a.workTapes mtOkF 0 = .blank := by
            dsimp only [st2a]; repeat rw [workTapes_setWorkTape_ne (by decide)]
            exact hscr.okf.1 0
          have hupd : Function.update (st2a.workTapes mtOkF) 0 .blank = st2a.workTapes mtOkF := by
            funext z; by_cases hz : z = 0 <;> simp [Function.update, hz, htp]
          rw [hhd, TapeMove.delta, add_zero, hupd, setWorkTape_unchanged st2a mtOkF hhd] at hw
          exact hw
        have hw_cmp := haltsWith_workWrite_blank_at0 mtCmpF inp
          (t₀ + s1 + 1 + s2a + 1 + 1) (setWorkTape ts mtSA f_sub 0) (cmpSym (k - i) r)
          (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.cmpf.1)
          (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.cmpf.2)
        have hext_y := haltsWith_extractBinChunk_clear
          (by decide : mtYT ≠ mtSA) (by decide : mtYT ≠ mtOkF) (by decide : mtYT ≠ mtUB)
          (by decide : mtYT ≠ mtSB) (by decide : mtSA ≠ mtOkF) (by decide : mtSA ≠ mtUB)
          (by decide : mtSA ≠ mtSB) (by decide : mtOkF ≠ mtUB) (by decide : mtOkF ≠ mtSB)
          (by decide : mtUB ≠ mtSB) inp (t₀ + s1 + 1 + s2a + 1 + 1 + 1)
          wy y (max wk wi) (k - i) b hb_pos ts f_sub hYT hYThd
          hscr.sa.1 hscr.sa.2 hf_sub_bin hscr.okf.1 hscr.okf.2
          huB huBhd hscr.sb.1 hscr.sb.2
        rcases hext_y with ⟨f_cy, hf_cy, s2b, hs2b, ha2b⟩
        let st2b := setWorkTape ts mtSB f_cy 0
        have hcp_i := haltsWith_copyWork' (by decide : mtIT ≠ mtSA) inp
          (t₀ + s1 + 1 + s2a + 1 + 1 + 1 + s2b) wi i st2b
          (by rw [workTapes_setWorkTape_ne (by decide)]; exact hIT)
          (by rw [workHeads_setWorkTape_ne (by decide)]; exact hIThd)
          (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sa.1)
          (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sa.2)
        rcases hcp_i with ⟨f_i, hf_i, s2c, hs2c, ha2c⟩
        have hext_x := haltsWith_extractBinChunk_clear
          (by decide : mtXT ≠ mtSA) (by decide : mtXT ≠ mtOkF) (by decide : mtXT ≠ mtUB)
          (by decide : mtXT ≠ mtSF) (by decide : mtSA ≠ mtOkF) (by decide : mtSA ≠ mtUB)
          (by decide : mtSA ≠ mtSF) (by decide : mtOkF ≠ mtUB) (by decide : mtOkF ≠ mtSF)
          (by decide : mtUB ≠ mtSF) inp (t₀ + s1 + 1 + s2a + 1 + 1 + 1 + s2b + s2c)
          wx x wi i b hb_pos st2b f_i
          (by rw [workTapes_setWorkTape_ne (by decide)]; exact hXT)
          (by rw [workHeads_setWorkTape_ne (by decide)]; exact hXThd)
          (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sa.1)
          (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sa.2)
          hf_i
          (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.okf.1)
          (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.okf.2)
          (by rw [workTapes_setWorkTape_ne (by decide)]; exact huB)
          (by rw [workHeads_setWorkTape_ne (by decide)]; exact huBhd)
          (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sf.1)
          (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sf.2)
        rcases hext_x with ⟨f_cx, hf_cx, s2d, hs2d, ha2d⟩
        let st2d := setWorkTape st2b mtSF f_cx 0
        have hmul := haltsWith_workBinMul (by decide : mtSF ≠ mtSB) (by decide : mtSF ≠ mtSC)
          (by decide : mtSF ≠ mtSA) (by decide : mtSF ≠ mtSG) (by decide : mtSF ≠ mtSCarry)
          (by decide : mtSB ≠ mtSC) (by decide : mtSB ≠ mtSA) (by decide : mtSB ≠ mtSG)
          (by decide : mtSB ≠ mtSCarry) (by decide : mtSC ≠ mtSA) (by decide : mtSC ≠ mtSG)
          (by decide : mtSC ≠ mtSCarry) (by decide : mtSA ≠ mtSG) (by decide : mtSA ≠ mtSCarry)
          (by decide : mtSG ≠ mtSCarry) inp
          (t₀ + s1 + 1 + s2a + 1 + 1 + 1 + s2b + s2c + s2d)
          b b (binChunk x b i) (binChunk y b (k - i)) st2d
          (by dsimp only [st2d]; rw [workTapes_setWorkTape_self]; exact hf_cx)
          (by dsimp only [st2d]; rw [workHeads_setWorkTape_self])
          (by dsimp only [st2d, st2b]
              rw [workTapes_setWorkTape_ne (by decide), workTapes_setWorkTape_self]; exact hf_cy)
          (by dsimp only [st2d, st2b]
              rw [workHeads_setWorkTape_ne (by decide), workHeads_setWorkTape_self])
          (by dsimp only [st2d, st2b]
              repeat rw [workTapes_setWorkTape_ne (by decide)]
              exact hscr.sc.1)
          (by dsimp only [st2d, st2b]
              repeat rw [workHeads_setWorkTape_ne (by decide)]
              exact hscr.sc.2)
          (by dsimp only [st2d, st2b]
              repeat rw [workTapes_setWorkTape_ne (by decide)]
              exact hscr.sa.1)
          (by dsimp only [st2d, st2b]
              repeat rw [workHeads_setWorkTape_ne (by decide)]
              exact hscr.sa.2)
          (by dsimp only [st2d, st2b]
              repeat rw [workTapes_setWorkTape_ne (by decide)]
              exact hscr.sg.1)
          (by dsimp only [st2d, st2b]
              repeat rw [workHeads_setWorkTape_ne (by decide)]
              exact hscr.sg.2)
          (by dsimp only [st2d, st2b]
              repeat rw [workTapes_setWorkTape_ne (by decide)]
              exact hscr.scarry.1)
          (by dsimp only [st2d, st2b]
              repeat rw [workHeads_setWorkTape_ne (by decide)]
              exact hscr.scarry.2)
        rcases hmul with ⟨f_c, w_c, hwc, hfc, s2e, hs2e, ha2e⟩
        have hst2e_eq : setWorkTape st2d mtSC f_c 0 =
            setWorkTape (setWorkTape (setWorkTape ts mtSC f_c 0) mtSB f_cy 0) mtSF f_cx 0 := by
          dsimp only [st2d, st2b]
          rw [setWorkTape_comm (by decide : mtSF ≠ mtSC),
            setWorkTape_comm (by decide : mtSB ≠ mtSC),
            setWorkTape_comm (by decide : mtSB ≠ mtSF)]
        rw [hst2e_eq] at ha2e
        have hclr_f := haltsWith_clearBin mtSF inp
          (t₀ + s1 + 1 + s2a + 1 + 1 + 1 + s2b + s2c + s2d + s2e)
          b (binChunk x b i) (setWorkTape (setWorkTape ts mtSC f_c 0) mtSB f_cy 0) f_cx hf_cx
          (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sf.1)
          (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sf.2)
        rcases hclr_f with ⟨s2f, hs2f, ha2f⟩
        have hclr_b := haltsWith_clearBin mtSB inp
          (t₀ + s1 + 1 + s2a + 1 + 1 + 1 + s2b + s2c + s2d + s2e + s2f)
          b (binChunk y b (k - i)) (setWorkTape ts mtSC f_c 0) f_cy hf_cy
          (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sb.1)
          (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sb.2)
        rcases hclr_b with ⟨s2g, hs2g, ha2g⟩
        have hbound : 1 + (s2a + (1 + (1 + (1 + (s2b + (s2c + (s2d + (s2e + (s2f + s2g))))))))) ≤
            25 * wx + 25 * wy + 24 * wk + 49 * wi + 200 * b + 120 * M + 320 := by
          have hm1 : max wk wi ≤ wk + wi := by omega
          have hm2 : max (max wk wi) wR ≤ wk + wi + b + 3 := by omega
          have hmul_b : b * (60 * (b + b) + 120) = 120 * (b * b) + 120 * b := by ring
          nlinarith
        refine ⟨f_c, w_c, by omega, hterm ▸ hfc, _, hbound, ?_⟩
        rw [hst1_eq] at hcond1 ⊢
        exact haltsAt_ifElse_true (cond := fun _ ws _ ↦ decide (ws mtOkF = .blank))
          hcond1 (haltsAt_seq ha2a
            (haltsAt_ifElse_true (cond := fun _ ws _ ↦ decide (ws mtCmpF = .zero))
              hcond2 (haltsAt_seq hw_ok (haltsAt_seq hw_cmp
                (haltsAt_seq ha2b (haltsAt_seq ha2c (haltsAt_seq ha2d
                  (haltsAt_seq ha2e (haltsAt_seq ha2f
                    (by simpa [Nat.add_assoc] using ha2g))))))))))
      · have hterm : term = 0 := by simp [term, hik, hkr]
        have hcmps : cmpSym (k - i) r ≠ .zero := by
          dsimp only [cmpSym]; split_ifs <;> decide
        have hcond2 : (fun (_ : RATMSym) (ws : Fin mtK → RATMSym) (_ : RATMSym) ↦
            decide (ws mtCmpF = .zero))
            (inp (readIdxAddr (t₀ + s1 + 1 + s2a + 1) st2a.idxTape))
            (fun j ↦ st2a.workTapes j (st2a.workHeads j)) (st2a.idxTape st2a.idxHead) = false := by
          simp [st2a, hcmps]
        have hw_ok : (workWrite mtOkF .blank .stay).HaltsAt inp (t₀ + s1 + 1 + s2a + 1)
            st2a 1 st2a := by
          have hw := haltsAt_workWrite' mtOkF .blank .stay inp (t₀ + s1 + 1 + s2a + 1) st2a
          have hhd : st2a.workHeads mtOkF = 0 := by
            dsimp only [st2a]; repeat rw [workHeads_setWorkTape_ne (by decide)]
            exact hscr.okf.2
          have htp : st2a.workTapes mtOkF 0 = .blank := by
            dsimp only [st2a]; repeat rw [workTapes_setWorkTape_ne (by decide)]
            exact hscr.okf.1 0
          have hupd : Function.update (st2a.workTapes mtOkF) 0 .blank = st2a.workTapes mtOkF := by
            funext z; by_cases hz : z = 0 <;> simp [Function.update, hz, htp]
          rw [hhd, TapeMove.delta, add_zero, hupd, setWorkTape_unchanged st2a mtOkF hhd] at hw
          exact hw
        have hw_cmp := haltsWith_workWrite_blank_at0 mtCmpF inp
          (t₀ + s1 + 1 + s2a + 1 + 1) (setWorkTape ts mtSA f_sub 0) (cmpSym (k - i) r)
          (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.cmpf.1)
          (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.cmpf.2)
        have hclr_a := haltsWith_clearBin mtSA inp (t₀ + s1 + 1 + s2a + 1 + 1 + 1)
          (max wk wi) (k - i) ts f_sub hf_sub_bin hscr.sa.1 hscr.sa.2
        rcases hclr_a with ⟨s2b, hs2b, ha2b⟩
        have hmz := haltsWith_makeZeroBinWork (by decide : mtUB ≠ mtSC) inp
          (t₀ + s1 + 1 + s2a + 1 + 1 + 1 + s2b) b ts huB huBhd hscr.sc.1 hscr.sc.2
        rcases hmz with ⟨f_c, hf_c, s2c, hs2c, ha2c⟩
        rw [setWorkTape_swap_unchanged (by decide : mtSC ≠ mtUB) ts f_c 0 huBhd] at ha2c
        have hbound : 1 + (s2a + (1 + (1 + (1 + (s2b + s2c))))) ≤
            25 * wx + 25 * wy + 24 * wk + 49 * wi + 200 * b + 120 * M + 320 := by
          have hm1 : max wk wi ≤ wk + wi := by omega
          have hm2 : max (max wk wi) wR ≤ wk + wi + b + 3 := by omega
          omega
        refine ⟨f_c, b, by omega, hterm ▸ hf_c, _, hbound, ?_⟩
        rw [hst1_eq] at hcond1 ⊢
        exact haltsAt_ifElse_true (cond := fun _ ws _ ↦ decide (ws mtOkF = .blank))
          hcond1 (haltsAt_seq ha2a
            (haltsAt_ifElse_false (cond := fun _ ws _ ↦ decide (ws mtCmpF = .zero))
              hcond2 (haltsAt_seq hw_ok (haltsAt_seq hw_cmp
                (haltsAt_seq ha2b (by simpa [Nat.add_assoc] using ha2c))))))
    · have hterm : term = 0 := by simp [term, hik]
      have hres_nb : resSub ≠ .blank := fun hb ↦ hik (hsub_ok.mp hb)
      have hcond1 : (fun (_ : RATMSym) (ws : Fin mtK → RATMSym) (_ : RATMSym) ↦
          decide (ws mtOkF = .blank)) (inp (readIdxAddr (t₀ + s1 + 1) st1.idxTape))
          (fun j ↦ st1.workTapes j (st1.workHeads j)) (st1.idxTape st1.idxHead) = false := by
        simp [st1, hres_nb]
      have hw_ok := haltsWith_workWrite_blank_at0 mtOkF inp (t₀ + s1 + 1)
        (setWorkTape ts mtSA f_sub 0) resSub
        (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.okf.1)
        (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.okf.2)
      have hclr_a := haltsWith_clearNonBlank mtSA inp (t₀ + s1 + 1 + 1)
        (max wk wi) ts f_sub
        (fun j hj ↦ by
          rcases hsub_01 j hj with h0 | h1
          · rw [h0]; decide
          · rw [h1]; decide)
        (fun z hz ↦ hsub_out z (by omega)) hscr.sa.1 hscr.sa.2
      rcases hclr_a with ⟨s2a, hs2a, ha2a⟩
      have hmz := haltsWith_makeZeroBinWork (by decide : mtUB ≠ mtSC) inp
        (t₀ + s1 + 1 + 1 + s2a) b ts huB huBhd hscr.sc.1 hscr.sc.2
      rcases hmz with ⟨f_c, hf_c, s2b, hs2b, ha2b⟩
      rw [setWorkTape_swap_unchanged (by decide : mtSC ≠ mtUB) ts f_c 0 huBhd] at ha2b
      have hbound : 1 + (1 + (s2a + s2b)) ≤
          25 * wx + 25 * wy + 24 * wk + 49 * wi + 200 * b + 120 * M + 320 := by
        have hm1 : max wk wi ≤ wk + wi := by omega
        omega
      refine ⟨f_c, b, by omega, hterm ▸ hf_c, _, hbound, ?_⟩
      exact haltsAt_ifElse_false (cond := fun _ ws _ ↦ decide (ws mtOkF = .blank))
        hcond1 (haltsAt_seq hw_ok (haltsAt_seq ha2a
          (by simpa [Nat.add_assoc] using ha2b)))
  rcases hbranch with ⟨f_c, w_c, hwc, hfc, s2, hs2, ha2⟩
  have htot : s1 + s2 ≤ 25 * wx + 25 * wy + 30 * wk + 55 * wi + 200 * b + 120 * M + 350 := by
    have hm1 : max wk wi ≤ wk + wi := by omega
    omega
  refine ⟨f_c, w_c, hwc, hfc, s1 + s2, htot, ?_⟩
  unfold mulTileComputeTerm
  exact haltsAt_seq ha1 ha2

/-- Subcheck `P_{i+1} = P_i + term`. -/
@[expose] def mulTileCheckTile : TMBlock mtK :=
  seq (copyWork mtIT mtSA)
    (seq (extractBinChunk mtPT mtSA mtOkF mtU4B mtSD)
      (seq (copyWork mtIT mtSA)
        (seq (workIncBin mtSA)
          (seq (extractBinChunk mtPT mtSA mtOkF mtU4B mtSE)
            (seq mulTileComputeTerm
              (seq (workBinAddEq mtSD mtSC mtSE mtOkF)
                (seq (mergeFlag mtOkF mtOutF)
                  (seq (clearWork mtSC)
                    (seq (clearWork mtSD) (clearWork mtSE))))))))))

theorem haltsWith_mulTileCheckTile (inp : ℕ → RATMSym)
    (t₀ M wx wy wP wk wi x y P k i b wR : ℕ)
    (hb_def : b = max 1 (Nat.sqrt M)) (hwR : wR ≤ b + 3) (prevOk : Bool) (ts : RATMTapes mtK)
    (hXT : IsBinTape (ts.workTapes mtXT) wx x) (hXThd : ts.workHeads mtXT = 0)
    (hYT : IsBinTape (ts.workTapes mtYT) wy y) (hYThd : ts.workHeads mtYT = 0)
    (hPT : IsBinTape (ts.workTapes mtPT) wP P) (hPThd : ts.workHeads mtPT = 0)
    (hKT : IsBinTape (ts.workTapes mtKT) wk k) (hKThd : ts.workHeads mtKT = 0)
    (hIT : IsBinTape (ts.workTapes mtIT) wi i) (hIThd : ts.workHeads mtIT = 0)
    (huB : IsUnaryTape (ts.workTapes mtUB) b) (huBhd : ts.workHeads mtUB = 0)
    (hu4B : IsUnaryTape (ts.workTapes mtU4B) (4 * b)) (hu4Bhd : ts.workHeads mtU4B = 0)
    (htr : IsBinTape (ts.workTapes mtTR) wR (b + 2)) (htrhd : ts.workHeads mtTR = 0)
    (hout : IsFlagTape (ts.workTapes mtOutF) prevOk) (hohd : ts.workHeads mtOutF = 0)
    (hscr : TileScratchBlank ts) :
    let r := b + 2
    let Pi := binChunk P (4 * b) i
    let Pi1 := binChunk P (4 * b) (i + 1)
    let term := if i ≤ k ∧ k - i < r then binChunk x b i * binChunk y b (k - i) else 0
    ∃ f_out', IsFlagTape f_out' (prevOk && decide (Pi1 = Pi + term)) ∧
      mulTileCheckTile.HaltsWith inp t₀ ts
        (25 * wx + 25 * wy + 50 * wP + 30 * wk + 110 * wi + 450 * b + 120 * M + 550)
        (setWorkTape ts mtOutF f_out' 0) := by
  intro r Pi Pi1 term
  have hb_pos : 1 ≤ b := by rw [hb_def]; exact le_max_left _ _
  have ha1 := haltsWith_copyWork' (by decide : mtIT ≠ mtSA) inp t₀ wi i ts
    hIT hIThd hscr.sa.1 hscr.sa.2
  rcases ha1 with ⟨f_i1, hf_i1, s1, hs1, ha1⟩
  have ha2 := haltsWith_extractBinChunk_clear
    (by decide : mtPT ≠ mtSA) (by decide : mtPT ≠ mtOkF) (by decide : mtPT ≠ mtU4B)
    (by decide : mtPT ≠ mtSD) (by decide : mtSA ≠ mtOkF) (by decide : mtSA ≠ mtU4B)
    (by decide : mtSA ≠ mtSD) (by decide : mtOkF ≠ mtU4B) (by decide : mtOkF ≠ mtSD)
    (by decide : mtU4B ≠ mtSD) inp (t₀ + s1) wP P wi i (4 * b) (by omega) ts f_i1
    hPT hPThd hscr.sa.1 hscr.sa.2 hf_i1 hscr.okf.1 hscr.okf.2 hu4B hu4Bhd hscr.sd.1 hscr.sd.2
  rcases ha2 with ⟨f_pi, hf_pi, s2, hs2, ha2⟩
  let st2 := setWorkTape ts mtSD f_pi 0
  have ha3 := haltsWith_copyWork' (by decide : mtIT ≠ mtSA) inp (t₀ + s1 + s2) wi i st2
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hIT)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hIThd)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sa.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sa.2)
  rcases ha3 with ⟨f_i2, hf_i2, s3, hs3, ha3⟩
  let st3 := setWorkTape st2 mtSA f_i2 0
  obtain ⟨w_i1, f_i1', hw_i1_eq, hf_i1', hs_i1, _, s4, hs4, ha4⟩ :=
    haltsWith_workIncBin mtSA inp (t₀ + s1 + s2 + s3) wi i st3
      (by rw [workTapes_setWorkTape_self]; exact hf_i2)
      (by rw [workHeads_setWorkTape_self])
  have ha4' : (workIncBin mtSA).HaltsAt inp (t₀ + s1 + s2 + s3) st3 s4
      (setWorkTape st2 mtSA f_i1' 0) := by
    rwa [← setWorkTape_overwrite st2 mtSA f_i2 0 f_i1' 0]
  have ha5 := haltsWith_extractBinChunk_clear
    (by decide : mtPT ≠ mtSA) (by decide : mtPT ≠ mtOkF) (by decide : mtPT ≠ mtU4B)
    (by decide : mtPT ≠ mtSE) (by decide : mtSA ≠ mtOkF) (by decide : mtSA ≠ mtU4B)
    (by decide : mtSA ≠ mtSE) (by decide : mtOkF ≠ mtU4B) (by decide : mtOkF ≠ mtSE)
    (by decide : mtU4B ≠ mtSE) inp (t₀ + s1 + s2 + s3 + s4)
    wP P w_i1 (i + 1) (4 * b) (by omega) st2 f_i1'
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hPT)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hPThd)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sa.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sa.2)
    hf_i1'
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.okf.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.okf.2)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hu4B)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hu4Bhd)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.se.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.se.2)
  rcases ha5 with ⟨f_pi1, hf_pi1, s5, hs5, ha5⟩
  let st5 := setWorkTape st2 mtSE f_pi1 0
  have hscr5 : TermScratchBlank st5 := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · dsimp only [st5, st2]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sa.1
    · dsimp only [st5, st2]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sa.2
    · dsimp only [st5, st2]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sb.1
    · dsimp only [st5, st2]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sb.2
    · dsimp only [st5, st2]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sc.1
    · dsimp only [st5, st2]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sc.2
    · dsimp only [st5, st2]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sf.1
    · dsimp only [st5, st2]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sf.2
    · dsimp only [st5, st2]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sg.1
    · dsimp only [st5, st2]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sg.2
    · dsimp only [st5, st2]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.scarry.1
    · dsimp only [st5, st2]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.scarry.2
    · dsimp only [st5, st2]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.okf.1
    · dsimp only [st5, st2]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.okf.2
    · dsimp only [st5, st2]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.cmpf.1
    · dsimp only [st5, st2]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.cmpf.2
  have ha6 := haltsWith_mulTileComputeTerm inp (t₀ + s1 + s2 + s3 + s4 + s5)
    M wx wy wk wi x y k i b wR hb_def hwR st5
    (by dsimp only [st5, st2]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hXT)
    (by dsimp only [st5, st2]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hXThd)
    (by dsimp only [st5, st2]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hYT)
    (by dsimp only [st5, st2]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hYThd)
    (by dsimp only [st5, st2]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hKT)
    (by dsimp only [st5, st2]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hKThd)
    (by dsimp only [st5, st2]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hIT)
    (by dsimp only [st5, st2]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hIThd)
    (by dsimp only [st5, st2]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact huB)
    (by dsimp only [st5, st2]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact huBhd)
    (by dsimp only [st5, st2]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact htr)
    (by dsimp only [st5, st2]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact htrhd)
    hscr5
  rcases ha6 with ⟨f_term, w_term, hw_term, hf_term, s6, hs6, ha6⟩
  let st6 := setWorkTape st5 mtSC f_term 0
  have ha7 := haltsWith_workBinAddEq (by decide : mtSD ≠ mtSC) (by decide : mtSD ≠ mtSE)
    (by decide : mtSD ≠ mtOkF) (by decide : mtSC ≠ mtSE) (by decide : mtSC ≠ mtOkF)
    (by decide : mtSE ≠ mtOkF) inp (t₀ + s1 + s2 + s3 + s4 + s5 + s6)
    (4 * b) w_term (4 * b) Pi term Pi1 st6
    (by dsimp only [st6, st5, st2]
        repeat rw [workTapes_setWorkTape_ne (by decide)]
        rw [workTapes_setWorkTape_self]; exact hf_pi)
    (by dsimp only [st6, st5, st2]
        repeat rw [workHeads_setWorkTape_ne (by decide)]
        rw [workHeads_setWorkTape_self])
    (by dsimp only [st6]; rw [workTapes_setWorkTape_self]; exact hf_term)
    (by dsimp only [st6]; rw [workHeads_setWorkTape_self])
    (by dsimp only [st6, st5]
        rw [workTapes_setWorkTape_ne (by decide), workTapes_setWorkTape_self]; exact hf_pi1)
    (by dsimp only [st6, st5]
        rw [workHeads_setWorkTape_ne (by decide), workHeads_setWorkTape_self])
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr5.okf.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr5.okf.2)
  rcases ha7 with ⟨resAdd, hresAdd, s7, hs7, ha7⟩
  have ha8 := haltsWith_mergeFlag_out (by decide : mtOkF ≠ mtOutF) inp
    (t₀ + s1 + s2 + s3 + s4 + s5 + s6 + s7) st6 resAdd prevOk (decide (Pi1 = Pi + term))
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr5.okf.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr5.okf.2)
    (by simp [hresAdd, eq_comm])
    (by dsimp only [st6, st5, st2]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hout)
    (by dsimp only [st6, st5, st2]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hohd)
  rcases ha8 with ⟨f_out', hf_out', s8, hs8, ha8⟩
  have hst8_eq : setWorkTape st6 mtOutF f_out' 0 =
      setWorkTape (setWorkTape (setWorkTape (setWorkTape ts mtOutF f_out' 0)
        mtSE f_pi1 0) mtSD f_pi 0) mtSC f_term 0 := by
    dsimp only [st6, st5, st2]
    rw [setWorkTape_comm (by decide : mtSC ≠ mtOutF),
      setWorkTape_comm (by decide : mtSE ≠ mtOutF),
      setWorkTape_comm (by decide : mtSD ≠ mtOutF),
      setWorkTape_comm (by decide : mtSD ≠ mtSE)]
  rw [hst8_eq] at ha8
  let st_f1 := setWorkTape ts mtOutF f_out' 0
  let st_f2 := setWorkTape st_f1 mtSE f_pi1 0
  let st_f3 := setWorkTape st_f2 mtSD f_pi 0
  have ha9 := haltsWith_clearBin mtSC inp
    (t₀ + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8) w_term term st_f3 f_term hf_term
    (by dsimp only [st_f3, st_f2, st_f1]
        repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sc.1)
    (by dsimp only [st_f3, st_f2, st_f1]
        repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sc.2)
  rcases ha9 with ⟨s9, hs9, ha9⟩
  have ha10 := haltsWith_clearBin mtSD inp
    (t₀ + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9) (4 * b) Pi st_f2 f_pi hf_pi
    (by dsimp only [st_f2, st_f1]
        repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sd.1)
    (by dsimp only [st_f2, st_f1]
        repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sd.2)
  rcases ha10 with ⟨s10, hs10, ha10⟩
  have ha11 := haltsWith_clearBin mtSE inp
    (t₀ + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) (4 * b) Pi1 st_f1 f_pi1 hf_pi1
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.se.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.se.2)
  rcases ha11 with ⟨s11, hs11, ha11⟩
  have htot : s1 + (s2 + (s3 + (s4 + (s5 + (s6 + (s7 + (s8 + (s9 + (s10 + s11))))))))) ≤
      25 * wx + 25 * wy + 50 * wP + 30 * wk + 110 * wi + 450 * b + 120 * M + 550 := by
    have hm1 : max (max (4 * b) w_term) (4 * b) ≤ 4 * b := by omega
    omega
  refine ⟨f_out', hf_out',
    s1 + (s2 + (s3 + (s4 + (s5 + (s6 + (s7 + (s8 + (s9 + (s10 + s11))))))))), htot, ?_⟩
  unfold mulTileCheckTile
  exact haltsAt_seq ha1 (haltsAt_seq ha2 (haltsAt_seq ha3 (haltsAt_seq ha4'
    (haltsAt_seq ha5 (haltsAt_seq ha6 (haltsAt_seq ha7 (haltsAt_seq ha8
      (haltsAt_seq ha9 (haltsAt_seq ha10 (by simpa [Nat.add_assoc] using ha11))))))))))

/-- Teardown: clear `uB, u4B, tR, t2R, t4R, tSk` back to blank. -/
@[expose] def mulTileTeardown : TMBlock mtK :=
  seq (clearWork mtUB)
    (seq (clearWork mtU4B)
      (seq (clearWork mtTR)
        (seq (clearWork mtT2R)
          (seq (clearWork mtT4R) (clearWork mtTSk)))))

theorem haltsWith_mulTileTeardown (inp : ℕ → RATMSym) (t₀ b wR W k : ℕ)
    (hwR : wR ≤ b + 3) (ts : RATMTapes mtK)
    (f_ub f_u4b f_tr f_t2r f_t4r f_tsk : ℤ → RATMSym)
    (hf_ub : IsUnaryTape f_ub b) (hf_u4b : IsUnaryTape f_u4b (4 * b))
    (hf_tr : IsBinTape f_tr wR (b + 2))
    (hf_t2r : IsBinTape f_t2r (wR + 1) (2 * (b + 2)))
    (hf_t4r : IsBinTape f_t4r (wR + 2) (4 * (b + 2)))
    (hf_tsk : IsBinTape f_tsk (4 * b) (binChunk W (4 * b) k))
    (hUB_b : IsBlankTape (ts.workTapes mtUB)) (hUB_h : ts.workHeads mtUB = 0)
    (hU4B_b : IsBlankTape (ts.workTapes mtU4B)) (hU4B_h : ts.workHeads mtU4B = 0)
    (hTR_b : IsBlankTape (ts.workTapes mtTR)) (hTR_h : ts.workHeads mtTR = 0)
    (hT2R_b : IsBlankTape (ts.workTapes mtT2R)) (hT2R_h : ts.workHeads mtT2R = 0)
    (hT4R_b : IsBlankTape (ts.workTapes mtT4R)) (hT4R_h : ts.workHeads mtT4R = 0)
    (hTSk_b : IsBlankTape (ts.workTapes mtTSk)) (hTSk_h : ts.workHeads mtTSk = 0) :
    mulTileTeardown.HaltsWith inp t₀
      (setWorkTape
        (setWorkTape
          (setWorkTape
            (setWorkTape
              (setWorkTape
                (setWorkTape ts mtUB f_ub 0)
                mtU4B f_u4b 0)
              mtTR f_tr 0)
            mtT2R f_t2r 0)
          mtT4R f_t4r 0)
        mtTSk f_tsk 0)
      (48 * b + 78) ts := by
  let s1 := setWorkTape ts mtUB f_ub 0
  let s2 := setWorkTape s1 mtU4B f_u4b 0
  let s3 := setWorkTape s2 mtTR f_tr 0
  let s4 := setWorkTape s3 mtT2R f_t2r 0
  let s5 := setWorkTape s4 mtT4R f_t4r 0
  let s6 := setWorkTape s5 mtTSk f_tsk 0
  have heq : s6 =
      setWorkTape
        (setWorkTape
          (setWorkTape
            (setWorkTape
              (setWorkTape
                (setWorkTape ts mtTSk f_tsk 0)
                mtT4R f_t4r 0)
              mtT2R f_t2r 0)
            mtTR f_tr 0)
          mtU4B f_u4b 0)
        mtUB f_ub 0 := by
    dsimp only [s6, s5, s4, s3, s2, s1]
    rw [setWorkTape_comm (by decide : mtUB ≠ mtU4B),
      setWorkTape_comm (by decide : mtUB ≠ mtTR),
      setWorkTape_comm (by decide : mtUB ≠ mtT2R),
      setWorkTape_comm (by decide : mtUB ≠ mtT4R),
      setWorkTape_comm (by decide : mtUB ≠ mtTSk),
      setWorkTape_comm (by decide : mtU4B ≠ mtTR),
      setWorkTape_comm (by decide : mtU4B ≠ mtT2R),
      setWorkTape_comm (by decide : mtU4B ≠ mtT4R),
      setWorkTape_comm (by decide : mtU4B ≠ mtTSk),
      setWorkTape_comm (by decide : mtTR ≠ mtT2R),
      setWorkTape_comm (by decide : mtTR ≠ mtT4R),
      setWorkTape_comm (by decide : mtTR ≠ mtTSk),
      setWorkTape_comm (by decide : mtT2R ≠ mtT4R),
      setWorkTape_comm (by decide : mtT2R ≠ mtTSk),
      setWorkTape_comm (by decide : mtT4R ≠ mtTSk)]
  let r1 := setWorkTape ts mtTSk f_tsk 0
  let r2 := setWorkTape r1 mtT4R f_t4r 0
  let r3 := setWorkTape r2 mtT2R f_t2r 0
  let r4 := setWorkTape r3 mtTR f_tr 0
  let r5 := setWorkTape r4 mtU4B f_u4b 0
  have ha1 := haltsWith_clearUnary mtUB inp t₀ b r5 f_ub hf_ub
    (by dsimp only [r5, r4, r3, r2, r1]
        repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hUB_b)
    (by dsimp only [r5, r4, r3, r2, r1]
        repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hUB_h)
  rcases ha1 with ⟨t1, ht1, ha1⟩
  have ha2 := haltsWith_clearUnary mtU4B inp (t₀ + t1) (4 * b) r4 f_u4b hf_u4b
    (by dsimp only [r4, r3, r2, r1]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hU4B_b)
    (by dsimp only [r4, r3, r2, r1]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hU4B_h)
  rcases ha2 with ⟨t2, ht2, ha2⟩
  have ha3 := haltsWith_clearBin mtTR inp (t₀ + t1 + t2) wR (b + 2) r3 f_tr hf_tr
    (by dsimp only [r3, r2, r1]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hTR_b)
    (by dsimp only [r3, r2, r1]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hTR_h)
  rcases ha3 with ⟨t3, ht3, ha3⟩
  have ha4 := haltsWith_clearBin mtT2R inp (t₀ + t1 + t2 + t3) (wR + 1) (2 * (b + 2)) r2 f_t2r
    hf_t2r
    (by dsimp only [r2, r1]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hT2R_b)
    (by dsimp only [r2, r1]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hT2R_h)
  rcases ha4 with ⟨t4, ht4, ha4⟩
  have ha5 := haltsWith_clearBin mtT4R inp (t₀ + t1 + t2 + t3 + t4) (wR + 2) (4 * (b + 2))
    r1 f_t4r hf_t4r
    (by dsimp only [r1]; rw [workTapes_setWorkTape_ne (by decide)]; exact hT4R_b)
    (by dsimp only [r1]; rw [workHeads_setWorkTape_ne (by decide)]; exact hT4R_h)
  rcases ha5 with ⟨t5, ht5, ha5⟩
  have ha6 := haltsWith_clearBin mtTSk inp (t₀ + t1 + t2 + t3 + t4 + t5) (4 * b)
    (binChunk W (4 * b) k) ts f_tsk hf_tsk hTSk_b hTSk_h
  rcases ha6 with ⟨t6, ht6, ha6⟩
  refine ⟨t1 + (t2 + (t3 + (t4 + (t5 + t6)))), by omega, ?_⟩
  change mulTileTeardown.HaltsAt inp t₀ s6 (t1 + (t2 + (t3 + (t4 + (t5 + t6))))) ts
  rw [heq]
  unfold mulTileTeardown
  exact haltsAt_seq ha1 (haltsAt_seq ha2 (haltsAt_seq ha3
    (haltsAt_seq ha4 (haltsAt_seq ha5 (by simpa [Nat.add_assoc] using ha6)))))

/-! ### Top-Level Tile Checker (`mulTileCheck`) -/

/-- Decide `MulTilePred M x y z W k P i` on the `mtK = 25` tape layout, leaving `mtOutF 0 = .blank`
iff `MulTilePred M x y z W k P i` holds and restoring all other tapes. Runs in
`25 * wx + 25 * wy + 25 * wz + 125 * wW + 100 * wP + 160 * wk + 110 * wi + 2200 * M + 4500`
(`O(W_max + M + 1)`) steps. -/
@[expose] def mulTileCheck : TMBlock mtK :=
  seq mulTileSetup
    (seq mulTileCheck0
      (seq mulTileCheckCarry
        (seq mulTileCheckTile mulTileTeardown)))

theorem haltsWith_mulTileCheck (inp : ℕ → RATMSym)
    (t₀ M wx wy wz wW wk wP wi x y z W k P i : ℕ) (ts : RATMTapes mtK)
    (hXT : IsBinTape (ts.workTapes mtXT) wx x) (hXThd : ts.workHeads mtXT = 0)
    (hYT : IsBinTape (ts.workTapes mtYT) wy y) (hYThd : ts.workHeads mtYT = 0)
    (hZT : IsBinTape (ts.workTapes mtZT) wz z) (hZThd : ts.workHeads mtZT = 0)
    (hWT : IsBinTape (ts.workTapes mtWT) wW W) (hWThd : ts.workHeads mtWT = 0)
    (hKT : IsBinTape (ts.workTapes mtKT) wk k) (hKThd : ts.workHeads mtKT = 0)
    (hPT : IsBinTape (ts.workTapes mtPT) wP P) (hPThd : ts.workHeads mtPT = 0)
    (hIT : IsBinTape (ts.workTapes mtIT) wi i) (hIThd : ts.workHeads mtIT = 0)
    (hUM : IsUnaryTape (ts.workTapes mtUM) M) (hUMhd : ts.workHeads mtUM = 0)
    (hUB_b : IsBlankTape (ts.workTapes mtUB)) (hUB_h : ts.workHeads mtUB = 0)
    (hU4B_b : IsBlankTape (ts.workTapes mtU4B)) (hU4B_h : ts.workHeads mtU4B = 0)
    (hTR_b : IsBlankTape (ts.workTapes mtTR)) (hTR_h : ts.workHeads mtTR = 0)
    (hT2R_b : IsBlankTape (ts.workTapes mtT2R)) (hT2R_h : ts.workHeads mtT2R = 0)
    (hT4R_b : IsBlankTape (ts.workTapes mtT4R)) (hT4R_h : ts.workHeads mtT4R = 0)
    (hTSk_b : IsBlankTape (ts.workTapes mtTSk)) (hTSk_h : ts.workHeads mtTSk = 0)
    (hout : IsBlankTape (ts.workTapes mtOutF)) (hohd : ts.workHeads mtOutF = 0)
    (hscr : TileScratchBlank ts) :
    ∃ (f_out' : ℤ → RATMSym) (ok : Bool),
      (ok = true ↔ MulTilePred M x y z W k P i) ∧ IsFlagTape f_out' ok ∧
      mulTileCheck.HaltsWith inp t₀ ts
        (25 * wx + 25 * wy + 25 * wz + 125 * wW + 100 * wP + 160 * wk + 110 * wi +
          2200 * M + 4500)
        (setWorkTape ts mtOutF f_out' 0) := by
  let b := max 1 (Nat.sqrt M)
  have hb_pos : 1 ≤ b := le_max_left _ _
  have hb_le : b ≤ M + 1 := by
    dsimp only [b]
    rcases max_cases 1 (Nat.sqrt M) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; omega
    · rw [h]; exact le_trans (Nat.sqrt_le_self M) (by omega)
  have h1 := haltsWith_mulTileSetup inp t₀ M wW wk W k ts
    hUM hUMhd hWT hWThd hKT hKThd
    hUB_b hUB_h hU4B_b hU4B_h hTR_b hTR_h hT2R_b hT2R_h hT4R_b hT4R_h hTSk_b hTSk_h hscr
  rcases h1 with ⟨f_ub, f_u4b, f_tr, wR, f_t2r, f_t4r, f_tsk,
    hf_ub, hf_u4b, hwR, hf_tr, hf_t2r, hf_t4r, hf_tsk, s1, hs1, ha1⟩
  let st1 := setWorkTape (setWorkTape (setWorkTape (setWorkTape (setWorkTape
    (setWorkTape ts mtUB f_ub 0) mtU4B f_u4b 0) mtTR f_tr 0) mtT2R f_t2r 0)
    mtT4R f_t4r 0) mtTSk f_tsk 0
  have hscr1 : TileScratchBlank st1 :=
    tileScratchBlank_setWorkTape (tileScratchBlank_setWorkTape (tileScratchBlank_setWorkTape
      (tileScratchBlank_setWorkTape (tileScratchBlank_setWorkTape (tileScratchBlank_setWorkTape
        hscr (by decide) f_ub 0) (by decide) f_u4b 0) (by decide) f_tr 0)
        (by decide) f_t2r 0) (by decide) f_t4r 0) (by decide) f_tsk 0
  have h2 := haltsWith_mulTileCheck0 (Sk := binChunk W (4 * b) k)
    inp (t₀ + s1) wW wP W P b wR hb_pos hwR st1
    (by dsimp only [st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hWT)
    (by dsimp only [st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hWThd)
    (by dsimp only [st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hPT)
    (by dsimp only [st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hPThd)
    (by dsimp only [st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]
        rw [workTapes_setWorkTape_self]; exact hf_u4b)
    (by dsimp only [st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]
        rw [workHeads_setWorkTape_self])
    (by dsimp only [st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]
        rw [workTapes_setWorkTape_self]; exact hf_tr)
    (by dsimp only [st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]
        rw [workHeads_setWorkTape_self])
    (by dsimp only [st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]
        rw [workTapes_setWorkTape_self]; exact hf_t2r)
    (by dsimp only [st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]
        rw [workHeads_setWorkTape_self])
    (by dsimp only [st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]
        rw [workTapes_setWorkTape_self]; exact hf_t4r)
    (by dsimp only [st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]
        rw [workHeads_setWorkTape_self])
    (by dsimp only [st1]; rw [workTapes_setWorkTape_self]; exact hf_tsk)
    (by dsimp only [st1]; rw [workHeads_setWorkTape_self])
    (by dsimp only [st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hout)
    (by dsimp only [st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hohd)
    hscr1
  rcases h2 with ⟨f_out2, hf_out2, s2, hs2, ha2⟩
  let st2 := setWorkTape st1 mtOutF f_out2 0
  have hscr2 : TileScratchBlank st2 := tileScratchBlank_setWorkTape hscr1 (by decide) f_out2 0
  have h3 := haltsWith_mulTileCheckCarry inp (t₀ + s1 + s2) wW wz wk W z k b wR
    (binChunk W (4 * b) k) hb_pos hwR _ st2
    (by dsimp only [st2, st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hWT)
    (by dsimp only [st2, st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hWThd)
    (by dsimp only [st2, st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hZT)
    (by dsimp only [st2, st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hZThd)
    (by dsimp only [st2, st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hKT)
    (by dsimp only [st2, st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hKThd)
    (by dsimp only [st2, st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]
        rw [workTapes_setWorkTape_self]; exact hf_ub)
    (by dsimp only [st2, st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]
        rw [workHeads_setWorkTape_self])
    (by dsimp only [st2, st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]
        rw [workTapes_setWorkTape_self]; exact hf_u4b)
    (by dsimp only [st2, st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]
        rw [workHeads_setWorkTape_self])
    (by dsimp only [st2, st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]
        rw [workTapes_setWorkTape_self]; exact hf_tr)
    (by dsimp only [st2, st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]
        rw [workHeads_setWorkTape_self])
    (by dsimp only [st2, st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]
        rw [workTapes_setWorkTape_self]; exact hf_t2r)
    (by dsimp only [st2, st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]
        rw [workHeads_setWorkTape_self])
    (by dsimp only [st2, st1]; rw [workTapes_setWorkTape_ne (by decide)]
        rw [workTapes_setWorkTape_self]; exact hf_tsk)
    (by dsimp only [st2, st1]; rw [workHeads_setWorkTape_ne (by decide)]
        rw [workHeads_setWorkTape_self])
    (by dsimp only [st2]; rw [workTapes_setWorkTape_self]; exact hf_out2)
    (by dsimp only [st2]; rw [workHeads_setWorkTape_self])
    hscr2
  rcases h3 with ⟨f_out3, hf_out3, s3, hs3, ha3⟩
  rw [setWorkTape_overwrite] at ha3
  let st3 := setWorkTape st1 mtOutF f_out3 0
  have hscr3 : TileScratchBlank st3 := tileScratchBlank_setWorkTape hscr1 (by decide) f_out3 0
  have h4 := haltsWith_mulTileCheckTile inp (t₀ + s1 + s2 + s3) M wx wy wP wk wi x y P k i b wR
    rfl hwR _ st3
    (by dsimp only [st3, st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hXT)
    (by dsimp only [st3, st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hXThd)
    (by dsimp only [st3, st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hYT)
    (by dsimp only [st3, st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hYThd)
    (by dsimp only [st3, st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hPT)
    (by dsimp only [st3, st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hPThd)
    (by dsimp only [st3, st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hKT)
    (by dsimp only [st3, st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hKThd)
    (by dsimp only [st3, st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hIT)
    (by dsimp only [st3, st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hIThd)
    (by dsimp only [st3, st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]
        rw [workTapes_setWorkTape_self]; exact hf_ub)
    (by dsimp only [st3, st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]
        rw [workHeads_setWorkTape_self])
    (by dsimp only [st3, st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]
        rw [workTapes_setWorkTape_self]; exact hf_u4b)
    (by dsimp only [st3, st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]
        rw [workHeads_setWorkTape_self])
    (by dsimp only [st3, st1]; repeat rw [workTapes_setWorkTape_ne (by decide)]
        rw [workTapes_setWorkTape_self]; exact hf_tr)
    (by dsimp only [st3, st1]; repeat rw [workHeads_setWorkTape_ne (by decide)]
        rw [workHeads_setWorkTape_self])
    (by dsimp only [st3]; rw [workTapes_setWorkTape_self]; exact hf_out3)
    (by dsimp only [st3]; rw [workHeads_setWorkTape_self])
    hscr3
  rcases h4 with ⟨f_out4, hf_out4, s4, hs4, ha4⟩
  rw [setWorkTape_overwrite] at ha4
  let st_final := setWorkTape ts mtOutF f_out4 0
  have hcomm : setWorkTape st1 mtOutF f_out4 0 =
      setWorkTape (setWorkTape (setWorkTape (setWorkTape (setWorkTape
        (setWorkTape st_final mtUB f_ub 0) mtU4B f_u4b 0) mtTR f_tr 0) mtT2R f_t2r 0)
        mtT4R f_t4r 0) mtTSk f_tsk 0 := by
    dsimp only [st_final, st1]
    rw [setWorkTape_comm (by decide : mtTSk ≠ mtOutF),
      setWorkTape_comm (by decide : mtT4R ≠ mtOutF),
      setWorkTape_comm (by decide : mtT2R ≠ mtOutF),
      setWorkTape_comm (by decide : mtTR ≠ mtOutF),
      setWorkTape_comm (by decide : mtU4B ≠ mtOutF),
      setWorkTape_comm (by decide : mtUB ≠ mtOutF)]
  rw [hcomm] at ha4
  have h5 := haltsWith_mulTileTeardown inp (t₀ + s1 + s2 + s3 + s4) b wR W k hwR
    st_final f_ub f_u4b f_tr f_t2r f_t4r f_tsk
    hf_ub hf_u4b hf_tr hf_t2r hf_t4r hf_tsk
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hUB_b)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hUB_h)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hU4B_b)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hU4B_h)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hTR_b)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hTR_h)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hT2R_b)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hT2R_h)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hT4R_b)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hT4R_h)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hTSk_b)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hTSk_h)
  rcases h5 with ⟨s5, hs5, ha5⟩
  have hpred_iff :
      (((((decide (binChunk W (4 * b) (2 * (b + 2)) = 0) &&
          decide (binChunk W (4 * b) (4 * (b + 2)) = 0)) &&
          decide (binChunk P (4 * b) 0 = 0)) &&
          decide (binChunk P (4 * b) (b + 2) = binChunk W (4 * b) k)) &&
        decide (binChunk W (4 * b) (2 * (b + 2) + k) + binChunk W (4 * b) k =
          (if k < b + 2 then binChunk z b k else 0) +
            binChunk W (4 * b) (2 * (b + 2) + k + 1) * 2 ^ b)) &&
        decide (binChunk P (4 * b) (i + 1) = binChunk P (4 * b) i +
          (if i ≤ k ∧ k - i < b + 2 then binChunk x b i * binChunk y b (k - i) else 0)) = true) ↔
        MulTilePred M x y z W k P i := by
    dsimp only [MulTilePred, b]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    tauto
  have htot : s1 + (s2 + (s3 + (s4 + s5))) ≤
      25 * wx + 25 * wy + 25 * wz + 125 * wW + 100 * wP + 160 * wk + 110 * wi +
        2200 * M + 4500 := by
    omega
  refine ⟨f_out4, _, hpred_iff, hf_out4, s1 + (s2 + (s3 + (s4 + s5))), htot, ?_⟩
  unfold mulTileCheck
  exact haltsAt_seq ha1 (haltsAt_seq ha2 (haltsAt_seq ha3
    (haltsAt_seq ha4 (by simpa [Nat.add_assoc] using ha5))))

end TMBlock

end Papers.lipics_mfcs_2024_10
