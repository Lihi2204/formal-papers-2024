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

public import «Papers».lipics_mfcs_2024_10.DlogtimeChunk

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tile-Multiplication Leaf Checker (`DlogtimeTileMul`)

Implements and verifies `mulTileCheck`, a deterministic `O(W_max + M + 1)`-time `TMBlock 25`
deciding the 6 arithmetic equations of `MulTilePred M x y z W k P i`:
1. `c₀ = 0` and `c_{2r} = 0` (`binChunk W (4 * b) (2 * r)` and `binChunk W (4 * b) (4 * r)`),
2. `c_k + S_k = z_k + c_{k+1} * 2^b` (`zk = if k < r then binChunk z b k else 0`),
3. `P₀ = 0` and `P_r = S_k` (`binChunk P (4 * b) 0` and `binChunk P (4 * b) r`),
4. `P_{i+1} = P_i + term` (`term = if i ≤ k ∧ k - i < r then x_i * y_{k-i} else 0`).

Because `b = max 1 (Nat.sqrt M)` satisfies `b ^ 2 ≤ max 1 M ≤ M + 1`, the small chunk
multiplication `x_i * y_{k-i}` runs in `O(b ^ 2 + 1) = O(M + 1)` steps, and every chunk
extraction from `W, P, x, y, z` runs in `O(W_max + M + 1)` amortized steps. Also exports
work-tape register commutation lemmas `setWorkTape_swap_unchanged` and `setWorkTape_swap_blank`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

namespace TMBlock

/-! ### Work-Tape Layout (`mtK = 25`) and State-Collapsing Helpers -/

/-- Number of work tapes used by `mulTileCheck` (shared by `DlogtimeLeafTM`). -/
abbrev mtK : ℕ := 25

/-- Register indices on `Fin mtK`: inputs `0..7`, derived constants `8..13`, scratch `14..24`. -/
abbrev mtXT : Fin mtK := 0
/-- Input work tape `y` (`1`). -/
abbrev mtYT : Fin mtK := 1
/-- Input work tape `z` (`2`). -/
abbrev mtZT : Fin mtK := 2
/-- Input work tape `w` (`3`). -/
abbrev mtWT : Fin mtK := 3
/-- Input work tape `k` (`4`). -/
abbrev mtKT : Fin mtK := 4
/-- Input work tape `p` (`5`). -/
abbrev mtPT : Fin mtK := 5
/-- Input work tape `i` (`6`). -/
abbrev mtIT : Fin mtK := 6
/-- Input unary tape `m` (`7`). -/
abbrev mtUM : Fin mtK := 7
/-- Derived unary tape `B` (`8`). -/
abbrev mtUB : Fin mtK := 8
/-- Derived unary tape `4 * B` (`9`). -/
abbrev mtU4B : Fin mtK := 9
/-- Derived unary tile radius `R` (`10`). -/
abbrev mtTR : Fin mtK := 10
/-- Derived unary `2 * R` (`11`). -/
abbrev mtT2R : Fin mtK := 11
/-- Derived unary `4 * R` (`12`). -/
abbrev mtT4R : Fin mtK := 12
/-- Derived unary tile skip offset `S_k` (`13`). -/
abbrev mtTSk : Fin mtK := 13
/-- Scratch work tape `A` (`14`). -/
abbrev mtSA : Fin mtK := 14
/-- Scratch work tape `B` (`15`). -/
abbrev mtSB : Fin mtK := 15
/-- Scratch work tape `C` (`16`). -/
abbrev mtSC : Fin mtK := 16
/-- Scratch work tape `D` (`17`). -/
abbrev mtSD : Fin mtK := 17
/-- Scratch work tape `E` (`18`). -/
abbrev mtSE : Fin mtK := 18
/-- Scratch work tape `F` (`19`). -/
abbrev mtSF : Fin mtK := 19
/-- Scratch work tape `G` (`20`). -/
abbrev mtSG : Fin mtK := 20
/-- Scratch carry work tape (`21`). -/
abbrev mtSCarry : Fin mtK := 21
/-- Validity flag tape (`22`). -/
abbrev mtOkF : Fin mtK := 22
/-- Comparison flag tape (`23`). -/
abbrev mtCmpF : Fin mtK := 23
/-- Output acceptance flag tape (`24`). -/
abbrev mtOutF : Fin mtK := 24

/-- Single-cell boolean flag tape: all cells `z ≠ 0` are `.blank`, and cell `0` is `.blank` iff
`ok = true` (otherwise `.one`). -/
@[expose] def IsFlagTape (f : ℤ → RATMSym) (ok : Bool) : Prop :=
  (∀ z : ℤ, z ≠ 0 → f z = .blank) ∧
  (f 0 = .blank ↔ ok = true) ∧
  (f 0 = .blank ∨ f 0 = .one)

theorem isFlagTape_blank_true {f : ℤ → RATMSym} (hf : IsBlankTape f) : IsFlagTape f true :=
  ⟨fun z _ ↦ hf z, ⟨fun _ ↦ rfl, fun _ ↦ hf 0⟩, Or.inl (hf 0)⟩

theorem setWorkTape_comm {k : ℕ} {i j : Fin k} (hij : i ≠ j) (ts : RATMTapes k)
    (ti : ℤ → RATMSym) (hi : ℤ) (tj : ℤ → RATMSym) (hj : ℤ) :
    setWorkTape (setWorkTape ts i ti hi) j tj hj =
      setWorkTape (setWorkTape ts j tj hj) i ti hi := by
  rcases ts with ⟨wt, wh, it, ih⟩
  refine RATMTapes.ext ?_ ?_ rfl rfl
  · funext l z
    by_cases hli : l = i
    · subst hli; simp [setWorkTape, hij]
    · by_cases hlj : l = j
      · subst hlj; simp [setWorkTape, hij.symm]
      · simp [setWorkTape, hli, hlj]
  · funext l
    by_cases hli : l = i
    · subst hli; simp [setWorkTape, hij]
    · by_cases hlj : l = j
      · subst hlj; simp [setWorkTape, hij.symm]
      · simp [setWorkTape, hli, hlj]

theorem setWorkTape_overwrite {k : ℕ} (ts : RATMTapes k) (i : Fin k)
    (t₁ : ℤ → RATMSym) (h₁ : ℤ) (t₂ : ℤ → RATMSym) (h₂ : ℤ) :
    setWorkTape (setWorkTape ts i t₁ h₁) i t₂ h₂ = setWorkTape ts i t₂ h₂ := by
  rcases ts with ⟨wt, wh, it, ih⟩
  refine RATMTapes.ext ?_ ?_ rfl rfl
  · funext l z; by_cases hl : l = i <;> simp [setWorkTape, hl]
  · funext l; by_cases hl : l = i <;> simp [setWorkTape, hl]

theorem setWorkTape_blank_eq {k : ℕ} (ts : RATMTapes k) (i : Fin k) (f : ℤ → RATMSym)
    (hf : IsBlankTape f) (hb : IsBlankTape (ts.workTapes i)) (hh : ts.workHeads i = 0) :
    setWorkTape ts i f 0 = ts :=
  setWorkTape_self ts i f (isBlankTape_eq hf hb) 0 hh.symm

theorem setWorkTape_unchanged {k : ℕ} (ts : RATMTapes k) (i : Fin k) (hh : ts.workHeads i = 0) :
    setWorkTape ts i (ts.workTapes i) 0 = ts :=
  setWorkTape_self ts i (ts.workTapes i) rfl 0 hh.symm

theorem setWorkTape_swap_unchanged {k : ℕ} {i j : Fin k} (hne : i ≠ j)
    (ts : RATMTapes k) (f : ℤ → RATMSym) (h : ℤ) (hh : ts.workHeads j = 0) :
    setWorkTape (setWorkTape ts i f h) j (ts.workTapes j) 0 = setWorkTape ts i f h := by
  rw [setWorkTape_comm hne, setWorkTape_unchanged ts j hh]

theorem setWorkTape_swap_blank {k : ℕ} {i j : Fin k} (hne : i ≠ j)
    (ts : RATMTapes k) (ti : ℤ → RATMSym) (hi : ℤ) (tj : ℤ → RATMSym)
    (htj : IsBlankTape tj) (hb : IsBlankTape (ts.workTapes j)) (hh : ts.workHeads j = 0) :
    setWorkTape (setWorkTape ts i ti hi) j tj 0 = setWorkTape ts i ti hi := by
  rw [setWorkTape_comm hne, setWorkTape_blank_eq ts j tj htj hb hh]

private theorem haltsWith_workUnarySqrtMax1' {k : ℕ} {u b : Fin k} (hne : u ≠ b)
    (inp : ℕ → RATMSym) (t₀ L : ℕ) (ts : RATMTapes k)
    (hu : IsUnaryTape (ts.workTapes u) L) (huhd : ts.workHeads u = 0)
    (hbblank : IsBlankTape (ts.workTapes b)) (hbhd : ts.workHeads b = 0) :
    ∃ f_b, IsUnaryTape f_b (max 1 (Nat.sqrt L)) ∧
      (workUnarySqrtMax1 u b).HaltsWith inp t₀ ts (29 * L + 22) (setWorkTape ts b f_b 0) := by
  obtain ⟨f_b, hfb, s, hs, ha⟩ :=
    haltsWith_workUnarySqrtMax1 hne inp t₀ L ts hu huhd hbblank hbhd
  rw [setWorkTape_swap_unchanged hne.symm ts f_b 0 huhd] at ha
  exact ⟨f_b, hfb, s, hs, ha⟩

private theorem haltsWith_appendUnaryFromWork' {k : ℕ} {src dst : Fin k} (hne : src ≠ dst)
    (inp : ℕ → RATMSym) (t₀ m w : ℕ) (ts : RATMTapes k)
    (hsrc : IsUnaryTape (ts.workTapes src) w) (hshd : ts.workHeads src = 0)
    (hun : IsUnaryTape (ts.workTapes dst) m) (hdhd : ts.workHeads dst = 0) :
    ∃ f_d, IsUnaryTape f_d (m + w) ∧
      (appendUnaryFromWork src dst).HaltsWith inp t₀ ts (4 * m + 6 * w + 10)
        (setWorkTape ts dst f_d 0) := by
  obtain ⟨f_d, hfd, s, hs, ha⟩ := haltsWith_appendUnaryFromWork hne inp t₀ m w ts
    (fun j hj ↦ by rw [hsrc.1 j hj]; decide)
    (hsrc.2 (-1) (Or.inl (by omega)))
    (hsrc.2 w (Or.inr le_rfl))
    hshd hun hdhd
  rw [setWorkTape_swap_unchanged hne.symm ts f_d 0 hshd] at ha
  exact ⟨f_d, hfd, s, hs, ha⟩

private theorem haltsWith_workUnaryToBin' {k : ℕ} {uTape binTape : Fin k} (hne : uTape ≠ binTape)
    (inp : ℕ → RATMSym) (t₀ L : ℕ) (ts : RATMTapes k)
    (hu : IsUnaryTape (ts.workTapes uTape) L) (huhd : ts.workHeads uTape = 0)
    (hb : IsBlankTape (ts.workTapes binTape)) (hbhd : ts.workHeads binTape = 0) :
    ∃ w_b f_b, w_b ≤ L ∧ IsBinTape f_b w_b L ∧
      (workUnaryToBin uTape binTape).HaltsWith inp t₀ ts (19 * L + 10)
        (setWorkTape ts binTape f_b 0) := by
  obtain ⟨w_b, f_b, hwb, hfb, s, hs, ha⟩ :=
    haltsWith_workUnaryToBin hne inp t₀ L ts hu huhd hb hbhd
  rw [setWorkTape_swap_unchanged hne.symm ts f_b 0 huhd] at ha
  exact ⟨w_b, f_b, hwb, hfb, s, hs, ha⟩

theorem haltsWith_copyWork' {k : ℕ} {src dst : Fin k} (hne : src ≠ dst)
    (inp : ℕ → RATMSym) (t₀ w x : ℕ) (ts : RATMTapes k)
    (hsrc : IsBinTape (ts.workTapes src) w x) (hshd : ts.workHeads src = 0)
    (hdblank : IsBlankTape (ts.workTapes dst)) (hdhd : ts.workHeads dst = 0) :
    ∃ f_d, IsBinTape f_d w x ∧
      (copyWork src dst).HaltsWith inp t₀ ts (6 * w + 10) (setWorkTape ts dst f_d 0) := by
  obtain ⟨f_d, hfd, _, s, hs, ha⟩ := haltsWith_copyWork hne inp t₀ w x ts hsrc hshd hdblank hdhd
  rw [setWorkTape_swap_unchanged hne.symm ts f_d 0 hshd] at ha
  exact ⟨f_d, hfd, s, hs, ha⟩

private theorem haltsWith_workBinDouble' {k : ℕ} {src dst : Fin k} (hne : src ≠ dst)
    (inp : ℕ → RATMSym) (t₀ w_s x : ℕ) (ts : RATMTapes k)
    (hsrc : IsBinTape (ts.workTapes src) w_s x) (hshd : ts.workHeads src = 0)
    (hdblank : IsBlankTape (ts.workTapes dst)) (hdhd : ts.workHeads dst = 0) :
    ∃ f_d, IsBinTape f_d (w_s + 1) (2 * x) ∧
      (workBinDouble src dst).HaltsWith inp t₀ ts (6 * w_s + 12) (setWorkTape ts dst f_d 0) := by
  obtain ⟨f_d, hfd, s, hs, ha⟩ := haltsWith_workBinDouble hne inp t₀ w_s x ts hsrc hshd hdblank hdhd
  rw [setWorkTape_swap_unchanged hne.symm ts f_d 0 hshd] at ha
  exact ⟨f_d, hfd, s, hs, ha⟩

private theorem haltsWith_workBinAdd' {k : ℕ} {a b dst carry : Fin k}
    (hab : a ≠ b) (had : a ≠ dst) (hac : a ≠ carry)
    (hbd : b ≠ dst) (hbc : b ≠ carry) (hdc : dst ≠ carry)
    (inp : ℕ → RATMSym) (t₀ wa wb x y : ℕ) (ts : RATMTapes k)
    (ha : IsBinTape (ts.workTapes a) wa x) (hahd : ts.workHeads a = 0)
    (hb : IsBinTape (ts.workTapes b) wb y) (hbhd : ts.workHeads b = 0)
    (hdblank : IsBlankTape (ts.workTapes dst)) (hdhd : ts.workHeads dst = 0)
    (hcblank : IsBlankTape (ts.workTapes carry)) (hchd : ts.workHeads carry = 0) :
    ∃ f_d, IsBinTape f_d (max wa wb + 1) (x + y) ∧
      (workBinAdd a b dst carry).HaltsWith inp t₀ ts (11 * max wa wb + 2 * wa + 2 * wb + 21)
        (setWorkTape ts dst f_d 0) := by
  obtain ⟨f_d, f_c, hfd, hfc, s, hs, h⟩ :=
    haltsWith_workBinAdd hab had hac hbd hbc hdc inp t₀ wa wb x y ts
      ha hahd hb hbhd hdblank hdhd hcblank hchd
  rw [setWorkTape_blank_eq ts carry f_c hfc hcblank hchd,
    setWorkTape_swap_unchanged hbd.symm ts f_d 0 hbhd,
    setWorkTape_swap_unchanged had.symm ts f_d 0 hahd] at h
  exact ⟨f_d, hfd, s, hs, h⟩

theorem haltsWith_extractBinChunk_clear {k : ℕ} {src mCtr okFlag u dst : Fin k}
    (hsm : src ≠ mCtr) (hsf : src ≠ okFlag) (hsu : src ≠ u) (hsd : src ≠ dst)
    (hmf : mCtr ≠ okFlag) (hmu : mCtr ≠ u) (hmd : mCtr ≠ dst)
    (hfu : okFlag ≠ u) (hfd : okFlag ≠ dst) (hud : u ≠ dst)
    (inp : ℕ → RATMSym) (t₀ W_val val wm m w : ℕ) (hw_pos : 1 ≤ w)
    (base : RATMTapes k) (f_m : ℤ → RATMSym)
    (hsrc : IsBinTape (base.workTapes src) W_val val) (hshd : base.workHeads src = 0)
    (hm_base : IsBlankTape (base.workTapes mCtr)) (hmhd_base : base.workHeads mCtr = 0)
    (hm : IsBinTape f_m wm m)
    (hfblank : IsBlankTape (base.workTapes okFlag)) (hfhd : base.workHeads okFlag = 0)
    (hu : IsUnaryTape (base.workTapes u) w) (huhd : base.workHeads u = 0)
    (hdblank : IsBlankTape (base.workTapes dst)) (hdhd : base.workHeads dst = 0) :
    ∃ f_d, IsBinTape f_d w (binChunk val w m) ∧
      (extractBinChunk src mCtr okFlag u dst).HaltsWith inp t₀ (setWorkTape base mCtr f_m 0)
        (25 * W_val + 22 * w + 18 * wm + 42)
        (setWorkTape base dst f_d 0) := by
  let ts := setWorkTape base mCtr f_m 0
  obtain ⟨f_d, f_m_clr, hfd, hfmc, s, hs, ha⟩ :=
    haltsWith_extractBinChunk hsm hsf hsu hsd hmf hmu hmd hfu hfd hud inp t₀
      W_val val wm m w hw_pos ts
      (by simpa [ts, hsm] using hsrc) (by simpa [ts, hsm] using hshd)
      (by simpa [ts] using hm) (by simp [ts])
      (by simpa [ts, hmf.symm] using hfblank) (by simpa [ts, hmf.symm] using hfhd)
      (by simpa [ts, hmu.symm] using hu) (by simpa [ts, hmu.symm] using huhd)
      (by simpa [ts, hmd.symm] using hdblank) (by simpa [ts, hmd.symm] using hdhd)
  have hst : setWorkTape (setWorkTape ts mCtr f_m_clr 0) dst f_d 0 =
      setWorkTape base dst f_d 0 := by
    dsimp only [ts]
    rw [setWorkTape_overwrite, setWorkTape_blank_eq base mCtr f_m_clr hfmc hm_base hmhd_base]
  rw [hst] at ha
  exact ⟨f_d, hfd, s, hs, ha⟩

theorem haltsWith_clearBin {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym) (t₀ w x : ℕ)
    (base : RATMTapes k) (f : ℤ → RATMSym)
    (hf : IsBinTape f w x) (hbase : IsBlankTape (base.workTapes i))
    (hhd : base.workHeads i = 0) :
    (clearWork i).HaltsWith inp t₀ (setWorkTape base i f 0) (4 * w + 5) base := by
  obtain ⟨f', hf', s, hs, ha⟩ := haltsWith_clearWork i inp t₀ w (setWorkTape base i f 0)
    (fun j hj ↦ by
      simp only [workTapes_setWorkTape_self]
      rcases hf.1 j hj with h0 | h1
      · simp [h0]
      · simp [h1])
    (fun z hz ↦ by simp [hf.2.1 z hz])
    (by simp)
  rw [setWorkTape_overwrite, setWorkTape_blank_eq base i f' hf' hbase hhd] at ha
  exact ⟨s, hs, ha⟩

theorem haltsAt_workWrite' {k : ℕ} (i : Fin k) (sym : RATMSym) (mv : TapeMove)
    (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes k) :
    (workWrite i sym mv).HaltsAt inp t₀ ts 1
      (setWorkTape ts i (Function.update (ts.workTapes i) (ts.workHeads i) sym)
        (ts.workHeads i + mv.delta)) := by
  have hact := haltsAt_workAct i (fun _ _ ↦ (sym, mv)) inp t₀ ts
  dsimp only [workWrite]
  convert hact using 1

theorem haltsWith_clearNonBlank {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym) (t₀ w : ℕ)
    (base : RATMTapes k) (f : ℤ → RATMSym)
    (hnon : ∀ j : ℕ, j < w → f j ≠ .blank)
    (hout : ∀ z : ℤ, z < 0 ∨ (w : ℤ) ≤ z → f z = .blank)
    (hbase : IsBlankTape (base.workTapes i)) (hhd : base.workHeads i = 0) :
    (clearWork i).HaltsWith inp t₀ (setWorkTape base i f 0) (4 * w + 5) base := by
  obtain ⟨f', hf', s, hs, ha⟩ := haltsWith_clearWork i inp t₀ w (setWorkTape base i f 0)
    (fun j hj ↦ by simp [hnon j hj])
    (fun z hz ↦ by simp [hout z hz])
    (by simp)
  rw [setWorkTape_overwrite, setWorkTape_blank_eq base i f' hf' hbase hhd] at ha
  exact ⟨s, hs, ha⟩

theorem haltsWith_clearUnary {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym) (t₀ w : ℕ)
    (base : RATMTapes k) (f : ℤ → RATMSym)
    (hf : IsUnaryTape f w) (hbase : IsBlankTape (base.workTapes i))
    (hhd : base.workHeads i = 0) :
    (clearWork i).HaltsWith inp t₀ (setWorkTape base i f 0) (4 * w + 5) base :=
  haltsWith_clearNonBlank i inp t₀ w base f
    (fun j hj ↦ by rw [hf.1 j hj]; decide) hf.2 hbase hhd

/-- Predicate summarizing that all scratch tapes `mtSA..mtCmpF` are blank at head `0`. -/
@[expose] def TileScratchBlank (ts : RATMTapes mtK) : Prop :=
  (IsBlankTape (ts.workTapes mtSA) ∧ ts.workHeads mtSA = 0) ∧
  (IsBlankTape (ts.workTapes mtSB) ∧ ts.workHeads mtSB = 0) ∧
  (IsBlankTape (ts.workTapes mtSC) ∧ ts.workHeads mtSC = 0) ∧
  (IsBlankTape (ts.workTapes mtSD) ∧ ts.workHeads mtSD = 0) ∧
  (IsBlankTape (ts.workTapes mtSE) ∧ ts.workHeads mtSE = 0) ∧
  (IsBlankTape (ts.workTapes mtSF) ∧ ts.workHeads mtSF = 0) ∧
  (IsBlankTape (ts.workTapes mtSG) ∧ ts.workHeads mtSG = 0) ∧
  (IsBlankTape (ts.workTapes mtSCarry) ∧ ts.workHeads mtSCarry = 0) ∧
  (IsBlankTape (ts.workTapes mtOkF) ∧ ts.workHeads mtOkF = 0) ∧
  (IsBlankTape (ts.workTapes mtCmpF) ∧ ts.workHeads mtCmpF = 0)

theorem TileScratchBlank.sa {ts : RATMTapes mtK} (h : TileScratchBlank ts) :
    IsBlankTape (ts.workTapes mtSA) ∧ ts.workHeads mtSA = 0 := h.1
theorem TileScratchBlank.sb {ts : RATMTapes mtK} (h : TileScratchBlank ts) :
    IsBlankTape (ts.workTapes mtSB) ∧ ts.workHeads mtSB = 0 := h.2.1
theorem TileScratchBlank.sc {ts : RATMTapes mtK} (h : TileScratchBlank ts) :
    IsBlankTape (ts.workTapes mtSC) ∧ ts.workHeads mtSC = 0 := h.2.2.1
theorem TileScratchBlank.sd {ts : RATMTapes mtK} (h : TileScratchBlank ts) :
    IsBlankTape (ts.workTapes mtSD) ∧ ts.workHeads mtSD = 0 := h.2.2.2.1
theorem TileScratchBlank.se {ts : RATMTapes mtK} (h : TileScratchBlank ts) :
    IsBlankTape (ts.workTapes mtSE) ∧ ts.workHeads mtSE = 0 := h.2.2.2.2.1
theorem TileScratchBlank.sf {ts : RATMTapes mtK} (h : TileScratchBlank ts) :
    IsBlankTape (ts.workTapes mtSF) ∧ ts.workHeads mtSF = 0 := h.2.2.2.2.2.1
theorem TileScratchBlank.sg {ts : RATMTapes mtK} (h : TileScratchBlank ts) :
    IsBlankTape (ts.workTapes mtSG) ∧ ts.workHeads mtSG = 0 := h.2.2.2.2.2.2.1
theorem TileScratchBlank.scarry {ts : RATMTapes mtK} (h : TileScratchBlank ts) :
    IsBlankTape (ts.workTapes mtSCarry) ∧ ts.workHeads mtSCarry = 0 := h.2.2.2.2.2.2.2.1
theorem TileScratchBlank.okf {ts : RATMTapes mtK} (h : TileScratchBlank ts) :
    IsBlankTape (ts.workTapes mtOkF) ∧ ts.workHeads mtOkF = 0 := h.2.2.2.2.2.2.2.2.1
theorem TileScratchBlank.cmpf {ts : RATMTapes mtK} (h : TileScratchBlank ts) :
    IsBlankTape (ts.workTapes mtCmpF) ∧ ts.workHeads mtCmpF = 0 := h.2.2.2.2.2.2.2.2.2

theorem tileScratchBlank_setWorkTape {ts : RATMTapes mtK} (hts : TileScratchBlank ts)
    {j : Fin mtK} (hj : j ∉ [mtSA, mtSB, mtSC, mtSD, mtSE, mtSF, mtSG, mtSCarry, mtOkF, mtCmpF])
    (f : ℤ → RATMSym) (hd : ℤ) :
    TileScratchBlank (setWorkTape ts j f hd) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  rcases hj with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  rcases hts with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [setWorkTape, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4,
      Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9,
      p0.1, p0.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2,
      p5.1, p5.2, p6.1, p6.2, p7.1, p7.2, p8.1, p8.2, p9.1, p9.2]

/-- Merge `flag 0 = .blank` (meaning `newOk = true`) into `outF 0` (`IsFlagTape _ prevOk`) and
reset `flag 0` back to `.blank`. Runs in `≤ 3` steps. -/
@[expose] def mergeFlag {k : ℕ} (flag outF : Fin k) : TMBlock k :=
  seq
    (ifElse (fun _ ws _ ↦ decide (ws flag ≠ .blank))
      (workWrite outF .one .stay)
      (noop k))
    (workWrite flag .blank .stay)

theorem haltsWith_mergeFlag {k : ℕ} {flag outF : Fin k} (hne : flag ≠ outF)
    (inp : ℕ → RATMSym) (t₀ : ℕ) (ts : RATMTapes k)
    (prevOk newOk : Bool)
    (hflag : ∀ z : ℤ, z ≠ 0 → ts.workTapes flag z = .blank)
    (hflag0 : ts.workTapes flag 0 = .blank ↔ newOk = true)
    (hflhd : ts.workHeads flag = 0)
    (hout : IsFlagTape (ts.workTapes outF) prevOk) (hohd : ts.workHeads outF = 0) :
    ∃ f_out' f_fl', IsFlagTape f_out' (prevOk && newOk) ∧ IsBlankTape f_fl' ∧
      (mergeFlag flag outF).HaltsWith inp t₀ ts 3
        (setWorkTape (setWorkTape ts flag f_fl' 0) outF f_out' 0) := by
  have hfl_blank : IsBlankTape (Function.update (ts.workTapes flag) 0 .blank) := by
    intro z; by_cases hz : z = 0
    · subst hz; simp
    · simp [Function.update_of_ne hz, hflag z hz]
  by_cases hc : ts.workTapes flag (ts.workHeads flag) = .blank
  · have hnew : newOk = true := hflag0.mp (by simpa [hflhd] using hc)
    have hcond : (fun (_ : RATMSym) (ws : Fin k → RATMSym) (_ : RATMSym) ↦
        decide (ws flag ≠ .blank)) (inp (readIdxAddr (t₀ + 1) ts.idxTape))
        (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead) = false := by
      simp [hc]
    have hif : (ifElse (fun _ ws _ ↦ decide (ws flag ≠ .blank))
        (workWrite outF .one .stay) (noop k)).HaltsAt inp t₀ ts 1 ts :=
      haltsAt_ifElse_false hcond (haltsAt_noop inp (t₀ + 1) ts)
    have hw : (workWrite flag .blank .stay).HaltsAt inp (t₀ + 1) ts 1
        (setWorkTape ts flag (Function.update (ts.workTapes flag) 0 .blank) 0) := by
      simpa [hflhd, TapeMove.delta] using haltsAt_workWrite' flag .blank .stay inp (t₀ + 1) ts
    refine ⟨ts.workTapes outF, Function.update (ts.workTapes flag) 0 .blank, ?_, hfl_blank,
      2, by omega, ?_⟩
    · simpa [hnew] using hout
    · rw [setWorkTape_comm hne, setWorkTape_unchanged ts outF hohd]
      unfold mergeFlag
      exact haltsAt_seq hif hw
  · have hnew : newOk = false := by
      cases hn : newOk
      · rfl
      · exact absurd (by simpa [hflhd] using hflag0.mpr hn) hc
    have hcond : (fun (_ : RATMSym) (ws : Fin k → RATMSym) (_ : RATMSym) ↦
        decide (ws flag ≠ .blank)) (inp (readIdxAddr (t₀ + 1) ts.idxTape))
        (fun i ↦ ts.workTapes i (ts.workHeads i)) (ts.idxTape ts.idxHead) = true := by
      simp [hc]
    have hw1 : (workWrite outF .one .stay).HaltsAt inp (t₀ + 1) ts 1
        (setWorkTape ts outF (Function.update (ts.workTapes outF) 0 .one) 0) := by
      simpa [hohd, TapeMove.delta] using haltsAt_workWrite' outF .one .stay inp (t₀ + 1) ts
    have hif := haltsAt_ifElse_true
      (cond := fun (_ : RATMSym) (ws : Fin k → RATMSym) (_ : RATMSym) ↦
        decide (ws flag ≠ .blank))
      (B := noop k) hcond hw1
    let ts1 := setWorkTape ts outF (Function.update (ts.workTapes outF) 0 .one) 0
    have hw2 : (workWrite flag .blank .stay).HaltsAt inp (t₀ + 2) ts1 1
        (setWorkTape ts1 flag (Function.update (ts1.workTapes flag) 0 .blank) 0) := by
      have hfl1 : ts1.workHeads flag = 0 := by simp [ts1, hne, hflhd]
      simpa [hfl1, TapeMove.delta] using haltsAt_workWrite' flag .blank .stay inp (t₀ + 2) ts1
    have hout' : IsFlagTape (Function.update (ts.workTapes outF) 0 .one) (prevOk && newOk) := by
      refine ⟨fun z hz ↦ ?_, ?_, Or.inr (by simp)⟩
      · simp [Function.update_of_ne hz, hout.1 z hz]
      · simp [hnew]
    have hts1_fl : ts1.workTapes flag = ts.workTapes flag :=
      workTapes_setWorkTape_ne hne _ _
    have hfin : setWorkTape ts1 flag (Function.update (ts1.workTapes flag) 0 .blank) 0 =
        setWorkTape (setWorkTape ts flag (Function.update (ts.workTapes flag) 0 .blank) 0)
          outF (Function.update (ts.workTapes outF) 0 .one) 0 := by
      dsimp only [ts1]
      rw [hts1_fl, setWorkTape_comm hne.symm]
    refine ⟨Function.update (ts.workTapes outF) 0 .one,
      Function.update (ts.workTapes flag) 0 .blank, hout', hfl_blank, 3, le_rfl, ?_⟩
    rw [← hfin]
    unfold mergeFlag
    exact haltsAt_seq hif hw2

theorem haltsWith_mergeFlag_out {flag outF : Fin mtK} (hne : flag ≠ outF)
    (inp : ℕ → RATMSym) (t₀ : ℕ) (base : RATMTapes mtK) (sym : RATMSym)
    (prevOk newOk : Bool)
    (hfl_b : IsBlankTape (base.workTapes flag)) (hflhd : base.workHeads flag = 0)
    (hsym : sym = .blank ↔ newOk = true)
    (hout : IsFlagTape (base.workTapes outF) prevOk) (hohd : base.workHeads outF = 0) :
    ∃ f_out', IsFlagTape f_out' (prevOk && newOk) ∧
      (mergeFlag flag outF).HaltsWith inp t₀
        (setWorkTape base flag (Function.update (base.workTapes flag) 0 sym) 0) 3
        (setWorkTape base outF f_out' 0) := by
  let ts := setWorkTape base flag (Function.update (base.workTapes flag) 0 sym) 0
  obtain ⟨f_out', f_fl', hout', hfl', s, hs, ha⟩ :=
    haltsWith_mergeFlag hne inp t₀ ts prevOk newOk
      (fun z hz ↦ by simp [ts, Function.update_of_ne hz, hfl_b z])
      (by simp [ts, Function.update_self, hsym])
      (by simp [ts])
      (by simpa [ts, hne.symm] using hout)
      (by simpa [ts, hne.symm] using hohd)
  have hst : setWorkTape (setWorkTape ts flag f_fl' 0) outF f_out' 0 =
      setWorkTape base outF f_out' 0 := by
    dsimp only [ts]
    rw [setWorkTape_overwrite, setWorkTape_blank_eq base flag f_fl' hfl' hfl_b hflhd]
  rw [hst] at ha
  exact ⟨f_out', hout', s, hs, ha⟩

/-! ### Phase 1: Building `1^b`, `1^(4*b)`, `r`, `2*r`, `4*r`, `S_k` (`mulTileSetup`) -/

/-- Build `uB = 1^b` (`b = max 1 (Nat.sqrt M)`), `u4B = 1^(4*b)`, `tR = r` (`b+2`),
`t2R = 2*r`, `t4R = 4*r`, and `tSk = binChunk W (4*b) k`. -/
@[expose] def mulTileSetup : TMBlock mtK :=
  seq (workUnarySqrtMax1 mtUM mtUB)
    (seq (appendUnaryFromWork mtUB mtU4B)
      (seq (appendUnaryFromWork mtUB mtU4B)
        (seq (appendUnaryFromWork mtUB mtU4B)
          (seq (appendUnaryFromWork mtUB mtU4B)
            (seq (workUnaryToBin mtUB mtSA)
              (seq (writeBinConst mtSB 2 2)
                (seq (workBinAdd mtSA mtSB mtTR mtSCarry)
                  (seq (clearWork mtSA)
                    (seq (clearWork mtSB)
                      (seq (workBinDouble mtTR mtT2R)
                        (seq (workBinDouble mtT2R mtT4R)
                          (seq (copyWork mtKT mtSA)
                            (extractBinChunk mtWT mtSA mtOkF mtU4B mtTSk)))))))))))))

theorem haltsWith_mulTileSetup (inp : ℕ → RATMSym) (t₀ M wW wk W k : ℕ) (ts : RATMTapes mtK)
    (hUM : IsUnaryTape (ts.workTapes mtUM) M) (hUMhd : ts.workHeads mtUM = 0)
    (hWT : IsBinTape (ts.workTapes mtWT) wW W) (hWThd : ts.workHeads mtWT = 0)
    (hKT : IsBinTape (ts.workTapes mtKT) wk k) (hKThd : ts.workHeads mtKT = 0)
    (hUB_b : IsBlankTape (ts.workTapes mtUB)) (hUB_h : ts.workHeads mtUB = 0)
    (hU4B_b : IsBlankTape (ts.workTapes mtU4B)) (hU4B_h : ts.workHeads mtU4B = 0)
    (hTR_b : IsBlankTape (ts.workTapes mtTR)) (hTR_h : ts.workHeads mtTR = 0)
    (hT2R_b : IsBlankTape (ts.workTapes mtT2R)) (hT2R_h : ts.workHeads mtT2R = 0)
    (hT4R_b : IsBlankTape (ts.workTapes mtT4R)) (hT4R_h : ts.workHeads mtT4R = 0)
    (hTSk_b : IsBlankTape (ts.workTapes mtTSk)) (hTSk_h : ts.workHeads mtTSk = 0)
    (hscr : TileScratchBlank ts) :
    let b := max 1 (Nat.sqrt M)
    let r := b + 2
    ∃ f_ub f_u4b f_tr wR f_t2r f_t4r f_tsk,
      IsUnaryTape f_ub b ∧
      IsUnaryTape f_u4b (4 * b) ∧
      wR ≤ b + 3 ∧ IsBinTape f_tr wR r ∧
      IsBinTape f_t2r (wR + 1) (2 * r) ∧
      IsBinTape f_t4r (wR + 2) (4 * r) ∧
      IsBinTape f_tsk (4 * b) (binChunk W (4 * b) k) ∧
      mulTileSetup.HaltsWith inp t₀ ts
        (25 * wW + 24 * wk + 213 * M + 430)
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
          mtTSk f_tsk 0) := by
  intro b r
  have hsqrt := haltsWith_workUnarySqrtMax1' (by decide : mtUM ≠ mtUB) inp t₀ M ts
    hUM hUMhd hUB_b hUB_h
  rcases hsqrt with ⟨f_ub, hf_ub, s1, hs1, ha1⟩
  let st1 := setWorkTape ts mtUB f_ub 0
  have hU4B_0 : IsUnaryTape (st1.workTapes mtU4B) 0 :=
    ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun z _ ↦ by rw [workTapes_setWorkTape_ne (by decide)]; exact hU4B_b z⟩
  have ha_step1 := haltsWith_appendUnaryFromWork' (by decide : mtUB ≠ mtU4B) inp (t₀ + s1) 0 b st1
    (by rw [workTapes_setWorkTape_self]; exact hf_ub) (by rw [workHeads_setWorkTape_self])
    hU4B_0 (by rw [workHeads_setWorkTape_ne (by decide)]; exact hU4B_h)
  rcases ha_step1 with ⟨f_u1, hf_u1, s2, hs2, ha2⟩
  let st2 := setWorkTape st1 mtU4B f_u1 0
  have ha_step2 := haltsWith_appendUnaryFromWork' (by decide : mtUB ≠ mtU4B) inp (t₀ + s1 + s2)
    (0 + b) b st2
    (by rw [workTapes_setWorkTape_ne (by decide), workTapes_setWorkTape_self]; exact hf_ub)
    (by rw [workHeads_setWorkTape_ne (by decide), workHeads_setWorkTape_self])
    (by rw [workTapes_setWorkTape_self]; exact hf_u1) (by rw [workHeads_setWorkTape_self])
  rcases ha_step2 with ⟨f_u2, hf_u2, s3, hs3, ha3⟩
  rw [setWorkTape_overwrite] at ha3
  let st3 := setWorkTape st1 mtU4B f_u2 0
  have ha_step3 := haltsWith_appendUnaryFromWork' (by decide : mtUB ≠ mtU4B)
    inp (t₀ + s1 + s2 + s3) (0 + b + b) b st3
    (by rw [workTapes_setWorkTape_ne (by decide), workTapes_setWorkTape_self]; exact hf_ub)
    (by rw [workHeads_setWorkTape_ne (by decide), workHeads_setWorkTape_self])
    (by rw [workTapes_setWorkTape_self]; exact hf_u2) (by rw [workHeads_setWorkTape_self])
  rcases ha_step3 with ⟨f_u3, hf_u3, s4, hs4, ha4⟩
  rw [setWorkTape_overwrite] at ha4
  let st4 := setWorkTape st1 mtU4B f_u3 0
  have ha_step4 := haltsWith_appendUnaryFromWork' (by decide : mtUB ≠ mtU4B)
    inp (t₀ + s1 + s2 + s3 + s4) (0 + b + b + b) b st4
    (by rw [workTapes_setWorkTape_ne (by decide), workTapes_setWorkTape_self]; exact hf_ub)
    (by rw [workHeads_setWorkTape_ne (by decide), workHeads_setWorkTape_self])
    (by rw [workTapes_setWorkTape_self]; exact hf_u3) (by rw [workHeads_setWorkTape_self])
  rcases ha_step4 with ⟨f_u4b, hf_u4b', s5, hs5, ha5⟩
  rw [setWorkTape_overwrite] at ha5
  have hf_u4b : IsUnaryTape f_u4b (4 * b) := by
    convert hf_u4b' using 2; omega
  let st5 := setWorkTape st1 mtU4B f_u4b 0
  have hscr5 : TileScratchBlank st5 :=
    tileScratchBlank_setWorkTape (tileScratchBlank_setWorkTape hscr (by decide) f_ub 0)
      (by decide) f_u4b 0
  have hutb := haltsWith_workUnaryToBin' (by decide : mtUB ≠ mtSA) inp
    (t₀ + s1 + s2 + s3 + s4 + s5) b st5
    (by rw [workTapes_setWorkTape_ne (by decide), workTapes_setWorkTape_self]; exact hf_ub)
    (by rw [workHeads_setWorkTape_ne (by decide), workHeads_setWorkTape_self])
    hscr5.sa.1 hscr5.sa.2
  rcases hutb with ⟨wb, f_sa, hwb, hf_sa, s6, hs6, ha6⟩
  let st6 := setWorkTape st5 mtSA f_sa 0
  have hw2 := haltsWith_writeBinConst mtSB 2 2 (by decide) inp
    (t₀ + s1 + s2 + s3 + s4 + s5 + s6) st6
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr5.sb.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr5.sb.2)
  rcases hw2 with ⟨f_sb, hf_sb, s7, hs7, ha7⟩
  let st7 := setWorkTape st6 mtSB f_sb 0
  have hadd := haltsWith_workBinAdd' (by decide : mtSA ≠ mtSB) (by decide : mtSA ≠ mtTR)
    (by decide : mtSA ≠ mtSCarry) (by decide : mtSB ≠ mtTR) (by decide : mtSB ≠ mtSCarry)
    (by decide : mtTR ≠ mtSCarry) inp (t₀ + s1 + s2 + s3 + s4 + s5 + s6 + s7) wb 2 b 2 st7
    (by rw [workTapes_setWorkTape_ne (by decide), workTapes_setWorkTape_self]; exact hf_sa)
    (by rw [workHeads_setWorkTape_ne (by decide), workHeads_setWorkTape_self])
    (by rw [workTapes_setWorkTape_self]; exact hf_sb) (by rw [workHeads_setWorkTape_self])
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hTR_b)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hTR_h)
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr5.scarry.1)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr5.scarry.2)
  rcases hadd with ⟨f_tr, hf_tr, s8, hs8, ha8⟩
  let wR := max wb 2 + 1
  have hwR : wR ≤ b + 3 := by omega
  have hclrA := haltsWith_clearBin mtSA inp
    (t₀ + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8) wb b
    (setWorkTape (setWorkTape st5 mtSB f_sb 0) mtTR f_tr 0) f_sa hf_sa
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr5.sa.1)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr5.sa.2)
  rcases hclrA with ⟨s9, hs9, ha9⟩
  have hst8_eq : setWorkTape st7 mtTR f_tr 0 =
      setWorkTape (setWorkTape (setWorkTape st5 mtSB f_sb 0) mtTR f_tr 0) mtSA f_sa 0 := by
    dsimp only [st7, st6]
    rw [setWorkTape_comm (by decide : mtSA ≠ mtSB),
      setWorkTape_comm (by decide : mtSA ≠ mtTR)]
  rw [hst8_eq] at ha8
  let st9 := setWorkTape (setWorkTape st5 mtSB f_sb 0) mtTR f_tr 0
  have hclrB := haltsWith_clearBin mtSB inp
    (t₀ + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9) 2 2
    (setWorkTape st5 mtTR f_tr 0) f_sb hf_sb
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr5.sb.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr5.sb.2)
  rcases hclrB with ⟨s10, hs10, ha10⟩
  have hst9_eq : setWorkTape (setWorkTape st5 mtSB f_sb 0) mtTR f_tr 0 =
      setWorkTape (setWorkTape st5 mtTR f_tr 0) mtSB f_sb 0 :=
    setWorkTape_comm (by decide : mtSB ≠ mtTR) st5 f_sb 0 f_tr 0
  rw [← hst9_eq] at ha10
  let st10 := setWorkTape st5 mtTR f_tr 0
  have hd1 := haltsWith_workBinDouble' (by decide : mtTR ≠ mtT2R) inp
    (t₀ + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10) wR r st10
    (by rw [workTapes_setWorkTape_self]; exact hf_tr) (by rw [workHeads_setWorkTape_self])
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hT2R_b)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hT2R_h)
  rcases hd1 with ⟨f_t2r, hf_t2r, s11, hs11, ha11⟩
  let st11 := setWorkTape st10 mtT2R f_t2r 0
  have hd2 := haltsWith_workBinDouble' (by decide : mtT2R ≠ mtT4R) inp
    (t₀ + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11) (wR + 1) (2 * r) st11
    (by rw [workTapes_setWorkTape_self]; exact hf_t2r) (by rw [workHeads_setWorkTape_self])
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hT4R_b)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hT4R_h)
  rcases hd2 with ⟨f_t4r, hf_t4r, s12, hs12, ha12⟩
  let st12 := setWorkTape st11 mtT4R f_t4r 0
  have hscr12 : TileScratchBlank st12 :=
    tileScratchBlank_setWorkTape
      (tileScratchBlank_setWorkTape
        (tileScratchBlank_setWorkTape hscr5 (by decide) f_tr 0) (by decide) f_t2r 0)
      (by decide) f_t4r 0
  have hcpk := haltsWith_copyWork' (by decide : mtKT ≠ mtSA) inp
    (t₀ + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12) wk k st12
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hKT)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hKThd)
    hscr12.sa.1 hscr12.sa.2
  rcases hcpk with ⟨f_k, hf_k, s13, hs13, ha13⟩
  have hext := haltsWith_extractBinChunk_clear
    (by decide : mtWT ≠ mtSA) (by decide : mtWT ≠ mtOkF) (by decide : mtWT ≠ mtU4B)
    (by decide : mtWT ≠ mtTSk) (by decide : mtSA ≠ mtOkF) (by decide : mtSA ≠ mtU4B)
    (by decide : mtSA ≠ mtTSk) (by decide : mtOkF ≠ mtU4B) (by decide : mtOkF ≠ mtTSk)
    (by decide : mtU4B ≠ mtTSk)
    inp (t₀ + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12 + s13)
    wW W wk k (4 * b) (by omega) st12 f_k
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hWT)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hWThd)
    hscr12.sa.1 hscr12.sa.2 hf_k hscr12.okf.1 hscr12.okf.2
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]
        rw [workTapes_setWorkTape_self]; exact hf_u4b)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]
        rw [workHeads_setWorkTape_self])
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hTSk_b)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hTSk_h)
  rcases hext with ⟨f_tsk, hf_tsk, s14, hs14, ha14⟩
  have hb_le : b ≤ M + 1 := by
    dsimp only [b]
    rcases max_cases 1 (Nat.sqrt M) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; omega
    · rw [h]; exact le_trans (Nat.sqrt_le_self M) (by omega)
  have hf_t4r' : IsBinTape f_t4r (wR + 2) (4 * r) := by
    rw [show wR + 2 = wR + 1 + 1 by omega, show 4 * r = 2 * (2 * r) by omega]; exact hf_t4r
  have htot : s1 + (s2 + (s3 + (s4 + (s5 + (s6 + (s7 + (s8 + (s9 + (s10 +
      (s11 + (s12 + (s13 + s14)))))))))))) ≤
      25 * wW + 24 * wk + 213 * M + 430 := by
    omega
  refine ⟨f_ub, f_u4b, f_tr, wR, f_t2r, f_t4r, f_tsk,
    hf_ub, hf_u4b, hwR, hf_tr, hf_t2r, hf_t4r', hf_tsk,
    s1 + (s2 + (s3 + (s4 + (s5 + (s6 + (s7 + (s8 + (s9 + (s10 +
      (s11 + (s12 + (s13 + s14)))))))))))), htot, ?_⟩
  unfold mulTileSetup
  exact haltsAt_seq ha1 (haltsAt_seq ha2 (haltsAt_seq ha3 (haltsAt_seq ha4
    (haltsAt_seq ha5 (haltsAt_seq ha6 (haltsAt_seq ha7 (haltsAt_seq ha8
      (haltsAt_seq ha9 (haltsAt_seq ha10 (haltsAt_seq ha11 (haltsAt_seq ha12
        (haltsAt_seq ha13 (by simpa [Nat.add_assoc] using ha14)))))))))))))

/-! ### Phase 2: Checking `c₀ = 0`, `c_{2r} = 0`, `P₀ = 0`, and `P_r = S_k` (`mulTileCheck0`) -/

/-- Subcheck helper: extract `4*b`-bit chunk of `src` at binary index currently copied from
`idxReg`, test `= 0`, merge into `mtOutF`, and clean up scratch. -/
@[expose] def checkChunkZero (src idxReg : Fin mtK) : TMBlock mtK :=
  seq (copyWork idxReg mtSA)
    (seq (extractBinChunk src mtSA mtOkF mtU4B mtSB)
      (seq (workIsZero mtSB mtOkF)
        (seq (mergeFlag mtOkF mtOutF) (clearWork mtSB))))

private theorem haltsWith_checkChunkZero {src idxReg : Fin mtK}
    (hsrc_a : src ≠ mtSA) (hsrc_f : src ≠ mtOkF) (hsrc_u : src ≠ mtU4B) (hsrc_b : src ≠ mtSB)
    (hidx_a : idxReg ≠ mtSA)
    (_hs_b : src ≠ idxReg)
    (inp : ℕ → RATMSym) (t₀ wSrc valSrc wIdx idx b : ℕ) (hb_pos : 1 ≤ b)
    (prevOk : Bool) (ts : RATMTapes mtK)
    (hsrc : IsBinTape (ts.workTapes src) wSrc valSrc) (hshd : ts.workHeads src = 0)
    (hidx : IsBinTape (ts.workTapes idxReg) wIdx idx) (hihd : ts.workHeads idxReg = 0)
    (hu : IsUnaryTape (ts.workTapes mtU4B) (4 * b)) (huhd : ts.workHeads mtU4B = 0)
    (hout : IsFlagTape (ts.workTapes mtOutF) prevOk) (hohd : ts.workHeads mtOutF = 0)
    (hscr : TileScratchBlank ts) :
    ∃ f_out', IsFlagTape f_out' (prevOk && decide (binChunk valSrc (4 * b) idx = 0)) ∧
      (checkChunkZero src idxReg).HaltsWith inp t₀ ts (25 * wSrc + 120 * b + 24 * wIdx + 70)
        (setWorkTape ts mtOutF f_out' 0) := by
  have hcp := haltsWith_copyWork' hidx_a inp t₀ wIdx idx ts hidx hihd hscr.sa.1 hscr.sa.2
  rcases hcp with ⟨f_k, hf_k, s1, hs1, ha1⟩
  have hext := haltsWith_extractBinChunk_clear hsrc_a hsrc_f hsrc_u hsrc_b
    (by decide : mtSA ≠ mtOkF) (by decide : mtSA ≠ mtU4B) (by decide : mtSA ≠ mtSB)
    (by decide : mtOkF ≠ mtU4B) (by decide : mtOkF ≠ mtSB) (by decide : mtU4B ≠ mtSB)
    inp (t₀ + s1) wSrc valSrc wIdx idx (4 * b) (by omega) ts f_k
    hsrc hshd hscr.sa.1 hscr.sa.2 hf_k hscr.okf.1 hscr.okf.2 hu huhd hscr.sb.1 hscr.sb.2
  rcases hext with ⟨f_chk, hf_chk, s2, hs2, ha2⟩
  let st2 := setWorkTape ts mtSB f_chk 0
  have hiz := haltsWith_workIsZero (by decide : mtSB ≠ mtOkF) inp (t₀ + s1 + s2)
    (4 * b) (binChunk valSrc (4 * b) idx) st2
    (by rw [workTapes_setWorkTape_self]; exact hf_chk) (by rw [workHeads_setWorkTape_self])
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.okf.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.okf.2)
  rcases hiz with ⟨res, hres_b, _, s3, hs3, ha3⟩
  have hmg := haltsWith_mergeFlag_out (by decide : mtOkF ≠ mtOutF) inp (t₀ + s1 + s2 + s3)
    st2 res prevOk (decide (binChunk valSrc (4 * b) idx = 0))
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.okf.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.okf.2)
    (by simp [hres_b])
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hout)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hohd)
  rcases hmg with ⟨f_out', hf_out', s4, hs4, ha4⟩
  have hclr := haltsWith_clearBin mtSB inp (t₀ + s1 + s2 + s3 + s4)
    (4 * b) (binChunk valSrc (4 * b) idx)
    (setWorkTape ts mtOutF f_out' 0) f_chk hf_chk
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sb.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sb.2)
  rcases hclr with ⟨s5, hs5, ha5⟩
  have hst4_eq : setWorkTape st2 mtOutF f_out' 0 =
      setWorkTape (setWorkTape ts mtOutF f_out' 0) mtSB f_chk 0 := by
    dsimp only [st2]; exact setWorkTape_comm (by decide : mtSB ≠ mtOutF) ts f_chk 0 f_out' 0
  rw [hst4_eq] at ha4
  refine ⟨f_out', hf_out', s1 + (s2 + (s3 + (s4 + s5))), by omega, ?_⟩
  unfold checkChunkZero
  exact haltsAt_seq ha1 (haltsAt_seq ha2 (haltsAt_seq ha3 (haltsAt_seq ha4 ha5)))

/-- Subcheck `c₀ = 0 ∧ c_{2r} = 0 ∧ P₀ = 0 ∧ P_r = S_k`. -/
@[expose] def mulTileCheck0 : TMBlock mtK :=
  seq (checkChunkZero mtWT mtT2R)
    (seq (checkChunkZero mtWT mtT4R)
      (seq
        (seq (writeBinConst mtSA 0 1)
          (seq (extractBinChunk mtPT mtSA mtOkF mtU4B mtSB)
            (seq (workIsZero mtSB mtOkF)
              (seq (mergeFlag mtOkF mtOutF) (clearWork mtSB)))))
        (seq (copyWork mtTR mtSA)
          (seq (extractBinChunk mtPT mtSA mtOkF mtU4B mtSB)
            (seq (workBinCmp mtSB mtTSk mtCmpF)
              (seq (mergeFlag mtCmpF mtOutF) (clearWork mtSB)))))))

theorem haltsWith_mulTileCheck0 {Sk : ℕ} (inp : ℕ → RATMSym) (t₀ wW wP W P b wR : ℕ)
    (hb_pos : 1 ≤ b) (hwR : wR ≤ b + 3) (ts : RATMTapes mtK)
    (hWT : IsBinTape (ts.workTapes mtWT) wW W) (hWThd : ts.workHeads mtWT = 0)
    (hPT : IsBinTape (ts.workTapes mtPT) wP P) (hPThd : ts.workHeads mtPT = 0)
    (hu : IsUnaryTape (ts.workTapes mtU4B) (4 * b)) (huhd : ts.workHeads mtU4B = 0)
    (htr : IsBinTape (ts.workTapes mtTR) wR (b + 2)) (htrhd : ts.workHeads mtTR = 0)
    (ht2r : IsBinTape (ts.workTapes mtT2R) (wR + 1) (2 * (b + 2)))
    (ht2rhd : ts.workHeads mtT2R = 0)
    (ht4r : IsBinTape (ts.workTapes mtT4R) (wR + 2) (4 * (b + 2)))
    (ht4rhd : ts.workHeads mtT4R = 0)
    (hSk : IsBinTape (ts.workTapes mtTSk) (4 * b) Sk) (hSkhd : ts.workHeads mtTSk = 0)
    (hout : IsBlankTape (ts.workTapes mtOutF)) (hohd : ts.workHeads mtOutF = 0)
    (hscr : TileScratchBlank ts) :
    let r := b + 2
    let c0 := binChunk W (4 * b) (2 * r)
    let c2r := binChunk W (4 * b) (4 * r)
    let P0 := binChunk P (4 * b) 0
    let Pr := binChunk P (4 * b) r
    ∃ f_out', IsFlagTape f_out'
        (decide (c0 = 0) && decide (c2r = 0) && decide (P0 = 0) && decide (Pr = Sk)) ∧
      mulTileCheck0.HaltsWith inp t₀ ts (50 * wW + 50 * wP + 640 * b + 750)
        (setWorkTape ts mtOutF f_out' 0) := by
  intro r c0 c2r P0 Pr
  have hout0 := isFlagTape_blank_true hout
  have hc0 := @haltsWith_checkChunkZero mtWT mtT2R (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) inp t₀ wW W (wR + 1) (2 * r) b hb_pos true ts
    hWT hWThd ht2r ht2rhd hu huhd hout0 hohd hscr
  rcases hc0 with ⟨f1, hf1, s1, hs1, ha1⟩
  let st1 := setWorkTape ts mtOutF f1 0
  have hscr1 : TileScratchBlank st1 := tileScratchBlank_setWorkTape hscr (by decide) f1 0
  have hc2r := @haltsWith_checkChunkZero mtWT mtT4R (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) inp (t₀ + s1) wW W (wR + 2) (4 * r) b hb_pos
    (true && decide (c0 = 0)) st1
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hWT)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hWThd)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact ht4r)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact ht4rhd)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hu)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact huhd)
    (by rw [workTapes_setWorkTape_self]; exact hf1) (by rw [workHeads_setWorkTape_self]) hscr1
  rcases hc2r with ⟨f2, hf2, s2, hs2, ha2⟩
  rw [setWorkTape_overwrite] at ha2
  let st2 := setWorkTape ts mtOutF f2 0
  have hscr2 : TileScratchBlank st2 := tileScratchBlank_setWorkTape hscr (by decide) f2 0
  have hw0 := haltsWith_writeBinConst mtSA 0 1 (by decide) inp (t₀ + s1 + s2) st2
    hscr2.sa.1 hscr2.sa.2
  rcases hw0 with ⟨f_z, hf_z, s3a, hs3a, ha3a⟩
  have hextP0 := haltsWith_extractBinChunk_clear
    (by decide : mtPT ≠ mtSA) (by decide : mtPT ≠ mtOkF) (by decide : mtPT ≠ mtU4B)
    (by decide : mtPT ≠ mtSB) (by decide : mtSA ≠ mtOkF) (by decide : mtSA ≠ mtU4B)
    (by decide : mtSA ≠ mtSB) (by decide : mtOkF ≠ mtU4B) (by decide : mtOkF ≠ mtSB)
    (by decide : mtU4B ≠ mtSB) inp (t₀ + s1 + s2 + s3a) wP P 1 0 (4 * b) (by omega) st2 f_z
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hPT)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hPThd)
    hscr2.sa.1 hscr2.sa.2 hf_z hscr2.okf.1 hscr2.okf.2
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hu)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact huhd)
    hscr2.sb.1 hscr2.sb.2
  rcases hextP0 with ⟨f_p0, hf_p0, s3b, hs3b, ha3b⟩
  let st3b := setWorkTape st2 mtSB f_p0 0
  have hizP0 := haltsWith_workIsZero (by decide : mtSB ≠ mtOkF) inp (t₀ + s1 + s2 + s3a + s3b)
    (4 * b) P0 st3b
    (by rw [workTapes_setWorkTape_self]; exact hf_p0) (by rw [workHeads_setWorkTape_self])
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr2.okf.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr2.okf.2)
  rcases hizP0 with ⟨res3, hres3, _, s3c, hs3c, ha3c⟩
  have hmg3 := haltsWith_mergeFlag_out (by decide : mtOkF ≠ mtOutF) inp
    (t₀ + s1 + s2 + s3a + s3b + s3c) st3b res3
    (true && decide (c0 = 0) && decide (c2r = 0)) (decide (P0 = 0))
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr2.okf.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr2.okf.2)
    (by simp [hres3])
    (by rw [workTapes_setWorkTape_ne (by decide), workTapes_setWorkTape_self]; exact hf2)
    (by rw [workHeads_setWorkTape_ne (by decide), workHeads_setWorkTape_self])
  rcases hmg3 with ⟨f3, hf3, s3d, hs3d, ha3d⟩
  have hst3d_eq : setWorkTape st3b mtOutF f3 0 =
      setWorkTape (setWorkTape ts mtOutF f3 0) mtSB f_p0 0 := by
    dsimp only [st3b, st2]
    rw [setWorkTape_comm (by decide : mtSB ≠ mtOutF), setWorkTape_overwrite]
  rw [hst3d_eq] at ha3d
  have hclr3 := haltsWith_clearBin mtSB inp (t₀ + s1 + s2 + s3a + s3b + s3c + s3d)
    (4 * b) P0 (setWorkTape ts mtOutF f3 0) f_p0 hf_p0
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sb.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sb.2)
  rcases hclr3 with ⟨s3e, hs3e, ha3e⟩
  let st3 := setWorkTape ts mtOutF f3 0
  have hscr3 : TileScratchBlank st3 := tileScratchBlank_setWorkTape hscr (by decide) f3 0
  have hcpR := haltsWith_copyWork' (by decide : mtTR ≠ mtSA) inp
    (t₀ + s1 + s2 + s3a + s3b + s3c + s3d + s3e) wR r st3
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact htr)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact htrhd)
    hscr3.sa.1 hscr3.sa.2
  rcases hcpR with ⟨f_r, hf_r, s4a, hs4a, ha4a⟩
  have hextPr := haltsWith_extractBinChunk_clear
    (by decide : mtPT ≠ mtSA) (by decide : mtPT ≠ mtOkF) (by decide : mtPT ≠ mtU4B)
    (by decide : mtPT ≠ mtSB) (by decide : mtSA ≠ mtOkF) (by decide : mtSA ≠ mtU4B)
    (by decide : mtSA ≠ mtSB) (by decide : mtOkF ≠ mtU4B) (by decide : mtOkF ≠ mtSB)
    (by decide : mtU4B ≠ mtSB) inp (t₀ + s1 + s2 + s3a + s3b + s3c + s3d + s3e + s4a)
    wP P wR r (4 * b) (by omega) st3 f_r
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hPT)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hPThd)
    hscr3.sa.1 hscr3.sa.2 hf_r hscr3.okf.1 hscr3.okf.2
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hu)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact huhd)
    hscr3.sb.1 hscr3.sb.2
  rcases hextPr with ⟨f_pr, hf_pr, s4b, hs4b, ha4b⟩
  let st4b := setWorkTape st3 mtSB f_pr 0
  have hcmpPr := haltsWith_workBinCmp (by decide : mtSB ≠ mtTSk) (by decide : mtSB ≠ mtCmpF)
    (by decide : mtTSk ≠ mtCmpF) inp
    (t₀ + s1 + s2 + s3a + s3b + s3c + s3d + s3e + s4a + s4b) (4 * b) (4 * b) Pr Sk st4b
    (by rw [workTapes_setWorkTape_self]; exact hf_pr) (by rw [workHeads_setWorkTape_self])
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hSk)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hSkhd)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr3.cmpf.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr3.cmpf.2)
  rcases hcmpPr with ⟨s4c, hs4c, ha4c⟩
  have hmg4 := haltsWith_mergeFlag_out (by decide : mtCmpF ≠ mtOutF) inp
    (t₀ + s1 + s2 + s3a + s3b + s3c + s3d + s3e + s4a + s4b + s4c)
    st4b (cmpSym Pr Sk)
    (true && decide (c0 = 0) && decide (c2r = 0) && decide (P0 = 0)) (decide (Pr = Sk))
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr3.cmpf.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr3.cmpf.2)
    (by dsimp only [cmpSym]; split_ifs with h <;> simp [h])
    (by rw [workTapes_setWorkTape_ne (by decide), workTapes_setWorkTape_self]; exact hf3)
    (by rw [workHeads_setWorkTape_ne (by decide), workHeads_setWorkTape_self])
  rcases hmg4 with ⟨f4, hf4, s4d, hs4d, ha4d⟩
  have hst4d_eq : setWorkTape st4b mtOutF f4 0 =
      setWorkTape (setWorkTape ts mtOutF f4 0) mtSB f_pr 0 := by
    dsimp only [st4b, st3]
    rw [setWorkTape_comm (by decide : mtSB ≠ mtOutF), setWorkTape_overwrite]
  rw [hst4d_eq] at ha4d
  have hclr4 := haltsWith_clearBin mtSB inp
    (t₀ + s1 + s2 + s3a + s3b + s3c + s3d + s3e + s4a + s4b + s4c + s4d)
    (4 * b) Pr (setWorkTape ts mtOutF f4 0) f_pr hf_pr
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sb.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sb.2)
  rcases hclr4 with ⟨s4e, hs4e, ha4e⟩
  have htot : s1 + (s2 + ((s3a + (s3b + (s3c + (s3d + s3e)))) +
      (s4a + (s4b + (s4c + (s4d + s4e)))))) ≤
      50 * wW + 50 * wP + 640 * b + 750 := by
    have : max (4 * b) (4 * b) = 4 * b := max_self _
    omega
  refine ⟨f4, by simpa [Bool.true_and, Bool.and_assoc] using hf4,
    s1 + (s2 + ((s3a + (s3b + (s3c + (s3d + s3e)))) + (s4a + (s4b + (s4c + (s4d + s4e)))))),
    htot, ?_⟩
  unfold mulTileCheck0
  exact haltsAt_seq ha1 (haltsAt_seq ha2 (haltsAt_seq
    (haltsAt_seq ha3a (haltsAt_seq ha3b (haltsAt_seq ha3c (haltsAt_seq ha3d ha3e))))
    (haltsAt_seq (by simpa [Nat.add_assoc] using ha4a)
      (haltsAt_seq (by simpa [Nat.add_assoc] using ha4b)
        (haltsAt_seq (by simpa [Nat.add_assoc] using ha4c)
          (haltsAt_seq (by simpa [Nat.add_assoc] using ha4d)
            (by simpa [Nat.add_assoc] using ha4e)))))))

/-! ### Phase 3: Checking `c_k + S_k = z_k + c_{k+1} * 2^b` (`mulTileCheckCarry`) -/

/-- Prepare `mtSD = ck + Sk` and `mtSE = ck1 * 2^b`. -/
@[expose] def mulTileCarryPrep : TMBlock mtK :=
  seq (workBinAdd mtT2R mtKT mtSA mtSCarry)
    (seq (extractBinChunk mtWT mtSA mtOkF mtU4B mtSB)
      (seq (workBinAdd mtSB mtTSk mtSD mtSCarry)
        (seq (clearWork mtSB)
          (seq (workBinAdd mtT2R mtKT mtSA mtSCarry)
            (seq (workIncBin mtSA)
              (seq (extractBinChunk mtWT mtSA mtOkF mtU4B mtSB)
                (seq (workShiftLeftByUnary mtUB mtSB mtSE) (clearWork mtSB))))))))

private theorem haltsWith_mulTileCarryPrep (inp : ℕ → RATMSym) (t₀ wW wk W k b wR Sk : ℕ)
    (hb_pos : 1 ≤ b) (hwR : wR ≤ b + 3) (ts : RATMTapes mtK)
    (hWT : IsBinTape (ts.workTapes mtWT) wW W) (hWThd : ts.workHeads mtWT = 0)
    (hKT : IsBinTape (ts.workTapes mtKT) wk k) (hKThd : ts.workHeads mtKT = 0)
    (huB : IsUnaryTape (ts.workTapes mtUB) b) (huBhd : ts.workHeads mtUB = 0)
    (hu4B : IsUnaryTape (ts.workTapes mtU4B) (4 * b)) (hu4Bhd : ts.workHeads mtU4B = 0)
    (ht2r : IsBinTape (ts.workTapes mtT2R) (wR + 1) (2 * (b + 2)))
    (ht2rhd : ts.workHeads mtT2R = 0)
    (hSk : IsBinTape (ts.workTapes mtTSk) (4 * b) Sk) (hSkhd : ts.workHeads mtTSk = 0)
    (hscr : TileScratchBlank ts) :
    let r := b + 2
    let ck := binChunk W (4 * b) (2 * r + k)
    let ck1 := binChunk W (4 * b) (2 * r + k + 1)
    ∃ f_lhs f_sh, IsBinTape f_lhs (4 * b + 1) (ck + Sk) ∧ IsBinTape f_sh (5 * b) (ck1 * 2 ^ b) ∧
      mulTileCarryPrep.HaltsWith inp t₀ ts (50 * wW + 72 * wk + 480 * b + 500)
        (setWorkTape (setWorkTape ts mtSD f_lhs 0) mtSE f_sh 0) := by
  intro r ck ck1
  have ha1 := haltsWith_workBinAdd' (by decide : mtT2R ≠ mtKT) (by decide : mtT2R ≠ mtSA)
    (by decide : mtT2R ≠ mtSCarry) (by decide : mtKT ≠ mtSA) (by decide : mtKT ≠ mtSCarry)
    (by decide : mtSA ≠ mtSCarry) inp t₀ (wR + 1) wk (2 * r) k ts
    ht2r ht2rhd hKT hKThd hscr.sa.1 hscr.sa.2 hscr.scarry.1 hscr.scarry.2
  rcases ha1 with ⟨f_2rk, hf_2rk, s1, hs1, ha1⟩
  let w2rk := max (wR + 1) wk + 1
  have ha2 := haltsWith_extractBinChunk_clear
    (by decide : mtWT ≠ mtSA) (by decide : mtWT ≠ mtOkF) (by decide : mtWT ≠ mtU4B)
    (by decide : mtWT ≠ mtSB) (by decide : mtSA ≠ mtOkF) (by decide : mtSA ≠ mtU4B)
    (by decide : mtSA ≠ mtSB) (by decide : mtOkF ≠ mtU4B) (by decide : mtOkF ≠ mtSB)
    (by decide : mtU4B ≠ mtSB) inp (t₀ + s1) wW W w2rk (2 * r + k) (4 * b) (by omega)
    ts f_2rk hWT hWThd hscr.sa.1 hscr.sa.2 hf_2rk hscr.okf.1 hscr.okf.2
    hu4B hu4Bhd hscr.sb.1 hscr.sb.2
  rcases ha2 with ⟨f_ck, hf_ck, s2, hs2, ha2⟩
  let st2 := setWorkTape ts mtSB f_ck 0
  have ha3 := haltsWith_workBinAdd' (by decide : mtSB ≠ mtTSk) (by decide : mtSB ≠ mtSD)
    (by decide : mtSB ≠ mtSCarry) (by decide : mtTSk ≠ mtSD) (by decide : mtTSk ≠ mtSCarry)
    (by decide : mtSD ≠ mtSCarry) inp (t₀ + s1 + s2) (4 * b) (4 * b) ck Sk st2
    (by rw [workTapes_setWorkTape_self]; exact hf_ck) (by rw [workHeads_setWorkTape_self])
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hSk)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hSkhd)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sd.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sd.2)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.scarry.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.scarry.2)
  rcases ha3 with ⟨f_lhs, hf_lhs, s3, hs3, ha3⟩
  have hst3_eq : setWorkTape st2 mtSD f_lhs 0 =
      setWorkTape (setWorkTape ts mtSD f_lhs 0) mtSB f_ck 0 := by
    dsimp only [st2]; exact setWorkTape_comm (by decide : mtSB ≠ mtSD) ts f_ck 0 f_lhs 0
  rw [hst3_eq] at ha3
  let st3 := setWorkTape ts mtSD f_lhs 0
  have ha4 := haltsWith_clearBin mtSB inp (t₀ + s1 + s2 + s3) (4 * b) ck st3 f_ck hf_ck
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sb.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sb.2)
  rcases ha4 with ⟨s4, hs4, ha4⟩
  have ha5 := haltsWith_workBinAdd' (by decide : mtT2R ≠ mtKT) (by decide : mtT2R ≠ mtSA)
    (by decide : mtT2R ≠ mtSCarry) (by decide : mtKT ≠ mtSA) (by decide : mtKT ≠ mtSCarry)
    (by decide : mtSA ≠ mtSCarry) inp (t₀ + s1 + s2 + s3 + s4) (wR + 1) wk (2 * r) k st3
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact ht2r)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact ht2rhd)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hKT)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hKThd)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sa.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sa.2)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.scarry.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.scarry.2)
  rcases ha5 with ⟨f_2rk', hf_2rk', s5, hs5, ha5⟩
  let st5 := setWorkTape st3 mtSA f_2rk' 0
  obtain ⟨w_inc, f_inc, hw_inc_eq, hf_inc, hs_le_inc, _, s6, hs6, ha6_exact⟩ :=
    haltsWith_workIncBin mtSA inp (t₀ + s1 + s2 + s3 + s4 + s5) w2rk (2 * r + k) st5
      (by rw [workTapes_setWorkTape_self]; exact hf_2rk') (by rw [workHeads_setWorkTape_self])
  have hs6' : s6 ≤ 4 * w2rk + 7 := by omega
  have ha6 : (workIncBin mtSA).HaltsAt inp (t₀ + s1 + s2 + s3 + s4 + s5) st5 s6
      (setWorkTape st3 mtSA f_inc 0) := by
    rw [← setWorkTape_overwrite st3 mtSA f_2rk' 0 f_inc 0]
    exact ha6_exact
  have ha7 := haltsWith_extractBinChunk_clear
    (by decide : mtWT ≠ mtSA) (by decide : mtWT ≠ mtOkF) (by decide : mtWT ≠ mtU4B)
    (by decide : mtWT ≠ mtSB) (by decide : mtSA ≠ mtOkF) (by decide : mtSA ≠ mtU4B)
    (by decide : mtSA ≠ mtSB) (by decide : mtOkF ≠ mtU4B) (by decide : mtOkF ≠ mtSB)
    (by decide : mtU4B ≠ mtSB) inp (t₀ + s1 + s2 + s3 + s4 + s5 + s6)
    wW W w_inc (2 * r + k + 1) (4 * b) (by omega) st3 f_inc
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hWT)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hWThd)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sa.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sa.2)
    hf_inc
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.okf.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.okf.2)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hu4B)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hu4Bhd)
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sb.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sb.2)
  rcases ha7 with ⟨f_ck1, hf_ck1, s7, hs7, ha7⟩
  let st7 := setWorkTape st3 mtSB f_ck1 0
  have ha8 := haltsWith_workShiftLeftByUnary (by decide : mtUB ≠ mtSB) (by decide : mtUB ≠ mtSE)
    (by decide : mtSB ≠ mtSE) inp (t₀ + s1 + s2 + s3 + s4 + s5 + s6 + s7) b (4 * b) ck1 st7
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact huB)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact huBhd)
    (by rw [workTapes_setWorkTape_self]; exact hf_ck1) (by rw [workHeads_setWorkTape_self])
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.se.1)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.se.2)
  rcases ha8 with ⟨f_sh, hf_sh, s8, hs8, ha8⟩
  have hst8_eq : setWorkTape st7 mtSE f_sh 0 =
      setWorkTape (setWorkTape st3 mtSE f_sh 0) mtSB f_ck1 0 := by
    dsimp only [st7]; exact setWorkTape_comm (by decide : mtSB ≠ mtSE) st3 f_ck1 0 f_sh 0
  rw [hst8_eq] at ha8
  let st8 := setWorkTape st3 mtSE f_sh 0
  have ha9 := haltsWith_clearBin mtSB inp (t₀ + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8)
    (4 * b) ck1 st8 f_ck1 hf_ck1
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sb.1)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sb.2)
  rcases ha9 with ⟨s9, hs9, ha9⟩
  have hf_lhs' : IsBinTape f_lhs (4 * b + 1) (ck + Sk) := by
    rw [show 4 * b + 1 = max (4 * b) (4 * b) + 1 by omega]; exact hf_lhs
  have hf_sh' : IsBinTape f_sh (5 * b) (ck1 * 2 ^ b) := by
    rw [show 5 * b = b + 4 * b by omega]; exact hf_sh
  have htot : s1 + (s2 + (s3 + (s4 + (s5 + (s6 + (s7 + (s8 + s9))))))) ≤
      50 * wW + 72 * wk + 480 * b + 500 := by
    have hm1 : max (wR + 1) wk ≤ b + 4 + wk := by omega
    have hm2 : max (4 * b) (4 * b) = 4 * b := max_self _
    omega
  refine ⟨f_lhs, f_sh, hf_lhs', hf_sh',
    s1 + (s2 + (s3 + (s4 + (s5 + (s6 + (s7 + (s8 + s9))))))), htot, ?_⟩
  unfold mulTileCarryPrep
  exact haltsAt_seq ha1 (haltsAt_seq ha2 (haltsAt_seq ha3 (haltsAt_seq ha4
    (haltsAt_seq ha5 (haltsAt_seq ha6 (haltsAt_seq ha7 (haltsAt_seq ha8
      (by simpa [Nat.add_assoc] using ha9))))))))

/-- Check `ck + Sk = zk + ck1 * 2^b`, updating `mtOutF` and leaving all scratch tapes blank. -/
@[expose] def mulTileCheckCarry : TMBlock mtK :=
  seq mulTileCarryPrep
    (seq (workBinCmp mtKT mtTR mtCmpF)
      (seq
        (ifElse (fun _ ws _ ↦ decide (ws mtCmpF = .zero))
          (seq (copyWork mtKT mtSA) (extractBinChunk mtZT mtSA mtOkF mtUB mtSC))
          (makeZeroBinWork mtUB mtSC))
        (seq (workWrite mtCmpF .blank .stay)
          (seq (workBinAdd mtSC mtSE mtSB mtSCarry)
            (seq (workBinCmp mtSD mtSB mtCmpF)
              (seq (mergeFlag mtCmpF mtOutF)
                (seq (clearWork mtSB)
                  (seq (clearWork mtSC)
                    (seq (clearWork mtSD) (clearWork mtSE))))))))))

theorem haltsWith_mulTileCheckCarry (inp : ℕ → RATMSym) (t₀ wW wz wk W z k b wR Sk : ℕ)
    (hb_pos : 1 ≤ b) (hwR : wR ≤ b + 3) (prevOk : Bool) (ts : RATMTapes mtK)
    (hWT : IsBinTape (ts.workTapes mtWT) wW W) (hWThd : ts.workHeads mtWT = 0)
    (hZT : IsBinTape (ts.workTapes mtZT) wz z) (hZThd : ts.workHeads mtZT = 0)
    (hKT : IsBinTape (ts.workTapes mtKT) wk k) (hKThd : ts.workHeads mtKT = 0)
    (huB : IsUnaryTape (ts.workTapes mtUB) b) (huBhd : ts.workHeads mtUB = 0)
    (hu4B : IsUnaryTape (ts.workTapes mtU4B) (4 * b)) (hu4Bhd : ts.workHeads mtU4B = 0)
    (htr : IsBinTape (ts.workTapes mtTR) wR (b + 2)) (htrhd : ts.workHeads mtTR = 0)
    (ht2r : IsBinTape (ts.workTapes mtT2R) (wR + 1) (2 * (b + 2)))
    (ht2rhd : ts.workHeads mtT2R = 0)
    (hSk : IsBinTape (ts.workTapes mtTSk) (4 * b) Sk) (hSkhd : ts.workHeads mtTSk = 0)
    (hout : IsFlagTape (ts.workTapes mtOutF) prevOk) (hohd : ts.workHeads mtOutF = 0)
    (hscr : TileScratchBlank ts) :
    let r := b + 2
    let ck := binChunk W (4 * b) (2 * r + k)
    let ck1 := binChunk W (4 * b) (2 * r + k + 1)
    let zk := if k < r then binChunk z b k else 0
    ∃ f_out', IsFlagTape f_out' (prevOk && decide (ck + Sk = zk + ck1 * 2 ^ b)) ∧
      mulTileCheckCarry.HaltsWith inp t₀ ts (50 * wW + 25 * wz + 100 * wk + 680 * b + 750)
        (setWorkTape ts mtOutF f_out' 0) := by
  intro r ck ck1 zk
  have hp := haltsWith_mulTileCarryPrep inp t₀ wW wk W k b wR Sk hb_pos hwR ts
    hWT hWThd hKT hKThd huB huBhd hu4B hu4Bhd ht2r ht2rhd hSk hSkhd hscr
  rcases hp with ⟨f_lhs, f_sh, hf_lhs, hf_sh, sp, hsp, hap⟩
  let st8 := setWorkTape (setWorkTape ts mtSD f_lhs 0) mtSE f_sh 0
  have ha10 := haltsWith_workBinCmp (by decide : mtKT ≠ mtTR) (by decide : mtKT ≠ mtCmpF)
    (by decide : mtTR ≠ mtCmpF) inp (t₀ + sp) wk wR k r st8
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hKT)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hKThd)
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact htr)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact htrhd)
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.cmpf.1)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.cmpf.2)
  rcases ha10 with ⟨s10, hs10, ha10⟩
  let st10 := setWorkTape st8 mtCmpF (Function.update (st8.workTapes mtCmpF) 0 (cmpSym k r)) 0
  have ha11 : ∃ f_zk, IsBinTape f_zk b zk ∧
      (ifElse (fun _ ws _ ↦ decide (ws mtCmpF = .zero))
        (seq (copyWork mtKT mtSA) (extractBinChunk mtZT mtSA mtOkF mtUB mtSC))
        (makeZeroBinWork mtUB mtSC)).HaltsWith inp (t₀ + sp + s10) st10
          (25 * wz + 24 * wk + 22 * b + 53) (setWorkTape st10 mtSC f_zk 0) := by
    by_cases hkr : k < r
    · have hzk : zk = binChunk z b k := by simp [zk, hkr]
      have hcmps : cmpSym k r = .zero := by
        dsimp only [cmpSym]; split_ifs <;> first | rfl | omega
      have hcond : (fun (_ : RATMSym) (ws : Fin mtK → RATMSym) (_ : RATMSym) ↦
          decide (ws mtCmpF = .zero))
          (inp (readIdxAddr (t₀ + sp + s10 + 1) st10.idxTape))
          (fun i ↦ st10.workTapes i (st10.workHeads i)) (st10.idxTape st10.idxHead) = true := by
        simp [st10, hcmps]
      have hcpk := haltsWith_copyWork' (by decide : mtKT ≠ mtSA) inp (t₀ + sp + s10 + 1) wk k st10
        (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hKT)
        (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hKThd)
        (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sa.1)
        (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sa.2)
      rcases hcpk with ⟨f_k2, hf_k2, s11a, hs11a, ha11a⟩
      have hextz := haltsWith_extractBinChunk_clear
        (by decide : mtZT ≠ mtSA) (by decide : mtZT ≠ mtOkF) (by decide : mtZT ≠ mtUB)
        (by decide : mtZT ≠ mtSC) (by decide : mtSA ≠ mtOkF) (by decide : mtSA ≠ mtUB)
        (by decide : mtSA ≠ mtSC) (by decide : mtOkF ≠ mtUB) (by decide : mtOkF ≠ mtSC)
        (by decide : mtUB ≠ mtSC) inp (t₀ + sp + s10 + 1 + s11a)
        wz z wk k b hb_pos st10 f_k2
        (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hZT)
        (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hZThd)
        (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sa.1)
        (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sa.2)
        hf_k2
        (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.okf.1)
        (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.okf.2)
        (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact huB)
        (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact huBhd)
        (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sc.1)
        (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sc.2)
      rcases hextz with ⟨f_zk, hf_zk, s11b, hs11b, ha11b⟩
      refine ⟨f_zk, hzk ▸ hf_zk, 1 + (s11a + s11b), by omega, ?_⟩
      exact haltsAt_ifElse_true
        (cond := fun _ ws _ ↦ decide (ws mtCmpF = .zero))
        hcond (haltsAt_seq ha11a (by simpa [Nat.add_assoc] using ha11b))
    · have hzk : zk = 0 := by simp [zk, hkr]
      have hcmps : cmpSym k r ≠ .zero := by dsimp only [cmpSym]; split_ifs <;> decide
      have hcond : (fun (_ : RATMSym) (ws : Fin mtK → RATMSym) (_ : RATMSym) ↦
          decide (ws mtCmpF = .zero))
          (inp (readIdxAddr (t₀ + sp + s10 + 1) st10.idxTape))
          (fun i ↦ st10.workTapes i (st10.workHeads i)) (st10.idxTape st10.idxHead) = false := by
        simp [st10, hcmps]
      have hmz := haltsWith_makeZeroBinWork (by decide : mtUB ≠ mtSC) inp (t₀ + sp + s10 + 1) b st10
        (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact huB)
        (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact huBhd)
        (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sc.1)
        (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sc.2)
      rcases hmz with ⟨f_zk, hf_zk, s11, hs11, ha11b⟩
      rw [setWorkTape_swap_unchanged (by decide : mtSC ≠ mtUB) st10 f_zk 0
        (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact huBhd)] at ha11b
      refine ⟨f_zk, hzk ▸ hf_zk, 1 + s11, by omega,
        haltsAt_ifElse_false (cond := fun _ ws _ ↦ decide (ws mtCmpF = .zero)) hcond ha11b⟩
  rcases ha11 with ⟨f_zk, hf_zk, s11, hs11, ha11⟩
  let st11 := setWorkTape st10 mtSC f_zk 0
  have ha12 : (workWrite mtCmpF .blank .stay).HaltsAt inp (t₀ + sp + s10 + s11) st11 1
      (setWorkTape st8 mtSC f_zk 0) := by
    have hw := haltsAt_workWrite' mtCmpF .blank .stay inp (t₀ + sp + s10 + s11) st11
    have hhd : st11.workHeads mtCmpF = 0 := by
      rw [workHeads_setWorkTape_ne (by decide), workHeads_setWorkTape_self]
    have hcmp_b : IsBlankTape (Function.update (st11.workTapes mtCmpF) 0 .blank) := by
      intro z; by_cases hz : z = 0
      · subst hz; simp
      · rw [Function.update_of_ne hz, workTapes_setWorkTape_ne (by decide),
          workTapes_setWorkTape_self, Function.update_of_ne hz]
        repeat rw [workTapes_setWorkTape_ne (by decide)]
        exact hscr.cmpf.1 z
    have htgt : setWorkTape st11 mtCmpF
        (Function.update (st11.workTapes mtCmpF) (st11.workHeads mtCmpF) .blank)
        (st11.workHeads mtCmpF + TapeMove.stay.delta) =
        setWorkTape st8 mtSC f_zk 0 := by
      rw [hhd, TapeMove.delta, add_zero]
      have hsub : setWorkTape st11 mtCmpF (Function.update (st11.workTapes mtCmpF) 0 .blank) 0 =
          setWorkTape (setWorkTape st8 mtSC f_zk 0) mtCmpF
            (Function.update (st11.workTapes mtCmpF) 0 .blank) 0 := by
        dsimp only [st11, st10]
        rw [setWorkTape_comm (by decide : mtCmpF ≠ mtSC), setWorkTape_overwrite]
      rw [hsub]
      exact setWorkTape_blank_eq _ mtCmpF _ hcmp_b
        (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.cmpf.1)
        (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.cmpf.2)
    rwa [htgt] at hw
  let st12 := setWorkTape st8 mtSC f_zk 0
  have ha13 := haltsWith_workBinAdd' (by decide : mtSC ≠ mtSE) (by decide : mtSC ≠ mtSB)
    (by decide : mtSC ≠ mtSCarry) (by decide : mtSE ≠ mtSB) (by decide : mtSE ≠ mtSCarry)
    (by decide : mtSB ≠ mtSCarry) inp (t₀ + sp + s10 + s11 + 1)
    b (5 * b) zk (ck1 * 2 ^ b) st12
    (by rw [workTapes_setWorkTape_self]; exact hf_zk) (by rw [workHeads_setWorkTape_self])
    (by rw [workTapes_setWorkTape_ne (by decide), workTapes_setWorkTape_self]; exact hf_sh)
    (by rw [workHeads_setWorkTape_ne (by decide), workHeads_setWorkTape_self])
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sb.1)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sb.2)
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.scarry.1)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.scarry.2)
  rcases ha13 with ⟨f_rhs, hf_rhs, s13, hs13, ha13⟩
  let st13 := setWorkTape st12 mtSB f_rhs 0
  have ha14 := haltsWith_workBinCmp (by decide : mtSD ≠ mtSB) (by decide : mtSD ≠ mtCmpF)
    (by decide : mtSB ≠ mtCmpF) inp (t₀ + sp + s10 + s11 + 1 + s13)
    (4 * b + 1) (5 * b + 1) (ck + Sk) (zk + ck1 * 2 ^ b) st13
    (by dsimp only [st13, st12, st8]
        repeat rw [workTapes_setWorkTape_ne (by decide)]
        rw [workTapes_setWorkTape_self]; exact hf_lhs)
    (by dsimp only [st13, st12, st8]
        repeat rw [workHeads_setWorkTape_ne (by decide)]
        rw [workHeads_setWorkTape_self])
    (by rw [workTapes_setWorkTape_self, show 5 * b + 1 = max b (5 * b) + 1 by omega]
        exact hf_rhs)
    (by rw [workHeads_setWorkTape_self])
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.cmpf.1)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.cmpf.2)
  rcases ha14 with ⟨s14, hs14, ha14⟩
  have ha15 := haltsWith_mergeFlag_out (by decide : mtCmpF ≠ mtOutF) inp
    (t₀ + sp + s10 + s11 + 1 + s13 + s14)
    st13 (cmpSym (ck + Sk) (zk + ck1 * 2 ^ b)) prevOk
    (decide (ck + Sk = zk + ck1 * 2 ^ b))
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.cmpf.1)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.cmpf.2)
    (by dsimp only [cmpSym]; split_ifs with h <;> simp [h])
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hout)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hohd)
  rcases ha15 with ⟨f_out', hf_out', s15, hs15, ha15⟩
  have hst15_eq : setWorkTape st13 mtOutF f_out' 0 =
      setWorkTape (setWorkTape (setWorkTape (setWorkTape (setWorkTape ts mtOutF f_out' 0)
        mtSE f_sh 0) mtSD f_lhs 0) mtSC f_zk 0) mtSB f_rhs 0 := by
    dsimp only [st13, st12, st8]
    rw [setWorkTape_comm (by decide : mtSB ≠ mtOutF),
      setWorkTape_comm (by decide : mtSC ≠ mtOutF),
      setWorkTape_comm (by decide : mtSE ≠ mtOutF),
      setWorkTape_comm (by decide : mtSD ≠ mtOutF),
      setWorkTape_comm (by decide : mtSD ≠ mtSE)]
  rw [hst15_eq] at ha15
  let st_f1 := setWorkTape ts mtOutF f_out' 0
  let st_f2 := setWorkTape st_f1 mtSE f_sh 0
  let st_f3 := setWorkTape st_f2 mtSD f_lhs 0
  let st_f4 := setWorkTape st_f3 mtSC f_zk 0
  have ha16 := haltsWith_clearBin mtSB inp
    (t₀ + sp + s10 + s11 + 1 + s13 + s14 + s15)
    (5 * b + 1) (zk + ck1 * 2 ^ b) st_f4 f_rhs
    (by rw [show 5 * b + 1 = max b (5 * b) + 1 by omega]; exact hf_rhs)
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sb.1)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sb.2)
  rcases ha16 with ⟨s16, hs16, ha16⟩
  have ha17 := haltsWith_clearBin mtSC inp
    (t₀ + sp + s10 + s11 + 1 + s13 + s14 + s15 + s16)
    b zk st_f3 f_zk hf_zk
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sc.1)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sc.2)
  rcases ha17 with ⟨s17, hs17, ha17⟩
  have ha18 := haltsWith_clearBin mtSD inp
    (t₀ + sp + s10 + s11 + 1 + s13 + s14 + s15 + s16 + s17)
    (4 * b + 1) (ck + Sk) st_f2 f_lhs hf_lhs
    (by repeat rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.sd.1)
    (by repeat rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.sd.2)
  rcases ha18 with ⟨s18, hs18, ha18⟩
  have ha19 := haltsWith_clearBin mtSE inp
    (t₀ + sp + s10 + s11 + 1 + s13 + s14 + s15 + s16 + s17 + s18)
    (5 * b) (ck1 * 2 ^ b) st_f1 f_sh hf_sh
    (by rw [workTapes_setWorkTape_ne (by decide)]; exact hscr.se.1)
    (by rw [workHeads_setWorkTape_ne (by decide)]; exact hscr.se.2)
  rcases ha19 with ⟨s19, hs19, ha19⟩
  have htot : sp + (s10 + (s11 + (1 + (s13 + (s14 + (s15 + (s16 + (s17 + (s18 + s19))))))))) ≤
      50 * wW + 25 * wz + 100 * wk + 680 * b + 750 := by
    have hm1 : max wk wR ≤ wk + b + 3 := by omega
    have hm2 : max b (5 * b) = 5 * b := by omega
    have hm3 : max (4 * b + 1) (5 * b + 1) = 5 * b + 1 := by omega
    omega
  refine ⟨f_out', hf_out',
    sp + (s10 + (s11 + (1 + (s13 + (s14 + (s15 + (s16 + (s17 + (s18 + s19))))))))),
    htot, ?_⟩
  unfold mulTileCheckCarry
  exact haltsAt_seq hap (haltsAt_seq ha10 (haltsAt_seq ha11 (haltsAt_seq ha12
    (haltsAt_seq ha13 (haltsAt_seq ha14 (haltsAt_seq ha15 (haltsAt_seq ha16
      (haltsAt_seq ha17 (haltsAt_seq ha18 (by simpa [Nat.add_assoc] using ha19))))))))))

end TMBlock

end Papers.lipics_mfcs_2024_10
