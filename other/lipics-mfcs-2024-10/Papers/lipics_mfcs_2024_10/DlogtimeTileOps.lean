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

public import «Papers».lipics_mfcs_2024_10.DlogtimeSmallArith

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Unary Square Root and Small-Tile Arithmetic Operations

Extends `DlogtimeSmallArith` with verified `TMBlock` subroutines needed to parse `FO` uniformity
formulas and evaluate small multiplication / summation tiles in `O(binLen n + 1)` time:
- `copyWork`, `moveWork`: copy and overwrite binary work tapes.
- `workUnarySqrt`, `workUnarySqrtMax1`: `O(L + 1)` unary integer square root `max 1 (Nat.sqrt L)`.
- `workBinDouble`, `workBinAdd`: LSB-first doubling and ripple-carry addition.
- `workBinMul`, `workTileSum`: `O(b^2 + 1)` small-block multiplication and `(b × b)`-tile summation.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

namespace TMBlock

/-! ### Full Work-Tape Copy (`copyWork`) and Move (`moveWork`) -/

/-- Copy all non-blank cells from `src` (head `0`) onto blank `dst` (head `0`), rewinding both. -/
@[expose] def copyWork {k : ℕ} (src dst : Fin k) : TMBlock k :=
  seq
    (whileLoop (fun _ ws _ ↦ decide (ws src ≠ .blank))
      (workAct2 src dst (fun _ s _ ↦ ((s, .right), (s, .right)))))
    (seq (rewindFromEndWork src) (rewindFromEndWork dst))

theorem haltsWith_copyWork {k : ℕ} {src dst : Fin k} (hne : src ≠ dst)
    (inp : ℕ → RATMSym) (t₀ w x : ℕ) (ts : RATMTapes k)
    (hsrc : IsBinTape (ts.workTapes src) w x) (hshd : ts.workHeads src = 0)
    (hdblank : IsBlankTape (ts.workTapes dst)) (hdhd : ts.workHeads dst = 0) :
    ∃ f_d, IsBinTape f_d w x ∧ (∀ z : ℤ, f_d z = ts.workTapes src z) ∧
      (copyWork src dst).HaltsWith inp t₀ ts (6 * w + 10)
        (setWorkTape (setWorkTape ts dst f_d 0) src (ts.workTapes src) 0) := by
  let partF : ℕ → ℤ → RATMSym := fun r z ↦
    if 0 ≤ z ∧ z < (r : ℤ) then ts.workTapes src z else .blank
  have hnon : ∀ j < w, ts.workTapes src j ≠ .blank := fun j hj ↦ by
    rcases hsrc.1 j hj with h | h <;> simp [h]
  have hwhile : ∀ m r t₁, r + m = w →
      (whileLoop (fun _ ws _ ↦ decide (ws src ≠ .blank))
        (workAct2 src dst (fun _ s _ ↦ ((s, .right), (s, .right))))).HaltsAt
        inp t₁ (setWorkTape (setWorkTape ts dst (partF r) r) src (ts.workTapes src) r)
        (2 * m + 1)
        (setWorkTape (setWorkTape ts dst (partF w) w) src (ts.workTapes src) w) := by
    intro m
    induction m with
    | zero =>
      intro r t₁ hr
      have hrw : r = w := by omega
      subst hrw
      exact haltsAt_whileLoop_false (by simp [hsrc.2.1 r (Or.inr (Nat.cast_le.mpr le_rfl))])
    | succ m ih =>
      intro r t₁ hr; have hrw : r < w := by omega
      have hcond : decide ((setWorkTape (setWorkTape ts dst (partF r) r) src
          (ts.workTapes src) r).workTapes src
          ((setWorkTape (setWorkTape ts dst (partF r) r) src (ts.workTapes src) r).workHeads
            src) ≠ .blank) = true := by
        simp [hnon r hrw]
      have hbody : (workAct2 src dst (fun _ s _ ↦ ((s, .right), (s, .right)))).HaltsAt
          inp (t₁ + 1) (setWorkTape (setWorkTape ts dst (partF r) r) src (ts.workTapes src) r) 1
          (setWorkTape (setWorkTape ts dst (partF (r + 1)) (r + 1)) src
            (ts.workTapes src) (r + 1)) := by
        have hact := haltsAt_workAct2 hne (fun _ s _ ↦ ((s, .right), (s, .right)))
          inp (t₁ + 1) (setWorkTape (setWorkTape ts dst (partF r) r) src (ts.workTapes src) r)
        dsimp only at hact; convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hls : l = src
          · subst hls
            simp only [workTapes_setWorkTape_self, workTapes_setWorkTape_ne hne,
              workHeads_setWorkTape_self, Function.update_eq_self]
          · by_cases hld : l = dst
            · subst hld
              simp only [workTapes_setWorkTape_ne hne.symm, workTapes_setWorkTape_self,
                workHeads_setWorkTape_ne hne.symm, workHeads_setWorkTape_self, partF]
              by_cases hzr : z = (r : ℤ)
              · subst hzr; simp
              · rw [Function.update_of_ne hzr]; split_ifs <;> first | rfl | omega
            · simp only [workTapes_setWorkTape_ne hls, workTapes_setWorkTape_ne hld]
        · funext l
          by_cases hls : l = src
          · subst hls
            simp only [workHeads_setWorkTape_ne hne, workHeads_setWorkTape_ne hne.symm,
              workHeads_setWorkTape_self, TapeMove.delta]
          · by_cases hld : l = dst
            · subst hld
              simp only [workHeads_setWorkTape_self, workHeads_setWorkTape_ne hne.symm,
                TapeMove.delta]
            · simp only [workHeads_setWorkTape_ne hls, workHeads_setWorkTape_ne hld]
      have hwh := ih (r + 1) (t₁ + 1 + 1) (by omega)
      have hstep := haltsAt_whileLoop_step hcond hbody hwh
      have hst : 1 + 1 + (2 * m + 1) = 2 * (m + 1) + 1 := by omega
      rwa [hst] at hstep
  have hinit : setWorkTape (setWorkTape ts dst (partF 0) 0) src (ts.workTapes src) 0 = ts := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hls : l = src
      · subst hls; simp only [workTapes_setWorkTape_self]
      · by_cases hld : l = dst
        · subst hld
          simp only [workTapes_setWorkTape_ne hls, workTapes_setWorkTape_self, partF,
            show ¬(0 ≤ z ∧ z < ((0 : ℕ) : ℤ)) by omega, ↓reduceIte, hdblank z]
        · simp only [workTapes_setWorkTape_ne hls, workTapes_setWorkTape_ne hld]
    · funext l; by_cases hls : l = src
      · subst hls; simp only [workHeads_setWorkTape_self, hshd]
      · by_cases hld : l = dst
        · subst hld; simp only [workHeads_setWorkTape_ne hls, workHeads_setWorkTape_self, hdhd]
        · simp only [workHeads_setWorkTape_ne hls, workHeads_setWorkTape_ne hld]
  have h1 := hwhile w 0 t₀ (zero_add w)
  simp only [Nat.cast_zero] at h1; rw [hinit] at h1
  let ts1 := setWorkTape (setWorkTape ts dst (partF w) w) src (ts.workTapes src) w
  have hrewS := haltsWith_rewindFromEndWork src inp (t₀ + (2 * w + 1)) w ts1
    (fun j hj ↦ by simp [ts1, hnon j hj])
    (by simp [ts1, hsrc.2.1 (-1) (Or.inl (by omega))]) (by simp [ts1])
  have hts2 : setWorkTape ts1 src (ts1.workTapes src) 0 =
      setWorkTape (setWorkTape ts dst (partF w) w) src (ts.workTapes src) 0 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = src <;> simp [ts1, hl]
    · funext l; by_cases hl : l = src <;> simp [ts1, hl]
  rw [hts2] at hrewS
  rcases hrewS with ⟨s₂, hs₂, harewS⟩
  have hrewD := haltsWith_rewindFromEndWork dst inp (t₀ + (2 * w + 1) + s₂) w
    (setWorkTape (setWorkTape ts dst (partF w) w) src (ts.workTapes src) 0)
    (fun j hj ↦ by
      simp only [workTapes_setWorkTape_ne hne.symm, workTapes_setWorkTape_self, partF]
      split_ifs with h
      · exact hnon j hj
      · omega)
    (by simp [hne.symm, partF]) (by simp [hne.symm])
  have hts3 : setWorkTape (setWorkTape (setWorkTape ts dst (partF w) w) src
        (ts.workTapes src) 0) dst (partF w) 0 =
      setWorkTape (setWorkTape ts dst (partF w) 0) src (ts.workTapes src) 0 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hls : l = src
      · subst hls; simp only [workTapes_setWorkTape_ne hne, workTapes_setWorkTape_self]
      · by_cases hld : l = dst
        · subst hld; simp only [workTapes_setWorkTape_self, workTapes_setWorkTape_ne hls]
        · simp only [workTapes_setWorkTape_ne hld, workTapes_setWorkTape_ne hls]
    · funext l; by_cases hls : l = src
      · subst hls; simp only [workHeads_setWorkTape_ne hne, workHeads_setWorkTape_self]
      · by_cases hld : l = dst
        · subst hld; simp only [workHeads_setWorkTape_self, workHeads_setWorkTape_ne hls]
        · simp only [workHeads_setWorkTape_ne hld, workHeads_setWorkTape_ne hls]
  have hrewD' : (rewindFromEndWork dst).HaltsWith inp (t₀ + (2 * w + 1) + s₂)
      (setWorkTape (setWorkTape ts dst (partF w) w) src (ts.workTapes src) 0) (2 * w + 4)
      (setWorkTape (setWorkTape ts dst (partF w) 0) src (ts.workTapes src) 0) := by
    convert hrewD using 1; rw [← hts3]
    simp only [workTapes_setWorkTape_ne hne.symm, workTapes_setWorkTape_self]
  rcases hrewD' with ⟨s₃, hs₃, harewD⟩
  have heq : ∀ z : ℤ, partF w z = ts.workTapes src z := fun z ↦ by
    dsimp only [partF]; split_ifs with hz
    · rfl
    · exact (hsrc.2.1 z (by omega)).symm
  have hbin : IsBinTape (partF w) w x := by
    refine ⟨fun j hj ↦ by rw [heq]; exact hsrc.1 j hj,
      fun z hz ↦ by dsimp only [partF]; split_ifs with h <;> [omega; rfl], ?_⟩
    rw [← hsrc.2.2]; exact Finset.sum_congr rfl fun j _ ↦ by rw [heq]
  exact ⟨partF w, hbin, heq, 2 * w + 1 + (s₂ + s₃), by omega,
    haltsAt_seq h1 (by simpa [Nat.add_assoc] using haltsAt_seq harewS harewD)⟩

/-- Overwrite `dst` (currently holding `w_d` non-blank cells) with `src` (`IsBinTape _ w_s x`)
and clear `src` back to blank. -/
@[expose] def moveWork {k : ℕ} (src dst : Fin k) : TMBlock k :=
  seq (clearWork dst) (seq (copyWork src dst) (clearWork src))

theorem haltsWith_moveWork {k : ℕ} {src dst : Fin k} (hne : src ≠ dst)
    (inp : ℕ → RATMSym) (t₀ w_s w_d x : ℕ) (ts : RATMTapes k)
    (hsrc : IsBinTape (ts.workTapes src) w_s x) (hshd : ts.workHeads src = 0)
    (hdnon : ∀ j : ℕ, j < w_d → ts.workTapes dst j ≠ .blank)
    (hdout : ∀ z : ℤ, z < 0 ∨ (w_d : ℤ) ≤ z → ts.workTapes dst z = .blank)
    (hdhd : ts.workHeads dst = 0) :
    ∃ f_s' f_d', IsBlankTape f_s' ∧ IsBinTape f_d' w_s x ∧
      (moveWork src dst).HaltsWith inp t₀ ts (10 * w_s + 4 * w_d + 20)
        (setWorkTape (setWorkTape ts dst f_d' 0) src f_s' 0) := by
  obtain ⟨f_d0, hbl_d0, hclrD⟩ := haltsWith_clearWork dst inp t₀ w_d ts hdnon hdout hdhd
  have hcopy : ∀ t₁, ∃ f_d', IsBinTape f_d' w_s x ∧ (∀ z : ℤ, f_d' z = ts.workTapes src z) ∧
      (copyWork src dst).HaltsWith inp t₁ (setWorkTape ts dst f_d0 0) (6 * w_s + 10)
        (setWorkTape (setWorkTape (setWorkTape ts dst f_d0 0) dst f_d' 0)
          src (ts.workTapes src) 0) := by
    intro t₁
    have hcw := haltsWith_copyWork hne inp t₁ w_s x (setWorkTape ts dst f_d0 0)
      (by simpa [hne] using hsrc) (by simp [hne, hshd]) (by simp [hbl_d0]) (by simp)
    simpa only [workTapes_setWorkTape_ne hne] using hcw
  rcases hclrD with ⟨s₁, hs₁, haclrD⟩
  obtain ⟨f_d', hbin_d', _, hcopy_w⟩ := hcopy (t₀ + s₁)
  rw [setWorkTape_setWorkTape] at hcopy_w
  rcases hcopy_w with ⟨s₂, hs₂, hacopy⟩
  have hclrS := haltsWith_clearWork src inp (t₀ + s₁ + s₂) w_s
    (setWorkTape (setWorkTape ts dst f_d' 0) src (ts.workTapes src) 0)
    (fun j hj ↦ by
      simp only [workTapes_setWorkTape_self]
      rcases hsrc.1 j hj with h | h <;> simp [h])
    (fun z hz ↦ by simp only [workTapes_setWorkTape_self]; exact hsrc.2.1 z hz)
    (by simp)
  rcases hclrS with ⟨f_s', hbl_s', s₃, hs₃, haclrS⟩
  have hclr_st :
      setWorkTape (setWorkTape (setWorkTape ts dst f_d' 0) src (ts.workTapes src) 0) src f_s' 0 =
      setWorkTape (setWorkTape ts dst f_d' 0) src f_s' 0 := by simp
  rw [hclr_st] at haclrS
  refine ⟨f_s', f_d', hbl_s', hbin_d', s₁ + (s₂ + s₃), by omega, ?_⟩
  exact haltsAt_seq haclrD (by simpa [Nat.add_assoc] using haltsAt_seq hacopy haclrS)

/-! ### Unary Square Root (`workUnarySqrt`, `workUnarySqrtMax1`) -/

/-- Walk `b` leftward to cell `0` while advancing `u` right by one cell per non-blank cell. -/
@[expose] def sqWalkLeft {k : ℕ} (u b : Fin k) : TMBlock k :=
  seq (workMoveLeft b)
    (seq (whileLoop (fun _ ws _ ↦ decide (ws b ≠ .blank))
      (seq (ifElse (fun _ ws _ ↦ decide (ws u ≠ .blank)) (workMoveRight u) (noop k))
        (workMoveLeft b)))
      (workMoveRight b))

/-- Walk `b` rightward across its non-blank prefix while advancing `u` by one cell per step. -/
@[expose] def sqWalkRight {k : ℕ} (u b : Fin k) : TMBlock k :=
  whileLoop (fun _ ws _ ↦ decide (ws b ≠ .blank))
    (seq (ifElse (fun _ ws _ ↦ decide (ws u ≠ .blank)) (workMoveRight u) (noop k))
      (workMoveRight b))

/-- One step of unary square root: attempts to advance `u` by `2*m + 1` non-blank steps; if
successful, increments `b` from `m` to `m + 1`. -/
@[expose] def workUnarySqrtStep {k : ℕ} (u b : Fin k) : TMBlock k :=
  seq (sqWalkLeft u b)
    (seq (sqWalkRight u b)
      (ifElse (fun _ ws _ ↦ decide (ws u ≠ .blank))
        (seq (workMoveRight u) (workWrite b .one .right))
        (noop k)))

/-- Compute `IsUnaryTape _ (Nat.sqrt L)` onto blank `b` from `u` (`IsUnaryTape _ L`), rewinding both
to `0`. Runs in `≤ 29 * L + 18` steps. -/
@[expose] def workUnarySqrt {k : ℕ} (u b : Fin k) : TMBlock k :=
  seq (whileLoop (fun _ ws _ ↦ decide (ws u ≠ .blank)) (workUnarySqrtStep u b))
    (seq (rewindAnyWork u) (rewindFromEndWork b))

/-- Compute `IsUnaryTape _ (max 1 (Nat.sqrt L))` onto blank `b` from `u` (`IsUnaryTape _ L`),
rewinding both to `0`. Runs in `≤ 29 * L + 22` steps. -/
@[expose] def workUnarySqrtMax1 {k : ℕ} (u b : Fin k) : TMBlock k :=
  seq (workUnarySqrt u b)
    (ifElse (fun _ ws _ ↦ decide (ws b = .blank)) (workWrite b .one .stay) (noop k))

private theorem haltsWith_sqWalkLeft {k : ℕ} {u b : Fin k} (hne : u ≠ b)
    (inp : ℕ → RATMSym) (t₀ L m p : ℕ) (hpL : p ≤ L) (ts : RATMTapes k)
    (hu : IsUnaryTape (ts.workTapes u) L) (huhd : ts.workHeads u = p)
    (hb : IsUnaryTape (ts.workTapes b) m) (hbhd : ts.workHeads b = m) :
    (sqWalkLeft u b).HaltsWith inp t₀ ts (4 * m + 3)
      (setWorkTape (setWorkTape ts b (ts.workTapes b) 0) u (ts.workTapes u) (min L (p + m))) := by
  have hm1 : (workMoveLeft b).HaltsAt inp t₀ ts 1
      (setWorkTape ts b (ts.workTapes b) ((m : ℤ) - 1)) := by
    have hact := haltsAt_workAct b (fun _ sym ↦ (sym, .left)) inp t₀ ts
    dsimp only [workMoveLeft]; dsimp only at hact; convert hact using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = b
      · subst hl; simp [setWorkTape, Function.update_eq_self]
      · simp [setWorkTape]
    · funext l; by_cases hl : l = b
      · subst hl; simp [setWorkTape, hbhd, TapeMove.delta]; omega
      · simp [setWorkTape, hl]
  have hwhile : ∀ rem q t₁, q ≤ L → rem ≤ m →
      (whileLoop (fun _ ws _ ↦ decide (ws b ≠ .blank))
        (seq (ifElse (fun _ ws _ ↦ decide (ws u ≠ .blank)) (workMoveRight u) (noop k))
          (workMoveLeft b))).HaltsWith inp t₁
        (setWorkTape (setWorkTape ts b (ts.workTapes b) ((rem : ℤ) - 1)) u (ts.workTapes u) q)
        (4 * rem + 1)
        (setWorkTape (setWorkTape ts b (ts.workTapes b) (-1)) u (ts.workTapes u)
          (min L (q + rem))) := by
    intro rem
    induction rem with
    | zero =>
      intro q t₁ hqL _
      have hc : decide ((setWorkTape (setWorkTape ts b (ts.workTapes b) (((0 : ℕ) : ℤ) - 1))
          u (ts.workTapes u) q).workTapes b
          ((setWorkTape (setWorkTape ts b (ts.workTapes b) (((0 : ℕ) : ℤ) - 1))
          u (ts.workTapes u) q).workHeads b) ≠ .blank) = false := by
        simp only [workTapes_setWorkTape_ne hne.symm, workTapes_setWorkTape_self,
          workHeads_setWorkTape_ne hne.symm, workHeads_setWorkTape_self, Nat.cast_zero, zero_sub]
        simp [hb.2 (-1) (Or.inl (by omega))]
      rw [show min (L : ℤ) ((q : ℤ) + ((0 : ℕ) : ℤ)) = (q : ℤ) by omega]
      exact ⟨1, by omega, haltsAt_whileLoop_false hc⟩
    | succ rem ih =>
      intro q t₁ hqL hrm
      have hbt : ts.workTapes b (rem : ℤ) ≠ .blank := by
        have h := hb.1 rem (by omega); rw [h]; decide
      have hc : decide ((setWorkTape (setWorkTape ts b (ts.workTapes b) (((rem + 1 : ℕ) : ℤ) - 1))
          u (ts.workTapes u) q).workTapes b
          ((setWorkTape (setWorkTape ts b (ts.workTapes b) (((rem + 1 : ℕ) : ℤ) - 1))
          u (ts.workTapes u) q).workHeads b) ≠ .blank) = true := by
        simp only [workTapes_setWorkTape_ne hne.symm, workTapes_setWorkTape_self,
          workHeads_setWorkTape_ne hne.symm, workHeads_setWorkTape_self]
        rw [show (((rem + 1 : ℕ) : ℤ) - 1) = (rem : ℤ) by omega]
        simp [hbt]
      let q' := min L (q + 1)
      have hif : (ifElse (fun _ ws _ ↦ decide (ws u ≠ .blank))
          (workMoveRight u) (noop k)).HaltsWith inp (t₁ + 1)
          (setWorkTape (setWorkTape ts b (ts.workTapes b) (((rem + 1 : ℕ) : ℤ) - 1))
            u (ts.workTapes u) q) 2
          (setWorkTape (setWorkTape ts b (ts.workTapes b) (((rem + 1 : ℕ) : ℤ) - 1))
            u (ts.workTapes u) q') := by
        rcases Nat.lt_or_eq_of_le hqL with hlt | rfl
        · have hu1 : ts.workTapes u q ≠ .blank := by simp [hu.1 q hlt]
          have hcu : decide ((setWorkTape (setWorkTape ts b (ts.workTapes b)
              (((rem + 1 : ℕ) : ℤ) - 1)) u (ts.workTapes u) q).workTapes u
              ((setWorkTape (setWorkTape ts b (ts.workTapes b) (((rem + 1 : ℕ) : ℤ) - 1))
              u (ts.workTapes u) q).workHeads u) ≠ .blank) = true := by simp [hu1]
          have hmv : (workMoveRight u).HaltsAt inp (t₁ + 1 + 1)
              (setWorkTape (setWorkTape ts b (ts.workTapes b) (((rem + 1 : ℕ) : ℤ) - 1))
                u (ts.workTapes u) q) 1
              (setWorkTape (setWorkTape ts b (ts.workTapes b) (((rem + 1 : ℕ) : ℤ) - 1))
                u (ts.workTapes u) q') := by
            have hact := haltsAt_workAct u (fun _ sym ↦ (sym, .right)) inp (t₁ + 1 + 1)
              (setWorkTape (setWorkTape ts b (ts.workTapes b) (((rem + 1 : ℕ) : ℤ) - 1))
                u (ts.workTapes u) q)
            dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
            refine RATMTapes.ext ?_ ?_ rfl rfl
            · funext l z; by_cases hl : l = u
              · subst hl; simp [setWorkTape, Function.update_eq_self]
              · simp [setWorkTape]
            · funext l; by_cases hl : l = u
              · subst hl
                simp only [workHeads_setWorkTape_self, q', Nat.min_eq_right (Nat.succ_le_of_lt hlt),
                  TapeMove.delta]; omega
              · simp [setWorkTape, hl]
          exact ⟨2, le_rfl, haltsAt_ifElse_true hcu hmv⟩
        · have hu0 : ts.workTapes u q = .blank := hu.2 q (Or.inr le_rfl)
          have hcu : decide ((setWorkTape (setWorkTape ts b (ts.workTapes b)
              (((rem + 1 : ℕ) : ℤ) - 1)) u (ts.workTapes u) q).workTapes u
              ((setWorkTape (setWorkTape ts b (ts.workTapes b) (((rem + 1 : ℕ) : ℤ) - 1))
              u (ts.workTapes u) q).workHeads u) ≠ .blank) = false := by simp [hu0]
          have hnp : (noop k).HaltsAt inp (t₁ + 1 + 1)
              (setWorkTape (setWorkTape ts b (ts.workTapes b) (((rem + 1 : ℕ) : ℤ) - 1))
                u (ts.workTapes u) q) 0
              (setWorkTape (setWorkTape ts b (ts.workTapes b) (((rem + 1 : ℕ) : ℤ) - 1))
                u (ts.workTapes u) q') := by
            have hn := haltsAt_noop inp (t₁ + 1 + 1)
              (setWorkTape (setWorkTape ts b (ts.workTapes b) (((rem + 1 : ℕ) : ℤ) - 1))
                u (ts.workTapes u) q)
            simpa [q', Nat.min_eq_left (Nat.le_succ q)] using hn
          exact ⟨1, by omega, haltsAt_ifElse_false hcu hnp⟩
      rcases hif with ⟨s_if, hs_if, ha_if⟩
      have hml : (workMoveLeft b).HaltsAt inp (t₁ + 1 + s_if)
          (setWorkTape (setWorkTape ts b (ts.workTapes b) (((rem + 1 : ℕ) : ℤ) - 1))
            u (ts.workTapes u) q') 1
          (setWorkTape (setWorkTape ts b (ts.workTapes b) ((rem : ℤ) - 1))
            u (ts.workTapes u) q') := by
        have hact := haltsAt_workAct b (fun _ sym ↦ (sym, .left)) inp (t₁ + 1 + s_if)
          (setWorkTape (setWorkTape ts b (ts.workTapes b) (((rem + 1 : ℕ) : ℤ) - 1))
            u (ts.workTapes u) q')
        dsimp only [workMoveLeft]; dsimp only at hact; convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z; by_cases hl : l = b
          · subst hl; simp [hne.symm, setWorkTape, Function.update_eq_self]
          · by_cases hlu : l = u
            · subst hlu; simp [setWorkTape]
            · simp [setWorkTape]
        · funext l; by_cases hl : l = b
          · subst hl; simp [hne.symm, TapeMove.delta]; omega
          · by_cases hlu : l = u
            · subst hlu; simp [setWorkTape, hne]
            · simp [setWorkTape, hl, hlu]
      obtain ⟨s_rest, hs_rest, ha_rest⟩ := ih q' (t₁ + 1 + (s_if + 1)) (Nat.min_le_left _ _)
        (by omega)
      have hseq := haltsAt_seq ha_if hml
      rw [show min (L : ℤ) ((q' : ℤ) + (rem : ℕ)) =
          min (L : ℤ) ((q : ℤ) + ((rem + 1 : ℕ) : ℤ)) by dsimp only [q']; omega] at ha_rest
      have hrest : (whileLoop (fun _ ws _ ↦ decide (ws b ≠ .blank))
          (seq (ifElse (fun _ ws _ ↦ decide (ws u ≠ .blank)) (workMoveRight u) (noop k))
            (workMoveLeft b))).HaltsAt inp (t₁ + 1 + (s_if + 1))
          (setWorkTape (setWorkTape ts b (ts.workTapes b) ((rem : ℤ) - 1)) u (ts.workTapes u) q')
          s_rest
          (setWorkTape (setWorkTape ts b (ts.workTapes b) (-1)) u (ts.workTapes u)
            (min L (q + (rem + 1)))) := ha_rest
      exact ⟨1 + (s_if + 1) + s_rest, by omega,
        haltsAt_whileLoop_step hc hseq (by simpa [Nat.add_assoc] using hrest)⟩
  obtain ⟨s_w, hs_w, ha_w⟩ := hwhile m p (t₀ + 1) hpL le_rfl
  rw [show (setWorkTape (setWorkTape ts b (ts.workTapes b) ((m : ℤ) - 1)) u (ts.workTapes u) p) =
      setWorkTape ts b (ts.workTapes b) ((m : ℤ) - 1) by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = u
      · subst hl; simp [hne]
      · simp [hl]
    · funext l; by_cases hl : l = u
      · subst hl; simp [hne, huhd]
      · simp [hl]] at ha_w
  have hm2 : (workMoveRight b).HaltsAt inp (t₀ + 1 + s_w)
      (setWorkTape (setWorkTape ts b (ts.workTapes b) (-1)) u (ts.workTapes u) (min L (p + m))) 1
      (setWorkTape (setWorkTape ts b (ts.workTapes b) 0) u (ts.workTapes u) (min L (p + m))) := by
    have hact := haltsAt_workAct b (fun _ sym ↦ (sym, .right)) inp (t₀ + 1 + s_w)
      (setWorkTape (setWorkTape ts b (ts.workTapes b) (-1)) u (ts.workTapes u) (min L (p + m)))
    dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = b
      · subst hl; simp [hne.symm, setWorkTape, Function.update_eq_self]
      · by_cases hlu : l = u
        · subst hlu; simp [setWorkTape]
        · simp [setWorkTape]
    · funext l; by_cases hl : l = b
      · subst hl; simp [hne.symm, TapeMove.delta]
      · by_cases hlu : l = u
        · subst hlu; simp [setWorkTape, hne]
        · simp [setWorkTape, hl, hlu]
  exact ⟨1 + (s_w + 1), by omega,
    haltsAt_seq hm1 (by simpa [Nat.add_assoc] using haltsAt_seq ha_w hm2)⟩

private theorem haltsWith_sqWalkRight {k : ℕ} {u b : Fin k} (hne : u ≠ b)
    (inp : ℕ → RATMSym) (t₀ L m p : ℕ) (hpL : p ≤ L) (ts : RATMTapes k)
    (hu : IsUnaryTape (ts.workTapes u) L)
    (hb : IsUnaryTape (ts.workTapes b) m) :
    (sqWalkRight u b).HaltsWith inp t₀
      (setWorkTape (setWorkTape ts b (ts.workTapes b) 0) u (ts.workTapes u) p) (4 * m + 1)
      (setWorkTape (setWorkTape ts b (ts.workTapes b) m) u (ts.workTapes u) (min L (p + m))) := by
  have hwhile : ∀ rem r q t₁, r + rem = m → q ≤ L →
      (sqWalkRight u b).HaltsWith inp t₁
        (setWorkTape (setWorkTape ts b (ts.workTapes b) r) u (ts.workTapes u) q) (4 * rem + 1)
        (setWorkTape (setWorkTape ts b (ts.workTapes b) m) u (ts.workTapes u)
          (min L (q + rem))) := by
    intro rem
    induction rem with
    | zero =>
      intro r q t₁ hr hqL
      have hrm : r = m := by omega
      subst hrm
      have hc : decide ((setWorkTape (setWorkTape ts b (ts.workTapes b) r) u (ts.workTapes u)
          q).workTapes b ((setWorkTape (setWorkTape ts b (ts.workTapes b) r) u (ts.workTapes u)
          q).workHeads b) ≠ .blank) = false := by
        simp [hne.symm, hb.2 r (Or.inr (Nat.cast_le.mpr le_rfl))]
      rw [Nat.add_zero, show min (L : ℤ) ((q : ℤ) + ((0 : ℕ) : ℤ)) = (q : ℤ) by omega]
      exact ⟨1, by omega, haltsAt_whileLoop_false hc⟩
    | succ rem ih =>
      intro r q t₁ hr hqL
      have hrw : r < m := by omega
      have hbr : ts.workTapes b r ≠ .blank := by simp [hb.1 r hrw]
      have hc : decide ((setWorkTape (setWorkTape ts b (ts.workTapes b) r) u (ts.workTapes u)
          q).workTapes b ((setWorkTape (setWorkTape ts b (ts.workTapes b) r) u (ts.workTapes u)
          q).workHeads b) ≠ .blank) = true := by
        simp [hne.symm, hbr]
      let q' := min L (q + 1)
      have hif : (ifElse (fun _ ws _ ↦ decide (ws u ≠ .blank))
          (workMoveRight u) (noop k)).HaltsWith inp (t₁ + 1)
          (setWorkTape (setWorkTape ts b (ts.workTapes b) r) u (ts.workTapes u) q) 2
          (setWorkTape (setWorkTape ts b (ts.workTapes b) r) u (ts.workTapes u) q') := by
        rcases Nat.lt_or_eq_of_le hqL with hlt | rfl
        · have hu1 : ts.workTapes u q ≠ .blank := by simp [hu.1 q hlt]
          have hcu : decide ((setWorkTape (setWorkTape ts b (ts.workTapes b) r) u
              (ts.workTapes u) q).workTapes u ((setWorkTape (setWorkTape ts b (ts.workTapes b) r)
              u (ts.workTapes u) q).workHeads u) ≠ .blank) = true := by simp [hu1]
          have hmv : (workMoveRight u).HaltsAt inp (t₁ + 1 + 1)
              (setWorkTape (setWorkTape ts b (ts.workTapes b) r) u (ts.workTapes u) q) 1
              (setWorkTape (setWorkTape ts b (ts.workTapes b) r) u (ts.workTapes u) q') := by
            have hact := haltsAt_workAct u (fun _ sym ↦ (sym, .right)) inp (t₁ + 1 + 1)
              (setWorkTape (setWorkTape ts b (ts.workTapes b) r) u (ts.workTapes u) q)
            dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
            refine RATMTapes.ext ?_ ?_ rfl rfl
            · funext l z; by_cases hl : l = u
              · subst hl; simp [setWorkTape, Function.update_eq_self]
              · simp [setWorkTape]
            · funext l; by_cases hl : l = u
              · subst hl
                simp only [workHeads_setWorkTape_self, q', Nat.min_eq_right (Nat.succ_le_of_lt hlt),
                  TapeMove.delta]; omega
              · simp [setWorkTape, hl]
          exact ⟨2, le_rfl, haltsAt_ifElse_true hcu hmv⟩
        · have hu0 : ts.workTapes u q = .blank := hu.2 q (Or.inr le_rfl)
          have hcu : decide ((setWorkTape (setWorkTape ts b (ts.workTapes b) r) u
              (ts.workTapes u) q).workTapes u ((setWorkTape (setWorkTape ts b (ts.workTapes b) r)
              u (ts.workTapes u) q).workHeads u) ≠ .blank) = false := by simp [hu0]
          have hnp : (noop k).HaltsAt inp (t₁ + 1 + 1)
              (setWorkTape (setWorkTape ts b (ts.workTapes b) r) u (ts.workTapes u) q) 0
              (setWorkTape (setWorkTape ts b (ts.workTapes b) r) u (ts.workTapes u) q') := by
            have hn := haltsAt_noop inp (t₁ + 1 + 1)
              (setWorkTape (setWorkTape ts b (ts.workTapes b) r) u (ts.workTapes u) q)
            simpa [q', Nat.min_eq_left (Nat.le_succ q)] using hn
          exact ⟨1, by omega, haltsAt_ifElse_false hcu hnp⟩
      rcases hif with ⟨s_if, hs_if, ha_if⟩
      have hmr : (workMoveRight b).HaltsAt inp (t₁ + 1 + s_if)
          (setWorkTape (setWorkTape ts b (ts.workTapes b) r) u (ts.workTapes u) q') 1
          (setWorkTape (setWorkTape ts b (ts.workTapes b) (r + 1 : ℕ)) u (ts.workTapes u) q') := by
        have hact := haltsAt_workAct b (fun _ sym ↦ (sym, .right)) inp (t₁ + 1 + s_if)
          (setWorkTape (setWorkTape ts b (ts.workTapes b) r) u (ts.workTapes u) q')
        dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z; by_cases hl : l = b
          · subst hl; simp [hne.symm, setWorkTape, Function.update_eq_self]
          · by_cases hlu : l = u
            · subst hlu; simp [setWorkTape]
            · simp [setWorkTape]
        · funext l; by_cases hl : l = b
          · subst hl; simp [hne.symm, TapeMove.delta]
          · by_cases hlu : l = u
            · subst hlu; simp [setWorkTape, hne]
            · simp [setWorkTape, hl, hlu]
      obtain ⟨s_rest, hs_rest, ha_rest⟩ := ih (r + 1) q' (t₁ + 1 + (s_if + 1)) (by omega)
        (Nat.min_le_left _ _)
      have hseq := haltsAt_seq ha_if hmr
      rw [show min (L : ℤ) ((q' : ℤ) + (rem : ℕ)) =
          min (L : ℤ) ((q : ℤ) + ((rem + 1 : ℕ) : ℤ)) by dsimp only [q']; omega] at ha_rest
      dsimp only [sqWalkRight] at ha_rest
      exact ⟨1 + (s_if + 1) + s_rest, by omega,
        haltsAt_whileLoop_step hc hseq (by simpa [Nat.add_assoc] using ha_rest)⟩
  simpa using hwhile m 0 p t₀ (zero_add m) hpL

theorem haltsWith_workUnarySqrt {k : ℕ} {u b : Fin k} (hne : u ≠ b)
    (inp : ℕ → RATMSym) (t₀ L : ℕ) (ts : RATMTapes k)
    (hu : IsUnaryTape (ts.workTapes u) L) (huhd : ts.workHeads u = 0)
    (hbblank : IsBlankTape (ts.workTapes b)) (hbhd : ts.workHeads b = 0) :
    ∃ f_b, IsUnaryTape f_b (Nat.sqrt L) ∧
      (workUnarySqrt u b).HaltsWith inp t₀ ts (29 * L + 18)
        (setWorkTape (setWorkTape ts b f_b 0) u (ts.workTapes u) 0) := by
  let s := Nat.sqrt L
  have hs_sq : s * s ≤ L := Nat.sqrt_le L
  have hlt_sq : L < (s + 1) * (s + 1) := Nat.lt_succ_sqrt L
  let unaryB : ℕ → ℤ → RATMSym := fun m z ↦ if 0 ≤ z ∧ z < (m : ℤ) then .one else .blank
  have hunaryB : ∀ m, IsUnaryTape (unaryB m) m := fun m ↦
    ⟨fun j hj ↦ by dsimp only [unaryB]; split_ifs <;> first | rfl | omega,
     fun z hz ↦ by dsimp only [unaryB]; split_ifs <;> first | rfl | omega⟩
  let st : ℕ → ℕ → RATMTapes k := fun m p ↦
    setWorkTape (setWorkTape ts b (unaryB m) m) u (ts.workTapes u) p
  have hst_hu : ∀ m p, IsUnaryTape ((st m p).workTapes u) L := fun m p ↦ by
    simpa [st] using hu
  have hst_hb : ∀ m p, IsUnaryTape ((st m p).workTapes b) m := fun m p ↦ by
    simpa [st, workTapes_setWorkTape_ne hne.symm] using hunaryB m
  have hst_hdb : ∀ m p, (st m p).workHeads b = (m : ℤ) := fun m p ↦ by
    simp [st, workHeads_setWorkTape_ne hne.symm]
  have hloop : ∀ rem m t₁, m + rem = s →
      (whileLoop (fun _ ws _ ↦ decide (ws u ≠ .blank)) (workUnarySqrtStep u b)).HaltsWith
        inp t₁ (st m (m * m)) (4 * (s * s - m * m) + 13 * (s - m) + 8 * s + 9)
        (st s L) := by
    intro rem
    induction rem with
    | zero =>
      intro m t₁ hm
      have hms : m = s := by omega
      subst hms
      simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add]
      rcases eq_or_lt_of_le hs_sq with heq | hlt
      · have hcu : decide ((st s (s * s)).workTapes u
            ((st s (s * s)).workHeads u) ≠ .blank) = false := by
          simp [st, heq, hu.2 L (Or.inr le_rfl)]
        rw [← heq]
        exact ⟨1, by omega, haltsAt_whileLoop_false hcu⟩
      · have husq : ts.workTapes u ((s * s : ℕ) : ℤ) ≠ .blank := by
          have h := hu.1 (s * s) hlt; rw [h]; decide
        have hcu : decide ((st s (s * s)).workTapes u
            ((st s (s * s)).workHeads u) ≠ .blank) = true := by
          simpa [st, Nat.cast_mul] using husq
        have hwl := haltsWith_sqWalkLeft hne inp (t₁ + 1) L s (s * s) hs_sq (st s (s * s))
          (hst_hu s (s * s)) (by simp [st]) (hst_hb s (s * s)) (hst_hdb s (s * s))
        rcases hwl with ⟨s₁, hs₁, hawl⟩
        have hwr := haltsWith_sqWalkRight hne inp (t₁ + 1 + s₁) L s (min L (s * s + s))
          (Nat.min_le_left _ _) (st s (s * s))
          (hst_hu s (s * s)) (hst_hb s (s * s))
        rcases hwr with ⟨s₂, hs₂, hawr⟩
        have hmin2 : min L (min L (s * s + s) + s) = L := by
          have : s * s + 2 * s ≥ L := by nlinarith [hlt_sq]
          omega
        have hwr_end :
            setWorkTape (setWorkTape (st s (s * s)) b ((st s (s * s)).workTapes b) s) u
              ((st s (s * s)).workTapes u) (min (L : ℤ) ((min L (s * s + s) : ℕ) + (s : ℤ))) =
            st s L := by
          rw [show min (L : ℤ) ((min L (s * s + s) : ℕ) + (s : ℤ)) = (L : ℤ) by omega]
          refine RATMTapes.ext ?_ ?_ rfl rfl
          · funext l z; by_cases hlu : l = u
            · subst hlu; simp [st]
            · by_cases hlb : l = b
              · subst hlb; simp [st, workTapes_setWorkTape_ne hne.symm]
              · simp [st, setWorkTape, hlu, hlb]
          · funext l; by_cases hlu : l = u
            · subst hlu; simp [st]
            · by_cases hlb : l = b
              · subst hlb; simp [st, workHeads_setWorkTape_ne hne.symm]
              · simp [st, setWorkTape, hlu, hlb]
        rw [hwr_end] at hawr
        have hcuL : decide ((st s L).workTapes u ((st s L).workHeads u) ≠ .blank) = false := by
          simp [st, hu.2 L (Or.inr le_rfl)]
        have hnp : (noop k).HaltsAt inp (t₁ + 1 + s₁ + s₂ + 1) (st s L) 0 (st s L) :=
          haltsAt_noop inp _ (st s L)
        have hif : (ifElse (fun _ ws _ ↦ decide (ws u ≠ .blank))
            (seq (workMoveRight u) (workWrite b .one .right)) (noop k)).HaltsAt
            inp (t₁ + 1 + s₁ + s₂) (st s L) 1 (st s L) :=
          haltsAt_ifElse_false hcuL hnp
        have hbody : (workUnarySqrtStep u b).HaltsAt inp (t₁ + 1) (st s (s * s))
            (s₁ + (s₂ + 1)) (st s L) := by
          unfold workUnarySqrtStep
          exact haltsAt_seq hawl (by simpa [Nat.add_assoc] using haltsAt_seq hawr hif)
        have hexit := haltsAt_whileLoop_false (inp := inp) (t₀ := t₁ + 1 + (s₁ + (s₂ + 1)))
          (cond := fun _ ws _ ↦ decide (ws u ≠ .blank)) (A := workUnarySqrtStep u b)
          (ts := st s L) hcuL
        exact ⟨1 + (s₁ + (s₂ + 1)) + 1, by omega, haltsAt_whileLoop_step hcu hbody hexit⟩
    | succ rem ih =>
      intro m t₁ hm
      have hms : m < s := by omega
      have hsq_next : (m + 1) * (m + 1) ≤ L := by
        calc (m + 1) * (m + 1) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ L := hs_sq
      have hm2_lt : m * m < L := by nlinarith
      have hum0 : ts.workTapes u ((m * m : ℕ) : ℤ) ≠ .blank := by
        have h := hu.1 (m * m) hm2_lt; rw [h]; decide
      have hcu0 : decide ((st m (m * m)).workTapes u
          ((st m (m * m)).workHeads u) ≠ .blank) = true := by
        simpa [st, Nat.cast_mul] using hum0
      have hwl := haltsWith_sqWalkLeft hne inp (t₁ + 1) L m (m * m) (le_of_lt hm2_lt) (st m (m * m))
        (hst_hu m (m * m)) (by simp [st]) (hst_hb m (m * m)) (hst_hdb m (m * m))
      rcases hwl with ⟨s₁, hs₁, hawl⟩
      have hwr := haltsWith_sqWalkRight hne inp (t₁ + 1 + s₁) L m (min L (m * m + m))
        (Nat.min_le_left _ _) (st m (m * m))
        (hst_hu m (m * m)) (hst_hb m (m * m))
      rcases hwr with ⟨s₂, hs₂, hawr⟩
      have hlt_mid : m * m + 2 * m < L := by nlinarith
      have hwr_end :
          setWorkTape (setWorkTape (st m (m * m)) b ((st m (m * m)).workTapes b) m) u
            ((st m (m * m)).workTapes u) (min (L : ℤ) ((min L (m * m + m) : ℕ) + (m : ℤ))) =
          st m (m * m + 2 * m) := by
        rw [show min (L : ℤ) ((min L (m * m + m) : ℕ) + (m : ℤ)) = ((m * m + 2 * m : ℕ) : ℤ) by
          omega]
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z; by_cases hlu : l = u
          · subst hlu; simp [st]
          · by_cases hlb : l = b
            · subst hlb; simp [st, workTapes_setWorkTape_ne hne.symm]
            · simp [st, setWorkTape, hlu, hlb]
        · funext l; by_cases hlu : l = u
          · subst hlu; simp [st]
          · by_cases hlb : l = b
            · subst hlb; simp [st, workHeads_setWorkTape_ne hne.symm]
            · simp [st, setWorkTape, hlu, hlb]
      rw [hwr_end] at hawr
      have humid : ts.workTapes u ((m * m + 2 * m : ℕ) : ℤ) ≠ .blank := by
        have h := hu.1 (m * m + 2 * m) hlt_mid; rw [h]; decide
      have hcu1 : decide ((st m (m * m + 2 * m)).workTapes u
          ((st m (m * m + 2 * m)).workHeads u) ≠ .blank) = true := by
        simpa [st, Nat.cast_add, Nat.cast_mul] using humid
      have hmv : (workMoveRight u).HaltsAt inp (t₁ + 1 + s₁ + s₂ + 1) (st m (m * m + 2 * m))
          1 (st m ((m + 1) * (m + 1))) := by
        have hact := haltsAt_workAct u (fun _ sym ↦ (sym, .right)) inp (t₁ + 1 + s₁ + s₂ + 1)
          (st m (m * m + 2 * m))
        dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z; by_cases hlu : l = u
          · subst hlu; simp [st, Function.update_eq_self]
          · by_cases hlb : l = b
            · subst hlb; simp [st, workTapes_setWorkTape_ne hne.symm]
            · simp [st, setWorkTape, hlu, hlb]
        · funext l; by_cases hlu : l = u
          · subst hlu; simp [st, TapeMove.delta]; ring
          · by_cases hlb : l = b
            · subst hlb; simp [st, workHeads_setWorkTape_ne hne.symm]
            · simp [st, setWorkTape, hlu, hlb]
      have hwr_b : (workWrite b .one .right).HaltsAt inp (t₁ + 1 + s₁ + s₂ + 1 + 1)
          (st m ((m + 1) * (m + 1))) 1 (st (m + 1) ((m + 1) * (m + 1))) := by
        have hact := haltsAt_workAct b (fun _ _ ↦ (.one, .right)) inp
          (t₁ + 1 + s₁ + s₂ + 1 + 1) (st m ((m + 1) * (m + 1)))
        dsimp only [workWrite]; dsimp only at hact; convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z; by_cases hlu : l = u
          · subst hlu; simp [st, hne]
          · by_cases hlb : l = b
            · subst hlb
              simp only [st, workTapes_setWorkTape_ne hne.symm, workTapes_setWorkTape_self,
                workHeads_setWorkTape_ne hne.symm, workHeads_setWorkTape_self]
              by_cases hz : z = (m : ℤ)
              · subst hz; simp [Function.update, unaryB]
              · simp only [Function.update_of_ne hz, unaryB]
                split_ifs <;> first | rfl | omega
            · simp [st, setWorkTape, hlu, hlb]
        · funext l; by_cases hlu : l = u
          · subst hlu; simp [st, hne]
          · by_cases hlb : l = b
            · subst hlb; simp [st, workHeads_setWorkTape_ne hne.symm, TapeMove.delta]
            · simp [st, setWorkTape, hlu, hlb]
      have hif : (ifElse (fun _ ws _ ↦ decide (ws u ≠ .blank))
          (seq (workMoveRight u) (workWrite b .one .right)) (noop k)).HaltsAt
          inp (t₁ + 1 + s₁ + s₂) (st m (m * m + 2 * m)) 3 (st (m + 1) ((m + 1) * (m + 1))) :=
        haltsAt_ifElse_true hcu1 (haltsAt_seq hmv hwr_b)
      have hbody : (workUnarySqrtStep u b).HaltsAt inp (t₁ + 1) (st m (m * m))
          (s₁ + (s₂ + 3)) (st (m + 1) ((m + 1) * (m + 1))) := by
        unfold workUnarySqrtStep
        exact haltsAt_seq hawl (by simpa [Nat.add_assoc] using haltsAt_seq hawr hif)
      obtain ⟨s_next, hs_next, ha_next⟩ := ih (m + 1) (t₁ + 1 + (s₁ + (s₂ + 3))) (by omega)
      have hbd : 1 + (s₁ + (s₂ + 3)) + s_next ≤
          4 * (s * s - m * m) + 13 * (s - m) + 8 * s + 9 := by
        have hsq_diff : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
        have hle_sq : (m + 1) * (m + 1) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
        have hle_m : m * m ≤ (m + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      exact ⟨1 + (s₁ + (s₂ + 3)) + s_next, hbd, haltsAt_whileLoop_step hcu0 hbody ha_next⟩
  have hst0 : st 0 0 = ts := by
    dsimp only [st]
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hlu : l = u
      · subst hlu; simp
      · by_cases hlb : l = b
        · subst hlb
          simp only [workTapes_setWorkTape_ne hne.symm, workTapes_setWorkTape_self, unaryB]
          rw [show (if 0 ≤ z ∧ z < ((0 : ℕ) : ℤ) then RATMSym.one else RATMSym.blank) = .blank by
            split_ifs <;> first | rfl | omega]
          exact (hbblank z).symm
        · simp [setWorkTape, hlu, hlb]
    · funext l; by_cases hlu : l = u
      · subst hlu; simp [huhd]
      · by_cases hlb : l = b
        · subst hlb; simp [workHeads_setWorkTape_ne hne.symm, hbhd]
        · simp [setWorkTape, hlu, hlb]
  obtain ⟨s₁, hs₁, ha₁⟩ := hloop s 0 t₀ (zero_add s)
  rw [hst0] at ha₁
  have hrw_u := haltsWith_rewindAnyWork u inp (t₀ + s₁) L L le_rfl (st s L)
    (fun j hj ↦ by simp [st, hu.1 j hj])
    (by simp [st, hu.2 (-1) (Or.inl (by omega))])
    (by simp [st, hu.2 L (Or.inr le_rfl)])
    (by simp [st])
  rcases hrw_u with ⟨s₂, hs₂, ha₂⟩
  have hrw_b := haltsWith_rewindFromEndWork b inp (t₀ + s₁ + s₂) s
    (setWorkTape (st s L) u ((st s L).workTapes u) 0)
    (fun j hj ↦ by simp [st, workTapes_setWorkTape_ne hne.symm, (hunaryB s).1 j hj])
    (by simp [st, workTapes_setWorkTape_ne hne.symm, (hunaryB s).2 (-1) (Or.inl (by omega))])
    (by simp [st, workHeads_setWorkTape_ne hne.symm])
  rcases hrw_b with ⟨s₃, hs₃, ha₃⟩
  have hfin :
      setWorkTape (setWorkTape (st s L) u ((st s L).workTapes u) 0) b
        ((setWorkTape (st s L) u ((st s L).workTapes u) 0).workTapes b) 0 =
      setWorkTape (setWorkTape ts b (unaryB s) 0) u (ts.workTapes u) 0 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hlu : l = u
      · subst hlu; simp [st, workTapes_setWorkTape_ne hne]
      · by_cases hlb : l = b
        · subst hlb; simp [st, workTapes_setWorkTape_ne hne.symm]
        · simp [st, setWorkTape, hlu, hlb]
    · funext l; by_cases hlu : l = u
      · subst hlu; simp [st, workHeads_setWorkTape_ne hne]
      · by_cases hlb : l = b
        · subst hlb; simp [st, workHeads_setWorkTape_ne hne.symm]
        · simp [st, setWorkTape, hlu, hlb]
  rw [hfin] at ha₃
  have hs_le_L : s ≤ L := Nat.sqrt_le_self L
  have htot : s₁ + (s₂ + s₃) ≤ 29 * L + 18 := by
    have hs0 : 4 * (s * s - 0 * 0) + 13 * (s - 0) + 8 * s + 9 = 4 * (s * s) + 21 * s + 9 := by
      omega
    omega
  refine ⟨unaryB s, hunaryB s, s₁ + (s₂ + s₃), htot, ?_⟩
  unfold workUnarySqrt
  exact haltsAt_seq ha₁ (by simpa [Nat.add_assoc] using haltsAt_seq ha₂ ha₃)

theorem haltsWith_workUnarySqrtMax1 {k : ℕ} {u b : Fin k} (hne : u ≠ b)
    (inp : ℕ → RATMSym) (t₀ L : ℕ) (ts : RATMTapes k)
    (hu : IsUnaryTape (ts.workTapes u) L) (huhd : ts.workHeads u = 0)
    (hbblank : IsBlankTape (ts.workTapes b)) (hbhd : ts.workHeads b = 0) :
    ∃ f_b, IsUnaryTape f_b (max 1 (Nat.sqrt L)) ∧
      (workUnarySqrtMax1 u b).HaltsWith inp t₀ ts (29 * L + 22)
        (setWorkTape (setWorkTape ts b f_b 0) u (ts.workTapes u) 0) := by
  obtain ⟨f_b, hfb, s₁, hs₁, ha₁⟩ := haltsWith_workUnarySqrt hne inp t₀ L ts hu huhd hbblank hbhd
  by_cases hs0 : Nat.sqrt L = 0
  · have hcb : decide ((setWorkTape (setWorkTape ts b f_b 0) u (ts.workTapes u) 0).workTapes b
        ((setWorkTape (setWorkTape ts b f_b 0) u (ts.workTapes u) 0).workHeads b) = .blank) =
        true := by
      simp [hne.symm, hfb.2 0 (Or.inr (by omega))]
    let f_b' := Function.update f_b 0 .one
    have hfb' : IsUnaryTape f_b' 1 := by
      refine ⟨fun j hj ↦ ?_, fun z hz ↦ ?_⟩
      · have hj0 : j = 0 := by omega
        subst hj0; simp [f_b']
      · have hz0 : z ≠ 0 := by omega
        simp only [f_b', Function.update_of_ne hz0]
        exact hfb.2 z (by omega)
    have hwr : (workWrite b .one .stay).HaltsAt inp (t₀ + s₁ + 1)
        (setWorkTape (setWorkTape ts b f_b 0) u (ts.workTapes u) 0) 1
        (setWorkTape (setWorkTape ts b f_b' 0) u (ts.workTapes u) 0) := by
      have hact := haltsAt_workAct b (fun _ _ ↦ (.one, .stay)) inp (t₀ + s₁ + 1)
        (setWorkTape (setWorkTape ts b f_b 0) u (ts.workTapes u) 0)
      dsimp only [workWrite]; dsimp only at hact; convert hact using 1
      refine RATMTapes.ext ?_ ?_ rfl rfl
      · funext l z; by_cases hlu : l = u
        · subst hlu; simp [hne]
        · by_cases hlb : l = b
          · subst hlb; simp [hne.symm, f_b']
          · simp [setWorkTape, hlu, hlb]
      · funext l; by_cases hlu : l = u
        · subst hlu; simp [hne]
        · by_cases hlb : l = b
          · subst hlb; simp [hne.symm, TapeMove.delta]
          · simp [setWorkTape, hlu, hlb]
    have hmax : max 1 (Nat.sqrt L) = 1 := by omega
    rw [hmax]
    exact ⟨f_b', hfb', s₁ + 2, by omega, haltsAt_seq ha₁ (haltsAt_ifElse_true hcb hwr)⟩
  · have hpos : 0 < Nat.sqrt L := Nat.pos_of_ne_zero hs0
    have hfb0 : f_b 0 ≠ .blank := by
      have h : f_b 0 = .one := by simpa using hfb.1 0 hpos
      rw [h]; decide
    have hcb : decide ((setWorkTape (setWorkTape ts b f_b 0) u (ts.workTapes u) 0).workTapes b
        ((setWorkTape (setWorkTape ts b f_b 0) u (ts.workTapes u) 0).workHeads b) = .blank) =
        false := by
      simp [hne.symm, hfb0]
    have hnp := haltsAt_noop inp (t₀ + s₁ + 1)
      (setWorkTape (setWorkTape ts b f_b 0) u (ts.workTapes u) 0)
    have hmax : max 1 (Nat.sqrt L) = Nat.sqrt L := by omega
    rw [hmax]
    exact ⟨f_b, hfb, s₁ + 1, by omega, haltsAt_seq ha₁ (haltsAt_ifElse_false hcb hnp)⟩

end TMBlock

end Papers.lipics_mfcs_2024_10
