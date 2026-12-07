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

public import «Papers».lipics_mfcs_2024_10.DlogtimeTileOps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Binary Doubling, Chunk Extraction, and Unequal-Width Addition TM Blocks

Extends `DlogtimeTileOps` with:
- `workBinDouble`: doubles a binary work tape `src` (`w_s` bits) into blank `dst` (`w_s + 1` bits).
- `copyNextChunk`: extracts a `w`-bit chunk at the current head of `src` into blank `dst`,
  advancing `src` by `w`.
- `workBinAdd`: adds binary tapes `a` (`wa` bits) and `b` (`wb` bits) into blank `dst`
  (`max wa wb + 1` bits) using blank scratch `carry`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

namespace TMBlock

private theorem workTapes_setWorkTape_eq {k : ℕ} (ts : RATMTapes k) (i : Fin k)
    (t : ℤ → RATMSym) (h : ℤ) (j : Fin k) :
    (setWorkTape ts i t h).workTapes j = if j = i then t else ts.workTapes j := by
  by_cases hij : j = i
  · subst hij; simp [workTapes_setWorkTape_self]
  · rw [workTapes_setWorkTape_ne hij]; simp [hij]

private theorem workHeads_setWorkTape_eq {k : ℕ} (ts : RATMTapes k) (i : Fin k)
    (t : ℤ → RATMSym) (h : ℤ) (j : Fin k) :
    (setWorkTape ts i t h).workHeads j = if j = i then h else ts.workHeads j := by
  by_cases hij : j = i
  · subst hij; simp [workHeads_setWorkTape_self]
  · rw [workHeads_setWorkTape_ne hij]; simp [hij]

/-! ### Binary Doubling (`workBinDouble`) -/

/-- Double binary tape `src` (`IsBinTape _ w_s x`, head `0`) onto blank `dst` (`IsBinTape _
(w_s + 1) (2 * x)`), rewinding both to head `0`. Runs in `≤ 6 * w_s + 12` steps. -/
@[expose] def workBinDouble {k : ℕ} (src dst : Fin k) : TMBlock k :=
  seq (workWrite dst .zero .right)
    (seq (whileLoop (fun _ ws _ ↦ decide (ws src ≠ .blank))
      (workAct2 src dst (fun _ s _ ↦ ((s, .right), (s, .right)))))
      (seq (rewindFromEndWork src) (rewindFromEndWork dst)))

theorem haltsWith_workBinDouble {k : ℕ} {src dst : Fin k} (hne : src ≠ dst)
    (inp : ℕ → RATMSym) (t₀ w_s x : ℕ) (ts : RATMTapes k)
    (hsrc : IsBinTape (ts.workTapes src) w_s x) (hshd : ts.workHeads src = 0)
    (hdblank : IsBlankTape (ts.workTapes dst)) (hdhd : ts.workHeads dst = 0) :
    ∃ f_d, IsBinTape f_d (w_s + 1) (2 * x) ∧
      (workBinDouble src dst).HaltsWith inp t₀ ts (6 * w_s + 12)
        (setWorkTape (setWorkTape ts dst f_d 0) src (ts.workTapes src) 0) := by
  let partF : ℕ → ℤ → RATMSym := fun r z ↦
    if z = 0 then .zero
    else if 1 ≤ z ∧ z ≤ (r : ℤ) then ts.workTapes src (z - 1) else .blank
  have hnon : ∀ j : ℕ, j < w_s → ts.workTapes src j ≠ .blank := fun j hj ↦ by
    rcases hsrc.1 j hj with h | h <;> simp [h]
  have hw0 : (workWrite dst .zero .right).HaltsAt inp t₀ ts 1
      (setWorkTape (setWorkTape ts dst (partF 0) 1) src (ts.workTapes src) 0) := by
    have hact := haltsAt_workAct dst (fun _ _ ↦ (.zero, .right)) inp t₀ ts
    dsimp only [workWrite]; dsimp only at hact; convert hact using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hls : l = src
      · subst hls; simp [workTapes_setWorkTape_ne hne]
      · by_cases hld : l = dst
        · subst hld
          simp only [workTapes_setWorkTape_ne hne.symm, workTapes_setWorkTape_self, hdhd, partF]
          by_cases hz : z = 0
          · subst hz; simp [Function.update]
          · rw [Function.update_of_ne hz]
            split_ifs <;> first | omega | exact (hdblank z).symm
        · simp [setWorkTape, hls, hld]
    · funext l; by_cases hls : l = src
      · subst hls; simp [workHeads_setWorkTape_ne hne, hshd]
      · by_cases hld : l = dst
        · subst hld; simp [workHeads_setWorkTape_ne hne.symm, hdhd, TapeMove.delta]
        · simp [setWorkTape, hls, hld]
  have hwhile : ∀ m r t₁, r + m = w_s →
      (whileLoop (fun _ ws _ ↦ decide (ws src ≠ .blank))
        (workAct2 src dst (fun _ s _ ↦ ((s, .right), (s, .right))))).HaltsAt inp t₁
        (setWorkTape (setWorkTape ts dst (partF r) (r + 1 : ℕ)) src (ts.workTapes src) r)
        (2 * m + 1)
        (setWorkTape (setWorkTape ts dst (partF w_s) (w_s + 1 : ℕ)) src
          (ts.workTapes src) w_s) := by
    intro m
    induction m with
    | zero =>
      intro r t₁ hr
      have hrw : r = w_s := by omega
      subst hrw
      exact haltsAt_whileLoop_false (by simp [hsrc.2.1 r (Or.inr (Nat.cast_le.mpr le_rfl))])
    | succ m ih =>
      intro r t₁ hr; have hrw : r < w_s := by omega
      have hcond : decide ((setWorkTape (setWorkTape ts dst (partF r) (r + 1 : ℕ)) src
          (ts.workTapes src) r).workTapes src
          ((setWorkTape (setWorkTape ts dst (partF r) (r + 1 : ℕ)) src
          (ts.workTapes src) r).workHeads src) ≠ .blank) = true := by
        simp [hnon r hrw]
      have hbody : (workAct2 src dst (fun _ s _ ↦ ((s, .right), (s, .right)))).HaltsAt
          inp (t₁ + 1)
          (setWorkTape (setWorkTape ts dst (partF r) (r + 1 : ℕ)) src (ts.workTapes src) r) 1
          (setWorkTape (setWorkTape ts dst (partF (r + 1)) (r + 1 + 1 : ℕ)) src
            (ts.workTapes src) (r + 1 : ℕ)) := by
        have hact := haltsAt_workAct2 hne (fun _ s _ ↦ ((s, .right), (s, .right)))
          inp (t₁ + 1)
          (setWorkTape (setWorkTape ts dst (partF r) (r + 1 : ℕ)) src (ts.workTapes src) r)
        dsimp only at hact; convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z; by_cases hls : l = src
          · subst hls
            simp only [workTapes_setWorkTape_self, workTapes_setWorkTape_ne hne,
              workHeads_setWorkTape_self, Function.update_eq_self]
          · by_cases hld : l = dst
            · subst hld
              simp only [workTapes_setWorkTape_ne hne.symm, workTapes_setWorkTape_self,
                workHeads_setWorkTape_ne hne.symm, workHeads_setWorkTape_self, partF]
              by_cases hz : z = ((r + 1 : ℕ) : ℤ)
              · subst hz
                simp only [Function.update_self, Nat.cast_add, Nat.cast_one]
                split_ifs with h0 h12
                · omega
                · congr 1; omega
                · omega
              · rw [Function.update_of_ne hz]
                split_ifs with h0 h1 h2 <;> first | rfl | omega
            · simp only [workTapes_setWorkTape_ne hls, workTapes_setWorkTape_ne hld]
        · funext l; by_cases hls : l = src
          · subst hls
            simp only [workHeads_setWorkTape_ne hne, workHeads_setWorkTape_ne hne.symm,
              workHeads_setWorkTape_self, TapeMove.delta]; push_cast; rfl
          · by_cases hld : l = dst
            · subst hld
              simp only [workHeads_setWorkTape_self, workHeads_setWorkTape_ne hne.symm,
                TapeMove.delta]; push_cast; ring
            · simp only [workHeads_setWorkTape_ne hls, workHeads_setWorkTape_ne hld]
      have hwh := ih (r + 1) (t₁ + 1 + 1) (by omega)
      have hstep := haltsAt_whileLoop_step hcond hbody hwh
      have hst : 1 + 1 + (2 * m + 1) = 2 * (m + 1) + 1 := by omega
      rwa [hst] at hstep
  have h1 := hwhile w_s 0 t₀.succ (zero_add w_s)
  simp only [Nat.zero_add, Nat.cast_zero] at h1
  let ts1 := setWorkTape (setWorkTape ts dst (partF w_s) (w_s + 1 : ℕ)) src (ts.workTapes src) w_s
  have hrewS := haltsWith_rewindFromEndWork src inp (t₀ + 1 + (2 * w_s + 1)) w_s ts1
    (fun j hj ↦ by simp [ts1, hnon j hj])
    (by simp [ts1, hsrc.2.1 (-1) (Or.inl (by omega))])
    (by simp [ts1])
  have hts2 : setWorkTape ts1 src (ts1.workTapes src) 0 =
      setWorkTape (setWorkTape ts dst (partF w_s) (w_s + 1 : ℕ)) src (ts.workTapes src) 0 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = src <;> simp [ts1, hl]
    · funext l; by_cases hl : l = src <;> simp [ts1, hl]
  rw [hts2] at hrewS
  rcases hrewS with ⟨s₂, hs₂, harewS⟩
  have hpartD_non : ∀ j : ℕ, j < w_s + 1 → partF w_s j ≠ .blank := fun j hj ↦ by
    dsimp only [partF]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · split_ifs with h0 h1
      · omega
      · have hsub : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
        rw [hsub]; exact hnon (j - 1) (by omega)
      · omega
  have hrewD := haltsWith_rewindFromEndWork dst inp (t₀ + 1 + (2 * w_s + 1) + s₂) (w_s + 1)
    (setWorkTape (setWorkTape ts dst (partF w_s) (w_s + 1 : ℕ)) src (ts.workTapes src) 0)
    (fun j hj ↦ by
      simp only [workTapes_setWorkTape_ne hne.symm, workTapes_setWorkTape_self]
      exact hpartD_non j hj)
    (by simp only [workTapes_setWorkTape_ne hne.symm, workTapes_setWorkTape_self, partF]
        split_ifs <;> first | rfl | omega)
    (by simp [workHeads_setWorkTape_ne hne.symm])
  rcases hrewD with ⟨s₃, hs₃, harewD⟩
  have hts3 :
      setWorkTape (setWorkTape (setWorkTape ts dst (partF w_s) (w_s + 1 : ℕ)) src
        (ts.workTapes src) 0) dst
        ((setWorkTape (setWorkTape ts dst (partF w_s) (w_s + 1 : ℕ)) src
          (ts.workTapes src) 0).workTapes dst) 0 =
      setWorkTape (setWorkTape ts dst (partF w_s) 0) src (ts.workTapes src) 0 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hls : l = src
      · subst hls; simp [workTapes_setWorkTape_ne hne]
      · by_cases hld : l = dst
        · subst hld; simp [workTapes_setWorkTape_ne hne.symm]
        · simp [setWorkTape, hls, hld]
    · funext l; by_cases hls : l = src
      · subst hls; simp [workHeads_setWorkTape_ne hne]
      · by_cases hld : l = dst
        · subst hld; simp [workHeads_setWorkTape_ne hne.symm]
        · simp [setWorkTape, hls, hld]
  rw [hts3] at harewD
  have hbin : IsBinTape (partF w_s) (w_s + 1) (2 * x) := by
    refine ⟨fun j hj ↦ ?_, fun z hz ↦ ?_, ?_⟩
    · dsimp only [partF]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · split_ifs with h0 h1
        · omega
        · have hsub : ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) := by omega
          rw [hsub]; exact hsrc.1 (j - 1) (by omega)
        · omega
    · dsimp only [partF]; split_ifs <;> first | rfl | omega
    · rw [Finset.sum_range_succ']
      have h0 : (if partF w_s ((0 : ℕ) : ℤ) = .one then 1 else 0) * 2 ^ 0 = 0 := by
        simp [partF]
      rw [h0, Nat.add_zero, ← hsrc.2.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjw : j < w_s := Finset.mem_range.mp hj
      have hjv : partF w_s ((j + 1 : ℕ) : ℤ) = ts.workTapes src (j : ℤ) := by
        dsimp only [partF]
        split_ifs with h0 h1
        · omega
        · congr 1; omega
        · omega
      rw [hjv]; ring
  exact ⟨partF w_s, hbin, 1 + (2 * w_s + 1 + (s₂ + s₃)), by omega,
    haltsAt_seq hw0 (by simpa [Nat.add_assoc] using haltsAt_seq h1 (haltsAt_seq harewS harewD))⟩

/-! ### Chunk Extraction (`copyNextChunk`) -/

/-- Read `w` bits starting at `src`'s current head `off` (using unary counter `u` of length `w`
at head `0`) onto blank `dst` (at head `0`), rewinding `u` and `dst` to `0` and advancing `src`'s
head to `off + w`. Runs in `≤ 9 * w + 9` steps. -/
@[expose] def copyNextChunk {k : ℕ} (u src dst : Fin k) : TMBlock k :=
  seq (whileLoop (fun _ ws _ ↦ decide (ws u ≠ .blank))
    (seq (ifElse (fun _ ws _ ↦ decide (ws src = .one))
      (workWrite dst .one .right) (workWrite dst .zero .right))
      (seq (workMoveRight src) (workMoveRight u))))
    (seq (rewindFromEndWork u) (rewindFromEndWork dst))

theorem haltsWith_copyNextChunk {k : ℕ} {u src dst : Fin k}
    (hus : u ≠ src) (hud : u ≠ dst) (hsd : src ≠ dst)
    (inp : ℕ → RATMSym) (t₀ w off W_s : ℕ) (hoff : off + w ≤ W_s) (ts : RATMTapes k)
    (hu : IsUnaryTape (ts.workTapes u) w) (huhd : ts.workHeads u = 0)
    (hsrc_bin : ∀ j : ℕ, j < W_s → ts.workTapes src j = .zero ∨ ts.workTapes src j = .one)
    (hshd : ts.workHeads src = off)
    (hdblank : IsBlankTape (ts.workTapes dst)) (hdhd : ts.workHeads dst = 0) :
    ∃ f_d, IsBinTape f_d w
      (∑ j ∈ Finset.range w, (if ts.workTapes src ((off + j : ℕ) : ℤ) = .one then 1 else 0) *
        2 ^ j) ∧
      (copyNextChunk u src dst).HaltsWith inp t₀ ts (9 * w + 9)
        (setWorkTape (setWorkTape (setWorkTape ts dst f_d 0) src (ts.workTapes src)
          (off + w : ℕ)) u (ts.workTapes u) 0) := by
  let partD : ℕ → ℤ → RATMSym := fun r z ↦
    if 0 ≤ z ∧ z < (r : ℤ) then ts.workTapes src ((off : ℤ) + z) else .blank
  let mkS : ℕ → RATMTapes k := fun r ↦
    setWorkTape (setWorkTape (setWorkTape ts dst (partD r) r) src (ts.workTapes src) (off + r : ℕ))
      u (ts.workTapes u) r
  have hwhile : ∀ rem r t₁, r + rem = w →
      (whileLoop (fun _ ws _ ↦ decide (ws u ≠ .blank))
        (seq (ifElse (fun _ ws _ ↦ decide (ws src = .one))
          (workWrite dst .one .right) (workWrite dst .zero .right))
          (seq (workMoveRight src) (workMoveRight u)))).HaltsAt inp t₁ (mkS r)
        (5 * rem + 1) (mkS w) := by
    intro rem
    induction rem with
    | zero =>
      intro r t₁ hr
      have hrw : r = w := by omega
      subst hrw
      exact haltsAt_whileLoop_false (by simp [mkS, hu.2 r (Or.inr le_rfl)])
    | succ rem ih =>
      intro r t₁ hr
      have hrw : r < w := by omega
      have hcu : decide ((mkS r).workTapes u ((mkS r).workHeads u) ≠ .blank) = true := by
        have h1 : ts.workTapes u r ≠ .blank := by have h := hu.1 r hrw; rw [h]; decide
        simpa [mkS] using h1
      have hs_bin := hsrc_bin (off + r) (by omega)
      have hif : (ifElse (fun _ ws _ ↦ decide (ws src = .one))
          (workWrite dst .one .right) (workWrite dst .zero .right)).HaltsAt inp (t₁ + 1)
          (mkS r) 2
          (setWorkTape (setWorkTape (setWorkTape ts dst (partD (r + 1)) (r + 1 : ℕ)) src
            (ts.workTapes src) (off + r : ℕ)) u (ts.workTapes u) r) := by
        rcases hs_bin with hs0 | hs1
        · have hs0' : ts.workTapes src ((off : ℤ) + (r : ℤ)) = .zero := by
            simpa [Nat.cast_add] using hs0
          have hcs : decide ((mkS r).workTapes src ((mkS r).workHeads src) = .one) = false := by
            simp [mkS, workTapes_setWorkTape_ne hus.symm, workHeads_setWorkTape_ne hus.symm, hs0']
          have hwr : (workWrite dst .zero .right).HaltsAt inp (t₁ + 1 + 1) (mkS r) 1
              (setWorkTape (setWorkTape (setWorkTape ts dst (partD (r + 1)) (r + 1 : ℕ)) src
                (ts.workTapes src) (off + r : ℕ)) u (ts.workTapes u) r) := by
            have hact := haltsAt_workAct dst (fun _ _ ↦ (.zero, .right)) inp (t₁ + 1 + 1) (mkS r)
            dsimp only [workWrite]; dsimp only at hact; convert hact using 1
            refine RATMTapes.ext ?_ ?_ rfl rfl
            · funext l z
              by_cases hlu : l = u
              · subst hlu; simp [mkS, hud]
              · by_cases hls : l = src
                · subst hls; simp [mkS, hlu, hsd]
                · by_cases hld : l = dst
                  · subst hld
                    simp only [mkS, workTapes_setWorkTape_eq, workHeads_setWorkTape_eq, hlu, hls,
                      ↓reduceIte]
                    by_cases hz : z = (r : ℤ)
                    · subst hz; rw [Function.update_self]; simp [partD, hs0'.symm]
                    · rw [Function.update_of_ne hz]; dsimp only [partD]
                      split_ifs <;> first | rfl | omega
                  · simp [mkS, hlu, hls, hld]
            · funext l
              simp only [mkS, workHeads_setWorkTape_eq, TapeMove.delta]
              by_cases hlu : l = u
              · subst hlu; simp [hud]
              · by_cases hls : l = src
                · subst hls; simp [hlu, hsd]
                · by_cases hld : l = dst
                  · subst hld; simp [hlu, hls]
                  · simp [hlu, hls, hld]
          exact haltsAt_ifElse_false hcs hwr
        · have hs1' : ts.workTapes src ((off : ℤ) + (r : ℤ)) = .one := by
            simpa [Nat.cast_add] using hs1
          have hcs : decide ((mkS r).workTapes src ((mkS r).workHeads src) = .one) = true := by
            simp [mkS, workTapes_setWorkTape_ne hus.symm, workHeads_setWorkTape_ne hus.symm, hs1']
          have hwr : (workWrite dst .one .right).HaltsAt inp (t₁ + 1 + 1) (mkS r) 1
              (setWorkTape (setWorkTape (setWorkTape ts dst (partD (r + 1)) (r + 1 : ℕ)) src
                (ts.workTapes src) (off + r : ℕ)) u (ts.workTapes u) r) := by
            have hact := haltsAt_workAct dst (fun _ _ ↦ (.one, .right)) inp (t₁ + 1 + 1) (mkS r)
            dsimp only [workWrite]; dsimp only at hact; convert hact using 1
            refine RATMTapes.ext ?_ ?_ rfl rfl
            · funext l z
              by_cases hlu : l = u
              · subst hlu; simp [mkS, hud]
              · by_cases hls : l = src
                · subst hls; simp [mkS, hlu, hsd]
                · by_cases hld : l = dst
                  · subst hld
                    simp only [mkS, workTapes_setWorkTape_eq, workHeads_setWorkTape_eq, hlu, hls,
                      ↓reduceIte]
                    by_cases hz : z = (r : ℤ)
                    · subst hz; rw [Function.update_self]; simp [partD, hs1'.symm]
                    · rw [Function.update_of_ne hz]; dsimp only [partD]
                      split_ifs <;> first | rfl | omega
                  · simp [mkS, hlu, hls, hld]
            · funext l
              simp only [mkS, workHeads_setWorkTape_eq, TapeMove.delta]
              by_cases hlu : l = u
              · subst hlu; simp [hud]
              · by_cases hls : l = src
                · subst hls; simp [hlu, hsd]
                · by_cases hld : l = dst
                  · subst hld; simp [hlu, hls]
                  · simp [hlu, hls, hld]
          exact haltsAt_ifElse_true hcs hwr
      have hms : (workMoveRight src).HaltsAt inp (t₁ + 1 + 2)
          (setWorkTape (setWorkTape (setWorkTape ts dst (partD (r + 1)) (r + 1 : ℕ)) src
            (ts.workTapes src) (off + r : ℕ)) u (ts.workTapes u) r) 1
          (setWorkTape (setWorkTape (setWorkTape ts dst (partD (r + 1)) (r + 1 : ℕ)) src
            (ts.workTapes src) (off + (r + 1) : ℕ)) u (ts.workTapes u) r) := by
        have hact := haltsAt_workAct src (fun _ sym ↦ (sym, .right)) inp (t₁ + 1 + 2)
          (setWorkTape (setWorkTape (setWorkTape ts dst (partD (r + 1)) (r + 1 : ℕ)) src
            (ts.workTapes src) (off + r : ℕ)) u (ts.workTapes u) r)
        dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hlu : l = u
          · subst hlu; simp [workTapes_setWorkTape_eq, hus, Function.update_eq_self]
          · by_cases hls : l = src
            · subst hls; simp [hus.symm, Function.update_eq_self]
            · by_cases hld : l = dst
              · subst hld; simp [workTapes_setWorkTape_eq, hlu, hls]
              · simp [workTapes_setWorkTape_eq, hlu, hls, hld]
        · funext l
          simp only [workHeads_setWorkTape_eq, TapeMove.delta]
          by_cases hlu : l = u
          · subst hlu; simp [hus]
          · by_cases hls : l = src
            · subst hls; simp [hus.symm]; ring
            · by_cases hld : l = dst
              · subst hld; simp [hlu, hls]
              · simp [hlu, hls, hld]
      have hmu : (workMoveRight u).HaltsAt inp (t₁ + 1 + 2 + 1)
          (setWorkTape (setWorkTape (setWorkTape ts dst (partD (r + 1)) (r + 1 : ℕ)) src
            (ts.workTapes src) (off + (r + 1) : ℕ)) u (ts.workTapes u) r) 1
          (mkS (r + 1)) := by
        have hact := haltsAt_workAct u (fun _ sym ↦ (sym, .right)) inp (t₁ + 1 + 2 + 1)
          (setWorkTape (setWorkTape (setWorkTape ts dst (partD (r + 1)) (r + 1 : ℕ)) src
            (ts.workTapes src) (off + (r + 1) : ℕ)) u (ts.workTapes u) r)
        dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hlu : l = u
          · subst hlu; simp [mkS, Function.update_eq_self]
          · by_cases hls : l = src
            · subst hls; simp [mkS, hlu]
            · by_cases hld : l = dst
              · subst hld; simp [mkS, hlu, hls]
              · simp [mkS, hlu, hls, hld]
        · funext l
          simp only [mkS, workHeads_setWorkTape_eq, TapeMove.delta]
          by_cases hlu : l = u
          · subst hlu; simp
          · by_cases hls : l = src
            · subst hls; simp [hlu]
            · by_cases hld : l = dst
              · subst hld; simp [hlu, hls]
              · simp [hlu, hls, hld]
      have hbody := haltsAt_seq hif (by simpa [Nat.add_assoc] using haltsAt_seq hms hmu)
      have hwh := ih (r + 1) (t₁ + 1 + 4) (by omega)
      have hstep := haltsAt_whileLoop_step hcu hbody (by simpa [Nat.add_assoc] using hwh)
      have hst : 1 + 4 + (5 * rem + 1) = 5 * (rem + 1) + 1 := by omega
      rwa [hst] at hstep
  have hinit : mkS 0 = ts := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; simp only [mkS, workTapes_setWorkTape_eq]; split_ifs with hlu hls hld
      · subst hlu; rfl
      · subst hls; rfl
      · subst hld
        have h0 : (if 0 ≤ z ∧ z < ((0 : ℕ) : ℤ) then ts.workTapes src ((off : ℤ) + z)
          else .blank) = .blank := by split_ifs <;> first | rfl | omega
        simpa [partD, h0] using (hdblank z).symm
      · rfl
    · funext l; simp only [mkS, workHeads_setWorkTape_eq]; split_ifs with hlu hls hld
      · subst hlu; simpa using huhd.symm
      · subst hls; simpa using hshd.symm
      · subst hld; simpa using hdhd.symm
      · rfl
  have hw := hwhile w 0 t₀ (zero_add w)
  rw [hinit] at hw
  have hrewU := haltsWith_rewindFromEndWork u inp (t₀ + (5 * w + 1)) w (mkS w)
    (fun j hj ↦ by simp [mkS, hu.1 j hj])
    (by simp [mkS, hu.2 (-1) (Or.inl (by omega))])
    (by simp [mkS])
  rcases hrewU with ⟨s₂, hs₂, harewU⟩
  have hrewD := haltsWith_rewindFromEndWork dst inp (t₀ + (5 * w + 1) + s₂) w
    (setWorkTape (mkS w) u ((mkS w).workTapes u) 0)
    (fun j hj ↦ by
      simp only [mkS, workTapes_setWorkTape_ne hud.symm, workTapes_setWorkTape_ne hsd.symm,
        workTapes_setWorkTape_self, partD]
      split_ifs with h0
      · rcases hsrc_bin (off + j) (by omega) with h0 | h1
        · have hcast : (off : ℤ) + (j : ℤ) = ((off + j : ℕ) : ℤ) := by omega
          rw [hcast, h0]; decide
        · have hcast : (off : ℤ) + (j : ℤ) = ((off + j : ℕ) : ℤ) := by omega
          rw [hcast, h1]; decide
      · omega)
    (by simp only [mkS, workTapes_setWorkTape_ne hud.symm, workTapes_setWorkTape_ne hsd.symm,
          workTapes_setWorkTape_self, partD]
        split_ifs <;> first | rfl | omega)
    (by simp [mkS, workHeads_setWorkTape_ne hud.symm, workHeads_setWorkTape_ne hsd.symm])
  rcases hrewD with ⟨s₃, hs₃, harewD⟩
  have hfin :
      setWorkTape (setWorkTape (mkS w) u ((mkS w).workTapes u) 0) dst
        ((setWorkTape (mkS w) u ((mkS w).workTapes u) 0).workTapes dst) 0 =
      setWorkTape (setWorkTape (setWorkTape ts dst (partD w) 0) src (ts.workTapes src)
        (off + w : ℕ)) u (ts.workTapes u) 0 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; simp only [mkS, workTapes_setWorkTape_eq]; split_ifs <;> simp_all
    · funext l; simp only [mkS, workHeads_setWorkTape_eq]; split_ifs <;> simp_all
  rw [hfin] at harewD
  have hbin : IsBinTape (partD w) w
      (∑ j ∈ Finset.range w, (if ts.workTapes src ((off + j : ℕ) : ℤ) = .one then 1 else 0) *
        2 ^ j) := by
    refine ⟨fun j hj ↦ ?_, fun z hz ↦ ?_, ?_⟩
    · dsimp only [partD]
      split_ifs with h0
      · rw [show (off : ℤ) + (j : ℤ) = ((off + j : ℕ) : ℤ) by omega]
        exact hsrc_bin (off + j) (by omega)
      · omega
    · dsimp only [partD]; split_ifs <;> first | rfl | omega
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjw : j < w := Finset.mem_range.mp hj
      have hpart_j : partD w (j : ℤ) = ts.workTapes src ((off + j : ℕ) : ℤ) := by
        dsimp only [partD]; split_ifs with h0
        · congr 1
        · omega
      rw [hpart_j]
  exact ⟨partD w, hbin, 5 * w + 1 + (s₂ + s₃), by omega,
    haltsAt_seq hw (by simpa [Nat.add_assoc] using haltsAt_seq harewU harewD)⟩

/-! ### Unequal-Width Binary Addition (`workBinAdd`) -/

/-- Sum of three binary tape symbols (`1` for `.one`, `0` otherwise). -/
@[expose] def bitSum3 (sa sb sc : RATMSym) : ℕ :=
  (if sa = .one then 1 else 0) + (if sb = .one then 1 else 0) + (if sc = .one then 1 else 0)

/-- Add binary tapes `a` (`wa` bits, value `x`) and `b` (`wb` bits, value `y`) into blank `dst`
(`max wa wb + 1` bits, value `x + y`) using blank scratch `carry`, rewinding `a`, `b`, `dst` to
`0` and restoring `carry` to blank at head `0`. Runs in `≤ 11 * max wa wb + 2 * wa + 2 * wb + 21`
steps. -/
@[expose] def workBinAdd {k : ℕ} (a b dst carry : Fin k) : TMBlock k :=
  seq (whileLoop (fun _ ws _ ↦ decide (ws a ≠ .blank ∨ ws b ≠ .blank))
    (seq (ifElse (fun _ ws _ ↦ decide (bitSum3 (ws a) (ws b) (ws carry) % 2 = 1))
        (workWrite dst .one .right) (workWrite dst .zero .right))
      (seq (ifElse (fun _ ws _ ↦ decide (2 ≤ bitSum3 (ws a) (ws b) (ws carry)))
          (workWrite carry .one .stay) (workWrite carry .blank .stay))
        (seq (ifElse (fun _ ws _ ↦ decide (ws a ≠ .blank)) (workMoveRight a) (noop k))
          (ifElse (fun _ ws _ ↦ decide (ws b ≠ .blank)) (workMoveRight b) (noop k))))))
    (seq (seq (ifElse (fun _ ws _ ↦ decide (ws carry = .one))
          (workWrite dst .one .right) (workWrite dst .zero .right))
        (workWrite carry .blank .stay))
      (seq (rewindFromEndWork a) (seq (rewindFromEndWork b) (rewindFromEndWork dst))))

private theorem sum_range_mod_two_pow {f : ℕ → ℕ} (hf : ∀ j, f j ≤ 1) (r : ℕ) :
    (∑ j ∈ Finset.range r, f j * 2 ^ j) % 2 ^ r = ∑ j ∈ Finset.range r, f j * 2 ^ j := by
  refine Nat.mod_eq_of_lt ?_
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have hfr : f r * 2 ^ r ≤ 1 * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) (hf r)
    rw [pow_succ]; omega

theorem haltsWith_workBinAdd {k : ℕ} {a b dst carry : Fin k}
    (hab : a ≠ b) (had : a ≠ dst) (hac : a ≠ carry)
    (hbd : b ≠ dst) (hbc : b ≠ carry) (hdc : dst ≠ carry)
    (inp : ℕ → RATMSym) (t₀ wa wb x y : ℕ) (ts : RATMTapes k)
    (ha : IsBinTape (ts.workTapes a) wa x) (hahd : ts.workHeads a = 0)
    (hb : IsBinTape (ts.workTapes b) wb y) (hbhd : ts.workHeads b = 0)
    (hdblank : IsBlankTape (ts.workTapes dst)) (hdhd : ts.workHeads dst = 0)
    (hcblank : IsBlankTape (ts.workTapes carry)) (hchd : ts.workHeads carry = 0) :
    ∃ f_d f_c, IsBinTape f_d (max wa wb + 1) (x + y) ∧ IsBlankTape f_c ∧
      (workBinAdd a b dst carry).HaltsWith inp t₀ ts
        (11 * max wa wb + 2 * wa + 2 * wb + 21)
        (setWorkTape (setWorkTape (setWorkTape (setWorkTape ts carry f_c 0) dst f_d 0)
          b (ts.workTapes b) 0) a (ts.workTapes a) 0) := by
  let W := max wa wb
  let ba : ℕ → ℕ := fun j ↦ if j < wa ∧ ts.workTapes a j = .one then 1 else 0
  let bb : ℕ → ℕ := fun j ↦ if j < wb ∧ ts.workTapes b j = .one then 1 else 0
  have hba_eq : ∀ j : ℕ, (if ts.workTapes a j = .one then 1 else 0) = ba j := fun j ↦ by
    dsimp only [ba]
    by_cases hj : j < wa
    · simp [hj]
    · have hj0 : ts.workTapes a j = .blank := ha.2.1 j (Or.inr (Nat.cast_le.mpr (by omega)))
      simp [hj, hj0]
  have hbb_eq : ∀ j : ℕ, (if ts.workTapes b j = .one then 1 else 0) = bb j := fun j ↦ by
    dsimp only [bb]
    by_cases hj : j < wb
    · simp [hj]
    · have hj0 : ts.workTapes b j = .blank := hb.2.1 j (Or.inr (Nat.cast_le.mpr (by omega)))
      simp [hj, hj0]
  have hx_eq : ∀ r, wa ≤ r → ∑ j ∈ Finset.range r, ba j * 2 ^ j = x := fun r hr ↦ by
    rw [← ha.2.2]
    have hsub := Finset.sum_subset (Finset.range_mono hr) (s₁ := Finset.range wa)
      (f := fun j ↦ ba j * 2 ^ j) (by
        intro j _ hjn
        have hja : ¬(j < wa) := by simpa [Finset.mem_range] using hjn
        simp [ba, hja])
    rw [← hsub]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hba_eq j]
  have hy_eq : ∀ r, wb ≤ r → ∑ j ∈ Finset.range r, bb j * 2 ^ j = y := fun r hr ↦ by
    rw [← hb.2.2]
    have hsub := Finset.sum_subset (Finset.range_mono hr) (s₁ := Finset.range wb)
      (f := fun j ↦ bb j * 2 ^ j) (by
        intro j _ hjn
        have hjb : ¬(j < wb) := by simpa [Finset.mem_range] using hjn
        simp [bb, hjb])
    rw [← hsub]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hbb_eq j]
  let partD : (ℕ → RATMSym) → ℕ → ℤ → RATMSym := fun d r z ↦
    if 0 ≤ z ∧ z < (r : ℤ) then d z.toNat else .blank
  let cf : Bool → ℤ → RATMSym := fun c z ↦ if z = 0 ∧ c then .one else .blank
  let mkS : (ℕ → RATMSym) → Bool → ℕ → RATMTapes k := fun d c r ↦
    setWorkTape (setWorkTape (setWorkTape (setWorkTape ts carry (cf c) 0) dst (partD d r) r)
      b (ts.workTapes b) (min r wb : ℕ)) a (ts.workTapes a) (min r wa : ℕ)
  have ha_non : ∀ j : ℕ, j < wa → ts.workTapes a j ≠ .blank := fun j hj ↦ by
    rcases ha.1 j hj with h | h <;> simp [h]
  have hb_non : ∀ j : ℕ, j < wb → ts.workTapes b j ≠ .blank := fun j hj ↦ by
    rcases hb.1 j hj with h | h <;> simp [h]
  have hwhile : ∀ rem r t₁ (d : ℕ → ℕ) (c : Bool), r + rem = W →
      (∀ j < r, d j ≤ 1) →
      ∑ j ∈ Finset.range r, d j * 2 ^ j + (if c then 2 ^ r else 0) =
        ∑ j ∈ Finset.range r, ba j * 2 ^ j + ∑ j ∈ Finset.range r, bb j * 2 ^ j →
      ∃ (d' : ℕ → ℕ) (c' : Bool),
        (∀ j < W, d' j ≤ 1) ∧
        (∀ j < r, d' j = d j) ∧
        ∑ j ∈ Finset.range W, d' j * 2 ^ j + (if c' then 2 ^ W else 0) = x + y ∧
        (whileLoop (fun _ ws _ ↦ decide (ws a ≠ .blank ∨ ws b ≠ .blank))
          (seq (ifElse (fun _ ws _ ↦ decide (bitSum3 (ws a) (ws b) (ws carry) % 2 = 1))
              (workWrite dst .one .right) (workWrite dst .zero .right))
            (seq (ifElse (fun _ ws _ ↦ decide (2 ≤ bitSum3 (ws a) (ws b) (ws carry)))
                (workWrite carry .one .stay) (workWrite carry .blank .stay))
              (seq (ifElse (fun _ ws _ ↦ decide (ws a ≠ .blank)) (workMoveRight a) (noop k))
                (ifElse (fun _ ws _ ↦ decide (ws b ≠ .blank)) (workMoveRight b) (noop k)))))
        ).HaltsWith inp t₁ (mkS (fun j ↦ if d j = 1 then .one else .zero) c r) (9 * rem + 1)
          (mkS (fun j ↦ if d' j = 1 then .one else .zero) c' W) := by
    intro rem
    induction rem with
    | zero =>
      intro r t₁ d c hr hd hsum
      have hrW : r = W := by omega
      subst hrW
      have hwa : min W wa = wa := Nat.min_eq_right (le_max_left wa wb)
      have hwb : min W wb = wb := Nat.min_eq_right (le_max_right wa wb)
      have hca : (mkS (fun j ↦ if d j = 1 then .one else .zero) c W).workTapes a
          ((mkS (fun j ↦ if d j = 1 then .one else .zero) c W).workHeads a) = .blank := by
        simp only [mkS, workTapes_setWorkTape_self, workHeads_setWorkTape_self, hwa]
        exact ha.2.1 wa (Or.inr le_rfl)
      have hcb : (mkS (fun j ↦ if d j = 1 then .one else .zero) c W).workTapes b
          ((mkS (fun j ↦ if d j = 1 then .one else .zero) c W).workHeads b) = .blank := by
        simp only [mkS, workTapes_setWorkTape_ne hab.symm, workHeads_setWorkTape_ne hab.symm,
          workTapes_setWorkTape_self, workHeads_setWorkTape_self, hwb]
        exact hb.2.1 wb (Or.inr le_rfl)
      have hcnd : decide (
          (mkS (fun j ↦ if d j = 1 then .one else .zero) c W).workTapes a
            ((mkS (fun j ↦ if d j = 1 then .one else .zero) c W).workHeads a) ≠ .blank ∨
          (mkS (fun j ↦ if d j = 1 then .one else .zero) c W).workTapes b
            ((mkS (fun j ↦ if d j = 1 then .one else .zero) c W).workHeads b) ≠ .blank) =
          false := by simp [hca, hcb]
      rw [hx_eq W (le_max_left wa wb), hy_eq W (le_max_right wa wb)] at hsum
      exact ⟨d, c, hd, fun _ _ ↦ rfl, hsum, 1, by omega, haltsAt_whileLoop_false hcnd⟩
    | succ rem ih =>
      intro r t₁ d c hr hd hsum
      have hrW : r < W := by omega
      have hsym_a : (mkS (fun j ↦ if d j = 1 then .one else .zero) c r).workTapes a
          ((mkS (fun j ↦ if d j = 1 then .one else .zero) c r).workHeads a) =
          ts.workTapes a (min r wa : ℕ) := by simp [mkS]
      have hsym_b : (mkS (fun j ↦ if d j = 1 then .one else .zero) c r).workTapes b
          ((mkS (fun j ↦ if d j = 1 then .one else .zero) c r).workHeads b) =
          ts.workTapes b (min r wb : ℕ) := by simp [mkS, hab.symm]
      have hsym_c : (mkS (fun j ↦ if d j = 1 then .one else .zero) c r).workTapes carry
          ((mkS (fun j ↦ if d j = 1 then .one else .zero) c r).workHeads carry) =
          if c then .one else .blank := by
        simp [mkS, hac.symm, hbc.symm, hdc.symm, cf]
      have hcond : decide (
          (mkS (fun j ↦ if d j = 1 then .one else .zero) c r).workTapes a
            ((mkS (fun j ↦ if d j = 1 then .one else .zero) c r).workHeads a) ≠ .blank ∨
          (mkS (fun j ↦ if d j = 1 then .one else .zero) c r).workTapes b
            ((mkS (fun j ↦ if d j = 1 then .one else .zero) c r).workHeads b) ≠ .blank) =
          true := by
        rw [hsym_a, hsym_b]
        by_cases hra : r < wa
        · simp [min_eq_left (le_of_lt hra), ha_non r hra]
        · have hrb : r < wb := by omega
          simp [min_eq_left (le_of_lt hrb), hb_non r hrb]
      let sa := ts.workTapes a (min r wa : ℕ)
      let sb := ts.workTapes b (min r wb : ℕ)
      let sc : RATMSym := if c then .one else .blank
      let bsum := bitSum3 sa sb sc
      let bit : ℕ := bsum % 2
      let c' : Bool := decide (2 ≤ bsum)
      let d1 : ℕ → ℕ := fun j ↦ if j = r then bit else d j
      let d1S : ℕ → RATMSym := fun j ↦ if d1 j = 1 then .one else .zero
      let dS : ℕ → RATMSym := fun j ↦ if d j = 1 then .one else .zero
      have hbsum_val : bsum = ba r + bb r + (if c then 1 else 0) := by
        dsimp only [bsum, bitSum3, sa, sb, sc, ba, bb]
        have ha_v : (if ts.workTapes a (min r wa : ℕ) = .one then 1 else 0) =
            if r < wa ∧ ts.workTapes a r = .one then 1 else 0 := by
          by_cases hra : r < wa
          · simp [hra, min_eq_left (le_of_lt hra)]
          · have hmin : min r wa = wa := min_eq_right (by omega)
            simp [hra, hmin, ha.2.1 wa (Or.inr le_rfl)]
        have hb_v : (if ts.workTapes b (min r wb : ℕ) = .one then 1 else 0) =
            if r < wb ∧ ts.workTapes b r = .one then 1 else 0 := by
          by_cases hrb : r < wb
          · simp [hrb, min_eq_left (le_of_lt hrb)]
          · have hmin : min r wb = wb := min_eq_right (by omega)
            simp [hrb, hmin, hb.2.1 wb (Or.inr le_rfl)]
        have hc_v : (if (if c then RATMSym.one else RATMSym.blank) = .one then 1 else 0) =
            if c then 1 else 0 := by cases c <;> simp
        rw [ha_v, hb_v, hc_v]
      have hd1_part : ∀ z : ℤ,
          Function.update (partD dS r) r (if bit = 1 then .one else .zero) z =
            partD d1S (r + 1) z := fun z ↦ by
        by_cases hz : z = (r : ℤ)
        · subst hz
          simp only [Function.update_self, partD, d1S, d1]
          split_ifs <;> first | simp | omega
        · rw [Function.update_of_ne hz]
          by_cases h1 : (0 : ℤ) ≤ z ∧ z < (r : ℤ)
          · have h2 : (0 : ℤ) ≤ z ∧ z < ((r + 1 : ℕ) : ℤ) := by omega
            have hzr : z.toNat ≠ r := fun h ↦ hz (by omega)
            dsimp only [partD]
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
            simp only [dS, d1S, d1, hzr, ↓reduceIte]
          · have h2 : ¬((0 : ℤ) ≤ z ∧ z < ((r + 1 : ℕ) : ℤ)) := by omega
            dsimp only [partD]
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
              ite_eq_right_of_eq_false _ _ (eq_false h2)]
      have hst1 : (ifElse (fun _ ws _ ↦ decide (bitSum3 (ws a) (ws b) (ws carry) % 2 = 1))
          (workWrite dst .one .right) (workWrite dst .zero .right)).HaltsAt inp (t₁ + 1)
          (mkS dS c r) 2
          (setWorkTape (setWorkTape (setWorkTape (setWorkTape ts carry (cf c) 0)
            dst (partD d1S (r + 1)) (r + 1 : ℕ)) b (ts.workTapes b) (min r wb : ℕ))
            a (ts.workTapes a) (min r wa : ℕ)) := by
        have hbit_cases : bit = 0 ∨ bit = 1 := by omega
        rcases hbit_cases with hbit0 | hbit1
        · have hc_bit : decide (bitSum3 ((mkS dS c r).workTapes a ((mkS dS c r).workHeads a))
              ((mkS dS c r).workTapes b ((mkS dS c r).workHeads b))
              ((mkS dS c r).workTapes carry ((mkS dS c r).workHeads carry)) % 2 = 1) =
              false := by
            rw [hsym_a, hsym_b, hsym_c]; exact decide_eq_false (by change bit ≠ 1; omega)
          have hwr : (workWrite dst .zero .right).HaltsAt inp (t₁ + 1 + 1) (mkS dS c r) 1
              (setWorkTape (setWorkTape (setWorkTape (setWorkTape ts carry (cf c) 0)
                dst (partD d1S (r + 1)) (r + 1 : ℕ)) b (ts.workTapes b) (min r wb : ℕ))
                a (ts.workTapes a) (min r wa : ℕ)) := by
            have hact := haltsAt_workAct dst (fun _ _ ↦ (.zero, .right)) inp (t₁ + 1 + 1)
              (mkS dS c r)
            dsimp only [workWrite]; dsimp only at hact; convert hact using 1
            refine RATMTapes.ext ?_ ?_ rfl rfl
            · funext l z
              simp only [mkS, workTapes_setWorkTape_eq, workHeads_setWorkTape_eq]
              by_cases hld : l = dst
              · subst hld
                simp only [had.symm, hbd.symm, ↓reduceIte]
                have h0' : (if bit = 1 then RATMSym.one else RATMSym.zero) = .zero := by
                  simp [hbit0]
                simpa [h0'] using (hd1_part z).symm
              · simp only [hld, ↓reduceIte]
            · funext l
              simp only [mkS, workHeads_setWorkTape_eq, TapeMove.delta]
              by_cases hld : l = dst
              · subst hld; simp [had.symm, hbd.symm]
              · simp [hld]
          exact haltsAt_ifElse_false hc_bit hwr
        · have hc_bit : decide (bitSum3 ((mkS dS c r).workTapes a ((mkS dS c r).workHeads a))
              ((mkS dS c r).workTapes b ((mkS dS c r).workHeads b))
              ((mkS dS c r).workTapes carry ((mkS dS c r).workHeads carry)) % 2 = 1) =
              true := by
            rw [hsym_a, hsym_b, hsym_c]; exact decide_eq_true (by change bit = 1; omega)
          have hwr : (workWrite dst .one .right).HaltsAt inp (t₁ + 1 + 1) (mkS dS c r) 1
              (setWorkTape (setWorkTape (setWorkTape (setWorkTape ts carry (cf c) 0)
                dst (partD d1S (r + 1)) (r + 1 : ℕ)) b (ts.workTapes b) (min r wb : ℕ))
                a (ts.workTapes a) (min r wa : ℕ)) := by
            have hact := haltsAt_workAct dst (fun _ _ ↦ (.one, .right)) inp (t₁ + 1 + 1)
              (mkS dS c r)
            dsimp only [workWrite]; dsimp only at hact; convert hact using 1
            refine RATMTapes.ext ?_ ?_ rfl rfl
            · funext l z
              simp only [mkS, workTapes_setWorkTape_eq, workHeads_setWorkTape_eq]
              by_cases hld : l = dst
              · subst hld
                simp only [had.symm, hbd.symm, ↓reduceIte]
                have h1' : (if bit = 1 then RATMSym.one else RATMSym.zero) = .one := by simp [hbit1]
                simpa [h1'] using (hd1_part z).symm
              · simp only [hld, ↓reduceIte]
            · funext l
              simp only [mkS, workHeads_setWorkTape_eq, TapeMove.delta]
              by_cases hld : l = dst
              · subst hld; simp [had.symm, hbd.symm]
              · simp [hld]
          exact haltsAt_ifElse_true hc_bit hwr
      let mid1 := setWorkTape (setWorkTape (setWorkTape (setWorkTape ts carry (cf c) 0)
        dst (partD d1S (r + 1)) (r + 1 : ℕ)) b (ts.workTapes b) (min r wb : ℕ))
        a (ts.workTapes a) (min r wa : ℕ)
      let mid2 := setWorkTape (setWorkTape (setWorkTape (setWorkTape ts carry (cf c') 0)
        dst (partD d1S (r + 1)) (r + 1 : ℕ)) b (ts.workTapes b) (min r wb : ℕ))
        a (ts.workTapes a) (min r wa : ℕ)
      have hst2 : (ifElse (fun _ ws _ ↦ decide (2 ≤ bitSum3 (ws a) (ws b) (ws carry)))
          (workWrite carry .one .stay) (workWrite carry .blank .stay)).HaltsAt inp
          (t₁ + 1 + 2) mid1 2 mid2 := by
        have hma : mid1.workTapes a (mid1.workHeads a) = sa := by simp [mid1, sa]
        have hmb : mid1.workTapes b (mid1.workHeads b) = sb := by simp [mid1, hab.symm, sb]
        have hmc : mid1.workTapes carry (mid1.workHeads carry) = sc := by
          simp [mid1, hac.symm, hbc.symm, hdc.symm, cf, sc]
        by_cases hc2 : 2 ≤ bsum
        · have hc'_val : c' = true := by simp [c', hc2]
          have hcc : decide (2 ≤ bitSum3 (mid1.workTapes a (mid1.workHeads a))
              (mid1.workTapes b (mid1.workHeads b))
              (mid1.workTapes carry (mid1.workHeads carry))) = true := by
            rw [hma, hmb, hmc]; exact decide_eq_true hc2
          have hwr : (workWrite carry .one .stay).HaltsAt inp (t₁ + 1 + 2 + 1) mid1 1 mid2 := by
            have hact := haltsAt_workAct carry (fun _ _ ↦ (.one, .stay)) inp (t₁ + 1 + 2 + 1) mid1
            dsimp only [workWrite]; dsimp only at hact; convert hact using 1
            refine RATMTapes.ext ?_ ?_ rfl rfl
            · funext l z
              simp only [mid1, mid2, workTapes_setWorkTape_eq, workHeads_setWorkTape_eq]
              by_cases hlc : l = carry
              · subst hlc
                simp only [hac.symm, hbc.symm, hdc.symm, ↓reduceIte]
                by_cases hz : z = 0
                · subst hz; simp [Function.update, cf, hc'_val]
                · simp [cf, hz]
              · simp only [hlc, ↓reduceIte]
            · funext l
              simp only [mid1, mid2, workHeads_setWorkTape_eq, TapeMove.delta]
              by_cases hlc : l = carry
              · subst hlc; simp [hac.symm, hbc.symm, hdc.symm]
              · simp [hlc]
          exact haltsAt_ifElse_true hcc hwr
        · have hc'_val : c' = false := by simp [c', hc2]
          have hcc : decide (2 ≤ bitSum3 (mid1.workTapes a (mid1.workHeads a))
              (mid1.workTapes b (mid1.workHeads b))
              (mid1.workTapes carry (mid1.workHeads carry))) = false := by
            rw [hma, hmb, hmc]; exact decide_eq_false hc2
          have hwr : (workWrite carry .blank .stay).HaltsAt inp (t₁ + 1 + 2 + 1) mid1 1 mid2 := by
            have hact := haltsAt_workAct carry (fun _ _ ↦ (.blank, .stay)) inp
              (t₁ + 1 + 2 + 1) mid1
            dsimp only [workWrite]; dsimp only at hact; convert hact using 1
            refine RATMTapes.ext ?_ ?_ rfl rfl
            · funext l z
              simp only [mid1, mid2, workTapes_setWorkTape_eq, workHeads_setWorkTape_eq]
              by_cases hlc : l = carry
              · subst hlc
                simp only [hac.symm, hbc.symm, hdc.symm, ↓reduceIte]
                by_cases hz : z = 0
                · subst hz; simp [Function.update, cf, hc'_val]
                · simp [cf, hz]
              · simp only [hlc, ↓reduceIte]
            · funext l
              simp only [mid1, mid2, workHeads_setWorkTape_eq, TapeMove.delta]
              by_cases hlc : l = carry
              · subst hlc; simp [hac.symm, hbc.symm, hdc.symm]
              · simp [hlc]
          exact haltsAt_ifElse_false hcc hwr
      let mid3 := setWorkTape (setWorkTape (setWorkTape (setWorkTape ts carry (cf c') 0)
        dst (partD d1S (r + 1)) (r + 1 : ℕ)) b (ts.workTapes b) (min r wb : ℕ))
        a (ts.workTapes a) (min (r + 1) wa : ℕ)
      have hst3 : (ifElse (fun _ ws _ ↦ decide (ws a ≠ .blank))
          (workMoveRight a) (noop k)).HaltsWith inp (t₁ + 1 + 4) mid2 2 mid3 := by
        by_cases hra : r < wa
        · have hmin1 : min r wa = r := min_eq_left (le_of_lt hra)
          have hmin2 : min (r + 1) wa = r + 1 := min_eq_left hra
          have hca : decide (mid2.workTapes a (mid2.workHeads a) ≠ .blank) = true := by
            simp [mid2, hmin1, ha_non r hra]
          have hmv : (workMoveRight a).HaltsAt inp (t₁ + 1 + 4 + 1) mid2 1 mid3 := by
            have hact := haltsAt_workAct a (fun _ sym ↦ (sym, .right)) inp (t₁ + 1 + 4 + 1) mid2
            dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
            refine RATMTapes.ext ?_ ?_ rfl rfl
            · funext l z
              simp only [mid2, mid3, workTapes_setWorkTape_eq]
              by_cases hla : l = a
              · subst hla; simp [Function.update_eq_self]
              · simp [hla]
            · funext l
              simp only [mid2, mid3, workHeads_setWorkTape_eq, TapeMove.delta]
              by_cases hla : l = a
              · subst hla; simp [hmin1, hmin2]
              · simp [hla]
          exact ⟨2, le_rfl, haltsAt_ifElse_true hca hmv⟩
        · have hmin1 : min r wa = wa := min_eq_right (by omega)
          have hmin2 : min (r + 1) wa = wa := min_eq_right (by omega)
          have hca : decide (mid2.workTapes a (mid2.workHeads a) ≠ .blank) = false := by
            simp [mid2, hmin1, ha.2.1 wa (Or.inr le_rfl)]
          have hnp : (noop k).HaltsAt inp (t₁ + 1 + 4 + 1) mid2 0 mid3 := by
            have hn := haltsAt_noop inp (t₁ + 1 + 4 + 1) mid2
            simpa [mid2, mid3, hmin1, hmin2] using hn
          exact ⟨1, by omega, haltsAt_ifElse_false hca hnp⟩
      rcases hst3 with ⟨s₃, hs₃, has3⟩
      have hst4 : (ifElse (fun _ ws _ ↦ decide (ws b ≠ .blank))
          (workMoveRight b) (noop k)).HaltsWith inp (t₁ + 1 + 4 + s₃) mid3 2
          (mkS d1S c' (r + 1)) := by
        by_cases hrb : r < wb
        · have hmin1 : min r wb = r := min_eq_left (le_of_lt hrb)
          have hmin2 : min (r + 1) wb = r + 1 := min_eq_left hrb
          have hcb : decide (mid3.workTapes b (mid3.workHeads b) ≠ .blank) = true := by
            simp [mid3, hab.symm, hmin1, hb_non r hrb]
          have hmv : (workMoveRight b).HaltsAt inp (t₁ + 1 + 4 + s₃ + 1) mid3 1
              (mkS d1S c' (r + 1)) := by
            have hact := haltsAt_workAct b (fun _ sym ↦ (sym, .right)) inp
              (t₁ + 1 + 4 + s₃ + 1) mid3
            dsimp only [workMoveRight]; dsimp only at hact; convert hact using 1
            refine RATMTapes.ext ?_ ?_ rfl rfl
            · funext l z
              simp only [mid3, mkS, workTapes_setWorkTape_eq]
              by_cases hlb : l = b
              · subst hlb; simp [hab.symm, Function.update_eq_self]
              · simp [hlb]
            · funext l
              simp only [mid3, mkS, workHeads_setWorkTape_eq, TapeMove.delta]
              by_cases hlb : l = b
              · subst hlb; simp [hab.symm, hmin1, hmin2]
              · simp [hlb]
          exact ⟨2, le_rfl, haltsAt_ifElse_true hcb hmv⟩
        · have hmin1 : min r wb = wb := min_eq_right (by omega)
          have hmin2 : min (r + 1) wb = wb := min_eq_right (by omega)
          have hcb : decide (mid3.workTapes b (mid3.workHeads b) ≠ .blank) = false := by
            simp [mid3, hab.symm, hmin1, hb.2.1 wb (Or.inr le_rfl)]
          have hnp : (noop k).HaltsAt inp (t₁ + 1 + 4 + s₃ + 1) mid3 0 (mkS d1S c' (r + 1)) := by
            have hn := haltsAt_noop inp (t₁ + 1 + 4 + s₃ + 1) mid3
            have heq_st : mid3 = mkS d1S c' (r + 1) := by
              refine RATMTapes.ext ?_ ?_ rfl rfl
              · funext l z; simp [mid3, mkS, workTapes_setWorkTape_eq]
              · funext l; simp only [mid3, mkS, workHeads_setWorkTape_eq]
                rw [hmin1, hmin2]
            rw [← heq_st]; exact hn
          exact ⟨1, by omega, haltsAt_ifElse_false hcb hnp⟩
      rcases hst4 with ⟨s₄, hs₄, has4⟩
      have hd1_le : ∀ j < r + 1, d1 j ≤ 1 := fun j hj ↦ by
        dsimp only [d1]; split_ifs with hjr
        · dsimp only [bit]; omega
        · exact hd j (by omega)
      have hsum' : ∑ j ∈ Finset.range (r + 1), d1 j * 2 ^ j + (if c' then 2 ^ (r + 1) else 0) =
          ∑ j ∈ Finset.range (r + 1), ba j * 2 ^ j +
          ∑ j ∈ Finset.range (r + 1), bb j * 2 ^ j := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have hd1_congr : ∑ j ∈ Finset.range r, d1 j * 2 ^ j =
            ∑ j ∈ Finset.range r, d j * 2 ^ j :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hjr : j ≠ r := ne_of_lt (Finset.mem_range.mp hj)
            simp [d1, hjr]
        have hd1_top : d1 r = bit := by simp [d1]
        have hba1 : ba r ≤ 1 := by dsimp only [ba]; split_ifs <;> omega
        have hbb1 : bb r ≤ 1 := by dsimp only [bb]; split_ifs <;> omega
        have hsc1 : (if c then 1 else 0) ≤ 1 := by cases c <;> simp
        have hdiv : bit + 2 * (if c' then 1 else 0) = ba r + bb r + (if c then 1 else 0) := by
          rw [← hbsum_val]; dsimp only [bit, c']
          by_cases h2 : 2 ≤ bsum
          · simp [h2]; omega
          · simp [h2]; omega
        have hpow : (if c' then 2 ^ (r + 1) else 0) = 2 * (if c' then 1 else 0) * 2 ^ r := by
          cases c' <;> simp [Nat.pow_succ]; ring
        calc (∑ j ∈ Finset.range r, d1 j * 2 ^ j + d1 r * 2 ^ r) +
              (if c' then 2 ^ (r + 1) else 0)
            = ∑ j ∈ Finset.range r, d j * 2 ^ j +
                (bit + 2 * (if c' then 1 else 0)) * 2 ^ r := by
              rw [hd1_congr, hd1_top, hpow]; ring
          _ = (∑ j ∈ Finset.range r, d j * 2 ^ j + (if c then 2 ^ r else 0)) +
                (ba r + bb r) * 2 ^ r := by
              rw [hdiv]; cases c <;> simp; ring
          _ = (∑ j ∈ Finset.range r, ba j * 2 ^ j + ba r * 2 ^ r) +
                (∑ j ∈ Finset.range r, bb j * 2 ^ j + bb r * 2 ^ r) := by
              rw [hsum]; ring
      obtain ⟨d', c_out, hd'_le, hd'_agree, hsum_out, s_rest, hs_rest, ha_rest⟩ :=
        ih (r + 1) (t₁ + 1 + (2 + (2 + (s₃ + s₄)))) d1 c' (by omega) hd1_le hsum'
      have hbody := haltsAt_seq hst1 (haltsAt_seq hst2 (haltsAt_seq has3 has4))
      have hagree : ∀ j < r + 1, d' j = d1 j := hd'_agree
      have hstep := haltsAt_whileLoop_step hcond hbody (by simpa [Nat.add_assoc] using ha_rest)
      refine ⟨d', c_out, hd'_le, fun j hj ↦ ?_, hsum_out, 1 + (2 + (2 + (s₃ + s₄))) + s_rest,
        by omega, ?_⟩
      · have hjr1 : j < r + 1 := by omega
        have hjr : j ≠ r := ne_of_lt hj
        rw [hagree j hjr1]; simp [d1, hjr]
      · simpa [Nat.add_assoc] using hstep
  have hinit : mkS (fun _ ↦ .zero) false 0 = ts := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z
      simp only [mkS, workTapes_setWorkTape_eq]
      split_ifs with hla hlb hld hlc
      · subst hla; rfl
      · subst hlb; rfl
      · subst hld
        have hb0 : (if 0 ≤ z ∧ z < ((0 : ℕ) : ℤ) then RATMSym.zero else .blank) = .blank := by
          split_ifs <;> first | rfl | omega
        simpa [partD, hb0] using (hdblank z).symm
      · subst hlc; simp [cf, hcblank z]
      · rfl
    · funext l
      simp only [mkS, workHeads_setWorkTape_eq]
      split_ifs with hla hlb hld hlc
      · subst hla; simpa using hahd.symm
      · subst hlb; simpa using hbhd.symm
      · subst hld; simpa using hdhd.symm
      · subst hlc; simpa using hchd.symm
      · rfl
  obtain ⟨d', c', hd'_le, _, hsum_W, s₁, hs₁, ha₁⟩ :=
    hwhile W 0 t₀ (fun _ ↦ 0) false (zero_add W) (fun _ hj ↦ by omega) (by simp)
  have hd0 : (fun j : ℕ ↦ if (0 : ℕ) = 1 then RATMSym.one else RATMSym.zero) = fun _ ↦ .zero := by
    funext _; simp
  rw [hd0, hinit] at ha₁
  let d'S : ℕ → RATMSym := fun j ↦ if d' j = 1 then .one else .zero
  let f_d : ℤ → RATMSym := fun z ↦
    if 0 ≤ z ∧ z < ((W + 1 : ℕ) : ℤ) then
      if z = (W : ℤ) then (if c' then .one else .zero) else d'S z.toNat
    else .blank
  have hf_d_eq : ∀ z : ℤ,
      Function.update (partD d'S W) W (if c' then .one else .zero) z = f_d z := fun z ↦ by
    by_cases hz : z = (W : ℤ)
    · subst hz; simp [f_d]
    · rw [Function.update_of_ne hz]
      dsimp only [partD, f_d]
      split_ifs <;> first | rfl | omega
  have hfin_bit : (ifElse (fun _ ws _ ↦ decide (ws carry = .one))
      (workWrite dst .one .right) (workWrite dst .zero .right)).HaltsAt inp (t₀ + s₁)
      (mkS d'S c' W) 2
      (setWorkTape (setWorkTape (setWorkTape (setWorkTape ts carry (cf c') 0)
        dst f_d (W + 1 : ℕ)) b (ts.workTapes b) (min W wb : ℕ))
        a (ts.workTapes a) (min W wa : ℕ)) := by
    cases c'
    · have hcc : decide ((mkS d'S false W).workTapes carry
          ((mkS d'S false W).workHeads carry) = .one) = false := by
        simp [mkS, hac.symm, hbc.symm, hdc.symm, cf]
      have hwr : (workWrite dst .zero .right).HaltsAt inp (t₀ + s₁ + 1) (mkS d'S false W) 1
          (setWorkTape (setWorkTape (setWorkTape (setWorkTape ts carry (cf false) 0)
            dst f_d (W + 1 : ℕ)) b (ts.workTapes b) (min W wb : ℕ))
            a (ts.workTapes a) (min W wa : ℕ)) := by
        have hact := haltsAt_workAct dst (fun _ _ ↦ (.zero, .right)) inp (t₀ + s₁ + 1)
          (mkS d'S false W)
        dsimp only [workWrite]; dsimp only at hact; convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          simp only [mkS, workTapes_setWorkTape_eq, workHeads_setWorkTape_eq]
          by_cases hld : l = dst
          · subst hld
            simp only [had.symm, hbd.symm, ↓reduceIte]
            simpa using (hf_d_eq z).symm
          · simp only [hld, ↓reduceIte]
        · funext l
          simp only [mkS, workHeads_setWorkTape_eq, TapeMove.delta]
          by_cases hld : l = dst
          · subst hld; simp [had.symm, hbd.symm]
          · simp [hld]
      exact haltsAt_ifElse_false hcc hwr
    · have hcc : decide ((mkS d'S true W).workTapes carry
          ((mkS d'S true W).workHeads carry) = .one) = true := by
        simp [mkS, hac.symm, hbc.symm, hdc.symm, cf]
      have hwr : (workWrite dst .one .right).HaltsAt inp (t₀ + s₁ + 1) (mkS d'S true W) 1
          (setWorkTape (setWorkTape (setWorkTape (setWorkTape ts carry (cf true) 0)
            dst f_d (W + 1 : ℕ)) b (ts.workTapes b) (min W wb : ℕ))
            a (ts.workTapes a) (min W wa : ℕ)) := by
        have hact := haltsAt_workAct dst (fun _ _ ↦ (.one, .right)) inp (t₀ + s₁ + 1)
          (mkS d'S true W)
        dsimp only [workWrite]; dsimp only at hact; convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          simp only [mkS, workTapes_setWorkTape_eq, workHeads_setWorkTape_eq]
          by_cases hld : l = dst
          · subst hld
            simp only [had.symm, hbd.symm, ↓reduceIte]
            simpa using (hf_d_eq z).symm
          · simp only [hld, ↓reduceIte]
        · funext l
          simp only [mkS, workHeads_setWorkTape_eq, TapeMove.delta]
          by_cases hld : l = dst
          · subst hld; simp [had.symm, hbd.symm]
          · simp [hld]
      exact haltsAt_ifElse_true hcc hwr
  let f_c : ℤ → RATMSym := fun _ ↦ .blank
  have hfc_blank : IsBlankTape f_c := fun _ ↦ rfl
  let st_clr := setWorkTape (setWorkTape (setWorkTape (setWorkTape ts carry f_c 0)
    dst f_d (W + 1 : ℕ)) b (ts.workTapes b) wb) a (ts.workTapes a) wa
  have hclrC : (workWrite carry .blank .stay).HaltsAt inp (t₀ + s₁ + 2)
      (setWorkTape (setWorkTape (setWorkTape (setWorkTape ts carry (cf c') 0)
        dst f_d (W + 1 : ℕ)) b (ts.workTapes b) (min W wb : ℕ))
        a (ts.workTapes a) (min W wa : ℕ)) 1 st_clr := by
    have hact := haltsAt_workAct carry (fun _ _ ↦ (.blank, .stay)) inp (t₀ + s₁ + 2)
      (setWorkTape (setWorkTape (setWorkTape (setWorkTape ts carry (cf c') 0)
        dst f_d (W + 1 : ℕ)) b (ts.workTapes b) (min W wb : ℕ))
        a (ts.workTapes a) (min W wa : ℕ))
    dsimp only [workWrite]; dsimp only at hact; convert hact using 1
    have hwa : min W wa = wa := Nat.min_eq_right (le_max_left wa wb)
    have hwb : min W wb = wb := Nat.min_eq_right (le_max_right wa wb)
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z
      simp only [st_clr, workTapes_setWorkTape_eq, workHeads_setWorkTape_eq]
      by_cases hlc : l = carry
      · subst hlc
        simp only [hac.symm, hbc.symm, hdc.symm, ↓reduceIte]
        by_cases hz : z = 0 <;> simp [Function.update, hz, f_c, cf]
      · simp only [hlc, ↓reduceIte]
    · funext l
      simp only [st_clr, workHeads_setWorkTape_eq, TapeMove.delta]
      by_cases hlc : l = carry
      · subst hlc; simp [hac.symm, hbc.symm, hdc.symm]
      · simp only [hlc, ↓reduceIte, hwa, hwb]
  have hrewA := haltsWith_rewindFromEndWork a inp (t₀ + s₁ + (2 + 1)) wa st_clr
    (fun j hj ↦ by simp [st_clr, ha_non j hj])
    (by simp [st_clr, ha.2.1 (-1) (Or.inl (by omega))])
    (by simp [st_clr])
  rcases hrewA with ⟨s₂, hs₂, harewA⟩
  let st_A := setWorkTape (setWorkTape (setWorkTape (setWorkTape ts carry f_c 0)
    dst f_d (W + 1 : ℕ)) b (ts.workTapes b) wb) a (ts.workTapes a) 0
  have hstA_eq : setWorkTape st_clr a (st_clr.workTapes a) 0 = st_A := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = a <;> simp [st_clr, st_A, hl]
    · funext l; by_cases hl : l = a <;> simp [st_clr, st_A, hl]
  rw [hstA_eq] at harewA
  have hrewB := haltsWith_rewindFromEndWork b inp (t₀ + s₁ + 3 + s₂) wb st_A
    (fun j hj ↦ by simp [st_A, hab.symm, hb_non j hj])
    (by simp [st_A, hab.symm, hb.2.1 (-1) (Or.inl (by omega))])
    (by simp [st_A, hab.symm])
  rcases hrewB with ⟨s₃, hs₃, harewB⟩
  let st_B := setWorkTape (setWorkTape (setWorkTape (setWorkTape ts carry f_c 0)
    dst f_d (W + 1 : ℕ)) b (ts.workTapes b) 0) a (ts.workTapes a) 0
  have hstB_eq : setWorkTape st_A b (st_A.workTapes b) 0 = st_B := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z
      by_cases hla : l = a
      · subst hla; simp [st_A, st_B, hab]
      · by_cases hlb : l = b
        · subst hlb; simp [st_A, st_B, hab.symm]
        · simp [st_A, st_B, hla, hlb]
    · funext l
      simp only [st_A, st_B, workHeads_setWorkTape_eq]
      by_cases hla : l = a
      · subst hla; simp [hab]
      · by_cases hlb : l = b
        · subst hlb; simp [hab.symm]
        · simp [hla, hlb]
  rw [hstB_eq] at harewB
  have hfd_val : ∀ j : ℕ, j < W + 1 →
      f_d j = if j = W then (if c' then .one else .zero) else d'S j := fun j hj ↦ by
    have h12 : (0 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) < ↑(W + 1) := by omega
    dsimp only [f_d]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h12)]
    simp only [Int.toNat_natCast, Nat.cast_inj]
  have hfd_non : ∀ j : ℕ, j < W + 1 → f_d j ≠ .blank := fun j hj ↦ by
    rw [hfd_val j hj]
    by_cases hjW : j = W
    · simp only [hjW, ↓reduceIte]; cases c' <;> decide
    · simp only [hjW, ↓reduceIte, d'S]; split_ifs <;> decide
  have hrewD := haltsWith_rewindFromEndWork dst inp (t₀ + s₁ + 3 + s₂ + s₃) (W + 1) st_B
    (fun j hj ↦ by
      simp only [st_B, workTapes_setWorkTape_eq, had.symm, hbd.symm, ↓reduceIte]
      exact hfd_non j hj)
    (by
      have hneg : ¬((0 : ℤ) ≤ -1 ∧ (-1 : ℤ) < ↑(W + 1)) := by omega
      simp only [st_B, workTapes_setWorkTape_eq, had.symm, hbd.symm, ↓reduceIte, f_d, hneg])
    (by simp [st_B, had.symm, hbd.symm])
  rcases hrewD with ⟨s₄, hs₄, harewD⟩
  have hstD_eq : setWorkTape st_B dst (st_B.workTapes dst) 0 =
      setWorkTape (setWorkTape (setWorkTape (setWorkTape ts carry f_c 0) dst f_d 0)
        b (ts.workTapes b) 0) a (ts.workTapes a) 0 := by
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z
      by_cases hla : l = a
      · subst hla; simp [st_B, had]
      · by_cases hlb : l = b
        · subst hlb; simp [st_B, hbd, hab.symm]
        · by_cases hld : l = dst
          · subst hld; simp [st_B, had.symm, hbd.symm]
          · simp [st_B, hla, hlb, hld]
    · funext l
      simp only [st_B, workHeads_setWorkTape_eq]
      by_cases hla : l = a
      · subst hla; simp [had]
      · by_cases hlb : l = b
        · subst hlb; simp [hbd, hab.symm]
        · by_cases hld : l = dst
          · subst hld; simp [had.symm, hbd.symm]
          · simp [hla, hlb, hld]
  rw [hstD_eq] at harewD
  have hbin : IsBinTape f_d (W + 1) (x + y) := by
    refine ⟨fun j hj ↦ ?_, fun z hz ↦ ?_, ?_⟩
    · rw [hfd_val j hj]
      by_cases hjW : j = W
      · simp only [hjW, ↓reduceIte]; cases c' <;> simp
      · simp only [hjW, ↓reduceIte, d'S]; split_ifs <;> simp
    · have hnot : ¬((0 : ℤ) ≤ z ∧ z < ↑(W + 1)) := by omega
      simp only [f_d, hnot, ↓reduceIte]
    · rw [Finset.sum_range_succ, ← hsum_W]
      have hfw : f_d (W : ℤ) = if c' then .one else .zero := by
        dsimp only [f_d]; split_ifs <;> first | rfl | omega
      have htop : (if f_d (W : ℤ) = .one then 1 else 0) * 2 ^ W = if c' then 2 ^ W else 0 := by
        rw [hfw]; cases c' <;> simp
      have hlo : ∑ j ∈ Finset.range W, (if f_d j = .one then 1 else 0) * 2 ^ j =
          ∑ j ∈ Finset.range W, d' j * 2 ^ j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjW : j < W := Finset.mem_range.mp hj
        have hdj : d' j ≤ 1 := hd'_le j hjW
        have h1 : (0 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) < ↑(W + 1) := by omega
        have hne : (j : ℤ) ≠ (W : ℤ) := by omega
        have hfj : f_d (j : ℤ) = d'S j := by
          simp only [f_d, h1.1, h1.2, and_self, hne, ↓reduceIte, Int.toNat_natCast]
        rw [hfj]; dsimp only [d'S]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdj with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [htop, hlo]
  refine ⟨f_d, f_c, hbin, hfc_blank, s₁ + (2 + 1 + (s₂ + (s₃ + s₄))), by omega, ?_⟩
  unfold workBinAdd
  exact haltsAt_seq ha₁ (haltsAt_seq (haltsAt_seq hfin_bit hclrC)
    (by simpa [Nat.add_assoc] using haltsAt_seq harewA (haltsAt_seq harewB harewD)))

end TMBlock

end Papers.lipics_mfcs_2024_10
