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

public import «Papers».lipics_mfcs_2024_10.DlogtimeWorkOps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Work-Tape Slicing, Comparison, Addition, and Increment (`DlogtimeArithOps`)

Builds verified `O(w)` `TMBlock` subroutines over `k` work tapes on top of `DlogtimeWorkOps`:
- `rewindAnyWork`, `buildLinearUnary`, `advanceWorkByUnary`, `copyWorkSlice`: pointer rewind from
  any prefix cell `r ≤ w`, affine unary length builders, and work-tape slice extraction.
- `workBinCmp`: single-pass comparison of two arbitrary-width `IsBinTape` numbers (`=`, `<`, `≤`).
- `workBinAddEq`: single-pass `x + y = z` verifier encoding `(carry, ok)` in cell `0` of `flag`.
- `workIncBin`: amortized `O(1)` (`4 * s + 7`) binary increment on a work tape.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

namespace TMBlock

/-! ### Unary Uniqueness and Pointer-Slicing Primitives -/

theorem IsUnaryTape.eq {f₁ f₂ : ℤ → RATMSym} {m : ℕ}
    (h₁ : IsUnaryTape f₁ m) (h₂ : IsUnaryTape f₂ m) : f₁ = f₂ := by
  funext z
  by_cases hz : 0 ≤ z ∧ z < (m : ℤ)
  · have : z = ((z.toNat : ℕ) : ℤ) := by omega
    rw [this, h₁.1 _ (by omega), h₂.1 _ (by omega)]
  · rw [h₁.2 _ (by omega), h₂.2 _ (by omega)]

/-- Rewind `workHeads i` from any position `r ≤ w` back to `0`, assuming `0 .. w - 1` are
non-`.blank` and `-1`, `w` are `.blank`. -/
@[expose] def rewindAnyWork {k : ℕ} (i : Fin k) : TMBlock k :=
  ifElse (fun _ ws _ ↦ decide (ws i = .blank)) (rewindFromEndWork i) (rewindWork i)

theorem haltsWith_rewindAnyWork {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym) (t₀ w r : ℕ)
    (hrw : r ≤ w) (ts : RATMTapes k)
    (hnon : ∀ j : ℕ, j < w → ts.workTapes i j ≠ .blank)
    (hleft : ts.workTapes i (-1) = .blank)
    (hend : ts.workTapes i w = .blank)
    (hhd : ts.workHeads i = r) :
    (rewindAnyWork i).HaltsWith inp t₀ ts (2 * w + 5) (setWorkTape ts i (ts.workTapes i) 0) := by
  rcases Nat.lt_or_eq_of_le hrw with hrlt | rfl
  · have hc : decide (ts.workTapes i (ts.workHeads i) = .blank) = false := by
      simp [hhd, hnon r hrlt]
    have hrew := haltsWith_rewindWork i inp (t₀ + 1) w ts hnon hleft r hrlt hhd
    exact haltsWith_mono (haltsWith_ifElse_false hc hrew) (by omega)
  · have hc : decide (ts.workTapes i (ts.workHeads i) = .blank) = true := by
      simp [hhd, hend]
    have hrew := haltsWith_rewindFromEndWork i inp (t₀ + 1) r ts hnon hleft hhd
    exact haltsWith_mono (haltsWith_ifElse_true hc hrew) (by omega)

/-- Build `1^(c0 + c1 * w)` onto blank `dst`, reading length `w` from `src` (`src ≠ dst`). -/
@[expose] def buildLinearUnary {k : ℕ} (src dst : Fin k) (c0 c1 : ℕ) : TMBlock k :=
  seq (appendUnaryConst dst c0) (repeatBlock (appendUnaryFromWork src dst) c1)

theorem haltsWith_buildLinearUnary {k : ℕ} {src dst : Fin k} (hne : src ≠ dst)
    (inp : ℕ → RATMSym) (t₀ c0 c1 w : ℕ) (ts : RATMTapes k)
    (hnon : ∀ j : ℕ, j < w → ts.workTapes src j ≠ .blank)
    (hleft : ts.workTapes src (-1) = .blank)
    (hend : ts.workTapes src w = .blank) (hshd : ts.workHeads src = 0)
    (hdblank : IsBlankTape (ts.workTapes dst)) (hdhd : ts.workHeads dst = 0) :
    ∃ f_d, IsUnaryTape f_d (c0 + c1 * w) ∧
      (buildLinearUnary src dst c0 c1).HaltsWith inp t₀ ts
        (4 * c0 + 5 + c1 * (4 * (c0 + c1 * w) + 6 * w + 10))
        (setWorkTape (setWorkTape ts dst f_d 0) src (ts.workTapes src) 0) := by
  have hun0 : IsUnaryTape (ts.workTapes dst) 0 :=
    ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero _), fun z _ ↦ hdblank z⟩
  obtain ⟨f0, hf0, hc0⟩ := haltsWith_appendUnaryConst dst c0 inp t₀ 0 ts hun0 hdhd
  have hc0' : (appendUnaryConst dst c0).HaltsWith inp t₀ ts (4 * c0 + 5)
      (setWorkTape (setWorkTape ts dst f0 0) src (ts.workTapes src) 0) := by
    have hc0m := haltsWith_mono hc0 (by omega : 4 * 0 + 3 * c0 + 5 ≤ 4 * c0 + 5)
    convert hc0m using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hls : l = src
      · subst hls; simp [hne]
      · simp [hls]
    · funext l; by_cases hls : l = src
      · subst hls; simp [hne, hshd]
      · simp [hls]
  have hrep : ∀ r ≤ c1, ∃ f_r, IsUnaryTape f_r (c0 + r * w) ∧
      ∀ t₁, (repeatBlock (appendUnaryFromWork src dst) r).HaltsWith inp t₁
        (setWorkTape (setWorkTape ts dst f0 0) src (ts.workTapes src) 0)
        (r * (4 * (c0 + c1 * w) + 6 * w + 10))
        (setWorkTape (setWorkTape ts dst f_r 0) src (ts.workTapes src) 0) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨f0, by simpa using hf0, fun t₁ ↦ ⟨0, Nat.zero_le _, haltsAt_noop inp t₁ _⟩⟩
    | succ r ih =>
      intro hr
      obtain ⟨f_r, hfr, hih⟩ := ih (Nat.le_of_succ_le hr)
      have hstep : ∀ t₂, ∃ f_n, IsUnaryTape f_n (c0 + (r + 1) * w) ∧
          (appendUnaryFromWork src dst).HaltsWith inp t₂
            (setWorkTape (setWorkTape ts dst f_r 0) src (ts.workTapes src) 0)
            (4 * (c0 + c1 * w) + 6 * w + 10)
            (setWorkTape (setWorkTape ts dst f_n 0) src (ts.workTapes src) 0) := by
        intro t₂
        obtain ⟨f_n, hfn, hw⟩ := haltsWith_appendUnaryFromWork hne inp t₂ (c0 + r * w) w
          (setWorkTape (setWorkTape ts dst f_r 0) src (ts.workTapes src) 0)
          (fun j hj ↦ by simp [hnon j hj]) (by simp [hleft]) (by simp [hend])
          (by simp) (by simpa [hne.symm] using hfr) (by simp [hne.symm])
        have heq : setWorkTape (setWorkTape
              (setWorkTape (setWorkTape ts dst f_r 0) src (ts.workTapes src) 0) dst f_n 0) src
              ((setWorkTape (setWorkTape ts dst f_r 0) src (ts.workTapes src) 0).workTapes src) 0 =
            setWorkTape (setWorkTape ts dst f_n 0) src (ts.workTapes src) 0 := by
          refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
          · by_cases hls : l = src
            · subst hls; simp
            · by_cases hld : l = dst
              · subst hld; simp [hne.symm]
              · simp [hls, hld]
          · by_cases hls : l = src
            · subst hls; simp
            · by_cases hld : l = dst
              · subst hld; simp [hne.symm]
              · simp [hls, hld]
        rw [heq] at hw
        have hm : c0 + r * w ≤ c0 + c1 * w := by nlinarith
        exact ⟨f_n, by simpa [Nat.succ_mul, Nat.add_assoc] using hfn,
          haltsWith_mono hw (by omega)⟩
      rcases hstep 0 with ⟨f_n, hfn, _⟩
      refine ⟨f_n, hfn, fun t₁ ↦ ?_⟩
      have hw' : ∀ t₂, (appendUnaryFromWork src dst).HaltsWith inp t₂
          (setWorkTape (setWorkTape ts dst f_r 0) src (ts.workTapes src) 0)
          (4 * (c0 + c1 * w) + 6 * w + 10)
          (setWorkTape (setWorkTape ts dst f_n 0) src (ts.workTapes src) 0) := by
        intro t₂
        obtain ⟨f_n', hfn', hw2⟩ := hstep t₂
        rwa [hfn'.eq hfn] at hw2
      exact haltsWith_mono (haltsWith_seq_any (hih t₁) hw') (by nlinarith)
  obtain ⟨f_d, hfd, hrep'⟩ := hrep c1 le_rfl
  exact ⟨f_d, hfd, haltsWith_seq_any hc0' hrep'⟩

/-- Advance `workHeads tgt` right by `L` steps using unary counter `ctr = 1^L` (`tgt ≠ ctr`),
rewinding `ctr` to `0`. -/
@[expose] def advanceWorkByUnary {k : ℕ} (tgt ctr : Fin k) : TMBlock k :=
  seq
    (whileLoop (fun _ ws _ ↦ decide (ws ctr ≠ .blank))
      (workAct2 ctr tgt (fun _ c t ↦ ((c, .right), (t, .right)))))
    (rewindFromEndWork ctr)

theorem haltsWith_advanceWorkByUnary {k : ℕ} {tgt ctr : Fin k} (hne : tgt ≠ ctr)
    (inp : ℕ → RATMSym) (t₀ L : ℕ) (ts : RATMTapes k)
    (hctr : IsUnaryTape (ts.workTapes ctr) L) (hchd : ts.workHeads ctr = 0)
    (hthd : ts.workHeads tgt = 0) :
    (advanceWorkByUnary tgt ctr).HaltsWith inp t₀ ts (4 * L + 5)
      (setWorkTape (setWorkTape ts tgt (ts.workTapes tgt) L) ctr (ts.workTapes ctr) 0) := by
  have hloop := haltsWith_while_budget
    (cond := fun _ ws _ ↦ decide (ws ctr ≠ .blank))
    (body := workAct2 ctr tgt (fun _ c t ↦ ((c, .right), (t, .right))))
    (inp := inp)
    (inv := fun rem bud _ ts1 ↦
      ts1 = setWorkTape (setWorkTape ts tgt (ts.workTapes tgt) (L - rem : ℕ))
        ctr (ts.workTapes ctr) (L - rem : ℕ) ∧ rem ≤ L ∧ 2 * rem ≤ bud)
    (post := fun ts1 ↦
      ts1 = setWorkTape (setWorkTape ts tgt (ts.workTapes tgt) L) ctr (ts.workTapes ctr) L)
    (hdone := fun bud _ ts1 ⟨hts1, _, _⟩ ↦ by
      subst hts1
      exact ⟨by simp [hctr.2 L (Or.inr le_rfl)], by simp⟩)
    (hstep := fun rem bud t ts1 ⟨hts1, hrem, hbud⟩ ↦ by
      subst hts1
      set r := L - (rem + 1)
      have hrL : r < L := by omega
      have hrs : r + 1 = L - rem := by omega
      have hcond : decide ((setWorkTape (setWorkTape ts tgt (ts.workTapes tgt) r)
          ctr (ts.workTapes ctr) r).workTapes ctr
          ((setWorkTape (setWorkTape ts tgt (ts.workTapes tgt) r)
          ctr (ts.workTapes ctr) r).workHeads ctr) ≠ .blank) = true := by
        simp [hctr.1 r hrL]
      have hbody : (workAct2 ctr tgt (fun _ c t ↦ ((c, .right), (t, .right)))).HaltsAt
          inp (t + 1)
          (setWorkTape (setWorkTape ts tgt (ts.workTapes tgt) r) ctr (ts.workTapes ctr) r) 1
          (setWorkTape (setWorkTape ts tgt (ts.workTapes tgt) (r + 1 : ℕ))
            ctr (ts.workTapes ctr) (r + 1 : ℕ)) := by
        have hact := haltsAt_workAct2 hne.symm
          (fun _ c t ↦ ((c, .right), (t, .right))) inp (t + 1)
          (setWorkTape (setWorkTape ts tgt (ts.workTapes tgt) r) ctr (ts.workTapes ctr) r)
        dsimp only at hact
        convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hlc : l = ctr
          · subst hlc; simp [hne.symm]
          · by_cases hlt : l = tgt
            · subst hlt; simp [hne]
            · simp [hlc, hlt]
        · funext l
          by_cases hlc : l = ctr
          · subst hlc; simp [hne.symm, TapeMove.delta]
          · by_cases hlt : l = tgt
            · subst hlt; simp [hne, TapeMove.delta]
            · simp [hlc, hlt]
      refine ⟨hcond, 1, _, bud - 2, by omega, hbody, ?_⟩
      rw [← hrs]
      exact ⟨rfl, by omega, by omega⟩)
    L (2 * L) t₀ ts (by
      refine ⟨?_, le_rfl, le_rfl⟩
      simp only [Nat.sub_self, Nat.cast_zero]
      refine RATMTapes.ext ?_ ?_ rfl rfl
      · funext l z; by_cases hlc : l = ctr
        · subst hlc; simp
        · by_cases hlt : l = tgt
          · subst hlt; simp [hne]
          · simp [hlc, hlt]
      · funext l; by_cases hlc : l = ctr
        · subst hlc; simp [hchd]
        · by_cases hlt : l = tgt
          · subst hlt; simp [hne, hthd]
          · simp [hlc, hlt])
  rcases hloop with ⟨ts1, rfl, hw1⟩
  have hrew : ∀ t₁, (rewindFromEndWork ctr).HaltsWith inp t₁
      (setWorkTape (setWorkTape ts tgt (ts.workTapes tgt) L) ctr (ts.workTapes ctr) L)
      (2 * L + 4)
      (setWorkTape (setWorkTape ts tgt (ts.workTapes tgt) L) ctr (ts.workTapes ctr) 0) := by
    intro t₁
    have hr := haltsWith_rewindFromEndWork ctr inp t₁ L
      (setWorkTape (setWorkTape ts tgt (ts.workTapes tgt) L) ctr (ts.workTapes ctr) L)
      (fun j hj ↦ by simp [hctr.1 j hj]) (by simp [hctr.2 (-1) (Or.inl (by omega))]) (by simp)
    rw [setWorkTape_setWorkTape] at hr
    simpa [setWorkTape] using hr
  exact haltsWith_mono (haltsWith_seq_any hw1 hrew) (by omega)

/-- Copy `L` symbols from `src` starting at offset `off` (using unary counter `ctr = 1^L`) onto
blank `dst`, rewinding `ctr`, `dst`, and `src` back to `0`. -/
@[expose] def copyWorkSlice {k : ℕ} (src dst ctr : Fin k) : TMBlock k :=
  seq
    (whileLoop (fun _ ws _ ↦ decide (ws ctr ≠ .blank))
      (seq (workAct2 src dst (fun _ s _ ↦ ((s, .right), (s, .right))))
        (workMoveRight ctr)))
    (seq (rewindFromEndWork ctr) (seq (rewindFromEndWork dst) (rewindAnyWork src)))

theorem haltsWith_copyWorkSlice {k : ℕ} {src dst ctr : Fin k}
    (hsd : src ≠ dst) (hsc : src ≠ ctr) (hdc : dst ≠ ctr)
    (inp : ℕ → RATMSym) (t₀ w off L : ℕ) (hoffL : off + L ≤ w) (ts : RATMTapes k)
    (hnon : ∀ j : ℕ, j < w → ts.workTapes src j ≠ .blank)
    (hleft : ts.workTapes src (-1) = .blank)
    (hend : ts.workTapes src w = .blank) (hshd : ts.workHeads src = off)
    (hdblank : IsBlankTape (ts.workTapes dst)) (hdhd : ts.workHeads dst = 0)
    (hctr : IsUnaryTape (ts.workTapes ctr) L) (hchd : ts.workHeads ctr = 0) :
    ∃ f_d,
      (∀ j : ℕ, j < L → f_d j = ts.workTapes src (off + j : ℕ)) ∧
      (∀ z : ℤ, z < 0 ∨ (L : ℤ) ≤ z → f_d z = .blank) ∧
      (copyWorkSlice src dst ctr).HaltsWith inp t₀ ts (7 * L + 2 * w + 14)
        (setWorkTape (setWorkTape (setWorkTape ts dst f_d 0) ctr (ts.workTapes ctr) 0)
          src (ts.workTapes src) 0) := by
  let partDst : ℕ → ℤ → RATMSym := fun r z ↦
    if 0 ≤ z ∧ z < (r : ℤ) then ts.workTapes src ((off + z.toNat : ℕ) : ℤ) else .blank
  have hloop := haltsWith_while_budget
    (cond := fun _ ws _ ↦ decide (ws ctr ≠ .blank))
    (body := seq (workAct2 src dst (fun _ s _ ↦ ((s, .right), (s, .right))))
      (workMoveRight ctr))
    (inp := inp)
    (inv := fun rem bud _ ts1 ↦
      ts1 = setWorkTape (setWorkTape (setWorkTape ts dst (partDst (L - rem)) (L - rem : ℕ))
        ctr (ts.workTapes ctr) (L - rem : ℕ)) src (ts.workTapes src) (off + (L - rem) : ℕ) ∧
      rem ≤ L ∧ 3 * rem ≤ bud)
    (post := fun ts1 ↦
      ts1 = setWorkTape (setWorkTape (setWorkTape ts dst (partDst L) L)
        ctr (ts.workTapes ctr) L) src (ts.workTapes src) (off + L : ℕ))
    (hdone := fun bud _ ts1 ⟨hts1, _, _⟩ ↦ by
      subst hts1
      exact ⟨by simp [hsc.symm, hctr.2 L (Or.inr le_rfl)], by simp⟩)
    (hstep := fun rem bud t ts1 ⟨hts1, hrem, hbud⟩ ↦ by
      subst hts1
      set r := L - (rem + 1)
      have hrL : r < L := by omega
      have hrs : r + 1 = L - rem := by omega
      let tsA := setWorkTape (setWorkTape (setWorkTape ts dst (partDst r) r)
        ctr (ts.workTapes ctr) r) src (ts.workTapes src) (off + r : ℕ)
      let tsM := setWorkTape (setWorkTape (setWorkTape ts dst (partDst (r + 1)) (r + 1 : ℕ))
        ctr (ts.workTapes ctr) r) src (ts.workTapes src) (off + (r + 1) : ℕ)
      let tsB := setWorkTape (setWorkTape (setWorkTape ts dst (partDst (r + 1)) (r + 1 : ℕ))
        ctr (ts.workTapes ctr) (r + 1 : ℕ)) src (ts.workTapes src) (off + (r + 1) : ℕ)
      have hcond : decide (tsA.workTapes ctr (tsA.workHeads ctr) ≠ .blank) = true := by
        simp [tsA, hsc.symm, hctr.1 r hrL]
      have h1 : (workAct2 src dst (fun _ s _ ↦ ((s, .right), (s, .right)))).HaltsAt
          inp (t + 1) tsA 1 tsM := by
        have hact := haltsAt_workAct2 hsd (fun _ s _ ↦ ((s, .right), (s, .right))) inp (t + 1) tsA
        dsimp only at hact
        convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hls : l = src
          · subst hls
            simp only [tsA, tsM, workTapes_setWorkTape_self, workHeads_setWorkTape_self,
              workTapes_setWorkTape_ne hsd]
            by_cases hzr : z = ((off + r : ℕ) : ℤ)
            · subst hzr; simp
            · rw [Function.update_of_ne hzr]
          · by_cases hld : l = dst
            · subst hld
              simp only [tsA, tsM, workTapes_setWorkTape_ne hsd.symm,
                workHeads_setWorkTape_ne hsd.symm, workTapes_setWorkTape_ne hdc,
                workHeads_setWorkTape_ne hdc, workTapes_setWorkTape_self,
                workHeads_setWorkTape_self, partDst]
              by_cases hzr : z = (r : ℤ)
              · subst hzr; simp
              · rw [Function.update_of_ne (by simpa using hzr)]
                split_ifs <;> first | rfl | omega
            · by_cases hlc : l = ctr
              · subst hlc; simp [tsA, tsM, hsc.symm, hdc.symm]
              · simp [tsA, tsM, hls, hld, hlc]
        · funext l
          by_cases hls : l = src
          · subst hls; simp [tsA, tsM, hsd, TapeMove.delta]; omega
          · by_cases hld : l = dst
            · subst hld; simp [tsA, tsM, hsd.symm, hdc, TapeMove.delta]
            · by_cases hlc : l = ctr
              · subst hlc; simp [tsA, tsM, hsc.symm, hdc.symm]
              · simp [tsA, tsM, hls, hld, hlc]
      have h2 : (workMoveRight ctr).HaltsAt inp (t + 1 + 1) tsM 1 tsB := by
        have hact := haltsAt_workAct ctr (fun _ s ↦ (s, .right)) inp (t + 1 + 1) tsM
        dsimp only [workMoveRight]; dsimp only at hact
        convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hls : l = src
          · subst hls; simp [tsM, tsB, hsc]
          · by_cases hlc : l = ctr
            · subst hlc
              simp only [tsM, tsB, workTapes_setWorkTape_self, workHeads_setWorkTape_self,
                workTapes_setWorkTape_ne hsc.symm, workHeads_setWorkTape_ne hsc.symm]
              by_cases hzr : z = (r : ℤ)
              · subst hzr; simp
              · rw [Function.update_of_ne hzr]
            · simp [tsM, tsB, hls, hlc]
        · funext l
          by_cases hls : l = src
          · subst hls; simp [tsM, tsB, hsc]
          · by_cases hlc : l = ctr
            · subst hlc; simp [tsM, tsB, hsc.symm, TapeMove.delta]
            · simp [tsM, tsB, hls, hlc]
      refine ⟨hcond, 2, tsB, bud - 3, by omega, haltsAt_seq h1 h2, ?_⟩
      rw [← hrs]
      exact ⟨rfl, by omega, by omega⟩)
    L (3 * L) t₀ ts (by
      refine ⟨?_, le_rfl, le_rfl⟩
      simp only [Nat.sub_self, Nat.add_zero, Nat.cast_zero]
      refine RATMTapes.ext ?_ ?_ rfl rfl
      · funext l z
        by_cases hls : l = src
        · subst hls; simp
        · by_cases hlc : l = ctr
          · subst hlc; simp [hsc.symm]
          · by_cases hld : l = dst
            · subst hld; simp [hsd.symm, hdc, partDst, hdblank z]
            · simp [hls, hlc, hld]
      · funext l
        by_cases hls : l = src
        · subst hls; simp [hshd]
        · by_cases hlc : l = ctr
          · subst hlc; simp [hsc.symm, hchd]
          · by_cases hld : l = dst
            · subst hld; simp [hsd.symm, hdc, hdhd]
            · simp [hls, hlc, hld])
  rcases hloop with ⟨ts1, rfl, hwloop⟩
  let f_d := partDst L
  let tsC0 := setWorkTape (setWorkTape (setWorkTape ts dst f_d L) ctr (ts.workTapes ctr) L)
    src (ts.workTapes src) (off + L : ℕ)
  let tsC1 := setWorkTape (setWorkTape (setWorkTape ts dst f_d L) ctr (ts.workTapes ctr) 0)
    src (ts.workTapes src) (off + L : ℕ)
  let tsD1 := setWorkTape (setWorkTape (setWorkTape ts dst f_d 0) ctr (ts.workTapes ctr) 0)
    src (ts.workTapes src) (off + L : ℕ)
  let tsFin := setWorkTape (setWorkTape (setWorkTape ts dst f_d 0) ctr (ts.workTapes ctr) 0)
    src (ts.workTapes src) 0
  have hrewC : ∀ t₁, (rewindFromEndWork ctr).HaltsWith inp t₁ tsC0 (2 * L + 4) tsC1 := fun t₁ ↦ by
    have hr := haltsWith_rewindFromEndWork ctr inp t₁ L tsC0
      (fun j hj ↦ by simp [tsC0, hsc.symm, hctr.1 j hj])
      (by simp [tsC0, hsc.symm, hctr.2 (-1) (Or.inl (by omega))]) (by simp [tsC0, hsc.symm])
    convert hr using 1
    refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
    · by_cases hls : l = src
      · subst hls; simp [tsC0, tsC1, hsc]
      · by_cases hlc : l = ctr
        · subst hlc; simp [tsC0, tsC1, hsc.symm]
        · simp [tsC0, tsC1, hls, hlc]
    · by_cases hls : l = src
      · subst hls; simp [tsC0, tsC1, hsc]
      · by_cases hlc : l = ctr
        · subst hlc; simp [tsC0, tsC1, hsc.symm]
        · simp [tsC0, tsC1, hls, hlc]
  have hrewD : ∀ t₁, (rewindFromEndWork dst).HaltsWith inp t₁ tsC1 (2 * L + 4) tsD1 := fun t₁ ↦ by
    have hr := haltsWith_rewindFromEndWork dst inp t₁ L tsC1
      (fun j hj ↦ by
        simp only [tsC1, workTapes_setWorkTape_ne hsd.symm, workTapes_setWorkTape_ne hdc,
          workTapes_setWorkTape_self, f_d, partDst]
        split_ifs
        · exact hnon (off + j) (by omega)
        · omega)
      (by simp [tsC1, hsd.symm, hdc, f_d, partDst]) (by simp [tsC1, hsd.symm, hdc])
    convert hr using 1
    refine RATMTapes.ext (funext fun l ↦ funext fun z ↦ ?_) (funext fun l ↦ ?_) rfl rfl
    · by_cases hls : l = src
      · subst hls; simp [tsC1, tsD1, hsd]
      · by_cases hlc : l = ctr
        · subst hlc; simp [tsC1, tsD1, hsc.symm, hdc.symm]
        · by_cases hld : l = dst
          · subst hld; simp [tsC1, tsD1, hsd.symm, hdc]
          · simp [tsC1, tsD1, hls, hlc, hld]
    · by_cases hls : l = src
      · subst hls; simp [tsC1, tsD1, hsd]
      · by_cases hlc : l = ctr
        · subst hlc; simp [tsC1, tsD1, hsc.symm, hdc.symm]
        · by_cases hld : l = dst
          · subst hld; simp [tsC1, tsD1, hsd.symm, hdc]
          · simp [tsC1, tsD1, hls, hlc, hld]
  have hrewS : ∀ t₁, (rewindAnyWork src).HaltsWith inp t₁ tsD1 (2 * w + 5) tsFin := by
    intro t₁
    have hr := haltsWith_rewindAnyWork src inp t₁ w (off + L) hoffL tsD1
      (fun j hj ↦ by simp [tsD1, hnon j hj]) (by simp [tsD1, hleft])
      (by simp [tsD1, hend]) (by simp [tsD1])
    simpa [tsD1, tsFin] using hr
  have hfd_in : ∀ j : ℕ, j < L → f_d j = ts.workTapes src (off + j : ℕ) := fun j hj ↦ by
    simp only [f_d, partDst]
    split_ifs
    · simp
    · omega
  have hfd_out : ∀ z : ℤ, z < 0 ∨ (L : ℤ) ≤ z → f_d z = .blank := fun z hz ↦ by
    simp only [f_d, partDst]
    split_ifs <;> first | rfl | omega
  have hfin := haltsWith_seq_any hwloop (fun t₁ ↦ haltsWith_seq_any (hrewC t₁)
    (fun t₂ ↦ haltsWith_seq_any (hrewD t₂) hrewS))
  exact ⟨f_d, hfd_in, hfd_out, haltsWith_mono hfin (by omega)⟩

/-! ### Single-Pass Binary Comparison (`workBinCmp`) -/

/-- Comparison result encoded in cell `0` of `flag`: `.blank` for `=`, `.zero` for `<`,
`.one` for `>`. -/
@[expose] def cmpSym (u v : ℕ) : RATMSym :=
  if u = v then .blank else if u < v then .zero else .one

/-- One LSB-to-MSB step of `workBinCmp`. -/
@[expose] def workBinCmpStep {k : ℕ} (a b flag : Fin k) : TMBlock k :=
  act (fun _ ws ix ↦
    let b1 := decide (ws a = .one)
    let b2 := decide (ws b = .one)
    let fl' := if b1 = b2 then ws flag else if !b1 && b2 then .zero else .one
    let mvA := if ws a = .blank then TapeMove.stay else .right
    let mvB := if ws b = .blank then TapeMove.stay else .right
    (fun l ↦
      if l = a then (ws a, mvA)
      else if l = b then (ws b, mvB)
      else if l = flag then (fl', .stay)
      else (ws l, .stay), (ix, .stay)))

/-- Compare two `IsBinTape` work tapes `a` and `b` in one pass, storing `cmpSym x y` at
`flag 0` and rewinding `a` and `b` to `0`. -/
@[expose] def workBinCmp {k : ℕ} (a b flag : Fin k) : TMBlock k :=
  seq
    (whileLoop (fun _ ws _ ↦ decide (ws a ≠ .blank) || decide (ws b ≠ .blank))
      (workBinCmpStep a b flag))
    (seq (rewindAnyWork a) (rewindAnyWork b))

private theorem bitSlice_eq_of_isBinTape {t : ℤ → RATMSym} {w x N : ℕ}
    (h : IsBinTape t w x) (hN : w ≤ N) :
    ∑ i ∈ Finset.range N, (if t i = .one then 1 else 0) * 2 ^ i = x := by
  have hsplit : ∑ i ∈ Finset.range N, (if t i = .one then 1 else 0) * 2 ^ i =
      ∑ i ∈ Finset.range w, (if t i = .one then 1 else 0) * 2 ^ i +
      ∑ i ∈ Finset.Ico w N, (if t i = .one then 1 else 0) * 2 ^ i := by
    rw [← Finset.sum_range_add_sum_Ico _ hN]
  rw [hsplit, h.2.2]
  have hzero : ∑ i ∈ Finset.Ico w N, (if t i = .one then 1 else 0) * 2 ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiw : w ≤ i := (Finset.mem_Ico.mp hi).1
    rw [h.2.1 i (Or.inr (by omega))]
    simp
  rw [hzero, Nat.add_zero]

private theorem cmpSym_succ {X Y b1 b2 r : ℕ} (hX : X < 2 ^ r) (hY : Y < 2 ^ r)
    (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) :
    cmpSym (X + b1 * 2 ^ r) (Y + b2 * 2 ^ r) =
      if decide (b1 = 1) = decide (b2 = 1) then cmpSym X Y
      else if !(decide (b1 = 1)) && decide (b2 = 1) then .zero else .one := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1 with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb2 with rfl | rfl
  · simp [cmpSym]
  · simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul]
    rw [cmpSym, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : X < Y + 2 ^ r) h)]
    rfl
  · simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul]
    rw [cmpSym, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    rfl
  · simp [cmpSym]

theorem haltsWith_workBinCmp {k : ℕ} {a b flag : Fin k}
    (hab : a ≠ b) (haf : a ≠ flag) (hbf : b ≠ flag)
    (inp : ℕ → RATMSym) (t₀ wa wb x y : ℕ) (ts : RATMTapes k)
    (ha : IsBinTape (ts.workTapes a) wa x) (hahd : ts.workHeads a = 0)
    (hb : IsBinTape (ts.workTapes b) wb y) (hbhd : ts.workHeads b = 0)
    (hfl : IsBlankTape (ts.workTapes flag)) (hflhd : ts.workHeads flag = 0) :
    (workBinCmp a b flag).HaltsWith inp t₀ ts (2 * max wa wb + 2 * wa + 2 * wb + 11)
      (setWorkTape ts flag (Function.update (ts.workTapes flag) 0 (cmpSym x y)) 0) := by
  let W := max wa wb
  let X : ℕ → ℕ := fun r ↦
    ∑ i ∈ Finset.range r, (if ts.workTapes a i = .one then 1 else 0) * 2 ^ i
  let Y : ℕ → ℕ := fun r ↦
    ∑ i ∈ Finset.range r, (if ts.workTapes b i = .one then 1 else 0) * 2 ^ i
  have hX_lt : ∀ r, X r < 2 ^ r := fun r ↦
    sum_two_pow_lt r _ (fun i _ ↦ by split_ifs <;> omega)
  have hY_lt : ∀ r, Y r < 2 ^ r := fun r ↦
    sum_two_pow_lt r _ (fun i _ ↦ by split_ifs <;> omega)
  have ha_non : ∀ j < wa, ts.workTapes a j ≠ .blank := fun j hj ↦ by
    rcases ha.1 j hj with h | h <;> simp [h]
  have hb_non : ∀ j < wb, ts.workTapes b j ≠ .blank := fun j hj ↦ by
    rcases hb.1 j hj with h | h <;> simp [h]
  let mkSt : ℕ → RATMTapes k := fun r ↦
    setWorkTape (setWorkTape (setWorkTape ts flag
      (Function.update (ts.workTapes flag) 0 (cmpSym (X r) (Y r))) 0)
      b (ts.workTapes b) (min r wb : ℕ))
      a (ts.workTapes a) (min r wa : ℕ)
  have hma : min W wa = wa := Nat.min_eq_right (le_max_left wa wb)
  have hmb : min W wb = wb := Nat.min_eq_right (le_max_right wa wb)
  have hloop := haltsWith_while_budget
    (cond := fun _ ws _ ↦ decide (ws a ≠ .blank) || decide (ws b ≠ .blank))
    (body := workBinCmpStep a b flag)
    (inp := inp)
    (inv := fun rem bud _ ts1 ↦ ts1 = mkSt (W - rem) ∧ rem ≤ W ∧ 2 * rem ≤ bud)
    (post := fun ts1 ↦ ts1 = mkSt W)
    (hdone := fun bud _ ts1 ⟨hts1, _, _⟩ ↦ by
      subst hts1
      simp only [Nat.sub_zero]
      have haW : (mkSt W).workTapes a ((mkSt W).workHeads a) = .blank := by
        have hhd : (mkSt W).workHeads a = (wa : ℤ) := by
          simp only [mkSt, workHeads_setWorkTape_self, hma]
        rw [hhd]; simp only [mkSt, workTapes_setWorkTape_self]
        exact ha.2.1 wa (Or.inr le_rfl)
      have hbW : (mkSt W).workTapes b ((mkSt W).workHeads b) = .blank := by
        have hhd : (mkSt W).workHeads b = (wb : ℤ) := by
          simp only [mkSt, workHeads_setWorkTape_ne hab.symm, workHeads_setWorkTape_self, hmb]
        rw [hhd]
        simp only [mkSt, workTapes_setWorkTape_ne hab.symm, workTapes_setWorkTape_self]
        exact hb.2.1 wb (Or.inr le_rfl)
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
        · have hmin : min r wa = r := Nat.min_eq_left (Nat.le_of_lt hra)
          simp [hmin, ha_non r hra]
        · have hrb : r < wb := by omega
          have hmin : min r wb = r := Nat.min_eq_left (Nat.le_of_lt hrb)
          simp [hmin, hb_non r hrb]
      have hbody : (workBinCmpStep a b flag).HaltsAt inp (t + 1) (mkSt r) 1 (mkSt (r + 1)) := by
        have hact := haltsAt_act (k := k)
          (fun _ ws ix ↦
            let b1 := decide (ws a = .one)
            let b2 := decide (ws b = .one)
            let fl' := if b1 = b2 then ws flag else if !b1 && b2 then .zero else .one
            let mvA := if ws a = .blank then TapeMove.stay else .right
            let mvB := if ws b = .blank then TapeMove.stay else .right
            (fun l ↦
              if l = a then (ws a, mvA)
              else if l = b then (ws b, mvB)
              else if l = flag then (fl', .stay)
              else (ws l, .stay), (ix, .stay)))
          inp (t + 1) (mkSt r)
        dsimp only [workBinCmpStep]
        convert hact using 1
        have ha_head : (mkSt r).workHeads a = (min r wa : ℕ) := by simp [mkSt]
        have hb_head : (mkSt r).workHeads b = (min r wb : ℕ) := by
          simp [mkSt, hab.symm]
        have hfl_head : (mkSt r).workHeads flag = 0 := by
          simp [mkSt, haf.symm, hbf.symm]
        have ha_sym : (mkSt r).workTapes a ((mkSt r).workHeads a) = ts.workTapes a r := by
          rw [ha_head]
          simp only [mkSt, workTapes_setWorkTape_self]
          rcases Nat.lt_or_ge r wa with hra | hra
          · simp [Nat.min_eq_left (Nat.le_of_lt hra)]
          · simp [Nat.min_eq_right hra, ha.2.1 wa (Or.inr le_rfl), ha.2.1 r (Or.inr (by omega))]
        have hb_sym : (mkSt r).workTapes b ((mkSt r).workHeads b) = ts.workTapes b r := by
          rw [hb_head]
          simp only [mkSt, workTapes_setWorkTape_ne hab.symm, workTapes_setWorkTape_self]
          rcases Nat.lt_or_ge r wb with hrb | hrb
          · simp [Nat.min_eq_left (Nat.le_of_lt hrb)]
          · simp [Nat.min_eq_right hrb, hb.2.1 wb (Or.inr le_rfl), hb.2.1 r (Or.inr (by omega))]
        have hfl_sym : (mkSt r).workTapes flag ((mkSt r).workHeads flag) =
            cmpSym (X r) (Y r) := by
          simp [mkSt, haf.symm, hbf.symm]
        have hcmp_succ :
            cmpSym (X (r + 1)) (Y (r + 1)) =
              if decide (ts.workTapes a r = .one) = decide (ts.workTapes b r = .one) then
                cmpSym (X r) (Y r)
              else if !(decide (ts.workTapes a r = .one)) &&
                  decide (ts.workTapes b r = .one) then .zero else .one := by
          have hXs : X (r + 1) =
              X r + (if ts.workTapes a r = .one then 1 else 0) * 2 ^ r := by
            simp [X, Finset.sum_range_succ]
          have hYs : Y (r + 1) =
              Y r + (if ts.workTapes b r = .one then 1 else 0) * 2 ^ r := by
            simp [Y, Finset.sum_range_succ]
          rw [hXs, hYs]
          have hc := cmpSym_succ (hX_lt r) (hY_lt r)
            (b1 := if ts.workTapes a r = .one then 1 else 0)
            (b2 := if ts.workTapes b r = .one then 1 else 0)
            (by split_ifs <;> omega) (by split_ifs <;> omega)
          convert hc using 2 <;> simp
        refine RATMTapes.ext ?_ ?_ (by simp [mkSt, setWorkTape])
          (by simp [mkSt, setWorkTape, TapeMove.delta])
        · dsimp only; funext l z
          by_cases hla : l = a
          · subst hla
            simp only [ha_sym]
            rw [ha_head]
            simp only [mkSt, workTapes_setWorkTape_self, ↓reduceIte]
            by_cases hzm : z = (min r wa : ℕ)
            · subst hzm
              rw [Function.update_self]
              rcases Nat.lt_or_ge r wa with hra | hra
              · simp [Nat.min_eq_left (Nat.le_of_lt hra)]
              · simp [Nat.min_eq_right hra, ha.2.1 wa (Or.inr le_rfl),
                  ha.2.1 r (Or.inr (by omega))]
            · rw [Function.update_of_ne hzm]
          · by_cases hlb : l = b
            · subst hlb
              simp only [hb_sym]
              rw [hb_head]
              simp only [mkSt, workTapes_setWorkTape_ne hab.symm, workTapes_setWorkTape_self,
                hab.symm, ↓reduceIte]
              by_cases hzm : z = (min r wb : ℕ)
              · subst hzm
                rw [Function.update_self]
                rcases Nat.lt_or_ge r wb with hrb | hrb
                · simp [Nat.min_eq_left (Nat.le_of_lt hrb)]
                · simp [Nat.min_eq_right hrb, hb.2.1 wb (Or.inr le_rfl),
                    hb.2.1 r (Or.inr (by omega))]
              · rw [Function.update_of_ne hzm]
            · by_cases hlf : l = flag
              · subst hlf
                simp only [hfl_sym, ha_sym, hb_sym]
                rw [hfl_head]
                simp only [mkSt, workTapes_setWorkTape_ne haf.symm,
                  workTapes_setWorkTape_ne hbf.symm, workTapes_setWorkTape_self,
                  haf.symm, hbf.symm, ↓reduceIte, hcmp_succ]
                by_cases hz0 : z = 0
                · subst hz0; simp
                · simp only [Function.update_of_ne hz0]
              · simp [mkSt, hla, hlb, hlf]
        · dsimp only; funext l
          by_cases hla : l = a
          · subst hla
            simp only [ha_sym]
            rw [ha_head]
            simp only [mkSt, workHeads_setWorkTape_self, ↓reduceIte]
            rcases Nat.lt_or_ge r wa with hra | hra
            · split_ifs with hbl
              · exact absurd hbl (ha_non r hra)
              · simp only [TapeMove.delta]; omega
            · split_ifs with hbl
              · simp only [TapeMove.delta]; omega
              · exact absurd (ha.2.1 r (Or.inr (by omega))) hbl
          · by_cases hlb : l = b
            · subst hlb
              simp only [hb_sym]
              rw [hb_head]
              simp only [mkSt, workHeads_setWorkTape_ne hab.symm, workHeads_setWorkTape_self,
                hab.symm, ↓reduceIte]
              rcases Nat.lt_or_ge r wb with hrb | hrb
              · split_ifs with hbl
                · exact absurd hbl (hb_non r hrb)
                · simp only [TapeMove.delta]; omega
              · split_ifs with hbl
                · simp only [TapeMove.delta]; omega
                · exact absurd (hb.2.1 r (Or.inr (by omega))) hbl
            · by_cases hlf : l = flag
              · subst hlf
                simp only [hfl_sym]
                rw [hfl_head]
                simp only [mkSt, workHeads_setWorkTape_ne haf.symm,
                  workHeads_setWorkTape_ne hbf.symm, workHeads_setWorkTape_self,
                  haf.symm, hbf.symm, ↓reduceIte, TapeMove.delta, add_zero]
              · simp [mkSt, hla, hlb, hlf, TapeMove.delta]
      refine ⟨hcond, 1, _, bud - 2, by omega, hbody, ?_⟩
      rw [← hrs]
      exact ⟨rfl, by omega, by omega⟩)
    W (2 * W) t₀ ts (by
      refine ⟨?_, le_rfl, le_rfl⟩
      simp only [Nat.sub_self]
      refine RATMTapes.ext ?_ ?_ rfl rfl
      · funext l z
        by_cases hla : l = a
        · subst hla; simp [mkSt]
        · by_cases hlb : l = b
          · subst hlb; simp [mkSt, hab.symm]
          · by_cases hlf : l = flag
            · subst hlf
              simp only [mkSt, workTapes_setWorkTape_ne haf.symm,
                workTapes_setWorkTape_ne hbf.symm, workTapes_setWorkTape_self]
              by_cases hz0 : z = 0
              · subst hz0; simp [cmpSym, X, Y, hfl 0]
              · rw [Function.update_of_ne hz0]
            · simp [mkSt, hla, hlb, hlf]
      · funext l
        by_cases hla : l = a
        · subst hla; simp [mkSt, hahd]
        · by_cases hlb : l = b
          · subst hlb; simp [mkSt, hab.symm, hbhd]
          · by_cases hlf : l = flag
            · subst hlf; simp [mkSt, haf.symm, hbf.symm, hflhd]
            · simp [mkSt, hla, hlb, hlf])
  rcases hloop with ⟨ts1, rfl, hwloop⟩
  have hXW : X W = x := bitSlice_eq_of_isBinTape ha (le_max_left wa wb)
  have hYW : Y W = y := bitSlice_eq_of_isBinTape hb (le_max_right wa wb)
  let tsFin := setWorkTape ts flag (Function.update (ts.workTapes flag) 0 (cmpSym x y)) 0
  have hrewA : ∀ t₁, (rewindAnyWork a).HaltsWith inp t₁ (mkSt W) (2 * wa + 5)
      (setWorkTape (setWorkTape (setWorkTape ts flag
        (Function.update (ts.workTapes flag) 0 (cmpSym x y)) 0) b (ts.workTapes b) wb)
        a (ts.workTapes a) 0) := by
    intro t₁
    have hr := haltsWith_rewindAnyWork a inp t₁ wa wa le_rfl (mkSt W)
      (fun j hj ↦ by simp [mkSt, ha_non j hj])
      (by simp [mkSt, ha.2.1 (-1) (Or.inl (by omega))])
      (by simp [mkSt, ha.2.1 wa (Or.inr le_rfl)])
      (by simp [mkSt]; omega)
    convert hr using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z
      by_cases hla : l = a
      · subst hla; simp [mkSt]
      · by_cases hlb : l = b
        · subst hlb; simp [mkSt, hab.symm]
        · by_cases hlf : l = flag
          · subst hlf; simp [mkSt, haf.symm, hbf.symm, hXW, hYW]
          · simp [mkSt, hla, hlb, hlf]
    · funext l
      by_cases hla : l = a
      · subst hla; simp [mkSt]
      · by_cases hlb : l = b
        · subst hlb; simp [mkSt, hab.symm]; omega
        · by_cases hlf : l = flag
          · subst hlf; simp [mkSt, haf.symm, hbf.symm]
          · simp [mkSt, hla, hlb, hlf]
  have hrewB : ∀ t₁, (rewindAnyWork b).HaltsWith inp t₁
      (setWorkTape (setWorkTape (setWorkTape ts flag
        (Function.update (ts.workTapes flag) 0 (cmpSym x y)) 0) b (ts.workTapes b) wb)
        a (ts.workTapes a) 0)
      (2 * wb + 5) tsFin := by
    intro t₁
    have hr := haltsWith_rewindAnyWork b inp t₁ wb wb le_rfl
      (setWorkTape (setWorkTape (setWorkTape ts flag
        (Function.update (ts.workTapes flag) 0 (cmpSym x y)) 0) b (ts.workTapes b) wb)
        a (ts.workTapes a) 0)
      (fun j hj ↦ by simp [hab.symm, hb_non j hj])
      (by simp [hab.symm, hb.2.1 (-1) (Or.inl (by omega))])
      (by simp [hab.symm, hb.2.1 wb (Or.inr le_rfl)])
      (by simp [hab.symm])
    convert hr using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z
      by_cases hla : l = a
      · subst hla; simp [tsFin, hab, haf]
      · by_cases hlb : l = b
        · subst hlb; simp [tsFin, hab.symm, hbf]
        · by_cases hlf : l = flag
          · subst hlf; simp [tsFin, haf.symm, hbf.symm]
          · simp [tsFin, hla, hlb, hlf]
    · funext l
      by_cases hla : l = a
      · subst hla; simp [tsFin, hab, haf, hahd]
      · by_cases hlb : l = b
        · subst hlb; simp [tsFin, hbf, hbhd]
        · by_cases hlf : l = flag
          · subst hlf; simp [tsFin, haf.symm, hbf.symm]
          · simp [tsFin, hla, hlb, hlf]
  have hfin := haltsWith_seq_any hwloop (fun t₁ ↦ haltsWith_seq_any (hrewA t₁) hrewB)
  exact haltsWith_mono hfin (by omega)

/-! ### Single-Pass `x + y = z` Checker (`workBinAddEq`) -/

/-- Encode `(carry, ok)` in cell `0` of `flag`: `.blank` represents `(false, true)`. -/
@[expose] def addStateEncode (c ok : Bool) : RATMSym :=
  match c, ok with
  | false, true  => .blank
  | true,  true  => .zero
  | false, false => .one
  | true,  false => .sep

/-- Decode the carry bit encoded in cell `0` of `flag` by `addStateEncode`. -/
@[expose] def addStateCarry : RATMSym → Bool
  | .zero | .sep => true
  | _ => false

/-- Decode the validity bit encoded in cell `0` of `flag` by `addStateEncode`. -/
@[expose] def addStateOk : RATMSym → Bool
  | .blank | .zero => true
  | _ => false

@[simp] theorem addStateCarry_encode (c ok : Bool) :
    addStateCarry (addStateEncode c ok) = c := by
  cases c <;> cases ok <;> rfl

@[simp] theorem addStateOk_encode (c ok : Bool) :
    addStateOk (addStateEncode c ok) = ok := by
  cases c <;> cases ok <;> rfl

theorem addStateEncode_eq_blank_iff (c ok : Bool) :
    addStateEncode c ok = .blank ↔ c = false ∧ ok = true := by
  cases c <;> cases ok <;> decide

/-- One LSB-to-MSB step checking `x + y = z` across work tapes `a, b, c`. -/
@[expose] def workBinAddEqStep {k : ℕ} (a b c flag : Fin k) : TMBlock k :=
  act (fun _ ws ix ↦
    let b1 : ℕ := if ws a = .one then 1 else 0
    let b2 : ℕ := if ws b = .one then 1 else 0
    let b3 : ℕ := if ws c = .one then 1 else 0
    let cin : ℕ := if addStateCarry (ws flag) then 1 else 0
    let s := b1 + b2 + cin
    let cout := decide (2 ≤ s)
    let ok' := addStateOk (ws flag) && decide (s % 2 = b3)
    let mvA := if ws a = .blank then TapeMove.stay else .right
    let mvB := if ws b = .blank then TapeMove.stay else .right
    let mvC := if ws c = .blank then TapeMove.stay else .right
    (fun l ↦
      if l = a then (ws a, mvA)
      else if l = b then (ws b, mvB)
      else if l = c then (ws c, mvC)
      else if l = flag then (addStateEncode cout ok', .stay)
      else (ws l, .stay), (ix, .stay)))

/-- Decide `x + y = z` for three `IsBinTape` work tapes `a, b, c`, leaving `flag 0 = .blank` iff
`x + y = z` and rewinding `a, b, c` to `0`. -/
@[expose] def workBinAddEq {k : ℕ} (a b c flag : Fin k) : TMBlock k :=
  seq
    (whileLoop
      (fun _ ws _ ↦ decide (ws a ≠ .blank) || decide (ws b ≠ .blank) || decide (ws c ≠ .blank))
      (workBinAddEqStep a b c flag))
    (seq (rewindAnyWork a) (seq (rewindAnyWork b) (rewindAnyWork c)))

private theorem addStep_arith {S Z r b1 b2 b3 : ℕ} {cin : Bool}
    (hS : S < 2 ^ r) (hZ : Z < 2 ^ r) (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1) :
    let s := b1 + b2 + (if cin then 1 else 0)
    let cout := decide (2 ≤ s)
    let S' := S + (s % 2) * 2 ^ r
    (if cin then 2 ^ r else 0) + S + (b1 + b2) * 2 ^ r =
      (if cout then 2 ^ (r + 1) else 0) + S' ∧
    S' < 2 ^ (r + 1) ∧
    (S' = Z + b3 * 2 ^ r ↔ S = Z ∧ s % 2 = b3) := by
  dsimp only
  set s := b1 + b2 + (if cin then 1 else 0)
  have hs_le : s ≤ 3 := by cases cin <;> simp [s] <;> omega
  have hs_split : s = (if decide (2 ≤ s) then 2 else 0) + s % 2 := by
    have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  have h1 : (if cin then 2 ^ r else 0) + S + (b1 + b2) * 2 ^ r =
      (if decide (2 ≤ s) then 2 ^ (r + 1) else 0) + (S + (s % 2) * 2 ^ r) := by
    have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    have hc : (if cin then 2 ^ r else 0) + (b1 + b2) * 2 ^ r = s * 2 ^ r := by
      cases cin <;> simp [s]; ring
    rw [add_right_comm, hc]
    conv_lhs => rw [hs_split]
    split_ifs <;> linarith [hp]
  have hmod : s % 2 ≤ 1 := by omega
  have h2 : S + (s % 2) * 2 ^ r < 2 ^ (r + 1) := by
    have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    nlinarith
  have h3 : S + (s % 2) * 2 ^ r = Z + b3 * 2 ^ r ↔ S = Z ∧ s % 2 = b3 := by
    constructor
    · intro heq
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmod with hsm | hsm
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb3 with hb3z | hb3o
        · rw [hsm, hb3z] at heq; simpa [hsm, hb3z] using heq
        · rw [hsm, hb3o] at heq; exfalso; omega
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb3 with hb3z | hb3o
        · rw [hsm, hb3z] at heq; exfalso; omega
        · rw [hsm, hb3o] at heq; simpa [hsm, hb3o] using heq
    · rintro ⟨rfl, rfl⟩; rfl
  exact ⟨h1, h2, h3⟩

theorem haltsWith_workBinAddEq {k : ℕ} {a b c flag : Fin k}
    (hab : a ≠ b) (hac : a ≠ c) (haf : a ≠ flag)
    (hbc : b ≠ c) (hbf : b ≠ flag) (hcf : c ≠ flag)
    (inp : ℕ → RATMSym) (t₀ wa wb wc x y z : ℕ) (ts : RATMTapes k)
    (ha : IsBinTape (ts.workTapes a) wa x) (hahd : ts.workHeads a = 0)
    (hb : IsBinTape (ts.workTapes b) wb y) (hbhd : ts.workHeads b = 0)
    (hc : IsBinTape (ts.workTapes c) wc z) (hchd : ts.workHeads c = 0)
    (hfl : IsBlankTape (ts.workTapes flag)) (hflhd : ts.workHeads flag = 0) :
    ∃ res : RATMSym, (res = .blank ↔ x + y = z) ∧
      (workBinAddEq a b c flag).HaltsWith inp t₀ ts
        (2 * max (max wa wb) wc + 2 * wa + 2 * wb + 2 * wc + 16)
        (setWorkTape ts flag (Function.update (ts.workTapes flag) 0 res) 0) := by
  let W := max (max wa wb) wc
  let X : ℕ → ℕ := fun r ↦
    ∑ i ∈ Finset.range r, (if ts.workTapes a i = .one then 1 else 0) * 2 ^ i
  let Y : ℕ → ℕ := fun r ↦
    ∑ i ∈ Finset.range r, (if ts.workTapes b i = .one then 1 else 0) * 2 ^ i
  let Z : ℕ → ℕ := fun r ↦
    ∑ i ∈ Finset.range r, (if ts.workTapes c i = .one then 1 else 0) * 2 ^ i
  have hX_lt : ∀ r, X r < 2 ^ r := fun r ↦ sum_two_pow_lt r _ (fun i _ ↦ by split_ifs <;> omega)
  have hY_lt : ∀ r, Y r < 2 ^ r := fun r ↦ sum_two_pow_lt r _ (fun i _ ↦ by split_ifs <;> omega)
  have hZ_lt : ∀ r, Z r < 2 ^ r := fun r ↦ sum_two_pow_lt r _ (fun i _ ↦ by split_ifs <;> omega)
  have ha_non : ∀ j < wa, ts.workTapes a j ≠ .blank := fun j hj ↦ by
    rcases ha.1 j hj with h | h <;> simp [h]
  have hb_non : ∀ j < wb, ts.workTapes b j ≠ .blank := fun j hj ↦ by
    rcases hb.1 j hj with h | h <;> simp [h]
  have hc_non : ∀ j < wc, ts.workTapes c j ≠ .blank := fun j hj ↦ by
    rcases hc.1 j hj with h | h <;> simp [h]
  let cSt : ℕ → Bool := fun r ↦ decide (2 ^ r ≤ X r + Y r)
  let SSt : ℕ → ℕ := fun r ↦ (X r + Y r) % 2 ^ r
  let okSt : ℕ → Bool := fun r ↦ decide (SSt r = Z r)
  have hcS_spec : ∀ r, X r + Y r = (if cSt r then 2 ^ r else 0) + SSt r ∧ SSt r < 2 ^ r := by
    intro r
    have hpow : 0 < 2 ^ r := pow_pos (by omega) r
    have hlt : SSt r < 2 ^ r := Nat.mod_lt _ hpow
    have hsum : X r + Y r < 2 * 2 ^ r := by linarith [hX_lt r, hY_lt r]
    refine ⟨?_, hlt⟩
    dsimp only [cSt, SSt]
    split_ifs with h
    · have := Nat.div_add_mod (X r + Y r) (2 ^ r)
      have hdiv : (X r + Y r) / 2 ^ r = 1 := by
        apply Nat.div_eq_of_lt_le
        · rw [one_mul]; exact of_decide_eq_true h
        · rw [show (1 + 1) * 2 ^ r = 2 * 2 ^ r by ring]; exact hsum
      rw [hdiv, mul_one] at this
      exact this.symm
    · rw [Nat.mod_eq_of_lt (Nat.not_le.mp fun hle ↦ h (decide_eq_true hle)), zero_add]
  let mkSt : ℕ → RATMTapes k := fun r ↦
    setWorkTape (setWorkTape (setWorkTape (setWorkTape ts flag
      (Function.update (ts.workTapes flag) 0 (addStateEncode (cSt r) (okSt r))) 0)
      c (ts.workTapes c) (min r wc : ℕ))
      b (ts.workTapes b) (min r wb : ℕ))
      a (ts.workTapes a) (min r wa : ℕ)
  have hma : min W wa = wa := Nat.min_eq_right (le_trans (le_max_left wa wb) (le_max_left _ _))
  have hmb : min W wb = wb := Nat.min_eq_right (le_trans (le_max_right wa wb) (le_max_left _ _))
  have hmc : min W wc = wc := Nat.min_eq_right (le_max_right _ _)
  have hloop := haltsWith_while_budget
    (cond := fun _ ws _ ↦
      decide (ws a ≠ .blank) || decide (ws b ≠ .blank) || decide (ws c ≠ .blank))
    (body := workBinAddEqStep a b c flag)
    (inp := inp)
    (inv := fun rem bud _ ts1 ↦ ts1 = mkSt (W - rem) ∧ rem ≤ W ∧ 2 * rem ≤ bud)
    (post := fun ts1 ↦ ts1 = mkSt W)
    (hdone := fun bud _ ts1 ⟨hts1, _, _⟩ ↦ by
      subst hts1
      simp only [Nat.sub_zero]
      have haW : (mkSt W).workTapes a ((mkSt W).workHeads a) = .blank := by
        have hhd : (mkSt W).workHeads a = (wa : ℤ) := by
          simp only [mkSt, workHeads_setWorkTape_self, hma]
        rw [hhd]; simp only [mkSt, workTapes_setWorkTape_self]
        exact ha.2.1 wa (Or.inr le_rfl)
      have hbW : (mkSt W).workTapes b ((mkSt W).workHeads b) = .blank := by
        have hhd : (mkSt W).workHeads b = (wb : ℤ) := by
          simp only [mkSt, workHeads_setWorkTape_ne hab.symm, workHeads_setWorkTape_self, hmb]
        rw [hhd]
        simp only [mkSt, workTapes_setWorkTape_ne hab.symm, workTapes_setWorkTape_self]
        exact hb.2.1 wb (Or.inr le_rfl)
      have hcW : (mkSt W).workTapes c ((mkSt W).workHeads c) = .blank := by
        have hhd : (mkSt W).workHeads c = (wc : ℤ) := by
          simp only [mkSt, workHeads_setWorkTape_ne hac.symm, workHeads_setWorkTape_ne hbc.symm,
            workHeads_setWorkTape_self, hmc]
        rw [hhd]
        simp only [mkSt, workTapes_setWorkTape_ne hac.symm, workTapes_setWorkTape_ne hbc.symm,
          workTapes_setWorkTape_self]
        exact hc.2.1 wc (Or.inr le_rfl)
      exact ⟨by simp [haW, hbW, hcW], trivial⟩)
    (hstep := fun rem bud t ts1 ⟨hts1, hrem, hbud⟩ ↦ by
      subst hts1
      set r := W - (rem + 1)
      have hrW : r < W := by omega
      have hrs : r + 1 = W - rem := by omega
      have hcond : decide ((mkSt r).workTapes a ((mkSt r).workHeads a) ≠ .blank) ||
          decide ((mkSt r).workTapes b ((mkSt r).workHeads b) ≠ .blank) ||
          decide ((mkSt r).workTapes c ((mkSt r).workHeads c) ≠ .blank) = true := by
        simp only [mkSt, workTapes_setWorkTape_self, workHeads_setWorkTape_self,
          workTapes_setWorkTape_ne hab.symm, workHeads_setWorkTape_ne hab.symm,
          workTapes_setWorkTape_ne hac.symm, workHeads_setWorkTape_ne hac.symm,
          workTapes_setWorkTape_ne hbc.symm, workHeads_setWorkTape_ne hbc.symm]
        rcases Nat.lt_or_ge r wa with hra | hra
        · simp [Nat.min_eq_left (Nat.le_of_lt hra), ha_non r hra]
        · rcases Nat.lt_or_ge r wb with hrb | hrb
          · simp [Nat.min_eq_left (Nat.le_of_lt hrb), hb_non r hrb]
          · have hrc : r < wc := by omega
            simp [Nat.min_eq_left (Nat.le_of_lt hrc), hc_non r hrc]
      have hbody : (workBinAddEqStep a b c flag).HaltsAt inp (t + 1) (mkSt r) 1
          (mkSt (r + 1)) := by
        have hact := haltsAt_act (k := k)
          (fun _ ws ix ↦
            let b1 : ℕ := if ws a = .one then 1 else 0
            let b2 : ℕ := if ws b = .one then 1 else 0
            let b3 : ℕ := if ws c = .one then 1 else 0
            let cin : ℕ := if addStateCarry (ws flag) then 1 else 0
            let s := b1 + b2 + cin
            let cout := decide (2 ≤ s)
            let ok' := addStateOk (ws flag) && decide (s % 2 = b3)
            let mvA := if ws a = .blank then TapeMove.stay else .right
            let mvB := if ws b = .blank then TapeMove.stay else .right
            let mvC := if ws c = .blank then TapeMove.stay else .right
            (fun l ↦
              if l = a then (ws a, mvA)
              else if l = b then (ws b, mvB)
              else if l = c then (ws c, mvC)
              else if l = flag then (addStateEncode cout ok', .stay)
              else (ws l, .stay), (ix, .stay)))
          inp (t + 1) (mkSt r)
        dsimp only [workBinAddEqStep]
        convert hact using 1
        have ha_head : (mkSt r).workHeads a = (min r wa : ℕ) := by simp [mkSt]
        have hb_head : (mkSt r).workHeads b = (min r wb : ℕ) := by simp [mkSt, hab.symm]
        have hc_head : (mkSt r).workHeads c = (min r wc : ℕ) := by
          simp [mkSt, hac.symm, hbc.symm]
        have hfl_head : (mkSt r).workHeads flag = 0 := by
          simp [mkSt, haf.symm, hbf.symm, hcf.symm]
        have ha_sym : (mkSt r).workTapes a ((mkSt r).workHeads a) = ts.workTapes a r := by
          rw [ha_head]; simp only [mkSt, workTapes_setWorkTape_self]
          rcases Nat.lt_or_ge r wa with hra | hra
          · simp [Nat.min_eq_left (Nat.le_of_lt hra)]
          · simp [Nat.min_eq_right hra, ha.2.1 wa (Or.inr le_rfl), ha.2.1 r (Or.inr (by omega))]
        have hb_sym : (mkSt r).workTapes b ((mkSt r).workHeads b) = ts.workTapes b r := by
          rw [hb_head]
          simp only [mkSt, workTapes_setWorkTape_ne hab.symm, workTapes_setWorkTape_self]
          rcases Nat.lt_or_ge r wb with hrb | hrb
          · simp [Nat.min_eq_left (Nat.le_of_lt hrb)]
          · simp [Nat.min_eq_right hrb, hb.2.1 wb (Or.inr le_rfl), hb.2.1 r (Or.inr (by omega))]
        have hc_sym : (mkSt r).workTapes c ((mkSt r).workHeads c) = ts.workTapes c r := by
          rw [hc_head]
          simp only [mkSt, workTapes_setWorkTape_ne hac.symm, workTapes_setWorkTape_ne hbc.symm,
            workTapes_setWorkTape_self]
          rcases Nat.lt_or_ge r wc with hrc | hrc
          · simp [Nat.min_eq_left (Nat.le_of_lt hrc)]
          · simp [Nat.min_eq_right hrc, hc.2.1 wc (Or.inr le_rfl), hc.2.1 r (Or.inr (by omega))]
        have hfl_sym : (mkSt r).workTapes flag ((mkSt r).workHeads flag) =
            addStateEncode (cSt r) (okSt r) := by
          simp [mkSt, haf.symm, hbf.symm, hcf.symm]
        have hstep_st :
            let b1 : ℕ := if ts.workTapes a r = .one then 1 else 0
            let b2 : ℕ := if ts.workTapes b r = .one then 1 else 0
            let b3 : ℕ := if ts.workTapes c r = .one then 1 else 0
            let s := b1 + b2 + (if cSt r then 1 else 0)
            cSt (r + 1) = decide (2 ≤ s) ∧
            okSt (r + 1) = (okSt r && decide (s % 2 = b3)) := by
          obtain ⟨heq, hSlt, hiff⟩ := addStep_arith (hcS_spec r).2 (hZ_lt r)
            (b1 := if ts.workTapes a r = .one then 1 else 0)
            (b2 := if ts.workTapes b r = .one then 1 else 0)
            (b3 := if ts.workTapes c r = .one then 1 else 0)
            (cin := cSt r) (by split_ifs <;> omega) (by split_ifs <;> omega)
            (by split_ifs <;> omega)
          have hXs : X (r + 1) = X r + (if ts.workTapes a r = .one then 1 else 0) * 2 ^ r := by
            simp [X, Finset.sum_range_succ]
          have hYs : Y (r + 1) = Y r + (if ts.workTapes b r = .one then 1 else 0) * 2 ^ r := by
            simp [Y, Finset.sum_range_succ]
          have hZs : Z (r + 1) = Z r + (if ts.workTapes c r = .one then 1 else 0) * 2 ^ r := by
            simp only [Z, Finset.sum_range_succ]
          have hXY_next : X (r + 1) + Y (r + 1) =
              (if decide (2 ≤ (if ts.workTapes a r = .one then 1 else 0) +
                (if ts.workTapes b r = .one then 1 else 0) + (if cSt r then 1 else 0))
              then 2 ^ (r + 1) else 0) +
              (SSt r + (((if ts.workTapes a r = .one then 1 else 0) +
                (if ts.workTapes b r = .one then 1 else 0) + (if cSt r then 1 else 0)) % 2) *
                2 ^ r) := by
            rw [hXs, hYs]
            linarith [(hcS_spec r).1, heq]
          have hc_next : cSt (r + 1) = decide (2 ≤ (if ts.workTapes a r = .one then 1 else 0) +
              (if ts.workTapes b r = .one then 1 else 0) + (if cSt r then 1 else 0)) := by
            change decide (2 ^ (r + 1) ≤ X (r + 1) + Y (r + 1)) = _
            rw [hXY_next, decide_eq_decide]
            by_cases hc2 : 2 ≤ (if ts.workTapes a r = .one then 1 else 0) +
                (if ts.workTapes b r = .one then 1 else 0) + (if cSt r then 1 else 0)
            · simp only [hc2, decide_true, ↓reduceIte]
              exact iff_of_true (Nat.le_add_right _ _) trivial
            · simp only [hc2, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
              exact iff_of_false (Nat.not_le.mpr hSlt) id
          have hS_next : SSt (r + 1) =
              SSt r + (((if ts.workTapes a r = .one then 1 else 0) +
                (if ts.workTapes b r = .one then 1 else 0) + (if cSt r then 1 else 0)) % 2) *
                2 ^ r := by
            change (X (r + 1) + Y (r + 1)) % 2 ^ (r + 1) = _
            rw [hXY_next]
            generalize hc2 : decide (2 ≤ (if ts.workTapes a r = .one then 1 else 0) +
              (if ts.workTapes b r = .one then 1 else 0) + (if cSt r then 1 else 0)) = b2
            cases b2
            · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
              exact Nat.mod_eq_of_lt hSlt
            · simp only [↓reduceIte, Nat.add_mod_left]
              exact Nat.mod_eq_of_lt hSlt
          refine ⟨hc_next, ?_⟩
          dsimp only [okSt]
          rw [hS_next, hZs]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, decide_eq_true_iff]
          exact hiff
        refine RATMTapes.ext ?_ ?_ (by simp [mkSt, setWorkTape])
          (by simp [mkSt, setWorkTape, TapeMove.delta])
        · dsimp only; funext l z
          by_cases hla : l = a
          · subst hla
            simp only [ha_sym]
            rw [ha_head]
            simp only [mkSt, workTapes_setWorkTape_self, ↓reduceIte]
            by_cases hzm : z = (min r wa : ℕ)
            · subst hzm; rw [Function.update_self]
              rcases Nat.lt_or_ge r wa with hra | hra
              · simp [Nat.min_eq_left (Nat.le_of_lt hra)]
              · simp [Nat.min_eq_right hra, ha.2.1 wa (Or.inr le_rfl), ha.2.1 r (Or.inr (by omega))]
            · rw [Function.update_of_ne hzm]
          · by_cases hlb : l = b
            · subst hlb
              simp only [hb_sym]
              rw [hb_head]
              simp only [mkSt, workTapes_setWorkTape_ne hab.symm, workTapes_setWorkTape_self,
                hab.symm, ↓reduceIte]
              by_cases hzm : z = (min r wb : ℕ)
              · subst hzm; rw [Function.update_self]
                rcases Nat.lt_or_ge r wb with hrb | hrb
                · simp [Nat.min_eq_left (Nat.le_of_lt hrb)]
                · simp [Nat.min_eq_right hrb, hb.2.1 wb (Or.inr le_rfl),
                    hb.2.1 r (Or.inr (by omega))]
              · rw [Function.update_of_ne hzm]
            · by_cases hlc : l = c
              · subst hlc
                simp only [hc_sym]
                rw [hc_head]
                simp only [mkSt, workTapes_setWorkTape_ne hac.symm,
                  workTapes_setWorkTape_ne hbc.symm, workTapes_setWorkTape_self,
                  hac.symm, hbc.symm, ↓reduceIte]
                by_cases hzm : z = (min r wc : ℕ)
                · subst hzm; rw [Function.update_self]
                  rcases Nat.lt_or_ge r wc with hrc | hrc
                  · simp [Nat.min_eq_left (Nat.le_of_lt hrc)]
                  · simp [Nat.min_eq_right hrc, hc.2.1 wc (Or.inr le_rfl),
                      hc.2.1 r (Or.inr (by omega))]
                · rw [Function.update_of_ne hzm]
              · by_cases hlf : l = flag
                · subst hlf
                  simp only [hfl_sym, ha_sym, hb_sym, hc_sym]
                  rw [hfl_head]
                  simp only [mkSt, workTapes_setWorkTape_ne haf.symm,
                    workTapes_setWorkTape_ne hbf.symm, workTapes_setWorkTape_ne hcf.symm,
                    workTapes_setWorkTape_self, haf.symm, hbf.symm, hcf.symm, ↓reduceIte,
                    addStateCarry_encode, addStateOk_encode]
                  rw [← hstep_st.1, ← hstep_st.2]
                  by_cases hz0 : z = 0
                  · subst hz0; simp
                  · simp only [Function.update_of_ne hz0]
                · simp [mkSt, hla, hlb, hlc, hlf]
        · dsimp only; funext l
          by_cases hla : l = a
          · subst hla
            simp only [ha_sym]
            rw [ha_head]
            simp only [mkSt, workHeads_setWorkTape_self, ↓reduceIte]
            rcases Nat.lt_or_ge r wa with hra | hra
            · split_ifs with hbl
              · exact absurd hbl (ha_non r hra)
              · simp only [TapeMove.delta]; omega
            · split_ifs with hbl
              · simp only [TapeMove.delta]; omega
              · exact absurd (ha.2.1 r (Or.inr (by omega))) hbl
          · by_cases hlb : l = b
            · subst hlb
              simp only [hb_sym]
              rw [hb_head]
              simp only [mkSt, workHeads_setWorkTape_ne hab.symm, workHeads_setWorkTape_self,
                hab.symm, ↓reduceIte]
              rcases Nat.lt_or_ge r wb with hrb | hrb
              · split_ifs with hbl
                · exact absurd hbl (hb_non r hrb)
                · simp only [TapeMove.delta]; omega
              · split_ifs with hbl
                · simp only [TapeMove.delta]; omega
                · exact absurd (hb.2.1 r (Or.inr (by omega))) hbl
            · by_cases hlc : l = c
              · subst hlc
                simp only [hc_sym]
                rw [hc_head]
                simp only [mkSt, workHeads_setWorkTape_ne hac.symm,
                  workHeads_setWorkTape_ne hbc.symm, workHeads_setWorkTape_self,
                  hac.symm, hbc.symm, ↓reduceIte]
                rcases Nat.lt_or_ge r wc with hrc | hrc
                · split_ifs with hbl
                  · exact absurd hbl (hc_non r hrc)
                  · simp only [TapeMove.delta]; omega
                · split_ifs with hbl
                  · simp only [TapeMove.delta]; omega
                  · exact absurd (hc.2.1 r (Or.inr (by omega))) hbl
              · by_cases hlf : l = flag
                · subst hlf
                  simp only [hfl_sym]
                  rw [hfl_head]
                  simp only [mkSt, workHeads_setWorkTape_ne haf.symm,
                    workHeads_setWorkTape_ne hbf.symm, workHeads_setWorkTape_ne hcf.symm,
                    workHeads_setWorkTape_self, haf.symm, hbf.symm, hcf.symm, ↓reduceIte,
                    TapeMove.delta, add_zero]
                · simp [mkSt, hla, hlb, hlc, hlf, TapeMove.delta]
      refine ⟨hcond, 1, _, bud - 2, by omega, hbody, ?_⟩
      rw [← hrs]
      exact ⟨rfl, by omega, by omega⟩)
    W (2 * W) t₀ ts (by
      refine ⟨?_, le_rfl, le_rfl⟩
      simp only [Nat.sub_self]
      refine RATMTapes.ext ?_ ?_ rfl rfl
      · funext l z
        by_cases hla : l = a
        · subst hla; simp [mkSt]
        · by_cases hlb : l = b
          · subst hlb; simp [mkSt, hab.symm]
          · by_cases hlc : l = c
            · subst hlc; simp [mkSt, hac.symm, hbc.symm]
            · by_cases hlf : l = flag
              · subst hlf
                simp only [mkSt, workTapes_setWorkTape_ne haf.symm,
                  workTapes_setWorkTape_ne hbf.symm, workTapes_setWorkTape_ne hcf.symm,
                  workTapes_setWorkTape_self]
                by_cases hz0 : z = 0
                · subst hz0; simp [cSt, okSt, SSt, X, Y, Z, addStateEncode, hfl 0]
                · rw [Function.update_of_ne hz0]
              · simp [mkSt, hla, hlb, hlc, hlf]
      · funext l
        by_cases hla : l = a
        · subst hla; simp [mkSt, hahd]
        · by_cases hlb : l = b
          · subst hlb; simp [mkSt, hab.symm, hbhd]
          · by_cases hlc : l = c
            · subst hlc; simp [mkSt, hac.symm, hbc.symm, hchd]
            · by_cases hlf : l = flag
              · subst hlf; simp [mkSt, haf.symm, hbf.symm, hcf.symm, hflhd]
              · simp [mkSt, hla, hlb, hlc, hlf])
  rcases hloop with ⟨ts1, rfl, hwloop⟩
  have hXW : X W = x := bitSlice_eq_of_isBinTape ha (by omega)
  have hYW : Y W = y := bitSlice_eq_of_isBinTape hb (by omega)
  have hZW : Z W = z := bitSlice_eq_of_isBinTape hc (by omega)
  let res := addStateEncode (cSt W) (okSt W)
  have hres_iff : res = .blank ↔ x + y = z := by
    rw [addStateEncode_eq_blank_iff]
    dsimp only [cSt, okSt, SSt]
    simp only [hXW, hYW, hZW]
    have hzW : z < 2 ^ W := lt_of_lt_of_le (isBinTape_lt hc)
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have hpow : 0 < 2 ^ W := pow_pos (by omega) W
    constructor
    · rintro ⟨hcF, hoT⟩
      have hxylt : x + y < 2 ^ W := by
        by_contra hge
        have : decide (2 ^ W ≤ x + y) = true := decide_eq_true (Nat.le_of_not_lt hge)
        rw [this] at hcF; contradiction
      rw [Nat.mod_eq_of_lt hxylt] at hoT
      exact of_decide_eq_true hoT
    · intro hxyz
      rw [hxyz]
      simp [hzW, Nat.mod_eq_of_lt hzW]
  let tsB0 := setWorkTape (setWorkTape (setWorkTape ts flag
    (Function.update (ts.workTapes flag) 0 res) 0) c (ts.workTapes c) wc)
    b (ts.workTapes b) wb
  let tsC0 := setWorkTape (setWorkTape ts flag
    (Function.update (ts.workTapes flag) 0 res) 0) c (ts.workTapes c) wc
  let tsFin := setWorkTape ts flag (Function.update (ts.workTapes flag) 0 res) 0
  have hrewA : ∀ t₁, (rewindAnyWork a).HaltsWith inp t₁ (mkSt W) (2 * wa + 5) tsB0 := by
    intro t₁
    have hr := haltsWith_rewindAnyWork a inp t₁ wa wa le_rfl (mkSt W)
      (fun j hj ↦ by simp [mkSt, ha_non j hj])
      (by simp [mkSt, ha.2.1 (-1) (Or.inl (by omega))])
      (by simp [mkSt, ha.2.1 wa (Or.inr le_rfl)])
      (by simp [mkSt]; omega)
    convert hr using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z
      by_cases hla : l = a
      · subst hla; simp [mkSt, tsB0, hab, hac, haf]
      · by_cases hlb : l = b
        · subst hlb; simp [mkSt, tsB0, hab.symm]
        · by_cases hlc : l = c
          · subst hlc; simp [mkSt, tsB0, hac.symm, hbc.symm]
          · by_cases hlf : l = flag
            · subst hlf; simp [mkSt, tsB0, haf.symm, hbf.symm, hcf.symm, res]
            · simp [mkSt, tsB0, hla, hlb, hlc, hlf]
    · funext l
      by_cases hla : l = a
      · subst hla; simp [mkSt, tsB0, hab, hac, haf, hahd]
      · by_cases hlb : l = b
        · subst hlb; simp [mkSt, tsB0, hab.symm]; omega
        · by_cases hlc : l = c
          · subst hlc; simp [mkSt, tsB0, hac.symm, hbc.symm]; omega
          · by_cases hlf : l = flag
            · subst hlf; simp [mkSt, tsB0, haf.symm, hbf.symm, hcf.symm]
            · simp [mkSt, tsB0, hla, hlb, hlc, hlf]
  have hrewB : ∀ t₁, (rewindAnyWork b).HaltsWith inp t₁ tsB0 (2 * wb + 5) tsC0 := by
    intro t₁
    have hr := haltsWith_rewindAnyWork b inp t₁ wb wb le_rfl tsB0
      (fun j hj ↦ by simp [tsB0, hb_non j hj])
      (by simp [tsB0, hb.2.1 (-1) (Or.inl (by omega))])
      (by simp [tsB0, hb.2.1 wb (Or.inr le_rfl)])
      (by simp [tsB0])
    convert hr using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z
      by_cases hlb : l = b
      · subst hlb; simp [tsB0, tsC0, hbc, hbf]
      · by_cases hlc : l = c
        · subst hlc; simp [tsB0, tsC0, hbc.symm]
        · by_cases hlf : l = flag
          · subst hlf; simp [tsB0, tsC0, hbf.symm, hcf.symm]
          · simp [tsB0, tsC0, hlb, hlc, hlf]
    · funext l
      by_cases hlb : l = b
      · subst hlb; simp [tsB0, tsC0, hbc, hbf, hbhd]
      · by_cases hlc : l = c
        · subst hlc; simp [tsB0, tsC0, hbc.symm]
        · by_cases hlf : l = flag
          · subst hlf; simp [tsB0, tsC0, hbf.symm, hcf.symm]
          · simp [tsB0, tsC0, hlb, hlc, hlf]
  have hrewC : ∀ t₁, (rewindAnyWork c).HaltsWith inp t₁ tsC0 (2 * wc + 5) tsFin := by
    intro t₁
    have hr := haltsWith_rewindAnyWork c inp t₁ wc wc le_rfl tsC0
      (fun j hj ↦ by simp [tsC0, hc_non j hj])
      (by simp [tsC0, hc.2.1 (-1) (Or.inl (by omega))])
      (by simp [tsC0, hc.2.1 wc (Or.inr le_rfl)])
      (by simp [tsC0])
    convert hr using 1
    refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z
      by_cases hlc : l = c
      · subst hlc; simp [tsC0, tsFin, hcf]
      · by_cases hlf : l = flag
        · subst hlf; simp [tsC0, tsFin, hcf.symm]
        · simp [tsC0, tsFin, hlc, hlf]
    · funext l
      by_cases hlc : l = c
      · subst hlc; simp [tsC0, tsFin, hcf, hchd]
      · by_cases hlf : l = flag
        · subst hlf; simp [tsC0, tsFin, hcf.symm]
        · simp [tsC0, tsFin, hlc, hlf]
  have hfin := haltsWith_seq_any hwloop (fun t₁ ↦ haltsWith_seq_any (hrewA t₁)
    (fun t₂ ↦ haltsWith_seq_any (hrewB t₂) hrewC))
  exact ⟨res, hres_iff, haltsWith_mono hfin (by omega)⟩

/-! ### Amortized Work-Tape Binary Increment (`workIncBin`) -/

/-- Increment the LSB-first binary integer on work tape `i` by 1 and rewind `workHeads i` to `0`.
-/
@[expose] def workIncBin {k : ℕ} (i : Fin k) : TMBlock k :=
  seq
    (seq (whileLoop (fun _ ws _ ↦ decide (ws i = .one)) (workWrite i .zero .right))
      (workWrite i .one .stay))
    (rewindWork i)

/-- Canonical tape after incrementing an LSB-first `w`-bit binary tape by 1. -/
@[expose] def incBinTape (f : ℤ → RATMSym) (w : ℕ) : ℤ → RATMSym :=
  let s := trailingOnes f (w + 1) 0
  Function.update (fun z ↦ if 0 ≤ z ∧ z < (s : ℤ) then .zero else f z) (s : ℤ) .one

theorem haltsWith_workIncBin_exact {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym) (t₀ w x : ℕ)
    (ts : RATMTapes k) (hbin : IsBinTape (ts.workTapes i) w x) (hwhd : ts.workHeads i = 0) :
    let s := trailingOnes (ts.workTapes i) (w + 1) 0
    let w' := max w (s + 1)
    let f' := incBinTape (ts.workTapes i) w
    IsBinTape f' w' (x + 1) ∧
    s ≤ w ∧
    (∀ u ≤ s, 2 ^ u ∣ (x + 1)) ∧
    (workIncBin i).HaltsWith inp t₀ ts (4 * s + 7) (setWorkTape ts i f' 0) := by
  set s := trailingOnes (ts.workTapes i) (w + 1) 0
  have htr : ∀ m r, r + m = w →
      (∀ j < trailingOnes (ts.workTapes i) (m + 1) r, ts.workTapes i (r + j : ℕ) = .one) ∧
      trailingOnes (ts.workTapes i) (m + 1) r ≤ m ∧
      ts.workTapes i (r + trailingOnes (ts.workTapes i) (m + 1) r : ℕ) ≠ .one := by
    intro m
    induction m with
    | zero =>
      intro r hr
      have hb : ts.workTapes i (r : ℤ) = .blank := hbin.2.1 r (Or.inr (by omega))
      simp [trailingOnes, hb]
    | succ m ih =>
      intro r hr
      rw [trailingOnes]
      split_ifs with h1
      · obtain ⟨ih1, ih2, ih3⟩ := ih (r + 1) (by omega)
        refine ⟨fun j hj ↦ ?_, by omega, by convert ih3 using 2; omega⟩
        rcases j with _ | j
        · simpa using h1
        · convert ih1 j (by omega) using 2; omega
      · exact ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero _), Nat.zero_le _, by simpa using h1⟩
  obtain ⟨hs_ones, hs_le, hs_ne⟩ :
      (∀ j < s, ts.workTapes i j = .one) ∧ s ≤ w ∧ ts.workTapes i s ≠ .one := by
    simpa [s] using htr w 0 (zero_add w)
  let partTap : ℕ → ℤ → RATMSym := fun r z ↦
    if 0 ≤ z ∧ z < (r : ℤ) then .zero else ts.workTapes i z
  have hloop := haltsWith_while_budget
    (cond := fun _ ws _ ↦ decide (ws i = .one))
    (body := workWrite i .zero .right)
    (inp := inp)
    (inv := fun rem bud _ ts1 ↦
      ts1 = setWorkTape ts i (partTap (s - rem)) (s - rem : ℕ) ∧ rem ≤ s ∧ 2 * rem ≤ bud)
    (post := fun ts1 ↦ ts1 = setWorkTape ts i (partTap s) s)
    (hdone := fun bud _ ts1 ⟨hts1, _, _⟩ ↦ by
      subst hts1
      exact ⟨by simp [partTap, hs_ne], by simp⟩)
    (hstep := fun rem bud t ts1 ⟨hts1, hrem, hbud⟩ ↦ by
      subst hts1
      set r := s - (rem + 1)
      have hrs : r < s := by omega
      have hrs' : r + 1 = s - rem := by omega
      have hcond : decide ((setWorkTape ts i (partTap r) r).workTapes i
          ((setWorkTape ts i (partTap r) r).workHeads i) = .one) = true := by
        simp [partTap, hs_ones r hrs]
      have hbody : (workWrite i .zero .right).HaltsAt inp (t + 1)
          (setWorkTape ts i (partTap r) r) 1
          (setWorkTape ts i (partTap (r + 1)) (r + 1 : ℕ)) := by
        have hact := haltsAt_workAct i (fun _ _ ↦ (.zero, .right)) inp (t + 1)
          (setWorkTape ts i (partTap r) r)
        dsimp only [workWrite]; dsimp only at hact
        convert hact using 1
        refine RATMTapes.ext ?_ ?_ rfl rfl
        · funext l z
          by_cases hl : l = i
          · subst hl
            simp only [workTapes_setWorkTape_self, workHeads_setWorkTape_self, partTap]
            by_cases hzr : z = (r : ℤ)
            · subst hzr; simp
            · rw [Function.update_of_ne hzr]
              split_ifs <;> first | rfl | omega
          · simp [hl]
        · funext l; by_cases hl : l = i
          · subst hl; simp [TapeMove.delta]
          · simp [hl]
      refine ⟨hcond, 1, _, bud - 2, by omega, hbody, ?_⟩
      rw [← hrs']
      exact ⟨rfl, by omega, by omega⟩)
    s (2 * s) t₀ ts (by
      refine ⟨?_, le_rfl, le_rfl⟩
      have hp0 : partTap 0 = ts.workTapes i := funext fun z ↦ by simp [partTap]
      simp only [Nat.sub_self, Nat.cast_zero, hp0]
      exact (setWorkTape_self ts i _ rfl _ hwhd.symm).symm)
  rcases hloop with ⟨ts1, rfl, hwloop⟩
  let f' := Function.update (partTap s) (s : ℤ) .one
  have hact1 : ∀ t₁, (workWrite i .one .stay).HaltsWith inp t₁
      (setWorkTape ts i (partTap s) s) 1 (setWorkTape ts i f' s) := by
    intro t₁
    have hact := haltsAt_workAct i (fun _ _ ↦ (.one, .stay)) inp t₁
      (setWorkTape ts i (partTap s) s)
    dsimp only [workWrite] at *; refine ⟨1, le_rfl, ?_⟩
    convert hact using 1; refine RATMTapes.ext ?_ ?_ rfl rfl
    · funext l z; by_cases hl : l = i <;> [(subst hl; simp [f']); simp [hl]]
    · funext l; by_cases hl : l = i <;> [(subst hl; simp [TapeMove.delta]); simp [hl]]
  have hbin' : IsBinTape f' (max w (s + 1)) (x + 1) :=
    isBinTape_inc hbin hs_le
      (fun j hj ↦ ⟨hs_ones j hj, by
        simp [f', Function.update_of_ne (by omega : (j : ℤ) ≠ s), partTap, hj]⟩)
      hs_ne (by simp [f']) (fun z hz ↦ by
        simp only [f', Function.update_of_ne (by omega : z ≠ (s : ℤ)), partTap]
        split_ifs with hz' <;> [omega; rfl])
  have hrew : ∀ t₁, (rewindWork i).HaltsWith inp t₁ (setWorkTape ts i f' s) (2 * s + 4)
      (setWorkTape ts i f' 0) := by
    intro t₁
    have hr := haltsWith_rewindWork i inp t₁ (max w (s + 1)) (setWorkTape ts i f' s)
      (fun j hj ↦ by
        simp only [workTapes_setWorkTape_self]
        rcases hbin'.1 j hj with h | h <;> simp [h])
      (by simp [hbin'.2.1 (-1) (Or.inl (by omega))]) s (by omega) (by simp)
    simpa using hr
  have hfin := haltsWith_seq_any (haltsWith_seq_any hwloop hact1) hrew
  have hf_eq : incBinTape (ts.workTapes i) w = f' := funext fun z ↦ by
    simp only [incBinTape, f', partTap, s]
  refine ⟨?_, hs_le, fun u hu ↦ two_pow_dvd_succ_of_trailingOnes hbin u hu, ?_⟩
  · simpa [hf_eq] using hbin'
  · rw [hf_eq]; exact haltsWith_mono hfin (by omega)

theorem haltsWith_workIncBin {k : ℕ} (i : Fin k) (inp : ℕ → RATMSym) (t₀ w x : ℕ)
    (ts : RATMTapes k) (hbin : IsBinTape (ts.workTapes i) w x) (hwhd : ts.workHeads i = 0) :
    let s := trailingOnes (ts.workTapes i) (w + 1) 0
    ∃ w' f', w' = max w (s + 1) ∧ IsBinTape f' w' (x + 1) ∧ s ≤ w ∧
      (∀ u ≤ s, 2 ^ u ∣ (x + 1)) ∧
      (workIncBin i).HaltsWith inp t₀ ts (4 * s + 7) (setWorkTape ts i f' 0) :=
  let ⟨h1, h2, h3, h4⟩ := haltsWith_workIncBin_exact i inp t₀ w x ts hbin hwhd
  ⟨_, _, rfl, h1, h2, h3, h4⟩

end TMBlock
end Papers.lipics_mfcs_2024_10
