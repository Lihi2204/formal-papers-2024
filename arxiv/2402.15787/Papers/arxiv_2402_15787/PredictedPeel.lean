module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Günter Rote, Moritz Rüber, Morteza
   Saghafian, "Grid Peeling of Parabolas", arXiv:2402.15787 (v1),
   https://arxiv.org/abs/2402.15787v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15787.SlopeSegments

/-!
# Predicted Grid-Peeling Evolution and Segment Matching for `gridParabolaInt`

Deterministic local evolution state (`segStep`, `segState`, `predLevel`, `predStepIdx`,
`predLeft`, `predRight`) for every slope `s ∈ slopeSet t`, invariant jump/shrink transitions,
consecutive-slope endpoint matching (`predRight t m s = predLeft t m s'`), and the predicted
lattice epigraph `predEpigraph t m` together with its exact supporting segments and extreme points.

## Main declarations

* `Papers.arxiv_2402_15787.segStep`, `Papers.arxiv_2402_15787.segState`,
  `Papers.arxiv_2402_15787.predLevel`, `Papers.arxiv_2402_15787.predStepIdx`,
  `Papers.arxiv_2402_15787.predLeft`, `Papers.arxiv_2402_15787.predRight`:
  local state machine predicting the level, subsegment index, and endpoints for slope `s` at
  peeling step `m`.
* `Papers.arxiv_2402_15787.predRight_eq_predLeft`:
  four-case proof showing that consecutive slopes `s < s'` in `slopeSet t` maintain matching
  endpoints at every step `m`.
* `Papers.arxiv_2402_15787.predEpigraph`, `Papers.arxiv_2402_15787.supportLevel_predEpigraph`,
  `Papers.arxiv_2402_15787.supportLatticePts_predEpigraph`,
  `Papers.arxiv_2402_15787.leftSlopeEndpoint_predEpigraph`,
  `Papers.arxiv_2402_15787.rightSlopeEndpoint_predEpigraph`,
  `Papers.arxiv_2402_15787.predLeft_mem_extremePoints`,
  `Papers.arxiv_2402_15787.predRight_mem_extremePoints`:
  exact supporting-segment and extreme-point structure of `predEpigraph t m`.

## Source correspondence

* `arXiv:2402.15787v1`, Section 4 (, Cases 1–4 of  and
  supporting-segment structure).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_15787

open Set

/-! ### 1. Local State Machine `segStep` / `segState` and Predicted Endpoints -/

/-- One deterministic local step on the `(level, stepIdx)` state of slope `s` inside its
extended strip: shrink inside the current grid line or jump to `(c + 1, 0)`. -/
def segStep (t : ℕ) (s : ℚ) (st : ℤ × ℕ) : ℤ × ℕ :=
  if st.2 + 1 < extStripLineSteps t s st.1 then (st.1, st.2 + 1) else (st.1 + 1, 0)

theorem segStep_def (t : ℕ) (s : ℚ) (st : ℤ × ℕ) :
    segStep t s st =
      if st.2 + 1 < extStripLineSteps t s st.1 then (st.1, st.2 + 1) else (st.1 + 1, 0) := by rfl

/-- State `(level, stepIdx)` of slope `s` after `m` predicted peeling steps starting from
`gridParabolaInt t`. -/
def segState (t : ℕ) (s : ℚ) (m : ℕ) : ℤ × ℕ :=
  (segStep t s)^[m] (slopeForm s (intChainLeftVertex t s), (t / 2) / s.den)

theorem segState_def (t : ℕ) (s : ℚ) (m : ℕ) :
    segState t s m =
      (segStep t s)^[m] (slopeForm s (intChainLeftVertex t s), (t / 2) / s.den) := by rfl

@[simp] theorem segState_zero (t : ℕ) (s : ℚ) :
    segState t s 0 = (slopeForm s (intChainLeftVertex t s), (t / 2) / s.den) := by rfl

theorem segState_succ (t : ℕ) (s : ℚ) (m : ℕ) :
    segState t s (m + 1) = segStep t s (segState t s m) := by
  rw [segState_def, Function.iterate_succ_apply', ← segState_def]

/-- Predicted supporting grid-line level `slopeForm s = predLevel t m s` at step `m`. -/
def predLevel (t m : ℕ) (s : ℚ) : ℤ := (segState t s m).1

theorem predLevel_def (t m : ℕ) (s : ℚ) : predLevel t m s = (segState t s m).1 := by rfl

@[simp] theorem predLevel_zero (t : ℕ) (s : ℚ) :
    predLevel t 0 s = slopeForm s (intChainLeftVertex t s) := by rfl

/-- Predicted shrinking step index inside grid line `predLevel t m s` at step `m`. -/
def predStepIdx (t m : ℕ) (s : ℚ) : ℕ := (segState t s m).2

theorem predStepIdx_def (t m : ℕ) (s : ℚ) : predStepIdx t m s = (segState t s m).2 := by rfl

@[simp] theorem predStepIdx_zero (t : ℕ) (s : ℚ) : predStepIdx t 0 s = (t / 2) / s.den := by rfl

/-- Predicted left endpoint of the supporting segment of slope `s` at step `m`. -/
def predLeft (t m : ℕ) (s : ℚ) : ℤ × ℤ :=
  extStripLineLeft t s (predLevel t m s) + (predStepIdx t m s : ℤ) • primSlopeVec s

theorem predLeft_def (t m : ℕ) (s : ℚ) :
    predLeft t m s =
      extStripLineLeft t s (predLevel t m s) + (predStepIdx t m s : ℤ) • primSlopeVec s := by rfl

/-- Predicted right endpoint of the supporting segment of slope `s` at step `m`. -/
def predRight (t m : ℕ) (s : ℚ) : ℤ × ℤ :=
  extStripLineRight t s (predLevel t m s) - (predStepIdx t m s : ℤ) • primSlopeVec s

theorem predRight_def (t m : ℕ) (s : ℚ) :
    predRight t m s =
      extStripLineRight t s (predLevel t m s) - (predStepIdx t m s : ℤ) • primSlopeVec s := by rfl

private theorem init_subseg_exact {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    (t / 2) / s.den < extStripLineSteps t s (slopeForm s (intChainLeftVertex t s)) ∧
      extStripLineLeft t s (slopeForm s (intChainLeftVertex t s)) +
          (((t / 2) / s.den : ℕ) : ℤ) • primSlopeVec s =
        intChainLeftVertex t s ∧
      extStripLineRight t s (slopeForm s (intChainLeftVertex t s)) -
          (((t / 2) / s.den : ℕ) : ℤ) • primSlopeVec s =
        intChainRightVertex t s := by
  have hsub := isExtStripSubseg_init hs
  rw [isExtStripSubseg_def] at hsub
  obtain ⟨j, hj_lt, hjL, hjR⟩ := hsub
  have hb : (0 : ℤ) < (s.den : ℤ) := by exact_mod_cast s.pos
  obtain ⟨hL1, hL2⟩ := extStripLineLeft_fst_bounds t s (slopeForm s (intChainLeftVertex t s))
  rw [intExtStripLeft_def, intStripLeft_def] at hL1 hL2
  have hj_fst : (intChainLeftVertex t s).1 =
      (extStripLineLeft t s (slopeForm s (intChainLeftVertex t s))).1 + (j : ℤ) * (s.den : ℤ) := by
    have := congrArg Prod.fst hjL; simpa using this
  have hdiv : (((t / 2) / s.den : ℕ) : ℤ) * (s.den : ℤ) ≤ ((t / 2 : ℕ) : ℤ) ∧
      ((t / 2 : ℕ) : ℤ) < ((((t / 2) / s.den : ℕ) : ℤ) + 1) * (s.den : ℤ) := by
    have h1 : (t / 2) / s.den * s.den + (t / 2) % s.den = t / 2 := by
      simpa [Nat.mul_comm] using Nat.div_add_mod (t / 2) s.den
    have h2 : (t / 2) % s.den < s.den := Nat.mod_lt (t / 2) s.pos
    have h1Z : (((t / 2) / s.den : ℕ) : ℤ) * (s.den : ℤ) + (((t / 2) % s.den : ℕ) : ℤ) =
        ((t / 2 : ℕ) : ℤ) := by exact_mod_cast h1
    have h2Z : (((t / 2) % s.den : ℕ) : ℤ) < (s.den : ℤ) := by exact_mod_cast h2
    exact ⟨by linarith [Int.natCast_nonneg ((t / 2) % s.den)], by linarith⟩
  have hjeq : j = (t / 2) / s.den := by
    have hlt1 : (j : ℤ) < (((t / 2) / s.den : ℕ) : ℤ) + 1 := by
      by_contra! hge; nlinarith
    have hlt2 : (((t / 2) / s.den : ℕ) : ℤ) < (j : ℤ) + 1 := by
      by_contra! hge; nlinarith
    omega
  subst hjeq
  exact ⟨hj_lt, hjL.symm, hjR.symm⟩

@[simp] theorem predLeft_zero {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    predLeft t 0 s = intChainLeftVertex t s := by
  rw [predLeft_def, predLevel_zero, predStepIdx_zero]
  exact (init_subseg_exact hs).2.1

@[simp] theorem predRight_zero {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    predRight t 0 s = intChainRightVertex t s := by
  rw [predRight_def, predLevel_zero, predStepIdx_zero]
  exact (init_subseg_exact hs).2.2

theorem predStepIdx_lt {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) (m : ℕ) :
    predStepIdx t m s < extStripLineSteps t s (predLevel t m s) := by
  induction m with
  | zero =>
    rw [predStepIdx_zero, predLevel_zero]
    exact (init_subseg_exact hs).1
  | succ m ih =>
    rw [predStepIdx_def, predLevel_def, segState_succ, segStep_def]
    split_ifs with hlt
    · exact hlt
    · exact extStripLineSteps_pos hs _

@[simp] theorem slopeForm_predLeft (t m : ℕ) (s : ℚ) :
    slopeForm s (predLeft t m s) = predLevel t m s := by
  rw [predLeft_def, slopeForm_add, slopeForm_zsmul, slopeForm_primSlopeVec, mul_zero, add_zero,
    slopeForm_extStripLineLeft]

@[simp] theorem slopeForm_predRight (t m : ℕ) (s : ℚ) :
    slopeForm s (predRight t m s) = predLevel t m s := by
  rw [predRight_def, slopeForm_sub, slopeForm_zsmul, slopeForm_primSlopeVec, mul_zero, sub_zero,
    slopeForm_extStripLineRight]

theorem predLeft_succ_of_shrink {t m : ℕ} {s : ℚ}
    (h : predStepIdx t m s + 1 < extStripLineSteps t s (predLevel t m s)) :
    predLevel t (m + 1) s = predLevel t m s ∧
      predStepIdx t (m + 1) s = predStepIdx t m s + 1 ∧
      predLeft t (m + 1) s = predLeft t m s + primSlopeVec s ∧
      predRight t (m + 1) s = predRight t m s - primSlopeVec s := by
  have hst : segState t s (m + 1) = (predLevel t m s, predStepIdx t m s + 1) := by
    rw [segState_succ, segStep_def, ← predLevel_def, ← predStepIdx_def]
    split_ifs
    rfl
  have hlv : predLevel t (m + 1) s = predLevel t m s := by rw [predLevel_def, hst]
  have hix : predStepIdx t (m + 1) s = predStepIdx t m s + 1 := by rw [predStepIdx_def, hst]
  refine ⟨hlv, hix, ?_, ?_⟩
  · rw [predLeft_def, hlv, hix, predLeft_def, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul,
      add_assoc]
  · rw [predRight_def, hlv, hix, predRight_def, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul,
      sub_sub]

theorem predLeft_succ_of_jump {t m : ℕ} {s : ℚ}
    (h : ¬ predStepIdx t m s + 1 < extStripLineSteps t s (predLevel t m s)) :
    predLevel t (m + 1) s = predLevel t m s + 1 ∧
      predStepIdx t (m + 1) s = 0 ∧
      predLeft t (m + 1) s = extStripLineLeft t s (predLevel t m s + 1) ∧
      predRight t (m + 1) s = extStripLineRight t s (predLevel t m s + 1) := by
  have hst : segState t s (m + 1) = (predLevel t m s + 1, 0) := by
    rw [segState_succ, segStep_def, ← predLevel_def, ← predStepIdx_def]
    split_ifs
    rfl
  have hlv : predLevel t (m + 1) s = predLevel t m s + 1 := by rw [predLevel_def, hst]
  have hix : predStepIdx t (m + 1) s = 0 := by rw [predStepIdx_def, hst]
  refine ⟨hlv, hix, ?_, ?_⟩
  · rw [predLeft_def, hlv, hix]; simp
  · rw [predRight_def, hlv, hix]; simp

theorem predLevel_le_succ (t m : ℕ) (s : ℚ) : predLevel t m s ≤ predLevel t (m + 1) s := by
  by_cases h : predStepIdx t m s + 1 < extStripLineSteps t s (predLevel t m s)
  · rw [(predLeft_succ_of_shrink h).1]
  · rw [(predLeft_succ_of_jump h).1]; omega

theorem predLevel_mono {t m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (s : ℚ) :
    predLevel t m₁ s ≤ predLevel t m₂ s := by
  induction hm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (predLevel_le_succ t _ s)

theorem predRight_sub_predLeft {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) (m : ℕ) :
    predRight t m s - predLeft t m s =
      (((extStripLineCount t s (predLevel t m s) - 1) - 2 * predStepIdx t m s : ℕ) : ℤ) •
        primSlopeVec s := by
  have hidx := predStepIdx_lt hs m
  have hsteps : extStripLineSteps t s (predLevel t m s) =
      (extStripLineCount t s (predLevel t m s) + 1) / 2 := extStripLineSteps_def _ _ _
  have hcnt := two_le_extStripLineCount hs (predLevel t m s)
  rw [predRight_def, predLeft_def, extStripLineRight_def]
  have hnat : ((extStripLineCount t s (predLevel t m s) - 1 : ℕ) : ℤ) -
      2 * (predStepIdx t m s : ℤ) =
      (((extStripLineCount t s (predLevel t m s) - 1) - 2 * predStepIdx t m s : ℕ) : ℤ) := by
    omega
  calc extStripLineLeft t s (predLevel t m s) +
        ((extStripLineCount t s (predLevel t m s) - 1 : ℕ) : ℤ) • primSlopeVec s -
        (predStepIdx t m s : ℤ) • primSlopeVec s -
        (extStripLineLeft t s (predLevel t m s) + (predStepIdx t m s : ℤ) • primSlopeVec s)
      = (((extStripLineCount t s (predLevel t m s) - 1 : ℕ) : ℤ) - 2 * (predStepIdx t m s : ℤ)) •
          primSlopeVec s := by ext <;> [ (simp; ring); (simp; ring) ]
    _ = _ := by rw [hnat]

theorem predLeft_fst_le_predRight_fst {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) (m : ℕ) :
    (predLeft t m s).1 ≤ (predRight t m s).1 := by
  have hsub := congrArg Prod.fst (predRight_sub_predLeft hs m)
  simp only [Prod.fst_sub, primSlopeVec_zsmul_fst] at hsub
  have : (0 : ℤ) ≤
      (((extStripLineCount t s (predLevel t m s) - 1) - 2 * predStepIdx t m s : ℕ) : ℤ) *
        (s.den : ℤ) := by positivity
  linarith

theorem predLeft_fst_bounds {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) (m : ℕ) :
    intExtStripLeft t s ≤ (predLeft t m s).1 ∧
      (predLeft t m s).1 ≤ intStripLeft t s + ((t / 2 : ℕ) : ℤ) := by
  have hidx := predStepIdx_lt hs m
  have hb : (0 : ℤ) ≤ (s.den : ℤ) := by exact_mod_cast s.pos.le
  obtain ⟨hL1, _⟩ := extStripLineLeft_fst_bounds t s (predLevel t m s)
  have hjb := extStripLine_jump_bounds hs (predLevel t m s)
  dsimp only at hjb
  rw [predLeft_def, Prod.fst_add, primSlopeVec_zsmul_fst]
  have hle : (predStepIdx t m s : ℤ) ≤ ((extStripLineSteps t s (predLevel t m s) - 1 : ℕ) : ℤ) := by
    omega
  exact ⟨by nlinarith, by
    have hmul : (predStepIdx t m s : ℤ) * (s.den : ℤ) ≤
        ((extStripLineSteps t s (predLevel t m s) - 1 : ℕ) : ℤ) * (s.den : ℤ) := by nlinarith
    simp only [Prod.fst_add, primSlopeVec_zsmul_fst] at hjb
    linarith [hjb.2.2.1]⟩

theorem predRight_fst_bounds {t : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) (m : ℕ) :
    intStripRight t s - ((t / 2 : ℕ) : ℤ) ≤ (predRight t m s).1 ∧
      (predRight t m s).1 ≤ intExtStripRight t s := by
  have hidx := predStepIdx_lt hs m
  have hb : (0 : ℤ) ≤ (s.den : ℤ) := by exact_mod_cast s.pos.le
  obtain ⟨hR1, _⟩ := extStripLineRight_fst_bounds hs (predLevel t m s)
  have hjb := extStripLine_jump_bounds hs (predLevel t m s)
  dsimp only at hjb
  rw [predRight_def, Prod.fst_sub, primSlopeVec_zsmul_fst]
  have hle : (predStepIdx t m s : ℤ) ≤ ((extStripLineSteps t s (predLevel t m s) - 1 : ℕ) : ℤ) := by
    omega
  exact ⟨by
    have hmul : (predStepIdx t m s : ℤ) * (s.den : ℤ) ≤
        ((extStripLineSteps t s (predLevel t m s) - 1 : ℕ) : ℤ) * (s.den : ℤ) := by nlinarith
    simp only [Prod.fst_sub, primSlopeVec_zsmul_fst] at hjb
    linarith [hjb.2.2.2.1], by nlinarith⟩

theorem predLeft_fst_shrink_bounds {t m : ℕ} {s : ℚ} (hs : s ∈ slopeSet t)
    (h : predStepIdx t m s + 1 < extStripLineSteps t s (predLevel t m s)) :
    (predLeft t m s).1 ≤ intStripLeft t s + ((t / 2 : ℕ) : ℤ) - (s.den : ℤ) := by
  have hnext := predLeft_succ_of_shrink h
  have hbd := (predLeft_fst_bounds hs (m + 1)).2
  rw [hnext.2.2.1, Prod.fst_add, primSlopeVec_fst] at hbd
  linarith

theorem predRight_fst_shrink_bounds {t m : ℕ} {s : ℚ} (hs : s ∈ slopeSet t)
    (h : predStepIdx t m s + 1 < extStripLineSteps t s (predLevel t m s)) :
    intStripRight t s - ((t / 2 : ℕ) : ℤ) + (s.den : ℤ) ≤ (predRight t m s).1 := by
  have hnext := predLeft_succ_of_shrink h
  have hbd := (predRight_fst_bounds hs (m + 1)).1
  rw [hnext.2.2.2, Prod.fst_sub, primSlopeVec_fst] at hbd
  linarith

theorem predLeft_fst_jump_iff {t m : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    ¬ predStepIdx t m s + 1 < extStripLineSteps t s (predLevel t m s) ↔
      intStripLeft t s + ((t / 2 : ℕ) : ℤ) - ((s.den : ℤ) - 1) ≤ (predLeft t m s).1 ∧
        (predLeft t m s).1 ≤ intStripLeft t s + ((t / 2 : ℕ) : ℤ) := by
  have hidx := predStepIdx_lt hs m
  constructor
  · intro hnot
    have heq : predStepIdx t m s = extStripLineSteps t s (predLevel t m s) - 1 := by omega
    have hjb := extStripLine_jump_bounds hs (predLevel t m s)
    dsimp only at hjb
    rw [predLeft_def, heq]
    exact ⟨hjb.2.1, hjb.2.2.1⟩
  · rintro ⟨hlo, _⟩ hshrink
    linarith [predLeft_fst_shrink_bounds hs hshrink]

theorem predRight_fst_jump_iff {t m : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    ¬ predStepIdx t m s + 1 < extStripLineSteps t s (predLevel t m s) ↔
      intStripRight t s - ((t / 2 : ℕ) : ℤ) ≤ (predRight t m s).1 ∧
        (predRight t m s).1 ≤ intStripRight t s - ((t / 2 : ℕ) : ℤ) + ((s.den : ℤ) - 1) := by
  have hidx := predStepIdx_lt hs m
  constructor
  · intro hnot
    have heq : predStepIdx t m s = extStripLineSteps t s (predLevel t m s) - 1 := by omega
    have hjb := extStripLine_jump_bounds hs (predLevel t m s)
    dsimp only at hjb
    rw [predRight_def, heq]
    exact ⟨hjb.2.2.2.1, hjb.2.2.2.2⟩
  · rintro ⟨_, hhi⟩ hshrink
    linarith [predRight_fst_shrink_bounds hs hshrink]

/-! ### 2. Consecutive-Slope Endpoint Matching (`predRight t m s = predLeft t m s'`) -/

/-- For any consecutive slopes `s < s'` in `slopeSet t`, the predicted right endpoint of slope `s`
matches the predicted left endpoint of slope `s'` at every peeling step `m`. -/
theorem predRight_eq_predLeft {t : ℕ} {s s' : ℚ} (h : IsConsecutiveSlope t s s') (m : ℕ) :
    predRight t m s = predLeft t m s' := by
  induction m with
  | zero =>
    rw [predRight_zero h.left_mem, predLeft_zero h.right_mem, h.intChainLeftVertex_eq_right]
  | succ m ih =>
    let A : ℤ × ℤ := predRight t m s
    have hA' : predLeft t m s' = A := ih.symm
    let X : ℤ := intStripRight t s
    have hX' : intStripLeft t s' = X := h.intStripLeft_eq_right
    have hlt : (t : ℤ) < (s.den : ℤ) + (s'.den : ℤ) := by exact_mod_cast h.lt_add_den
    have hs_t : (s.den : ℤ) ≤ (t : ℤ) := by exact_mod_cast mem_slopeSet.mp h.left_mem
    have hs'_t : (s'.den : ℤ) ≤ (t : ℤ) := by exact_mod_cast mem_slopeSet.mp h.right_mem
    have ht_div2 : 2 * ((t / 2 : ℕ) : ℤ) ≤ (t : ℤ) ∧ (t : ℤ) - 1 ≤ 2 * ((t / 2 : ℕ) : ℤ) := by
      omega
    by_cases hs : predStepIdx t m s + 1 < extStripLineSteps t s (predLevel t m s) <;>
      by_cases hs' : predStepIdx t m s' + 1 < extStripLineSteps t s' (predLevel t m s')
    · -- Case 1: `s` and `s'` both shrink (impossible)
      have hlo := predRight_fst_shrink_bounds h.left_mem hs
      have hhi := predLeft_fst_shrink_bounds h.right_mem hs'
      change X - ((t / 2 : ℕ) : ℤ) + (s.den : ℤ) ≤ A.1 at hlo
      rw [hA', hX'] at hhi
      omega
    · -- Case 2: `s` shrinks and `s'` jumps
      have hnxtR := (predLeft_succ_of_shrink hs).2.2.2
      have hnxtL := (predLeft_succ_of_jump hs').2.2.1
      rw [hnxtR, hnxtL]
      refine eq_extStripLineLeft_of_bounds ?_ ?_ ?_
      · change slopeForm s' (A - primSlopeVec s) = predLevel t m s' + 1
        rw [slopeForm_sub, ← hA', slopeForm_predLeft, h.slopeForm_primSlopeVec_left]
        ring
      · have hlo := predRight_fst_shrink_bounds h.left_mem hs
        change X - ((t / 2 : ℕ) : ℤ) + (s.den : ℤ) ≤ A.1 at hlo
        rw [intExtStripLeft_def, hX', Prod.fst_sub, primSlopeVec_fst]
        have hA1 : (predRight t m s).1 = A.1 := rfl
        omega
      · have hhi := (predLeft_fst_bounds h.right_mem m).2
        rw [hA', hX'] at hhi
        rw [intExtStripLeft_def, hX', Prod.fst_sub, primSlopeVec_fst]
        have hA1 : (predRight t m s).1 = A.1 := rfl
        omega
    · -- Case 3: `s` jumps and `s'` shrinks
      have hnxtR := (predLeft_succ_of_jump hs).2.2.2
      have hnxtL := (predLeft_succ_of_shrink hs').2.2.1
      rw [hnxtR, hnxtL, hA']
      refine (eq_extStripLineRight_of_bounds h.left_mem ?_ ?_ ?_).symm
      · rw [slopeForm_add, slopeForm_predRight, h.slopeForm_primSlopeVec_right]
      · have hhi := predLeft_fst_shrink_bounds h.right_mem hs'
        rw [hA', hX'] at hhi
        rw [Prod.fst_add, primSlopeVec_fst, intExtStripRight_def]
        exact by linarith
      · have hlo := (predRight_fst_bounds h.left_mem m).1
        change X - ((t / 2 : ℕ) : ℤ) ≤ A.1 at hlo
        rw [Prod.fst_add, primSlopeVec_fst, intExtStripRight_def]
        change X + ((t / 2 : ℕ) : ℤ) < A.1 + (s'.den : ℤ) + (s.den : ℤ)
        omega
    · -- Case 4: `s` and `s'` both jump
      have hnxtR := (predLeft_succ_of_jump hs).2.2.2
      have hnxtL := (predLeft_succ_of_jump hs').2.2.1
      have hR := (predRight_fst_jump_iff h.left_mem).mp hs
      have hL := (predLeft_fst_jump_iff h.right_mem).mp hs'
      change X - ((t / 2 : ℕ) : ℤ) ≤ A.1 ∧
        A.1 ≤ X - ((t / 2 : ℕ) : ℤ) + ((s.den : ℤ) - 1) at hR
      rw [hA', hX'] at hL
      let p : ℤ × ℤ := A - primSlopeVec s + primSlopeVec s'
      have hpR : p = extStripLineRight t s (predLevel t m s + 1) := by
        refine eq_extStripLineRight_of_bounds h.left_mem ?_ ?_ ?_
        · dsimp [p]; rw [slopeForm_add, slopeForm_sub, slopeForm_predRight, slopeForm_primSlopeVec,
            h.slopeForm_primSlopeVec_right, sub_zero]
        · rw [intExtStripRight_def]
          dsimp [p]; rw [primSlopeVec_fst, primSlopeVec_fst]; omega
        · rw [intExtStripRight_def]
          dsimp [p]; rw [primSlopeVec_fst, primSlopeVec_fst]; omega
      have hpL : p = extStripLineLeft t s' (predLevel t m s' + 1) := by
        refine eq_extStripLineLeft_of_bounds ?_ ?_ ?_
        · dsimp [p]; rw [slopeForm_add, slopeForm_sub, ← hA', slopeForm_predLeft,
            h.slopeForm_primSlopeVec_left, slopeForm_primSlopeVec]; ring
        · rw [intExtStripLeft_def, hX']
          dsimp [p]; rw [primSlopeVec_fst, primSlopeVec_fst]; omega
        · rw [intExtStripLeft_def, hX']
          dsimp [p]; rw [primSlopeVec_fst, primSlopeVec_fst]; omega
      rw [hnxtR, hnxtL, ← hpR, ← hpL]

/-! ### 3. Predicted Lattice Epigraph `predEpigraph` and Supporting Structure -/

/-- Predicted lattice epigraph after `m` grid-peeling steps applied to `gridParabolaInt t`. -/
def predEpigraph (t m : ℕ) : Set (ℤ × ℤ) :=
  { p : ℤ × ℤ | ∀ s ∈ slopeSet t, predLevel t m s ≤ slopeForm s p }

theorem predEpigraph_def (t m : ℕ) :
    predEpigraph t m = { p : ℤ × ℤ | ∀ s ∈ slopeSet t, predLevel t m s ≤ slopeForm s p } := by rfl

@[simp] theorem mem_predEpigraph {t m : ℕ} {p : ℤ × ℤ} :
    p ∈ predEpigraph t m ↔ ∀ s ∈ slopeSet t, predLevel t m s ≤ slopeForm s p := by rfl

theorem predEpigraph_zero {t : ℕ} (ht : 1 ≤ t) :
    predEpigraph t 0 = gridEpigraph (gridParabolaInt t) := by
  ext p
  rw [mem_predEpigraph, mem_gridEpigraph_gridParabolaInt_iff ht]
  exact forall₂_congr fun s _ ↦ by simp

theorem predEpigraph_succ_subset (t m : ℕ) : predEpigraph t (m + 1) ⊆ predEpigraph t m := by
  intro p hp s hs
  exact (predLevel_le_succ t m s).trans (mem_predEpigraph.mp hp s hs)

theorem isUpwardClosed_predEpigraph (t m : ℕ) : IsUpwardClosed (predEpigraph t m) := by
  rw [isUpwardClosed_iff]
  intro p hp s hs
  have h1 := mem_predEpigraph.mp hp s hs
  have hden : (0 : ℤ) ≤ (s.den : ℤ) := by exact_mod_cast s.pos.le
  simp only [slopeForm_apply] at h1 ⊢
  nlinarith

theorem isHullSaturated_predEpigraph (t m : ℕ) : IsHullSaturated (predEpigraph t m) := by
  rw [isHullSaturated_iff]
  intro p hp s hs
  let Lℝ : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ (s.den : ℝ) * q.2 - (s.num : ℝ) * q.1
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by dsimp; ring
      map_smul' := fun c ⟨_, _⟩ ↦ by dsimp; ring }
  have hsub : intCastPoint '' predEpigraph t m ⊆
      { q : ℝ × ℝ | (predLevel t m s : ℝ) ≤ Lℝ q } := by
    rintro _ ⟨r, hr, rfl⟩
    rw [mem_ofPred_eq]
    dsimp only [Lℝ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [intCastPoint_fst, intCastPoint_snd]
    have hm := mem_predEpigraph.mp hr s hs
    rw [slopeForm_apply] at hm
    exact_mod_cast hm
  have hconv : Convex ℝ { q : ℝ × ℝ | (predLevel t m s : ℝ) ≤ Lℝ q } := by
    intro x hx y hy a b ha hb hab
    change (predLevel t m s : ℝ) ≤ Lℝ x at hx
    change (predLevel t m s : ℝ) ≤ Lℝ y at hy
    change (predLevel t m s : ℝ) ≤ Lℝ (a • x + b • y)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : 0 ≤ a * (Lℝ x - (predLevel t m s : ℝ)) := mul_nonneg ha (sub_nonneg.mpr hx)
    have h2 : 0 ≤ b * (Lℝ y - (predLevel t m s : ℝ)) := mul_nonneg hb (sub_nonneg.mpr hy)
    have h3 : (a + b) * (predLevel t m s : ℝ) = (predLevel t m s : ℝ) := by rw [hab, one_mul]
    linarith
  have hp_in := convexHull_min hsub hconv hp
  rw [mem_ofPred_eq] at hp_in
  dsimp only [Lℝ, LinearMap.coe_mk, AddHom.coe_mk] at hp_in
  rw [intCastPoint_fst, intCastPoint_snd] at hp_in
  rw [slopeForm_apply]
  exact_mod_cast hp_in

private theorem slopeForm_primSlopeVec_nonneg_of_le {r u : ℚ} (hru : r ≤ u) :
    0 ≤ slopeForm r (primSlopeVec u) := by
  have hrQ : (r : ℚ) = (r.num : ℚ) / (r.den : ℚ) := r.num_div_den.symm
  have huQ : (u : ℚ) = (u.num : ℚ) / (u.den : ℚ) := u.num_div_den.symm
  have hmul : r.num * (u.den : ℤ) ≤ u.num * (r.den : ℤ) := by
    have hq : (r.num : ℚ) / (r.den : ℚ) ≤ (u.num : ℚ) / (u.den : ℚ) := by rwa [← hrQ, ← huQ]
    have h1 : (r.num : ℚ) * (u.den : ℚ) ≤ (u.num : ℚ) * (r.den : ℚ) :=
      (div_le_div_iff₀ (by exact_mod_cast r.pos) (by exact_mod_cast u.pos)).mp hq
    exact_mod_cast h1
  simp only [slopeForm_apply, primSlopeVec_fst, primSlopeVec_snd]
  linarith

private theorem slopeForm_primSlopeVec_nonpos_of_le {u r : ℚ} (hur : u ≤ r) :
    slopeForm r (primSlopeVec u) ≤ 0 := by
  have huQ : (u : ℚ) = (u.num : ℚ) / (u.den : ℚ) := u.num_div_den.symm
  have hrQ : (r : ℚ) = (r.num : ℚ) / (r.den : ℚ) := r.num_div_den.symm
  have hmul : u.num * (r.den : ℤ) ≤ r.num * (u.den : ℤ) := by
    have hq : (u.num : ℚ) / (u.den : ℚ) ≤ (r.num : ℚ) / (r.den : ℚ) := by rwa [← huQ, ← hrQ]
    have h1 : (u.num : ℚ) * (r.den : ℚ) ≤ (r.num : ℚ) * (u.den : ℚ) :=
      (div_le_div_iff₀ (by exact_mod_cast u.pos) (by exact_mod_cast r.pos)).mp hq
    exact_mod_cast h1
  simp only [slopeForm_apply, primSlopeVec_fst, primSlopeVec_snd]
  linarith

private theorem predRight_slopeForm_ge_of_le {t m : ℕ} (ht : 1 ≤ t) {u r : ℚ}
    (hu : u ∈ slopeSet t) (hr : r ∈ slopeSet t) (hur : u ≤ r) :
    predLevel t m r ≤ slopeForm r (predRight t m u) := by
  suffices hcard : ∀ n : ℕ, ∀ u ∈ slopeSet t, u ≤ r → (slopeIocFinset t u r).card ≤ n →
      predLevel t m r ≤ slopeForm r (predRight t m u) from
    hcard (slopeIocFinset t u r).card u hu hur le_rfl
  intro n
  induction n with
  | zero =>
    intro u _ hur hc
    rcases eq_or_lt_of_le hur with rfl | hlt
    · rw [slopeForm_predRight]
    · have hmem : r ∈ slopeIocFinset t u r := mem_slopeIocFinset.mpr ⟨hr, hlt, le_rfl⟩
      have hpos : 0 < (slopeIocFinset t u r).card := Finset.card_pos.mpr ⟨r, hmem⟩
      omega
  | succ n ih =>
    intro u hu hur hc
    rcases eq_or_lt_of_le hur with rfl | hlt
    · rw [slopeForm_predRight]
    · obtain ⟨w, hcon⟩ := exists_isConsecutiveSlope_right ht hu
      have hwr : w ≤ r := by
        by_contra! hrw
        have hmem : r ∈ slopeIocFinset t u w := mem_slopeIocFinset.mpr ⟨hr, hlt, hrw.le⟩
        rw [(isConsecutiveSlope_iff.mp hcon).2.2.2, Finset.mem_singleton] at hmem
        exact hrw.ne hmem
      have hsub : slopeIocFinset t w r ⊂ slopeIocFinset t u r := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun q hq ↦ ?_, ?_⟩
        · rw [mem_slopeIocFinset] at hq ⊢
          exact ⟨hq.1, hcon.lt.trans hq.2.1, hq.2.2⟩
        · intro heq
          have hw_mem : w ∈ slopeIocFinset t u r :=
            mem_slopeIocFinset.mpr ⟨hcon.right_mem, hcon.lt, hwr⟩
          rw [← heq, mem_slopeIocFinset] at hw_mem
          exact lt_irrefl w hw_mem.2.1
      have hwcard : (slopeIocFinset t w r).card ≤ n := by
        have := Finset.card_lt_card hsub; omega
      have hih := ih w hcon.right_mem hwr hwcard
      have hstep : predRight t m u = predRight t m w -
          (((extStripLineCount t w (predLevel t m w) - 1) - 2 * predStepIdx t m w : ℕ) : ℤ) •
            primSlopeVec w := by
        rw [predRight_eq_predLeft hcon m, ← predRight_sub_predLeft hcon.right_mem m]
        ext <;> [ring; ring]
      rw [hstep, slopeForm_sub, slopeForm_zsmul]
      have hnonpos := slopeForm_primSlopeVec_nonpos_of_le hwr
      have hk0 : (0 : ℤ) ≤
          (((extStripLineCount t w (predLevel t m w) - 1) - 2 * predStepIdx t m w : ℕ) : ℤ) := by
        positivity
      nlinarith

private theorem predLeft_slopeForm_ge_of_le {t m : ℕ} (ht : 1 ≤ t) {r u : ℚ}
    (hr : r ∈ slopeSet t) (hu : u ∈ slopeSet t) (hru : r ≤ u) :
    predLevel t m r ≤ slopeForm r (predLeft t m u) := by
  suffices hcard : ∀ n : ℕ, ∀ u ∈ slopeSet t, r ≤ u → (slopeIocFinset t r u).card ≤ n →
      predLevel t m r ≤ slopeForm r (predLeft t m u) from
    hcard (slopeIocFinset t r u).card u hu hru le_rfl
  intro n
  induction n with
  | zero =>
    intro u hu hru hc
    rcases eq_or_lt_of_le hru with rfl | hlt
    · rw [slopeForm_predLeft]
    · have hmem : u ∈ slopeIocFinset t r u := mem_slopeIocFinset.mpr ⟨hu, hlt, le_rfl⟩
      have hpos : 0 < (slopeIocFinset t r u).card := Finset.card_pos.mpr ⟨u, hmem⟩
      omega
  | succ n ih =>
    intro u hu hru hc
    rcases eq_or_lt_of_le hru with rfl | hlt
    · rw [slopeForm_predLeft]
    · obtain ⟨v, hcon⟩ := exists_isConsecutiveSlope_left ht hu
      have hrv : r ≤ v := by
        by_contra! hvr
        have hmem : r ∈ slopeIocFinset t v u := mem_slopeIocFinset.mpr ⟨hr, hvr, hlt.le⟩
        rw [(isConsecutiveSlope_iff.mp hcon).2.2.2, Finset.mem_singleton] at hmem
        exact hlt.ne hmem
      have hsub : slopeIocFinset t r v ⊂ slopeIocFinset t r u := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun q hq ↦ ?_, ?_⟩
        · rw [mem_slopeIocFinset] at hq ⊢
          exact ⟨hq.1, hq.2.1, hq.2.2.trans hcon.lt.le⟩
        · intro heq
          have hu_mem : u ∈ slopeIocFinset t r u := mem_slopeIocFinset.mpr ⟨hu, hlt, le_rfl⟩
          rw [← heq, mem_slopeIocFinset] at hu_mem
          exact (hcon.lt.trans_le hu_mem.2.2).false
      have hvcard : (slopeIocFinset t r v).card ≤ n := by
        have := Finset.card_lt_card hsub; omega
      have hih := ih v hcon.left_mem hrv hvcard
      have hstep : predLeft t m u = predLeft t m v +
          (((extStripLineCount t v (predLevel t m v) - 1) - 2 * predStepIdx t m v : ℕ) : ℤ) •
            primSlopeVec v := by
        rw [← predRight_eq_predLeft hcon m, ← predRight_sub_predLeft hcon.left_mem m]
        ext <;> [ring; ring]
      rw [hstep, slopeForm_add, slopeForm_zsmul]
      have hnonneg := slopeForm_primSlopeVec_nonneg_of_le hrv
      have hk0 : (0 : ℤ) ≤
          (((extStripLineCount t v (predLevel t m v) - 1) - 2 * predStepIdx t m v : ℕ) : ℤ) := by
        positivity
      nlinarith

theorem predLeft_add_zsmul_mem_predEpigraph {t m : ℕ} {u : ℚ} (hu : u ∈ slopeSet t)
    {i : ℕ} (hi : i ≤ (extStripLineCount t u (predLevel t m u) - 1) - 2 * predStepIdx t m u) :
    predLeft t m u + (i : ℤ) • primSlopeVec u ∈ predEpigraph t m := by
  have ht : 1 ≤ t := (Nat.succ_le_of_lt u.pos).trans (mem_slopeSet.mp hu)
  rw [mem_predEpigraph]
  intro r hr
  rcases le_total r u with hru | hur
  · rw [slopeForm_add, slopeForm_zsmul]
    have h1 := predLeft_slopeForm_ge_of_le (m := m) ht hr hu hru
    have h2 := slopeForm_primSlopeVec_nonneg_of_le hru
    have hi0 : (0 : ℤ) ≤ (i : ℤ) := by positivity
    nlinarith
  · set d : ℕ := (extStripLineCount t u (predLevel t m u) - 1) - 2 * predStepIdx t m u
    have hrew : predLeft t m u + (i : ℤ) • primSlopeVec u =
        predRight t m u - ((d - i : ℕ) : ℤ) • primSlopeVec u := by
      have hdiff := predRight_sub_predLeft hu m
      have hcast : ((d - i : ℕ) : ℤ) = (d : ℤ) - (i : ℤ) := by omega
      calc predLeft t m u + (i : ℤ) • primSlopeVec u
          = predRight t m u - (d : ℤ) • primSlopeVec u + (i : ℤ) • primSlopeVec u := by
            rw [← hdiff]; ext <;> [ring; ring]
        _ = predRight t m u - ((d - i : ℕ) : ℤ) • primSlopeVec u := by
            rw [hcast]; ext <;> [ (simp; ring); (simp; ring) ]
    rw [hrew, slopeForm_sub, slopeForm_zsmul]
    have h1 := predRight_slopeForm_ge_of_le (m := m) ht hu hr hur
    have h2 := slopeForm_primSlopeVec_nonpos_of_le hur
    have hdi0 : (0 : ℤ) ≤ ((d - i : ℕ) : ℤ) := by positivity
    nlinarith

theorem predLeft_mem_predEpigraph {t m : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    predLeft t m s ∈ predEpigraph t m := by
  simpa using predLeft_add_zsmul_mem_predEpigraph hs (i := 0) (Nat.zero_le _)

theorem predRight_mem_predEpigraph {t m : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    predRight t m s ∈ predEpigraph t m := by
  have h := predLeft_add_zsmul_mem_predEpigraph hs (i := (extStripLineCount t s
    (predLevel t m s) - 1) - 2 * predStepIdx t m s) le_rfl
  rwa [← predRight_sub_predLeft hs m, add_sub_cancel] at h

theorem bddBelow_slopeForm_predEpigraph {t m : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    BddBelow (slopeForm s '' predEpigraph t m) := by
  refine ⟨predLevel t m s, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact mem_predEpigraph.mp hp s hs

@[simp] theorem supportLevel_predEpigraph {t m : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    supportLevel (predEpigraph t m) s = predLevel t m s := by
  rw [supportLevel_def]
  refine le_antisymm (csInf_le (bddBelow_slopeForm_predEpigraph hs)
    ⟨predLeft t m s, predLeft_mem_predEpigraph hs, slopeForm_predLeft t m s⟩) ?_
  refine le_csInf ⟨_, ⟨predLeft t m s, predLeft_mem_predEpigraph hs, rfl⟩⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  exact mem_predEpigraph.mp hp s hs

theorem supportLatticePts_predEpigraph {t m : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    supportLatticePts (predEpigraph t m) s =
      { p : ℤ × ℤ | slopeForm s p = predLevel t m s ∧
        (predLeft t m s).1 ≤ p.1 ∧ p.1 ≤ (predRight t m s).1 } := by
  have ht : 1 ≤ t := (Nat.succ_le_of_lt s.pos).trans (mem_slopeSet.mp hs)
  ext p
  rw [mem_supportLatticePts, supportLevel_predEpigraph hs, mem_ofPred_eq]
  constructor
  · rintro ⟨hp, hlev⟩
    obtain ⟨s₀, hs₀⟩ := exists_isConsecutiveSlope_left ht hs
    obtain ⟨s₁, hs₁⟩ := exists_isConsecutiveSlope_right ht hs
    have hp0 : predLevel t m s₀ ≤ slopeForm s₀ p := mem_predEpigraph.mp hp s₀ hs₀.left_mem
    have hp1 : predLevel t m s₁ ≤ slopeForm s₁ p := mem_predEpigraph.mp hp s₁ hs₁.right_mem
    have hL0 : slopeForm s₀ (predLeft t m s) = predLevel t m s₀ := by
      rw [← predRight_eq_predLeft hs₀ m, slopeForm_predRight]
    have hR1 : slopeForm s₁ (predRight t m s) = predLevel t m s₁ := by
      rw [predRight_eq_predLeft hs₁ m, slopeForm_predLeft]
    have hsubL := hs₀.fst_sub_eq_slopeForm p (predLeft t m s)
    have hsubR := hs₁.fst_sub_eq_slopeForm (predRight t m s) p
    rw [hlev, slopeForm_predLeft, sub_self, mul_zero, sub_zero, hL0] at hsubL
    rw [hlev, slopeForm_predRight, sub_self, mul_zero, zero_sub, hR1] at hsubR
    have hb : (0 : ℤ) ≤ (s.den : ℤ) := by exact_mod_cast s.pos.le
    have hxL : (predLeft t m s).1 ≤ p.1 := by
      have : 0 ≤ (s.den : ℤ) * (slopeForm s₀ p - predLevel t m s₀) := by nlinarith
      linarith
    have hxR : p.1 ≤ (predRight t m s).1 := by
      have : 0 ≤ (s.den : ℤ) * (slopeForm s₁ p - predLevel t m s₁) := by nlinarith
      linarith
    exact ⟨hlev, hxL, hxR⟩
  · rintro ⟨hlev, hxL, hxR⟩
    refine ⟨?_, hlev⟩
    obtain ⟨q, hq⟩ := eq_add_zsmul_primSlopeVec_of_slopeForm_eq
      (hlev.trans (slopeForm_predLeft t m s).symm)
    have hqf : p.1 = (predLeft t m s).1 + q * (s.den : ℤ) := by
      simpa using congrArg Prod.fst hq
    have hsub := congrArg Prod.fst (predRight_sub_predLeft hs m)
    simp only [Prod.fst_sub, primSlopeVec_zsmul_fst] at hsub
    have hb : (0 : ℤ) < (s.den : ℤ) := by exact_mod_cast s.pos
    have hq0 : 0 ≤ q := by nlinarith
    have hqd : q ≤ (((extStripLineCount t s (predLevel t m s) - 1) -
        2 * predStepIdx t m s : ℕ) : ℤ) := by nlinarith
    have hi : q.toNat ≤ (extStripLineCount t s (predLevel t m s) - 1) - 2 * predStepIdx t m s := by
      omega
    have hmem := predLeft_add_zsmul_mem_predEpigraph hs hi
    rwa [Int.toNat_of_nonneg hq0, ← hq] at hmem

theorem mem_supportLatticePts_predEpigraph_iff_index {t m : ℕ} {s : ℚ} (hs : s ∈ slopeSet t)
    {p : ℤ × ℤ} :
    p ∈ supportLatticePts (predEpigraph t m) s ↔
      ∃ i ≤ (extStripLineCount t s (predLevel t m s) - 1) - 2 * predStepIdx t m s,
        p = predLeft t m s + (i : ℤ) • primSlopeVec s := by
  rw [supportLatticePts_predEpigraph hs]
  constructor
  · rintro ⟨hlev, hxL, hxR⟩
    obtain ⟨q, hq⟩ := eq_add_zsmul_primSlopeVec_of_slopeForm_eq
      (hlev.trans (slopeForm_predLeft t m s).symm)
    have hqf : p.1 = (predLeft t m s).1 + q * (s.den : ℤ) := by
      simpa using congrArg Prod.fst hq
    have hsub := congrArg Prod.fst (predRight_sub_predLeft hs m)
    simp only [Prod.fst_sub, primSlopeVec_zsmul_fst] at hsub
    have hb : (0 : ℤ) < (s.den : ℤ) := by exact_mod_cast s.pos
    have hq0 : 0 ≤ q := by nlinarith
    have hqd : q ≤ (((extStripLineCount t s (predLevel t m s) - 1) -
        2 * predStepIdx t m s : ℕ) : ℤ) := by nlinarith
    exact ⟨q.toNat, by omega, by rwa [Int.toNat_of_nonneg hq0]⟩
  · rintro ⟨i, hi, rfl⟩
    have hsub := congrArg Prod.fst (predRight_sub_predLeft hs m)
    simp only [Prod.fst_sub, primSlopeVec_zsmul_fst] at hsub
    have hb : (0 : ℤ) ≤ (s.den : ℤ) := by exact_mod_cast s.pos.le
    refine ⟨by rw [slopeForm_add, slopeForm_zsmul]; simp, ?_, ?_⟩
    · simp only [Prod.fst_add, primSlopeVec_zsmul_fst]; nlinarith
    · simp only [Prod.fst_add, primSlopeVec_zsmul_fst]
      have hiZ : (i : ℤ) ≤
          (((extStripLineCount t s (predLevel t m s) - 1) - 2 * predStepIdx t m s : ℕ) : ℤ) := by
        omega
      nlinarith

@[simp] theorem leftSlopeEndpoint_predEpigraph {t m : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    leftSlopeEndpoint (predEpigraph t m) s = predLeft t m s := by
  have hLmem : predLeft t m s ∈ supportLatticePts (predEpigraph t m) s :=
    mem_supportLatticePts.mpr ⟨predLeft_mem_predEpigraph hs, by simp [hs]⟩
  have hbdd : BddBelow (Prod.fst '' supportLatticePts (predEpigraph t m) s) := by
    refine ⟨(predLeft t m s).1, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [supportLatticePts_predEpigraph hs] at hp
    exact hp.2.1
  have hinf : sInf (Prod.fst '' supportLatticePts (predEpigraph t m) s) = (predLeft t m s).1 :=
    le_antisymm (csInf_le hbdd ⟨predLeft t m s, hLmem, rfl⟩)
      (le_csInf ⟨_, ⟨predLeft t m s, hLmem, rfl⟩⟩ fun _ ⟨_, hp, h⟩ ↦
        h ▸ ((supportLatticePts_predEpigraph hs ▸ hp).2.1))
  rw [leftSlopeEndpoint_def, supportLevel_predEpigraph hs, hinf]
  have hf := slopeForm_predLeft t m s
  simp only [slopeForm_apply] at hf
  have hden0 : (s.den : ℤ) ≠ 0 := by exact_mod_cast s.pos.ne'
  ext
  · rfl
  · dsimp only
    rw [show predLevel t m s + s.num * (predLeft t m s).1 = (s.den : ℤ) * (predLeft t m s).2 by
        linarith, Int.mul_ediv_cancel_left _ hden0]

@[simp] theorem rightSlopeEndpoint_predEpigraph {t m : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    rightSlopeEndpoint (predEpigraph t m) s = predRight t m s := by
  have hRmem : predRight t m s ∈ supportLatticePts (predEpigraph t m) s :=
    mem_supportLatticePts.mpr ⟨predRight_mem_predEpigraph hs, by simp [hs]⟩
  have hbdd : BddAbove (Prod.fst '' supportLatticePts (predEpigraph t m) s) := by
    refine ⟨(predRight t m s).1, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [supportLatticePts_predEpigraph hs] at hp
    exact hp.2.2
  have hsup : sSup (Prod.fst '' supportLatticePts (predEpigraph t m) s) = (predRight t m s).1 :=
    le_antisymm (csSup_le ⟨_, ⟨predRight t m s, hRmem, rfl⟩⟩ fun _ ⟨_, hp, h⟩ ↦
        h ▸ ((supportLatticePts_predEpigraph hs ▸ hp).2.2))
      (le_csSup hbdd ⟨predRight t m s, hRmem, rfl⟩)
  rw [rightSlopeEndpoint_def, supportLevel_predEpigraph hs, hsup]
  have hf := slopeForm_predRight t m s
  simp only [slopeForm_apply] at hf
  have hden0 : (s.den : ℤ) ≠ 0 := by exact_mod_cast s.pos.ne'
  ext
  · rfl
  · dsimp only
    rw [show predLevel t m s + s.num * (predRight t m s).1 = (s.den : ℤ) * (predRight t m s).2 by
        linarith, Int.mul_ediv_cancel_left _ hden0]

private theorem hull_predEpigraph_linear_ge {t m : ℕ} {r : ℚ} (hr : r ∈ slopeSet t)
    {q : ℝ × ℝ} (hq : q ∈ convexHull ℝ (intCastPoint '' predEpigraph t m)) :
    (predLevel t m r : ℝ) ≤ (r.den : ℝ) * q.2 - (r.num : ℝ) * q.1 := by
  let Lℝ : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ (r.den : ℝ) * z.2 - (r.num : ℝ) * z.1
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by dsimp; ring
      map_smul' := fun c ⟨_, _⟩ ↦ by dsimp; ring }
  have hsub : intCastPoint '' predEpigraph t m ⊆
      { z : ℝ × ℝ | (predLevel t m r : ℝ) ≤ Lℝ z } := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_ofPred_eq]
    dsimp only [Lℝ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [intCastPoint_fst, intCastPoint_snd]
    have hm := mem_predEpigraph.mp hp r hr
    rw [slopeForm_apply] at hm
    exact_mod_cast hm
  have hconv : Convex ℝ { z : ℝ × ℝ | (predLevel t m r : ℝ) ≤ Lℝ z } := by
    intro x hx y hy a b ha hb hab
    change (predLevel t m r : ℝ) ≤ Lℝ x at hx
    change (predLevel t m r : ℝ) ≤ Lℝ y at hy
    change (predLevel t m r : ℝ) ≤ Lℝ (a • x + b • y)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 : 0 ≤ a * (Lℝ x - (predLevel t m r : ℝ)) := mul_nonneg ha (sub_nonneg.mpr hx)
    have h2 : 0 ≤ b * (Lℝ y - (predLevel t m r : ℝ)) := mul_nonneg hb (sub_nonneg.mpr hy)
    have h3 : (a + b) * (predLevel t m r : ℝ) = (predLevel t m r : ℝ) := by rw [hab, one_mul]
    linarith
  exact convexHull_min hsub hconv hq

private theorem extremePoint_of_two_support {t m : ℕ} {s₀ s₁ : ℚ}
    (h : IsConsecutiveSlope t s₀ s₁) {p : ℤ × ℤ} (hp : p ∈ predEpigraph t m)
    (hp₀ : slopeForm s₀ p = predLevel t m s₀) (hp₁ : slopeForm s₁ p = predLevel t m s₁) :
    intCastPoint p ∈ (convexHull ℝ (intCastPoint '' predEpigraph t m)).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨subset_convexHull ℝ _ ⟨p, hp, rfl⟩, ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩
  have hx0 := hull_predEpigraph_linear_ge h.left_mem hx
  have hy0 := hull_predEpigraph_linear_ge h.left_mem hy
  have hx1 := hull_predEpigraph_linear_ge h.right_mem hx
  have hy1 := hull_predEpigraph_linear_ge h.right_mem hy
  have hp0R : (s₀.den : ℝ) * (p.2 : ℝ) - (s₀.num : ℝ) * (p.1 : ℝ) = (predLevel t m s₀ : ℝ) := by
    rw [slopeForm_apply] at hp₀; exact_mod_cast hp₀
  have hp1R : (s₁.den : ℝ) * (p.2 : ℝ) - (s₁.num : ℝ) * (p.1 : ℝ) = (predLevel t m s₁ : ℝ) := by
    rw [slopeForm_apply] at hp₁; exact_mod_cast hp₁
  have hlin0 : a * ((s₀.den : ℝ) * x.2 - (s₀.num : ℝ) * x.1) +
      b * ((s₀.den : ℝ) * y.2 - (s₀.num : ℝ) * y.1) = (predLevel t m s₀ : ℝ) := by
    have h1 := congrArg Prod.fst hcomb; have h2 := congrArg Prod.snd hcomb
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      intCastPoint_fst, intCastPoint_snd] at h1 h2
    rw [← hp0R, ← h1, ← h2]; ring
  have hlin1 : a * ((s₁.den : ℝ) * x.2 - (s₁.num : ℝ) * x.1) +
      b * ((s₁.den : ℝ) * y.2 - (s₁.num : ℝ) * y.1) = (predLevel t m s₁ : ℝ) := by
    have h1 := congrArg Prod.fst hcomb; have h2 := congrArg Prod.snd hcomb
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      intCastPoint_fst, intCastPoint_snd] at h1 h2
    rw [← hp1R, ← h1, ← h2]; ring
  have eq_left_of_conv : ∀ {u v c : ℝ}, c ≤ u → c ≤ v → a * u + b * v = c → u = c := by
    intro u v c huc hvc huv
    have h1 : 0 ≤ a * (u - c) := mul_nonneg ha.le (sub_nonneg.mpr huc)
    have h2 : 0 ≤ b * (v - c) := mul_nonneg hb.le (sub_nonneg.mpr hvc)
    have hsum : a * (u - c) + b * (v - c) = 0 := by linear_combination huv - c * hab
    have hau : a * (u - c) = 0 := by linarith
    rcases mul_eq_zero.mp hau with h0 | h0 <;> linarith
  have hax0 := eq_left_of_conv hx0 hy0 hlin0
  have hax1 := eq_left_of_conv hx1 hy1 hlin1
  have hdet : (s₁.num : ℝ) * (s₀.den : ℝ) - (s₀.num : ℝ) * (s₁.den : ℝ) = 1 := by
    exact_mod_cast h.det_eq_one
  ext
  · rw [intCastPoint_fst]
    linear_combination -(x.1 - (p.1 : ℝ)) * hdet + (s₁.den : ℝ) * (hax0 - hp0R) -
      (s₀.den : ℝ) * (hax1 - hp1R)
  · rw [intCastPoint_snd]
    linear_combination -(x.2 - (p.2 : ℝ)) * hdet + (s₁.num : ℝ) * (hax0 - hp0R) -
      (s₀.num : ℝ) * (hax1 - hp1R)

theorem predLeft_mem_extremePoints {t m : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    intCastPoint (predLeft t m s) ∈
      (convexHull ℝ (intCastPoint '' predEpigraph t m)).extremePoints ℝ := by
  have ht : 1 ≤ t := (Nat.succ_le_of_lt s.pos).trans (mem_slopeSet.mp hs)
  obtain ⟨s₀, hs₀⟩ := exists_isConsecutiveSlope_left ht hs
  refine extremePoint_of_two_support hs₀ (predLeft_mem_predEpigraph hs) ?_
    (slopeForm_predLeft t m s)
  rw [← predRight_eq_predLeft hs₀ m, slopeForm_predRight]

theorem predRight_mem_extremePoints {t m : ℕ} {s : ℚ} (hs : s ∈ slopeSet t) :
    intCastPoint (predRight t m s) ∈
      (convexHull ℝ (intCastPoint '' predEpigraph t m)).extremePoints ℝ := by
  have ht : 1 ≤ t := (Nat.succ_le_of_lt s.pos).trans (mem_slopeSet.mp hs)
  obtain ⟨s₁, hs₁⟩ := exists_isConsecutiveSlope_right ht hs
  refine extremePoint_of_two_support hs₁ (predRight_mem_predEpigraph hs)
    (slopeForm_predRight t m s) ?_
  rw [predRight_eq_predLeft hs₁ m, slopeForm_predLeft]

end Papers.arxiv_2402_15787
