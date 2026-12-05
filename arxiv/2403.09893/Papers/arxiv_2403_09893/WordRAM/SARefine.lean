module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Lipták, Francesco Masillo,
   Gonzalo Navarro, "BAT-LZ Out of Hell", arXiv:2403.09893, https://arxiv.org/abs/2403.09893.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.SuffixArray.Search
public import Papers.arxiv_2403_09893.WordRAM.MergeSort

import CslibFrontier.Tactic.Realize

/-!
# Word-RAM `O(log n)` Suffix-Array Range Refinement (`arXiv:2403.09893`, §4)

This module implements `refineSARangeProg`, a deterministic read-only `O(log n)` binary-search
routine in `Memory.Prog` that refines a suffix-array interval `[lo, hi)` of a length-`d` pattern
`p` to the exact suffix-array interval of `p ++ [ch]`, realized onto uniform width-blind Word-RAM
code and verified against `Cslib.Algorithms.Lean.SuffixArray.search`.

## Main definitions

* `RefineEnv`, `Interval`: word-encoded search parameters and half-open interval `[lo, hi)`.
* `refineSARangeProg`, `RefineSafe`: Word-RAM `Memory.Prog` binary search and domain predicate.

## Main results

* `refineSARangeProg_realizes`: Word-RAM realization certificate (`Realizes .exact`, zero work).
* `refineSARangeProg_spec`: read-only frame, `≤ 4 * (L + 1)` memory ops, and exact prefix
  interval characterization.
* `refineSARange_eq_search`: exact equality with `Cslib.Algorithms.Lean.SuffixArray.search` on
  `(T.drop i).take (d + 1)`.
-/

public section

namespace Papers.arxiv_2403_09893

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-- Parameters for refining a suffix-array interval `[lo, hi)` by character `ch` at offset `d`. -/
@[ext]
structure RefineEnv where
  /-- Length of text `T`. -/
  n : ℕ
  /-- Base address of `T[0..n)`. -/
  tBase : ℕ
  /-- Base address of `SA[0..n)`. -/
  bSA : ℕ
  /-- Current prefix length `d`. -/
  d : ℕ
  /-- Next character `ch` to match at offset `d`. -/
  ch : ℕ
  deriving DecidableEq, Repr

/-- Faithful 5-word encoding of `RefineEnv`. -/
word_enc_structure encRefineEnv : RefineEnv where
  n : wordWords,
  tBase : wordWords,
  bSA : wordWords,
  d : wordWords,
  ch : wordWords

/-- Registered `WordEncoding` for `RefineEnv`. -/
instance instWordEncodingRefineEnv : WordEncoding RefineEnv := ⟨5, encRefineEnv⟩

/-- Half-open suffix-array interval `[lo, hi)`. -/
@[ext]
structure Interval where
  /-- Inclusive lower endpoint. -/
  lo : ℕ
  /-- Exclusive upper endpoint. -/
  hi : ℕ
  deriving DecidableEq, Repr

/-- Faithful 2-word encoding of `Interval`. -/
word_enc_structure encInterval : Interval where
  lo : wordWords,
  hi : wordWords

/-- Registered `WordEncoding` for `Interval`. -/
instance instWordEncodingInterval : WordEncoding Interval := ⟨2, encInterval⟩

private def bsLowerBody (x : RefineEnv × Interval) : Memory.Prog Interval := do
  let e := x.1
  let iv := x.2
  let mid := iv.lo + (iv.hi - iv.lo) / 2
  let s ← Memory.read (e.bSA + mid)
  if s + e.d < e.n then
    let c ← Memory.read (e.tBase + (s + e.d))
    if c < e.ch then pure ⟨mid + 1, iv.hi⟩
    else pure ⟨iv.lo, mid⟩
  else
    pure ⟨mid + 1, iv.hi⟩

private def bsUpperBody (x : RefineEnv × Interval) : Memory.Prog Interval := do
  let e := x.1
  let iv := x.2
  let mid := iv.lo + (iv.hi - iv.lo) / 2
  let s ← Memory.read (e.bSA + mid)
  if s + e.d < e.n then
    let c ← Memory.read (e.tBase + (s + e.d))
    if c ≤ e.ch then pure ⟨mid + 1, iv.hi⟩
    else pure ⟨iv.lo, mid⟩
  else
    pure ⟨mid + 1, iv.hi⟩

private abbrev BSStepSafe (w : ℕ) (x : RefineEnv × Interval) (s : Memory.State) : Prop :=
  let e := x.1
  let iv := x.2
  let mid := iv.lo + (iv.hi - iv.lo) / 2
  let pos := s.mem (e.bSA + mid)
  iv.lo < iv.hi ∧ Fits w 2 ∧ Fits w (e.bSA + mid) ∧ Fits w (mid + 1) ∧
  Fits w (pos + e.d) ∧ (pos + e.d < e.n → Fits w (e.tBase + (pos + e.d)))

private theorem bsLowerBody_realizes :
    Realizes .exact bsLowerBody (appendWords encRefineEnv encInterval) encInterval
      BSStepSafe (fun _ _ => 0) := by
  unfold bsLowerBody
  realize
  all_goals
    rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
    first
    | assumption
    | exact h6 ‹_›
    | exact h4.of_le (by omega)
    | omega

private theorem bsUpperBody_realizes :
    Realizes .exact bsUpperBody (appendWords encRefineEnv encInterval) encInterval
      BSStepSafe (fun _ _ => 0) := by
  unfold bsUpperBody
  realize
  all_goals
    rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
    first
    | assumption
    | exact h6 ‹_›
    | exact h4.of_le (by omega)
    | omega

/-- Refine suffix-array interval `iv` of a length-`d` pattern `p` to the interval of `p ++ [ch]`
via two binary searches (`≤ 4 * (L + 1)` memory ops, read-only). -/
def refineSARangeProg (x : (RefineEnv × Interval) × ℕ) : Memory.Prog Interval := do
  let e := x.1.1
  let iv := x.1.2
  let L := x.2
  let r1 ← boundedWhile (fun (_ : RefineEnv) (st : Interval) => st.lo < st.hi)
    bsLowerBody e (L + 1) iv
  let r2 ← boundedWhile (fun (_ : RefineEnv) (st : Interval) => st.lo < st.hi)
    bsUpperBody e (L + 1) ⟨r1.lo, iv.hi⟩
  pure ⟨r1.lo, r2.lo⟩

/-- Domain predicate for `refineSARangeProg`. -/
def RefineSafe (w : ℕ) (x : (RefineEnv × Interval) × ℕ) (s : Memory.State) : Prop :=
  let e := x.1.1
  let iv := x.1.2
  let L := x.2
  let r1 := (Memory.spec 0).clientResult s
    (boundedWhile (fun (_ : RefineEnv) (st : Interval) => st.lo < st.hi) bsLowerBody e (L + 1) iv)
  whileSafe (fun (_ : RefineEnv) (st : Interval) => st.lo < st.hi) bsLowerBody BSStepSafe
    w e (L + 1) iv s ∧
  whileSafe (fun (_ : RefineEnv) (st : Interval) => st.lo < st.hi) bsUpperBody BSStepSafe
    w e (L + 1) ⟨r1.lo, iv.hi⟩ s

private theorem bsLowerBody_state (e : RefineEnv) (iv : Interval) (s : Memory.State) :
    (Memory.spec 0).clientState s (bsLowerBody (e, iv)) = s := by
  unfold bsLowerBody; dsimp only
  set mid := iv.lo + (iv.hi - iv.lo) / 2
  change (Memory.spec 0).clientState s
    (if s.mem (e.bSA + mid) + e.d < e.n then
      Memory.read (e.tBase + (s.mem (e.bSA + mid) + e.d)) >>= fun c =>
        if c < e.ch then pure (Interval.mk (mid + 1) iv.hi) else pure (Interval.mk iv.lo mid)
    else pure (Interval.mk (mid + 1) iv.hi)) = s
  by_cases h1 : s.mem (e.bSA + mid) + e.d < e.n
  · rw [ite_eq_left h1]
    change (Memory.spec 0).clientState s
      (if s.mem (e.tBase + (s.mem (e.bSA + mid) + e.d)) < e.ch then
        pure (Interval.mk (mid + 1) iv.hi) else pure (Interval.mk iv.lo mid)) = s
    split_ifs <;> rfl
  · rw [ite_eq_right h1]; rfl

private theorem bsUpperBody_state (e : RefineEnv) (iv : Interval) (s : Memory.State) :
    (Memory.spec 0).clientState s (bsUpperBody (e, iv)) = s := by
  unfold bsUpperBody; dsimp only
  set mid := iv.lo + (iv.hi - iv.lo) / 2
  change (Memory.spec 0).clientState s
    (if s.mem (e.bSA + mid) + e.d < e.n then
      Memory.read (e.tBase + (s.mem (e.bSA + mid) + e.d)) >>= fun c =>
        if c ≤ e.ch then pure (Interval.mk (mid + 1) iv.hi) else pure (Interval.mk iv.lo mid)
    else pure (Interval.mk (mid + 1) iv.hi)) = s
  by_cases h1 : s.mem (e.bSA + mid) + e.d < e.n
  · rw [ite_eq_left h1]
    change (Memory.spec 0).clientState s
      (if s.mem (e.tBase + (s.mem (e.bSA + mid) + e.d)) ≤ e.ch then
        pure (Interval.mk (mid + 1) iv.hi) else pure (Interval.mk iv.lo mid)) = s
    split_ifs <;> rfl
  · rw [ite_eq_right h1]; rfl

private theorem whileSafe_eq_env {δ σ : Type} (guard : δ → σ → Prop)
    [∀ d a, Decidable (guard d a)] (body : δ × σ → Memory.Prog σ)
    (safe : ℕ → δ × σ → Memory.State → Prop) (w : ℕ) (d : δ) (n : ℕ) (a : σ)
    (s : Memory.State) (h : whileSafe guard body safe w d n a s) :
    whileSafe guard body (fun w x s => safe w (d, x.2) s) w d n a s := by
  induction n generalizing a s with
  | zero => exact h
  | succ n ih =>
    unfold whileSafe at h ⊢
    by_cases hg : guard d a
    · rw [ite_eq_left hg] at h ⊢
      exact ⟨h.1, ih _ _ h.2⟩
    · rw [ite_eq_right hg]; trivial

/-- Word-RAM realization certificate for `refineSARangeProg` (`work = 0`). -/
theorem refineSARangeProg_realizes :
    Realizes .exact refineSARangeProg
      (appendWords (appendWords encRefineEnv encInterval) wordWords) encInterval
      RefineSafe (fun _ _ => 0) := by
  unfold refineSARangeProg
  realize [bsLowerBody_realizes, bsUpperBody_realizes]
  · intro _
    exact whileSafe_eq_env _ bsLowerBody BSStepSafe w d.1.1 (d.2 + 1) d.1.2 s h.1
  · intro _
    have hs : (Memory.spec 0).clientState s
        (boundedWhile (fun _ st => st.lo < st.hi) bsLowerBody d.1.1 (d.2 + 1) d.1.2) = s :=
      clientState_boundedWhile_eq_of _ bsLowerBody d.1.1
        (fun a t _ => bsLowerBody_state d.1.1 a t) _ _ _
    rw [hs]
    exact whileSafe_eq_env _ bsUpperBody BSStepSafe w d.1.1 (d.2 + 1) _ s h.2

private def bsRank (iv : Interval) (_ : Memory.State) : ℕ :=
  if iv.lo < iv.hi then Nat.log 2 (iv.hi - iv.lo) + 1 else 0

private theorem bsRank_le {lo hi L : ℕ} (s : Memory.State) (h : hi - lo ≤ 2 ^ L) :
    bsRank ⟨lo, hi⟩ s ≤ L + 1 := by
  unfold bsRank
  dsimp only
  split_ifs with hlt
  · have hlog : Nat.log 2 (hi - lo) ≤ L := by
      have := Nat.log_mono_right (b := 2) h
      rwa [Nat.log_pow (by decide)] at this
    omega
  · omega

private theorem bsRank_lt_half {a b : ℕ} (hab : 0 < a) (hle : b ≤ a / 2) :
    (if 0 < b then Nat.log 2 b + 1 else 0) < Nat.log 2 a + 1 := by
  split_ifs with hb
  · have h1 : Nat.log 2 b ≤ Nat.log 2 (a / 2) := Nat.log_mono_right hle
    have h2 : Nat.log 2 (a / 2) + 1 ≤ Nat.log 2 a := by
      have hge2 : 2 ^ 1 ≤ a := by omega
      rw [Nat.log_div_base]
      have hpos : 1 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by decide) hge2
      omega
    omega
  · omega

private theorem bsSearch_spec (isUpper : Bool) {w : ℕ} (e : RefineEnv) (iv₀ : Interval)
    (L : ℕ) (s : Memory.State) (P : ℕ → Prop)
    (hP_mono : ∀ r₁ r₂,
      iv₀.lo ≤ r₁ → r₁ ≤ r₂ → r₂ < iv₀.hi → P r₂ → P r₁)
    (hP_def : ∀ r, iv₀.lo ≤ r → r < iv₀.hi →
      (P r ↔
        if s.mem (e.bSA + r) + e.d < e.n then
          if isUpper then s.mem (e.tBase + (s.mem (e.bSA + r) + e.d)) ≤ e.ch
          else s.mem (e.tBase + (s.mem (e.bSA + r) + e.d)) < e.ch
        else True))
    (hiv : iv₀.lo ≤ iv₀.hi ∧ iv₀.hi ≤ e.n)
    (hspan : iv₀.hi - iv₀.lo ≤ 2 ^ L)
    (hSA : e.bSA + e.n ≤ s.frontier) (hT : e.tBase + e.n ≤ s.frontier)
    (hsa_lt : ∀ r < e.n, s.mem (e.bSA + r) < e.n)
    (hfit_fr : Fits w s.frontier) (hfit_nd : Fits w (e.n + e.d)) (hfit2 : Fits w 2) :
    let body := if isUpper then bsUpperBody else bsLowerBody
    let p := boundedWhile (fun (_ : RefineEnv) (st : Interval) => st.lo < st.hi)
      body e (L + 1) iv₀
    let res := (Memory.spec 0).clientResult s p
    whileSafe (fun (_ : RefineEnv) (st : Interval) => st.lo < st.hi) body BSStepSafe w e (L + 1)
        iv₀ s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ 2 * (L + 1) ∧
      (Memory.spec 0).clientState s p = s ∧
      iv₀.lo ≤ res.lo ∧ res.lo ≤ iv₀.hi ∧
      (∀ r, iv₀.lo ≤ r → r < res.lo → P r) ∧
      (∀ r, res.lo ≤ r → r < iv₀.hi → ¬P r) := by
  set body := if isUpper then bsUpperBody else bsLowerBody
  have hbody_st : ∀ iv t, (Memory.spec 0).clientState t (body (e, iv)) = t := fun iv t => by
    cases isUpper
    · exact bsLowerBody_state e iv t
    · exact bsUpperBody_state e iv t
  let I : Interval → Memory.State → Prop := fun iv t =>
    t = s ∧ iv₀.lo ≤ iv.lo ∧ iv.lo ≤ iv.hi ∧ iv.hi ≤ iv₀.hi ∧
    (∀ r, iv₀.lo ≤ r → r < iv.lo → P r) ∧
    (∀ r, iv.hi ≤ r → r < iv₀.hi → ¬P r)
  have hstep_all : ∀ iv t, I iv t → iv.lo < iv.hi →
      BSStepSafe w (e, iv) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (body (e, iv))) ∧
      memoryCost (body (e, iv)) t ≤ 2 ∧
      I ((Memory.spec 0).clientResult t (body (e, iv)))
        ((Memory.spec 0).clientState t (body (e, iv))) ∧
      bsRank ((Memory.spec 0).clientResult t (body (e, iv)))
        ((Memory.spec 0).clientState t (body (e, iv))) < bsRank iv t := by
    intro iv t hI hlt
    obtain ⟨ht, hlo0, hlohi, hhi0, hleft, hright⟩ := hI
    subst t
    set mid := iv.lo + (iv.hi - iv.lo) / 2
    have hmid_lo : iv.lo ≤ mid := by omega
    have hmid_hi : mid < iv.hi := by omega
    have hmid_n : mid < e.n := by omega
    have hpos_lt : s.mem (e.bSA + mid) < e.n := hsa_lt mid hmid_n
    have hpos_lt' : s.mem (e.bSA + (iv.lo + (iv.hi - iv.lo) / 2)) < e.n := hsa_lt mid hmid_n
    have hsafe : BSStepSafe w (e, iv) s := by
      dsimp only [BSStepSafe]
      exact ⟨hlt, hfit2, hfit_fr.of_le (by omega), hfit_fr.of_le (by omega),
        hfit_nd.of_le (by omega), fun _ => hfit_fr.of_le (by omega)⟩
    have hvh : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (body (e, iv))) := by
      cases isUpper
      · unfold body; simp only [Bool.false_eq_true, ↓reduceIte]; unfold bsLowerBody; dsimp only
        exact validHistory_read_bind (by omega) (validHistory_ite
          (fun _ => validHistory_read_bind (by omega) (validHistory_ite
            (fun _ => validHistory_pure w _ _) (fun _ => validHistory_pure w _ _)))
          (fun _ => validHistory_pure w _ _))
      · unfold body; simp only [↓reduceIte]; unfold bsUpperBody; dsimp only
        exact validHistory_read_bind (by omega) (validHistory_ite
          (fun _ => validHistory_read_bind (by omega) (validHistory_ite
            (fun _ => validHistory_pure w _ _) (fun _ => validHistory_pure w _ _)))
          (fun _ => validHistory_pure w _ _))
    have hmc : memoryCost (body (e, iv)) s ≤ 2 := by
      cases isUpper
      · unfold body bsLowerBody; dsimp only
        refine memoryCost_read_bind_le (k := 1) fun _ _ =>
          memoryCost_ite_le
            (memoryCost_read_bind_le (k := 0) fun _ _ =>
              memoryCost_ite_le (memoryCost_pure _ _).le (memoryCost_pure _ _).le)
            (by rw [memoryCost_pure]; omega)
      · unfold body bsUpperBody; dsimp only
        refine memoryCost_read_bind_le (k := 1) fun _ _ =>
          memoryCost_ite_le
            (memoryCost_read_bind_le (k := 0) fun _ _ =>
              memoryCost_ite_le (memoryCost_pure _ _).le (memoryCost_pure _ _).le)
            (by rw [memoryCost_pure]; omega)
    have hPmid := hP_def mid (by omega) (by omega)
    have hgo_right : P mid →
        (Memory.spec 0).clientResult s (body (e, iv)) = ⟨mid + 1, iv.hi⟩ := by
      intro hPm
      rw [hPmid] at hPm
      cases isUpper
      · unfold body bsLowerBody; simp only [Bool.false_eq_true, ↓reduceIte] at hPm; dsimp only
        change (Memory.spec 0).clientResult s
          (if s.mem (e.bSA + mid) + e.d < e.n then
            Memory.read (e.tBase + (s.mem (e.bSA + mid) + e.d)) >>= fun c =>
              if c < e.ch then pure (Interval.mk (mid + 1) iv.hi)
              else pure (Interval.mk iv.lo mid)
          else pure (Interval.mk (mid + 1) iv.hi)) = _
        by_cases h1 : s.mem (e.bSA + mid) + e.d < e.n
        · rw [ite_eq_left h1] at hPm ⊢
          change (Memory.spec 0).clientResult s
            (if s.mem (e.tBase + (s.mem (e.bSA + mid) + e.d)) < e.ch then
              pure (Interval.mk (mid + 1) iv.hi) else pure (Interval.mk iv.lo mid)) = _
          rw [ite_eq_left hPm]; rfl
        · rw [ite_eq_right h1]; rfl
      · unfold body bsUpperBody; simp only [↓reduceIte] at hPm; dsimp only
        change (Memory.spec 0).clientResult s
          (if s.mem (e.bSA + mid) + e.d < e.n then
            Memory.read (e.tBase + (s.mem (e.bSA + mid) + e.d)) >>= fun c =>
              if c ≤ e.ch then pure (Interval.mk (mid + 1) iv.hi)
              else pure (Interval.mk iv.lo mid)
          else pure (Interval.mk (mid + 1) iv.hi)) = _
        by_cases h1 : s.mem (e.bSA + mid) + e.d < e.n
        · rw [ite_eq_left h1] at hPm ⊢
          change (Memory.spec 0).clientResult s
            (if s.mem (e.tBase + (s.mem (e.bSA + mid) + e.d)) ≤ e.ch then
              pure (Interval.mk (mid + 1) iv.hi) else pure (Interval.mk iv.lo mid)) = _
          rw [ite_eq_left hPm]; rfl
        · rw [ite_eq_right h1]; rfl
    have hgo_left : ¬P mid →
        (Memory.spec 0).clientResult s (body (e, iv)) = ⟨iv.lo, mid⟩ := by
      intro hPm
      rw [hPmid] at hPm
      have h1 : s.mem (e.bSA + mid) + e.d < e.n := by
        by_contra h; rw [ite_eq_right h] at hPm; exact hPm trivial
      rw [ite_eq_left h1] at hPm
      cases isUpper
      · unfold body bsLowerBody; simp only [Bool.false_eq_true, ↓reduceIte] at hPm; dsimp only
        change (Memory.spec 0).clientResult s
          (if s.mem (e.bSA + mid) + e.d < e.n then
            Memory.read (e.tBase + (s.mem (e.bSA + mid) + e.d)) >>= fun c =>
              if c < e.ch then pure (Interval.mk (mid + 1) iv.hi)
              else pure (Interval.mk iv.lo mid)
          else pure (Interval.mk (mid + 1) iv.hi)) = _
        rw [ite_eq_left h1]
        change (Memory.spec 0).clientResult s
          (if s.mem (e.tBase + (s.mem (e.bSA + mid) + e.d)) < e.ch then
            pure (Interval.mk (mid + 1) iv.hi) else pure (Interval.mk iv.lo mid)) = _
        rw [ite_eq_right hPm]; rfl
      · unfold body bsUpperBody; simp only [↓reduceIte] at hPm; dsimp only
        change (Memory.spec 0).clientResult s
          (if s.mem (e.bSA + mid) + e.d < e.n then
            Memory.read (e.tBase + (s.mem (e.bSA + mid) + e.d)) >>= fun c =>
              if c ≤ e.ch then pure (Interval.mk (mid + 1) iv.hi)
              else pure (Interval.mk iv.lo mid)
          else pure (Interval.mk (mid + 1) iv.hi)) = _
        rw [ite_eq_left h1]
        change (Memory.spec 0).clientResult s
          (if s.mem (e.tBase + (s.mem (e.bSA + mid) + e.d)) ≤ e.ch then
            pure (Interval.mk (mid + 1) iv.hi) else pure (Interval.mk iv.lo mid)) = _
        rw [ite_eq_right hPm]; rfl
    refine ⟨hsafe, hvh, hmc, ?_, ?_⟩
    · rw [hbody_st]
      by_cases hPm : P mid
      · rw [hgo_right hPm]; dsimp only [I]
        refine ⟨rfl, by omega, by omega, hhi0, fun r hr1 hr2 => ?_, hright⟩
        exact hP_mono r mid hr1 (by omega) (by omega) hPm
      · rw [hgo_left hPm]; dsimp only [I]
        refine ⟨rfl, hlo0, by omega, by omega, hleft, fun r hr1 hr2 hPr => ?_⟩
        exact hPm (hP_mono mid r (by omega) (by omega) hr2 hPr)
    · rw [hbody_st]
      unfold bsRank
      rw [ite_eq_left hlt]
      by_cases hPm : P mid
      · rw [hgo_right hPm]; dsimp only
        by_cases h1 : mid + 1 < iv.hi
        · rw [ite_eq_left h1]
          have := bsRank_lt_half (a := iv.hi - iv.lo) (b := iv.hi - (mid + 1))
            (by omega) (by omega)
          rwa [ite_eq_left (by omega)] at this
        · rw [ite_eq_right h1]; omega
      · rw [hgo_left hPm]; dsimp only
        by_cases h1 : iv.lo < mid
        · rw [ite_eq_left h1]
          have := bsRank_lt_half (a := iv.hi - iv.lo) (b := mid - iv.lo)
            (by omega) (by omega)
          rwa [ite_eq_left (by omega)] at this
        · rw [ite_eq_right h1]; omega
  have hinit : I iv₀ s := ⟨rfl, le_rfl, hiv.1, le_rfl, fun _ h1 h2 => by omega,
    fun _ h1 h2 => by omega⟩
  have hvh_all : ∀ k iv t, I iv t →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (boundedWhile (fun _ st => st.lo < st.hi) body e k iv)) := by
    intro k; induction k with
    | zero => intro _ _ _; exact validHistory_pure w _ _
    | succ k ih =>
      intro iv t hI
      unfold boundedWhile
      exact validHistory_ite
        (fun hg => let h := hstep_all iv t hI hg; validHistory_bind_step h.2.1 (ih _ _ h.2.2.2.1))
        (fun _ => validHistory_pure w _ _)
  have hmc_all : ∀ k iv t, I iv t →
      memoryCost (boundedWhile (fun _ st => st.lo < st.hi) body e k iv) t ≤ 2 * k := by
    intro k; induction k with
    | zero => intro _ _ _; simp [boundedWhile]
    | succ k ih =>
      intro iv t hI
      unfold boundedWhile
      by_cases hg : iv.lo < iv.hi
      · rw [ite_eq_left hg, memoryCost_bind']
        obtain ⟨_, _, hmc1, hI', _⟩ := hstep_all iv t hI hg
        have h2 := ih _ _ hI'
        omega
      · rw [ite_eq_right hg, memoryCost_pure]; omega
  have hsafe := whileSafe_of_measure (fun _ st => st.lo < st.hi) body BSStepSafe w e I bsRank
    (fun iv _ _ h0 hlt => by unfold bsRank at h0; rw [ite_eq_left hlt] at h0; omega)
    (fun iv t hI hg _ => let h := hstep_all iv t hI hg; ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩)
    hinit (bsRank_le s hspan) (hvh_all (L + 1) iv₀ s hinit)
  have hst := clientState_boundedWhile_eq_of (fun _ st => st.lo < st.hi) body e
    (fun iv t _ => hbody_st iv t) (L + 1) iv₀ s
  have hfin := boundedWhile_invariant_of (fun _ st => st.lo < st.hi) body e I
    (fun iv t hI hg => (hstep_all iv t hI hg).2.2.2.1) (L + 1) iv₀ s hinit
  have hstop := boundedWhile_stops (fun _ st => st.lo < st.hi) body BSStepSafe w e
    hsafe (hvh_all (L + 1) iv₀ s hinit)
  obtain ⟨_, hlo0, hlohi, hhi0, hleft, hright⟩ := hfin
  have heq_lohi : ((Memory.spec 0).clientResult s
      (boundedWhile (fun _ st => st.lo < st.hi) body e (L + 1) iv₀)).lo =
      ((Memory.spec 0).clientResult s
      (boundedWhile (fun _ st => st.lo < st.hi) body e (L + 1) iv₀)).hi := by
    omega
  exact ⟨hsafe, hvh_all (L + 1) iv₀ s hinit, hmc_all (L + 1) iv₀ s hinit, hst,
    hlo0, le_trans hlohi hhi0, hleft, fun r hr1 hr2 => hright r (heq_lohi ▸ hr1) hr2⟩

private theorem drop_char_mono {T sa : List ℕ} (hsa : IsSuffixArray T sa) {p : List ℕ}
    {r₁ r₂ : ℕ} (hr12 : r₁ ≤ r₂) (hr₂ : r₂ < sa.length)
    (hp₁ : p <+: T.drop sa[r₁]) (hp₂ : p <+: T.drop sa[r₂]) :
    (∀ (h2 : sa[r₂] + p.length < T.length) (h1 : sa[r₁] + p.length < T.length),
      T[sa[r₁] + p.length]'h1 ≤ T[sa[r₂] + p.length]'h2) ∧
    (sa[r₂] + p.length ≥ T.length → sa[r₁] + p.length ≥ T.length) := by
  rcases eq_or_lt_of_le hr12 with rfl | hlt
  · exact ⟨fun _ _ => le_rfl, id⟩
  · have hdrop : T.drop sa[r₁] < T.drop sa[r₂] := hsa.drop_lt_drop hlt hr₂
    obtain ⟨t₁, ht₁⟩ := hp₁
    obtain ⟨t₂, ht₂⟩ := hp₂
    rw [← ht₁, ← ht₂] at hdrop
    have htlt : t₁ < t₂ := by
      clear ht₁ ht₂
      induction p with
      | nil => simpa using hdrop
      | cons x xs ih =>
        cases hdrop with
        | cons h => exact ih h
        | rel h => exact absurd h (lt_irrefl x)
    have hlen1 : (T.drop sa[r₁]).length = p.length + t₁.length := by
      rw [← ht₁, List.length_append]
    have hlen2 : (T.drop sa[r₂]).length = p.length + t₂.length := by
      rw [← ht₂, List.length_append]
    simp only [List.length_drop] at hlen1 hlen2
    constructor
    · intro h2 h1
      cases ht1' : t₁ with
      | nil => simp [ht1'] at hlen1; omega
      | cons c₁ cs₁ =>
        cases ht2' : t₂ with
        | nil => simp [ht2'] at hlen2; omega
        | cons c₂ cs₂ =>
          rw [ht1', ht2'] at htlt
          have hc : c₁ ≤ c₂ := by
            cases htlt with
            | rel h => exact le_of_lt h
            | cons _ => exact le_rfl
          have heq1 : T[sa[r₁] + p.length] = c₁ := by
            have hget := congrArg (fun l => l[p.length]?) ht₁
            rw [List.getElem?_append_right le_rfl, Nat.sub_self, ht1', List.getElem?_cons_zero,
              List.getElem?_drop, List.getElem?_eq_getElem h1] at hget
            exact (Option.some.inj hget).symm
          have heq2 : T[sa[r₂] + p.length] = c₂ := by
            have hget := congrArg (fun l => l[p.length]?) ht₂
            rw [List.getElem?_append_right le_rfl, Nat.sub_self, ht2', List.getElem?_cons_zero,
              List.getElem?_drop, List.getElem?_eq_getElem h2] at hget
            exact (Option.some.inj hget).symm
          rw [heq1, heq2]; exact hc
    · intro h2
      have ht2_nil : t₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [ht2_nil] at htlt
      cases htlt

/-- **Suffix-array range refinement specification (`O(log n)` memory ops, read-only):**
if `iv` is the exact suffix-array interval of a length-`e.d` pattern `p`, then
`refineSARangeProg ((e, iv), L)` returns the exact suffix-array interval of `p ++ [e.ch]`
without modifying memory, in at most `4 * (L + 1)` memory operations. -/
theorem refineSARangeProg_spec {w : ℕ} (e : RefineEnv) (iv : Interval) (L : ℕ)
    (s : Memory.State) (p : List ℕ)
    (hSA : e.bSA + e.n ≤ s.frontier) (hT : e.tBase + e.n ≤ s.frontier)
    (hsa : IsSuffixArray (memSlice s.mem e.tBase e.n) (memSlice s.mem e.bSA e.n))
    (hp_len : p.length = e.d)
    (hiv : iv.lo ≤ iv.hi ∧ iv.hi ≤ e.n)
    (hiv_spec : ∀ r < e.n, p <+: (memSlice s.mem e.tBase e.n).drop (s.mem (e.bSA + r)) ↔
      iv.lo ≤ r ∧ r < iv.hi)
    (hspan : iv.hi - iv.lo ≤ 2 ^ L)
    (hfit_fr : Fits w s.frontier) (hfit_nd : Fits w (e.n + e.d)) (hfit2 : Fits w 2) :
    let res := (Memory.spec 0).clientResult s (refineSARangeProg ((e, iv), L))
    RefineSafe w ((e, iv), L) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (refineSARangeProg ((e, iv), L))) ∧
      memoryCost (refineSARangeProg ((e, iv), L)) s ≤ 4 * (L + 1) ∧
      (Memory.spec 0).clientState s (refineSARangeProg ((e, iv), L)) = s ∧
      res.lo ≤ res.hi ∧ res.hi ≤ e.n ∧
      (∀ r < e.n, (p ++ [e.ch]) <+: (memSlice s.mem e.tBase e.n).drop (s.mem (e.bSA + r)) ↔
        res.lo ≤ r ∧ r < res.hi) := by
  set T := memSlice s.mem e.tBase e.n
  set sa := memSlice s.mem e.bSA e.n
  have hTlen : T.length = e.n := length_memSlice _ _ _
  have hsalen : sa.length = e.n := length_memSlice _ _ _
  have hsa_lt : ∀ r < e.n, s.mem (e.bSA + r) < e.n := fun r hr => by
    have hlt := hsa.getElem_lt (r := r) (by omega)
    simpa [sa, T] using hlt
  let PL : ℕ → Prop := fun r =>
    if s.mem (e.bSA + r) + e.d < e.n then s.mem (e.tBase + (s.mem (e.bSA + r) + e.d)) < e.ch
    else True
  let PU : ℕ → Prop := fun r =>
    if s.mem (e.bSA + r) + e.d < e.n then s.mem (e.tBase + (s.mem (e.bSA + r) + e.d)) ≤ e.ch
    else True
  have hmono_char : ∀ r₁ r₂, iv.lo ≤ r₁ → r₁ ≤ r₂ → r₂ < iv.hi →
      (s.mem (e.bSA + r₂) + e.d < e.n → s.mem (e.bSA + r₁) + e.d < e.n →
        s.mem (e.tBase + (s.mem (e.bSA + r₁) + e.d)) ≤
          s.mem (e.tBase + (s.mem (e.bSA + r₂) + e.d))) ∧
      (s.mem (e.bSA + r₂) + e.d ≥ e.n → s.mem (e.bSA + r₁) + e.d ≥ e.n) := by
    intro r₁ r₂ h1 h12 h2
    have hp₁ : p <+: T.drop (sa[r₁]'(by omega)) := by
      simpa [sa] using (hiv_spec r₁ (by omega)).mpr ⟨h1, by omega⟩
    have hp₂ : p <+: T.drop (sa[r₂]'(by omega)) := by
      simpa [sa] using (hiv_spec r₂ (by omega)).mpr ⟨by omega, h2⟩
    obtain ⟨hc, hge⟩ := drop_char_mono hsa h12 (by omega) hp₁ hp₂
    simp only [sa, getElem_memSlice, hp_len, hTlen] at hc hge
    refine ⟨fun hb ha => ?_, hge⟩
    have h1 := hc hb ha
    simpa [T, getElem_memSlice] using h1
  have hPL_mono : ∀ r₁ r₂,
      iv.lo ≤ r₁ → r₁ ≤ r₂ → r₂ < iv.hi → PL r₂ → PL r₁ := by
    intro r₁ r₂ h1 h12 h2 hP2
    obtain ⟨hc, hge⟩ := hmono_char r₁ r₂ h1 h12 h2
    dsimp only [PL] at hP2 ⊢
    by_cases h_r2 : s.mem (e.bSA + r₂) + e.d < e.n
    · rw [ite_eq_left h_r2] at hP2
      by_cases h_r1 : s.mem (e.bSA + r₁) + e.d < e.n
      · rw [ite_eq_left h_r1]; exact lt_of_le_of_lt (hc h_r2 h_r1) hP2
      · rw [ite_eq_right h_r1]; trivial
    · have := hge (by omega); rw [ite_eq_right (by omega)]; trivial
  obtain ⟨hsafe1, hv1, hmc1, hst1, hlo1, hhi1, hleft1, hright1⟩ :=
    bsSearch_spec false e iv L s PL hPL_mono (fun _ _ _ => by simp [PL])
      hiv hspan hSA hT hsa_lt hfit_fr hfit_nd hfit2
  simp only [Bool.false_eq_true, ↓reduceIte] at hsafe1 hv1 hmc1 hst1 hlo1 hhi1 hleft1 hright1
  set r1 := (Memory.spec 0).clientResult s
    (boundedWhile (fun _ st => st.lo < st.hi) bsLowerBody e (L + 1) iv)
  have hPU_mono : ∀ r₁ r₂,
      r1.lo ≤ r₁ → r₁ ≤ r₂ → r₂ < iv.hi → PU r₂ → PU r₁ := by
    intro r₁ r₂ h1 h12 h2 hP2
    obtain ⟨hc, hge⟩ := hmono_char r₁ r₂ (by omega) h12 h2
    dsimp only [PU] at hP2 ⊢
    by_cases h_r2 : s.mem (e.bSA + r₂) + e.d < e.n
    · rw [ite_eq_left h_r2] at hP2
      by_cases h_r1 : s.mem (e.bSA + r₁) + e.d < e.n
      · rw [ite_eq_left h_r1]; exact le_trans (hc h_r2 h_r1) hP2
      · rw [ite_eq_right h_r1]; trivial
    · have := hge (by omega); rw [ite_eq_right (by omega)]; trivial
  obtain ⟨hsafe2, hv2, hmc2, hst2, hlo2, hhi2, hleft2, hright2⟩ :=
    bsSearch_spec true e ⟨r1.lo, iv.hi⟩ L s PU hPU_mono (fun _ _ _ => by simp [PU])
      ⟨hhi1, hiv.2⟩ (by dsimp only; omega) hSA hT hsa_lt hfit_fr hfit_nd hfit2
  simp only [↓reduceIte] at hsafe2 hv2 hmc2 hst2 hlo2 hhi2 hleft2 hright2
  set r2 := (Memory.spec 0).clientResult s
    (boundedWhile (fun _ st => st.lo < st.hi) bsUpperBody e (L + 1) ⟨r1.lo, iv.hi⟩)
  have hres_eq : (Memory.spec 0).clientResult s (refineSARangeProg ((e, iv), L)) =
      ⟨r1.lo, r2.lo⟩ := by
    unfold refineSARangeProg; dsimp only
    rw [clientResult_bind, hst1, clientResult_bind, clientResult_pure]
  have hst_eq : (Memory.spec 0).clientState s (refineSARangeProg ((e, iv), L)) = s := by
    unfold refineSARangeProg; dsimp only
    rw [clientState_bind, hst1, clientState_bind, hst2, clientState_pure]
  have hvh : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (refineSARangeProg ((e, iv), L))) := by
    unfold refineSARangeProg; dsimp only
    refine validHistory_bind_step hv1 ?_
    rw [hst1]
    refine validHistory_bind_step hv2 ?_
    rw [hst2]
    exact validHistory_pure w _ _
  have hmc : memoryCost (refineSARangeProg ((e, iv), L)) s ≤ 4 * (L + 1) := by
    unfold refineSARangeProg; dsimp only
    rw [memoryCost_bind', hst1, memoryCost_bind', hst2, memoryCost_pure]
    change memoryCost (boundedWhile _ bsLowerBody e (L + 1) iv) s +
      (memoryCost (boundedWhile _ bsUpperBody e (L + 1) ⟨r1.lo, iv.hi⟩) s + 0) ≤ _
    omega
  refine ⟨⟨hsafe1, hsafe2⟩, hvh, hmc, hst_eq, ?_, ?_, fun r hr => ?_⟩
  · rw [hres_eq]; exact hlo2
  · rw [hres_eq]; dsimp only; omega
  · rw [hres_eq]; dsimp only
    constructor
    · intro hpre
      have hp : p <+: T.drop (s.mem (e.bSA + r)) :=
        (List.prefix_append p [e.ch]).trans hpre
      obtain ⟨hlo_r, hhi_r⟩ := (hiv_spec r hr).mp hp
      obtain ⟨tail, htail⟩ := hpre
      have hlen_drop : (T.drop (s.mem (e.bSA + r))).length = e.d + 1 + tail.length := by
        rw [← htail, List.length_append, List.length_append, hp_len]; simp
      simp only [List.length_drop, hTlen] at hlen_drop
      have hsd : s.mem (e.bSA + r) + e.d < e.n := by omega
      have hch_eq : s.mem (e.tBase + (s.mem (e.bSA + r) + e.d)) = e.ch := by
        have hget := congrArg (fun l => l[e.d]?) htail
        rw [List.append_assoc, List.getElem?_append_right (by omega), hp_len, Nat.sub_self,
          List.cons_append, List.getElem?_cons_zero, List.getElem?_drop,
          List.getElem?_eq_getElem (by omega : s.mem (e.bSA + r) + e.d < T.length)] at hget
        have hinj := (Option.some.inj hget).symm
        simpa [T, getElem_memSlice] using hinj
      constructor
      · by_contra hlt
        have hPl := hleft1 r hlo_r (by omega)
        dsimp only [PL] at hPl; rw [ite_eq_left hsd, hch_eq] at hPl; omega
      · by_contra hge
        have hPu := hright2 r (by omega) hhi_r
        dsimp only [PU] at hPu; rw [ite_eq_left hsd, hch_eq] at hPu; omega
    · rintro ⟨hr1, hr2⟩
      have hp : p <+: T.drop (s.mem (e.bSA + r)) := (hiv_spec r hr).mpr ⟨by omega, by omega⟩
      have hnotPL : ¬PL r := hright1 r hr1 (by omega)
      have hPU : PU r := hleft2 r hr1 hr2
      dsimp only [PL] at hnotPL
      dsimp only [PU] at hPU
      have hsd : s.mem (e.bSA + r) + e.d < e.n := by
        by_contra h; rw [ite_eq_right h] at hnotPL; exact hnotPL trivial
      rw [ite_eq_left hsd] at hnotPL hPU
      have hch : s.mem (e.tBase + (s.mem (e.bSA + r) + e.d)) = e.ch := by omega
      obtain ⟨tail, htail⟩ := hp
      cases tail with
      | nil =>
        have hlen := congrArg List.length htail
        simp only [List.append_nil, List.length_drop, hTlen, hp_len] at hlen; omega
      | cons c cs =>
        have hc : c = e.ch := by
          have hget := congrArg (fun l => l[e.d]?) htail
          rw [List.getElem?_append_right (by omega), hp_len, Nat.sub_self,
            List.getElem?_cons_zero, List.getElem?_drop,
            List.getElem?_eq_getElem (by omega : s.mem (e.bSA + r) + e.d < T.length)] at hget
          have hinj := Option.some.inj hget
          simpa [T, getElem_memSlice, hch] using hinj
        exact ⟨cs, by rw [List.append_assoc, List.singleton_append, ← hc, htail]⟩

/-- When `p = (T.drop i).take d`, `i + d < T.length`, and `ch = T[i + d]`, the interval returned by
`refineSARangeProg` agrees identically with `Cslib.Algorithms.Lean.SuffixArray.search` on
`(T.drop i).take (d + 1)`. -/
theorem refineSARange_eq_search {T sa : List ℕ} (hsa : IsSuffixArray T sa)
    {i d : ℕ} (hid : i + d < T.length) {lo hi : ℕ}
    (hle : lo ≤ hi) (hhi : hi ≤ T.length)
    (hspec : ∀ r (hr : r < T.length),
      (T.drop i).take (d + 1) <+: T.drop (sa[r]'(by rw [hsa.length_eq]; exact hr)) ↔
        lo ≤ r ∧ r < hi) :
    lo = (search T sa ((T.drop i).take (d + 1))).1 ∧
      hi = (search T sa ((T.drop i).take (d + 1))).2 := by
  set q := (T.drop i).take (d + 1)
  obtain ⟨hs1, hs2, hsearch⟩ := search_spec hsa q
  have hsalen := hsa.length_eq
  obtain ⟨r₀, hr₀, hr₀_eq⟩ := hsa.exists_getElem_eq (by omega : i < T.length)
  have hpre0 : q <+: T.drop (sa[r₀]'hr₀) := by rw [hr₀_eq]; exact List.take_prefix _ _
  have hr0_1 : lo ≤ r₀ ∧ r₀ < hi := (hspec r₀ (by omega)).mp hpre0
  have hr0_2 : (search T sa q).1 ≤ r₀ ∧ r₀ < (search T sa q).2 :=
    (hsearch r₀ hr₀).mp hpre0
  constructor
  · apply le_antisymm
    · by_contra hgt
      have h1 : (search T sa q).1 < T.length := by omega
      have hpre := (hsearch (search T sa q).1 (by omega)).mpr ⟨le_rfl, by omega⟩
      have := (hspec (search T sa q).1 h1).mp hpre; omega
    · by_contra hgt
      have h1 : lo < T.length := by omega
      have hpre := (hspec lo h1).mpr ⟨le_rfl, by omega⟩
      have := (hsearch lo (by omega)).mp hpre; omega
  · apply le_antisymm
    · by_contra hgt
      have h1 : (search T sa q).2 < T.length := by omega
      have hpre := (hspec (search T sa q).2 h1).mpr ⟨by omega, by omega⟩
      have := (hsearch (search T sa q).2 (by omega)).mp hpre; omega
    · by_contra hgt
      have h1 : hi < T.length := by omega
      have hpre := (hsearch hi (by omega)).mpr ⟨by omega, by omega⟩
      have := (hspec hi h1).mp hpre; omega

end Papers.arxiv_2403_09893
