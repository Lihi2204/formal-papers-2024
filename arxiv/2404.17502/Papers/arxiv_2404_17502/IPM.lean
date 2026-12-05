module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Panagiotis
   Charalampopoulos, Tatiana Starikovskaya, "Internal Pattern Matching in Small Space and
   Applications", arXiv:2404.17502, https://arxiv.org/abs/2404.17502, DOI:
   https://doi.org/10.4230/LIPIcs.CPM.2024.26. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2404_17502.ExtendedIPM
public import Papers.arxiv_2404_17502.ExtendedIPMBase
public import Papers.arxiv_2404_17502.PartitionSet
public import Papers.arxiv_2404_17502.Strings

import CslibFrontier.Algorithms.Lean.KMP.Search
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full Internal Pattern Matching (IPM) — Corollary 1.1

Formalizes **Corollary 1.1** from Sections 1 and 3 (lines 163–167, 445–455) of
Gabriel Bathie, Panagiotis Charalampopoulos, and Tatiana Starikovskaya, *Internal Pattern Matching
in Small Space and Applications* (`arXiv:2404.17502`, CPM 2024):

* **Binary search over a decision-with-witness oracle**: `binSearchMinOcc`, `binSearchMaxOcc`, and
  `ipmFromDecision`, computing the exact `ArithProg` of all occurrences of `P` in `T` (`|T| < 2|P|`)
  in at most `3 * Nat.log 2 (t' - t) + 4` calls to the decision oracle.
* **Small-pattern exact scan**: `ipmSmallPattern` using `Cslib.Algorithms.Lean.KMP.kmpMatchesList`
  for `|P| ≤ max τ 20` (linear `O(τ)` time on `|T| < 2 * max τ 20`).
* **Full IPM query (`ipmQuery`, `ipmQuery_spec`)**: combines `ipmSmallPattern` and
  `ipmFromDecision` instantiated with `extendedIPMQuery` (**Theorem 3.7**).
* **Corollary 1.1 complexity composition (`cor_ipm_complexity`)**: exact space `O(n / τ)` anchors
  (via `exists_tauPartitioningSet`) and query-time `O(τ + log n · (log log n)^3)` reduction.
-/

public section

namespace Papers.arxiv_2404_17502

universe u

section BinarySearchOracle

/-- A decision-with-witness oracle `dec lo hi` for a predicate `Occ : ℕ → Prop` on `[lo, hi]`
returns `some w` with `lo ≤ w ≤ hi` and `Occ w` whenever such a position exists, and `none`
otherwise. -/
@[expose] def IsRangeWitnessOracle (Occ : ℕ → Prop) (lo₀ hi₀ : ℕ)
    (dec : ℕ → ℕ → Option ℕ) : Prop :=
  ∀ lo hi, lo₀ ≤ lo → lo ≤ hi → hi ≤ hi₀ →
    (∀ w, dec lo hi = some w → lo ≤ w ∧ w ≤ hi ∧ Occ w) ∧
    (dec lo hi = none → ∀ j, lo ≤ j → j ≤ hi → ¬ Occ j)

/-- Binary search for the rightmost position `j ∈ [lo, hi]` satisfying `Occ`, assuming `Occ lo`.
Returns `(jMax, calls)` with `calls ≤ Nat.log 2 (hi - lo) + 1`. -/
@[expose] def binSearchMaxOcc (dec : ℕ → ℕ → Option ℕ) (lo hi : ℕ) : ℕ × ℕ :=
  if lo < hi then
    let mid := (lo + hi + 1) / 2
    match dec mid hi with
    | some w =>
      if mid ≤ w ∧ w ≤ hi then
        let r := binSearchMaxOcc dec w hi
        (r.1, r.2 + 1)
      else (lo, 1)
    | none =>
      let r := binSearchMaxOcc dec lo (mid - 1)
      (r.1, r.2 + 1)
  else (lo, 0)
termination_by hi - lo
decreasing_by
  all_goals omega

/-- Binary search for the leftmost position `j ∈ [lo, hi]` satisfying `Occ`, assuming `Occ hi`.
Returns `(jMin, calls)` with `calls ≤ Nat.log 2 (hi - lo) + 1`. -/
@[expose] def binSearchMinOcc (dec : ℕ → ℕ → Option ℕ) (lo hi : ℕ) : ℕ × ℕ :=
  if lo < hi then
    let mid := (lo + hi) / 2
    match dec lo mid with
    | some w =>
      if lo ≤ w ∧ w ≤ mid then
        let r := binSearchMinOcc dec lo w
        (r.1, r.2 + 1)
      else (hi, 1)
    | none =>
      let r := binSearchMinOcc dec (mid + 1) hi
      (r.1, r.2 + 1)
  else (hi, 0)
termination_by hi - lo
decreasing_by
  all_goals omega

private lemma log2_step_le {d d' : ℕ} (hd : 1 ≤ d) (hd' : d' ≤ d / 2) :
    (if d' = 0 then 0 else Nat.log 2 d' + 1) + 1 ≤ Nat.log 2 d + 1 := by
  split_ifs with h0
  · omega
  · have hpos : 0 < d' := Nat.pos_of_ne_zero h0
    have h2 : 2 ≤ d := by omega
    have hlog_mono : Nat.log 2 d' ≤ Nat.log 2 (d / 2) := Nat.log_mono_right hd'
    have hlog_div : Nat.log 2 (d / 2) + 1 = Nat.log 2 d := by
      have := Nat.log_of_one_lt_of_le (b := 2) (n := d) (by omega) h2
      omega
    omega

theorem binSearchMaxOcc_spec {Occ : ℕ → Prop} {lo₀ hi₀ : ℕ} {dec : ℕ → ℕ → Option ℕ}
    (hdec : IsRangeWitnessOracle Occ lo₀ hi₀ dec) :
    ∀ lo hi, lo₀ ≤ lo → lo ≤ hi → hi ≤ hi₀ → Occ lo →
      let r := binSearchMaxOcc dec lo hi
      lo ≤ r.1 ∧ r.1 ≤ hi ∧ Occ r.1 ∧
      (∀ k, r.1 < k → k ≤ hi → ¬ Occ k) ∧
      r.2 ≤ if lo < hi then Nat.log 2 (hi - lo) + 1 else 0 := by
  intro lo hi
  induction hspan : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    intro hlo₀ hlohi hhi₀ hOcclo
    unfold binSearchMaxOcc
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte, ← hspan]
      set mid := (lo + hi + 1) / 2
      have hmid_lo : lo < mid := by omega
      have hmid_hi : mid ≤ hi := by omega
      have hsp := hdec mid hi (by omega) hmid_hi hhi₀
      cases hq : dec mid hi with
      | some w =>
        dsimp only
        obtain ⟨hw1, hw2, hwOcc⟩ := hsp.1 w hq
        rw [ite_eq_left (And.intro hw1 hw2)]
        have hsub : hi - w < d := by omega
        obtain ⟨hr1, hr2, hrOcc, hrmax, hrcalls⟩ :=
          ih (hi - w) hsub w hi rfl (by omega) hw2 hhi₀ hwOcc
        refine ⟨by omega, hr2, hrOcc, hrmax, ?_⟩
        have hbound := log2_step_le (d := hi - lo) (d' := hi - w) (by omega) (by omega)
        by_cases hwh : w < hi
        · rw [ite_eq_left hwh] at hrcalls
          rw [ite_eq_right (by omega : hi - w ≠ 0)] at hbound
          omega
        · rw [ite_eq_right hwh] at hrcalls
          rw [ite_eq_left (by omega : hi - w = 0)] at hbound
          omega
      | none =>
        dsimp only
        have hnone := hsp.2 hq
        have hsub : mid - 1 - lo < d := by omega
        obtain ⟨hr1, hr2, hrOcc, hrmax, hrcalls⟩ :=
          ih (mid - 1 - lo) hsub lo (mid - 1) rfl hlo₀ (by omega) (by omega) hOcclo
        refine ⟨hr1, by omega, hrOcc, fun k hk1 hk2 => ?_, ?_⟩
        · by_cases hkm : mid ≤ k
          · exact hnone k hkm hk2
          · exact hrmax k hk1 (by omega)
        · have hbound := log2_step_le (d := hi - lo) (d' := mid - 1 - lo) (by omega) (by omega)
          by_cases hlm : lo < mid - 1
          · rw [ite_eq_left hlm] at hrcalls
            rw [ite_eq_right (by omega : mid - 1 - lo ≠ 0)] at hbound
            omega
          · rw [ite_eq_right hlm] at hrcalls
            rw [ite_eq_left (by omega : mid - 1 - lo = 0)] at hbound
            omega
    · simp only [hlt, ↓reduceIte]
      exact ⟨le_rfl, hlohi, hOcclo, fun k hk1 hk2 => by omega, le_rfl⟩

theorem binSearchMinOcc_spec {Occ : ℕ → Prop} {lo₀ hi₀ : ℕ} {dec : ℕ → ℕ → Option ℕ}
    (hdec : IsRangeWitnessOracle Occ lo₀ hi₀ dec) :
    ∀ lo hi, lo₀ ≤ lo → lo ≤ hi → hi ≤ hi₀ → Occ hi →
      let r := binSearchMinOcc dec lo hi
      lo ≤ r.1 ∧ r.1 ≤ hi ∧ Occ r.1 ∧
      (∀ k, lo ≤ k → k < r.1 → ¬ Occ k) ∧
      r.2 ≤ if lo < hi then Nat.log 2 (hi - lo) + 1 else 0 := by
  intro lo hi
  induction hspan : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    intro hlo₀ hlohi hhi₀ hOcchi
    unfold binSearchMinOcc
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte, ← hspan]
      set mid := (lo + hi) / 2
      have hmid_lo : lo ≤ mid := by omega
      have hmid_hi : mid < hi := by omega
      have hsp := hdec lo mid hlo₀ hmid_lo (by omega)
      cases hq : dec lo mid with
      | some w =>
        dsimp only
        obtain ⟨hw1, hw2, hwOcc⟩ := hsp.1 w hq
        rw [ite_eq_left (And.intro hw1 hw2)]
        have hsub : w - lo < d := by omega
        obtain ⟨hr1, hr2, hrOcc, hrmin, hrcalls⟩ :=
          ih (w - lo) hsub lo w rfl hlo₀ hw1 (by omega) hwOcc
        refine ⟨hr1, by omega, hrOcc, hrmin, ?_⟩
        have hbound := log2_step_le (d := hi - lo) (d' := w - lo) (by omega) (by omega)
        by_cases hlw : lo < w
        · rw [ite_eq_left hlw] at hrcalls
          rw [ite_eq_right (by omega : w - lo ≠ 0)] at hbound
          omega
        · rw [ite_eq_right hlw] at hrcalls
          rw [ite_eq_left (by omega : w - lo = 0)] at hbound
          omega
      | none =>
        dsimp only
        have hnone := hsp.2 hq
        have hsub : hi - (mid + 1) < d := by omega
        obtain ⟨hr1, hr2, hrOcc, hrmin, hrcalls⟩ :=
          ih (hi - (mid + 1)) hsub (mid + 1) hi rfl (by omega) (by omega) hhi₀ hOcchi
        refine ⟨by omega, hr2, hrOcc, fun k hk1 hk2 => ?_, ?_⟩
        · by_cases hkm : k ≤ mid
          · exact hnone k hk1 hkm
          · exact hrmin k (by omega) hk2
        · have hbound := log2_step_le (d := hi - lo) (d' := hi - (mid + 1)) (by omega) (by omega)
          by_cases hmh : mid + 1 < hi
          · rw [ite_eq_left hmh] at hrcalls
            rw [ite_eq_right (by omega : hi - (mid + 1) ≠ 0)] at hbound
            omega
          · rw [ite_eq_right hmh] at hrcalls
            rw [ite_eq_left (by omega : hi - (mid + 1) = 0)] at hbound
            omega
    · simp only [hlt, ↓reduceIte]
      exact ⟨hlohi, le_rfl, hOcchi, fun k hk1 hk2 => by omega, le_rfl⟩

/-- **Corollary 1.1 binary-search reduction (`main.tex` lines 450–455)**:
given a range decision-with-witness oracle `dec` on `[lo₀, hi₀]`, computes the arithmetic
progression of all positions in `[lo₀, hi₀]` satisfying `Occ` (assuming they form a single
arithmetic progression), together with the exact number of oracle calls made (`≤ 3 log₂ n + 4`). -/
@[expose] def ipmFromDecision (dec : ℕ → ℕ → Option ℕ) (lo₀ hi₀ : ℕ) : ArithProg × ℕ :=
  if lo₀ ≤ hi₀ then
    match dec lo₀ hi₀ with
    | none => (ArithProg.empty, 1)
    | some x =>
      if lo₀ ≤ x ∧ x ≤ hi₀ then
        let rMin := binSearchMinOcc dec lo₀ x
        let rMax := binSearchMaxOcc dec x hi₀
        if rMin.1 < rMax.1 then
          let rSec := binSearchMinOcc dec (rMin.1 + 1) rMax.1
          let d := rSec.1 - rMin.1
          let cnt := if d = 0 then 1 else (rMax.1 - rMin.1) / d + 1
          (⟨rMin.1, d, cnt⟩, 1 + rMin.2 + rMax.2 + rSec.2)
        else
          (ArithProg.singleton rMin.1 1, 1 + rMin.2 + rMax.2)
      else (ArithProg.empty, 1)
  else (ArithProg.empty, 0)

/-- Correctness and `O(log n)` query bound of `ipmFromDecision`: whenever the true set of
positions in `[lo₀, hi₀]` satisfying `Occ` is representable as some `ArithProg`,
`ipmFromDecision` recovers an exact `ArithProg` for `Occ` in at most
`3 * Nat.log 2 (hi₀ - lo₀) + 4` oracle queries. -/
theorem ipmFromDecision_spec {Occ : ℕ → Prop} {lo₀ hi₀ : ℕ} {dec : ℕ → ℕ → Option ℕ}
    (hdec : IsRangeWitnessOracle Occ lo₀ hi₀ dec)
    (hap : ∃ ap : ArithProg, ∀ j, ap.mem j ↔ lo₀ ≤ j ∧ j ≤ hi₀ ∧ Occ j) :
    let res := ipmFromDecision dec lo₀ hi₀
    (∀ j, res.1.mem j ↔ lo₀ ≤ j ∧ j ≤ hi₀ ∧ Occ j) ∧
    res.2 ≤ 3 * Nat.log 2 (hi₀ - lo₀) + 4 := by
  obtain ⟨ap, hap_spec⟩ := hap
  dsimp only [ipmFromDecision]
  by_cases hle : lo₀ ≤ hi₀
  · rw [ite_eq_left hle]
    have htop := hdec lo₀ hi₀ le_rfl hle le_rfl
    cases hq : dec lo₀ hi₀ with
    | none =>
      refine ⟨fun j => ?_, by dsimp only; omega⟩
      simp only [ArithProg.mem_empty, false_iff, not_and]
      intro hj1 hj2
      exact htop.2 hq j hj1 hj2
    | some x =>
      dsimp only
      obtain ⟨hx1, hx2, hxOcc⟩ := htop.1 x hq
      rw [ite_eq_left (And.intro hx1 hx2)]
      obtain ⟨hmin1, hmin2, hminOcc, hmin_none, hmin_c⟩ :=
        binSearchMinOcc_spec hdec lo₀ x le_rfl hx1 hx2 hxOcc
      obtain ⟨hmax1, hmax2, hmaxOcc, hmax_none, hmax_c⟩ :=
        binSearchMaxOcc_spec hdec x hi₀ hx1 hx2 le_rfl hxOcc
      have hmin_le : ∀ j, lo₀ ≤ j → j ≤ hi₀ → Occ j →
          (binSearchMinOcc dec lo₀ x).1 ≤ j := by
        intro j hj1 hj2 hjOcc
        by_contra hlt
        exact hmin_none j hj1 (by omega) hjOcc
      have hmax_ge : ∀ j, lo₀ ≤ j → j ≤ hi₀ → Occ j →
          j ≤ (binSearchMaxOcc dec x hi₀).1 := by
        intro j hj1 hj2 hjOcc
        by_contra hgt
        exact hmax_none j (by omega) hj2 hjOcc
      by_cases hlt : (binSearchMinOcc dec lo₀ x).1 < (binSearchMaxOcc dec x hi₀).1
      · rw [ite_eq_left hlt]
        obtain ⟨hsec1, hsec2, hsecOcc, hsec_none, hsec_c⟩ :=
          binSearchMinOcc_spec hdec ((binSearchMinOcc dec lo₀ x).1 + 1)
            (binSearchMaxOcc dec x hi₀).1 (by omega) (by omega) hmax2 hmaxOcc
        set jMin := (binSearchMinOcc dec lo₀ x).1
        set jMax := (binSearchMaxOcc dec x hi₀).1
        set jSec := (binSearchMinOcc dec (jMin + 1) jMax).1
        have hd_pos : 0 < jSec - jMin := by omega
        -- Relate jMin, jSec, jMax directly to ap.start, ap.step, ap.count!
        have hstep_pos : 0 < ap.step := by
          obtain ⟨k1, _, hk1⟩ := (hap_spec jMin).mpr ⟨hmin1, by omega, hminOcc⟩
          obtain ⟨k2, _, hk2⟩ := (hap_spec jMax).mpr ⟨by omega, hmax2, hmaxOcc⟩
          by_contra h0
          have hs0 : ap.step = 0 := by omega
          rw [hs0, Nat.mul_zero, Nat.add_zero] at hk1 hk2
          omega
        have hcnt_ge2 : 2 ≤ ap.count := by
          obtain ⟨k1, hk1_lt, hk1⟩ := (hap_spec jMin).mpr ⟨hmin1, by omega, hminOcc⟩
          obtain ⟨k2, hk2_lt, hk2⟩ := (hap_spec jMax).mpr ⟨by omega, hmax2, hmaxOcc⟩
          have hne : k1 ≠ k2 := fun h => by rw [h] at hk1; omega
          omega
        have hstart_eq : jMin = ap.start := by
          have hmem0 := (hap_spec ap.start).mp ⟨0, by omega, by simp⟩
          obtain ⟨k, _, hk⟩ := (hap_spec jMin).mpr ⟨hmin1, by omega, hminOcc⟩
          have h1 := hmin_le ap.start hmem0.1 hmem0.2.1 hmem0.2.2
          omega
        have hsec_eq : jSec = ap.start + ap.step := by
          have hmem1 := (hap_spec (ap.start + ap.step)).mp ⟨1, by omega, by simp⟩
          obtain ⟨k, _, hk⟩ := (hap_spec jSec).mpr ⟨by omega, by omega, hsecOcc⟩
          have hk_pos : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with rfl | hpos
            · simp at hk; omega
            · omega
          have hge : ap.start + ap.step ≤ jSec := by
            have : 1 * ap.step ≤ k * ap.step := Nat.mul_le_mul_right _ hk_pos
            omega
          have hle1 : jSec ≤ ap.start + ap.step := by
            by_contra hgt
            exact hsec_none (ap.start + ap.step) (by omega) (by omega) hmem1.2.2
          omega
        have hmax_eq : jMax = ap.start + (ap.count - 1) * ap.step := by
          have hmem_last := (hap_spec (ap.start + (ap.count - 1) * ap.step)).mp
            ⟨ap.count - 1, by omega, rfl⟩
          obtain ⟨k, hk_lt, hk⟩ := (hap_spec jMax).mpr ⟨by omega, hmax2, hmaxOcc⟩
          have hk_le : k ≤ ap.count - 1 := by omega
          have hmul_le : k * ap.step ≤ (ap.count - 1) * ap.step :=
            Nat.mul_le_mul_right _ hk_le
          have hge_last := hmax_ge _ hmem_last.1 hmem_last.2.1 hmem_last.2.2
          omega
        have hd_eq : jSec - jMin = ap.step := by omega
        have hcnt_eq : (if jSec - jMin = 0 then 1 else (jMax - jMin) / (jSec - jMin) + 1) =
            ap.count := by
          rw [ite_eq_right (by omega), hd_eq]
          have hsub : jMax - jMin = (ap.count - 1) * ap.step := by omega
          rw [hsub, Nat.mul_div_cancel _ hstep_pos]
          omega
        refine ⟨fun j => ?_, ?_⟩
        · rw [← hap_spec j, ArithProg.mem_iff, ArithProg.mem_iff]
          dsimp only
          rw [hcnt_eq, hd_eq, hstart_eq]
        · have hc1 : (binSearchMinOcc dec lo₀ x).2 ≤ Nat.log 2 (hi₀ - lo₀) + 1 := by
            have := Nat.log_mono_right (b := 2) (show x - lo₀ ≤ hi₀ - lo₀ by omega)
            split_ifs at hmin_c <;> omega
          have hc2 : (binSearchMaxOcc dec x hi₀).2 ≤ Nat.log 2 (hi₀ - lo₀) + 1 := by
            have := Nat.log_mono_right (b := 2) (show hi₀ - x ≤ hi₀ - lo₀ by omega)
            split_ifs at hmax_c <;> omega
          have hc3 : (binSearchMinOcc dec (jMin + 1) jMax).2 ≤ Nat.log 2 (hi₀ - lo₀) + 1 := by
            have := Nat.log_mono_right (b := 2) (show jMax - (jMin + 1) ≤ hi₀ - lo₀ by omega)
            split_ifs at hsec_c <;> omega
          omega
      · rw [ite_eq_right hlt]
        have heq_mm : (binSearchMinOcc dec lo₀ x).1 = (binSearchMaxOcc dec x hi₀).1 := by omega
        refine ⟨fun j => ?_, ?_⟩
        · rw [ArithProg.mem_singleton_iff]
          constructor
          · rintro rfl
            exact ⟨hmin1, by omega, hminOcc⟩
          · rintro ⟨hj1, hj2, hjOcc⟩
            have h1 := hmin_le j hj1 hj2 hjOcc
            have h2 := hmax_ge j hj1 hj2 hjOcc
            omega
        · have hc1 : (binSearchMinOcc dec lo₀ x).2 ≤ Nat.log 2 (hi₀ - lo₀) + 1 := by
            have := Nat.log_mono_right (b := 2) (show x - lo₀ ≤ hi₀ - lo₀ by omega)
            split_ifs at hmin_c <;> omega
          have hc2 : (binSearchMaxOcc dec x hi₀).2 ≤ Nat.log 2 (hi₀ - lo₀) + 1 := by
            have := Nat.log_mono_right (b := 2) (show hi₀ - x ≤ hi₀ - lo₀ by omega)
            split_ifs at hmax_c <;> omega
          omega
  · rw [ite_eq_right hle]
    refine ⟨fun j => ?_, by dsimp only; omega⟩
    simp only [ArithProg.mem_empty, false_iff, not_and]
    intro hj1 hj2; omega

end BinarySearchOracle

section FullIPM

variable {α : Type u}

/-- Small-pattern exact IPM via `Cslib.Algorithms.Lean.KMP.kmpMatchesList` (`main.tex` line 447):
for `|P| ≤ max τ 20` and `|T| < 2 * |P|`, scans `T = S[t .. t')` in `O(|T|) = O(τ)` time and
packs all occurrences (starting positions in `S`) into an `ArithProg`. -/
@[expose] def ipmSmallPattern [DecidableEq α] (S : List α) (p p' t t' : ℕ) : ArithProg :=
  let P := slice S p p'
  let T := slice S t t'
  let occs := (Cslib.Algorithms.Lean.KMP.kmpMatchesList P T).map (t + ·)
  if hne : occs ≠ [] then
    let mn := occs.foldl min (occs.head hne)
    let mx := occs.foldl max (occs.head hne)
    if mn < mx then
      let gt := occs.filter (mn < ·)
      if hgt : gt ≠ [] then
        let sec := gt.foldl min (gt.head hgt)
        let d := sec - mn
        if d = 0 then ArithProg.singleton mn 1
        else ⟨mn, d, (mx - mn) / d + 1⟩
      else ArithProg.singleton mn 1
    else ArithProg.singleton mn 1
  else ArithProg.empty

private lemma foldl_min_spec {l : List ℕ} {a : ℕ} :
    (∀ x ∈ l, l.foldl min a ≤ x) ∧ l.foldl min a ≤ a ∧
    (l.foldl min a = a ∨ l.foldl min a ∈ l) := by
  induction l generalizing a with
  | nil => exact ⟨fun _ h => absurd h (List.not_mem_nil), le_rfl, Or.inl rfl⟩
  | cons b tl ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (a := min a b)
    refine ⟨fun x hx => ?_, le_trans h2 (min_le_left a b), ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxtl
      · exact le_trans h2 (min_le_right a x)
      · exact h1 x hxtl
    · rcases h3 with h3 | h3
      · rcases le_total a b with hab | hba
        · exact Or.inl (h3.trans (min_eq_left hab))
        · right; rw [h3, min_eq_right hba]; exact List.mem_cons_self
      · right; exact List.mem_cons_of_mem b h3

private lemma foldl_max_spec {l : List ℕ} {a : ℕ} :
    (∀ x ∈ l, x ≤ l.foldl max a) ∧ a ≤ l.foldl max a ∧
    (l.foldl max a = a ∨ l.foldl max a ∈ l) := by
  induction l generalizing a with
  | nil => exact ⟨fun _ h => absurd h (List.not_mem_nil), le_rfl, Or.inl rfl⟩
  | cons b tl ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (a := max a b)
    refine ⟨fun x hx => ?_, le_trans (le_max_left a b) h2, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxtl
      · exact le_trans (le_max_right a x) h2
      · exact h1 x hxtl
    · rcases h3 with h3 | h3
      · rcases le_total a b with hab | hba
        · right; rw [h3, max_eq_right hab]; exact List.mem_cons_self
        · exact Or.inl (h3.trans (max_eq_left hba))
      · right; exact List.mem_cons_of_mem b h3

private theorem occursAt_in_slice_iff {S P : List α} {t t' j : ℕ} (ht : t ≤ t')
    (ht' : t' ≤ S.length) :
    (t ≤ j ∧ j + P.length ≤ t' ∧ OccursAt P S j) ↔
      (t ≤ j ∧ OccursAt P (slice S t t') (j - t)) := by
  constructor
  · rintro ⟨hj1, hj2, _, hslice⟩
    refine ⟨hj1, by rw [slice_length S ht']; omega, ?_⟩
    rw [slice_slice S (by omega)]
    have e1 : t + (j - t) = j := by omega
    have e2 : t + (j - t + P.length) = j + P.length := by omega
    rw [e1, e2, hslice]
  · rintro ⟨hj1, hlen, hslice⟩
    rw [slice_length S ht'] at hlen
    rw [slice_slice S (by omega)] at hslice
    have e1 : t + (j - t) = j := by omega
    have e2 : t + (j - t + P.length) = j + P.length := by omega
    rw [e1, e2] at hslice
    exact ⟨hj1, by omega, by omega, hslice⟩

/-- Helper turning any arithmetic progression on `slice S t t'` into an arithmetic progression of
starting positions inside `[t, t']` in `S`. -/
theorem exists_arithProg_in_range {S : List α} {p p' t t' : ℕ}
    (hp_lt : p < p') (hp' : p' ≤ S.length) (ht : t ≤ t') (ht' : t' ≤ S.length)
    (hshort : t' - t < 2 * (p' - p)) :
    ∃ ap : ArithProg, ∀ j, ap.mem j ↔
      t ≤ j ∧ j + (p' - p) ≤ t' ∧ OccursAt (slice S p p') S j := by
  classical
  have hP_ne : slice S p p' ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [slice_length S hp', List.length_nil] at this; have := hp_lt; omega
  have hT_short : (slice S t t').length < 2 * (slice S p p').length := by
    rw [slice_length S ht', slice_length S hp']; exact hshort
  obtain ⟨ap, hap, _⟩ := occurrences_arithProg_of_lt_two_mul hP_ne hT_short
  refine ⟨⟨t + ap.start, ap.step, ap.count⟩, fun j => ?_⟩
  have hlenP : (slice S p p').length = p' - p := slice_length S hp'
  rw [← hlenP, occursAt_in_slice_iff ht ht', ArithProg.mem_iff]
  dsimp only
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨by omega, ?_⟩
    rw [← hap]
    exact ⟨k, hk, by omega⟩
  · rintro ⟨hj1, hjocc⟩
    obtain ⟨k, hk, heq⟩ := (hap (j - t)).mpr hjocc
    exact ⟨k, hk, by omega⟩

theorem ipmSmallPattern_spec [DecidableEq α] {S : List α} {p p' t t' : ℕ}
    (hp_lt : p < p') (hp' : p' ≤ S.length) (ht : t ≤ t') (ht' : t' ≤ S.length)
    (hshort : t' - t < 2 * (p' - p)) :
    ∀ j, (ipmSmallPattern S p p' t t').mem j ↔
      t ≤ j ∧ j + (p' - p) ≤ t' ∧ OccursAt (slice S p p') S j := by
  have hlenP : (slice S p p').length = p' - p := slice_length S hp'
  obtain ⟨ap, hap⟩ := exists_arithProg_in_range hp_lt hp' ht ht' hshort
  let occs := (Cslib.Algorithms.Lean.KMP.kmpMatchesList (slice S p p') (slice S t t')).map (t + ·)
  have hoccs_mem : ∀ j, j ∈ occs ↔ t ≤ j ∧ j + (p' - p) ≤ t' ∧ OccursAt (slice S p p') S j := by
    intro j
    rw [← hlenP, occursAt_in_slice_iff ht ht']
    simp only [occs, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Nat.le_add_right _ _, by
        rw [Nat.add_sub_cancel_left]
        exact occursAt_iff_mem_kmpMatchesList.mpr hi⟩
    · rintro ⟨hj1, hjocc⟩
      exact ⟨j - t, occursAt_iff_mem_kmpMatchesList.mp hjocc, by omega⟩
  dsimp only [ipmSmallPattern]
  change ∀ j, (if hne : occs ≠ [] then _ else ArithProg.empty).mem j ↔ _
  by_cases hne : occs ≠ []
  · rw [dite_eq_left hne]
    set mn := occs.foldl min (occs.head hne)
    set mx := occs.foldl max (occs.head hne)
    have hhead_mem : occs.head hne ∈ occs := List.head_mem hne
    have hmn_le : ∀ x ∈ occs, mn ≤ x := foldl_min_spec.1
    have hmn_mem : mn ∈ occs := by
      rcases (foldl_min_spec (l := occs) (a := occs.head hne)).2.2 with heq | hmem
      · rw [show mn = occs.head hne from heq]; exact hhead_mem
      · exact hmem
    have hmx_ge : ∀ x ∈ occs, x ≤ mx := foldl_max_spec.1
    have hmx_mem : mx ∈ occs := by
      rcases (foldl_max_spec (l := occs) (a := occs.head hne)).2.2 with heq | hmem
      · rw [show mx = occs.head hne from heq]; exact hhead_mem
      · exact hmem
    by_cases hlt : mn < mx
    · rw [ite_eq_left hlt]
      set gt := occs.filter (mn < ·)
      have hgt_ne : gt ≠ [] := by
        intro hnil
        have hmem : mx ∈ gt := List.mem_filter.mpr ⟨hmx_mem, by simpa using hlt⟩
        rw [hnil] at hmem; exact List.not_mem_nil hmem
      rw [dite_eq_left hgt_ne]
      set sec := gt.foldl min (gt.head hgt_ne)
      have hsec_mem_gt : sec ∈ gt := by
        rcases (foldl_min_spec (l := gt) (a := gt.head hgt_ne)).2.2 with heq | hmem
        · rw [show sec = gt.head hgt_ne from heq]; exact List.head_mem hgt_ne
        · exact hmem
      have hsec_mem : sec ∈ occs := (List.mem_filter.mp hsec_mem_gt).1
      have hsec_gt : mn < sec := by simpa using (List.mem_filter.mp hsec_mem_gt).2
      have hsec_le : ∀ x ∈ occs, mn < x → sec ≤ x := fun x hx hmnx =>
        foldl_min_spec.1 x (List.mem_filter.mpr ⟨hx, by simpa using hmnx⟩)
      have hd_pos : 0 < sec - mn := by omega
      rw [ite_eq_right (by omega : sec - mn ≠ 0)]
      -- Match mn, sec - mn, (mx - mn)/(sec - mn) + 1 with ap.start, ap.step, ap.count!
      have hstep_pos : 0 < ap.step := by
        obtain ⟨k1, _, hk1⟩ := (hap mn).mpr ((hoccs_mem mn).mp hmn_mem)
        obtain ⟨k2, _, hk2⟩ := (hap mx).mpr ((hoccs_mem mx).mp hmx_mem)
        by_contra h0; have hs0 : ap.step = 0 := by omega
        rw [hs0, Nat.mul_zero, Nat.add_zero] at hk1 hk2; omega
      have hcnt_ge2 : 2 ≤ ap.count := by
        obtain ⟨k1, hk1_lt, hk1⟩ := (hap mn).mpr ((hoccs_mem mn).mp hmn_mem)
        obtain ⟨k2, hk2_lt, hk2⟩ := (hap mx).mpr ((hoccs_mem mx).mp hmx_mem)
        have : k1 ≠ k2 := fun h => by rw [h] at hk1; omega
        omega
      have hstart_eq : mn = ap.start := by
        have hmem0 : ap.start ∈ occs := (hoccs_mem _).mpr ((hap _).mp ⟨0, by omega, by simp⟩)
        obtain ⟨k, _, hk⟩ := (hap mn).mpr ((hoccs_mem mn).mp hmn_mem)
        have h1 := hmn_le ap.start hmem0
        omega
      have hsec_eq : sec = ap.start + ap.step := by
        have hmem1 : ap.start + ap.step ∈ occs :=
          (hoccs_mem _).mpr ((hap _).mp ⟨1, by omega, by simp⟩)
        obtain ⟨k, _, hk⟩ := (hap sec).mpr ((hoccs_mem sec).mp hsec_mem)
        have hk_pos : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · simp at hk; omega
          · omega
        have hge : ap.start + ap.step ≤ sec := by
          have : 1 * ap.step ≤ k * ap.step := Nat.mul_le_mul_right _ hk_pos
          omega
        have hle1 := hsec_le (ap.start + ap.step) hmem1 (by omega)
        omega
      have hmx_eq : mx = ap.start + (ap.count - 1) * ap.step := by
        have hmem_last : ap.start + (ap.count - 1) * ap.step ∈ occs :=
          (hoccs_mem _).mpr ((hap _).mp ⟨ap.count - 1, by omega, rfl⟩)
        obtain ⟨k, hk_lt, hk⟩ := (hap mx).mpr ((hoccs_mem mx).mp hmx_mem)
        have hmul : k * ap.step ≤ (ap.count - 1) * ap.step :=
          Nat.mul_le_mul_right _ (by omega)
        have hge_last := hmx_ge _ hmem_last
        omega
      have hd_eq : sec - mn = ap.step := by omega
      have hcnt_eq : (mx - mn) / (sec - mn) + 1 = ap.count := by
        rw [hd_eq, show mx - mn = (ap.count - 1) * ap.step by omega,
          Nat.mul_div_cancel _ hstep_pos]
        omega
      intro j
      rw [← hap j, ArithProg.mem_iff, ArithProg.mem_iff]
      dsimp only
      rw [hcnt_eq, hd_eq, hstart_eq]
    · rw [ite_eq_right hlt]
      have hmn_eq_mx : mn = mx := le_antisymm (hmx_ge mn hmn_mem) (by omega)
      intro j
      rw [ArithProg.mem_singleton_iff, ← hoccs_mem j]
      constructor
      · rintro rfl; exact hmn_mem
      · intro hj; have h1 := hmn_le j hj; have h2 := hmx_ge j hj; omega
  · rw [dite_eq_right hne]
    push Not at hne
    intro j
    rw [← hoccs_mem j, hne]
    simp

/-- **Corollary 1.1 full IPM query algorithm (`main.tex` lines 446–455)**:
given string `S`, parameter `τ`, `ℓ = max τ 20`, and `τ' = ℓ / 5`-partitioning set `P_set` with
periodic avoidance:
* if `|P| ≤ ℓ`, runs `ipmSmallPattern` directly (`O(ℓ) = O(τ)` time, `0` Extended-IPM calls);
* if `|P| > ℓ`, runs `ipmFromDecision` with `extendedIPMQuery` (`≤ 3 * Nat.log 2 (t' - t) + 4`
  Extended-IPM calls, each using `≤ 2` anchored IPM queries). -/
noncomputable def ipmQuery [LinearOrder α] (S : List α) (τ : ℕ) (P_set : Finset ℕ)
    (p p' t t' : ℕ) : ArithProg × ℕ :=
  let ℓ := max τ 20
  let m := p' - p
  if m ≤ ℓ then
    (ipmSmallPattern S p p' t t', 0)
  else if t + m ≤ t' then
    let dec : ℕ → ℕ → Option ℕ := fun lo hi =>
      extendedIPMQuery S (ℓ / 5) P_set p p' lo (hi + m) none
    ipmFromDecision dec t (t' - m)
  else
    (ArithProg.empty, 0)

/-- **Corollary 1.1 (`\label{cor:ipm}`, unconditional soundness, completeness, and query count)**:
for `ℓ = max τ 20`, `τ' = ℓ / 5`, any `τ'`-partitioning set `P_set` with periodic avoidance, and
any valid IPM query `P = S[p .. p')`, `T = S[t .. t')` with `0 < |P|` and `|T| < 2 * |P|`,
`ipmQuery S τ P_set p p' t t'` returns `(ap, calls)` such that:
1. `ap.mem j ↔ t ≤ j ∧ j + (p' - p) ≤ t' ∧ OccursAt (slice S p p') S j`, and
2. `calls ≤ 3 * Nat.log 2 (t' - t) + 4` calls to `extendedIPMQuery` (and `0` calls when
   `p' - p ≤ max τ 20`). -/
theorem ipmQuery_spec [LinearOrder α] {S : List α} {τ : ℕ} {P_set : Finset ℕ}
    (hP : IsTauPartitioningSet S (max τ 20 / 5) P_set)
    (havoid : HasPeriodicAvoidance S (max τ 20 / 5) P_set)
    {p p' t t' : ℕ} (hp : p < p') (hp' : p' ≤ S.length) (ht : t ≤ t') (ht' : t' ≤ S.length)
    (hshort : t' - t < 2 * (p' - p)) :
    let res := ipmQuery S τ P_set p p' t t'
    (∀ j, res.1.mem j ↔ t ≤ j ∧ j + (p' - p) ≤ t' ∧ OccursAt (slice S p p') S j) ∧
    res.2 ≤ 3 * Nat.log 2 (t' - t) + 4 := by
  let ℓ := max τ 20
  let m := p' - p
  dsimp only [ipmQuery]
  by_cases hsmall : m ≤ ℓ
  · rw [ite_eq_left hsmall]
    exact ⟨ipmSmallPattern_spec hp hp' ht ht' hshort, by omega⟩
  · rw [ite_eq_right hsmall]
    by_cases hfit : t + m ≤ t'
    · rw [ite_eq_left hfit]
      let Occ : ℕ → Prop := fun j => OccursAt (slice S p p') S j
      let dec : ℕ → ℕ → Option ℕ := fun lo hi =>
        extendedIPMQuery S (ℓ / 5) P_set p p' lo (hi + m) none
      have hlong : 5 * (ℓ / 5) < (extendedPattern S p p' none).length := by
        rw [extendedPattern_length S hp' none]; simp; omega
      have hPeq : extendedPattern S p p' none = slice S p p' := extendedPattern_none S p p'
      have hdec : IsRangeWitnessOracle Occ t (t' - m) dec := by
        intro lo hi hlo hle hhi
        have hsp := extendedIPMQuery_spec hP havoid (le_of_lt hp) hp'
          (by omega : lo ≤ hi + m) (by omega : hi + m ≤ S.length) hlong
        rw [hPeq, slice_length S hp'] at hsp
        refine ⟨fun w hw => ?_, fun hnone j hj1 hj2 hjocc => ?_⟩
        · obtain ⟨h1, h2, h3⟩ := hsp.1 w hw
          exact ⟨h1, by omega, h3⟩
        · exact hsp.2 hnone j hj1 (by omega) hjocc
      have hap : ∃ ap : ArithProg, ∀ j, ap.mem j ↔ t ≤ j ∧ j ≤ t' - m ∧ Occ j := by
        obtain ⟨ap, hap⟩ := exists_arithProg_in_range hp hp' ht ht' hshort
        refine ⟨ap, fun j => ?_⟩
        rw [hap j]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, h3⟩
      obtain ⟨hmem, hcalls⟩ := ipmFromDecision_spec hdec hap
      refine ⟨fun j => ?_, ?_⟩
      · rw [hmem j]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, h3⟩
      · have hlog : Nat.log 2 (t' - m - t) ≤ Nat.log 2 (t' - t) :=
          Nat.log_mono_right (by omega)
        dsimp only [dec, m, ℓ] at hcalls hlog
        omega
    · rw [ite_eq_right hfit]
      refine ⟨fun j => ?_, by dsimp only; omega⟩
      simp only [ArithProg.mem_empty, false_iff, not_and]
      intro hj1 hj2; omega

private theorem ipmFromDecision_step_pos (dec : ℕ → ℕ → Option ℕ) (lo₀ hi₀ : ℕ)
    (h2 : 2 ≤ (ipmFromDecision dec lo₀ hi₀).1.count) :
    0 < (ipmFromDecision dec lo₀ hi₀).1.step := by
  dsimp only [ipmFromDecision] at h2 ⊢
  by_cases hle : lo₀ ≤ hi₀
  · rw [ite_eq_left hle] at h2 ⊢
    cases hq : dec lo₀ hi₀ with
    | none => rw [hq] at h2; simp at h2
    | some x =>
      rw [hq] at h2
      dsimp only at h2 ⊢
      split_ifs at h2 ⊢ with h1 h2' h3
      · dsimp only at h2; omega
      · dsimp only; omega
      · simp at h2
      · simp at h2
  · rw [ite_eq_right hle] at h2; simp at h2

private theorem ipmSmallPattern_step_pos [DecidableEq α] (S : List α) (p p' t t' : ℕ)
    (h2 : 2 ≤ (ipmSmallPattern S p p' t t').count) :
    0 < (ipmSmallPattern S p p' t t').step := by
  dsimp only [ipmSmallPattern] at h2 ⊢
  split_ifs at h2 ⊢ with hne hlt hgt hd0
  · simp at h2
  · dsimp only; omega
  · simp at h2
  · simp at h2
  · simp at h2

/-- Whenever `ipmQuery` returns an arithmetic progression with at least `2` elements, its step
is strictly positive. -/
theorem ipmQuery_step_pos [LinearOrder α] (S : List α) (τ : ℕ) (P_set : Finset ℕ)
    (p p' t t' : ℕ) (h2 : 2 ≤ (ipmQuery S τ P_set p p' t t').1.count) :
    0 < (ipmQuery S τ P_set p p' t t').1.step := by
  dsimp only [ipmQuery] at h2 ⊢
  split_ifs at h2 ⊢
  · exact ipmSmallPattern_step_pos S p p' t t' h2
  · exact ipmFromDecision_step_pos _ _ _ h2
  · simp at h2

/-- **Corollary 1.1 (`\label{cor:ipm}`, end-to-end existence and space/query trade-off)**:
for any string `S` of length `n` and any `τ` with `2 * (max τ 20 / 5) ≤ n`, there exists a
partitioning set `P_set` with `|extendedIPMAnchors S (max τ 20 / 5) P_set| ≤ 31 * n / τ' + 3`
(`O(n / τ)` extra space) supporting exact IPM queries for all `|T| < 2 * |P|` via at most
`3 * Nat.log 2 (t' - t) + 4` calls to `extendedIPMQuery` (or `O(τ)` direct scan when
`|P| ≤ max τ 20`). -/
theorem cor_ipm_complexity [LinearOrder α] (S : List α) {τ : ℕ}
    (h2τ : 2 * (max τ 20 / 5) ≤ S.length) :
    let τ' := max τ 20 / 5
    ∃ P_set : Finset ℕ,
      IsTauPartitioningSet S τ' P_set ∧
      HasPeriodicAvoidance S τ' P_set ∧
      (extendedIPMAnchors S τ' P_set).card ≤ 31 * S.length / τ' + 3 ∧
      (∀ p p' t t', p < p' → p' ≤ S.length → t ≤ t' → t' ≤ S.length →
        t' - t < 2 * (p' - p) →
        let res := ipmQuery S τ P_set p p' t t'
        (∀ j, res.1.mem j ↔ t ≤ j ∧ j + (p' - p) ≤ t' ∧ OccursAt (slice S p p') S j) ∧
        res.2 ≤ 3 * Nat.log 2 (t' - t) + 4) := by
  obtain ⟨P_set, hP, havoid, hcard, _⟩ := thm_long_ipm_complexity S (ℓ := max τ 20)
    (le_max_right τ 20) h2τ
  exact ⟨P_set, hP, havoid, hcard, fun p p' t t' hp hp' ht ht' hshort =>
    ipmQuery_spec hP havoid hp hp' ht ht' hshort⟩

end FullIPM

end Papers.arxiv_2404_17502
