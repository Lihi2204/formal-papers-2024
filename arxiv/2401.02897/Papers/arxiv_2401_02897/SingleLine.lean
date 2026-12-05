module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2401_02897.Defs
public import Papers.arxiv_2401_02897.Primitives
public import Papers.arxiv_2401_02897.IntervalPly
public import Papers.arxiv_2401_02897.Envelopes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Envelope Line-Intersection Queries and Single-Line One-Sided Outliers (Section 4)

This module proves `O(log n)` binary-search line-envelope intersection queries
(`lineAboveUpperEnvM`, `lineBelowLowerEnvM`) and formalizes Theorem 4.1
(`thm:single_outliers_line`, `main.tex:502-505`) of `arXiv:2401.02897`: computing a halfplane
containing all points of `B` and minimizing red outliers `k_R` in `O(n log n)` time.

## Main definitions

- `lineAboveUpperEnvM`: `O(log n)` binary-search computation of `{x | U(L)(x) ≤ r(x)}`.
- `singleLineRedOutliersM`: `O(n log n)` dual-envelope + 1D-ply algorithm for Section 4.

## Main results

- `lineAboveUpperEnvM_spec`, `lineAboveUpperEnvM_time_le`.
- `thm_single_outliers_line`: Theorem 4.1 (`main.tex:502-505`), optimal halfplane containing
  all of `B` with minimum red outliers in `O(n log n)` time.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

private noncomputable def breakGap (env : UpperEnv) (r : ℝ × ℝ) (m : ℕ) : ℝ :=
  if hm : m < env.breaks.size then
    if hl : m < env.lines.size then
      affEval r env.breaks[m] - affEval env.lines[m] env.breaks[m]
    else 0
  else 0

private lemma breakGap_eq {env : UpperEnv} (hv : env.Valid) (r : ℝ × ℝ) {m : ℕ}
    (hm : m < env.breaks.size) :
    breakGap env r m = affEval r env.breaks[m] - listMaxAff env.lines.toList env.breaks[m] := by
  have hl : m < env.lines.size := by have := hv.breaks_size; omega
  simp only [breakGap, hm, hl, ↓reduceDIte]
  have hmax : affEval env.lines[m] env.breaks[m] = listMaxAff env.lines.toList env.breaks[m] :=
    UpperEnv.active_max hv hl
      (fun hpos ↦ le_of_lt (hv.breaks_lt (m - 1) m (by omega) hm (by omega)))
      (fun _ ↦ le_rfl)
  rw [hmax]

/-- Monotonicity of `r(x) - U(x)` on any interval where `r.1` stays above (resp. below) all
active slopes. -/
private lemma gap_mono_left {env : UpperEnv} (hv : env.Valid) (r : ℝ × ℝ) {j : ℕ}
    (hj_pos : 0 < j)
    (hj_lt : ∀ i < j, ∀ (hi : i < env.lines.size), env.lines[i].1 < r.1)
    {x y : ℝ} (hxy : x < y)
    (hy : ∀ (h : j ≤ env.breaks.size), 0 < j →
      y ≤ env.breaks[j - 1]'(by omega)) :
    affEval r x - listMaxAff env.lines.toList x <
      affEval r y - listMaxAff env.lines.toList y := by
  obtain ⟨k', hk', hk'j, hky⟩ : ∃ (k' : ℕ) (hk' : k' < env.lines.size),
      k' < j ∧ affEval env.lines[k'] y = listMaxAff env.lines.toList y := by
    let idx := Cslib.Algorithms.Lean.lowerBound
      (fun m ↦ if hm : m < env.breaks.size then decProp (env.breaks[m] < y) else false)
      0 env.breaks.size
    have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < env.breaks.size →
        (if hm' : m' < env.breaks.size then decProp (env.breaks[m'] < y) else false) = true →
        (if hm : m < env.breaks.size then decProp (env.breaks[m] < y) else false) = true := by
      intro m m' _ hmm' hm' ht
      have hm : m < env.breaks.size := by omega
      simp only [hm', ↓reduceDIte, decProp_eq_true] at ht
      simp only [hm, ↓reduceDIte, decProp_eq_true]
      rcases eq_or_lt_of_le hmm' with rfl | hlt
      · exact ht
      · exact lt_trans (hv.breaks_lt m m' hm hm' hlt) ht
    have hspec := Cslib.Algorithms.Lean.lowerBound_spec
      (fun m ↦ if hm : m < env.breaks.size then decProp (env.breaks[m] < y) else false) hmono
    have hidx_le : idx ≤ env.breaks.size := by simpa [idx] using hspec.2.1
    have hidx_lt : idx < env.lines.size := by have := hv.breaks_size; omega
    have hidx_lt_j : idx < j := by
      by_cases hjm : j ≤ env.breaks.size
      · by_contra hge
        have hpos : 0 < j := by omega
        have hbr := hspec.2.2.1 (j - 1) (Nat.zero_le _) (by omega)
        have hjm1 : j - 1 < env.breaks.size := by omega
        simp only [hjm1, ↓reduceDIte, decProp_eq_true] at hbr
        have hy' := hy hjm hpos
        linarith
      · have := hv.breaks_size; omega
    refine ⟨idx, hidx_lt, hidx_lt_j, UpperEnv.active_max hv hidx_lt ?_ ?_⟩
    · intro hpos
      have hlt := hspec.2.2.1 (idx - 1) (Nat.zero_le _) (by omega)
      have hbr : idx - 1 < env.breaks.size := by have := hv.breaks_size; omega
      simp only [hbr, ↓reduceDIte, decProp_eq_true] at hlt
      exact le_of_lt hlt
    · intro hlt
      have hge := hspec.2.2.2 idx le_rfl hlt
      simp only [hlt, ↓reduceDIte, decProp_eq_false, not_lt] at hge
      exact hge
  have hle_x : affEval env.lines[k'] x ≤ listMaxAff env.lines.toList x :=
    le_listMaxAff (Array.getElem_mem_toList hk') x
  have hsl : env.lines[k'].1 < r.1 := hj_lt k' hk'j hk'
  rw [← hky]
  simp only [affEval_eq_mul_add] at hle_x ⊢
  nlinarith

private lemma gap_anti_right {env : UpperEnv} (hv : env.Valid) (r : ℝ × ℝ) {j : ℕ}
    (hj_le : j ≤ env.breaks.size)
    (hj_ge : ∀ i, j ≤ i → ∀ (hi : i < env.lines.size), r.1 ≤ env.lines[i].1)
    {x y : ℝ} (hxy : x ≤ y)
    (hx : 0 < j → ∀ (hbr : j - 1 < env.breaks.size), env.breaks[j - 1]'hbr ≤ x) :
    affEval r y - listMaxAff env.lines.toList y ≤
      affEval r x - listMaxAff env.lines.toList x := by
  -- Find active line `k` at `x` with `j ≤ k`.
  let idx := Cslib.Algorithms.Lean.lowerBound
    (fun m ↦ if hm : m < env.breaks.size then decProp (env.breaks[m] ≤ x) else false)
    0 env.breaks.size
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < env.breaks.size →
      (if hm' : m' < env.breaks.size then decProp (env.breaks[m'] ≤ x) else false) = true →
      (if hm : m < env.breaks.size then decProp (env.breaks[m] ≤ x) else false) = true := by
    intro m m' _ hmm' hm' ht
    have hm : m < env.breaks.size := by omega
    simp only [hm', ↓reduceDIte, decProp_eq_true] at ht
    simp only [hm, ↓reduceDIte, decProp_eq_true]
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact ht
    · exact le_trans (le_of_lt (hv.breaks_lt m m' hm hm' hlt)) ht
  have hspec := Cslib.Algorithms.Lean.lowerBound_spec
    (fun m ↦ if hm : m < env.breaks.size then decProp (env.breaks[m] ≤ x) else false) hmono
  have hidx_le : idx ≤ env.breaks.size := by simpa [idx] using hspec.2.1
  have hidx_lt : idx < env.lines.size := by have := hv.breaks_size; omega
  have hj_le_idx : j ≤ idx := by
    by_cases hpos : 0 < j
    · by_contra hlt
      have hbr : j - 1 < env.breaks.size := by omega
      have hge := hspec.2.2.2 (j - 1) (by omega) hbr
      simp only [hbr, ↓reduceDIte, decProp_eq_false, not_le] at hge
      have hx' := hx hpos hbr
      linarith
    · omega
  have hkx : affEval env.lines[idx] x = listMaxAff env.lines.toList x := by
    apply UpperEnv.active_max hv hidx_lt
    · intro hpos
      have hle := hspec.2.2.1 (idx - 1) (Nat.zero_le _) (by omega)
      have hbr : idx - 1 < env.breaks.size := by have := hv.breaks_size; omega
      simp only [hbr, ↓reduceDIte, decProp_eq_true] at hle
      exact hle
    · intro hlt
      have hgt := hspec.2.2.2 idx le_rfl hlt
      simp only [hlt, ↓reduceDIte, decProp_eq_false, not_le] at hgt
      exact le_of_lt hgt
  have hle_y : affEval env.lines[idx] y ≤ listMaxAff env.lines.toList y :=
    le_listMaxAff (Array.getElem_mem_toList hidx_lt) y
  have hsl : r.1 ≤ env.lines[idx].1 := hj_ge idx hj_le_idx hidx_lt
  rw [← hkx]
  simp only [affEval_eq_mul_add] at hle_y ⊢
  nlinarith

/-- Computes the exact interval `I_r = {x ∈ ℝ | U(x) ≤ r(x)}` for a query line `r` against a
valid upper envelope `env` in `O(log n)` time using at most 3 binary searches. -/
noncomputable def lineAboveUpperEnvM (env : UpperEnv) (r : ℝ × ℝ) : TimeM ℕ Interval1D := do
  let m := env.lines.size
  if hm : m = 0 then
    pure Interval1D.univ
  else
    let j ← binarySearchM
      (fun i ↦ if hi : i < m then decProp (env.lines[i].1 < r.1) else false) 0 m
    if hj0 : j = 0 then
      -- `r.1 ≤ lines[0].1`
      let l0 ← arrGetM env.lines 0 (by omega)
      if decProp (r.1 = l0.1) then
        if decProp (r.2 < l0.2) then
          pure Interval1D.empty
        else if hm1 : m = 1 then
          pure Interval1D.univ
        else
          -- `r` has slope `l0.1` and `r.2 ≥ l0.2`, so `g ≥ 0` on `(-∞, breaks[0]]`.
          let kR ← binarySearchM
            (fun i ↦ decProp (0 ≤ breakGap env r i)) 0 env.breaks.size
          if hk : kR < m then
            let lk ← arrGetM env.lines kR hk
            pure ⟨.negInf, .closedLe (affX r lk)⟩
          else
            pure Interval1D.univ
      else
        -- `r.1 < lines[0].1`: strictly decreasing everywhere
        let kR ← binarySearchM
          (fun i ↦ decProp (0 ≤ breakGap env r i)) 0 env.breaks.size
        if hk : kR < m then
          let lk ← arrGetM env.lines kR hk
          pure ⟨.negInf, .closedLe (affX r lk)⟩
        else
          pure Interval1D.univ
    else if hjm : j = m then
      -- `lines[m - 1].1 < r.1`: strictly increasing everywhere
      let kL ← binarySearchM
        (fun i ↦ decProp (breakGap env r i < 0)) 0 env.breaks.size
      if hk : kL < m then
        let lk ← arrGetM env.lines kL hk
        pure ⟨.closedGe (affX lk r), .posInf⟩
      else
        pure Interval1D.empty
    else
      -- `0 < j < m`: maximum of `g` is at `breaks[j - 1]`.
      tick1
      if decProp (breakGap env r (j - 1) < 0) then
        pure Interval1D.empty
      else
        let kL ← binarySearchM
          (fun i ↦ decProp (breakGap env r i < 0)) 0 (j - 1)
        let loBound ← if hkL : kL < m then do
            let lkL ← arrGetM env.lines kL hkL
            pure (LowerBound1D.closedGe (affX lkL r))
          else
            pure LowerBound1D.negInf
        if hj_lt : j < m then
          let lj ← arrGetM env.lines j hj_lt
          if decProp (r.1 = lj.1 ∧ j + 1 = m) then
            pure ⟨loBound, .posInf⟩
          else
            let kR ← binarySearchM
              (fun i ↦ decProp (0 ≤ breakGap env r i)) j env.breaks.size
            if hkR : kR < m then
              let lkR ← arrGetM env.lines kR hkR
              pure ⟨loBound, .closedLe (affX r lkR)⟩
            else
              pure ⟨loBound, .posInf⟩
        else
          pure ⟨loBound, .posInf⟩

/-- Helper for left root search on `0..hi`: when `g` is strictly increasing up to `hi` and
`0 ≤ g(breaks[hi])` (or `hi = breaks.size`), the binary search finds `kL` whose line `lines[kL]`
crosses `r` at the exact threshold where `0 ≤ g(x)`. -/
private lemma left_root_spec {env : UpperEnv} (hv : env.Valid) (r : ℝ × ℝ) {hi : ℕ}
    (hhi_le : hi ≤ env.breaks.size)
    (hslopes : ∀ i ≤ hi, ∀ (hl : i < env.lines.size), env.lines[i].1 < r.1)
    (hhi_nonneg : hi < env.breaks.size → 0 ≤ breakGap env r hi) :
    let kL := (binarySearchM (fun i ↦ decProp (breakGap env r i < 0)) 0 hi).ret
    ∃ (hkL : kL < env.lines.size),
      ∀ x, (∀ (h : hi < env.breaks.size), x ≤ env.breaks[hi]'h) →
        (listMaxAff env.lines.toList x ≤ affEval r x ↔ affX (env.lines[kL]'hkL) r ≤ x) := by
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < hi →
      decProp (breakGap env r m' < 0) = true → decProp (breakGap env r m < 0) = true := by
    intro m m' _ hmm' hm' ht
    simp only [decProp_eq_true] at ht ⊢
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact ht
    · have hm_br : m < env.breaks.size := by omega
      have hm'_br : m' < env.breaks.size := by omega
      rw [breakGap_eq hv r hm_br]
      rw [breakGap_eq hv r hm'_br] at ht
      have hgap := gap_mono_left hv r (j := hi + 1) (Nat.succ_pos _)
        (fun i hi' hl ↦ hslopes i (by omega) hl)
        (hv.breaks_lt m m' hm_br hm'_br hlt)
        (fun hle _ ↦ le_of_lt (hv.breaks_lt m' hi hm'_br (by omega) hm'))
      linarith
  have hspec := binarySearchM_spec (fun i ↦ decProp (breakGap env r i < 0)) hmono
  dsimp only at hspec ⊢
  set kL := (binarySearchM (fun i ↦ decProp (breakGap env r i < 0)) 0 hi).ret
  have hkL_le : kL ≤ hi := by simpa using hspec.2.1
  have hkL_lt : kL < env.lines.size := by have := hv.breaks_size; omega
  refine ⟨hkL_lt, fun x hx ↦ ?_⟩
  have hline_lt : env.lines[kL].1 < r.1 := hslopes kL hkL_le hkL_lt
  -- Determine whether `affX lines[kL] r` lies in segment `kL`!
  have hleft_neg : ∀ (hpos : 0 < kL),
      breakGap env r (kL - 1) < 0 := by
    intro hpos
    have h := hspec.2.2.1 (kL - 1) (Nat.zero_le _) (by omega)
    exact (decProp_eq_true _).mp h
  have hright_nonneg : ∀ (hbr : kL < env.breaks.size), kL ≤ hi → 0 ≤ breakGap env r kL := by
    intro hbr _
    rcases eq_or_lt_of_le hkL_le with heq | hlt
    · rw [heq] at hbr ⊢; exact hhi_nonneg hbr
    · have h := hspec.2.2.2 kL le_rfl hlt
      simp only [decProp_eq_false, not_lt] at h
      exact h
  -- Therefore `x₀ := affX lines[kL] r` satisfies `breaks[kL - 1] < x₀ ≤ breaks[kL]`,
  -- so `lines[kL]` is active at `x₀`, hence `g(x₀) = 0`!
  set x₀ := affX env.lines[kL] r
  have hx0_gt : ∀ (hpos : 0 < kL), env.breaks[kL - 1]'(by have := hv.breaks_size; omega) < x₀ := by
    intro hpos
    have hbr : kL - 1 < env.breaks.size := by have := hv.breaks_size; omega
    have hg := hleft_neg hpos
    rw [breakGap_eq hv r hbr] at hg
    have hact : affEval env.lines[kL] env.breaks[kL - 1] =
        listMaxAff env.lines.toList env.breaks[kL - 1] :=
      UpperEnv.active_max hv hkL_lt (fun _ ↦ le_rfl)
        (fun hbr' ↦ le_of_lt (hv.breaks_lt (kL - 1) kL hbr hbr' (by omega)))
    have hlt : affEval r env.breaks[kL - 1] < affEval env.lines[kL] env.breaks[kL - 1] := by
      linarith
    have hnot : ¬ (x₀ ≤ env.breaks[kL - 1]) := by
      intro h
      have := (affEval_le_iff_affX_le hline_lt env.breaks[kL - 1]).mpr h
      linarith
    exact lt_of_not_ge hnot
  have hx0_le : ∀ (hbr : kL < env.breaks.size), x₀ ≤ env.breaks[kL]'hbr := by
    intro hbr
    have hg := hright_nonneg hbr hkL_le
    rw [breakGap_eq hv r hbr] at hg
    have hactive : affEval env.lines[kL] env.breaks[kL] =
        listMaxAff env.lines.toList env.breaks[kL] :=
      UpperEnv.active_max hv hkL_lt
        (fun hpos ↦ le_of_lt (hv.breaks_lt (kL - 1) kL (by omega) hbr (by omega)))
        (fun _ ↦ le_rfl)
    rw [← affEval_le_iff_affX_le hline_lt env.breaks[kL]]
    linarith
  have hx0_gap : affEval r x₀ - listMaxAff env.lines.toList x₀ = 0 := by
    have hact : affEval env.lines[kL] x₀ = listMaxAff env.lines.toList x₀ :=
      UpperEnv.active_max hv hkL_lt (fun hpos ↦ le_of_lt (hx0_gt hpos)) hx0_le
    rw [← hact, affEval_affX_eq (ne_of_lt hline_lt), sub_self]
  have hx0_le_hi : ∀ (h : hi < env.breaks.size), x₀ ≤ env.breaks[hi]'h := by
    intro h
    rcases eq_or_lt_of_le hkL_le with heq | hlt
    · have hbr : kL < env.breaks.size := by omega
      simpa [heq] using hx0_le hbr
    · exact le_trans (hx0_le (by omega)) (le_of_lt (hv.breaks_lt kL hi (by omega) h hlt))
  constructor
  · intro hle
    by_contra hlt
    have hlt' : x < x₀ := lt_of_not_ge hlt
    have hgap := gap_mono_left hv r (j := hi + 1) (Nat.succ_pos _)
      (fun i hi' hl ↦ hslopes i (by omega) hl) hlt'
      (fun h1 _ ↦ hx0_le_hi (by omega))
    linarith
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have hgap := gap_mono_left hv r (j := hi + 1) (Nat.succ_pos _)
        (fun i hi' hl ↦ hslopes i (by omega) hl) hlt
        (fun h1 _ ↦ hx (by omega))
      linarith

/-- Helper for right root search on `lo..breaks.size`: when `r.1 ≤ lines[lo].1` and
`r.1 < lines[i].1` for all `i > lo`, `0 ≤ g(breaks[lo - 1])` if `lo > 0`, and
`r.1 = lines[0].1 → lines[0].2 ≤ r.2` if `lo = 0`, the binary search finds `kR` whose line
`lines[kR]` crosses `r` at the exact upper endpoint. -/
private lemma right_root_spec {env : UpperEnv} (hv : env.Valid) (r : ℝ × ℝ) {lo : ℕ}
    (hlo_le : lo ≤ env.breaks.size)
    (hslopes : ∀ i, lo ≤ i → ∀ (hl : i < env.lines.size),
      (i = lo → r.1 ≤ env.lines[i].1) ∧ (lo < i → r.1 < env.lines[i].1))
    (hlo_nonneg : 0 < lo → 0 ≤ breakGap env r (lo - 1))
    (h0_nonneg : lo = 0 → r.1 = (env.lines[0]'hv.nonempty).1 → (env.lines[0]'hv.nonempty).2 ≤ r.2)
    (hstrict_end : r.1 < (env.lines[env.breaks.size]'(by have := hv.breaks_size; omega)).1) :
    let kR := (binarySearchM (fun i ↦ decProp (0 ≤ breakGap env r i)) lo env.breaks.size).ret
    ∃ (hkR : kR < env.lines.size),
      ∀ x, (∀ (hpos : 0 < lo), env.breaks[lo - 1]'(by omega) ≤ x) →
        (listMaxAff env.lines.toList x ≤ affEval r x ↔ x ≤ affX r (env.lines[kR]'hkR)) := by
  have hmono : ∀ m m', lo ≤ m → m ≤ m' → m' < env.breaks.size →
      decProp (0 ≤ breakGap env r m') = true → decProp (0 ≤ breakGap env r m) = true := by
    intro m m' hlm hmm' hm' ht
    simp only [decProp_eq_true] at ht ⊢
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact ht
    · have hm_br : m < env.breaks.size := by omega
      rw [breakGap_eq hv r hm_br]
      rw [breakGap_eq hv r hm'] at ht
      have hgap := gap_anti_right hv r hlo_le
        (fun i hi hl ↦ by
          rcases eq_or_lt_of_le hi with heq | hgt
          · exact (hslopes i hi hl).1 heq.symm
          · exact le_of_lt ((hslopes i hi hl).2 hgt))
        (le_of_lt (hv.breaks_lt m m' hm_br hm' hlt))
        (fun hpos hbr ↦ le_of_lt (hv.breaks_lt (lo - 1) m hbr hm_br (by omega)))
      linarith
  have hspec := binarySearchM_spec (fun i ↦ decProp (0 ≤ breakGap env r i)) hmono
  dsimp only at hspec ⊢
  set kR := (binarySearchM (fun i ↦ decProp (0 ≤ breakGap env r i)) lo env.breaks.size).ret
  have hlo_le_kR : lo ≤ kR := hspec.1
  have hkR_le : kR ≤ env.breaks.size := by simpa [max_eq_right hlo_le] using hspec.2.1
  have hkR_lt : kR < env.lines.size := by have := hv.breaks_size; omega
  have hline_gt : r.1 < env.lines[kR].1 := by
    rcases eq_or_lt_of_le hlo_le_kR with heq | hgt
    · have hlo_lt : lo < env.lines.size := by omega
      have hkeq : env.lines[kR] = env.lines[lo]'hlo_lt := by congr 1; exact heq.symm
      rw [hkeq]
      rcases eq_or_lt_of_le hlo_le with heq' | hlt
      · simpa [heq'] using hstrict_end
      · by_contra hnot
        have hreq : r.1 = (env.lines[lo]'hlo_lt).1 :=
          le_antisymm ((hslopes lo le_rfl hlo_lt).1 rfl) (not_lt.mp hnot)
        have hf := hspec.2.2.2 lo (by omega) hlt
        simp only [decProp_eq_false, not_le] at hf
        rw [breakGap_eq hv r hlt] at hf
        have hact_r : affEval (env.lines[lo]'hlo_lt) env.breaks[lo] =
            listMaxAff env.lines.toList env.breaks[lo] :=
          UpperEnv.active_max hv hlo_lt
            (fun hpos ↦ le_of_lt (hv.breaks_lt (lo - 1) lo (by omega) hlt (by omega)))
            (fun _ ↦ le_rfl)
        by_cases hpos : 0 < lo
        · have hprev := hlo_nonneg hpos
          rw [breakGap_eq hv r (by omega)] at hprev
          have hle_prev := le_listMaxAff (Array.getElem_mem_toList hlo_lt) env.breaks[lo - 1]
          simp only [affEval_eq_mul_add, hreq] at hprev hle_prev hf hact_r
          linarith
        · have hlo0 : lo = 0 := by omega
          subst hlo0
          have hb := h0_nonneg rfl hreq
          simp only [affEval_eq_mul_add, hreq] at hf hact_r
          linarith
    · exact (hslopes kR hlo_le_kR hkR_lt).2 hgt
  refine ⟨hkR_lt, fun x hx ↦ ?_⟩
  have hleft_nonneg : ∀ (hpos : 0 < kR), 0 ≤ breakGap env r (kR - 1) := by
    intro hpos
    rcases eq_or_lt_of_le hlo_le_kR with heq | hgt
    · rw [← heq]; exact hlo_nonneg (by omega)
    · have h := hspec.2.2.1 (kR - 1) (by omega) (by omega)
      exact (decProp_eq_true _).mp h
  have hright_neg : ∀ (hbr : kR < env.breaks.size), breakGap env r kR < 0 := by
    intro hbr
    have h := hspec.2.2.2 kR le_rfl hbr
    simp only [decProp_eq_false, not_le] at h
    exact h
  set x₀ := affX r env.lines[kR]
  have hx0_ge : ∀ (hpos : 0 < kR), env.breaks[kR - 1]'(by have := hv.breaks_size; omega) ≤ x₀ := by
    intro hpos
    have hbr : kR - 1 < env.breaks.size := by have := hv.breaks_size; omega
    have hg := hleft_nonneg hpos
    rw [breakGap_eq hv r hbr] at hg
    have hle := le_listMaxAff (Array.getElem_mem_toList hkR_lt) env.breaks[kR - 1]
    rw [← affEval_ge_iff_le_affX hline_gt env.breaks[kR - 1]]
    linarith
  have hx0_lt : ∀ (hbr : kR < env.breaks.size), x₀ < env.breaks[kR]'hbr := by
    intro hbr
    have hg := hright_neg hbr
    rw [breakGap_eq hv r hbr] at hg
    have hact : affEval env.lines[kR] env.breaks[kR] =
        listMaxAff env.lines.toList env.breaks[kR] :=
      UpperEnv.active_max hv hkR_lt
        (fun hpos ↦ le_of_lt (hv.breaks_lt (kR - 1) kR (by omega) hbr (by omega)))
        (fun _ ↦ le_rfl)
    rw [← affEval_lt_iff_affX_lt hline_gt env.breaks[kR]]
    linarith
  have hx0_gap : affEval r x₀ - listMaxAff env.lines.toList x₀ = 0 := by
    have hact : affEval env.lines[kR] x₀ = listMaxAff env.lines.toList x₀ :=
      UpperEnv.active_max hv hkR_lt hx0_ge (fun hbr ↦ le_of_lt (hx0_lt hbr))
    rw [← hact, affEval_affX_eq (ne_of_lt hline_gt), sub_self]
  have hge_lo : ∀ (hpos : 0 < lo), env.breaks[lo - 1]'(by omega) ≤ x₀ := by
    intro hpos
    have hkpos : 0 < kR := by omega
    rcases eq_or_lt_of_le hlo_le_kR with heq | hgt
    · simpa [heq] using hx0_ge hkpos
    · exact le_trans (le_of_lt (hv.breaks_lt (lo - 1) (kR - 1) (by omega)
        (by have := hv.breaks_size; omega) (by omega))) (hx0_ge hkpos)
  constructor
  · intro hle
    by_contra hgt
    have hlt' : x₀ < x := lt_of_not_ge hgt
    have hle_kR : affEval env.lines[kR] x ≤ listMaxAff env.lines.toList x :=
      le_listMaxAff (Array.getElem_mem_toList hkR_lt) x
    have hstrict : affEval r x < affEval env.lines[kR] x :=
      (affEval_lt_iff_affX_lt hline_gt x).mpr hlt'
    linarith
  · intro hle
    have hgap := gap_anti_right hv r hlo_le
      (fun i hi hl ↦ by
        rcases eq_or_lt_of_le hi with heq | hgt
        · exact (hslopes i hi hl).1 heq.symm
        · exact le_of_lt ((hslopes i hi hl).2 hgt))
      hle (fun hpos hbr ↦ hx hpos)
    linarith

/-- Exact specification of `lineAboveUpperEnvM`: for every `x : ℝ`,
`x` lies in the returned `Interval1D` iff `U(L)(x) ≤ r(x)`. -/
theorem lineAboveUpperEnvM_spec {env : UpperEnv} (hv : env.Valid) (r : ℝ × ℝ) (x : ℝ) :
    (lineAboveUpperEnvM env r).ret.mem x ↔ listMaxAff env.lines.toList x ≤ affEval r x := by
  have hm_ne : env.lines.size ≠ 0 := by have := hv.nonempty; omega
  have hmono_s : ∀ m m', 0 ≤ m → m ≤ m' → m' < env.lines.size →
      (if hm' : m' < env.lines.size then decProp (env.lines[m'].1 < r.1) else false) = true →
      (if hm : m < env.lines.size then decProp (env.lines[m].1 < r.1) else false) = true := by
    intro m m' _ hmm' hm' ht
    have hm : m < env.lines.size := by omega
    simp only [hm', ↓reduceDIte, decProp_eq_true] at ht
    simp only [hm, ↓reduceDIte, decProp_eq_true]
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact ht
    · exact lt_trans (hv.slopes_lt m m' hm hm' hlt) ht
  have hspec_s := binarySearchM_spec
    (fun i ↦ if hi : i < env.lines.size then decProp (env.lines[i].1 < r.1) else false) hmono_s
  simp only [lineAboveUpperEnvM, hm_ne, ↓reduceDIte, TimeM.ret_bind]
  set j := (binarySearchM
    (fun i ↦ if hi : i < env.lines.size then decProp (env.lines[i].1 < r.1) else false)
    0 env.lines.size).ret
  have hj_le : j ≤ env.lines.size := by simpa [j] using hspec_s.2.1
  have hlt_j : ∀ i < j, ∀ (hi : i < env.lines.size), env.lines[i].1 < r.1 := by
    intro i hij hi
    have h := hspec_s.2.2.1 i (Nat.zero_le i) hij
    simpa [hi] using h
  have hge_j : ∀ i, j ≤ i → ∀ (hi : i < env.lines.size), r.1 ≤ env.lines[i].1 := by
    intro i hji hi
    have h := hspec_s.2.2.2 i hji hi
    simp only [hi, ↓reduceDIte, decProp_eq_false, not_lt] at h
    exact h
  by_cases hj0 : j = 0
  · simp only [hj0, ↓reduceDIte, TimeM.ret_bind, ret_arrGetM]
    have hge0 : r.1 ≤ (env.lines[0]'hv.nonempty).1 := hge_j 0 (by omega) hv.nonempty
    by_cases heq0 : r.1 = (env.lines[0]'hv.nonempty).1
    · simp only [heq0, decProp_eq_true, ↓reduceIte]
      by_cases hlt2 : r.2 < (env.lines[0]'hv.nonempty).2
      · simp only [hlt2, ↓reduceIte, TimeM.ret_pure, Interval1D.not_mem_empty,
          false_iff, not_le]
        have hle0 := le_listMaxAff (Array.getElem_mem_toList hv.nonempty) x
        simp only [affEval_eq_mul_add, heq0] at hle0 ⊢
        linarith
      · simp only [hlt2, ↓reduceIte]
        have hge2 : (env.lines[0]'hv.nonempty).2 ≤ r.2 := not_lt.mp hlt2
        by_cases hm1 : env.lines.size = 1
        · simp only [hm1, ↓reduceDIte, TimeM.ret_pure, Interval1D.mem_univ, true_iff]
          have hact : affEval (env.lines[0]'hv.nonempty) x = listMaxAff env.lines.toList x :=
            UpperEnv.active_max hv hv.nonempty (by omega) (fun h ↦ by have := hv.breaks_size; omega)
          rw [← hact]
          simp only [affEval_eq_mul_add, heq0]
          linarith
        · simp only [hm1, ↓reduceDIte, TimeM.ret_bind]
          have hbr_pos : 0 < env.breaks.size := by have := hv.breaks_size; omega
          have hbr_lt : env.breaks.size < env.lines.size := by have := hv.breaks_size; omega
          have hstrict_end : r.1 < (env.lines[env.breaks.size]'hbr_lt).1 := by
            rw [heq0]
            exact hv.slopes_lt 0 env.breaks.size hv.nonempty hbr_lt hbr_pos
          obtain ⟨hkR, hR⟩ := right_root_spec hv r (lo := 0) (Nat.zero_le _)
            (fun i _ hl ↦ ⟨fun hi0 ↦ by subst hi0; exact hge0, fun hpos ↦ by
              rw [heq0]; exact hv.slopes_lt 0 i hv.nonempty hl hpos⟩)
            (fun h ↦ by omega) (fun _ _ ↦ hge2) hstrict_end
          simp only [hkR, ↓reduceDIte, TimeM.ret_bind, ret_arrGetM, TimeM.ret_pure,
            Interval1D.mem_iff, LowerBound1D.sat_negInf, UpperBound1D.sat_closedLe, true_and]
          exact (hR x (fun h ↦ by omega)).symm
    · simp only [heq0, decProp_eq_true, ↓reduceIte, TimeM.ret_bind]
      have hlt0 : r.1 < (env.lines[0]'hv.nonempty).1 := lt_of_le_of_ne hge0 heq0
      have hstrict_all : ∀ i (hi : i < env.lines.size), r.1 < env.lines[i].1 := by
        intro i hi
        by_cases hi0 : i = 0
        · subst hi0; exact hlt0
        · exact lt_trans hlt0 (hv.slopes_lt 0 i hv.nonempty hi (by omega))
      obtain ⟨hkR, hR⟩ := right_root_spec hv r (lo := 0) (Nat.zero_le _)
        (fun i _ hl ↦ ⟨fun _ ↦ le_of_lt (hstrict_all i hl), fun _ ↦ hstrict_all i hl⟩)
        (fun h ↦ by omega) (fun _ heq ↦ absurd heq heq0)
        (hstrict_all env.breaks.size (by have := hv.breaks_size; omega))
      simp only [hkR, ↓reduceDIte, TimeM.ret_bind, ret_arrGetM, TimeM.ret_pure, Interval1D.mem_iff,
        LowerBound1D.sat_negInf, UpperBound1D.sat_closedLe, true_and]
      exact (hR x (fun h ↦ by omega)).symm
  · simp only [hj0, ↓reduceDIte]
    by_cases hjm : j = env.lines.size
    · simp only [hjm, ↓reduceDIte, TimeM.ret_bind]
      obtain ⟨hkL, hL⟩ := left_root_spec hv r (hi := env.breaks.size) le_rfl
        (fun i _ hl ↦ hlt_j i (by omega) hl) (fun h ↦ absurd h (lt_irrefl _))
      simp only [hkL, ↓reduceDIte, TimeM.ret_bind, ret_arrGetM, TimeM.ret_pure, Interval1D.mem_iff,
        LowerBound1D.sat_closedGe, UpperBound1D.sat_posInf, and_true]
      exact (hL x (fun h ↦ absurd h (lt_irrefl _))).symm
    · simp only [hjm, ↓reduceDIte, TimeM.ret_bind]
      have hj_pos : 0 < j := by omega
      have hj_lt : j < env.lines.size := by omega
      have hbr_jm1 : j - 1 < env.breaks.size := by have := hv.breaks_size; omega
      by_cases hneg : breakGap env r (j - 1) < 0
      · simp only [hneg, decProp_eq_true, ↓reduceIte, TimeM.ret_pure, Interval1D.not_mem_empty,
          false_iff, not_le]
        rw [breakGap_eq hv r hbr_jm1] at hneg
        rcases lt_trichotomy x env.breaks[j - 1] with hx | rfl | hx
        · have hgap := gap_mono_left hv r hj_pos hlt_j hx (fun _ _ ↦ le_rfl)
          linarith
        · linarith
        · have hgap := gap_anti_right hv r (by have := hv.breaks_size; omega)
            hge_j (le_of_lt hx) (fun _ _ ↦ le_rfl)
          linarith
      · simp only [hneg, decProp_eq_true, ↓reduceIte, TimeM.ret_bind]
        have hpeak : 0 ≤ breakGap env r (j - 1) := not_lt.mp hneg
        obtain ⟨hkL, hL⟩ := left_root_spec hv r (hi := j - 1) (by omega)
          (fun i hi hl ↦ hlt_j i (by omega) hl) (fun _ ↦ hpeak)
        simp only [hkL, hj_lt, ↓reduceDIte, TimeM.ret_bind, ret_arrGetM, TimeM.ret_pure]
        set aL := affX (env.lines[(binarySearchM
          (fun i ↦ decProp (breakGap env r i < 0)) 0 (j - 1)).ret]'hkL) r
        have haL_le : aL ≤ env.breaks[j - 1] := by
          rw [← hL env.breaks[j - 1] (fun _ ↦ le_rfl)]
          rw [breakGap_eq hv r hbr_jm1] at hpeak
          linarith
        by_cases hend : r.1 = env.lines[j].1 ∧ j + 1 = env.lines.size
        · simp only [hend, and_self, ↓reduceIte, TimeM.ret_pure, Interval1D.mem_iff,
            LowerBound1D.sat_closedGe, UpperBound1D.sat_posInf, and_true]
          rcases le_total x env.breaks[j - 1] with hx | hx
          · exact (hL x (fun _ ↦ hx)).symm
          · have h1 : aL ≤ x := le_trans haL_le hx
            have hact : affEval env.lines[j] x = listMaxAff env.lines.toList x :=
              UpperEnv.active_max hv hj_lt (fun _ ↦ hx) (fun h ↦ by have := hv.breaks_size; omega)
            have hact_b : affEval env.lines[j] env.breaks[j - 1] =
                listMaxAff env.lines.toList env.breaks[j - 1] :=
              UpperEnv.active_max hv hj_lt (fun _ ↦ le_rfl)
                (fun h ↦ by have := hv.breaks_size; omega)
            rw [breakGap_eq hv r hbr_jm1] at hpeak
            have h2 : listMaxAff env.lines.toList x ≤ affEval r x := by
              rw [← hact]
              simp only [affEval_eq_mul_add, hend.1] at hpeak hact_b ⊢
              linarith
            exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
        · simp only [hend, ↓reduceIte, TimeM.ret_bind]
          have hbr_lt : env.breaks.size < env.lines.size := by have := hv.breaks_size; omega
          have hstrict_end : r.1 < (env.lines[env.breaks.size]'hbr_lt).1 := by
            by_cases hlast : j = env.breaks.size
            · have hne : r.1 ≠ env.lines[j].1 := fun heq ↦
                hend ⟨heq, by have := hv.breaks_size; omega⟩
              simpa [hlast] using lt_of_le_of_ne (hge_j j le_rfl hj_lt) hne
            · exact lt_of_le_of_lt (hge_j j le_rfl hj_lt)
                (hv.slopes_lt j env.breaks.size hj_lt hbr_lt (by omega))
          obtain ⟨hkR, hR⟩ := right_root_spec hv r (lo := j) (by have := hv.breaks_size; omega)
            (fun i hi hl ↦ ⟨fun h ↦ by subst h; exact hge_j j le_rfl hl,
              fun hgt ↦ lt_of_le_of_lt (hge_j j le_rfl hj_lt) (hv.slopes_lt j i hj_lt hl hgt)⟩)
            (fun _ ↦ hpeak) (fun h ↦ absurd h hj0) hstrict_end
          simp only [hkR, ↓reduceDIte, TimeM.ret_bind, ret_arrGetM, TimeM.ret_pure,
            Interval1D.mem_iff, LowerBound1D.sat_closedGe, UpperBound1D.sat_closedLe]
          set bR := affX r (env.lines[(binarySearchM
            (fun i ↦ decProp (0 ≤ breakGap env r i)) j env.breaks.size).ret]'hkR)
          have hbR_ge : env.breaks[j - 1] ≤ bR := by
            rw [← hR env.breaks[j - 1] (fun _ ↦ le_rfl)]
            rw [breakGap_eq hv r hbr_jm1] at hpeak
            linarith
          rcases le_total x env.breaks[j - 1] with hx | hx
          · rw [← hL x (fun _ ↦ hx)]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_trans hx hbR_ge⟩⟩
          · rw [← hR x (fun _ ↦ hx)]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_trans haL_le hx, h⟩⟩

/-- Time complexity of `lineAboveUpperEnvM` on a valid `UpperEnv`:
at most `3 * Nat.log 2 env.lines.size + 10` ticks. -/
theorem lineAboveUpperEnvM_time_le {env : UpperEnv} (hv : env.Valid) (r : ℝ × ℝ) :
    (lineAboveUpperEnvM env r).time ≤ 3 * Nat.log 2 env.lines.size + 10 := by
  have hm_ne : env.lines.size ≠ 0 := by have := hv.nonempty; omega
  have hbr_le : env.breaks.size ≤ env.lines.size := by have := hv.breaks_size; omega
  have hlog_br : Nat.log 2 env.breaks.size ≤ Nat.log 2 env.lines.size :=
    Nat.log_mono_right hbr_le
  unfold lineAboveUpperEnvM
  simp only [hm_ne, ↓reduceDIte, TimeM.time_bind]
  have ht0 := binarySearchM_time_le
    (fun i ↦ if hi : i < env.lines.size then decProp (env.lines[i].1 < r.1) else false)
    0 env.lines.size
  simp only [Nat.sub_zero] at ht0
  set j := (binarySearchM
    (fun i ↦ if hi : i < env.lines.size then decProp (env.lines[i].1 < r.1) else false)
    0 env.lines.size).ret
  have hj_le : j ≤ env.lines.size := by
    have h := (Cslib.Algorithms.Lean.lowerBound_bounds
      (fun i ↦ if hi : i < env.lines.size then decProp (env.lines[i].1 < r.1) else false)
      0 env.lines.size).2
    simpa [j, binarySearchM_ret] using h
  by_cases hj0 : j = 0
  · simp only [hj0, ↓reduceDIte, TimeM.time_bind, time_arrGetM]
    split_ifs
    · simp only [TimeM.time_pure]; omega
    · simp only [TimeM.time_pure]; omega
    · simp only [TimeM.time_bind]
      have ht1 := binarySearchM_time_le (fun i ↦ decProp (0 ≤ breakGap env r i)) 0 env.breaks.size
      simp only [Nat.sub_zero] at ht1
      split_ifs
      · simp only [TimeM.time_bind, time_arrGetM, TimeM.time_pure]; omega
      · simp only [TimeM.time_pure]; omega
    · simp only [TimeM.time_bind]
      have ht1 := binarySearchM_time_le (fun i ↦ decProp (0 ≤ breakGap env r i)) 0 env.breaks.size
      simp only [Nat.sub_zero] at ht1
      split_ifs
      · simp only [TimeM.time_bind, time_arrGetM, TimeM.time_pure]; omega
      · simp only [TimeM.time_pure]; omega
  · simp only [hj0, ↓reduceDIte]
    by_cases hjm : j = env.lines.size
    · simp only [hjm, ↓reduceDIte, TimeM.time_bind]
      have ht1 := binarySearchM_time_le (fun i ↦ decProp (breakGap env r i < 0)) 0 env.breaks.size
      simp only [Nat.sub_zero] at ht1
      split_ifs
      · simp only [TimeM.time_bind, time_arrGetM, TimeM.time_pure]; omega
      · simp only [TimeM.time_pure]; omega
    · simp only [hjm, ↓reduceDIte, TimeM.time_bind, time_tick1]
      have hj_lt : j < env.lines.size := by omega
      by_cases hneg : breakGap env r (j - 1) < 0
      · simp only [hneg, decProp_eq_true, ↓reduceIte, TimeM.time_pure]; omega
      · simp only [hneg, decProp_eq_true, ↓reduceIte, TimeM.time_bind]
        have ht1 := binarySearchM_time_le (fun i ↦ decProp (breakGap env r i < 0)) 0 (j - 1)
        have hlog1 : Nat.log 2 (j - 1) ≤ Nat.log 2 env.lines.size :=
          Nat.log_mono_right (by omega)
        simp only [Nat.sub_zero] at ht1
        have ht2 := binarySearchM_time_le
          (fun i ↦ decProp (0 ≤ breakGap env r i)) j env.breaks.size
        have hlog2 : Nat.log 2 (env.breaks.size - j) ≤ Nat.log 2 env.lines.size :=
          Nat.log_mono_right (by omega)
        by_cases hkL : (binarySearchM
            (fun i ↦ decProp (breakGap env r i < 0)) 0 (j - 1)).ret < env.lines.size
        · simp only [hkL, hj_lt, ↓reduceDIte, TimeM.time_bind, time_arrGetM, TimeM.time_pure]
          split_ifs
          · simp only [TimeM.time_pure]; omega
          · simp only [TimeM.time_bind]
            split_ifs
            · simp only [TimeM.time_bind, time_arrGetM, TimeM.time_pure]; omega
            · simp only [TimeM.time_pure]; omega
        · simp only [hkL, hj_lt, ↓reduceDIte, TimeM.time_bind, time_arrGetM, TimeM.time_pure]
          split_ifs
          · simp only [TimeM.time_pure]; omega
          · simp only [TimeM.time_bind]
            split_ifs
            · simp only [TimeM.time_bind, time_arrGetM, TimeM.time_pure]; omega
            · simp only [TimeM.time_pure]; omega

/-! ### Section 4: Single Line One-Sided Outliers (`thm:single_outliers_line`) -/

/-- Maps a list of primal points `ps` to their dual lines `(p.1, -p.2)` in `O(|ps|)` ticks. -/
def dualLinesM : List (ℝ × ℝ) → TimeM ℕ (List (ℝ × ℝ))
  | [] => pure []
  | p :: rest => do
    tick1
    let tail ← dualLinesM rest
    pure ((p.1, -p.2) :: tail)

/-- Maps a list of primal points `ps` to reflected dual lines `(-p.1, p.2)` in `O(|ps|)` ticks. -/
def reflectedDualLinesM : List (ℝ × ℝ) → TimeM ℕ (List (ℝ × ℝ))
  | [] => pure []
  | p :: rest => do
    tick1
    let tail ← reflectedDualLinesM rest
    pure ((-p.1, p.2) :: tail)

/-- Return value of `dualLinesM`. -/
theorem ret_dualLinesM (ps : List (ℝ × ℝ)) :
    (dualLinesM ps).ret = ps.map (fun p ↦ (p.1, -p.2)) := by
  induction ps with
  | nil => simp [dualLinesM]
  | cons p rest ih => simp [dualLinesM, ih]

/-- Time bound of `dualLinesM`. -/
theorem time_dualLinesM (ps : List (ℝ × ℝ)) : (dualLinesM ps).time = ps.length := by
  induction ps with
  | nil => simp [dualLinesM]
  | cons p rest ih => simp [dualLinesM, ih]; omega

/-- Return value of `reflectedDualLinesM`. -/
theorem ret_reflectedDualLinesM (ps : List (ℝ × ℝ)) :
    (reflectedDualLinesM ps).ret = ps.map (fun p ↦ (-p.1, p.2)) := by
  induction ps with
  | nil => simp [reflectedDualLinesM]
  | cons p rest ih => simp [reflectedDualLinesM, ih]

/-- Time bound of `reflectedDualLinesM`. -/
theorem time_reflectedDualLinesM (ps : List (ℝ × ℝ)) :
    (reflectedDualLinesM ps).time = ps.length := by
  induction ps with
  | nil => simp [reflectedDualLinesM]
  | cons p rest ih => simp [reflectedDualLinesM, ih]; omega

/-- Batch-queries `lineAboveUpperEnvM env` on a list of query lines in `O(m log n)` ticks. -/
noncomputable def queryLinesAboveEnvM (env : UpperEnv) :
    List (ℝ × ℝ) → TimeM ℕ (List Interval1D)
  | [] => pure []
  | r :: rest => do
    let I ← lineAboveUpperEnvM env r
    let tail ← queryLinesAboveEnvM env rest
    pure (I :: tail)

/-- Return value of `queryLinesAboveEnvM`. -/
theorem ret_queryLinesAboveEnvM (env : UpperEnv) (rs : List (ℝ × ℝ)) :
    (queryLinesAboveEnvM env rs).ret = rs.map (fun r ↦ (lineAboveUpperEnvM env r).ret) := by
  induction rs with
  | nil => simp [queryLinesAboveEnvM]
  | cons r rest ih => simp [queryLinesAboveEnvM, ih]

/-- Time bound of `queryLinesAboveEnvM`. -/
theorem time_queryLinesAboveEnvM_le {env : UpperEnv} (hv : env.Valid) (rs : List (ℝ × ℝ)) :
    (queryLinesAboveEnvM env rs).time ≤ rs.length * (3 * Nat.log 2 env.lines.size + 10) := by
  induction rs with
  | nil => simp [queryLinesAboveEnvM]
  | cons r rest ih =>
    simp only [queryLinesAboveEnvM, TimeM.time_bind, TimeM.time_pure, add_zero, List.length_cons]
    have h1 := lineAboveUpperEnvM_time_le hv r
    nlinarith

/-- Computes `max_{r ∈ R} r.2 + 1` in `O(|R|)` ticks for the empty-`B` base case. -/
private noncomputable def maxYPlusOneM : List (ℝ × ℝ) → ℝ → TimeM ℕ ℝ
  | [], cur => pure cur
  | p :: rest, cur => do
    tick1
    maxYPlusOneM rest (max cur (p.2 + 1))

private lemma time_maxYPlusOneM (ps : List (ℝ × ℝ)) (cur : ℝ) :
    (maxYPlusOneM ps cur).time = ps.length := by
  induction ps generalizing cur with
  | nil => simp [maxYPlusOneM]
  | cons p rest ih => simp [maxYPlusOneM, ih]; omega

private lemma lt_ret_maxYPlusOneM (ps : List (ℝ × ℝ)) (cur : ℝ) :
    cur ≤ (maxYPlusOneM ps cur).ret ∧ ∀ p ∈ ps, p.2 < (maxYPlusOneM ps cur).ret := by
  induction ps generalizing cur with
  | nil => simp [maxYPlusOneM]
  | cons p rest ih =>
    simp only [maxYPlusOneM, TimeM.ret_bind]
    have ⟨hge, hall⟩ := ih (max cur (p.2 + 1))
    refine ⟨le_trans (le_max_left _ _) hge, fun q hq ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hmem
    · linarith [le_max_right cur (q.2 + 1)]
    · exact hall q hmem

/-- Algorithm for Theorem 4.1 (`thm:single_outliers_line`, `main.tex:502-505`): computes a
halfplane containing all points of `B` and minimizing red outliers `k_R` in `O(n log n)` time. -/
noncomputable def singleLineRedOutliersM (B R : List (ℝ × ℝ)) : TimeM ℕ HalfPlane :=
  match B with
  | [] => do
    let yTop ← maxYPlusOneM R 0
    pure ⟨.nonVert 0 yTop, .upper⟩
  | _ :: _ => do
    -- Upper halfplane `B ⊆ ℓ⁺` via upper envelope `U(B*)`
    let bDual ← dualLinesM B
    let envU ← buildUpperEnvM bDual
    let rDual ← dualLinesM R
    let intsU ← queryLinesAboveEnvM envU rDual
    let resU ← ply1DSweepM intsU
    let yU ← envU.evalM resU.maxPoint
    -- Lower halfplane `B ⊆ ℓ⁻` via reflected upper envelope `-L(B*)`
    let bRefl ← reflectedDualLinesM B
    let envL ← buildUpperEnvM bRefl
    let rRefl ← reflectedDualLinesM R
    let intsL ← queryLinesAboveEnvM envL rRefl
    let resL ← ply1DSweepM intsL
    let yLNeg ← envL.evalM resL.maxPoint
    tick1
    if resL.maxPly ≤ resU.maxPly then
      pure ⟨primalLine (resU.maxPoint, yU), .upper⟩
    else
      pure ⟨primalLine (resL.maxPoint, -yLNeg), .lower⟩

/-- Any vertical halfplane can be tilted into a non-vertical halfplane without increasing `k_R`
or `k_B`, whenever all `x`-coordinates in `B ∪ R` are distinct. -/
theorem exists_nonVert_halfPlane_le {B R : Finset (ℝ × ℝ)}
    (hdx : ∀ p ∈ B ∪ R, ∀ q ∈ B ∪ R, p ≠ q → p.1 ≠ q.1) (H : HalfPlane) :
    ∃ H' : HalfPlane, H'.line.IsNonVert ∧
      kB B H'.region ≤ kB B H.region ∧ kR R H'.region ≤ kR R H.region := by
  cases hl : H.line with
  | nonVert a b => exact ⟨H, by simp [hl], le_rfl, le_rfl⟩
  | vert c =>
    let y₀ : ℝ :=
      if h : ∃ p ∈ B ∪ R, p.1 = c then (Classical.choose h).2 else 0
    let S := (B ∪ R).filter (fun p ↦ decProp (p.1 ≠ c))
    let M : ℝ := 1 + S.sum (fun p ↦ |p.2 - y₀| / |p.1 - c|)
    have hM_ge : ∀ p ∈ S, |p.2 - y₀| / |p.1 - c| < M := by
      intro p hp
      have hle : |p.2 - y₀| / |p.1 - c| ≤ S.sum (fun q ↦ |q.2 - y₀| / |q.1 - c|) :=
        Finset.single_le_sum (f := fun q ↦ |q.2 - y₀| / |q.1 - c|) (fun q _ ↦ by positivity) hp
      linarith
    let ℓ' : Line := .nonVert (-M) (M * c + y₀)
    let H' : HalfPlane := ⟨ℓ', H.side⟩
    have hsign : ∀ p ∈ B ∪ R,
        (p.1 = c → ℓ'.signedVal p = 0) ∧
        (c < p.1 → 0 < ℓ'.signedVal p) ∧
        (p.1 < c → ℓ'.signedVal p < 0) := by
      intro p hp
      refine ⟨?_, ?_, ?_⟩
      · intro hpc
        have hex : ∃ q ∈ B ∪ R, q.1 = c := ⟨p, hp, hpc⟩
        have hch := Classical.choose_spec hex
        have hpeq : p = Classical.choose hex := by
          by_contra hne
          exact hdx p hp (Classical.choose hex) hch.1 hne (hpc.trans hch.2.symm)
        have hy : y₀ = p.2 := by
          dsimp only [y₀]
          simp only [hex, ↓reduceDIte]
          exact congrArg Prod.snd hpeq.symm
        simp only [ℓ', Line.signedVal_nonVert, hpc, hy]
        ring
      · intro hgt
        have hpS : p ∈ S := by
          simp only [S, Finset.mem_filter, decProp_eq_true]
          exact ⟨hp, ne_of_gt hgt⟩
        have hpos : 0 < p.1 - c := sub_pos.mpr hgt
        have hlt := hM_ge p hpS
        rw [abs_of_pos hpos, div_lt_iff₀ hpos] at hlt
        have habs : -(p.2 - y₀) ≤ |p.2 - y₀| := neg_le_abs _
        simp only [ℓ', Line.signedVal_nonVert]
        nlinarith
      · intro hlt_c
        have hpS : p ∈ S := by
          simp only [S, Finset.mem_filter, decProp_eq_true]
          exact ⟨hp, ne_of_lt hlt_c⟩
        have hneg : p.1 - c < 0 := sub_neg.mpr hlt_c
        have hpos : 0 < -(p.1 - c) := neg_pos.mpr hneg
        have hlt := hM_ge p hpS
        rw [abs_of_neg hneg, div_lt_iff₀ hpos] at hlt
        have habs : p.2 - y₀ ≤ |p.2 - y₀| := le_abs_self _
        simp only [ℓ', Line.signedVal_nonVert]
        nlinarith
    refine ⟨H', trivial, ?_, ?_⟩
    · apply kB_le_of_subset
      intro b hb
      rw [mem_blueOutliers_of_isClosed H'.isClosed_region] at hb
      rw [mem_blueOutliers_of_isClosed H.isClosed_region]
      refine ⟨hb.1, ?_⟩
      have hsb := hsign b (Finset.mem_union_left R hb.1)
      intro hmem
      apply hb.2
      cases hs : H.side <;>
        simp only [H', HalfPlane.region_of_upper, HalfPlane.region_of_lower, hs,
          Line.mem_upperHalf_iff_signedVal,
          Line.mem_lowerHalf_iff_signedVal] at hmem ⊢
      · simp only [hl, Line.signedVal_vert] at hmem
        rcases lt_trichotomy b.1 c with hlt_c | heq | hgt
        · linarith
        · exact le_of_eq (hsb.1 heq).symm
        · exact le_of_lt (hsb.2.1 hgt)
      · simp only [hl, Line.signedVal_vert] at hmem
        rcases lt_trichotomy b.1 c with hlt_c | heq | hgt
        · exact le_of_lt (hsb.2.2 hlt_c)
        · exact le_of_eq (hsb.1 heq)
        · linarith
    · apply kR_le_of_subset
      intro r hr
      rw [mem_redOutliers, H'.interior_region] at hr
      rw [mem_redOutliers, H.interior_region]
      refine ⟨hr.1, ?_⟩
      have hsr := hsign r (Finset.mem_union_right B hr.1)
      cases hs : H.side <;>
        simp only [H', hs, Line.mem_openUpperHalf_iff_signedVal,
          Line.mem_openLowerHalf_iff_signedVal] at hr ⊢
      · simp only [hl, Line.signedVal_vert]
        rcases lt_trichotomy r.1 c with hlt_c | heq | hgt
        · linarith [hsr.2.2 hlt_c]
        · linarith [hsr.1 heq]
        · linarith
      · simp only [hl, Line.signedVal_vert]
        rcases lt_trichotomy r.1 c with hlt_c | heq | hgt
        · linarith
        · linarith [hsr.1 heq]
        · linarith [hsr.2.1 hgt]

/-- Helper relating `ply1D` of a mapped list over a `Nodup` list `R` to `Finset.card`. -/
private lemma ply1D_map_eq_card_filter {R : List (ℝ × ℝ)} (hnd : R.Nodup)
    (f : ℝ × ℝ → Interval1D) (x : ℝ) :
    ply1D (R.map f) x = (R.toFinset.filter (fun r ↦ decProp ((f r).mem x))).card := by
  induction R with
  | nil => simp
  | cons r rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, ply1D_cons, List.toFinset_cons, Finset.filter_insert]
    have hnot : r ∉ rest.toFinset.filter (fun q ↦ decProp ((f q).mem x)) := by
      simp [hnd.1]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem hnot, ih hnd.2]
      omega
    · rw [ih hnd.2]
      omega

/-- **Theorem 4.1 (`thm:single_outliers_line`, `main.tex:502-505`)**: Given point sets
`B, R ⊂ ℝ²` in general position with `|B|, |R| ≤ n`, `singleLineRedOutliersM B R` constructs a
halfplane containing all points of `B` (`k_B = 0`) and minimizing the number of red outliers `k_R`
over all halfplanes (vertical or non-vertical, upper or lower) in `O(n log n)` time. -/
theorem thm_single_outliers_line :
    ∃ C : ℕ, ∀ (n : ℕ) (B R : List (ℝ × ℝ)),
      B.Nodup → R.Nodup → GeneralPosition B.toFinset R.toFinset →
      B.length ≤ n → R.length ≤ n →
      let res := singleLineRedOutliersM B R
      kB B.toFinset res.ret.region = 0 ∧
      (∀ H' : HalfPlane, kB B.toFinset H'.region = 0 →
        kR R.toFinset res.ret.region ≤ kR R.toFinset H'.region) ∧
      res.time ≤ C * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by
  refine ⟨100, fun n B R hBnd hRnd hgp hBn hRn ↦ ?_⟩
  cases B with
  | nil =>
    dsimp only
    simp only [singleLineRedOutliersM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, add_zero]
    set yTop := (maxYPlusOneM R 0).ret
    have hkB : kB ([] : List (ℝ × ℝ)).toFinset
        (HalfPlane.mk (.nonVert 0 yTop) .upper).region = 0 := by
      simp
    have hkR : kR R.toFinset (HalfPlane.mk (.nonVert 0 yTop) .upper).region = 0 := by
      rw [kR_eq_zero_iff]
      intro r hr
      rw [HalfPlane.interior_region]
      simp only [Line.openUpperHalf_nonVert, Set.mem_ofPred_eq, zero_mul, zero_add, not_lt]
      exact le_of_lt ((lt_ret_maxYPlusOneM R 0).2 r (List.mem_toFinset.mp hr))
    have ht : (maxYPlusOneM R 0).time = R.length := time_maxYPlusOneM R 0
    refine ⟨hkB, fun H' _ ↦ by rw [hkR]; exact Nat.zero_le _, ?_⟩
    have hmul : R.length ≤ 100 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by
      have hpos : 1 ≤ Nat.clog 2 (2 * n + 1) + 1 := Nat.succ_pos _
      calc R.length ≤ n := hRn
        _ ≤ 100 * (n + 1) * 1 := by omega
        _ ≤ 100 * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := Nat.mul_le_mul_left _ hpos
    omega
  | cons b₀ bs =>
    set B' := b₀ :: bs
    dsimp only
    set bDual := (dualLinesM B').ret
    set envU := (buildUpperEnvM bDual).ret
    set rDual := (dualLinesM R).ret
    set intsU := (queryLinesAboveEnvM envU rDual).ret
    set resU := (ply1DSweepM intsU).ret
    set yU := (envU.evalM resU.maxPoint).ret
    set bRefl := (reflectedDualLinesM B').ret
    set envL := (buildUpperEnvM bRefl).ret
    set rRefl := (reflectedDualLinesM R).ret
    set intsL := (queryLinesAboveEnvM envL rRefl).ret
    set resL := (ply1DSweepM intsL).ret
    set yLNeg := (envL.evalM resL.maxPoint).ret
    have hbDual_eq : bDual = B'.map (fun b ↦ (b.1, -b.2)) := ret_dualLinesM B'
    have hrDual_eq : rDual = R.map (fun r ↦ (r.1, -r.2)) := ret_dualLinesM R
    have hbRefl_eq : bRefl = B'.map (fun b ↦ (-b.1, b.2)) := ret_reflectedDualLinesM B'
    have hrRefl_eq : rRefl = R.map (fun r ↦ (-r.1, r.2)) := ret_reflectedDualLinesM R
    have hbDual_ne : bDual ≠ [] := by simp [hbDual_eq, B']
    have hbRefl_ne : bRefl ≠ [] := by simp [hbRefl_eq, B']
    have hvU : envU.Valid := (buildUpperEnvM_spec hbDual_ne).1
    have hmaxU : ∀ x, listMaxAff envU.lines.toList x = listMaxAff bDual x :=
      (buildUpperEnvM_spec hbDual_ne).2
    have hvL : envL.Valid := (buildUpperEnvM_spec hbRefl_ne).1
    have hmaxL : ∀ x, listMaxAff envL.lines.toList x = listMaxAff bRefl x :=
      (buildUpperEnvM_spec hbRefl_ne).2
    have hyU_eq : yU = listMaxAff bDual resU.maxPoint := by
      rw [show yU = (envU.evalM resU.maxPoint).ret from rfl, envU.evalM_ret hvU, hmaxU]
    have hyL_eq : yLNeg = listMaxAff bRefl resL.maxPoint := by
      rw [show yLNeg = (envL.evalM resL.maxPoint).ret from rfl, envL.evalM_ret hvL, hmaxL]
    let HU : HalfPlane := ⟨primalLine (resU.maxPoint, yU), .upper⟩
    let HL : HalfPlane := ⟨primalLine (resL.maxPoint, -yLNeg), .lower⟩
    have hret_eq : (singleLineRedOutliersM B' R).ret =
        if resL.maxPly ≤ resU.maxPly then HU else HL := by
      by_cases hcmp : resL.maxPly ≤ resU.maxPly
      · simp only [hcmp, ↓reduceIte]
        simp only [singleLineRedOutliersM, TimeM.ret_bind, bDual, envU, rDual, intsU, resU, yU,
          bRefl, envL, rRefl, intsL, resL, B', HU] at hcmp ⊢
        simp only [hcmp, ↓reduceIte, TimeM.ret_pure]
      · simp only [hcmp, ↓reduceIte]
        simp only [singleLineRedOutliersM, TimeM.ret_bind, bDual, envU, rDual, intsU, resU,
          bRefl, envL, rRefl, intsL, resL, yLNeg, B', HL] at hcmp ⊢
        simp only [hcmp, ↓reduceIte, TimeM.ret_pure]
    have hHU_kB : kB B'.toFinset HU.region = 0 := by
      rw [kB_eq_zero_iff_of_isClosed HU.isClosed_region]
      intro b hb
      simp only [HU, HalfPlane.region_upper, mem_primal_upperHalf_iff_dual, hyU_eq]
      have hmem : (b.1, -b.2) ∈ bDual := by
        rw [hbDual_eq]
        exact List.mem_map.mpr ⟨b, List.mem_toFinset.mp hb, rfl⟩
      simpa [affEval_eq_mul_add, dualEval_eq_mul_sub,
        sub_eq_add_neg] using le_listMaxAff hmem resU.maxPoint
    have hHL_kB : kB B'.toFinset HL.region = 0 := by
      rw [kB_eq_zero_iff_of_isClosed HL.isClosed_region]
      intro b hb
      simp only [HL, HalfPlane.region_lower, mem_primal_lowerHalf_iff_dual, hyL_eq]
      have hmem : (-b.1, b.2) ∈ bRefl := by
        rw [hbRefl_eq]
        exact List.mem_map.mpr ⟨b, List.mem_toFinset.mp hb, rfl⟩
      have hle := le_listMaxAff hmem resL.maxPoint
      simp only [affEval_eq_mul_add, dualEval_eq_mul_sub] at hle ⊢
      linarith
    have hintsU_eq : intsU = R.map (fun r ↦ (lineAboveUpperEnvM envU (r.1, -r.2)).ret) := by
      rw [show intsU = (queryLinesAboveEnvM envU rDual).ret from rfl,
        ret_queryLinesAboveEnvM, hrDual_eq, List.map_map]
      rfl
    have hintsL_eq : intsL = R.map (fun r ↦ (lineAboveUpperEnvM envL (-r.1, r.2)).ret) := by
      rw [show intsL = (queryLinesAboveEnvM envL rRefl).ret from rfl,
        ret_queryLinesAboveEnvM, hrRefl_eq, List.map_map]
      rfl
    have hplyU_spec := ply1DSweepM_spec intsU
    have hplyL_spec := ply1DSweepM_spec intsL
    have hHU_kR : kR R.toFinset HU.region + resU.maxPly = R.toFinset.card := by
      have hply_eq : resU.maxPly = (R.toFinset.filter (fun r ↦
          decProp ((lineAboveUpperEnvM envU (r.1, -r.2)).ret.mem resU.maxPoint))).card := by
        have h1 : resU.maxPly = ply1D intsU resU.maxPoint := hplyU_spec.2.1
        rw [h1, hintsU_eq, ply1D_map_eq_card_filter hRnd]
      rw [hply_eq]
      have hfilt : R.toFinset.filter
          (fun r ↦ decProp ((lineAboveUpperEnvM envU (r.1, -r.2)).ret.mem resU.maxPoint)) =
          R.toFinset.filter (fun r ↦ decProp (r ∉ interior HU.region)) := by
        apply Finset.filter_congr
        intro r _
        have heq : (lineAboveUpperEnvM envU (r.1, -r.2)).ret.mem resU.maxPoint ↔
            r ∉ interior HU.region := by
          rw [lineAboveUpperEnvM_spec hvU, hmaxU, ← hyU_eq, HU.interior_region]
          simp only [HU, mem_primal_openUpperHalf_iff_dual, not_lt, affEval_eq_mul_add,
            dualEval_eq_mul_sub,
            sub_eq_add_neg]
        by_cases h : r ∉ interior HU.region
        · simp [h, heq.mpr h]
        · simp [h, mt heq.mp h]
      rw [hfilt]
      exact kR_add_correct_eq_card R.toFinset HU.region
    have hHL_kR : kR R.toFinset HL.region + resL.maxPly = R.toFinset.card := by
      have hply_eq : resL.maxPly = (R.toFinset.filter (fun r ↦
          decProp ((lineAboveUpperEnvM envL (-r.1, r.2)).ret.mem resL.maxPoint))).card := by
        have h1 : resL.maxPly = ply1D intsL resL.maxPoint := hplyL_spec.2.1
        rw [h1, hintsL_eq, ply1D_map_eq_card_filter hRnd]
      rw [hply_eq]
      have hfilt : R.toFinset.filter
          (fun r ↦ decProp ((lineAboveUpperEnvM envL (-r.1, r.2)).ret.mem resL.maxPoint)) =
          R.toFinset.filter (fun r ↦ decProp (r ∉ interior HL.region)) := by
        apply Finset.filter_congr
        intro r _
        have heq : (lineAboveUpperEnvM envL (-r.1, r.2)).ret.mem resL.maxPoint ↔
            r ∉ interior HL.region := by
          rw [lineAboveUpperEnvM_spec hvL, hmaxL, ← hyL_eq, HL.interior_region]
          simp only [HL, mem_primal_openLowerHalf_iff_dual, not_lt, affEval_eq_mul_add,
            dualEval_eq_mul_sub]
          constructor <;> intro h <;> linarith
        by_cases h : r ∉ interior HL.region
        · simp [h, heq.mpr h]
        · simp [h, mt heq.mp h]
      rw [hfilt]
      exact kR_add_correct_eq_card R.toFinset HL.region
    have hopt_nonVert : ∀ (a b : ℝ) (side : HalfSide),
        let H' : HalfPlane := ⟨.nonVert a b, side⟩
        kB B'.toFinset H'.region = 0 →
        min (kR R.toFinset HU.region) (kR R.toFinset HL.region) ≤ kR R.toFinset H'.region := by
      intro a b side H' hB'
      rw [kB_eq_zero_iff_of_isClosed H'.isClosed_region] at hB'
      cases side with
      | upper =>
        have hUle : listMaxAff bDual a ≤ -b := by
          rw [listMaxAff_le_iff hbDual_ne]
          intro l hl
          rw [hbDual_eq, List.mem_map] at hl
          rcases hl with ⟨pt, hpt, rfl⟩
          have hmem := hB' pt (List.mem_toFinset.mpr hpt)
          simp only [H', HalfPlane.region_upper, Line.upperHalf_nonVert, Set.mem_ofPred_eq,
            affEval_eq_mul_add] at hmem ⊢
          linarith
        have hsub : R.toFinset.filter (fun r ↦ decProp (r ∉ interior H'.region)) ⊆
            R.toFinset.filter
              (fun r ↦ decProp ((lineAboveUpperEnvM envU (r.1, -r.2)).ret.mem a)) := by
          intro r hr
          simp only [Finset.mem_filter, decProp_eq_true] at hr ⊢
          refine ⟨hr.1, ?_⟩
          rw [lineAboveUpperEnvM_spec hvU, hmaxU]
          have hr' := hr.2
          rw [H'.interior_region] at hr'
          simp only [H', Line.openUpperHalf_nonVert, Set.mem_ofPred_eq, not_lt] at hr'
          simp only [affEval_eq_mul_add]
          linarith
        have hcard : (R.toFinset.filter (fun r ↦ decProp (r ∉ interior H'.region))).card ≤
            resU.maxPly := by
          calc (R.toFinset.filter (fun r ↦ decProp (r ∉ interior H'.region))).card
              ≤ (R.toFinset.filter
                  (fun r ↦ decProp ((lineAboveUpperEnvM envU (r.1, -r.2)).ret.mem a))).card :=
                Finset.card_le_card hsub
            _ = ply1D intsU a := by rw [hintsU_eq, ply1D_map_eq_card_filter hRnd]
            _ ≤ ply1D intsU resU.maxPoint := hplyU_spec.2.2.2 a
            _ = resU.maxPly := hplyU_spec.2.1.symm
        have htot := kR_add_correct_eq_card R.toFinset H'.region
        have : kR R.toFinset HU.region ≤ kR R.toFinset H'.region := by omega
        exact le_trans (min_le_left _ _) this
      | lower =>
        have hLle : listMaxAff bRefl a ≤ b := by
          rw [listMaxAff_le_iff hbRefl_ne]
          intro l hl
          rw [hbRefl_eq, List.mem_map] at hl
          rcases hl with ⟨pt, hpt, rfl⟩
          have hmem := hB' pt (List.mem_toFinset.mpr hpt)
          simp only [H', HalfPlane.region_lower, Line.lowerHalf_nonVert, Set.mem_ofPred_eq,
            affEval_eq_mul_add] at hmem ⊢
          linarith
        have hsub : R.toFinset.filter (fun r ↦ decProp (r ∉ interior H'.region)) ⊆
            R.toFinset.filter
              (fun r ↦ decProp ((lineAboveUpperEnvM envL (-r.1, r.2)).ret.mem a)) := by
          intro r hr
          simp only [Finset.mem_filter, decProp_eq_true] at hr ⊢
          refine ⟨hr.1, ?_⟩
          rw [lineAboveUpperEnvM_spec hvL, hmaxL]
          have hr' := hr.2
          rw [H'.interior_region] at hr'
          simp only [H', Line.openLowerHalf_nonVert, Set.mem_ofPred_eq, not_lt] at hr'
          simp only [affEval_eq_mul_add]
          linarith
        have hcard : (R.toFinset.filter (fun r ↦ decProp (r ∉ interior H'.region))).card ≤
            resL.maxPly := by
          calc (R.toFinset.filter (fun r ↦ decProp (r ∉ interior H'.region))).card
              ≤ (R.toFinset.filter
                  (fun r ↦ decProp ((lineAboveUpperEnvM envL (-r.1, r.2)).ret.mem a))).card :=
                Finset.card_le_card hsub
            _ = ply1D intsL a := by rw [hintsL_eq, ply1D_map_eq_card_filter hRnd]
            _ ≤ ply1D intsL resL.maxPoint := hplyL_spec.2.2.2 a
            _ = resL.maxPly := hplyL_spec.2.1.symm
        have htot := kR_add_correct_eq_card R.toFinset H'.region
        have : kR R.toFinset HL.region ≤ kR R.toFinset H'.region := by omega
        exact le_trans (min_le_right _ _) this
    have hret_kB : kB B'.toFinset (singleLineRedOutliersM B' R).ret.region = 0 := by
      rw [hret_eq]
      split_ifs <;> simp [hHU_kB, hHL_kB]
    have hret_kR_eq : kR R.toFinset (singleLineRedOutliersM B' R).ret.region =
        min (kR R.toFinset HU.region) (kR R.toFinset HL.region) := by
      rw [hret_eq]
      split_ifs with hcmp
      · have : kR R.toFinset HU.region ≤ kR R.toFinset HL.region := by omega
        exact (min_eq_left this).symm
      · have : kR R.toFinset HL.region ≤ kR R.toFinset HU.region := by omega
        exact (min_eq_right this).symm
    refine ⟨hret_kB, ?_, ?_⟩
    · intro H' hB'
      obtain ⟨Hnv, hnv, hkB', hkR'⟩ := exists_nonVert_halfPlane_le hgp.distinctX H'
      have hBnv : kB B'.toFinset Hnv.region = 0 := by omega
      cases hlnv : Hnv.line with
      | vert c => simp [hlnv] at hnv
      | nonVert a b =>
        have hEq : Hnv = ⟨.nonVert a b, Hnv.side⟩ := by cases Hnv; simp_all
        rw [hEq] at hBnv hkR'
        rw [hret_kR_eq]
        exact le_trans (hopt_nonVert a b Hnv.side hBnv) hkR'
    · have htime_eq : (singleLineRedOutliersM B' R).time =
          (dualLinesM B').time + (buildUpperEnvM bDual).time + (dualLinesM R).time +
          (queryLinesAboveEnvM envU rDual).time + (ply1DSweepM intsU).time +
          (envU.evalM resU.maxPoint).time + (reflectedDualLinesM B').time +
          (buildUpperEnvM bRefl).time + (reflectedDualLinesM R).time +
          (queryLinesAboveEnvM envL rRefl).time + (ply1DSweepM intsL).time +
          (envL.evalM resL.maxPoint).time + 1 := by
        simp only [singleLineRedOutliersM, TimeM.time_bind, time_tick1,
          bDual, envU, rDual, intsU, resU, bRefl, envL, rRefl, intsL, resL, B']
        split_ifs <;> simp only [TimeM.time_pure, add_zero, add_assoc]
      rw [htime_eq]
      have ht_bD := time_dualLinesM B'
      have ht_rD := time_dualLinesM R
      have ht_bR := time_reflectedDualLinesM B'
      have ht_rR := time_reflectedDualLinesM R
      have ht_envU := buildUpperEnvM_time_le bDual
      have ht_envL := buildUpperEnvM_time_le bRefl
      have ht_qU := time_queryLinesAboveEnvM_le hvU rDual
      have ht_qL := time_queryLinesAboveEnvM_le hvL rRefl
      have ht_pU := ply1DSweepM_time_le intsU
      have ht_pL := ply1DSweepM_time_le intsL
      have ht_eU := envU.evalM_time_le resU.maxPoint
      have ht_eL := envL.evalM_time_le resL.maxPoint
      have hbD_len : bDual.length ≤ n := by rw [hbDual_eq, List.length_map]; exact hBn
      have hbR_len : bRefl.length ≤ n := by rw [hbRefl_eq, List.length_map]; exact hBn
      have hrD_len : rDual.length ≤ n := by rw [hrDual_eq, List.length_map]; exact hRn
      have hrR_len : rRefl.length ≤ n := by rw [hrRefl_eq, List.length_map]; exact hRn
      have hiU_len : intsU.length ≤ n := by rw [hintsU_eq, List.length_map]; exact hRn
      have hiL_len : intsL.length ≤ n := by rw [hintsL_eq, List.length_map]; exact hRn
      have henvU_sz : envU.lines.size ≤ 2 * n :=
        le_trans (buildUpperEnvM_lines_size_le bDual) (by omega)
      have henvL_sz : envL.lines.size ≤ 2 * n :=
        le_trans (buildUpperEnvM_lines_size_le bRefl) (by omega)
      set L := Nat.clog 2 (2 * n + 1)
      have hlog_bD : Nat.clog 2 bDual.length ≤ L := Nat.clog_mono_right 2 (by omega)
      have hlog_bR : Nat.clog 2 bRefl.length ≤ L := Nat.clog_mono_right 2 (by omega)
      have hlog_eU : Nat.log 2 envU.lines.size ≤ L :=
        le_trans (Nat.log_le_clog 2 _) (Nat.clog_mono_right 2 (by omega))
      have hlog_eL : Nat.log 2 envL.lines.size ≤ L :=
        le_trans (Nat.log_le_clog 2 _) (Nat.clog_mono_right 2 (by omega))
      have hlog_brU : Nat.log 2 envU.breaks.size ≤ L :=
        le_trans (Nat.log_mono_right (by have := hvU.breaks_size; omega)) hlog_eU
      have hlog_brL : Nat.log 2 envL.breaks.size ≤ L :=
        le_trans (Nat.log_mono_right (by have := hvL.breaks_size; omega)) hlog_eL
      have hlog_iU : Nat.clog 2 (2 * intsU.length + 1) ≤ L := Nat.clog_mono_right 2 (by omega)
      have hlog_iL : Nat.clog 2 (2 * intsL.length + 1) ≤ L := Nat.clog_mono_right 2 (by omega)
      have hm_bD : bDual.length * Nat.clog 2 bDual.length ≤ n * L := Nat.mul_le_mul hbD_len hlog_bD
      have hm_bR : bRefl.length * Nat.clog 2 bRefl.length ≤ n * L := Nat.mul_le_mul hbR_len hlog_bR
      have hm_qU : rDual.length * (3 * Nat.log 2 envU.lines.size + 10) ≤ 3 * (n * L) + 10 * n := by
        calc rDual.length * (3 * Nat.log 2 envU.lines.size + 10)
            ≤ n * (3 * L + 10) := Nat.mul_le_mul hrD_len (by omega)
          _ = 3 * (n * L) + 10 * n := by ring
      have hm_qL : rRefl.length * (3 * Nat.log 2 envL.lines.size + 10) ≤ 3 * (n * L) + 10 * n := by
        calc rRefl.length * (3 * Nat.log 2 envL.lines.size + 10)
            ≤ n * (3 * L + 10) := Nat.mul_le_mul hrR_len (by omega)
          _ = 3 * (n * L) + 10 * n := by ring
      have hm_pU : 4 * (intsU.length + 1) * (Nat.clog 2 (2 * intsU.length + 1) + 7) ≤
          4 * (n * L) + 28 * n + 4 * L + 28 := by
        calc 4 * (intsU.length + 1) * (Nat.clog 2 (2 * intsU.length + 1) + 7)
            ≤ 4 * (n + 1) * (L + 7) := Nat.mul_le_mul (by omega) (by omega)
          _ = 4 * (n * L) + 28 * n + 4 * L + 28 := by ring
      have hm_pL : 4 * (intsL.length + 1) * (Nat.clog 2 (2 * intsL.length + 1) + 7) ≤
          4 * (n * L) + 28 * n + 4 * L + 28 := by
        calc 4 * (intsL.length + 1) * (Nat.clog 2 (2 * intsL.length + 1) + 7)
            ≤ 4 * (n + 1) * (L + 7) := Nat.mul_le_mul (by omega) (by omega)
          _ = 4 * (n * L) + 28 * n + 4 * L + 28 := by ring
      have hexp : 100 * (n + 1) * (L + 1) = 100 * (n * L) + 100 * n + 100 * L + 100 := by ring
      rw [hexp]
      omega

end Papers.arxiv_2401_02897
