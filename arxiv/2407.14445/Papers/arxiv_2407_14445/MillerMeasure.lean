module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals",
arXiv:2407.14445 (2024), https://arxiv.org/abs/2407.14445. Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2407_14445.MillerInterval
public import Papers.arxiv_2407_14445.MillerComb
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Data.List.GetD

/-!
# Step Differences, Single-Stage Measure Bound, and Prefix Stability for Miller's Test

This module formalizes step-difference disjointness and telescoping sum (`V=U-U`), the
single-stage integral/measure bound (`claim:upper-bound-for-single-stage`), prefix stability
(`millerTest_take`), and the cover-count bounds (`claim:k<k<k+1`) together with a counterexample
at `x = (d - c) * max Q` from Section 2.2 of `arXiv:2407.14445`.

## Main declarations

- `millerDiffInterval_eq_of_mem_stair`, `millerDiffInterval_eq_empty_of_not_mem`,
  `millerDiffInterval_disjoint`, `sum_millerDiffLen_eq`, `sum_millerDiffLen_eq_full`.
- `millerTestMeasure_le`, `setIntegral_millerCover_le`, `setIntegral_Icc_zero_sub_millerCover_le`,
  `setIntegral_Icc_zero_one_millerCover_eq`.
- `millerRightIdx_take`, `millerTest_take`, `millerCover_dropLast_le`,
  `millerCover_le_dropLast_add_one`.
- `millerCover_dropLast_counterexample`, `millerCoverset_dropLast_counterexample`: counterexamples
  at `x = (d - c) * max Q` showing necessity of the non-endpoint hypothesis in `claim:k<k<k+1`.

## Source correspondence

- `main.tex` (`arXiv:2407.14445`):
  - `\label{V=U-U}`: `millerDiffInterval_eq_of_mem_stair`,
    `millerDiffInterval_eq_empty_of_not_mem`, `millerDiffInterval_disjoint`,
    `sum_millerDiffLen_eq`, `sum_millerDiffLen_eq_full`.
  - `\label{claim:upper-bound-for-single-stage}`: `millerTestMeasure_le`,
    `setIntegral_millerCover_le`, `setIntegral_Icc_zero_sub_millerCover_le`,
    `setIntegral_Icc_zero_one_millerCover_eq`.
  - `\label{claim:k<k<k+1}`: `millerTest_take`, `millerCover_dropLast_le`,
    `millerCover_le_dropLast_add_one`.

## Formalization Notes

- In `\label{claim:k<k<k+1}` (`main.tex:1178-1183`), the formal statement asserts
  `\mathrm{coverset}(Q, p) \le \mathrm{coverset}(Q \setminus \{\max Q\}, p) + 1` for every real
  `p ∈ [0, 1]`, omitting the nonrational / non-endpoint hypothesis from the preceding prose
  (`main.tex:1177`). At `x = (d - c) * max Q`, the singleton terminal interval `U_n^n = {x}` and an
  expanded interval `V_i^n` can both cover `x`, increasing the cover count by `2`
  (`millerCoverset_dropLast_counterexample`). Requiring `x ≠ (d - c) * max Q` repairs the claim.
-/

public section

namespace Papers.arxiv_2407_14445

open MeasureTheory

/-! ### Step-difference intervals and single-stage measure bounds (`V=U-U`) -/

/-- Explicit half-open endpoint formula for the step-difference interval `V_{s_h}^j` at step
`j > 0` for any stair entry `(s_h, t_h)`: `(γ_{t_h} - δ_{s_h}, γ_{rHi} - δ_{s_h}]`, where
`rHi = j` when `h = 0` and `rHi = t_{h-1}` when `h > 0`. -/
theorem millerDiffInterval_eq_of_mem_stair {c d : ℚ} {pts : List (ℚ × ℚ)} {j h : ℕ}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    (hj0 : 0 < j) (hj : j < pts.length) (hh : h < (millerStair c d pts j).length) :
    let s := (millerStair c d pts j)[h].1
    let t := (millerStair c d pts j)[h].2
    let rHi := if h = 0 then j else ((millerStair c d pts j).getD (h - 1) (0, 0)).2
    millerDiffInterval c d pts j s =
      Set.Ioc ((ptGamma c pts t - ptDelta d pts s : ℚ) : ℝ)
        ((ptGamma c pts rHi - ptDelta d pts s : ℚ) : ℝ) := by
  dsimp only
  rw [millerDiffInterval_def, millerRightIdx_pred_of_mem_stair hc hsort hj0 hj hh,
    millerRightIdx_of_mem_stair hc hsort hj0 hj hh]

/-- Any index `i` not occurring among the `s`-entries of the index stair at step `j > 0` has an
empty step-difference interval `V_i^j = ∅`. -/
theorem millerDiffInterval_eq_empty_of_not_mem {c d : ℚ} {pts : List (ℚ × ℚ)} {j i : ℕ}
    (hj0 : 0 < j) (hnot : ∀ p ∈ millerStair c d pts j, p.1 ≠ i) :
    millerDiffInterval c d pts j i = ∅ := by
  rw [millerDiffInterval_def, millerRightIdx_eq_pred_of_not_mem hj0 hnot, Set.Ioc_self]

/-- Distinct indices `i₁ ≠ i₂` produce pairwise disjoint step-difference intervals `V_{i₁}^j` and
`V_{i₂}^j` at step `j > 0`. -/
theorem millerDiffInterval_disjoint {c d : ℚ} {pts : List (ℚ × ℚ)} {j i₁ i₂ : ℕ}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    (hj0 : 0 < j) (hj : j < pts.length) (hne : i₁ ≠ i₂) :
    Disjoint (millerDiffInterval c d pts j i₁) (millerDiffInterval c d pts j i₂) := by
  by_cases h1 : ∃ h₁, ∃ hh₁ : h₁ < (millerStair c d pts j).length,
      (millerStair c d pts j)[h₁].1 = i₁
  · by_cases h2 : ∃ h₂, ∃ hh₂ : h₂ < (millerStair c d pts j).length,
        (millerStair c d pts j)[h₂].1 = i₂
    · obtain ⟨h₁, hh₁, rfl⟩ := h1
      obtain ⟨h₂, hh₂, rfl⟩ := h2
      have hne_idx : h₁ ≠ h₂ := fun heq ↦ hne (by subst heq; rfl)
      have hspec := millerStair_spec hc hsort hj0 hj
      have hstep_mono : ∀ u v (hu : u < (millerStair c d pts j).length)
          (hv : v < (millerStair c d pts j).length), u < v →
          ptDelta d pts (millerStair c d pts j)[u].1 <
            ptDelta d pts (millerStair c d pts j)[v].1 ∧
          ptGamma c pts (millerStair c d pts j)[v].2 <
            ptGamma c pts (millerStair c d pts j)[u].2 := by
        intro u v hu hv huv
        induction v with
        | zero => omega
        | succ m ih =>
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ huv) with rfl | hlt
          · exact ⟨(hspec.2.2.1 u hv).2.2.1, (hspec.2.2.1 u hv).2.2.2⟩
          · have rec_ := ih (by omega) hlt
            have st_ := hspec.2.2.1 m hv
            exact ⟨rec_.1.trans st_.2.2.1, st_.2.2.2.trans rec_.2⟩
      have aux_disj : ∀ u v (hu : u < (millerStair c d pts j).length)
          (hv : v < (millerStair c d pts j).length), u < v →
          Disjoint
            (millerDiffInterval c d pts j (millerStair c d pts j)[u].1)
            (millerDiffInterval c d pts j (millerStair c d pts j)[v].1) := by
        intro u v hu hv huv
        rw [millerDiffInterval_eq_of_mem_stair hc hsort hj0 hj hu,
          millerDiffInterval_eq_of_mem_stair hc hsort hj0 hj hv]
        obtain ⟨hdelta, hgamma⟩ := hstep_mono u v hu hv huv
        have hhi_le : ptGamma c pts
            (if v = 0 then j else ((millerStair c d pts j).getD (v - 1) (0, 0)).2) ≤
            ptGamma c pts (millerStair c d pts j)[u].2 := by
          have hv0 : v ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv0]
          have hv1 : v - 1 < (millerStair c d pts j).length := by omega
          rw [List.getD_eq_getElem _ _ hv1]
          rcases eq_or_lt_of_le (Nat.le_pred_of_lt huv) with heq | hlt
          · simp [heq]
          · exact (hstep_mono u (v - 1) hu hv1 hlt).2.le
        rw [Set.disjoint_iff]
        rintro x ⟨⟨hx1, _⟩, ⟨_, hx2⟩⟩
        have hcmp :
            ((ptGamma c pts (if v = 0 then j
              else ((millerStair c d pts j).getD (v - 1) (0, 0)).2) -
              ptDelta d pts (millerStair c d pts j)[v].1 : ℚ) : ℝ) <
            ((ptGamma c pts (millerStair c d pts j)[u].2 -
              ptDelta d pts (millerStair c d pts j)[u].1 : ℚ) : ℝ) := by
          exact_mod_cast (by linarith :
            ptGamma c pts (if v = 0 then j
              else ((millerStair c d pts j).getD (v - 1) (0, 0)).2) -
              ptDelta d pts (millerStair c d pts j)[v].1 <
            ptGamma c pts (millerStair c d pts j)[u].2 -
              ptDelta d pts (millerStair c d pts j)[u].1)
        linarith
      rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · exact aux_disj h₁ h₂ hh₁ hh₂ hlt
      · exact (aux_disj h₂ h₁ hh₂ hh₁ hgt).symm
    · push Not at h2
      rw [millerDiffInterval_eq_empty_of_not_mem hj0 (i := i₂) fun p hp ↦ by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp; exact h2 k hk]
      simp [Disjoint]
  · push Not at h1
    rw [millerDiffInterval_eq_empty_of_not_mem hj0 (i := i₁) fun p hp ↦ by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp; exact h1 k hk]
    simp [Disjoint]

private lemma millerDiffLen_eq_of_not_mem {c d : ℚ} {pts : List (ℚ × ℚ)} {j i : ℕ}
    (hj0 : 0 < j) (hnot : ∀ p ∈ millerStair c d pts j, p.1 ≠ i) :
    millerDiffLen c d pts j i = 0 := by
  simp [millerDiffLen_def, millerRightIdx_eq_pred_of_not_mem hj0 hnot]

private lemma list_map_range_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Finset.sum_range_succ]

/-- At step `j > 0`, the sum of step-difference lengths over `i < j` equals
`max (γ_j - γ_{j-1}) 0`. -/
theorem sum_millerDiffLen_eq {c d : ℚ} {pts : List (ℚ × ℚ)} {j : ℕ}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    (hj0 : 0 < j) (hj : j < pts.length) :
    ((List.range j).map (millerDiffLen c d pts j)).sum =
      max (ptGamma c pts j - ptGamma c pts (j - 1)) 0 := by
  by_cases hnil : millerStair c d pts j = []
  · have hsum : ((List.range j).map (millerDiffLen c d pts j)).sum = 0 :=
      List.sum_eq_zero fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact millerDiffLen_eq_of_not_mem hj0 (by simp [hnil])
    have ht0 := ((millerStair_spec hc hsort hj0 hj).1).mp hnil
    have hgt := ((millerT0_some_iff c pts j (j - 1)).mp ht0).2.1
    rw [hsum, eq_comm, max_eq_right_iff]; linarith
  · have hspec := millerStair_spec hc hsort hj0 hj
    have hnd := millerStair_fst_nodup hc hsort hj
    have hsum_eq : ((List.range j).map (millerDiffLen c d pts j)).sum =
        ((millerStair c d pts j).map (fun p ↦ millerDiffLen c d pts j p.1)).sum := by
      rw [list_map_range_sum]
      have hsub_fin : ((millerStair c d pts j).map Prod.fst).toFinset ⊆ Finset.range j := by
        intro x hx; rw [List.mem_toFinset, List.mem_map] at hx
        obtain ⟨p, hp, rfl⟩ := hx; exact Finset.mem_range.mpr (millerStair_fst_lt p hp).1
      rw [← Finset.sum_subset hsub_fin (fun i _ hi ↦
        millerDiffLen_eq_of_not_mem hj0 fun p hp heq ↦
          hi (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, heq⟩)))]
      have hl : ∀ (L : List ℕ) (f : ℕ → ℚ), L.Nodup → ∑ x ∈ L.toFinset, f x = (L.map f).sum := by
        intro L f hL; induction L with
        | nil => simp
        | cons a t ihL =>
          rw [List.nodup_cons] at hL
          simp only [List.toFinset_cons, Finset.sum_insert (mt List.mem_toFinset.mp hL.1),
            List.map_cons, List.sum_cons, ihL hL.2]
      rw [hl _ _ hnd, List.map_map]; rfl
    rw [hsum_eq]
    have htel : ∀ k (hk : 0 < k) (hkl : k ≤ (millerStair c d pts j).length),
        (((millerStair c d pts j).take k).map (fun p ↦ millerDiffLen c d pts j p.1)).sum =
          ptGamma c pts j - ptGamma c pts ((millerStair c d pts j)[k - 1]'(by omega)).2 := by
      intro k hk hkl; induction k with
      | zero => omega
      | succ m ih =>
        rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton]
        cases m with
        | zero =>
          simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, millerDiffLen_def]
          rw [millerRightIdx_of_mem_stair hc hsort hj0 hj (by omega),
            millerRightIdx_pred_of_mem_stair hc hsort hj0 hj (by omega)]; simp
        | succ m' =>
          rw [ih (Nat.succ_pos m') (by omega)]
          simp only [millerDiffLen_def, Nat.add_sub_cancel]
          rw [millerRightIdx_of_mem_stair hc hsort hj0 hj (by omega),
            millerRightIdx_pred_of_mem_stair hc hsort hj0 hj (by omega)]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            List.getD_eq_getElem _ _ (by omega : m' < (millerStair c d pts j).length)]
          ring
    have hpos : 0 < (millerStair c d pts j).length := List.length_pos_iff.mpr hnil
    have hfull := htel (millerStair c d pts j).length hpos le_rfl
    rw [List.take_length] at hfull
    have hlast : (millerStair c d pts j)[(millerStair c d pts j).length - 1].2 = j - 1 := by
      simpa [List.getLast_eq_getElem] using hspec.2.2.2.1 hnil
    rw [hlast] at hfull; rw [hfull, eq_comm, max_eq_left_iff]
    have hgm : ptGamma c pts (j - 1) ≤ ptGamma c pts j := by
      have hnot_eq : millerT0 c pts j ≠ some (j - 1) := mt hspec.1.mpr hnil
      cases ht0 : millerT0 c pts j with
      | none => exact (millerT0_none_iff c pts j).mp ht0 (j - 1) (by omega)
      | some t =>
        obtain ⟨ht_lt, _, hle⟩ := (millerT0_some_iff c pts j t).mp ht0
        have htne : t ≠ j - 1 := fun h ↦ hnot_eq (by rw [ht0, h])
        exact hle (j - 1) (by omega) (by omega)
    linarith

private lemma millerDiffLen_eq_zero_of_le {c d : ℚ} {pts : List (ℚ × ℚ)}
    (j i : ℕ) (hji : j ≤ i) : millerDiffLen c d pts j i = 0 := by
  simp only [millerDiffLen_def, millerRightIdx_of_le c d pts hji,
    millerRightIdx_of_le c d pts (by omega : j - 1 ≤ i), sub_self]

/-- At step `j > 0`, the sum of step-difference lengths across the full range `0 ≤ i < pts.length`
equals `max (γ_j - γ_{j-1}) 0`. -/
theorem sum_millerDiffLen_eq_full {c d : ℚ} {pts : List (ℚ × ℚ)} {j : ℕ}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    (hj0 : 0 < j) (hj : j < pts.length) :
    ((List.range pts.length).map (millerDiffLen c d pts j)).sum =
      max (ptGamma c pts j - ptGamma c pts (j - 1)) 0 := by
  rw [list_map_range_sum]
  have hsplit : Finset.range pts.length = Finset.range j ∪ Finset.Ico j pts.length := by
    ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range j) (Finset.Ico j pts.length) := by
    rw [Finset.disjoint_left]; simp; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ i ∈ Finset.Ico j pts.length, millerDiffLen c d pts j i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ millerDiffLen_eq_zero_of_le j i (Finset.mem_Ico.mp hi).1
  rw [hzero, add_zero, ← list_map_range_sum]
  exact sum_millerDiffLen_eq hc hsort hj0 hj

/-- Discrete measure bound: for `0 ≤ c < d` and a nonempty sample `pts` sorted strictly in `.1`
and nondecreasingly in `.2`, `millerTestMeasure c d pts ≤ last.2 - head.2`. -/
theorem millerTestMeasure_le {c d : ℚ} {pts : List (ℚ × ℚ)}
    (hc0 : 0 ≤ c) (hc : c < d)
    (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    (hmono : (pts.map Prod.snd).Pairwise (· ≤ ·))
    (hne : pts ≠ []) :
    millerTestMeasure c d pts ≤ (pts.getLast hne).2 - (pts.head hne).2 := by
  have hlen : 0 < pts.length := List.length_pos_iff.mpr hne
  set n := pts.length - 1
  have hn : n < pts.length := Nat.sub_lt hlen Nat.one_pos
  have hmeas_eq : millerTestMeasure c d pts =
      ∑ i ∈ Finset.range pts.length,
        (ptGamma c pts (millerRightIdx c d pts n i) - ptGamma c pts i) := by
    rw [millerTestMeasure_def, millerTest_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      millerStageIntervals_def, List.map_map, list_map_range_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle := millerPairInterval_le hc hsort hn i
    change max ((millerPairInterval c d (pts.getD i (0, 0))
        (pts.getD (millerRightIdx c d pts n i) (0, 0))).2 -
        (millerPairInterval c d (pts.getD i (0, 0))
          (pts.getD (millerRightIdx c d pts n i) (0, 0))).1) 0 =
      ptGamma c pts (millerRightIdx c d pts n i) - ptGamma c pts i
    rw [max_eq_left (sub_nonneg.mpr hle)]
    simp only [millerPairInterval_eq, ptGamma_eq]
    have hdiff := millerGamma_sub_millerDelta c d (pts.getD i (0, 0))
    linarith
  have htel_i : ∀ i ∈ Finset.range pts.length,
      ptGamma c pts (millerRightIdx c d pts n i) - ptGamma c pts i =
        ∑ j ∈ Finset.Ico 1 pts.length, millerDiffLen c d pts j i := by
    intro i _; symm
    have hsum : ∀ m, ∑ j ∈ Finset.Ico 1 (m + 1), millerDiffLen c d pts j i =
        ptGamma c pts (millerRightIdx c d pts m i) -
          ptGamma c pts (millerRightIdx c d pts 0 i) := by
      intro m; induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Ico_succ_top (by omega), ih, millerDiffLen_def, Nat.succ_sub_one]; ring
    rw [show pts.length = n + 1 from (Nat.sub_add_cancel hlen).symm]
    simpa [millerRightIdx_zero] using hsum n
  rw [hmeas_eq]; simp_rw [Finset.sum_congr rfl htel_i]; rw [Finset.sum_comm]
  have hstep_sum : ∀ j ∈ Finset.Ico 1 pts.length,
      ∑ i ∈ Finset.range pts.length, millerDiffLen c d pts j i =
        max (ptGamma c pts j - ptGamma c pts (j - 1)) 0 := by
    intro j hj; rw [Finset.mem_Ico] at hj
    rw [← list_map_range_sum]
    exact sum_millerDiffLen_eq_full hc hsort hj.1 hj.2
  rw [Finset.sum_congr rfl hstep_sum]
  have hbound : ∀ j ∈ Finset.Ico 1 pts.length,
      max (ptGamma c pts j - ptGamma c pts (j - 1)) 0 ≤
        (pts.getD j (0, 0)).2 - (pts.getD (j - 1) (0, 0)).2 := by
    intro j hj; rw [Finset.mem_Ico] at hj
    have hg := pairwise_snd_le hmono (Nat.sub_lt hj.1 Nat.one_pos) hj.2
    have hq := pairwise_fst_lt hsort (Nat.sub_lt hj.1 Nat.one_pos) hj.2
    rw [max_le_iff]; refine ⟨?_, sub_nonneg.mpr hg⟩
    simp only [ptGamma_eq, millerGamma_eq]; nlinarith [hc0]
  refine (Finset.sum_le_sum hbound).trans_eq ?_
  have htel_g : ∀ m, m < pts.length →
      ∑ j ∈ Finset.Ico 1 (m + 1),
        ((pts.getD j (0, 0)).2 - (pts.getD (j - 1) (0, 0)).2) =
        (pts.getD m (0, 0)).2 - (pts.getD 0 (0, 0)).2 := by
    intro m hm; induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_Ico_succ_top (by omega), ih (by omega), Nat.succ_sub_one]; ring
  rw [show pts.length = n + 1 from (Nat.sub_add_cancel hlen).symm, htel_g n hn,
    List.getD_eq_getElem _ _ hn, List.getD_eq_getElem _ _ hlen,
    List.getLast_eq_getElem, List.head_eq_getElem]

private lemma integrableOn_Icc_indicator_one (a b : ℝ) (s : Set ℝ) :
    IntegrableOn ((Set.Icc a b).indicator (fun _ ↦ (1 : ℝ))) s volume :=
  ((integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne))).integrableOn

private lemma integrable_list_Icc_sum (L : List (ℚ × ℚ)) (s : Set ℝ) :
    IntegrableOn
      (fun x ↦ (L.map fun I ↦ (Set.Icc (I.1 : ℝ) (I.2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x).sum)
      s volume := by
  induction L with
  | nil => simp
  | cons I rest ih =>
    have hsum : (fun x ↦ ((I :: rest).map fun J ↦
        (Set.Icc (J.1 : ℝ) (J.2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x).sum) =
        ((Set.Icc (I.1 : ℝ) (I.2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) +
          fun x ↦ (rest.map fun J ↦
            (Set.Icc (J.1 : ℝ) (J.2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x).sum) := rfl
    rw [hsum]
    exact (integrableOn_Icc_indicator_one (I.1 : ℝ) (I.2 : ℝ) s).add ih

private lemma millerCover_cast_eq (c d : ℚ) (pts : List (ℚ × ℚ)) (x : ℝ) :
    (millerCover c d pts x : ℝ) =
      ((millerTest c d pts).map fun I ↦
        (Set.Icc (I.1 : ℝ) (I.2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x).sum := by
  simp only [millerCover_def, Nat.cast_list_sum, List.map_map]
  congr 1; refine List.map_congr_left fun I _ ↦ ?_; simp [Set.indicator_apply]

private lemma ennreal_toReal_volume_Icc (a b : ℚ) :
    (volume (Set.Icc (a : ℝ) (b : ℝ))).toReal = ((max (b - a) 0 : ℚ) : ℝ) := by
  rw [Real.volume_Icc]; push_cast
  by_cases h : (a : ℝ) ≤ (b : ℝ)
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h)]
  · push Not at h
    rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr h.le), ENNReal.toReal_zero,
      max_eq_right (sub_nonpos.mpr h.le)]

private lemma setIntegral_list_Icc_le (L : List (ℚ × ℚ)) {s : Set ℝ} :
    ∫ x in s, (L.map fun I ↦ (Set.Icc (I.1 : ℝ) (I.2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x).sum
        ∂volume ≤
      ((L.map fun I ↦ ((max (I.2 - I.1) 0 : ℚ) : ℝ)).sum) := by
  induction L with
  | nil => simp
  | cons I rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (integrableOn_Icc_indicator_one _ _ s) (integrable_list_Icc_sum rest s)]
    refine add_le_add ?_ ih
    rw [setIntegral_indicator measurableSet_Icc]
    refine (setIntegral_mono_set (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne))
      (ae_of_all _ fun _ ↦ zero_le_one) Set.inter_subset_right.eventuallySubset).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, ennreal_toReal_volume_Icc]

/-- Integral upper bound: on any set `s : Set ℝ`, the integral of `millerCover c d pts` is bounded
by `millerTestMeasure c d pts`. -/
theorem setIntegral_millerCover_le (c d : ℚ) (pts : List (ℚ × ℚ)) (s : Set ℝ) :
    ∫ x in s, (millerCover c d pts x : ℝ) ∂volume ≤ (millerTestMeasure c d pts : ℝ) := by
  simp_rw [millerCover_cast_eq]
  simpa only [millerTestMeasure_def, Rat.cast_list_sum, List.map_map, Function.comp_def] using
    setIntegral_list_Icc_le (millerTest c d pts) (s := s)

/-- Integral upper bound on `[0, d - c]`:
`∫ x in [0, d - c], millerCover ≤ millerTestMeasure`. -/
theorem setIntegral_Icc_zero_sub_millerCover_le (c d : ℚ) (pts : List (ℚ × ℚ)) :
    ∫ x in Set.Icc (0 : ℝ) ((d - c : ℚ) : ℝ), (millerCover c d pts x : ℝ) ∂volume ≤
      (millerTestMeasure c d pts : ℝ) :=
  setIntegral_millerCover_le c d pts _

private lemma setIntegral_list_Icc_eq_zero_one (L : List (ℚ × ℚ))
    (hsub : ∀ I ∈ L, (0 : ℚ) ≤ I.1 ∧ I.2 ≤ 1) :
    ∫ x in Set.Icc (0 : ℝ) 1,
        (L.map fun I ↦ (Set.Icc (I.1 : ℝ) (I.2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x).sum
        ∂volume =
      ((L.map fun I ↦ ((max (I.2 - I.1) 0 : ℚ) : ℝ)).sum) := by
  induction L with
  | nil => simp
  | cons I rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (integrableOn_Icc_indicator_one _ _ (Set.Icc (0 : ℝ) 1))
      (integrable_list_Icc_sum rest (Set.Icc (0 : ℝ) 1))]
    have hi := hsub I List.mem_cons_self
    have hsubI : Set.Icc (I.1 : ℝ) (I.2 : ℝ) ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
      ⟨(by exact_mod_cast hi.1 : (0 : ℝ) ≤ _).trans hx.1,
        hx.2.trans (by exact_mod_cast hi.2)⟩
    have hhead :
        ∫ x in Set.Icc (0 : ℝ) 1,
          (Set.Icc (I.1 : ℝ) (I.2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x ∂volume =
          ((max (I.2 - I.1) 0 : ℚ) : ℝ) := by
      rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right hsubI,
        setIntegral_const, smul_eq_mul, mul_one, Measure.real, ennreal_toReal_volume_Icc]
    rw [hhead, ih fun J hJ ↦ hsub J (List.mem_cons_of_mem _ hJ)]

/-- Exact integral equality on `[0, 1]` when every test interval lies in `[0, 1]`. -/
theorem setIntegral_Icc_zero_one_millerCover_eq (c d : ℚ) (pts : List (ℚ × ℚ))
    (hsub : ∀ I ∈ millerTest c d pts, (0 : ℚ) ≤ I.1 ∧ I.2 ≤ 1) :
    ∫ x in Set.Icc (0 : ℝ) 1, (millerCover c d pts x : ℝ) ∂volume =
      (millerTestMeasure c d pts : ℝ) := by
  simp_rw [millerCover_cast_eq]
  simpa only [millerTestMeasure_def, Rat.cast_list_sum, List.map_map, Function.comp_def] using
    setIntegral_list_Icc_eq_zero_one (millerTest c d pts) hsub

/-! ### Prefix stability and `claim:k<k<k+1` -/

private lemma ptGamma_take {c : ℚ} {pts : List (ℚ × ℚ)} {m i : ℕ} (hi : i < m) :
    ptGamma c (pts.take m) i = ptGamma c pts i := by
  simp only [ptGamma_eq]
  by_cases hil : i < pts.length
  · rw [List.getD_eq_getElem _ _ (by simp [List.length_take]; omega),
      List.getD_eq_getElem _ _ hil, List.getElem_take]
  · have hge : pts.length ≤ i := not_lt.mp hil
    rw [List.getD_eq_default _ _ (by simp [List.length_take]; omega),
      List.getD_eq_default _ _ hge]

private lemma ptDelta_take {d : ℚ} {pts : List (ℚ × ℚ)} {m i : ℕ} (hi : i < m) :
    ptDelta d (pts.take m) i = ptDelta d pts i := by
  simp only [ptDelta_eq]
  by_cases hil : i < pts.length
  · rw [List.getD_eq_getElem _ _ (by simp [List.length_take]; omega),
      List.getD_eq_getElem _ _ hil, List.getElem_take]
  · have hge : pts.length ≤ i := not_lt.mp hil
    rw [List.getD_eq_default _ _ (by simp [List.length_take]; omega),
      List.getD_eq_default _ _ hge]

private lemma rangeMin_congr {f g : ℕ → ℚ} {lo len : ℕ}
    (h : ∀ z, lo ≤ z → z ≤ lo + len → f z = g z) :
    rangeMin f lo len = rangeMin g lo len := by
  induction len with
  | zero => simp [rangeMin_zero]
  | succ k ih =>
    simp only [rangeMin_succ]
    rw [ih fun z hz1 hz2 ↦ h z hz1 (by omega)]
    have ha := (rangeMin_spec g lo k).1
    have hb := (rangeMin_spec g lo k).2.1
    rw [h (lo + k + 1) (by omega) (by omega), h (rangeMin g lo k) ha (by omega)]

private lemma rangeMax_congr {f g : ℕ → ℚ} {lo len : ℕ}
    (h : ∀ z, lo ≤ z → z ≤ lo + len → f z = g z) :
    rangeMax f lo len = rangeMax g lo len := by
  induction len with
  | zero => simp [rangeMax_zero]
  | succ k ih =>
    simp only [rangeMax_succ]
    rw [ih fun z hz1 hz2 ↦ h z hz1 (by omega)]
    have ha := (rangeMax_spec g lo k).1
    have hb := (rangeMax_spec g lo k).2.1
    rw [h (lo + k + 1) (by omega) (by omega), h (rangeMax g lo k) ha (by omega)]

private lemma millerT0_take {c : ℚ} {pts : List (ℚ × ℚ)} {m j : ℕ} (hj : j < m) :
    millerT0 c (pts.take m) j = millerT0 c pts j := by
  simp only [millerT0_def]
  suffices aux : ∀ k, k ≤ j → millerT0Aux c (pts.take m) j k = millerT0Aux c pts j k from
    aux j le_rfl
  intro k hk
  induction k with
  | zero => simp [millerT0Aux_zero]
  | succ k' ih =>
    simp only [millerT0Aux_succ]
    rw [ptGamma_take hj, ptGamma_take (by omega), ih (by omega)]

private lemma millerStair_take {c d : ℚ} {pts : List (ℚ × ℚ)} {m j : ℕ} (hj : j < m) :
    millerStair c d (pts.take m) j = millerStair c d pts j := by
  simp only [millerStair_def, millerStairStart_def, millerT0_take hj]
  set lo := match millerT0 c pts j with | none => 0 | some t => t + 1
  suffices aux : ∀ fuel l, millerStairAux c d (pts.take m) j fuel l =
      millerStairAux c d pts j fuel l from aux (j - lo) lo
  intro fuel
  induction fuel with
  | zero => intro _; simp [millerStairAux_zero]
  | succ f ih =>
    intro l
    simp only [millerStairAux_succ]
    split_ifs with hlt
    · have hmin : rangeMin (ptDelta d (pts.take m)) l (j - 1 - l) =
          rangeMin (ptDelta d pts) l (j - 1 - l) :=
        rangeMin_congr fun z hz1 hz2 ↦ ptDelta_take (by omega)
      set s := rangeMin (ptDelta d pts) l (j - 1 - l)
      have hs1 := (rangeMin_spec (ptDelta d pts) l (j - 1 - l)).1
      have hs2 := (rangeMin_spec (ptDelta d pts) l (j - 1 - l)).2.1
      have hmax : rangeMax (ptGamma c (pts.take m)) s (j - 1 - s) =
          rangeMax (ptGamma c pts) s (j - 1 - s) :=
        rangeMax_congr fun z hz1 hz2 ↦ ptGamma_take (by omega)
      rw [hmin, hmax, ih]
    · rfl

/-- Prefix invariance of `millerRightIdx`: the right-endpoint indices up to step `j < m` depend
only on `pts.take m`. -/
theorem millerRightIdx_take {c d : ℚ} {pts : List (ℚ × ℚ)} {m j i : ℕ} (hj : j < m) :
    millerRightIdx c d (pts.take m) j i = millerRightIdx c d pts j i := by
  induction j with
  | zero => simp
  | succ k ih =>
    simp only [millerRightIdx_succ, millerStair_take hj, ih (by omega)]

/-- Prefix stability: `millerTest c d (pts.take (k + 1))` agrees with the first `k + 1`
intervals of `millerStageIntervals c d pts k`. -/
theorem millerTest_take (c d : ℚ) (pts : List (ℚ × ℚ)) {k : ℕ} (hk : k < pts.length) :
    millerTest c d (pts.take (k + 1)) = (millerStageIntervals c d pts k).take (k + 1) := by
  have hne : pts.take (k + 1) ≠ [] := by
    simp only [ne_eq, List.take_eq_nil_iff, not_or]
    exact ⟨Nat.succ_ne_zero k, List.ne_nil_of_length_pos (by omega)⟩
  have hlen : (pts.take (k + 1)).length = k + 1 := by
    rw [List.length_take]; exact Nat.min_eq_left (by omega)
  simp only [millerTest_def, hne, ↓reduceIte, millerStageIntervals_def, hlen, Nat.succ_sub_one]
  rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
  refine List.map_congr_left fun i hi ↦ ?_
  have hik : i < k + 1 := List.mem_range.mp hi
  have hki : i ≤ k := by omega
  rw [millerRightIdx_take (by omega)]
  have hri : millerRightIdx c d pts k i < k + 1 := by
    have := millerRightIdx_le_of_le c d pts hki; omega
  simp only [List.getD_eq_getElem _ _ (by rw [hlen]; omega : i < (pts.take (k + 1)).length),
    List.getD_eq_getElem _ _ (by omega : i < pts.length),
    List.getD_eq_getElem _ _ (by rw [hlen]; omega :
      millerRightIdx c d pts k i < (pts.take (k + 1)).length),
    List.getD_eq_getElem _ _ (by omega : millerRightIdx c d pts k i < pts.length),
    List.getElem_take]

private lemma indicator_Icc_split {a b c x : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (Set.Icc a c).indicator (fun _ ↦ (1 : ℕ)) x =
      (Set.Icc a b).indicator (fun _ ↦ (1 : ℕ)) x +
        (Set.Ioc b c).indicator (fun _ ↦ (1 : ℕ)) x := by
  simp only [Set.indicator_apply, Set.mem_Icc, Set.mem_Ioc]
  by_cases h1 : a ≤ x <;> by_cases h2 : x ≤ b <;> by_cases h3 : x ≤ c <;>
    simp [h1, h2, h3] <;> linarith

/-- Removing the last sample point never increases `millerCover`. -/
theorem millerCover_dropLast_le {c d : ℚ} {pts : List (ℚ × ℚ)}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    (hne : pts ≠ []) (x : ℝ) :
    millerCover c d pts.dropLast x ≤ millerCover c d pts x := by
  have hlen : 0 < pts.length := List.length_pos_iff.mpr hne
  set n := pts.length - 1
  have hn : n < pts.length := Nat.sub_lt hlen Nat.one_pos
  rw [List.dropLast_eq_take, show pts.length - 1 = n from rfl]
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · simp [hn0, millerCover_def, millerTest_def]
  · have htake : pts.take n = pts.take ((n - 1) + 1) := by congr 1; omega
    have htest := millerTest_take c d pts (by omega : n - 1 < pts.length)
    have htake_range : (List.range pts.length).take (n - 1 + 1) = List.range n := by
      rw [List.take_range, Nat.min_eq_left (by omega)]; congr 1; omega
    have hrhs_range : List.range pts.length = List.range n ++ [n] := by
      rw [show pts.length = n + 1 from (Nat.sub_add_cancel hlen).symm, List.range_succ]
    rw [htake]
    simp only [millerCover_def]
    rw [htest, show millerTest c d pts = millerStageIntervals c d pts n from by
      simp [millerTest_def, hne, n]]
    simp only [millerStageIntervals_def]
    rw [← List.map_take, htake_range, hrhs_range, List.map_append, List.map_singleton]
    simp only [List.map_append, List.map_singleton, List.sum_append]
    refine le_trans ?_ (Nat.le_add_right _ _)
    simp only [List.map_map, list_map_range_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Function.comp_def, Set.indicator_apply, Set.mem_Icc]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; apply h2
      have hgm := millerGamma_rightIdx_mono hc hsort (by omega : n - 1 ≤ n) hn i
      simp only [millerPairInterval_eq, ptGamma_eq] at h1 hgm ⊢
      refine ⟨h1.1, h1.2.trans ?_⟩
      exact_mod_cast (by linarith :
        millerGamma c (pts.getD (millerRightIdx c d pts (n - 1) i) (0, 0)) -
          millerDelta d (pts.getD i (0, 0)) ≤
        millerGamma c (pts.getD (millerRightIdx c d pts n i) (0, 0)) -
          millerDelta d (pts.getD i (0, 0)))
    · exact Nat.zero_le 1
    · exact le_rfl

/-- Adding the last sample point increases `millerCover` by at most `1` away from
`(d - c) * (pts.getLast hne).1` (in particular, for every irrational `x`). -/
theorem millerCover_le_dropLast_add_one {c d : ℚ} {pts : List (ℚ × ℚ)}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·)) (hne : pts ≠ []) {x : ℝ}
    (hx : x ≠ (((d - c) * (pts.getLast hne).1 : ℚ) : ℝ)) :
    millerCover c d pts x ≤ millerCover c d pts.dropLast x + 1 := by
  have hlen : 0 < pts.length := List.length_pos_iff.mpr hne
  set n := pts.length - 1
  have hn : n < pts.length := Nat.sub_lt hlen Nat.one_pos
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · have hdrop : pts.dropLast = [] := List.dropLast_eq_nil_iff.mpr (by omega)
    rw [hdrop, show millerCover c d [] x = 0 from by simp [millerCover_def, millerTest_def]]
    simp only [millerCover_def, millerTest_def, hne, ↓reduceIte,
      millerStageIntervals_def, show pts.length = 1 from by omega, Nat.sub_self, List.range_one,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Set.indicator_apply]
    split_ifs <;> omega
  · have htake : pts.take n = pts.take ((n - 1) + 1) := by congr 1; omega
    have htest := millerTest_take c d pts (by omega : n - 1 < pts.length)
    have htake_range : (List.range pts.length).take (n - 1 + 1) = List.range n := by
      rw [List.take_range, Nat.min_eq_left (by omega)]; congr 1; omega
    have hrhs_range : List.range pts.length = List.range n ++ [n] := by
      rw [show pts.length = n + 1 from (Nat.sub_add_cancel hlen).symm, List.range_succ]
    rw [List.dropLast_eq_take, show pts.length - 1 = n from rfl, htake]
    simp only [millerCover_def]
    rw [htest, show millerTest c d pts = millerStageIntervals c d pts n from by
      simp [millerTest_def, hne, n]]
    simp only [millerStageIntervals_def]
    rw [← List.map_take, htake_range, hrhs_range, List.map_append, List.map_singleton]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hlast_zero :
        (Set.Icc ((millerPairInterval c d (pts.getD n (0, 0))
          (pts.getD (millerRightIdx c d pts n n) (0, 0))).1 : ℝ)
          ((millerPairInterval c d (pts.getD n (0, 0))
          (pts.getD (millerRightIdx c d pts n n) (0, 0))).2 : ℝ)).indicator
          (fun _ ↦ (1 : ℕ)) x = 0 := by
      rw [millerRightIdx_of_le c d pts le_rfl]
      simp only [millerPairInterval_eq, Set.indicator_apply, Set.mem_Icc]
      split_ifs with hmem
      · exfalso; apply hx
        have hdiff := millerGamma_sub_millerDelta c d (pts.getD n (0, 0))
        have h1 : (pts.getD n (0, 0)).1 = (pts.getLast hne).1 := by
          rw [List.getD_eq_getElem _ _ hn, List.getLast_eq_getElem]
        rw [← h1]
        have heq1 :
            ((millerGamma c (pts.getD n (0, 0)) - millerDelta d (pts.getD n (0, 0)) : ℚ) : ℝ) =
            (((d - c) * (pts.getD n (0, 0)).1 : ℚ) : ℝ) := by exact_mod_cast hdiff
        linarith
      · rfl
    rw [hlast_zero, add_zero]
    simp only [List.map_map, Function.comp_def, list_map_range_sum]
    have hdiff_split :
        ∑ i ∈ Finset.range n,
          (Set.Icc ((millerPairInterval c d (pts.getD i (0, 0))
            (pts.getD (millerRightIdx c d pts n i) (0, 0))).1 : ℝ)
            ((millerPairInterval c d (pts.getD i (0, 0))
            (pts.getD (millerRightIdx c d pts n i) (0, 0))).2 : ℝ)).indicator
            (fun _ ↦ (1 : ℕ)) x =
        ∑ i ∈ Finset.range n,
          ((Set.Icc ((millerPairInterval c d (pts.getD i (0, 0))
            (pts.getD (millerRightIdx c d pts (n - 1) i) (0, 0))).1 : ℝ)
            ((millerPairInterval c d (pts.getD i (0, 0))
            (pts.getD (millerRightIdx c d pts (n - 1) i) (0, 0))).2 : ℝ)).indicator
            (fun _ ↦ (1 : ℕ)) x +
          (millerDiffInterval c d pts n i).indicator (fun _ ↦ (1 : ℕ)) x) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgm := millerGamma_rightIdx_mono hc hsort (by omega : n - 1 ≤ n) hn i
      have hgm0 := millerGamma_rightIdx_mono hc hsort (Nat.zero_le (n - 1)) (by omega) i
      simp only [millerRightIdx_zero, ptGamma_eq] at hgm hgm0
      have hdiff := millerGamma_sub_millerDelta c d (pts.getD i (0, 0))
      have ha_le_b :
          (((d - c) * (pts.getD i (0, 0)).1 : ℚ) : ℝ) ≤
            ((millerGamma c (pts.getD (millerRightIdx c d pts (n - 1) i) (0, 0)) -
              millerDelta d (pts.getD i (0, 0)) : ℚ) : ℝ) := by
        exact_mod_cast (by linarith :
          (d - c) * (pts.getD i (0, 0)).1 ≤
            millerGamma c (pts.getD (millerRightIdx c d pts (n - 1) i) (0, 0)) -
              millerDelta d (pts.getD i (0, 0)))
      have hb_le_c :
          ((millerGamma c (pts.getD (millerRightIdx c d pts (n - 1) i) (0, 0)) -
            millerDelta d (pts.getD i (0, 0)) : ℚ) : ℝ) ≤
          ((millerGamma c (pts.getD (millerRightIdx c d pts n i) (0, 0)) -
            millerDelta d (pts.getD i (0, 0)) : ℚ) : ℝ) := by
        exact_mod_cast (by linarith :
          millerGamma c (pts.getD (millerRightIdx c d pts (n - 1) i) (0, 0)) -
            millerDelta d (pts.getD i (0, 0)) ≤
          millerGamma c (pts.getD (millerRightIdx c d pts n i) (0, 0)) -
            millerDelta d (pts.getD i (0, 0)))
      simpa [millerPairInterval_eq, millerDiffInterval_def, ptGamma_eq, ptDelta_eq] using
        indicator_Icc_split ha_le_b hb_le_c (x := x)
    rw [hdiff_split, Finset.sum_add_distrib]
    refine Nat.add_le_add_left ?_ _
    by_cases hex : ∃ i ∈ Finset.range n, x ∈ millerDiffInterval c d pts n i
    · obtain ⟨i₀, hi₀_mem, hi₀⟩ := hex
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro j _ hjne
        have hdj := millerDiffInterval_disjoint hc hsort hn_pos hn hjne.symm
        simp [Set.disjoint_left.mp hdj hi₀]
      · intro hi; exact absurd hi₀_mem hi
    · push Not at hex
      rw [Finset.sum_eq_zero]
      · exact Nat.zero_le 1
      · intro j hj; simp [hex j hj]

/-! ### Counterexample to unguarded `claim:k<k<k+1` at `(d - c) * max Q` -/

/-- Counterexample showing that removing the non-endpoint restriction `x ≠ (d - c) * max Q` from
the single-point extension bound makes the upper bound false: at `c = 0`, `d = 1 / 2`,
`pts = [(0, 0), (1 / 2, 1 / 4)]`, and `x = 1 / 4 = (d - c) * (1 / 2)`, `millerCover` jumps from
`0` to `2`. -/
theorem millerCover_dropLast_counterexample :
    let c : ℚ := 0
    let d : ℚ := 1 / 2
    let pts : List (ℚ × ℚ) := [(0, 0), (1 / 2, 1 / 4)]
    let x : ℝ := ((1 / 4 : ℚ) : ℝ)
    c < d ∧ d - c < 1 ∧ (pts.map Prod.fst).Pairwise (· < ·) ∧
      (∀ p ∈ pts, (0 : ℚ) ≤ p.1 ∧ p.1 < 1 ∧ (0 : ℚ) ≤ p.2 ∧ p.2 < 1) ∧
      x ∈ Set.Icc (0 : ℝ) 1 ∧
      millerCover c d pts.dropLast x = 0 ∧ millerCover c d pts x = 2 ∧
      ¬ (millerCover c d pts x ≤ millerCover c d pts.dropLast x + 1) := by
  intro c d pts x
  have h1 : millerCoverRat c d pts.dropLast (1 / 4 : ℚ) = 0 := by
    have hdrop : pts.dropLast = [(0, 0)] := rfl
    rw [hdrop, millerCoverRat_def, millerTest_def]
    simp only [show ([(0, 0)] : List (ℚ × ℚ)) ≠ [] by simp, ↓reduceIte,
      millerStageIntervals_def, List.length_singleton, Nat.sub_self, List.range_one,
      millerRightIdx_zero, List.map_cons, List.map_nil, List.getD_cons_zero,
      millerPairInterval_eq, millerGamma_eq, millerDelta_eq, List.sum_cons, List.sum_nil, add_zero]
    split_ifs with hmem
    · exfalso; rcases hmem with ⟨_, hhi⟩; norm_num [c, d] at hhi
    · rfl
  have h2 : millerCoverRat c d pts (1 / 4 : ℚ) = 2 := by
    have ht0 : millerT0 c pts 1 = none := by
      rw [millerT0_none_iff]
      intro z hz; obtain rfl : z = 0 := by omega
      simp only [ptGamma_eq, millerGamma_eq, pts, List.getD_cons_zero, List.getD_cons_succ]
      norm_num [c]
    have hstart : millerStairStart c pts 1 = 0 := by simp [millerStairStart_def, ht0]
    have hstair : millerStair c d pts 1 = [(0, 0)] := by
      rw [millerStair_def, hstart]; dsimp only
      rw [Nat.sub_zero, millerStairAux_succ]
      simp only [Nat.zero_lt_one, ↓reduceIte, Nat.sub_self, rangeMin_zero, rangeMax_zero,
        millerStairAux_zero]
    have hr0 : millerRightIdx c d pts 1 0 = 1 := by
      simp [millerRightIdx_succ, hstair, stairLookup_cons_eq]
    have hr1 : millerRightIdx c d pts 1 1 = 1 := by
      simp [millerRightIdx_succ, hstair, stairLookup_cons_eq, stairLookup_nil, millerRightIdx_zero]
    rw [millerCoverRat_def, millerTest_def]
    simp only [pts, show ([(0, 0), (1 / 2, 1 / 4)] : List (ℚ × ℚ)) ≠ [] by simp, ↓reduceIte,
      millerStageIntervals_def, List.length_cons, List.length_nil,
      show 2 - 1 = 1 from rfl, show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil,
      hr0, hr1, List.getD_cons_zero, List.getD_cons_succ, millerPairInterval_eq,
      millerGamma_eq, millerDelta_eq, List.sum_cons, List.sum_nil, add_zero]
    split_ifs with h0 h1
    · rfl
    · exfalso; apply h1; norm_num [c, d]
    · exfalso; apply h0; norm_num [c, d]
    · exfalso; apply h0; norm_num [c, d]
  have hc1 : millerCover c d pts.dropLast x = 0 := by
    rw [show x = ((1 / 4 : ℚ) : ℝ) from rfl, millerCover_ratCast, h1]
  have hc2 : millerCover c d pts x = 2 := by
    rw [show x = ((1 / 4 : ℚ) : ℝ) from rfl, millerCover_ratCast, h2]
  have hsort : (pts.map Prod.fst).Pairwise (· < ·) :=
    List.Pairwise.cons (fun b hb ↦ by rw [List.mem_singleton.mp hb]; norm_num)
      (List.Pairwise.cons (fun _ h ↦ absurd h List.not_mem_nil) List.Pairwise.nil)
  refine ⟨by norm_num, by norm_num, hsort, ?_, ⟨by norm_num, by norm_num⟩, hc1, hc2, ?_⟩
  · intro p hp; simp only [pts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  · rw [hc1, hc2]; omega

/-- Finset-level counterexample for single-point extension on a monotone rational function
`g : q ↦ q / 2` mapping `[0, 1)` to `[0, 1)` and `Q = {0, 1 / 2}` at
`p = 1 / 4 = (d - c) * max Q ∈ [0, 1]`. -/
theorem millerCoverset_dropLast_counterexample :
    let c : ℚ := 0
    let d : ℚ := 1 / 2
    let g : ℚ → ℚ := fun q ↦ q / 2
    let Q : Finset ℚ := {0, 1 / 2}
    let Q_sub : Finset ℚ := Q \ {Q.max' (by simp [Q])}
    let p : ℝ := ((1 / 4 : ℚ) : ℝ)
    c < d ∧ d - c < 1 ∧ Monotone g ∧ (∀ q : ℚ, 0 ≤ q → q < 1 → 0 ≤ g q ∧ g q < 1) ∧
      p ∈ Set.Icc (0 : ℝ) 1 ∧ millerCoverset c d g Q_sub p = 0 ∧
      millerCoverset c d g Q p = 2 ∧
      ¬ (millerCoverset c d g Q p ≤ millerCoverset c d g Q_sub p + 1) := by
  intro c d g Q Q_sub p
  have hsortQ : Q.sort (· ≤ ·) = [0, 1 / 2] := by
    dsimp only [Q]
    rw [Finset.sort_insert (r := (· ≤ ·)) (a := (0 : ℚ)) (s := ({1 / 2} : Finset ℚ))
      (fun b hb ↦ by rw [Finset.mem_singleton.mp hb]; norm_num) (by simp), Finset.sort_singleton]
  have hmax : Q.max' (by simp [Q]) = 1 / 2 := by
    refine le_antisymm (Finset.max'_le Q (by simp [Q]) (1 / 2) fun x hx ↦ ?_)
      (Finset.le_max' Q (1 / 2) (by simp [Q]))
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num
  have hsub : Q_sub = {0} := by
    ext q; simp only [Q_sub, Q, hmax, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hq, hne⟩ ↦ hq.resolve_right hne, fun hq ↦ ⟨Or.inl hq, by rw [hq]; norm_num⟩⟩
  have hsortSub : Q_sub.sort (· ≤ ·) = [0] := by rw [hsub, Finset.sort_singleton]
  have hS1 : sampleOfFinset g Q = [(0, 0), (1 / 2, 1 / 4)] := by
    rw [sampleOfFinset_def, hsortQ]; simp only [List.map_cons, List.map_nil, g]; norm_num
  have hS2 : sampleOfFinset g Q_sub = [(0, 0)] := by
    rw [sampleOfFinset_def, hsortSub]; simp [g]
  have hex := millerCover_dropLast_counterexample
  have hcv1 : millerCoverset c d g Q_sub p = 0 := by
    rw [millerCoverset_def, hS2]; exact hex.2.2.2.2.2.1
  have hcv2 : millerCoverset c d g Q p = 2 := by
    rw [millerCoverset_def, hS1]; exact hex.2.2.2.2.2.2.1
  refine ⟨by norm_num, by norm_num, fun a b hab ↦ by dsimp [g]; linarith,
    fun q hq0 hq1 ↦ ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩,
    hex.2.2.2.2.1, hcv1, hcv2, by rw [hcv1, hcv2]; omega⟩

end Papers.arxiv_2407_14445
