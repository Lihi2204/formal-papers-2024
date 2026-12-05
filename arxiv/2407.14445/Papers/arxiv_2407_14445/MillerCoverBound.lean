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
public import Papers.arxiv_2407_14445.MillerMeasure
public import Papers.arxiv_2407_14445.MillerCover
public import Papers.arxiv_2407_14445.MillerSublist
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Data.List.GetD

/-!
# Post-Threshold Prefix Stabilization and General Coverall Upper Bound

This module formalizes post-`p` prefix stabilization
and the general `coverall ≤ coverset + 1` bound at irrational points from Section 2.2 of
`arXiv:2407.14445` under standard Lean
axioms.

## Main declarations

- `millerCover_take_eq_of_ne_after`, `millerCoverset_prefix_eq_of_ne_after`.
- `millerCover_sublist_le_of_lt_add_one`, `millerCoverall_le_millerCoverset_add_one_mul`,
  `millerCoverall_le_millerCoverset_add_one`.

## Source correspondence

- `main.tex` (`arXiv:2407.14445`):
  - `\label{after-p-every-new-covering-is-last}`: `millerCover_take_eq_of_ne_after`,
    `millerCoverset_prefix_eq_of_ne_after`.
  - `\label{general-bound-for-coverall}`: `millerCover_sublist_le_of_lt_add_one`,
    `millerCoverall_le_millerCoverset_add_one_mul`, `millerCoverall_le_millerCoverset_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14445

/-! ### Post-`p` cover stabilization -/

private lemma irrational_ne_rat {p : ℝ} (hp : Irrational p) (r : ℚ) : p ≠ (r : ℝ) :=
  fun h ↦ hp ⟨r, h.symm⟩

private lemma irrational_mul_sub_ne_rat {c d : ℚ} (hc : c < d) {p : ℝ} (hp : Irrational p)
    (r : ℚ) : ((d - c : ℚ) : ℝ) * p ≠ (r : ℝ) := by
  intro h
  have hdc_ne : ((d - c : ℚ) : ℝ) ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr hc.ne')
  have hmul : p * ((d - c : ℚ) : ℝ) = (r : ℝ) := by linarith
  exact hp ⟨r / (d - c), by rw [Rat.cast_div]; exact (eq_div_of_mul_eq hdc_ne hmul).symm⟩

private lemma list_map_range_sum_nat' (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Finset.sum_range_succ]

/-- If `1 ≤ x < pts.length`, `p` is irrational with `p ≤ (pts[x]).1`, and
`millerCover c d (pts.take x) ((d - c) p) ≠ millerCover c d (pts.take (x + 1)) ((d - c) p)`, then
`millerCover c d (pts.take (z + 1)) ((d - c) p) = millerCover c d (pts.take (x + 1)) ((d - c) p)`
for every `z` with `x ≤ z < pts.length`. -/
theorem millerCover_take_eq_of_ne_after {c d : ℚ} {pts : List (ℚ × ℚ)}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    {x : ℕ} (hx1 : 1 ≤ x) (hx : x < pts.length)
    {p : ℝ} (hp : Irrational p) (hpx : p ≤ ((pts.getD x (0, 0)).1 : ℝ))
    (hne_x : millerCover c d (pts.take x) (((d - c : ℚ) : ℝ) * p) ≠
      millerCover c d (pts.take (x + 1)) (((d - c : ℚ) : ℝ) * p)) :
    ∀ z, x ≤ z → z < pts.length →
      millerCover c d (pts.take (z + 1)) (((d - c : ℚ) : ℝ) * p) =
        millerCover c d (pts.take (x + 1)) (((d - c : ℚ) : ℝ) * p) := by
  set ep : ℝ := ((d - c : ℚ) : ℝ) * p
  have hep_ne : ∀ r : ℚ, ep ≠ (r : ℝ) := irrational_mul_sub_ne_rat hc hp
  obtain ⟨h, hh, hmem_x⟩ := exists_stair_mem_diffInterval_of_cover_ne hc hsort
    (by omega : 0 < x) hx (hep_ne _) hne_x
  set s_h := (millerStair c d pts x)[h].1
  set t_h := (millerStair c d pts x)[h].2
  have hbx := stair_mem_bounds hc hsort (by omega : 0 < x) hx hh hmem_x
  have hspec_x := millerStair_spec hc hsort (by omega : 0 < x) hx
  have hsh_lt_x : s_h < x := by
    have := (hspec_x.2.1 h hh).2.1; have := (hspec_x.2.1 h hh).2.2.1; omega
  intro z hxz hz
  induction z, hxz using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih (by omega)]
    by_contra hne_y
    set y := m + 1
    have hxy : x < y := by omega
    obtain ⟨i, hi, hmem_y⟩ := exists_stair_mem_diffInterval_of_cover_ne hc hsort
      (by omega : 0 < y) hz (hep_ne _) (Ne.symm hne_y)
    set s'_i := (millerStair c d pts y)[i].1
    set t'_i := (millerStair c d pts y)[i].2
    have hby := stair_mem_bounds hc hsort (by omega : 0 < y) hz hi hmem_y
    have hspec_y := millerStair_spec hc hsort (by omega : 0 < y) hz
    have hs'_lt_y : s'_i < y := by
      have := (hspec_y.2.1 i hi).2.1; have := (hspec_y.2.1 i hi).2.2.1; omega
    have hs'_lt_x : s'_i < x := by
      have hdc : (0 : ℝ) < ((d - c : ℚ) : ℝ) := by exact_mod_cast sub_pos.mpr hc
      have hqs'_lt_ep : (((d - c) * (pts.getD s'_i (0, 0)).1 : ℚ) : ℝ) < ep :=
        lt_of_le_of_ne (hby.1.trans hby.2.1.le) (hep_ne _).symm
      have hqs'_lt_p : ((pts.getD s'_i (0, 0)).1 : ℝ) < p := by
        rw [Rat.cast_mul] at hqs'_lt_ep
        exact (mul_lt_mul_iff_of_pos_left hdc).mp hqs'_lt_ep
      have hqs'_lt_qx : (pts.getD s'_i (0, 0)).1 < (pts.getD x (0, 0)).1 :=
        Rat.cast_lt.mp (hqs'_lt_p.trans_le hpx)
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · exact lt_irrefl _ hqs'_lt_qx
      · exact lt_irrefl _ (hqs'_lt_qx.trans (pairwise_fst_lt hsort hgt (by omega)))
    rcases lt_trichotomy s_h s'_i with hlt1 | heq12 | hgt3
    · -- Case 1: s_h < s'_i < x
      have hds_lt : ptDelta d pts s_h < ptDelta d pts s'_i :=
        (hspec_x.2.1 h hh).2.2.2.2.2.1 s'_i hlt1 hs'_lt_x
      have hlo_y_gt : s_h < millerStairLo c d pts y i := by
        by_contra hle
        have hds'_le := (hspec_y.2.1 i hi).2.2.2.2.1 s_h (not_lt.mp hle) (by omega)
        linarith
      by_cases hi0 : i = 0
      · simp only [millerStairLo_def, hi0, ↓reduceIte, millerStairStart_def] at hlo_y_gt
        cases ht0' : millerT0 c pts y with
        | none => simp [ht0'] at hlo_y_gt
        | some t₀' =>
          simp only [ht0'] at hlo_y_gt
          obtain ⟨_, hgt_y, hle_y⟩ := (millerT0_some_iff c pts y t₀').mp ht0'
          have ht₀'_lt_x : t₀' < x := by
            have h1 : millerStairStart c pts y ≤ s'_i :=
              stair_fst_ge_stairStart hc hsort (by omega : 0 < y) hz hi
            simp only [millerStairStart_def, ht0'] at h1
            exact (Nat.lt_of_succ_le h1).trans hs'_lt_x
          have hgx_le_gy : ptGamma c pts x ≤ ptGamma c pts y :=
            hle_y x (by omega) hxy
          have hlo_x_le_sh : millerStairStart c pts x ≤ s_h :=
            stair_fst_ge_stairStart hc hsort (by omega : 0 < x) hx hh
          have hlo_x_le_t0' : millerStairStart c pts x ≤ t₀' := by
            have : s_h < t₀' + 1 := hlo_y_gt
            omega
          have hgt₀'_le_gx : ptGamma c pts t₀' ≤ ptGamma c pts x :=
            ptGamma_le_of_stairStart_le hlo_x_le_t0' ht₀'_lt_x
          linarith
      · have hiprev : i - 1 < (millerStair c d pts y).length := by omega
        simp only [millerStairLo_def, hi0, ↓reduceIte,
          List.getD_eq_getElem _ _ hiprev] at hlo_y_gt
        set t'_prev := (millerStair c d pts y)[i - 1].2
        have ht'_lt_x : t'_prev < x := by
          have hstep := (hspec_y.2.2.1 (i - 1) (by omega)).2.1
          have heq' : i - 1 + 1 = i := by omega
          simp only [heq'] at hstep
          omega
        have hgx_lt_t' : ptGamma c pts x < ptGamma c pts t'_prev :=
          (hspec_y.2.1 (i - 1) hiprev).2.2.2.2.2.2.2.1 x ht'_lt_x hxy
        have hlo_x_le_sh : millerStairStart c pts x ≤ s_h :=
          stair_fst_ge_stairStart hc hsort (by omega : 0 < x) hx hh
        have hlo_x_le_t' : millerStairStart c pts x ≤ t'_prev := by
          have : s_h < t'_prev + 1 := hlo_y_gt
          omega
        have hgt'_le_gx : ptGamma c pts t'_prev ≤ ptGamma c pts x :=
          ptGamma_le_of_stairStart_le hlo_x_le_t' ht'_lt_x
        linarith
    · -- Case 2: s_h = s'_i < x
      have hgm := millerGamma_rightIdx_mono hc hsort (by omega : x ≤ y - 1)
        (by omega : y - 1 < pts.length) s_h
      rw [millerRightIdx_of_mem_stair hc hsort (by omega : 0 < x) hx hh] at hgm
      have hr_y1 : millerRightIdx c d pts (y - 1) s_h = t'_i := by
        have hpred := millerRightIdx_pred_of_mem_stair hc hsort (by omega : 0 < y) hz hi
        simpa [heq12] using hpred
      rw [hr_y1] at hgm
      have hcontra : ep < ep := by
        have hub_x : ep ≤ ((ptGamma c pts
            (if h = 0 then x else ((millerStair c d pts x).getD (h - 1) (0, 0)).2) -
            ptDelta d pts s_h : ℚ) : ℝ) := hbx.2.2.1
        have h1 : ptGamma c pts
            (if h = 0 then x else ((millerStair c d pts x).getD (h - 1) (0, 0)).2) -
            ptDelta d pts s_h ≤ ptGamma c pts t'_i - ptDelta d pts s'_i := by
          have hd_eq : ptDelta d pts s_h = ptDelta d pts s'_i := congrArg (ptDelta d pts) heq12
          linarith
        have h2 : ((ptGamma c pts
            (if h = 0 then x else ((millerStair c d pts x).getD (h - 1) (0, 0)).2) -
            ptDelta d pts s_h : ℚ) : ℝ) ≤
            ((ptGamma c pts t'_i - ptDelta d pts s'_i : ℚ) : ℝ) := by exact_mod_cast h1
        exact hub_x.trans_lt (h2.trans_lt hby.2.1)
      exact lt_irrefl _ hcontra
    · -- Case 3: s'_i < s_h < x
      have hds'_lt : ptDelta d pts s'_i < ptDelta d pts s_h :=
        (hspec_y.2.1 i hi).2.2.2.2.2.1 s_h hgt3 (by omega)
      have hgx_le_t' : ptGamma c pts x ≤ ptGamma c pts t'_i :=
        (hspec_y.2.1 i hi).2.2.2.2.2.2.1 x (by omega) hxy
      have hcontra : ep < ep := by
        refine hbx.2.2.2.trans_lt (lt_of_lt_of_le ?_ hby.2.1.le)
        exact_mod_cast (by linarith :
          ptGamma c pts x - ptDelta d pts s_h < ptGamma c pts t'_i - ptDelta d pts s'_i)
      exact lt_irrefl _ hcontra

/-- Finset version of post-`p` prefix stabilization: if `1 ≤ x < Q.card`, `p` is irrational with
`p ≤ q_x`, and `coverset_{Q_{x-1}}((d - c) p) ≠ coverset_{Q_x}((d - c) p)`, then
`coverset_{Q_z}((d - c) p) = coverset_{Q_x}((d - c) p)` for all `x ≤ z < Q.card`. -/
theorem millerCoverset_prefix_eq_of_ne_after {c d : ℚ} (hc : c < d) (g : ℚ → ℚ) (Q : Finset ℚ)
    {x : ℕ} (hx1 : 1 ≤ x) (hx : x < Q.card)
    {p : ℝ} (hp : Irrational p)
    (hpx : p ≤ (((Q.sort (· ≤ ·))[x]'(by simpa using hx) : ℚ) : ℝ))
    (hne : millerCoverset c d g (((Q.sort (· ≤ ·)).take x).toFinset) (((d - c : ℚ) : ℝ) * p) ≠
      millerCoverset c d g (((Q.sort (· ≤ ·)).take (x + 1)).toFinset)
        (((d - c : ℚ) : ℝ) * p)) :
    ∀ z, x ≤ z → z < Q.card →
      millerCoverset c d g (((Q.sort (· ≤ ·)).take (z + 1)).toFinset)
          (((d - c : ℚ) : ℝ) * p) =
        millerCoverset c d g (((Q.sort (· ≤ ·)).take (x + 1)).toFinset)
          (((d - c : ℚ) : ℝ) * p) := by
  rw [millerCoverset_def, millerCoverset_def,
    sampleOfFinset_take_eq, sampleOfFinset_take_eq] at hne
  have hlen : (sampleOfFinset g Q).length = Q.card := by simp [sampleOfFinset_def]
  have hgetx : ((sampleOfFinset g Q).getD x (0, 0)).1 =
      (Q.sort (· ≤ ·))[x]'(by simpa using hx) := by
    rw [List.getD_eq_getElem _ _ (by omega : x < (sampleOfFinset g Q).length)]
    simp [sampleOfFinset_def]
  intro z hxz hz
  rw [millerCoverset_def, millerCoverset_def, sampleOfFinset_take_eq, sampleOfFinset_take_eq]
  exact millerCover_take_eq_of_ne_after hc (sampleOfFinset_pairwise_fst_lt g Q) hx1 (hlen ▸ hx)
    hp (hgetx ▸ hpx) hne z hxz (hlen ▸ hz)

/-! ### General coverall upper bound -/

/-- List-level general coverall upper bound: for any sorted sample list `pts`, sublist `H`, and
irrational `p`, `millerCover c d H ((d - c) p) ≤ millerCover c d pts ((d - c) p) + 1`. -/
theorem millerCover_sublist_le_of_lt_add_one {c d : ℚ} (hc : c < d)
    {pts H : List (ℚ × ℚ)} (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    (hsub : List.Sublist H pts) {p : ℝ} (hp : Irrational p) :
    millerCover c d H (((d - c : ℚ) : ℝ) * p) ≤
      millerCover c d pts (((d - c : ℚ) : ℝ) * p) + 1 := by
  set ep : ℝ := ((d - c : ℚ) : ℝ) * p
  have hdc : (0 : ℝ) < ((d - c : ℚ) : ℝ) := by exact_mod_cast sub_pos.mpr hc
  by_cases hall_gt : ∀ q ∈ pts, p < (q.1 : ℝ)
  · have hcovH : millerCover c d H ep = 0 := by
      rw [millerCover_def, millerTest_def]
      split_ifs with hH0
      · simp
      · simp only [millerStageIntervals_def, List.map_map, Function.comp_def,
          list_map_range_sum_nat']
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hil : i < H.length := Finset.mem_range.mp hi
        simp only [Set.indicator_apply, Set.mem_Icc, millerPairInterval_eq]
        rw [ite_eq_right_iff.mpr]
        rintro ⟨h1, _⟩
        have hqi_p : p < ((H.getD i (0, 0)).1 : ℝ) := by
          rw [List.getD_eq_getElem _ _ hil]
          exact hall_gt _ (hsub.mem (List.getElem_mem hil))
        have hlt_ep : ep < (((d - c) * (H.getD i (0, 0)).1 : ℚ) : ℝ) := by
          simpa only [ep, Rat.cast_mul] using mul_lt_mul_of_pos_left hqi_p hdc
        linarith
    omega
  · push Not at hall_gt
    obtain ⟨q₀, hq₀_mem, hq₀_le⟩ := hall_gt
    let Q : ℕ → Prop := fun idx ↦ ∃ hidx : idx < pts.length, ((pts[idx]).1 : ℝ) < p
    have hex_j : ∃ idx ≤ pts.length, Q idx := by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hq₀_mem
      exact ⟨idx, le_of_lt hidx, hidx, lt_of_le_of_ne hq₀_le (irrational_ne_rat hp _).symm⟩
    set j := Nat.findGreatest Q pts.length
    have hj_spec : Q j :=
      Nat.findGreatest_spec (P := Q) hex_j.choose_spec.1 hex_j.choose_spec.2
    obtain ⟨hj_lt, hj_p⟩ := hj_spec
    have hj_max : ∀ idx, j < idx → idx ≤ pts.length → ¬ Q idx :=
      fun idx hlt hle ↦ Nat.findGreatest_is_greatest (P := Q) hlt hle
    have hp_lt_after : ∀ idx, j < idx → idx < pts.length → p < ((pts.getD idx (0, 0)).1 : ℝ) := by
      intro idx h1 h2
      have hnot := hj_max idx h1 (le_of_lt h2)
      rw [List.getD_eq_getElem _ _ h2]
      have hge : ((pts[idx]).1 : ℝ) ≤ p → False := fun hle ↦ hnot ⟨h2,
        lt_of_le_of_ne hle (irrational_ne_rat hp _).symm⟩
      exact not_le.mp hge
    -- Split `H` into prefix `H₁ = H.filter (·.1 ≤ pts[j].1)` and suffix `H₂`
    set qj := (pts.getD j (0, 0)).1
    set H₁ := H.filter fun pt ↦ decide (pt.1 ≤ qj)
    set H₂ := H.filter fun pt ↦ decide (qj < pt.1)
    have hH_split : H = H₁ ++ H₂ := by
      have hHsort : (H.map Prod.fst).Pairwise (· < ·) := hsort.sublist (hsub.map _)
      dsimp only [H₁, H₂]
      clear hsub hsort hj_lt hj_p hj_max hp_lt_after hex_j q₀ hq₀_mem hq₀_le H₁ H₂
      induction H with
      | nil => simp
      | cons a t ih =>
        have ht_sort : (t.map Prod.fst).Pairwise (· < ·) := (List.pairwise_cons.mp hHsort).2
        have ha_lt : ∀ b ∈ t, a.1 < b.1 := fun b hb ↦
          (List.pairwise_cons.mp hHsort).1 b.1 (List.mem_map.mpr ⟨b, hb, rfl⟩)
        by_cases ha : a.1 ≤ qj
        · rw [List.filter_cons_of_pos (by simp [ha]),
            List.filter_cons_of_neg (by simp [not_lt.mpr ha]), List.cons_append, ← ih ht_sort]
        · have ha_gt : qj < a.1 := not_le.mp ha
          have ht_none : t.filter (fun pt ↦ decide (pt.1 ≤ qj)) = [] :=
            List.filter_eq_nil_iff.mpr fun b hb ↦ by
              simp only [decide_eq_true_eq, not_le]; exact ha_gt.trans (ha_lt b hb)
          have ht_all : t.filter (fun pt ↦ decide (qj < pt.1)) = t :=
            List.filter_eq_self.mpr fun b hb ↦ by
              simp only [decide_eq_true_eq]; exact ha_gt.trans (ha_lt b hb)
          rw [List.filter_cons_of_neg (by simp [ha]),
            List.filter_cons_of_pos (by simp [ha_gt]), ht_none, ht_all, List.nil_append]
    have hH₁_sub : List.Sublist H₁ (pts.take (j + 1)) := by
      have hsub_ad : List.Sublist H (pts.take (j + 1) ++ pts.drop (j + 1)) := by
        simpa only [List.take_append_drop] using hsub
      rcases List.sublist_append_iff.mp hsub_ad with ⟨L₁, L₂, rfl, hL₁, hL₂⟩
      have hL₁_all : L₁.filter (fun pt ↦ decide (pt.1 ≤ qj)) = L₁ := by
        rw [List.filter_eq_self]
        intro pt hpt
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (hL₁.mem hpt)
        rw [List.getElem_take] at heq
        have hidx_le : idx ≤ j := by simp [List.length_take] at hidx; omega
        simp only [decide_eq_true_eq, ← heq, qj, List.getD_eq_getElem _ _ hj_lt]
        rcases eq_or_lt_of_le hidx_le with rfl | hlt_idx
        · exact le_rfl
        · have hlt_f := pairwise_fst_lt hsort hlt_idx hj_lt
          simp only [List.getD_eq_getElem _ _ (by omega : idx < pts.length),
            List.getD_eq_getElem _ _ hj_lt] at hlt_f
          exact hlt_f.le
      have hL₂_none : L₂.filter (fun pt ↦ decide (pt.1 ≤ qj)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro pt hpt
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (hL₂.mem hpt)
        rw [List.getElem_drop] at heq
        have hidx_lt : j + 1 + idx < pts.length := by simp [List.length_drop] at hidx; omega
        have hgt := pairwise_fst_lt hsort (by omega : j < j + 1 + idx) hidx_lt
        simp only [decide_eq_true_eq, not_le, ← heq, qj,
          List.getD_eq_getElem _ _ hj_lt, List.getD_eq_getElem _ _ hidx_lt] at hgt ⊢
        exact hgt
      simpa only [H₁, List.filter_append, hL₁_all, hL₂_none, List.append_nil] using hL₁
    have hcov_H₁ : millerCover c d H₁ ep ≤ millerCover c d pts ep := by
      have hj_p' : ((pts.getD j (0, 0)).1 : ℝ) < p := by
        simpa only [List.getD_eq_getElem _ _ hj_lt] using hj_p
      have h1 := millerCover_sublist_le_of_lt hc hp
        (by rw [List.map_take]; exact hsort.sublist (List.take_sublist _ _)) hH₁_sub
        fun q hq ↦ by
          obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hq
          rw [List.getElem_take] at heq
          have hidx_le : idx ≤ j := by simp [List.length_take] at hidx; omega
          rcases eq_or_lt_of_le hidx_le with rfl | hlt_idx
          · simpa [heq] using hj_p
          · have := pairwise_fst_lt hsort hlt_idx hj_lt
            have hlt_r : ((pts.getD idx (0, 0)).1 : ℝ) < ((pts.getD j (0, 0)).1 : ℝ) :=
              Rat.cast_lt.mpr this
            have h1' : ((pts[idx].1 : ℚ) : ℝ) < p := by
              simpa only [List.getD_eq_getElem _ _ (by omega : idx < pts.length)] using
                hlt_r.trans hj_p'
            rwa [← heq]
      exact h1.trans (by
        simpa only [List.take_length] using
          millerCover_take_mono hc hsort (by omega : j + 1 ≤ pts.length) le_rfl ep)
    by_cases hle_H₁ : millerCover c d H ep ≤ millerCover c d H₁ ep
    · omega
    · push Not at hle_H₁
      have hHsort : (H.map Prod.fst).Pairwise (· < ·) := hsort.sublist (hsub.map _)
      have hH₁_len_lt : H₁.length < H.length := by
        by_contra hge
        have hH₂_nil : H₂ = [] := by
          have hlen_sp : H.length = H₁.length + H₂.length := by
            simpa only [List.length_append] using congrArg List.length hH_split
          exact List.eq_nil_of_length_eq_zero (by omega)
        have hH_eq_H₁ : H = H₁ := by simpa [hH₂_nil] using hH_split
        rw [hH_eq_H₁] at hle_H₁; exact lt_irrefl _ hle_H₁
      have htake_H₁ : H.take H₁.length = H₁ := by
        rw [hH_split, List.take_left]
      have hex_x : ∃ x, H₁.length ≤ x ∧ x < H.length ∧
          millerCover c d (H.take x) ep ≠ millerCover c d (H.take (x + 1)) ep := by
        by_contra hall_eq
        push Not at hall_eq
        have heq_full : millerCover c d (H.take H₁.length) ep =
            millerCover c d (H.take H.length) ep :=
          millerCover_take_eq_of_step_eq c d H ep (le_of_lt hH₁_len_lt) hall_eq
        rw [htake_H₁, List.take_length] at heq_full
        omega
      set x := Nat.find hex_x
      have hx_spec : H₁.length ≤ x ∧ x < H.length ∧
          millerCover c d (H.take x) ep ≠ millerCover c d (H.take (x + 1)) ep :=
        Nat.find_spec hex_x
      have hx_min : ∀ k < x, ¬ (H₁.length ≤ k ∧ k < H.length ∧
          millerCover c d (H.take k) ep ≠ millerCover c d (H.take (k + 1)) ep) :=
        fun k hk ↦ Nat.find_min hex_x hk
      have hHx_mem_H₂ : H[x]'hx_spec.2.1 ∈ H₂ := by
        have hmem_sp : H[x]'hx_spec.2.1 ∈ H₁ ++ H₂ := hH_split ▸ List.getElem_mem hx_spec.2.1
        rcases List.mem_append.mp hmem_sp with hm1 | hm2
        · exfalso
          obtain ⟨k, hk, heq_k⟩ := List.getElem_of_mem hm1
          have heq_H : H[k]'(hk.trans hH₁_len_lt) = H[x]'hx_spec.2.1 := by
            have := congrArg (fun L ↦ L.getD k (0, 0)) hH_split
            rw [List.getD_append _ _ _ _ hk, List.getD_eq_getElem _ _ hk,
              List.getD_eq_getElem _ _ (hk.trans hH₁_len_lt)] at this
            exact this.trans heq_k
          have hkx_ne : k ≠ x := by omega
          rcases lt_or_gt_of_ne hkx_ne with hlt_kx | hlt_xk
          · have hlt_f := pairwise_fst_lt hHsort hlt_kx hx_spec.2.1
            simp only [List.getD_eq_getElem _ _ (hk.trans hH₁_len_lt),
              List.getD_eq_getElem _ _ hx_spec.2.1, heq_H] at hlt_f
            exact lt_irrefl _ hlt_f
          · have hlt_f := pairwise_fst_lt hHsort hlt_xk (hk.trans hH₁_len_lt)
            simp only [List.getD_eq_getElem _ _ (hk.trans hH₁_len_lt),
              List.getD_eq_getElem _ _ hx_spec.2.1, heq_H] at hlt_f
            exact lt_irrefl _ hlt_f
        · exact hm2
      have hHx_gt_qj : qj < (H[x]'hx_spec.2.1).1 := by
        have := List.mem_filter.mp hHx_mem_H₂
        simpa [H₂] using this.2
      have hp_le_Hx : p ≤ ((H.getD x (0, 0)).1 : ℝ) := by
        have hmem_pts := hsub.mem (List.getElem_mem hx_spec.2.1)
        obtain ⟨idx, hidx, heq_idx⟩ := List.getElem_of_mem hmem_pts
        have hidx_gt_j : j < idx := by
          by_contra hle
          rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt_idx
          · have hqj_eq : qj = (pts[j]).1 := by
              simp only [qj, List.getD_eq_getElem _ _ hj_lt]
            rw [hqj_eq, heq_idx] at hHx_gt_qj
            exact lt_irrefl _ hHx_gt_qj
          · have := pairwise_fst_lt hsort hlt_idx hj_lt
            simp only [qj, List.getD_eq_getElem _ _ hidx, List.getD_eq_getElem _ _ hj_lt,
              heq_idx] at this hHx_gt_qj
            linarith
        have hle := (hp_lt_after idx hidx_gt_j hidx).le
        simpa only [List.getD_eq_getElem _ _ hx_spec.2.1,
          List.getD_eq_getElem _ _ hidx, heq_idx] using hle
      have hx_pos : 1 ≤ x := by
        rcases Nat.eq_zero_or_pos x with hx0 | hx_p
        · exfalso
          have hne0 := hx_spec.2.2
          have hp_le_H0 : p ≤ ((H.getD 0 (0, 0)).1 : ℝ) := by simpa only [hx0] using hp_le_Hx
          rw [hx0] at hne0
          have hH0 : millerCover c d (H.take 0) ep = 0 := by simp [millerCover_def, millerTest_def]
          have hH1 : millerCover c d (H.take 1) ep = 0 := by
            have ht1 : H.take 1 = [H.getD 0 (0, 0)] := by
              cases H with
              | nil => simp at hx_spec
              | cons a t => simp
            rw [ht1]
            simp only [millerCover_def, millerTest_def, List.cons_ne_nil, ↓reduceIte,
              millerStageIntervals_def, List.length_singleton, Nat.sub_self, List.range_one,
              millerRightIdx_zero, List.map_cons, List.map_nil, List.getD_cons_zero,
              millerPairInterval_eq, List.sum_cons, List.sum_nil, add_zero,
              Set.indicator_apply, Set.mem_Icc]
            rw [ite_eq_right_iff.mpr]
            rintro ⟨h1, _⟩
            have hlt_ep : ep < (((d - c) * (H.getD 0 (0, 0)).1 : ℚ) : ℝ) := by
              have hlt_p : p < ((H.getD 0 (0, 0)).1 : ℝ) :=
                lt_of_le_of_ne hp_le_H0 (irrational_ne_rat hp (H.getD 0 (0, 0)).1)
              simpa only [ep, Rat.cast_mul] using mul_lt_mul_of_pos_left hlt_p hdc
            linarith
          exact hne0 (hH0.trans hH1.symm)
        · exact hx_p
      have heq_before : millerCover c d H₁ ep = millerCover c d (H.take x) ep := by
        rw [← htake_H₁]
        refine millerCover_take_eq_of_step_eq c d H ep hx_spec.1 fun u hu1 hu2 ↦ ?_
        by_contra hne_u
        exact hx_min u hu2 ⟨hu1, by omega, hne_u⟩
      have hH_ne : H ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hHx_ne : H.take (x + 1) ≠ [] :=
        List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
      have hHx_sort : ((H.take (x + 1)).map Prod.fst).Pairwise (· < ·) := by
        rw [List.map_take]; exact hHsort.sublist (List.take_sublist _ _)
      have hHx_drop : (H.take (x + 1)).dropLast = H.take x := by
        rw [List.dropLast_eq_take, List.length_take, Nat.min_eq_left (by omega : x + 1 ≤ H.length),
          Nat.add_sub_cancel, List.take_take, Nat.min_eq_left (Nat.le_succ x)]
      have hHx_last : ((H.take (x + 1)).getLast hHx_ne).1 = (H.getD x (0, 0)).1 := by
        rw [List.getLast_eq_getElem hHx_ne, List.getD_eq_getElem _ _ hx_spec.2.1]
        have hlen_t : (H.take (x + 1)).length - 1 = x := by
          rw [List.length_take, Nat.min_eq_left (by omega : x + 1 ≤ H.length)]; omega
        simp only [List.getElem_take]
        congr 2
      have hstep_one : millerCover c d (H.take (x + 1)) ep ≤ millerCover c d (H.take x) ep + 1 := by
        have hup := millerCover_le_dropLast_add_one hc hHx_sort hHx_ne (x := ep)
          (by rw [hHx_last]; exact irrational_mul_sub_ne_rat hc hp _)
        rwa [hHx_drop] at hup
      have hstab := millerCover_take_eq_of_ne_after hc hHsort hx_pos hx_spec.2.1 hp hp_le_Hx
        hx_spec.2.2 (H.length - 1) (by omega) (by omega)
      rw [show H.length - 1 + 1 = H.length by omega, List.take_length] at hstab
      dsimp only [ep] at *
      omega

/-- Scaled general coverall upper bound: for every finite set `Q : Finset ℚ` and irrational `p`,
`coverall_Q((d - c) p) ≤ coverset_Q((d - c) p) + 1`. -/
theorem millerCoverall_le_millerCoverset_add_one_mul {c d : ℚ} (hc : c < d) (g : ℚ → ℚ)
    (Q : Finset ℚ) {p : ℝ} (hp : Irrational p) :
    millerCoverall c d g Q (((d - c : ℚ) : ℝ) * p) ≤
      millerCoverset c d g Q (((d - c : ℚ) : ℝ) * p) + 1 := by
  rw [millerCoverall_def]
  refine Finset.sup_le fun H hH ↦ ?_
  rw [millerCoverset_def, millerCoverset_def]
  exact millerCover_sublist_le_of_lt_add_one hc (sampleOfFinset_pairwise_fst_lt g Q)
    (sublist_sampleOfFinset_of_subset g (Finset.mem_powerset.mp hH)) hp

/-- General coverall upper bound: for every finite set `Q : Finset ℚ` and irrational `p'`,
`coverall_Q(p') ≤ coverset_Q(p') + 1`. -/
theorem millerCoverall_le_millerCoverset_add_one {c d : ℚ} (hc : c < d) (g : ℚ → ℚ)
    (Q : Finset ℚ) {p' : ℝ} (hp' : Irrational p') :
    millerCoverall c d g Q p' ≤ millerCoverset c d g Q p' + 1 := by
  have hdc_ne : (d - c : ℚ) ≠ 0 := sub_ne_zero.mpr hc.ne'
  have hdc_pos : (0 : ℝ) < ((d - c : ℚ) : ℝ) := by exact_mod_cast sub_pos.mpr hc
  set p : ℝ := p' / ((d - c : ℚ) : ℝ)
  have hp_irr : Irrational p := (irrational_div_ratCast_iff.mpr ⟨hdc_ne, hp'⟩)
  have hp_eq : ((d - c : ℚ) : ℝ) * p = p' := mul_div_cancel₀ p' hdc_pos.ne'
  rw [← hp_eq]
  exact millerCoverall_le_millerCoverset_add_one_mul hc g Q hp_irr

end Papers.arxiv_2407_14445
