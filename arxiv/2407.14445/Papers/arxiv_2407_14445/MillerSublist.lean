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
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Data.List.GetD

/-!
# Three-Index Coverage Growth and Sublist Equality Above the Maximum

This module formalizes the prefix-cover and stair-membership helpers together with the three-index
strict coverage growth claim and the equality
`coverset = coverall` above `max Q` from Section 2.2
of `arXiv:2407.14445` under standard Lean axioms.

## Main declarations

- `millerCover_take_mono`, `millerCover_take_eq_of_step_eq`,
  `exists_stair_mem_diffInterval_of_cover_ne`, `stair_mem_bounds`, `stair_fst_ge_stairStart`.
- `millerCover_take_lt_of_between`, `millerCoverset_prefix_lt_of_between`.
- `millerCover_sublist_le_of_lt`, `millerCoverset_eq_millerCoverall_of_max_lt`.

## Source correspondence

- `main.tex` (`arXiv:2407.14445`):
  - `\label{i<j<k-coverage}`: `millerCover_take_lt_of_between`,
    `millerCoverset_prefix_lt_of_between`.
  - `\label{claim:coverset-coincides-coverall}`: `millerCover_sublist_le_of_lt`,
    `millerCoverset_eq_millerCoverall_of_max_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14445

/-! ### Shared prefix-cover, stair-membership, sublist, and irrationality helpers -/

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

private lemma millerCover_singleton_eq_zero {c d : ℚ} {pt : ℚ × ℚ} {x : ℝ}
    (hne : x ≠ (((d - c) * pt.1 : ℚ) : ℝ)) :
    millerCover c d [pt] x = 0 := by
  simp only [millerCover_def, millerTest_def, List.cons_ne_nil, ↓reduceIte,
    millerStageIntervals_def, List.length_singleton, Nat.sub_self, List.range_one,
    millerRightIdx_zero, List.map_cons, List.map_nil, List.getD_cons_zero, millerPairInterval_eq,
    List.sum_cons, List.sum_nil, add_zero, Set.indicator_apply, Set.mem_Icc]
  refine ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ False.elim (hne ?_)
  have hdiff : ((millerGamma c pt - millerDelta d pt : ℚ) : ℝ) =
      (((d - c) * pt.1 : ℚ) : ℝ) := by exact_mod_cast millerGamma_sub_millerDelta c d pt
  linarith

private lemma millerCover_take_succ_eq_sum (c d : ℚ) (pts : List (ℚ × ℚ)) {k : ℕ}
    (hk : k < pts.length) (x : ℝ) :
    millerCover c d (pts.take (k + 1)) x =
      ∑ i ∈ Finset.range (k + 1),
        (Set.Icc ((millerPairInterval c d (pts.getD i (0, 0))
          (pts.getD (millerRightIdx c d pts k i) (0, 0))).1 : ℝ)
          ((millerPairInterval c d (pts.getD i (0, 0))
          (pts.getD (millerRightIdx c d pts k i) (0, 0))).2 : ℝ)).indicator
          (fun _ ↦ (1 : ℕ)) x := by
  rw [millerCover_def, millerTest_take c d pts hk, millerStageIntervals_def, ← List.map_take,
    List.take_range, Nat.min_eq_left (by omega), List.map_map, list_map_range_sum_nat']
  rfl

/-- Prefix monotonicity of `millerCover` along `List.take`. -/
theorem millerCover_take_mono {c d : ℚ} {pts : List (ℚ × ℚ)}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ pts.length) (x : ℝ) :
    millerCover c d (pts.take a) x ≤ millerCover c d (pts.take b) x := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine (ih (by omega)).trans ?_
    have hne : pts.take (m + 1) ≠ [] :=
      List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
    have hsort' : ((pts.take (m + 1)).map Prod.fst).Pairwise (· < ·) := by
      rw [List.map_take]; exact hsort.sublist (List.take_sublist _ _)
    have hdrop : (pts.take (m + 1)).dropLast = pts.take m := by
      rw [List.dropLast_eq_take, List.length_take, Nat.min_eq_left hb, Nat.add_sub_cancel,
        List.take_take, Nat.min_eq_left (Nat.le_succ m)]
    simpa only [hdrop] using millerCover_dropLast_le hc hsort' hne x

/-- Equality of `millerCover` across a `List.take` range when all single steps preserve it. -/
theorem millerCover_take_eq_of_step_eq (c d : ℚ) (pts : List (ℚ × ℚ)) (x : ℝ)
    {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ k, a ≤ k → k < b →
      millerCover c d (pts.take k) x = millerCover c d (pts.take (k + 1)) x) :
    millerCover c d (pts.take a) x = millerCover c d (pts.take b) x := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [ih (fun k hk1 hk2 ↦ hstep k hk1 (Nat.lt_succ_of_lt hk2)), hstep m hm (Nat.lt_succ_self m)]

/-- Any step increment of `millerCover` away from `(d - c) * q_m` lands in some stair
interval `V_{s_h}^m`. -/
theorem exists_stair_mem_diffInterval_of_cover_ne {c d : ℚ} {pts : List (ℚ × ℚ)}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    {m : ℕ} (hm0 : 0 < m) (hm : m < pts.length) {x : ℝ}
    (hx_ne : x ≠ (((d - c) * (pts.getD m (0, 0)).1 : ℚ) : ℝ))
    (hne : millerCover c d (pts.take m) x ≠ millerCover c d (pts.take (m + 1)) x) :
    ∃ h, ∃ hh : h < (millerStair c d pts m).length,
      x ∈ millerDiffInterval c d pts m (millerStair c d pts m)[h].1 := by
  have hlt : millerCover c d (pts.take m) x < millerCover c d (pts.take (m + 1)) x :=
    lt_of_le_of_ne (millerCover_take_mono hc hsort (Nat.le_succ m) (by omega) x) hne
  have hm1 : m - 1 + 1 = m := by omega
  have hcov_m : millerCover c d (pts.take m) x =
      ∑ i ∈ Finset.range m,
        (Set.Icc ((millerPairInterval c d (pts.getD i (0, 0))
          (pts.getD (millerRightIdx c d pts (m - 1) i) (0, 0))).1 : ℝ)
          ((millerPairInterval c d (pts.getD i (0, 0))
          (pts.getD (millerRightIdx c d pts (m - 1) i) (0, 0))).2 : ℝ)).indicator
          (fun _ ↦ (1 : ℕ)) x := by
    simpa only [hm1] using millerCover_take_succ_eq_sum c d pts (by omega : m - 1 < pts.length) x
  rw [hcov_m, millerCover_take_succ_eq_sum c d pts hm, Finset.sum_range_succ _ m] at hlt
  have hlast :
      (Set.Icc ((millerPairInterval c d (pts.getD m (0, 0))
        (pts.getD (millerRightIdx c d pts m m) (0, 0))).1 : ℝ)
        ((millerPairInterval c d (pts.getD m (0, 0))
        (pts.getD (millerRightIdx c d pts m m) (0, 0))).2 : ℝ)).indicator
        (fun _ ↦ (1 : ℕ)) x = 0 := by
    rw [millerRightIdx_of_le c d pts le_rfl]
    simp only [millerPairInterval_eq, Set.indicator_apply, Set.mem_Icc]
    split_ifs with hmem
    · exfalso; apply hx_ne
      have heq1 : ((millerGamma c (pts.getD m (0, 0)) -
          millerDelta d (pts.getD m (0, 0)) : ℚ) : ℝ) =
          (((d - c) * (pts.getD m (0, 0)).1 : ℚ) : ℝ) := by
        exact_mod_cast millerGamma_sub_millerDelta c d (pts.getD m (0, 0))
      linarith
    · rfl
  rw [hlast, add_zero] at hlt
  by_contra hnone
  push Not at hnone
  have hle_sum :
      ∑ i ∈ Finset.range m,
        (Set.Icc ((millerPairInterval c d (pts.getD i (0, 0))
          (pts.getD (millerRightIdx c d pts m i) (0, 0))).1 : ℝ)
          ((millerPairInterval c d (pts.getD i (0, 0))
          (pts.getD (millerRightIdx c d pts m i) (0, 0))).2 : ℝ)).indicator
          (fun _ ↦ (1 : ℕ)) x ≤
      ∑ i ∈ Finset.range m,
        (Set.Icc ((millerPairInterval c d (pts.getD i (0, 0))
          (pts.getD (millerRightIdx c d pts (m - 1) i) (0, 0))).1 : ℝ)
          ((millerPairInterval c d (pts.getD i (0, 0))
          (pts.getD (millerRightIdx c d pts (m - 1) i) (0, 0))).2 : ℝ)).indicator
          (fun _ ↦ (1 : ℕ)) x := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hmem_st : ∃ h, ∃ hh : h < (millerStair c d pts m).length,
        (millerStair c d pts m)[h].1 = i
    · obtain ⟨h, hh, heq_i⟩ := hmem_st
      rw [← heq_i]
      have hnotx := hnone h hh
      simp only [millerDiffInterval_def, Set.mem_Ioc, not_and_or, not_lt, not_le] at hnotx
      have hgm := millerGamma_rightIdx_mono hc hsort (by omega : m - 1 ≤ m) hm
        (millerStair c d pts m)[h].1
      simp only [Set.indicator_apply, Set.mem_Icc, millerPairInterval_eq, ptGamma_eq,
        ptDelta_eq] at hnotx hgm ⊢
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; apply h2
        refine ⟨h1.1, ?_⟩
        rcases hnotx with hle1 | hlt2
        · exact hle1
        · exact absurd h1.2 (not_le.mpr hlt2)
      · exact Nat.zero_le 1
      · exact le_rfl
    · push Not at hmem_st
      have hnot : ∀ p ∈ millerStair c d pts m, p.1 ≠ i := by
        intro p hp; obtain ⟨h, hh, rfl⟩ := List.getElem_of_mem hp; exact hmem_st h hh
      rw [millerRightIdx_eq_pred_of_not_mem hm0 hnot]
  exact not_lt.mpr hle_sum hlt

/-- Endpoint inequalities for a point in the `h`-th stair difference interval `V_{s_h}^j`. -/
theorem stair_mem_bounds {c d : ℚ} {pts : List (ℚ × ℚ)}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    {j h : ℕ} (hj0 : 0 < j) (hj : j < pts.length) (hh : h < (millerStair c d pts j).length)
    {x : ℝ} (hx : x ∈ millerDiffInterval c d pts j (millerStair c d pts j)[h].1) :
    (((d - c) * (pts.getD (millerStair c d pts j)[h].1 (0, 0)).1 : ℚ) : ℝ) ≤
      ((ptGamma c pts (millerStair c d pts j)[h].2 -
        ptDelta d pts (millerStair c d pts j)[h].1 : ℚ) : ℝ) ∧
    ((ptGamma c pts (millerStair c d pts j)[h].2 -
      ptDelta d pts (millerStair c d pts j)[h].1 : ℚ) : ℝ) < x ∧
    x ≤ ((ptGamma c pts
      (if h = 0 then j else ((millerStair c d pts j).getD (h - 1) (0, 0)).2) -
      ptDelta d pts (millerStair c d pts j)[h].1 : ℚ) : ℝ) ∧
    x ≤ ((ptGamma c pts j - ptDelta d pts (millerStair c d pts j)[h].1 : ℚ) : ℝ) := by
  set s := (millerStair c d pts j)[h].1
  set t := (millerStair c d pts j)[h].2
  rw [millerDiffInterval_def, millerRightIdx_pred_of_mem_stair hc hsort hj0 hj hh,
    millerRightIdx_of_mem_stair hc hsort hj0 hj hh, Set.mem_Ioc] at hx
  have hgm0 := millerGamma_rightIdx_mono hc hsort (Nat.zero_le (j - 1)) (by omega) s
  rw [millerRightIdx_zero, millerRightIdx_pred_of_mem_stair hc hsort hj0 hj hh] at hgm0
  have hleft : (((d - c) * (pts.getD s (0, 0)).1 : ℚ) : ℝ) ≤
      ((ptGamma c pts t - ptDelta d pts s : ℚ) : ℝ) := by
    have hdiff := millerGamma_sub_millerDelta c d (pts.getD s (0, 0))
    simp only [ptGamma_eq, ptDelta_eq] at hgm0 ⊢
    exact_mod_cast (by linarith :
      (d - c) * (pts.getD s (0, 0)).1 ≤
        millerGamma c (pts.getD t (0, 0)) - millerDelta d (pts.getD s (0, 0)))
  refine ⟨hleft, hx.1, hx.2, hx.2.trans ?_⟩
  have hspec := (millerStair_spec hc hsort hj0 hj).2.1
  have hhi_le :
      ptGamma c pts (if h = 0 then j else ((millerStair c d pts j).getD (h - 1) (0, 0)).2) ≤
        ptGamma c pts j := by
    split_ifs with hh0
    · exact le_rfl
    · rw [List.getD_eq_getElem _ _ (by omega : h - 1 < (millerStair c d pts j).length)]
      exact (hspec (h - 1) (by omega)).2.2.2.1
  exact_mod_cast sub_le_sub_right hhi_le (ptDelta d pts s)

/-- Every stair index `s_h` at step `j` is at least `millerStairStart c pts j`. -/
theorem stair_fst_ge_stairStart {c d : ℚ} {pts : List (ℚ × ℚ)}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    {j h : ℕ} (hj0 : 0 < j) (hj : j < pts.length) (hh : h < (millerStair c d pts j).length) :
    millerStairStart c pts j ≤ (millerStair c d pts j)[h].1 := by
  have hspec := (millerStair_spec hc hsort hj0 hj).2.1
  induction h with
  | zero => simpa [millerStairLo_def] using (hspec 0 hh).1
  | succ k ih =>
    have hk : k < (millerStair c d pts j).length := Nat.lt_of_succ_lt hh
    have h1 := ih hk; have h2 := (hspec k hk).2.1; have h3 := (hspec (k + 1) hh).1
    simp only [millerStairLo_def, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      List.getD_eq_getElem _ _ hk] at h3
    omega

private lemma sublist_append_singleton {α : Type*} {H L : List α} {a : α}
    (h : List.Sublist H (L ++ [a])) :
    List.Sublist H L ∨ ∃ H', H = H' ++ [a] ∧ List.Sublist H' L := by
  rcases List.sublist_append_iff.mp h with ⟨L₁, L₂, rfl, hL₁, hL₂⟩
  cases hL₂ with
  | cons _ hnil =>
    obtain rfl := List.sublist_nil.mp hnil
    exact Or.inl (by simpa using hL₁)
  | cons_cons _ hnil =>
    obtain rfl := List.sublist_nil.mp hnil
    exact Or.inr ⟨L₁, rfl, hL₁⟩

/-! ### Three-index strict coverage growth -/

/-- Three-index strict coverage growth: if `i < j < k < pts.length`, `(pts[k]).1 < p`, and
`(d - c) p < min(γ_i - δ_j, γ_k - δ_j)`, then
`millerCover c d (pts.take (i + 1)) ((d - c) p)` is strictly less than
`millerCover c d (pts.take (k + 1)) ((d - c) p)`. -/
theorem millerCover_take_lt_of_between {c d : ℚ} {pts : List (ℚ × ℚ)}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < pts.length)
    {p : ℝ} (hkp : ((pts.getD k (0, 0)).1 : ℝ) < p)
    (hbi : ((d - c : ℚ) : ℝ) * p < ((ptGamma c pts i - ptDelta d pts j : ℚ) : ℝ))
    (hbk : ((d - c : ℚ) : ℝ) * p < ((ptGamma c pts k - ptDelta d pts j : ℚ) : ℝ)) :
    millerCover c d (pts.take (i + 1)) (((d - c : ℚ) : ℝ) * p) <
      millerCover c d (pts.take (k + 1)) (((d - c : ℚ) : ℝ) * p) := by
  set ep : ℝ := ((d - c : ℚ) : ℝ) * p
  set s : ℕ := rangeMin (ptDelta d pts) (i + 1) (k - 1 - (i + 1))
  have hs_spec := rangeMin_spec (ptDelta d pts) (i + 1) (k - 1 - (i + 1))
  have his : i < s := by omega
  have hsk : s < k := by omega
  have hds_le : ptDelta d pts s ≤ ptDelta d pts j :=
    hs_spec.2.2.1 j (by omega) (by omega)
  set i' : ℕ := rangeMax (ptGamma c pts) i (s - 1 - i)
  have hi'_spec := rangeMax_spec (ptGamma c pts) i (s - 1 - i)
  have hii' : i ≤ i' := hi'_spec.1
  have hi's : i' < s := by omega
  have hgi' : ptGamma c pts i ≤ ptGamma c pts i' :=
    hi'_spec.2.2.1 i le_rfl (by omega)
  set k' : ℕ := rangeMax (ptGamma c pts) (s + 1) (k - (s + 1))
  have hk'_spec := rangeMax_spec (ptGamma c pts) (s + 1) (k - (s + 1))
  have hsk' : s < k' := by omega
  have hk'k : k' ≤ k := by omega
  have hgk' : ptGamma c pts k ≤ ptGamma c pts k' :=
    hk'_spec.2.2.1 k (by omega) (by omega)
  have hqs_lt_p : (((d - c) * (pts.getD s (0, 0)).1 : ℚ) : ℝ) < ep := by
    have hqsk : (pts.getD s (0, 0)).1 < (pts.getD k (0, 0)).1 := pairwise_fst_lt hsort hsk hk
    have hqsp : ((pts.getD s (0, 0)).1 : ℝ) < p := (Rat.cast_lt.mpr hqsk).trans hkp
    have hdc : (0 : ℝ) < ((d - c : ℚ) : ℝ) := by exact_mod_cast sub_pos.mpr hc
    simpa only [ep, Rat.cast_mul] using mul_lt_mul_of_pos_left hqsp hdc
  have hgs_lt_gi : ptGamma c pts s < ptGamma c pts i := by
    have h1 : ((ptGamma c pts s - ptDelta d pts s : ℚ) : ℝ) <
        ((ptGamma c pts i - ptDelta d pts j : ℚ) : ℝ) := by
      have hdiff : ptGamma c pts s - ptDelta d pts s = (d - c) * (pts.getD s (0, 0)).1 := by
        simp only [ptGamma_eq, ptDelta_eq]
        exact millerGamma_sub_millerDelta c d (pts.getD s (0, 0))
      rw [hdiff]
      exact hqs_lt_p.trans hbi
    have h1q : ptGamma c pts s - ptDelta d pts s < ptGamma c pts i - ptDelta d pts j := by
      exact_mod_cast h1
    linarith
  have hgs_lt_gk : ptGamma c pts s < ptGamma c pts k := by
    have h1 : ((ptGamma c pts s - ptDelta d pts s : ℚ) : ℝ) <
        ((ptGamma c pts k - ptDelta d pts j : ℚ) : ℝ) := by
      have hdiff : ptGamma c pts s - ptDelta d pts s = (d - c) * (pts.getD s (0, 0)).1 := by
        simp only [ptGamma_eq, ptDelta_eq]
        exact millerGamma_sub_millerDelta c d (pts.getD s (0, 0))
      rw [hdiff]
      exact hqs_lt_p.trans hbk
    have h1q : ptGamma c pts s - ptDelta d pts s < ptGamma c pts k - ptDelta d pts j := by
      exact_mod_cast h1
    linarith
  have hgs_lt_gi' : ptGamma c pts s < ptGamma c pts i' := lt_of_lt_of_le hgs_lt_gi hgi'
  have hgs_lt_gk' : ptGamma c pts s < ptGamma c pts k' := lt_of_lt_of_le hgs_lt_gk hgk'
  suffices hcov_s : ep < ((ptGamma c pts (millerRightIdx c d pts k s) - ptDelta d pts s : ℚ) : ℝ) by
    rw [millerCover_take_succ_eq_sum c d pts (by omega), millerCover_take_succ_eq_sum c d pts hk]
    have hsplit : Finset.range (k + 1) = Finset.range (i + 1) ∪ Finset.Ico (i + 1) (k + 1) := by
      ext z; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (i + 1)) (Finset.Ico (i + 1) (k + 1)) := by
      rw [Finset.disjoint_left]; simp; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hprefix_le :
        ∑ x ∈ Finset.range (i + 1),
          (Set.Icc ((millerPairInterval c d (pts.getD x (0, 0))
            (pts.getD (millerRightIdx c d pts i x) (0, 0))).1 : ℝ)
            ((millerPairInterval c d (pts.getD x (0, 0))
            (pts.getD (millerRightIdx c d pts i x) (0, 0))).2 : ℝ)).indicator
            (fun _ ↦ (1 : ℕ)) ep ≤
        ∑ x ∈ Finset.range (i + 1),
          (Set.Icc ((millerPairInterval c d (pts.getD x (0, 0))
            (pts.getD (millerRightIdx c d pts k x) (0, 0))).1 : ℝ)
            ((millerPairInterval c d (pts.getD x (0, 0))
            (pts.getD (millerRightIdx c d pts k x) (0, 0))).2 : ℝ)).indicator
            (fun _ ↦ (1 : ℕ)) ep := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hgm := millerGamma_rightIdx_mono hc hsort (by omega : i ≤ k) hk x
      simp only [Set.indicator_apply, Set.mem_Icc, millerPairInterval_eq, ptGamma_eq] at hgm ⊢
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exfalso; apply h2
        refine ⟨h1.1, h1.2.trans ?_⟩
        exact_mod_cast sub_le_sub_right hgm _
      · exact Nat.zero_le 1
      · exact le_rfl
    have hs_mem : s ∈ Finset.Ico (i + 1) (k + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hs_one : 1 ≤
        ∑ x ∈ Finset.Ico (i + 1) (k + 1),
          (Set.Icc ((millerPairInterval c d (pts.getD x (0, 0))
            (pts.getD (millerRightIdx c d pts k x) (0, 0))).1 : ℝ)
            ((millerPairInterval c d (pts.getD x (0, 0))
            (pts.getD (millerRightIdx c d pts k x) (0, 0))).2 : ℝ)).indicator
            (fun _ ↦ (1 : ℕ)) ep := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun x ↦
        (Set.Icc ((millerPairInterval c d (pts.getD x (0, 0))
          (pts.getD (millerRightIdx c d pts k x) (0, 0))).1 : ℝ)
          ((millerPairInterval c d (pts.getD x (0, 0))
          (pts.getD (millerRightIdx c d pts k x) (0, 0))).2 : ℝ)).indicator
          (fun _ ↦ (1 : ℕ)) ep) (fun _ _ ↦ Nat.zero_le _) hs_mem)
      simp only [Set.indicator_apply, Set.mem_Icc, millerPairInterval_eq]
      simp only [ptGamma_eq, ptDelta_eq] at hcov_s
      rw [ite_eq_left_iff.mpr]
      intro hnot; exact absurd ⟨hqs_lt_p.le, hcov_s.le⟩ hnot
    omega
  by_cases hcase : ptGamma c pts k' < ptGamma c pts i'
  · have hlo_ge : i' + 1 ≤ millerStairStart c pts k' :=
      stairStart_le_of_lt_gamma (by omega) hcase
    have hlo_le_s : millerStairStart c pts k' ≤ s := by
      by_contra hgt
      have hs_ge : s < millerStairStart c pts k' := not_le.mp hgt
      simp only [millerStairStart_def] at hs_ge
      cases ht0 : millerT0 c pts k' with
      | none => simp [ht0] at hs_ge
      | some t₀ =>
        simp only [ht0] at hs_ge
        obtain ⟨ht₀_lt, ht₀_gt, _⟩ := (millerT0_some_iff c pts k' t₀).mp ht0
        have h2 : ptGamma c pts t₀ ≤ ptGamma c pts k' := by
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs_ge) with rfl | hst₀
          · exact hgs_lt_gk'.le
          · exact hk'_spec.2.2.1 t₀ (by omega) (by omega)
        linarith
    have hst_ne : millerStair c d pts k' ≠ [] := by
      rw [millerStair_def, ne_eq, millerStairAux_eq_nil_iff c d pts k' _ _ le_rfl]
      omega
    have hst_pos : 0 < (millerStair c d pts k').length := List.length_pos_iff.mpr hst_ne
    have hspec0 := (millerStair_spec hc hsort (by omega : 0 < k') (by omega : k' < pts.length)).2.1
      0 hst_pos
    simp only [millerStairLo_def, ↓reduceIte] at hspec0
    set s₁ := (millerStair c d pts k')[0].1
    have hs₁_eq : s₁ = s := by
      rcases lt_trichotomy s₁ s with h1 | heq | h1
      · exact absurd (hspec0.2.2.2.2.2.1 s h1 hsk')
          (not_lt.mpr (hs_spec.2.2.1 s₁ (by omega) (by omega)))
      · exact heq
      · exact absurd (hs_spec.2.2.2 s₁ h1 (by omega))
          (not_lt.mpr (hspec0.2.2.2.2.1 s hlo_le_s hsk'))
    have hrk' : millerRightIdx c d pts k' s = k' := by
      rw [← hs₁_eq]
      simpa using millerRightIdx_of_mem_stair hc hsort (by omega : 0 < k')
        (by omega : k' < pts.length) hst_pos
    have hgm := millerGamma_rightIdx_mono hc hsort hk'k hk s
    rw [hrk'] at hgm
    refine hbk.trans_le ?_
    exact_mod_cast (by linarith :
      ptGamma c pts k - ptDelta d pts j ≤
        ptGamma c pts (millerRightIdx c d pts k s) - ptDelta d pts s)
  · push Not at hcase
    have hex_r : ∃ y, s < y ∧ y ≤ k ∧ ptGamma c pts i' ≤ ptGamma c pts y :=
      ⟨k', hsk', hk'k, hcase⟩
    classical
    set r := Nat.find hex_r
    have hr_spec : s < r ∧ r ≤ k ∧ ptGamma c pts i' ≤ ptGamma c pts r := Nat.find_spec hex_r
    have hr_min : ∀ y < r, ¬ (s < y ∧ y ≤ k ∧ ptGamma c pts i' ≤ ptGamma c pts y) :=
      fun y hy ↦ Nat.find_min hex_r hy
    have hlo_le_s : millerStairStart c pts r ≤ s := by
      by_contra hgt
      have hs_ge : s < millerStairStart c pts r := not_le.mp hgt
      simp only [millerStairStart_def] at hs_ge
      cases ht0 : millerT0 c pts r with
      | none => simp [ht0] at hs_ge
      | some t₀ =>
        simp only [ht0] at hs_ge
        obtain ⟨ht₀_lt, ht₀_gt, _⟩ := (millerT0_some_iff c pts r t₀).mp ht0
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hs_ge) with rfl | hst₀
        · linarith [hr_spec.2.2, hgs_lt_gi', ht₀_gt]
        · exact hr_min t₀ ht₀_lt ⟨hst₀, by omega, by linarith [hr_spec.2.2]⟩
    have hst_ne : millerStair c d pts r ≠ [] := by
      rw [millerStair_def, ne_eq, millerStairAux_eq_nil_iff c d pts r _ _ le_rfl]
      omega
    have hst_pos : 0 < (millerStair c d pts r).length := List.length_pos_iff.mpr hst_ne
    have hspec_r := millerStair_spec hc hsort (by omega : 0 < r) (by omega : r < pts.length)
    have hs0_le : (millerStair c d pts r)[0].1 ≤ s := by
      have hp0 := hspec_r.2.1 0 hst_pos
      simp only [millerStairLo_def, ↓reduceIte] at hp0
      by_contra hgt
      have hs_lt0 : s < (millerStair c d pts r)[0].1 :=
        not_le.mp (show ¬ (millerStair c d pts r)[0].1 ≤ s from hgt)
      exact absurd (hs_spec.2.2.2 (millerStair c d pts r)[0].1 hs_lt0 (by omega))
        (not_lt.mpr (hp0.2.2.2.2.1 s hlo_le_s hr_spec.1))
    let P : ℕ → Prop := fun h ↦ ∃ hh : h < (millerStair c d pts r).length,
      (millerStair c d pts r)[h].1 ≤ s
    set m := Nat.findGreatest P (millerStair c d pts r).length
    have hm_spec : P m :=
      Nat.findGreatest_spec (P := P) (Nat.zero_le _) ⟨hst_pos, hs0_le⟩
    obtain ⟨hm_lt, hm_le⟩ := hm_spec
    have hm_max : ∀ h', m < h' → h' ≤ (millerStair c d pts r).length → ¬ P h' :=
      fun h' hlt hle ↦ Nat.findGreatest_is_greatest (P := P) hlt hle
    have hsm_eq : (millerStair c d pts r)[m].1 = s := by
      rcases lt_or_eq_of_le hm_le with hlt | heq
      · exfalso
        have hsm_le_i : (millerStair c d pts r)[m].1 ≤ i := by
          by_contra hgt
          have hi_lt : i < (millerStair c d pts r)[m].1 :=
            not_le.mp (show ¬ (millerStair c d pts r)[m].1 ≤ i from hgt)
          have hd_lt : ptDelta d pts (millerStair c d pts r)[m].1 < ptDelta d pts s :=
            (hspec_r.2.1 m hm_lt).2.2.2.2.2.1 s hlt hr_spec.1
          exact absurd (hs_spec.2.2.1 (millerStair c d pts r)[m].1 (by omega) (by omega))
            (not_le.mpr hd_lt)
        have htm_le_i' : (millerStair c d pts r)[m].2 ≤ i' := by
          by_contra hgt
          have hi'_lt_tm : i' < (millerStair c d pts r)[m].2 := not_le.mp hgt
          have htm_lt_r : (millerStair c d pts r)[m].2 < r := by
            have := (hspec_r.2.1 m hm_lt).2.2.1; omega
          have hgm_gt : ptGamma c pts (millerStair c d pts r)[m].2 < ptGamma c pts i' := by
            rcases lt_trichotomy (millerStair c d pts r)[m].2 s with h1 | heq' | h1
            · exact hi'_spec.2.2.2 _ hi'_lt_tm (by omega)
            · rw [heq']; exact hgs_lt_gi'
            · by_contra hle'
              exact hr_min _ htm_lt_r ⟨h1, by omega, not_lt.mp hle'⟩
          have hgm_ge := (hspec_r.2.1 m hm_lt).2.2.2.2.2.2.1 i' (by omega) (by omega)
          linarith
        have hm1_lt : m + 1 < (millerStair c d pts r).length := by
          by_contra hge
          have hlast := hspec_r.2.2.2.1 hst_ne
          rw [List.getLast_eq_getElem] at hlast
          have hlast_idx : (millerStair c d pts r).length - 1 = m := by omega
          have hlast' : (millerStair c d pts r)[m].2 = r - 1 := by
            simpa only [hlast_idx] using hlast
          have htm_lt_r : (millerStair c d pts r)[m].2 < r := by
            have := (hspec_r.2.1 m hm_lt).2.2.1; omega
          omega
        have hlo_m1 : millerStairLo c d pts r (m + 1) ≤ s := by
          simp only [millerStairLo_def, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            List.getD_eq_getElem _ _ hm_lt]
          omega
        have hsm1_le_s : (millerStair c d pts r)[m + 1].1 ≤ s := by
          by_contra hgt
          have hs_lt1 : s < (millerStair c d pts r)[m + 1].1 :=
            not_le.mp (show ¬ (millerStair c d pts r)[m + 1].1 ≤ s from hgt)
          have hsm1_le : (millerStair c d pts r)[m + 1].1 ≤ i + 1 + (k - 1 - (i + 1)) := by
            have h1 := (hspec_r.2.1 (m + 1) hm1_lt).2.1
            have h2 := (hspec_r.2.1 (m + 1) hm1_lt).2.2.1
            have h3 := hr_spec.2.1
            omega
          exact absurd (hs_spec.2.2.2 (millerStair c d pts r)[m + 1].1 hs_lt1 hsm1_le)
            (not_lt.mpr ((hspec_r.2.1 (m + 1) hm1_lt).2.2.2.2.1 s hlo_m1 hr_spec.1))
        exact hm_max (m + 1) (Nat.lt_succ_self m) (le_of_lt hm1_lt) ⟨hm1_lt, hsm1_le_s⟩
      · exact heq
    have hgm_rk := millerGamma_rightIdx_mono hc hsort hr_spec.2.1 hk s
    rw [← hsm_eq, millerRightIdx_of_mem_stair hc hsort (by omega : 0 < r)
      (by omega : r < pts.length) hm_lt, hsm_eq] at hgm_rk
    split_ifs at hgm_rk with hm0
    · refine hbi.trans_le ?_
      have h1 : ptGamma c pts i - ptDelta d pts j ≤ ptGamma c pts r - ptDelta d pts s := by
        linarith [hr_spec.2.2]
      exact_mod_cast (h1.trans (sub_le_sub_right hgm_rk _))
    · have hmprev : m - 1 < (millerStair c d pts r).length := by omega
      rw [List.getD_eq_getElem _ _ hmprev] at hgm_rk
      have hsm1_le_i : (millerStair c d pts r)[m - 1].1 ≤ i := by
        have hstep := hspec_r.2.2.1 (m - 1) (by omega)
        have heq1 : m - 1 + 1 = m := by omega
        simp only [heq1, hsm_eq] at hstep
        by_contra hgt
        have hi_lt : i < (millerStair c d pts r)[m - 1].1 :=
          not_le.mp (show ¬ (millerStair c d pts r)[m - 1].1 ≤ i from hgt)
        have hd_lt : ptDelta d pts (millerStair c d pts r)[m - 1].1 < ptDelta d pts s :=
          hstep.2.2.1
        exact absurd (hs_spec.2.2.1 (millerStair c d pts r)[m - 1].1 (by omega) (by omega))
          (not_le.mpr hd_lt)
      have hgi'_le_tm1 : ptGamma c pts i' ≤ ptGamma c pts (millerStair c d pts r)[m - 1].2 :=
        (hspec_r.2.1 (m - 1) hmprev).2.2.2.2.2.2.1 i' (by omega) (by omega)
      refine hbi.trans_le ?_
      have h1 : ptGamma c pts i - ptDelta d pts j ≤
          ptGamma c pts (millerStair c d pts r)[m - 1].2 - ptDelta d pts s := by
        linarith
      exact_mod_cast (h1.trans (sub_le_sub_right hgm_rk _))

/-- Finset version of three-index strict coverage growth: strict growth between sorted prefixes
`Q_i` and `Q_k` of `Q` when `q_i < q_j < q_k < p` and `(d - c) p < min(γ_i - δ_j, γ_k - δ_j)`. -/
theorem millerCoverset_prefix_lt_of_between {c d : ℚ} (hc : c < d) (g : ℚ → ℚ) (Q : Finset ℚ)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < Q.card)
    {p : ℝ} (hkp : (((Q.sort (· ≤ ·))[k]'(by simpa using hk) : ℚ) : ℝ) < p)
    (hbi : ((d - c : ℚ) : ℝ) * p <
      ((millerGamma c ((Q.sort (· ≤ ·))[i]'(by simpa using (hij.trans hjk).trans hk),
        g ((Q.sort (· ≤ ·))[i]'(by simpa using (hij.trans hjk).trans hk))) -
        millerDelta d ((Q.sort (· ≤ ·))[j]'(by simpa using hjk.trans hk),
        g ((Q.sort (· ≤ ·))[j]'(by simpa using hjk.trans hk))) : ℚ) : ℝ))
    (hbk : ((d - c : ℚ) : ℝ) * p <
      ((millerGamma c ((Q.sort (· ≤ ·))[k]'(by simpa using hk),
        g ((Q.sort (· ≤ ·))[k]'(by simpa using hk))) -
        millerDelta d ((Q.sort (· ≤ ·))[j]'(by simpa using hjk.trans hk),
        g ((Q.sort (· ≤ ·))[j]'(by simpa using hjk.trans hk))) : ℚ) : ℝ)) :
    millerCoverset c d g (((Q.sort (· ≤ ·)).take (i + 1)).toFinset) (((d - c : ℚ) : ℝ) * p) <
      millerCoverset c d g (((Q.sort (· ≤ ·)).take (k + 1)).toFinset) (((d - c : ℚ) : ℝ) * p) :=
  by
  rw [millerCoverset_def, millerCoverset_def, sampleOfFinset_take_eq, sampleOfFinset_take_eq]
  have hlen : (sampleOfFinset g Q).length = Q.card := by simp [sampleOfFinset_def]
  have hget : ∀ m (hm : m < Q.card),
      (sampleOfFinset g Q).getD m (0, 0) =
        ((Q.sort (· ≤ ·))[m]'(by simpa using hm), g ((Q.sort (· ≤ ·))[m]'(by simpa using hm))) := by
    intro m hm
    rw [List.getD_eq_getElem _ _ (by omega : m < (sampleOfFinset g Q).length)]
    simp [sampleOfFinset_def]
  refine millerCover_take_lt_of_between hc (sampleOfFinset_pairwise_fst_lt g Q) hij hjk
    (hlen ▸ hk) ?_ ?_ ?_
  · rw [hget k hk]; exact hkp
  · simp only [ptGamma_eq, ptDelta_eq, hget i ((hij.trans hjk).trans hk), hget j (hjk.trans hk)]
    exact hbi
  · simp only [ptGamma_eq, ptDelta_eq, hget k hk, hget j (hjk.trans hk)]
    exact hbk

/-! ### Coincidence `coverset = coverall` above `max Q` -/

private lemma sublist_index_embedding {pts H : List (ℚ × ℚ)}
    (hsort : (pts.map Prod.fst).Pairwise (· < ·)) (hsub : List.Sublist H pts) :
    ∃ z : ℕ → ℕ, StrictMono z ∧
      (∀ i < H.length, z i < pts.length ∧ H.getD i (0, 0) = pts.getD (z i) (0, 0)) ∧
      (∀ i < H.length, List.Sublist (H.take (i + 1)) (pts.take (z i + 1))) := by
  induction hsub with
  | slnil =>
    exact ⟨id, strictMono_id, fun i hi ↦ by simp at hi, fun i hi ↦ by simp at hi⟩
  | @cons l₁ l₂ a _ ih =>
    have hsort₂ : (l₂.map Prod.fst).Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
    obtain ⟨z, hz_mono, hz_get, hz_take⟩ := ih hsort₂
    refine ⟨fun i ↦ z i + 1, fun u v huv ↦ Nat.succ_lt_succ (hz_mono huv),
      fun i hi ↦ ⟨Nat.succ_lt_succ (hz_get i hi).1, ?_⟩, fun i hi ↦ ?_⟩
    · simpa [List.getD_cons_succ] using (hz_get i hi).2
    · simpa only [List.take_succ_cons] using List.Sublist.cons a (hz_take i hi)
  | @cons_cons l₁ l₂ a _ ih =>
    have hsort₂ : (l₂.map Prod.fst).Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
    obtain ⟨z, hz_mono, hz_get, hz_take⟩ := ih hsort₂
    refine ⟨fun i ↦ match i with | 0 => 0 | k + 1 => z k + 1, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · intro u v huv
      cases u with
      | zero =>
        cases v with
        | zero => exact absurd huv (lt_irrefl 0)
        | succ k => exact Nat.zero_lt_succ _
      | succ k₁ =>
        cases v with
        | zero => exact absurd huv (Nat.not_lt_zero _)
        | succ k₂ => exact Nat.succ_lt_succ (hz_mono (Nat.lt_of_succ_lt_succ huv))
    · cases i with
      | zero => simp
      | succ k =>
        simp only [List.length_cons] at hi
        exact ⟨Nat.succ_lt_succ (hz_get k (by omega)).1, by
          simpa [List.getD_cons_succ] using (hz_get k (by omega)).2⟩
    · cases i with
      | zero => simp
      | succ k =>
        simp only [List.length_cons] at hi
        simpa only [List.take_succ_cons] using List.Sublist.cons_cons a (hz_take k (by omega))

private lemma cover_pos_of_le_gamma_last_sub_delta {c d : ℚ} {pts : List (ℚ × ℚ)}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    {p : ℝ} (hlt_p : ∀ q ∈ pts, (q.1 : ℝ) < p)
    {s : ℕ} (hs : s < pts.length - 1)
    (hub : ((d - c : ℚ) : ℝ) * p ≤ ((ptGamma c pts (pts.length - 1) - ptDelta d pts s : ℚ) : ℝ)) :
    1 ≤ millerCover c d pts (((d - c : ℚ) : ℝ) * p) := by
  set ep : ℝ := ((d - c : ℚ) : ℝ) * p
  have hdc : (0 : ℝ) < ((d - c : ℚ) : ℝ) := by exact_mod_cast sub_pos.mpr hc
  have hex_u : ∃ u, s ≤ u ∧ u < pts.length ∧
      ptGamma c pts (pts.length - 1) ≤ ptGamma c pts u :=
    ⟨pts.length - 1, le_of_lt hs, by omega, le_rfl⟩
  classical
  set u := Nat.find hex_u
  have hu_spec : s ≤ u ∧ u < pts.length ∧
      ptGamma c pts (pts.length - 1) ≤ ptGamma c pts u := Nat.find_spec hex_u
  have hu_min : ∀ v < u, ¬ (s ≤ v ∧ v < pts.length ∧
      ptGamma c pts (pts.length - 1) ≤ ptGamma c pts v) := fun v hv ↦ Nat.find_min hex_u hv
  have hu_gt_s : s < u := by
    rcases eq_or_lt_of_le hu_spec.1 with heq_u | hlt_u
    · exfalso
      have hqs_p : ((pts.getD s (0, 0)).1 : ℝ) < p := by
        rw [List.getD_eq_getElem _ _ (by omega : s < pts.length)]
        exact hlt_p _ (List.getElem_mem _)
      have hlt_s : (((d - c) * (pts.getD s (0, 0)).1 : ℚ) : ℝ) < ep := by
        simpa only [ep, Rat.cast_mul] using mul_lt_mul_of_pos_left hqs_p hdc
      have hdiff_s : ((ptGamma c pts s - ptDelta d pts s : ℚ) : ℝ) =
          (((d - c) * (pts.getD s (0, 0)).1 : ℚ) : ℝ) := by
        simp only [ptGamma_eq, ptDelta_eq]
        exact_mod_cast millerGamma_sub_millerDelta c d (pts.getD s (0, 0))
      have hg_le : ((ptGamma c pts (pts.length - 1) - ptDelta d pts s : ℚ) : ℝ) ≤
          ((ptGamma c pts s - ptDelta d pts s : ℚ) : ℝ) := by
        have h1 := hu_spec.2.2; rw [← heq_u] at h1
        exact_mod_cast sub_le_sub_right h1 _
      linarith
    · exact hlt_u
  have hlo_u : millerStairStart c pts u ≤ s := by
    by_contra hgt_u
    have hlt_u' : s < millerStairStart c pts u := not_le.mp hgt_u
    rw [millerStairStart_def] at hlt_u'
    cases ht0_u : millerT0 c pts u with
    | none => simp [ht0_u] at hlt_u'
    | some t₀ =>
      have hst0 : s < t₀ + 1 := by simpa only [ht0_u] using hlt_u'
      obtain ⟨ht₀_lt, ht₀_gt, _⟩ := (millerT0_some_iff c pts u t₀).mp ht0_u
      exact hu_min t₀ ht₀_lt ⟨by omega, by omega, hu_spec.2.2.trans ht₀_gt.le⟩
  have hst_u_ne : millerStair c d pts u ≠ [] := by
    rw [millerStair_def, ne_eq, millerStairAux_eq_nil_iff c d pts u _ _ le_rfl]; omega
  have hst_u_pos : 0 < (millerStair c d pts u).length := List.length_pos_iff.mpr hst_u_ne
  have hspec_u := millerStair_spec hc hsort (by omega : 0 < u) hu_spec.2.1
  set s₁_u := (millerStair c d pts u)[0].1
  have hs₁_u_lt : s₁_u < u := by
    have := (hspec_u.2.1 0 hst_u_pos).2.1; have := (hspec_u.2.1 0 hst_u_pos).2.2.1; omega
  have hds₁_le : ptDelta d pts s₁_u ≤ ptDelta d pts s := by
    have hp0 := (hspec_u.2.1 0 hst_u_pos).2.2.2.2.1 s
    simp only [millerStairLo_def, ↓reduceIte] at hp0
    exact hp0 hlo_u hu_gt_s
  have hgm_un : ptGamma c pts u ≤
      ptGamma c pts (millerRightIdx c d pts (pts.length - 1) s₁_u) := by
    have hgm := millerGamma_rightIdx_mono hc hsort
      (by omega : u ≤ pts.length - 1) (by omega) s₁_u
    have hru : millerRightIdx c d pts u s₁_u = u := by
      simpa [s₁_u] using millerRightIdx_of_mem_stair hc hsort
        (by omega : 0 < u) hu_spec.2.1 hst_u_pos
    rwa [hru] at hgm
  have htake_all : pts.take (pts.length - 1 + 1) = pts := by
    rw [show pts.length - 1 + 1 = pts.length by omega, List.take_length]
  rw [← htake_all, millerCover_take_succ_eq_sum c d pts (by omega)]
  have hmem_s1 : s₁_u ∈ Finset.range (pts.length - 1 + 1) := Finset.mem_range.mpr (by omega)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem_s1)
  simp only [Set.indicator_apply, Set.mem_Icc, millerPairInterval_eq]
  rw [ite_eq_left_iff.mpr]
  intro hnot_in; exfalso; apply hnot_in
  have hqs1_p : ((pts.getD s₁_u (0, 0)).1 : ℝ) < p := by
    rw [List.getD_eq_getElem _ _ (by omega : s₁_u < pts.length)]
    exact hlt_p _ (List.getElem_mem _)
  have hl1 : (((d - c) * (pts.getD s₁_u (0, 0)).1 : ℚ) : ℝ) < ep := by
    simpa only [ep, Rat.cast_mul] using mul_lt_mul_of_pos_left hqs1_p hdc
  have hchain : ptGamma c pts (pts.length - 1) - ptDelta d pts s ≤
      ptGamma c pts (millerRightIdx c d pts (pts.length - 1) s₁_u) - ptDelta d pts s₁_u := by
    linarith [hu_spec.2.2]
  have hchain_r : ((ptGamma c pts (pts.length - 1) - ptDelta d pts s : ℚ) : ℝ) ≤
      ((millerGamma c (pts.getD (millerRightIdx c d pts (pts.length - 1) s₁_u) (0, 0)) -
        millerDelta d (pts.getD s₁_u (0, 0)) : ℚ) : ℝ) := by
    rw [← ptGamma_eq, ← ptDelta_eq]; exact_mod_cast hchain
  exact ⟨hl1.le, hub.trans hchain_r⟩

/-- Sublist version of cover coincidence above the maximum: for any sorted sample list `pts`,
sublist `H`, and irrational `p` strictly above every first coordinate in `pts`,
`millerCover c d H ((d - c) p) ≤ millerCover c d pts ((d - c) p)`. -/
theorem millerCover_sublist_le_of_lt {c d : ℚ} (hc : c < d) {p : ℝ} (hp : Irrational p) :
    ∀ {pts H : List (ℚ × ℚ)}, (pts.map Prod.fst).Pairwise (· < ·) →
      List.Sublist H pts → (∀ q ∈ pts, (q.1 : ℝ) < p) →
      millerCover c d H (((d - c : ℚ) : ℝ) * p) ≤
        millerCover c d pts (((d - c : ℚ) : ℝ) * p) := by
  set ep : ℝ := ((d - c : ℚ) : ℝ) * p
  have hep_ne : ∀ r : ℚ, ep ≠ (r : ℝ) := irrational_mul_sub_ne_rat hc hp
  intro pts
  induction hlen : pts.length using Nat.strong_induction_on generalizing pts with
  | ind len ih =>
    intro H hsort hsub hlt_p
    rcases le_or_gt pts.length 1 with hle1 | hgt1
    · rcases eq_or_lt_of_le hle1 with h1 | h0
      · by_cases hH_eq : H = pts
        · subst hH_eq; exact le_rfl
        · have hlt_len : H.length < pts.length :=
            lt_of_le_of_ne hsub.length_le fun hlen_eq ↦ hH_eq (hsub.eq_of_length hlen_eq)
          have hH0 : H = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hH0
          simp [millerCover_def, millerTest_def]
      · have hpts0 : pts = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hpts0
        obtain rfl := List.sublist_nil.mp hsub
        exact le_rfl
    · by_contra hnot_le
      have hlt_cov : millerCover c d pts ep < millerCover c d H ep := not_le.mp hnot_le
      have hpts_ne : pts ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hdrop_sort : (pts.dropLast.map Prod.fst).Pairwise (· < ·) := by
        rw [List.dropLast_eq_take, List.map_take]
        exact hsort.sublist (List.take_sublist _ _)
      have hdrop_lt_p : ∀ q ∈ pts.dropLast, (q.1 : ℝ) < p :=
        fun q hq ↦ hlt_p q (List.mem_of_mem_dropLast hq)
      have hH_not_drop : ¬ List.Sublist H pts.dropLast := by
        intro hsub_drop
        have hih := ih pts.dropLast.length (by rw [List.length_dropLast]; omega)
          rfl hdrop_sort hsub_drop hdrop_lt_p
        have hdrop_le := millerCover_dropLast_le hc hsort hpts_ne ep
        omega
      have hdecomp : pts = pts.dropLast ++ [pts.getLast hpts_ne] :=
        (List.dropLast_append_getLast hpts_ne).symm
      have hsub' : List.Sublist H (pts.dropLast ++ [pts.getLast hpts_ne]) := hdecomp ▸ hsub
      rcases sublist_append_singleton hsub' with hsub_drop | ⟨H', hH_eq, hH'_sub⟩
      · exact hH_not_drop hsub_drop
      · have hH_ne : H ≠ [] := by simp [hH_eq]
        have hHsort : (H.map Prod.fst).Pairwise (· < ·) := hsort.sublist (hsub.map _)
        have hH_last : H.getLast hH_ne = pts.getLast hpts_ne := by simp [hH_eq]
        have hH_drop : H.dropLast = H' := by simp [hH_eq]
        have hdrop_le := millerCover_dropLast_le hc hsort hpts_ne ep
        have hih_H' := ih pts.dropLast.length (by rw [List.length_dropLast]; omega)
          rfl hdrop_sort hH'_sub hdrop_lt_p
        have hH_up := millerCover_le_dropLast_add_one hc hHsort hH_ne (x := ep)
          (by rw [hH_last]; exact hep_ne _)
        rw [hH_drop] at hH_up
        have h_eq1 : millerCover c d pts ep = millerCover c d pts.dropLast ep := by omega
        have h_eq2 : millerCover c d H' ep = millerCover c d pts.dropLast ep := by omega
        have h_eq3 : millerCover c d H ep = millerCover c d H' ep + 1 := by omega
        have hH'_ne : H' ≠ [] := by
          rintro rfl
          have hcov1 : millerCover c d H ep = 0 := by
            rw [show H = [pts.getLast hpts_ne] by simp [hH_eq]]
            exact millerCover_singleton_eq_zero (hep_ne _)
          omega
        have hH_len2 : 2 ≤ H.length := by
          have : 0 < H'.length := List.length_pos_iff.mpr hH'_ne
          simp [hH_eq]; omega
        set nH := H.length - 1
        have hnH0 : 0 < nH := by omega
        have hnH_lt : nH < H.length := by omega
        have hH_take_nH : H.take nH = H' := by
          rw [← hH_drop, List.dropLast_eq_take]
        have hH_take_succ : H.take (nH + 1) = H :=
          List.take_of_length_le (by omega)
        have hex_h := exists_stair_mem_diffInterval_of_cover_ne hc hHsort hnH0 hnH_lt
          (x := ep) (hep_ne _) (by rw [hH_take_nH, hH_take_succ]; omega)
        obtain ⟨h, hh, hmem_diff⟩ := hex_h
        set s_h := (millerStair c d H nH)[h].1
        set t_h := (millerStair c d H nH)[h].2
        have hbounds := stair_mem_bounds hc hHsort hnH0 hnH_lt hh hmem_diff
        have hspec_H := millerStair_spec hc hHsort hnH0 hnH_lt
        have hs_lt_nH : s_h < nH := by
          have := (hspec_H.2.1 h hh).2.1; have := (hspec_H.2.1 h hh).2.2.1; omega
        have hlast_eq : millerCover c d (H.take (s_h + 1)) ep = millerCover c d (H.take nH) ep := by
          by_contra hne_mid
          have hex_x : ∃ x, s_h < x ∧ x < nH ∧
              millerCover c d (H.take x) ep ≠ millerCover c d (H.take (x + 1)) ep := by
            by_contra hall_eq
            push Not at hall_eq
            exact hne_mid (millerCover_take_eq_of_step_eq c d H ep (by omega)
              (fun k hk1 hk2 ↦ hall_eq k (by omega) hk2))
          obtain ⟨x, hsx, hxn, hcov_x⟩ := hex_x
          obtain ⟨i, hi, hmem_x⟩ := exists_stair_mem_diffInterval_of_cover_ne hc hHsort
            (by omega : 0 < x) (by omega : x < H.length) (hep_ne _) hcov_x
          set s'_i := (millerStair c d H x)[i].1
          set t'_i := (millerStair c d H x)[i].2
          have hbounds_x := stair_mem_bounds hc hHsort (by omega : 0 < x)
            (by omega : x < H.length) hi hmem_x
          have hspec_x := millerStair_spec hc hHsort (by omega : 0 < x) (by omega : x < H.length)
          have htx_le_x : ptGamma c H t'_i ≤ ptGamma c H x := (hspec_x.2.1 i hi).2.2.2.1
          have hgx_le_th : ptGamma c H x ≤ ptGamma c H t_h :=
            (hspec_H.2.1 h hh).2.2.2.2.2.2.1 x hsx.le hxn
          have hlo_le : millerStairLo c d H nH h ≤ millerStairStart c H x := by
            rw [millerStairLo_def]
            split_ifs with hh0
            · rw [millerStairStart_def]
              cases ht0 : millerT0 c H nH with
              | none => exact Nat.zero_le _
              | some t₀ =>
                dsimp only
                have ht₀_spec := (millerT0_some_iff c H nH t₀).mp ht0
                have ht₀_lt_sh : t₀ < s_h := by
                  have h1 : millerStairStart c H nH ≤ s_h :=
                    stair_fst_ge_stairStart hc hHsort hnH0 hnH_lt hh
                  simp only [millerStairStart_def, ht0] at h1
                  exact Nat.lt_of_succ_le h1
                have hgx_lt_t₀ : ptGamma c H x < ptGamma c H t₀ :=
                  lt_of_le_of_lt (hgx_le_th.trans (hspec_H.2.1 h hh).2.2.2.1) ht₀_spec.2.1
                exact stairStart_le_of_lt_gamma (by omega) hgx_lt_t₀
            · rw [List.getD_eq_getElem _ _ (by omega : h - 1 < (millerStair c d H nH).length)]
              have hstep := (hspec_H.2.2.1 (h - 1) (by omega)).2.2.2
              have heq1 : h - 1 + 1 = h := by omega
              simp only [heq1] at hstep
              have hprev_lt : (millerStair c d H nH)[h - 1].2 < s_h := by
                have := (hspec_H.2.1 h hh).1
                have hh1 : h - 1 < (millerStair c d H nH).length := by omega
                simp only [millerStairLo_def, hh0, ↓reduceIte,
                  List.getD_eq_getElem _ _ hh1] at this
                omega
              exact stairStart_le_of_lt_gamma (by omega) (lt_of_le_of_lt hgx_le_th hstep)
          have hs'_ge : millerStairStart c H x ≤ s'_i :=
            stair_fst_ge_stairStart hc hHsort (by omega : 0 < x) (by omega : x < H.length) hi
          have hs'_lt_x : s'_i < x := by
            have := (hspec_x.2.1 i hi).2.1; have := (hspec_x.2.1 i hi).2.2.1; omega
          have hds_le : ptDelta d H s_h ≤ ptDelta d H s'_i :=
            (hspec_H.2.1 h hh).2.2.2.2.1 s'_i (hlo_le.trans hs'_ge) (by omega)
          have hcontra : ((ptGamma c H t_h - ptDelta d H s_h : ℚ) : ℝ) <
              ((ptGamma c H t_h - ptDelta d H s_h : ℚ) : ℝ) := by
            refine hbounds.2.1.trans_le (hbounds_x.2.2.2.trans ?_)
            exact_mod_cast (by linarith :
              ptGamma c H x - ptDelta d H s'_i ≤ ptGamma c H t_h - ptDelta d H s_h)
          exact lt_irrefl _ hcontra
        obtain ⟨z, hz_mono, hz_get, hz_take⟩ := sublist_index_embedding hsort hsub
        have hznH : z nH = pts.length - 1 := by
          have hz_lt := (hz_get nH hnH_lt).1
          have hz_eq := (hz_get nH hnH_lt).2
          rw [List.getD_eq_getElem _ _ hnH_lt, List.getD_eq_getElem _ _ hz_lt] at hz_eq
          have hlast_H : H[nH] = H.getLast hH_ne := (List.getLast_eq_getElem hH_ne).symm
          have hlast_pts : pts[pts.length - 1] = pts.getLast hpts_ne :=
            (List.getLast_eq_getElem hpts_ne).symm
          by_contra hne_z
          have hlt_z : z nH < pts.length - 1 := by omega
          have hfst_lt := pairwise_fst_lt hsort hlt_z (by omega)
          rw [List.getD_eq_getElem _ _ hz_lt, List.getD_eq_getElem _ _ (by omega),
            ← hz_eq, hlast_H, hlast_pts, hH_last] at hfst_lt
          exact lt_irrefl _ hfst_lt
        have hub_pts : ep ≤ ((ptGamma c pts (pts.length - 1) -
            ptDelta d pts (z s_h) : ℚ) : ℝ) := by
          have hb := hbounds.2.2.2
          simp only [ptGamma_eq, ptDelta_eq] at hb ⊢
          rw [← hznH, ← (hz_get nH hnH_lt).2, ← (hz_get s_h (by omega)).2]
          exact hb
        have hpos_pts_sh : 1 ≤ millerCover c d pts ep :=
          cover_pos_of_le_gamma_last_sub_delta hc hsort hlt_p
            (hznH ▸ hz_mono hs_lt_nH) hub_pts
        have hcov1 : millerCover c d (H.take 1) ep = 0 := by
          have hH1 : H.take 1 = [H.getD 0 (0, 0)] := by
            cases H with | nil => simp at hH_ne | cons a t => simp
          rw [hH1]
          exact millerCover_singleton_eq_zero (hep_ne _)
        -- Minimal `y` in `[lo_h - 1, s_h]` with `cover(H.take (y + 1)) = cover(H.take (s_h + 1))`
        set lo_h := millerStairLo c d H nH h
        have hlo_le_sh : lo_h ≤ s_h := (hspec_H.2.1 h hh).1
        have hex_y : ∃ k, lo_h - 1 ≤ k ∧ k ≤ s_h ∧
            millerCover c d (H.take (k + 1)) ep = millerCover c d (H.take (s_h + 1)) ep :=
          ⟨s_h, by omega, le_rfl, rfl⟩
        classical
        set y := Nat.find hex_y
        have hy_spec : lo_h - 1 ≤ y ∧ y ≤ s_h ∧
            millerCover c d (H.take (y + 1)) ep = millerCover c d (H.take (s_h + 1)) ep :=
          Nat.find_spec hex_y
        have hy_min : ∀ k < y, ¬ (lo_h - 1 ≤ k ∧ k ≤ s_h ∧
            millerCover c d (H.take (k + 1)) ep = millerCover c d (H.take (s_h + 1)) ep) :=
          fun k hk ↦ Nat.find_min hex_y hk
        have hy_pos : 0 < y := by
          rcases Nat.eq_zero_or_pos y with hy0 | hpos
          · exfalso
            have hy1_eq : millerCover c d (H.take 1) ep =
                millerCover c d (H.take (s_h + 1)) ep := by
              simpa only [hy0] using hy_spec.2.2
            have hpts_zero : millerCover c d pts ep = 0 := by
              rw [h_eq1, ← h_eq2, ← hH_take_nH, ← hlast_eq, ← hy1_eq, hcov1]
            omega
          · exact hpos
        have hy_bound : ep ≤ ((ptGamma c H y - ptDelta d H s_h : ℚ) : ℝ) := by
          by_cases hgt_lo : lo_h ≤ y
          · have hcov_y_ne :
                millerCover c d (H.take y) ep ≠ millerCover c d (H.take (y + 1)) ep := by
              intro heq_y
              apply hy_min (y - 1) (by omega)
              refine ⟨by omega, by omega, ?_⟩
              have hy1 : y - 1 + 1 = y := by omega
              rw [hy1, heq_y, hy_spec.2.2]
            obtain ⟨j', hj', hmem_y⟩ := exists_stair_mem_diffInterval_of_cover_ne hc hHsort
              hy_pos (by omega : y < H.length) (hep_ne _) hcov_y_ne
            set s''_j := (millerStair c d H y)[j'].1
            have hbounds_y := stair_mem_bounds hc hHsort hy_pos
              (by omega : y < H.length) hj' hmem_y
            have hlo_y_le : lo_h ≤ millerStairStart c H y := by
              dsimp only [lo_h]
              rw [millerStairLo_def]
              split_ifs with hh0
              · rw [millerStairStart_def]
                cases ht0 : millerT0 c H nH with
                | none => exact Nat.zero_le _
                | some t₀ =>
                  dsimp only
                  have ht₀_spec := (millerT0_some_iff c H nH t₀).mp ht0
                  have ht₀_lt_y : t₀ < y := by
                    have hlo_eq : lo_h = t₀ + 1 := by
                      simp [lo_h, millerStairLo_def, hh0, millerStairStart_def, ht0]
                    omega
                  exact stairStart_le_of_lt_gamma ht₀_lt_y
                    (lt_of_le_of_lt (ht₀_spec.2.2 y ht₀_lt_y (by omega)) ht₀_spec.2.1)
              · rw [List.getD_eq_getElem _ _ (by omega : h - 1 < (millerStair c d H nH).length)]
                have hlt_y : (millerStair c d H nH)[h - 1].2 < y := by
                  have hlo_eq : lo_h = (millerStair c d H nH)[h - 1].2 + 1 := by
                    dsimp only [lo_h]
                    rw [millerStairLo_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hh0),
                      List.getD_eq_getElem _ _ (by omega : h - 1 < (millerStair c d H nH).length)]
                  omega
                have hgy_lt := (hspec_H.2.1 (h - 1) (by omega)).2.2.2.2.2.2.2.1 y hlt_y (by omega)
                exact stairStart_le_of_lt_gamma hlt_y hgy_lt
            have hs''_ge : millerStairStart c H y ≤ s''_j :=
              stair_fst_ge_stairStart hc hHsort hy_pos (by omega : y < H.length) hj'
            have hs''_lt_y : s''_j < y := by
              have hspec_y := millerStair_spec hc hHsort hy_pos (by omega : y < H.length)
              have := (hspec_y.2.1 j' hj').2.1; have := (hspec_y.2.1 j' hj').2.2.1; omega
            have hds_le_s'' : ptDelta d H s_h ≤ ptDelta d H s''_j :=
              (hspec_H.2.1 h hh).2.2.2.2.1 s''_j (hlo_y_le.trans hs''_ge) (by omega)
            refine hbounds_y.2.2.2.trans ?_
            exact_mod_cast (by linarith :
              ptGamma c H y - ptDelta d H s''_j ≤ ptGamma c H y - ptDelta d H s_h)
          · have hy_eq_lo1 : y = lo_h - 1 := by omega
            have hlo_pos : 1 ≤ lo_h := by omega
            by_cases hh0 : h = 0
            · have hlo_def : lo_h = millerStairStart c H nH := by
                simp [lo_h, millerStairLo_def, hh0]
              rw [millerStairStart_def] at hlo_def
              cases ht0 : millerT0 c H nH with
              | none => simp [ht0] at hlo_def; omega
              | some t₀ =>
                have hlo_t₀ : lo_h = t₀ + 1 := by simpa only [ht0] using hlo_def
                have hy_t₀ : y = t₀ := by omega
                rw [hy_t₀]
                have ht₀_gt := ((millerT0_some_iff c H nH t₀).mp ht0).2.1
                refine hbounds.2.2.2.trans ?_
                exact_mod_cast sub_le_sub_right ht₀_gt.le (ptDelta d H s_h)
            · have hhprev : h - 1 < (millerStair c d H nH).length := by omega
              have hlo_def : lo_h = (millerStair c d H nH)[h - 1].2 + 1 := by
                dsimp only [lo_h]
                rw [millerStairLo_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hh0),
                  List.getD_eq_getElem _ _ hhprev]
              have hy_th1 : y = (millerStair c d H nH)[h - 1].2 := by omega
              rw [hy_th1]
              have hub := hbounds.2.2.1
              simp only [hh0, ↓reduceIte, List.getD_eq_getElem _ _ hhprev] at hub
              exact hub
        have hy_lt_sh : y < s_h := by
          rcases lt_or_eq_of_le hy_spec.2.1 with hlt_y | hy_eq
          · exact hlt_y
          · exfalso
            rw [hy_eq] at hy_bound
            have hdiff := millerGamma_sub_millerDelta c d (H.getD s_h (0, 0))
            have hq_p : ((H.getD s_h (0, 0)).1 : ℝ) < p := by
              apply hlt_p
              rw [List.getD_eq_getElem _ _ (by omega : s_h < H.length)]
              exact hsub.mem (List.getElem_mem _)
            have hdc : (0 : ℝ) < ((d - c : ℚ) : ℝ) := by exact_mod_cast sub_pos.mpr hc
            have hlt_ep : (((d - c) * (H.getD s_h (0, 0)).1 : ℚ) : ℝ) < ep := by
              simpa only [ep, Rat.cast_mul] using mul_lt_mul_of_pos_left hq_p hdc
            simp only [ptGamma_eq, ptDelta_eq] at hy_bound
            have hdiff_r : ((millerGamma c (H.getD s_h (0, 0)) -
                millerDelta d (H.getD s_h (0, 0)) : ℚ) : ℝ) =
                (((d - c) * (H.getD s_h (0, 0)).1 : ℚ) : ℝ) := by exact_mod_cast hdiff
            linarith
        have hzy_lt : z y < z s_h := hz_mono hy_lt_sh
        have hzsh_lt : z s_h < z nH := hz_mono hs_lt_nH
        have hbi_z : ep < ((ptGamma c pts (z y) - ptDelta d pts (z s_h) : ℚ) : ℝ) := by
          have hlt_s : ep < ((ptGamma c H y - ptDelta d H s_h : ℚ) : ℝ) :=
            lt_of_le_of_ne hy_bound (hep_ne _)
          simpa only [ptGamma_eq, ptDelta_eq, (hz_get y (by omega)).2,
            (hz_get s_h (by omega)).2] using hlt_s
        have hbk_z : ep < ((ptGamma c pts (z nH) - ptDelta d pts (z s_h) : ℚ) : ℝ) := by
          have hlt_s : ep < ((ptGamma c H nH - ptDelta d H s_h : ℚ) : ℝ) :=
            lt_of_le_of_ne hbounds.2.2.2 (hep_ne _)
          simpa only [ptGamma_eq, ptDelta_eq, (hz_get nH hnH_lt).2,
            (hz_get s_h (by omega)).2] using hlt_s
        have hkp_z : ((pts.getD (z nH) (0, 0)).1 : ℝ) < p := by
          apply hlt_p
          rw [List.getD_eq_getElem _ _ (by omega : z nH < pts.length)]
          exact List.getElem_mem _
        have hclaim16 := millerCover_take_lt_of_between hc hsort hzy_lt hzsh_lt
          (by omega : z nH < pts.length) hkp_z hbi_z hbk_z
        rw [hznH, show pts.length - 1 + 1 = pts.length by omega, List.take_length] at hclaim16
        have hsub_zy : List.Sublist (H.take (y + 1)) (pts.take (z y + 1)) :=
          hz_take y (by omega)
        have hih_zy := ih (pts.take (z y + 1)).length
          (by rw [List.length_take]; omega) rfl
          (by rw [List.map_take]; exact hsort.sublist (List.take_sublist _ _))
          hsub_zy (fun q hq ↦ hlt_p q (List.mem_of_mem_take hq))
        have hcircle : millerCover c d pts ep < millerCover c d pts ep := by
          calc millerCover c d pts ep
            _ = millerCover c d H' ep := by rw [h_eq1, h_eq2]
            _ = millerCover c d (H.take (s_h + 1)) ep := by rw [← hH_take_nH, ← hlast_eq]
            _ = millerCover c d (H.take (y + 1)) ep := hy_spec.2.2.symm
            _ ≤ millerCover c d (pts.take (z y + 1)) ep := hih_zy
            _ < millerCover c d pts ep := hclaim16
        exact lt_irrefl _ hcircle

/-- For every nonempty finite set `Q : Finset ℚ` and irrational `p` with `max Q < p`,
`coverset_Q((d - c) p) = coverall_Q((d - c) p)`. -/
theorem millerCoverset_eq_millerCoverall_of_max_lt {c d : ℚ} (hc : c < d) (g : ℚ → ℚ)
    (Q : Finset ℚ) (hQ : Q.Nonempty) {p : ℝ} (hp : Irrational p)
    (hmax : ((Q.max' hQ : ℚ) : ℝ) < p) :
    millerCoverset c d g Q (((d - c : ℚ) : ℝ) * p) =
      millerCoverall c d g Q (((d - c : ℚ) : ℝ) * p) := by
  refine le_antisymm (le_millerCoverall_of_subset c d g (Finset.Subset.refl Q) _) ?_
  rw [millerCoverall_def]
  refine Finset.sup_le fun H hH ↦ ?_
  rw [millerCoverset_def, millerCoverset_def]
  refine millerCover_sublist_le_of_lt hc hp (sampleOfFinset_pairwise_fst_lt g Q)
    (sublist_sampleOfFinset_of_subset g (Finset.mem_powerset.mp hH)) fun pt hpt ↦ ?_
  rw [sampleOfFinset_def, List.mem_map] at hpt
  rcases hpt with ⟨q, hq, rfl⟩
  have hqQ : q ∈ Q := (Finset.mem_sort _).mp hq
  exact (Rat.cast_le.mpr (Finset.le_max' Q q hqQ)).trans_lt hmax

end Papers.arxiv_2407_14445
