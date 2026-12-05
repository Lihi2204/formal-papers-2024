module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Eleni Hübner-Rosenau,
   "One-dimensional inelastic collapse of four particles: asymmetric collision sequences and
   spherical billiard reduction", arXiv:2411.10324, https://arxiv.org/abs/2411.10324, DOI:
   https://doi.org/10.1088/1361-6544/adc9ee. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10324.PatternAbabcb.Identities
public import Papers.arxiv_2411_10324.PatternAbabcb.Algebra

/-!
# Global Sign Continuity on `(0, r_crit)` and Infeasibility on `[r_crit, 1)` for `ababcb`

Connectedness and intermediate-value propagation of all homography, velocity, position,
stability, and eigenvalue-swap signs from `r = 1/20` across the entire subcritical interval
`(0, ababcbCritR)` for the lower, middle, and upper eigenvalue branches, together with complete
infeasibility on `[ababcbCritR, 1)` (the critical endpoint `r = ababcbCritR` for both the middle
eigenvalue `ababcbCritR ^ 2` and the non-middle eigenvalues, the generic supercritical regime
`(ababcbCritR, 1) \ {ababcbDoubleRootR}`, and the double-root parameter `ababcbDoubleRootR`).
All results hold under standard Lean axioms.

## Main declarations

- **Subcritical sign propagation (`(0, ababcbCritR)`)**:
  `ababcbMiddle_signs_of_mem_Ioo_crit`, `ababcbMiddle_no_nonneg_fixedPt`,
  `ababcbStepP6_one`, `ababcbLower_signs_of_mem_Ioo_crit`,
  `ababcbUpper_signs_of_mem_Ioo_crit`.
- **Critical and supercritical non-existence (`[ababcbCritR, 1)`)**:
  `ababcbVelUCore_ababcbCritR_sq`, `ababcbEigDenExpr_ababcbCritR_sq`,
  `ababcbCritR_middle_eigenvec_u_neg`, `ababcbCritR_nonmiddle_no_nonneg_fixedPt`,
  `ababcb_no_fixedPt_of_mem_Ioo_ne_doubleRootR`, `ababcb_doubleRootR_infeasible`.

## Source correspondence

- `asymmetric_patterns_eleni.tex` (`arXiv:2411.10324`):
  `\label{THEORPatteAsyme}`, Steps 2–4 (lines 148–320).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_10324

open Matrix WithLp

/-! ### Part 1: Global sign propagation on `(0, ababcbCritR)` by connectedness -/

section SubcriticalContinuity

private lemma one_twentieth_mem_Ioo_crit : (1 : ℝ) / 20 ∈ Set.Ioo (0 : ℝ) ababcbCritR :=
  ⟨by norm_num, lt_trans (by norm_num) ababcbCritR_bounds.1⟩

private lemma pos_on_Ioo_crit_of_r20 {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioo (0 : ℝ) ababcbCritR))
    (hne : ∀ r ∈ Set.Ioo (0 : ℝ) ababcbCritR, g r ≠ 0) (hr20 : 0 < g (1 / 20)) :
    ∀ r ∈ Set.Ioo (0 : ℝ) ababcbCritR, 0 < g r := by
  intro r hr
  by_contra hle; push Not at hle
  rcases lt_trichotomy r ((1 : ℝ) / 20) with hlt | rfl | hgt
  · have hsub : Set.Icc r ((1 : ℝ) / 20) ⊆ Set.Ioo (0 : ℝ) ababcbCritR := fun s hs ↦
      ⟨lt_of_lt_of_le hr.1 hs.1, lt_of_le_of_lt hs.2 one_twentieth_mem_Ioo_crit.2⟩
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hlt.le (hg.mono hsub) ⟨hle, hr20.le⟩
    exact hne c (hsub hc) hc0
  · linarith
  · have hsub : Set.Icc ((1 : ℝ) / 20) r ⊆ Set.Ioo (0 : ℝ) ababcbCritR := fun s hs ↦
      ⟨lt_of_lt_of_le one_twentieth_mem_Ioo_crit.1 hs.1, lt_of_le_of_lt hs.2 hr.2⟩
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hgt.le (hg.mono hsub) ⟨hle, hr20.le⟩
    exact hne c (hsub hc) hc0

private lemma neg_on_Ioo_crit_of_r20 {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioo (0 : ℝ) ababcbCritR))
    (hne : ∀ r ∈ Set.Ioo (0 : ℝ) ababcbCritR, g r ≠ 0) (hr20 : g (1 / 20) < 0) :
    ∀ r ∈ Set.Ioo (0 : ℝ) ababcbCritR, g r < 0 := fun r hr ↦
  neg_pos.mp (pos_on_Ioo_crit_of_r20 hg.neg (fun s hs ↦ neg_ne_zero.mpr (hne s hs))
    (neg_pos.mpr hr20) r hr)

private lemma mem_Ioo_specSplit_of_crit {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR) :
    r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR :=
  ⟨hr.1, hr.2.trans ababcbCritR_lt_ababcbSpecSplitR⟩

private lemma branches_continuousOn_crit :
    ContinuousOn ababcbLowerLam (Set.Ioo (0 : ℝ) ababcbCritR) ∧
    ContinuousOn ababcbMiddleLam (Set.Ioo (0 : ℝ) ababcbCritR) ∧
    ContinuousOn ababcbUpperLam (Set.Ioo (0 : ℝ) ababcbCritR) := by
  have hsub : Set.Ioo (0 : ℝ) ababcbCritR ⊆ Set.Ioo (0 : ℝ) ababcbSpecSplitR :=
    Set.Ioo_subset_Ioo_right ababcbCritR_lt_ababcbSpecSplitR.le
  exact ⟨continuousOn_ababcbLowerLam.mono hsub, continuousOn_ababcbMiddleLam.mono hsub,
    continuousOn_ababcbUpperLam.mono hsub⟩

private lemma branch_homog_cont {br : ℝ → ℝ}
    (hbr : ContinuousOn br (Set.Ioo (0 : ℝ) ababcbCritR)) :
    ContinuousOn (fun r ↦ ababcbA r (br r) - ababcbD r (br r)) (Set.Ioo (0 : ℝ) ababcbCritR) ∧
    ContinuousOn (fun r ↦ ababcbB r (br r)) (Set.Ioo (0 : ℝ) ababcbCritR) ∧
    ContinuousOn (fun r ↦ ababcbA r (br r) + ababcbD r (br r)) (Set.Ioo (0 : ℝ) ababcbCritR) ∧
    ContinuousOn (fun r ↦ ababcbA r (br r) * ababcbD r (br r) -
      ababcbB r (br r) * ababcbC r (br r)) (Set.Ioo (0 : ℝ) ababcbCritR) ∧
    ContinuousOn (fun r ↦ ababcbEigDenExpr r (br r)) (Set.Ioo (0 : ℝ) ababcbCritR) := by
  have hc : ContinuousOn (fun r ↦ (r, br r)) (Set.Ioo (0 : ℝ) ababcbCritR) :=
    continuousOn_id.prodMk hbr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (by simp only [ababcbA_apply, ababcbD_apply]; fun_prop :
      Continuous fun p : ℝ × ℝ ↦ ababcbA p.1 p.2 - ababcbD p.1 p.2).comp_continuousOn hc
  · exact (by simp only [ababcbB_apply]; fun_prop :
      Continuous fun p : ℝ × ℝ ↦ ababcbB p.1 p.2).comp_continuousOn hc
  · exact (by simp only [ababcbA_apply, ababcbD_apply]; fun_prop :
      Continuous fun p : ℝ × ℝ ↦ ababcbA p.1 p.2 + ababcbD p.1 p.2).comp_continuousOn hc
  · exact (by simp only [ababcbA_apply, ababcbB_apply, ababcbC_apply, ababcbD_apply]; fun_prop :
      Continuous fun p : ℝ × ℝ ↦
        ababcbA p.1 p.2 * ababcbD p.1 p.2 - ababcbB p.1 p.2 * ababcbC p.1 p.2).comp_continuousOn hc
  · exact (by simp only [ababcbEigDenExpr_apply]; fun_prop :
      Continuous fun p : ℝ × ℝ ↦ ababcbEigDenExpr p.1 p.2).comp_continuousOn hc

private lemma ababcbC_pos_of_mem_Ioo_crit {r lam : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR) (hlam : 0 < lam) : 0 < ababcbC r lam := by
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ababcbCritR_lt_one⟩
  have hq : 0 < r ^ 2 - 10 * r + 1 := (quadCrit_pos_iff hr01).mpr hr.2
  have hr1 : 0 < (r - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr01.2.ne)
  have hrn1 : 0 < (r + 1) ^ 2 := sq_pos_of_ne_zero (by linarith [hr.1])
  rw [ababcbC_apply]; positivity

private lemma branches_r20_ordered :
    let lam1 := ababcbLowerLam (1 / 20)
    let lam2 := ababcbMiddleLam (1 / 20)
    let lam3 := ababcbUpperLam (1 / 20)
    lam1 < lam2 ∧ lam2 < lam3 ∧
      Polynomial.cubicRootSet 64 (-ababcbTraceNum (1 / 20)) (ababcbQuadNum (1 / 20))
        (-64 * ((1 : ℝ) / 20) ^ 6) = {lam1, lam2, lam3} ∧
      lam1 ∈ Set.Ioo ((1 : ℝ) / 10 ^ 6) (2 / 10 ^ 6) ∧
      lam2 ∈ Set.Ioo ((28 : ℝ) / 1000) (29 / 1000) ∧
      lam3 ∈ Set.Ioo ((305 : ℝ) / 1000) (306 / 1000) := by
  dsimp only
  obtain ⟨_, h12, h23, _, hset, _⟩ :=
    ababcbCharPolyNum_factor_of_mem_Ioo (mem_Ioo_specSplit_of_crit one_twentieth_mem_Ioo_crit)
  have h1m := ababcbLowerLam_one_twentieth_mem
  have h2m := ababcbMiddleLam_one_twentieth_mem
  have h3m := ababcbUpperLam_one_twentieth_mem
  have hroots : Polynomial.cubicRootSet 64 (-ababcbTraceNum (1 / 20)) (ababcbQuadNum (1 / 20))
      (-64 * ((1 : ℝ) / 20) ^ 6) =
      {ababcbLowerLam (1 / 20), ababcbMiddleLam (1 / 20), ababcbUpperLam (1 / 20)} := by
    ext lam; rw [Polynomial.mem_cubicRootSet_iff]
    have heq : 64 * lam ^ 3 + -ababcbTraceNum (1 / 20) * lam ^ 2 + ababcbQuadNum (1 / 20) * lam +
        -64 * ((1 : ℝ) / 20) ^ 6 = ababcbCharPolyNum (1 / 20) lam := by
      rw [ababcbCharPolyNum_apply]; ring
    rw [heq]; exact Set.ext_iff.mp hset lam
  exact ⟨h12, h23, hroots, ⟨by linarith [h1m.1], by linarith [h1m.2]⟩,
    ⟨by linarith [h2m.1], by linarith [h2m.2]⟩, ⟨by linarith [h3m.1], by linarith [h3m.2]⟩⟩

/-- Global sign propagation on `(0, ababcbCritR)` for the middle eigenvalue branch
`ababcbMiddleLam r`: `a - d < 0`, `b < 0`, and `0 < c`. -/
theorem ababcbMiddle_signs_of_mem_Ioo_crit {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR) :
    ababcbA r (ababcbMiddleLam r) - ababcbD r (ababcbMiddleLam r) < 0 ∧
      ababcbB r (ababcbMiddleLam r) < 0 ∧ 0 < ababcbC r (ababcbMiddleLam r) := by
  have hcont := branch_homog_cont branches_continuousOn_crit.2.1
  have hne : ∀ s ∈ Set.Ioo (0 : ℝ) ababcbCritR,
      ababcbA s (ababcbMiddleLam s) - ababcbD s (ababcbMiddleLam s) ≠ 0 ∧
      ababcbB s (ababcbMiddleLam s) ≠ 0 := fun s hs ↦ by
    have hcp : ababcbCp64 s (ababcbMiddleLam s) = 0 := by
      simpa [ababcbCp64_apply, ababcbCharPolyNum_apply] using
        ababcbCharPolyNum_ababcbMiddleLam (mem_Ioo_specSplit_of_crit hs)
    have hh := ababcb_homog_ne_zero_of_mem_Ioo_crit hs hcp
    exact ⟨hh.1, hh.2.1⟩
  obtain ⟨_, _, _, _, h2m, _⟩ := branches_r20_ordered
  obtain ⟨had20, hb20, _, _⟩ := ababcb_r20_middle_signs h2m
  have had := neg_on_Ioo_crit_of_r20 hcont.1 (fun s hs ↦ (hne s hs).1) had20 r hr
  have hb := neg_on_Ioo_crit_of_r20 hcont.2.1 (fun s hs ↦ (hne s hs).2) hb20 r hr
  have hspec := mem_Ioo_specSplit_of_crit hr
  exact ⟨had, hb, ababcbC_pos_of_mem_Ioo_crit hr
    ((ababcbLowerLam_pos hspec).trans (ababcbLowerLam_lt_middleLam hspec))⟩

/-- On `(0, ababcbCritR)`, the middle eigenvalue branch admits no nonnegative fixed point
`x ≥ 0` of the position homography. -/
theorem ababcbMiddle_no_nonneg_fixedPt {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR)
    (hx : 0 ≤ x) :
    ababcbC r (ababcbMiddleLam r) * x ^ 2 +
      (ababcbD r (ababcbMiddleLam r) - ababcbA r (ababcbMiddleLam r)) * x -
      ababcbB r (ababcbMiddleLam r) ≠ 0 := by
  obtain ⟨had, hb, hc⟩ := ababcbMiddle_signs_of_mem_Ioo_crit hr
  exact ababcbFixedPt_quad_ne_zero_of_neg_signs hc had hb hx

/-- At step 6 (`.b` collision), the second relative distance coordinate `p_6[1]` vanishes
whenever `q_5[1] ≠ 0`. -/
theorem ababcbStepP6_one {r u v x : ℝ} (hq5 : ababcbStepQ5 r u v 1 ≠ 0) :
    ababcbStepP6 r u v x 1 = 0 := by
  simp only [ababcbStepP6_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hq5]; ring

private lemma r20_lower_ad_b_apd_den :
    let lam := ababcbLowerLam (1 / 20)
    0 < ababcbA (1 / 20) lam - ababcbD (1 / 20) lam ∧ 0 < ababcbB (1 / 20) lam ∧
    0 < ababcbA (1 / 20) lam + ababcbD (1 / 20) lam ∧ ababcbEigDenExpr (1 / 20) lam < 0 := by
  dsimp only
  have hm := ababcbLowerLam_one_twentieth_mem
  have hsq_lo : ((18 : ℝ) / 10 ^ 7) ^ 2 ≤ ababcbLowerLam (1 / 20) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hm.1.le 2
  have hsq_hi : ababcbLowerLam (1 / 20) ^ 2 ≤ ((19 : ℝ) / 10 ^ 7) ^ 2 :=
    pow_le_pow_left₀ (by linarith [hm.1]) hm.2.le 2
  have hlo : (18 : ℝ) / 10 ^ 7 < ababcbLowerLam (1 / 20) := hm.1
  have hhi : ababcbLowerLam (1 / 20) < 19 / 10 ^ 7 := hm.2
  refine ⟨by simp only [ababcbA_apply, ababcbD_apply]; linarith,
    by simp only [ababcbB_apply]; linarith,
    by simp only [ababcbA_apply, ababcbD_apply]; linarith,
    by simp only [ababcbEigDenExpr_apply]; linarith⟩

private lemma r20_upper_ad_b_apd_den :
    let lam := ababcbUpperLam (1 / 20)
    0 < ababcbA (1 / 20) lam - ababcbD (1 / 20) lam ∧ 0 < ababcbB (1 / 20) lam ∧
    ababcbA (1 / 20) lam + ababcbD (1 / 20) lam < 0 ∧ 0 < ababcbEigDenExpr (1 / 20) lam := by
  dsimp only
  have hm := ababcbUpperLam_one_twentieth_mem
  have hsq_lo : ((305 : ℝ) / 10 ^ 3) ^ 2 ≤ ababcbUpperLam (1 / 20) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hm.1.le 2
  have hsq_hi : ababcbUpperLam (1 / 20) ^ 2 ≤ ((306 : ℝ) / 10 ^ 3) ^ 2 :=
    pow_le_pow_left₀ (by linarith [hm.1]) hm.2.le 2
  have hlo : (305 : ℝ) / 10 ^ 3 < ababcbUpperLam (1 / 20) := hm.1
  have hhi : ababcbUpperLam (1 / 20) < 306 / 10 ^ 3 := hm.2
  refine ⟨by simp only [ababcbA_apply, ababcbD_apply]; linarith,
    by simp only [ababcbB_apply]; linarith,
    by simp only [ababcbA_apply, ababcbD_apply]; linarith,
    by simp only [ababcbEigDenExpr_apply]; linarith⟩

private def CommonBranchSigns (r lam : ℝ) : Prop :=
  let u := ababcbUExpr r lam; let v := ababcbVExpr r lam; let x := ababcbFixedPtPlus r lam
  0 < ababcbDiscF r lam ∧ 0 < ababcbA r lam - ababcbD r lam ∧ 0 < ababcbB r lam ∧
    0 < ababcbC r lam ∧ 0 < ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam ∧
    0 < x ∧ ababcbFixedPtMinus r lam < 0 ∧ 0 < u ∧ ababcbStepQ1 r u v 1 < 0 ∧
    ababcbStepQ2 r u v 0 < 0 ∧ ababcbStepQ3 r u v 1 < 0 ∧ ababcbStepQ4 r u v 2 < 0 ∧
    ababcbStepQ5 r u v 1 < 0 ∧ 0 < ababcbStepP4 r u v x 2 ∧ 0 < ababcbStepP5 r u v x 0 ∧
    ababcbStepP1 r u v x 0 = 0 ∧ ababcbStepP1 r u v x 1 = u ∧
    ababcbStepP2 r u v x 1 = 0 ∧ 0 < ababcbStepP2 r u v x 0 ∧
    ababcbStepP3 r u v x 0 = 0 ∧ 0 < ababcbStepP3 r u v x 1 ∧
    ababcbStepP4 r u v x 1 = 0 ∧ 0 < ababcbStepP4 r u v x 0 ∧
    ababcbStepP5 r u v x 2 = 0 ∧ 0 < ababcbStepP5 r u v x 1 ∧
    0 < ababcbStepP1 r u v x 2 ∧ 0 < ababcbStepP2 r u v x 2 ∧
    0 < ababcbStepP3 r u v x 2

private lemma common_branch_signs_of_r20 {br : ℝ → ℝ}
    (hbr_cont : ContinuousOn br (Set.Ioo (0 : ℝ) ababcbCritR))
    (hbr_cp : ∀ r ∈ Set.Ioo (0 : ℝ) ababcbCritR, ababcbCp64 r (br r) = 0)
    (hbr_pos : ∀ r ∈ Set.Ioo (0 : ℝ) ababcbCritR, 0 < br r)
    (hr20 :
      let lam := br (1 / 20); let u := ababcbUExpr (1 / 20) lam
      let v := ababcbVExpr (1 / 20) lam; let x := ababcbFixedPtPlus (1 / 20) lam
      0 < ababcbA (1 / 20) lam - ababcbD (1 / 20) lam ∧ 0 < ababcbB (1 / 20) lam ∧
      0 < ababcbA (1 / 20) lam * ababcbD (1 / 20) lam -
        ababcbB (1 / 20) lam * ababcbC (1 / 20) lam ∧
      0 < u ∧ ababcbStepQ1 (1 / 20) u v 1 < 0 ∧ ababcbStepQ2 (1 / 20) u v 0 < 0 ∧
      ababcbStepQ3 (1 / 20) u v 1 < 0 ∧ ababcbStepQ4 (1 / 20) u v 2 < 0 ∧
      ababcbStepQ5 (1 / 20) u v 1 < 0 ∧ 0 < ababcbStepP4 (1 / 20) u v x 2 ∧
      0 < ababcbStepP5 (1 / 20) u v x 0) :
    ∀ r ∈ Set.Ioo (0 : ℝ) ababcbCritR, CommonBranchSigns r (br r) := by
  rcases hr20 with ⟨had20, hb20, hdet20, hu20, hq1_20, hq2_20, hq3_20, hq4_20, hq5_20,
    hp42_20, hp50_20⟩
  have hc := branch_homog_cont hbr_cont
  have hhom_ne : ∀ s ∈ Set.Ioo (0 : ℝ) ababcbCritR,
      ababcbA s (br s) - ababcbD s (br s) ≠ 0 ∧ ababcbB s (br s) ≠ 0 ∧
      ababcbA s (br s) * ababcbD s (br s) - ababcbB s (br s) * ababcbC s (br s) ≠ 0 :=
    fun s hs ↦ let h := ababcb_homog_ne_zero_of_mem_Ioo_crit hs (hbr_cp s hs)
      ⟨h.1, h.2.1, h.2.2.2.2.1⟩
  have had_all := pos_on_Ioo_crit_of_r20 hc.1 (fun s hs ↦ (hhom_ne s hs).1) had20
  have hb_all := pos_on_Ioo_crit_of_r20 hc.2.1 (fun s hs ↦ (hhom_ne s hs).2.1) hb20
  have hdet_all := pos_on_Ioo_crit_of_r20 hc.2.2.2.1 (fun s hs ↦ (hhom_ne s hs).2.2) hdet20
  have hc_all : ∀ s ∈ Set.Ioo (0 : ℝ) ababcbCritR, 0 < ababcbC s (br s) :=
    fun s hs ↦ ababcbC_pos_of_mem_Ioo_crit hs (hbr_pos s hs)
  have hx_props : ∀ s ∈ Set.Ioo (0 : ℝ) ababcbCritR,
      0 < ababcbDiscF s (br s) ∧ 0 < ababcbFixedPtPlus s (br s) ∧
        ababcbFixedPtMinus s (br s) < 0 := fun s hs ↦
    ababcbFixedPtPlus_pos_of_pos (hc_all s hs) (had_all s hs) (hb_all s hs)
  have hpair : ContinuousOn (fun s ↦ (s, br s)) (Set.Ioo (0 : ℝ) ababcbCritR) :=
    continuousOn_id.prodMk hbr_cont
  have hden_ne : ∀ s ∈ Set.Ioo (0 : ℝ) ababcbCritR, ababcbEigDenExpr s (br s) ≠ 0 :=
    fun s hs ↦ (ababcb_velCores_ne_zero_of_mem_Ioo_crit hs (hbr_cp s hs)).1
  have hu_cont : ContinuousOn (fun s ↦ ababcbUExpr s (br s)) (Set.Ioo (0 : ℝ) ababcbCritR) := by
    have hn : Continuous fun p : ℝ × ℝ ↦
        p.1 * (16 * p.2 - p.1 ^ 4 + 8 * p.1 ^ 3 + 2 * p.1 ^ 2 + 8 * p.1 - 1) := by fun_prop
    have hd : Continuous fun p : ℝ × ℝ ↦ 2 * (p.1 + 1) * ababcbEigDenExpr p.1 p.2 := by
      simp only [ababcbEigDenExpr_apply]; fun_prop
    exact ((hn.comp_continuousOn hpair).div (hd.comp_continuousOn hpair) fun s hs ↦
      mul_ne_zero (mul_ne_zero two_ne_zero (by linarith [hs.1])) (hden_ne s hs)).congr
      fun s _ ↦ ababcbUExpr_apply s (br s)
  have hv_cont : ContinuousOn (fun s ↦ ababcbVExpr s (br s)) (Set.Ioo (0 : ℝ) ababcbCritR) := by
    have hn : Continuous fun p : ℝ × ℝ ↦
        -(p.2 * (64 * p.2 - p.1 ^ 6 + 10 * p.1 ^ 5 - 23 * p.1 ^ 4 + 44 * p.1 ^ 3 + p.1 ^ 2 +
          42 * p.1 - 9) + p.1 ^ 2 * (20 * p.1 ^ 4 - 32 * p.1 ^ 3 + 8 * p.1 ^ 2 + 4)) := by
      fun_prop
    have hd : Continuous fun p : ℝ × ℝ ↦ 4 * (p.1 + 1) ^ 2 * ababcbEigDenExpr p.1 p.2 := by
      simp only [ababcbEigDenExpr_apply]; fun_prop
    exact ((hn.comp_continuousOn hpair).div (hd.comp_continuousOn hpair) fun s hs ↦
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (by linarith [hs.1])))
        (hden_ne s hs)).congr fun s _ ↦ ababcbVExpr_apply s (br s)
  have hq_ne := fun s hs ↦ ababcb_stepQ_ne_zero_of_mem_Ioo_crit hs (hbr_cp s hs)
  have htrip : ContinuousOn (fun s ↦ (s, ababcbUExpr s (br s), ababcbVExpr s (br s)))
      (Set.Ioo (0 : ℝ) ababcbCritR) := continuousOn_id.prodMk (hu_cont.prodMk hv_cont)
  have hu_all := pos_on_Ioo_crit_of_r20 hu_cont (fun s hs ↦ (hq_ne s hs).1) hu20
  have hq1_all := neg_on_Ioo_crit_of_r20
    (((by simp only [ababcbVelQ1_apply]; fun_prop :
        Continuous fun t : ℝ × ℝ × ℝ ↦ ababcbVelQ1 t.1 t.2.1).comp_continuousOn htrip).congr
      fun s _ ↦ (ababcbStepQ_vel_eq s (ababcbUExpr s (br s)) (ababcbVExpr s (br s))).1)
    (fun s hs ↦ (hq_ne s hs).2.1) hq1_20
  have hq2_all := neg_on_Ioo_crit_of_r20
    (((by simp only [ababcbVelQ2_apply]; fun_prop :
        Continuous fun t : ℝ × ℝ × ℝ ↦ ababcbVelQ2 t.1 t.2.1).comp_continuousOn htrip).congr
      fun s _ ↦ (ababcbStepQ_vel_eq s (ababcbUExpr s (br s)) (ababcbVExpr s (br s))).2.1)
    (fun s hs ↦ (hq_ne s hs).2.2.1) hq2_20
  have hq3_all := neg_on_Ioo_crit_of_r20
    (((by simp only [ababcbVelQ3_apply]; fun_prop :
        Continuous fun t : ℝ × ℝ × ℝ ↦ ababcbVelQ3 t.1 t.2.1).comp_continuousOn htrip).congr
      fun s _ ↦ (ababcbStepQ_vel_eq s (ababcbUExpr s (br s)) (ababcbVExpr s (br s))).2.2.1)
    (fun s hs ↦ (hq_ne s hs).2.2.2.1) hq3_20
  have hq4_all := neg_on_Ioo_crit_of_r20
    (((by simp only [ababcbVelQ4_apply]; fun_prop :
        Continuous fun t : ℝ × ℝ × ℝ ↦ ababcbVelQ4 t.1 t.2.1 t.2.2).comp_continuousOn
      htrip).congr
      fun s _ ↦ (ababcbStepQ_vel_eq s (ababcbUExpr s (br s)) (ababcbVExpr s (br s))).2.2.2.1)
    (fun s hs ↦ (hq_ne s hs).2.2.2.2.1) hq4_20
  have hq5_all := neg_on_Ioo_crit_of_r20
    (((by simp only [ababcbVelQ5_apply]; fun_prop :
        Continuous fun t : ℝ × ℝ × ℝ ↦ ababcbVelQ5 t.1 t.2.1 t.2.2).comp_continuousOn
      htrip).congr
      fun s _ ↦ (ababcbStepQ_vel_eq s (ababcbUExpr s (br s)) (ababcbVExpr s (br s))).2.2.2.2)
    (fun s hs ↦ (hq_ne s hs).2.2.2.2.2) hq5_20
  have hx_cont : ContinuousOn (fun s ↦ ababcbFixedPtPlus s (br s))
      (Set.Ioo (0 : ℝ) ababcbCritR) := by
    have hn : Continuous fun p : ℝ × ℝ ↦
        ababcbA p.1 p.2 - ababcbD p.1 p.2 + Real.sqrt (ababcbDiscF p.1 p.2) := by
      simp only [ababcbDiscF_apply, ababcbA_apply, ababcbB_apply, ababcbC_apply,
        ababcbD_apply]; fun_prop
    have hd : Continuous fun p : ℝ × ℝ ↦ 2 * ababcbC p.1 p.2 := by
      simp only [ababcbC_apply]; fun_prop
    exact ((hn.comp_continuousOn hpair).div (hd.comp_continuousOn hpair) fun s hs ↦
      mul_ne_zero two_ne_zero (hc_all s hs).ne').congr fun s _ ↦ ababcbFixedPtPlus_apply s (br s)
  have htrip_x : ContinuousOn (fun s ↦ (s, br s, ababcbFixedPtPlus s (br s)))
      (Set.Ioo (0 : ℝ) ababcbCritR) := continuousOn_id.prodMk (hbr_cont.prodMk hx_cont)
  have hp42_eq : ∀ s ∈ Set.Ioo (0 : ℝ) ababcbCritR,
      ababcbStepP4 s (ababcbUExpr s (br s)) (ababcbVExpr s (br s))
        (ababcbFixedPtPlus s (br s)) 2 =
      ababcbP3t4Num s (br s) (ababcbFixedPtPlus s (br s)) / ababcbP3t4Den s (br s) := by
    intro s hs
    obtain ⟨hd, _, hq1, hq2, hq3, _⟩ := ababcb_velCores_ne_zero_of_mem_Ioo_crit hs (hbr_cp s hs)
    exact ababcbStepP4_two (sub_ne_zero.mpr (hs.2.trans ababcbCritR_lt_one).ne)
      (by linarith [hs.1]) hd hq1 hq2 hq3
  have hp50_eq : ∀ s ∈ Set.Ioo (0 : ℝ) ababcbCritR,
      ababcbStepP5 s (ababcbUExpr s (br s)) (ababcbVExpr s (br s))
        (ababcbFixedPtPlus s (br s)) 0 =
      ababcbP1t5Num s (br s) (ababcbFixedPtPlus s (br s)) / ababcbP1t5Den s (br s) := by
    intro s hs
    obtain ⟨hd, _, hq1, hq2, hq3, hq4⟩ := ababcb_velCores_ne_zero_of_mem_Ioo_crit hs (hbr_cp s hs)
    exact ababcbStepP5_zero (sub_ne_zero.mpr (hs.2.trans ababcbCritR_lt_one).ne)
      (by linarith [hs.1]) hd hq1 hq2 hq3 hq4
  have hp42_cont : ContinuousOn
      (fun s ↦ ababcbStepP4 s (ababcbUExpr s (br s)) (ababcbVExpr s (br s))
        (ababcbFixedPtPlus s (br s)) 2) (Set.Ioo (0 : ℝ) ababcbCritR) := by
    have hn : Continuous fun t : ℝ × ℝ × ℝ ↦ ababcbP3t4Num t.1 t.2.1 t.2.2 := by
      simp only [ababcbP3t4Num_apply, ababcbP3t4Den_apply, ababcbPosQ4_apply]; fun_prop
    have hd : Continuous fun p : ℝ × ℝ ↦ ababcbP3t4Den p.1 p.2 := by
      simp only [ababcbP3t4Den_apply]; fun_prop
    exact ((hn.comp_continuousOn htrip_x).div (hd.comp_continuousOn hpair) fun s hs ↦ by
      change ababcbP3t4Den s (br s) ≠ 0
      have hq3 := (ababcb_velCores_ne_zero_of_mem_Ioo_crit hs (hbr_cp s hs)).2.2.2.2.1
      have hid : ababcbP3t4Den s (br s) = -16 * ababcbVelQ3Core s (br s) := by
        simp only [ababcbP3t4Den_apply, ababcbVelQ3Core_apply]; ring
      rw [hid]; exact mul_ne_zero (by norm_num) hq3).congr fun s hs ↦ hp42_eq s hs
  have hp50_cont : ContinuousOn
      (fun s ↦ ababcbStepP5 s (ababcbUExpr s (br s)) (ababcbVExpr s (br s))
        (ababcbFixedPtPlus s (br s)) 0) (Set.Ioo (0 : ℝ) ababcbCritR) := by
    have hn : Continuous fun t : ℝ × ℝ × ℝ ↦ ababcbP1t5Num t.1 t.2.1 t.2.2 := by
      simp only [ababcbP1t5Num_apply, ababcbP1t5C1_apply, ababcbP1t5C0_apply]; fun_prop
    have hd : Continuous fun p : ℝ × ℝ ↦ ababcbP1t5Den p.1 p.2 := by
      simp only [ababcbP1t5Den_apply, ababcbVelQ4Core_apply]; fun_prop
    exact ((hn.comp_continuousOn htrip_x).div (hd.comp_continuousOn hpair) fun s hs ↦ by
      change ababcbP1t5Den s (br s) ≠ 0
      have hq4 := (ababcb_velCores_ne_zero_of_mem_Ioo_crit hs (hbr_cp s hs)).2.2.2.2.2
      rw [ababcbP1t5Den_apply]; exact mul_ne_zero (by norm_num) hq4).congr fun s hs ↦ hp50_eq s hs
  have hp_ne : ∀ s ∈ Set.Ioo (0 : ℝ) ababcbCritR,
      ababcbStepP4 s (ababcbUExpr s (br s)) (ababcbVExpr s (br s))
        (ababcbFixedPtPlus s (br s)) 2 ≠ 0 ∧
      ababcbStepP5 s (ababcbUExpr s (br s)) (ababcbVExpr s (br s))
        (ababcbFixedPtPlus s (br s)) 0 ≠ 0 := fun s hs ↦ by
    have hfix := ababcbFixedPtPlus_quad (hc_all s hs).ne' (hx_props s hs).1.le
    obtain ⟨_, _, hp4_ne, hp5_ne⟩ :=
      ababcb_posQ4_posQ5_ne_zero_of_mem_Ioo_crit hs (hbr_cp s hs) hfix
    obtain ⟨_, _, _, _, hq3, hq4⟩ := ababcb_velCores_ne_zero_of_mem_Ioo_crit hs (hbr_cp s hs)
    have hp3den : ababcbP3t4Den s (br s) ≠ 0 := by
      have hid : ababcbP3t4Den s (br s) = -16 * ababcbVelQ3Core s (br s) := by
        simp only [ababcbP3t4Den_apply, ababcbVelQ3Core_apply]; ring
      rw [hid]; exact mul_ne_zero (by norm_num) hq3
    have hp1den : ababcbP1t5Den s (br s) ≠ 0 := by
      rw [ababcbP1t5Den_apply]; exact mul_ne_zero (by norm_num) hq4
    rw [hp42_eq s hs, hp50_eq s hs]; exact ⟨div_ne_zero hp4_ne hp3den, div_ne_zero hp5_ne hp1den⟩
  have hp42_all := pos_on_Ioo_crit_of_r20 hp42_cont (fun s hs ↦ (hp_ne s hs).1) hp42_20
  have hp50_all := pos_on_Ioo_crit_of_r20 hp50_cont (fun s hs ↦ (hp_ne s hs).2) hp50_20
  intro r hr; obtain ⟨hΔ, hx, hxm⟩ := hx_props r hr; have hp42 := hp42_all r hr
  obtain ⟨hp10, hp11, hp21, hp20, hp30, hp31, hp41, hp40, hp52, hp51, hp12, hp22, hp32⟩ :=
    ababcb_stepP_pos_of_vel_and_endpoints hr.1 hx (hu_all r hr) (hq1_all r hr) (hq2_all r hr)
      (hq3_all r hr) (hq4_all r hr) hp42
  exact ⟨hΔ, had_all r hr, hb_all r hr, hc_all r hr, hdet_all r hr, hx, hxm, hu_all r hr,
    hq1_all r hr, hq2_all r hr, hq3_all r hr, hq4_all r hr, hq5_all r hr, hp42, hp50_all r hr,
    hp10, hp11, hp21, hp20, hp30, hp31, hp41, hp40, hp52, hp51, hp12, hp22, hp32⟩

private lemma branch_swap_and_p6_of_mem_Ioo_crit {r lam x : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR)
    (hlam_mem : lam = ababcbLowerLam r ∨ lam = ababcbUpperLam r)
    (hc : 0 < ababcbC r lam) (hΔ : 0 < ababcbDiscF r lam) (hx : 0 < x)
    (hx_eq : x = ababcbFixedPtPlus r lam)
    (hq5 : ababcbStepQ5 r (ababcbUExpr r lam) (ababcbVExpr r lam) 1 < 0) :
    let μ := ababcbP1t6Num r lam x / ababcbP1t6Den r lam
    ababcbC r lam * x + ababcbD r lam ≠ 0 ∧ ababcbFixedPtMap r lam x = x ∧
    (lam = ababcbLowerLam r → μ = ababcbUpperLam r ∧ lam < μ) ∧
    (lam = ababcbUpperLam r → μ = ababcbLowerLam r ∧ μ < lam) ∧
    0 < μ ∧ μ < 1 ∧ ababcbStepP6 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 0 = μ ∧
    0 < ababcbStepP6 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 0 ∧
    ababcbStepP6 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 1 = 0 ∧
    ababcbStepP6 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 2 = μ * x ∧
    0 < ababcbStepP6 r (ababcbUExpr r lam) (ababcbVExpr r lam) x 2 := by
  dsimp only
  have hspec := mem_Ioo_specSplit_of_crit hr
  obtain ⟨hl_pos, h12, h23, hu_lt1, hset, _⟩ := ababcbCharPolyNum_factor_of_mem_Ioo hspec
  have hcp : ababcbCp64 r lam = 0 := by
    have h0 : ababcbCharPolyNum r lam = 0 := by
      rcases hlam_mem with rfl | rfl
      · exact ababcbCharPolyNum_ababcbLowerLam hspec
      · exact ababcbCharPolyNum_ababcbUpperLam_of_lt_specSplitR hspec
    simpa [ababcbCp64_apply, ababcbCharPolyNum_apply] using h0
  have hfix : ababcbC r lam * x ^ 2 + (ababcbD r lam - ababcbA r lam) * x -
      ababcbB r lam = 0 := by rw [hx_eq]; exact ababcbFixedPtPlus_quad hc.ne' hΔ.le
  obtain ⟨_, _, _, _, hp60, hp62⟩ := ababcb_mu_swap hr hcp hfix
  have hroots : Polynomial.cubicRootSet 64 (-ababcbTraceNum r) (ababcbQuadNum r)
      (-64 * r ^ 6) = {ababcbLowerLam r, ababcbMiddleLam r, ababcbUpperLam r} := by
    ext y; rw [Polynomial.mem_cubicRootSet_iff]
    have hy : 64 * y ^ 3 + -ababcbTraceNum r * y ^ 2 + ababcbQuadNum r * y + -64 * r ^ 6 =
        ababcbCharPolyNum r y := by rw [ababcbCharPolyNum_apply]; ring
    rw [hy]; exact Set.ext_iff.mp hset y
  obtain ⟨had2, hb2, _⟩ := ababcbMiddle_signs_of_mem_Ioo_crit hr
  have hsw := ababcb_mu_swap_branches hr h12 h23 hroots hx.le had2 hb2
  have hlo : lam = ababcbLowerLam r → ababcbP1t6Num r lam x / ababcbP1t6Den r lam =
      ababcbUpperLam r ∧ lam < ababcbP1t6Num r lam x / ababcbP1t6Den r lam :=
    fun h ↦ by subst h; exact hsw.2 hfix
  have hup : lam = ababcbUpperLam r → ababcbP1t6Num r lam x / ababcbP1t6Den r lam =
      ababcbLowerLam r ∧ ababcbP1t6Num r lam x / ababcbP1t6Den r lam < lam :=
    fun h ↦ by subst h; exact hsw.1 hfix
  have hmu_bounds : 0 < ababcbP1t6Num r lam x / ababcbP1t6Den r lam ∧
      ababcbP1t6Num r lam x / ababcbP1t6Den r lam < 1 := by
    rcases hlam_mem with h | h
    · rw [(hlo h).1]; exact ⟨hl_pos.trans (h12.trans h23), hu_lt1⟩
    · rw [(hup h).1]; exact ⟨hl_pos, (h12.trans h23).trans hu_lt1⟩
  have hlam_ne : lam ≠ 0 := lam_ne_zero_of_ababcbCp64_eq_zero hr.1.ne' hcp
  have hp1t6_ne : ababcbP1t6Num r lam x ≠ 0 :=
    fun h0 ↦ hmu_bounds.1.ne' (by rw [h0, zero_div])
  have hcd_ne : ababcbC r lam * x + ababcbD r lam ≠ 0 := by
    have hcd : ababcbC r lam * x + ababcbD r lam = lam * ababcbP1t6Num r lam x := by
      simp only [ababcbC_apply, ababcbD_apply, ababcbP1t6Num_apply]; ring
    rw [hcd]; exact mul_ne_zero hlam_ne hp1t6_ne
  have hmap : ababcbFixedPtMap r lam x = x := by
    rw [hx_eq]; exact ababcbFixedPtMap_fixedPtPlus hc.ne' hΔ.le (hx_eq ▸ hcd_ne)
  exact ⟨hcd_ne, hmap, hlo, hup, hmu_bounds.1, hmu_bounds.2, hp60, hp60 ▸ hmu_bounds.1,
    ababcbStepP6_one hq5.ne, hp62, hp62 ▸ mul_pos hmu_bounds.1 hx⟩

/-- Complete global sign, velocity, position, fixed-point, derivative, and eigenvalue-swap
properties on `(0, ababcbCritR)` for the lower eigenvalue branch `ababcbLowerLam r`. -/
theorem ababcbLower_signs_of_mem_Ioo_crit {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR) :
    let lam := ababcbLowerLam r; let u := ababcbUExpr r lam; let v := ababcbVExpr r lam
    let x := ababcbFixedPtPlus r lam; let μ := ababcbP1t6Num r lam x / ababcbP1t6Den r lam
    0 < ababcbDiscF r lam ∧ 0 < ababcbA r lam - ababcbD r lam ∧ 0 < ababcbB r lam ∧
    0 < ababcbC r lam ∧ 0 < ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam ∧
    0 < x ∧ ababcbFixedPtMinus r lam < 0 ∧ 0 < ababcbA r lam + ababcbD r lam ∧
    ababcbEigDenExpr r lam < 0 ∧ 0 < u ∧ ababcbStepQ1 r u v 1 < 0 ∧
    ababcbStepQ2 r u v 0 < 0 ∧ ababcbStepQ3 r u v 1 < 0 ∧ ababcbStepQ4 r u v 2 < 0 ∧
    ababcbStepQ5 r u v 1 < 0 ∧ 0 < ababcbStepP4 r u v x 2 ∧ 0 < ababcbStepP5 r u v x 0 ∧
    ababcbStepP1 r u v x 0 = 0 ∧ ababcbStepP1 r u v x 1 = u ∧
    ababcbStepP2 r u v x 1 = 0 ∧ 0 < ababcbStepP2 r u v x 0 ∧
    ababcbStepP3 r u v x 0 = 0 ∧ 0 < ababcbStepP3 r u v x 1 ∧
    ababcbStepP4 r u v x 1 = 0 ∧ 0 < ababcbStepP4 r u v x 0 ∧
    ababcbStepP5 r u v x 2 = 0 ∧ 0 < ababcbStepP5 r u v x 1 ∧
    0 < ababcbStepP1 r u v x 2 ∧ 0 < ababcbStepP2 r u v x 2 ∧
    0 < ababcbStepP3 r u v x 2 ∧ ababcbC r lam * x + ababcbD r lam ≠ 0 ∧
    ababcbFixedPtMap r lam x = x ∧ μ = ababcbUpperLam r ∧ lam < μ ∧ 0 < μ ∧ μ < 1 ∧
    0 < (ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam) /
      (ababcbC r lam * x + ababcbD r lam) ^ 2 ∧
    (ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam) /
      (ababcbC r lam * x + ababcbD r lam) ^ 2 < 1 ∧
    ababcbStepP6 r u v x 0 = μ ∧ 0 < ababcbStepP6 r u v x 0 ∧
    ababcbStepP6 r u v x 1 = 0 ∧ ababcbStepP6 r u v x 2 = μ * x ∧
    0 < ababcbStepP6 r u v x 2 := by
  dsimp only
  have hcont := branches_continuousOn_crit.1
  have hcp : ∀ s ∈ Set.Ioo (0 : ℝ) ababcbCritR, ababcbCp64 s (ababcbLowerLam s) = 0 := fun s hs ↦
    by simpa [ababcbCp64_apply, ababcbCharPolyNum_apply] using
      ababcbCharPolyNum_ababcbLowerLam (mem_Ioo_specSplit_of_crit hs)
  have hpos : ∀ s ∈ Set.Ioo (0 : ℝ) ababcbCritR, 0 < ababcbLowerLam s :=
    fun s hs ↦ ababcbLowerLam_pos (mem_Ioo_specSplit_of_crit hs)
  obtain ⟨h12_20, h23_20, hroots_20, h1m_20, h2m_20, h3m_20⟩ := branches_r20_ordered
  obtain ⟨hl_20, _⟩ := ababcb_r20_lower_and_upper_signs h12_20 h23_20 hroots_20 h1m_20 h2m_20 h3m_20
  obtain ⟨had20, hb20, hapd20, hden20⟩ := r20_lower_ad_b_apd_den
  obtain ⟨hΔ, had, hb, hc, hdet, hx, hxm, hu, hq1, hq2, hq3, hq4, hq5, hp42, hp50, hp10, hp11,
    hp21, hp20, hp30, hp31, hp41, hp40, hp52, hp51, hp12, hp22, hp32⟩ :=
    common_branch_signs_of_r20 hcont hcp hpos ⟨had20, hb20, hl_20.2.2.1, hl_20.2.2.2.1,
      hl_20.2.2.2.2.1, hl_20.2.2.2.2.2.1, hl_20.2.2.2.2.2.2.1, hl_20.2.2.2.2.2.2.2.1,
      hl_20.2.2.2.2.2.2.2.2.1, hl_20.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hl_20.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ r hr
  have hhc := branch_homog_cont hcont
  have hapd := pos_on_Ioo_crit_of_r20 hhc.2.2.1
    (fun s hs ↦ (ababcb_homog_ne_zero_of_mem_Ioo_crit hs (hcp s hs)).2.2.2.1) hapd20 r hr
  have hden := neg_on_Ioo_crit_of_r20 hhc.2.2.2.2
    (fun s hs ↦ (ababcb_velCores_ne_zero_of_mem_Ioo_crit hs (hcp s hs)).1) hden20 r hr
  obtain ⟨hcd_ne, hmap, hlo, _, hmu0, hmu1, hp60, hp60_pos, hp61, hp62, hp62_pos⟩ :=
    branch_swap_and_p6_of_mem_Ioo_crit hr (Or.inl rfl) hc hΔ hx rfl hq5
  obtain ⟨hmu_eq, hlam_lt⟩ := hlo rfl
  obtain ⟨hd_pos, hd_lt⟩ := ababcbFixedPtMap_deriv_lt_one_of_add_pos hc.ne' hΔ hdet hapd
  exact ⟨hΔ, had, hb, hc, hdet, hx, hxm, hapd, hden, hu, hq1, hq2, hq3, hq4, hq5, hp42, hp50,
    hp10, hp11, hp21, hp20, hp30, hp31, hp41, hp40, hp52, hp51, hp12, hp22, hp32, hcd_ne, hmap,
    hmu_eq, hlam_lt, hmu0, hmu1, hd_pos, hd_lt, hp60, hp60_pos, hp61, hp62, hp62_pos⟩

/-- Complete global sign, velocity, position, fixed-point, derivative, and eigenvalue-swap
properties on `(0, ababcbCritR)` for the upper eigenvalue branch `ababcbUpperLam r`. -/
theorem ababcbUpper_signs_of_mem_Ioo_crit {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbCritR) :
    let lam := ababcbUpperLam r; let u := ababcbUExpr r lam; let v := ababcbVExpr r lam
    let x := ababcbFixedPtPlus r lam; let μ := ababcbP1t6Num r lam x / ababcbP1t6Den r lam
    0 < ababcbDiscF r lam ∧ 0 < ababcbA r lam - ababcbD r lam ∧ 0 < ababcbB r lam ∧
    0 < ababcbC r lam ∧ 0 < ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam ∧
    0 < x ∧ ababcbFixedPtMinus r lam < 0 ∧ ababcbA r lam + ababcbD r lam < 0 ∧
    0 < ababcbEigDenExpr r lam ∧ 0 < u ∧ ababcbStepQ1 r u v 1 < 0 ∧
    ababcbStepQ2 r u v 0 < 0 ∧ ababcbStepQ3 r u v 1 < 0 ∧ ababcbStepQ4 r u v 2 < 0 ∧
    ababcbStepQ5 r u v 1 < 0 ∧ 0 < ababcbStepP4 r u v x 2 ∧ 0 < ababcbStepP5 r u v x 0 ∧
    ababcbStepP1 r u v x 0 = 0 ∧ ababcbStepP1 r u v x 1 = u ∧
    ababcbStepP2 r u v x 1 = 0 ∧ 0 < ababcbStepP2 r u v x 0 ∧
    ababcbStepP3 r u v x 0 = 0 ∧ 0 < ababcbStepP3 r u v x 1 ∧
    ababcbStepP4 r u v x 1 = 0 ∧ 0 < ababcbStepP4 r u v x 0 ∧
    ababcbStepP5 r u v x 2 = 0 ∧ 0 < ababcbStepP5 r u v x 1 ∧
    0 < ababcbStepP1 r u v x 2 ∧ 0 < ababcbStepP2 r u v x 2 ∧
    0 < ababcbStepP3 r u v x 2 ∧ ababcbC r lam * x + ababcbD r lam ≠ 0 ∧
    ababcbFixedPtMap r lam x = x ∧ μ = ababcbLowerLam r ∧ μ < lam ∧ 0 < μ ∧ μ < 1 ∧
    1 < (ababcbA r lam * ababcbD r lam - ababcbB r lam * ababcbC r lam) /
      (ababcbC r lam * x + ababcbD r lam) ^ 2 ∧
    ababcbStepP6 r u v x 0 = μ ∧ 0 < ababcbStepP6 r u v x 0 ∧
    ababcbStepP6 r u v x 1 = 0 ∧ ababcbStepP6 r u v x 2 = μ * x ∧
    0 < ababcbStepP6 r u v x 2 := by
  dsimp only
  have hcont := branches_continuousOn_crit.2.2
  have hcp : ∀ s ∈ Set.Ioo (0 : ℝ) ababcbCritR, ababcbCp64 s (ababcbUpperLam s) = 0 := fun s hs ↦
    by simpa [ababcbCp64_apply, ababcbCharPolyNum_apply] using
      ababcbCharPolyNum_ababcbUpperLam ⟨hs.1, hs.2.trans ababcbCritR_lt_one⟩
  have hpos : ∀ s ∈ Set.Ioo (0 : ℝ) ababcbCritR, 0 < ababcbUpperLam s :=
    fun s hs ↦ ababcbUpperLam_pos ⟨hs.1, hs.2.trans ababcbCritR_lt_one⟩
  obtain ⟨h12_20, h23_20, hroots_20, h1m_20, h2m_20, h3m_20⟩ := branches_r20_ordered
  obtain ⟨_, hu_20⟩ := ababcb_r20_lower_and_upper_signs h12_20 h23_20 hroots_20 h1m_20 h2m_20 h3m_20
  obtain ⟨had20, hb20, hapd20, hden20⟩ := r20_upper_ad_b_apd_den
  obtain ⟨hΔ, had, hb, hc, hdet, hx, hxm, hu, hq1, hq2, hq3, hq4, hq5, hp42, hp50, hp10, hp11,
    hp21, hp20, hp30, hp31, hp41, hp40, hp52, hp51, hp12, hp22, hp32⟩ :=
    common_branch_signs_of_r20 hcont hcp hpos ⟨had20, hb20, hu_20.2.2.1, hu_20.2.2.2.1,
      hu_20.2.2.2.2.1, hu_20.2.2.2.2.2.1, hu_20.2.2.2.2.2.2.1, hu_20.2.2.2.2.2.2.2.1,
      hu_20.2.2.2.2.2.2.2.2.1, hu_20.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hu_20.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ r hr
  have hhc := branch_homog_cont hcont
  have hapd := neg_on_Ioo_crit_of_r20 hhc.2.2.1
    (fun s hs ↦ (ababcb_homog_ne_zero_of_mem_Ioo_crit hs (hcp s hs)).2.2.2.1) hapd20 r hr
  have hden := pos_on_Ioo_crit_of_r20 hhc.2.2.2.2
    (fun s hs ↦ (ababcb_velCores_ne_zero_of_mem_Ioo_crit hs (hcp s hs)).1) hden20 r hr
  obtain ⟨hcd_ne, hmap, _, hup, hmu0, hmu1, hp60, hp60_pos, hp61, hp62, hp62_pos⟩ :=
    branch_swap_and_p6_of_mem_Ioo_crit hr (Or.inr rfl) hc hΔ hx rfl hq5
  obtain ⟨hmu_eq, hmu_lt⟩ := hup rfl
  have hd_gt := ababcbFixedPtMap_deriv_gt_one_of_add_neg hc.ne' hΔ hdet hapd
  exact ⟨hΔ, had, hb, hc, hdet, hx, hxm, hapd, hden, hu, hq1, hq2, hq3, hq4, hq5, hp42, hp50,
    hp10, hp11, hp21, hp20, hp30, hp31, hp41, hp40, hp52, hp51, hp12, hp22, hp32, hcd_ne, hmap,
    hmu_eq, hmu_lt, hmu0, hmu1, hd_gt, hp60, hp60_pos, hp61, hp62, hp62_pos⟩

end SubcriticalContinuity

/-! ### Part 2: Complete non-existence on `[ababcbCritR, 1)` -/

section CriticalAndSupercritical

private lemma ababcbOp_vec_sub_smul_entries_local (r lam u v : ℝ) :
    let q : EuclideanSpace ℝ (Fin 3) := !₂[-1, u, v]
    let d := ababcbOp r q - lam • q
    d 0 = ((r - 1) ^ 3 * (r ^ 3 - 3 * r ^ 2 - 5 * r - 9) / 64) * (-1) +
        ((r - 1) ^ 2 * (r ^ 3 - r ^ 2 + 7 * r + 9) / 32) * u +
        ((r + 1) ^ 2 / 4) * v - lam * (-1) ∧
      d 2 = ((r + 1) ^ 2 * (r ^ 4 - 12 * r ^ 3 + 42 * r ^ 2 - 20 * r + 5) / 64) * (-1) +
        ((r - 1) ^ 3 * (r ^ 2 - 4 * r - 5) / 32) * u +
        ((r - 1) ^ 2 / 4) * v - lam * v := by
  intro q d
  constructor
  · simp only [d, q, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ababcbOp_def, toLpLin_apply,
      ababcbMatrix_entries, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · simp only [d, q, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ababcbOp_def, toLpLin_apply,
      ababcbMatrix_entries, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma pos_sub_mul_sqrt (A B k : ℝ) (hA : 0 < A) (hk : 0 ≤ k)
    (hsq : k * B ^ 2 < A ^ 2) : 0 < A - B * Real.sqrt k := by
  by_contra hle; push Not at hle
  have h1 : A ≤ B * Real.sqrt k := by linarith
  have h2 : A ^ 2 ≤ (B * Real.sqrt k) ^ 2 := by nlinarith
  rw [mul_pow, Real.sq_sqrt hk] at h2; nlinarith

private lemma pos_mul_sqrt_sub (A B k : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (hk : 0 ≤ k)
    (hsq : A ^ 2 < k * B ^ 2) : 0 < B * Real.sqrt k - A := by
  by_contra hle; push Not at hle
  have h1 : B * Real.sqrt k ≤ A := by linarith
  have h2 : (B * Real.sqrt k) ^ 2 ≤ A ^ 2 := by
    nlinarith [mul_nonneg hB.le (Real.sqrt_nonneg k)]
  rw [mul_pow, Real.sq_sqrt hk] at h2; nlinarith

private lemma sqrt6_pows :
    Real.sqrt 6 ^ 2 = 6 ∧ Real.sqrt 6 ^ 3 = 6 * Real.sqrt 6 ∧ Real.sqrt 6 ^ 4 = 36 ∧
    Real.sqrt 6 ^ 5 = 36 * Real.sqrt 6 ∧ Real.sqrt 6 ^ 6 = 216 ∧
    Real.sqrt 6 ^ 7 = 216 * Real.sqrt 6 ∧ Real.sqrt 6 ^ 8 = 1296 ∧
    Real.sqrt 6 ^ 9 = 1296 * Real.sqrt 6 ∧ Real.sqrt 6 ^ 10 = 7776 := by
  have h2 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 6 ^ 3 = 6 * Real.sqrt 6 := by linear_combination Real.sqrt 6 * h2
  have h4 : Real.sqrt 6 ^ 4 = 36 := by linear_combination (Real.sqrt 6 ^ 2 + 6) * h2
  have h5 : Real.sqrt 6 ^ 5 = 36 * Real.sqrt 6 := by linear_combination Real.sqrt 6 * h4
  have h6 : Real.sqrt 6 ^ 6 = 216 := by
    linear_combination (Real.sqrt 6 ^ 4 + 6 * Real.sqrt 6 ^ 2 + 36) * h2
  have h7 : Real.sqrt 6 ^ 7 = 216 * Real.sqrt 6 := by linear_combination Real.sqrt 6 * h6
  have h8 : Real.sqrt 6 ^ 8 = 1296 := by linear_combination (Real.sqrt 6 ^ 4 + 36) * h4
  have h9 : Real.sqrt 6 ^ 9 = 1296 * Real.sqrt 6 := by linear_combination Real.sqrt 6 * h8
  have h10 : Real.sqrt 6 ^ 10 = 7776 := by
    linear_combination (Real.sqrt 6 ^ 6 + 36 * Real.sqrt 6 ^ 2) * h4 + 1296 * h2
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- At `r = ababcbCritR` and `lam = ababcbCritR ^ 2`, `ababcbVelUCore` vanishes. -/
theorem ababcbVelUCore_ababcbCritR_sq :
    ababcbVelUCore ababcbCritR (ababcbCritR ^ 2) = 0 := by
  rw [ababcbVelUCore_apply]
  linear_combination -(ababcbCritR + 1) ^ 2 * ababcbCritR_sq_sub_ten_add_one

/-- At `r = ababcbCritR` and `lam = ababcbCritR ^ 2`, `ababcbEigDenExpr` vanishes. -/
theorem ababcbEigDenExpr_ababcbCritR_sq :
    ababcbEigDenExpr ababcbCritR (ababcbCritR ^ 2) = 0 := by
  rw [ababcbEigDenExpr_apply]
  linear_combination -ababcbCritR * ababcbCritR_sq_sub_ten_add_one

/-- At `r = ababcbCritR`, any normalized eigenvector `!₂[-1, u, v]` for `lam = ababcbCritR ^ 2`
forces `u = (7 - 3 * Real.sqrt 6) / 5 < 0`, violating outgoing separation after step 0. -/
theorem ababcbCritR_middle_eigenvec_u_neg {u v : ℝ}
    (heig : ababcbOp ababcbCritR !₂[-1, u, v] = (ababcbCritR ^ 2) • !₂[-1, u, v]) :
    u = (7 - 3 * Real.sqrt 6) / 5 ∧ u < 0 := by
  have hsub : ababcbOp ababcbCritR !₂[-1, u, v] - (ababcbCritR ^ 2) • !₂[-1, u, v] = 0 :=
    sub_eq_zero.mpr heig
  obtain ⟨hd0, hd2⟩ :=
    ababcbOp_vec_sub_smul_entries_local ababcbCritR (ababcbCritR ^ 2) u v
  have h0 : (ababcbOp ababcbCritR !₂[-1, u, v] - (ababcbCritR ^ 2) • !₂[-1, u, v]) 0 = 0 := by
    rw [hsub]; rfl
  have h2 : (ababcbOp ababcbCritR !₂[-1, u, v] - (ababcbCritR ^ 2) • !₂[-1, u, v]) 2 = 0 := by
    rw [hsub]; rfl
  rw [hd0] at h0; rw [hd2] at h2
  obtain ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, _, _⟩ := sqrt6_pows
  have helim : ((ababcbCritR - 1) ^ 2 / 4 - ababcbCritR ^ 2) *
      (((ababcbCritR - 1) ^ 3 * (ababcbCritR ^ 3 - 3 * ababcbCritR ^ 2 - 5 * ababcbCritR - 9) /
          64) * (-1) +
        ((ababcbCritR - 1) ^ 2 * (ababcbCritR ^ 3 - ababcbCritR ^ 2 + 7 * ababcbCritR + 9) /
          32) * u +
        ((ababcbCritR + 1) ^ 2 / 4) * v - ababcbCritR ^ 2 * (-1)) -
      ((ababcbCritR + 1) ^ 2 / 4) *
      (((ababcbCritR + 1) ^ 2 * (ababcbCritR ^ 4 - 12 * ababcbCritR ^ 3 + 42 * ababcbCritR ^ 2 -
          20 * ababcbCritR + 5) / 64) * (-1) +
        ((ababcbCritR - 1) ^ 3 * (ababcbCritR ^ 2 - 4 * ababcbCritR - 5) / 32) * u +
        ((ababcbCritR - 1) ^ 2 / 4) * v - ababcbCritR ^ 2 * v) = 0 := by
    rw [h0, h2]; ring
  have hlin : (44664 * Real.sqrt 6 - 109404) * (u - (7 - 3 * Real.sqrt 6) / 5) = 0 := by
    rw [← helim, ababcbCritR_def]
    ring_nf; simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8]; ring
  have hcoeff : 0 < 44664 * Real.sqrt 6 - 109404 :=
    pos_mul_sqrt_sub 109404 44664 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hu : u = (7 - 3 * Real.sqrt 6) / 5 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hcoeff.ne')
  have hneg : (7 - 3 * Real.sqrt 6) / 5 < 0 := by
    have h1 := pos_mul_sqrt_sub 7 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  exact ⟨hu, hu ▸ hneg⟩

/-- At `r = ababcbCritR`, for every non-middle eigenvalue `lam ≠ ababcbCritR ^ 2`, we have
`c = 0`, `a - d > 0`, `b > 0`, and `c * x^2 + (d - a) * x - b < 0` for all `x ≥ 0`. -/
theorem ababcbCritR_nonmiddle_no_nonneg_fixedPt {lam : ℝ}
    (hcp : ababcbCp64 ababcbCritR lam = 0) (hne : lam ≠ ababcbCritR ^ 2) :
    ababcbC ababcbCritR lam = 0 ∧ 0 < ababcbA ababcbCritR lam - ababcbD ababcbCritR lam ∧
      0 < ababcbB ababcbCritR lam ∧ ∀ x : ℝ, 0 ≤ x →
        ababcbC ababcbCritR lam * x ^ 2 +
          (ababcbD ababcbCritR lam - ababcbA ababcbCritR lam) * x -
          ababcbB ababcbCritR lam < 0 := by
  have hc : ababcbC ababcbCritR lam = 0 := by
    rw [ababcbC_apply, ababcbCritR_sq_sub_ten_add_one]; ring
  have hcp' : ababcbCharPolyNum ababcbCritR lam = 0 := by
    simpa [ababcbCp64_apply, ababcbCharPolyNum_apply] using hcp
  rw [ababcbCharPolyNum_ababcbCritR_factor] at hcp'
  have hq : lam ^ 2 + (-1274 + 520 * Real.sqrt 6) * lam + (4801 - 1960 * Real.sqrt 6) = 0 := by
    rcases mul_eq_zero.mp hcp' with h1 | h2
    · exact absurd (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))) hne
    · exact h2
  have hlam_pos : 0 < lam := lam_pos_of_mem_Ioc_crit ⟨ababcbCritR_pos, le_rfl⟩ hcp
  obtain ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10⟩ := sqrt6_pows
  have had_eq : ababcbA ababcbCritR lam - ababcbD ababcbCritR lam =
      (117989376 - 48168960 * Real.sqrt 6) * lam := by
    have hrem : ababcbA ababcbCritR lam - ababcbD ababcbCritR lam -
        (50176 - 20480 * Real.sqrt 6) *
          (lam ^ 2 + (-1274 + 520 * Real.sqrt 6) * lam + (4801 - 1960 * Real.sqrt 6)) =
        (117989376 - 48168960 * Real.sqrt 6) * lam := by
      simp only [ababcbA_apply, ababcbD_apply, ababcbCritR_def]
      ring_nf; simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10]; ring
    linear_combination hrem + (50176 - 20480 * Real.sqrt 6) * hq
  have hb_eq : ababcbB ababcbCritR lam =
      (107163648 - 43749376 * Real.sqrt 6) * lam + (103948627968 - 42436849664 * Real.sqrt 6) := by
    have hrem : ababcbB ababcbCritR lam -
        (496640 - 202752 * Real.sqrt 6) *
          (lam ^ 2 + (-1274 + 520 * Real.sqrt 6) * lam + (4801 - 1960 * Real.sqrt 6)) =
        (107163648 - 43749376 * Real.sqrt 6) * lam +
          (103948627968 - 42436849664 * Real.sqrt 6) := by
      simp only [ababcbB_apply, ababcbCritR_def]
      ring_nf; simp only [hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10]; ring
    linear_combination hrem + (496640 - 202752 * Real.sqrt 6) * hq
  have hc1 := pos_sub_mul_sqrt 117989376 48168960 6 (by norm_num) (by norm_num) (by norm_num)
  have hc2 := pos_sub_mul_sqrt 107163648 43749376 6 (by norm_num) (by norm_num) (by norm_num)
  have hc3 := pos_sub_mul_sqrt 103948627968 42436849664 6 (by norm_num) (by norm_num) (by norm_num)
  have had : 0 < ababcbA ababcbCritR lam - ababcbD ababcbCritR lam :=
    had_eq ▸ mul_pos hc1 hlam_pos
  have hb : 0 < ababcbB ababcbCritR lam := by rw [hb_eq]; nlinarith
  refine ⟨hc, had, hb, fun x hx ↦ ?_⟩
  rw [hc, zero_mul, zero_add]; nlinarith

/-- On `(ababcbCritR, 1) \ {ababcbDoubleRootR}`, no nonnegative fixed point `x ≥ 0` exists for
any real eigenvalue `lam`. -/
theorem ababcb_no_fixedPt_of_mem_Ioo_ne_doubleRootR {r lam x : ℝ}
    (hr : r ∈ Set.Ioo ababcbCritR 1) (hdbl : r ≠ ababcbDoubleRootR)
    (hcp : ababcbCp64 r lam = 0) (hx : 0 ≤ x) :
    ababcbC r lam * x ^ 2 + (ababcbD r lam - ababcbA r lam) * x - ababcbB r lam ≠ 0 := by
  intro hfix
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨ababcbCritR_pos.trans hr.1, hr.2⟩
  have hq : r ^ 2 - 10 * r + 1 < 0 := (quadCrit_neg_iff hr01).mpr hr.1
  have hK : ababcbFixedPtK r x = 0 :=
    (mul_eq_zero.mp (ababcbFixedPtK_eq_zero_of_mem_Ioo hr01 hcp hfix)).resolve_left hq.ne
  by_cases h12 : r ≤ 12 / 100
  · exact (ababcbFixedPtK_neg_of_mem_Ioc_crit_of_nonneg ⟨hr.1, h12⟩ hx).ne hK
  · push Not at h12
    have hlt := ababcbFixedPtK_lt_zero_of_mem_Ioo ⟨h12, hr.2⟩ hdbl hK
    linarith

/-- At `r = ababcbDoubleRootR`, any positive eigenvalue `lam > 0` and nonnegative fixed-point
root `x ≥ 0` force `lam = (2009 - 592√10)/729`, `x = √10 - 3`, `ababcbEigDenExpr r lam > 0`,
`ababcbVelQ2Core r lam > 0`, `ababcbStepQ2 r u v 0 > 0` (violating approaching collision 3 `.a`),
and `μ = p_1(t_6) < 0` (violating `p_1(t_6) > 0`). -/
theorem ababcb_doubleRootR_infeasible {lam x : ℝ} (hpos : 0 < lam)
    (hcp : ababcbCp64 ababcbDoubleRootR lam = 0) (hx : 0 ≤ x)
    (hfix : ababcbC ababcbDoubleRootR lam * x ^ 2 +
      (ababcbD ababcbDoubleRootR lam - ababcbA ababcbDoubleRootR lam) * x -
      ababcbB ababcbDoubleRootR lam = 0) :
    let r := ababcbDoubleRootR
    lam = (2009 - 592 * Real.sqrt 10) / 729 ∧ x = Real.sqrt 10 - 3 ∧
    0 < ababcbEigDenExpr r lam ∧ 0 < ababcbVelQ2Core r lam ∧
    0 < ababcbStepQ2 r (ababcbUExpr r lam) (ababcbVExpr r lam) 0 ∧
    ababcbP1t6Den r lam ≠ 0 ∧ ababcbP1t6Num r lam x / ababcbP1t6Den r lam < 0 := by
  dsimp only; set r := ababcbDoubleRootR
  have hcp' : ababcbCharPolyNum r lam = 0 := by
    simpa [ababcbCp64_apply, ababcbCharPolyNum_apply] using hcp
  have hspec_lt : ababcbSpecSplitR < r := by
    linarith [ababcbSpecSplitR_bounds.2, ababcbDoubleRootR_bounds.1]
  have hlam : lam = (2009 - 592 * Real.sqrt 10) / 729 := by
    have hup := ababcbUpperLam_unique_pos_of_gt_specSplitR
      ⟨hspec_lt, ababcbDoubleRootR_mem_Ioo.2⟩ hpos hcp'
    rwa [ababcbUpperLam_ababcbDoubleRootR] at hup
  obtain ⟨hxeq, _, _, hden6, _, hmu_neg⟩ := ababcb_doubleRootR_no_selfSimilar hcp hx hfix
  have hrb := ababcbDoubleRootR_bounds
  have hs10_hi : Real.sqrt 10 < 3163 / 1000 :=
    pos_sub_mul_sqrt (3163 / 1000) 1 10 (by norm_num) (by norm_num) (by norm_num) |>
      fun h ↦ by linarith
  have hlam_lo : (187 : ℝ) / 1000 < lam := by rw [hlam]; linarith
  have hden_pos : 0 < ababcbEigDenExpr r lam := by
    rw [ababcbEigDenExpr_apply]; nlinarith [hrb.1, hrb.2, hlam_lo]
  have hq2_pos : 0 < ababcbVelQ2Core r lam := by
    rw [ababcbVelQ2Core_apply]
    have hquad : r ^ 2 - 6 * r + 1 < 0 := by nlinarith [hrb.1, hrb.2]
    have hr3 : 0 < r ^ 3 := pow_pos (by linarith [hrb.1]) 3
    nlinarith [hquad, hpos, hr3]
  have hq2_eq := (ababcbStepQ_coords_expr (by linarith [hrb.1]) hden_pos.ne').2.2.1
  exact ⟨hlam, hxeq, hden_pos, hq2_pos, by rw [hq2_eq]; exact div_pos hq2_pos hden_pos,
    hden6, hmu_neg hpos⟩

end CriticalAndSupercritical

end Papers.arxiv_2411_10324
