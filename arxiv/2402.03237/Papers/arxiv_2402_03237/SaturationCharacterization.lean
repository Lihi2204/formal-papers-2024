module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wedad Alharbi, Daniel Freeman, Dorsa
   Ghoreishi, Brody Johnson, N. Lovasoa Randrianarivony, "Declipping and the recovery of vectors
   from saturated measurements", arXiv:2402.03237 (arXiv:2402.03237v1),
   https://arxiv.org/abs/2402.03237, DOI: https://doi.org/10.1007/s00041-025-10194-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2402_03237.Defs

/-!
# Characterization of Saturation Recovery and the Critical Saturation Level

Geometric characterization of `λ`-saturation recovery on closed balls of a finite-dimensional real
Hilbert space in terms of frame properties of unsaturated and strictly unsaturated coordinate
subsets, positivity and orthonormal-basis evaluation of the critical saturation level `λ_c`, and
structural properties of saturation recovery at `λ_c`, proved under standard Lean axioms.

## Main declarations

- Sub-frame characterization on balls: `doesSaturationRecovery_closedBall_tfae`,
  `doesSaturationRecovery_closedBall_iff_forall_lt_isFrame_strictUnsatSet`,
  `doesSaturationRecovery_closedBall_iff_forall_le_isFrame_unsatSet`,
  `doesSaturationRecovery_smul_unitClosedBall_iff_forall_lt_isFrame_strictUnsatSet`,
  `doesSaturationRecovery_smul_unitClosedBall_iff_forall_le_isFrame_unsatSet`.
- Critical saturation level bounds & orthonormal basis evaluation:
  `doesSaturationRecovery_closedBall_of_forall_norm_le`,
  `nonempty_doesSaturationRecovery_closedBall`, `criticalSaturationLevel_le`,
  `criticalSaturationLevel_pos`, `criticalSaturationLevel_orthonormalBasis`.
- Behavior at and above `λ_c`: `doesSaturationRecovery_criticalSaturationLevel`,
  `isFrame_strictUnsatSet_of_gt_criticalSaturationLevel`, `isOpen_setOf_isFrame_strictUnsatSet`,
  `exists_norm_eq_one_not_isFrame_strictUnsatSet_criticalSaturationLevel`,
  `finite_not_isFrame_strictUnsatSet_criticalSaturationLevel`,
  `ncard_not_isFrame_strictUnsatSet_criticalSaturationLevel_le`.

## Source correspondence

From `AFGJR_saturation_recovery.tex` (`arXiv:2402.03237v1`):

- `\label{T:1}`, `\label{T:1c}` (Section 2):
  `doesSaturationRecovery_closedBall_tfae`,
  `doesSaturationRecovery_closedBall_iff_forall_lt_isFrame_strictUnsatSet`,
  `doesSaturationRecovery_closedBall_iff_forall_le_isFrame_unsatSet`.
- Section 2 (`\lambda_c` bounds and orthonormal basis example):
  `doesSaturationRecovery_closedBall_of_forall_norm_le`, `criticalSaturationLevel_pos`,
  `criticalSaturationLevel_orthonormalBasis`.
- `\label{T:no}`, `\label{T:nod}` (Section 2):
  `doesSaturationRecovery_criticalSaturationLevel`,
  `isFrame_strictUnsatSet_of_gt_criticalSaturationLevel`,
  `exists_norm_eq_one_not_isFrame_strictUnsatSet_criticalSaturationLevel`,
  `finite_not_isFrame_strictUnsatSet_criticalSaturationLevel`,
  `ncard_not_isFrame_strictUnsatSet_criticalSaturationLevel_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_03237

open Filter Set Topology
open scoped InnerProductSpace ENNReal NNReal Pointwise

/-! ### Sub-frame characterization of `λ`-saturation recovery on closed balls -/

section BallCharacterizationHelpers

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma unit_imp_strictUnsat_of_unsat {x : J → H} (hx : IsFrame x) {lam : ℝ}
    (hlam : 0 < lam) (hc : ∀ u : H, ‖u‖ ≤ 1 → IsFrame (fun j : unsatSet x lam u ↦ x j)) :
    ∀ u : H, ‖u‖ < 1 → IsFrame (fun j : strictUnsatSet x lam u ↦ x j) := by
  obtain ⟨B, hv⟩ := hx.exists_isBesselFamily
  intro u hu
  rcases eq_or_ne u 0 with rfl | hu0
  · have heq : strictUnsatSet x lam (0 : H) = unsatSet x lam (0 : H) := by
      ext j
      simp [hlam, hlam.le]
    rw [heq]
    exact hc 0 (by simp)
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let v : H := ‖u‖⁻¹ • u
    have hv_norm : ‖v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hsub : unsatSet x lam v ⊆ strictUnsatSet x lam u := by
      intro j hj
      rw [mem_unsatSet_iff] at hj
      rw [mem_strictUnsatSet_iff]
      have huv : u = ‖u‖ • v := by simp [v, smul_inv_smul₀ hu_pos.ne']
      have hmul : |⟪u, x j⟫_ℝ| = ‖u‖ * |⟪v, x j⟫_ℝ| := by
        conv_lhs => rw [huv]
        rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_pos hu_pos]
      rw [hmul]
      nlinarith [abs_nonneg ⟪v, x j⟫_ℝ]
    exact (hc v hv_norm).mono_set hv hsub

private lemma eq_of_norm_lt_one_of_strictUnsat {x : J → H} {lam : ℝ}
    (hb : ∀ u : H, ‖u‖ < 1 → IsFrame (fun j : strictUnsatSet x lam u ↦ x j)) {u v : H}
    (hu : ‖u‖ < 1) (hcoord : ∀ j : J, saturate lam ⟪u, x j⟫_ℝ = saturate lam ⟪v, x j⟫_ℝ) :
    u = v := by
  have hframe := hb u hu
  have horth : ∀ j : strictUnsatSet x lam u, ⟪u - v, x j⟫_ℝ = 0 := by
    intro j
    have hj : |⟪u, x j.1⟫_ℝ| < lam := mem_strictUnsatSet_iff.mp j.2
    have heq : ⟪u, x j.1⟫_ℝ = ⟪v, x j.1⟫_ℝ :=
      (saturate_eq_iff_of_lt hj).mp (hcoord j.1)
    rw [inner_sub_left, heq, sub_self]
  exact sub_eq_zero.mp (hframe.eq_zero_of_forall_inner_eq_zero horth)

private lemma norm_midpoint_lt_one_of_ne {u v : H} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hne : u ≠ v) :
    ‖(2 : ℝ)⁻¹ • (u + v)‖ < 1 := by
  have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    have h1 := norm_add_sq_real u v
    have h2 := norm_sub_sq_real u v
    linarith
  have hsub_pos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hsum_lt : ‖u + v‖ ^ 2 < 4 := by linarith
  have hmid_norm : ‖(2 : ℝ)⁻¹ • (u + v)‖ = (2 : ℝ)⁻¹ * ‖u + v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hmid_norm]
  nlinarith [norm_nonneg (u + v)]

private lemma unit_imp_recovery_of_strictUnsat {x : J → H} (hx : IsFrame x) {lam : ℝ}
    (hlam : 0 < lam)
    (hb : ∀ u : H, ‖u‖ < 1 → IsFrame (fun j : strictUnsatSet x lam u ↦ x j)) :
    DoesSaturationRecovery x lam (Metric.closedBall (0 : H) 1) := by
  obtain ⟨B, hv⟩ := hx.exists_isBesselFamily
  rw [doesSaturationRecovery_iff_forall hv hlam.le]
  intro u hu v hv_mem hcoord
  rw [Metric.mem_closedBall, dist_zero_right] at hu hv_mem
  rcases hu.lt_or_eq with hu_lt | hu_eq
  · exact eq_of_norm_lt_one_of_strictUnsat hb hu_lt hcoord
  · rcases hv_mem.lt_or_eq with hv_lt | hv_eq
    · exact (eq_of_norm_lt_one_of_strictUnsat hb hv_lt fun j ↦ (hcoord j).symm).symm
    · by_contra hne
      let m : H := (2 : ℝ)⁻¹ • (u + v)
      have hm_lt : ‖m‖ < 1 := norm_midpoint_lt_one_of_ne hu_eq.le hv_eq.le hne
      have hm_coord : ∀ j : J, saturate lam ⟪m, x j⟫_ℝ = saturate lam ⟪u, x j⟫_ℝ := by
        intro j
        have hm_inner : ⟪m, x j⟫_ℝ = (⟪u, x j⟫_ℝ + ⟪v, x j⟫_ℝ) / 2 := by
          simp only [m, inner_smul_left, inner_add_left, RCLike.conj_to_real]
          ring
        rcases le_or_gt lam ⟪u, x j⟫_ℝ with hge | hlt_top
        · have hv_ge : lam ≤ ⟪v, x j⟫_ℝ := by
            refine (saturate_eq_lam_iff hlam).mp ?_
            rw [← hcoord j, saturate_of_ge hlam.le hge]
          rw [saturate_of_ge hlam.le (by linarith), saturate_of_ge hlam.le hge]
        · rcases le_or_gt ⟪u, x j⟫_ℝ (-lam) with hle | hgt_bot
          · have hv_le : ⟪v, x j⟫_ℝ ≤ -lam := by
              refine (saturate_eq_neg_lam_iff hlam).mp ?_
              rw [← hcoord j, saturate_of_le_neg hlam.le hle]
            rw [saturate_of_le_neg hlam.le (by linarith), saturate_of_le_neg hlam.le hle]
          · have habs : |⟪u, x j⟫_ℝ| < lam := abs_lt.mpr ⟨hgt_bot, hlt_top⟩
            have huv_eq : ⟪u, x j⟫_ℝ = ⟪v, x j⟫_ℝ :=
              (saturate_eq_iff_of_lt habs).mp (hcoord j)
            have hmu_eq : ⟪m, x j⟫_ℝ = ⟪u, x j⟫_ℝ := by linarith
            rw [hmu_eq]
      have hmu : m = u := eq_of_norm_lt_one_of_strictUnsat hb hm_lt hm_coord
      have hmv : m = v := eq_of_norm_lt_one_of_strictUnsat hb hm_lt fun j ↦
        (hm_coord j).trans (hcoord j)
      exact hne (hmu.symm.trans hmv)

end BallCharacterizationHelpers

section BallCharacterization

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma isFrame_univ {x : J → H} (hx : IsFrame x) :
    IsFrame (fun j : (Set.univ : Set J) ↦ x j) := by
  obtain ⟨B, hv⟩ := hx.exists_isBesselFamily
  rw [isFrame_subtype_iff_span_eq_top hv]
  by_contra hne
  set K : Submodule ℝ H := Submodule.span ℝ (x '' Set.univ)
  have hK_orth : Kᗮ ≠ ⊥ := fun hbot ↦ hne (Submodule.orthogonal_eq_bot_iff.mp hbot)
  obtain ⟨u, huK, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_orth
  refine hu0 (hx.eq_zero_of_forall_inner_eq_zero fun j ↦ ?_)
  exact (Submodule.mem_orthogonal' K u).mp huK (x j) (Submodule.subset_span ⟨j, trivial, rfl⟩)

private lemma unit_imp_unsat_of_recovery {x : J → H} (hx : IsFrame x) {lam : ℝ} (hlam : 0 < lam)
    (hrec : DoesSaturationRecovery x lam (Metric.closedBall (0 : H) 1)) :
    ∀ u : H, ‖u‖ ≤ 1 → IsFrame (fun j : unsatSet x lam u ↦ x j) := by
  classical
  obtain ⟨B, hv⟩ := hx.exists_isBesselFamily
  intro u hu
  rcases eq_or_ne u 0 with rfl | hu0
  · have huniv : unsatSet x lam (0 : H) = Set.univ := by
      ext j
      simp [hlam.le]
    rw [huniv]
    exact isFrame_univ hx
  · by_contra hnot
    have hspan_ne : Submodule.span ℝ (x '' unsatSet x lam u) ≠ ⊤ :=
      fun htop ↦ hnot ((isFrame_subtype_iff_span_eq_top hv).mpr htop)
    set K : Submodule ℝ H := Submodule.span ℝ (x '' unsatSet x lam u)
    have hK_orth : Kᗮ ≠ ⊥ := fun hbot ↦ hspan_ne (Submodule.orthogonal_eq_bot_iff.mp hbot)
    obtain ⟨z₀, hz₀K, hz₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_orth
    have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀0
    let w : H := ‖z₀‖⁻¹ • z₀
    have hwK : w ∈ Kᗮ := Submodule.smul_mem Kᗮ _ hz₀K
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz₀_pos.le), inv_mul_cancel₀ hz₀_pos.ne']
    let F : Finset J := (finite_compl_unsatSet hv hlam u).toFinset
    have hF_mem : ∀ j : J, j ∈ F ↔ lam < |⟪u, x j⟫_ℝ| := by
      intro j
      simp [F]
    have hex_r : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ j ∈ F, lam < |⟪r • u, x j⟫_ℝ| := by
      by_cases hFne : F.Nonempty
      · let r₀ : ℝ := F.sup' hFne fun j ↦ lam / |⟪u, x j⟫_ℝ|
        have hr₀_lt : r₀ < 1 := by
          rw [Finset.sup'_lt_iff]
          intro j hj
          exact (div_lt_one (hlam.trans ((hF_mem j).mp hj))).mpr ((hF_mem j).mp hj)
        have hr₀_pos : 0 < r₀ := by
          obtain ⟨j₀, hj₀⟩ := hFne
          have hj₀_pos : 0 < lam / |⟪u, x j₀⟫_ℝ| :=
            div_pos hlam (hlam.trans ((hF_mem j₀).mp hj₀))
          exact hj₀_pos.trans_le (Finset.le_sup' (fun j ↦ lam / |⟪u, x j⟫_ℝ|) hj₀)
        refine ⟨(r₀ + 1) / 2, by linarith, by linarith, fun j hj ↦ ?_⟩
        have hj_gt : lam < |⟪u, x j⟫_ℝ| := (hF_mem j).mp hj
        have hj_pos : 0 < |⟪u, x j⟫_ℝ| := hlam.trans hj_gt
        have hle : lam / |⟪u, x j⟫_ℝ| ≤ r₀ := Finset.le_sup' (fun k ↦ lam / |⟪u, x k⟫_ℝ|) hj
        have hlt_r : lam / |⟪u, x j⟫_ℝ| < (r₀ + 1) / 2 := by linarith
        have hmul : lam < ((r₀ + 1) / 2) * |⟪u, x j⟫_ℝ| := (div_lt_iff₀ hj_pos).mp hlt_r
        have hr_pos : 0 < (r₀ + 1) / 2 := by linarith
        simpa [inner_smul_left, abs_mul, abs_of_pos hr_pos] using hmul
      · refine ⟨1 / 2, by norm_num, by norm_num, fun j hj ↦ False.elim (hFne ⟨j, hj⟩)⟩
    obtain ⟨r, hr0, hr1, hrF⟩ := hex_r
    let δ : ℝ :=
      if hFne : F.Nonempty then
        min ((1 - r) / 2) (F.inf' hFne fun j ↦ (|⟪r • u, x j⟫_ℝ| - lam) / (‖x j‖ + 1))
      else (1 - r) / 2
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      split_ifs with hFne
      · refine lt_min (by linarith) ((Finset.lt_inf'_iff _).mpr fun j hj ↦ ?_)
        exact div_pos (sub_pos.mpr (hrF j hj)) (by positivity)
      · linarith
    have hδ_le_ball : δ ≤ (1 - r) / 2 := by
      dsimp only [δ]
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hδ_le_F : ∀ j ∈ F, δ * ‖x j‖ ≤ |⟪r • u, x j⟫_ℝ| - lam := by
      intro j hj
      have hFne : F.Nonempty := ⟨j, hj⟩
      have hδ_le : δ ≤ (|⟪r • u, x j⟫_ℝ| - lam) / (‖x j‖ + 1) := by
        dsimp only [δ]
        split_ifs
        exact (min_le_right _ _).trans
          (Finset.inf'_le (fun k ↦ (|⟪r • u, x k⟫_ℝ| - lam) / (‖x k‖ + 1)) hj)
      have hpos : 0 < ‖x j‖ + 1 := by positivity
      calc δ * ‖x j‖ ≤ δ * (‖x j‖ + 1) := by nlinarith
        _ ≤ ((|⟪r • u, x j⟫_ℝ| - lam) / (‖x j‖ + 1)) * (‖x j‖ + 1) :=
          mul_le_mul_of_nonneg_right hδ_le hpos.le
        _ = |⟪r • u, x j⟫_ℝ| - lam := div_mul_cancel₀ _ hpos.ne'
    let z : H := δ • w
    have hz_ne : z ≠ 0 := smul_ne_zero hδ_pos.ne' (by intro hw0; simp [hw0] at hw_norm)
    have hru_mem : r • u ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le]
      nlinarith [norm_nonneg u]
    have hruz_mem : r • u + z ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hz_norm : ‖z‖ = δ := by
        rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, hw_norm, mul_one]
      have htri : ‖r • u + z‖ ≤ ‖r • u‖ + ‖z‖ := norm_add_le _ _
      rw [norm_smul, Real.norm_of_nonneg hr0.le, hz_norm] at htri
      nlinarith [norm_nonneg u]
    have hcoord : ∀ j : J, saturate lam ⟪r • u + z, x j⟫_ℝ = saturate lam ⟪r • u, x j⟫_ℝ := by
      intro j
      by_cases hj : j ∈ unsatSet x lam u
      · have hzx : ⟪z, x j⟫_ℝ = 0 := by
          have hw_orth : ⟪w, x j⟫_ℝ = 0 :=
            (Submodule.mem_orthogonal' K w).mp hwK (x j) (Submodule.subset_span ⟨j, hj, rfl⟩)
          simp [z, inner_smul_left, hw_orth]
        rw [inner_add_left, hzx, add_zero]
      · have hjF : j ∈ F := (hF_mem j).mpr (not_le.mp (by simpa using hj))
        have hru_gt : lam < |⟪r • u, x j⟫_ℝ| := hrF j hjF
        have hzx_le : |⟪z, x j⟫_ℝ| ≤ |⟪r • u, x j⟫_ℝ| - lam := by
          calc |⟪z, x j⟫_ℝ| ≤ ‖z‖ * ‖x j‖ := abs_real_inner_le_norm z (x j)
            _ = δ * ‖x j‖ := by
              rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, hw_norm, mul_one]
            _ ≤ |⟪r • u, x j⟫_ℝ| - lam := hδ_le_F j hjF
        rcases le_or_gt 0 ⟪r • u, x j⟫_ℝ with hsign | hsign
        · have hru_ge : lam ≤ ⟪r • u, x j⟫_ℝ := by
            rwa [abs_of_nonneg hsign] at hru_gt |> le_of_lt
          have hruz_ge : lam ≤ ⟪r • u + z, x j⟫_ℝ := by
            rw [abs_of_nonneg hsign] at hzx_le
            rw [inner_add_left]
            linarith [neg_abs_le ⟪z, x j⟫_ℝ]
          rw [saturate_of_ge hlam.le hruz_ge, saturate_of_ge hlam.le hru_ge]
        · have hru_le : ⟪r • u, x j⟫_ℝ ≤ -lam := by
            rw [abs_of_neg hsign] at hru_gt
            linarith
          have hruz_le : ⟪r • u + z, x j⟫_ℝ ≤ -lam := by
            rw [abs_of_neg hsign] at hzx_le
            rw [inner_add_left]
            linarith [le_abs_self ⟪z, x j⟫_ℝ]
          rw [saturate_of_le_neg hlam.le hruz_le, saturate_of_le_neg hlam.le hru_le]
    have heq := (doesSaturationRecovery_iff_forall hv hlam.le).mp hrec hruz_mem hru_mem hcoord
    exact hz_ne (by simpa using congr_arg (fun v ↦ -(r • u) + v) heq)

/-- Equivalence of `λ`-saturation recovery on `α • Metric.closedBall (0 : H) 1`, the frame
property of strictly unsaturated sub-families on the open ball `‖u‖ < α`, and the frame property
of unsaturated sub-families on the closed ball `‖u‖ ≤ α`. -/
theorem doesSaturationRecovery_closedBall_tfae {x : J → H} (hx : IsFrame x) {lam α : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) :
    [DoesSaturationRecovery x lam (α • Metric.closedBall (0 : H) 1),
      ∀ u : H, ‖u‖ < α → IsFrame (fun j : strictUnsatSet x lam u ↦ x j),
      ∀ u : H, ‖u‖ ≤ α → IsFrame (fun j : unsatSet x lam u ↦ x j)].TFAE := by
  obtain ⟨B, hv⟩ := hx.exists_isBesselFamily
  let lam' : ℝ := α⁻¹ * lam
  have hlam' : 0 < lam' := mul_pos (inv_pos.mpr hα) hlam
  have hrec_iff :
      DoesSaturationRecovery x lam (α • Metric.closedBall (0 : H) 1) ↔
        DoesSaturationRecovery x lam' (Metric.closedBall (0 : H) 1) := by
    have h1 := doesSaturationRecovery_smul_closedBall_iff hv hα hlam'.le 1
    simpa [lam', mul_inv_cancel_left₀ hα.ne', mul_one, one_smul] using h1
  have hstrict_iff :
      (∀ u : H, ‖u‖ < α → IsFrame (fun j : strictUnsatSet x lam u ↦ x j)) ↔
        ∀ v : H, ‖v‖ < 1 → IsFrame (fun j : strictUnsatSet x lam' v ↦ x j) := by
    refine ⟨fun h v hv_lt ↦ ?_, fun h u hu_lt ↦ ?_⟩
    · have hau : ‖α • v‖ < α := by
        rw [norm_smul, Real.norm_of_nonneg hα.le]
        nlinarith
      have hset : strictUnsatSet x lam (α • v) = strictUnsatSet x lam' v := by
        have h2 := strictUnsatSet_smul (x := x) hα lam' v
        simpa [lam', mul_inv_cancel_left₀ hα.ne'] using h2
      rw [← hset]
      exact h (α • v) hau
    · have hinv : ‖α⁻¹ • u‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
        exact (inv_mul_lt_iff₀ hα).mpr (by simpa using hu_lt)
      have hset : strictUnsatSet x lam' (α⁻¹ • u) = strictUnsatSet x lam u := by
        simpa [lam'] using strictUnsatSet_smul (x := x) (inv_pos.mpr hα) lam u
      rw [← hset]
      exact h (α⁻¹ • u) hinv
  have hunsat_iff :
      (∀ u : H, ‖u‖ ≤ α → IsFrame (fun j : unsatSet x lam u ↦ x j)) ↔
        ∀ v : H, ‖v‖ ≤ 1 → IsFrame (fun j : unsatSet x lam' v ↦ x j) := by
    refine ⟨fun h v hv_le ↦ ?_, fun h u hu_le ↦ ?_⟩
    · have hau : ‖α • v‖ ≤ α := by
        rw [norm_smul, Real.norm_of_nonneg hα.le]
        nlinarith
      have hset : unsatSet x lam (α • v) = unsatSet x lam' v := by
        have h2 := unsatSet_smul (x := x) hα lam' v
        simpa [lam', mul_inv_cancel_left₀ hα.ne'] using h2
      rw [← hset]
      exact h (α • v) hau
    · have hinv : ‖α⁻¹ • u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
        exact (inv_mul_le_iff₀ hα).mpr (by simpa using hu_le)
      have hset : unsatSet x lam' (α⁻¹ • u) = unsatSet x lam u := by
        simpa [lam'] using unsatSet_smul (x := x) (inv_pos.mpr hα) lam u
      rw [← hset]
      exact h (α⁻¹ • u) hinv
  tfae_have 1 → 3 := fun h1 ↦
    hunsat_iff.mpr (unit_imp_unsat_of_recovery hx hlam' (hrec_iff.mp h1))
  tfae_have 3 → 2 := fun h3 ↦
    hstrict_iff.mpr (unit_imp_strictUnsat_of_unsat hx hlam' (hunsat_iff.mp h3))
  tfae_have 2 → 1 := fun h2 ↦
    hrec_iff.mpr (unit_imp_recovery_of_strictUnsat hx hlam' (hstrict_iff.mp h2))
  tfae_finish

/-- Characterization of `λ`-saturation recovery on `α • Metric.closedBall 0 1` via strictly
unsaturated sub-frames on the open ball `‖u‖ < α`. -/
theorem doesSaturationRecovery_smul_unitClosedBall_iff_forall_lt_isFrame_strictUnsatSet
    {x : J → H} (hx : IsFrame x) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    DoesSaturationRecovery x lam (α • Metric.closedBall (0 : H) 1) ↔
      ∀ u : H, ‖u‖ < α → IsFrame (fun j : strictUnsatSet x lam u ↦ x j) := by
  exact (doesSaturationRecovery_closedBall_tfae hx hlam hα).out 1 2

/-- Characterization of `λ`-saturation recovery on `α • Metric.closedBall 0 1` via unsaturated
sub-frames on the closed ball `‖u‖ ≤ α`. -/
theorem doesSaturationRecovery_smul_unitClosedBall_iff_forall_le_isFrame_unsatSet
    {x : J → H} (hx : IsFrame x) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    DoesSaturationRecovery x lam (α • Metric.closedBall (0 : H) 1) ↔
      ∀ u : H, ‖u‖ ≤ α → IsFrame (fun j : unsatSet x lam u ↦ x j) := by
  exact (doesSaturationRecovery_closedBall_tfae hx hlam hα).out 1 3

/-- Characterization of `λ`-saturation recovery on `Metric.closedBall 0 α` via strictly
unsaturated sub-frames on `‖u‖ < α`. -/
theorem doesSaturationRecovery_closedBall_iff_forall_lt_isFrame_strictUnsatSet
    {x : J → H} (hx : IsFrame x) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    DoesSaturationRecovery x lam (Metric.closedBall (0 : H) α) ↔
      ∀ u : H, ‖u‖ < α → IsFrame (fun j : strictUnsatSet x lam u ↦ x j) := by
  rw [← smul_closedBall_zero_one hα.le]
  exact doesSaturationRecovery_smul_unitClosedBall_iff_forall_lt_isFrame_strictUnsatSet hx hlam hα

/-- Characterization of `λ`-saturation recovery on `Metric.closedBall 0 α` via unsaturated
sub-frames on `‖u‖ ≤ α`. -/
theorem doesSaturationRecovery_closedBall_iff_forall_le_isFrame_unsatSet
    {x : J → H} (hx : IsFrame x) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    DoesSaturationRecovery x lam (Metric.closedBall (0 : H) α) ↔
      ∀ u : H, ‖u‖ ≤ α → IsFrame (fun j : unsatSet x lam u ↦ x j) := by
  rw [← smul_closedBall_zero_one hα.le]
  exact doesSaturationRecovery_smul_unitClosedBall_iff_forall_le_isFrame_unsatSet hx hlam hα

/-- Monotonicity of `DoesSaturationRecovery` on `Metric.closedBall 0 α` in the threshold
`0 < lam₁ ≤ lam₂`. -/
theorem DoesSaturationRecovery.mono_lam_closedBall {x : J → H} (hx : IsFrame x) {lam₁ lam₂ α : ℝ}
    (hlam₁ : 0 < lam₁) (h12 : lam₁ ≤ lam₂) (hα : 0 < α)
    (hrec : DoesSaturationRecovery x lam₁ (Metric.closedBall (0 : H) α)) :
    DoesSaturationRecovery x lam₂ (Metric.closedBall (0 : H) α) := by
  obtain ⟨B, hv⟩ := hx.exists_isBesselFamily
  rw [doesSaturationRecovery_closedBall_iff_forall_le_isFrame_unsatSet hx (hlam₁.trans_le h12) hα]
  rw [doesSaturationRecovery_closedBall_iff_forall_le_isFrame_unsatSet hx hlam₁ hα] at hrec
  exact fun u hu ↦ (hrec u hu).mono_set hv (unsatSet_mono h12 u)

end BallCharacterization

/-! ### Critical saturation level bounds and orthonormal basis example -/

section CriticalSaturationBounds

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `‖x j‖ ≤ lam` for every `j` (with `0 ≤ lam`), then `x` does `lam`-saturation recovery on
`Metric.closedBall 0 1` with no coordinates saturated. -/
theorem doesSaturationRecovery_closedBall_of_forall_norm_le {x : J → H} (hx : IsFrame x)
    {lam : ℝ} (hlam : 0 ≤ lam) (hnorm : ∀ j : J, ‖x j‖ ≤ lam) :
    DoesSaturationRecovery x lam (Metric.closedBall (0 : H) 1) := by
  obtain ⟨B, hv⟩ := hx.exists_isBesselFamily
  rw [doesSaturationRecovery_iff_forall hv hlam]
  intro u hu v hv_mem hcoord
  rw [Metric.mem_closedBall, dist_zero_right] at hu hv_mem
  have habs_u : ∀ j : J, |⟪u, x j⟫_ℝ| ≤ lam := fun j ↦
    (abs_real_inner_le_norm u (x j)).trans
      ((mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans (by simpa using hnorm j))
  have habs_v : ∀ j : J, |⟪v, x j⟫_ℝ| ≤ lam := fun j ↦
    (abs_real_inner_le_norm v (x j)).trans
      ((mul_le_mul_of_nonneg_right hv_mem (norm_nonneg _)).trans (by simpa using hnorm j))
  refine sub_eq_zero.mp (hx.eq_zero_of_forall_inner_eq_zero fun j ↦ ?_)
  have hj := hcoord j
  rw [saturate_of_abs_le (habs_u j), saturate_of_abs_le (habs_v j)] at hj
  rw [inner_sub_left, hj, sub_self]

/-- Every finite frame admits some `lam > 0` for which it does `lam`-saturation recovery on
`Metric.closedBall 0 1`. -/
theorem nonempty_doesSaturationRecovery_closedBall [Finite J] {x : J → H} (hx : IsFrame x) :
    {lam : ℝ |
      0 < lam ∧ DoesSaturationRecovery x lam (Metric.closedBall (0 : H) 1)}.Nonempty := by
  let _ : Fintype J := Fintype.ofFinite J
  refine ⟨1 + ∑ j : J, ‖x j‖, ?_, ?_⟩
  · have hsum : 0 ≤ ∑ j : J, ‖x j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  · refine doesSaturationRecovery_closedBall_of_forall_norm_le hx ?_ fun j ↦ ?_
    · have hsum : 0 ≤ ∑ k : J, ‖x k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    · have hj : ‖x j‖ ≤ ∑ k : J, ‖x k‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      linarith

/-- Any positive saturation threshold `lam > 0` achieving recovery on `Metric.closedBall 0 1`
bounds `criticalSaturationLevel x` from above. -/
theorem criticalSaturationLevel_le {x : J → H} {lam : ℝ} (hlam : 0 < lam)
    (hrec : DoesSaturationRecovery x lam (Metric.closedBall (0 : H) 1)) :
    criticalSaturationLevel x ≤ lam := by
  rw [criticalSaturationLevel_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hlam, hrec⟩

/-- Strict positivity `0 < criticalSaturationLevel x` for any finite frame on a nontrivial
finite-dimensional real Hilbert space. -/
theorem criticalSaturationLevel_pos [Finite J] [FiniteDimensional ℝ H] [Nontrivial H]
    {x : J → H} (hx : IsFrame x) : 0 < criticalSaturationLevel x := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  obtain ⟨v, hv0⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u : H := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu_norm
  let S : Finset J := Finset.univ.filter fun j ↦ ⟪u, x j⟫_ℝ ≠ 0
  have hSne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine hu0 (hx.eq_zero_of_forall_inner_eq_zero fun j ↦ ?_)
    by_contra hj
    have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hS] at hmem
    exact Finset.notMem_empty j hmem
  let m : ℝ := S.inf' hSne fun j ↦ |⟪u, x j⟫_ℝ|
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff _).mpr fun j hj ↦ abs_pos.mpr (Finset.mem_filter.mp hj).2
  have hm_le : m ≤ criticalSaturationLevel x := by
    rw [criticalSaturationLevel_def]
    refine le_csInf (nonempty_doesSaturationRecovery_closedBall hx) fun lam ⟨hlam, hrec⟩ ↦ ?_
    by_contra hlt
    push Not at hlt
    have hframe : IsFrame (fun j : unsatSet x lam u ↦ x j) :=
      (doesSaturationRecovery_closedBall_iff_forall_le_isFrame_unsatSet hx hlam zero_lt_one).mp
        (by simpa using hrec) u hu_norm.le
    refine hu0 (hframe.eq_zero_of_forall_inner_eq_zero fun j ↦ ?_)
    by_contra hne
    have hjS : j.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, hne⟩
    have hm_le_j : m ≤ |⟪u, x j.1⟫_ℝ| := Finset.inf'_le (fun k ↦ |⟪u, x k⟫_ℝ|) hjS
    have hj_le_lam : |⟪u, x j.1⟫_ℝ| ≤ lam := mem_unsatSet_iff.mp j.2
    linarith
  exact hm_pos.trans_le hm_le

/-- Convenience wrapper for `criticalSaturationLevel_pos` taking `FiniteFrame.IsFrame ℝ x`. -/
theorem criticalSaturationLevel_pos_finiteFrame [Fintype J] [FiniteDimensional ℝ H]
    [Nontrivial H] {x : J → H} (hx : FiniteFrame.IsFrame ℝ x) :
    0 < criticalSaturationLevel x :=
  criticalSaturationLevel_pos (isFrame_iff_finiteFrame.mpr hx)

/-- Every finite orthonormal basis of a nontrivial real Hilbert space has critical saturation
level equal to `1`. -/
theorem criticalSaturationLevel_orthonormalBasis [Fintype J] [Nontrivial H]
    (b : OrthonormalBasis J ℝ H) : criticalSaturationLevel b = 1 := by
  have _ : FiniteDimensional ℝ H := Module.Finite.equiv b.repr.symm.toLinearEquiv
  have hb : IsFrame b :=
    isFrame_iff_finiteFrame.mpr (FiniteFrame.isParseval_orthonormalBasis b).isFrame
  have hle : criticalSaturationLevel b ≤ 1 :=
    criticalSaturationLevel_le zero_lt_one
      (doesSaturationRecovery_closedBall_of_forall_norm_le hb zero_le_one fun j ↦
        (b.orthonormal.1 j).le)
  have hneJ : Nonempty J := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hsub : Subsingleton H := b.repr.toEquiv.subsingleton
    exact not_subsingleton H hsub
  obtain ⟨j₀⟩ := hneJ
  have hge : 1 ≤ criticalSaturationLevel b := by
    rw [criticalSaturationLevel_def]
    refine le_csInf (nonempty_doesSaturationRecovery_closedBall hb) fun lam ⟨hlam, hrec⟩ ↦ ?_
    by_contra hlt
    push Not at hlt
    have hj₀_norm : ‖b j₀‖ = 1 := b.orthonormal.1 j₀
    have hframe : IsFrame (fun j : unsatSet b lam (b j₀) ↦ b j) :=
      (doesSaturationRecovery_closedBall_iff_forall_le_isFrame_unsatSet hb hlam zero_lt_one).mp
        (by simpa using hrec) (b j₀) hj₀_norm.le
    have hb0 : b j₀ = 0 := hframe.eq_zero_of_forall_inner_eq_zero fun j ↦ by
      rcases eq_or_ne j.1 j₀ with heq | hne
      · exfalso
        have hj_le : |⟪b j₀, b j.1⟫_ℝ| ≤ lam := mem_unsatSet_iff.mp j.2
        rw [heq, real_inner_self_eq_norm_sq, hj₀_norm, one_pow, abs_one] at hj_le
        linarith
      · exact b.orthonormal.2 (Ne.symm hne)
    rw [hb0, norm_zero] at hj₀_norm
    exact zero_ne_one hj₀_norm
  exact le_antisymm hle hge

end CriticalSaturationBounds

/-! ### Saturation recovery at and above the critical saturation level -/

section OpenStrictLocus

variable {J H : Type*} [Finite J] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a finite family `x : J → H`, the locus
`{u : H | IsFrame (fun j : strictUnsatSet x lam u ↦ x j)}` is open in `H`. -/
theorem isOpen_setOf_isFrame_strictUnsatSet (x : J → H) (lam : ℝ) :
    IsOpen {u : H | IsFrame (fun j : strictUnsatSet x lam u ↦ x j)} := by
  let _ : Fintype J := Fintype.ofFinite J
  have hB : InnerProductSpace.IsBesselFamily ℝ x (∑ j : J, ‖x j‖ ^ 2) := by
    refine InnerProductSpace.isBesselFamily_iff.mpr
      ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun u ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((Real.norm_eq_abs _).trans_le (abs_real_inner_le_norm (x j) u)) 2
  rw [isOpen_iff_mem_nhds]
  intro u hu
  let U : Set H := ⋂ j ∈ strictUnsatSet x lam u, {v : H | |⟪v, x j⟫_ℝ| < lam}
  have hU_open : IsOpen U := by
    refine (Set.toFinite (strictUnsatSet x lam u)).isOpen_biInter fun j _ ↦ ?_
    exact isOpen_lt (continuous_abs.comp (continuous_id.inner continuous_const)) continuous_const
  have huU : u ∈ U := Set.mem_iInter₂.mpr fun j hj ↦ mem_strictUnsatSet_iff.mp hj
  refine Filter.mem_of_superset (hU_open.mem_nhds huU) fun v hv ↦ ?_
  have hsub : strictUnsatSet x lam u ⊆ strictUnsatSet x lam v :=
    fun j hj ↦ mem_strictUnsatSet_iff.mpr (Set.mem_iInter₂.mp hv j hj)
  exact hu.mono_set hB hsub

end OpenStrictLocus

section AtCriticalSaturationLevel

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private lemma isFrame_of_subsingleton [Subsingleton H] {ι : Type*} (y : ι → H) : IsFrame y := by
  refine isFrame_iff.mpr ⟨1, 1, InnerProductSpace.isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl,
    fun z ↦ ?_⟩⟩
  rw [Subsingleton.elim z 0]
  simp

omit [FiniteDimensional ℝ H] in
private lemma doesSaturationRecovery_of_subsingleton [Subsingleton H] (x : J → H) (lam : ℝ)
    (X : Set H) : DoesSaturationRecovery x lam X :=
  doesSaturationRecovery_iff.mpr fun u _ v _ _ ↦ Subsingleton.elim u v

/-- Every finite frame on a finite-dimensional real Hilbert space achieves `λ_c`-saturation
recovery on `Metric.closedBall 0 1`. -/
theorem doesSaturationRecovery_criticalSaturationLevel [Finite J] {x : J → H} (hx : IsFrame x) :
    DoesSaturationRecovery x (criticalSaturationLevel x) (Metric.closedBall (0 : H) 1) := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact doesSaturationRecovery_of_subsingleton _ _ _
  · classical
    let _ : Fintype J := Fintype.ofFinite J
    have hpos : 0 < criticalSaturationLevel x := criticalSaturationLevel_pos hx
    rw [doesSaturationRecovery_closedBall_iff_forall_le_isFrame_unsatSet hx hpos zero_lt_one]
    intro u hu
    set lam_c := criticalSaturationLevel x
    let F : Finset J := Finset.univ.filter fun j ↦ lam_c < |⟪u, x j⟫_ℝ|
    let δ : ℝ :=
      if hF : F.Nonempty then (F.inf' hF fun j ↦ |⟪u, x j⟫_ℝ| - lam_c) / 2 else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      split_ifs with hF
      · refine div_pos ((Finset.lt_inf'_iff _).mpr fun j hj ↦ ?_) two_pos
        exact sub_pos.mpr (Finset.mem_filter.mp hj).2
      · exact zero_lt_one
    have hlt_inf :
        sInf {lam : ℝ | 0 < lam ∧ DoesSaturationRecovery x lam (Metric.closedBall (0 : H) 1)} <
          lam_c + δ := by
      rw [← criticalSaturationLevel_def]
      linarith
    obtain ⟨lam₁, ⟨hlam₁_pos, hrec₁⟩, hlam₁_lt⟩ :=
      exists_lt_of_csInf_lt (nonempty_doesSaturationRecovery_closedBall hx) hlt_inf
    have hle₁ : lam_c ≤ lam₁ := criticalSaturationLevel_le hlam₁_pos hrec₁
    have hset_eq : unsatSet x lam_c u = unsatSet x lam₁ u := by
      refine Set.Subset.antisymm (unsatSet_mono hle₁ u) fun j hj ↦ ?_
      rw [mem_unsatSet_iff] at hj ⊢
      by_contra hgt
      push Not at hgt
      have hjF : j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩
      have hFne : F.Nonempty := ⟨j, hjF⟩
      have hδ_le : δ ≤ (|⟪u, x j⟫_ℝ| - lam_c) / 2 := by
        dsimp only [δ]
        split_ifs
        exact div_le_div_of_nonneg_right (Finset.inf'_le (fun k ↦ |⟪u, x k⟫_ℝ| - lam_c) hjF)
          zero_le_two
      linarith
    have hframe₁ : IsFrame (fun j : unsatSet x lam₁ u ↦ x j) :=
      (doesSaturationRecovery_closedBall_iff_forall_le_isFrame_unsatSet hx hlam₁_pos
        zero_lt_one).mp (by simpa using hrec₁) u hu
    rw [hset_eq]
    exact hframe₁

/-- Convenience wrapper for `doesSaturationRecovery_criticalSaturationLevel` taking
`FiniteFrame.IsFrame ℝ x`. -/
theorem doesSaturationRecovery_criticalSaturationLevel_finiteFrame [Fintype J] {x : J → H}
    (hx : FiniteFrame.IsFrame ℝ x) :
    DoesSaturationRecovery x (criticalSaturationLevel x) (Metric.closedBall (0 : H) 1) :=
  doesSaturationRecovery_criticalSaturationLevel (isFrame_iff_finiteFrame.mpr hx)

/-- For every `lam > criticalSaturationLevel x` and every `u` in the closed unit ball `‖u‖ ≤ 1`,
the strictly unsaturated coordinates `strictUnsatSet x lam u` form a frame of `H`. -/
theorem isFrame_strictUnsatSet_of_gt_criticalSaturationLevel [Finite J] {x : J → H}
    (hx : IsFrame x) {lam : ℝ} (hlam : criticalSaturationLevel x < lam) {u : H} (hu : ‖u‖ ≤ 1) :
    IsFrame (fun j : strictUnsatSet x lam u ↦ x j) := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact isFrame_of_subsingleton _
  · obtain ⟨B, hv⟩ := hx.exists_isBesselFamily
    have hpos : 0 < criticalSaturationLevel x := criticalSaturationLevel_pos hx
    have hrec := doesSaturationRecovery_criticalSaturationLevel hx
    have hunsat : IsFrame (fun j : unsatSet x (criticalSaturationLevel x) u ↦ x j) :=
      (doesSaturationRecovery_closedBall_iff_forall_le_isFrame_unsatSet hx hpos zero_lt_one).mp
        (by simpa using hrec) u hu
    exact hunsat.mono_set hv (unsatSet_subset_strictUnsatSet_of_lt hlam u)

/-- Convenience wrapper for `isFrame_strictUnsatSet_of_gt_criticalSaturationLevel` taking
`FiniteFrame.IsFrame ℝ x`. -/
theorem isFrame_strictUnsatSet_of_gt_criticalSaturationLevel_finiteFrame [Fintype J] {x : J → H}
    (hx : FiniteFrame.IsFrame ℝ x) {lam : ℝ} (hlam : criticalSaturationLevel x < lam) {u : H}
    (hu : ‖u‖ ≤ 1) : IsFrame (fun j : strictUnsatSet x lam u ↦ x j) :=
  isFrame_strictUnsatSet_of_gt_criticalSaturationLevel (isFrame_iff_finiteFrame.mpr hx) hlam hu

/-- For every `lam ≥ criticalSaturationLevel x`, `x` does `lam`-saturation recovery on
`Metric.closedBall 0 1`. -/
theorem doesSaturationRecovery_of_ge_criticalSaturationLevel [Finite J] {x : J → H}
    (hx : IsFrame x) {lam : ℝ} (hlam : criticalSaturationLevel x ≤ lam) :
    DoesSaturationRecovery x lam (Metric.closedBall (0 : H) 1) := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact doesSaturationRecovery_of_subsingleton _ _ _
  · exact (doesSaturationRecovery_criticalSaturationLevel hx).mono_lam_closedBall hx
      (criticalSaturationLevel_pos hx) hlam zero_lt_one

/-- On the unit sphere `‖u‖ = 1`, there exists at least one vector whose strictly unsaturated
coordinates at `criticalSaturationLevel x` fail to form a frame of `H`. -/
theorem exists_norm_eq_one_not_isFrame_strictUnsatSet_criticalSaturationLevel [Nontrivial H]
    [Finite J] {x : J → H} (hx : IsFrame x) :
    ∃ u : H, ‖u‖ = 1 ∧
      ¬ IsFrame (fun j : strictUnsatSet x (criticalSaturationLevel x) u ↦ x j) := by
  obtain ⟨B, hv⟩ := hx.exists_isBesselFamily
  set lam_c := criticalSaturationLevel x
  have hpos : 0 < lam_c := criticalSaturationLevel_pos hx
  have hrec := doesSaturationRecovery_criticalSaturationLevel hx
  have hopen_ball : ∀ u : H, ‖u‖ < 1 → IsFrame (fun j : strictUnsatSet x lam_c u ↦ x j) :=
    (doesSaturationRecovery_closedBall_iff_forall_lt_isFrame_strictUnsatSet hx hpos
      zero_lt_one).mp (by simpa using hrec)
  by_contra hall
  push Not at hall
  let U : Set H := {u : H | IsFrame (fun j : strictUnsatSet x lam_c u ↦ x j)}
  have hU_open : IsOpen U := isOpen_setOf_isFrame_strictUnsatSet x lam_c
  have hball_sub : Metric.closedBall (0 : H) 1 ⊆ U := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    rcases hu.lt_or_eq with hlt | heq
    · exact hopen_ball u hlt
    · exact hall u heq
  have hex_rad : ∃ α : ℝ, 1 < α ∧ Metric.closedBall (0 : H) α ⊆ U := by
    by_contra hno
    push Not at hno
    have hex_seq : ∀ n : ℕ, ∃ u : H,
        u ∈ Metric.closedBall (0 : H) (1 + 1 / ((n : ℝ) + 1)) ∧ u ∉ U :=
      fun n ↦ Set.not_subset.mp (hno (1 + 1 / ((n : ℝ) + 1))
        (lt_add_of_pos_right 1 (by positivity)))
    choose u hu_ball hu_notU using hex_seq
    have hbdd : ∀ n : ℕ, u n ∈ Metric.closedBall (0 : H) 2 := by
      intro n
      have hn : 1 + 1 / ((n : ℝ) + 1) ≤ 2 := by
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      exact Metric.closedBall_subset_closedBall hn (hu_ball n)
    obtain ⟨u_star, _, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_closedBall (0 : H) 2).tendsto_subseq hbdd
    have hnorm_tend : Tendsto (fun k ↦ ‖u (φ k)‖) atTop (nhds ‖u_star‖) :=
      hφ_tend.norm
    have hrad_tend : Tendsto (fun k : ℕ ↦ 1 + 1 / ((φ k : ℝ) + 1)) atTop (nhds (1 + 0)) := by
      refine tendsto_const_nhds.add ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hu_star_le : ‖u_star‖ ≤ 1 := by
      have hle_ev : ∀ᶠ k in atTop, ‖u (φ k)‖ ≤ 1 + 1 / ((φ k : ℝ) + 1) :=
        Filter.Eventually.of_forall fun k ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right] using hu_ball (φ k)
      simpa using le_of_tendsto_of_tendsto hnorm_tend hrad_tend hle_ev
    have hu_star_U : u_star ∈ U :=
      hball_sub (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_star_le)
    obtain ⟨k, hk⟩ := (hφ_tend.eventually (hU_open.mem_nhds hu_star_U)).exists
    exact hu_notU (φ k) hk
  obtain ⟨α, hα_gt, hα_sub⟩ := hex_rad
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  have hrec_α : DoesSaturationRecovery x lam_c (α • Metric.closedBall (0 : H) 1) :=
    (doesSaturationRecovery_smul_unitClosedBall_iff_forall_lt_isFrame_strictUnsatSet hx hpos
      hα_pos).mpr fun u hu_lt ↦
        hα_sub (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_lt.le)
  have hlam'_pos : 0 < lam_c / α := div_pos hpos hα_pos
  have hrec_div : DoesSaturationRecovery x (lam_c / α) (Metric.closedBall (0 : H) 1) := by
    have h1 := doesSaturationRecovery_smul_closedBall_iff hv hα_pos hlam'_pos.le 1
    rw [mul_div_cancel₀ lam_c hα_pos.ne', mul_one, one_smul] at h1
    exact h1.mp hrec_α
  have hle_div : lam_c ≤ lam_c / α := criticalSaturationLevel_le hlam'_pos hrec_div
  have hlt_div : lam_c / α < lam_c := div_lt_self hpos hα_gt
  linarith

/-- Convenience wrapper for
`exists_norm_eq_one_not_isFrame_strictUnsatSet_criticalSaturationLevel` taking
`FiniteFrame.IsFrame ℝ x`. -/
theorem exists_norm_eq_one_not_isFrame_strictUnsatSet_finiteFrame [Nontrivial H] [Fintype J]
    {x : J → H} (hx : FiniteFrame.IsFrame ℝ x) :
    ∃ u : H, ‖u‖ = 1 ∧
      ¬ IsFrame (fun j : strictUnsatSet x (criticalSaturationLevel x) u ↦ x j) :=
  exists_norm_eq_one_not_isFrame_strictUnsatSet_criticalSaturationLevel
    (isFrame_iff_finiteFrame.mpr hx)

private noncomputable def ternarySatSignature (x : J → H) (lam : ℝ) (u : H) (j : J) : Fin 3 :=
  if |⟪u, x j⟫_ℝ| < lam then 0
  else if 0 ≤ ⟪u, x j⟫_ℝ then 1
  else 2

private lemma injOn_ternarySatSignature_badSet [Finite J] {x : J → H} (hx : IsFrame x) :
    Set.InjOn (ternarySatSignature x (criticalSaturationLevel x))
      {u ∈ Metric.closedBall (0 : H) 1 |
        ¬ IsFrame (fun j : strictUnsatSet x (criticalSaturationLevel x) u ↦ x j)} := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact fun u _ v _ _ ↦ Subsingleton.elim u v
  · set lam_c := criticalSaturationLevel x
    have hpos : 0 < lam_c := criticalSaturationLevel_pos hx
    have hrec := doesSaturationRecovery_criticalSaturationLevel hx
    have hopen_ball : ∀ w : H, ‖w‖ < 1 → IsFrame (fun j : strictUnsatSet x lam_c w ↦ x j) :=
      (doesSaturationRecovery_closedBall_iff_forall_lt_isFrame_strictUnsatSet hx hpos
        zero_lt_one).mp (by simpa using hrec)
    intro u ⟨hu_ball, hu_not⟩ v ⟨hv_ball, hv_not⟩ hsig
    by_contra hne
    rw [Metric.mem_closedBall, dist_zero_right] at hu_ball hv_ball
    let m : H := (2 : ℝ)⁻¹ • (u + v)
    have hm_lt : ‖m‖ < 1 := norm_midpoint_lt_one_of_ne hu_ball hv_ball hne
    have hm_set : strictUnsatSet x lam_c m = strictUnsatSet x lam_c u := by
      ext j
      have hj_sig : ternarySatSignature x lam_c u j = ternarySatSignature x lam_c v j :=
        congr_fun hsig j
      have hm_inner : ⟪m, x j⟫_ℝ = (⟪u, x j⟫_ℝ + ⟪v, x j⟫_ℝ) / 2 := by
        simp only [m, inner_smul_left, inner_add_left, RCLike.conj_to_real]
        ring
      simp only [ternarySatSignature] at hj_sig
      rw [mem_strictUnsatSet_iff, mem_strictUnsatSet_iff]
      refine ⟨fun hm_unsat ↦ ?_, fun hu_unsat ↦ ?_⟩
      · by_contra hu_sat
        split_ifs at hj_sig with hu_nonneg hv_unsat hv_nonneg hv_unsat hv_nonneg
        · exact Fin.ne_of_val_ne (by decide) hj_sig
        · have hu_sat' : lam_c ≤ |⟪u, x j⟫_ℝ| := not_lt.mp hu_sat
          have hu_ge : lam_c ≤ ⟪u, x j⟫_ℝ := by rwa [abs_of_nonneg hu_nonneg] at hu_sat'
          have hv_sat : lam_c ≤ |⟪v, x j⟫_ℝ| := not_lt.mp hv_unsat
          have hv_ge : lam_c ≤ ⟪v, x j⟫_ℝ := by rwa [abs_of_nonneg hv_nonneg] at hv_sat
          have hm_ge : lam_c ≤ ⟪m, x j⟫_ℝ := by linarith
          linarith [le_abs_self ⟪m, x j⟫_ℝ]
        · exact Fin.ne_of_val_ne (by decide) hj_sig
        · exact Fin.ne_of_val_ne (by decide) hj_sig
        · exact Fin.ne_of_val_ne (by decide) hj_sig
        · have hu_sat' : lam_c ≤ |⟪u, x j⟫_ℝ| := not_lt.mp hu_sat
          have hu_neg : ⟪u, x j⟫_ℝ < 0 := not_le.mp hu_nonneg
          have hv_neg : ⟪v, x j⟫_ℝ < 0 := not_le.mp hv_nonneg
          have hu_le : ⟪u, x j⟫_ℝ ≤ -lam_c := by rw [abs_of_neg hu_neg] at hu_sat'; linarith
          have hv_sat : lam_c ≤ |⟪v, x j⟫_ℝ| := not_lt.mp hv_unsat
          have hv_le : ⟪v, x j⟫_ℝ ≤ -lam_c := by rw [abs_of_neg hv_neg] at hv_sat; linarith
          have hm_le : ⟪m, x j⟫_ℝ ≤ -lam_c := by linarith
          linarith [neg_abs_le ⟪m, x j⟫_ℝ]
      · have hv_unsat : |⟪v, x j⟫_ℝ| < lam_c := by
          by_contra hv_sat
          split_ifs at hj_sig
          · exact Fin.ne_of_val_ne (by decide) hj_sig
          · exact Fin.ne_of_val_ne (by decide) hj_sig
        rw [hm_inner, abs_div, abs_two]
        linarith [abs_add_le ⟪u, x j⟫_ℝ ⟪v, x j⟫_ℝ]
    have hm_frame : IsFrame (fun j : strictUnsatSet x lam_c m ↦ x j) := hopen_ball m hm_lt
    rw [hm_set] at hm_frame
    exact hu_not hm_frame

/-- Explicit `3 ^ |J|` upper bound on the number of vectors `u` in `Metric.closedBall 0 1` whose
strictly unsaturated coordinates at `criticalSaturationLevel x` fail to form a frame of `H`. -/
theorem ncard_not_isFrame_strictUnsatSet_criticalSaturationLevel_le [Fintype J] {x : J → H}
    (hx : IsFrame x) :
    {u ∈ Metric.closedBall (0 : H) 1 |
      ¬ IsFrame (fun j : strictUnsatSet x (criticalSaturationLevel x) u ↦ x j)}.ncard ≤
        3 ^ Fintype.card J := by
  classical
  have hinj := injOn_ternarySatSignature_badSet hx
  have hle := Set.ncard_le_ncard_of_injOn (ternarySatSignature x (criticalSaturationLevel x))
    (fun _ _ ↦ Set.mem_univ _) hinj Set.finite_univ
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at hle
  exact hle

/-- Convenience wrapper for `ncard_not_isFrame_strictUnsatSet_criticalSaturationLevel_le` taking
`FiniteFrame.IsFrame ℝ x`. -/
theorem ncard_not_isFrame_strictUnsatSet_criticalSaturationLevel_le_finiteFrame [Fintype J]
    {x : J → H} (hx : FiniteFrame.IsFrame ℝ x) :
    {u ∈ Metric.closedBall (0 : H) 1 |
      ¬ IsFrame (fun j : strictUnsatSet x (criticalSaturationLevel x) u ↦ x j)}.ncard ≤
        3 ^ Fintype.card J :=
  ncard_not_isFrame_strictUnsatSet_criticalSaturationLevel_le (isFrame_iff_finiteFrame.mpr hx)

/-- Finiteness of the set of vectors `u` in `Metric.closedBall 0 1` whose strictly unsaturated
coordinates at `criticalSaturationLevel x` fail to form a frame of `H`. -/
theorem finite_not_isFrame_strictUnsatSet_criticalSaturationLevel [Finite J] {x : J → H}
    (hx : IsFrame x) :
    {u ∈ Metric.closedBall (0 : H) 1 |
      ¬ IsFrame (fun j : strictUnsatSet x (criticalSaturationLevel x) u ↦ x j)}.Finite :=
  Set.Finite.of_injOn (fun _ _ ↦ Set.mem_univ _) (injOn_ternarySatSignature_badSet hx)
    Set.finite_univ

/-- Convenience wrapper for `finite_not_isFrame_strictUnsatSet_criticalSaturationLevel` taking
`FiniteFrame.IsFrame ℝ x`. -/
theorem finite_not_isFrame_strictUnsatSet_criticalSaturationLevel_finiteFrame [Fintype J]
    {x : J → H} (hx : FiniteFrame.IsFrame ℝ x) :
    {u ∈ Metric.closedBall (0 : H) 1 |
      ¬ IsFrame (fun j : strictUnsatSet x (criticalSaturationLevel x) u ↦ x j)}.Finite :=
  finite_not_isFrame_strictUnsatSet_criticalSaturationLevel (isFrame_iff_finiteFrame.mpr hx)

end AtCriticalSaturationLevel

end Papers.arxiv_2402_03237
