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

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Papers.arxiv_2402_03237.Defs
public import Papers.arxiv_2402_03237.SaturationCharacterization

import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.Compact

/-!
# Stability of Saturation Recovery and Frame Perturbations

Global Lipschitz stability of `λ`-saturation recovery on the closed unit ball for `λ > λ_c`,
stability of Hilbert frames and `λ`-saturation recovery under `ε`-perturbations for `λ > λ_c`,
instability of `λ_c`-saturation recovery under arbitrarily small radial perturbations (all for
arbitrary index sets `J : Type*`), and the local open-set characterization of `C`-stable
`λ`-saturation recovery for finite frames via lower frame bounds on strictly unsaturated
coordinates, proved under standard Lean axioms.

## Main declarations & source correspondence

From `AFGJR_saturation_recovery.tex` (`arXiv:2402.03237v1`, `L389-472`):
- Global stability for `λ > λ_c` on arbitrary `J` (`L403-428`):
  `exists_doesStableSaturationRecovery_of_gt_criticalSaturationLevel` (+ `_finiteFrame`).
- Frame perturbations on arbitrary `J` (`L438-442`): `IsFramePerturbation`,
  `isFramePerturbation_def`, `isFramePerturbation_iff`, `IsFramePerturbation.summable`,
  `IsFramePerturbation.tsum_lt`, `isFramePerturbation_fintype_iff`,
  `isFramePerturbation_iff_frameDist_sq_lt`, `isFramePerturbation_self`, `.pos`, `.symm`, `.mono`,
  `.norm_sub_sq_lt`, `.subtype`, `isHilbertFrame_of_isFramePerturbation`,
  `hasBounds_of_isFramePerturbation`, `exists_perturbation_isFrame`,
  `exists_perturbation_doesSaturationRecovery_of_gt_critical`, `isFrame_one_add_smul`,
  `not_doesSaturationRecovery_critical_one_add_smul`,
  `isFramePerturbation_and_not_doesSaturationRecovery_critical_one_add_smul`,
  `exists_perturbation_not_doesSaturationRecovery_critical`.
- Local open-set stability for finite frames (`L449-471`):
  `exists_isOpen_doesStableSaturationRecovery_tfae`,
  `exists_isOpen_doesStableSaturationRecovery_iff` (+ `_hasBounds`, `_forall_le_sum`).
- Concrete verification: `exists_doesStableSaturationRecovery_stdFrameFinTwo_two`,
  `exists_perturbation_not_doesSaturationRecovery_critical_stdFrameFinTwo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_03237

open Filter Set Topology
open scoped InnerProductSpace ENNReal NNReal Pointwise

private lemma sum_subtype_eq_sum_filter {J : Type*} [Fintype J] (p : J → Prop) [DecidablePred p]
    (f : J → ℝ) : (∑ j : {j : J // p j}, f j.1) = ∑ j ∈ Finset.univ.filter p, f j :=
  (Finset.sum_subtype (Finset.univ.filter p)
    (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) f).symm

private lemma tsum_subtype_le_tsum {J : Type*} (I : Set J) {f : J → ℝ} (hf_nn : ∀ j, 0 ≤ f j)
    (hf : Summable f) : (∑' j : I, f j.1) ≤ ∑' j : J, f j := by
  refine (hf.comp_injective Subtype.val_injective).tsum_le_of_sum_le fun s ↦ ?_
  let emb : I ↪ J := ⟨Subtype.val, Subtype.val_injective⟩
  exact (show ∑ j ∈ s, f j.1 = ∑ j ∈ s.map emb, f j by simp [emb]).trans_le
    (hf.sum_le_tsum _ fun j _ ↦ hf_nn j)

/-! ### Global stability of saturation recovery above the critical saturation level -/

section GlobalStability

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_le_sqrt_of_isBesselFamily {B : ℝ} {x : J → H}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (j : J) : ‖x j‖ ≤ √B := by
  have hsingle : ‖⟪x j, x j⟫_ℝ‖ ^ 2 ≤ ∑' k : J, ‖⟪x k, x j⟫_ℝ‖ ^ 2 := by
    simpa using (hv.summable (x j)).sum_le_tsum ({j} : Finset J) fun _ _ ↦ sq_nonneg _
  have hinner : ‖⟪x j, x j⟫_ℝ‖ = ‖x j‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)]
  have hsq := (congrArg (· ^ 2) hinner.symm).trans_le (hsingle.trans (hv.tsum_le (x j)))
  exact Real.le_sqrt_of_sq_le (by
    rcases eq_or_lt_of_le (sq_nonneg ‖x j‖) with h0 | hpos
    · linarith [hv.nonneg]
    · nlinarith)

private lemma norm_le_sqrt_of_hasBounds [Fintype J] {A B : ℝ} {x : J → H}
    (hAB : FiniteFrame.HasBounds ℝ A B x) (j : J) : ‖x j‖ ≤ √B :=
  norm_le_sqrt_of_isBesselFamily
    (FiniteFrame.hasBounds_iff_isHilbertFrame.mp hAB).isBesselFamily j

private lemma nonempty_doesSaturationRecovery_of_isFrame {x : J → H} (hx : IsFrame x) :
    {t : ℝ | 0 < t ∧ DoesSaturationRecovery x t (Metric.closedBall (0 : H) 1)}.Nonempty := by
  obtain ⟨_, B, hAB⟩ := isFrame_iff.mp hx
  refine ⟨√B + 1, by positivity, doesSaturationRecovery_closedBall_of_forall_norm_le hx
    (by positivity) fun j ↦ (norm_le_sqrt_of_isBesselFamily hAB.isBesselFamily j).trans
      (by linarith)⟩

private lemma summable_norm_sq_of_forall_summable_inner [FiniteDimensional ℝ H] {x : J → H}
    (h : ∀ w : H, Summable (fun j : J ↦ ‖⟪x j, w⟫_ℝ‖ ^ 2)) :
    Summable (fun j : J ↦ ‖x j‖ ^ 2) := by
  let b := stdOrthonormalBasis ℝ H
  refine (summable_sum (s := Finset.univ) fun k _ ↦ h (b k)).congr fun j ↦ ?_
  have hp := b.sum_inner_mul_inner (x j) (x j)
  rw [real_inner_self_eq_norm_sq] at hp
  exact (Finset.sum_congr rfl fun k _ ↦ by
    rw [real_inner_comm (b k) (x j), Real.norm_eq_abs, sq_abs, sq]).trans hp

private lemma summable_norm_sq_of_isBesselFamily [FiniteDimensional ℝ H] {B : ℝ} {x : J → H}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) : Summable (fun j : J ↦ ‖x j‖ ^ 2) :=
  summable_norm_sq_of_forall_summable_inner hv.summable

omit [InnerProductSpace ℝ H] in
private lemma finite_gt_norm_of_summable_sq {x : J → H} (hsum : Summable (fun j ↦ ‖x j‖ ^ 2))
    {μ : ℝ} (hμ : 0 < μ) : {j : J | μ < ‖x j‖}.Finite := by
  have hmem := Metric.ball_mem_nhds (0 : ℝ) (sq_pos_of_pos hμ)
  refine (Filter.mem_cofinite.mp (hsum.tendsto_cofinite_zero hmem)).subset
    fun j (hj : μ < ‖x j‖) hball ↦ ?_
  have hlt : ‖‖x j‖ ^ 2‖ < μ ^ 2 := by simpa [Metric.mem_ball, dist_zero_right] using hball
  rw [Real.norm_of_nonneg (sq_nonneg _)] at hlt; nlinarith

private lemma doesSaturationRecovery_of_gt_critical_of_isFrame [FiniteDimensional ℝ H]
    {x : J → H} (hx : IsFrame x) {μ : ℝ} (hμ : criticalSaturationLevel x < μ) :
    0 < μ ∧ DoesSaturationRecovery x μ (Metric.closedBall (0 : H) 1) := by
  have hμ_pos : 0 < μ := (criticalSaturationLevel_nonneg x).trans_lt hμ
  rw [criticalSaturationLevel_def] at hμ
  obtain ⟨t₀, ⟨ht₀_pos, ht₀_rec⟩, ht₀_lt⟩ :=
    exists_lt_of_csInf_lt (nonempty_doesSaturationRecovery_of_isFrame hx) hμ
  exact ⟨hμ_pos, ht₀_rec.mono_lam_closedBall hx ht₀_pos ht₀_lt.le zero_lt_one⟩

private lemma exists_uniform_bounds_unsatSet_of_gt_critical [FiniteDimensional ℝ H]
    {x : J → H} (hx : IsFrame x) {μ : ℝ} (hμ : criticalSaturationLevel x < μ) :
    ∃ A > 0, ∃ B' : ℝ, ∀ u : H, ‖u‖ ≤ 1 →
      InnerProductSpace.IsHilbertFrame ℝ (fun j : unsatSet x μ u ↦ x j) A B' := by
  classical
  obtain ⟨hμ_pos, hrec_μ⟩ := doesSaturationRecovery_of_gt_critical_of_isFrame hx hμ
  have hframe_u := (doesSaturationRecovery_closedBall_iff_forall_le_isFrame_unsatSet hx
    hμ_pos zero_lt_one).mp hrec_μ
  obtain ⟨B₀, hvx⟩ := hx.exists_isBesselFamily
  let J_big : Set J := {j : J | μ < ‖x j‖}
  have hJbig : J_big.Finite :=
    finite_gt_norm_of_summable_sq (summable_norm_sq_of_isBesselFamily hvx) hμ_pos
  let 𝒞 : Finset (Set J) := (hJbig.toFinset.powerset.image fun S : Finset J ↦
    J_bigᶜ ∪ (S : Set J)).filter fun I ↦ IsFrame (fun j : I ↦ x j)
  have hmem_𝒞 : ∀ u : H, ‖u‖ ≤ 1 → unsatSet x μ u ∈ 𝒞 := fun u hu ↦ by
    let S : Finset J := hJbig.toFinset.filter fun j ↦ j ∈ unsatSet x μ u
    have heq : J_bigᶜ ∪ (S : Set J) = unsatSet x μ u := by
      ext j
      simp only [S, Finset.coe_filter, Set.mem_union, Set.mem_compl_iff, J_big,
        Set.mem_ofPred_eq, hJbig.mem_toFinset]
      refine ⟨fun h ↦ h.elim (fun hle ↦ mem_unsatSet_iff.mpr ?_) And.right, fun hj ↦ ?_⟩
      · exact (abs_real_inner_le_norm u (x j)).trans
          ((mul_le_mul hu (not_lt.mp hle) (norm_nonneg _) zero_le_one).trans_eq (one_mul μ))
      · exact (le_or_gt ‖x j‖ μ).imp (fun hle hlt ↦ hlt.not_ge hle) fun hgt ↦ ⟨hgt, hj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨S, Finset.mem_powerset.mpr (Finset.filter_subset _ _), heq⟩, hframe_u u hu⟩
  choose A_fn _ hAB_fn using fun I : 𝒞 ↦ isFrame_iff.mp (Finset.mem_filter.mp I.2).2
  have hSuniv_ne : (Finset.univ : Finset 𝒞).Nonempty :=
    ⟨⟨unsatSet x μ 0, hmem_𝒞 0 (by simp)⟩, Finset.mem_univ _⟩
  let A : ℝ := Finset.univ.inf' hSuniv_ne A_fn
  have hA_pos : 0 < A := (Finset.lt_inf'_iff _).mpr fun I _ ↦
    (InnerProductSpace.isHilbertFrame_iff.mp (hAB_fn I)).1
  refine ⟨A, hA_pos, max A B₀, fun u hu ↦ ?_⟩
  let I₀ : 𝒞 := ⟨unsatSet x μ u, hmem_𝒞 u hu⟩
  have hA_le : A ≤ A_fn I₀ := Finset.inf'_le A_fn (Finset.mem_univ I₀)
  have hvI := isBesselFamily_subtype hvx (unsatSet x μ u)
  exact InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA_pos, le_max_left A B₀, fun w ↦
    ⟨hvI.summable w, (mul_le_mul_of_nonneg_right hA_le (sq_nonneg ‖w‖)).trans
      ((InnerProductSpace.isHilbertFrame_iff.mp (hAB_fn I₀)).2.2 w).2.1,
      (hvI.tsum_le w).trans (mul_le_mul_of_nonneg_right (le_max_right A B₀) (sq_nonneg ‖w‖))⟩⟩

/-- For every frame `x : J → H` of a finite-dimensional real Hilbert space (over an arbitrary
index type `J`) and every threshold `lam > criticalSaturationLevel x`, there exists `C > 0` such
that `x` does `C`-stable `lam`-saturation recovery on `Metric.closedBall (0 : H) 1`. -/
theorem exists_doesStableSaturationRecovery_of_gt_criticalSaturationLevel
    [FiniteDimensional ℝ H] {x : J → H} (hx : IsFrame x) {lam : ℝ}
    (hlam : criticalSaturationLevel x < lam) :
    ∃ C > 0, DoesStableSaturationRecovery x C lam (Metric.closedBall (0 : H) 1) := by
  have hlam_pos : 0 < lam := (criticalSaturationLevel_nonneg x).trans_lt hlam
  obtain ⟨A₀, B, hAB⟩ := isFrame_iff.mp hx
  obtain ⟨hA₀, hAB_le, _⟩ := InnerProductSpace.isHilbertFrame_iff.mp hAB
  have hsqrtB_pos : 0 < √B := Real.sqrt_pos.mpr (hA₀.trans_le hAB_le)
  have hv := hAB.isBesselFamily
  set μ : ℝ := (lam + criticalSaturationLevel x) / 2 with hμ_def
  have hμ_gt : criticalSaturationLevel x < μ := by linarith
  have hμ_lt : μ < lam := by linarith
  obtain ⟨A, hA_pos, _, hA_unsat⟩ := exists_uniform_bounds_unsatSet_of_gt_critical hx hμ_gt
  let r : ℝ := (√B)⁻¹ * (lam - μ)
  have hr_pos : 0 < r := mul_pos (inv_pos.mpr hsqrtB_pos) (by linarith)
  have hr_mul : r * √B = lam - μ := by
    dsimp only [r]; rw [mul_right_comm, inv_mul_cancel₀ hsqrtB_pos.ne', one_mul]
  have hsum_sat (u v : H) :
      Summable (fun j : J ↦ |saturate lam ⟪u, x j⟫_ℝ - saturate lam ⟪v, x j⟫_ℝ| ^ 2) := by
    simpa [hv.analysisCLM_apply, real_inner_comm] using
      summable_saturate_sub_sq hlam_pos.le (hv.analysisCLM u) (hv.analysisCLM v)
  have hnear : ∀ u ∈ Metric.closedBall (0 : H) 1, ∀ v ∈ Metric.closedBall (0 : H) 1,
      ‖u - v‖ ≤ r → A * ‖u - v‖ ^ 2 ≤
        ∑' j : J, |saturate lam ⟪u, x j⟫_ℝ - saturate lam ⟪v, x j⟫_ℝ| ^ 2 := by
    intro u hu v _ huv
    have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have heq_on : ∀ j : unsatSet x μ u, ‖⟪x j.1, u - v⟫_ℝ‖ ^ 2 =
        |saturate lam ⟪u, x j.1⟫_ℝ - saturate lam ⟪v, x j.1⟫_ℝ| ^ 2 := fun j ↦ by
      have hj_u : |⟪u, x j.1⟫_ℝ| ≤ μ := mem_unsatSet_iff.mp j.2
      have hdiff : |⟪u - v, x j.1⟫_ℝ| ≤ r * √B := (abs_real_inner_le_norm (u - v) (x j.1)).trans
        (mul_le_mul huv (norm_le_sqrt_of_isBesselFamily hv j.1) (norm_nonneg _) hr_pos.le)
      have htri : |⟪v, x j.1⟫_ℝ| ≤ |⟪u, x j.1⟫_ℝ| + |⟪u - v, x j.1⟫_ℝ| := by
        rw [show ⟪v, x j.1⟫_ℝ = ⟪u, x j.1⟫_ℝ - ⟪u - v, x j.1⟫_ℝ by rw [inner_sub_left]; ring]
        exact abs_sub _ _
      rw [Real.norm_eq_abs, real_inner_comm, inner_sub_left,
        saturate_of_abs_le (hj_u.trans hμ_lt.le), saturate_of_abs_le (by linarith)]
    exact ((InnerProductSpace.isHilbertFrame_iff.mp (hA_unsat u hu_norm)).2.2 (u - v)).2.1.trans
      ((tsum_congr heq_on).trans_le
        (tsum_subtype_le_tsum (unsatSet x μ u) (fun _ ↦ sq_nonneg _) (hsum_sat u v)))
  let B₁ : Set H := Metric.closedBall (0 : H) 1
  let K : Set (H × H) := (B₁ ×ˢ B₁) ∩ {p : H × H | r ≤ ‖p.1 - p.2‖}
  have hK_compact : IsCompact K :=
    ((isCompact_closedBall (0 : H) 1).prod (isCompact_closedBall (0 : H) 1)).inter_right
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
  let f : H × H → ℝ := fun p ↦
    ‖saturatedMeasurement x lam p.1 - saturatedMeasurement x lam p.2‖ ^ 2
  have hf_cont : Continuous f := by
    have hsm := continuous_saturatedMeasurement hv lam
    exact ((hsm.comp continuous_fst).sub (hsm.comp continuous_snd)).norm.pow 2
  have hrec_lam := (doesSaturationRecovery_of_gt_critical_of_isFrame hx hlam).2
  have hex_δ : ∃ δ > 0, ∀ p ∈ K, δ ≤ f p := by
    by_cases hKne : K.Nonempty
    · obtain ⟨p₀, hp₀K, hp₀_min⟩ := hK_compact.exists_isMinOn hKne hf_cont.continuousOn
      have hp₀_ne : p₀.1 ≠ p₀.2 := fun heq ↦ by
        have hr0 : r ≤ ‖p₀.1 - p₀.2‖ := hp₀K.2; rw [heq, sub_self, norm_zero] at hr0; linarith
      have hsm_ne : saturatedMeasurement x lam p₀.1 ≠ saturatedMeasurement x lam p₀.2 :=
        fun hsm ↦ hp₀_ne (doesSaturationRecovery_iff.mp hrec_lam hp₀K.1.1 hp₀K.1.2 hsm)
      exact ⟨f p₀, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hsm_ne)),
        fun p hp ↦ isMinOn_iff.mp hp₀_min p hp⟩
    · exact ⟨1, zero_lt_one, fun p hp ↦ False.elim (hKne ⟨p, hp⟩)⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hex_δ
  let C : ℝ := max (√A)⁻¹ (2 / √δ)
  have hC_pos : 0 < C := (inv_pos.mpr (Real.sqrt_pos.mpr hA_pos)).trans_le (le_max_left _ _)
  refine ⟨C, hC_pos, (doesStableSaturationRecovery_iff_tsum_sq hv hlam_pos.le).mpr ⟨hC_pos, ?_⟩⟩
  intro u hu v hv_mem
  rcases le_or_gt ‖u - v‖ r with huv | huv
  · have hCA : A⁻¹ ≤ C ^ 2 := by
      rw [← Real.sq_sqrt hA_pos.le, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2
    exact ((le_inv_mul_iff₀ hA_pos).mpr (hnear u hu v hv_mem huv)).trans
      (mul_le_mul_of_nonneg_right hCA (tsum_nonneg fun _ ↦ sq_nonneg _))
  · have hmin : δ ≤ ∑' j : J, |saturate lam ⟪u, x j⟫_ℝ - saturate lam ⟪v, x j⟫_ℝ| ^ 2 := by
      rw [← norm_saturatedMeasurement_sub_sq_eq_tsum hv hlam_pos.le u v]
      exact hδ_le (u, v) ⟨⟨hu, hv_mem⟩, huv.le⟩
    have hu1 : ‖u‖ ≤ 1 := by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hu
    have hv1 : ‖v‖ ≤ 1 := by simpa [B₁, Metric.mem_closedBall, dist_zero_right] using hv_mem
    have huv_norm : ‖u - v‖ ≤ 2 := (norm_sub_le u v).trans (by linarith)
    have hCδ : 4 / δ ≤ C ^ 2 := (show (2 / √δ) ^ 2 = 4 / δ by
      rw [div_pow, Real.sq_sqrt hδ_pos.le]; norm_num) ▸
      pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
    calc ‖u - v‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (u - v)]
      _ = (4 / δ) * δ := (div_mul_cancel₀ 4 hδ_pos.ne').symm
      _ ≤ C ^ 2 * δ := mul_le_mul_of_nonneg_right hCδ hδ_pos.le
      _ ≤ C ^ 2 * ∑' j : J, |saturate lam ⟪u, x j⟫_ℝ - saturate lam ⟪v, x j⟫_ℝ| ^ 2 :=
          mul_le_mul_of_nonneg_left hmin (sq_nonneg C)

/-- Convenience wrapper for `exists_doesStableSaturationRecovery_of_gt_criticalSaturationLevel`
taking `FiniteFrame.IsFrame ℝ x`. -/
theorem exists_doesStableSaturationRecovery_of_gt_criticalSaturationLevel_finiteFrame [Fintype J]
    [FiniteDimensional ℝ H] {x : J → H} (hx : FiniteFrame.IsFrame ℝ x) {lam : ℝ}
    (hlam : criticalSaturationLevel x < lam) :
    ∃ C > 0, DoesStableSaturationRecovery x C lam (Metric.closedBall (0 : H) 1) :=
  exists_doesStableSaturationRecovery_of_gt_criticalSaturationLevel
    (isFrame_iff_finiteFrame.mpr hx) hlam

end GlobalStability

/-! ### Frame perturbations and perturbation stability / instability -/

section FramePerturbationDefs

variable {J H : Type*} [SeminormedAddCommGroup H]

/-- A family `y : J → H` is an `ε`-perturbation of `x : J → H` if `(‖x j - y j‖ ^ 2)_{j ∈ J}` is
summable and `∑' j : J, ‖x j - y j‖ ^ 2 < ε`. -/
def IsFramePerturbation (x y : J → H) (ε : ℝ) : Prop :=
  Summable (fun j ↦ ‖x j - y j‖ ^ 2) ∧ (∑' j, ‖x j - y j‖ ^ 2) < ε

/-- Definitional unfolding of `IsFramePerturbation`. -/
theorem isFramePerturbation_def (x y : J → H) (ε : ℝ) :
    IsFramePerturbation x y ε =
      (Summable (fun j ↦ ‖x j - y j‖ ^ 2) ∧ (∑' j, ‖x j - y j‖ ^ 2) < ε) := by rfl

@[simp, grind =]
theorem isFramePerturbation_iff {x y : J → H} {ε : ℝ} :
    IsFramePerturbation x y ε ↔
      Summable (fun j ↦ ‖x j - y j‖ ^ 2) ∧ (∑' j, ‖x j - y j‖ ^ 2) < ε := by rfl

/-- Summability of `j ↦ ‖x j - y j‖ ^ 2` from `IsFramePerturbation x y ε`. -/
theorem IsFramePerturbation.summable {x y : J → H} {ε : ℝ} (h : IsFramePerturbation x y ε) :
    Summable (fun j ↦ ‖x j - y j‖ ^ 2) := h.1

/-- Strict `tsum` bound `(∑' j, ‖x j - y j‖ ^ 2) < ε` from `IsFramePerturbation x y ε`. -/
theorem IsFramePerturbation.tsum_lt {x y : J → H} {ε : ℝ} (h : IsFramePerturbation x y ε) :
    (∑' j, ‖x j - y j‖ ^ 2) < ε := h.2

/-- Finite-sum characterization of `IsFramePerturbation` when `[Fintype J]`. -/
theorem isFramePerturbation_fintype_iff [Fintype J] {x y : J → H} {ε : ℝ} :
    IsFramePerturbation x y ε ↔ ∑ j : J, ‖x j - y j‖ ^ 2 < ε := by
  rw [isFramePerturbation_iff, tsum_fintype]; exact and_iff_right Summable.of_finite

/-- Reflexivity of `IsFramePerturbation` for `0 < ε`. -/
theorem isFramePerturbation_self {ε : ℝ} (hε : 0 < ε) (x : J → H) :
    IsFramePerturbation x x ε := by simpa [isFramePerturbation_iff] using hε

/-- Strict positivity `0 < ε` from `IsFramePerturbation x y ε`. -/
theorem IsFramePerturbation.pos {x y : J → H} {ε : ℝ} (h : IsFramePerturbation x y ε) : 0 < ε :=
  (tsum_nonneg fun _ ↦ sq_nonneg _).trans_lt h.2

/-- Symmetry of `IsFramePerturbation`. -/
theorem IsFramePerturbation.symm {x y : J → H} {ε : ℝ} (h : IsFramePerturbation x y ε) :
    IsFramePerturbation y x ε := by
  rw [isFramePerturbation_iff] at h ⊢; simpa [norm_sub_rev] using h

/-- Monotonicity of `IsFramePerturbation` in the tolerance `ε ≤ ε'`. -/
theorem IsFramePerturbation.mono {x y : J → H} {ε ε' : ℝ} (h : IsFramePerturbation x y ε)
    (hε : ε ≤ ε') : IsFramePerturbation x y ε' := ⟨h.1, h.2.trans_le hε⟩

/-- Coordinatewise squared-norm bound `‖x j - y j‖ ^ 2 < ε` from `IsFramePerturbation x y ε`. -/
theorem IsFramePerturbation.norm_sub_sq_lt {x y : J → H} {ε : ℝ}
    (h : IsFramePerturbation x y ε) (j : J) : ‖x j - y j‖ ^ 2 < ε := by
  have hle : ‖x j - y j‖ ^ 2 ≤ ∑' k, ‖x k - y k‖ ^ 2 := by
    simpa using h.1.sum_le_tsum ({j} : Finset J) fun _ _ ↦ sq_nonneg _
  exact hle.trans_lt h.2

/-- Restricting an `ε`-perturbation to any subset `I : Set J` yields an `ε`-perturbation. -/
theorem IsFramePerturbation.subtype {x y : J → H} {ε : ℝ} (h : IsFramePerturbation x y ε)
    (I : Set J) : IsFramePerturbation (fun j : I ↦ x j) (fun j : I ↦ y j) ε :=
  ⟨h.1.comp_injective Subtype.val_injective,
    (tsum_subtype_le_tsum I (fun _ ↦ sq_nonneg _) h.1).trans_lt h.2⟩

end FramePerturbationDefs

/-- Characterization of `IsFramePerturbation` via `FiniteFrame.frameDist` on finite `J`. -/
theorem isFramePerturbation_iff_frameDist_sq_lt {J H : Type*} [Fintype J] [NormedAddCommGroup H]
    {x y : J → H} {ε : ℝ} : IsFramePerturbation x y ε ↔ FiniteFrame.frameDist x y ^ 2 < ε := by
  rw [isFramePerturbation_fintype_iff, FiniteFrame.frameDist_sq]

section FramePerturbations

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_lp2_sq {ι : Type*} (a : lp (fun _ : ι ↦ ℝ) 2) :
    Summable (fun i ↦ ‖(a : ι → ℝ) i‖ ^ 2) ∧ ‖a‖ ^ 2 = ∑' i, ‖(a : ι → ℝ) i‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine ⟨by simpa [h2, Real.rpow_two] using a.prop.summable (by rw [h2]; positivity), ?_⟩
  simpa [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) a

private lemma isBesselFamily_of_summable_norm_sq {z : J → H} (hz : Summable (fun j ↦ ‖z j‖ ^ 2))
    {B : ℝ} (hB : (∑' j, ‖z j‖ ^ 2) ≤ B) : InnerProductSpace.IsBesselFamily ℝ z B := by
  refine InnerProductSpace.isBesselFamily_iff.mpr ⟨(tsum_nonneg fun _ ↦ sq_nonneg _).trans hB,
    fun u ↦ ?_⟩
  have hmaj := hz.mul_right (‖u‖ ^ 2)
  have hle : ∀ j, ‖⟪z j, u⟫_ℝ‖ ^ 2 ≤ ‖z j‖ ^ 2 * ‖u‖ ^ 2 := fun j ↦ by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((Real.norm_eq_abs _).trans_le (abs_real_inner_le_norm (z j) u)) 2
  have hs := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hmaj
  exact ⟨hs, ((Summable.tsum_le_tsum hle hs hmaj).trans_eq tsum_mul_right).trans
    (mul_le_mul_of_nonneg_right hB (sq_nonneg ‖u‖))⟩

/-- Quantitative Hilbert-frame perturbation bound: if `x` is an `(A, B)`-Hilbert frame and `y` is
an `(A / 4)`-perturbation of `x`, then `y` is an `(A / 4, (√B + √A / 2) ^ 2)`-Hilbert frame. -/
theorem isHilbertFrame_of_isFramePerturbation {A B : ℝ} {x y : J → H}
    (hAB : InnerProductSpace.IsHilbertFrame ℝ x A B) (hy : IsFramePerturbation x y (A / 4)) :
    InnerProductSpace.IsHilbertFrame ℝ y (A / 4) ((√B + √A / 2) ^ 2) := by
  obtain ⟨hA, hAB_le, hx_bounds⟩ := InnerProductSpace.isHilbertFrame_iff.mp hAB
  have hB : 0 < B := hA.trans_le hAB_le
  have hsqrtA : 0 < √A := Real.sqrt_pos.mpr hA
  have hsqrtB : 0 ≤ √B := Real.sqrt_nonneg B
  have hquarter_eq : (√A / 2) ^ 2 = A / 4 := by rw [div_pow, Real.sq_sqrt hA.le]; norm_num
  have hx_bessel := hAB.isBesselFamily
  have hd_bessel := isBesselFamily_of_summable_norm_sq hy.summable hy.tsum_lt.le
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨by positivity,
    hquarter_eq ▸ pow_le_pow_left₀ (by positivity) (by linarith) 2, fun u ↦ ?_⟩
  let ax : lp (fun _ : J ↦ ℝ) 2 := hx_bessel.analysisCLM u
  let ad : lp (fun _ : J ↦ ℝ) 2 := hd_bessel.analysisCLM u
  let ay : lp (fun _ : J ↦ ℝ) 2 := ax - ad
  have hay_coord : ∀ j : J, (ay : J → ℝ) j = ⟪y j, u⟫_ℝ := fun j ↦ by
    change (ax : J → ℝ) j - (ad : J → ℝ) j = ⟪y j, u⟫_ℝ
    rw [hx_bessel.analysisCLM_apply, hd_bessel.analysisCLM_apply, inner_sub_left]; ring
  obtain ⟨hay_sum, hay_sq⟩ := norm_lp2_sq ay
  simp_rw [hay_coord] at hay_sum hay_sq
  have hax_sq : ‖ax‖ ^ 2 = ∑' j, ‖⟪x j, u⟫_ℝ‖ ^ 2 := by
    simpa [ax, hx_bessel.analysisCLM_apply] using (norm_lp2_sq ax).2
  have had_sq : ‖ad‖ ^ 2 ≤ (√A / 2 * ‖u‖) ^ 2 := by
    rw [show ‖ad‖ ^ 2 = ∑' j, ‖⟪x j - y j, u⟫_ℝ‖ ^ 2 by
      simpa [ad, hd_bessel.analysisCLM_apply] using (norm_lp2_sq ad).2, mul_pow, hquarter_eq]
    exact hd_bessel.tsum_le u
  have had_norm : ‖ad‖ ≤ √A / 2 * ‖u‖ := (abs_le_of_sq_le_sq' had_sq (by positivity)).2
  have hax_low : √A * ‖u‖ ≤ ‖ax‖ := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, Real.sq_sqrt hA.le, hax_sq]; exact (hx_bounds u).2.1) (norm_nonneg _)).2
  have hax_up : ‖ax‖ ≤ √B * ‖u‖ := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, Real.sq_sqrt hB.le, hax_sq]; exact (hx_bounds u).2.2) (by positivity)).2
  have hay_low : √A / 2 * ‖u‖ ≤ ‖ay‖ := by
    have htri := norm_add_le ay ad
    rw [show ay + ad = ax from sub_add_cancel ax ad] at htri; linarith
  have hay_up : ‖ay‖ ≤ (√B + √A / 2) * ‖u‖ := by linarith [norm_sub_le ax ad]
  refine ⟨hay_sum, ?_, ?_⟩ <;> rw [← hay_sq]
  · have h := pow_le_pow_left₀ (by positivity) hay_low 2; rwa [mul_pow, hquarter_eq] at h
  · have h := pow_le_pow_left₀ (norm_nonneg _) hay_up 2; rwa [mul_pow] at h

/-- Quantitative finite-frame perturbation bound: if `x` has frame bounds `(A, B)` and `y` is an
`(A / 4)`-perturbation of `x`, then `y` has frame bounds `(A / 4, (√B + √A / 2) ^ 2)`. -/
theorem hasBounds_of_isFramePerturbation [Fintype J] {A B : ℝ} {x y : J → H}
    (hAB : FiniteFrame.HasBounds ℝ A B x) (hy : IsFramePerturbation x y (A / 4)) :
    FiniteFrame.HasBounds ℝ (A / 4) ((√B + √A / 2) ^ 2) y :=
  FiniteFrame.hasBounds_iff_isHilbertFrame.mpr
    (isHilbertFrame_of_isFramePerturbation (FiniteFrame.hasBounds_iff_isHilbertFrame.mp hAB) hy)

/-- Every frame `x : J → H` of a real inner product space (over an arbitrary index type `J`)
admits `ε > 0` such that every `ε`-perturbation of `x` is a frame of `H`. -/
theorem exists_perturbation_isFrame {x : J → H} (hx : IsFrame x) :
    ∃ ε > 0, ∀ y : J → H, IsFramePerturbation x y ε → IsFrame y := by
  obtain ⟨A, B, hAB⟩ := isFrame_iff.mp hx
  have hA : 0 < A := (InnerProductSpace.isHilbertFrame_iff.mp hAB).1
  exact ⟨A / 4, by linarith,
    fun y hy ↦ isFrame_iff.mpr ⟨_, _, isHilbertFrame_of_isFramePerturbation hAB hy⟩⟩

/-- For every frame `x : J → H` of a finite-dimensional real Hilbert space (over an arbitrary
index type `J`) and every `lam > criticalSaturationLevel x`, there exists `ε > 0` such that every
`ε`-perturbation `y` of `x` is a frame of `H` and does `lam`-saturation recovery on
`Metric.closedBall (0 : H) 1`. -/
theorem exists_perturbation_doesSaturationRecovery_of_gt_critical
    [FiniteDimensional ℝ H] {x : J → H} (hx : IsFrame x) {lam : ℝ}
    (hlam : criticalSaturationLevel x < lam) :
    ∃ ε > 0, ∀ y : J → H, IsFramePerturbation x y ε →
      IsFrame y ∧ DoesSaturationRecovery y lam (Metric.closedBall (0 : H) 1) := by
  have hlam_pos : 0 < lam := (criticalSaturationLevel_nonneg x).trans_lt hlam
  obtain ⟨ε₀, hε₀_pos, hε₀_frame⟩ := exists_perturbation_isFrame hx
  set μ : ℝ := (lam + criticalSaturationLevel x) / 2 with hμ_def
  have hμ_gt : criticalSaturationLevel x < μ := by linarith
  have hμ_lt : μ < lam := by linarith
  obtain ⟨A, hA_pos, _, hAB_unsat⟩ := exists_uniform_bounds_unsatSet_of_gt_critical hx hμ_gt
  let ε : ℝ := min ε₀ (min (A / 4) ((lam - μ) ^ 2))
  have hε_pos : 0 < ε := lt_min hε₀_pos (lt_min (by positivity) (sq_pos_of_pos (by linarith)))
  refine ⟨ε, hε_pos, fun y hy ↦ ?_⟩
  have hy_frame : IsFrame y := hε₀_frame y (hy.mono (min_le_left _ _))
  obtain ⟨_, hvy⟩ := hy_frame.exists_isBesselFamily
  refine ⟨hy_frame, (doesSaturationRecovery_closedBall_iff_forall_le_isFrame_unsatSet
    hy_frame hlam_pos zero_lt_one).mpr fun u hu ↦ ?_⟩
  let I : Set J := unsatSet x μ u
  have hI_pert : IsFramePerturbation (fun j : I ↦ x j) (fun j : I ↦ y j) (A / 4) :=
    (hy.mono ((min_le_right _ _).trans (min_le_left _ _))).subtype I
  have hI_frame_y : IsFrame (fun j : I ↦ y j) :=
    isFrame_iff.mpr ⟨_, _, isHilbertFrame_of_isFramePerturbation (hAB_unsat u hu) hI_pert⟩
  refine hI_frame_y.mono_set hvy fun j hj ↦ ?_
  rw [mem_unsatSet_iff] at hj ⊢
  have hj_sq : ‖x j - y j‖ ^ 2 ≤ (lam - μ) ^ 2 :=
    ((hy.norm_sub_sq_lt j).trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hj_norm : ‖x j - y j‖ ≤ lam - μ := (abs_le_of_sq_le_sq' hj_sq (by linarith)).2
  have hdiff : |⟪u, x j - y j⟫_ℝ| ≤ lam - μ :=
    (abs_real_inner_le_norm u (x j - y j)).trans
      ((mul_le_mul hu hj_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have htri : |⟪u, y j⟫_ℝ| ≤ |⟪u, x j⟫_ℝ| + |⟪u, x j - y j⟫_ℝ| := by
    rw [show ⟪u, y j⟫_ℝ = ⟪u, x j⟫_ℝ - ⟪u, x j - y j⟫_ℝ by rw [inner_sub_right]; ring]
    exact abs_sub _ _
  linarith

private lemma isFrame_and_bessel_of_summable_one_add_smul {x : J → H} (hx : IsFrame x)
    {δ : J → ℝ} (hδ : ∀ j, 0 < δ j) (hsum : Summable (fun j : J ↦ ‖(1 + δ j) • x j‖ ^ 2)) :
    IsFrame (fun j ↦ (1 + δ j) • x j) ∧
      ∃ B_y, InnerProductSpace.IsBesselFamily ℝ (fun j ↦ (1 + δ j) • x j) B_y := by
  obtain ⟨A, _, hAB⟩ := isFrame_iff.mp hx
  obtain ⟨hA, _, hx_b⟩ := InnerProductSpace.isHilbertFrame_iff.mp hAB
  have hv_y := isBesselFamily_of_summable_norm_sq hsum le_rfl
  refine ⟨isFrame_iff.mpr ⟨A, max A _, InnerProductSpace.isHilbertFrame_iff.mpr
    ⟨hA, le_max_left A _, fun w ↦ ⟨hv_y.summable w, ?_,
      (hv_y.tsum_le w).trans (mul_le_mul_of_nonneg_right (le_max_right A _)
        (sq_nonneg ‖w‖))⟩⟩⟩, _, hv_y⟩
  refine (hx_b w).2.1.trans (Summable.tsum_le_tsum (fun j ↦ ?_) (hx_b w).1 (hv_y.summable w))
  have hterm : ‖⟪(1 + δ j) • x j, w⟫_ℝ‖ ^ 2 = (1 + δ j) ^ 2 * ‖⟪x j, w⟫_ℝ‖ ^ 2 := by
    rw [inner_smul_left, RCLike.conj_to_real, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith [hδ j]))).trans_eq
    hterm.symm

/-- Scaling each vector of a finite frame `x` by `1 + δ j` with `0 < δ j` preserves `IsFrame`. -/
theorem isFrame_one_add_smul [Finite J] {x : J → H} (hx : IsFrame x) {δ : J → ℝ}
    (hδ : ∀ j, 0 < δ j) : IsFrame (fun j ↦ (1 + δ j) • x j) :=
  (isFrame_and_bessel_of_summable_one_add_smul hx hδ Summable.of_finite).1

/-- Coordinatewise radial expansion `y j = (1 + δ j) • x j` with `0 < δ j` never achieves
`criticalSaturationLevel x`-saturation recovery on `Metric.closedBall (0 : H) 1` (for any index
type `J`). -/
theorem not_doesSaturationRecovery_critical_one_add_smul [FiniteDimensional ℝ H]
    [Nontrivial H] {x : J → H} (hx : IsFrame x) {δ : J → ℝ} (hδ : ∀ j, 0 < δ j) :
    ¬ DoesSaturationRecovery (fun j ↦ (1 + δ j) • x j) (criticalSaturationLevel x)
        (Metric.closedBall (0 : H) 1) := by
  classical
  intro hrec
  set y : J → H := fun j ↦ (1 + δ j) • x j with hy_def
  set lam_c := criticalSaturationLevel x
  have hmem_all : ∀ w : H, Memℓp (fun j ↦ ⟪w, y j⟫_ℝ) 2 := fun w ↦ by
    by_contra hnot
    have hw0 : w ≠ 0 := by rintro rfl; simp only [inner_zero_left] at hnot; exact hnot zero_memℓp
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hsm_zero {r : ℝ} (hr0 : r ≠ 0) : saturatedMeasurement y lam_c (r • w) = 0 := by
      rw [saturatedMeasurement_def]; split_ifs with hr
      · exfalso
        have heq_fn : (r⁻¹ • fun j : J ↦ ⟪r • w, y j⟫_ℝ) = fun j : J ↦ ⟪w, y j⟫_ℝ := by
          ext j; simp [Pi.smul_apply, inner_smul_left, inv_mul_cancel_left₀ hr0]
        exact hnot (heq_fn ▸ hr.const_smul r⁻¹)
      · rfl
    let w₁ : H := ‖w‖⁻¹ • w
    let w₂ : H := (2 * ‖w‖)⁻¹ • w
    have hw₁_norm : ‖w₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have hw₂_norm : ‖w₂‖ = 2⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_inv, mul_assoc,
        inv_mul_cancel₀ hw_pos.ne', mul_one]
    have hw₁_ball : w₁ ∈ Metric.closedBall (0 : H) 1 := by simp [hw₁_norm]
    have hw₂_ball : w₂ ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hw₂_norm]; norm_num
    have heq : w₁ = w₂ := doesSaturationRecovery_iff.mp hrec hw₁_ball hw₂_ball
      ((hsm_zero (inv_ne_zero hw_pos.ne')).trans (hsm_zero (by positivity)).symm)
    have h12 : (1 : ℝ) = 2⁻¹ := hw₁_norm.symm.trans ((congr_arg norm heq).trans hw₂_norm)
    norm_num at h12
  have hsum_y : Summable (fun j : J ↦ ‖y j‖ ^ 2) := by
    refine summable_norm_sq_of_forall_summable_inner fun w ↦ ?_
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    simpa [h2, Real.rpow_two, real_inner_comm] using
      (hmem_all w).summable (by rw [h2]; positivity)
  obtain ⟨hy_frame, _, hvy⟩ := isFrame_and_bessel_of_summable_one_add_smul hx hδ hsum_y
  rcases (criticalSaturationLevel_nonneg x).eq_or_lt with hzero | hpos
  · obtain ⟨v, hv0⟩ := exists_ne (0 : H)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let u₁ : H := ‖v‖⁻¹ • v
    have hu₁_norm : ‖u₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hrec0 : DoesSaturationRecovery y 0 (Metric.closedBall (0 : H) 1) := hzero ▸ hrec
    have heq : u₁ = 0 := (doesSaturationRecovery_iff_forall hvy le_rfl).mp hrec0
      (by simp [hu₁_norm]) (by simp) (fun _ ↦ by simp)
    simp [heq] at hu₁_norm
  · obtain ⟨_, hvx⟩ := hx.exists_isBesselFamily
    let J_sat : Set J := {j : J | lam_c / 2 < ‖x j‖}
    have hJsat : J_sat.Finite :=
      finite_gt_norm_of_summable_sq (summable_norm_sq_of_isBesselFamily hvx) (half_pos hpos)
    let c : ℝ :=
      if hne : hJsat.toFinset.Nonempty then min (1 / 2) (hJsat.toFinset.inf' hne δ) else 1 / 2
    have hc_pos : 0 < c := by
      dsimp only [c]; split_ifs with hne
      · exact lt_min (by norm_num) ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ j)
      · norm_num
    have hc_le : c ≤ 1 / 2 := by dsimp only [c]; split_ifs <;> simp
    let μ : ℝ := lam_c / (1 + c)
    have hμ_pos : 0 < μ := div_pos hpos (by linarith)
    have hμ_lt : μ < lam_c := div_lt_self hpos (by linarith)
    have hhalf_le_μ : lam_c / 2 ≤ μ :=
      div_le_div_of_nonneg_left hpos.le (by linarith) (by linarith)
    have hrec_x : DoesSaturationRecovery x μ (Metric.closedBall (0 : H) 1) := by
      refine (doesSaturationRecovery_closedBall_iff_forall_le_isFrame_unsatSet hx hμ_pos
        zero_lt_one).mpr fun u hu ↦ ?_
      let S : Set J := unsatSet y lam_c u
      have hS_y : IsFrame (fun j : S ↦ y j) :=
        (doesSaturationRecovery_closedBall_iff_forall_le_isFrame_unsatSet hy_frame hpos
          zero_lt_one).mp hrec u hu
      have hspan_eq : Submodule.span ℝ (x '' S) = Submodule.span ℝ (y '' S) := by
        refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
        · rintro _ ⟨j, hjS, rfl⟩
          have hpos_j : 1 + δ j ≠ 0 := by linarith [hδ j]
          have hyj : y j ∈ Submodule.span ℝ (y '' S) := Submodule.subset_span ⟨j, hjS, rfl⟩
          simpa [hy_def, inv_smul_smul₀ hpos_j] using Submodule.smul_mem _ (1 + δ j)⁻¹ hyj
        · rintro _ ⟨j, hjS, rfl⟩
          exact Submodule.smul_mem _ (1 + δ j) (Submodule.subset_span ⟨j, hjS, rfl⟩)
      have hS_x : IsFrame (fun j : S ↦ x j) :=
        (isFrame_subtype_iff_span_eq_top hvx).mpr
          (hspan_eq.trans ((isFrame_subtype_iff_span_eq_top hvy).mp hS_y))
      refine hS_x.mono_set hvx fun j hj ↦ ?_
      rw [mem_unsatSet_iff]
      by_cases hj_sat : j ∈ J_sat
      · have hjF : j ∈ hJsat.toFinset := hJsat.mem_toFinset.mpr hj_sat
        have hc_j : c ≤ δ j := by
          dsimp only [c]; split_ifs with hne
          · exact (min_le_right _ _).trans (Finset.inf'_le δ hjF)
          · exact False.elim (hne ⟨j, hjF⟩)
        have hj_y : |⟪u, y j⟫_ℝ| ≤ lam_c := mem_unsatSet_iff.mp hj
        rw [hy_def, inner_smul_right, abs_mul, abs_of_pos (by linarith [hδ j])] at hj_y
        exact (le_div_iff₀ (by linarith)).mpr (by nlinarith [abs_nonneg ⟪u, x j⟫_ℝ])
      · exact ((abs_real_inner_le_norm u (x j)).trans
          ((mul_le_mul hu (not_lt.mp hj_sat) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _))).trans hhalf_le_μ
    linarith [criticalSaturationLevel_le hμ_pos hrec_x]

/-- Explicit radial-scaling perturbation witness: if `0 < δ j` for all `j`,
`(δ j ^ 2 * ‖x j‖ ^ 2)` is summable, and `(∑' j : J, δ j ^ 2 * ‖x j‖ ^ 2) < ε`, then
`y j = (1 + δ j) • x j` is an `ε`-perturbation of `x` that is a frame of `H` and fails
`criticalSaturationLevel x`-saturation recovery on `Metric.closedBall (0 : H) 1`. -/
theorem isFramePerturbation_and_not_doesSaturationRecovery_critical_one_add_smul
    [FiniteDimensional ℝ H] [Nontrivial H] {x : J → H} (hx : IsFrame x) {δ : J → ℝ} {ε : ℝ}
    (hδ : ∀ j, 0 < δ j) (hsum : Summable (fun j ↦ δ j ^ 2 * ‖x j‖ ^ 2))
    (hpert : (∑' j : J, δ j ^ 2 * ‖x j‖ ^ 2) < ε) :
    IsFramePerturbation x (fun j ↦ (1 + δ j) • x j) ε ∧
      IsFrame (fun j ↦ (1 + δ j) • x j) ∧
      ¬ DoesSaturationRecovery (fun j ↦ (1 + δ j) • x j) (criticalSaturationLevel x)
          (Metric.closedBall (0 : H) 1) := by
  have hdiff_eq : ∀ j : J, ‖x j - (1 + δ j) • x j‖ ^ 2 = δ j ^ 2 * ‖x j‖ ^ 2 := fun j ↦ by
    have hsub : x j - (1 + δ j) • x j = (-δ j) • x j := by
      rw [add_smul, one_smul, sub_add_eq_sub_sub, sub_self, zero_sub, neg_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
  obtain ⟨_, hvx⟩ := hx.exists_isBesselFamily
  have hsum_x : Summable (fun j : J ↦ ‖x j‖ ^ 2) := summable_norm_sq_of_isBesselFamily hvx
  have hsum_y : Summable (fun j : J ↦ ‖(1 + δ j) • x j‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
      ((hsum_x.mul_left 2).add (hsum.mul_left 2))
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg (1 - δ j), sq_nonneg ‖x j‖]
  refine ⟨⟨hsum.congr fun j ↦ (hdiff_eq j).symm, (tsum_congr hdiff_eq).trans_lt hpert⟩,
    (isFrame_and_bessel_of_summable_one_add_smul hx hδ hsum_y).1,
    not_doesSaturationRecovery_critical_one_add_smul hx hδ⟩

/-- For every frame `x : J → H` of a nontrivial finite-dimensional real Hilbert space (over an
arbitrary index type `J`) and every `ε > 0`, there exists an `ε`-perturbation `y` of `x` that is
a frame of `H` and fails to do `criticalSaturationLevel x`-saturation recovery on
`Metric.closedBall (0 : H) 1`. -/
theorem exists_perturbation_not_doesSaturationRecovery_critical
    [FiniteDimensional ℝ H] [Nontrivial H] {x : J → H} (hx : IsFrame x) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : J → H, IsFramePerturbation x y ε ∧ IsFrame y ∧
      ¬ DoesSaturationRecovery y (criticalSaturationLevel x) (Metric.closedBall (0 : H) 1) := by
  obtain ⟨_, hvx⟩ := hx.exists_isBesselFamily
  have hsum_x : Summable (fun j : J ↦ ‖x j‖ ^ 2) := summable_norm_sq_of_isBesselFamily hvx
  set S : ℝ := 1 + ∑' j : J, ‖x j‖ ^ 2
  have hS_pos : 0 < S := by
    have hnn : 0 ≤ ∑' j : J, ‖x j‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _; linarith
  let δ₀ : ℝ := √(ε / (2 * S))
  have hδ₀_pos : 0 < δ₀ := Real.sqrt_pos.mpr (by positivity)
  have hpert : (∑' j : J, δ₀ ^ 2 * ‖x j‖ ^ 2) < ε := by
    rw [tsum_mul_left, Real.sq_sqrt (by positivity)]
    calc (ε / (2 * S)) * ∑' j : J, ‖x j‖ ^ 2
        ≤ (ε / (2 * S)) * S := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [hS_pos.ne']
      _ < ε := half_lt_self hε
  exact ⟨fun j ↦ (1 + δ₀) • x j,
    isFramePerturbation_and_not_doesSaturationRecovery_critical_one_add_smul hx
      (fun _ ↦ hδ₀_pos) (hsum_x.mul_left (δ₀ ^ 2)) hpert⟩

end FramePerturbations

/-! ### Local open-set characterization of stable saturation recovery -/

section LocalOpenStability

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma exists_radial_nudge_mem_open [Finite J] {x : J → H} {U : Set H} (hU : IsOpen U)
    {u₀ : H} (hu₀ : u₀ ∈ U) {lam : ℝ} (hlam : 0 < lam) :
    ∃ R : ℝ, 1 < R ∧ R • u₀ ∈ U ∧ strictUnsatSet x lam (R • u₀) = strictUnsatSet x lam u₀ ∧
      ∀ j : J, j ∉ strictUnsatSet x lam u₀ → lam < |⟪R • u₀, x j⟫_ℝ| := by
  let _ : Fintype J := Fintype.ofFinite J
  have hpre_open : IsOpen {R : ℝ | R • u₀ ∈ U} :=
    hU.preimage (continuous_id.smul continuous_const)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.isOpen_iff.mp hpre_open 1 (by simpa using hu₀)
  let S₁ : Finset J := Finset.univ.filter fun j : J ↦ |⟪u₀, x j⟫_ℝ| < lam
  let M₁ : ℝ := 1 + ∑ k ∈ S₁, |⟪u₀, x k⟫_ℝ| / (lam - |⟪u₀, x k⟫_ℝ|)
  have hsum₁_nonneg : 0 ≤ ∑ k ∈ S₁, |⟪u₀, x k⟫_ℝ| / (lam - |⟪u₀, x k⟫_ℝ|) :=
    Finset.sum_nonneg fun k hk ↦ div_nonneg (abs_nonneg _)
      (sub_nonneg.mpr (Finset.mem_filter.mp hk).2.le)
  have hM₁_pos : 0 < M₁ := by dsimp only [M₁]; linarith
  let η : ℝ := min (δ₁ / 2) (2 * M₁)⁻¹
  have hη_pos : 0 < η := lt_min (half_pos hδ₁_pos) (inv_pos.mpr (by positivity))
  let R : ℝ := 1 + η
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hR_mem : R • u₀ ∈ U := hδ₁_ball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos))
  have hR_unsat : ∀ j : J, j ∈ strictUnsatSet x lam u₀ → |⟪R • u₀, x j⟫_ℝ| < lam := by
    intro j hj
    have hj_lt : |⟪u₀, x j⟫_ℝ| < lam := mem_strictUnsatSet_iff.mp hj
    have hsingle : |⟪u₀, x j⟫_ℝ| / (lam - |⟪u₀, x j⟫_ℝ|) ≤ M₁ := by
      have h := Finset.single_le_sum (s := S₁)
        (f := fun k ↦ |⟪u₀, x k⟫_ℝ| / (lam - |⟪u₀, x k⟫_ℝ|))
        (fun k hk ↦ div_nonneg (abs_nonneg _) (sub_nonneg.mpr (Finset.mem_filter.mp hk).2.le))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt⟩)
      dsimp only [M₁]; linarith
    have hmul₁ := (div_le_iff₀ (sub_pos.mpr hj_lt)).mp hsingle
    have hη_le : η * (2 * M₁) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (inv_mul_cancel₀ (by positivity))
    rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_pos hR_pos]
    have hR_eq : R * |⟪u₀, x j⟫_ℝ| = |⟪u₀, x j⟫_ℝ| + η * |⟪u₀, x j⟫_ℝ| := by dsimp only [R]; ring
    nlinarith [abs_nonneg ⟪u₀, x j⟫_ℝ]
  have hR_sat : ∀ j : J, j ∉ strictUnsatSet x lam u₀ → lam < |⟪R • u₀, x j⟫_ℝ| := fun j hj ↦ by
    have hj_ge : lam ≤ |⟪u₀, x j⟫_ℝ| := not_lt.mp (by simpa using hj)
    have hR_gt : 1 < R := by dsimp only [R]; linarith
    rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_pos hR_pos]; nlinarith
  refine ⟨R, by dsimp only [R]; linarith, hR_mem, Set.ext fun j ↦ ⟨fun hj ↦ ?_,
    fun hj ↦ mem_strictUnsatSet_iff.mpr (hR_unsat j hj)⟩, hR_sat⟩
  by_contra hnot; linarith [hR_sat j hnot, mem_strictUnsatSet_iff.mp hj]

private lemma lower_bound_of_isOpen_doesStableSaturationRecovery [Fintype J] {x : J → H}
    {U : Set H} (hU : IsOpen U) {u₀ : H} (hu₀ : u₀ ∈ U) {lam C : ℝ} (hlam : 0 < lam)
    (hC : 0 < C) (hstab : DoesStableSaturationRecovery x C lam U) (v : H) :
    C⁻¹ ^ 2 * ‖v‖ ^ 2 ≤
      ∑ j ∈ Finset.univ.filter (fun j ↦ |⟪u₀, x j⟫_ℝ| < lam), |⟪v, x j⟫_ℝ| ^ 2 := by
  obtain ⟨R, _, hwU, hset_eq, hR_sat⟩ := exists_radial_nudge_mem_open (x := x) hU hu₀ hlam
  let w : H := R • u₀
  have hline_open : IsOpen {a : ℝ | w + a • v ∈ U} :=
    hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨δ₂, hδ₂_pos, hδ₂_ball⟩ := Metric.isOpen_iff.mp hline_open 0 (by simpa using hwU)
  have hgap_pos : ∀ j : J, 0 < |(|⟪w, x j⟫_ℝ| - lam)| := fun j ↦ by
    rw [abs_pos, sub_ne_zero]
    by_cases hj : j ∈ strictUnsatSet x lam u₀
    · exact (mem_strictUnsatSet_iff.mp (hset_eq ▸ hj)).ne
    · exact (hR_sat j hj).ne'
  let M₂ : ℝ := 1 + ∑ k : J, (|⟪v, x k⟫_ℝ| + 1) / |(|⟪w, x k⟫_ℝ| - lam)|
  have hsum₂_nonneg : 0 ≤ ∑ k : J, (|⟪v, x k⟫_ℝ| + 1) / |(|⟪w, x k⟫_ℝ| - lam)| :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (by positivity) (hgap_pos k).le
  have hM₂_pos : 0 < M₂ := by dsimp only [M₂]; linarith
  let a : ℝ := min (δ₂ / 2) M₂⁻¹
  have ha_pos : 0 < a := lt_min (half_pos hδ₂_pos) (inv_pos.mpr hM₂_pos)
  have hwav_mem : w + a • v ∈ U := hδ₂_ball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ha_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ₂_pos))
  have ha_step : ∀ j : J, a * |⟪v, x j⟫_ℝ| < |(|⟪w, x j⟫_ℝ| - lam)| := fun j ↦ by
    have hsingle : (|⟪v, x j⟫_ℝ| + 1) / |(|⟪w, x j⟫_ℝ| - lam)| < M₂ := by
      have h := Finset.single_le_sum (f := fun k ↦ (|⟪v, x k⟫_ℝ| + 1) / |(|⟪w, x k⟫_ℝ| - lam)|)
        (fun k _ ↦ div_nonneg (by positivity) (hgap_pos k).le) (Finset.mem_univ j)
      dsimp only [M₂]; linarith
    have hlt_inv := mul_le_mul_of_nonneg_right (min_le_right (δ₂ / 2) M₂⁻¹)
      (by positivity : 0 ≤ |⟪v, x j⟫_ℝ| + 1)
    have hbound := (inv_mul_lt_iff₀ hM₂_pos).mpr ((div_lt_iff₀ (hgap_pos j)).mp hsingle)
    nlinarith [abs_nonneg ⟪v, x j⟫_ℝ]
  have hexp : ∀ j : J, ⟪w + a • v, x j⟫_ℝ = ⟪w, x j⟫_ℝ + a * ⟪v, x j⟫_ℝ := fun j ↦ by
    rw [inner_add_left, inner_smul_left v, RCLike.conj_to_real]
  have hsum_eq : (∑ j : J, |saturate lam ⟪w + a • v, x j⟫_ℝ - saturate lam ⟪w, x j⟫_ℝ| ^ 2) =
      a ^ 2 * ∑ j ∈ Finset.univ.filter (fun j ↦ |⟪u₀, x j⟫_ℝ| < lam), |⟪v, x j⟫_ℝ| ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : J ↦ |⟪u₀, x j⟫_ℝ| < lam)]
    have hnot_zero : ∑ j ∈ Finset.univ.filter (fun j : J ↦ ¬ |⟪u₀, x j⟫_ℝ| < lam),
        |saturate lam ⟪w + a • v, x j⟫_ℝ - saturate lam ⟪w, x j⟫_ℝ| ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hw_gt := hR_sat j (by simpa [mem_strictUnsatSet_iff] using (Finset.mem_filter.mp hj).2)
      have hstep := ha_step j; rw [abs_of_pos (sub_pos.mpr hw_gt)] at hstep
      rcases le_or_gt 0 ⟪w, x j⟫_ℝ with hsign | hsign
      · rw [abs_of_nonneg hsign] at hw_gt hstep
        have hwav_ge : lam ≤ ⟪w + a • v, x j⟫_ℝ := by
          linarith [hexp j, mul_le_mul_of_nonneg_left (neg_abs_le ⟪v, x j⟫_ℝ) ha_pos.le]
        rw [saturate_of_ge hlam.le hwav_ge, saturate_of_ge hlam.le hw_gt.le]; norm_num
      · rw [abs_of_neg hsign] at hw_gt hstep
        have hwav_le : ⟪w + a • v, x j⟫_ℝ ≤ -lam := by
          linarith [hexp j, mul_le_mul_of_nonneg_left (le_abs_self ⟪v, x j⟫_ℝ) ha_pos.le]
        rw [saturate_of_le_neg hlam.le hwav_le, saturate_of_le_neg hlam.le (by linarith)]
        norm_num
    rw [hnot_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hw_lt : |⟪w, x j⟫_ℝ| < lam := mem_strictUnsatSet_iff.mp
      (hset_eq ▸ mem_strictUnsatSet_iff.mpr (Finset.mem_filter.mp hj).2)
    have hstep := ha_step j; rw [abs_of_neg (sub_neg.mpr hw_lt), neg_sub] at hstep
    have hwav_le : |⟪w + a • v, x j⟫_ℝ| ≤ lam := by
      have htri : |⟪w + a • v, x j⟫_ℝ| ≤ |⟪w, x j⟫_ℝ| + |a * ⟪v, x j⟫_ℝ| :=
        hexp j ▸ abs_add_le _ _
      rw [abs_mul, abs_of_pos ha_pos] at htri; linarith
    rw [saturate_of_abs_le hwav_le, saturate_of_abs_le hw_lt.le, hexp j, add_sub_cancel_left,
      abs_mul, abs_of_pos ha_pos, mul_pow]
  have hstab_ineq := hstab.norm_sub_sq_le_sum hlam.le hwav_mem hwU
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha_pos.le, mul_pow,
    hsum_eq] at hstab_ineq
  rw [inv_pow]
  exact (inv_mul_le_iff₀ (sq_pos_of_pos hC)).mpr (by nlinarith [sq_pos_of_pos ha_pos])

/-- Equivalence of local `C`-stable `lam`-saturation recovery on an open neighborhood of `u₀`,
having `(x_j)_{j ∈ strictUnsatSet x lam u₀}` form a Hilbert frame with lower bound `C⁻¹ ^ 2`,
the `FiniteFrame.HasBounds` formulation, and the lower-frame-bound inequality on strictly
unsaturated coordinates. -/
theorem exists_isOpen_doesStableSaturationRecovery_tfae [Fintype J] {x : J → H} (hx : IsFrame x)
    (u₀ : H) {lam C : ℝ} (hlam : 0 < lam) (hC : 0 < C) :
    [∃ U : Set H, IsOpen U ∧ u₀ ∈ U ∧ DoesStableSaturationRecovery x C lam U,
      ∃ B, InnerProductSpace.IsHilbertFrame ℝ (fun j : strictUnsatSet x lam u₀ ↦ x j) (C⁻¹ ^ 2) B,
      ∃ B, FiniteFrame.HasBounds ℝ (C⁻¹ ^ 2) B (fun j : {j : J // |⟪u₀, x j⟫_ℝ| < lam} ↦ x j.1),
      ∀ v : H, C⁻¹ ^ 2 * ‖v‖ ^ 2 ≤
        ∑ j ∈ Finset.univ.filter (fun j ↦ |⟪u₀, x j⟫_ℝ| < lam), |⟪v, x j⟫_ℝ| ^ 2].TFAE := by
  let σ : {j : J // |⟪u₀, x j⟫_ℝ| < lam} ≃ strictUnsatSet x lam u₀ :=
    Equiv.subtypeEquivRight fun _ ↦ mem_strictUnsatSet_iff.symm
  tfae_have 1 → 4 := fun ⟨U, hU, hu₀, hstab⟩ v ↦
    lower_bound_of_isOpen_doesStableSaturationRecovery hU hu₀ hlam hC hstab v
  tfae_have 4 → 3 := by
    intro hlow
    obtain ⟨B₀, hv⟩ := hx.exists_isBesselFamily
    have hv_sub : InnerProductSpace.IsBesselFamily ℝ
        (fun j : {j : J // |⟪u₀, x j⟫_ℝ| < lam} ↦ x j.1) B₀ :=
      (InnerProductSpace.isBesselFamily_comp_equiv_iff
        (v := fun j : strictUnsatSet x lam u₀ ↦ x j) σ).mpr
        (isBesselFamily_subtype hv (strictUnsatSet x lam u₀))
    refine ⟨max (C⁻¹ ^ 2) B₀, FiniteFrame.hasBounds_iff.mpr ⟨sq_pos_of_pos (inv_pos.mpr hC),
      le_max_left _ _, fun v ↦ ⟨?_, ?_⟩⟩⟩
    · have hsum := sum_subtype_eq_sum_filter (fun j : J ↦ |⟪u₀, x j⟫_ℝ| < lam)
        (fun j ↦ |⟪v, x j⟫_ℝ| ^ 2)
      refine (hlow v).trans_eq (hsum.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_))
      rw [Real.norm_eq_abs, real_inner_comm]
    · have hup := hv_sub.tsum_le v; rw [tsum_fintype] at hup
      exact hup.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖v‖))
  tfae_have 3 ↔ 2 := exists_congr fun B ↦
    FiniteFrame.hasBounds_iff_isHilbertFrame.trans
      (InnerProductSpace.isHilbertFrame_comp_equiv_iff
        (v := fun j : strictUnsatSet x lam u₀ ↦ x j) σ)
  tfae_have 3 → 1 := by
    rintro ⟨B, hAB⟩
    let U : Set H := ⋂ j ∈ strictUnsatSet x lam u₀, {y : H | |⟪y, x j⟫_ℝ| < lam}
    have hU_open : IsOpen U :=
      (Set.toFinite (strictUnsatSet x lam u₀)).isOpen_biInter fun j _ ↦
        isOpen_lt (continuous_abs.comp (continuous_id.inner continuous_const)) continuous_const
    refine ⟨U, hU_open, Set.mem_iInter₂.mpr fun j hj ↦ mem_strictUnsatSet_iff.mp hj,
      (doesStableSaturationRecovery_iff_sum_sq hlam.le).mpr ⟨hC, fun y hy z hz ↦ ?_⟩⟩
    have hsum_le : (∑ j : {j : J // |⟪u₀, x j⟫_ℝ| < lam}, ‖⟪x j.1, y - z⟫_ℝ‖ ^ 2) ≤
        ∑ j : J, |saturate lam ⟪y, x j⟫_ℝ - saturate lam ⟪z, x j⟫_ℝ| ^ 2 := by
      rw [sum_subtype_eq_sum_filter (fun j : J ↦ |⟪u₀, x j⟫_ℝ| < lam)
        (fun j ↦ ‖⟪x j, y - z⟫_ℝ‖ ^ 2)]
      have heq_on : ∀ j ∈ Finset.univ.filter (fun j ↦ |⟪u₀, x j⟫_ℝ| < lam),
          ‖⟪x j, y - z⟫_ℝ‖ ^ 2 = |saturate lam ⟪y, x j⟫_ℝ - saturate lam ⟪z, x j⟫_ℝ| ^ 2 := by
        intro j hj
        have hj_mem := mem_strictUnsatSet_iff.mpr (Finset.mem_filter.mp hj).2
        rw [Real.norm_eq_abs, real_inner_comm, inner_sub_left,
          saturate_of_abs_le (Set.mem_iInter₂.mp hy j hj_mem).le,
          saturate_of_abs_le (Set.mem_iInter₂.mp hz j hj_mem).le]
      rw [Finset.sum_congr rfl heq_on]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hineq := (hAB.lower_bound (y - z)).trans hsum_le
    rw [inv_pow] at hineq; exact (inv_mul_le_iff₀ (sq_pos_of_pos hC)).mp hineq
  tfae_finish

/-- A finite frame `x : J → H` does `C`-stable `lam`-saturation recovery on an open set containing
`u₀` if and only if `(x_j)_{j ∈ strictUnsatSet x lam u₀}` is a Hilbert frame with lower frame
bound `C⁻¹ ^ 2`. -/
theorem exists_isOpen_doesStableSaturationRecovery_iff [Finite J] {x : J → H} (hx : IsFrame x)
    (u₀ : H) {lam C : ℝ} (hlam : 0 < lam) (hC : 0 < C) :
    (∃ U : Set H, IsOpen U ∧ u₀ ∈ U ∧ DoesStableSaturationRecovery x C lam U) ↔
      ∃ B : ℝ, InnerProductSpace.IsHilbertFrame ℝ
        (fun j : strictUnsatSet x lam u₀ ↦ x j) (C⁻¹ ^ 2) B := by
  let _ : Fintype J := Fintype.ofFinite J
  exact (exists_isOpen_doesStableSaturationRecovery_tfae hx u₀ hlam hC).out 1 2

/-- `FiniteFrame.HasBounds` form of `exists_isOpen_doesStableSaturationRecovery_iff`. -/
theorem exists_isOpen_doesStableSaturationRecovery_iff_hasBounds [Fintype J] {x : J → H}
    (hx : IsFrame x) (u₀ : H) {lam C : ℝ} (hlam : 0 < lam) (hC : 0 < C) :
    (∃ U : Set H, IsOpen U ∧ u₀ ∈ U ∧ DoesStableSaturationRecovery x C lam U) ↔
      ∃ B : ℝ, FiniteFrame.HasBounds ℝ (C⁻¹ ^ 2) B
        (fun j : {j : J // |⟪u₀, x j⟫_ℝ| < lam} ↦ x j.1) :=
  (exists_isOpen_doesStableSaturationRecovery_tfae hx u₀ hlam hC).out 1 3

/-- Lower-frame-bound sum characterization of local `C`-stable `lam`-saturation recovery on an
open neighborhood of `u₀`. -/
theorem exists_isOpen_doesStableSaturationRecovery_iff_forall_le_sum [Fintype J] {x : J → H}
    (hx : IsFrame x) (u₀ : H) {lam C : ℝ} (hlam : 0 < lam) (hC : 0 < C) :
    (∃ U : Set H, IsOpen U ∧ u₀ ∈ U ∧ DoesStableSaturationRecovery x C lam U) ↔
      ∀ v : H, C⁻¹ ^ 2 * ‖v‖ ^ 2 ≤
        ∑ j ∈ Finset.univ.filter (fun j ↦ |⟪u₀, x j⟫_ℝ| < lam), |⟪v, x j⟫_ℝ| ^ 2 :=
  (exists_isOpen_doesStableSaturationRecovery_tfae hx u₀ hlam hC).out 1 4

end LocalOpenStability

/-! ### Concrete verification on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteWitnesses

/-- The standard two-element Parseval frame on `EuclideanSpace ℝ (Fin 2)` achieves `C`-stable
`2`-saturation recovery on `Metric.closedBall 0 1` for some `C > 0`. -/
theorem exists_doesStableSaturationRecovery_stdFrameFinTwo_two :
    ∃ C > 0, DoesStableSaturationRecovery FiniteFrame.stdFrameFinTwo C 2
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hx : IsFrame FiniteFrame.stdFrameFinTwo :=
    isFrame_iff_finiteFrame.mpr FiniteFrame.isParseval_stdFrameFinTwo.isFrame
  have hle : criticalSaturationLevel FiniteFrame.stdFrameFinTwo ≤ 1 :=
    criticalSaturationLevel_le zero_lt_one
      (doesSaturationRecovery_closedBall_of_forall_norm_le hx zero_le_one fun j ↦ by
        simpa using norm_le_sqrt_of_hasBounds FiniteFrame.isParseval_stdFrameFinTwo.hasBounds j)
  exact exists_doesStableSaturationRecovery_of_gt_criticalSaturationLevel hx
    (hle.trans_lt one_lt_two)

/-- Every tolerance `ε > 0` admits an `ε`-perturbation of `FiniteFrame.stdFrameFinTwo` on
`EuclideanSpace ℝ (Fin 2)` that remains a frame yet fails `criticalSaturationLevel`-saturation
recovery on `Metric.closedBall 0 1`. -/
theorem exists_perturbation_not_doesSaturationRecovery_critical_stdFrameFinTwo {ε : ℝ}
    (hε : 0 < ε) : ∃ y : Fin 2 → EuclideanSpace ℝ (Fin 2),
      IsFramePerturbation FiniteFrame.stdFrameFinTwo y ε ∧ IsFrame y ∧
        ¬ DoesSaturationRecovery y (criticalSaturationLevel FiniteFrame.stdFrameFinTwo)
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  exists_perturbation_not_doesSaturationRecovery_critical
    (isFrame_iff_finiteFrame.mpr FiniteFrame.isParseval_stdFrameFinTwo.isFrame) hε

end ConcreteWitnesses

end Papers.arxiv_2402_03237
