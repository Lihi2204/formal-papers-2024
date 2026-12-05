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
public import Mathlib.Basic.Real.Sign

/-!
# Saturated Frame Measurements and Recovery Definitions

Core definitions and foundational API for scalar and `ℓ₂(J)` saturation maps, real Hilbert-space
frames, unsaturated coordinate sets, `λ`-saturation recovery, `C`-stable `λ`-saturation recovery,
and the critical saturation level `λ_c`, proved under standard Lean axioms.

## Main declarations

- Scalar saturation: `saturate`, `saturate_eq_max_min`, `saturate_mono`,
  `abs_saturate_sub_saturate_le`, `saturate_smul`, `saturate_eq_iff_of_lt`,
  `saturate_eq_lam_iff`, `saturate_eq_neg_lam_iff`.
- `ℓ₂(J)` saturation: `saturateLp`, `saturateLp_apply`, `norm_saturateLp_sub_sq_eq_tsum`,
  `norm_saturateLp_sub_le`.
- Frames & unsaturated sets: `IsFrame`, `isFrame_iff_finiteFrame`, `IsFrame.mono_set`,
  `isFrame_subtype_iff_span_eq_top`, `unsatSet`, `strictUnsatSet`, `finite_compl_unsatSet`.
- Saturation recovery & stability: `saturatedMeasurement`, `DoesSaturationRecovery`,
  `doesSaturationRecovery_iff_forall`, `doesSaturationRecovery_smul_closedBall_iff`,
  `DoesStableSaturationRecovery`, `doesStableSaturationRecovery_iff_tsum_sq`,
  `doesStableSaturationRecovery_iff_sum_sq`, `criticalSaturationLevel`.

## Source correspondence

From `AFGJR_saturation_recovery.tex` (`arXiv:2402.03237v1`):

- `\label{E:framed}` (Section 1): `IsFrame`, `isFrame_iff_finiteFrame`.
- Section 1 (`\phi_\lambda`, `\Phi_\lambda`, `\lambda`-saturation recovery): `saturate`,
  `saturateLp`, `saturatedMeasurement`, `DoesSaturationRecovery`.
- `\label{E:SSR}` (Section 1 & Section 4): `DoesStableSaturationRecovery`,
  `doesStableSaturationRecovery_iff_tsum_sq`, `doesStableSaturationRecovery_iff_sum_sq`.
- `\label{S:SR}` (Section 2, scaling, `J_\lambda`, `J_\lambda^\sharp`, `\lambda_c`):
  `doesSaturationRecovery_smul_closedBall_iff`, `unsatSet`, `strictUnsatSet`,
  `finite_compl_unsatSet`, `criticalSaturationLevel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_03237

open Filter Set Topology
open scoped InnerProductSpace ENNReal NNReal Pointwise

/-! ### Scalar saturation function -/

/-- The scalar saturation (clipping) function at threshold `lam`, leaving inputs with `|t| ≤ lam`
unchanged and clamping inputs with `|t| > lam` to `Real.sign t * lam`. -/
noncomputable def saturate (lam t : ℝ) : ℝ :=
  if |t| ≤ lam then t else Real.sign t * lam

/-- Definitional unfolding of `saturate`. -/
theorem saturate_def (lam t : ℝ) :
    saturate lam t = if |t| ≤ lam then t else Real.sign t * lam := by rfl

/-- On the unsaturated interval `|t| ≤ lam`, `saturate lam t` equals `t`. -/
theorem saturate_of_abs_le {lam t : ℝ} (ht : |t| ≤ lam) : saturate lam t = t := by
  rw [saturate_def, ite_eq_left_iff]
  exact fun h ↦ absurd ht h

/-- On `(-∞, -lam]` with `0 ≤ lam`, `saturate lam t` equals `-lam`. -/
theorem saturate_of_le_neg {lam t : ℝ} (hlam : 0 ≤ lam) (ht : t ≤ -lam) :
    saturate lam t = -lam := by
  rw [saturate_def]
  split_ifs with h
  · linarith [neg_abs_le t]
  · have ht0 : t < 0 := by
      rcases hlam.eq_or_lt with rfl | hpos
      · exact lt_of_le_of_ne (by simpa using ht) fun h0 ↦ h (by simp [h0])
      · linarith
    simp [Real.sign_of_neg ht0]

/-- On `[lam, ∞)` with `0 ≤ lam`, `saturate lam t` equals `lam`. -/
theorem saturate_of_ge {lam t : ℝ} (hlam : 0 ≤ lam) (ht : lam ≤ t) :
    saturate lam t = lam := by
  rw [saturate_def]
  split_ifs with h
  · linarith [le_abs_self t]
  · have ht0 : 0 < t := by
      rcases hlam.eq_or_lt with rfl | hpos
      · exact lt_of_le_of_ne ht fun h0 ↦ h (by simp [← h0])
      · linarith
    simp [Real.sign_of_pos ht0]

/-- Clamping representation `saturate lam t = max (-lam) (min lam t)` for `0 ≤ lam`. -/
theorem saturate_eq_max_min {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    saturate lam t = max (-lam) (min lam t) := by
  rcases le_total |t| lam with h | h
  · rw [saturate_of_abs_le h]
    have h1 : -lam ≤ t := (abs_le.mp h).1
    have h2 : t ≤ lam := (abs_le.mp h).2
    rw [min_eq_right h2, max_eq_right h1]
  · rcases le_abs.mp h with ht | ht
    · rw [saturate_of_ge hlam ht, min_eq_left ht, max_eq_right (by linarith)]
    · have ht' : t ≤ -lam := by linarith
      rw [saturate_of_le_neg hlam ht', min_eq_right (by linarith), max_eq_left ht']

@[simp, grind =]
theorem saturate_zero_right (lam : ℝ) : saturate lam 0 = 0 := by
  rw [saturate_def]
  split_ifs <;> simp

@[simp, grind =]
theorem saturate_zero_left (t : ℝ) : saturate 0 t = 0 := by
  rw [saturate_def]
  split_ifs with h
  · exact abs_nonpos_iff.mp h
  · simp

@[simp, grind =]
theorem saturate_neg (lam t : ℝ) : saturate lam (-t) = -saturate lam t := by
  rw [saturate_def, saturate_def, abs_neg, Real.sign_neg]
  split_ifs <;> ring

/-- Monotonicity of `saturate lam` for `0 ≤ lam`. -/
theorem saturate_mono {lam : ℝ} (hlam : 0 ≤ lam) : Monotone (saturate lam) := by
  intro s t hst
  rw [saturate_eq_max_min hlam, saturate_eq_max_min hlam]
  exact max_le_max_left (-lam) (min_le_min_left lam hst)

/-- Magnitude contraction `|saturate lam t| ≤ |t|` for `0 ≤ lam`. -/
theorem abs_saturate_le_self {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    |saturate lam t| ≤ |t| := by
  rw [saturate_def]
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp only [abs_zero] at h
      linarith
    rw [abs_mul, abs_eq_self.mpr hlam]
    rcases lt_or_gt_of_ne ht0 with ht | ht
    · simp [Real.sign_of_neg ht, h.le]
    · simp [Real.sign_of_pos ht, h.le]

/-- Threshold bound `|saturate lam t| ≤ lam` for `0 ≤ lam`. -/
theorem abs_saturate_le {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    |saturate lam t| ≤ lam := by
  rw [saturate_eq_max_min hlam]
  exact abs_le.mpr ⟨le_max_left (-lam) _, max_le (by linarith) (min_le_left lam t)⟩

/-- Non-expansiveness (`1`-Lipschitz property) of `saturate lam` for `0 ≤ lam`. -/
theorem abs_saturate_sub_saturate_le {lam : ℝ} (hlam : 0 ≤ lam) (s t : ℝ) :
    |saturate lam s - saturate lam t| ≤ |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, abs_sub_comm s t]
    exact this t s (le_of_not_ge hst)
  have hle : saturate lam s ≤ saturate lam t := saturate_mono hlam hst
  rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr hst), neg_sub, neg_sub]
  rw [saturate_eq_max_min hlam, saturate_eq_max_min hlam]
  have hmin : min lam t - min lam s ≤ t - s := by
    rcases le_total lam s with hs | hs
    · rw [min_eq_left hs, min_eq_left (hs.trans hst)]; linarith
    · rw [min_eq_right hs]; linarith [min_le_right lam t]
  have h1 : -lam ≤ max (-lam) (min lam s) := le_max_left (-lam) (min lam s)
  have h2 : min lam s ≤ max (-lam) (min lam s) := le_max_right (-lam) (min lam s)
  rcases le_total (-lam) (min lam t) with ht | ht
  · rw [max_eq_right ht]; linarith
  · rw [max_eq_left ht]; linarith

/-- Continuity of `saturate lam` for `0 ≤ lam`. -/
theorem continuous_saturate {lam : ℝ} (hlam : 0 ≤ lam) : Continuous (saturate lam) := by
  have heq : saturate lam = fun t ↦ max (-lam) (min lam t) :=
    funext (saturate_eq_max_min hlam)
  rw [heq]
  exact continuous_const.max (continuous_const.min continuous_id)

/-- Positive homogeneity `saturate (c * lam) (c * t) = c * saturate lam t` for `0 ≤ c`. -/
theorem saturate_smul {c : ℝ} (hc : 0 ≤ c) (lam t : ℝ) :
    saturate (c * lam) (c * t) = c * saturate lam t := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · rw [saturate_def, saturate_def]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      rw [abs_mul, abs_of_pos hcpos, mul_le_mul_iff_right₀ hcpos] at h1
      exact h2 h1
    · exfalso
      rw [abs_mul, abs_of_pos hcpos, mul_le_mul_iff_right₀ hcpos] at h1
      exact h1 h2
    · rcases lt_trichotomy t 0 with ht | rfl | ht
      · have hct : c * t < 0 := mul_neg_of_pos_of_neg hcpos ht
        rw [Real.sign_of_neg ht, Real.sign_of_neg hct]
        ring
      · simp
      · have hct : 0 < c * t := mul_pos hcpos ht
        rw [Real.sign_of_pos ht, Real.sign_of_pos hct]
        ring

/-- Strict interior injectivity: if `|s| < lam`, then `saturate lam s = saturate lam t` holds
if and only if `s = t`. -/
theorem saturate_eq_iff_of_lt {lam s t : ℝ} (hs : |s| < lam) :
    saturate lam s = saturate lam t ↔ s = t := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [saturate_of_abs_le hs.le, saturate_def] at heq
  split_ifs at heq with ht
  · exact heq
  · push Not at ht
    have hlam : 0 < lam := (abs_nonneg s).trans_lt hs
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp only [abs_zero] at ht
      linarith
    have habs : |Real.sign t * lam| = lam := by
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · simp [Real.sign_of_neg hneg, abs_of_pos hlam]
      · simp [Real.sign_of_pos hpos, abs_of_pos hlam]
    linarith [heq ▸ hs]

/-- Upper saturation characterization `saturate lam t = lam ↔ lam ≤ t` for `0 < lam`. -/
theorem saturate_eq_lam_iff {lam t : ℝ} (hlam : 0 < lam) :
    saturate lam t = lam ↔ lam ≤ t := by
  refine ⟨fun heq ↦ ?_, saturate_of_ge hlam.le⟩
  by_contra hlt
  push Not at hlt
  rcases le_or_gt (-lam) t with hneg | hneg
  · have habs : |t| ≤ lam := abs_le.mpr ⟨hneg, hlt.le⟩
    rw [saturate_of_abs_le habs] at heq
    linarith
  · rw [saturate_of_le_neg hlam.le hneg.le] at heq
    linarith

/-- Lower saturation characterization `saturate lam t = -lam ↔ t ≤ -lam` for `0 < lam`. -/
theorem saturate_eq_neg_lam_iff {lam t : ℝ} (hlam : 0 < lam) :
    saturate lam t = -lam ↔ t ≤ -lam := by
  refine ⟨fun heq ↦ ?_, saturate_of_le_neg hlam.le⟩
  have hneg : saturate lam (-t) = lam := by rw [saturate_neg, heq, neg_neg]
  linarith [(saturate_eq_lam_iff hlam).mp hneg]

/-! ### Coordinatewise saturation on `ℓ₂(J)` -/

private theorem memℓp_saturate_max {J : Type*} (lam : ℝ) (a : lp (fun _ : J ↦ ℝ) 2) :
    Memℓp (fun j ↦ saturate (max lam 0) (a j)) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun j ↦ ‖(a : J → ℝ) j‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using a.prop.summable (by rw [h2]; positivity)
  refine memℓp_gen ?_
  rw [h2]
  simp_rw [Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_) hsum
  have habs := abs_saturate_le_self (le_max_right lam 0) (a j)
  simpa [Real.norm_eq_abs, sq_abs] using sq_le_sq.mpr (by simpa using habs)

/-- Coordinatewise `ℓ₂(J)` saturation operator `Φ_λ`, acting as `j ↦ saturate (max lam 0) (a j)`
so it maps into `ℓ₂(J)` for all `lam : ℝ` and equals `saturate lam (a j)` on `0 ≤ lam`. -/
noncomputable def saturateLp {J : Type*} (lam : ℝ) (a : lp (fun _ : J ↦ ℝ) 2) :
    lp (fun _ : J ↦ ℝ) 2 :=
  ⟨fun j ↦ saturate (max lam 0) (a j), memℓp_saturate_max lam a⟩

/-- Definitional unfolding of `saturateLp`. -/
theorem saturateLp_def {J : Type*} (lam : ℝ) (a : lp (fun _ : J ↦ ℝ) 2) :
    (saturateLp lam a : J → ℝ) = fun j ↦ saturate (max lam 0) (a j) := by rfl

@[simp, grind =]
theorem saturateLp_apply {J : Type*} {lam : ℝ} (hlam : 0 ≤ lam) (a : lp (fun _ : J ↦ ℝ) 2)
    (j : J) : (saturateLp lam a : J → ℝ) j = saturate lam (a j) := by
  rw [saturateLp_def, max_eq_left hlam]

@[simp, grind =]
theorem saturateLp_zero_right {J : Type*} (lam : ℝ) :
    saturateLp lam (0 : lp (fun _ : J ↦ ℝ) 2) = 0 := by
  ext j
  simp [saturateLp_def]

/-- Squared `ℓ₂(J)` norm expansion of `saturateLp lam a - saturateLp lam b` for `0 ≤ lam`. -/
theorem norm_saturateLp_sub_sq_eq_tsum {J : Type*} {lam : ℝ} (hlam : 0 ≤ lam)
    (a b : lp (fun _ : J ↦ ℝ) 2) :
    ‖saturateLp lam a - saturateLp lam b‖ ^ 2 =
      ∑' j, |saturate lam (a j) - saturate lam (b j)| ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity)
    (saturateLp lam a - saturateLp lam b)
  rw [h2] at h
  simpa [Real.rpow_two, saturateLp_apply hlam, Real.norm_eq_abs] using h

/-- Summability of squared coordinate differences after `saturate lam` on `ℓ₂(J)`. -/
theorem summable_saturate_sub_sq {J : Type*} {lam : ℝ} (hlam : 0 ≤ lam)
    (a b : lp (fun _ : J ↦ ℝ) 2) :
    Summable (fun j ↦ |saturate lam (a j) - saturate lam (b j)| ^ 2) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := (saturateLp lam a - saturateLp lam b).prop.summable (by rw [h2]; positivity)
  rw [h2] at h
  simpa [Real.rpow_two, saturateLp_apply hlam, Real.norm_eq_abs] using h

/-- Non-expansiveness (`1`-Lipschitz property) of `saturateLp lam` on `ℓ₂(J)`. -/
theorem norm_saturateLp_sub_le {J : Type*} (lam : ℝ) (a b : lp (fun _ : J ↦ ℝ) 2) :
    ‖saturateLp lam a - saturateLp lam b‖ ≤ ‖a - b‖ := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun j ↦ ‖(a - b : lp (fun _ : J ↦ ℝ) 2) j‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (a - b).prop.summable (by rw [h2]; positivity)
  have hnorm_ab : ∑' j, ‖(a - b : lp (fun _ : J ↦ ℝ) 2) j‖ ^ 2 = ‖a - b‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (a - b)
    rw [h2] at h
    simpa [Real.rpow_two] using h.symm
  refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg _) ?_
  rw [h2]
  simp_rw [Real.rpow_two]
  refine (Summable.tsum_le_tsum (fun j ↦ ?_) ?_ hsum).trans_eq hnorm_ab
  · have hlip := abs_saturate_sub_saturate_le (le_max_right lam 0) (a j) (b j)
    have hsub : ‖(saturateLp lam a - saturateLp lam b : lp (fun _ : J ↦ ℝ) 2) j‖ =
        |saturate (max lam 0) (a j) - saturate (max lam 0) (b j)| := by
      rw [lp.coeFn_sub, Pi.sub_apply, saturateLp_def, saturateLp_def, Real.norm_eq_abs]
    have hab : ‖(a - b : lp (fun _ : J ↦ ℝ) 2) j‖ = |a j - b j| := by
      rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
    rw [hsub, hab]
    nlinarith [abs_nonneg (saturate (max lam 0) (a j) - saturate (max lam 0) (b j)),
      abs_nonneg (a j - b j)]
  · have hs := (saturateLp lam a - saturateLp lam b).prop.summable (by rw [h2]; positivity)
    rw [h2] at hs
    simpa [Real.rpow_two] using hs

/-- Continuity of `saturateLp lam` on `ℓ₂(J)`. -/
theorem continuous_saturateLp {J : Type*} (lam : ℝ) :
    Continuous (saturateLp (J := J) lam) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ ?_).continuous
  simpa [dist_eq_norm] using norm_saturateLp_sub_le lam a b

/-! ### Real Hilbert-space frames and unsaturated coordinate sets -/

section HilbertSpace

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An indexed family `x : J → H` in a real inner product space is a frame if it admits positive
lower and upper Hilbert frame bounds `0 < A ≤ B`. -/
def IsFrame (x : J → H) : Prop :=
  ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ x A B

/-- Definitional unfolding of `IsFrame`. -/
theorem isFrame_def (x : J → H) :
    IsFrame x = (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ x A B) := by rfl

@[simp, grind =]
theorem isFrame_iff {x : J → H} :
    IsFrame x ↔ ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ x A B := by rfl

/-- Every frame is a Bessel family for some upper bound `B`. -/
theorem IsFrame.exists_isBesselFamily {x : J → H} (hx : IsFrame x) :
    ∃ B : ℝ, InnerProductSpace.IsBesselFamily ℝ x B := by
  rw [isFrame_iff] at hx
  rcases hx with ⟨A, B, hAB⟩
  exact ⟨B, hAB.isBesselFamily⟩

/-- Totality of a frame: a vector orthogonal to all frame elements is zero. -/
theorem IsFrame.eq_zero_of_forall_inner_eq_zero {x : J → H} (hx : IsFrame x) {u : H}
    (hu : ∀ j, ⟪u, x j⟫_ℝ = 0) : u = 0 := by
  rw [isFrame_iff] at hx
  rcases hx with ⟨A, B, hAB⟩
  exact hAB.eq_zero_of_forall_inner_eq_zero fun j ↦ by rw [real_inner_comm, hu j]

/-- On a finite index set, `IsFrame` coincides with `FiniteFrame.IsFrame ℝ`. -/
theorem isFrame_iff_finiteFrame [Fintype J] {x : J → H} :
    IsFrame x ↔ FiniteFrame.IsFrame ℝ x := by
  rw [isFrame_iff, FiniteFrame.isFrame_iff]
  simp_rw [FiniteFrame.hasBounds_iff_isHilbertFrame]

/-- Restricting a `B`-Bessel family to any subset `S : Set J` yields a `B`-Bessel family. -/
theorem isBesselFamily_subtype {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (S : Set J) :
    InnerProductSpace.IsBesselFamily ℝ (fun j : S ↦ x j) B := by
  refine InnerProductSpace.isBesselFamily_iff.mpr ⟨hv.nonneg, fun u ↦ ?_⟩
  have hsum := hv.summable u
  have hbound : ∀ s : Finset S, ∑ j ∈ s, ‖⟪x j, u⟫_ℝ‖ ^ 2 ≤ ∑' j : J, ‖⟪x j, u⟫_ℝ‖ ^ 2 :=
    fun s ↦ by
      let emb : S ↪ J := ⟨Subtype.val, Subtype.val_injective⟩
      have heq : ∑ j ∈ s, ‖⟪x j, u⟫_ℝ‖ ^ 2 = ∑ j ∈ s.map emb, ‖⟪x j, u⟫_ℝ‖ ^ 2 := by
        simp [emb]
      rw [heq]
      exact hsum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have hsumS : Summable (fun j : S ↦ ‖⟪x j, u⟫_ℝ‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hbound
  exact ⟨hsumS, (hsumS.tsum_le_of_sum_le hbound).trans (hv.tsum_le u)⟩

/-- Superset monotonicity for sub-frames of a Bessel family: if `(x_j)_{j ∈ S}` is a frame and
`S ⊆ T`, then `(x_j)_{j ∈ T}` is a frame. -/
theorem IsFrame.mono_set {x : J → H} {B : ℝ} (hv : InnerProductSpace.IsBesselFamily ℝ x B)
    {S T : Set J} (hST : S ⊆ T) (hS : IsFrame (fun j : S ↦ x j)) :
    IsFrame (fun j : T ↦ x j) := by
  rw [isFrame_iff] at hS ⊢
  rcases hS with ⟨A, B₀, hAB₀⟩
  obtain ⟨hA, _, hS_bounds⟩ := InnerProductSpace.isHilbertFrame_iff.mp hAB₀
  have hvT := isBesselFamily_subtype hv T
  refine ⟨A, max A B, InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA, le_max_left A B, fun u ↦ ?_⟩⟩
  have hsumT := hvT.summable u
  have hleST : (∑' j : S, ‖⟪x j, u⟫_ℝ‖ ^ 2) ≤ ∑' j : T, ‖⟪x j, u⟫_ℝ‖ ^ 2 := by
    refine (hS_bounds u).1.tsum_le_of_sum_le fun s ↦ ?_
    let emb : S ↪ T := ⟨Set.inclusion hST, Set.inclusion_injective hST⟩
    have heq : ∑ j ∈ s, ‖⟪x j, u⟫_ℝ‖ ^ 2 = ∑ j ∈ s.map emb, ‖⟪x j, u⟫_ℝ‖ ^ 2 := by
      simp [emb]
    rw [heq]
    exact hsumT.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  exact ⟨hsumT, (hS_bounds u).2.1.trans hleST,
    (hvT.tsum_le u).trans (mul_le_mul_of_nonneg_right (le_max_right A B) (sq_nonneg ‖u‖))⟩

/-- In finite dimension, a subset `(x_j)_{j ∈ S}` of a Bessel family is a frame of `H` if and
only if `x '' S` spans `H`. -/
theorem isFrame_subtype_iff_span_eq_top [FiniteDimensional ℝ H] {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {S : Set J} :
    IsFrame (fun j : S ↦ x j) ↔ Submodule.span ℝ (x '' S) = ⊤ := by
  classical
  refine ⟨fun hS ↦ ?_, fun hspan ↦ ?_⟩
  · by_contra hne
    set K : Submodule ℝ H := Submodule.span ℝ (x '' S)
    have hK_orth : Kᗮ ≠ ⊥ := fun hbot ↦ hne (Submodule.orthogonal_eq_bot_iff.mp hbot)
    obtain ⟨u, huK, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_orth
    refine hu0 (hS.eq_zero_of_forall_inner_eq_zero fun j ↦ ?_)
    exact (Submodule.mem_orthogonal' K u).mp huK (x j) (Submodule.subset_span ⟨j.1, j.2, rfl⟩)
  · obtain ⟨G, hG⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℝ H).FG)
    have hmem : ∀ g : G, g.1 ∈ Submodule.span ℝ (x '' S) := fun g ↦ by
      rw [hspan]; trivial
    choose c hc_supp hc_sum using fun g : G ↦ Submodule.mem_span_set.mp (hmem g)
    let F₀ : Finset H := Finset.univ.biUnion fun g : G ↦ (c g).support
    have hF₀sub : (F₀ : Set H) ⊆ x '' S := by
      intro w hw
      simp only [F₀, Finset.coe_biUnion, Finset.coe_univ, Set.mem_iUnion, Set.mem_univ] at hw
      rcases hw with ⟨g, _, hg⟩
      exact hc_supp g hg
    have hF₀span : Submodule.span ℝ (F₀ : Set H) = ⊤ := by
      rw [eq_top_iff, ← hG, Submodule.span_le]
      intro g hg
      have hg_eq : g = (c ⟨g, hg⟩).sum fun mi r ↦ r • mi := (hc_sum ⟨g, hg⟩).symm
      rw [hg_eq, Finsupp.sum]
      refine Submodule.sum_mem _ fun w hw ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_biUnion.mpr ⟨⟨g, hg⟩, Finset.mem_univ _, hw⟩
    choose idx hidxS hidx_eq using fun v : F₀ ↦ hF₀sub v.2
    let T : Set J := Set.range idx
    have hTS : T ⊆ S := by rintro _ ⟨v, rfl⟩; exact hidxS v
    have hTspan : Submodule.span ℝ (Set.range fun j : T ↦ x j) = ⊤ := by
      have himg : (Set.range fun j : T ↦ x j) = (F₀ : Set H) := by
        ext w
        simp only [Set.mem_range, Subtype.exists]
        refine ⟨fun ⟨j, ⟨v, hv_eq⟩, hw⟩ ↦ ?_,
          fun hw ↦ ⟨idx ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, hidx_eq _⟩⟩
        rw [← hw, ← hv_eq, hidx_eq]
        exact v.2
      rw [himg, hF₀span]
    have _ : Finite T := Set.finite_range idx
    let _ : Fintype T := Fintype.ofFinite T
    have hTframe : IsFrame (fun j : T ↦ x j) :=
      isFrame_iff_finiteFrame.mpr (FiniteFrame.isFrame_iff_span_range_eq_top.mpr hTspan)
    exact hTframe.mono_set hv hTS

/-- The set `J_λ(u) = {j ∈ J | |⟪u, x j⟫_ℝ| ≤ lam}` of unsaturated frame coordinates at `u`. -/
def unsatSet (x : J → H) (lam : ℝ) (u : H) : Set J :=
  {j : J | |⟪u, x j⟫_ℝ| ≤ lam}

/-- Definitional unfolding of `unsatSet`. -/
theorem unsatSet_def (x : J → H) (lam : ℝ) (u : H) :
    unsatSet x lam u = {j : J | |⟪u, x j⟫_ℝ| ≤ lam} := by rfl

@[simp, grind =]
theorem mem_unsatSet_iff {x : J → H} {lam : ℝ} {u : H} {j : J} :
    j ∈ unsatSet x lam u ↔ |⟪u, x j⟫_ℝ| ≤ lam := by rfl

/-- The set `J_λ^♯(u) = {j ∈ J | |⟪u, x j⟫_ℝ| < lam}` of strictly unsaturated frame coordinates
at `u`. -/
def strictUnsatSet (x : J → H) (lam : ℝ) (u : H) : Set J :=
  {j : J | |⟪u, x j⟫_ℝ| < lam}

/-- Definitional unfolding of `strictUnsatSet`. -/
theorem strictUnsatSet_def (x : J → H) (lam : ℝ) (u : H) :
    strictUnsatSet x lam u = {j : J | |⟪u, x j⟫_ℝ| < lam} := by rfl

@[simp, grind =]
theorem mem_strictUnsatSet_iff {x : J → H} {lam : ℝ} {u : H} {j : J} :
    j ∈ strictUnsatSet x lam u ↔ |⟪u, x j⟫_ℝ| < lam := by rfl

/-- Inclusion `strictUnsatSet x lam u ⊆ unsatSet x lam u`. -/
theorem strictUnsatSet_subset_unsatSet (x : J → H) (lam : ℝ) (u : H) :
    strictUnsatSet x lam u ⊆ unsatSet x lam u := by
  intro j hj
  exact (mem_strictUnsatSet_iff.mp hj).le

/-- Monotonicity of `unsatSet` in the threshold `lam`. -/
theorem unsatSet_mono {x : J → H} {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) (u : H) :
    unsatSet x lam₁ u ⊆ unsatSet x lam₂ u := by
  intro j hj
  exact (mem_unsatSet_iff.mp hj).trans h

/-- Monotonicity of `strictUnsatSet` in the threshold `lam`. -/
theorem strictUnsatSet_mono {x : J → H} {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) (u : H) :
    strictUnsatSet x lam₁ u ⊆ strictUnsatSet x lam₂ u := by
  intro j hj
  exact (mem_strictUnsatSet_iff.mp hj).trans_le h

/-- Strict threshold increase maps `unsatSet` into `strictUnsatSet`. -/
theorem unsatSet_subset_strictUnsatSet_of_lt {x : J → H} {lam₁ lam₂ : ℝ} (h : lam₁ < lam₂)
    (u : H) : unsatSet x lam₁ u ⊆ strictUnsatSet x lam₂ u := by
  intro j hj
  exact (mem_unsatSet_iff.mp hj).trans_lt h

/-- Simultaneous positive scaling invariance of `unsatSet`. -/
theorem unsatSet_smul {x : J → H} {c : ℝ} (hc : 0 < c) (lam : ℝ) (u : H) :
    unsatSet x (c * lam) (c • u) = unsatSet x lam u := by
  ext j
  simp [inner_smul_left, abs_mul, abs_of_pos hc, mul_le_mul_iff_right₀ hc]

/-- Simultaneous positive scaling invariance of `strictUnsatSet`. -/
theorem strictUnsatSet_smul {x : J → H} {c : ℝ} (hc : 0 < c) (lam : ℝ) (u : H) :
    strictUnsatSet x (c * lam) (c • u) = strictUnsatSet x lam u := by
  ext j
  simp [inner_smul_left, abs_mul, abs_of_pos hc, mul_lt_mul_iff_right₀ hc]

@[simp, grind =]
theorem unsatSet_neg (x : J → H) (lam : ℝ) (u : H) :
    unsatSet x lam (-u) = unsatSet x lam u := by
  ext j
  simp

@[simp, grind =]
theorem strictUnsatSet_neg (x : J → H) (lam : ℝ) (u : H) :
    strictUnsatSet x lam (-u) = strictUnsatSet x lam u := by
  ext j
  simp

/-- For any Bessel family and `0 < lam`, the set `(unsatSet x lam u)ᶜ` of saturated coordinates
is finite. -/
theorem finite_compl_unsatSet {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {lam : ℝ} (hlam : 0 < lam) (u : H) :
    (unsatSet x lam u)ᶜ.Finite := by
  have htend : Tendsto (fun j ↦ ‖⟪x j, u⟫_ℝ‖ ^ 2) cofinite (nhds 0) :=
    (hv.summable u).tendsto_cofinite_zero
  have hfin : {j : J | lam ^ 2 ≤ ‖⟪x j, u⟫_ℝ‖ ^ 2}.Finite := by
    have hmem : Metric.ball (0 : ℝ) (lam ^ 2) ∈ nhds (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (sq_pos_of_pos hlam)
    refine (Filter.mem_cofinite.mp (htend hmem)).subset fun j hj ↦ ?_
    intro hball
    have hj' : lam ^ 2 ≤ ‖⟪x j, u⟫_ℝ‖ ^ 2 := hj
    have hball' : ‖‖⟪x j, u⟫_ℝ‖ ^ 2‖ < lam ^ 2 := by
      simpa [Metric.mem_ball, dist_zero_right] using hball
    rw [Real.norm_of_nonneg (sq_nonneg _)] at hball'
    linarith
  refine hfin.subset fun j hj ↦ ?_
  simp only [Set.mem_compl_iff, mem_unsatSet_iff, not_le] at hj
  change lam ^ 2 ≤ ‖⟪x j, u⟫_ℝ‖ ^ 2
  rw [Real.norm_eq_abs, real_inner_comm]
  nlinarith [abs_nonneg ⟪u, x j⟫_ℝ]

/-! ### Saturated measurement map, saturation recovery, and stability -/

/-- The saturated frame-coefficient map `u ↦ Φ_λ(Θ u)` into `ℓ₂(J)`, returning `0` if the raw
frame coefficients fail to lie in `ℓ₂(J)`. -/
noncomputable def saturatedMeasurement (x : J → H) (lam : ℝ) (u : H) :
    lp (fun _ : J ↦ ℝ) 2 :=
  @dite _ (Memℓp (fun j ↦ ⟪u, x j⟫_ℝ) 2) (Classical.propDecidable _)
    (fun h ↦ saturateLp lam ⟨fun j ↦ ⟪u, x j⟫_ℝ, h⟩) (fun _ ↦ 0)

/-- Definitional unfolding of `saturatedMeasurement`. -/
theorem saturatedMeasurement_def (x : J → H) (lam : ℝ) (u : H) :
    saturatedMeasurement x lam u =
      @dite _ (Memℓp (fun j ↦ ⟪u, x j⟫_ℝ) 2) (Classical.propDecidable _)
        (fun h ↦ saturateLp lam ⟨fun j ↦ ⟪u, x j⟫_ℝ, h⟩) (fun _ ↦ 0) := by rfl

/-- Evaluation of `saturatedMeasurement` when `(⟪u, x j⟫_ℝ)_{j ∈ J}` lies in `ℓ₂(J)`. -/
theorem saturatedMeasurement_eq_of_memℓp {x : J → H} {lam : ℝ} {u : H}
    (h : Memℓp (fun j ↦ ⟪u, x j⟫_ℝ) 2) :
    saturatedMeasurement x lam u = saturateLp lam ⟨fun j ↦ ⟪u, x j⟫_ℝ, h⟩ := by
  rw [saturatedMeasurement_def]
  split_ifs
  rfl

/-- For a Bessel family, `saturatedMeasurement x lam u` agrees with composing `saturateLp lam`
and the bounded analysis operator `hv.analysisCLM`. -/
theorem saturatedMeasurement_eq_saturateLp_analysisCLM {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (lam : ℝ) (u : H) :
    saturatedMeasurement x lam u = saturateLp lam (hv.analysisCLM u) := by
  have hmem : Memℓp (fun j ↦ ⟪u, x j⟫_ℝ) 2 := by
    simpa [real_inner_comm] using hv.memℓp u
  rw [saturatedMeasurement_eq_of_memℓp hmem]
  congr 1
  ext j
  change ⟪u, x j⟫_ℝ = (hv.analysisCLM u : J → ℝ) j
  rw [hv.analysisCLM_apply, real_inner_comm]

/-- Coordinate evaluation of `saturatedMeasurement` for a Bessel family when `0 ≤ lam`. -/
@[simp]
theorem saturatedMeasurement_apply {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {lam : ℝ} (hlam : 0 ≤ lam) (u : H) (j : J) :
    (saturatedMeasurement x lam u : J → ℝ) j = saturate lam ⟪u, x j⟫_ℝ := by
  rw [saturatedMeasurement_eq_saturateLp_analysisCLM hv, saturateLp_apply hlam,
    hv.analysisCLM_apply, real_inner_comm]

@[simp, grind =]
theorem saturatedMeasurement_apply_finite [Finite J] (x : J → H) {lam : ℝ} (hlam : 0 ≤ lam)
    (u : H) (j : J) : (saturatedMeasurement x lam u : J → ℝ) j = saturate lam ⟪u, x j⟫_ℝ := by
  have hmem : Memℓp (fun k ↦ ⟪u, x k⟫_ℝ) 2 := by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    exact memℓp_gen (by rw [h2]; exact Summable.of_finite)
  rw [saturatedMeasurement_eq_of_memℓp hmem, saturateLp_apply hlam]

/-- Continuity of `saturatedMeasurement x lam` for a Bessel family. -/
theorem continuous_saturatedMeasurement {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) (lam : ℝ) :
    Continuous (saturatedMeasurement x lam) := by
  have heq : saturatedMeasurement x lam = fun u ↦ saturateLp lam (hv.analysisCLM u) :=
    funext (saturatedMeasurement_eq_saturateLp_analysisCLM hv lam)
  rw [heq]
  exact (continuous_saturateLp lam).comp hv.analysisCLM.continuous

/-- Squared `ℓ₂(J)` distance between saturated measurements for a Bessel family when `0 ≤ lam`. -/
theorem norm_saturatedMeasurement_sub_sq_eq_tsum {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {lam : ℝ} (hlam : 0 ≤ lam) (u v : H) :
    ‖saturatedMeasurement x lam u - saturatedMeasurement x lam v‖ ^ 2 =
      ∑' j, |saturate lam ⟪u, x j⟫_ℝ - saturate lam ⟪v, x j⟫_ℝ| ^ 2 := by
  rw [saturatedMeasurement_eq_saturateLp_analysisCLM hv,
    saturatedMeasurement_eq_saturateLp_analysisCLM hv, norm_saturateLp_sub_sq_eq_tsum hlam]
  simp_rw [hv.analysisCLM_apply, real_inner_comm]

/-- Finite-sum squared `ℓ₂(J)` distance between saturated measurements when `0 ≤ lam`. -/
theorem norm_saturatedMeasurement_sub_sq_eq_sum [Fintype J] (x : J → H) {lam : ℝ}
    (hlam : 0 ≤ lam) (u v : H) :
    ‖saturatedMeasurement x lam u - saturatedMeasurement x lam v‖ ^ 2 =
      ∑ j, |saturate lam ⟪u, x j⟫_ℝ - saturate lam ⟪v, x j⟫_ℝ| ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity)
    (saturatedMeasurement x lam u - saturatedMeasurement x lam v)
  rw [h2] at h
  simpa [Real.rpow_two, tsum_fintype, saturatedMeasurement_apply_finite x hlam,
    Real.norm_eq_abs] using h

/-- A family `x : J → H` does `lam`-saturation recovery on `X ⊆ H` if the saturated measurement
map `u ↦ Φ_λ(Θ u)` is injective on `X`. -/
def DoesSaturationRecovery (x : J → H) (lam : ℝ) (X : Set H) : Prop :=
  Set.InjOn (saturatedMeasurement x lam) X

/-- Definitional unfolding of `DoesSaturationRecovery`. -/
theorem doesSaturationRecovery_def (x : J → H) (lam : ℝ) (X : Set H) :
    DoesSaturationRecovery x lam X = Set.InjOn (saturatedMeasurement x lam) X := by rfl

@[simp, grind =]
theorem doesSaturationRecovery_iff {x : J → H} {lam : ℝ} {X : Set H} :
    DoesSaturationRecovery x lam X ↔ Set.InjOn (saturatedMeasurement x lam) X := by rfl

/-- Subset monotonicity of `DoesSaturationRecovery`. -/
theorem DoesSaturationRecovery.mono {x : J → H} {lam : ℝ} {X Y : Set H}
    (h : DoesSaturationRecovery x lam Y) (hXY : X ⊆ Y) :
    DoesSaturationRecovery x lam X := by
  rw [doesSaturationRecovery_iff] at h ⊢
  exact h.mono hXY

/-- Coordinatewise characterization of `DoesSaturationRecovery` for a Bessel family when
`0 ≤ lam`. -/
theorem doesSaturationRecovery_iff_forall {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {lam : ℝ} (hlam : 0 ≤ lam) {X : Set H} :
    DoesSaturationRecovery x lam X ↔
      ∀ ⦃u⦄, u ∈ X → ∀ ⦃v⦄, v ∈ X →
        (∀ j : J, saturate lam ⟪u, x j⟫_ℝ = saturate lam ⟪v, x j⟫_ℝ) → u = v := by
  rw [doesSaturationRecovery_iff]
  refine ⟨fun hinj u hu v hv_mem hcoord ↦ hinj hu hv_mem ?_,
    fun h u hu v hv_mem heq ↦ h hu hv_mem fun j ↦ ?_⟩
  · ext j
    simpa [saturatedMeasurement_apply hv hlam] using hcoord j
  · have hj := congr_arg (fun f : lp (fun _ : J ↦ ℝ) 2 ↦ (f : J → ℝ) j) heq
    simpa [saturatedMeasurement_apply hv hlam] using hj

/-- Coordinatewise characterization of `DoesSaturationRecovery` on a finite index set. -/
theorem doesSaturationRecovery_iff_forall_finite [Finite J] {x : J → H} {lam : ℝ}
    (hlam : 0 ≤ lam) {X : Set H} :
    DoesSaturationRecovery x lam X ↔
      ∀ ⦃u⦄, u ∈ X → ∀ ⦃v⦄, v ∈ X →
        (∀ j : J, saturate lam ⟪u, x j⟫_ℝ = saturate lam ⟪v, x j⟫_ℝ) → u = v := by
  rw [doesSaturationRecovery_iff]
  refine ⟨fun hinj u hu v hv_mem hcoord ↦ hinj hu hv_mem ?_,
    fun h u hu v hv_mem heq ↦ h hu hv_mem fun j ↦ ?_⟩
  · ext j
    simpa [saturatedMeasurement_apply_finite x hlam] using hcoord j
  · have hj := congr_arg (fun f : lp (fun _ : J ↦ ℝ) 2 ↦ (f : J → ℝ) j) heq
    simpa [saturatedMeasurement_apply_finite x hlam] using hj

/-- Nonnegative scalar multiple of the closed unit ball equals the closed ball of radius `α`. -/
theorem smul_closedBall_zero_one {α : ℝ} (hα : 0 ≤ α) :
    α • Metric.closedBall (0 : H) 1 = Metric.closedBall (0 : H) α := by
  rcases hα.eq_or_lt with rfl | hpos
  · ext u
    simp [Set.zero_smul_set (Metric.nonempty_closedBall.mpr zero_le_one)]
  · ext u
    simp only [Set.mem_smul_set, Metric.mem_closedBall, dist_zero_right]
    refine ⟨?_, fun hu ↦ ⟨α⁻¹ • u, ?_, smul_inv_smul₀ hpos.ne' u⟩⟩
    · rintro ⟨w, hw, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hpos.le]
      exact mul_le_of_le_one_right hpos.le hw
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact (inv_mul_le_iff₀ hpos).mpr (by simpa using hu)

/-- Simultaneous scaling invariance of `DoesSaturationRecovery` on arbitrary sets `X ⊆ H`. -/
theorem doesSaturationRecovery_smul_set_iff {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {c lam : ℝ} (hc : 0 < c) (hlam : 0 ≤ lam)
    (X : Set H) :
    DoesSaturationRecovery x (c * lam) (c • X) ↔ DoesSaturationRecovery x lam X := by
  rw [doesSaturationRecovery_iff_forall hv (mul_nonneg hc.le hlam),
    doesSaturationRecovery_iff_forall hv hlam]
  refine ⟨fun h u hu v hv_mem hcoord ↦ ?_, fun h u hu v hv_mem hcoord ↦ ?_⟩
  · have hcu : c • u ∈ c • X := Set.smul_mem_smul_set hu
    have hcv : c • v ∈ c • X := Set.smul_mem_smul_set hv_mem
    have heq : c • u = c • v := h hcu hcv fun j ↦ by
      simp only [inner_smul_left, RCLike.conj_to_real, saturate_smul hc.le, hcoord j]
    exact smul_right_injective H hc.ne' heq
  · rcases hu with ⟨u₀, hu₀, rfl⟩
    rcases hv_mem with ⟨v₀, hv₀, rfl⟩
    congr 1
    refine h hu₀ hv₀ fun j ↦ ?_
    have hj := hcoord j
    simp only [inner_smul_left, RCLike.conj_to_real, saturate_smul hc.le] at hj
    exact mul_left_cancel₀ hc.ne' hj

/-- Simultaneous scaling equivalence on dilated closed unit balls `(c * α) • B_H` vs `α • B_H`. -/
theorem doesSaturationRecovery_smul_closedBall_iff {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {c lam : ℝ} (hc : 0 < c) (hlam : 0 ≤ lam)
    (α : ℝ) :
    DoesSaturationRecovery x (c * lam) ((c * α) • Metric.closedBall (0 : H) 1) ↔
      DoesSaturationRecovery x lam (α • Metric.closedBall (0 : H) 1) := by
  rw [← smul_smul]
  exact doesSaturationRecovery_smul_set_iff hv hc hlam _

/-- Reduction of `lam`-saturation recovery on `closedBall 0 α` to `(lam / α)`-saturation recovery
on `closedBall 0 1` for `0 < α`. -/
theorem doesSaturationRecovery_closedBall_iff_unit {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α) :
    DoesSaturationRecovery x lam (Metric.closedBall (0 : H) α) ↔
      DoesSaturationRecovery x (lam / α) (Metric.closedBall (0 : H) 1) := by
  have h1 := doesSaturationRecovery_smul_closedBall_iff hv hα (div_nonneg hlam hα.le) 1
  rw [mul_div_cancel₀ lam hα.ne', mul_one, one_smul, smul_closedBall_zero_one hα.le] at h1
  exact h1

/-- A family `x : J → H` does `C`-stable `lam`-saturation recovery on `X ⊆ H` if `0 < C` and
`‖u - v‖ ≤ C * ‖Φ_λ(Θ u) - Φ_λ(Θ v)‖` for all `u, v ∈ X`. -/
def DoesStableSaturationRecovery (x : J → H) (C lam : ℝ) (X : Set H) : Prop :=
  0 < C ∧ ∀ u ∈ X, ∀ v ∈ X,
    ‖u - v‖ ≤ C * ‖saturatedMeasurement x lam u - saturatedMeasurement x lam v‖

/-- Definitional unfolding of `DoesStableSaturationRecovery`. -/
theorem doesStableSaturationRecovery_def (x : J → H) (C lam : ℝ) (X : Set H) :
    DoesStableSaturationRecovery x C lam X =
      (0 < C ∧ ∀ u ∈ X, ∀ v ∈ X,
        ‖u - v‖ ≤ C * ‖saturatedMeasurement x lam u - saturatedMeasurement x lam v‖) := by rfl

@[simp, grind =]
theorem doesStableSaturationRecovery_iff {x : J → H} {C lam : ℝ} {X : Set H} :
    DoesStableSaturationRecovery x C lam X ↔
      0 < C ∧ ∀ u ∈ X, ∀ v ∈ X,
        ‖u - v‖ ≤ C * ‖saturatedMeasurement x lam u - saturatedMeasurement x lam v‖ := by rfl

/-- Strict positivity of the stability constant `C`. -/
theorem DoesStableSaturationRecovery.pos {x : J → H} {C lam : ℝ} {X : Set H}
    (h : DoesStableSaturationRecovery x C lam X) : 0 < C :=
  (doesStableSaturationRecovery_iff.mp h).1

/-- Lipschitz recovery estimate `‖u - v‖ ≤ C * ‖saturatedMeasurement x lam u - ...‖`. -/
theorem DoesStableSaturationRecovery.norm_sub_le {x : J → H} {C lam : ℝ} {X : Set H}
    (h : DoesStableSaturationRecovery x C lam X) {u v : H} (hu : u ∈ X) (hv : v ∈ X) :
    ‖u - v‖ ≤ C * ‖saturatedMeasurement x lam u - saturatedMeasurement x lam v‖ :=
  (doesStableSaturationRecovery_iff.mp h).2 u hu v hv

/-- Stable saturation recovery implies saturation recovery (`Set.InjOn`). -/
theorem DoesStableSaturationRecovery.doesSaturationRecovery {x : J → H} {C lam : ℝ} {X : Set H}
    (h : DoesStableSaturationRecovery x C lam X) :
    DoesSaturationRecovery x lam X := by
  rw [doesSaturationRecovery_iff]
  intro u hu v hv heq
  have hle := h.norm_sub_le hu hv
  rw [heq, sub_self, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Subset monotonicity of `DoesStableSaturationRecovery`. -/
theorem DoesStableSaturationRecovery.mono_set {x : J → H} {C lam : ℝ} {X Y : Set H}
    (h : DoesStableSaturationRecovery x C lam X) (hYX : Y ⊆ X) :
    DoesStableSaturationRecovery x C lam Y := by
  rw [doesStableSaturationRecovery_iff] at h ⊢
  exact ⟨h.1, fun u hu v hv ↦ h.2 u (hYX hu) v (hYX hv)⟩

/-- Monotonicity of `DoesStableSaturationRecovery` in the stability constant `C ≤ C'`. -/
theorem DoesStableSaturationRecovery.mono_const {x : J → H} {C C' lam : ℝ} {X : Set H}
    (h : DoesStableSaturationRecovery x C lam X) (hCC' : C ≤ C') :
    DoesStableSaturationRecovery x C' lam X := by
  rw [doesStableSaturationRecovery_iff] at h ⊢
  exact ⟨h.1.trans_le hCC', fun u hu v hv ↦
    (h.2 u hu v hv).trans (mul_le_mul_of_nonneg_right hCC' (norm_nonneg _))⟩

/-- Squared-series characterization of `DoesStableSaturationRecovery` for a Bessel family
when `0 ≤ lam`. -/
theorem doesStableSaturationRecovery_iff_tsum_sq {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {C lam : ℝ} (hlam : 0 ≤ lam) {X : Set H} :
    DoesStableSaturationRecovery x C lam X ↔
      0 < C ∧ ∀ u ∈ X, ∀ v ∈ X,
        ‖u - v‖ ^ 2 ≤
          C ^ 2 * ∑' j, |saturate lam ⟪u, x j⟫_ℝ - saturate lam ⟪v, x j⟫_ℝ| ^ 2 := by
  rw [doesStableSaturationRecovery_iff]
  refine and_congr_right fun hC ↦ forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ ?_
  rw [← norm_saturatedMeasurement_sub_sq_eq_tsum hv hlam, ← mul_pow]
  have hnonneg : 0 ≤ C * ‖saturatedMeasurement x lam u - saturatedMeasurement x lam v‖ :=
    mul_nonneg hC.le (norm_nonneg _)
  refine ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2, fun h ↦ ?_⟩
  nlinarith [norm_nonneg (u - v)]

/-- Squared-series estimate from `DoesStableSaturationRecovery` for a Bessel family. -/
theorem DoesStableSaturationRecovery.norm_sub_sq_le_tsum {x : J → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily ℝ x B) {C lam : ℝ} (hlam : 0 ≤ lam) {X : Set H}
    (h : DoesStableSaturationRecovery x C lam X) {u v : H} (hu : u ∈ X) (hv_mem : v ∈ X) :
    ‖u - v‖ ^ 2 ≤ C ^ 2 * ∑' j, |saturate lam ⟪u, x j⟫_ℝ - saturate lam ⟪v, x j⟫_ℝ| ^ 2 :=
  ((doesStableSaturationRecovery_iff_tsum_sq hv hlam).mp h).2 u hu v hv_mem

/-- Finite-sum squared characterization of `DoesStableSaturationRecovery` when `0 ≤ lam`. -/
theorem doesStableSaturationRecovery_iff_sum_sq [Fintype J] {x : J → H} {C lam : ℝ}
    (hlam : 0 ≤ lam) {X : Set H} :
    DoesStableSaturationRecovery x C lam X ↔
      0 < C ∧ ∀ u ∈ X, ∀ v ∈ X,
        ‖u - v‖ ^ 2 ≤
          C ^ 2 * ∑ j, |saturate lam ⟪u, x j⟫_ℝ - saturate lam ⟪v, x j⟫_ℝ| ^ 2 := by
  rw [doesStableSaturationRecovery_iff]
  refine and_congr_right fun hC ↦ forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ ?_
  rw [← norm_saturatedMeasurement_sub_sq_eq_sum x hlam, ← mul_pow]
  have hnonneg : 0 ≤ C * ‖saturatedMeasurement x lam u - saturatedMeasurement x lam v‖ :=
    mul_nonneg hC.le (norm_nonneg _)
  refine ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2, fun h ↦ ?_⟩
  nlinarith [norm_nonneg (u - v)]

/-- Finite-sum squared estimate from `DoesStableSaturationRecovery` when `0 ≤ lam`. -/
theorem DoesStableSaturationRecovery.norm_sub_sq_le_sum [Fintype J] {x : J → H} {C lam : ℝ}
    (hlam : 0 ≤ lam) {X : Set H} (h : DoesStableSaturationRecovery x C lam X) {u v : H}
    (hu : u ∈ X) (hv : v ∈ X) :
    ‖u - v‖ ^ 2 ≤ C ^ 2 * ∑ j, |saturate lam ⟪u, x j⟫_ℝ - saturate lam ⟪v, x j⟫_ℝ| ^ 2 :=
  ((doesStableSaturationRecovery_iff_sum_sq hlam).mp h).2 u hu v hv

/-! ### Critical saturation level -/

/-- The critical saturation level `λ_c` of `x : J → H`, defined as the infimum of all `lam > 0`
for which `x` does `lam`-saturation recovery on the closed unit ball `Metric.closedBall 0 1`. -/
noncomputable def criticalSaturationLevel (x : J → H) : ℝ :=
  sInf {lam : ℝ | 0 < lam ∧ DoesSaturationRecovery x lam (Metric.closedBall (0 : H) 1)}

/-- Definitional unfolding of `criticalSaturationLevel`. -/
theorem criticalSaturationLevel_def (x : J → H) :
    criticalSaturationLevel x =
      sInf {lam : ℝ | 0 < lam ∧ DoesSaturationRecovery x lam (Metric.closedBall (0 : H) 1)} := by
  rfl

/-- Nonnegativity `0 ≤ criticalSaturationLevel x`. -/
theorem criticalSaturationLevel_nonneg (x : J → H) : 0 ≤ criticalSaturationLevel x :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

end HilbertSpace

end Papers.arxiv_2402_03237
