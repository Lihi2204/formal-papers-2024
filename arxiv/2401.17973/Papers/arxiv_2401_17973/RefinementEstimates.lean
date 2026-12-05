module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17973.CircuitsAndMooreBoxes

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Box Width/Magnitude Estimates and Analytic Helpers for Refinement

Quantitative width and magnitude bounds for adaptive-precision interval operations (addition,
multiplication, positive inversion, complex box operations, matrix-vector products, and centered
unit boxes), together with sequence-halving convergence, equivalence between `realInfNorm` and the
product `‖·‖` norm, and continuity of `TauCeti.jacobiMatrixAt`.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

/-! ### Quantitative width and magnitude estimates on interval operations -/

section BoxEstimates

private lemma realInterval_abs_hi_le_mem {I : RealInterval} {M : ℝ} (hI : I.abs.hi ≤ M) :
    ∀ x, I.mem x → |x| ≤ M := fun _ hx ↦ (RealInterval.abs_le_of_mem hx).trans hI

private lemma realInterval_neg_abs_hi (I : RealInterval) : I.neg.abs.hi = I.abs.hi := by
  rw [RealInterval.abs_hi_eq_max_abs, RealInterval.neg_lo, RealInterval.neg_hi, abs_neg,
    abs_neg, max_comm, ← RealInterval.abs_hi_eq_max_abs]

private lemma realInterval_neg_wid (I : RealInterval) : I.neg.wid = I.wid := by
  rw [RealInterval.wid_def, RealInterval.wid_def, RealInterval.neg_lo, RealInterval.neg_hi]; ring

/-- Width bound for adaptive interval addition at roundoff `u`. -/
theorem wid_boxAdd_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {M : ℝ} (hM : 1 ≤ M) {I J : RealInterval}
    (hI : I.abs.hi ≤ M) (hJ : J.abs.hi ≤ M) :
    (mInt.boxAdd u hu0 hu1 I J).wid ≤ I.wid + J.wid + 2 * M * u := by
  have hb := mInt.boxAdd_bound hu0 hu1 hM
    (realInterval_abs_hi_le_mem hI) (realInterval_abs_hi_le_mem hJ)
  simp only [RealInterval.wid_def]; linarith

/-- Magnitude upper bound for adaptive interval addition at roundoff `u`. -/
theorem abs_hi_boxAdd_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ M : ℝ} (hM : 1 ≤ M) (h1 : M₁ ≤ M) (h2 : M₂ ≤ M)
    {I J : RealInterval} (hI : I.abs.hi ≤ M₁) (hJ : J.abs.hi ≤ M₂) :
    (mInt.boxAdd u hu0 hu1 I J).abs.hi ≤ M₁ + M₂ + M * u := by
  have hb := mInt.boxAdd_bound hu0 hu1 hM
    (realInterval_abs_hi_le_mem (hI.trans h1)) (realInterval_abs_hi_le_mem (hJ.trans h2))
  have hIl := abs_le.mp ((RealInterval.abs_le_of_mem I.mem_lo).trans hI)
  have hIh := abs_le.mp ((RealInterval.abs_le_of_mem I.mem_hi).trans hI)
  have hJl := abs_le.mp ((RealInterval.abs_le_of_mem J.mem_lo).trans hJ)
  have hJh := abs_le.mp ((RealInterval.abs_le_of_mem J.mem_hi).trans hJ)
  have hle := (mInt.boxAdd u hu0 hu1 I J).le; rw [RealInterval.abs_hi_eq_max_abs]
  exact max_le (abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩)
    (abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩)

/-- Width bound for adaptive interval multiplication at roundoff `u`. -/
theorem wid_boxMul_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {I J : RealInterval} (hI : I.abs.hi ≤ M₁) (hJ : J.abs.hi ≤ M₂) :
    (mInt.boxMul u hu0 hu1 I J).wid ≤ M₁ * J.wid + M₂ * I.wid + 2 * max 1 (M₁ * M₂) * u := by
  have hb := mInt.boxMul_bound hu0 hu1 hM₁ hM₂
    (realInterval_abs_hi_le_mem hI) (realInterval_abs_hi_le_mem hJ)
  have hrad : (I.mul J).rad ≤ M₁ * J.rad + M₂ * I.rad :=
    (RealInterval.rad_mul_le_abs I J).trans ((add_le_add
      (mul_le_mul_of_nonneg_right hI J.rad_nonneg)
      (mul_le_mul_of_nonneg_left hJ I.rad_nonneg)).trans_eq (by ring))
  have hex : (I.mul J).wid ≤ M₁ * J.wid + M₂ * I.wid := by
    simp only [RealInterval.wid_eq_two_mul_rad]; linarith
  rw [RealInterval.wid_def] at hex ⊢; linarith [hb.1, hb.2]

/-- Magnitude upper bound for adaptive interval multiplication at roundoff `u`. -/
theorem abs_hi_boxMul_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {I J : RealInterval} (hI : I.abs.hi ≤ M₁) (hJ : J.abs.hi ≤ M₂) :
    (mInt.boxMul u hu0 hu1 I J).abs.hi ≤ M₁ * M₂ + max 1 (M₁ * M₂) * u := by
  have hb := mInt.boxMul_bound hu0 hu1 hM₁ hM₂
    (realInterval_abs_hi_le_mem hI) (realInterval_abs_hi_le_mem hJ)
  have hbd : ∀ {a b : ℝ}, |a| ≤ M₁ → |b| ≤ M₂ → -(M₁ * M₂) ≤ a * b ∧ a * b ≤ M₁ * M₂ :=
    fun ha hb ↦ abs_le.mp (by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hM₁)
  have ha₁ := (RealInterval.abs_le_of_mem I.mem_lo).trans hI
  have ha₂ := (RealInterval.abs_le_of_mem I.mem_hi).trans hI
  have hb₁ := (RealInterval.abs_le_of_mem J.mem_lo).trans hJ
  have hb₂ := (RealInterval.abs_le_of_mem J.mem_hi).trans hJ
  have hlo : -(M₁ * M₂) ≤ (I.mul J).lo := by
    rw [RealInterval.mul_lo]
    exact le_min (le_min (hbd ha₁ hb₁).1 (hbd ha₁ hb₂).1)
      (le_min (hbd ha₂ hb₁).1 (hbd ha₂ hb₂).1)
  have hhi : (I.mul J).hi ≤ M₁ * M₂ := by
    rw [RealInterval.mul_hi]
    exact max_le (max_le (hbd ha₁ hb₁).2 (hbd ha₁ hb₂).2)
      (max_le (hbd ha₂ hb₁).2 (hbd ha₂ hb₂).2)
  have hle := (mInt.boxMul u hu0 hu1 I J).le; have hm_le := (I.mul J).le
  rw [RealInterval.abs_hi_eq_max_abs]
  exact max_le (abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩)
    (abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩)

/-- Magnitude and width bounds for positive reciprocal interval `mInt.boxInvPos u s`. -/
theorem boxInvPos_abs_wid {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {s : ℝ} (hs : 0 < s) :
    (mInt.boxInvPos u hu0 hu1 s).abs.hi ≤ 2 * s⁻¹ ∧
      (mInt.boxInvPos u hu0 hu1 s).wid ≤ 2 * s⁻¹ * u := by
  set I := mInt.boxInvPos u hu0 hu1 s
  have hlo := abs_le.mp (mInt.boxInvPos_bound hu0 hu1 hs I.lo I.mem_lo)
  have hhi := abs_le.mp (mInt.boxInvPos_bound hu0 hu1 hs I.hi I.mem_hi)
  have hsu : s⁻¹ * u ≤ s⁻¹ := mul_le_of_le_one_right (inv_pos.mpr hs).le hu1.le
  refine ⟨by rw [RealInterval.abs_hi_eq_max_abs]
             exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
               (abs_le.mpr ⟨by linarith, by linarith⟩),
    by rw [RealInterval.wid_def]; linarith⟩

/-- A singleton vector box has width `0`. -/
theorem vecBoxWidth_singletonVecBox {n : ℕ} (x : Fin n → ℂ) :
    vecBoxWidth (singletonVecBox x) = 0 :=
  le_antisymm ((vecBoxWidth_le_iff le_rfl).mpr fun i ↦ by
    simp [singletonVecBox_apply, RealInterval.wid_singleton]) (vecBoxWidth_nonneg _)

/-- Magnitude of a singleton vector box equals `realInfNorm`. -/
theorem vecBoxNorm_singletonVecBox {n : ℕ} (x : Fin n → ℂ) :
    vecBoxNorm (singletonVecBox x) = realInfNorm x := by
  have hm : memVecBox (singletonVecBox x) x := (memVecBox_singletonVecBox_iff x x).mpr rfl
  have h := vecBoxNorm_le_realInfNorm_add_vecBoxWidth hm
  rw [vecBoxWidth_singletonVecBox, add_zero] at h
  exact le_antisymm h (realInfNorm_le_vecBoxNorm hm)

/-- Box negation preserves `vecBoxNorm`. -/
theorem vecBoxNorm_boxVecNeg {n : ℕ} (X : Fin n → ComplexRectInterval) :
    vecBoxNorm (AdaptiveIntervalModel.boxVecNeg X) = vecBoxNorm X := by
  refine le_antisymm
    ((vecBoxNorm_le_iff (vecBoxNorm_nonneg X)).mpr fun i ↦ ?_)
    ((vecBoxNorm_le_iff (vecBoxNorm_nonneg (AdaptiveIntervalModel.boxVecNeg X))).mpr fun i ↦ ?_)
  · simpa only [AdaptiveIntervalModel.boxVecNeg_apply, ComplexRectInterval.neg_re,
      ComplexRectInterval.neg_im, realInterval_neg_abs_hi] using
      (vecBoxNorm_le_iff (vecBoxNorm_nonneg X)).mp le_rfl i
  · simpa only [AdaptiveIntervalModel.boxVecNeg_apply, ComplexRectInterval.neg_re,
      ComplexRectInterval.neg_im, realInterval_neg_abs_hi] using
      (vecBoxNorm_le_iff (vecBoxNorm_nonneg (AdaptiveIntervalModel.boxVecNeg X))).mp le_rfl i

/-- For `z ∈ Z`, `complexBoxNorm Z ≤ ‖z‖ + complexBoxWidth Z`. -/
theorem complexBoxNorm_le_norm_add_width {Z : ComplexRectInterval} {z : ℂ}
    (hz : Z.mem z) : complexBoxNorm Z ≤ ‖z‖ + complexBoxWidth Z := by
  have hre := hz.1; have him := hz.2; rw [RealInterval.mem_def] at hre him
  have hzr := abs_le.mp (Complex.abs_re_le_norm z)
  have hzi := abs_le.mp (Complex.abs_im_le_norm z)
  have hwr : Z.re.hi - Z.re.lo ≤ complexBoxWidth Z := by
    rw [← RealInterval.wid_def, complexBoxWidth_def]; exact le_max_left _ _
  have hwi : Z.im.hi - Z.im.lo ≤ complexBoxWidth Z := by
    rw [← RealInterval.wid_def, complexBoxWidth_def]; exact le_max_right _ _
  rw [complexBoxNorm_def, RealInterval.abs_hi_eq_max_abs, RealInterval.abs_hi_eq_max_abs]
  exact max_le
    (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩))
    (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩))

/-- Subtracting a box `δ` from a singleton vector box does not decrease box width. -/
theorem vecBoxWidth_le_boxVecSub_singleton {n : ℕ} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (y : Fin n → ℂ) (δ : Fin n → ComplexRectInterval) :
    vecBoxWidth δ ≤ vecBoxWidth (mInt.boxVecSub u hu0 hu1 (singletonVecBox y) δ) := by
  rw [vecBoxWidth_le_iff (vecBoxWidth_nonneg _)]; intro i
  have hw := (vecBoxWidth_le_iff
    (vecBoxWidth_nonneg (mInt.boxVecSub u hu0 hu1 (singletonVecBox y) δ))).mp le_rfl i
  simp only [mInt.boxVecSub_apply, singletonVecBox_apply, mInt.boxCSub_re, mInt.boxCSub_im,
    mInt.boxSub_def, ComplexRectInterval.singleton_re, ComplexRectInterval.singleton_im,
    RealInterval.wid_def] at hw
  have hsr := mInt.exactAdd_subset_boxAdd hu0 hu1 (RealInterval.singleton (y i).re) (δ i).re.neg
  have hsi := mInt.exactAdd_subset_boxAdd hu0 hu1 (RealInterval.singleton (y i).im) (δ i).im.neg
  simp only [RealInterval.add_lo, RealInterval.add_hi, RealInterval.singleton_lo,
    RealInterval.singleton_hi, RealInterval.neg_lo, RealInterval.neg_hi] at hsr hsi
  simp only [RealInterval.wid_def]; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

/-- Magnitude and width bounds for complex interval addition `mInt.boxCAdd`. -/
theorem cbox_add_bounds {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ M : ℝ} (hM : 1 ≤ M) (h1 : M₁ ≤ M) (h2 : M₂ ≤ M)
    {Z W : ComplexRectInterval} (hZ : complexBoxNorm Z ≤ M₁) (hW : complexBoxNorm W ≤ M₂) :
    complexBoxNorm (mInt.boxCAdd u hu0 hu1 Z W) ≤ M₁ + M₂ + M * u ∧
      complexBoxWidth (mInt.boxCAdd u hu0 hu1 Z W) ≤
        complexBoxWidth Z + complexBoxWidth W + 2 * M * u := by
  have hZr := (le_max_left _ _).trans hZ; have hZi := (le_max_right _ _).trans hZ
  have hWr := (le_max_left _ _).trans hW; have hWi := (le_max_right _ _).trans hW
  refine ⟨by rw [complexBoxNorm_def, mInt.boxCAdd_re, mInt.boxCAdd_im]
             exact max_le (abs_hi_boxAdd_le mInt hu0 hu1 hM h1 h2 hZr hWr)
               (abs_hi_boxAdd_le mInt hu0 hu1 hM h1 h2 hZi hWi), ?_⟩
  have hr := wid_boxAdd_le mInt hu0 hu1 hM (hZr.trans h1) (hWr.trans h2)
  have hi := wid_boxAdd_le mInt hu0 hu1 hM (hZi.trans h1) (hWi.trans h2)
  have hZrw : Z.re.wid ≤ complexBoxWidth Z := by
    rw [complexBoxWidth_def]; exact le_max_left _ _
  have hZiw : Z.im.wid ≤ complexBoxWidth Z := by
    rw [complexBoxWidth_def]; exact le_max_right _ _
  have hWrw : W.re.wid ≤ complexBoxWidth W := by
    rw [complexBoxWidth_def]; exact le_max_left _ _
  have hWiw : W.im.wid ≤ complexBoxWidth W := by
    rw [complexBoxWidth_def]; exact le_max_right _ _
  rw [complexBoxWidth_def, mInt.boxCAdd_re, mInt.boxCAdd_im]
  exact max_le (by linarith) (by linarith)

/-- Magnitude and width bounds for complex interval subtraction `mInt.boxCSub`. -/
theorem cbox_sub_bounds {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ M : ℝ} (hM : 1 ≤ M) (h1 : M₁ ≤ M) (h2 : M₂ ≤ M)
    {Z W : ComplexRectInterval} (hZ : complexBoxNorm Z ≤ M₁) (hW : complexBoxNorm W ≤ M₂) :
    complexBoxNorm (mInt.boxCSub u hu0 hu1 Z W) ≤ M₁ + M₂ + M * u ∧
      complexBoxWidth (mInt.boxCSub u hu0 hu1 Z W) ≤
        complexBoxWidth Z + complexBoxWidth W + 2 * M * u := by
  have hWn : complexBoxNorm W.neg ≤ M₂ := by
    rwa [complexBoxNorm_def, ComplexRectInterval.neg_re, ComplexRectInterval.neg_im,
      realInterval_neg_abs_hi, realInterval_neg_abs_hi, ← complexBoxNorm_def]
  have hWw : complexBoxWidth W.neg = complexBoxWidth W := by
    rw [complexBoxWidth_def, ComplexRectInterval.neg_re, ComplexRectInterval.neg_im,
      realInterval_neg_wid, realInterval_neg_wid, ← complexBoxWidth_def]
  have hsub : mInt.boxCSub u hu0 hu1 Z W = mInt.boxCAdd u hu0 hu1 Z W.neg := by
    ext <;> simp [mInt.boxSub_def]
  rw [hsub, ← hWw]; exact cbox_add_bounds mInt hu0 hu1 hM h1 h2 hZ hWn

/-- Magnitude and width bounds for complex interval multiplication `mInt.boxCMul`. -/
theorem cbox_mul_bounds {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {Z W : ComplexRectInterval} (hZ : complexBoxNorm Z ≤ M₁) (hW : complexBoxNorm W ≤ M₂) :
    complexBoxNorm (mInt.boxCMul u hu0 hu1 Z W) ≤
        2 * M₁ * M₂ + (3 * max 1 (M₁ * M₂) + M₁ * M₂) * u ∧
      complexBoxWidth (mInt.boxCMul u hu0 hu1 Z W) ≤
        2 * M₁ * complexBoxWidth W + 2 * M₂ * complexBoxWidth Z +
          (6 * max 1 (M₁ * M₂) + 2 * M₁ * M₂) * u := by
  set P := max 1 (M₁ * M₂); set Q := M₁ * M₂ + P
  have hQ1 : 1 ≤ Q := (le_max_left 1 (M₁ * M₂)).trans (le_add_of_nonneg_left (mul_nonneg hM₁ hM₂))
  have hleQ : M₁ * M₂ + P * u ≤ Q := by
    linarith [mul_le_of_le_one_right (zero_le_one.trans (le_max_left 1 (M₁ * M₂))) hu1.le]
  have hZr := (le_max_left _ _).trans hZ; have hZi := (le_max_right _ _).trans hZ
  have hWr := (le_max_left _ _).trans hW; have hWi := (le_max_right _ _).trans hW
  have hrr := abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZr hWr
  have hii := abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZi hWi
  have hri := abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZr hWi
  have hir := abs_hi_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZi hWr
  rw [show max 1 (M₁ * M₂) = P from rfl] at hrr hii hri hir
  refine ⟨?_, ?_⟩
  · have hre := abs_hi_boxAdd_le mInt hu0 hu1 hQ1 hleQ hleQ hrr
      (by rw [realInterval_neg_abs_hi]; exact hii)
    have him := abs_hi_boxAdd_le mInt hu0 hu1 hQ1 hleQ hleQ hri hir
    rw [complexBoxNorm_def, mInt.boxCMul_re, mInt.boxSub_def, mInt.boxCMul_im]
    exact max_le (by linarith) (by linarith)
  · have hre := wid_boxAdd_le mInt hu0 hu1 hQ1 (hrr.trans hleQ)
      (by rw [realInterval_neg_abs_hi]; exact hii.trans hleQ)
    have him := wid_boxAdd_le mInt hu0 hu1 hQ1 (hri.trans hleQ) (hir.trans hleQ)
    rw [realInterval_neg_wid] at hre
    have hw_rr := wid_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZr hWr
    have hw_ii := wid_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZi hWi
    have hw_ri := wid_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZr hWi
    have hw_ir := wid_boxMul_le mInt hu0 hu1 hM₁ hM₂ hZi hWr
    rw [show max 1 (M₁ * M₂) = P from rfl] at hw_rr hw_ii hw_ri hw_ir
    have h1 := add_le_add (mul_le_mul_of_nonneg_left (le_max_left W.re.wid W.im.wid) hM₁)
      (mul_le_mul_of_nonneg_left (le_max_left Z.re.wid Z.im.wid) hM₂)
    have h2 := add_le_add (mul_le_mul_of_nonneg_left (le_max_right W.re.wid W.im.wid) hM₁)
      (mul_le_mul_of_nonneg_left (le_max_right Z.re.wid Z.im.wid) hM₂)
    have h3 := add_le_add (mul_le_mul_of_nonneg_left (le_max_right W.re.wid W.im.wid) hM₁)
      (mul_le_mul_of_nonneg_left (le_max_left Z.re.wid Z.im.wid) hM₂)
    have h4 := add_le_add (mul_le_mul_of_nonneg_left (le_max_left W.re.wid W.im.wid) hM₁)
      (mul_le_mul_of_nonneg_left (le_max_right Z.re.wid Z.im.wid) hM₂)
    rw [← complexBoxWidth_def, ← complexBoxWidth_def] at h1 h2 h3 h4
    rw [complexBoxWidth_def, mInt.boxCMul_re, mInt.boxSub_def, mInt.boxCMul_im]
    exact max_le (by linarith) (by linarith)

private lemma singleton_zero_norm_wid :
    complexBoxNorm (ComplexRectInterval.singleton 0) = 0 ∧
      complexBoxWidth (ComplexRectInterval.singleton 0) = 0 := by
  simp [complexBoxNorm_def, complexBoxWidth_def, RealInterval.wid_singleton]

/-- Uniform magnitude and linear width bounds for `mInt.boxCSum` over `Fin m`. -/
theorem cbox_sum_bounds {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (m : ℕ) {M : ℝ}
    (hM : 0 ≤ M) :
    ∃ M_s C_s : ℝ, 0 ≤ M_s ∧ 0 ≤ C_s ∧
      ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {g : Fin m → ComplexRectInterval} {w : ℝ},
        0 ≤ w → (∀ j, complexBoxNorm (g j) ≤ M) → (∀ j, complexBoxWidth (g j) ≤ w) →
          complexBoxNorm (mInt.boxCSum u hu0 hu1 m g) ≤ M_s ∧
            complexBoxWidth (mInt.boxCSum u hu0 hu1 m g) ≤ C_s * (w + u) := by
  induction m with
  | zero =>
    refine ⟨0, 0, le_rfl, le_rfl, fun {u} hu0 hu1 {g w} _ _ _ ↦ ?_⟩
    change complexBoxNorm (ComplexRectInterval.singleton 0) ≤ _ ∧
      complexBoxWidth (ComplexRectInterval.singleton 0) ≤ _
    rw [zero_mul, singleton_zero_norm_wid.1, singleton_zero_norm_wid.2]; exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨M_k, C_k, hMk, hCk, hk⟩ := ih; set B := max 1 (max M_k M)
    refine ⟨M_k + M + B, C_k + 1 + 2 * B, by positivity, by positivity, ?_⟩
    intro u hu0 hu1 g w hw hgn hgw
    have hstep : mInt.boxCSum u hu0 hu1 (k + 1) g =
        mInt.boxCAdd u hu0 hu1 (mInt.boxCSum u hu0 hu1 k (fun j ↦ g j.castSucc))
          (g (Fin.last k)) := Fin.foldl_succ_last _ _
    obtain ⟨hn_acc, hw_acc⟩ := hk hu0 hu1 hw (fun j ↦ hgn j.castSucc) (fun j ↦ hgw j.castSucc)
    have hadd := cbox_add_bounds mInt hu0 hu1 (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) hn_acc (hgn (Fin.last k))
    have hBu := mul_le_of_le_one_right (by positivity : 0 ≤ B) hu1.le
    have h0 : 0 ≤ 2 * B * w := by positivity
    rw [hstep]; exact ⟨hadd.1.trans (by linarith), hadd.2.trans (by linarith [hgw (Fin.last k)])⟩

/-- Magnitude bound for `mInt.boxCSum` of small summands (`≤ ε ≤ 1`). -/
theorem cbox_sum_small_norm {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    ∀ (m : ℕ) {g : Fin m → ComplexRectInterval} {ε : ℝ},
      0 ≤ ε → ε ≤ 1 → (∀ j, complexBoxNorm (g j) ≤ ε) →
        complexBoxNorm (mInt.boxCSum u hu0 hu1 m g) ≤ (m : ℝ) * ε + (4 : ℝ) ^ m * u
  | 0, _, _, _, _, _ => by
      change complexBoxNorm (ComplexRectInterval.singleton 0) ≤ _
      rw [singleton_zero_norm_wid.1]; positivity
  | k + 1, g, ε, hε0, hε1, hg => by
      have hstep : mInt.boxCSum u hu0 hu1 (k + 1) g =
          mInt.boxCAdd u hu0 hu1 (mInt.boxCSum u hu0 hu1 k (fun j ↦ g j.castSucc))
            (g (Fin.last k)) := Fin.foldl_succ_last _ _
      have hacc := cbox_sum_small_norm mInt hu0 hu1 k hε0 hε1 (fun j ↦ hg j.castSucc)
      set B : ℝ := 2 * (4 : ℝ) ^ k
      have hpow1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hk_le : (k : ℝ) ≤ (4 : ℝ) ^ k :=
        mod_cast (Nat.lt_pow_self (a := 4) (by norm_num) (n := k)).le
      have hacc_B : (k : ℝ) * ε + (4 : ℝ) ^ k * u ≤ B := by
        linarith [(mul_le_of_le_one_right (Nat.cast_nonneg k) hε1).trans hk_le,
          mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ k) hu1.le]
      have hadd := (cbox_add_bounds mInt hu0 hu1 (by linarith : 1 ≤ B) hacc_B
        (hε1.trans (by linarith)) hacc (hg (Fin.last k))).1
      have hpu : 0 ≤ (4 : ℝ) ^ k * u := by positivity
      rw [hstep, Nat.cast_add, Nat.cast_one, show (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k by ring]
      linarith

/-- Entrywise `complexBoxNorm` of `singletonMatBox A` is bounded by `realInfMatNorm A`. -/
theorem singleton_complexBoxNorm_le_mat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : complexBoxNorm (singletonMatBox A i j) ≤ realInfMatNorm A := by
  have hej : realInfNorm (Pi.single j (1 : ℂ) : Fin n → ℂ) ≤ 1 := by
    rw [realInfNorm_le_iff zero_le_one]; intro k; by_cases hkj : k = j <;> simp [hkj]
  have hcol_le : realInfNorm (fun k ↦ A k j) ≤ realInfMatNorm A := by
    rw [show (fun k ↦ A k j) = A *ᵥ Pi.single j (1 : ℂ) by ext k; simp [Matrix.mulVec_single]]
    exact (realInfNorm_mulVec_le A _).trans (mul_le_of_le_one_right (realInfMatNorm_nonneg A) hej)
  simp only [singletonMatBox_apply, complexBoxNorm_def, ComplexRectInterval.singleton_re,
    ComplexRectInterval.singleton_im, RealInterval.abs_hi_eq_max_abs,
    RealInterval.singleton_lo, RealInterval.singleton_hi, max_self]
  exact max_le ((abs_re_le_realInfNorm _ i).trans hcol_le)
    ((abs_im_le_realInfNorm _ i).trans hcol_le)

/-- A singleton complex interval has width `0`. -/
theorem singleton_complexBoxWidth_zero (z : ℂ) :
    complexBoxWidth (ComplexRectInterval.singleton z) = 0 := by
  simp [complexBoxWidth_def, RealInterval.wid_singleton]

/-- Uniform magnitude and linear width bounds for multiplying by `singletonMatBox A`. -/
theorem boxMatMulVec_singleton_bounds {n : ℕ} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {M_A M_X : ℝ} (hMA : 0 ≤ M_A) (hMX : 0 ≤ M_X) :
    ∃ M_mv C_mv : ℝ, 0 ≤ M_mv ∧ 0 ≤ C_mv ∧
      ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {A : Matrix (Fin n) (Fin n) ℂ}
        {X : Fin n → ComplexRectInterval},
        realInfMatNorm A ≤ M_A → vecBoxNorm X ≤ M_X →
          vecBoxNorm (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A) X) ≤ M_mv ∧
          vecBoxWidth (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A) X) ≤
            C_mv * (vecBoxWidth X + u) := by
  set M_prod := 2 * M_A * M_X + (3 * max 1 (M_A * M_X) + M_A * M_X)
  obtain ⟨M_s, C_s, hMs, hCs, hsum⟩ := cbox_sum_bounds mInt n (by positivity : 0 ≤ M_prod)
  set K_mul := 2 * M_A + (6 * max 1 (M_A * M_X) + 2 * M_A * M_X)
  refine ⟨M_s, C_s * (K_mul + 1), hMs, by positivity, fun {u} hu0 hu1 {A X} hA hX ↦ ?_⟩
  have hw_term : ∀ i j : Fin n,
      complexBoxNorm (mInt.boxCMul u hu0 hu1 (singletonMatBox A i j) (X j)) ≤ M_prod ∧
      complexBoxWidth (mInt.boxCMul u hu0 hu1 (singletonMatBox A i j) (X j)) ≤
        K_mul * (vecBoxWidth X + u) := fun i j ↦ by
    have hn := (vecBoxNorm_le_iff (vecBoxNorm_nonneg X)).mp le_rfl j
    have hw := (vecBoxWidth_le_iff (vecBoxWidth_nonneg X)).mp le_rfl j
    have hmul := cbox_mul_bounds mInt hu0 hu1 hMA hMX
      ((singleton_complexBoxNorm_le_mat A i j).trans hA)
      (by rw [complexBoxNorm_def]; exact (max_le hn.1 hn.2).trans hX)
    rw [singletonMatBox_apply, singleton_complexBoxWidth_zero, mul_zero, add_zero] at hmul
    have hpu := mul_le_of_le_one_right
      (by positivity : 0 ≤ 3 * max 1 (M_A * M_X) + M_A * M_X) hu1.le
    have h1 := mul_le_mul_of_nonneg_left (max_le hw.1 hw.2) (by positivity : 0 ≤ 2 * M_A)
    have h2 : 0 ≤ 2 * M_A * u := by positivity
    have h3 := mul_nonneg (by positivity : 0 ≤ 6 * max 1 (M_A * M_X) + 2 * M_A * M_X)
      (vecBoxWidth_nonneg X)
    rw [← complexBoxWidth_def] at h1
    exact ⟨hmul.1.trans (by linarith), hmul.2.trans (by linarith)⟩
  have row_bd : ∀ i : Fin n,
      complexBoxNorm (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A) X i) ≤ M_s ∧
      complexBoxWidth (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A) X i) ≤
        C_s * (K_mul + 1) * (vecBoxWidth X + u) := fun i ↦ by
    rw [mInt.boxMatMulVec_apply]
    have hs := hsum hu0 hu1 (w := K_mul * (vecBoxWidth X + u))
      (mul_nonneg (by positivity) (by linarith [vecBoxWidth_nonneg X]))
      (fun j ↦ (hw_term i j).1) (fun j ↦ (hw_term i j).2)
    exact ⟨hs.1, hs.2.trans (by linarith [mul_nonneg hCs (vecBoxWidth_nonneg X)])⟩
  exact ⟨(vecBoxNorm_le_iff hMs).mpr fun i ↦
      ⟨(le_max_left _ _).trans (row_bd i).1, (le_max_right _ _).trans (row_bd i).1⟩,
    (vecBoxWidth_le_iff (mul_nonneg (by positivity) (by linarith [vecBoxWidth_nonneg X]))).mpr
      fun i ↦ ⟨(le_max_left _ _).trans (row_bd i).2, (le_max_right _ _).trans (row_bd i).2⟩⟩

/-- Magnitude and width bounds for `centeredUnitVecBox mInt u y s` when `s ≤ 1`. -/
theorem centeredUnitVecBox_bounds {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {y : Fin n → ℂ} {s R_y : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hRy : 0 ≤ R_y) (hy : realInfNorm y ≤ R_y) :
    vecBoxNorm (centeredUnitVecBox mInt u hu0 hu1 y s) ≤ 2 * R_y + 4 ∧
      vecBoxWidth (centeredUnitVecBox mInt u hu0 hu1 y s) ≤ 2 * s + (2 * R_y + 6) * u := by
  have hs_abs : (RealInterval.singleton s).abs.hi ≤ s := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.singleton_lo, RealInterval.singleton_hi,
      max_self, abs_of_pos hs0]
  have hu_abs : RealInterval.unitInterval.abs.hi ≤ 1 := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.unitInterval_lo,
      RealInterval.unitInterval_hi]
    norm_num
  have hu_wid : RealInterval.unitInterval.wid = 2 := by
    norm_num [RealInterval.wid_def, RealInterval.unitInterval_lo, RealInterval.unitInterval_hi]
  have hmul_n := abs_hi_boxMul_le mInt hu0 hu1 hs0.le zero_le_one hs_abs hu_abs
  have hmul_w := wid_boxMul_le mInt hu0 hu1 hs0.le zero_le_one hs_abs hu_abs
  rw [mul_one, max_eq_left hs1, one_mul] at hmul_n hmul_w
  rw [hu_wid, RealInterval.wid_singleton] at hmul_w
  set Zs := mInt.boxSmulRealInterval u hu0 hu1 (RealInterval.singleton s)
    ⟨RealInterval.unitInterval, RealInterval.unitInterval⟩
  have hZs_n : complexBoxNorm Zs ≤ 2 := by
    rw [complexBoxNorm_def, mInt.boxSmulRealInterval_re, mInt.boxSmulRealInterval_im, max_self]
    linarith [hmul_n]
  have hZs_w : complexBoxWidth Zs ≤ 2 * s + 2 * u := by
    rw [complexBoxWidth_def, mInt.boxSmulRealInterval_re, mInt.boxSmulRealInterval_im, max_self]
    linarith [hmul_w]
  have coord_bd : ∀ i : Fin n,
      complexBoxNorm (centeredUnitVecBox mInt u hu0 hu1 y s i) ≤ 2 * R_y + 4 ∧
      complexBoxWidth (centeredUnitVecBox mInt u hu0 hu1 y s i) ≤
        2 * s + (2 * R_y + 6) * u := fun i ↦ by
    have hyi : complexBoxNorm (singletonVecBox y i) ≤ R_y := by
      have hn := (vecBoxNorm_le_iff (vecBoxNorm_nonneg (singletonVecBox y))).mp le_rfl i
      rw [vecBoxNorm_singletonVecBox] at hn; rw [complexBoxNorm_def]
      exact (max_le hn.1 hn.2).trans hy
    have hc := cbox_add_bounds mInt hu0 hu1 (M := R_y + 2) (by linarith) (by linarith)
      (by linarith) hyi hZs_n
    rw [singletonVecBox_apply, singleton_complexBoxWidth_zero, zero_add] at hc
    have hMu : (R_y + 2) * u ≤ R_y + 2 := mul_le_of_le_one_right (by linarith) hu1.le
    change complexBoxNorm (mInt.boxCAdd u hu0 hu1 _ Zs) ≤ _ ∧
      complexBoxWidth (mInt.boxCAdd u hu0 hu1 _ Zs) ≤ _
    rw [singletonVecBox_apply]; exact ⟨hc.1.trans (by linarith), hc.2.trans (by linarith)⟩
  exact ⟨(vecBoxNorm_le_iff (by positivity)).mpr fun i ↦
      ⟨(le_max_left _ _).trans (coord_bd i).1, (le_max_right _ _).trans (coord_bd i).1⟩,
    (vecBoxWidth_le_iff (by positivity)).mpr fun i ↦
      ⟨(le_max_left _ _).trans (coord_bd i).2, (le_max_right _ _).trans (coord_bd i).2⟩⟩

end BoxEstimates

/-! ### Sequence, norm-equivalence, and Jacobian-continuity helpers -/

section AnalyticHelpers

/-- Any nonnegative antitone sequence that halves infinitely often converges to `0`. -/
theorem tendsto_zero_of_antitone_halving {a : ℕ → ℝ} (h0 : ∀ k, 0 ≤ a k)
    (hanti : ∀ k, a (k + 1) ≤ a k) (hinf : ∀ N, ∃ k ≥ N, a (k + 1) ≤ a k / 2) :
    Tendsto a atTop (𝓝 0) := by
  have hmono : Antitone a := antitone_nat_of_succ_le hanti
  let idx : ℕ → ℕ := fun m ↦ Nat.rec 0 (fun _ prev ↦ Classical.choose (hinf prev) + 1) m
  have hidx_bound : ∀ m, a (idx m) ≤ a 0 * (1 / 2 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simp [idx]
    | succ m ih =>
      set k := Classical.choose (hinf (idx m))
      have hk := Classical.choose_spec (hinf (idx m))
      have hak : a k ≤ a (idx m) := hmono hk.1
      have hstep : a (idx (m + 1)) ≤ a (idx m) / 2 := by change a (k + 1) ≤ _; linarith [hk.2]
      calc a (idx (m + 1)) ≤ (a 0 * (1 / 2 : ℝ) ^ m) / 2 := by linarith
        _ = a 0 * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  rw [Metric.tendsto_atTop]; intro ε hε
  have hgeom : Tendsto (fun m : ℕ ↦ a 0 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (a 0)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hgeom) ε hε
  refine ⟨idx M, fun n hn ↦ ?_⟩
  have hM' := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (h0 0) (by positivity))] at hM'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 n)]
  exact ((hmono hn).trans (hidx_bound M)).trans_lt hM'

/-- Equivalence `realInfNorm v ≤ ‖v‖ ≤ 2 * realInfNorm v` on `Fin n → ℂ`. -/
theorem realInfNorm_equiv_pi_norm {n : ℕ} (v : Fin n → ℂ) :
    realInfNorm v ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * realInfNorm v := by
  refine ⟨(realInfNorm_le_iff (norm_nonneg v)).mpr fun i ↦
    ⟨(Complex.abs_re_le_norm (v i)).trans (norm_le_pi_norm v i),
      (Complex.abs_im_le_norm (v i)).trans (norm_le_pi_norm v i)⟩, ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (realInfNorm_nonneg v))]
  exact fun i ↦ (Complex.norm_le_abs_re_add_abs_im (v i)).trans
    (by linarith [abs_re_le_realInfNorm v i, abs_im_le_realInfNorm v i])

/-- Continuity of the polynomial Jacobian map `z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z`. -/
theorem continuous_jacobiMatrixAt {n : ℕ} (f : ArithCircuit n n) :
    Continuous (fun z : Fin n → ℂ ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    have heq : (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z i j) =
        fun z ↦ (f.partialCircuit j).eval z i := by
      ext z; rw [TauCeti.jacobiMatrixAt_apply, f.eval_partialCircuit]
    rw [heq]; exact (continuous_apply i).comp (f.partialCircuit j).contDiff_eval.continuous

end AnalyticHelpers

end

end Papers.arxiv_2401_17973
