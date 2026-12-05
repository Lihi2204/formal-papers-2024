module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Alessandro Rudi, "Solving
   Moment and Polynomial Optimization Problems on Sobolev Spaces", arXiv:2401.07734v3,
   https://arxiv.org/abs/2401.07734, DOI: https://doi.org/10.1137/24m163133x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07734.TorusSobolev

import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Fourier Embedding, Compact Ellipsoid, Moments, and Moment Cones

Formalization of Propositions 2–4, monomials, polynomials, moments, moment cones, and Example 1
from Sections 2 and 3 of Didier Henrion and
Alessandro Rudi, *Solving Moment and Polynomial Optimization Problems on Sobolev Spaces*,
arXiv:2401.07734v3 (`sobolevmoments-arxiv3.tex`).

## Main declarations

* `Papers.arxiv_2401_07734.invFourierDiagEquiv`,
  `Papers.arxiv_2401_07734.norm_sq_invFourierDiagEquiv`,
  `Papers.arxiv_2401_07734.norm_invFourierDiagEquiv`: Proposition 2.
* `Papers.arxiv_2401_07734.sobolevBall`, `Papers.arxiv_2401_07734.fourierEllipsoid`,
  `Papers.arxiv_2401_07734.isCompact_fourierEllipsoid`,
  `Papers.arxiv_2401_07734.bijOn_fourierTransform_sobolevBall`,
  `Papers.arxiv_2401_07734.fourierEllipsoid_subset_hilbertBox`,
  `Papers.arxiv_2401_07734.invFourierEllipsoid`:
  Proposition 3, Hilbert-box inclusion, and measurable partial inverse.
* `Papers.arxiv_2401_07734.sobolevMonomial`, `Papers.arxiv_2401_07734.fourierMonomial`,
  `Papers.arxiv_2401_07734.SobolevPoly`, `Papers.arxiv_2401_07734.evalPoly`,
  `Papers.arxiv_2401_07734.evalFourierPoly`.
* `Papers.arxiv_2401_07734.sobolevMoment`, `Papers.arxiv_2401_07734.fourierMoment`,
  `Papers.arxiv_2401_07734.sobolevMomentCone`, `Papers.arxiv_2401_07734.fourierMomentCone`,
  `Papers.arxiv_2401_07734.sobolevMomentCone_eq_fourierMomentCone`,
  `Papers.arxiv_2401_07734.exists_sobolevMoment_measure_iff_fourier`:
  Radon measures, moment cones, and Proposition 4.
* `Papers.arxiv_2401_07734.exampleIndex0`, `Papers.arxiv_2401_07734.exampleIndex1`,
  `Papers.arxiv_2401_07734.exampleIndex2`, `Papers.arxiv_2401_07734.exampleIndex3`,
  `Papers.arxiv_2401_07734.exampleOne_dirac_mem_momentCones`:
  Example 1 and non-vacuity witness.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2401_07734

/-! ### 1. Isomorphism `F^* W`, Unit Balls, Ellipsoids, and Compactness (Propositions 2 & 3) -/

section IsomorphismAndEllipsoid

/-- **Proposition 2**: `F^* W : ℓ²(ℤⁿ, ℂ) ≃ₗᵢ[ℂ] TorusSobolev n m`. -/
def invFourierDiagEquiv (n m : ℕ) : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] TorusSobolev n m :=
  (toℓ2ₗᵢ (n := n) (m := m)).symm

@[simp] theorem invFourierDiagEquiv_coeff (n m : ℕ) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)
    (a : Fin n → ℤ) :
    (invFourierDiagEquiv n m c).coeff a = ((Real.sqrt (sobolevWeight n m a))⁻¹ : ℂ) * c a := by
  change ((toℓ2ₗᵢ (n := n) (m := m)).symm c).coeff a = _; simp
@[simp] theorem fourierTransform_invFourierDiagEquiv (n m : ℕ)
    (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    fourierTransform n m (invFourierDiagEquiv n m c) = diagWeightOp n m c := by ext a; simp
theorem norm_invFourierDiagEquiv (n m : ℕ) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    ‖invFourierDiagEquiv n m c‖ = ‖c‖ := (invFourierDiagEquiv n m).norm_map c
theorem norm_sq_invFourierDiagEquiv (n m : ℕ) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    ‖invFourierDiagEquiv n m c‖ ^ 2 = ‖c‖ ^ 2 := by rw [norm_invFourierDiagEquiv]

/-- Real-valued version of Proposition 2: `LpReal n ≃ₗᵢ[ℝ] TorusSobolevReal n m`. -/
def invFourierDiagEquivReal (n m : ℕ) : LpReal n ≃ₗᵢ[ℝ] TorusSobolevReal n m where
  toFun c := ⟨invFourierDiagEquiv n m (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2),
    (mem_torusSobolevRealSubmodule_iff n m _).2 fun a ↦ by
      simp only [invFourierDiagEquiv_coeff, sobolevWeight_neg,
        (mem_lpRealSubmodule_iff n _).1 c.2 a, star_def, map_mul, map_inv₀, Complex.conj_ofReal]⟩
  invFun f := ⟨toℓ2ₗᵢ (f : TorusSobolev n m),
    (mem_lpRealSubmodule_iff n _).2 fun a ↦ by
      simp only [toℓ2ₗᵢ_apply, sobolevWeight_neg,
        (mem_torusSobolevRealSubmodule_iff n m _).1 f.2 a, star_def, map_mul, Complex.conj_ofReal]⟩
  map_add' _ _ := by ext a; simp
  map_smul' r c := by
    apply Subtype.ext
    change invFourierDiagEquiv n m (r • (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) =
      r • invFourierDiagEquiv n m (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)
    rw [← algebraMap_smul ℂ r, map_smul]; rfl
  left_inv c := by
    ext a; simp only [toℓ2ₗᵢ_apply, invFourierDiagEquiv_coeff]
    have hne : (Real.sqrt (sobolevWeight n m a) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (sobolevWeight_pos n m a)).ne'
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  right_inv f := by
    ext a; simp only [invFourierDiagEquiv_coeff, toℓ2ₗᵢ_apply]
    have hne : (Real.sqrt (sobolevWeight n m a) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (sobolevWeight_pos n m a)).ne'
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  norm_map' c := by
    change ‖invFourierDiagEquiv n m (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)‖ =
      ‖(c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)‖
    exact norm_invFourierDiagEquiv n m _

@[simp] theorem coe_invFourierDiagEquivReal (n m : ℕ) (c : LpReal n) :
    (invFourierDiagEquivReal n m c : TorusSobolev n m) =
      invFourierDiagEquiv n m (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) := by rfl
@[simp] theorem fourierTransformReal_invFourierDiagEquivReal (n m : ℕ) (c : LpReal n) :
    fourierTransformReal n m (invFourierDiagEquivReal n m c) = diagWeightOpReal n m c := by
  ext a; simp
theorem norm_invFourierDiagEquivReal (n m : ℕ) (c : LpReal n) :
    ‖invFourierDiagEquivReal n m c‖ = ‖c‖ := (invFourierDiagEquivReal n m).norm_map c

/-- The closed unit ball `B = {f ∈ H^m(Tⁿ) : ‖f‖ ≤ 1}` in `TorusSobolev n m`. -/
def sobolevBall (n m : ℕ) : Set (TorusSobolev n m) := Metric.closedBall 0 1
@[simp] theorem mem_sobolevBall_iff {n m : ℕ} {f : TorusSobolev n m} :
    f ∈ sobolevBall n m ↔ ‖f‖ ≤ 1 := by simp [sobolevBall]
theorem mem_sobolevBall_iff_tsum {n m : ℕ} {f : TorusSobolev n m} :
    f ∈ sobolevBall n m ↔ ∑' a : Fin n → ℤ, sobolevWeight n m a * ‖f.coeff a‖ ^ 2 ≤ 1 := by
  rw [mem_sobolevBall_iff, ← norm_sq_eq_tsum_weighted]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg f], fun h ↦ by nlinarith [norm_nonneg f]⟩
theorem isClosed_sobolevBall (n m : ℕ) : IsClosed (sobolevBall n m) := Metric.isClosed_closedBall
theorem measurableSet_sobolevBall (n m : ℕ) : MeasurableSet (sobolevBall n m) :=
  (isClosed_sobolevBall n m).measurableSet

/-- The closed unit ball `B_ℝ = {f ∈ H^m(Tⁿ; ℝ) : ‖f‖ ≤ 1}` in `TorusSobolevReal n m`. -/
def sobolevBallReal (n m : ℕ) : Set (TorusSobolevReal n m) := Metric.closedBall 0 1
@[simp] theorem mem_sobolevBallReal_iff {n m : ℕ} {f : TorusSobolevReal n m} :
    f ∈ sobolevBallReal n m ↔ ‖f‖ ≤ 1 := by simp [sobolevBallReal]
theorem measurableSet_sobolevBallReal (n m : ℕ) : MeasurableSet (sobolevBallReal n m) :=
  Metric.isClosed_closedBall.measurableSet

/-- The Fourier ellipsoid `E = F(B) ⊂ ℓ²(ℤⁿ, ℂ)`. -/
def fourierEllipsoid (n m : ℕ) : Set (lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :=
  (fourierTransform n m) '' sobolevBall n m

theorem fourierEllipsoid_eq_diagWeightOp_image (n m : ℕ) :
    fourierEllipsoid n m = (diagWeightOp n m) '' Metric.closedBall 0 1 := by
  ext c; constructor
  · rintro ⟨f, hf, rfl⟩; obtain ⟨q, rfl⟩ := (invFourierDiagEquiv n m).surjective f
    exact ⟨q, by simpa [mem_sobolevBall_iff] using hf, by simp⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨invFourierDiagEquiv n m q, by simpa [mem_sobolevBall_iff] using hq, by simp⟩

theorem mem_fourierEllipsoid_iff_summable {n m : ℕ} {c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2} :
    c ∈ fourierEllipsoid n m ↔
      Summable (fun a ↦ sobolevWeight n m a * ‖c a‖ ^ 2) ∧
        ∑' a : Fin n → ℤ, sobolevWeight n m a * ‖c a‖ ^ 2 ≤ 1 := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨(hasSum_norm_sq f).summable.congr fun a ↦ by simp, ?_⟩
    simpa [fourierTransform_apply] using mem_sobolevBall_iff_tsum.1 hf
  · rintro ⟨hsum, hle⟩
    have hmem : Memℓp (fun a ↦ Real.sqrt (sobolevWeight n m a) • c a) 2 := by
      rw [memℓp_gen_iff (by norm_num)]; convert hsum using 1; ext a
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, norm_sqrt_sobolevWeight, mul_pow,
        Real.sq_sqrt (sobolevWeight_nonneg n m a)]
    exact ⟨⟨c, hmem⟩, mem_sobolevBall_iff_tsum.2 hle, by ext a; simp⟩

/-- The Fourier ellipsoid `E` is closed in `ℓ²(ℤⁿ, ℂ)` for all `n, m`. -/
theorem isClosed_fourierEllipsoid (n m : ℕ) : IsClosed (fourierEllipsoid n m) := by
  refine isSeqClosed_iff_isClosed.1 fun s y hs hsy ↦ ?_
  choose f hf_mem hf_eq using hs
  have hsum_fin (S : Finset (Fin n → ℤ)) : ∑ a ∈ S, sobolevWeight n m a * ‖y a‖ ^ 2 ≤ 1 := by
    have hlim : Tendsto (fun k ↦ ∑ a ∈ S, sobolevWeight n m a * ‖(f k).coeff a‖ ^ 2)
        atTop (𝓝 (∑ a ∈ S, sobolevWeight n m a * ‖y a‖ ^ 2)) := by
      refine tendsto_finsetSum S fun a _ ↦ ?_
      have hc : Tendsto (fun k ↦ (f k).coeff a) atTop (𝓝 (y a)) := by
        simpa only [Function.comp_def, ← hf_eq, fourierTransform_apply, lp.evalCLM_apply] using
          ((lp.evalCLM ℂ (fun _ : Fin n → ℤ ↦ ℂ) 2 a).continuous.tendsto y).comp hsy
      exact (hc.norm.pow 2).const_mul (sobolevWeight n m a)
    refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    have hsub := ((hasSum_norm_sq (f k)).summable.sum_le_tsum S
      (fun _ _ ↦ mul_nonneg (sobolevWeight_nonneg n m _) (sq_nonneg _))).trans_eq
        (hasSum_norm_sq (f k)).tsum_eq
    have hfk : ‖f k‖ ≤ 1 := mem_sobolevBall_iff.1 (hf_mem k)
    exact hsub.trans (by nlinarith [norm_nonneg (f k)])
  have hsummable := summable_of_sum_le
    (fun _ ↦ mul_nonneg (sobolevWeight_nonneg n m _) (sq_nonneg _)) hsum_fin
  exact mem_fourierEllipsoid_iff_summable.2 ⟨hsummable, hsummable.tsum_le_of_sum_le hsum_fin⟩

theorem measurableSet_fourierEllipsoid (n m : ℕ) : MeasurableSet (fourierEllipsoid n m) :=
  (isClosed_fourierEllipsoid n m).measurableSet

/-- **Proposition 3**: for `1 ≤ m`, `fourierEllipsoid n m` is compact. -/
theorem isCompact_fourierEllipsoid (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    IsCompact (fourierEllipsoid n m) := by
  have hcl := (isClosed_fourierEllipsoid n m).closure_eq
  have hc := (isCompactOperator_diagWeightOp n hm).isCompact_closure_image_closedBall 1
  dsimp only [ContinuousLinearMap.coe_coe] at hc
  rwa [← fourierEllipsoid_eq_diagWeightOp_image, hcl] at hc

/-- **Proposition 3 bijection**: `fourierTransform n m` maps `sobolevBall n m` bijectively onto
`fourierEllipsoid n m`. -/
theorem bijOn_fourierTransform_sobolevBall (n m : ℕ) :
    Set.BijOn (fourierTransform n m) (sobolevBall n m) (fourierEllipsoid n m) :=
  (fourierTransform_injective n m).injOn.bijOn_image

/-- **Hilbert-box inclusion (`\label{sec:fourier}`, line 182)**:
`∀ c ∈ E, ∀ a, ‖c a‖ ≤ (sobolevWeight n m a) ^ (-1 / 2 : ℝ)`. -/
theorem fourierEllipsoid_subset_hilbertBox {n m : ℕ} {c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    (hc : c ∈ fourierEllipsoid n m) (a : Fin n → ℤ) :
    ‖c a‖ ≤ (sobolevWeight n m a) ^ (-1 / 2 : ℝ) := by
  rcases hc with ⟨f, hf, rfl⟩
  have h1 : Real.sqrt (sobolevWeight n m a) * ‖f.coeff a‖ ≤ 1 :=
    (norm_coeff_le f a).trans (mem_sobolevBall_iff.1 hf)
  have hpos : 0 < Real.sqrt (sobolevWeight n m a) := Real.sqrt_pos.2 (sobolevWeight_pos n m a)
  rw [fourierTransform_apply, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg (sobolevWeight_nonneg n m a), ← Real.sqrt_eq_rpow]
  have h2 := (le_inv_mul_iff₀ hpos).2 h1; rwa [mul_one] at h2

/-- The real Fourier ellipsoid `E_ℝ = F(B_ℝ) ⊂ LpReal n`. -/
def fourierEllipsoidReal (n m : ℕ) : Set (LpReal n) :=
  (fourierTransformReal n m) '' sobolevBallReal n m

theorem fourierEllipsoidReal_eq_diagWeightOpReal_image (n m : ℕ) :
    fourierEllipsoidReal n m = (diagWeightOpReal n m) '' Metric.closedBall 0 1 := by
  ext c; constructor
  · rintro ⟨f, hf, rfl⟩; obtain ⟨q, rfl⟩ := (invFourierDiagEquivReal n m).surjective f
    exact ⟨q, by simpa [mem_sobolevBallReal_iff] using hf, by simp⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨invFourierDiagEquivReal n m q, by simpa [mem_sobolevBallReal_iff] using hq, by simp⟩

theorem mem_fourierEllipsoidReal_iff {n m : ℕ} {c : LpReal n} :
    c ∈ fourierEllipsoidReal n m ↔ (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∈ fourierEllipsoid n m := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨(f : TorusSobolev n m), by simpa [mem_sobolevBall_iff] using hf,
      (coe_fourierTransformReal n m f).symm⟩
  · rintro ⟨f, hf, hfc⟩
    have hf_real : f ∈ torusSobolevRealSubmodule n m :=
      (mem_torusSobolevRealSubmodule_iff n m f).2 fun a ↦ by
        have ha := congrArg (fun x : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 ↦ x (-a)) hfc
        have ha' := congrArg (fun x : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 ↦ star (x a)) hfc
        simp only [fourierTransform_apply] at ha ha'
        rw [ha, ha', (mem_lpRealSubmodule_iff n _).1 c.2 a]
    exact ⟨⟨f, hf_real⟩, by simpa [mem_sobolevBallReal_iff] using hf,
      Subtype.ext ((coe_fourierTransformReal n m ⟨f, hf_real⟩).trans hfc)⟩

theorem isClosed_fourierEllipsoidReal (n m : ℕ) : IsClosed (fourierEllipsoidReal n m) := by
  have heq : fourierEllipsoidReal n m = Subtype.val ⁻¹' fourierEllipsoid n m :=
    Set.ext fun _ ↦ mem_fourierEllipsoidReal_iff
  rw [heq]; exact (isClosed_fourierEllipsoid n m).preimage continuous_subtype_val

theorem measurableSet_fourierEllipsoidReal (n m : ℕ) : MeasurableSet (fourierEllipsoidReal n m) :=
  (isClosed_fourierEllipsoidReal n m).measurableSet

/-- Real-valued Proposition 3: for `1 ≤ m`, `fourierEllipsoidReal n m` is compact in `LpReal n`. -/
theorem isCompact_fourierEllipsoidReal (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    IsCompact (fourierEllipsoidReal n m) := by
  have hcl := (isClosed_fourierEllipsoidReal n m).closure_eq
  have hc := (isCompactOperator_diagWeightOpReal n hm).isCompact_closure_image_closedBall 1
  dsimp only [ContinuousLinearMap.coe_coe] at hc
  rwa [← fourierEllipsoidReal_eq_diagWeightOpReal_image, hcl] at hc

private theorem memℓp_of_mem_fourierEllipsoid {n m : ℕ} {c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    (hc : c ∈ fourierEllipsoid n m) :
    Memℓp (fun a ↦ Real.sqrt (sobolevWeight n m a) • c a) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  convert (mem_fourierEllipsoid_iff_summable.1 hc).1 using 1; ext a
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, norm_sqrt_sobolevWeight, mul_pow,
    Real.sq_sqrt (sobolevWeight_nonneg n m a)]

/-- Borel-measurable partial inverse `F⁻¹ : ℓ²(ℤⁿ, ℂ) → TorusSobolev n m` on
`fourierEllipsoid n m` (extended by `0` outside `E`). -/
def invFourierEllipsoid (n m : ℕ) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) : TorusSobolev n m :=
  let _ := Classical.propDecidable (c ∈ fourierEllipsoid n m)
  if hc : c ∈ fourierEllipsoid n m then ⟨c, memℓp_of_mem_fourierEllipsoid hc⟩ else 0

theorem invFourierEllipsoid_mem_sobolevBall {n m : ℕ} {c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2}
    (hc : c ∈ fourierEllipsoid n m) : invFourierEllipsoid n m c ∈ sobolevBall n m := by
  rw [invFourierEllipsoid, dite_eq_left hc, mem_sobolevBall_iff_tsum]
  exact (mem_fourierEllipsoid_iff_summable.1 hc).2

@[simp] theorem fourierTransform_invFourierEllipsoid {n m : ℕ}
    {c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2} (hc : c ∈ fourierEllipsoid n m) :
    fourierTransform n m (invFourierEllipsoid n m c) = c := by
  rw [invFourierEllipsoid, dite_eq_left hc]; ext a; simp

@[simp] theorem invFourierEllipsoid_fourierTransform {n m : ℕ} {f : TorusSobolev n m}
    (hf : f ∈ sobolevBall n m) : invFourierEllipsoid n m (fourierTransform n m f) = f := by
  have hmem : fourierTransform n m f ∈ fourierEllipsoid n m := ⟨f, hf, rfl⟩
  rw [invFourierEllipsoid, dite_eq_left hmem]; ext a; simp

private theorem tendsto_modeBox_sum_single {n m : ℕ} (f : TorusSobolev n m) :
    Tendsto (fun N : ℕ ↦ ∑ a ∈ PeriodicBox.modeBox n N, single n m a (f.coeff a))
      atTop (𝓝 f) := by
  have hhas : Tendsto (fun s : Finset (Fin n → ℤ) ↦ ∑ a ∈ s, single n m a (f.coeff a))
      atTop (𝓝 f) := hasSum_single f
  refine hhas.comp (tendsto_atTop_atTop.2 fun S ↦ ?_)
  have hex (a : Fin n → ℤ) : ∃ N : ℕ, a ∈ PeriodicBox.modeBox n N :=
    ⟨2 * Finset.univ.sup (fun i : Fin n ↦ (a i).natAbs), by
      rw [PeriodicBox.mem_modeBox]; intro i
      have hle := Finset.le_sup (f := fun j : Fin n ↦ (a j).natAbs) (Finset.mem_univ i)
      rw [Nat.mul_div_cancel_left _ two_pos, ← Int.natCast_natAbs]; exact_mod_cast hle⟩
  choose N_a hN_a using hex
  exact ⟨S.sup N_a, fun N hN a ha ↦ PeriodicBox.modeBox_mono ((Finset.le_sup ha).trans hN) (hN_a a)⟩

/-- `invFourierEllipsoid n m` is Borel measurable on `ℓ²(ℤⁿ, ℂ)`. -/
theorem measurable_invFourierEllipsoid (n m : ℕ) : Measurable (invFourierEllipsoid n m) := by
  classical
  let approx : ℕ → lp (fun _ : Fin n → ℤ ↦ ℂ) 2 → TorusSobolev n m := fun N c ↦
    if c ∈ fourierEllipsoid n m then ∑ a ∈ PeriodicBox.modeBox n N, single n m a (c a) else 0
  have hmeas (N : ℕ) : Measurable (approx N) := by
    refine Measurable.ite (measurableSet_fourierEllipsoid n m) ?_ measurable_const
    have hcont : Continuous fun c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 ↦
        ∑ a ∈ PeriodicBox.modeBox n N, single n m a (c a) := by
      refine continuous_finsetSum (PeriodicBox.modeBox n N) fun a _ ↦ ?_
      have heq : (fun c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 ↦ single n m a (c a)) =
          fun c ↦ singleCLM n m a (lp.evalCLM ℂ (fun _ : Fin n → ℤ ↦ ℂ) 2 a c) := by
        ext c b; simp [singleCLM_apply]
      rw [heq]
      exact (singleCLM n m a).continuous.comp
        (lp.evalCLM ℂ (fun _ : Fin n → ℤ ↦ ℂ) 2 a).continuous
    exact hcont.measurable
  refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.2 fun c ↦ ?_)
  by_cases hc : c ∈ fourierEllipsoid n m
  · refine (tendsto_modeBox_sum_single (invFourierEllipsoid n m c)).congr fun N ↦ ?_
    simp only [approx, ite_eq_left hc]
    congr 1; ext a; rw [invFourierEllipsoid, dite_eq_left hc]
  · simp only [approx, ite_eq_right hc, invFourierEllipsoid, dite_eq_right hc]
    exact tendsto_const_nhds

/-- Borel-measurable partial inverse `F⁻¹ : LpReal n → TorusSobolevReal n m` on
`fourierEllipsoidReal n m`. -/
def invFourierEllipsoidReal (n m : ℕ) (c : LpReal n) : TorusSobolevReal n m :=
  let _ := Classical.propDecidable (c ∈ fourierEllipsoidReal n m)
  if hc : c ∈ fourierEllipsoidReal n m then
    ⟨invFourierEllipsoid n m (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2),
      (mem_torusSobolevRealSubmodule_iff n m _).2 fun a ↦ by
        have h1 := fourierTransform_invFourierEllipsoid (mem_fourierEllipsoidReal_iff.1 hc)
        have h_a := congrArg (fun x : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 ↦ x (-a)) h1
        have h_neg := congrArg (fun x : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 ↦ star (x a)) h1
        simp only [fourierTransform_apply] at h_a h_neg
        rw [h_a, h_neg, (mem_lpRealSubmodule_iff n _).1 c.2 a]⟩
  else 0

theorem invFourierEllipsoidReal_mem_sobolevBallReal {n m : ℕ} {c : LpReal n}
    (hc : c ∈ fourierEllipsoidReal n m) : invFourierEllipsoidReal n m c ∈ sobolevBallReal n m := by
  rw [invFourierEllipsoidReal, dite_eq_left hc, mem_sobolevBallReal_iff]
  exact mem_sobolevBall_iff.1
    (invFourierEllipsoid_mem_sobolevBall (mem_fourierEllipsoidReal_iff.1 hc))

@[simp] theorem fourierTransformReal_invFourierEllipsoidReal {n m : ℕ} {c : LpReal n}
    (hc : c ∈ fourierEllipsoidReal n m) :
    fourierTransformReal n m (invFourierEllipsoidReal n m c) = c := by
  apply Subtype.ext
  rw [coe_fourierTransformReal, invFourierEllipsoidReal, dite_eq_left hc]
  exact fourierTransform_invFourierEllipsoid (mem_fourierEllipsoidReal_iff.1 hc)

@[simp] theorem invFourierEllipsoidReal_fourierTransformReal {n m : ℕ} {f : TorusSobolevReal n m}
    (hf : f ∈ sobolevBallReal n m) :
    invFourierEllipsoidReal n m (fourierTransformReal n m f) = f := by
  have hmem : fourierTransformReal n m f ∈ fourierEllipsoidReal n m := ⟨f, hf, rfl⟩
  apply Subtype.ext
  rw [invFourierEllipsoidReal, dite_eq_left hmem]
  change invFourierEllipsoid n m (fourierTransformReal n m f : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) =
    (f : TorusSobolev n m)
  rw [coe_fourierTransformReal]
  exact invFourierEllipsoid_fourierTransform (by simpa [mem_sobolevBall_iff] using hf)

theorem measurable_invFourierEllipsoidReal (n m : ℕ) :
    Measurable (invFourierEllipsoidReal n m) := by
  classical
  have heq : (fun c : LpReal n ↦ (invFourierEllipsoidReal n m c : TorusSobolev n m)) =
      fun c : LpReal n ↦ if c ∈ fourierEllipsoidReal n m then
        invFourierEllipsoid n m (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) else 0 := by
    ext c a; by_cases hc : c ∈ fourierEllipsoidReal n m
    · rw [invFourierEllipsoidReal, dite_eq_left hc, ite_eq_left hc]
    · rw [invFourierEllipsoidReal, dite_eq_right hc, ite_eq_right hc]; rfl
  refine Measurable.subtype_mk ?_
  change Measurable (fun c : LpReal n ↦ (invFourierEllipsoidReal n m c : TorusSobolev n m))
  rw [heq]
  exact Measurable.ite (measurableSet_fourierEllipsoidReal n m)
    ((measurable_invFourierEllipsoid n m).comp measurable_subtype_coe) measurable_const

end IsomorphismAndEllipsoid

/-! ### 2. Monomials and Polynomials on `TorusSobolev` and `ℓ²` -/

section MonomialsAndPolynomials

/-- The monomial `m_a(f) = ∏_{v ∈ a} f.coeff v` of multi-index `a : Multiset (Fin n → ℤ)`. -/
def sobolevMonomial {n m : ℕ} (a : Multiset (Fin n → ℤ)) (f : TorusSobolev n m) : ℂ :=
  (a.map f.coeff).prod

@[simp] theorem sobolevMonomial_zero {n m : ℕ} (f : TorusSobolev n m) :
    sobolevMonomial (0 : Multiset (Fin n → ℤ)) f = 1 := by simp [sobolevMonomial]
@[simp] theorem sobolevMonomial_singleton {n m : ℕ} (v : Fin n → ℤ) (f : TorusSobolev n m) :
    sobolevMonomial ({v} : Multiset (Fin n → ℤ)) f = f.coeff v := by simp [sobolevMonomial]
@[simp] theorem sobolevMonomial_add {n m : ℕ} (a b : Multiset (Fin n → ℤ)) (f : TorusSobolev n m) :
    sobolevMonomial (a + b) f = sobolevMonomial a f * sobolevMonomial b f := by
  simp [sobolevMonomial]
@[simp] theorem sobolevMonomial_cons {n m : ℕ} (v : Fin n → ℤ) (a : Multiset (Fin n → ℤ))
    (f : TorusSobolev n m) :
    sobolevMonomial (v ::ₘ a) f = f.coeff v * sobolevMonomial a f := by simp [sobolevMonomial]

theorem continuous_sobolevMonomial (n m : ℕ) (a : Multiset (Fin n → ℤ)) :
    Continuous (sobolevMonomial (n := n) (m := m) a) := by
  induction a using Multiset.induction_on with
  | empty =>
    have heq : sobolevMonomial (n := n) (m := m) 0 = fun _ ↦ 1 :=
      funext fun _ ↦ sobolevMonomial_zero _
    rw [heq]; exact continuous_const
  | cons v a ih =>
    have heq : sobolevMonomial (n := n) (m := m) (v ::ₘ a) =
        fun f ↦ coeffCLM n m v f * sobolevMonomial a f := by
      ext f; rw [sobolevMonomial_cons, coeffCLM_apply]
    rw [heq]; exact (coeffCLM n m v).continuous.mul ih

theorem sobolevMonomial_eq_prod_mFourierCoeff {n m : ℕ} (a : Multiset (Fin n → ℤ))
    (f : TorusSobolev n m) :
    sobolevMonomial a f = (a.map fun v ↦ UnitAddTorus.mFourierCoeff (toL2 n m f) v).prod := by
  rw [sobolevMonomial]; congr 1
  exact Multiset.map_congr rfl fun v _ ↦ (mFourierCoeff_toL2 n m f v).symm

theorem norm_sobolevMonomial_le_of_mem_sobolevBall {n m : ℕ} (a : Multiset (Fin n → ℤ))
    {f : TorusSobolev n m} (hf : f ∈ sobolevBall n m) : ‖sobolevMonomial a f‖ ≤ 1 := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons v a ih =>
    rw [sobolevMonomial_cons, norm_mul]
    have hv : ‖f.coeff v‖ ≤ 1 :=
      (le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_sqrt.2 (one_le_sobolevWeight n m v))).trans
        ((norm_coeff_le f v).trans (mem_sobolevBall_iff.1 hf))
    exact (mul_le_mul hv ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The Fourier monomial `c^a = ∏_{v ∈ a} c_v` on `ℓ²(ℤⁿ, ℂ)`. -/
def fourierMonomial {n : ℕ} (a : Multiset (Fin n → ℤ))
    (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) : ℂ := (a.map fun v ↦ c v).prod

@[simp] theorem fourierMonomial_zero {n : ℕ} (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    fourierMonomial (0 : Multiset (Fin n → ℤ)) c = 1 := by simp [fourierMonomial]
@[simp] theorem fourierMonomial_singleton {n : ℕ} (v : Fin n → ℤ)
    (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    fourierMonomial ({v} : Multiset (Fin n → ℤ)) c = c v := by simp [fourierMonomial]
@[simp] theorem fourierMonomial_add {n : ℕ} (a b : Multiset (Fin n → ℤ))
    (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    fourierMonomial (a + b) c = fourierMonomial a c * fourierMonomial b c := by
  simp [fourierMonomial]
@[simp] theorem fourierMonomial_cons {n : ℕ} (v : Fin n → ℤ) (a : Multiset (Fin n → ℤ))
    (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    fourierMonomial (v ::ₘ a) c = c v * fourierMonomial a c := by simp [fourierMonomial]
@[simp] theorem fourierMonomial_fourierTransform {n m : ℕ} (a : Multiset (Fin n → ℤ))
    (f : TorusSobolev n m) :
    fourierMonomial a (fourierTransform n m f) = sobolevMonomial a f := by
  simp [fourierMonomial, sobolevMonomial]

theorem continuous_fourierMonomial (n : ℕ) (a : Multiset (Fin n → ℤ)) :
    Continuous (fourierMonomial (n := n) a) := by
  induction a using Multiset.induction_on with
  | empty =>
    have heq : fourierMonomial (n := n) 0 = fun _ ↦ 1 := funext fun _ ↦ fourierMonomial_zero _
    rw [heq]; exact continuous_const
  | cons v a ih =>
    have heq : fourierMonomial (n := n) (v ::ₘ a) =
        fun c ↦ lp.evalCLM ℂ (fun _ : Fin n → ℤ ↦ ℂ) 2 v c * fourierMonomial a c :=
      funext fun _ ↦ fourierMonomial_cons _ _ _
    rw [heq]; exact (lp.evalCLM ℂ (fun _ : Fin n → ℤ ↦ ℂ) 2 v).continuous.mul ih

/-- Complex polynomials in the Sobolev Fourier coefficients. -/
abbrev SobolevPoly (n : ℕ) := Finsupp (Multiset (Fin n → ℤ)) ℂ

/-- Evaluation `p(f) = ∑_{a ∈ spt p} p_a m_a(f)` on `TorusSobolev n m`. -/
def evalPoly {n m : ℕ} (p : SobolevPoly n) (f : TorusSobolev n m) : ℂ :=
  p.sum fun a z ↦ z * sobolevMonomial a f

theorem evalPoly_def {n m : ℕ} (p : SobolevPoly n) (f : TorusSobolev n m) :
    evalPoly p f = p.sum fun a z ↦ z * sobolevMonomial a f := by rfl
@[simp] theorem evalPoly_zero {n m : ℕ} (f : TorusSobolev n m) :
    evalPoly (0 : SobolevPoly n) f = 0 := by simp [evalPoly]
@[simp] theorem evalPoly_single {n m : ℕ} (a : Multiset (Fin n → ℤ)) (z : ℂ)
    (f : TorusSobolev n m) : evalPoly (Finsupp.single a z) f = z * sobolevMonomial a f := by
  simp [evalPoly]
@[simp] theorem evalPoly_add {n m : ℕ} (p q : SobolevPoly n) (f : TorusSobolev n m) :
    evalPoly (p + q) f = evalPoly p f + evalPoly q f := by
  simp [evalPoly, Finsupp.sum_add_index', add_mul]
@[simp] theorem evalPoly_smul {n m : ℕ} (c : ℂ) (p : SobolevPoly n) (f : TorusSobolev n m) :
    evalPoly (c • p) f = c * evalPoly p f := by
  simp [evalPoly, Finsupp.sum_smul_index', Finsupp.mul_sum, mul_assoc]

theorem continuous_evalPoly {n m : ℕ} (p : SobolevPoly n) : Continuous (evalPoly (m := m) p) := by
  classical
  have heq : evalPoly (m := m) p = fun f ↦ ∑ a ∈ p.support, p a * sobolevMonomial a f := by
    ext f; rw [evalPoly, Finsupp.sum]
  rw [heq]
  exact continuous_finsetSum _ fun a _ ↦ continuous_const.mul (continuous_sobolevMonomial n m a)

/-- Evaluation `p(c) = ∑_{a ∈ spt p} p_a c^a` on `ℓ²(ℤⁿ, ℂ)`. -/
def evalFourierPoly {n : ℕ} (p : SobolevPoly n) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) : ℂ :=
  p.sum fun a z ↦ z * fourierMonomial a c

theorem evalFourierPoly_def {n : ℕ} (p : SobolevPoly n) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    evalFourierPoly p c = p.sum fun a z ↦ z * fourierMonomial a c := by rfl
@[simp] theorem evalFourierPoly_zero {n : ℕ} (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    evalFourierPoly (0 : SobolevPoly n) c = 0 := by simp [evalFourierPoly]
@[simp] theorem evalFourierPoly_single {n : ℕ} (a : Multiset (Fin n → ℤ)) (z : ℂ)
    (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    evalFourierPoly (Finsupp.single a z) c = z * fourierMonomial a c := by simp [evalFourierPoly]
@[simp] theorem evalFourierPoly_add {n : ℕ} (p q : SobolevPoly n)
    (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    evalFourierPoly (p + q) c = evalFourierPoly p c + evalFourierPoly q c := by
  simp [evalFourierPoly, Finsupp.sum_add_index', add_mul]
@[simp] theorem evalFourierPoly_smul {n : ℕ} (z : ℂ) (p : SobolevPoly n)
    (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    evalFourierPoly (z • p) c = z * evalFourierPoly p c := by
  simp [evalFourierPoly, Finsupp.sum_smul_index', Finsupp.mul_sum, mul_assoc]
@[simp] theorem evalFourierPoly_fourierTransform {n m : ℕ} (p : SobolevPoly n)
    (f : TorusSobolev n m) : evalFourierPoly p (fourierTransform n m f) = evalPoly p f := by
  simp [evalFourierPoly, evalPoly]

theorem continuous_evalFourierPoly {n : ℕ} (p : SobolevPoly n) :
    Continuous (evalFourierPoly p) := by
  classical
  have heq : evalFourierPoly p = fun c ↦ ∑ a ∈ p.support, p a * fourierMonomial a c := by
    ext c; rw [evalFourierPoly, Finsupp.sum]
  rw [heq]
  exact continuous_finsetSum _ fun a _ ↦ continuous_const.mul (continuous_fourierMonomial n a)

/-- The algebraic degree `d(p) = max_{a ∈ spt p} d_a` of a `SobolevPoly n`. -/
def SobolevPoly.algebraicDegree {n : ℕ} (p : SobolevPoly n) : ℕ :=
  p.support.sup Papers.arxiv_2401_07734.algebraicDegree
theorem SobolevPoly.algebraicDegree_def {n : ℕ} (p : SobolevPoly n) :
    p.algebraicDegree = p.support.sup Papers.arxiv_2401_07734.algebraicDegree := by rfl
@[simp] theorem SobolevPoly.algebraicDegree_zero {n : ℕ} :
    SobolevPoly.algebraicDegree (0 : SobolevPoly n) = 0 := by simp [SobolevPoly.algebraicDegree]
@[simp] theorem SobolevPoly.algebraicDegree_single {n : ℕ} (a : Multiset (Fin n → ℤ))
    {z : ℂ} (hz : z ≠ 0) :
    SobolevPoly.algebraicDegree (Finsupp.single a z) =
      Papers.arxiv_2401_07734.algebraicDegree a := by
  simp [SobolevPoly.algebraicDegree, Finsupp.support_single, hz]

/-- The harmonic degree `δ(p) = max_{a ∈ spt p} δ_a` of a `SobolevPoly n`. -/
def SobolevPoly.harmonicDegree {n : ℕ} (p : SobolevPoly n) : ℕ :=
  p.support.sup Papers.arxiv_2401_07734.harmonicDegree
theorem SobolevPoly.harmonicDegree_def {n : ℕ} (p : SobolevPoly n) :
    p.harmonicDegree = p.support.sup Papers.arxiv_2401_07734.harmonicDegree := by rfl
@[simp] theorem SobolevPoly.harmonicDegree_zero {n : ℕ} :
    SobolevPoly.harmonicDegree (0 : SobolevPoly n) = 0 := by simp [SobolevPoly.harmonicDegree]
@[simp] theorem SobolevPoly.harmonicDegree_single {n : ℕ} (a : Multiset (Fin n → ℤ))
    {z : ℂ} (hz : z ≠ 0) :
    SobolevPoly.harmonicDegree (Finsupp.single a z) =
      Papers.arxiv_2401_07734.harmonicDegree a := by
  simp [SobolevPoly.harmonicDegree, Finsupp.support_single, hz]

end MonomialsAndPolynomials

/-! ### 3. Radon Measures, Moments, Moment Cones, and Proposition 4 (`prop:mpe`) -/

section MomentsAndCones

theorem radon_of_isFiniteMeasure_torusSobolev {n m : ℕ} (μ : Measure (TorusSobolev n m))
    [IsFiniteMeasure μ] : μ.InnerRegular ∧ IsLocallyFiniteMeasure μ :=
  ⟨inferInstance, inferInstance⟩

theorem radon_of_isFiniteMeasure_lp {n : ℕ} (ν : Measure (lp (fun _ : Fin n → ℤ ↦ ℂ) 2))
    [IsFiniteMeasure ν] : ν.InnerRegular ∧ IsLocallyFiniteMeasure ν := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :=
    lp.separableSpace ENNReal.ofNat_ne_top
  exact ⟨inferInstance, inferInstance⟩

/-- The Sobolev moment `y_a = ∫_B m_a(f) dμ(f)` of a Borel measure `μ` on `TorusSobolev n m`. -/
def sobolevMoment {n m : ℕ} (μ : Measure (TorusSobolev n m)) (a : Multiset (Fin n → ℤ)) : ℂ :=
  ∫ f in sobolevBall n m, sobolevMonomial a f ∂μ

theorem sobolevMoment_def {n m : ℕ} (μ : Measure (TorusSobolev n m)) (a : Multiset (Fin n → ℤ)) :
    sobolevMoment μ a = ∫ f in sobolevBall n m, sobolevMonomial a f ∂μ := by rfl

/-- The Fourier moment `∫_E c^a dν(c)` of a Borel measure `ν` on `ℓ²(ℤⁿ, ℂ)`. -/
def fourierMoment {n : ℕ} (m : ℕ) (ν : Measure (lp (fun _ : Fin n → ℤ ↦ ℂ) 2))
    (a : Multiset (Fin n → ℤ)) : ℂ :=
  ∫ c in fourierEllipsoid n m, fourierMonomial a c ∂ν

theorem fourierMoment_def {n : ℕ} (m : ℕ) (ν : Measure (lp (fun _ : Fin n → ℤ ↦ ℂ) 2))
    (a : Multiset (Fin n → ℤ)) :
    fourierMoment m ν a = ∫ c in fourierEllipsoid n m, fourierMonomial a c ∂ν := by rfl

private theorem restrict_eq_self_of_compl_eq_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {s : Set α} (hs : μ sᶜ = 0) : μ.restrict s = μ :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hs)

/-- Forward pushforward moment identity. -/
theorem sobolevMoment_eq_fourierMoment_map {n m : ℕ} {μ : Measure (TorusSobolev n m)}
    (hμ : μ (sobolevBall n m)ᶜ = 0) (a : Multiset (Fin n → ℤ)) :
    Measure.map (fourierTransform n m) μ (fourierEllipsoid n m)ᶜ = 0 ∧
      fourierMoment m (Measure.map (fourierTransform n m) μ) a = sobolevMoment μ a := by
  let F := fourierTransform n m; let ν := Measure.map F μ
  have hν_supp : ν (fourierEllipsoid n m)ᶜ = 0 := by
    rw [Measure.map_apply F.continuous.measurable (measurableSet_fourierEllipsoid n m).compl]
    refine le_antisymm ?_ bot_le; rw [← hμ]; exact measure_mono fun f hf hB ↦ hf ⟨f, hB, rfl⟩
  refine ⟨hν_supp, ?_⟩
  rw [fourierMoment, sobolevMoment, restrict_eq_self_of_compl_eq_zero ν hν_supp,
    restrict_eq_self_of_compl_eq_zero μ hμ,
    integral_map F.continuous.measurable.aemeasurable
      (continuous_fourierMonomial n a).aestronglyMeasurable]
  simp only [F, fourierMonomial_fourierTransform]

/-- Backward pushforward moment identity. -/
theorem fourierMoment_eq_sobolevMoment_map {n m : ℕ}
    {ν : Measure (lp (fun _ : Fin n → ℤ ↦ ℂ) 2)}
    (hν : ν (fourierEllipsoid n m)ᶜ = 0) (a : Multiset (Fin n → ℤ)) :
    Measure.map (invFourierEllipsoid n m) ν (sobolevBall n m)ᶜ = 0 ∧
      sobolevMoment (Measure.map (invFourierEllipsoid n m) ν) a = fourierMoment m ν a := by
  let G := invFourierEllipsoid n m; let μ := Measure.map G ν
  have hG : Measurable G := measurable_invFourierEllipsoid n m
  have hμ_supp : μ (sobolevBall n m)ᶜ = 0 := by
    rw [Measure.map_apply hG (measurableSet_sobolevBall n m).compl]
    refine le_antisymm ?_ bot_le; rw [← hν]
    exact measure_mono fun c hc hE ↦ hc (invFourierEllipsoid_mem_sobolevBall hE)
  refine ⟨hμ_supp, ?_⟩
  rw [sobolevMoment, fourierMoment, restrict_eq_self_of_compl_eq_zero μ hμ_supp,
    restrict_eq_self_of_compl_eq_zero ν hν,
    integral_map hG.aemeasurable (continuous_sobolevMonomial n m a).aestronglyMeasurable]
  refine integral_congr_ae ?_; filter_upwards [ae_iff.2 hν] with c hc
  rw [← fourierMonomial_fourierTransform a (G c), fourierTransform_invFourierEllipsoid hc]

/-- **The Sobolev moment cone**:
`C(A) = {(y_a)_{a ∈ A} : y_a = ∫_B m_a(f) dμ(f)}`. -/
def sobolevMomentCone (n m N : ℕ) (A : Fin N → Multiset (Fin n → ℤ)) : Set (Fin N → ℂ) :=
  {y : Fin N → ℂ | ∃ (μ : Measure (TorusSobolev n m)) (_ : IsFiniteMeasure μ),
    μ (sobolevBall n m)ᶜ = 0 ∧ ∀ i : Fin N, y i = sobolevMoment μ (A i)}

@[simp] theorem mem_sobolevMomentCone_iff {n m N : ℕ} {A : Fin N → Multiset (Fin n → ℤ)}
    {y : Fin N → ℂ} :
    y ∈ sobolevMomentCone n m N A ↔
      ∃ (μ : Measure (TorusSobolev n m)) (_ : IsFiniteMeasure μ),
        μ (sobolevBall n m)ᶜ = 0 ∧ ∀ i : Fin N, y i = sobolevMoment μ (A i) := by rfl

/-- **The Fourier moment cone**:
`{(y_a)_{a ∈ A} : y_a = ∫_E c^a dν(c)}`. -/
def fourierMomentCone (n m N : ℕ) (A : Fin N → Multiset (Fin n → ℤ)) : Set (Fin N → ℂ) :=
  {y : Fin N → ℂ | ∃ (ν : Measure (lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) (_ : IsFiniteMeasure ν),
    ν (fourierEllipsoid n m)ᶜ = 0 ∧ ∀ i : Fin N, y i = fourierMoment m ν (A i)}

@[simp] theorem mem_fourierMomentCone_iff {n m N : ℕ} {A : Fin N → Multiset (Fin n → ℤ)}
    {y : Fin N → ℂ} :
    y ∈ fourierMomentCone n m N A ↔
      ∃ (ν : Measure (lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) (_ : IsFiniteMeasure ν),
        ν (fourierEllipsoid n m)ᶜ = 0 ∧ ∀ i : Fin N, y i = fourierMoment m ν (A i) := by rfl

/-- **Proposition 4 (`\label{prop:mpe}`, general index set)**: solvability equivalence between
`\eqref{mp}` and `\eqref{mpe}`. -/
theorem exists_sobolevMoment_measure_iff_fourier {n m : ℕ} {ι : Type*}
    (A : ι → Multiset (Fin n → ℤ)) (y : ι → ℂ) :
    (∃ (μ : Measure (TorusSobolev n m)) (_ : IsFiniteMeasure μ),
      μ (sobolevBall n m)ᶜ = 0 ∧ ∀ i : ι, y i = sobolevMoment μ (A i)) ↔
    (∃ (ν : Measure (lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) (_ : IsFiniteMeasure ν),
      ν (fourierEllipsoid n m)ᶜ = 0 ∧ ∀ i : ι, y i = fourierMoment m ν (A i)) := by
  constructor
  · rintro ⟨μ, _, hμ, hy⟩
    refine ⟨Measure.map (fourierTransform n m) μ, inferInstance,
      (sobolevMoment_eq_fourierMoment_map hμ 0).1, fun i ↦ ?_⟩
    rw [hy i, (sobolevMoment_eq_fourierMoment_map hμ (A i)).2]
  · rintro ⟨ν, _, hν, hy⟩
    refine ⟨Measure.map (invFourierEllipsoid n m) ν, inferInstance,
      (fourierMoment_eq_sobolevMoment_map hν 0).1, fun i ↦ ?_⟩
    rw [hy i, (fourierMoment_eq_sobolevMoment_map hν (A i)).2]

/-- **Proposition 4**: `sobolevMomentCone n m N A = fourierMomentCone n m N A`.
-/
theorem sobolevMomentCone_eq_fourierMomentCone (n m N : ℕ) (A : Fin N → Multiset (Fin n → ℤ)) :
    sobolevMomentCone n m N A = fourierMomentCone n m N A :=
  Set.ext fun y ↦ exists_sobolevMoment_measure_iff_fourier A y

private theorem integrableOn_sobolevMonomial_ball {n m : ℕ} (μ : Measure (TorusSobolev n m))
    [IsFiniteMeasure μ] (a : Multiset (Fin n → ℤ)) :
    IntegrableOn (sobolevMonomial a) (sobolevBall n m) μ := by
  have : IsFiniteMeasure (μ.restrict (sobolevBall n m)) := inferInstance
  refine Integrable.of_bound (continuous_sobolevMonomial n m a).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem (measurableSet_sobolevBall n m)] with f hf
  exact norm_sobolevMonomial_le_of_mem_sobolevBall a hf

theorem zero_mem_sobolevMomentCone (n m N : ℕ) (A : Fin N → Multiset (Fin n → ℤ)) :
    0 ∈ sobolevMomentCone n m N A :=
  ⟨0, inferInstance, by simp, fun i ↦ by simp [sobolevMoment]⟩

theorem add_mem_sobolevMomentCone {n m N : ℕ} {A : Fin N → Multiset (Fin n → ℤ)}
    {x y : Fin N → ℂ} (hx : x ∈ sobolevMomentCone n m N A)
    (hy : y ∈ sobolevMomentCone n m N A) : x + y ∈ sobolevMomentCone n m N A := by
  rcases hx with ⟨μ₁, _, hμ₁, hx⟩; rcases hy with ⟨μ₂, _, hμ₂, hy⟩
  refine ⟨μ₁ + μ₂, inferInstance, by simp [hμ₁, hμ₂], fun i ↦ ?_⟩
  simp only [Pi.add_apply, hx i, hy i, sobolevMoment, Measure.restrict_add]
  exact (integral_add_measure (integrableOn_sobolevMonomial_ball μ₁ (A i))
    (integrableOn_sobolevMonomial_ball μ₂ (A i))).symm

theorem smul_mem_sobolevMomentCone {n m N : ℕ} {A : Fin N → Multiset (Fin n → ℤ)}
    {r : ℝ} (hr : 0 ≤ r) {y : Fin N → ℂ} (hy : y ∈ sobolevMomentCone n m N A) :
    r • y ∈ sobolevMomentCone n m N A := by
  rcases hy with ⟨μ, _, hμ, hy⟩
  have hfin' : IsFiniteMeasure (ENNReal.ofReal r • μ) :=
    ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)]⟩
  refine ⟨ENNReal.ofReal r • μ, hfin', by simp [hμ], fun i ↦ ?_⟩
  simp only [Pi.smul_apply, hy i, sobolevMoment, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal hr, Complex.real_smul]

/-- Real-valued Sobolev moment on `TorusSobolevReal n m`. -/
def sobolevMomentReal {n m : ℕ} (μ : Measure (TorusSobolevReal n m))
    (a : Multiset (Fin n → ℤ)) : ℂ :=
  ∫ f in sobolevBallReal n m, sobolevMonomial a (f : TorusSobolev n m) ∂μ

theorem sobolevMomentReal_def {n m : ℕ} (μ : Measure (TorusSobolevReal n m))
    (a : Multiset (Fin n → ℤ)) :
    sobolevMomentReal μ a =
      ∫ f in sobolevBallReal n m, sobolevMonomial a (f : TorusSobolev n m) ∂μ := by rfl

/-- Real-valued Fourier moment on `LpReal n`. -/
def fourierMomentReal {n : ℕ} (m : ℕ) (ν : Measure (LpReal n))
    (a : Multiset (Fin n → ℤ)) : ℂ :=
  ∫ c in fourierEllipsoidReal n m, fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂ν

theorem fourierMomentReal_def {n : ℕ} (m : ℕ) (ν : Measure (LpReal n))
    (a : Multiset (Fin n → ℤ)) :
    fourierMomentReal m ν a =
      ∫ c in fourierEllipsoidReal n m, fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂ν :=
  by rfl

/-- Real-valued Sobolev moment cone on `TorusSobolevReal n m`. -/
def sobolevMomentConeReal (n m N : ℕ) (A : Fin N → Multiset (Fin n → ℤ)) : Set (Fin N → ℂ) :=
  {y : Fin N → ℂ | ∃ (μ : Measure (TorusSobolevReal n m)) (_ : IsFiniteMeasure μ),
    μ (sobolevBallReal n m)ᶜ = 0 ∧ ∀ i : Fin N, y i = sobolevMomentReal μ (A i)}

@[simp] theorem mem_sobolevMomentConeReal_iff {n m N : ℕ} {A : Fin N → Multiset (Fin n → ℤ)}
    {y : Fin N → ℂ} :
    y ∈ sobolevMomentConeReal n m N A ↔
      ∃ (μ : Measure (TorusSobolevReal n m)) (_ : IsFiniteMeasure μ),
        μ (sobolevBallReal n m)ᶜ = 0 ∧ ∀ i : Fin N, y i = sobolevMomentReal μ (A i) := by rfl

/-- Real-valued Fourier moment cone on `LpReal n`. -/
def fourierMomentConeReal (n m N : ℕ) (A : Fin N → Multiset (Fin n → ℤ)) : Set (Fin N → ℂ) :=
  {y : Fin N → ℂ | ∃ (ν : Measure (LpReal n)) (_ : IsFiniteMeasure ν),
    ν (fourierEllipsoidReal n m)ᶜ = 0 ∧ ∀ i : Fin N, y i = fourierMomentReal m ν (A i)}

@[simp] theorem mem_fourierMomentConeReal_iff {n m N : ℕ} {A : Fin N → Multiset (Fin n → ℤ)}
    {y : Fin N → ℂ} :
    y ∈ fourierMomentConeReal n m N A ↔
      ∃ (ν : Measure (LpReal n)) (_ : IsFiniteMeasure ν),
        ν (fourierEllipsoidReal n m)ᶜ = 0 ∧ ∀ i : Fin N, y i = fourierMomentReal m ν (A i) := by
  rfl

theorem sobolevMomentReal_eq_fourierMomentReal_map {n m : ℕ} {μ : Measure (TorusSobolevReal n m)}
    (hμ : μ (sobolevBallReal n m)ᶜ = 0) (a : Multiset (Fin n → ℤ)) :
    Measure.map (fourierTransformReal n m) μ (fourierEllipsoidReal n m)ᶜ = 0 ∧
      fourierMomentReal m (Measure.map (fourierTransformReal n m) μ) a = sobolevMomentReal μ a := by
  let F := fourierTransformReal n m; let ν := Measure.map F μ
  have hν_supp : ν (fourierEllipsoidReal n m)ᶜ = 0 := by
    rw [Measure.map_apply F.continuous.measurable (measurableSet_fourierEllipsoidReal n m).compl]
    refine le_antisymm ?_ bot_le; rw [← hμ]; exact measure_mono fun f hf hB ↦ hf ⟨f, hB, rfl⟩
  refine ⟨hν_supp, ?_⟩
  rw [fourierMomentReal, sobolevMomentReal, restrict_eq_self_of_compl_eq_zero ν hν_supp,
    restrict_eq_self_of_compl_eq_zero μ hμ,
    integral_map (f := fun c : LpReal n ↦ fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2))
      F.continuous.measurable.aemeasurable
      ((continuous_fourierMonomial n a).comp continuous_subtype_val).aestronglyMeasurable]
  simp only [F, coe_fourierTransformReal, fourierMonomial_fourierTransform]

theorem fourierMomentReal_eq_sobolevMomentReal_map {n m : ℕ} {ν : Measure (LpReal n)}
    (hν : ν (fourierEllipsoidReal n m)ᶜ = 0) (a : Multiset (Fin n → ℤ)) :
    Measure.map (invFourierEllipsoidReal n m) ν (sobolevBallReal n m)ᶜ = 0 ∧
      sobolevMomentReal (Measure.map (invFourierEllipsoidReal n m) ν) a =
        fourierMomentReal m ν a := by
  let G := invFourierEllipsoidReal n m; let μ := Measure.map G ν
  have hG : Measurable G := measurable_invFourierEllipsoidReal n m
  have hμ_supp : μ (sobolevBallReal n m)ᶜ = 0 := by
    rw [Measure.map_apply hG (measurableSet_sobolevBallReal n m).compl]
    refine le_antisymm ?_ bot_le; rw [← hν]
    exact measure_mono fun c hc hE ↦ hc (invFourierEllipsoidReal_mem_sobolevBallReal hE)
  refine ⟨hμ_supp, ?_⟩
  rw [sobolevMomentReal, fourierMomentReal, restrict_eq_self_of_compl_eq_zero μ hμ_supp,
    restrict_eq_self_of_compl_eq_zero ν hν,
    integral_map (f := fun f : TorusSobolevReal n m ↦ sobolevMonomial a (f : TorusSobolev n m))
      hG.aemeasurable
      ((continuous_sobolevMonomial n m a).comp continuous_subtype_val).aestronglyMeasurable]
  refine integral_congr_ae ?_; filter_upwards [ae_iff.2 hν] with c hc
  rw [← fourierMonomial_fourierTransform a ((G c : TorusSobolevReal n m) : TorusSobolev n m),
    ← coe_fourierTransformReal, fourierTransformReal_invFourierEllipsoidReal hc]

/-- Real-valued Proposition 4: `sobolevMomentConeReal = fourierMomentConeReal`.
-/
theorem sobolevMomentConeReal_eq_fourierMomentConeReal (n m N : ℕ)
    (A : Fin N → Multiset (Fin n → ℤ)) :
    sobolevMomentConeReal n m N A = fourierMomentConeReal n m N A := by
  ext y; constructor
  · rintro ⟨μ, _, hμ, hy⟩
    refine ⟨Measure.map (fourierTransformReal n m) μ, inferInstance,
      (sobolevMomentReal_eq_fourierMomentReal_map hμ 0).1, fun i ↦ ?_⟩
    rw [hy i, (sobolevMomentReal_eq_fourierMomentReal_map hμ (A i)).2]
  · rintro ⟨ν, _, hν, hy⟩
    refine ⟨Measure.map (invFourierEllipsoidReal n m) ν, inferInstance,
      (fourierMomentReal_eq_sobolevMomentReal_map hν 0).1, fun i ↦ ?_⟩
    rw [hy i, (fourierMomentReal_eq_sobolevMomentReal_map hν (A i)).2]

end MomentsAndCones

/-! ### 4. Example 1 and Non-Vacuity Witness -/

section ExampleOne

/-- Multi-index `∅` in Example 1. -/
def exampleIndex0 : Multiset (Fin 2 → ℤ) := 0
/-- Multi-index `{(0, 0)}` in Example 1. -/
def exampleIndex1 : Multiset (Fin 2 → ℤ) := {![0, 0]}
/-- Multi-index `{(0, 0), (0, 0)}` in Example 1. -/
def exampleIndex2 : Multiset (Fin 2 → ℤ) := {![0, 0], ![0, 0]}
/-- Multi-index `{(1, 0), (0, -1), (0, -1)}` in Example 1. -/
def exampleIndex3 : Multiset (Fin 2 → ℤ) := {![1, 0], ![0, -1], ![0, -1]}

theorem algebraicDegree_exampleIndex0 : algebraicDegree exampleIndex0 = 0 := by simp [exampleIndex0]
theorem algebraicDegree_exampleIndex1 : algebraicDegree exampleIndex1 = 1 := by simp [exampleIndex1]
theorem algebraicDegree_exampleIndex2 : algebraicDegree exampleIndex2 = 2 := by
  simp [exampleIndex2, algebraicDegree_def]
theorem algebraicDegree_exampleIndex3 : algebraicDegree exampleIndex3 = 3 := by
  simp [exampleIndex3, algebraicDegree_def]
theorem harmonicDegree_exampleIndex0 : harmonicDegree exampleIndex0 = 0 := by simp [exampleIndex0]
theorem harmonicDegree_exampleIndex1 : harmonicDegree exampleIndex1 = 0 := by
  simp [exampleIndex1, Fin.forall_fin_two]
theorem harmonicDegree_exampleIndex2 : harmonicDegree exampleIndex2 = 0 := by
  simp [exampleIndex2, harmonicDegree_def, Fin.forall_fin_two]
theorem harmonicDegree_exampleIndex3 : harmonicDegree exampleIndex3 = 1 := by
  rw [exampleIndex3, harmonicDegree_def]
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro v hv
    simp only [Multiset.mem_toFinset, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [Finset.sup_le_iff, Fin.forall_fin_two]
  · refine (Finset.le_sup (f := fun i : Fin 2 ↦ ((![1, 0] : Fin 2 → ℤ) i).natAbs)
      (Finset.mem_univ 0)).trans ?_
    exact Finset.le_sup (f := fun v : Fin 2 → ℤ ↦ Finset.univ.sup fun i ↦ (v i).natAbs)
      (Multiset.mem_toFinset.2 (by simp))

theorem sobolevMoment_exampleIndex0 {m : ℕ} (μ : Measure (TorusSobolev 2 m)) :
    sobolevMoment μ exampleIndex0 = (μ.real (sobolevBall 2 m) : ℂ) := by
  simp [sobolevMoment, exampleIndex0]
theorem sobolevMoment_exampleIndex1 {m : ℕ} (μ : Measure (TorusSobolev 2 m)) :
    sobolevMoment μ exampleIndex1 =
      ∫ f in sobolevBall 2 m, UnitAddTorus.mFourierCoeff (toL2 2 m f) ![0, 0] ∂μ := by
  simp [sobolevMoment, exampleIndex1]
theorem sobolevMoment_exampleIndex2 {m : ℕ} (μ : Measure (TorusSobolev 2 m)) :
    sobolevMoment μ exampleIndex2 =
      ∫ f in sobolevBall 2 m, UnitAddTorus.mFourierCoeff (toL2 2 m f) ![0, 0] ^ 2 ∂μ := by
  simp [sobolevMoment, exampleIndex2, sq]
theorem sobolevMoment_exampleIndex3 {m : ℕ} (μ : Measure (TorusSobolev 2 m)) :
    sobolevMoment μ exampleIndex3 =
      ∫ f in sobolevBall 2 m,
        UnitAddTorus.mFourierCoeff (toL2 2 m f) ![1, 0] *
          UnitAddTorus.mFourierCoeff (toL2 2 m f) ![0, -1] ^ 2 ∂μ := by
  simp [sobolevMoment, exampleIndex3, Multiset.insert_eq_cons, sq]

/-- Non-vacuity witness on `H¹(T²)`: a concrete Dirac moment vector in `sobolevMomentCone 2 1 4`.
-/
theorem exampleOne_dirac_mem_momentCones :
    let f₀ : TorusSobolev 2 1 :=
      (1 / 2 : ℂ) • single 2 1 ![1, 0] 1 + (1 / 2 : ℂ) • single 2 1 ![0, -1] 1
    let A : Fin 4 → Multiset (Fin 2 → ℤ) :=
      ![exampleIndex0, exampleIndex1, exampleIndex2, exampleIndex3]
    let y : Fin 4 → ℂ := ![(1 : ℂ), 0, 0, (1 / 8 : ℂ)]
    f₀ ∈ sobolevBall 2 1 ∧ y ∈ sobolevMomentCone 2 1 4 A ∧ y ∈ fourierMomentCone 2 1 4 A := by
  intro f₀ A y
  have hw10 : sobolevWeight 2 1 ![1, 0] = 2 := by
    simp [sobolevWeight_def, Fin.sum_univ_two]; norm_num
  have hw01 : sobolevWeight 2 1 ![0, -1] = 2 := by
    simp [sobolevWeight_def, Fin.sum_univ_two]; norm_num
  have hne : (![1, 0] : Fin 2 → ℤ) ≠ ![0, -1] := by
    intro h; have := congrFun h 0; norm_num at this
  have hcoeff (a : Fin 2 → ℤ) :
      f₀.coeff a = (if a = ![1, 0] then (1 / 2 : ℂ) else 0) +
        (if a = ![0, -1] then (1 / 2 : ℂ) else 0) := by simp [f₀, single_coeff]
  have hf₀_norm : ‖f₀‖ ^ 2 = 1 := by
    rw [norm_sq_eq_tsum_weighted]
    have hsum : (∑' a : Fin 2 → ℤ, sobolevWeight 2 1 a * ‖f₀.coeff a‖ ^ 2) =
        ∑ a ∈ ({![1, 0], ![0, -1]} : Finset (Fin 2 → ℤ)),
          sobolevWeight 2 1 a * ‖f₀.coeff a‖ ^ 2 := by
      refine tsum_eq_sum fun a ha ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha; simp [hcoeff a, ha.1, ha.2]
    rw [hsum, Finset.sum_pair hne, hw10, hw01, hcoeff ![1, 0], hcoeff ![0, -1]]
    simp only [↓reduceIte, hne, hne.symm, add_zero, zero_add]
    have h2 : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by
      rw [one_div, norm_inv, Complex.norm_ofNat, inv_pow]; norm_num
    rw [h2]; norm_num
  have hf₀_ball : f₀ ∈ sobolevBall 2 1 := by rw [mem_sobolevBall_iff]; nlinarith [norm_nonneg f₀]
  have hy_cone : y ∈ sobolevMomentCone 2 1 4 A := by
    refine ⟨Measure.dirac f₀, inferInstance, ?_, fun i ↦ ?_⟩
    · rw [Measure.dirac_apply' _ (measurableSet_sobolevBall 2 1).compl]; simp [hf₀_ball]
    · rw [sobolevMoment, restrict_eq_self_of_compl_eq_zero _
          (by rw [Measure.dirac_apply' _ (measurableSet_sobolevBall 2 1).compl]; simp [hf₀_ball]),
        integral_dirac' (sobolevMonomial (A i)) f₀
          (continuous_sobolevMonomial 2 1 (A i)).stronglyMeasurable]
      have hc0 : f₀.coeff ![0, 0] = 0 := by
        have h01 : (![0, 0] : Fin 2 → ℤ) ≠ ![1, 0] := by
          intro h; have := congrFun h 0; norm_num at this
        have h02 : (![0, 0] : Fin 2 → ℤ) ≠ ![0, -1] := by
          intro h; have := congrFun h 1; norm_num at this
        simp [hcoeff ![0, 0], h01, h02]
      have hc1 : f₀.coeff ![1, 0] = (1 / 2 : ℂ) := by simp [hcoeff ![1, 0], hne]
      have hc2 : f₀.coeff ![0, -1] = (1 / 2 : ℂ) := by simp [hcoeff ![0, -1], hne.symm]
      fin_cases i <;>
        simp [A, y, exampleIndex0, exampleIndex1, exampleIndex2, exampleIndex3,
          Multiset.insert_eq_cons, hc0, hc1, hc2]
      norm_num
  exact ⟨hf₀_ball, hy_cone, sobolevMomentCone_eq_fourierMomentCone 2 1 4 A ▸ hy_cone⟩

end ExampleOne

end Papers.arxiv_2401_07734
