module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Héctor A. Chang-Lara, "A Visual Approach to
   the Regularity Theory for Fully Nonlinear Elliptic Equations", arXiv:2401.14638 (v2),
   https://arxiv.org/abs/2401.14638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Pucci
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Papers.arxiv_2401_14638.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2401_14638.Aleksandrov
import Papers.arxiv_2401_14638.Covering
import Papers.arxiv_2401_14638.MeanValue
import Papers.arxiv_2401_14638.MeasureEstimates

/-!
# Section 3: Krylov–Safonov Interior Hölder Regularity for Uniformly Elliptic Equations

This module formalizes the main Krylov–Safonov interior regularity chain of Section 3 of
Héctor A. Chang-Lara, *A Visual Approach to the Regularity Theory for Fully Nonlinear Elliptic
Equations* (`arXiv:2401.14638v2`), using only standard Lean axioms:

- `diminish_distribution` (and `(𝒫⁻_{λ,Λ}(D²u))₊` form `diminish_distribution_pucci`, plus
  `diminish_distribution_decay`): Lemma 3.11 (`lem:dimdist`), diminish of distribution on the unit
  cube via the dyadic decomposition and the localized measure estimate (Corollary 3.10).
- `weak_harnack_elliptic` (and `(𝒫⁻_{λ,Λ}(D²u))₊` form `weak_harnack_elliptic_pucci`):
  Lemma 3.12 (`lem:wharnack`), weak Harnack inequality for nonnegative `C²` supersolutions of the
  minimal Pucci operator.
- `diminish_osc_elliptic`: Lemma 3.6 (`lem:dim_osc2`), one-step diminish of oscillation for
  uniformly elliptic equations.
- `holder_modulus_elliptic`: Lemma 3.5 (`thm:h`), interior Hölder modulus of continuity at the
  origin.
- `interior_holder_elliptic`: Theorem 3.4 (`thm:ihe`), interior weighted Hölder estimate on
  arbitrary open domains.
-/

public section

namespace Papers.arxiv_2401_14638

open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix Topology Pointwise
open Filter MeasureTheory Metric Set TauCeti.PDE

/-! ### Private Auxiliary Lemmas: Hessian Scaling, Continuity, and Measure Rescaling -/

section Helpers

variable {n : ℕ}

/-- Scalar multiplication scales the coordinate Hessian linearly. -/
private lemma hessianMatrix_const_mul {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (c : ℝ) :
    hessianMatrix (fun z => c * u z) x = c • hessianMatrix u x := by
  have hfd1 : fderiv ℝ (fun z => c * u z) =ᶠ[𝓝 x] fun z => c • fderiv ℝ u z := by
    filter_upwards [hu.eventually (by simp)] with z hz
    exact fderiv_const_mul (hz.differentiableAt (by decide)) c
  have hfd2 : fderiv ℝ (fderiv ℝ (fun z => c * u z)) x = c • fderiv ℝ (fderiv ℝ u) x := by
    rw [hfd1.fderiv_eq]
    have hdiff := (hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    exact fderiv_const_smul hdiff c
  ext i j
  simp [hessianMatrix_apply, hfd2]

/-- Subtracting a constant leaves the coordinate Hessian unchanged. -/
private lemma hessianMatrix_sub_const {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (c : ℝ) :
    hessianMatrix (fun z => u z - c) x = hessianMatrix u x := by
  have hfd1 : fderiv ℝ (fun z => u z - c) = fderiv ℝ u := by
    funext z
    exact fderiv_sub_const c
  ext i j
  rw [hessianMatrix_apply, hessianMatrix_apply, hfd1]

/-- Subtracting from a constant negates the coordinate Hessian. -/
private lemma hessianMatrix_const_sub {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (c : ℝ) :
    hessianMatrix (fun z => c - u z) x = -hessianMatrix u x := by
  have hfd1 : fderiv ℝ (fun z => c - u z) = -fderiv ℝ u := by
    funext z; exact fderiv_const_sub c
  ext i j
  rw [hessianMatrix_apply, Matrix.neg_apply, hessianMatrix_apply, hfd1, fderiv_neg]
  simp

/-- Negating a function negates its coordinate Hessian. -/
private lemma hessianMatrix_neg {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    hessianMatrix (fun z => -u z) x = -hessianMatrix u x := by
  simpa only [zero_sub] using hessianMatrix_const_sub (u := u) (x := x) 0

/-- Continuity of `x ↦ pucciMax lam Lam (hessianMatrix u x)` on an open set `U` where
`u ∈ C²(U)`. -/
private lemma continuousOn_pucciMax_hessian {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    ContinuousOn (fun x => pucciMax lam Lam (hessianMatrix u x)) U := by
  refine (continuousOn_pucciMin_hessian hlam hlamLam hU hu.neg).neg.congr fun x _ => ?_
  change _ = -pucciMin lam Lam (hessianMatrix (fun y => -u y) x)
  rw [hessianMatrix_neg, pucciMin_neg hlamLam, neg_neg]

/-- Canonical continuous nonnegative Pucci forcing envelope
`f₀(x) = max(max(𝒫⁻(D²u), 0), max(-𝒫⁺(D²u), 0))`. -/
private noncomputable def pucciEnvelope (lam Lam : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (max (pucciMin lam Lam (hessianMatrix u x)) 0)
    (max (-pucciMax lam Lam (hessianMatrix u x)) 0)

private lemma pucciEnvelope_nonneg {lam Lam : ℝ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ pucciEnvelope lam Lam u x :=
  le_trans (le_max_right _ _) (le_max_left _ _)

private lemma pucciMin_le_pucciEnvelope {lam Lam : ℝ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pucciMin lam Lam (hessianMatrix u x) ≤ pucciEnvelope lam Lam u x :=
  le_trans (le_max_left _ _) (le_max_left _ _)

private lemma neg_pucciEnvelope_le_pucciMax {lam Lam : ℝ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    -pucciEnvelope lam Lam u x ≤ pucciMax lam Lam (hessianMatrix u x) := by
  linarith [le_trans (le_max_left _ _) (le_max_right _ _) (c := pucciEnvelope lam Lam u x)]

private lemma pucciEnvelope_le_of_bounds {lam Lam : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {b : ℝ} (hb : 0 ≤ b)
    (hmin : pucciMin lam Lam (hessianMatrix u x) ≤ b)
    (hmax : -b ≤ pucciMax lam Lam (hessianMatrix u x)) :
    pucciEnvelope lam Lam u x ≤ b :=
  max_le (max_le hmin hb) (max_le (by linarith) hb)

private lemma continuousOn_pucciEnvelope {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    ContinuousOn (pucciEnvelope lam Lam u) U :=
  ((continuousOn_pucciMin_hessian hlam hlamLam hU hu).sup continuousOn_const).sup
    ((continuousOn_pucciMax_hessian hlam hlamLam hU hu).neg.sup continuousOn_const)

/-- Volume of an affine image `z ↦ r • z + x₀` in `ℝ^n`. -/
private lemma volume_image_affine (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    volume ((fun z => r • z + x₀) '' S) = ENNReal.ofReal (r ^ n) * volume S := by
  have htr : (fun z : EuclideanSpace ℝ (Fin n) => r • z + x₀) '' S =
      (fun w => w + x₀) '' (r • S) := by
    ext y; simp only [Set.mem_image, Set.mem_smul_set]
    exact ⟨fun ⟨w, hw, h⟩ => ⟨r • w, ⟨w, hw, rfl⟩, h⟩, fun ⟨_, ⟨w, hw, rfl⟩, h⟩ => ⟨w, hw, h⟩⟩
  rw [htr, image_add_right, measure_preimage_add_right, Measure.addHaar_smul volume r,
    finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr n)]

/-- `L^n` rescaling of `(𝒫⁻_{λ,Λ}(D²u))₊` under affine rescaling `z ↦ u (r • z + x₀)`. -/
private lemma eLpNorm_pucciMin_pos_comp_affine_ball [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) (s : ℝ)
    (hu : ContDiffOn ℝ 2 u (ball x₀ (r * s))) :
    eLpNorm (fun z => max (pucciMin lam Lam (hessianMatrix (fun w => u (r • w + x₀)) z)) 0)
        (ENNReal.ofReal n) (volume.restrict (ball 0 s)) =
      ENNReal.ofReal r *
        eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
          (ENNReal.ofReal n) (volume.restrict (ball x₀ (r * s))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hmeas : AEStronglyMeasurable
      (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
      (volume.restrict (ball x₀ (r * s))) :=
    ((continuousOn_pucciMin_hessian hlam hlamLam isOpen_ball hu).sup
      continuousOn_const).aestronglyMeasurable measurableSet_ball
  have hae : (fun z => max (pucciMin lam Lam (hessianMatrix (fun w => u (r • w + x₀)) z)) 0)
      =ᵐ[volume.restrict (ball 0 s)]
      ((r ^ 2) • fun z => max (pucciMin lam Lam (hessianMatrix u (r • z + x₀))) 0) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hmem : r • z + x₀ ∈ ball x₀ (r * s) := (image_affine_ball x₀ hr s) ▸ ⟨z, hz, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hessianMatrix_comp_affine (hu.contDiffAt (isOpen_ball.mem_nhds hmem)),
      pucciMin_smul_of_nonneg hlamLam (sq_nonneg r),
      mul_max_of_nonneg _ _ (sq_nonneg r), mul_zero]
  rw [eLpNorm_congr_ae hae, eLpNorm_const_smul,
    eLpNorm_comp_affine_ball hn_pos x₀ hr s hmeas, ← mul_assoc,
    Real.eNorm_eq_ofReal (sq_nonneg r), ← ENNReal.ofReal_mul (sq_nonneg r)]
  congr 2
  rw [show -(n : ℝ) / (n : ℝ) = -1 by rw [neg_div, div_self hn_pos.ne'],
    Real.rpow_neg_one, sq, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]

/-- `L^n` scaling of `(𝒫⁻_{λ,Λ}(D²(c * u)))₊` for nonnegative `c`. -/
private lemma eLpNorm_pucciMin_pos_const_mul {lam Lam : ℝ} (hlamLam : lam ≤ Lam)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) {c : ℝ} (hc : 0 ≤ c) (p : ℝ≥0∞) :
    eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix (fun z => c * u z) x)) 0) p
        (volume.restrict U) =
      ENNReal.ofReal c *
        eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0) p (volume.restrict U) := by
  have hae : (fun x => max (pucciMin lam Lam (hessianMatrix (fun z => c * u z) x)) 0)
      =ᵐ[volume.restrict U]
      (c • fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0) := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hessianMatrix_const_mul (hu.contDiffAt (hU.mem_nhds hx)) c,
      pucciMin_smul_of_nonneg hlamLam hc, mul_max_of_nonneg _ _ hc, mul_zero]
  rw [eLpNorm_congr_ae hae, eLpNorm_const_smul, Real.eNorm_eq_ofReal hc]

/-- Openness of `{x ∈ U | c < u x}` when `u` is continuous on an open set `U`. -/
private lemma isOpen_inter_gt {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hu : ContinuousOn u U) (c : ℝ) :
    IsOpen {x ∈ U | c < u x} := by
  rw [Metric.isOpen_iff]
  intro x ⟨hxU, hcx⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hU x hxU
  obtain ⟨r₂, hr₂, hcont⟩ := Metric.continuousWithinAt_iff.1 (hu x hxU) (u x - c) (sub_pos.2 hcx)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy => ?_⟩
  rw [mem_ball] at hy
  have hyU : y ∈ U := hball₁ (lt_of_lt_of_le hy (min_le_left _ _))
  have hdist : |u y - u x| < u x - c := by
    simpa [Real.dist_eq] using hcont hyU (lt_of_lt_of_le hy (min_le_right _ _))
  exact ⟨hyU, by linarith [(abs_lt.1 hdist).1]⟩

/-- Pointwise domination `𝒫⁻_{λ,Λ}(D²u) ≤ f` by nonnegative `f` bounds the `L^n(B_R)` norm of
`(𝒫⁻_{λ,Λ}(D²u))₊` without requiring measurability of `f`. -/
private lemma eLpNorm_pucciMin_pos_le_of_le_ball {lam Lam R : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (ball 0 R))
    (hf_nn : ∀ x ∈ ball 0 R, 0 ≤ f x)
    (hpucci : ∀ x ∈ ball 0 R, pucciMin lam Lam (hessianMatrix u x) ≤ f x) :
    eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
        (ENNReal.ofReal n) (volume.restrict (ball 0 R)) ≤
      eLpNorm f (ENNReal.ofReal n) (volume.restrict (ball 0 R)) := by
  have hmeas : AEStronglyMeasurable
      (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
      (volume.restrict (ball 0 R)) :=
    ((continuousOn_pucciMin_hessian hlam hlamLam isOpen_ball hu_c2).sup
      continuousOn_const).aestronglyMeasurable measurableSet_ball
  refine eLpNorm_mono_ae hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
    abs_of_nonneg (hf_nn x hx)]
  exact max_le (hpucci x hx) (hf_nn x hx)

/-- An open-cube infimum bound `\inf_{Q_3} u ≤ 1` for `u ∈ C²(B_{3√n})` yields a point
`x₀ ∈ \overline{Q_3}` with `u x₀ ≤ 1`. -/
private lemma exists_closedCube_three_le_one_of_sInf_le_one [NeZero n]
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (ball 0 (3 * Real.sqrt n)))
    (hinf : sInf (u '' openCube 0 3) ≤ 1) :
    ∃ x ∈ closedCube (0 : EuclideanSpace ℝ (Fin n)) 3, u x ≤ 1 := by
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos n))
  have hcb_sub : closedCube (0 : EuclideanSpace ℝ (Fin n)) 3 ⊆ ball 0 (3 * Real.sqrt n) :=
    (closedCube_subset_closedBall 0 (by norm_num)).trans (closedBall_subset_ball (by linarith))
  have hcb_ne : (closedCube (0 : EuclideanSpace ℝ (Fin n)) 3).Nonempty :=
    ⟨0, by rw [mem_closedCube_iff]; intro i; simp; norm_num⟩
  obtain ⟨x₀, hx₀_cb, hx₀_min⟩ :=
    (isCompact_closedCube (0 : EuclideanSpace ℝ (Fin n)) (by norm_num)).exists_isMinOn
      hcb_ne (hu_c2.continuousOn.mono hcb_sub)
  have hopen_ne : (u '' openCube (0 : EuclideanSpace ℝ (Fin n)) 3).Nonempty :=
    ⟨u 0, 0, by rw [mem_openCube_iff]; intro i; simp, rfl⟩
  have hle_inf : u x₀ ≤ sInf (u '' openCube (0 : EuclideanSpace ℝ (Fin n)) 3) :=
    le_csInf hopen_ne fun _ ⟨z, hz, hy⟩ => hy ▸ hx₀_min (openCube_subset_closedCube 0 3 hz)
  exact ⟨x₀, hx₀_cb, hle_inf.trans hinf⟩

/-- Monotonicity of infima from `Q_3` to `\overline{Q_3}` for functions nonnegative on
`B_{3√n}`. -/
private lemma sInf_closedCube_three_le_sInf_openCube_three [NeZero n]
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_nn : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 * Real.sqrt n), 0 ≤ u x) :
    sInf (u '' closedCube 0 3) ≤ sInf (u '' openCube 0 3) := by
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos n))
  have hcb_sub : closedCube (0 : EuclideanSpace ℝ (Fin n)) 3 ⊆ ball 0 (3 * Real.sqrt n) :=
    (closedCube_subset_closedBall 0 (by norm_num)).trans (closedBall_subset_ball (by linarith))
  have hbdd : BddBelow (u '' closedCube 0 3) :=
    ⟨0, fun _ ⟨z, hz, hy⟩ => hy ▸ hu_nn z (hcb_sub hz)⟩
  have hopen_ne : (u '' openCube (0 : EuclideanSpace ℝ (Fin n)) 3).Nonempty :=
    ⟨u 0, 0, by rw [mem_openCube_iff]; intro i; simp, rfl⟩
  exact csInf_le_csInf hbdd hopen_ne (image_mono (openCube_subset_closedCube 0 3))

end Helpers

/-! ### Lemma 3.11: Diminish of Distribution -/

section DiminishDistribution

/-- **`(𝒫⁻_{λ,Λ}(D²u))₊` form of Lemma 3.11 (`lem:dimdist`, Diminish of Distribution)**: Given
ellipticity constants `0 < λ ≤ Λ`, there exist `δ, η ∈ (0, 1)` and `M ≥ 1` such that any
nonnegative `u ∈ C²(B_{3√n})` with `‖(𝒫⁻_{λ,Λ}(D²u))₊‖_{L^n(B_{3√n})} ≤ δ` and
`min_{\overline{Q_3}} u ≤ 1` satisfies `η |{u > 1} ∩ Q₁| ≤ |{1 < u ≤ M} ∩ Q₁|`. -/
theorem diminish_distribution_pucci {n : ℕ} [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ δ η M : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < η ∧ η < 1 ∧ 1 ≤ M ∧
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 (3 * Real.sqrt n)) →
        (∀ x ∈ ball 0 (3 * Real.sqrt n), 0 ≤ u x) →
        eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
          (ENNReal.ofReal n) (volume.restrict (ball 0 (3 * Real.sqrt n))) ≤ ENNReal.ofReal δ →
        (∃ x ∈ closedCube 0 3, u x ≤ 1) →
        ENNReal.ofReal η * volume ({x ∈ openCube 0 1 | 1 < u x}) ≤
          volume ({x ∈ openCube 0 1 | 1 < u x ∧ u x ≤ M}) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n)
  have hsq_ge1 : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn_ge1
  have hsq_pos : 0 < Real.sqrt n := lt_of_lt_of_le zero_lt_one hsq_ge1
  set ρ : ℝ := 1 / (6 * Real.sqrt n)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 / 2 := by
    simp only [ρ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨δ₀, η₀, M, hδ₀0, hδ₀1, hη₀0, hη₀1, hM1, hmest⟩ :=
    localized_measure_estimate_pucci (n := n) hlam hlamLam hρ0 hρ1
  set V_half : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2 : ℝ))).toReal
  have hV_vol := volume_ball_pos_and_lt_top (0 : EuclideanSpace ℝ (Fin n))
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hV_pos : 0 < V_half := ENNReal.toReal_pos hV_vol.1.ne' hV_vol.2.ne
  have hV_eq : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2 : ℝ)) = ENNReal.ofReal V_half :=
    (ENNReal.ofReal_toReal hV_vol.2.ne).symm
  have hV_le1 : V_half ≤ 1 := by
    have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2 : ℝ) ⊆ openCube 0 1 := by
      simpa using ball_subset_openCube (0 : EuclideanSpace ℝ (Fin n)) 1
    have hle : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2 : ℝ)) ≤ volume (openCube 0 1) :=
      measure_mono hsub
    rw [hV_eq, volume_openCube 0 zero_le_one, one_pow] at hle
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hle
  set δ : ℝ := δ₀ / (3 * Real.sqrt n)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := lt_of_le_of_lt (div_le_self hδ₀0.le (by linarith)) hδ₀1
  set η : ℝ := η₀ * V_half
  have hη0 : 0 < η := mul_pos hη₀0 hV_pos
  have hη1 : η < 1 := by nlinarith
  refine ⟨δ, η, M, hδ0, hδ1, hη0, hη1, hM1, fun u hu_c2 hu_nn hlp ⟨x_min, hx_cube, hux⟩ => ?_⟩
  let U : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ ball 0 (3 * Real.sqrt n) | 1 < u x}
  have hU_open : IsOpen U := isOpen_inter_gt isOpen_ball hu_c2.continuousOn 1
  have hcube1_sub : closedCube (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ ball 0 (3 * Real.sqrt n) :=
    (closedCube_subset_closedBall 0 zero_le_one).trans (closedBall_subset_ball (by linarith))
  have hopen1_sub : openCube (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ ball 0 (3 * Real.sqrt n) :=
    (openCube_subset_closedCube 0 1).trans hcube1_sub
  have hU_inter : U ∩ openCube 0 1 = {x ∈ openCube 0 1 | 1 < u x} := by
    ext x; simp only [U, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, hgt⟩, hQ⟩ => ⟨hQ, hgt⟩, fun ⟨hQ, hgt⟩ => ⟨⟨hopen1_sub hQ, hgt⟩, hQ⟩⟩
  have hU_inter_M :
      {x : EuclideanSpace ℝ (Fin n) | u x ≤ M} ∩ (U ∩ openCube 0 1) =
        {x ∈ openCube 0 1 | 1 < u x ∧ u x ≤ M} := by
    rw [hU_inter]; ext x; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
  obtain ⟨s, _, hs_par, _, _, _, hs_vol⟩ := dyadic_decomposition_open_subset hU_open
  have hvol_all :
      volume ({x ∈ openCube 0 1 | 1 < u x}) = ∑' p : s, volume (dyadicOpenCube p.1.1 p.1.2.1) := by
    simpa only [univ_inter, hU_inter] using hs_vol Set.univ
  have hvol_M :
      volume ({x ∈ openCube 0 1 | 1 < u x ∧ u x ≤ M}) =
        ∑' p : s, volume ({x : EuclideanSpace ℝ (Fin n) | u x ≤ M} ∩
          dyadicOpenCube p.1.1 p.1.2.1) := by
    have h := hs_vol {x | u x ≤ M}; rwa [hU_inter_M] at h
  rw [hvol_all, hvol_M, ← ENNReal.tsum_mul_left]
  refine CompleteLattice.summable.tsum_le_tsum (fun ⟨⟨k, ⟨m, hm⟩⟩, hp⟩ => ?_)
    CompleteLattice.summable
  set x₀ : EuclideanSpace ℝ (Fin n) := dyadicCenter k m
  set ℓ : ℝ := 1 / (2 : ℝ) ^ k
  have hℓ0 : 0 < ℓ := by positivity
  have hℓ1 : ℓ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
  set r : ℝ := 3 * ℓ * Real.sqrt n
  have hr0 : 0 < r := by positivity
  have hr_le : r ≤ 3 * Real.sqrt n := by simp only [r]; nlinarith
  have hball_sub : ball x₀ r ⊆ ball 0 (3 * Real.sqrt n) := dyadic_ball_subset_big_ball hm
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => r • z + x₀
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun z => u (φ z)
  have hφ_c2 : ContDiff ℝ 2 φ := (contDiff_id.const_smul r).add contDiff_const
  have hφ_ball : φ '' ball 0 1 = ball x₀ r := by simpa [φ] using image_affine_ball x₀ hr0 1
  have hv_c2 : ContDiffOn ℝ 2 v (ball 0 1) :=
    hu_c2.comp hφ_c2.contDiffOn fun z hz => hball_sub (hφ_ball ▸ ⟨z, hz, rfl⟩)
  have hv_nn : ∀ z ∈ ball 0 1, 0 ≤ v z := fun z hz =>
    hu_nn (φ z) (hball_sub (hφ_ball ▸ ⟨z, hz, rfl⟩))
  have hv_lp :
      eLpNorm (fun z => max (pucciMin lam Lam (hessianMatrix v z)) 0)
        (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ₀ := by
    have hresc := eLpNorm_pucciMin_pos_comp_affine_ball hlam hlamLam x₀ hr0 1
      (by rw [mul_one]; exact hu_c2.mono hball_sub)
    rw [mul_one] at hresc
    calc eLpNorm (fun z => max (pucciMin lam Lam (hessianMatrix v z)) 0)
            (ENNReal.ofReal n) (volume.restrict (ball 0 1))
        = ENNReal.ofReal r *
            eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
              (ENNReal.ofReal n) (volume.restrict (ball x₀ r)) := hresc
      _ ≤ ENNReal.ofReal (3 * Real.sqrt n) *
            eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
              (ENNReal.ofReal n) (volume.restrict (ball 0 (3 * Real.sqrt n))) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hr_le)
            (eLpNorm_mono_measure _ (Measure.restrict_mono hball_sub le_rfl))
      _ ≤ ENNReal.ofReal (3 * Real.sqrt n) * ENNReal.ofReal δ := by gcongr
      _ = ENNReal.ofReal δ₀ := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          simp only [δ]; field_simp [hsq_pos.ne']
  have hv_min : ∃ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2 : ℝ), v z ≤ 1 := by
    suffices h : ∃ y ∈ closedBall x₀ (r / 2), u y ≤ 1 by
      obtain ⟨y, hy, huy⟩ := h
      refine ⟨r⁻¹ • (y - x₀), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le)]
        rw [mem_closedBall, dist_eq_norm] at hy
        calc r⁻¹ * ‖y - x₀‖ ≤ r⁻¹ * (r / 2) := mul_le_mul_of_nonneg_left hy (inv_nonneg.2 hr0.le)
          _ = 1 / 2 := by field_simp [hr0.ne']
      · simp only [v, φ, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, sub_add_cancel]; exact huy
    cases k with
    | zero =>
      refine ⟨x_min, ?_, hux⟩
      rw [show x₀ = 0 from dyadicCenter_zero m hm, show r / 2 = 3 * Real.sqrt n / 2 by simp [r, ℓ]]
      exact closedCube_subset_closedBall (0 : EuclideanSpace ℝ (Fin n)) (by norm_num) hx_cube
    | succ k' =>
      have hnot : ¬ dyadicClosedCube k' (dyadicParent m) ⊆ U := hs_par ⟨k' + 1, ⟨m, hm⟩⟩ hp k' rfl
      obtain ⟨y, hy_par, hy_notU⟩ := Set.not_subset.1 hnot
      have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 * Real.sqrt n) :=
        hcube1_sub (dyadicClosedCube_subset_unit (dyadicParent_lt hm) hy_par)
      have huy : u y ≤ 1 := by by_contra hgt; push Not at hgt; exact hy_notU ⟨hy_ball, hgt⟩
      exact ⟨y, dyadicParent_subset_closedBall k' m hy_par, huy⟩
  have hmest_v := hmest v hv_c2 hv_nn hv_lp hv_min
  have hρr : r * ρ = ℓ / 2 := by simp only [r, ρ]; field_simp [hsq_pos.ne']; ring
  have hpush_sub :
      φ '' {z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ | v z ≤ M} ⊆
        {x : EuclideanSpace ℝ (Fin n) | u x ≤ M} ∩ dyadicOpenCube k m := by
    rintro _ ⟨z, ⟨hz, hvz⟩, rfl⟩
    have hmem : φ z ∈ ball x₀ (ℓ / 2) := (hρr ▸ image_affine_ball x₀ hr0 ρ) ▸ ⟨z, hz, rfl⟩
    exact ⟨hvz, by rw [dyadicOpenCube_def]; exact ball_subset_openCube x₀ ℓ hmem⟩
  have hvol_ball_ρ :
      ENNReal.ofReal (r ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) =
        ENNReal.ofReal (ℓ ^ n) * ENNReal.ofReal V_half := by
    have h1 : φ '' ball (0 : EuclideanSpace ℝ (Fin n)) ρ = ball x₀ (ℓ / 2) :=
      hρr ▸ image_affine_ball x₀ hr0 ρ
    have h2 : (fun z : EuclideanSpace ℝ (Fin n) => ℓ • z + x₀) '' ball 0 (1 / 2 : ℝ) =
        ball x₀ (ℓ / 2) := by
      simpa [div_eq_mul_inv] using image_affine_ball x₀ hℓ0 (1 / 2 : ℝ)
    calc ENNReal.ofReal (r ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ)
        = volume (ball x₀ (ℓ / 2)) := by rw [← volume_image_affine x₀ hr0, h1]
      _ = ENNReal.ofReal (ℓ ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2 : ℝ)) := by
          rw [← h2, volume_image_affine x₀ hℓ0]
      _ = ENNReal.ofReal (ℓ ^ n) * ENNReal.ofReal V_half := by rw [hV_eq]
  calc ENNReal.ofReal η * volume (dyadicOpenCube k m)
      = ENNReal.ofReal η₀ * (ENNReal.ofReal (ℓ ^ n) * ENNReal.ofReal V_half) := by
        rw [dyadicOpenCube_def, volume_openCube x₀ hℓ0.le,
          show η = η₀ * V_half from rfl, ENNReal.ofReal_mul hη₀0.le]
        ring
    _ = ENNReal.ofReal (r ^ n) *
          (ENNReal.ofReal η₀ * volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ)) := by
        rw [← hvol_ball_ρ]; ring
    _ ≤ ENNReal.ofReal (r ^ n) *
          volume ({z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ | v z ≤ M}) := by gcongr
    _ = volume (φ '' {z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ | v z ≤ M}) :=
        (volume_image_affine x₀ hr0 _).symm
    _ ≤ volume ({x : EuclideanSpace ℝ (Fin n) | u x ≤ M} ∩ dyadicOpenCube k m) :=
        measure_mono hpush_sub

/-- Geometric decay form of Lemma 3.11 (`lem:dimdist`, Diminish of Distribution): with `M > 1`, the
superlevel set `{u > M} ∩ Q₁` shrinks by a fixed factor `1 - η` relative to `{u > 1} ∩ Q₁`. -/
theorem diminish_distribution_decay {n : ℕ} [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ δ η M : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < η ∧ η < 1 ∧ 1 < M ∧
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 (3 * Real.sqrt n)) →
        (∀ x ∈ ball 0 (3 * Real.sqrt n), 0 ≤ u x) →
        eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
          (ENNReal.ofReal n) (volume.restrict (ball 0 (3 * Real.sqrt n))) ≤ ENNReal.ofReal δ →
        (∃ x ∈ closedCube 0 3, u x ≤ 1) →
        volume ({x ∈ openCube 0 1 | M < u x}) ≤
          ENNReal.ofReal (1 - η) * volume ({x ∈ openCube 0 1 | 1 < u x}) := by
  obtain ⟨δ, η, M₀, hδ0, hδ1, hη0, hη1, _, hdim⟩ :=
    diminish_distribution_pucci (n := n) hlam hlamLam
  set M : ℝ := max M₀ 2
  have hM1 : 1 < M := lt_of_lt_of_le (by norm_num) (le_max_right M₀ 2)
  refine ⟨δ, η, M, hδ0, hδ1, hη0, hη1, hM1, fun u hu_c2 hu_nn hlp hmin => ?_⟩
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos n))
  have hopen1_sub : openCube (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ ball 0 (3 * Real.sqrt n) :=
    (openCube_subset_closedCube 0 1).trans
      ((closedCube_subset_closedBall 0 zero_le_one).trans (closedBall_subset_ball (by linarith)))
  have hdim_M : ENNReal.ofReal η * volume ({x ∈ openCube 0 1 | 1 < u x}) ≤
      volume ({x ∈ openCube 0 1 | 1 < u x ∧ u x ≤ M}) :=
    (hdim u hu_c2 hu_nn hlp hmin).trans
      (measure_mono fun _ ⟨hQ, h1, hM₀⟩ => ⟨hQ, h1, hM₀.trans (le_max_left _ _)⟩)
  set A : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ openCube 0 1 | 1 < u x}
  set B : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ openCube 0 1 | M < u x}
  set C : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ openCube 0 1 | 1 < u x ∧ u x ≤ M}
  have hB_open : IsOpen B :=
    isOpen_inter_gt (isOpen_openCube 0 1) (hu_c2.continuousOn.mono hopen1_sub) M
  have hdisj : Disjoint C B := disjoint_left.2 fun _ ⟨_, _, hle⟩ ⟨_, hgt⟩ => not_lt_of_ge hle hgt
  have hunion : C ∪ B = A := by
    ext x; simp only [A, B, C, mem_union, mem_ofPred_eq]
    exact ⟨fun h => h.elim (fun ⟨hQ, h1, _⟩ => ⟨hQ, h1⟩)
        (fun ⟨hQ, hM⟩ => ⟨hQ, lt_trans hM1 hM⟩),
      fun ⟨hQ, h1⟩ => (le_or_gt (u x) M).elim (fun h => Or.inl ⟨hQ, h1, h⟩)
        (fun h => Or.inr ⟨hQ, h⟩)⟩
  have hQ_fin : volume (openCube (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ := by
    rw [volume_openCube 0 zero_le_one]; exact ENNReal.ofReal_ne_top
  have hA_fin : volume A ≠ ⊤ := ne_top_of_le_ne_top hQ_fin (measure_mono fun _ hx => hx.1)
  have hsum : ENNReal.ofReal η * volume A + volume B ≤
      ENNReal.ofReal η * volume A + ENNReal.ofReal (1 - η) * volume A :=
    calc ENNReal.ofReal η * volume A + volume B
        ≤ volume C + volume B := add_le_add hdim_M le_rfl
      _ = volume A := by rw [← hunion, measure_union hdisj hB_open.measurableSet]
      _ = ENNReal.ofReal η * volume A + ENNReal.ofReal (1 - η) * volume A := by
          rw [← add_mul, ← ENNReal.ofReal_add hη0.le (sub_nonneg.2 hη1.le), add_sub_cancel,
            ENNReal.ofReal_one, one_mul]
  exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_fin)).1 hsum

/-- **Lemma 3.11 (`lem:dimdist`, Diminish of Distribution)**: Given ellipticity constants
`0 < λ ≤ Λ`, there exist `δ, η ∈ (0, 1)` and `M ≥ 1` such that for any nonnegative
`u ∈ C²(B_{3√n})` and nonnegative `f : B_{3√n} → ℝ` with `‖f‖_{L^n(B_{3√n})} ≤ δ` and
`𝒫⁻_{λ,Λ}(D²u) ≤ f` in `B_{3√n}`, if `\inf_{Q_3} u ≤ 1` then
`η |{u > 1} ∩ Q₁| ≤ |{1 < u ≤ M} ∩ Q₁|`. -/
theorem diminish_distribution {n : ℕ} [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ δ η M : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < η ∧ η < 1 ∧ 1 ≤ M ∧
      ∀ u f : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 (3 * Real.sqrt n)) →
        (∀ x ∈ ball 0 (3 * Real.sqrt n), 0 ≤ u x) →
        (∀ x ∈ ball 0 (3 * Real.sqrt n), 0 ≤ f x) →
        eLpNorm f (ENNReal.ofReal n) (volume.restrict (ball 0 (3 * Real.sqrt n))) ≤
          ENNReal.ofReal δ →
        (∀ x ∈ ball 0 (3 * Real.sqrt n), pucciMin lam Lam (hessianMatrix u x) ≤ f x) →
        sInf (u '' openCube 0 3) ≤ 1 →
        ENNReal.ofReal η * volume ({x ∈ openCube 0 1 | 1 < u x}) ≤
          volume ({x ∈ openCube 0 1 | 1 < u x ∧ u x ≤ M}) := by
  obtain ⟨δ, η, M, hδ0, hδ1, hη0, hη1, hM1, hdim⟩ :=
    diminish_distribution_pucci (n := n) hlam hlamLam
  refine ⟨δ, η, M, hδ0, hδ1, hη0, hη1, hM1,
    fun u f hu_c2 hu_nn hf_nn hf_lp hpucci hinf => ?_⟩
  exact hdim u hu_c2 hu_nn
    ((eLpNorm_pucciMin_pos_le_of_le_ball hlam hlamLam hu_c2 hf_nn hpucci).trans hf_lp)
    (exists_closedCube_three_le_one_of_sInf_le_one hu_c2 hinf)

end DiminishDistribution

/-! ### Lemma 3.12: Weak Harnack Inequality -/

section WeakHarnack

/-- **`(𝒫⁻_{λ,Λ}(D²u))₊` form of Lemma 3.12 (`lem:wharnack`, Weak Harnack Inequality)**: Given
ellipticity constants `0 < λ ≤ Λ`, there exist `ε ∈ (0, 1)` and `C ≥ 1` such that every
nonnegative `u ∈ C²(B_{3√n})` satisfies
`\sup_{μ > 0} μ^ε |{u ≥ μ} ∩ Q₁| ≤
C (\inf_{\overline{Q_3}} u + ‖(𝒫⁻_{λ,Λ}(D²u))₊‖_{L^n(B_{3√n})})^ε`. -/
theorem weak_harnack_elliptic_pucci {n : ℕ} [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ ε C : ℝ, 0 < ε ∧ ε < 1 ∧ 1 ≤ C ∧
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 (3 * Real.sqrt n)) →
        (∀ x ∈ ball 0 (3 * Real.sqrt n), 0 ≤ u x) →
        (⨆ μ ∈ Set.Ioi (0 : ℝ),
            ENNReal.ofReal (μ ^ ε) * volume ({x ∈ openCube 0 1 | μ ≤ u x})) ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal (sInf (u '' closedCube 0 3)) +
              eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
                (ENNReal.ofReal n) (volume.restrict (ball 0 (3 * Real.sqrt n)))) ^ ε := by
  obtain ⟨δ, η, M, hδ0, hδ1, hη0, hη1, hM1, hdecay⟩ :=
    diminish_distribution_decay (n := n) hlam hlamLam
  have h1η_pos : 0 < 1 - η := sub_pos.2 hη1
  have h1η_lt1 : 1 - η < 1 := by linarith
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM1
  have hlogη_neg : Real.log (1 - η) < 0 := Real.log_neg h1η_pos h1η_lt1
  set ε : ℝ := min (1 / 2) (-Real.log (1 - η) / Real.log M)
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (neg_pos.2 hlogη_neg) hlogM_pos)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1η_le_M : 1 - η ≤ M ^ (-ε) := by
    have hle : ε ≤ -Real.log (1 - η) / Real.log M := min_le_right _ _
    have hmul : ε * Real.log M ≤ -Real.log (1 - η) := (le_div_iff₀ hlogM_pos).1 hle
    have hM0 : 0 < M := lt_trans zero_lt_one hM1
    calc 1 - η = Real.exp (Real.log (1 - η)) := (Real.exp_log h1η_pos).symm
      _ ≤ Real.exp (Real.log M * (-ε)) := Real.exp_le_exp.2 (by linarith)
      _ = M ^ (-ε) := (Real.rpow_def_of_pos hM0 (-ε)).symm
  set C₀ : ℝ := (2 * M) ^ ε
  set C : ℝ := C₀ * δ ^ (-ε)
  have hC₀_ge1 : 1 ≤ C₀ := Real.one_le_rpow (by linarith) hε0.le
  have hδ_pow_ge1 : 1 ≤ δ ^ (-ε) := by
    rw [Real.rpow_neg hδ0.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos hδ0 ε) |>.2 (Real.rpow_le_one hδ0.le hδ1.le hε0.le)
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le hC₀_ge1 hδ_pow_ge1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  -- Step 1: Normalized estimate for `v` with `min_{Q_3} v ≤ 1` and `‖(𝒫⁻(D²v))₊‖_{L^n} ≤ δ`.
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 v (ball 0 (3 * Real.sqrt n)) →
      (∀ x ∈ ball 0 (3 * Real.sqrt n), 0 ≤ v x) →
      eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix v x)) 0)
        (ENNReal.ofReal n) (volume.restrict (ball 0 (3 * Real.sqrt n))) ≤ ENNReal.ofReal δ →
      (∃ x ∈ closedCube 0 3, v x ≤ 1) →
      ∀ μ : ℝ, 0 < μ →
        ENNReal.ofReal (μ ^ ε) * volume ({x ∈ openCube 0 1 | μ ≤ v x}) ≤ ENNReal.ofReal C₀ := by
    intro v hv_c2 hv_nn hv_lp ⟨x₀, hx₀_cube, hvx₀⟩
    have hpow : ∀ k : ℕ,
        volume ({x ∈ openCube 0 1 | M ^ k < v x}) ≤ ENNReal.ofReal ((1 - η) ^ k) := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, ENNReal.ofReal_one]
        calc volume ({x ∈ openCube 0 1 | (1 : ℝ) < v x})
            ≤ volume (openCube (0 : EuclideanSpace ℝ (Fin n)) 1) := measure_mono fun _ hx => hx.1
          _ = 1 := by rw [volume_openCube 0 zero_le_one, one_pow, ENNReal.ofReal_one]
      | succ k ih =>
        have hMk_pos : 0 < M ^ k := pow_pos (lt_trans zero_lt_one hM1) k
        have hinv_le1 : (M ^ k)⁻¹ ≤ 1 := (inv_le_one₀ hMk_pos).2 (one_le_pow₀ hM1.le)
        let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (M ^ k)⁻¹ * v x
        have hw_c2 : ContDiffOn ℝ 2 w (ball 0 (3 * Real.sqrt n)) := contDiffOn_const.mul hv_c2
        have hw_nn : ∀ x ∈ ball 0 (3 * Real.sqrt n), 0 ≤ w x := fun x hx =>
          mul_nonneg (inv_nonneg.2 hMk_pos.le) (hv_nn x hx)
        have hw_lp :
            eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix w x)) 0)
              (ENNReal.ofReal n) (volume.restrict (ball 0 (3 * Real.sqrt n))) ≤
              ENNReal.ofReal δ := by
          rw [show w = fun x => (M ^ k)⁻¹ * v x from rfl,
            eLpNorm_pucciMin_pos_const_mul hlamLam isOpen_ball hv_c2 (inv_nonneg.2 hMk_pos.le)]
          calc ENNReal.ofReal (M ^ k)⁻¹ *
                eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix v x)) 0)
                  (ENNReal.ofReal n) (volume.restrict (ball 0 (3 * Real.sqrt n)))
              ≤ ENNReal.ofReal 1 * ENNReal.ofReal δ :=
                mul_le_mul' (ENNReal.ofReal_le_ofReal hinv_le1) hv_lp
            _ = ENNReal.ofReal δ := by rw [ENNReal.ofReal_one, one_mul]
        have hw_min : ∃ x ∈ closedCube 0 3, w x ≤ 1 :=
          ⟨x₀, hx₀_cube, by
            have := mul_le_mul_of_nonneg_left hvx₀ (inv_nonneg.2 hMk_pos.le)
            simp only [w]; linarith⟩
        have hstep := hdecay w hw_c2 hw_nn hw_lp hw_min
        have hset1 : {x ∈ openCube 0 1 | M < w x} = {x ∈ openCube 0 1 | M ^ (k + 1) < v x} := by
          ext x; simp only [w, mem_ofPred_eq, pow_succ']
          constructor <;> rintro ⟨hQ, hgt⟩ <;> refine ⟨hQ, ?_⟩
          · have := mul_lt_mul_of_pos_left hgt hMk_pos
            rwa [← mul_assoc, mul_inv_cancel₀ hMk_pos.ne', one_mul, mul_comm] at this
          · have := mul_lt_mul_of_pos_left hgt (inv_pos.2 hMk_pos)
            rwa [mul_comm M (M ^ k), ← mul_assoc, inv_mul_cancel₀ hMk_pos.ne', one_mul] at this
        have hset2 : {x ∈ openCube 0 1 | 1 < w x} = {x ∈ openCube 0 1 | M ^ k < v x} := by
          ext x; simp only [w, mem_ofPred_eq]
          constructor <;> rintro ⟨hQ, hgt⟩ <;> refine ⟨hQ, ?_⟩
          · have := mul_lt_mul_of_pos_left hgt hMk_pos
            rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hMk_pos.ne', one_mul] at this
          · have := mul_lt_mul_of_pos_left hgt (inv_pos.2 hMk_pos)
            rwa [inv_mul_cancel₀ hMk_pos.ne'] at this
        rw [hset1, hset2] at hstep
        calc volume ({x ∈ openCube 0 1 | M ^ (k + 1) < v x})
            ≤ ENNReal.ofReal (1 - η) * volume ({x ∈ openCube 0 1 | M ^ k < v x}) := hstep
          _ ≤ ENNReal.ofReal (1 - η) * ENNReal.ofReal ((1 - η) ^ k) := by gcongr
          _ = ENNReal.ofReal ((1 - η) ^ (k + 1)) := by
              rw [← ENNReal.ofReal_mul h1η_pos.le, pow_succ']
    intro μ hμ
    rcases le_or_gt (μ / 2) 1 with hμ_le | hμ_gt
    · calc ENNReal.ofReal (μ ^ ε) * volume ({x ∈ openCube 0 1 | μ ≤ v x})
          ≤ ENNReal.ofReal ((2 * M) ^ ε) * volume (openCube (0 : EuclideanSpace ℝ (Fin n)) 1) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hμ.le (by linarith) hε0.le))
              (measure_mono fun _ hx => hx.1)
        _ = ENNReal.ofReal C₀ := by
            rw [volume_openCube 0 zero_le_one, one_pow, ENNReal.ofReal_one, mul_one]
    · have hlogμ_pos : 0 < Real.log (μ / 2) := Real.log_pos hμ_gt
      set k : ℕ := ⌊Real.log (μ / 2) / Real.log M⌋₊
      have hM0 : 0 < M := lt_trans zero_lt_one hM1
      have hMk_le : M ^ k ≤ μ / 2 := by
        have h1 : (k : ℝ) * Real.log M ≤ Real.log (μ / 2) :=
          (le_div_iff₀ hlogM_pos).1 (Nat.floor_le (div_nonneg hlogμ_pos.le hlogM_pos.le))
        calc M ^ k = Real.exp ((k : ℝ) * Real.log M) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos hM0, mul_comm]
          _ ≤ Real.exp (Real.log (μ / 2)) := Real.exp_le_exp.2 h1
          _ = μ / 2 := Real.exp_log (half_pos hμ)
      have hμ_lt_Mk1 : μ / 2 < M ^ (k + 1) := by
        have h1 : Real.log (μ / 2) < ((k : ℝ) + 1) * Real.log M :=
          (div_lt_iff₀ hlogM_pos).1 (Nat.lt_floor_add_one _)
        calc μ / 2 = Real.exp (Real.log (μ / 2)) := (Real.exp_log (half_pos hμ)).symm
          _ < Real.exp (((k : ℝ) + 1) * Real.log M) := Real.exp_lt_exp.2 h1
          _ = M ^ (k + 1) := by
              rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one,
                Real.rpow_def_of_pos hM0, mul_comm]
      have h1η_pow : (1 - η) ^ k ≤ (M ^ k) ^ (-ε) := by
        calc (1 - η) ^ k ≤ (M ^ (-ε)) ^ k := pow_le_pow_left₀ h1η_pos.le h1η_le_M k
          _ = (M ^ k) ^ (-ε) := by
              rw [← Real.rpow_natCast (M ^ (-ε)) k, ← Real.rpow_mul hM0.le,
                ← Real.rpow_natCast M k, ← Real.rpow_mul hM0.le, mul_comm]
      have hprod_le : μ ^ ε * (1 - η) ^ k ≤ C₀ := by
        have h1 : μ ^ ε ≤ C₀ * (M ^ k) ^ ε := by
          rw [pow_succ'] at hμ_lt_Mk1
          calc μ ^ ε ≤ (2 * M * M ^ k) ^ ε := Real.rpow_le_rpow hμ.le (by linarith) hε0.le
            _ = C₀ * (M ^ k) ^ ε := Real.mul_rpow (by positivity) (pow_nonneg hM0.le k)
        calc μ ^ ε * (1 - η) ^ k
            ≤ (C₀ * (M ^ k) ^ ε) * (M ^ k) ^ (-ε) :=
              mul_le_mul h1 h1η_pow (pow_nonneg h1η_pos.le k) (by positivity)
          _ = C₀ := by
              rw [mul_assoc, ← Real.rpow_add (pow_pos hM0 k), add_neg_cancel, Real.rpow_zero,
                mul_one]
      calc ENNReal.ofReal (μ ^ ε) * volume ({x ∈ openCube 0 1 | μ ≤ v x})
          ≤ ENNReal.ofReal (μ ^ ε) * volume ({x ∈ openCube 0 1 | M ^ k < v x}) :=
            mul_le_mul_of_nonneg_left (measure_mono fun _ ⟨hQ, h⟩ => ⟨hQ, by linarith⟩) zero_le
        _ ≤ ENNReal.ofReal (μ ^ ε) * ENNReal.ofReal ((1 - η) ^ k) := by gcongr; exact hpow k
        _ = ENNReal.ofReal (μ ^ ε * (1 - η) ^ k) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg hμ.le _)).symm
        _ ≤ ENNReal.ofReal C₀ := ENNReal.ofReal_le_ofReal hprod_le
  -- Step 2: General `u` by positive homogeneity and taking `t → 0⁺`.
  refine ⟨ε, C, hε0, hε1, hC1, fun u hu_c2 hu_nn => ?_⟩
  set L : ℝ≥0∞ := eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
    (ENNReal.ofReal n) (volume.restrict (ball 0 (3 * Real.sqrt n)))
  set A : ℝ≥0∞ := ENNReal.ofReal (sInf (u '' closedCube 0 3)) + L
  set S : ℝ≥0∞ := ENNReal.ofReal (sInf (u '' closedCube 0 3)) + ENNReal.ofReal δ⁻¹ * L
  have hS_le : S ≤ ENNReal.ofReal δ⁻¹ * A := by
    have h1δ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ⁻¹ :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ((one_le_inv₀ hδ0).2 hδ1.le)
    calc S = 1 * ENNReal.ofReal (sInf (u '' closedCube 0 3)) + ENNReal.ofReal δ⁻¹ * L := by
          rw [one_mul]
      _ ≤ ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (sInf (u '' closedCube 0 3)) +
            ENNReal.ofReal δ⁻¹ * L :=
          add_le_add (mul_le_mul_of_nonneg_right h1δ zero_le) le_rfl
      _ = ENNReal.ofReal δ⁻¹ * A := (mul_add _ _ _).symm
  by_cases hS_top : S = ⊤
  · have hA_top : A = ⊤ := by
      by_contra hA_ne
      exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_ne) (top_le_iff.1 (hS_top ▸ hS_le))
    rw [hA_top, ENNReal.top_rpow_of_pos hε0, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC_pos).ne']
    exact le_top
  set s : ℝ := S.toReal
  have hs_nn : 0 ≤ s := ENNReal.toReal_nonneg
  have hs_eq : ENNReal.ofReal s = S := ENNReal.ofReal_toReal hS_top
  have hcube3_ne : (closedCube (0 : EuclideanSpace ℝ (Fin n)) 3).Nonempty :=
    ⟨0, by rw [mem_closedCube_iff]; intro i; simp; norm_num⟩
  have hinf_le_s : sInf (u '' closedCube 0 3) ≤ s :=
    (ENNReal.ofReal_le_ofReal_iff hs_nn).1 (hs_eq.symm ▸ le_self_add)
  have hL_le : L ≤ ENNReal.ofReal δ * ENNReal.ofReal s := by
    have h1 : ENNReal.ofReal δ⁻¹ * L ≤ ENNReal.ofReal s := hs_eq.symm ▸ le_add_self
    calc L = ENNReal.ofReal δ * (ENNReal.ofReal δ⁻¹ * L) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hδ0.le, mul_inv_cancel₀ hδ0.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal δ * ENNReal.ofReal s := by gcongr
  refine iSup₂_le fun μ hμ => ?_
  have hμ0 : 0 < μ := hμ
  -- For every `t > 0`, apply `hnorm` to `v(x) = (s + t)⁻¹ * u(x)`.
  have ht_bound : ∀ t > (0 : ℝ),
      ENNReal.ofReal (μ ^ ε) * volume ({x ∈ openCube 0 1 | μ ≤ u x}) ≤
        ENNReal.ofReal C₀ * ENNReal.ofReal ((s + t) ^ ε) := by
    intro t ht
    set m : ℝ := s + t
    have hm_pos : 0 < m := by positivity
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x => m⁻¹ * u x
    have hv_c2 : ContDiffOn ℝ 2 v (ball 0 (3 * Real.sqrt n)) := contDiffOn_const.mul hu_c2
    have hv_nn : ∀ x ∈ ball 0 (3 * Real.sqrt n), 0 ≤ v x := fun x hx =>
      mul_nonneg (inv_nonneg.2 hm_pos.le) (hu_nn x hx)
    have hv_lp :
        eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix v x)) 0)
          (ENNReal.ofReal n) (volume.restrict (ball 0 (3 * Real.sqrt n))) ≤ ENNReal.ofReal δ := by
      rw [show v = fun x => m⁻¹ * u x from rfl,
        eLpNorm_pucciMin_pos_const_mul hlamLam isOpen_ball hu_c2 (inv_nonneg.2 hm_pos.le)]
      calc ENNReal.ofReal m⁻¹ * L
          ≤ ENNReal.ofReal m⁻¹ * (ENNReal.ofReal δ * ENNReal.ofReal s) := by gcongr
        _ ≤ ENNReal.ofReal m⁻¹ * (ENNReal.ofReal δ * ENNReal.ofReal m) := by gcongr; linarith
        _ = ENNReal.ofReal δ * (ENNReal.ofReal m⁻¹ * ENNReal.ofReal m) := by ring
        _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.2 hm_pos.le), inv_mul_cancel₀ hm_pos.ne',
              ENNReal.ofReal_one, mul_one]
    have hv_min : ∃ x ∈ closedCube 0 3, v x ≤ 1 := by
      obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos (hcube3_ne.image u) ht
      refine ⟨x₀, hx₀, ?_⟩
      calc m⁻¹ * u x₀ ≤ m⁻¹ * m := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hm_pos.le)
        _ = 1 := inv_mul_cancel₀ hm_pos.ne'
    have hset_eq : {x ∈ openCube 0 1 | μ / m ≤ v x} = {x ∈ openCube 0 1 | μ ≤ u x} := by
      ext x; simp only [v, mem_ofPred_eq, div_eq_mul_inv]
      constructor <;> rintro ⟨hQ, hle⟩ <;> refine ⟨hQ, ?_⟩
      · have := mul_le_mul_of_nonneg_left hle hm_pos.le
        rwa [mul_comm μ m⁻¹, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul,
          one_mul] at this
      · simpa [mul_comm m⁻¹ μ] using mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hm_pos.le)
    have hv_est := hset_eq ▸ hnorm v hv_c2 hv_nn hv_lp hv_min (μ / m) (div_pos hμ0 hm_pos)
    have hpow_eq : μ ^ ε = m ^ ε * (μ / m) ^ ε := by
      rw [← Real.mul_rpow hm_pos.le (div_nonneg hμ0.le hm_pos.le), mul_div_cancel₀ _ hm_pos.ne']
    calc ENNReal.ofReal (μ ^ ε) * volume ({x ∈ openCube 0 1 | μ ≤ u x})
        = ENNReal.ofReal (m ^ ε) *
            (ENNReal.ofReal ((μ / m) ^ ε) * volume ({x ∈ openCube 0 1 | μ ≤ u x})) := by
          rw [hpow_eq, ENNReal.ofReal_mul (Real.rpow_nonneg hm_pos.le _), mul_assoc]
      _ ≤ ENNReal.ofReal (m ^ ε) * ENNReal.ofReal C₀ := by gcongr
      _ = ENNReal.ofReal C₀ * ENNReal.ofReal ((s + t) ^ ε) := by rw [mul_comm]
  have hlim :
      Tendsto (fun k : ℕ => ENNReal.ofReal C₀ * ENNReal.ofReal ((s + 1 / ((k : ℝ) + 1)) ^ ε))
        atTop (𝓝 (ENNReal.ofReal C₀ * ENNReal.ofReal (s ^ ε))) := by
    have h1 : Tendsto (fun k : ℕ => s + 1 / ((k : ℝ) + 1)) atTop (𝓝 s) := by
      have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [one_div, add_zero] using tendsto_const_nhds.add hinv
    exact ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuousAt_rpow_const s ε (Or.inr hε0.le)).tendsto.comp h1))
      (Or.inr ENNReal.ofReal_ne_top)
  calc ENNReal.ofReal (μ ^ ε) * volume ({x ∈ openCube 0 1 | μ ≤ u x})
      ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (s ^ ε) :=
        ge_of_tendsto hlim
          (Eventually.of_forall fun k => ht_bound (1 / ((k : ℝ) + 1)) (by positivity))
    _ = ENNReal.ofReal C₀ * S ^ ε := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hs_nn hε0.le, hs_eq]
    _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal δ⁻¹ * A) ^ ε := by gcongr
    _ = ENNReal.ofReal C₀ * ((ENNReal.ofReal δ⁻¹) ^ ε * A ^ ε) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hε0.le]
    _ = ENNReal.ofReal C * A ^ ε := by
        rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos (inv_pos.2 hδ0),
          Real.inv_rpow hδ0.le, ← Real.rpow_neg hδ0.le,
          ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ C₀)]

/-- **Lemma 3.12 (`lem:wharnack`, Weak Harnack Inequality - Uniformly Elliptic)**: Given
ellipticity constants `0 < λ ≤ Λ`, there exist `ε ∈ (0, 1)` and `C ≥ 1` such that for every
nonnegative `u ∈ C²(B_{3√n})` and nonnegative `f : B_{3√n} → ℝ` satisfying
`𝒫⁻_{λ,Λ}(D²u) ≤ f` in `B_{3√n}`,
`\sup_{μ > 0} μ^ε |{u ≥ μ} ∩ Q₁| ≤ C (\inf_{Q_3} u + ‖f‖_{L^n(B_{3√n})})^ε`. -/
theorem weak_harnack_elliptic {n : ℕ} [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ ε C : ℝ, 0 < ε ∧ ε < 1 ∧ 1 ≤ C ∧
      ∀ u f : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 (3 * Real.sqrt n)) →
        (∀ x ∈ ball 0 (3 * Real.sqrt n), 0 ≤ u x) →
        (∀ x ∈ ball 0 (3 * Real.sqrt n), 0 ≤ f x) →
        (∀ x ∈ ball 0 (3 * Real.sqrt n), pucciMin lam Lam (hessianMatrix u x) ≤ f x) →
        (⨆ μ ∈ Set.Ioi (0 : ℝ),
            ENNReal.ofReal (μ ^ ε) * volume ({x ∈ openCube 0 1 | μ ≤ u x})) ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal (sInf (u '' openCube 0 3)) +
              eLpNorm f (ENNReal.ofReal n)
                (volume.restrict (ball 0 (3 * Real.sqrt n)))) ^ ε := by
  obtain ⟨ε, C, hε0, hε1, hC1, hwh⟩ := weak_harnack_elliptic_pucci (n := n) hlam hlamLam
  refine ⟨ε, C, hε0, hε1, hC1, fun u f hu_c2 hu_nn hf_nn hpucci => ?_⟩
  have hinf_le : sInf (u '' closedCube 0 3) ≤ sInf (u '' openCube 0 3) :=
    sInf_closedCube_three_le_sInf_openCube_three hu_nn
  have hlp_le := eLpNorm_pucciMin_pos_le_of_le_ball hlam hlamLam hu_c2 hf_nn hpucci
  exact (hwh u hu_c2 hu_nn).trans <|
    mul_le_mul_of_nonneg_left
      (ENNReal.rpow_le_rpow (add_le_add (ENNReal.ofReal_le_ofReal hinf_le) hlp_le) hε0.le)
      zero_le

end WeakHarnack

/-! ### Lemma 3.6: Diminish of Oscillation -/

section DiminishOscElliptic

/-- **Lemma 3.6 (`lem:dim_osc2`, Diminish of Oscillation - Uniformly Elliptic)**: Given
ellipticity constants `0 < λ ≤ Λ`, there exist `δ, ρ, θ ∈ (0, 1)` such that for any
`u ∈ C²(B₁)` and nonnegative `f` with `‖f‖_{L^n(B₁)} ≤ δ`, `𝒫⁻_{λ,Λ}(D²u) ≤ f` and
`𝒫⁺_{λ,Λ}(D²u) ≥ -f` in `B₁`, and `\mathrm{osc}_{B₁} u ≤ 1`, we have
`\mathrm{osc}_{B_ρ} u ≤ 1 - θ`. -/
theorem diminish_osc_elliptic {n : ℕ} [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ δ ρ θ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < θ ∧ θ < 1 ∧
      ∀ u f : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 1) →
        (∀ x ∈ ball 0 1, 0 ≤ f x) →
        eLpNorm f (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ →
        (∀ x ∈ ball 0 1,
          pucciMin lam Lam (hessianMatrix u x) ≤ f x ∧
            -f x ≤ pucciMax lam Lam (hessianMatrix u x)) →
        osc u (ball 0 1) ≤ 1 →
        osc u (ball 0 ρ) ≤ ENNReal.ofReal (1 - θ) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n)
  have hsq_ge1 : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn_ge1
  have hsq_pos : 0 < Real.sqrt n := lt_of_lt_of_le zero_lt_one hsq_ge1
  obtain ⟨ε, C, hε0, hε1, hC1, hwh⟩ := weak_harnack_elliptic_pucci (n := n) hlam hlamLam
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  set s : ℝ := 1 / (3 * Real.sqrt n)
  have hs0 : 0 < s := by positivity
  have hs_le1 : s ≤ 1 := by
    simp only [s]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  set ρ : ℝ := 1 / (6 * Real.sqrt n)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by
    simp only [ρ]
    rw [div_lt_one (by positivity)]
    linarith
  set c₀ : ℝ := (1 / 2 : ℝ) * (1 / (2 * C)) ^ (ε⁻¹)
  have h12C_pos : 0 < 1 / (2 * C) := by positivity
  have h12C_lt1 : 1 / (2 * C) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hc₀_pos : 0 < c₀ := mul_pos (by norm_num) (Real.rpow_pos_of_pos h12C_pos _)
  have hc₀_lt_half : c₀ < 1 / 2 := by
    have hlt1 : (1 / (2 * C)) ^ (ε⁻¹) < 1 :=
      Real.rpow_lt_one h12C_pos.le h12C_lt1 (inv_pos.2 hε0)
    simp only [c₀]; linarith
  set δ : ℝ := c₀ / 2
  set θ : ℝ := c₀ / 2
  have hδ0 : 0 < δ := half_pos hc₀_pos
  have hδ1 : δ < 1 := by simp only [δ]; linarith
  have hθ0 : 0 < θ := half_pos hc₀_pos
  have hθ1 : θ < 1 := by simp only [θ]; linarith
  -- Lower bound helper: if `w ∈ C²(B_{3√n})` is nonnegative, `‖(𝒫⁻(D²w))₊‖_{L^n} ≤ δ`,
  -- and `|{w ≥ 1/2} ∩ Q₁| ≥ 1/2`, then `θ ≤ w` on `\overline{Q_3}`.
  have hstep : ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 2 w (ball 0 (3 * Real.sqrt n)) →
      (∀ z ∈ ball 0 (3 * Real.sqrt n), 0 ≤ w z) →
      eLpNorm (fun z => max (pucciMin lam Lam (hessianMatrix w z)) 0)
        (ENNReal.ofReal n) (volume.restrict (ball 0 (3 * Real.sqrt n))) ≤ ENNReal.ofReal δ →
      ENNReal.ofReal (1 / 2 : ℝ) ≤ volume ({z ∈ openCube 0 1 | (1 / 2 : ℝ) ≤ w z}) →
      ∀ z ∈ closedCube 0 3, θ ≤ w z := by
    intro w hw_c2 hw_nn hw_lp hmeas
    have hcube3_sub : closedCube (0 : EuclideanSpace ℝ (Fin n)) 3 ⊆ ball 0 (3 * Real.sqrt n) :=
      (closedCube_subset_closedBall 0 (by norm_num)).trans (closedBall_subset_ball (by linarith))
    have hinf_nn : 0 ≤ sInf (w '' closedCube 0 3) :=
      Real.sInf_nonneg fun y ⟨z, hz, hzy⟩ => hzy ▸ hw_nn z (hcube3_sub hz)
    have hwh_half :
        ENNReal.ofReal ((1 / 2 : ℝ) ^ ε) * volume ({z ∈ openCube 0 1 | (1 / 2 : ℝ) ≤ w z}) ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal (sInf (w '' closedCube 0 3)) + ENNReal.ofReal δ) ^ ε :=
      ((le_iSup₂_of_le (1 / 2 : ℝ) (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioi (0 : ℝ)) le_rfl).trans
        (hwh w hw_c2 hw_nn)).trans (by gcongr)
    have hle_enn : ENNReal.ofReal ((1 / 2 : ℝ) ^ ε * (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (C * (sInf (w '' closedCube 0 3) + δ) ^ ε) := by
      calc ENNReal.ofReal ((1 / 2 : ℝ) ^ ε * (1 / 2 : ℝ))
          = ENNReal.ofReal ((1 / 2 : ℝ) ^ ε) * ENNReal.ofReal (1 / 2 : ℝ) :=
            ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ ε) * volume ({z ∈ openCube 0 1 | (1 / 2 : ℝ) ≤ w z}) := by
            gcongr
        _ ≤ ENNReal.ofReal C *
              (ENNReal.ofReal (sInf (w '' closedCube 0 3)) + ENNReal.ofReal δ) ^ ε := hwh_half
        _ = ENNReal.ofReal (C * (sInf (w '' closedCube 0 3) + δ) ^ ε) := by
            rw [← ENNReal.ofReal_add hinf_nn hδ0.le,
              ENNReal.ofReal_rpow_of_nonneg (add_nonneg hinf_nn hδ0.le) hε0.le,
              ← ENNReal.ofReal_mul hC_pos.le]
    have hle_real : (1 / 2 : ℝ) ^ ε * (1 / 2 : ℝ) ≤ C * (sInf (w '' closedCube 0 3) + δ) ^ ε :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle_enn
    have hc₀_pow : c₀ ^ ε = (1 / 2 : ℝ) ^ ε * (1 / (2 * C)) := by
      simp only [c₀]
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg h12C_pos.le _),
        ← Real.rpow_mul h12C_pos.le, inv_mul_cancel₀ hε0.ne', Real.rpow_one]
    have hc₀_le : c₀ ≤ sInf (w '' closedCube 0 3) + δ := by
      have hdiv : c₀ ^ ε ≤ (sInf (w '' closedCube 0 3) + δ) ^ ε := by
        rw [hc₀_pow, show (1 / 2 : ℝ) ^ ε * (1 / (2 * C)) = ((1 / 2 : ℝ) ^ ε * (1 / 2 : ℝ)) / C by
          field_simp [hC_pos.ne'], div_le_iff₀ hC_pos]
        linarith
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hc₀_pos.le _) hdiv (inv_nonneg.2 hε0.le)
      rwa [← Real.rpow_mul hc₀_pos.le, ← Real.rpow_mul (add_nonneg hinf_nn hδ0.le),
        mul_inv_cancel₀ hε0.ne', Real.rpow_one, Real.rpow_one] at hpow
    have hθ_le : θ ≤ sInf (w '' closedCube 0 3) := by simp only [θ, δ] at hc₀_le ⊢; linarith
    have hbdd : BddBelow (w '' closedCube 0 3) :=
      ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact hw_nn z (hcube3_sub hz)⟩
    intro z hz
    exact hθ_le.trans (csInf_le hbdd ⟨z, hz, rfl⟩)
  refine ⟨δ, ρ, θ, hδ0, hδ1, hρ0, hρ1, hθ0, hθ1, fun u f hu_c2 hf_nn hf_lp hpde hosc => ?_⟩
  obtain ⟨m, hm_bounds, _⟩ := exists_shift_nonneg_le_of_osc_le (nonempty_ball.2 zero_lt_one)
    zero_le_one (by simpa using hosc : osc u (ball 0 1) ≤ ENNReal.ofReal 1)
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x => u x - m
  have hv_c2 : ContDiffOn ℝ 2 v (ball 0 1) := hu_c2.sub contDiffOn_const
  rw [(osc_sub_const u m _).symm]
  have hs_mul : s * (3 * Real.sqrt n) = 1 := by simp only [s]; field_simp [hsq_pos.ne']
  have hφ_ball :
      (fun z : EuclideanSpace ℝ (Fin n) => s • z + 0) '' ball 0 (3 * Real.sqrt n) = ball 0 1 := by
    rw [image_affine_ball 0 hs0 (3 * Real.sqrt n), hs_mul]
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z => v (s • z + 0)
  have hw_c2 : ContDiffOn ℝ 2 w (ball 0 (3 * Real.sqrt n)) :=
    hv_c2.comp ((contDiff_id.const_smul s).add contDiff_const).contDiffOn fun z hz =>
      hφ_ball ▸ ⟨z, hz, rfl⟩
  have hw_bounds : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 * Real.sqrt n),
      0 ≤ w z ∧ w z ≤ 1 := fun z hz => hm_bounds (s • z + 0) (hφ_ball ▸ ⟨z, hz, rfl⟩)
  -- Rescaling `L^n` bound shared by `v` and `1 - v`.
  have hlp_resc : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 2 g (ball 0 1) →
      (∀ x ∈ ball 0 1, pucciMin lam Lam (hessianMatrix g x) ≤ f x) →
      eLpNorm (fun z => max (pucciMin lam Lam (hessianMatrix (fun y => g (s • y + 0)) z)) 0)
        (ENNReal.ofReal n) (volume.restrict (ball 0 (3 * Real.sqrt n))) ≤ ENNReal.ofReal δ := by
    intro g hg_c2 hg_le
    have hresc := eLpNorm_pucciMin_pos_comp_affine_ball hlam hlamLam
      (0 : EuclideanSpace ℝ (Fin n)) hs0 (3 * Real.sqrt n) (by rw [hs_mul]; exact hg_c2)
    rw [hs_mul] at hresc
    have hmeas : AEStronglyMeasurable (fun x => max (pucciMin lam Lam (hessianMatrix g x)) 0)
        (volume.restrict (ball 0 1)) :=
      ((continuousOn_pucciMin_hessian hlam hlamLam isOpen_ball hg_c2).sup
        continuousOn_const).aestronglyMeasurable measurableSet_ball
    have hg_le_f : eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix g x)) 0)
        (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤
        eLpNorm f (ENNReal.ofReal n) (volume.restrict (ball 0 1)) := by
      refine eLpNorm_mono_ae hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
        abs_of_nonneg (hf_nn x hx)]
      exact max_le (hg_le x hx) (hf_nn x hx)
    calc eLpNorm (fun z => max (pucciMin lam Lam (hessianMatrix (fun y => g (s • y + 0)) z)) 0)
            (ENNReal.ofReal n) (volume.restrict (ball 0 (3 * Real.sqrt n)))
        = ENNReal.ofReal s * eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix g x)) 0)
            (ENNReal.ofReal n) (volume.restrict (ball 0 1)) := hresc
      _ ≤ ENNReal.ofReal 1 * eLpNorm f (ENNReal.ofReal n) (volume.restrict (ball 0 1)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hs_le1) hg_le_f
      _ ≤ ENNReal.ofReal δ := by rw [ENNReal.ofReal_one, one_mul]; exact hf_lp
  -- Measure dichotomy on `openCube 0 1`.
  have hdich : ENNReal.ofReal (1 / 2 : ℝ) ≤ volume ({z ∈ openCube 0 1 | (1 / 2 : ℝ) ≤ w z}) ∨
      ENNReal.ofReal (1 / 2 : ℝ) ≤ volume ({z ∈ openCube 0 1 | (1 / 2 : ℝ) ≤ 1 - w z}) := by
    by_contra hnot
    push Not at hnot
    have hcov : openCube (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆
        {z ∈ openCube 0 1 | (1 / 2 : ℝ) ≤ w z} ∪ {z ∈ openCube 0 1 | (1 / 2 : ℝ) ≤ 1 - w z} :=
      fun z hz => (le_or_gt (1 / 2 : ℝ) (w z)).elim (fun h => Or.inl ⟨hz, h⟩)
        (fun h => Or.inr ⟨hz, by linarith⟩)
    have hsum_lt : volume ({z ∈ openCube 0 1 | (1 / 2 : ℝ) ≤ w z}) +
        volume ({z ∈ openCube 0 1 | (1 / 2 : ℝ) ≤ 1 - w z}) < 1 := by
      have h := ENNReal.add_lt_add hnot.1 hnot.2
      rwa [← ENNReal.ofReal_add (by norm_num) (by norm_num), add_halves, ENNReal.ofReal_one] at h
    have hsum_ge : (1 : ℝ≥0∞) ≤ volume ({z ∈ openCube 0 1 | (1 / 2 : ℝ) ≤ w z}) +
        volume ({z ∈ openCube 0 1 | (1 / 2 : ℝ) ≤ 1 - w z}) := by
      calc (1 : ℝ≥0∞) = volume (openCube (0 : EuclideanSpace ℝ (Fin n)) 1) := by
            rw [volume_openCube 0 zero_le_one, one_pow, ENNReal.ofReal_one]
        _ ≤ _ := (measure_mono hcov).trans (measure_union_le _ _)
    exact not_lt_of_ge hsum_ge hsum_lt
  have hpull : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
      s⁻¹ • x ∈ closedCube 0 3 ∧ s • (s⁻¹ • x) + 0 = x := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    refine ⟨?_, by simp [smul_smul, hs0.ne']⟩
    rw [mem_closedCube_iff]
    intro i; rw [PiLp.zero_apply, sub_zero]
    have hnorm : ‖s⁻¹ • x‖ < 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le)]
      calc s⁻¹ * ‖x‖ < s⁻¹ * ρ := mul_lt_mul_of_pos_left hx (inv_pos.2 hs0)
        _ = 1 / 2 := by simp only [s, ρ]; field_simp [hsq_pos.ne']; ring
    have hi : |(s⁻¹ • x).ofLp i| ≤ ‖s⁻¹ • x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (s⁻¹ • x) i
    linarith
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆ ball 0 1 := ball_subset_ball hρ1.le
  rcases hdich with hge | hge
  · have hw_lp := hlp_resc v hv_c2 fun x hx => by
      rw [show hessianMatrix v x = hessianMatrix u x from hessianMatrix_sub_const m]
      exact (hpde x hx).1
    have hlo_w := hstep w hw_c2 (fun z hz => (hw_bounds z hz).1) hw_lp hge
    refine osc_le_of_bounds (fun x hx => ?_) (fun x hx => (hm_bounds x (hball_sub hx)).2)
    obtain ⟨hz_cube, hz_eq⟩ := hpull x hx
    simpa only [w, hz_eq] using hlo_w (s⁻¹ • x) hz_cube
  · let v' : EuclideanSpace ℝ (Fin n) → ℝ := fun x => 1 - v x
    have hv'_c2 : ContDiffOn ℝ 2 v' (ball 0 1) := contDiffOn_const.sub hv_c2
    let w' : EuclideanSpace ℝ (Fin n) → ℝ := fun z => 1 - w z
    have hw'_lp := hlp_resc v' hv'_c2 fun x hx => by
      have hhess : hessianMatrix v' x = -hessianMatrix u x := by
        rw [show v' = fun y => 1 - v y from rfl, hessianMatrix_const_sub 1,
          show hessianMatrix v x = hessianMatrix u x from hessianMatrix_sub_const m]
      rw [hhess, pucciMin_neg hlamLam]; linarith [(hpde x hx).2]
    have hlo_w' := hstep w' (contDiffOn_const.sub hw_c2)
      (fun z hz => sub_nonneg.2 (hw_bounds z hz).2) hw'_lp hge
    have hhi_v : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ, v x ≤ 1 - θ := fun x hx => by
      obtain ⟨hz_cube, hz_eq⟩ := hpull x hx
      have h := hlo_w' (s⁻¹ • x) hz_cube
      simp only [w', w, hz_eq] at h; linarith
    simpa only [sub_zero] using osc_le_of_bounds (fun x hx => (hm_bounds x (hball_sub hx)).1) hhi_v

end DiminishOscElliptic

/-! ### Lemma 3.5 and Theorem 3.4: Interior Hölder Modulus and Weighted Estimate -/

section HolderEstimates

/-- **Lemma 3.5 (`thm:h`, Hölder Modulus of Continuity - Uniformly Elliptic)**: Given ellipticity
constants `0 < λ ≤ Λ`, there exist `α ∈ (0, 1)` and `C ≥ 1` such that for any `u ∈ C²(B₁)` and
nonnegative `f` satisfying `𝒫⁻_{λ,Λ}(D²u) ≤ f` and `𝒫⁺_{λ,Λ}(D²u) ≥ -f` in `B₁`,
`\sup_{r ∈ (0, 1)} r^{-α} \mathrm{osc}_{B_r} u ≤ C (\mathrm{osc}_{B₁} u + ‖f‖_{L^n(B₁)})`. -/
theorem holder_modulus_elliptic {n : ℕ} [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ C ∧
      ∀ u f : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 1) →
        (∀ x ∈ ball 0 1, 0 ≤ f x) →
        (∀ x ∈ ball 0 1,
          pucciMin lam Lam (hessianMatrix u x) ≤ f x ∧
            -f x ≤ pucciMax lam Lam (hessianMatrix u x)) →
        (⨆ r ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-α)) * osc u (ball 0 r)) ≤
          ENNReal.ofReal C *
            (osc u (ball 0 1) + eLpNorm f (ENNReal.ofReal n) (volume.restrict (ball 0 1))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  obtain ⟨δ, ρ₀, θ, hδ0, hδ1, hρ₀0, hρ₀1, hθ0, hθ1, hdim⟩ :=
    diminish_osc_elliptic (n := n) hlam hlamLam
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  set ρ : ℝ := min ρ₀ ((1 - θ) / 2)
  have hρ0 : 0 < ρ := lt_min hρ₀0 (half_pos h1θ)
  have hρ_leρ₀ : ρ ≤ ρ₀ := min_le_left _ _
  have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρ_leρ₀ hρ₀1
  have hρ_lt1θ : ρ < 1 - θ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ_lt1
  have hlogθ : Real.log (1 - θ) < 0 := Real.log_neg h1θ (by linarith)
  set α : ℝ := Real.log (1 - θ) / Real.log ρ
  have hα0 : 0 < α := div_pos_of_neg_of_neg hlogθ hlogρ
  have hα1 : α < 1 := by
    rw [show α = Real.log (1 - θ) / Real.log ρ from rfl, div_lt_one_of_neg hlogρ]
    exact Real.log_lt_log hρ0 hρ_lt1θ
  set C : ℝ := max 1 ((1 - θ)⁻¹ * δ⁻¹)
  refine ⟨α, C, hα0, hα1, le_max_left _ _, fun u f hu hf_nn hpde => ?_⟩
  -- Replace `f` by the continuous dominating Pucci envelope `f₀ ≤ f`.
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := pucciEnvelope lam Lam u
  have hf₀_cont : ContinuousOn f₀ (ball 0 1) :=
    continuousOn_pucciEnvelope hlam hlamLam isOpen_ball hu
  have hf₀_le_f : eLpNorm f₀ (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤
      eLpNorm f (ENNReal.ofReal n) (volume.restrict (ball 0 1)) := by
    refine eLpNorm_mono_ae (hf₀_cont.aestronglyMeasurable measurableSet_ball) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pucciEnvelope_nonneg u x),
      abs_of_nonneg (hf_nn x hx)]
    exact pucciEnvelope_le_of_bounds (hf_nn x hx) (hpde x hx).1 (hpde x hx).2
  set N₀ : ℝ≥0∞ := osc u (ball 0 1) + eLpNorm f₀ (ENNReal.ofReal n) (volume.restrict (ball 0 1))
  set M : ℝ≥0∞ := osc u (ball 0 1) +
    ENNReal.ofReal δ⁻¹ * eLpNorm f₀ (ENNReal.ofReal n) (volume.restrict (ball 0 1))
  have hM_le : M ≤ ENNReal.ofReal δ⁻¹ * N₀ := by
    have h1δ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ⁻¹ :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ((one_le_inv₀ hδ0).2 hδ1.le)
    calc M = 1 * osc u (ball 0 1) +
            ENNReal.ofReal δ⁻¹ * eLpNorm f₀ (ENNReal.ofReal n) (volume.restrict (ball 0 1)) := by
          rw [one_mul]
      _ ≤ ENNReal.ofReal δ⁻¹ * osc u (ball 0 1) +
            ENNReal.ofReal δ⁻¹ * eLpNorm f₀ (ENNReal.ofReal n) (volume.restrict (ball 0 1)) :=
          add_le_add (mul_le_mul_of_nonneg_right h1δ zero_le) le_rfl
      _ = ENNReal.ofReal δ⁻¹ * N₀ := (mul_add _ _ _).symm
  suffices hmain :
      (⨆ r ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-α)) * osc u (ball 0 r)) ≤
        ENNReal.ofReal C * N₀ by
    exact hmain.trans (by dsimp only [N₀]; gcongr)
  by_cases hM_top : M = ⊤
  · have hN_top : N₀ = ⊤ := by
      by_contra hN_ne
      exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN_ne) (top_le_iff.1 (hM_top ▸ hM_le))
    rw [hN_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith [le_max_left 1 ((1 - θ)⁻¹ * δ⁻¹)])).ne']
    exact le_top
  by_cases hM_zero : M = 0
  · have hosc0 : osc u (ball 0 1) = 0 := (add_eq_zero.1 hM_zero).1
    refine iSup₂_le fun r hr => ?_
    have hle0 : osc u (ball 0 r) = 0 :=
      le_zero_iff.1 ((osc_mono u (ball_subset_ball hr.2.le)).trans hosc0.le)
    simp [hle0]
  set m : ℝ := M.toReal
  have hm_pos : 0 < m := ENNReal.toReal_pos hM_zero hM_top
  have hm_eq : ENNReal.ofReal m = M := ENNReal.ofReal_toReal hM_top
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x => m⁻¹ * u x
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x => m⁻¹ * f₀ x
  have hw_cd : ContDiffOn ℝ 2 w (ball 0 1) := contDiffOn_const.mul hu
  have hg_cont : ContinuousOn g (ball 0 1) := continuousOn_const.mul hf₀_cont
  have hw_osc : osc w (ball 0 1) ≤ 1 := by
    rw [show w = fun x => m⁻¹ * u x from rfl, osc_const_mul (inv_nonneg.2 hm_pos.le)]
    calc ENNReal.ofReal m⁻¹ * osc u (ball 0 1)
        ≤ ENNReal.ofReal m⁻¹ * M := mul_le_mul_of_nonneg_left le_self_add zero_le
      _ = 1 := by
          rw [← hm_eq, ← ENNReal.ofReal_mul (inv_nonneg.2 hm_pos.le), inv_mul_cancel₀ hm_pos.ne',
            ENNReal.ofReal_one]
  have hg_lp : eLpNorm g (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ := by
    have hleM : ENNReal.ofReal δ⁻¹ *
        eLpNorm f₀ (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal m :=
      hm_eq.symm ▸ le_add_self
    have hle_lp : eLpNorm f₀ (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤
        ENNReal.ofReal δ * ENNReal.ofReal m := by
      calc eLpNorm f₀ (ENNReal.ofReal n) (volume.restrict (ball 0 1))
          = ENNReal.ofReal δ * (ENNReal.ofReal δ⁻¹ *
              eLpNorm f₀ (ENNReal.ofReal n) (volume.restrict (ball 0 1))) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hδ0.le, mul_inv_cancel₀ hδ0.ne',
              ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal δ * ENNReal.ofReal m := by gcongr
    rw [show g = m⁻¹ • f₀ from rfl, eLpNorm_const_smul,
      Real.eNorm_eq_ofReal (inv_nonneg.2 hm_pos.le)]
    calc ENNReal.ofReal m⁻¹ * eLpNorm f₀ (ENNReal.ofReal n) (volume.restrict (ball 0 1))
        ≤ ENNReal.ofReal m⁻¹ * (ENNReal.ofReal δ * ENNReal.ofReal m) := by gcongr
      _ = ENNReal.ofReal δ * (ENNReal.ofReal m⁻¹ * ENNReal.ofReal m) := by ring
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hm_pos.le), inv_mul_cancel₀ hm_pos.ne',
            ENNReal.ofReal_one, mul_one]
  have hw_pde : ∀ x ∈ ball 0 1,
      pucciMin lam Lam (hessianMatrix w x) ≤ g x ∧ -g x ≤ pucciMax lam Lam (hessianMatrix w x) := by
    intro x hx
    rw [show hessianMatrix w x = m⁻¹ • hessianMatrix u x from
        hessianMatrix_const_mul (hu.contDiffAt (isOpen_ball.mem_nhds hx)) m⁻¹,
      pucciMin_smul_of_nonneg hlamLam (inv_nonneg.2 hm_pos.le),
      pucciMax_smul_of_nonneg hlamLam (inv_nonneg.2 hm_pos.le)]
    exact ⟨mul_le_mul_of_nonneg_left (pucciMin_le_pucciEnvelope u x) (inv_nonneg.2 hm_pos.le), by
      simpa only [g, mul_neg] using
        mul_le_mul_of_nonneg_left (neg_pucciEnvelope_le_pucciMax u x) (inv_nonneg.2 hm_pos.le)⟩
  -- Geometric oscillation decay along `ρ^k` by induction.
  have hpow : ∀ k : ℕ, osc w (ball 0 (ρ ^ k)) ≤ ENNReal.ofReal ((1 - θ) ^ k) := by
    intro k
    induction k with
    | zero => simpa using hw_osc
    | succ k ih =>
      have hρk : 0 < ρ ^ k := pow_pos hρ0 k
      have hρk1 : ρ ^ k ≤ 1 := pow_le_one₀ hρ0.le hρ_lt1.le
      have hθk : 0 < (1 - θ) ^ k := pow_pos h1θ k
      let v : EuclideanSpace ℝ (Fin n) → ℝ := fun z => ((1 - θ) ^ k)⁻¹ * w (ρ ^ k • z)
      let gv : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun z => (((1 - θ) ^ k)⁻¹ * (ρ ^ k) ^ 2) * g (ρ ^ k • z + 0)
      have hv_cd : ContDiffOn ℝ 2 v (ball 0 1) := by
        refine contDiffOn_const.mul (hw_cd.comp (contDiffOn_id.const_smul (ρ ^ k)) fun z hz => ?_)
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_smul, Real.norm_of_nonneg hρk.le]; nlinarith
      have hgv_nn : ∀ z ∈ ball 0 1, 0 ≤ gv z := fun z _ =>
        mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.2 hm_pos.le) (pucciEnvelope_nonneg u _))
      have hv_osc : osc v (ball 0 1) ≤ 1 := by
        rw [show v = fun z => ((1 - θ) ^ k)⁻¹ * (fun y => w (ρ ^ k • y + 0)) z by
            funext z; simp [v], osc_const_mul (inv_nonneg.2 hθk.le),
          osc_comp_affine_ball w 0 hρk 1, mul_one]
        calc ENNReal.ofReal (((1 - θ) ^ k)⁻¹) * osc w (ball 0 (ρ ^ k))
            ≤ ENNReal.ofReal (((1 - θ) ^ k)⁻¹) * ENNReal.ofReal ((1 - θ) ^ k) := by gcongr
          _ = 1 := by
              rw [← ENNReal.ofReal_mul (inv_nonneg.2 hθk.le), inv_mul_cancel₀ hθk.ne',
                ENNReal.ofReal_one]
      have hgv_lp :
          eLpNorm gv (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ := by
        have hmeas : AEStronglyMeasurable g (volume.restrict (ball 0 (ρ ^ k * 1))) := by
          rw [mul_one]
          exact (hg_cont.mono (ball_subset_ball hρk1)).aestronglyMeasurable measurableSet_ball
        have hcomp := eLpNorm_comp_affine_ball hn_pos (0 : EuclideanSpace ℝ (Fin n)) hρk 1 hmeas
        rw [mul_one] at hcomp
        have hcoeff_nn : 0 ≤ ((1 - θ) ^ k)⁻¹ * (ρ ^ k) ^ 2 := by positivity
        have hcoeff_le :
            ((1 - θ) ^ k)⁻¹ * (ρ ^ k) ^ 2 * (ρ ^ k) ^ (-(n : ℝ) / (n : ℝ)) ≤ 1 := by
          have h1 : (ρ ^ k) ^ 2 * (ρ ^ k) ^ (-(n : ℝ) / (n : ℝ)) = ρ ^ k := by
            rw [show -(n : ℝ) / (n : ℝ) = -1 by rw [neg_div, div_self hn_pos.ne'],
              Real.rpow_neg_one, sq, mul_assoc, mul_inv_cancel₀ hρk.ne', mul_one]
          rw [mul_assoc, h1, inv_mul_le_iff₀ hθk, mul_one]
          exact pow_le_pow_left₀ hρ0.le hρ_lt1θ.le k
        rw [show gv = (((1 - θ) ^ k)⁻¹ * (ρ ^ k) ^ 2) • fun z => g (ρ ^ k • z + 0) from rfl,
          eLpNorm_const_smul, hcomp, ← mul_assoc, Real.eNorm_eq_ofReal hcoeff_nn,
          ← ENNReal.ofReal_mul hcoeff_nn]
        calc ENNReal.ofReal (((1 - θ) ^ k)⁻¹ * (ρ ^ k) ^ 2 * (ρ ^ k) ^ (-(n : ℝ) / (n : ℝ))) *
              eLpNorm g (ENNReal.ofReal n) (volume.restrict (ball 0 (ρ ^ k)))
            ≤ ENNReal.ofReal 1 * eLpNorm g (ENNReal.ofReal n) (volume.restrict (ball 0 1)) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal hcoeff_le)
                (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_ball hρk1) le_rfl))
          _ ≤ ENNReal.ofReal δ := by rw [ENNReal.ofReal_one, one_mul]; exact hg_lp
      have hv_pde : ∀ z ∈ ball 0 1,
          pucciMin lam Lam (hessianMatrix v z) ≤ gv z ∧
            -gv z ≤ pucciMax lam Lam (hessianMatrix v z) := by
        intro z hz
        have hz_img : ρ ^ k • z + 0 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          rw [add_zero, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρk.le]
          rw [mem_ball_zero_iff] at hz; nlinarith
        have hw_at : ContDiffAt ℝ 2 w (ρ ^ k • z + 0) :=
          hw_cd.contDiffAt (isOpen_ball.mem_nhds hz_img)
        have haff : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) => ρ ^ k • y + 0) :=
          (contDiff_id.const_smul (ρ ^ k)).add contDiff_const
        have hcomp_at : ContDiffAt ℝ 2 (fun t => w (ρ ^ k • t + 0)) z :=
          ContDiffAt.comp (g := w) z hw_at haff.contDiffAt
        have hhess : hessianMatrix v z =
            (((1 - θ) ^ k)⁻¹ * (ρ ^ k) ^ 2) • hessianMatrix w (ρ ^ k • z + 0) := by
          rw [show v = fun y => ((1 - θ) ^ k)⁻¹ * (fun t => w (ρ ^ k • t + 0)) y by
              funext y; simp [v],
            hessianMatrix_const_mul hcomp_at _, hessianMatrix_comp_affine hw_at, smul_smul]
        have hcoeff_nn : 0 ≤ ((1 - θ) ^ k)⁻¹ * (ρ ^ k) ^ 2 := by positivity
        rw [hhess, pucciMin_smul_of_nonneg hlamLam hcoeff_nn,
          pucciMax_smul_of_nonneg hlamLam hcoeff_nn]
        exact ⟨mul_le_mul_of_nonneg_left (hw_pde _ hz_img).1 hcoeff_nn, by
          simpa only [gv, mul_neg] using mul_le_mul_of_nonneg_left (hw_pde _ hz_img).2 hcoeff_nn⟩
      have hv_dim : ENNReal.ofReal (((1 - θ) ^ k)⁻¹) * osc w (ball 0 (ρ ^ (k + 1))) ≤
          ENNReal.ofReal (1 - θ) := by
        have h := (osc_mono v (ball_subset_ball hρ_leρ₀)).trans
          (hdim v gv hv_cd hgv_nn hgv_lp hv_pde hv_osc)
        rwa [show v = fun z => ((1 - θ) ^ k)⁻¹ * (fun y => w (ρ ^ k • y + 0)) z by
            funext z; simp [v], osc_const_mul (inv_nonneg.2 hθk.le),
          osc_comp_affine_ball w 0 hρk ρ, ← pow_succ] at h
      calc osc w (ball 0 (ρ ^ (k + 1)))
          = ENNReal.ofReal ((1 - θ) ^ k) *
              (ENNReal.ofReal (((1 - θ) ^ k)⁻¹) * osc w (ball 0 (ρ ^ (k + 1)))) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hθk.le, mul_inv_cancel₀ hθk.ne',
              ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal ((1 - θ) ^ k) * ENNReal.ofReal (1 - θ) := by gcongr
        _ = ENNReal.ofReal ((1 - θ) ^ (k + 1)) := by rw [← ENNReal.ofReal_mul hθk.le, pow_succ]
  -- Deduce the continuous-radius bound for every `r ∈ Ioo 0 1`.
  refine iSup₂_le fun r hr => ?_
  have hlogr : Real.log r ≤ 0 := Real.log_nonpos hr.1.le hr.2.le
  set k : ℕ := ⌊Real.log r / Real.log ρ⌋₊
  have hr_le_ρk : r ≤ ρ ^ k := by
    have h1 : (k : ℝ) * Real.log ρ ≥ Real.log r :=
      (le_div_iff_of_neg hlogρ).1 (Nat.floor_le (div_nonneg_of_nonpos hlogr hlogρ.le))
    calc r = Real.exp (Real.log r) := (Real.exp_log hr.1).symm
      _ ≤ Real.exp ((k : ℝ) * Real.log ρ) := Real.exp_le_exp.2 h1
      _ = ρ ^ k := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ0, mul_comm]
  have hρk1_lt_r : ρ ^ (k + 1) < r := by
    have h1 : Real.log r > ((k : ℝ) + 1) * Real.log ρ :=
      (div_lt_iff_of_neg hlogρ).1 (Nat.lt_floor_add_one _)
    calc ρ ^ (k + 1) = Real.exp (((k : ℝ) + 1) * Real.log ρ) := by
          rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one, Real.rpow_def_of_pos hρ0, mul_comm]
      _ < Real.exp (Real.log r) := Real.exp_lt_exp.2 h1
      _ = r := Real.exp_log hr.1
  have hρα : ρ ^ α = 1 - θ := by
    rw [Real.rpow_def_of_pos hρ0, show α = Real.log (1 - θ) / Real.log ρ from rfl,
      mul_div_cancel₀ _ hlogρ.ne, Real.exp_log h1θ]
  have hpow_eq : (1 - θ) ^ k = (1 - θ)⁻¹ * (ρ ^ (k + 1)) ^ α := by
    rw [show (ρ ^ (k + 1)) ^ α = (1 - θ) ^ (k + 1) by
      rw [← Real.rpow_natCast ρ (k + 1), ← Real.rpow_mul hρ0.le, mul_comm ((k + 1 : ℕ) : ℝ) α,
        Real.rpow_mul hρ0.le, hρα, Real.rpow_natCast],
      pow_succ', inv_mul_cancel_left₀ h1θ.ne']
  have hw_r : osc w (ball 0 r) ≤ ENNReal.ofReal ((1 - θ)⁻¹ * r ^ α) :=
    (osc_mono w (ball_subset_ball hr_le_ρk)).trans <| (hpow k).trans <|
      ENNReal.ofReal_le_ofReal (hpow_eq ▸ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (pow_nonneg hρ0.le _) hρk1_lt_r.le hα0.le) (inv_nonneg.2 h1θ.le))
  have hu_r : osc u (ball 0 r) = ENNReal.ofReal m * osc w (ball 0 r) := by
    conv_lhs => rw [show u = fun x => m * w x by funext x; simp [w, hm_pos.ne']]
    exact osc_const_mul hm_pos.le w (ball 0 r)
  calc ENNReal.ofReal (r ^ (-α)) * osc u (ball 0 r)
      = ENNReal.ofReal (r ^ (-α)) * (ENNReal.ofReal m * osc w (ball 0 r)) := by rw [hu_r]
    _ ≤ ENNReal.ofReal (r ^ (-α)) * (ENNReal.ofReal m * ENNReal.ofReal ((1 - θ)⁻¹ * r ^ α)) := by
        gcongr
    _ = ENNReal.ofReal (r ^ (-α) * ((1 - θ)⁻¹ * r ^ α)) * M := by
        rw [hm_eq, mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), mul_comm]
    _ = ENNReal.ofReal (1 - θ)⁻¹ * M := by
        congr 2; rw [mul_left_comm, ← Real.rpow_add hr.1, neg_add_cancel, Real.rpow_zero, mul_one]
    _ ≤ ENNReal.ofReal (1 - θ)⁻¹ * (ENNReal.ofReal δ⁻¹ * N₀) := by gcongr
    _ = ENNReal.ofReal ((1 - θ)⁻¹ * δ⁻¹) * N₀ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 h1θ.le)]
    _ ≤ ENNReal.ofReal C * N₀ := by gcongr; exact le_max_right _ _

/-- **Theorem 3.4 (`thm:ihe`, Interior Hölder Estimate - Uniformly Elliptic)**: Given ellipticity
constants `0 < λ ≤ Λ`, there exist `α ∈ (0, 1)` and `C ≥ 1` such that for every open domain
`Ω ⊆ ℝ^n`, every uniformly elliptic operator `F(M, x)` with constants `[λ, Λ]` on `Ω`, and every
`u ∈ C²(Ω)`, `[u]_{C^{0,α}(Ω)}^{(α)} ≤
  C (\mathrm{osc}_Ω u + ‖F(D²u, ·) - F(0, ·)‖_{L^n(Ω)}^{(1)})`. -/
theorem interior_holder_elliptic {n : ℕ} [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ C ∧
      ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), IsOpen Ω →
        ∀ F : Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
          IsUniformlyEllipticOp F Ω lam Lam →
          ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ 2 u Ω →
            weightedHolderSeminorm u α α Ω ≤
              ENNReal.ofReal C *
                (osc u Ω +
                  weightedLpNorm (fun x => F (hessianMatrix u x) x - F 0 x) n 1 Ω) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  obtain ⟨α, C₁, hα0, hα1, hC₁1, hmod⟩ := holder_modulus_elliptic (n := n) hlam hlamLam
  set C : ℝ := 13 * 2 ^ α * (3 ^ α * C₁)
  have hC1 : 1 ≤ C := by
    have h2 : (1 : ℝ) ≤ 2 ^ α := Real.one_le_rpow (by norm_num) hα0.le
    have h3C : 1 ≤ 3 ^ α * C₁ :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) hα0.le) hC₁1
    nlinarith
  refine ⟨α, C, hα0, hα1, hC1, fun Ω hΩ F hF u hu => ?_⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x => F (hessianMatrix u x) x - F 0 x
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := pucciEnvelope lam Lam u
  have hf₀_cont : ContinuousOn f₀ Ω := continuousOn_pucciEnvelope hlam hlamLam hΩ hu
  have hf₀_le_abs : ∀ x ∈ Ω, f₀ x ≤ |g x| := by
    intro x hx
    have hsym := hessianMatrix_isSymm (hu.contDiffAt (hΩ.mem_nhds hx))
    have hFE := (isUniformlyEllipticOp_def F Ω lam Lam).1 hF (hessianMatrix u x) 0 hsym
      Matrix.isSymm_zero x hx
    rw [sub_zero] at hFE
    exact pucciEnvelope_le_of_bounds (abs_nonneg (g x))
      (hFE.1.trans (le_abs_self (g x))) ((neg_abs_le (g x)).trans hFE.2)
  set B : ℝ≥0∞ := ENNReal.ofReal (3 ^ α * C₁) * (osc u Ω + weightedLpNorm g n 1 Ω)
  have hsixth : ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ r > 0, ball x₀ r ⊆ Ω →
      ENNReal.ofReal (r ^ α) * holderSeminorm u α (ball x₀ (r / 6)) ≤ B := by
    intro x₀ r hr hsub
    rw [holderSeminorm_def, ENNReal.mul_iSup]
    refine iSup_le fun x => ?_; rw [ENNReal.mul_iSup]
    refine iSup_le fun hx => ?_; rw [ENNReal.mul_iSup]
    refine iSup_le fun y => ?_; rw [ENNReal.mul_iSup]
    refine iSup_le fun hy => ?_
    by_cases hxy : y = x
    · subst hxy; simp
    set s : ℝ := r / 3
    have hs : 0 < s := by positivity
    have hball_s_half : ball x s ⊆ ball x₀ (r / 2) := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz hx ⊢
      calc ‖z - x₀‖ = ‖(z - x) + (x - x₀)‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖x - x₀‖ := norm_add_le _ _
        _ < r / 3 + r / 6 := add_lt_add hz hx
        _ = r / 2 := by ring
    have hball_s_Ω : ball x s ⊆ Ω :=
      (hball_s_half.trans (ball_subset_ball (by linarith))).trans hsub
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun z => u (s • z + x)
    let fv : EuclideanSpace ℝ (Fin n) → ℝ := fun z => s ^ 2 * f₀ (s • z + x)
    have haff_ball : (fun z : EuclideanSpace ℝ (Fin n) => s • z + x) '' ball 0 1 = ball x s := by
      simpa using image_affine_ball x hs 1
    have hv_cd : ContDiffOn ℝ 2 v (ball 0 1) :=
      hu.comp ((contDiffOn_id.const_smul s).add contDiffOn_const) fun z hz =>
        hball_s_Ω (haff_ball ▸ ⟨z, hz, rfl⟩)
    have hfv_nn : ∀ z ∈ ball 0 1, 0 ≤ fv z := fun z _ =>
      mul_nonneg (sq_nonneg s) (pucciEnvelope_nonneg u _)
    have hv_pde : ∀ z ∈ ball 0 1,
        pucciMin lam Lam (hessianMatrix v z) ≤ fv z ∧
          -fv z ≤ pucciMax lam Lam (hessianMatrix v z) := by
      intro z hz
      have hu_at : ContDiffAt ℝ 2 u (s • z + x) :=
        hu.contDiffAt (hΩ.mem_nhds (hball_s_Ω (haff_ball ▸ ⟨z, hz, rfl⟩)))
      rw [show v = fun w => u (s • w + x) from rfl, hessianMatrix_comp_affine hu_at,
        pucciMin_smul_of_nonneg hlamLam (sq_nonneg s),
        pucciMax_smul_of_nonneg hlamLam (sq_nonneg s)]
      exact ⟨mul_le_mul_of_nonneg_left (pucciMin_le_pucciEnvelope u _) (sq_nonneg s), by
        simpa only [fv, mul_neg] using
          mul_le_mul_of_nonneg_left (neg_pucciEnvelope_le_pucciMax u _) (sq_nonneg s)⟩
    have hv_osc : osc v (ball 0 1) ≤ osc u Ω := by
      rw [show v = fun z => u (s • z + x) from rfl, osc_comp_affine_ball u x hs 1, mul_one]
      exact osc_mono u hball_s_Ω
    have hfv_lp : eLpNorm fv (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤
        weightedLpNorm g n 1 Ω := by
      have hmeas : AEStronglyMeasurable f₀ (volume.restrict (ball x (s * 1))) := by
        rw [mul_one]
        exact (hf₀_cont.mono hball_s_Ω).aestronglyMeasurable measurableSet_ball
      have hcomp := eLpNorm_comp_affine_ball hn_pos x hs 1 hmeas
      rw [mul_one] at hcomp
      have hf₀_le_g : eLpNorm f₀ (ENNReal.ofReal n) (volume.restrict (ball x s)) ≤
          eLpNorm g (ENNReal.ofReal n) (volume.restrict (ball x s)) := by
        refine eLpNorm_mono_ae (by rw [mul_one] at hmeas; exact hmeas) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pucciEnvelope_nonneg u z)]
        exact hf₀_le_abs z (hball_s_Ω hz)
      have hsr_le : s ≤ r ^ (1 : ℝ) := by rw [Real.rpow_one]; simp only [s]; linarith
      calc eLpNorm fv (ENNReal.ofReal n) (volume.restrict (ball 0 1))
          = ENNReal.ofReal s * eLpNorm f₀ (ENNReal.ofReal n) (volume.restrict (ball x s)) := by
            rw [show fv = (s ^ 2) • fun z => f₀ (s • z + x) from rfl, eLpNorm_const_smul, hcomp,
              ← mul_assoc, Real.eNorm_eq_ofReal (sq_nonneg s), ← ENNReal.ofReal_mul (sq_nonneg s)]
            congr 2
            rw [show -(n : ℝ) / (n : ℝ) = -1 by rw [neg_div, div_self hn_pos.ne'],
              Real.rpow_neg_one, sq, mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
        _ ≤ ENNReal.ofReal (r ^ (1 : ℝ)) *
              eLpNorm g (ENNReal.ofReal n) (volume.restrict (ball x₀ (r / 2))) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hsr_le)
              (hf₀_le_g.trans (eLpNorm_mono_measure _ (Measure.restrict_mono hball_s_half le_rfl)))
        _ ≤ weightedLpNorm g n 1 Ω := ball_le_weightedLpNorm hr hsub
    set R_v : ℝ≥0∞ := ENNReal.ofReal C₁ * (osc u Ω + weightedLpNorm g n 1 Ω)
    have hmod_v : ∀ t ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (t ^ (-α)) * osc v (ball 0 t) ≤ R_v := fun t ht =>
      (le_iSup₂_of_le t ht le_rfl).trans
        ((hmod v fv hv_cd hfv_nn hv_pde).trans (by dsimp only [R_v]; gcongr))
    set ρ : ℝ := ‖y - x‖
    have hρ0 : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hρ_lt : ρ < s := by
      rw [mem_ball, dist_eq_norm] at hx hy
      calc ρ = ‖(y - x₀) - (x - x₀)‖ := by simp only [ρ]; congr 1; abel
        _ ≤ ‖y - x₀‖ + ‖x - x₀‖ := norm_sub_le _ _
        _ < r / 6 + r / 6 := add_lt_add hy hx
        _ = s := by simp only [s]; ring
    set t₀ : ℝ := ρ / s
    have ht₀0 : 0 < t₀ := div_pos hρ0 hs
    have ht₀1 : t₀ < 1 := (div_lt_one hs).2 hρ_lt
    let tseq : ℕ → ℝ := fun k => t₀ + (1 - t₀) / ((k : ℝ) + 2)
    have htseq_mem : ∀ k : ℕ, tseq k ∈ Ioo t₀ 1 := fun k => by
      have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpos : 0 < (1 - t₀) / ((k : ℝ) + 2) := div_pos (sub_pos.2 ht₀1) (by linarith)
      have hlt : (1 - t₀) / ((k : ℝ) + 2) < 1 - t₀ := by
        rw [div_lt_iff₀ (by linarith)]; nlinarith [sub_pos.2 ht₀1]
      exact ⟨by linarith, by linarith⟩
    have htseq_bound : ∀ k : ℕ,
        ENNReal.ofReal ((tseq k) ^ (-α)) * ENNReal.ofReal |u y - u x| ≤ R_v := fun k => by
      have htk_Ioo : tseq k ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans ht₀0 (htseq_mem k).1, (htseq_mem k).2⟩
      have hpt : ENNReal.ofReal |u y - u x| ≤ osc v (ball 0 (tseq k)) := by
        rw [show v = fun z => u (s • z + x) from rfl, osc_comp_affine_ball u x hs (tseq k)]
        refine ofReal_abs_sub_le_osc (mem_ball_self (mul_pos hs htk_Ioo.1)) ?_
        rw [mem_ball, dist_eq_norm]
        calc ‖y - x‖ = s * t₀ := by simp only [t₀, ρ]; field_simp [hs.ne']
          _ < s * tseq k := mul_lt_mul_of_pos_left (htseq_mem k).1 hs
      exact (mul_le_mul_of_nonneg_left hpt zero_le).trans (hmod_v (tseq k) htk_Ioo)
    have htseq_tend : Tendsto tseq atTop (𝓝 t₀) := by
      have hinv : Tendsto (fun k : ℕ => (1 - t₀) * ((k : ℝ) + 2)⁻¹) atTop (𝓝 ((1 - t₀) * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa [tseq, div_eq_mul_inv] using tendsto_const_nhds.add hinv
    have hlim : Tendsto
        (fun k => ENNReal.ofReal ((tseq k) ^ (-α)) * ENNReal.ofReal |u y - u x|)
        atTop (𝓝 (ENNReal.ofReal (t₀ ^ (-α)) * ENNReal.ofReal |u y - u x|)) :=
      ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_ofReal.tendsto _).comp
          ((Real.continuousAt_rpow_const t₀ (-α) (Or.inl ht₀0.ne')).tendsto.comp htseq_tend))
        (Or.inr ENNReal.ofReal_ne_top)
    have hlim_le : ENNReal.ofReal (t₀ ^ (-α)) * ENNReal.ofReal |u y - u x| ≤ R_v :=
      le_of_tendsto hlim (Eventually.of_forall htseq_bound)
    have hpow_alg : r ^ α * (|u y - u x| / ρ ^ α) = 3 ^ α * (t₀ ^ (-α) * |u y - u x|) := by
      have h1 : t₀ ^ (-α) = 3 ^ (-α) * (r ^ α / ρ ^ α) := by
        rw [show t₀ = ρ / (r / 3) from rfl, Real.div_rpow hρ0.le (by positivity),
          Real.div_rpow hr.le (by norm_num), Real.rpow_neg hρ0.le, Real.rpow_neg hr.le,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        field_simp [(Real.rpow_pos_of_pos hρ0 α).ne', (Real.rpow_pos_of_pos hr α).ne',
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) α).ne']
      have h3 : (3 : ℝ) ^ α * (3 : ℝ) ^ (-α) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel, Real.rpow_zero]
      rw [h1]
      calc r ^ α * (|u y - u x| / ρ ^ α)
          = (3 ^ α * 3 ^ (-α)) * (r ^ α / ρ ^ α * |u y - u x|) := by rw [h3]; ring
        _ = 3 ^ α * (3 ^ (-α) * (r ^ α / ρ ^ α) * |u y - u x|) := by ring
    calc ENNReal.ofReal (r ^ α) * ENNReal.ofReal (‖u y - u x‖ / ‖y - x‖ ^ α)
        = ENNReal.ofReal (r ^ α * (|u y - u x| / ρ ^ α)) := by
          rw [Real.norm_eq_abs, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      _ = ENNReal.ofReal (3 ^ α) * (ENNReal.ofReal (t₀ ^ (-α)) * ENNReal.ofReal |u y - u x|) := by
          rw [hpow_alg, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (Real.rpow_nonneg ht₀0.le _)]
      _ ≤ ENNReal.ofReal (3 ^ α) * R_v := by gcongr
      _ = B := by simp only [R_v, B]; rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  calc weightedHolderSeminorm u α α Ω
      ≤ ENNReal.ofReal (13 * 2 ^ α) * B := weightedHolderSeminorm_le_of_sixth hα0 hsixth
    _ = ENNReal.ofReal C * (osc u Ω + weightedLpNorm g n 1 Ω) := by
        simp only [B, C]; rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end HolderEstimates

end Papers.arxiv_2401_14638
