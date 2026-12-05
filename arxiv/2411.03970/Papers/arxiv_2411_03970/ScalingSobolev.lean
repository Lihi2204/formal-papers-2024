module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Alberto Reyes Peña, Olimpio Hiroshi
   Miyagaki, Rodrigo da Silva Rodrigues, "Nonexistence results for a degenerate Goursat type
   Problem", arXiv:2411.03970 (v1), https://arxiv.org/abs/2411.03970. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03970.DomainStarShaped
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Scaling, Weighted Sobolev Spaces, and Critical Exponents (`arXiv:2411.03970v1`)

Formalizes operator comparisons, Section 2 (`arXiv:2411.03970v1`) on nonhomogeneous dilations and
`D`-star-shaped flow invariance, weighted Sobolev spaces `H¹_{m₁, m₂}(Ω)`, and the critical
exponent `2*(m₁, m₂)` in Proposition 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03970

open Complex Filter MeasureTheory Metric MixedTypePDE Set TauCeti
open scoped Topology

/-! ### 1. Operator Special Cases and Weighted Gradient / Flux Comparison -/

/-- At `m₁ = m₂ = 0`, `gellerstedtOp 0 0 u z` reduces to `-(uₓₓ + uᵧᵧ)`. -/
theorem gellerstedtOp_zero_zero (u : ℂ → ℝ) (z : ℂ) :
    gellerstedtOp 0 0 u z = -(fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ u w Complex.I) z Complex.I) := by
  rw [gellerstedtOp_apply]; simp only [pow_zero, neg_mul, one_mul]; ring

/-- At `m₁ = m₂ = 0`, `weightedGrad 0 0 u z = -gellerstedtFlux 0 0 u z`. -/
theorem weightedGrad_zero_zero_eq_neg_gellerstedtFlux (u : ℂ → ℝ) (z : ℂ) :
    weightedGrad 0 0 u z = -gellerstedtFlux 0 0 u z := by
  apply Complex.ext
  · simp [weightedGrad_re]
  · simp [weightedGrad_im]

/-! ### 2. Nonhomogeneous Dilation and Flow -/

/-- Nonhomogeneous dilated function `u_λ(z) = u(λ^{-(m₁+2)} x, λ^{-(m₂+2)} y)`. -/
def dilatedSol (m₁ m₂ : ℕ) (lam : ℝ) (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  u (nonhomogeneousDilate (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) lam z)

/-- Definitional unfolding for `dilatedSol`. -/
theorem dilatedSol_def (m₁ m₂ : ℕ) (lam : ℝ) (u : ℂ → ℝ) :
    dilatedSol m₁ m₂ lam u =
      fun z ↦ u (nonhomogeneousDilate (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) lam z) := by
  unfold dilatedSol; rfl

/-- Evaluation formula for `dilatedSol`. -/
theorem dilatedSol_apply (m₁ m₂ : ℕ) (lam : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    dilatedSol m₁ m₂ lam u z = u (nonhomogeneousDilate (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) lam z) :=
  congrFun (dilatedSol_def m₁ m₂ lam u) z

/-- Operator covariance `𝒪(u_λ)(z) = λ^{m₁ m₂ - 4} 𝒪(u)(ϕ_λ(z))` for `0 < lam`. -/
theorem gellerstedtOp_dilatedSol {m₁ m₂ : ℕ} {lam : ℝ} (hlam : 0 < lam) {u : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u (nonhomogeneousDilate (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) lam z)) :
    gellerstedtOp m₁ m₂ (dilatedSol m₁ m₂ lam u) z = lam ^ ((m₁ : ℝ) * m₂ - 4) *
      gellerstedtOp m₁ m₂ u (nonhomogeneousDilate (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) lam z) := by
  rw [dilatedSol_def]; exact gellerstedtOp_comp_nonhomogeneousDilate hlam hu

/-- Preservation of homogeneous `𝒪`-solutions under `dilatedSol` for `0 < lam`. -/
theorem gellerstedtOp_dilatedSol_eq_zero {m₁ m₂ : ℕ} {lam : ℝ} (hlam : 0 < lam) {u : ℂ → ℝ}
    {z : ℂ} (hu : ContDiffAt ℝ 2 u (nonhomogeneousDilate (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) lam z))
    (hsol : gellerstedtOp m₁ m₂ u (nonhomogeneousDilate (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) lam z) = 0) :
    gellerstedtOp m₁ m₂ (dilatedSol m₁ m₂ lam u) z = 0 := by
  rw [gellerstedtOp_dilatedSol hlam hu, hsol, mul_zero]

/-- Asymptotic contraction `ℱ_t(z) → 0` as `t → +∞`. -/
theorem nonhomogeneousFlow_tendsto_zero (m₁ m₂ : ℕ) (z : ℂ) :
    Tendsto (fun t ↦ nonhomogeneousFlow (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) t z) atTop (𝓝 0) :=
  tendsto_nonhomogeneousFlow_zero (by positivity) (by positivity) z

private def flowHomeomorph (α β t : ℝ) : ℂ ≃ₜ ℂ :=
  let hc : ∀ s : ℝ, Continuous (nonhomogeneousFlow α β s) := fun s ↦ by
    rw [show nonhomogeneousFlow α β s = fun z : ℂ ↦ ((Real.exp (-α * s) * z.re : ℝ) : ℂ) +
      ((Real.exp (-β * s) * z.im : ℝ) : ℂ) * Complex.I from funext fun z ↦
      Complex.ext
        (by rw [nonhomogeneousFlow_re]; simp only [Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.ofReal_im,
          mul_one, add_zero])
        (by rw [nonhomogeneousFlow_im]; simp only [Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, Complex.ofReal_re,
          mul_one, zero_add])]
    exact (Complex.continuous_ofReal.comp (continuous_const.mul Complex.continuous_re)).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul Complex.continuous_im)).mul
        continuous_const)
  have hinv : ∀ s z, nonhomogeneousFlow α β (-s) (nonhomogeneousFlow α β s z) = z :=
    fun s z ↦ by
      apply Complex.ext
      · rw [nonhomogeneousFlow_re, nonhomogeneousFlow_re, ← mul_assoc, ← Real.exp_add,
          show -α * -s + -α * s = 0 by ring, Real.exp_zero, one_mul]
      · rw [nonhomogeneousFlow_im, nonhomogeneousFlow_im, ← mul_assoc, ← Real.exp_add,
          show -β * -s + -β * s = 0 by ring, Real.exp_zero, one_mul]
  { toFun := nonhomogeneousFlow α β t
    invFun := nonhomogeneousFlow α β (-t)
    left_inv := hinv t
    right_inv z := by have h := hinv (-t) z; rwa [neg_neg] at h
    continuous_toFun := hc t
    continuous_invFun := hc (-t) }

/-- For a regular open `D`-star-shaped domain `Ω` (`interior (closure Ω) = Ω`), the forward
nonhomogeneous flow `nonhomogeneousFlow α β t` maps `Ω` into itself for every `0 ≤ t`. -/
theorem nonhomogeneousFlow_mem_of_isDStarShaped {α β : ℝ} {Ω : Set ℂ}
    (hΩ_reg : interior (closure Ω) = Ω) (hstar : IsDStarShaped α β Ω)
    {z : ℂ} (hz : z ∈ Ω) {t : ℝ} (ht : 0 ≤ t) :
    nonhomogeneousFlow α β t z ∈ Ω := by
  let e := flowHomeomorph α β t
  have himg : (e : ℂ → ℂ) '' closure Ω ⊆ closure Ω := by
    rintro _ ⟨w, hw, rfl⟩
    exact (isDStarShaped_iff α β Ω).mp hstar w hw t ht
  change (e : ℂ → ℂ) z ∈ Ω
  rw [← hΩ_reg] at hz ⊢
  exact interior_mono himg (e.image_interior (closure Ω) ▸ ⟨z, hz, rfl⟩)

/-- The inside `filledHull C \ C` of a planar Jordan curve `C ⊆ ℂ` is a regular open set:
`interior (closure (filledHull C \ C)) = filledHull C \ C`. -/
theorem regularOpen_of_isJordanCurve {C : Set ℂ} (hC : IsJordanCurve C) :
    interior (closure (filledHull C \ C)) = filledHull C \ C := by
  rw [hC.closure_filledHull_sdiff, hC.interior_filledHull]

/-! ### 3. Weighted Sobolev Norm Properties (`\eqref{N1}`–`\eqref{N2}`) -/

private lemma l2_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ) (hg2 : Integrable (fun x ↦ (g x) ^ 2) μ)
    (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  have hd := discrim_le_zero (a := ∫ x, (g x) ^ 2 ∂μ) (b := -2 * ∫ x, f x * g x ∂μ)
    (c := ∫ x, (f x) ^ 2 ∂μ) fun t ↦ by
    have h1 : (fun x ↦ (f x - t * g x) ^ 2) = fun x ↦
        t ^ 2 * (g x) ^ 2 + ((-2 * t) * (f x * g x) + (f x) ^ 2) := funext fun _ ↦ by ring
    have hle := h1 ▸ integral_nonneg (μ := μ) fun x ↦ sq_nonneg (f x - t * g x)
    have hI1 := integral_add (hg2.const_mul (t ^ 2)) ((hfg.const_mul (-2 * t)).add hf2)
    have hI2 := integral_add (hfg.const_mul (-2 * t)) hf2
    simp only [Pi.add_apply, integral_const_mul] at hI1 hI2; linarith
  rw [discrim] at hd; linarith

private lemma integral_le_sq_sum_of_ae {μ : Measure ℂ} {f g k : ℂ → ℝ}
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hkm : AEStronglyMeasurable k μ) (hf2 : Integrable (fun z ↦ (f z) ^ 2) μ)
    (hg2 : Integrable (fun z ↦ (g z) ^ 2) μ) (hk0 : ∀ᵐ z ∂μ, 0 ≤ k z)
    (hkle : ∀ᵐ z ∂μ, k z ≤ (f z) ^ 2 + 2 * (f z * g z) + (g z) ^ 2) :
    ∫ z, k z ∂μ ≤ (√(∫ z, (f z) ^ 2 ∂μ) + √(∫ z, (g z) ^ 2 ∂μ)) ^ 2 := by
  have hfg : Integrable (fun z ↦ f z * g z) μ := ((hf2.add hg2).const_mul (1 / 2 : ℝ)).mono'
    (hfm.mul hgm) (.of_forall fun z ↦ by
      change ‖f z * g z‖ ≤ 1 / 2 * ((f z) ^ 2 + (g z) ^ 2)
      rw [Real.norm_eq_abs, abs_mul, ← sq_abs (f z), ← sq_abs (g z)]
      linarith [two_mul_le_add_sq |f z| |g z|])
  have hkI : Integrable k μ := ((hf2.add hg2).const_mul 2).mono' hkm <| (hk0.and hkle).mono
    fun z ⟨h0, _⟩ ↦ by rw [Real.norm_of_nonneg h0]; change _ ≤ 2 * ((f z) ^ 2 + (g z) ^ 2)
                       nlinarith [sq_nonneg (f z - g z)]
  have hI1 := integral_add (hf2.add (hfg.const_mul 2)) hg2
  have hI2 := integral_add hf2 (hfg.const_mul 2)
  simp only [Pi.add_apply, integral_const_mul] at hI1 hI2
  have hm : ∫ z, k z ∂μ ≤ ∫ z, (f z) ^ 2 ∂μ + 2 * ∫ z, f z * g z ∂μ + ∫ z, (g z) ^ 2 ∂μ :=
    (integral_mono_ae hkI ((hf2.add (hfg.const_mul 2)).add hg2) hkle).trans_eq
      (by change ∫ z, _ ∂μ = _; dsimp only [Pi.add_apply] at hI1 hI2 ⊢; rw [hI1, hI2])
  have hcs : ∫ z, f z * g z ∂μ ≤ √(∫ z, (f z) ^ 2 ∂μ) * √(∫ z, (g z) ^ 2 ∂μ) :=
    (Real.le_sqrt_of_sq_le le_rfl).trans <| (Real.sqrt_le_sqrt (l2_cs hf2 hg2 hfg)).trans_eq
      (Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _) _)
  nlinarith [Real.sq_sqrt (integral_nonneg (μ := μ) fun z ↦ sq_nonneg (f z)),
    Real.sq_sqrt (integral_nonneg (μ := μ) fun z ↦ sq_nonneg (g z))]

/-- Nonnegativity of `weightedGradL2NormSq`. -/
theorem weightedGradL2NormSq_nonneg (m₁ m₂ : ℕ) (Ω : Set ℂ) (u : ℂ → ℝ) :
    0 ≤ weightedGradL2NormSq m₁ m₂ Ω u :=
  weightedGradL2NormSq_def m₁ m₂ Ω u ▸
    integral_nonneg fun z ↦ by rw [gellerstedtWeightedGradSq_apply]; positivity

/-- Nonnegativity of `weightedSobolevNormSq`. -/
theorem weightedSobolevNormSq_nonneg (m₁ m₂ : ℕ) (Ω : Set ℂ) (u : ℂ → ℝ) :
    0 ≤ weightedSobolevNormSq m₁ m₂ Ω u := weightedSobolevNormSq_def m₁ m₂ Ω u ▸
  add_nonneg (weightedGradL2NormSq_nonneg m₁ m₂ Ω u) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Nonnegativity of `weightedSobolevNorm`. -/
theorem weightedSobolevNorm_nonneg (m₁ m₂ : ℕ) (Ω : Set ℂ) (u : ℂ → ℝ) :
    0 ≤ weightedSobolevNorm m₁ m₂ Ω u := weightedSobolevNorm_def m₁ m₂ Ω u ▸ Real.sqrt_nonneg _

/-- Absolute homogeneity `‖c u‖_{H¹_{m₁, m₂}(Ω)} = |c| ‖u‖_{H¹_{m₁, m₂}(Ω)}`. -/
theorem weightedSobolevNorm_smul {m₁ m₂ : ℕ} {Ω : Set ℂ} {u : ℂ → ℝ} (c : ℝ)
    (hΩ : IsOpen Ω) (hu : DifferentiableOn ℝ u Ω) :
    weightedSobolevNorm m₁ m₂ Ω (fun z ↦ c * u z) = |c| * weightedSobolevNorm m₁ m₂ Ω u := by
  have hg : EqOn (gellerstedtWeightedGradSq m₁ m₂ (fun z ↦ c * u z))
      (fun z ↦ c ^ 2 * gellerstedtWeightedGradSq m₁ m₂ u z) Ω := fun z hz ↦ by
    have hfd := ((hu.differentiableAt (hΩ.mem_nhds hz)).hasFDerivAt.const_mul c).fderiv
    simp only [gellerstedtWeightedGradSq_apply, hfd, smul_apply, smul_eq_mul]; ring
  rw [weightedSobolevNorm_def, weightedSobolevNorm_def, weightedSobolevNormSq_def,
    weightedSobolevNormSq_def, weightedGradL2NormSq_def, weightedGradL2NormSq_def,
    setIntegral_congr_fun hΩ.measurableSet hg, integral_const_mul,
    show (fun z ↦ (c * u z) ^ 2) = fun z ↦ c ^ 2 * (u z) ^ 2 from funext fun _ ↦ by ring,
    integral_const_mul, ← mul_add, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Definiteness of `weightedSobolevNorm` on open sets for continuous `u` with `u² ∈ L¹(Ω)`. -/
theorem weightedSobolevNorm_eq_zero_iff {m₁ m₂ : ℕ} {Ω : Set ℂ} {u : ℂ → ℝ}
    (hΩ : IsOpen Ω) (hu_cont : ContinuousOn u Ω) (hu_int : IntegrableOn (fun z ↦ (u z) ^ 2) Ω) :
    weightedSobolevNorm m₁ m₂ Ω u = 0 ↔ ∀ z ∈ Ω, u z = 0 := by
  refine ⟨fun hn z hz ↦ ?_, fun hzero ↦ ?_⟩
  · rw [weightedSobolevNorm_def, Real.sqrt_eq_zero (weightedSobolevNormSq_nonneg _ _ _ _),
      weightedSobolevNormSq_def] at hn
    have hl20 : ∫ z in Ω, (u z) ^ 2 = 0 := by
      linarith [weightedGradL2NormSq_nonneg m₁ m₂ Ω u,
        integral_nonneg (μ := volume.restrict Ω) fun z ↦ sq_nonneg (u z)]
    have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hu_int).mp hl20
    by_contra hne
    have hnhds : ∀ᶠ w in 𝓝 z, 0 < (u w) ^ 2 := (nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hz)) ▸
      ((hu_cont z hz).pow 2).eventually (Ioi_mem_nhds (sq_pos_iff.mpr hne))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hnhds.and (hΩ.mem_nhds hz))
    have hpos : 0 < (volume.restrict Ω) (ball z r) := by
      rw [Measure.restrict_apply isOpen_ball.measurableSet,
        inter_eq_left.mpr fun _ hw ↦ (hr_sub hw).2]
      exact isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr_pos)
    exact (hpos.trans_le ((ae_iff.mp hae) ▸ measure_mono fun _ hw ↦ (hr_sub hw).1.ne')).false
  · have hg0 : EqOn (gellerstedtWeightedGradSq m₁ m₂ u) (fun _ ↦ 0) Ω := fun z hz ↦ by
      have hev : u =ᶠ[𝓝 z] (0 : ℂ → ℝ) :=
        eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hz, hzero⟩
      simp [gellerstedtWeightedGradSq_apply, hev.fderiv_eq]
    rw [weightedSobolevNorm_def, weightedSobolevNormSq_def, weightedGradL2NormSq_def,
      setIntegral_congr_fun hΩ.measurableSet hg0, setIntegral_congr_fun hΩ.measurableSet
        (f := fun z ↦ (u z) ^ 2) (g := fun _ ↦ 0) fun z hz ↦ by dsimp; rw [hzero z hz]; norm_num]
    simp only [integral_zero, add_zero, Real.sqrt_zero]

/-- Minkowski triangle inequality for `weightedSobolevNorm` on open sets. -/
theorem weightedSobolevNorm_add_le {m₁ m₂ : ℕ} {Ω : Set ℂ} {u v : ℂ → ℝ}
    (hΩ : IsOpen Ω) (hu_diff : DifferentiableOn ℝ u Ω) (hv_diff : DifferentiableOn ℝ v Ω)
    (hu_int : IntegrableOn (fun z ↦ (u z) ^ 2) Ω)
    (hv_int : IntegrableOn (fun z ↦ (v z) ^ 2) Ω)
    (hgu_int : IntegrableOn (gellerstedtWeightedGradSq m₁ m₂ u) Ω)
    (hgv_int : IntegrableOn (gellerstedtWeightedGradSq m₁ m₂ v) Ω) :
    weightedSobolevNorm m₁ m₂ Ω (fun z ↦ u z + v z) ≤
      weightedSobolevNorm m₁ m₂ Ω u + weightedSobolevNorm m₁ m₂ Ω v := by
  let μ := volume.restrict Ω
  have hgsq : ∀ w : ℂ → ℝ, (fun z ↦ ‖weightedGrad m₁ m₂ w z‖ ^ 2) =
      gellerstedtWeightedGradSq m₁ m₂ w := fun w ↦ funext fun z ↦ norm_sq_weightedGrad_eq _ _ _ z
  have hgm_w : ∀ {w : ℂ → ℝ}, Integrable (gellerstedtWeightedGradSq m₁ m₂ w) μ →
      AEStronglyMeasurable (fun z ↦ ‖weightedGrad m₁ m₂ w z‖) μ := fun {w} hw ↦
    (funext fun z ↦ by rw [← norm_sq_weightedGrad_eq, Real.sqrt_sq (norm_nonneg _)] :
      (fun z ↦ ‖weightedGrad m₁ m₂ w z‖) = fun z ↦ √(gellerstedtWeightedGradSq m₁ m₂ w z)) ▸
      Real.continuous_sqrt.comp_aestronglyMeasurable hw.aestronglyMeasurable
  have hgm : AEStronglyMeasurable (gellerstedtWeightedGradSq m₁ m₂ (fun z ↦ u z + v z)) μ := by
    rw [show gellerstedtWeightedGradSq m₁ m₂ (fun z ↦ u z + v z) = fun z ↦
      |z.im| ^ m₁ * (fderiv ℝ (fun w ↦ u w + v w) z 1) ^ 2 +
        |z.re| ^ m₂ * (fderiv ℝ (fun w ↦ u w + v w) z Complex.I) ^ 2 from
      funext fun z ↦ gellerstedtWeightedGradSq_apply m₁ m₂ _ z]
    exact (((Complex.continuous_im.abs.measurable.pow_const _).mul ((measurable_fderiv_apply_const
      ℝ _ 1).pow_const _)).add ((Complex.continuous_re.abs.measurable.pow_const _).mul
      ((measurable_fderiv_apply_const ℝ _ Complex.I).pow_const _))).aestronglyMeasurable
  have hgrad_le := integral_le_sq_sum_of_ae (hgm_w hgu_int) (hgm_w hgv_int) hgm (hgsq u ▸ hgu_int)
    (hgsq v ▸ hgv_int) (.of_forall fun z ↦ by rw [gellerstedtWeightedGradSq_apply]; positivity) (by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      have hfd : fderiv ℝ (fun w ↦ u w + v w) z = fderiv ℝ u z + fderiv ℝ v z :=
        ((hu_diff.differentiableAt (hΩ.mem_nhds hz)).hasFDerivAt.add
          (hv_diff.differentiableAt (hΩ.mem_nhds hz)).hasFDerivAt).fderiv
      have hlin : weightedGrad m₁ m₂ (fun w ↦ u w + v w) z =
          weightedGrad m₁ m₂ u z + weightedGrad m₁ m₂ v z := by
        apply Complex.ext <;>
          simp only [weightedGrad_re, weightedGrad_im, add_re, add_im, hfd, add_apply] <;> ring
      rw [← norm_sq_weightedGrad_eq, hlin]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans_eq (by ring))
  have hsum_m : AEStronglyMeasurable (fun z ↦ (u z + v z) ^ 2) μ := show AEStronglyMeasurable
    ((u + v) ^ 2) μ from ((hu_diff.continuousOn.add hv_diff.continuousOn).pow
      2).aestronglyMeasurable hΩ.measurableSet
  have hu_le : ∫ z in Ω, (u z + v z) ^ 2 ≤
      (√(∫ z in Ω, (u z) ^ 2) + √(∫ z in Ω, (v z) ^ 2)) ^ 2 :=
    integral_le_sq_sum_of_ae (hu_diff.continuousOn.aestronglyMeasurable hΩ.measurableSet)
      (hv_diff.continuousOn.aestronglyMeasurable hΩ.measurableSet) hsum_m hu_int hv_int
      (.of_forall fun _ ↦ sq_nonneg _) (.of_forall fun _ ↦ le_of_eq (by ring))
  rw [hgsq u, hgsq v, ← weightedGradL2NormSq_def m₁ m₂ Ω u, ← weightedGradL2NormSq_def m₁ m₂ Ω v,
    ← weightedGradL2NormSq_def m₁ m₂ Ω] at hgrad_le
  set Au := weightedGradL2NormSq m₁ m₂ Ω u; set Av := weightedGradL2NormSq m₁ m₂ Ω v
  set Bu := ∫ z in Ω, (u z) ^ 2; set Bv := ∫ z in Ω, (v z) ^ 2
  have hAu := weightedGradL2NormSq_nonneg m₁ m₂ Ω u
  have hAv := weightedGradL2NormSq_nonneg m₁ m₂ Ω v
  have hBu : 0 ≤ Bu := integral_nonneg fun _ ↦ sq_nonneg _
  have hBv : 0 ≤ Bv := integral_nonneg fun _ ↦ sq_nonneg _
  have hcross_sq : (√Au * √Av + √Bu * √Bv) ^ 2 ≤ (Au + Bu) * (Av + Bv) := by
    nlinarith [Real.sq_sqrt hAu, Real.sq_sqrt hAv, Real.sq_sqrt hBu, Real.sq_sqrt hBv,
      sq_nonneg (√Au * √Bv - √Bu * √Av)]
  have hcross : √Au * √Av + √Bu * √Bv ≤ √(Au + Bu) * √(Av + Bv) :=
    (Real.le_sqrt_of_sq_le hcross_sq).trans_eq (Real.sqrt_mul (add_nonneg hAu hBu) _)
  rw [weightedSobolevNorm_def]; refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (add_nonneg
    (weightedSobolevNorm_nonneg _ _ _ _) (weightedSobolevNorm_nonneg _ _ _ _)))
  rw [weightedSobolevNormSq_def, weightedSobolevNorm_def, weightedSobolevNorm_def,
    weightedSobolevNormSq_def, weightedSobolevNormSq_def]
  change weightedGradL2NormSq m₁ m₂ Ω (fun z ↦ u z + v z) + ∫ z in Ω, (u z + v z) ^ 2 ≤
    (√(Au + Bu) + √(Av + Bv)) ^ 2
  nlinarith [hgrad_le, hu_le, hcross, Real.sq_sqrt hAu, Real.sq_sqrt hAv, Real.sq_sqrt hBu,
    Real.sq_sqrt hBv, Real.sq_sqrt (add_nonneg hAu hBu), Real.sq_sqrt (add_nonneg hAv hBv)]

/-! ### 4. Dilation Scaling of `L^p` and Weighted `L²`-Gradient Norms (`L390–400`) -/

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma fderiv_eq_zero_of_notMem {Ω : Set ℂ} {u : ℂ → ℝ} (htsupp : tsupport u ⊆ Ω)
    {z : ℂ} (hz : z ∉ Ω) : fderiv ℝ u z = 0 := by
  have h_ev : u =ᶠ[𝓝 z] 0 := mem_of_superset ((isClosed_tsupport (f := u)).isOpen_compl.mem_nhds
    fun h ↦ hz (htsupp h)) fun _ hw ↦ image_eq_zero_of_notMem_tsupport hw
  rw [h_ev.fderiv_eq]; simp

private def dilateLinearMap (α β r : ℝ) : ℂ →L[ℝ] ℂ :=
  (r ^ (-α) • Complex.reCLM).smulRight (1 : ℂ) + (r ^ (-β) • Complex.imCLM).smulRight Complex.I

private lemma dilateLinearMap_apply (α β r : ℝ) (z : ℂ) :
    dilateLinearMap α β r z = nonhomogeneousDilate α β r z := by
  apply Complex.ext <;> simp [dilateLinearMap]

private lemma dilateLinearMap_det (α β r : ℝ) :
    (dilateLinearMap α β r).det = r ^ (-α) * r ^ (-β) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, dilateLinearMap]

private lemma nonhomogeneousDilate_comp_eq {α β r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : r * s = 1) (z : ℂ) : nonhomogeneousDilate α β r (nonhomogeneousDilate α β s z) = z := by
  apply Complex.ext <;> simp [← mul_assoc, ← Real.mul_rpow hr.le hs.le, hrs]

private lemma setIntegral_eq_dilate_inv {m₁ m₂ : ℕ} {Ω : Set ℂ} {lam : ℝ} (hlam : 0 < lam)
    {Φ : ℂ → ℝ} (hΦ_out : ∀ z, z ∉ Ω → Φ z = 0)
    (hΦ_inv_out : ∀ w, w ∉ Ω → Φ (nonhomogeneousDilate (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) lam⁻¹ w) = 0) :
    ∫ z in Ω, Φ z = lam ^ ((m₁ : ℝ) + m₂ + 4) *
      ∫ w in Ω, Φ (nonhomogeneousDilate (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) lam⁻¹ w) := by
  let α : ℝ := m₁ + 2; let β : ℝ := m₂ + 2
  let ψ := nonhomogeneousDilate α β lam⁻¹; let Lψ := dilateLinearMap α β lam⁻¹
  have hdet : |Lψ.det| = lam ^ ((m₁ : ℝ) + m₂ + 4) := by
    rw [dilateLinearMap_det, Real.inv_rpow hlam.le, Real.inv_rpow hlam.le, Real.rpow_neg hlam.le,
      Real.rpow_neg hlam.le, inv_inv, inv_inv, ← Real.rpow_add hlam,
      abs_of_pos (Real.rpow_pos_of_pos hlam _)]
    congr 1; ring
  have hci := nonhomogeneousDilate_comp_eq (α := α) (β := β) (inv_pos.mpr hlam) hlam
    (inv_mul_cancel₀ hlam.ne')
  have hic := nonhomogeneousDilate_comp_eq (α := α) (β := β) hlam (inv_pos.mpr hlam)
    (mul_inv_cancel₀ hlam.ne')
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hΦ_out, ← setIntegral_univ,
    ← (eq_univ_of_forall fun z ↦ ⟨_, trivial, hci z⟩ : ψ '' univ = univ),
    integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun x _ ↦ (show ψ = Lψ from funext fun z ↦ (dilateLinearMap_apply α β lam⁻¹ z).symm) ▸
        Lψ.hasFDerivAt.hasFDerivWithinAt) (fun _ _ _ _ h ↦ by
          have h1 := congrArg (nonhomogeneousDilate α β lam) h; rwa [hic, hic] at h1)]
  simp_rw [smul_eq_mul, hdet]
  rw [setIntegral_univ, integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero hΦ_inv_out]

/-- Scaling identity `∫_Ω |u_λ|^p = λ^{m₁ + m₂ + 4} ∫_Ω |u|^p` for `u ∈ C⁰_c(Ω)`. -/
theorem integral_dilatedSol_abs_rpow {m₁ m₂ : ℕ} {Ω : Set ℂ} {lam p : ℝ}
    (hlam : 0 < lam) (hp : 0 < p) {u : ℂ → ℝ} (htsupp_u : tsupport u ⊆ Ω)
    (htsupp_dil : nonhomogeneousDilate (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) lam ⁻¹' tsupport u ⊆ Ω) :
    ∫ z in Ω, |dilatedSol m₁ m₂ lam u z| ^ p =
      lam ^ ((m₁ : ℝ) + m₂ + 4) * ∫ z in Ω, |u z| ^ p := by
  have hic := nonhomogeneousDilate_comp_eq (α := (m₁ : ℝ) + 2) (β := (m₂ : ℝ) + 2)
    hlam (inv_pos.mpr hlam) (mul_inv_cancel₀ hlam.ne')
  rw [setIntegral_eq_dilate_inv hlam (fun z hz ↦ by
      rw [dilatedSol_apply, image_eq_zero_of_notMem_tsupport (fun h ↦ hz (htsupp_dil h))]
      simp [hp.ne']) (fun w hw ↦ by
      rw [dilatedSol_apply, hic, image_eq_zero_of_notMem_tsupport (fun h ↦ hw (htsupp_u h))]
      simp [hp.ne'])]
  congr 1; exact integral_congr_ae (.of_forall fun w ↦ by dsimp only; rw [dilatedSol_apply, hic])

/-- Scaling identity `‖∇_{m₁, m₂} u_λ‖²_{L²(Ω)} = λ^{m₁ + m₂ + m₁ m₂} ‖∇_{m₁, m₂} u‖²_{L²(Ω)}`. -/
theorem weightedGradL2NormSq_dilatedSol {m₁ m₂ : ℕ} {Ω : Set ℂ} {lam : ℝ}
    (hlam : 0 < lam) {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (htsupp_u : tsupport u ⊆ Ω)
    (htsupp_dil : nonhomogeneousDilate (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) lam ⁻¹' tsupport u ⊆ Ω) :
    weightedGradL2NormSq m₁ m₂ Ω (dilatedSol m₁ m₂ lam u) =
      lam ^ ((m₁ : ℝ) + m₂ + m₁ * m₂) * weightedGradL2NormSq m₁ m₂ Ω u := by
  let α : ℝ := m₁ + 2; let β : ℝ := m₂ + 2; let Lφ := dilateLinearMap α β lam
  let ψ := nonhomogeneousDilate α β lam⁻¹
  have hic := nonhomogeneousDilate_comp_eq (α := α) (β := β) hlam (inv_pos.mpr hlam)
    (mul_inv_cancel₀ hlam.ne')
  have hdil_out : ∀ z, z ∉ Ω →
      gellerstedtWeightedGradSq m₁ m₂ (dilatedSol m₁ m₂ lam u) z = 0 := fun z hz ↦ by
    have hφ : nonhomogeneousDilate α β lam = Lφ :=
      funext fun z ↦ (dilateLinearMap_apply α β lam z).symm
    have h_ev : dilatedSol m₁ m₂ lam u =ᶠ[𝓝 z] 0 :=
      mem_of_superset ((hφ ▸ (isClosed_tsupport (f := u)).isOpen_compl.preimage
        Lφ.continuous).mem_nhds fun h ↦ hz (htsupp_dil h)) fun w hw ↦ by
          change dilatedSol m₁ m₂ lam u w = 0
          rw [dilatedSol_apply]; exact image_eq_zero_of_notMem_tsupport hw
    simp [gellerstedtWeightedGradSq_apply, h_ev.fderiv_eq]
  have hgrad_scale : ∀ w : ℂ, gellerstedtWeightedGradSq m₁ m₂ (dilatedSol m₁ m₂ lam u) (ψ w) =
      lam ^ ((m₁ : ℝ) * m₂ - 4) * gellerstedtWeightedGradSq m₁ m₂ u w := fun w ↦ by
    have hcd : fderiv ℝ (dilatedSol m₁ m₂ lam u) (ψ w) = (fderiv ℝ u w).comp Lφ :=
      (funext fun z ↦ by rw [dilatedSol_apply, Function.comp_apply, dilateLinearMap_apply] :
        dilatedSol m₁ m₂ lam u = u ∘ Lφ) ▸ (((by
          rw [dilateLinearMap_apply, hic]; exact (hu.differentiable one_ne_zero w).hasFDerivAt :
          HasFDerivAt u (fderiv ℝ u w) (Lφ (ψ w)))).comp (ψ w) Lφ.hasFDerivAt).fderiv
    have hL1 : Lφ 1 = (lam ^ (-α) : ℝ) • (1 : ℂ) := by
      apply Complex.ext <;> simp [Lφ, dilateLinearMap]
    have hLI : Lφ Complex.I = (lam ^ (-β) : ℝ) • Complex.I := by
      apply Complex.ext <;> simp [Lφ, dilateLinearMap]
    have hrpow : ∀ (e : ℝ) (n : ℕ) (x : ℝ), |lam ^ e * x| ^ n = lam ^ ((n : ℝ) * e) * |x| ^ n :=
      fun e n x ↦ by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlam e), mul_pow,
          ← Real.rpow_natCast (lam ^ e) n, ← Real.rpow_mul hlam.le, mul_comm e (n : ℝ)]
    have hexp : ∀ a b e : ℝ, a + 2 * b = e → lam ^ a * (lam ^ b) ^ 2 = lam ^ e := fun a b e h ↦ by
      rw [← Real.rpow_natCast (lam ^ b) 2, ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam,
        show a + b * ((2 : ℕ) : ℝ) = e by push_cast; linarith]
    have hx_e := hexp ((m₁ : ℝ) * β) (-α) ((m₁ : ℝ) * m₂ - 4) (by dsimp [α, β]; ring)
    have hy_e := hexp ((m₂ : ℝ) * α) (-β) ((m₁ : ℝ) * m₂ - 4) (by dsimp [α, β]; ring)
    rw [gellerstedtWeightedGradSq_apply, gellerstedtWeightedGradSq_apply, hcd,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hL1, hLI, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul, mul_pow, mul_pow,
      show (ψ w).im = lam ^ β * w.im by simp [ψ, Real.inv_rpow hlam.le, Real.rpow_neg hlam.le],
      show (ψ w).re = lam ^ α * w.re by simp [ψ, Real.inv_rpow hlam.le, Real.rpow_neg hlam.le],
      hrpow β m₁ w.im, hrpow α m₂ w.re]
    linear_combination (|w.im| ^ m₁ * (fderiv ℝ u w 1) ^ 2) * hx_e +
      (|w.re| ^ m₂ * (fderiv ℝ u w Complex.I) ^ 2) * hy_e
  rw [weightedGradL2NormSq_def, weightedGradL2NormSq_def,
    setIntegral_eq_dilate_inv hlam hdil_out (fun w hw ↦ by
      rw [hgrad_scale]
      simp [gellerstedtWeightedGradSq_apply, fderiv_eq_zero_of_notMem htsupp_u hw]),
    show (fun w ↦ gellerstedtWeightedGradSq m₁ m₂ (dilatedSol m₁ m₂ lam u) (ψ w)) =
      fun w ↦ lam ^ ((m₁ : ℝ) * m₂ - 4) * gellerstedtWeightedGradSq m₁ m₂ u w from
        funext hgrad_scale, integral_const_mul, ← mul_assoc, ← Real.rpow_add hlam]
  congr 2; ring

/-! ### 5. Proposition 1: Scaling Critical Exponent and Witnesses -/

private abbrev rectSet (a b c d : ℝ) : Set ℂ :=
  {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d}

private lemma continuous_mk_re (y : ℝ) : Continuous (fun x : ℝ ↦ (⟨x, y⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)

private lemma continuous_mk_im (x : ℝ) : Continuous (fun y : ℝ ↦ (⟨x, y⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)

private lemma hasDerivAt_re_slice {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x y : ℝ) :
    HasDerivAt (fun s ↦ u ⟨s, y⟩) (fderiv ℝ u ⟨x, y⟩ 1) x :=
  (hu.differentiable one_ne_zero ⟨x, y⟩).hasFDerivAt.comp_hasDerivAt x
    (((Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk
      (hasDerivAt_const x y))).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv
      (by apply Complex.ext <;> simp))

private lemma hasDerivAt_im_slice {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x y : ℝ) :
    HasDerivAt (fun t ↦ u ⟨x, t⟩) (fderiv ℝ u ⟨x, y⟩ Complex.I) y :=
  (hu.differentiable one_ne_zero ⟨x, y⟩).hasFDerivAt.comp_hasDerivAt y
    (((Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk
      (hasDerivAt_id y))).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv
      (by apply Complex.ext <;> simp))

private lemma l2_norm_one_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} (hμ : μ univ < ⊤)
    {f : α → ℝ} (hf2 : Integrable (fun x ↦ (f x) ^ 2) μ) (hf1 : Integrable (fun x ↦ f x * 1) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * μ.real univ := by
  have : IsFiniteMeasure μ := ⟨hμ⟩
  simpa [Measure.real_def] using l2_cs (μ := μ) hf2 (integrable_const ((1 : ℝ) ^ 2)) hf1

private lemma interval_abs_sq_le {a b : ℝ} (hab : a ≤ b) {g g' : ℝ → ℝ} (hg' : Continuous g')
    (hd : ∀ s, HasDerivAt g (g' s) s) (ha : g a = 0) (hb : g b = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    |g x| ^ 2 ≤ ((b - a) / 4) * ∫ s in a..b, (g' s) ^ 2 := by
  have hi1 := hg'.intervalIntegrable (μ := volume) a x
  have hi2 := hg'.intervalIntegrable (μ := volume) x b
  have hL := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hi1).trans
    (by rw [ha, sub_zero])
  have hR := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hi2).trans
    (by rw [hb, zero_sub])
  have hsum : 2 * |g x| ≤ ∫ s in a..b, |g' s| := by
    have hb1 := hL ▸ intervalIntegral.abs_integral_le_integral_abs hx.1
    have hb2 := (abs_neg (g x)).symm ▸ hR ▸ intervalIntegral.abs_integral_le_integral_abs hx.2
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1.abs hi2.abs]; linarith
  let μ := volume.restrict (Ioc a b)
  have hcs := l2_norm_one_cs (by simp [μ] : μ univ < ⊤) (f := fun s ↦ |g' s|)
    ((hg'.abs.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hg'.abs.mul_const 1).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  simp only [μ, sq_abs, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hcs
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab] at hcs
  linarith [pow_le_pow_left₀ (abs_nonneg _) (by linarith : |g x| ≤ 1 / 2 * ∫ s in a..b, |g' s|) 2]

private lemma integrableOn_of_continuous_vanish {Ω : Set ℂ} (hΩ_bdd : Bornology.IsBounded Ω)
    {Φ : ℂ → ℝ} (hΦ : Continuous Φ) (hΦ_out : ∀ z, z ∉ Ω → Φ z = 0) : IntegrableOn Φ Ω :=
  let ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : ℂ)
  (hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) R) fun z hz ↦ by
      by_contra hn; exact hz (hΦ_out z fun h ↦ hn (hR h)))).integrableOn

private lemma grad_sq_le_weightedGradL2NormSq {m₁ m₂ : ℕ} {Ω : Set ℂ} {u : ℂ → ℝ}
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hu : ContDiff ℝ 1 u)
    (htsupp : tsupport u ⊆ Ω) :
    ((∀ z ∈ Ω, 1 ≤ |z.im| ^ m₁) →
      ∫ z in Ω, (fderiv ℝ u z 1) ^ 2 ≤ weightedGradL2NormSq m₁ m₂ Ω u) ∧
    ((∀ z ∈ Ω, 1 ≤ |z.re| ^ m₂) →
      ∫ z in Ω, (fderiv ℝ u z Complex.I) ^ 2 ≤ weightedGradL2NormSq m₁ m₂ Ω u) := by
  have hfd := hu.continuous_fderiv one_ne_zero
  have hux := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp hfd).pow 2
  have huy := ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp hfd).pow 2
  have hg_cont : Continuous (gellerstedtWeightedGradSq m₁ m₂ u) := by
    rw [show gellerstedtWeightedGradSq m₁ m₂ u = fun z ↦ |z.im| ^ m₁ * (fderiv ℝ u z 1) ^ 2 +
      |z.re| ^ m₂ * (fderiv ℝ u z Complex.I) ^ 2 from
      funext fun z ↦ gellerstedtWeightedGradSq_apply m₁ m₂ u z]
    exact ((Complex.continuous_im.abs.pow m₁).mul hux).add
      ((Complex.continuous_re.abs.pow m₂).mul huy)
  have hg_int := integrableOn_of_continuous_vanish hΩ_bdd hg_cont
    fun z hz ↦ by simp [gellerstedtWeightedGradSq_apply, fderiv_eq_zero_of_notMem htsupp hz]
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩ <;> rw [weightedGradL2NormSq_def]
  · refine setIntegral_mono_on (integrableOn_of_continuous_vanish hΩ_bdd hux fun z hz ↦ by
      simp [fderiv_eq_zero_of_notMem htsupp hz]) hg_int hΩ.measurableSet fun z hz ↦ ?_
    rw [gellerstedtWeightedGradSq_apply]; nlinarith [hw z hz, sq_nonneg (fderiv ℝ u z 1),
      sq_nonneg (fderiv ℝ u z Complex.I), pow_nonneg (abs_nonneg z.re) m₂]
  · refine setIntegral_mono_on (integrableOn_of_continuous_vanish hΩ_bdd huy fun z hz ↦ by
      simp [fderiv_eq_zero_of_notMem htsupp hz]) hg_int hΩ.measurableSet fun z hz ↦ ?_
    rw [gellerstedtWeightedGradSq_apply]; nlinarith [hw z hz, sq_nonneg (fderiv ℝ u z 1),
      sq_nonneg (fderiv ℝ u z Complex.I), pow_nonneg (abs_nonneg z.im) m₁]

private lemma rect_fubini {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (Φ : ℂ → ℝ)
    (hΦ : Continuous Φ) (hΦ_out : ∀ z, z ∉ rectSet a b c d → Φ z = 0) :
    IntervalIntegrable (fun x ↦ ∫ y in c..d, Φ ⟨x, y⟩) volume a b ∧
      IntervalIntegrable (fun y ↦ ∫ x in a..b, Φ ⟨x, y⟩) volume c d ∧
      ∫ z in rectSet a b c d, Φ z = ∫ x in a..b, ∫ y in c..d, Φ ⟨x, y⟩ ∧
      ∫ z in rectSet a b c d, Φ z = ∫ y in c..d, ∫ x in a..b, Φ ⟨x, y⟩ := by
  have hir : ∀ {α β : ℝ} (_ : α ≤ β) (g : ℝ → ℝ), (∀ x, x ∉ Ioc α β → g x = 0) →
      ∫ x : ℝ, g x = ∫ x in α..β, g x := fun h _ hg ↦ by
    rw [intervalIntegral.integral_of_le h, setIntegral_eq_integral_of_forall_compl_eq_zero hg]
  have hi : Integrable (fun p : ℝ × ℝ ↦ Φ ⟨p.1, p.2⟩) :=
    (hΦ.comp Complex.equivRealProdCLM.symm.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
        fun p hp ↦ by by_contra hn; exact hp (hΦ_out ⟨p.1, p.2⟩ fun hR ↦
          hn ⟨⟨hR.1.le, hR.2.1.le⟩, ⟨hR.2.2.1.le, hR.2.2.2.le⟩⟩))
  have hvol : ∫ z in rectSet a b c d, Φ z = ∫ p : ℝ × ℝ, Φ ⟨p.1, p.2⟩ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hΦ_out]
    simpa [Function.comp_def] using
      (Complex.volume_preserving_equiv_real_prod.symm.integral_comp' Φ).symm
  refine ⟨(hi.integral_prod_left.congr (ae_of_all _ fun x ↦ hir hcd _ fun y hy ↦
      hΦ_out ⟨x, y⟩ fun hR ↦ hy ⟨hR.2.2.1, hR.2.2.2.le⟩)).intervalIntegrable,
    (hi.integral_prod_right.congr (ae_of_all _ fun y ↦ hir hab _ fun x hx ↦
      hΦ_out ⟨x, y⟩ fun hR ↦ hx ⟨hR.1, hR.2.1.le⟩)).intervalIntegrable, ?_, ?_⟩
  · rw [hvol, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod _ hi]
    simp_rw [fun x : ℝ ↦ hir hcd _ fun y hy ↦ hΦ_out ⟨x, y⟩ fun hR ↦ hy ⟨hR.2.2.1, hR.2.2.2.le⟩]
    exact hir hab _ fun x hx ↦ by simp [fun y : ℝ ↦ hΦ_out ⟨x, y⟩ fun hR ↦ hx ⟨hR.1, hR.2.1.le⟩]
  · rw [hvol, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      integral_prod_symm _ hi]
    simp_rw [fun y : ℝ ↦ hir hab _ fun x hx ↦ hΦ_out ⟨x, y⟩ fun hR ↦ hx ⟨hR.1, hR.2.1.le⟩]
    exact hir hcd _ fun y hy ↦ by
      simp [fun x : ℝ ↦ hΦ_out ⟨x, y⟩ fun hR ↦ hy ⟨hR.2.2.1, hR.2.2.2.le⟩]

private lemma domain_poincare_and_ladyzhenskaya {a b c d : ℝ} {Ω : Set ℂ} (hab : a < b)
    (hcd : c < d) (hΩ_sub : Ω ⊆ rectSet a b c d) {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
    (htsupp : tsupport u ⊆ Ω) :
    (∫ z in Ω, |u z| ^ 2 ≤ ((d - c) ^ 2 / 4) * ∫ z in Ω, (fderiv ℝ u z Complex.I) ^ 2) ∧
    (∫ z in Ω, |u z| ^ (4 : ℝ) ≤ ((b - a) * (d - c) / 16) *
      (∫ z in Ω, (fderiv ℝ u z 1) ^ 2) * (∫ z in Ω, (fderiv ℝ u z Complex.I) ^ 2)) := by
  have htsupp' := htsupp.trans hΩ_sub
  have hu_out : ∀ z, z ∉ Ω → u z = 0 :=
    fun _ hz ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hz (htsupp h)
  have hu_out' : ∀ z, z ∉ rectSet a b c d → u z = 0 :=
    fun _ hz ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hz (htsupp' h)
  have htr : ∀ Φ : ℂ → ℝ, (∀ z, z ∉ Ω → Φ z = 0) →
      ∫ z in Ω, Φ z = ∫ z in rectSet a b c d, Φ z := fun _ hΦ ↦ by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hΦ,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ hΦ z fun h ↦ hz (hΩ_sub h)]
  have hux :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp (hu.continuous_fderiv one_ne_zero)
  have huy :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp (hu.continuous_fderiv one_ne_zero)
  let F₂ := fun y ↦ ∫ s in a..b, (fderiv ℝ u ⟨s, y⟩ 1) ^ 2
  let G₂ := fun x ↦ ∫ t in c..d, (fderiv ℝ u ⟨x, t⟩ Complex.I) ^ 2
  have hF₂ : ∀ x y : ℝ, |u ⟨x, y⟩| ^ 2 ≤ ((b - a) / 4) * F₂ y := fun x y ↦ by
    by_cases hx : x ∈ Icc a b
    · exact interval_abs_sq_le hab.le (hux.comp (continuous_mk_re y))
        (fun s ↦ hasDerivAt_re_slice hu s y) (hu_out' ⟨a, y⟩ (by simp [rectSet]))
        (hu_out' ⟨b, y⟩ (by simp [rectSet])) hx
    · rw [hu_out' ⟨x, y⟩ fun h ↦ hx ⟨h.1.le, h.2.1.le⟩]
      simpa using mul_nonneg (by linarith)
        (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ by positivity)
  have hG₂ : ∀ x y : ℝ, |u ⟨x, y⟩| ^ 2 ≤ ((d - c) / 4) * G₂ x := fun x y ↦ by
    by_cases hy : y ∈ Icc c d
    · exact interval_abs_sq_le hcd.le (huy.comp (continuous_mk_im x))
        (fun t ↦ hasDerivAt_im_slice hu x t) (hu_out' ⟨x, c⟩ (by simp [rectSet]))
        (hu_out' ⟨x, d⟩ (by simp [rectSet])) hy
    · rw [hu_out' ⟨x, y⟩ fun h ↦ hy ⟨h.2.2.1.le, h.2.2.2.le⟩]
      simpa using mul_nonneg (by linarith)
        (intervalIntegral.integral_nonneg hcd.le fun _ _ ↦ by positivity)
  have hu2_c := hu.continuous.abs.pow 2
  have hu4_c : Continuous (fun z : ℂ ↦ |u z| ^ (4 : ℝ)) :=
    (funext fun z ↦ by norm_num : (fun z : ℂ ↦ |u z| ^ (4 : ℝ)) = fun z ↦ |u z| ^ 4) ▸
      hu.continuous.abs.pow 4
  obtain ⟨hG₂_i, _, hG₂_e, _⟩ := rect_fubini hab.le hcd.le (fun z ↦ (fderiv ℝ u z Complex.I) ^ 2)
    (huy.pow 2) fun z hz ↦ by simp [fderiv_eq_zero_of_notMem htsupp' hz]
  obtain ⟨_, hF₂_i, _, hF₂_e⟩ := rect_fubini hab.le hcd.le (fun z ↦ (fderiv ℝ u z 1) ^ 2)
    (hux.pow 2) fun z hz ↦ by simp [fderiv_eq_zero_of_notMem htsupp' hz]
  obtain ⟨hu2_i, _, hu2_e, _⟩ := rect_fubini hab.le hcd.le (fun z ↦ |u z| ^ 2) hu2_c
    fun z hz ↦ by simp [hu_out' z hz]
  obtain ⟨_, hu4_i, _, hu4_e⟩ := rect_fubini hab.le hcd.le (fun z ↦ |u z| ^ (4 : ℝ)) hu4_c
    fun z hz ↦ by simp [hu_out' z hz]
  rw [htr (fun z ↦ |u z| ^ 2) (fun z hz ↦ by simp [hu_out z hz]),
    htr (fun z ↦ |u z| ^ (4 : ℝ)) (fun z hz ↦ by simp [hu_out z hz]),
    htr (fun z ↦ (fderiv ℝ u z 1) ^ 2) (fun z hz ↦ by simp [fderiv_eq_zero_of_notMem htsupp hz]),
    htr (fun z ↦ (fderiv ℝ u z Complex.I) ^ 2)
      (fun z hz ↦ by simp [fderiv_eq_zero_of_notMem htsupp hz]), hu2_e, hG₂_e, hu4_e, hF₂_e]
  refine ⟨(intervalIntegral.integral_mono_on hab.le hu2_i (hG₂_i.const_mul _) fun x _ ↦
    (intervalIntegral.integral_mono_on hcd.le
      ((hu2_c.comp (continuous_mk_im x)).intervalIntegrable (μ := volume) c d)
      intervalIntegrable_const fun y _ ↦ hG₂ x y).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)).trans_eq
      (intervalIntegral.integral_const_mul _ _), ?_⟩
  have hinner : ∀ y ∈ Icc c d, ∫ x in a..b, |u ⟨x, y⟩| ^ (4 : ℝ) ≤
      ((b - a) * (d - c) / 16) * F₂ y * ∫ x in a..b, G₂ x := fun y _ ↦
    (intervalIntegral.integral_mono_on hab.le
      ((hu4_c.comp (continuous_mk_re y)).intervalIntegrable (μ := volume) a b)
      (hG₂_i.const_mul _) fun x _ ↦ by
        dsimp only [Function.comp_def]
        rw [show |u ⟨x, y⟩| ^ (4 : ℝ) = |u ⟨x, y⟩| ^ 2 * |u ⟨x, y⟩| ^ 2 by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
        exact (mul_le_mul (hF₂ x y) (hG₂ x y) (sq_nonneg _)
          (le_trans (sq_nonneg _) (hF₂ x y))).trans_eq (by ring)).trans_eq
      (intervalIntegral.integral_const_mul _ _)
  calc ∫ y in c..d, ∫ x in a..b, |u ⟨x, y⟩| ^ (4 : ℝ)
      ≤ ∫ y in c..d, (((b - a) * (d - c) / 16) * ∫ x in a..b, G₂ x) * F₂ y :=
        intervalIntegral.integral_mono_on hcd.le hu4_i
          (hF₂_i.const_mul (((b - a) * (d - c) / 16) * ∫ x in a..b, G₂ x))
          fun y hy ↦ by dsimp [F₂]; linarith [hinner y hy]
    _ = ((b - a) * (d - c) / 16) * (∫ y in c..d, F₂ y) * ∫ x in a..b, G₂ x := by
        rw [intervalIntegral.integral_const_mul]; ring

private lemma ball_subset_unit_square : ball (0 : ℂ) 1 ⊆ rectSet (-1) 1 (-1) 1 := fun z hz ↦ by
  rw [mem_ball_zero_iff] at hz
  have h1 := abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hz)
  have h2 := abs_lt.mp ((Complex.abs_im_le_norm z).trans_lt hz)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

private lemma ball_isDStarShaped {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    IsDStarShaped α β (ball (0 : ℂ) 1) := by
  rw [isDStarShaped_iff, closure_ball (0 : ℂ) one_ne_zero]
  intro z hz t ht; rw [mem_closedBall_zero_iff] at hz ⊢
  have he1 : (Real.exp (-α * t)) ^ 2 ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith))
  have he2 : (Real.exp (-β * t)) ^ 2 ≤ 1 :=
    pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith))
  have hsq : ‖nonhomogeneousFlow α β t z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [complex_norm_sq_eq, complex_norm_sq_eq, nonhomogeneousFlow_re, nonhomogeneousFlow_im]
    nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    (hsq.trans (by simpa using pow_le_pow_left₀ (norm_nonneg z) hz 2))

private lemma ball_l2_le_weightedGrad (m₁ : ℕ) {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
    (htsupp : tsupport u ⊆ ball (0 : ℂ) 1) :
    ∫ z in ball (0 : ℂ) 1, |u z| ^ 2 ≤ weightedGradL2NormSq m₁ 0 (ball (0 : ℂ) 1) u :=
  (domain_poincare_and_ladyzhenskaya (by norm_num : (-1 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 1)
    ball_subset_unit_square hu htsupp).1.trans (by
      linarith [(grad_sq_le_weightedGradL2NormSq (m₁ := m₁) (m₂ := 0) isOpen_ball
        (isBounded_ball (x := 0) (r := 1)) hu htsupp).2 fun _ _ ↦ by simp])

private lemma l4_le_weightedGrad {m₁ m₂ : ℕ} {Ω : Set ℂ} {u : ℂ → ℝ}
    (hW_le : ∫ z in Ω, |u z| ^ (4 : ℝ) ≤ (weightedGradL2NormSq m₁ m₂ Ω u) ^ 2) :
    (∫ z in Ω, |u z| ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ 1 * √(weightedGradL2NormSq m₁ m₂ Ω u) := by
  have hpow : ∫ z in Ω, |u z| ^ (4 : ℝ) ≤ (√(weightedGradL2NormSq m₁ m₂ Ω u)) ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show √(weightedGradL2NormSq m₁ m₂ Ω u) ^ 4 = (√(weightedGradL2NormSq m₁ m₂ Ω u) ^ 2) ^ 2 by
        ring, Real.sq_sqrt (weightedGradL2NormSq_nonneg m₁ m₂ Ω u)]
    exact hW_le
  have h := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hpow
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rwa [← Real.rpow_mul (Real.sqrt_nonneg _), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
    Real.rpow_one, ← one_mul (√(weightedGradL2NormSq m₁ m₂ Ω u))] at h

/-- Degeneracy of the critical exponent formula at `m₁ = m₂ = 0`: on the unit ball `B(0, 1)`
(which is `D`-star-shaped with exponents `(2, 2)`), the denominator `m₁ + m₂ + m₁ m₂` vanishes,
while both the `L⁴` (`C = 1`) and `L²` (`C = 2`) weighted gradient inequalities hold for all
`u ∈ C¹_c(B(0, 1))`, illustrating why `0 < m₁ + m₂` is required in Proposition 1. -/
theorem proposition1_zero_exponents_degenerate :
    let Ω : Set ℂ := ball (0 : ℂ) 1
    IsOpen Ω ∧ (0 : ℂ) ∈ Ω ∧ IsDStarShaped 2 2 Ω ∧
      (0 : ℝ) + (0 : ℕ) + (0 : ℕ) * (0 : ℕ) = 0 ∧
      (∀ u : ℂ → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ Ω →
        (∫ z in Ω, |u z| ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ 1 * √(weightedGradL2NormSq 0 0 Ω u) ∧
        (∫ z in Ω, |u z| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 * √(weightedGradL2NormSq 0 0 Ω u)) := by
  let Ω : Set ℂ := ball (0 : ℂ) 1
  refine ⟨isOpen_ball, mem_ball_self zero_lt_one, ball_isDStarShaped (by norm_num) (by norm_num),
    by norm_num, fun u hu _ htsupp ↦ ⟨l4_le_weightedGrad ?_, ?_⟩⟩
  · have hrect := (domain_poincare_and_ladyzhenskaya (by norm_num : (-1 : ℝ) < 1)
      (by norm_num : (-1 : ℝ) < 1) ball_subset_unit_square hu htsupp).2
    have hgrad := grad_sq_le_weightedGradL2NormSq (m₁ := 0) (m₂ := 0) isOpen_ball
      (isBounded_ball (x := 0) (r := 1)) hu htsupp
    have := mul_le_mul (hgrad.1 fun _ _ ↦ by simp) (hgrad.2 fun _ _ ↦ by simp)
      (integral_nonneg fun _ ↦ sq_nonneg _) (weightedGradL2NormSq_nonneg 0 0 Ω u)
    nlinarith
  · rw [show ∫ z in Ω, |u z| ^ (2 : ℝ) = ∫ z in Ω, |u z| ^ 2 by congr 1; ext z; norm_num,
      ← Real.sqrt_eq_rpow]
    linarith [Real.sqrt_le_sqrt (ball_l2_le_weightedGrad 0 hu htsupp),
      Real.sqrt_nonneg (weightedGradL2NormSq 0 0 Ω u)]

private lemma contDiffBump_setIntegral_pos {Ω : Set ℂ} {p : ℝ} (hp : 0 < p) {z₀ : ℂ}
    (b : ContDiffBump z₀) (hb_sub : closedBall z₀ b.rOut ⊆ Ω) :
    0 < ∫ z in Ω, |(b : ℂ → ℝ) z| ^ p := by
  let u : ℂ → ℝ := b
  have hu_int : IntegrableOn (fun z ↦ |u z| ^ p) Ω :=
    ((b.continuous.abs.rpow_const fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ b.rOut)
        fun z hz ↦ by by_contra hn; apply hz; simp [image_eq_zero_of_notMem_tsupport
          (fun h ↦ hn (b.tsupport_eq ▸ h)), hp.ne'])).integrableOn
  have hball_eq : ∫ z in ball z₀ b.rIn, |u z| ^ p = (volume (ball z₀ b.rIn)).toReal := by
    rw [setIntegral_congr_fun isOpen_ball.measurableSet (fun z hz ↦ by
      simp [b.one_of_mem_closedBall (ball_subset_closedBall hz), u] :
      EqOn (fun z ↦ |u z| ^ p) (fun _ ↦ (1 : ℝ)) (ball z₀ b.rIn)),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hvol_pos : 0 < (volume (ball z₀ b.rIn)).toReal := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr b.rIn_pos)).ne' measure_ball_lt_top.ne
  have hmono := setIntegral_mono_set hu_int (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Eventually.of_forall ((ball_subset_closedBall.trans
      (closedBall_subset_closedBall b.rIn_lt_rOut.le)).trans hb_sub))
  linarith

private lemma flow_dilate_neg_log_inv {α β lam : ℝ} (hlam : 0 < lam) (z : ℂ) :
    nonhomogeneousFlow α β (-Real.log lam) (nonhomogeneousDilate α β lam z) = z ∧
      nonhomogeneousDilate α β lam (nonhomogeneousFlow α β (-Real.log lam) z) = z := by
  have h : ∀ e : ℝ, Real.exp (-e * -Real.log lam) * lam ^ (-e) = 1 := fun e ↦ by
    rw [Real.rpow_def_of_pos hlam, ← Real.exp_add,
      show -e * -Real.log lam + Real.log lam * -e = 0 by ring, Real.exp_zero]
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
  · rw [nonhomogeneousFlow_re, nonhomogeneousDilate_re, ← mul_assoc, h, one_mul]
  · rw [nonhomogeneousFlow_im, nonhomogeneousDilate_im, ← mul_assoc, h, one_mul]
  · rw [nonhomogeneousDilate_re, nonhomogeneousFlow_re, ← mul_assoc, mul_comm (lam ^ (-α)), h,
      one_mul]
  · rw [nonhomogeneousDilate_im, nonhomogeneousFlow_im, ← mul_assoc, mul_comm (lam ^ (-β)), h,
      one_mul]

private lemma scaling_exponent_le_of_family {m₁ m₂ : ℕ} {Ω : Set ℂ} {p : ℝ}
    (hm : 0 < m₁ + m₂) (hp : 0 < p) {u : ℂ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (htsupp_u : tsupport u ⊆ Ω) (hI_pos : 0 < ∫ z in Ω, |u z| ^ p)
    (hcs_dil : ∀ n : ℕ, HasCompactSupport (dilatedSol m₁ m₂ (1 / (n + 1 : ℝ)) u))
    (htsupp_dil_sol : ∀ n : ℕ, tsupport (dilatedSol m₁ m₂ (1 / (n + 1 : ℝ)) u) ⊆ Ω)
    (htsupp_dil : ∀ n : ℕ,
      nonhomogeneousDilate (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) (1 / (n + 1 : ℝ)) ⁻¹' tsupport u ⊆ Ω)
    (hsob : ∃ C > 0, ∀ v : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v → HasCompactSupport v →
      tsupport v ⊆ Ω →
      (∫ z in Ω, |v z| ^ p) ^ (1 / p) ≤ C * √(weightedGradL2NormSq m₁ m₂ Ω v)) :
    p ≤ criticalExponent m₁ m₂ := by
  obtain ⟨C, _, hC⟩ := hsob
  let A : ℝ := (∫ z in Ω, |u z| ^ p) ^ (1 / p)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hI_pos (1 / p)
  let B : ℝ := C * √(weightedGradL2NormSq m₁ m₂ Ω u)
  let E₁ : ℝ := ((m₁ : ℝ) + m₂ + 4) / p; let E₂ : ℝ := ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2
  have hbound : ∀ n : ℕ, A ≤ ((1 : ℝ) / (n + 1 : ℝ)) ^ (E₂ - E₁) * B := fun n ↦ by
    let lam : ℝ := 1 / (n + 1 : ℝ); let α : ℝ := m₁ + 2; let β : ℝ := m₂ + 2
    have hlam_pos : 0 < lam := by positivity
    have hdil_cd : ContDiff ℝ (⊤ : ℕ∞) (dilatedSol m₁ m₂ lam u) :=
      (funext fun z ↦ by rw [dilatedSol_apply, Function.comp_apply, dilateLinearMap_apply] :
        dilatedSol m₁ m₂ lam u = u ∘ dilateLinearMap α β lam) ▸
        hu.comp (dilateLinearMap α β lam).contDiff
    have hineq := hC (dilatedSol m₁ m₂ lam u) hdil_cd (hcs_dil n) (htsupp_dil_sol n)
    rw [integral_dilatedSol_abs_rpow hlam_pos hp htsupp_u (htsupp_dil n),
      weightedGradL2NormSq_dilatedSol hlam_pos
        (hu.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) htsupp_u (htsupp_dil n),
      Real.mul_rpow (Real.rpow_nonneg hlam_pos.le _)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hlam_pos.le, Real.sqrt_mul (Real.rpow_nonneg hlam_pos.le _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hlam_pos.le,
      show ((m₁ : ℝ) + m₂ + 4) * (1 / p) = E₁ by dsimp [E₁]; ring,
      show ((m₁ : ℝ) + m₂ + m₁ * m₂) * (1 / 2) = E₂ by dsimp [E₂]; ring] at hineq
    have hlamE1 : 0 < lam ^ E₁ := Real.rpow_pos_of_pos hlam_pos E₁
    calc A = (lam ^ E₁ * A) / lam ^ E₁ := by field_simp [hlamE1.ne']
      _ ≤ (lam ^ E₂ * B) / lam ^ E₁ := div_le_div_of_nonneg_right (by linarith) hlamE1.le
      _ = lam ^ (E₂ - E₁) * B := by
          rw [sub_eq_add_neg, Real.rpow_add hlam_pos, Real.rpow_neg hlam_pos.le, div_eq_mul_inv]
          ring
  by_contra hlt; push Not at hlt
  have hsum : (0 : ℝ) < (m₁ : ℝ) + m₂ := by exact_mod_cast hm
  have hden : (0 : ℝ) < (m₁ : ℝ) + m₂ + m₁ * m₂ := by positivity
  have hr_pos : 0 < E₂ - E₁ := by
    rw [criticalExponent_def] at hlt; dsimp [E₁, E₂]; have h1 := (div_lt_iff₀ hden).mp hlt
    have h2 : ((m₁ : ℝ) + m₂ + 4) / p < ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2 := by
      rw [div_lt_div_iff₀ hp (by norm_num)]; linarith
    linarith
  have htend_rpow :
      Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (n + 1 : ℝ)) ^ (E₂ - E₁) * B) atTop (𝓝 0) := by
    have h0 : ((0 : ℝ) ^ (E₂ - E₁)) * B = 0 := by simp [Real.zero_rpow hr_pos.ne']
    simpa [h0] using (((continuous_id.rpow_const fun _ ↦ Or.inr
      hr_pos.le).continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const B)
  linarith [ge_of_tendsto htend_rpow (Eventually.of_forall hbound)]

/-- **Repaired Proposition 1**: if `0 < m₁ + m₂`, `0 < p`, `Ω` is a nonempty
regular open `D`-star-shaped domain with exponents `(m₁ + 2, m₂ + 2)`, and
`‖u‖_{L^p(Ω)} ≤ C ‖∇_{m₁, m₂} u‖_{L²(Ω)}` holds for all `u ∈ C^∞_c(Ω)`, then
`p ≤ criticalExponent m₁ m₂`. -/
theorem proposition1_repaired {m₁ m₂ : ℕ} {Ω : Set ℂ} {p : ℝ}
    (hm : 0 < m₁ + m₂) (hp : 0 < p) (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩ_reg : interior (closure Ω) = Ω)
    (hstar : IsDStarShaped (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) Ω)
    (hsob : ∃ C > 0, ∀ u : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      tsupport u ⊆ Ω →
      (∫ z in Ω, |u z| ^ p) ^ (1 / p) ≤ C * √(weightedGradL2NormSq m₁ m₂ Ω u)) :
    p ≤ criticalExponent m₁ m₂ := by
  obtain ⟨z₀, hz₀⟩ := hΩ_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  let b : ContDiffBump z₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let u : ℂ → ℝ := b
  have hb_sub : closedBall z₀ (r / 2) ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hr_sub
  have htsupp_u : tsupport u ⊆ Ω := (by rw [b.tsupport_eq] : tsupport u ⊆ _).trans hb_sub
  have htsupp_comp : IsCompact (tsupport u) := by
    rw [show tsupport u = closedBall z₀ (r / 2) from b.tsupport_eq]
    exact isCompact_closedBall z₀ (r / 2)
  let α : ℝ := m₁ + 2; let β : ℝ := m₂ + 2
  have hfam : ∀ n : ℕ, HasCompactSupport (dilatedSol m₁ m₂ (1 / (n + 1 : ℝ)) u) ∧
      tsupport (dilatedSol m₁ m₂ (1 / (n + 1 : ℝ)) u) ⊆ Ω ∧
      nonhomogeneousDilate α β (1 / (n + 1 : ℝ)) ⁻¹' tsupport u ⊆ Ω := fun n ↦ by
    let lam : ℝ := 1 / (n + 1 : ℝ)
    have hlam_pos : 0 < lam := by positivity
    have ht_nn : 0 ≤ -Real.log lam := neg_nonneg.mpr
      (Real.log_nonpos hlam_pos.le (div_le_one_of_le₀ (by norm_cast; omega) (by positivity)))
    let K : Set ℂ := flowHomeomorph α β (-Real.log lam) '' tsupport u
    have hKc : IsCompact K := htsupp_comp.image (flowHomeomorph α β (-Real.log lam)).continuous
    have hKsub : K ⊆ Ω := by
      rintro _ ⟨w, hw, rfl⟩
      exact nonhomogeneousFlow_mem_of_isDStarShaped hΩ_reg hstar (htsupp_u hw) ht_nn
    have hpre_eq : nonhomogeneousDilate α β lam ⁻¹' tsupport u = K := by
      ext z; refine ⟨fun hz ↦ ⟨_, hz, (flow_dilate_neg_log_inv hlam_pos z).1⟩, ?_⟩
      rintro ⟨w, hw, rfl⟩
      change nonhomogeneousDilate α β lam (nonhomogeneousFlow α β (-Real.log lam) w) ∈ tsupport u
      rwa [(flow_dilate_neg_log_inv hlam_pos w).2]
    have hKsupp : Function.support (dilatedSol m₁ m₂ lam u) ⊆ K := fun z hz ↦ by
      rw [← hpre_eq]; exact subset_tsupport u hz
    exact ⟨HasCompactSupport.of_support_subset_isCompact hKc hKsupp,
      (closure_minimal hKsupp hKc.isClosed).trans hKsub, hpre_eq ▸ hKsub⟩
  exact scaling_exponent_le_of_family hm hp b.contDiff htsupp_u
    (contDiffBump_setIntegral_pos hp b hb_sub) (fun n ↦ (hfam n).1)
    (fun n ↦ (hfam n).2.1) (fun n ↦ (hfam n).2.2) hsob

/-- **Proposition 1 (`\label{IMER}` and Introduction Proposition)**: if `0 < m₁ + m₂`, `1 ≤ p`,
`Ω` is a nonempty regular open `D`-star-shaped domain with exponents `(m₁ + 2, m₂ + 2)`, and
`‖u‖_{L^p(Ω)} ≤ C ‖∇_{m₁, m₂} u‖_{L²(Ω)}` holds for all `u ∈ C^∞_c(Ω)`, then
`1 ≤ p ∧ p ≤ criticalExponent m₁ m₂`. -/
theorem proposition1 {m₁ m₂ : ℕ} {Ω : Set ℂ} {p : ℝ}
    (hm : 0 < m₁ + m₂) (hp : 1 ≤ p) (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩ_reg : interior (closure Ω) = Ω)
    (hstar : IsDStarShaped (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) Ω)
    (hsob : ∃ C > 0, ∀ u : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      tsupport u ⊆ Ω →
      (∫ z in Ω, |u z| ^ p) ^ (1 / p) ≤ C * √(weightedGradL2NormSq m₁ m₂ Ω u)) :
    1 ≤ p ∧ p ≤ criticalExponent m₁ m₂ :=
  ⟨hp, proposition1_repaired hm (by linarith) hΩ hΩ_ne hΩ_reg hstar hsob⟩

/-- Specialization of `proposition1_repaired` to the inside `Ω = filledHull C \ C` of any
`D`-star-shaped planar Jordan curve `C ⊆ ℂ`. -/
theorem proposition1_jordan {m₁ m₂ : ℕ} {C : Set ℂ} {p : ℝ}
    (hm : 0 < m₁ + m₂) (hp : 0 < p) (hC : IsJordanCurve C)
    (hstar : IsDStarShaped (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) (filledHull C \ C))
    (hsob : ∃ C₀ > 0, ∀ u : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      tsupport u ⊆ filledHull C \ C →
      (∫ z in filledHull C \ C, |u z| ^ p) ^ (1 / p) ≤
        C₀ * √(weightedGradL2NormSq m₁ m₂ (filledHull C \ C) u)) :
    p ≤ criticalExponent m₁ m₂ :=
  proposition1_repaired hm hp hC.isClosed.isOpen_filledHull_sdiff hC.nonempty_filledHull_sdiff
    (regularOpen_of_isJordanCurve hC) hstar hsob

/-- Origin-neighborhood variant of `proposition1_repaired`: if `0 < m₁ + m₂`, `0 < p`, `Ω` is
open with `(0 : ℂ) ∈ Ω`, and `‖u‖_{L^p(Ω)} ≤ C ‖∇_{m₁, m₂} u‖_{L²(Ω)}` holds for all
`u ∈ C^∞_c(Ω)`, then `p ≤ criticalExponent m₁ m₂`. -/
theorem proposition1_of_zero_mem {m₁ m₂ : ℕ} {Ω : Set ℂ} {p : ℝ}
    (hm : 0 < m₁ + m₂) (hp : 0 < p) (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    (hsob : ∃ C > 0, ∀ u : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      tsupport u ⊆ Ω →
      (∫ z in Ω, |u z| ^ p) ^ (1 / p) ≤ C * √(weightedGradL2NormSq m₁ m₂ Ω u)) :
    p ≤ criticalExponent m₁ m₂ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ 0 h0
  let b : ContDiffBump (0 : ℂ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let u : ℂ → ℝ := b
  have hb_sub : closedBall (0 : ℂ) (r / 2) ⊆ Ω :=
    (closedBall_subset_ball (by linarith)).trans hr_sub
  have htsupp_cb : tsupport u ⊆ closedBall (0 : ℂ) (r / 2) := by rw [b.tsupport_eq]
  let α : ℝ := m₁ + 2; let β : ℝ := m₂ + 2
  have hdil_cb : ∀ n : ℕ,
      nonhomogeneousDilate α β (1 / (n + 1 : ℝ)) ⁻¹' tsupport u ⊆ closedBall (0 : ℂ) (r / 2) :=
    fun n z hz ↦ by
      let lam : ℝ := 1 / (n + 1 : ℝ)
      have hlam_pos : 0 < lam := by positivity
      have hlam_le : lam ≤ 1 := div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
      have ha1 : 1 ≤ lam ^ (-α) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam_pos hlam_le
        (by dsimp [α]; linarith)
      have hb1 : 1 ≤ lam ^ (-β) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam_pos hlam_le
        (by dsimp [β]; linarith)
      have hsq : ‖z‖ ^ 2 ≤ ‖nonhomogeneousDilate α β lam z‖ ^ 2 := by
        rw [complex_norm_sq_eq, complex_norm_sq_eq, nonhomogeneousDilate_re,
          nonhomogeneousDilate_im]
        nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im,
          show 1 ≤ lam ^ (-α) * lam ^ (-α) by nlinarith,
          show 1 ≤ lam ^ (-β) * lam ^ (-β) by nlinarith]
      exact mem_closedBall_zero_iff.mpr (((sq_le_sq₀ (norm_nonneg _)
        (norm_nonneg _)).mp hsq).trans (mem_closedBall_zero_iff.mp (htsupp_cb hz)))
  have hdil_supp : ∀ n : ℕ,
      Function.support (dilatedSol m₁ m₂ (1 / (n + 1 : ℝ)) u) ⊆ closedBall (0 : ℂ) (r / 2) :=
    fun n z hz ↦ hdil_cb n (subset_tsupport u hz)
  exact scaling_exponent_le_of_family hm hp b.contDiff (htsupp_cb.trans hb_sub)
    (contDiffBump_setIntegral_pos hp b hb_sub)
    (fun n ↦ HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (r / 2))
      (hdil_supp n))
    (fun n ↦ (closure_minimal (hdil_supp n) isClosed_closedBall).trans hb_sub)
    (fun n ↦ (hdil_cb n).trans hb_sub) hsob

/-- Non-vacuity witness for `proposition1` and `proposition1_repaired`: for `m₁ = 1`, `m₂ = 0`,
`p = 2`, and `Ω = ball (0 : ℂ) 1`, all hypotheses hold (`C = 1`). -/
theorem nonvacuity_proposition1 :
    let Ω : Set ℂ := ball (0 : ℂ) 1
    (0 : ℕ) < 1 + 0 ∧ (1 : ℝ) ≤ 2 ∧ (0 : ℝ) < 2 ∧ IsOpen Ω ∧ Ω.Nonempty ∧
      interior (closure Ω) = Ω ∧ IsDStarShaped (1 + 2 : ℝ) (0 + 2 : ℝ) Ω ∧
      ∃ C > 0, ∀ u : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u → tsupport u ⊆ Ω →
        (∫ z in Ω, |u z| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
          C * √(weightedGradL2NormSq 1 0 Ω u) := by
  let Ω : Set ℂ := ball (0 : ℂ) 1
  refine ⟨by omega, by norm_num, by norm_num, isOpen_ball, ⟨0, mem_ball_self zero_lt_one⟩, ?_,
    ball_isDStarShaped (by norm_num) (by norm_num), 1, zero_lt_one, fun u hu _ htsupp ↦ ?_⟩
  · rw [closure_ball (0 : ℂ) one_ne_zero, interior_closedBall (0 : ℂ) one_ne_zero]
  · rw [show ∫ z in Ω, |u z| ^ (2 : ℝ) = ∫ z in Ω, |u z| ^ 2 by congr 1; ext z; norm_num,
      ← Real.sqrt_eq_rpow, one_mul]
    exact Real.sqrt_le_sqrt
      (ball_l2_le_weightedGrad 1 (hu.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) htsupp)

end Papers.arxiv_2411_03970
