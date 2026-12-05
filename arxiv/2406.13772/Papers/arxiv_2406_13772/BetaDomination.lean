module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Hoang, Kabe Moen, Carlos Pérez, "A new
   look at subrepresentation formulas", arXiv:2406.13772 (v1), https://arxiv.org/abs/2406.13772.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalSobolev.RieszChoquard
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Euclidean Beta Convolution Identity and Fractional Riesz Domination

This module proves the Euclidean Riesz-kernel convolution (Beta integral) identity on
`EuclideanSpace ℝ (Fin n)` under standard Lean axioms via the Schwinger Gaussian
parametrization, analyzes the explicit Bourgain–Brezis–Mironescu fractional domination constant
`c_{α,n}` together with its `α → 1⁻` limit, and establishes the double-integral fractional Riesz
potential domination by the first-order Riesz potential of `‖∇f‖`.

## Main declarations

* `Papers.arxiv_2406_13772.euclideanBetaConst`,
  `Papers.arxiv_2406_13772.euclideanBetaConst_def`,
  `Papers.arxiv_2406_13772.euclideanBetaConst_symm`,
  `Papers.arxiv_2406_13772.euclideanBetaConst_pos`: the explicit Gamma-ratio constant in the
  Euclidean Riesz-kernel convolution formula.
* `Papers.arxiv_2406_13772.lintegral_rieszKernel_mul`,
  `Papers.arxiv_2406_13772.integrable_rieszKernel_mul`,
  `Papers.arxiv_2406_13772.integral_rieszKernel_mul`: Lebesgue and Bochner convolution
  identities for `‖t - x₁‖ ^ (-α₁) * ‖t - x₂‖ ^ (-α₂)` when `0 < α₁, α₂ < n`, `n < α₁ + α₂`,
  and `x₁ ≠ x₂`.
* `Papers.arxiv_2406_13772.fracRieszDominationConst`,
  `Papers.arxiv_2406_13772.fracRieszDominationConst_def`,
  `Papers.arxiv_2406_13772.fracRieszDominationConst_pos`,
  `Papers.arxiv_2406_13772.one_sub_mul_Gamma_half`: the explicit constant `c_{α,n}` and the
  functional equation `(1 - α) Γ((1 - α) / 2) = 2 Γ((3 - α) / 2)`.
* `Papers.arxiv_2406_13772.tendsto_fracRieszDominationConst_nhdsLT_one`,
  `Papers.arxiv_2406_13772.two_mul_pi_rpow_div_Gamma_eq_toSphere_real_univ`,
  `Papers.arxiv_2406_13772.tendsto_fracRieszDominationConst_toSphere_real_univ`,
  `Papers.arxiv_2406_13772.exists_fracRieszDominationConst_le`: left-hand limit of `c_{α,n}` as
  `α → 1⁻`, identification with the unit sphere surface area `σ(𝕊^{n-1})`, and uniform
  dimensional upper bound for `α ∈ [1 / 2, 1)`.
* `Papers.arxiv_2406_13772.lintegral_riesz_nonlinearFracDeriv_le_rieszPotential_gradient`,
  `Papers.arxiv_2406_13772.integrable_rieszKernel_one_mul_norm_gradient`,
  `Papers.arxiv_2406_13772.rieszPotential_one_norm_gradient_eq_ofReal_rieszBochner`: pointwise
  domination of `(1 - α) I_α(𝒟^α f)(x)` by `c_{α,n} I_1(|∇f|)(x)` and Bochner integrability of
  the order-`1` Riesz potential of `‖∇f‖` for `C¹` functions of compact support.

## Source correspondence

* `arXiv:2406.13772v1`, Section 2 (Lemma 2.4 statement and Remark 2.5, lines 493–512) and
  Section 3 (Proof of Lemma 2.4 and Euclidean beta integral identity, lines 801–829; cf.
  L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Exercise 2.4.9).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_13772

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Schwinger Gaussian representation and auxiliary integral identities -/

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

@[fun_prop]
private lemma measurable_rpow_const (p : ℝ) : Measurable fun s : ℝ ↦ s ^ p :=
  Measurable.pow_const measurable_id p

/-- Schwinger Laplace-Gamma integral in `ℝ≥0∞`: for `0 < a` and `0 < A`,
`∫⁻ s in Ioi 0, ofReal (s ^ (a - 1) * exp (-s * A)) = ofReal (Γ(a) * A ^ (-a))`. -/
private lemma lintegral_Ioi_rpow_mul_exp_neg_mul {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (a - 1) * Real.exp (-s * A)) ∂volume =
      ENNReal.ofReal (Real.Gamma a * A ^ (-a)) := by
  simp_rw [show ∀ s : ℝ, s ^ (a - 1) * Real.exp (-s * A) = s ^ (a - 1) * Real.exp (-(A * s))
    from fun _ ↦ by ring_nf]
  have heval := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hA
  have hpos_val : 0 < (1 / A) ^ a * Real.Gamma a := by positivity
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (a - 1) * Real.exp (-(A * s))) (Ioi 0) volume := by
    by_contra hni
    linarith [integral_undef hni]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun s : ℝ ↦ s ^ (a - 1) * Real.exp (-(A * s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, heval, one_div, Real.inv_rpow hA.le,
    ← Real.rpow_neg hA.le, mul_comm]

/-- Rearranged Schwinger representation for `A ^ (-a)` in `ℝ≥0∞`. -/
private lemma ofReal_rpow_neg_eq_inv_Gamma_mul_lintegral {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ENNReal.ofReal (A ^ (-a)) = (ENNReal.ofReal (Real.Gamma a))⁻¹ *
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (a - 1) * Real.exp (-s * A)) ∂volume := by
  have hgam : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  rw [lintegral_Ioi_rpow_mul_exp_neg_mul ha hA, ENNReal.ofReal_mul hgam.le, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hgam).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Completing the square for two weighted Euclidean squared distances. -/
private lemma complete_square_euclidean {n : ℕ} {s₁ s₂ : ℝ} (hs : s₁ + s₂ ≠ 0)
    (t x₁ x₂ : Euc n) :
    s₁ * ‖t - x₁‖ ^ 2 + s₂ * ‖t - x₂‖ ^ 2 =
      (s₁ + s₂) * ‖t - ((s₁ / (s₁ + s₂)) • x₁ + (s₂ / (s₁ + s₂)) • x₂)‖ ^ 2 +
        (s₁ * s₂ / (s₁ + s₂)) * ‖x₁ - x₂‖ ^ 2 := by
  let u := t - x₁
  let v := x₁ - x₂
  have htc : t - ((s₁ / (s₁ + s₂)) • x₁ + (s₂ / (s₁ + s₂)) • x₂) =
      u + (s₂ / (s₁ + s₂)) • v := by
    ext i; simp only [u, v, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hs]; ring
  rw [show t - x₂ = u + v by simp [u, v], htc, show t - x₁ = u from rfl, show x₁ - x₂ = v from rfl,
    norm_add_sq_real, norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs,
    mul_pow, sq_abs]
  field_simp [hs]; ring

/-- Product Gaussian `lintegral` on `Fin n → ℝ` for `0 < b`. -/
private lemma lintegral_gaussian_pi (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫⁻ x : Fin n → ℝ, ∏ i : Fin n, ENNReal.ofReal (Real.exp (-b * (x i) ^ 2)) ∂volume =
      ENNReal.ofReal ((Real.pi / b) ^ ((n : ℝ) / 2)) := by
  have h1d : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-b * x ^ 2)) ∂volume =
      ENNReal.ofReal ((Real.pi / b) ^ ((1 : ℝ) / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_gaussian b, Real.sqrt_eq_rpow]
  induction n with
  | zero =>
    change ∫⁻ _ : Fin 0 → ℝ, _ ∂Measure.pi (fun _ ↦ volume) = _
    simp
  | succ n ih =>
    let eqv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm.lintegral_comp_emb
      eqv.measurableEmbedding]
    have hprod : ∀ p : ℝ × (Fin n → ℝ),
        (∏ i : Fin (n + 1), ENNReal.ofReal (Real.exp (-b * (eqv p i) ^ 2))) =
          ENNReal.ofReal (Real.exp (-b * p.1 ^ 2)) *
            ∏ i : Fin n, ENNReal.ofReal (Real.exp (-b * (p.2 i) ^ 2)) := fun p ↦ by
      rw [Fin.prod_univ_succ]; simp [eqv, MeasurableEquiv.piFinSuccAbove]
    rw [lintegral_congr hprod]
    have hm1 : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-b * x ^ 2))) volume :=
      (by fun_prop : Measurable _).aemeasurable
    have hm2 : AEMeasurable
        (fun y : Fin n → ℝ ↦ ∏ i : Fin n, ENNReal.ofReal (Real.exp (-b * (y i) ^ 2))) volume :=
      (Finset.measurable_prod _ fun _ _ ↦ by fun_prop).aemeasurable
    rw [Measure.volume_eq_prod, lintegral_prod_mul hm1 hm2, h1d, ih,
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (div_pos Real.pi_pos hb)]
    congr 2; push_cast; ring

/-- Shifted Gaussian `lintegral` on `EuclideanSpace ℝ (Fin n)` for `0 < b`. -/
private lemma lintegral_gaussian_euclidean {n : ℕ} {b : ℝ} (hb : 0 < b) (c : Euc n) :
    ∫⁻ t : Euc n, ENNReal.ofReal (Real.exp (-b * ‖t - c‖ ^ 2)) ∂volume =
      ENNReal.ofReal ((Real.pi / b) ^ ((n : ℝ) / 2)) := by
  rw [← (measurePreserving_add_right volume c).lintegral_comp_emb
    (Homeomorph.addRight c).measurableEmbedding]
  simp only [add_sub_cancel_right]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).lintegral_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have hnorm : ∀ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (-b * ‖WithLp.toLp 2 x‖ ^ 2)) =
      ∏ i : Fin n, ENNReal.ofReal (Real.exp (-b * (x i) ^ 2)) := fun x ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp_rw [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Real.exp_sum]
    exact ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le
  simp_rw [hnorm]
  exact lintegral_gaussian_pi n hb

/-- Multiplicative rescaling `s₁ = w * s₂` on `Ioi (0 : ℝ)` for `0 < s₂`. -/
private lemma lintegral_Ioi_comp_mul_right {s₂ : ℝ} (hs₂ : 0 < s₂) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s₁ in Ioi (0 : ℝ), g s₁ ∂volume =
      ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal s₂ * g (w * s₂) ∂volume := by
  let φ : ℝ → ℝ := fun w ↦ w * s₂
  have himg : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y; simp only [mem_image, mem_Ioi, φ]
    exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ mul_pos hw hs₂,
      fun hy ↦ ⟨y / s₂, div_pos hy hs₂, div_mul_cancel₀ y hs₂.ne'⟩⟩
  have hmono : MonotoneOn φ (Ioi (0 : ℝ)) := fun _ _ _ _ hle ↦ mul_le_mul_of_nonneg_right hle hs₂.le
  have hderiv : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt φ s₂ (Ioi (0 : ℝ)) w := fun w _ ↦ by
    simpa [one_mul] using ((hasDerivAt_id w).mul_const s₂).hasDerivWithinAt
  conv_lhs => rw [← himg]
  exact lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi hderiv hmono g

/-- Real Beta integral on `Ioo (0 : ℝ) 1` in `ℝ≥0∞` for `0 < p` and `0 < q`. -/
private lemma lintegral_Ioo_beta {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (p - 1) * (1 - t) ^ (q - 1)) ∂volume =
      ENNReal.ofReal (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) := by
  have hpC : 0 < (p : ℂ).re := by simpa using hp
  have hqC : 0 < (q : ℂ).re := by simpa using hq
  have hconv := Complex.betaIntegral_convergent hpC hqC
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    integrableOn_Ioc_iff_integrableOn_Ioo] at hconv
  have hcongr : EqOn (fun t : ℝ ↦ t ^ (p - 1) * (1 - t) ^ (q - 1))
      (fun t : ℝ ↦ ((t : ℂ) ^ ((p : ℂ) - 1) * (1 - (t : ℂ)) ^ ((q : ℂ) - 1)).re)
      (Ioo (0 : ℝ) 1) := fun t ht ↦ by
    dsimp only
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht.1.le,
      ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_cpow (sub_pos.mpr ht.2).le,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hint_real : IntegrableOn (fun t : ℝ ↦ t ^ (p - 1) * (1 - t) ^ (q - 1))
      (Ioo (0 : ℝ) 1) volume :=
    IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hconv) hcongr.symm measurableSet_Ioo
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ t ^ (p - 1) * (1 - t) ^ (q - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_real hnn]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  change ∫ t in Ioo (0 : ℝ) 1,
      Complex.reCLM ((t : ℂ) ^ ((p : ℂ) - 1) * (1 - (t : ℂ)) ^ ((q : ℂ) - 1)) = _
  rw [Complex.reCLM.integral_comp_comm hconv]
  change (∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ ((p : ℂ) - 1) * (1 - (t : ℂ)) ^ ((q : ℂ) - 1)).re = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  change (Complex.betaIntegral p q).re = _
  rw [Complex.betaIntegral_eq_Gamma_mul_div p q hpC hqC, ← Complex.ofReal_add,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  norm_cast

/-- Half-line Beta integral `∫_0^∞ w ^ (p - 1) * (1 + w) ^ (-(p + q)) dw` via `w = t / (1 - t)`. -/
private lemma lintegral_Ioi_beta_halfLine {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (p - 1) * (1 + w) ^ (-(p + q))) ∂volume =
      ENNReal.ofReal (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) := by
  let ψ : ℝ → ℝ := fun t ↦ t / (1 - t)
  have himg : ψ '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext w; simp only [mem_image, mem_Ioo, mem_Ioi, ψ]
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ div_pos ht.1 (sub_pos.mpr ht.2), fun hw ↦ ?_⟩
    refine ⟨w / (1 + w), ⟨div_pos hw (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
      by
        have h1w : (1 : ℝ) + w ≠ 0 := by linarith
        field_simp [h1w]
        ring⟩
  have hψ_eq : EqOn (fun t : ℝ ↦ (1 - t)⁻¹ - 1) ψ (Ioo (0 : ℝ) 1) := fun t ht ↦ by
    have : (1 : ℝ) - t ≠ 0 := (sub_pos.mpr ht.2).ne'; dsimp only [ψ]; field_simp; ring
  have hmono : MonotoneOn ψ (Ioo (0 : ℝ) 1) := fun a ha b hb hab ↦ by
    rw [← hψ_eq ha, ← hψ_eq hb]
    exact sub_le_sub_right (inv_anti₀ (sub_pos.mpr hb.2) (sub_le_sub_left hab 1)) 1
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt ψ (((1 - t) ^ 2)⁻¹) (Ioo (0 : ℝ) 1) t := fun t ht ↦ by
    have h1t : (1 : ℝ) - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have hd3 : HasDerivWithinAt (fun s : ℝ ↦ (1 - s)⁻¹ - 1) (((1 - t) ^ 2)⁻¹)
        (Ioo (0 : ℝ) 1) t := by
      convert ((hd1.inv h1t).sub_const 1).hasDerivWithinAt using 1; ring
    exact hd3.congr hψ_eq.symm (hψ_eq ht).symm
  rw [← himg, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo hderiv hmono,
    ← lintegral_Ioo_beta hp hq]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; dsimp only [ψ]
  have h1w : 1 + t / (1 - t) = (1 - t)⁻¹ := by field_simp [ht1.ne']; ring
  rw [h1w, Real.div_rpow ht0.le ht1.le, Real.inv_rpow ht1.le, ← Real.rpow_neg ht1.le, neg_neg,
    ← Real.rpow_natCast (1 - t) 2, ← Real.rpow_neg ht1.le, div_eq_mul_inv, ← Real.rpow_neg ht1.le]
  calc
    (1 - t) ^ (-(2 : ℕ) : ℝ) * (t ^ (p - 1) * (1 - t) ^ (-(p - 1)) * (1 - t) ^ (p + q)) =
        t ^ (p - 1) * ((1 - t) ^ (-(2 : ℕ) : ℝ) * (1 - t) ^ (-(p - 1)) * (1 - t) ^ (p + q)) := by
      ring
    _ = t ^ (p - 1) * (1 - t) ^ (q - 1) := by
      rw [← Real.rpow_add ht1, ← Real.rpow_add ht1]; congr 2; push_cast; ring

/-! ### 2. Euclidean Beta / Riesz kernel convolution identity -/

/-- The explicit Gamma-ratio constant appearing in the `n`-dimensional Euclidean convolution of
two Riesz power kernels `‖· - x₁‖ ^ (-α₁)` and `‖· - x₂‖ ^ (-α₂)`:
`π ^ (n / 2) * (Γ((n - α₁) / 2) / Γ(α₁ / 2)) * (Γ((n - α₂) / 2) / Γ(α₂ / 2)) *
(Γ((α₁ + α₂ - n) / 2) / Γ(n - (α₁ + α₂) / 2))`. -/
def euclideanBetaConst (n : ℕ) (α₁ α₂ : ℝ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) *
    (Real.Gamma (((n : ℝ) - α₁) / 2) / Real.Gamma (α₁ / 2)) *
    (Real.Gamma (((n : ℝ) - α₂) / 2) / Real.Gamma (α₂ / 2)) *
    (Real.Gamma ((α₁ + α₂ - (n : ℝ)) / 2) / Real.Gamma ((n : ℝ) - (α₁ + α₂) / 2))

/-- Unfolding identity for `euclideanBetaConst`. -/
theorem euclideanBetaConst_def (n : ℕ) (α₁ α₂ : ℝ) :
    euclideanBetaConst n α₁ α₂ =
      Real.pi ^ ((n : ℝ) / 2) *
        (Real.Gamma (((n : ℝ) - α₁) / 2) / Real.Gamma (α₁ / 2)) *
        (Real.Gamma (((n : ℝ) - α₂) / 2) / Real.Gamma (α₂ / 2)) *
        (Real.Gamma ((α₁ + α₂ - (n : ℝ)) / 2) / Real.Gamma ((n : ℝ) - (α₁ + α₂) / 2)) :=
  rfl

/-- Symmetry of `euclideanBetaConst` in the two kernel exponents `α₁` and `α₂`. -/
theorem euclideanBetaConst_symm (n : ℕ) (α₁ α₂ : ℝ) :
    euclideanBetaConst n α₁ α₂ = euclideanBetaConst n α₂ α₁ := by
  simp only [euclideanBetaConst_def, add_comm α₁ α₂]; ring

/-- Strict positivity of `euclideanBetaConst n α₁ α₂` in the admissible Riesz-convolution range
`0 < α₁ < n`, `0 < α₂ < n`, `n < α₁ + α₂`. -/
theorem euclideanBetaConst_pos {n : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₁n : α₁ < (n : ℝ))
    (hα₂ : 0 < α₂) (hα₂n : α₂ < (n : ℝ)) (hsum : (n : ℝ) < α₁ + α₂) :
    0 < euclideanBetaConst n α₁ α₂ := by
  rw [euclideanBetaConst_def]
  have h1 : 0 < ((n : ℝ) - α₁) / 2 := by linarith
  have h2 : 0 < α₁ / 2 := by linarith
  have h3 : 0 < ((n : ℝ) - α₂) / 2 := by linarith
  have h4 : 0 < α₂ / 2 := by linarith
  have h5 : 0 < (α₁ + α₂ - (n : ℝ)) / 2 := by linarith
  have h6 : 0 < (n : ℝ) - (α₁ + α₂) / 2 := by linarith
  positivity

/-- **Euclidean Riesz-kernel convolution identity (`ℝ≥0∞` form).** For `1 ≤ n`, `0 < α₁ < n`,
`0 < α₂ < n`, `n < α₁ + α₂`, and distinct poles `x₁ ≠ x₂` in `EuclideanSpace ℝ (Fin n)`, the lower
Lebesgue integral of `‖t - x₁‖ ^ (-α₁) * ‖t - x₂‖ ^ (-α₂)` equals
`euclideanBetaConst n α₁ α₂ * ‖x₁ - x₂‖ ^ (n - α₁ - α₂)`. -/
theorem lintegral_rieszKernel_mul {n : ℕ} (hn : 1 ≤ n) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁)
    (hα₁n : α₁ < (n : ℝ)) (hα₂ : 0 < α₂) (hα₂n : α₂ < (n : ℝ)) (hsum : (n : ℝ) < α₁ + α₂)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx : x₁ ≠ x₂) :
    ∫⁻ t : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (‖t - x₁‖ ^ (-α₁)) * ENNReal.ofReal (‖t - x₂‖ ^ (-α₂)) ∂volume =
      ENNReal.ofReal (euclideanBetaConst n α₁ α₂ * ‖x₁ - x₂‖ ^ ((n : ℝ) - α₁ - α₂)) := by
  have hnt : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let μI : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F₁ : ℝ → Euc n → ℝ≥0∞ := fun s₁ t ↦
    ENNReal.ofReal (s₁ ^ (α₁ / 2 - 1) * Real.exp (-s₁ * ‖t - x₁‖ ^ 2))
  let F₂ : ℝ → Euc n → ℝ≥0∞ := fun s₂ t ↦
    ENNReal.ofReal (s₂ ^ (α₂ / 2 - 1) * Real.exp (-s₂ * ‖t - x₂‖ ^ 2))
  let cG : ℝ≥0∞ :=
    (ENNReal.ofReal (Real.Gamma (α₁ / 2)))⁻¹ * (ENNReal.ofReal (Real.Gamma (α₂ / 2)))⁻¹
  let D : ℝ := ‖x₁ - x₂‖ ^ 2
  let γ : ℝ := (α₁ + α₂ - (n : ℝ)) / 2
  let p : ℝ := ((n : ℝ) - α₂) / 2
  let q : ℝ := ((n : ℝ) - α₁) / 2
  let K : ℝ → ℝ → ℝ≥0∞ := fun s₁ s₂ ↦ ENNReal.ofReal (s₁ ^ (α₁ / 2 - 1) * s₂ ^ (α₂ / 2 - 1) *
    (s₁ + s₂) ^ (-(n : ℝ) / 2) * Real.exp (-(s₁ * s₂ / (s₁ + s₂)) * D))
  have hnorm_x : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hD : 0 < D := sq_pos_of_pos hnorm_x
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  have hp : 0 < p := by dsimp only [p]; linarith
  have hq : 0 < q := by dsimp only [q]; linarith
  have hg1 : 0 < Real.Gamma (α₁ / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hg2 : 0 < Real.Gamma (α₂ / 2) := Real.Gamma_pos_of_pos (by linarith)
  -- Step 1: Schwinger Gamma representation for a.e. `t`.
  have hae : ∀ᵐ t : Euc n ∂volume,
      ENNReal.ofReal (‖t - x₁‖ ^ (-α₁)) * ENNReal.ofReal (‖t - x₂‖ ^ (-α₂)) =
        cG * ∫⁻ s₁, (∫⁻ s₂, F₁ s₁ t * F₂ s₂ t ∂μI) ∂μI := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x₁),
      compl_mem_ae_iff.mpr (measure_singleton x₂)] with t ht₁ ht₂
    have hn₁ : 0 < ‖t - x₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht₁)
    have hn₂ : 0 < ‖t - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ht₂)
    have hr₁ : ‖t - x₁‖ ^ (-α₁) = (‖t - x₁‖ ^ 2) ^ (-(α₁ / 2)) := by
      rw [← Real.rpow_natCast ‖t - x₁‖ 2, ← Real.rpow_mul hn₁.le]; congr 1; ring
    have hr₂ : ‖t - x₂‖ ^ (-α₂) = (‖t - x₂‖ ^ 2) ^ (-(α₂ / 2)) := by
      rw [← Real.rpow_natCast ‖t - x₂‖ 2, ← Real.rpow_mul hn₂.le]; congr 1; ring
    rw [hr₁, hr₂, ofReal_rpow_neg_eq_inv_Gamma_mul_lintegral (by linarith) (sq_pos_of_pos hn₁),
      ofReal_rpow_neg_eq_inv_Gamma_mul_lintegral (by linarith) (sq_pos_of_pos hn₂)]
    have hm₁ : Measurable fun s₁ : ℝ ↦ F₁ s₁ t := by fun_prop
    have hm₂ : Measurable fun s₂ : ℝ ↦ F₂ s₂ t := by fun_prop
    have hmul_int : (∫⁻ s₁, F₁ s₁ t ∂μI) * (∫⁻ s₂, F₂ s₂ t ∂μI) =
        ∫⁻ s₁, (∫⁻ s₂, F₁ s₁ t * F₂ s₂ t ∂μI) ∂μI := by
      rw [← lintegral_mul_const _ hm₁]
      exact lintegral_congr fun s₁ ↦ (lintegral_const_mul _ hm₂).symm
    dsimp only [cG]; rw [← hmul_int]; ring
  -- Step 2: Complete the square in `t` and evaluate the shifted `n`-D Gaussian.
  have hinner_t : ∀ s₁ ∈ Ioi (0 : ℝ), ∀ s₂ ∈ Ioi (0 : ℝ),
      ∫⁻ t, F₁ s₁ t * F₂ s₂ t ∂volume = ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2)) * K s₁ s₂ := by
    intro s₁ hs₁ s₂ hs₂
    have hs₁0 : 0 < s₁ := hs₁; have hs₂0 : 0 < s₂ := hs₂
    have hsum_s : 0 < s₁ + s₂ := add_pos hs₁0 hs₂0
    let c := (s₁ / (s₁ + s₂)) • x₁ + (s₂ / (s₁ + s₂)) • x₂
    have hpt : ∀ t : Euc n, F₁ s₁ t * F₂ s₂ t =
        ENNReal.ofReal (s₁ ^ (α₁ / 2 - 1) * s₂ ^ (α₂ / 2 - 1) *
          Real.exp (-(s₁ * s₂ / (s₁ + s₂)) * D)) *
          ENNReal.ofReal (Real.exp (-(s₁ + s₂) * ‖t - c‖ ^ 2)) := fun t ↦ by
      dsimp only [F₁, F₂]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1
      rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc (s₁ ^ _ * s₂ ^ _), ← Real.exp_add]
      congr 2; linarith [complete_square_euclidean hsum_s.ne' t x₁ x₂]
    simp_rw [hpt]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_gaussian_euclidean hsum_s c,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow Real.pi_pos.le hsum_s.le]
    have : (Real.pi ^ ((n : ℝ) / 2) / (s₁ + s₂) ^ ((n : ℝ) / 2)) =
        Real.pi ^ ((n : ℝ) / 2) * (s₁ + s₂) ^ (-(n : ℝ) / 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hsum_s.le, neg_div]
    rw [this]; ring
  -- Step 3: Tonelli swap, homothety `s₁ = w * s₂`, Gamma integral in `s₂`, Beta integral in `w`.
  have hcG_ne : cG ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hg1).ne')
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hg2).ne')
  have hjoint : Measurable fun x : Euc n × ℝ × ℝ ↦ F₁ x.2.1 x.1 * F₂ x.2.2 x.1 := by fun_prop
  calc
    ∫⁻ t : Euc n, ENNReal.ofReal (‖t - x₁‖ ^ (-α₁)) * ENNReal.ofReal (‖t - x₂‖ ^ (-α₂)) ∂volume
      = cG * ∫⁻ t, (∫⁻ s₁, (∫⁻ s₂, F₁ s₁ t * F₂ s₂ t ∂μI) ∂μI) ∂volume := by
        rw [lintegral_congr_ae hae, lintegral_const_mul' _ _ hcG_ne]
    _ = cG * ∫⁻ s₁, (∫⁻ s₂, (∫⁻ t, F₁ s₁ t * F₂ s₂ t ∂volume) ∂μI) ∂μI := by
        congr 1; rw [lintegral_lintegral_swap]
        · refine lintegral_congr fun s₁ ↦ lintegral_lintegral_swap (by fun_prop)
        · exact (Measurable.lintegral_prod_right' (ν := μI) (by
            simpa using hjoint.comp
              (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))).aemeasurable
    _ = cG * (ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2)) * ∫⁻ s₂, ∫⁻ s₁, K s₁ s₂ ∂μI ∂μI) := by
        congr 1; dsimp only [μI]
        rw [setLIntegral_congr_fun measurableSet_Ioi fun s₁ hs₁ ↦
          setLIntegral_congr_fun measurableSet_Ioi fun s₂ hs₂ ↦ hinner_t s₁ hs₁ s₂ hs₂]
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; exact lintegral_lintegral_swap (by dsimp only [K]; fun_prop)
    _ = cG * (ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2)) *
          ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (α₁ / 2 - 1) * (1 + w) ^ (-(n : ℝ) / 2)) *
            (∫⁻ s₂ in Ioi (0 : ℝ),
              ENNReal.ofReal (s₂ ^ (γ - 1) * Real.exp (-s₂ * (w / (1 + w) * D)))
                ∂volume) ∂volume) := by
        congr 2; dsimp only [μI]
        have hstep : ∀ s₂ ∈ Ioi (0 : ℝ), ∫⁻ s₁ in Ioi (0 : ℝ), K s₁ s₂ ∂volume =
            ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (α₁ / 2 - 1) * (1 + w) ^ (-(n : ℝ) / 2)) *
              ENNReal.ofReal (s₂ ^ (γ - 1) * Real.exp (-s₂ * (w / (1 + w) * D))) ∂volume := by
          intro s₂ hs₂; have hs₂0 : 0 < s₂ := hs₂
          rw [lintegral_Ioi_comp_mul_right hs₂0]
          refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
          have hw0 : 0 < w := hw; have hw1 : 0 < 1 + w := by linarith
          dsimp only [K]
          rw [← ENNReal.ofReal_mul hs₂0.le, ← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hquo : -(w * s₂ * s₂ / (w * s₂ + s₂)) * D = -s₂ * (w / (1 + w) * D) := by
            have : w * s₂ + s₂ = (1 + w) * s₂ := by ring
            rw [this]; field_simp [hs₂0.ne', hw1.ne']
          rw [hquo, show w * s₂ + s₂ = (1 + w) * s₂ by ring,
            Real.mul_rpow hw0.le hs₂0.le, Real.mul_rpow hw1.le hs₂0.le]
          calc
            s₂ * (w ^ (α₁ / 2 - 1) * s₂ ^ (α₁ / 2 - 1) * s₂ ^ (α₂ / 2 - 1) *
                ((1 + w) ^ (-(n : ℝ) / 2) * s₂ ^ (-(n : ℝ) / 2)) * _) =
                w ^ (α₁ / 2 - 1) * (1 + w) ^ (-(n : ℝ) / 2) *
                  ((s₂ ^ (1 : ℝ) * s₂ ^ (α₁ / 2 - 1) * s₂ ^ (α₂ / 2 - 1) * s₂ ^ (-(n : ℝ) / 2)) *
                    Real.exp (-s₂ * (w / (1 + w) * D))) := by rw [Real.rpow_one]; ring
            _ = _ := by
              rw [← Real.rpow_add hs₂0, ← Real.rpow_add hs₂0, ← Real.rpow_add hs₂0]
              congr 3; dsimp only [γ]; ring
        rw [setLIntegral_congr_fun measurableSet_Ioi hstep, lintegral_lintegral_swap (by fun_prop)]
        exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = cG * (ENNReal.ofReal (Real.pi ^ ((n : ℝ) / 2)) *
          (ENNReal.ofReal (Real.Gamma γ * ‖x₁ - x₂‖ ^ ((n : ℝ) - α₁ - α₂)) *
            ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (w ^ (p - 1) * (1 + w) ^ (-(p + q))) ∂volume)) := by
        congr 2; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
        have hw0 : 0 < w := hw; have hw1 : 0 < 1 + w := by linarith
        rw [lintegral_Ioi_rpow_mul_exp_neg_mul hγ (mul_pos (div_pos hw0 hw1) hD),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1
        have hDrpow : D ^ (-γ) = ‖x₁ - x₂‖ ^ ((n : ℝ) - α₁ - α₂) := by
          dsimp only [D, γ]; rw [← Real.rpow_natCast ‖x₁ - x₂‖ 2, ← Real.rpow_mul hnorm_x.le]
          congr 1; ring
        have hAw_pow : (w / (1 + w) * D) ^ (-γ) =
            w ^ (-γ) * (1 + w) ^ γ * ‖x₁ - x₂‖ ^ ((n : ℝ) - α₁ - α₂) := by
          rw [Real.mul_rpow (div_pos hw0 hw1).le hD.le, Real.div_rpow hw0.le hw1.le, hDrpow,
            div_eq_mul_inv, ← Real.rpow_neg hw1.le, neg_neg]
        rw [hAw_pow]
        calc
          w ^ (α₁ / 2 - 1) * (1 + w) ^ (-(n : ℝ) / 2) *
              (Real.Gamma γ * (w ^ (-γ) * (1 + w) ^ γ * ‖x₁ - x₂‖ ^ ((n : ℝ) - α₁ - α₂))) =
              Real.Gamma γ * ‖x₁ - x₂‖ ^ ((n : ℝ) - α₁ - α₂) *
                ((w ^ (α₁ / 2 - 1) * w ^ (-γ)) * ((1 + w) ^ (-(n : ℝ) / 2) * (1 + w) ^ γ)) := by
            ring
          _ = _ := by
            rw [← Real.rpow_add hw0, ← Real.rpow_add hw1]; congr 2
            · congr 1; dsimp only [p, γ]; ring
            · congr 1; dsimp only [p, q, γ]; ring
    _ = ENNReal.ofReal (euclideanBetaConst n α₁ α₂ * ‖x₁ - x₂‖ ^ ((n : ℝ) - α₁ - α₂)) := by
        rw [lintegral_Ioi_beta_halfLine hp hq]
        dsimp only [cG]
        rw [← ENNReal.ofReal_inv_of_pos hg1, ← ENNReal.ofReal_inv_of_pos hg2,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show p + q = (n : ℝ) - (α₁ + α₂) / 2 by dsimp only [p, q]; ring, euclideanBetaConst_def]
        dsimp only [p, q, γ]; ring

/-- **Bochner integrability of the Riesz-kernel product.** For `1 ≤ n`, `0 < α₁ < n`,
`0 < α₂ < n`, `n < α₁ + α₂`, and `x₁ ≠ x₂` in `EuclideanSpace ℝ (Fin n)`, the product
`t ↦ ‖t - x₁‖ ^ (-α₁) * ‖t - x₂‖ ^ (-α₂)` is Lebesgue integrable on `ℝⁿ`. -/
theorem integrable_rieszKernel_mul {n : ℕ} (hn : 1 ≤ n) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁)
    (hα₁n : α₁ < (n : ℝ)) (hα₂ : 0 < α₂) (hα₂n : α₂ < (n : ℝ)) (hsum : (n : ℝ) < α₁ + α₂)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx : x₁ ≠ x₂) :
    Integrable (fun t : EuclideanSpace ℝ (Fin n) ↦ ‖t - x₁‖ ^ (-α₁) * ‖t - x₂‖ ^ (-α₂)) volume := by
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have henorm : ∀ t : Euc n, ‖‖t - x₁‖ ^ (-α₁) * ‖t - x₂‖ ^ (-α₂)‖ₑ =
      ENNReal.ofReal (‖t - x₁‖ ^ (-α₁)) * ENNReal.ofReal (‖t - x₂‖ ^ (-α₂)) := fun t ↦ by
    have h1 : 0 ≤ ‖t - x₁‖ ^ (-α₁) := Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.eNorm_eq_ofReal (mul_nonneg h1 (Real.rpow_nonneg (norm_nonneg _) _)),
      ENNReal.ofReal_mul h1]
  simp_rw [henorm]
  rw [lintegral_rieszKernel_mul hn hα₁ hα₁n hα₂ hα₂n hsum hx]
  exact ENNReal.ofReal_lt_top

/-- **Euclidean Riesz-kernel convolution identity (Bochner integral form).** For `1 ≤ n`,
`0 < α₁ < n`, `0 < α₂ < n`, `n < α₁ + α₂`, and `x₁ ≠ x₂` in `EuclideanSpace ℝ (Fin n)`,
`∫ t, ‖t - x₁‖ ^ (-α₁) * ‖t - x₂‖ ^ (-α₂) = euclideanBetaConst n α₁ α₂ * ‖x₁ - x₂‖ ^ (n - α₁ - α₂)`.
-/
theorem integral_rieszKernel_mul {n : ℕ} (hn : 1 ≤ n) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁)
    (hα₁n : α₁ < (n : ℝ)) (hα₂ : 0 < α₂) (hα₂n : α₂ < (n : ℝ)) (hsum : (n : ℝ) < α₁ + α₂)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx : x₁ ≠ x₂) :
    ∫ t : EuclideanSpace ℝ (Fin n), ‖t - x₁‖ ^ (-α₁) * ‖t - x₂‖ ^ (-α₂) ∂volume =
      euclideanBetaConst n α₁ α₂ * ‖x₁ - x₂‖ ^ ((n : ℝ) - α₁ - α₂) := by
  have hint := integrable_rieszKernel_mul hn hα₁ hα₁n hα₂ hα₂n hsum hx
  have hnn : 0 ≤ᵐ[volume] fun t : Euc n ↦ ‖t - x₁‖ ^ (-α₁) * ‖t - x₂‖ ^ (-α₂) :=
    ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable,
    lintegral_congr fun t ↦ ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg (t - x₁)) (-α₁)),
    lintegral_rieszKernel_mul hn hα₁ hα₁n hα₂ hα₂n hsum hx, ENNReal.toReal_ofReal]
  exact mul_nonneg (euclideanBetaConst_pos hα₁ hα₁n hα₂ hα₂n hsum).le
    (Real.rpow_nonneg (norm_nonneg _) _)

/-! ### 3. Explicit constant `c_{α,n}` and left-hand limit as `α → 1⁻` -/

/-- The explicit constant `c_{α,n}` governing the fractional domination
`(1 - α) I_α(𝒟^α f) ≤ c_{α,n} I_1(|∇f|)` on `ℝⁿ`:
`((1 - α) π ^ ((n - 1) / 2) Γ((1 - α) / 2) Γ(α / 2) Γ((n - 1) / 2)) /
(α Γ((n + α - 1) / 2) Γ((n - α) / 2))`. -/
def fracRieszDominationConst (α : ℝ) (n : ℕ) : ℝ :=
  ((1 - α) * Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma ((1 - α) / 2) *
      Real.Gamma (α / 2) * Real.Gamma (((n : ℝ) - 1) / 2)) /
    (α * Real.Gamma (((n : ℝ) + α - 1) / 2) * Real.Gamma (((n : ℝ) - α) / 2))

/-- Unfolding identity for `fracRieszDominationConst`. -/
theorem fracRieszDominationConst_def (α : ℝ) (n : ℕ) :
    fracRieszDominationConst α n =
      ((1 - α) * Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma ((1 - α) / 2) *
          Real.Gamma (α / 2) * Real.Gamma (((n : ℝ) - 1) / 2)) /
        (α * Real.Gamma (((n : ℝ) + α - 1) / 2) * Real.Gamma (((n : ℝ) - α) / 2)) :=
  rfl

/-- Strict positivity of `fracRieszDominationConst α n` for `2 ≤ n` and `0 < α < 1`. -/
theorem fracRieszDominationConst_pos {α : ℝ} {n : ℕ} (hn : 2 ≤ n) (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < fracRieszDominationConst α n := by
  rw [fracRieszDominationConst_def]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 < (1 - α) / 2 := by linarith
  have h3 : 0 < α / 2 := by linarith
  have h4 : 0 < ((n : ℝ) - 1) / 2 := by linarith
  have h5 : 0 < ((n : ℝ) + α - 1) / 2 := by linarith
  have h6 : 0 < ((n : ℝ) - α) / 2 := by linarith
  positivity

/-- Gamma functional identity `(1 - α) Γ((1 - α) / 2) = 2 Γ((3 - α) / 2)` for `α < 1`, absorbing
the pole of `Γ((1 - α) / 2)` at `α = 1`. -/
theorem one_sub_mul_Gamma_half {α : ℝ} (hα : α < 1) :
    (1 - α) * Real.Gamma ((1 - α) / 2) = 2 * Real.Gamma ((3 - α) / 2) := by
  have hs : (1 - α) / 2 ≠ 0 := by linarith
  have h3 : (3 - α) / 2 = (1 - α) / 2 + 1 := by ring
  rw [h3, Real.Gamma_add_one hs]
  ring

/-- Algebraic identification of `(1 - α) * (1 / α) * euclideanBetaConst n (n + α - 1) (n - α)` with
`fracRieszDominationConst α n`, using `Γ(1 / 2) = √π`. -/
theorem fracRieszDominationConst_eq_mul_euclideanBetaConst (α : ℝ) (n : ℕ) :
    (1 - α) * (1 / α) * euclideanBetaConst n ((n : ℝ) + α - 1) ((n : ℝ) - α) =
      fracRieszDominationConst α n := by
  rw [euclideanBetaConst_def, fracRieszDominationConst_def]
  have e1 : ((n : ℝ) - ((n : ℝ) + α - 1)) / 2 = (1 - α) / 2 := by ring
  have e2 : ((n : ℝ) - ((n : ℝ) - α)) / 2 = α / 2 := by ring
  have e3 : ((n : ℝ) + α - 1 + ((n : ℝ) - α) - (n : ℝ)) / 2 = ((n : ℝ) - 1) / 2 := by ring
  have e4 : (n : ℝ) - ((n : ℝ) + α - 1 + ((n : ℝ) - α)) / 2 = 1 / 2 := by ring
  rw [e1, e2, e3, e4, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have hpi_split : Real.pi ^ ((n : ℝ) / 2) =
      Real.pi ^ (((n : ℝ) - 1) / 2) * Real.pi ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos]
    congr 1; ring
  have hpi_ne : Real.pi ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  rw [hpi_split]
  field_simp [hpi_ne]

/-- Regularized formula for `fracRieszDominationConst` extending continuously across `α = 1`. -/
private def fracRieszDominationConstReg (α : ℝ) (n : ℕ) : ℝ :=
  (2 * Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma ((3 - α) / 2) *
      Real.Gamma (α / 2) * Real.Gamma (((n : ℝ) - 1) / 2)) /
    (α * Real.Gamma (((n : ℝ) + α - 1) / 2) * Real.Gamma (((n : ℝ) - α) / 2))

private lemma fracRieszDominationConst_eq_reg {α : ℝ} (hα : α < 1) (n : ℕ) :
    fracRieszDominationConst α n = fracRieszDominationConstReg α n := by
  rw [fracRieszDominationConst_def, fracRieszDominationConstReg]
  have h := one_sub_mul_Gamma_half hα
  calc
    (1 - α) * Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma ((1 - α) / 2) *
        Real.Gamma (α / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
      (α * Real.Gamma (((n : ℝ) + α - 1) / 2) * Real.Gamma (((n : ℝ) - α) / 2)) =
        ((1 - α) * Real.Gamma ((1 - α) / 2)) * Real.pi ^ (((n : ℝ) - 1) / 2) *
          Real.Gamma (α / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
        (α * Real.Gamma (((n : ℝ) + α - 1) / 2) * Real.Gamma (((n : ℝ) - α) / 2)) := by
      ring
    _ = _ := by
      rw [h]
      ring

private lemma continuousAt_Gamma_of_pos {s : ℝ} (hs : 0 < s) : ContinuousAt Real.Gamma s :=
  (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt

private lemma continuousAt_fracRieszDominationConstReg {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) :
    ContinuousAt (fun t ↦ fracRieszDominationConstReg t n) α := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold fracRieszDominationConstReg
  have hc1 : ContinuousAt (fun t : ℝ ↦ Real.Gamma ((3 - t) / 2)) α :=
    (continuousAt_Gamma_of_pos (by linarith)).comp (by fun_prop)
  have hc2 : ContinuousAt (fun t : ℝ ↦ Real.Gamma (t / 2)) α :=
    (continuousAt_Gamma_of_pos (by linarith)).comp (by fun_prop)
  have hc3 : ContinuousAt (fun t : ℝ ↦ Real.Gamma (((n : ℝ) + t - 1) / 2)) α :=
    (continuousAt_Gamma_of_pos (by linarith)).comp (by fun_prop)
  have hc4 : ContinuousAt (fun t : ℝ ↦ Real.Gamma (((n : ℝ) - t) / 2)) α :=
    (continuousAt_Gamma_of_pos (by linarith)).comp (by fun_prop)
  have hnum : ContinuousAt (fun t : ℝ ↦
      2 * Real.pi ^ (((n : ℝ) - 1) / 2) * Real.Gamma ((3 - t) / 2) *
        Real.Gamma (t / 2) * Real.Gamma (((n : ℝ) - 1) / 2)) α :=
    (((continuousAt_const.mul hc1).mul hc2).mul continuousAt_const)
  have hden : ContinuousAt (fun t : ℝ ↦
      t * Real.Gamma (((n : ℝ) + t - 1) / 2) * Real.Gamma (((n : ℝ) - t) / 2)) α :=
    (continuousAt_id.mul hc3).mul hc4
  have hden_ne : α * Real.Gamma (((n : ℝ) + α - 1) / 2) * Real.Gamma (((n : ℝ) - α) / 2) ≠ 0 := by
    have hp1 : 0 < ((n : ℝ) + α - 1) / 2 := by linarith
    have hp2 : 0 < ((n : ℝ) - α) / 2 := by linarith
    positivity
  exact hnum.div hden hden_ne

private lemma fracRieszDominationConstReg_one {n : ℕ} (hn : 2 ≤ n) :
    fracRieszDominationConstReg 1 n = 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold fracRieszDominationConstReg
  have e1 : ((3 : ℝ) - 1) / 2 = 1 := by norm_num
  have e2 : ((n : ℝ) + 1 - 1) / 2 = (n : ℝ) / 2 := by ring
  rw [e1, e2, Real.Gamma_one, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow, one_mul, mul_one]
  have hgam_ne : Real.Gamma (((n : ℝ) - 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hgam_n_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi_add : Real.pi ^ (((n : ℝ) - 1) / 2) * Real.pi ^ ((1 : ℝ) / 2) =
      Real.pi ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_add Real.pi_pos]
    congr 1; ring
  calc
    2 * Real.pi ^ (((n : ℝ) - 1) / 2) * Real.pi ^ ((1 : ℝ) / 2) *
        Real.Gamma (((n : ℝ) - 1) / 2) /
      (Real.Gamma ((n : ℝ) / 2) * Real.Gamma (((n : ℝ) - 1) / 2)) =
        2 * (Real.pi ^ (((n : ℝ) - 1) / 2) * Real.pi ^ ((1 : ℝ) / 2)) *
          Real.Gamma (((n : ℝ) - 1) / 2) /
        (Real.Gamma ((n : ℝ) / 2) * Real.Gamma (((n : ℝ) - 1) / 2)) := by
      ring
    _ = 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
      rw [hpi_add, mul_div_mul_right _ _ hgam_ne]

/-- **Left-hand limit of `c_{α,n}` as `α → 1⁻`.** For `2 ≤ n`, `fracRieszDominationConst α n`
converges to `2 π ^ (n / 2) / Γ(n / 2)` as `α` approaches `1` from below. -/
theorem tendsto_fracRieszDominationConst_nhdsLT_one {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun α ↦ fracRieszDominationConst α n) (𝓝[<] 1)
      (𝓝 (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2))) := by
  rw [← fracRieszDominationConstReg_one hn]
  have hcont : Tendsto (fun α ↦ fracRieszDominationConstReg α n) (𝓝[<] 1)
      (𝓝 (fracRieszDominationConstReg 1 n)) :=
    (continuousAt_fracRieszDominationConstReg hn zero_lt_one one_lt_two).tendsto.mono_left
      nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  exact (fracRieszDominationConst_eq_reg hα n).symm

/-- **Unit sphere surface measure formula.** For `2 ≤ n`, `2 π ^ (n / 2) / Γ(n / 2)` equals the
total surface area `(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ` of the
unit sphere `𝕊^{n-1} ⊆ ℝⁿ`. -/
theorem two_mul_pi_rpow_div_Gamma_eq_toSphere_real_univ {n : ℕ} (hn : 2 ≤ n) :
    2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ := by
  have hn_pos : 0 < (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [Measure.real_def, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (by positivity)]

/-- As `α → 1⁻`, `fracRieszDominationConst α n` converges to the surface measure of the unit
sphere `𝕊^{n-1}` in `ℝⁿ` (`2 ≤ n`). -/
theorem tendsto_fracRieszDominationConst_toSphere_real_univ {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun α ↦ fracRieszDominationConst α n) (𝓝[<] 1)
      (𝓝 ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ)) := by
  rw [← two_mul_pi_rpow_div_Gamma_eq_toSphere_real_univ hn]
  exact tendsto_fracRieszDominationConst_nhdsLT_one hn

/-- **Dimensional upper bound as `α → 1⁻`.** For `2 ≤ n`, there exists a strictly positive
constant `C` depending only on `n` such that `fracRieszDominationConst α n ≤ C` for all
`α ∈ [1 / 2, 1) = Icc (1 / 2) 1 \ {1}`. -/
theorem exists_fracRieszDominationConst_le {n : ℕ} (hn : 2 ≤ n) :
    ∃ C > 0, ∀ α ∈ Icc (1 / 2 : ℝ) 1 \ {1}, fracRieszDominationConst α n ≤ C := by
  have hcont : ContinuousOn (fun α ↦ fracRieszDominationConstReg α n) (Icc (1 / 2 : ℝ) 1) := by
    intro α hα
    exact (continuousAt_fracRieszDominationConstReg hn
      (by linarith [hα.1]) (by linarith [hα.2])).continuousWithinAt
  have hne : (Icc (1 / 2 : ℝ) 1).Nonempty := ⟨1, by norm_num⟩
  obtain ⟨α₀, hα₀_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  refine ⟨fracRieszDominationConstReg α₀ n, ?_, ?_⟩
  · have h1_mem : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := by norm_num
    have hle1 : fracRieszDominationConstReg 1 n ≤ fracRieszDominationConstReg α₀ n := hmax h1_mem
    have hpos1 : 0 < fracRieszDominationConstReg 1 n := by
      rw [fracRieszDominationConstReg_one hn]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : 0 < (n : ℝ) / 2 := by linarith
      positivity
    exact hpos1.trans_le hle1
  · intro α hα
    have hα_lt : α < 1 := lt_of_le_of_ne hα.1.2 hα.2
    rw [fracRieszDominationConst_eq_reg hα_lt n]
    exact hmax hα.1

/-! ### 4. Double-integral fractional Riesz domination engine -/

/-- Line-segment Fundamental Theorem of Calculus inequality: for `f` of class `C¹` on
`EuclideanSpace ℝ (Fin n)`, `|f y - f z| ≤ ‖y - z‖ * ∫_0^1 ‖∇f(y + t (z - y))‖ dt`. -/
private lemma abs_sub_le_norm_mul_setIntegral_gradient {n : ℕ} {f : Euc n → ℝ}
    (hf : ContDiff ℝ 1 f) (y z : Euc n) :
    |f y - f z| ≤ ‖y - z‖ * ∫ t in Ioo (0 : ℝ) 1, ‖gradient f (y + t • (z - y))‖ ∂volume := by
  let γ : ℝ → Euc n := fun t ↦ y + t • (z - y)
  have hγ_cont : Continuous γ := by fun_prop
  have hdiff_f : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hcont_grad : Continuous (gradient f) := hf.continuous_gradient one_ne_zero
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) (z - y)) t := by
    intro t _
    have hγ' : HasDerivAt γ (z - y) t := by
      simpa [γ, one_smul] using ((hasDerivAt_id t).smul_const (z - y)).const_add y
    exact (hdiff_f (γ t)).hasFDerivAt.comp_hasDerivAt t hγ'
  have hint_fd : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ f (γ t) (z - y)) volume 0 1 :=
    (((hf.continuous_fderiv one_ne_zero).comp hγ_cont).clm_apply
      continuous_const).intervalIntegrable 0 1
  have hftc : ∫ t in (0 : ℝ)..1, fderiv ℝ f (γ t) (z - y) = f z - f y := by
    simpa [γ] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_fd
  have hint_gr : IntervalIntegrable (fun t : ℝ ↦ ‖y - z‖ * ‖gradient f (γ t)‖) volume 0 1 :=
    (continuous_const.mul (hcont_grad.norm.comp hγ_cont)).intervalIntegrable 0 1
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (γ t) (z - y)‖ ≤ ‖y - z‖ * ‖gradient f (γ t)‖ := by
    intro t _
    calc
      ‖fderiv ℝ f (γ t) (z - y)‖ ≤ ‖fderiv ℝ f (γ t)‖ * ‖z - y‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖y - z‖ * ‖gradient f (γ t)‖ := by
        rw [← TauCeti.norm_gradient_eq_norm_fderiv, norm_sub_rev, mul_comm]
  calc
    |f y - f z| = ‖∫ t in (0 : ℝ)..1, fderiv ℝ f (γ t) (z - y)‖ := by
      rw [hftc, Real.norm_eq_abs, abs_sub_comm]
    _ ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ f (γ t) (z - y)‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, ‖y - z‖ * ‖gradient f (γ t)‖ :=
      intervalIntegral.integral_mono_on zero_le_one hint_fd.norm hint_gr hpt
    _ = ‖y - z‖ * ∫ t in Ioo (0 : ℝ) 1, ‖gradient f (y + t • (z - y))‖ ∂volume := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]

/-- Change of variables `u = y + t • (z - y)` in a lower Lebesgue integral on `Euc n` (`0 < t`). -/
private lemma lintegral_comp_homothety {n : ℕ} (y : Euc n) {t : ℝ} (ht : 0 < t)
    (H : Euc n → ℝ≥0∞) :
    ∫⁻ z : Euc n, H (y + t • (z - y)) ∂volume =
      ENNReal.ofReal (t ^ (-(n : ℝ))) * ∫⁻ u : Euc n, H u ∂volume := by
  rw [← (measurePreserving_add_right volume y).lintegral_comp_emb
    (Homeomorph.addRight y).measurableEmbedding]
  simp only [add_sub_cancel_right]
  let e : Euc n ≃ᵐ Euc n := (Homeomorph.smulOfNeZero t ht.ne').toMeasurableEquiv
  have hmap : ∫⁻ z : Euc n, H (y + t • z) ∂volume = ∫⁻ w : Euc n, H (y + w) ∂(volume.map e) := by
    rw [lintegral_map_equiv]; rfl
  rw [hmap, show (volume : Measure (Euc n)).map e = Measure.map (t • ·) volume from rfl,
    Measure.map_addHaar_smul volume ht.ne', finrank_euclideanSpace_fin, lintegral_smul_measure,
    smul_eq_mul]
  have hint_add : ∫⁻ w : Euc n, H (y + w) ∂volume = ∫⁻ u : Euc n, H u ∂volume := by
    simpa [Function.comp_def] using
      (measurePreserving_add_left volume y).lintegral_comp_emb
        (Homeomorph.addLeft y).measurableEmbedding H
  rw [hint_add]; congr 2
  rw [abs_inv, abs_pow, abs_of_pos ht, ← Real.rpow_natCast, ← Real.rpow_neg ht.le]

/-- Evaluation of `∫⁻ t in Ioo 0 1, ofReal (t ^ (α - 1)) = ofReal (1 / α)` for `0 < α`. -/
private lemma lintegral_Ioo_rpow_sub_one {α : ℝ} (hα : 0 < α) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (α - 1)) ∂volume = ENNReal.ofReal (1 / α) := by
  have hint_iv : IntervalIntegrable (fun t : ℝ ↦ t ^ (α - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1)) (Ioo (0 : ℝ) 1) volume := by
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo] at hint_iv
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t : ℝ ↦ t ^ (α - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.one_rpow, Real.zero_rpow hα.ne', sub_zero]

/-- Bound on the nonlinear fractional derivative `𝒟^α f(y)` by `(1 / α)` times the Riesz-type
integral of `‖∇f‖` with exponent `-(n + α - 1)`. -/
private lemma lintegral_nonlinearFracDeriv_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα₀ : 0 < α)
    {f : Euc n → ℝ} (hf : ContDiff ℝ 1 f) (y : Euc n) :
    ∫⁻ z : Euc n, ENNReal.ofReal (|f y - f z| / ‖y - z‖ ^ ((n : ℝ) + α)) ∂volume ≤
      ENNReal.ofReal (1 / α) *
        ∫⁻ u : Euc n, ENNReal.ofReal (‖gradient f u‖ / ‖u - y‖ ^ ((n : ℝ) + α - 1)) ∂volume := by
  have hnt : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hcont_grad : Continuous (gradient f) := hf.continuous_gradient one_ne_zero
  have hae : ∀ᵐ z : Euc n ∂volume,
      ENNReal.ofReal (|f y - f z| / ‖y - z‖ ^ ((n : ℝ) + α)) ≤
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (‖gradient f (y + t • (z - y))‖ /
            ‖y - z‖ ^ ((n : ℝ) + α - 1)) ∂volume := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton y)] with z hz
    have hyz : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz))
    have hpow : ‖y - z‖ ^ ((n : ℝ) + α) = ‖y - z‖ * ‖y - z‖ ^ ((n : ℝ) + α - 1) := by
      conv_lhs => rw [show (n : ℝ) + α = 1 + ((n : ℝ) + α - 1) by ring]
      rw [Real.rpow_add hyz, Real.rpow_one]
    have hdiv : |f y - f z| / ‖y - z‖ ^ ((n : ℝ) + α) ≤
        (∫ t in Ioo (0 : ℝ) 1, ‖gradient f (y + t • (z - y))‖ ∂volume) /
          ‖y - z‖ ^ ((n : ℝ) + α - 1) := by
      rw [hpow, ← mul_div_mul_left (∫ t in Ioo (0 : ℝ) 1, ‖gradient f (y + t • (z - y))‖ ∂volume) _
        hyz.ne']
      exact div_le_div_of_nonneg_right (abs_sub_le_norm_mul_setIntegral_gradient hf y z)
        (by positivity)
    have hint_t : IntegrableOn
        (fun t : ℝ ↦ ‖gradient f (y + t • (z - y))‖ / ‖y - z‖ ^ ((n : ℝ) + α - 1))
        (Ioo (0 : ℝ) 1) volume :=
      (((hcont_grad.norm.comp (by fun_prop)).div_const _).intervalIntegrable 0 1).1.mono_set
        Ioo_subset_Ioc_self
    have hnn_t : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t : ℝ ↦ ‖gradient f (y + t • (z - y))‖ / ‖y - z‖ ^ ((n : ℝ) + α - 1) :=
      ae_of_all _ fun _ ↦ div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    calc
      ENNReal.ofReal (|f y - f z| / ‖y - z‖ ^ ((n : ℝ) + α)) ≤
          ENNReal.ofReal ((∫ t in Ioo (0 : ℝ) 1, ‖gradient f (y + t • (z - y))‖ ∂volume) /
            ‖y - z‖ ^ ((n : ℝ) + α - 1)) := ENNReal.ofReal_le_ofReal hdiv
      _ = _ := by rw [← integral_div, ofReal_integral_eq_lintegral_ofReal hint_t hnn_t]
  calc
    ∫⁻ z, ENNReal.ofReal (|f y - f z| / ‖y - z‖ ^ ((n : ℝ) + α)) ∂volume ≤
        ∫⁻ z, ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (‖gradient f (y + t • (z - y))‖ /
            ‖y - z‖ ^ ((n : ℝ) + α - 1)) ∂volume ∂volume := lintegral_mono_ae hae
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z,
          ENNReal.ofReal (‖gradient f (y + t • (z - y))‖ /
            ‖y - z‖ ^ ((n : ℝ) + α - 1)) ∂volume ∂volume :=
      lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (α - 1)) *
          ∫⁻ u, ENNReal.ofReal (‖gradient f u‖ / ‖u - y‖ ^ ((n : ℝ) + α - 1)) ∂volume ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have ht0 : 0 < t := ht.1
      let s : ℝ := (n : ℝ) + α - 1
      have hts : t ^ s ≠ 0 := (Real.rpow_pos_of_pos ht0 s).ne'
      have hrewrite : ∀ z : Euc n,
          ENNReal.ofReal (‖gradient f (y + t • (z - y))‖ / ‖y - z‖ ^ s) =
            ENNReal.ofReal (t ^ s) *
              ENNReal.ofReal (‖gradient f (y + t • (z - y))‖ / ‖(y + t • (z - y)) - y‖ ^ s) := by
        intro z
        have hnorm_u : ‖(y + t • (z - y)) - y‖ ^ s = t ^ s * ‖y - z‖ ^ s := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, norm_sub_rev,
            Real.mul_rpow ht0.le (norm_nonneg _)]
        rw [hnorm_u, ← ENNReal.ofReal_mul (by positivity), ← mul_div_assoc,
          mul_div_mul_left _ _ hts]
      simp_rw [show (n : ℝ) + α - 1 = s from rfl, hrewrite]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_comp_homothety y ht0 (fun u ↦ ENNReal.ofReal (‖gradient f u‖ / ‖u - y‖ ^ s)),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht0]
      congr 3; dsimp only [s]; ring
    _ = ENNReal.ofReal (1 / α) *
          ∫⁻ u, ENNReal.ofReal (‖gradient f u‖ / ‖u - y‖ ^ ((n : ℝ) + α - 1)) ∂volume := by
      have hmt : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (α - 1)) := by fun_prop
      rw [lintegral_mul_const _ hmt, lintegral_Ioo_rpow_sub_one hα₀]

/-- **Double-integral fractional Riesz potential domination.** For `2 ≤ n`, `0 < α < 1`, a `C¹`
function `f : EuclideanSpace ℝ (Fin n) → ℝ`, and any `x ∈ ℝⁿ`, `(1 - α)` times the order-`α`
Riesz potential of the nonlinear fractional derivative `y ↦ ∫ |f y - f z| / ‖y - z‖ ^ (n + α) dz`
is bounded pointwise by `fracRieszDominationConst α n` times the order-`1` Riesz potential of
`‖∇f‖`. -/
theorem lintegral_riesz_nonlinearFracDeriv_le_rieszPotential_gradient {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) (x : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (1 - α) *
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (‖x - y‖ ^ (α - (n : ℝ))) *
            (∫⁻ z : EuclideanSpace ℝ (Fin n),
              ENNReal.ofReal (|f y - f z| / ‖y - z‖ ^ ((n : ℝ) + α)) ∂volume) ∂volume ≤
      ENNReal.ofReal (fracRieszDominationConst α n) *
        TauCeti.rieszPotential volume 1 (fun u ↦ ‖gradient f u‖) x := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnt : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hcont_grad : Continuous (gradient f) := hf.continuous_gradient one_ne_zero
  have hmono : ∫⁻ y : Euc n, ENNReal.ofReal (‖x - y‖ ^ (α - (n : ℝ))) *
        (∫⁻ z : Euc n, ENNReal.ofReal (|f y - f z| / ‖y - z‖ ^ ((n : ℝ) + α)) ∂volume) ∂volume ≤
      ENNReal.ofReal (1 / α) * ∫⁻ y : Euc n, ∫⁻ u : Euc n,
        ENNReal.ofReal (‖x - y‖ ^ (α - (n : ℝ))) *
          ENNReal.ofReal (‖gradient f u‖ / ‖u - y‖ ^ ((n : ℝ) + α - 1)) ∂volume ∂volume := by
    calc
      ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (α - (n : ℝ))) *
          (∫⁻ z, ENNReal.ofReal (|f y - f z| / ‖y - z‖ ^ ((n : ℝ) + α)) ∂volume) ∂volume ≤
          ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (α - (n : ℝ))) * (ENNReal.ofReal (1 / α) *
            ∫⁻ u, ENNReal.ofReal (‖gradient f u‖ / ‖u - y‖ ^ ((n : ℝ) + α - 1)) ∂volume) ∂volume :=
        lintegral_mono fun y ↦ by gcongr; exact lintegral_nonlinearFracDeriv_le hn hα₀ hf y
      _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y ↦ ?_
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (‖x - y‖ ^ _)) (ENNReal.ofReal (1 / α)),
          mul_assoc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hswap : ∫⁻ y : Euc n, ∫⁻ u : Euc n,
        ENNReal.ofReal (‖x - y‖ ^ (α - (n : ℝ))) *
          ENNReal.ofReal (‖gradient f u‖ / ‖u - y‖ ^ ((n : ℝ) + α - 1)) ∂volume ∂volume =
      ENNReal.ofReal (euclideanBetaConst n ((n : ℝ) + α - 1) ((n : ℝ) - α)) *
        TauCeti.rieszPotential volume 1 (fun u ↦ ‖gradient f u‖) x := by
    rw [lintegral_lintegral_swap (by fun_prop), TauCeti.rieszPotential_def,
      finrank_euclideanSpace_fin, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with u hu
    have hux : u ≠ x := hu
    have hnorm_xu : 0 < ‖x - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hux))
    have hae_y : ∀ᵐ y : Euc n ∂volume,
        ENNReal.ofReal (‖x - y‖ ^ (α - (n : ℝ))) *
            ENNReal.ofReal (‖gradient f u‖ / ‖u - y‖ ^ ((n : ℝ) + α - 1)) =
          ENNReal.ofReal ‖gradient f u‖ *
            (ENNReal.ofReal (‖y - u‖ ^ (-((n : ℝ) + α - 1))) *
              ENNReal.ofReal (‖y - x‖ ^ (-((n : ℝ) - α)))) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton u)] with y hy
      have hyu : 0 < ‖y - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
      have h1 : ‖x - y‖ ^ (α - (n : ℝ)) = ‖y - x‖ ^ (-((n : ℝ) - α)) := by
        rw [norm_sub_rev]; congr 1; ring
      have h2 : ‖gradient f u‖ / ‖u - y‖ ^ ((n : ℝ) + α - 1) =
          ‖gradient f u‖ * ‖y - u‖ ^ (-((n : ℝ) + α - 1)) := by
        rw [norm_sub_rev u y, div_eq_mul_inv, ← Real.rpow_neg hyu.le]
      rw [h1, h2, ENNReal.ofReal_mul (norm_nonneg _)]; ring
    rw [lintegral_congr_ae hae_y, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_rieszKernel_mul hn1 (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) hux,
      show (n : ℝ) - ((n : ℝ) + α - 1) - ((n : ℝ) - α) = 1 - (n : ℝ) by ring, norm_sub_rev u x,
      ENNReal.ofReal_mul (euclideanBetaConst_pos (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith)).le,
      ← ENNReal.ofReal_rpow_of_pos hnorm_xu, ofReal_norm (x - u),
      Real.eNorm_eq_ofReal (norm_nonneg (gradient f u))]
    ring
  calc
    ENNReal.ofReal (1 - α) * ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (α - (n : ℝ))) *
        (∫⁻ z, ENNReal.ofReal (|f y - f z| / ‖y - z‖ ^ ((n : ℝ) + α)) ∂volume) ∂volume ≤
        ENNReal.ofReal (1 - α) * (ENNReal.ofReal (1 / α) *
          (ENNReal.ofReal (euclideanBetaConst n ((n : ℝ) + α - 1) ((n : ℝ) - α)) *
            TauCeti.rieszPotential volume 1 (fun u ↦ ‖gradient f u‖) x)) := by
      rw [← hswap]; gcongr
    _ = ENNReal.ofReal (fracRieszDominationConst α n) *
          TauCeti.rieszPotential volume 1 (fun u ↦ ‖gradient f u‖) x := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_mul (by positivity), fracRieszDominationConst_eq_mul_euclideanBetaConst]

/-- **Bochner integrability of the order-`1` Riesz potential of `‖∇f‖`.** For any `C¹` function
`f : EuclideanSpace ℝ (Fin n) → ℝ` with compact support and any `x ∈ ℝⁿ`, the function
`u ↦ ‖x - u‖ ^ (1 - n) * ‖gradient f u‖` is Lebesgue integrable on `ℝⁿ`. -/
theorem integrable_rieszKernel_one_mul_norm_gradient {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦ ‖x - u‖ ^ (1 - (n : ℝ)) * ‖gradient f u‖)
      volume :=
  (TauCeti.locallyIntegrable_norm_sub_rpow (by rw [finrank_euclideanSpace_fin]; linarith) x)
    |>.integrable_smul_right_of_hasCompactSupport
      (hf.continuous_gradient one_ne_zero).norm hfc.gradient.norm

/-- Identification of the `ℝ≥0∞` order-`1` Riesz potential of `‖∇f‖` with `ENNReal.ofReal` of the
Bochner Riesz potential `TauCeti.rieszBochner` when `f` is `C¹` with compact support (`1 ≤ n`). -/
theorem rieszPotential_one_norm_gradient_eq_ofReal_rieszBochner {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.rieszPotential volume 1 (fun u ↦ ‖gradient f u‖) x =
      ENNReal.ofReal (TauCeti.rieszBochner volume 1 (fun u ↦ ‖gradient f u‖) x) := by
  have hnt : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [TauCeti.rieszBochner_def, TauCeti.rieszPotential_def, finrank_euclideanSpace_fin,
    ofReal_integral_eq_lintegral_ofReal (integrable_rieszKernel_one_mul_norm_gradient hf hfc x)
      (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
  refine lintegral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with u hu
  have hpos : 0 < ‖x - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hu))
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm,
    Real.eNorm_eq_ofReal (norm_nonneg _)]

end Papers.arxiv_2406_13772
