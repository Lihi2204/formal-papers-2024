module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Bouaziz--Ermann, Garazi Muguruza,
   "Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way", arXiv:2402.13324,
   https://arxiv.org/abs/2402.13324. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2402_13324.Concentration

import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.NoiseSmooth
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian and Product-of-Spheres Lipschitz Concentration

Dimension-free concentration inequalities proved unconditionally under standard Lean axioms, used
to establish both halves of Kretschmer's quantum oracle theorem (`thm:kre21`):

* `gaussian_lipschitz_concentration`: Pisier's Gaussian Lipschitz concentration inequality on
  `Measure.pi (fun _ : ι => gaussianReal 0 1)` via `gaussianNoiseOp` smoothing
  (`contDiff_gaussianNoiseOp`), rotational invariance of independent Gaussian pairs, Jensen's
  inequality, and Fatou's lemma.
* `product_sphere_lipschitz_concentration`: Lipschitz concentration on a finite product of
  high-dimensional complex unit spheres `∏_{a : A} S(ℂ^{2^{dim a}})` under
  `Measure.pi (fun a => haarStateMeasure (dim a))`, via radial normalization, McShane–Whitney
  extension, and `prob_sqNormTotal_le_dim`.
-/

public section

namespace Papers.arxiv_2402_13324

open Cslib.Quantum MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal BigOperators ContDiff RealInnerProductSpace

/-! ### Standard Gaussian product measure and rotational invariance -/

/-- The standard `|ι|`-dimensional real Gaussian product measure on `ι → ℝ`. -/
noncomputable abbrev stdGaussPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

/-- Euclidean norm on `ι → ℝ` via `WithLp.toLp 2`. -/
noncomputable def euclidNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ‖WithLp.toLp 2 x‖

theorem euclidNorm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ euclidNorm x :=
  norm_nonneg _

theorem euclidNorm_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    euclidNorm x ^ 2 = ∑ i : ι, x i ^ 2 := by
  unfold euclidNorm
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs]

theorem euclidNorm_le_sum_abs {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    euclidNorm x ≤ ∑ i : ι, |x i| := by
  have hsq : euclidNorm x ^ 2 ≤ (∑ i : ι, |x i|) ^ 2 := by
    rw [euclidNorm_sq]
    have hnonneg : ∀ i : ι, 0 ≤ |x i| := fun i => abs_nonneg (x i)
    calc ∑ i : ι, x i ^ 2
        = ∑ i : ι, |x i| ^ 2 := Finset.sum_congr rfl fun i _ => (sq_abs (x i)).symm
      _ ≤ (∑ i : ι, |x i|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hnonneg i)
  nlinarith [euclidNorm_nonneg x, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (x i)]

/-- Orthogonal 2D rotation `(x, y) ↦ (sin θ * x + cos θ * y, cos θ * x - sin θ * y)` preserves
the product of two standard Gaussians. -/
private theorem measurePreserving_rot2d (θ : ℝ) :
    MeasurePreserving
      (fun p : ℝ × ℝ => (Real.sin θ * p.1 + Real.cos θ * p.2, Real.cos θ * p.1 - Real.sin θ * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sin θ, Real.cos θ]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos θ, -Real.sin θ]
  have hu : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [u, Real.sin_sq_add_cos_sq]
  have hv : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [v, Real.cos_sq_add_sin_sq]
  have huv : ⟪u, v⟫ = 0 := by
    simp only [u, v, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial]
    ring
  have hmap_uv := stdGaussian_map_inner_prod huv
  have hu1 : ‖u‖₊ ^ 2 = 1 := NNReal.eq (by simp [hu])
  have hv1 : ‖v‖₊ ^ 2 = 1 := NNReal.eq (by simp [hv])
  rw [hu1, hv1] at hmap_uv
  have hfin2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ))
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 1)
  have htoLp : MeasurePreserving (WithLp.toLp 2)
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    measurePreserving_toLp_pi_gaussianReal (Fin 2)
  have hmp_prod : MeasurePreserving
      (fun p : ℝ × ℝ => WithLp.toLp 2 ![p.1, p.2])
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
    have hinv : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
        ((gaussianReal 0 1).prod (gaussianReal 0 1))
        (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) := hfin2.symm
    have heq : (fun p : ℝ × ℝ => WithLp.toLp 2 ![p.1, p.2]) =
        WithLp.toLp 2 ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm := by
      funext p
      ext i
      fin_cases i <;> rfl
    rw [heq]
    exact htoLp.comp hinv
  refine ⟨by fun_prop, ?_⟩
  have hcomp : (fun p : ℝ × ℝ =>
        (Real.sin θ * p.1 + Real.cos θ * p.2, Real.cos θ * p.1 - Real.sin θ * p.2)) =
      (fun x : EuclideanSpace ℝ (Fin 2) => (⟪u, x⟫, ⟪v, x⟫)) ∘
        (fun p : ℝ × ℝ => WithLp.toLp 2 ![p.1, p.2]) := by
    funext p
    simp only [Function.comp_apply, u, v, EuclideanSpace.inner_toLp_toLp, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      star_trivial]
    ext <;> ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmp_prod.map_eq, hmap_uv]

/-- Coordinatewise 2D rotation preserves `(stdGaussPi ι).prod (stdGaussPi ι)`. -/
private theorem measurePreserving_rotPi {ι : Type*} [Fintype ι] (θ : ℝ) :
    MeasurePreserving
      (fun q : (ι → ℝ) × (ι → ℝ) =>
        (fun i => Real.sin θ * q.1 i + Real.cos θ * q.2 i,
         fun i => Real.cos θ * q.1 i - Real.sin θ * q.2 i))
      ((stdGaussPi ι).prod (stdGaussPi ι))
      ((stdGaussPi ι).prod (stdGaussPi ι)) := by
  let rot2 : ℝ × ℝ → ℝ × ℝ := fun p =>
    (Real.sin θ * p.1 + Real.cos θ * p.2, Real.cos θ * p.1 - Real.sin θ * p.2)
  have h1 := Measure.pi_map_pi
    (μ := fun _ : ι => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (f := fun _ => rot2) fun _ => (by fun_prop : Measurable rot2).aemeasurable
  have hrot_pi : MeasurePreserving (fun (g : ι → ℝ × ℝ) (i : ι) => rot2 (g i))
      (Measure.pi fun _ : ι => (gaussianReal 0 1).prod (gaussianReal 0 1))
      (Measure.pi fun _ : ι => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [h1]
    congr 1
    funext _
    exact (measurePreserving_rot2d θ).map_eq
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι
    (fun _ : ι => gaussianReal 0 1) (fun _ : ι => gaussianReal 0 1)
  have hcomp : (fun q : (ι → ℝ) × (ι → ℝ) =>
        (fun i => Real.sin θ * q.1 i + Real.cos θ * q.2 i,
         fun i => Real.cos θ * q.1 i - Real.sin θ * q.2 i)) =
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι) ∘
        (fun (g : ι → ℝ × ℝ) (i : ι) => rot2 (g i)) ∘
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι).symm := by
    funext q
    ext i <;> rfl
  rw [hcomp]
  exact he.comp (hrot_pi.comp he.symm)

/-! ### Exponential integrability of Euclidean-Lipschitz functions under `stdGaussPi` -/

private theorem integrable_exp_abs_gaussianReal (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 1) := by
  have h1 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c
  have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-c)
  refine (h1.add h2).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  dsimp only [Pi.add_apply]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith [Real.exp_pos (-c * x)]
  · rw [abs_of_neg hx, mul_neg, ← neg_mul]
    linarith [Real.exp_pos (c * x)]

private theorem continuous_of_euclidNorm_lipschitz {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * euclidNorm (x - y)) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hnorm_cont : Continuous fun y : ι → ℝ => euclidNorm (y - x) := by
    unfold euclidNorm
    exact (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp (continuous_id.sub continuous_const)
      |>.norm
  have h0 : euclidNorm (x - x) = 0 := by simp [euclidNorm]
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hnorm_cont.continuousAt (ε / (L + 1))
    (by positivity)
  refine ⟨δ, hδpos, fun y hy => ?_⟩
  have hny : euclidNorm (y - x) < ε / (L + 1) := by
    have := hδ hy
    rwa [h0, Real.dist_eq, sub_zero, abs_of_nonneg (euclidNorm_nonneg _)] at this
  rw [Real.dist_eq]
  calc |f y - f x|
      ≤ L * euclidNorm (y - x) := hf y x
    _ ≤ (L + 1) * euclidNorm (y - x) :=
        mul_le_mul_of_nonneg_right (by linarith) (euclidNorm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hny (by linarith)
    _ = ε := by field_simp [(by linarith : L + 1 ≠ 0)]

private theorem integrable_exp_lipschitz {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * euclidNorm (x - y)) (s : ℝ) :
    Integrable (fun x => Real.exp (s * f x)) (stdGaussPi ι) := by
  have hcont : Continuous f := continuous_of_euclidNorm_lipschitz hL hf
  let c : ℝ := |s| * L
  have hprod : Integrable (fun x : ι → ℝ => ∏ i : ι, Real.exp (c * |x i|)) (stdGaussPi ι) :=
    Integrable.fintype_prod (f := fun (_ : ι) (t : ℝ) => Real.exp (c * |t|))
      fun _ => integrable_exp_abs_gaussianReal c
  refine (hprod.const_mul (Real.exp (|s| * |f 0|))).mono'
    (Real.continuous_exp.comp (continuous_const.mul hcont)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hfx : |f x| ≤ |f 0| + L * euclidNorm x := by
    have h1 := hf x 0
    rw [sub_zero] at h1
    have h2 : |f x| - |f 0| ≤ |f x - f 0| := abs_sub_abs_le_abs_sub (f x) (f 0)
    linarith
  have h1 : s * f x ≤ |s| * |f x| := by
    calc s * f x ≤ |s * f x| := le_abs_self _
      _ = |s| * |f x| := abs_mul s (f x)
  have h2 : |s| * (L * euclidNorm x) ≤ ∑ i : ι, c * |x i| := by
    rw [← Finset.mul_sum]
    calc |s| * (L * euclidNorm x)
        = c * euclidNorm x := by dsimp only [c]; ring
      _ ≤ c * ∑ i : ι, |x i| := mul_le_mul_of_nonneg_left (euclidNorm_le_sum_abs x) (by positivity)
  nlinarith [abs_nonneg s]

private theorem integrable_lipschitz {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * euclidNorm (x - y)) :
    Integrable f (stdGaussPi ι) := by
  have h1 := integrable_exp_lipschitz hL hf 1
  have h2 := integrable_exp_lipschitz hL hf (-1)
  have hcont : Continuous f := continuous_of_euclidNorm_lipschitz hL hf
  refine (h1.add h2).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  have hpos : f x ≤ Real.exp (1 * f x) := by
    rw [one_mul]; linarith [Real.add_one_le_exp (f x)]
  have hneg : -f x ≤ Real.exp ((-1) * f x) := by
    rw [neg_one_mul]; linarith [Real.add_one_le_exp (-f x)]
  exact abs_le.mpr ⟨by linarith [Real.exp_pos (1 * f x)], by linarith [Real.exp_pos ((-1) * f x)]⟩

/-! ### Pisier's MGF bound for smooth Lipschitz functions -/

private theorem fderiv_bound_of_lipschitz {ι : Type*} [Fintype ι] {g : (ι → ℝ) → ℝ} {L : ℝ}
    (hg : ContDiff ℝ ∞ g) (hlip : ∀ x y, |g x - g y| ≤ L * euclidNorm (x - y))
    (x v : ι → ℝ) : |fderiv ℝ g x v| ≤ L * euclidNorm v := by
  have hdiff : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by
    simpa using (hg.differentiable (by simp) x).hasFDerivAt
  have hline : HasDerivAt (fun h : ℝ => x + h • v) v 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    simpa only [one_smul, id_eq] using h1
  have hcomp : HasDerivAt (fun h : ℝ => g (x + h • v)) (fderiv ℝ g x v) 0 :=
    hdiff.comp_hasDerivAt 0 hline
  have htend : Filter.Tendsto (fun h : ℝ => (g (x + h • v) - g x) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ g x v)) := by
    refine hcomp.tendsto_slope_zero_right.congr fun h => ?_
    simp [div_eq_inv_mul]
  have hbound : ∀ h ∈ Set.Ioi (0 : ℝ), |(g (x + h • v) - g x) / h| ≤ L * euclidNorm v := by
    intro h hh
    have hh0 : 0 < h := hh
    rw [abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
    have hsub : x + h • v - x = h • v := by ext i; simp
    have hnorm : euclidNorm (h • v) = h * euclidNorm v := by
      unfold euclidNorm
      have : WithLp.toLp 2 (h • v) = h • WithLp.toLp 2 v := rfl
      rw [this, norm_smul, Real.norm_of_nonneg hh0.le]
    calc |g (x + h • v) - g x|
        ≤ L * euclidNorm (x + h • v - x) := hlip _ _
      _ = L * (h * euclidNorm v) := by rw [hsub, hnorm]
      _ = L * euclidNorm v * h := by ring
  exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp htend)
    (eventually_nhdsWithin_of_forall hbound)

private theorem pisier_mgf_smooth {ι : Type*} [Fintype ι]
    {g : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L) (hg : ContDiff ℝ ∞ g)
    (hlip : ∀ x y, |g x - g y| ≤ L * euclidNorm (x - y)) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * (g x - ∫ y, g y ∂stdGaussPi ι))) ∂stdGaussPi ι ≤
      ENNReal.ofReal (Real.exp (π ^ 2 * L ^ 2 * t ^ 2 / 8)) := by
  classical
  set γ := stdGaussPi ι
  have hg_int : Integrable g γ := integrable_lipschitz hL hlip
  -- Step 1: Jensen in `y` gives `exp(t (g x - E g)) ≤ ∫ y, exp(t (g x - g y)) dγ`.
  have hjensen_y : ∀ x : ι → ℝ,
      Real.exp (t * (g x - ∫ y, g y ∂γ)) ≤ ∫ y, Real.exp (t * (g x - g y)) ∂γ := fun x => by
    have hsub_int : Integrable (fun y => t * (g x - g y)) γ :=
      ((integrable_const (g x)).sub hg_int).const_mul t
    have hexp_int : Integrable (fun y => Real.exp (t * (g x - g y))) γ := by
      have heq : (fun y => Real.exp (t * (g x - g y))) =
          fun y => Real.exp (t * g x) * Real.exp ((-t) * g y) := by
        funext y; rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      exact (integrable_exp_lipschitz hL hlip (-t)).const_mul _
    have hmean : ∫ y, t * (g x - g y) ∂γ = t * (g x - ∫ y, g y ∂γ) := by
      rw [integral_const_mul, integral_sub (integrable_const (g x)) hg_int, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    rw [← hmean]
    exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hsub_int hexp_int
  -- Step 2: Uniform probability measure `μ_θ` on `(0, π / 2]`.
  let μ_θ : Measure ℝ := ENNReal.ofReal (2 / π) • volume.restrict (Set.Ioc 0 (π / 2))
  have hμ_θ_univ : μ_θ Set.univ = 1 := by
    simp only [μ_θ, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / π)]
    have h1 : 2 / π * (π / 2) = 1 := by field_simp [Real.pi_pos.ne']
    rw [h1, ENNReal.ofReal_one]
  have : IsProbabilityMeasure μ_θ := ⟨hμ_θ_univ⟩
  -- Step 3: FTC + Jensen in `θ` for fixed `(x, y)`.
  have hftc_jensen : ∀ x y : ι → ℝ,
      Real.exp (t * (g x - g y)) ≤
        ∫ θ, Real.exp (t * (π / 2) *
          fderiv ℝ g (Real.sin θ • x + Real.cos θ • y) (Real.cos θ • x - Real.sin θ • y)) ∂μ_θ := by
    intro x y
    let γxy : ℝ → (ι → ℝ) := fun θ => Real.sin θ • x + Real.cos θ • y
    let γxy' : ℝ → (ι → ℝ) := fun θ => Real.cos θ • x - Real.sin θ • y
    have hderiv : ∀ θ : ℝ, HasDerivAt (fun s => g (γxy s)) (fderiv ℝ g (γxy θ) (γxy' θ)) θ := by
      intro θ
      have h1 : HasDerivAt γxy (γxy' θ) θ := by
        have ha := ((Real.hasDerivAt_sin θ).smul_const x).add
          ((Real.hasDerivAt_cos θ).smul_const y)
        convert ha using 1
        ext i; simp [γxy']; ring
      exact (hg.differentiable (by simp) (γxy θ)).hasFDerivAt.comp_hasDerivAt θ h1
    have hcont_d : Continuous fun θ : ℝ => fderiv ℝ g (γxy θ) (γxy' θ) := by
      have hc1 : Continuous γxy :=
        (Real.continuous_sin.smul continuous_const).add (Real.continuous_cos.smul continuous_const)
      have hc2 : Continuous γxy' :=
        (Real.continuous_cos.smul continuous_const).sub (Real.continuous_sin.smul continuous_const)
      have hcf : Continuous fun θ => fderiv ℝ g (γxy θ) :=
        (hg.continuous_fderiv (by simp)).comp hc1
      exact hcf.clm_apply hc2
    have hftc : g x - g y = ∫ θ in (0 : ℝ)..(π / 2), fderiv ℝ g (γxy θ) (γxy' θ) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ _ => hderiv θ) (hcont_d.intervalIntegrable 0 (π / 2))
      have h0 : γxy 0 = y := by ext i; simp [γxy]
      have hpi : γxy (π / 2) = x := by ext i; simp [γxy]
      rw [h0, hpi] at h
      exact h.symm
    have hμ_eq : ∫ θ, (t * (π / 2) * fderiv ℝ g (γxy θ) (γxy' θ)) ∂μ_θ = t * (g x - g y) := by
      rw [hftc, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
      simp only [μ_θ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 / π),
        smul_eq_mul, integral_const_mul]
      field_simp [Real.pi_pos.ne']
    have hint1 : Integrable (fun θ => t * (π / 2) * fderiv ℝ g (γxy θ) (γxy' θ)) μ_θ := by
      have hc : Continuous fun θ => t * (π / 2) * fderiv ℝ g (γxy θ) (γxy' θ) :=
        continuous_const.mul hcont_d
      exact (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).smul_measure
        ENNReal.ofReal_ne_top
    have hint2 : Integrable
        (fun θ => Real.exp (t * (π / 2) * fderiv ℝ g (γxy θ) (γxy' θ))) μ_θ := by
      have hc : Continuous fun θ => Real.exp (t * (π / 2) * fderiv ℝ g (γxy θ) (γxy' θ)) :=
        Real.continuous_exp.comp (continuous_const.mul hcont_d)
      exact (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).smul_measure
        ENNReal.ofReal_ne_top
    rw [← hμ_eq]
    exact convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hint1 hint2
  -- Step 4: Tonelli in `lintegral` + rotational invariance + 1D Gaussian MGF.
  let F : ((ι → ℝ) × (ι → ℝ)) × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (t * (π / 2) *
      fderiv ℝ g (Real.sin p.2 • p.1.1 + Real.cos p.2 • p.1.2)
        (Real.cos p.2 • p.1.1 - Real.sin p.2 • p.1.2)))
  have hF_meas : Measurable F := by
    have hc1 : Continuous fun p : ((ι → ℝ) × (ι → ℝ)) × ℝ =>
        Real.sin p.2 • p.1.1 + Real.cos p.2 • p.1.2 :=
      ((Real.continuous_sin.comp continuous_snd).smul (continuous_fst.comp continuous_fst)).add
        ((Real.continuous_cos.comp continuous_snd).smul (continuous_snd.comp continuous_fst))
    have hc2 : Continuous fun p : ((ι → ℝ) × (ι → ℝ)) × ℝ =>
        Real.cos p.2 • p.1.1 - Real.sin p.2 • p.1.2 :=
      ((Real.continuous_cos.comp continuous_snd).smul (continuous_fst.comp continuous_fst)).sub
        ((Real.continuous_sin.comp continuous_snd).smul (continuous_snd.comp continuous_fst))
    have hcf : Continuous fun p : ((ι → ℝ) × (ι → ℝ)) × ℝ =>
        fderiv ℝ g (Real.sin p.2 • p.1.1 + Real.cos p.2 • p.1.2) :=
      (hg.continuous_fderiv (by simp)).comp hc1
    exact ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.comp (continuous_const.mul (hcf.clm_apply hc2))).measurable
  have hinner_bound : ∀ x : ι → ℝ,
      ∫⁻ y, ENNReal.ofReal (Real.exp (t * (π / 2) * fderiv ℝ g x y)) ∂γ ≤
        ENNReal.ofReal (Real.exp (π ^ 2 * L ^ 2 * t ^ 2 / 8)) := by
    intro x
    let a : ι → ℝ := fun i => fderiv ℝ g x (Pi.single i 1)
    have hlin : ∀ y : ι → ℝ, fderiv ℝ g x y = a ⬝ᵥ y := fun y => by
      have hy : y = ∑ i : ι, y i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, a]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have ha_norm : euclidNorm a ≤ L := by
      have hsq : euclidNorm a ^ 2 = fderiv ℝ g x a := by
        rw [hlin a, dotProduct, euclidNorm_sq]
        refine Finset.sum_congr rfl fun i _ => sq (a i)
      have hbd := fderiv_bound_of_lipschitz hg hlip x a
      have hle : euclidNorm a ^ 2 ≤ L * euclidNorm a := by
        rw [hsq]; exact (le_abs_self _).trans hbd
      rcases eq_or_lt_of_le (euclidNorm_nonneg a) with h0 | hpos
      · linarith
      · nlinarith
    have hdot_int : Integrable (fun y => Real.exp ((t * (π / 2)) * (a ⬝ᵥ y))) γ := by
      refine integrable_exp_lipschitz hL (fun u v => ?_) (t * (π / 2))
      rw [← hlin u, ← hlin v, ← map_sub]
      exact fderiv_bound_of_lipschitz hg hlip x (u - v)
    have hdot_eval : ∫ y, Real.exp ((t * (π / 2)) * (a ⬝ᵥ y)) ∂γ =
        Real.exp (euclidNorm a ^ 2 * (t * (π / 2)) ^ 2 / 2) := by
      have hmap := pi_gaussianReal_map_dotProduct a
      have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := ‖WithLp.toLp 2 a‖₊ ^ 2))
        (t * (π / 2))
      simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_pow, coe_nnNorm] at hmgf
      rw [← hmap, integral_map (by fun_prop) (by fun_prop)] at hmgf
      exact hmgf
    have hfn_eq : (fun y => ENNReal.ofReal (Real.exp (t * (π / 2) * fderiv ℝ g x y))) =
        fun y => ENNReal.ofReal (Real.exp ((t * (π / 2)) * (a ⬝ᵥ y))) := by
      funext y; rw [hlin y]
    rw [hfn_eq, ← ofReal_integral_eq_lintegral_ofReal hdot_int
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), hdot_eval]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hsq_le : euclidNorm a ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (euclidNorm_nonneg a) ha_norm 2
    have hnonneg : 0 ≤ (t * (π / 2)) ^ 2 / 2 := by positivity
    calc euclidNorm a ^ 2 * (t * (π / 2)) ^ 2 / 2
        = euclidNorm a ^ 2 * ((t * (π / 2)) ^ 2 / 2) := by ring
      _ ≤ L ^ 2 * ((t * (π / 2)) ^ 2 / 2) := mul_le_mul_of_nonneg_right hsq_le hnonneg
      _ = π ^ 2 * L ^ 2 * t ^ 2 / 8 := by ring
  have hrot_slice : ∀ θ : ℝ,
      ∫⁻ q, F (q, θ) ∂(γ.prod γ) ≤ ENNReal.ofReal (Real.exp (π ^ 2 * L ^ 2 * t ^ 2 / 8)) := by
    intro θ
    have hmp := measurePreserving_rotPi (ι := ι) θ
    have hmeas_g : Measurable fun q : (ι → ℝ) × (ι → ℝ) =>
        ENNReal.ofReal (Real.exp (t * (π / 2) * fderiv ℝ g q.1 q.2)) := by
      have hcf : Continuous fun q : (ι → ℝ) × (ι → ℝ) => fderiv ℝ g q.1 :=
        (hg.continuous_fderiv (by simp)).comp continuous_fst
      exact ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.comp (continuous_const.mul (hcf.clm_apply continuous_snd))).measurable
    have hcomp_int : ∫⁻ q, F (q, θ) ∂(γ.prod γ) =
        ∫⁻ q, ENNReal.ofReal (Real.exp (t * (π / 2) * fderiv ℝ g q.1 q.2)) ∂(γ.prod γ) :=
      hmp.lintegral_comp hmeas_g
    rw [hcomp_int, lintegral_prod _ hmeas_g.aemeasurable]
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (t * (π / 2) * fderiv ℝ g x y)) ∂γ ∂γ
        ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (π ^ 2 * L ^ 2 * t ^ 2 / 8)) ∂γ :=
          lintegral_mono hinner_bound
      _ = ENNReal.ofReal (Real.exp (π ^ 2 * L ^ 2 * t ^ 2 / 8)) := by simp
  have hpt : ∀ x : ι → ℝ,
      ENNReal.ofReal (Real.exp (t * (g x - ∫ y, g y ∂γ))) ≤
        ∫⁻ y, ∫⁻ θ, F ((x, y), θ) ∂μ_θ ∂γ := fun x => by
    have hexp_int : Integrable (fun y => Real.exp (t * (g x - g y))) γ := by
      have heq : (fun y => Real.exp (t * (g x - g y))) =
          fun y => Real.exp (t * g x) * Real.exp ((-t) * g y) := by
        funext y; rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      exact (integrable_exp_lipschitz hL hlip (-t)).const_mul _
    calc ENNReal.ofReal (Real.exp (t * (g x - ∫ y, g y ∂γ)))
        ≤ ENNReal.ofReal (∫ y, Real.exp (t * (g x - g y)) ∂γ) :=
          ENNReal.ofReal_le_ofReal (hjensen_y x)
      _ = ∫⁻ y, ENNReal.ofReal (Real.exp (t * (g x - g y))) ∂γ :=
          ofReal_integral_eq_lintegral_ofReal hexp_int
            (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      _ ≤ ∫⁻ y, ∫⁻ θ, F ((x, y), θ) ∂μ_θ ∂γ := by
          refine lintegral_mono fun y => ?_
          have hcont_θ : Continuous fun θ : ℝ =>
              Real.exp (t * (π / 2) *
                fderiv ℝ g (Real.sin θ • x + Real.cos θ • y)
                  (Real.cos θ • x - Real.sin θ • y)) := by
            have hc1 : Continuous fun θ : ℝ => Real.sin θ • x + Real.cos θ • y :=
              (Real.continuous_sin.smul continuous_const).add
                (Real.continuous_cos.smul continuous_const)
            have hc2 : Continuous fun θ : ℝ => Real.cos θ • x - Real.sin θ • y :=
              (Real.continuous_cos.smul continuous_const).sub
                (Real.continuous_sin.smul continuous_const)
            exact Real.continuous_exp.comp
              (continuous_const.mul (((hg.continuous_fderiv (by simp)).comp hc1).clm_apply hc2))
          have hint_θ : Integrable (fun θ : ℝ =>
              Real.exp (t * (π / 2) *
                fderiv ℝ g (Real.sin θ • x + Real.cos θ • y)
                  (Real.cos θ • x - Real.sin θ • y))) μ_θ :=
            (hcont_θ.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).smul_measure
              ENNReal.ofReal_ne_top
          exact (ENNReal.ofReal_le_ofReal (hftc_jensen x y)).trans_eq
            (ofReal_integral_eq_lintegral_ofReal hint_θ
              (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le))
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (t * (g x - ∫ y, g y ∂γ))) ∂γ
      ≤ ∫⁻ x, ∫⁻ y, ∫⁻ θ, F ((x, y), θ) ∂μ_θ ∂γ ∂γ := lintegral_mono hpt
    _ = ∫⁻ q, ∫⁻ θ, F (q, θ) ∂μ_θ ∂(γ.prod γ) :=
        (lintegral_prod (fun q => ∫⁻ θ, F (q, θ) ∂μ_θ)
          (hF_meas.lintegral_prod_right').aemeasurable).symm
    _ = ∫⁻ θ, ∫⁻ q, F (q, θ) ∂(γ.prod γ) ∂μ_θ :=
        lintegral_lintegral_swap hF_meas.aemeasurable
    _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (π ^ 2 * L ^ 2 * t ^ 2 / 8)) ∂μ_θ :=
        lintegral_mono hrot_slice
    _ = ENNReal.ofReal (Real.exp (π ^ 2 * L ^ 2 * t ^ 2 / 8)) := by simp

/-! ### General Gaussian Lipschitz concentration via `gaussianNoiseOp` + Fatou -/

/-- **Pisier's Gaussian Lipschitz concentration inequality**: for any function `f : (ι → ℝ) → ℝ`
that is `L`-Lipschitz (`L > 0`) with respect to the Euclidean norm `euclidNorm` and any `r ≥ 0`,
`Pr[|f(X) - 𝔼[f(X)]| ≥ r] ≤ 2 * exp (-2 * r^2 / (π^2 * L^2))`. -/
theorem gaussian_lipschitz_concentration {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ∀ x y, |f x - f y| ≤ L * euclidNorm (x - y)) {r : ℝ} (hr : 0 ≤ r) :
    (stdGaussPi ι).real {x | r ≤ |f x - ∫ y, f y ∂stdGaussPi ι|} ≤
      2 * Real.exp (-2 * r ^ 2 / (π ^ 2 * L ^ 2)) := by
  set γ := stdGaussPi ι
  have hf_int : Integrable f γ := integrable_lipschitz hL.le hf
  -- Prove the MGF bound for arbitrary `t : ℝ` via `U_{ρ_k} f` smoothing and Fatou's lemma.
  have hmgf_f : ∀ t : ℝ,
      ∫⁻ x, ENNReal.ofReal (Real.exp (t * (f x - ∫ y, f y ∂γ))) ∂γ ≤
        ENNReal.ofReal (Real.exp (π ^ 2 * L ^ 2 * t ^ 2 / 8)) := fun t => by
    let ρ : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have hρ_pos : ∀ k, 0 < ρ k := fun k => by
      dsimp only [ρ]
      have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hk
      linarith
    have hρ_lt : ∀ k, ρ k < 1 := fun k => by
      dsimp only [ρ]
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    have hρ_abs : ∀ k, |ρ k| < 1 := fun k => abs_lt.mpr ⟨by linarith [hρ_pos k], hρ_lt k⟩
    let g : ℕ → (ι → ℝ) → ℝ := fun k => gaussianNoiseOp (ρ k) f
    have hg_smooth : ∀ k, ContDiff ℝ ∞ (g k) := fun k =>
      contDiff_gaussianNoiseOp (hρ_abs k) hf_int
    have hnoisy_int : ∀ (k : ℕ) (x : ι → ℝ),
        Integrable (fun w => f (fun i => ρ k * x i + √(1 - ρ k ^ 2) * w i)) γ := fun k x => by
      refine integrable_lipschitz hL.le fun w₁ w₂ => ?_
      have hdiff : (fun i => ρ k * x i + √(1 - ρ k ^ 2) * w₁ i) -
          (fun i => ρ k * x i + √(1 - ρ k ^ 2) * w₂ i) = √(1 - ρ k ^ 2) • (w₁ - w₂) := by
        ext i; simp [mul_sub]
      have hsc : euclidNorm (√(1 - ρ k ^ 2) • (w₁ - w₂)) =
          √(1 - ρ k ^ 2) * euclidNorm (w₁ - w₂) := by
        unfold euclidNorm
        have : WithLp.toLp 2 (√(1 - ρ k ^ 2) • (w₁ - w₂)) =
            √(1 - ρ k ^ 2) • WithLp.toLp 2 (w₁ - w₂) := rfl
        rw [this, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hsq1 : √(1 - ρ k ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_one]; nlinarith [sq_nonneg (ρ k)]
      calc _ ≤ L * euclidNorm (√(1 - ρ k ^ 2) • (w₁ - w₂)) := by rw [← hdiff]; exact hf _ _
        _ = L * (√(1 - ρ k ^ 2) * euclidNorm (w₁ - w₂)) := by rw [hsc]
        _ ≤ L * (1 * euclidNorm (w₁ - w₂)) := by
            have := euclidNorm_nonneg (w₁ - w₂); gcongr
        _ = L * euclidNorm (w₁ - w₂) := by ring
    have hg_lip : ∀ k x y, |g k x - g k y| ≤ L * euclidNorm (x - y) := fun k x y => by
      have hsub_int := hnoisy_int k x
      have hsub_int_y := hnoisy_int k y
      have hdiff_xy : ∀ w : ι → ℝ,
          |f (fun i => ρ k * x i + √(1 - ρ k ^ 2) * w i) -
            f (fun i => ρ k * y i + √(1 - ρ k ^ 2) * w i)| ≤ L * euclidNorm (x - y) := fun w => by
        have hsub : (fun i => ρ k * x i + √(1 - ρ k ^ 2) * w i) -
            (fun i => ρ k * y i + √(1 - ρ k ^ 2) * w i) = ρ k • (x - y) := by
          ext i; simp [mul_sub]
        have hsc : euclidNorm (ρ k • (x - y)) = ρ k * euclidNorm (x - y) := by
          unfold euclidNorm
          have : WithLp.toLp 2 (ρ k • (x - y)) = ρ k • WithLp.toLp 2 (x - y) := rfl
          rw [this, norm_smul, Real.norm_of_nonneg (hρ_pos k).le]
        calc _ ≤ L * euclidNorm (ρ k • (x - y)) := by rw [← hsub]; exact hf _ _
          _ = L * (ρ k * euclidNorm (x - y)) := by rw [hsc]
          _ ≤ L * (1 * euclidNorm (x - y)) := by
              have := (hρ_lt k).le; have := euclidNorm_nonneg (x - y); gcongr
          _ = L * euclidNorm (x - y) := by ring
      calc |g k x - g k y|
          = |∫ w, (f (fun i => ρ k * x i + √(1 - ρ k ^ 2) * w i) -
              f (fun i => ρ k * y i + √(1 - ρ k ^ 2) * w i)) ∂γ| := by
            dsimp only [g, gaussianNoiseOp]
            rw [← integral_sub hsub_int hsub_int_y]
        _ ≤ ∫ w, |f (fun i => ρ k * x i + √(1 - ρ k ^ 2) * w i) -
              f (fun i => ρ k * y i + √(1 - ρ k ^ 2) * w i)| ∂γ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _, (L * euclidNorm (x - y)) ∂γ :=
            integral_mono (hsub_int.sub hsub_int_y).abs (integrable_const _) hdiff_xy
        _ = L * euclidNorm (x - y) := by simp
    have hg_mean : ∀ k, ∫ y, g k y ∂γ = ∫ y, f y ∂γ := fun k =>
      integral_gaussianNoiseOp (hρ_abs k).le hf_int
    have hnorm_int : Integrable euclidNorm γ :=
      integrable_lipschitz zero_le_one (fun x y => by
        rw [one_mul]
        exact abs_norm_sub_norm_le (WithLp.toLp 2 x) (WithLp.toLp 2 y))
    have hg_tend : ∀ x : ι → ℝ,
        Filter.Tendsto (fun k => g k x) Filter.atTop (nhds (f x)) := fun x => by
      have hρ_tend : Filter.Tendsto ρ Filter.atTop (nhds 1) := by
        have hinv : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (Filter.tendsto_add_atTop_nat 1)
          refine h.congr fun k => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        simpa [ρ] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      have herr_tend : Filter.Tendsto
          (fun k => L * ((1 - ρ k) * euclidNorm x + √(1 - ρ k ^ 2) * ∫ w, euclidNorm w ∂γ))
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun k => 1 - ρ k) Filter.atTop (nhds 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hρ_tend
        have h2 : Filter.Tendsto (fun k => √(1 - ρ k ^ 2)) Filter.atTop (nhds 0) := by
          have hs : Filter.Tendsto (fun k => 1 - ρ k ^ 2) Filter.atTop (nhds 0) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hρ_tend.pow 2)
          have hcomp := (Real.continuous_sqrt.tendsto 0).comp hs
          simpa only [Function.comp_def, Real.sqrt_zero] using hcomp
        simpa using (tendsto_const_nhds.mul
          ((h1.mul tendsto_const_nhds).add (h2.mul tendsto_const_nhds)))
      refine tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) ?_ herr_tend)
      intro k
      rw [Real.norm_eq_abs]
      have hfx_int := hnoisy_int k x
      have hpt_bd : ∀ w : ι → ℝ,
          |f (fun i => ρ k * x i + √(1 - ρ k ^ 2) * w i) - f x| ≤
            L * ((1 - ρ k) * euclidNorm x + √(1 - ρ k ^ 2) * euclidNorm w) := fun w => by
        have hsub : (fun i => ρ k * x i + √(1 - ρ k ^ 2) * w i) - x =
            (-(1 - ρ k)) • x + √(1 - ρ k ^ 2) • w := by
          ext i; simp; ring
        have htri : euclidNorm ((-(1 - ρ k)) • x + √(1 - ρ k ^ 2) • w) ≤
            (1 - ρ k) * euclidNorm x + √(1 - ρ k ^ 2) * euclidNorm w := by
          unfold euclidNorm
          have hsplit : WithLp.toLp 2 ((-(1 - ρ k)) • x + √(1 - ρ k ^ 2) • w) =
              (-(1 - ρ k)) • WithLp.toLp 2 x + √(1 - ρ k ^ 2) • WithLp.toLp 2 w := rfl
          rw [hsplit]
          calc ‖(-(1 - ρ k)) • WithLp.toLp 2 x + √(1 - ρ k ^ 2) • WithLp.toLp 2 w‖
              ≤ ‖(-(1 - ρ k)) • WithLp.toLp 2 x‖ + ‖√(1 - ρ k ^ 2) • WithLp.toLp 2 w‖ :=
                norm_add_le _ _
            _ = (1 - ρ k) * ‖WithLp.toLp 2 x‖ + √(1 - ρ k ^ 2) * ‖WithLp.toLp 2 w‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg,
                  abs_of_nonneg (sub_nonneg.mpr (hρ_lt k).le),
                  Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        calc |f (fun i => ρ k * x i + √(1 - ρ k ^ 2) * w i) - f x|
            ≤ L * euclidNorm ((fun i => ρ k * x i + √(1 - ρ k ^ 2) * w i) - x) := hf _ _
          _ ≤ L * ((1 - ρ k) * euclidNorm x + √(1 - ρ k ^ 2) * euclidNorm w) := by
              rw [hsub]; exact mul_le_mul_of_nonneg_left htri hL.le
      calc |g k x - f x|
          = |∫ w, (f (fun i => ρ k * x i + √(1 - ρ k ^ 2) * w i) - f x) ∂γ| := by
            rw [integral_sub hfx_int (integrable_const (f x)), integral_const, probReal_univ,
              smul_eq_mul, one_mul]; rfl
        _ ≤ ∫ w, |f (fun i => ρ k * x i + √(1 - ρ k ^ 2) * w i) - f x| ∂γ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ w, L * ((1 - ρ k) * euclidNorm x + √(1 - ρ k ^ 2) * euclidNorm w) ∂γ :=
            integral_mono (hfx_int.sub (integrable_const _)).abs
              (((integrable_const _).add (hnorm_int.const_mul _)).const_mul L) hpt_bd
        _ = L * ((1 - ρ k) * euclidNorm x + √(1 - ρ k ^ 2) * ∫ w, euclidNorm w ∂γ) := by
            rw [integral_const_mul, integral_add (integrable_const _) (hnorm_int.const_mul _),
              integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    -- Apply Fatou's lemma (`lintegral_liminf_le`).
    let φ : ℕ → (ι → ℝ) → ℝ≥0∞ := fun k x =>
      ENNReal.ofReal (Real.exp (t * (g k x - ∫ y, f y ∂γ)))
    have hφ_meas : ∀ k, Measurable (φ k) := fun k =>
      ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.comp
          (continuous_const.mul ((hg_smooth k).continuous.sub continuous_const))).measurable
    have hliminf_eq : ∀ x,
        Filter.liminf (fun k => φ k x) Filter.atTop =
          ENNReal.ofReal (Real.exp (t * (f x - ∫ y, f y ∂γ))) := fun x => by
      have ht : Filter.Tendsto (fun k => φ k x) Filter.atTop
          (nhds (ENNReal.ofReal (Real.exp (t * (f x - ∫ y, f y ∂γ))))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp
          ((Real.continuous_exp.tendsto _).comp
            (tendsto_const_nhds.mul ((hg_tend x).sub tendsto_const_nhds)))
      exact ht.liminf_eq
    have hfatou := lintegral_liminf_le (μ := γ) (u := Filter.atTop) hφ_meas
    simp_rw [hliminf_eq] at hfatou
    have hbound_k : ∀ k, ∫⁻ x, φ k x ∂γ ≤ ENNReal.ofReal (Real.exp (π ^ 2 * L ^ 2 * t ^ 2 / 8)) :=
      fun k => by
        have h := pisier_mgf_smooth hL.le (hg_smooth k) (hg_lip k) t
        rwa [hg_mean k] at h
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (t * (f x - ∫ y, f y ∂γ))) ∂γ
        ≤ Filter.liminf (fun k => ∫⁻ x, φ k x ∂γ) Filter.atTop := hfatou
      _ ≤ Filter.liminf (fun _ : ℕ => ENNReal.ofReal (Real.exp (π ^ 2 * L ^ 2 * t ^ 2 / 8)))
            Filter.atTop := Filter.liminf_le_liminf (Filter.Eventually.of_forall hbound_k)
      _ = ENNReal.ofReal (Real.exp (π ^ 2 * L ^ 2 * t ^ 2 / 8)) := Filter.liminf_const _
  -- Chernoff upper & lower tails with optimal `t = ± 4 * r / (π ^ 2 * L ^ 2)`.
  have htail : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      γ.real {x | r ≤ s * (f x - ∫ y, f y ∂γ)} ≤
        Real.exp (-2 * r ^ 2 / (π ^ 2 * L ^ 2)) := fun s hs => by
    let t : ℝ := 4 * r / (π ^ 2 * L ^ 2)
    have ht0 : 0 ≤ t := by positivity
    let A : Set (ι → ℝ) := {x | r ≤ s * (f x - ∫ y, f y ∂γ)}
    have hsub : A ⊆ {x | ENNReal.ofReal (Real.exp (t * r)) ≤
        ENNReal.ofReal (Real.exp ((t * s) * (f x - ∫ y, f y ∂γ)))} := fun x hx => by
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hx ht0
    have hmarkov : ENNReal.ofReal (Real.exp (t * r)) * γ A ≤
        ENNReal.ofReal (Real.exp (π ^ 2 * L ^ 2 * (t * s) ^ 2 / 8)) := by
      have hmeas_fn : AEMeasurable
          (fun x => ENNReal.ofReal (Real.exp ((t * s) * (f x - ∫ y, f y ∂γ)))) γ := by
        have hcont : Continuous f := continuous_of_euclidNorm_lipschitz hL.le hf
        exact (ENNReal.continuous_ofReal.comp
          (Real.continuous_exp.comp
            (continuous_const.mul (hcont.sub continuous_const)))).measurable.aemeasurable
      calc ENNReal.ofReal (Real.exp (t * r)) * γ A
          ≤ ENNReal.ofReal (Real.exp (t * r)) *
              γ {x | ENNReal.ofReal (Real.exp (t * r)) ≤
                ENNReal.ofReal (Real.exp ((t * s) * (f x - ∫ y, f y ∂γ)))} := by
            have := measure_mono (μ := γ) hsub; gcongr
        _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp ((t * s) * (f x - ∫ y, f y ∂γ))) ∂γ :=
            mul_meas_ge_le_lintegral₀ hmeas_fn _
        _ ≤ ENNReal.ofReal (Real.exp (π ^ 2 * L ^ 2 * (t * s) ^ 2 / 8)) := hmgf_f (t * s)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
    have hpos : 0 < Real.exp (t * r) := Real.exp_pos _
    rw [← le_div_iff₀' hpos, ← Real.exp_sub] at hreal
    refine hreal.trans_eq ?_
    congr 1
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hden : π ^ 2 * L ^ 2 ≠ 0 := by positivity
    dsimp only [t]
    rw [mul_pow, hs2, mul_one]
    field_simp [hden]
    ring
  have hsub : {x | r ≤ |f x - ∫ y, f y ∂γ|} ⊆
      {x | r ≤ 1 * (f x - ∫ y, f y ∂γ)} ∪ {x | r ≤ (-1) * (f x - ∫ y, f y ∂γ)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    rcases le_abs.mp hx with h | h
    · left; change r ≤ 1 * (f x - ∫ y, f y ∂γ); linarith
    · right; change r ≤ (-1) * (f x - ∫ y, f y ∂γ); linarith
  calc γ.real {x | r ≤ |f x - ∫ y, f y ∂γ|}
      ≤ γ.real ({x | r ≤ 1 * (f x - ∫ y, f y ∂γ)} ∪ {x | r ≤ (-1) * (f x - ∫ y, f y ∂γ)}) :=
        measureReal_mono hsub
    _ ≤ γ.real {x | r ≤ 1 * (f x - ∫ y, f y ∂γ)} + γ.real {x | r ≤ (-1) * (f x - ∫ y, f y ∂γ)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * r ^ 2 / (π ^ 2 * L ^ 2)) + Real.exp (-2 * r ^ 2 / (π ^ 2 * L ^ 2)) :=
        add_le_add (htail 1 (Or.inl rfl)) (htail (-1) (Or.inr rfl))
    _ = 2 * Real.exp (-2 * r ^ 2 / (π ^ 2 * L ^ 2)) := by ring

/-! ### Finite product of complex unit spheres concentration -/

/-- Product `ℓ²` distance on a finite family of qubit states `Ψ, Φ : (a : A) → Qubits (dim a)`. -/
noncomputable def prodSphereDist {A : Type*} [Fintype A] {dim : A → ℕ}
    (Ψ Φ : (a : A) → Qubits (dim a)) : ℝ :=
  Real.sqrt (∑ a : A, ‖Ψ a - Φ a‖ ^ 2)

theorem prodSphereDist_eq {A : Type*} [Fintype A] {dim : A → ℕ}
    (Ψ Φ : (a : A) → Qubits (dim a)) :
    prodSphereDist Ψ Φ = Real.sqrt (∑ a : A, ‖Ψ a - Φ a‖ ^ 2) := by
  rfl

theorem prodSphereDist_nonneg {A : Type*} [Fintype A] {dim : A → ℕ}
    (Ψ Φ : (a : A) → Qubits (dim a)) :
    0 ≤ prodSphereDist Ψ Φ :=
  Real.sqrt_nonneg _

theorem norm_sub_le_prodSphereDist {A : Type*} [Fintype A] {dim : A → ℕ}
    (Ψ Φ : (a : A) → Qubits (dim a)) (a : A) :
    ‖Ψ a - Φ a‖ ≤ prodSphereDist Ψ Φ := by
  rw [prodSphereDist_eq]
  have hsq : ‖Ψ a - Φ a‖ ^ 2 ≤ ∑ b : A, ‖Ψ b - Φ b‖ ^ 2 :=
    Finset.single_le_sum (f := fun b : A => ‖Ψ b - Φ b‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hsq)

/-- Normalization Lipschitz lemma on a Hilbert space: if `‖u‖ ≥ r > 0` and `‖v‖ ≥ r > 0`, then
`‖u / ‖u‖ - v / ‖v‖‖ ≤ 2 * ‖u - v‖ / r`. -/
private theorem norm_normalizeQubits_sub_le {n : ℕ} {u v : Qubits n} {r : ℝ} (hr : 0 < r)
    (hu : r ≤ ‖u‖) (hv : r ≤ ‖v‖) :
    ‖normalizeQubits n u - normalizeQubits n v‖ ≤ 2 * ‖u - v‖ / r := by
  have hu0 : ‖u‖ ≠ 0 := (lt_of_lt_of_le hr hu).ne'
  have hv0 : ‖v‖ ≠ 0 := (lt_of_lt_of_le hr hv).ne'
  rw [normalizeQubits_of_norm_ne_zero hu0, normalizeQubits_of_norm_ne_zero hv0]
  have hdecomp : (‖u‖⁻¹ : ℂ) • u - (‖v‖⁻¹ : ℂ) • v =
      (‖u‖⁻¹ : ℂ) • (u - v) + (((‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) : ℝ) : ℂ) • v := by
    have hcoef : (((‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) : ℝ) : ℂ) - (‖u‖⁻¹ : ℂ) = -(‖v‖⁻¹ : ℂ) := by
      push_cast
      have huC : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0
      have hvC : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0
      field_simp [huC, hvC]
      ring
    calc (‖u‖⁻¹ : ℂ) • u - (‖v‖⁻¹ : ℂ) • v
        = (‖u‖⁻¹ : ℂ) • u + (-(‖v‖⁻¹ : ℂ)) • v := by rw [neg_smul, sub_eq_add_neg]
      _ = (‖u‖⁻¹ : ℂ) • u + ((((‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) : ℝ) : ℂ) - (‖u‖⁻¹ : ℂ)) • v := by
          rw [hcoef]
      _ = (‖u‖⁻¹ : ℂ) • (u - v) + (((‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) : ℝ) : ℂ) • v := by
          rw [smul_sub, sub_smul]; abel
  rw [hdecomp]
  calc ‖(‖u‖⁻¹ : ℂ) • (u - v) + (((‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) : ℝ) : ℂ) • v‖
      ≤ ‖(‖u‖⁻¹ : ℂ) • (u - v)‖ + ‖(((‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) : ℝ) : ℂ) • v‖ :=
        norm_add_le _ _
    _ = ‖u‖⁻¹ * ‖u - v‖ + |‖v‖ - ‖u‖| / (‖u‖ * ‖v‖) * ‖v‖ := by
        rw [norm_smul, norm_smul, norm_inv, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg u), Real.norm_eq_abs, abs_div,
          abs_of_pos (mul_pos (lt_of_lt_of_le hr hu) (lt_of_lt_of_le hr hv))]
    _ = ‖u‖⁻¹ * ‖u - v‖ + |‖u‖ - ‖v‖| / ‖u‖ := by
        rw [abs_sub_comm ‖v‖ ‖u‖]
        congr 1
        field_simp [hu0, hv0]
    _ ≤ ‖u‖⁻¹ * ‖u - v‖ + ‖u - v‖ / ‖u‖ := by
        gcongr
        exact abs_norm_sub_norm_le u v
    _ = 2 * ‖u - v‖ / ‖u‖ := by ring
    _ ≤ 2 * ‖u - v‖ / r := by
        exact div_le_div_of_nonneg_left (by positivity) hr hu

/-- **Product-of-spheres Lipschitz concentration**: for a finite family of Haar-random `dim a`-qubit
pure states `Ψ ~ ∏_{a : A} haarStateMeasure (dim a)` with `d_min ≤ 2^{dim a}` (`d_min ≥ 1`), and
any measurable function `F` bounded by `|F Ψ| ≤ B` (`B ≥ 0`) that is `L`-Lipschitz (`L > 0`) on
the product of unit spheres with respect to `prodSphereDist`, if
`2 * B * (∑ a : A, exp (-(2^{dim a}) / 8)) ≤ r / 2` (`r > 0`), then
`Pr[|F Ψ - 𝔼[F]| ≥ r] ≤
  (∑ a : A, exp (-(2^{dim a}) / 8)) + 2 * exp (-d_min * r^2 / (128 * L^2))`. -/
theorem product_sphere_lipschitz_concentration {A : Type*} [Fintype A]
    (dim : A → ℕ) {d_min : ℕ} (hd_min : 1 ≤ d_min) (hdim : ∀ a : A, d_min ≤ 2 ^ (dim a))
    {F : ((a : A) → Qubits (dim a)) → ℝ} (hF_meas : Measurable F)
    {B L r : ℝ} (hB : 0 ≤ B) (hL : 0 < L) (hr : 0 < r)
    (hF_bd : ∀ Ψ, (∀ a, ‖Ψ a‖ = 1) → |F Ψ| ≤ B)
    (hF_lip : ∀ Ψ Φ, (∀ a, ‖Ψ a‖ = 1) → (∀ a, ‖Φ a‖ = 1) →
      |F Ψ - F Φ| ≤ L * prodSphereDist Ψ Φ)
    (htail_small : 2 * B * (∑ a : A, Real.exp (-(2 ^ (dim a) : ℝ) / 8)) ≤ r / 2) :
    let μ := Measure.pi fun a : A => haarStateMeasure (dim a)
    μ.real {Ψ | r ≤ |F Ψ - ∫ Φ, F Φ ∂μ|} ≤
      (∑ a : A, Real.exp (-(2 ^ (dim a) : ℝ) / 8)) +
        2 * Real.exp (-(d_min : ℝ) * r ^ 2 / (128 * L ^ 2)) := by
  intro μ
  -- Coordinate index type `ι = Σ a : A, (Fin (dim a) → Bool) × Bool`.
  let ι := Σ a : A, (Fin (dim a) → Bool) × Bool
  let toCoord : (ι → ℝ) → ((a : A) → (Fin (dim a) → Bool) → ℝ × ℝ) :=
    fun x a j => (x ⟨a, j, false⟩, x ⟨a, j, true⟩)
  let normMap : (ι → ℝ) → ((a : A) → Qubits (dim a)) :=
    fun x a => normalizeQubits (dim a) (gaussToQubits (dim a) (toCoord x a))
  have htoCoord_meas : Measurable toCoord := by
    refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun j => ?_
    exact (measurable_pi_apply (⟨a, j, false⟩ : ι)).prodMk
      (measurable_pi_apply (⟨a, j, true⟩ : ι))
  have hnormMap_meas : Measurable normMap := by
    refine measurable_pi_iff.mpr fun a => ?_
    exact (measurable_normalizeQubits (dim a)).comp
      ((continuous_gaussToQubits (dim a)).measurable.comp
        ((measurable_pi_apply a).comp htoCoord_meas))
  -- Prove `toCoord` pushes `stdGaussPi ι` forward to `Measure.pi (fun a => gaussCoordMeasure (dim
  -- a))`.
  let μ_gauss : Measure ((a : A) → (Fin (dim a) → Bool) → ℝ × ℝ) :=
    Measure.pi fun a : A => gaussCoordMeasure (dim a)
  let fromCoord : ((a : A) → (Fin (dim a) → Bool) → ℝ × ℝ) → (ι → ℝ) :=
    fun z p => if p.2.2 then (z p.1 p.2.1).2 else (z p.1 p.2.1).1
  have hfromCoord_meas : Measurable fromCoord := by
    refine measurable_pi_iff.mpr fun p => ?_
    dsimp only [fromCoord]
    cases hb : p.2.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact measurable_fst.comp ((measurable_pi_apply p.2.1).comp (measurable_pi_apply p.1))
    · simp only [↓reduceIte]
      exact measurable_snd.comp ((measurable_pi_apply p.2.1).comp (measurable_pi_apply p.1))
  have hfrom_to : ∀ x, fromCoord (toCoord x) = x := fun x => by
    funext ⟨a, j, b⟩
    cases b <;> rfl
  have hto_from : ∀ z, toCoord (fromCoord z) = z := fun z => by
    funext a j
    ext <;> rfl
  have hmp_from : μ_gauss.map fromCoord = stdGaussPi ι := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hfromCoord_meas (MeasurableSet.univ_pi hs)]
    have hpre : fromCoord ⁻¹' Set.univ.pi s =
        Set.univ.pi fun a : A =>
          Set.univ.pi fun j : Fin (dim a) → Bool =>
            s ⟨a, j, false⟩ ×ˢ s ⟨a, j, true⟩ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, fromCoord]
      constructor
      · intro h a j
        exact ⟨h ⟨a, j, false⟩, h ⟨a, j, true⟩⟩
      · rintro h ⟨a, j, b⟩
        cases b
        · exact (h a j).1
        · exact (h a j).2
    rw [hpre, Measure.pi_pi]
    have hinner : ∀ a : A,
        gaussCoordMeasure (dim a)
            (Set.univ.pi fun j : Fin (dim a) → Bool => s ⟨a, j, false⟩ ×ˢ s ⟨a, j, true⟩) =
          ∏ j : Fin (dim a) → Bool,
            ((gaussianReal 0 1) (s ⟨a, j, false⟩) * (gaussianReal 0 1) (s ⟨a, j, true⟩)) :=
              fun a => by
      rw [gaussCoordMeasure_eq, Measure.pi_pi]
      refine Finset.prod_congr rfl fun j _ => Measure.prod_prod _ _
    simp_rw [hinner]
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.prod_bool, mul_comm]
  have hmp_coord : MeasurePreserving toCoord (stdGaussPi ι) μ_gauss := by
    refine ⟨htoCoord_meas, ?_⟩
    rw [← hmp_from, Measure.map_map htoCoord_meas hfromCoord_meas]
    have hid : toCoord ∘ fromCoord = id := funext hto_from
    rw [hid, Measure.map_id]
  -- `normMap` pushes `stdGaussPi ι` forward to `μ = Measure.pi (fun a => haarStateMeasure (dim
  -- a))`.
  have hmp_norm : MeasurePreserving normMap (stdGaussPi ι) μ := by
    refine ⟨hnormMap_meas, ?_⟩
    let stepMap : ((a : A) → (Fin (dim a) → Bool) → ℝ × ℝ) → ((a : A) → Qubits (dim a)) :=
      fun z a => normalizeQubits (dim a) (gaussToQubits (dim a) (z a))
    have hstepMap_meas : Measurable stepMap :=
      measurable_pi_iff.mpr fun a =>
        ((measurable_normalizeQubits (dim a)).comp
          (continuous_gaussToQubits (dim a)).measurable).comp (measurable_pi_apply a)
    have hcomp : normMap = stepMap ∘ toCoord := rfl
    rw [hcomp, ← Measure.map_map hstepMap_meas htoCoord_meas, hmp_coord.map_eq]
    have hpi := Measure.pi_map_pi (μ := fun a : A => gaussCoordMeasure (dim a))
      (f := fun a => normalizeQubits (dim a) ∘ gaussToQubits (dim a))
      (fun a => ((measurable_normalizeQubits (dim a)).comp
        (continuous_gaussToQubits (dim a)).measurable).aemeasurable)
    change μ_gauss.map (fun z a => (normalizeQubits (dim a) ∘ gaussToQubits (dim a)) (z a)) = μ
    rw [hpi]
    congr 1
    funext a
    exact (haarStateMeasure_eq (dim a)).symm
  -- Good event `G`: every block `a` has squared norm at least `2^{dim a}`.
  let G : Set (ι → ℝ) := {x | ∀ a : A, (2 ^ (dim a) : ℝ) ≤ sqNormTotal (toCoord x a)}
  have hG_nonempty : G.Nonempty := by
    refine ⟨fun p => if p.2.2 then 0 else 1, fun a => ?_⟩
    rw [← norm_sq_gaussToQubits, EuclideanSpace.norm_sq_eq]
    simp [gaussToQubits_ofLp, toCoord, Fintype.card_fin]
  -- Bound the bad-event probability `(stdGaussPi ι).real Gᶜ ≤ ∑ a, exp (-2^{dim a} / 8)`.
  have hGc_le : (stdGaussPi ι).real Gᶜ ≤ ∑ a : A, Real.exp (-(2 ^ (dim a) : ℝ) / 8) := by
    have hsub : Gᶜ ⊆ ⋃ a : A, {x : ι → ℝ | sqNormTotal (toCoord x a) ≤ (2 ^ (dim a) : ℝ)} := by
      intro x hx
      simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hx
      obtain ⟨a, ha⟩ := hx
      exact Set.mem_iUnion.mpr ⟨a, ha.le⟩
    have h1 : (stdGaussPi ι).real Gᶜ ≤
        (stdGaussPi ι).real
          (⋃ a : A, {x : ι → ℝ | sqNormTotal (toCoord x a) ≤ (2 ^ (dim a) : ℝ)}) :=
      measureReal_mono hsub
    have h2 : (stdGaussPi ι).real
          (⋃ a : A, {x : ι → ℝ | sqNormTotal (toCoord x a) ≤ (2 ^ (dim a) : ℝ)}) ≤
        ∑ a : A, (stdGaussPi ι).real {x : ι →
          ℝ | sqNormTotal (toCoord x a) ≤ (2 ^ (dim a) : ℝ)} := by
      have hbi : (⋃ a : A, {x : ι → ℝ | sqNormTotal (toCoord x a) ≤ (2 ^ (dim a) : ℝ)}) =
          ⋃ a ∈ (Finset.univ : Finset A),
            {x : ι → ℝ | sqNormTotal (toCoord x a) ≤ (2 ^ (dim a) : ℝ)} := by
        simp
      rw [hbi]
      exact measureReal_biUnion_finset_le _ _
    have h3 : ∀ a : A,
        (stdGaussPi ι).real {x : ι → ℝ | sqNormTotal (toCoord x a) ≤ (2 ^ (dim a) : ℝ)} ≤
          Real.exp (-(2 ^ (dim a) : ℝ) / 8) := fun a => by
      have hmp_a : MeasurePreserving (fun x : ι → ℝ => toCoord x a)
          (stdGaussPi ι) (gaussCoordMeasure (dim a)) :=
        (MeasureTheory.measurePreserving_eval (fun b : A => gaussCoordMeasure (dim b)) a).comp
          hmp_coord
      have hms : MeasurableSet {z : (Fin (dim a) → Bool) → ℝ × ℝ |
          sqNormTotal z ≤ (2 ^ (dim a) : ℝ)} := by
        have hm : Measurable (sqNormTotal (n := dim a)) := by
          have heq : (sqNormTotal (n := dim a)) =
              fun z => ‖gaussToQubits (dim a) z‖ ^ 2 :=
                funext fun z => (norm_sq_gaussToQubits z).symm
          rw [heq]
          exact ((continuous_gaussToQubits (dim a)).norm.pow 2).measurable
        exact measurableSet_le hm measurable_const
      have heq := hmp_a.measureReal_preimage hms.nullMeasurableSet
      exact heq.le.trans (prob_sqNormTotal_le_dim (dim a))
    exact h1.trans (h2.trans (Finset.sum_le_sum fun a _ => h3 a))
  -- Composition `h := F ∘ normMap` is `K := 2 * L / √d_min`-Lipschitz on `G`.
  let h : (ι → ℝ) → ℝ := F ∘ normMap
  let K : ℝ := 2 * L / Real.sqrt (d_min : ℝ)
  have hd_pos : (0 : ℝ) < (d_min : ℝ) := by exact_mod_cast hd_min
  have hK_pos : 0 < K := by positivity
  have h_bd : ∀ x, |h x| ≤ B := fun x =>
    hF_bd (normMap x) fun a => norm_normalizeQubits (dim a) _
  have h_lip_G : ∀ x ∈ G, ∀ y ∈ G, |h x - h y| ≤ K * euclidNorm (x - y) := fun x hx y hy => by
    have h1 := hF_lip (normMap x) (normMap y) (fun a => norm_normalizeQubits _ _)
      (fun a => norm_normalizeQubits _ _)
    have hdist_le : prodSphereDist (normMap x) (normMap y) ≤
        (2 / Real.sqrt (d_min : ℝ)) * euclidNorm (x - y) := by
      unfold prodSphereDist
      have hsq : ∑ a : A, ‖normMap x a - normMap y a‖ ^ 2 ≤
          ((2 / Real.sqrt (d_min : ℝ)) * euclidNorm (x - y)) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hd_pos.le, euclidNorm_sq]
        have hblock : ∀ a : A,
            ‖normMap x a - normMap y a‖ ^ 2 ≤
              (2 ^ 2 / (d_min : ℝ)) *
                ∑ j : Fin (dim a) → Bool,
                  ((x ⟨a, j, false⟩ - y ⟨a, j, false⟩) ^ 2 +
                    (x ⟨a, j, true⟩ - y ⟨a, j, true⟩) ^ 2) := fun a => by
          have hra : Real.sqrt (2 ^ (dim a) : ℝ) ≤ ‖gaussToQubits (dim a) (toCoord x a)‖ := by
            rw [Real.sqrt_le_left (norm_nonneg _), norm_sq_gaussToQubits]
            exact hx a
          have hrb : Real.sqrt (2 ^ (dim a) : ℝ) ≤ ‖gaussToQubits (dim a) (toCoord y a)‖ := by
            rw [Real.sqrt_le_left (norm_nonneg _), norm_sq_gaussToQubits]
            exact hy a
          have hda_pos : (0 : ℝ) < (2 ^ (dim a) : ℝ) := by positivity
          have hnorm_a := norm_normalizeQubits_sub_le (Real.sqrt_pos.mpr hda_pos) hra hrb
          have hsq_a : ‖normMap x a - normMap y a‖ ^ 2 ≤
              (2 ^ 2 / (2 ^ (dim a) : ℝ)) *
                ‖gaussToQubits (dim a) (toCoord x a) -
                  gaussToQubits (dim a) (toCoord y a)‖ ^ 2 := by
            have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm_a 2
            rw [div_pow, mul_pow, Real.sq_sqrt hda_pos.le] at hpow
            linarith [show (2 ^ 2 * ‖gaussToQubits (dim a) (toCoord x a) -
                  gaussToQubits (dim a) (toCoord y a)‖ ^ 2) / (2 ^ (dim a) : ℝ) =
                (2 ^ 2 / (2 ^ (dim a) : ℝ)) *
                  ‖gaussToQubits (dim a) (toCoord x a) -
                    gaussToQubits (dim a) (toCoord y a)‖ ^ 2 by ring]
          have hdiff_sq : ‖gaussToQubits (dim a) (toCoord x a) -
                gaussToQubits (dim a) (toCoord y a)‖ ^ 2 =
              ∑ j : Fin (dim a) → Bool,
                ((x ⟨a, j, false⟩ - y ⟨a, j, false⟩) ^ 2 +
                  (x ⟨a, j, true⟩ - y ⟨a, j, true⟩) ^ 2) := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [WithLp.ofLp_sub, Pi.sub_apply, gaussToQubits_ofLp, gaussToQubits_ofLp,
              Complex.sq_norm, Complex.normSq_apply]
            simp [toCoord]
            ring
          have hd_le : (d_min : ℝ) ≤ (2 ^ (dim a) : ℝ) := by exact_mod_cast hdim a
          have hfrac : (2 ^ 2 / (2 ^ (dim a) : ℝ)) ≤ 2 ^ 2 / (d_min : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hd_pos hd_le
          rw [hdiff_sq] at hsq_a
          exact hsq_a.trans (mul_le_mul_of_nonneg_right hfrac
            (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
        calc ∑ a : A, ‖normMap x a - normMap y a‖ ^ 2
            ≤ ∑ a : A, (2 ^ 2 / (d_min : ℝ)) *
                ∑ j : Fin (dim a) → Bool,
                  ((x ⟨a, j, false⟩ - y ⟨a, j, false⟩) ^ 2 +
                    (x ⟨a, j, true⟩ - y ⟨a, j, true⟩) ^ 2) :=
              Finset.sum_le_sum fun a _ => hblock a
          _ = (2 ^ 2 / (d_min : ℝ)) * ∑ i : ι, (x i - y i) ^ 2 := by
              rw [← Finset.mul_sum]
              congr 1
              rw [Fintype.sum_sigma]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Fintype.sum_bool, add_comm]
      exact Real.sqrt_le_iff.mpr
        ⟨mul_nonneg (by positivity) (euclidNorm_nonneg _), hsq⟩
    calc |h x - h y|
        ≤ L * prodSphereDist (normMap x) (normMap y) := h1
      _ ≤ L * ((2 / Real.sqrt (d_min : ℝ)) * euclidNorm (x - y)) :=
          mul_le_mul_of_nonneg_left hdist_le hL.le
      _ = K * euclidNorm (x - y) := by dsimp only [K]; ring
  -- Clamped McShane–Whitney extension `h_ext` on all of `ι → ℝ`.
  let rawExt : (ι → ℝ) → ℝ := fun x => sInf {t : ℝ | ∃ w ∈ G, t = h w + K * euclidNorm (x - w)}
  let h_ext : (ι → ℝ) → ℝ := fun x => min B (max (-B) (rawExt x))
  have hraw_bdd : ∀ x, BddBelow {t : ℝ | ∃ w ∈ G, t = h w + K * euclidNorm (x - w)} := fun x => by
    refine ⟨-B, ?_⟩
    rintro _ ⟨w, _, rfl⟩
    have := (abs_le.mp (h_bd w)).1
    have : 0 ≤ K * euclidNorm (x - w) := mul_nonneg hK_pos.le (euclidNorm_nonneg _)
    linarith
  have hraw_nonempty : ∀ x, ({t : ℝ | ∃ w ∈ G, t = h w + K * euclidNorm (x - w)}).Nonempty :=
    fun x => by
      obtain ⟨w, hw⟩ := hG_nonempty
      exact ⟨h w + K * euclidNorm (x - w), w, hw, rfl⟩
  have hraw_lip : ∀ x y, |rawExt x - rawExt y| ≤ K * euclidNorm (x - y) := fun x y => by
    have htri : ∀ u v w : ι → ℝ, euclidNorm (u - w) ≤ euclidNorm (u - v) + euclidNorm (v - w) :=
      fun u v w => by
        unfold euclidNorm
        have heq : WithLp.toLp 2 (u - w) = WithLp.toLp 2 (u - v) + WithLp.toLp 2 (v - w) := by
          ext i; simp
        rw [heq]
        exact norm_add_le _ _
    have h1 : ∀ u v, rawExt u ≤ rawExt v + K * euclidNorm (u - v) := fun u v => by
      have hle : rawExt u - K * euclidNorm (u - v) ≤ rawExt v := by
        refine le_csInf (hraw_nonempty v) ?_
        rintro _ ⟨w, hw, rfl⟩
        have hmem : rawExt u ≤ h w + K * euclidNorm (u - w) :=
          csInf_le (hraw_bdd u) ⟨w, hw, rfl⟩
        have hkw := mul_le_mul_of_nonneg_left (htri u v w) hK_pos.le
        linarith
      linarith
    have hsymm : euclidNorm (y - x) = euclidNorm (x - y) := by
      unfold euclidNorm
      have heq : WithLp.toLp 2 (y - x) = -WithLp.toLp 2 (x - y) := by ext i; simp
      rw [heq, norm_neg]
    have h1_xy := h1 x y
    have h1_yx := h1 y x
    rw [hsymm] at h1_yx
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hext_lip : ∀ x y, |h_ext x - h_ext y| ≤ K * euclidNorm (x - y) := fun x y => by
    have hmax : ∀ a b c : ℝ, |max c a - max c b| ≤ |a - b| := fun a b c => by
      rcases le_total c a with hca | hca <;> rcases le_total c b with hcb | hcb
      · rw [max_eq_right hca, max_eq_right hcb]
      · rw [max_eq_right hca, max_eq_left hcb, abs_of_nonneg (by linarith)]
        exact (by linarith : a - c ≤ a - b).trans (le_abs_self (a - b))
      · rw [max_eq_left hca, max_eq_right hcb, abs_of_nonpos (by linarith)]
        exact (by linarith : -(c - b) ≤
          b - a).trans (by rw [abs_sub_comm]; exact le_abs_self (b - a))
      · rw [max_eq_left hca, max_eq_left hcb, sub_self, abs_zero]
        exact abs_nonneg _
    have hmin : ∀ a b c : ℝ, |min c a - min c b| ≤ |a - b| := fun a b c => by
      rcases le_total c a with hca | hca <;> rcases le_total c b with hcb | hcb
      · rw [min_eq_left hca, min_eq_left hcb, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [min_eq_left hca, min_eq_right hcb, abs_of_nonneg (by linarith)]
        exact (by linarith : c - b ≤ a - b).trans (le_abs_self (a - b))
      · rw [min_eq_right hca, min_eq_left hcb, abs_of_nonpos (by linarith)]
        exact (by linarith : -(a - c) ≤
          b - a).trans (by rw [abs_sub_comm]; exact le_abs_self (b - a))
      · rw [min_eq_right hca, min_eq_right hcb]
    exact (hmin _ _ B).trans ((hmax _ _ (-B)).trans (hraw_lip x y))
  have hext_eq_G : ∀ x ∈ G, h_ext x = h x := fun x hx => by
    have hraw_eq : rawExt x = h x := by
      refine le_antisymm ?_ ?_
      · have h0 : h x + K * euclidNorm (x - x) = h x := by simp [euclidNorm]
        rw [← h0]
        exact csInf_le (hraw_bdd x) ⟨x, hx, rfl⟩
      · refine le_csInf (hraw_nonempty x) ?_
        rintro _ ⟨w, hw, rfl⟩
        have h1 := (abs_sub_le_iff.mp (h_lip_G x hx w hw)).1
        linarith
    have hbd := abs_le.mp (h_bd x)
    simp only [h_ext, hraw_eq, max_eq_right hbd.1, min_eq_right hbd.2]
  have hext_bd : ∀ x, |h_ext x| ≤ B := fun x => by
    have h1 : -B ≤ h_ext x := le_min (by linarith) (le_max_left (-B) _)
    have h2 : h_ext x ≤ B := min_le_left B _
    exact abs_le.mpr ⟨h1, h2⟩
  -- Compare means `|𝔼[h] - 𝔼[h_ext]| ≤ 2 * B * Pr[Gᶜ] ≤ r / 2`.
  have hh_meas : Measurable h := hF_meas.comp hnormMap_meas
  have hh_int : Integrable h (stdGaussPi ι) :=
    Integrable.of_bound hh_meas.aestronglyMeasurable B (Filter.Eventually.of_forall h_bd)
  have hext_int : Integrable h_ext (stdGaussPi ι) := integrable_lipschitz hK_pos.le hext_lip
  have hG_meas : MeasurableSet G := by
    have hGe : G = ⋂ a : A, {x : ι → ℝ | (2 ^ (dim a) : ℝ) ≤ sqNormTotal (toCoord x a)} := by
      ext x; simp [G]
    rw [hGe]
    refine MeasurableSet.iInter fun a => ?_
    have hm : Measurable fun x : ι → ℝ => sqNormTotal (toCoord x a) := by
      have heq : (fun x : ι → ℝ => sqNormTotal (toCoord x a)) =
          fun x => ‖gaussToQubits (dim a) (toCoord x a)‖ ^ 2 :=
        funext fun x => (norm_sq_gaussToQubits (toCoord x a)).symm
      rw [heq]
      exact (((continuous_gaussToQubits (dim a)).norm.pow 2).measurable).comp
        ((measurable_pi_apply a).comp htoCoord_meas)
    exact measurableSet_le measurable_const hm
  have hmean_diff : |∫ x, h x ∂stdGaussPi ι - ∫ x, h_ext x ∂stdGaussPi ι| ≤ r / 2 := by
    have hpt : ∀ x, |h x - h_ext x| ≤ Gᶜ.indicator (fun _ => (2 * B : ℝ)) x := fun x => by
      by_cases hx : x ∈ G
      · rw [hext_eq_G x hx, sub_self, abs_zero, Set.indicator_of_notMem (by simp [hx])]
      · rw [Set.indicator_of_mem hx]
        have := h_bd x
        have := hext_bd x
        linarith [abs_sub (h x) (h_ext x)]
    calc |∫ x, h x ∂stdGaussPi ι - ∫ x, h_ext x ∂stdGaussPi ι|
        = |∫ x, (h x - h_ext x) ∂stdGaussPi ι| := by rw [← integral_sub hh_int hext_int]
      _ ≤ ∫ x, |h x - h_ext x| ∂stdGaussPi ι := abs_integral_le_integral_abs
      _ ≤ ∫ x, Gᶜ.indicator (fun _ => (2 * B : ℝ)) x ∂stdGaussPi ι :=
          integral_mono (hh_int.sub hext_int).abs ((integrable_const _).indicator hG_meas.compl) hpt
      _ = (stdGaussPi ι).real Gᶜ * (2 * B) := by
          rw [integral_indicator_const _ hG_meas.compl, smul_eq_mul]
      _ = 2 * B * (stdGaussPi ι).real Gᶜ := by ring
      _ ≤ 2 * B * (∑ a : A, Real.exp (-(2 ^ (dim a) : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left hGc_le (by positivity)
      _ ≤ r / 2 := htail_small
  -- Pull `μ.real {Ψ | r ≤ |F Ψ - 𝔼[F]|}` back to `stdGaussPi ι` and split on `Gᶜ` vs `G`.
  have hmean_eq : ∫ Φ, F Φ ∂μ = ∫ x, h x ∂stdGaussPi ι := by
    rw [← hmp_norm.map_eq, integral_map hnormMap_meas.aemeasurable hF_meas.aestronglyMeasurable]
    rfl
  have hmeas_evt : MeasurableSet {Ψ | r ≤ |F Ψ - ∫ Φ, F Φ ∂μ|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hF_meas.sub measurable_const))
  rw [← hmp_norm.measureReal_preimage hmeas_evt.nullMeasurableSet, hmean_eq]
  have hsub_evt : normMap ⁻¹' {Ψ | r ≤ |F Ψ - ∫ x, h x ∂stdGaussPi ι|} ⊆
      Gᶜ ∪ {x | r / 2 ≤ |h_ext x - ∫ y, h_ext y ∂stdGaussPi ι|} := by
    intro x hx
    by_cases hxG : x ∈ G
    · right
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx
      change r ≤ |h x - ∫ y, h y ∂stdGaussPi ι| at hx
      change r / 2 ≤ |h_ext x - ∫ y, h_ext y ∂stdGaussPi ι|
      have h1 : |h x - ∫ y, h y ∂stdGaussPi ι| ≤
          |h x - ∫ y, h_ext y ∂stdGaussPi ι| +
            |∫ y, h y ∂stdGaussPi ι - ∫ y, h_ext y ∂stdGaussPi ι| := by
        have htri := abs_sub_le (h x) (∫ y, h_ext y ∂stdGaussPi ι) (∫ y, h y ∂stdGaussPi ι)
        rw [abs_sub_comm (∫ y, h_ext y ∂stdGaussPi ι) (∫ y, h y ∂stdGaussPi ι)] at htri
        exact htri
      rw [hext_eq_G x hxG]
      linarith
    · left; exact hxG
  have hconc := gaussian_lipschitz_concentration hK_pos hext_lip (by positivity : 0 ≤ r / 2)
  have hexp_le : Real.exp (-2 * (r / 2) ^ 2 / (π ^ 2 * K ^ 2)) ≤
      Real.exp (-(d_min : ℝ) * r ^ 2 / (128 * L ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have hK2 : K ^ 2 = 4 * L ^ 2 / (d_min : ℝ) := by
      dsimp only [K]
      rw [div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
      ring
    have hpi2_lt : π ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    have hlhs : -2 * (r / 2) ^ 2 / (π ^ 2 * K ^ 2) =
      -((d_min : ℝ) * r ^ 2 / (8 * π ^ 2 * L ^ 2)) := by
      rw [hK2]
      have hden1 : π ^ 2 * (4 * L ^ 2 / (d_min : ℝ)) ≠ 0 := by positivity
      have hden2 : 8 * π ^ 2 * L ^ 2 ≠ 0 := by positivity
      field_simp [hd_pos.ne', hden1, hden2]
      ring
    have hrhs : -(d_min : ℝ) * r ^ 2 / (128 * L ^ 2) = -((d_min : ℝ) * r ^ 2 / (128 * L ^ 2)) := by
      ring
    rw [hlhs, hrhs]
    refine neg_le_neg ?_
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith [sq_pos_of_pos hL])
  calc (stdGaussPi ι).real (normMap ⁻¹' {Ψ | r ≤ |F Ψ - ∫ x, h x ∂stdGaussPi ι|})
      ≤ (stdGaussPi ι).real (Gᶜ ∪ {x | r / 2 ≤ |h_ext x - ∫ y, h_ext y ∂stdGaussPi ι|}) :=
        measureReal_mono hsub_evt
    _ ≤ (stdGaussPi ι).real Gᶜ +
        (stdGaussPi ι).real {x | r / 2 ≤ |h_ext x - ∫ y, h_ext y ∂stdGaussPi ι|} :=
        measureReal_union_le _ _
    _ ≤ (∑ a : A, Real.exp (-(2 ^ (dim a) : ℝ) / 8)) +
        2 * Real.exp (-2 * (r / 2) ^ 2 / (π ^ 2 * K ^ 2)) :=
        add_le_add hGc_le hconc
    _ ≤ (∑ a : A, Real.exp (-(2 ^ (dim a) : ℝ) / 8)) +
        2 * Real.exp (-(d_min : ℝ) * r ^ 2 / (128 * L ^ 2)) := by
        linarith

end Papers.arxiv_2402_13324
