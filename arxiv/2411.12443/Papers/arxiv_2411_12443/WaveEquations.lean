module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Yu, Tailong Jin, Yanfeng Shen, Lei
   Zhang, "Local interaction simulation approach for the acoustic wave equation with perfectly
   matched layer", arXiv:2411.12443, https://arxiv.org/abs/2411.12443. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2411_12443.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Acoustic Wave Equations, Divergence Form, First-Order System, and Exact Solutions

Formalization of the continuous partial differential equations from Sections 1, 3.1, and 4 of
`main.tex` (`arXiv:2411.12443`):

1. The classical constant-coefficient acoustic wave equation `\label{acoustic wave equation}` and
   forced variable-coefficient acoustic wave equation.
2. The variable-coefficient divergence-form wave equation `\label{divergence form equation}` and its
   exact equivalence with `\label{acoustic wave equation}` for constant positive parameters.
3. The first-order acoustic velocity–displacement system `\label{first order equations}` and its
   two-way equivalence with `\label{divergence form equation}` via mixed-derivative commutation and
   time-integrated Leibniz differentiation.
4. Exact analytical verifications of the manufactured solutions and Gaussian–cosine source from
   Examples 1, 2, and 3.

## Main declarations

* `Papers.arxiv_2411_12443.IsAcousticWaveSol`,
  `Papers.arxiv_2411_12443.IsForcedAcousticWaveSol`,
  `Papers.arxiv_2411_12443.IsDivergenceWaveSol`,
  `Papers.arxiv_2411_12443.IsFirstOrderAcoustic`.
* `Papers.arxiv_2411_12443.isDivergenceWaveSol_const_iff_isAcousticWaveSol`,
  `Papers.arxiv_2411_12443.isDivergenceWaveSol_of_isFirstOrderAcoustic`,
  `Papers.arxiv_2411_12443.exists_isFirstOrderAcoustic_of_isDivergenceWaveSol`.
* `Papers.arxiv_2411_12443.contDiff_exactWaveSol`,
  `Papers.arxiv_2411_12443.isAcousticWaveSol_exactWaveSol`,
  `Papers.arxiv_2411_12443.nonConstBulkModulus_mem_Icc`,
  `Papers.arxiv_2411_12443.isForcedAcousticWaveSol_exactWaveSol_ex2`,
  `Papers.arxiv_2411_12443.integral_gaussianCosSource`,
  `Papers.arxiv_2411_12443.exists_nonTrivial_firstOrder_and_divergence_sol`.

## Source correspondence

* `main.tex` (`arXiv:2411.12443`):
  * Section 1 (`\label{acoustic wave equation}`, lines 42–46): `IsAcousticWaveSol`,
    `IsForcedAcousticWaveSol`.
  * Section 3.1 (`\label{divergence form equation}`,
    lines 190–203): `IsDivergenceWaveSol`, `IsFirstOrderAcoustic`,
    `isDivergenceWaveSol_const_iff_isAcousticWaveSol`,
    `isDivergenceWaveSol_of_isFirstOrderAcoustic`,
    `exists_isFirstOrderAcoustic_of_isDivergenceWaveSol`.
  * Section 4 (`\label{Exact-solution}`, Example 1 lines 398–401, Example 2 lines 446–458,
    Example 3 `\label{force}` lines 493–496): `isAcousticWaveSol_exactWaveSol`,
    `nonConstBulkModulus_mem_Icc`, `isForcedAcousticWaveSol_exactWaveSol_ex2`,
    `integral_gaussianCosSource`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_12443

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient Laplacian Topology

noncomputable section

/-! ### 1. Acoustic Wave Equation, Divergence Form, and First-Order System -/

section AcousticPDEs

/-- Classical constant-coefficient acoustic wave equation `∂_t^2 u = c^2 Δ u`. -/
def IsAcousticWaveSol (c : ℝ) (u : ℝ → Space2D → ℝ) : Prop :=
  ∀ t p, iteratedDeriv 2 (fun s ↦ u s p) t = c ^ 2 * Δ (u t) p

/-- Definitional unfolding of `IsAcousticWaveSol`. -/
@[simp, grind =]
theorem isAcousticWaveSol_iff (c : ℝ) (u : ℝ → Space2D → ℝ) :
    IsAcousticWaveSol c u ↔
      ∀ t p, iteratedDeriv 2 (fun s ↦ u s p) t = c ^ 2 * Δ (u t) p := Iff.rfl

/-- Forced variable-coefficient acoustic wave equation `∂_t^2 u = c^2(x) Δ u + f`. -/
def IsForcedAcousticWaveSol (csq : Space2D → ℝ) (f u : ℝ → Space2D → ℝ) : Prop :=
  ∀ t p, iteratedDeriv 2 (fun s ↦ u s p) t = csq p * Δ (u t) p + f t p

/-- Definitional unfolding of `IsForcedAcousticWaveSol`. -/
@[simp, grind =]
theorem isForcedAcousticWaveSol_iff (csq : Space2D → ℝ) (f u : ℝ → Space2D → ℝ) :
    IsForcedAcousticWaveSol csq f u ↔
      ∀ t p, iteratedDeriv 2 (fun s ↦ u s p) t = csq p * Δ (u t) p + f t p := Iff.rfl

/-- Variable-coefficient divergence-form acoustic wave equation
`∂_t^2 u = μ ∇ · (ρ⁻¹ ∇ u)`. -/
def IsDivergenceWaveSol (μ ρ : Space2D → ℝ) (u : ℝ → Space2D → ℝ) : Prop :=
  ∀ t p,
    iteratedDeriv 2 (fun s ↦ u s p) t = μ p * divergence2D (fun q ↦ (ρ q)⁻¹ • ∇ (u t) q) p

/-- Definitional unfolding of `IsDivergenceWaveSol`. -/
@[simp, grind =]
theorem isDivergenceWaveSol_iff (μ ρ : Space2D → ℝ) (u : ℝ → Space2D → ℝ) :
    IsDivergenceWaveSol μ ρ u ↔
      ∀ t p,
        iteratedDeriv 2 (fun s ↦ u s p) t =
          μ p * divergence2D (fun q ↦ (ρ q)⁻¹ • ∇ (u t) q) p := Iff.rfl

/-- First-order acoustic system `∂_t u = μ ∇ · v`, `∂_t v = ρ⁻¹ ∇ u`. -/
def IsFirstOrderAcoustic (μ ρ : Space2D → ℝ) (u : ℝ → Space2D → ℝ)
    (v : ℝ → Space2D → Space2D) : Prop :=
  ∀ t p,
    deriv (fun s ↦ u s p) t = μ p * divergence2D (v t) p ∧
      deriv (fun s ↦ v s p) t = (ρ p)⁻¹ • ∇ (u t) p

/-- Definitional unfolding of `IsFirstOrderAcoustic`. -/
@[simp, grind =]
theorem isFirstOrderAcoustic_iff (μ ρ : Space2D → ℝ) (u : ℝ → Space2D → ℝ)
    (v : ℝ → Space2D → Space2D) :
    IsFirstOrderAcoustic μ ρ u v ↔
      ∀ t p,
        deriv (fun s ↦ u s p) t = μ p * divergence2D (v t) p ∧
          deriv (fun s ↦ v s p) t = (ρ p)⁻¹ • ∇ (u t) p := Iff.rfl

private theorem divergence2D_gradient_eq_laplacian {f : Space2D → ℝ} {p : Space2D}
    (hf : ContDiffAt ℝ 2 f p) :
    divergence2D (∇ f) p = Δ f p := by
  have hgrad_diff : DifferentiableAt ℝ (∇ f) p := by
    have h1 : ∇ f = (toDual ℝ Space2D).symm ∘ fderiv ℝ f := funext fun q ↦ rfl
    rw [h1]
    exact (toDual ℝ Space2D).symm.differentiableAt.comp p
      ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero)
  rw [divergence2D_eq_add_partial hgrad_diff, laplacian_eq_secondPartialX_add_secondPartialY hf,
    secondPartialX_def, secondPartialY_def]
  congr 1
  · congr 1
    ext q
    exact (partialX_eq_gradient f q).symm
  · congr 1
    ext q
    exact (partialY_eq_gradient f q).symm

/-- For constant positive density `ρ₀` and bulk modulus `μ₀` with `c² = μ₀ / ρ₀`, the
divergence-form acoustic wave equation reduces identically to `∂_t^2 u = c^2 Δ u`. -/
theorem isDivergenceWaveSol_const_iff_isAcousticWaveSol {ρ₀ μ₀ c : ℝ} (hc : c ^ 2 = μ₀ / ρ₀)
    {u : ℝ → Space2D → ℝ} (hu : ∀ t, ContDiff ℝ 2 (u t)) :
    IsDivergenceWaveSol (fun _ ↦ μ₀) (fun _ ↦ ρ₀) u ↔ IsAcousticWaveSol c u := by
  rw [isDivergenceWaveSol_iff, isAcousticWaveSol_iff]
  refine forall₂_congr fun t p ↦ ?_
  rw [divergence2D_const_smul ρ₀⁻¹ (∇ (u t)) p,
    divergence2D_gradient_eq_laplacian ((hu t).contDiffAt)]
  have hmul : μ₀ * (ρ₀⁻¹ * Δ (u t) p) = c ^ 2 * Δ (u t) p := by
    rw [hc, div_eq_mul_inv]
    ring
  rw [hmul]

private theorem hasDerivAt_divergence2D {v : ℝ → Space2D → Space2D}
    (hv : ContDiff ℝ 2 (Function.uncurry v)) (t : ℝ) (p : Space2D) :
    HasDerivAt (fun s ↦ divergence2D (v s) p)
      (divergence2D (fun q ↦ deriv (fun s ↦ v s q) t) p) t := by
  have hv' : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry v) (t, p) := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (hv.contDiffAt : ContDiffAt ℝ 2 (Function.uncurry v) (t, p))
  have hsp : HasDerivAt (spatialFDeriv (Function.uncurry v) p)
      (fderiv ℝ (timeFDeriv (Function.uncurry v) t) p) t :=
    hasDerivAt_spatialFDeriv hv'
  have hev_s : (fun s ↦ spatialFDeriv (Function.uncurry v) p s) =
      fun s ↦ fderiv ℝ (v s) p := funext fun s ↦ by
    have hs : DifferentiableAt ℝ (Function.uncurry v) (s, p) :=
      (hv.differentiable (by norm_num)).differentiableAt
    exact (fderiv_timeSlice hs).symm
  have hcur : timeFDeriv (Function.uncurry v) t =ᶠ[𝓝 p] fun q ↦ deriv (fun s ↦ v s q) t := by
    filter_upwards with q
    have hq : DifferentiableAt ℝ (Function.uncurry v) (t, q) :=
      (hv.differentiable (by norm_num)).differentiableAt
    exact (hasDerivAt_parameterCurve hq).deriv.symm
  have hspX := (hsp.clm_apply (hasDerivAt_const t eX)).congr_deriv (by rw [map_zero])
  have hspY := (hsp.clm_apply (hasDerivAt_const t eY)).congr_deriv (by rw [map_zero])
  have hx := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.comp_hasDerivAt t hspX
  have hy := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.comp_hasDerivAt t hspY
  simp_rw [hev_s, Function.comp_def] at hx hy
  convert hx.fun_add hy using 1
  · ext s; simp only [divergence2D_def, PiLp.proj_apply]
  · simp only [divergence2D_def, hcur.fderiv_eq, add_zero, PiLp.proj_apply]

/-- Any jointly `C²` solution `(u, v)` of the first-order acoustic system satisfies the
divergence-form wave equation. -/
theorem isDivergenceWaveSol_of_isFirstOrderAcoustic {μ ρ : Space2D → ℝ}
    {u : ℝ → Space2D → ℝ} {v : ℝ → Space2D → Space2D}
    (hv : ContDiff ℝ 2 (Function.uncurry v)) (hsys : IsFirstOrderAcoustic μ ρ u v) :
    IsDivergenceWaveSol μ ρ u := by
  intro t p
  have hdiv : HasDerivAt (fun s ↦ μ p * divergence2D (v s) p)
      (μ p * divergence2D (fun q ↦ deriv (fun s ↦ v s q) t) p) t :=
    (hasDerivAt_divergence2D hv t p).const_mul (μ p)
  have heq : deriv (fun s ↦ u s p) = fun s ↦ μ p * divergence2D (v s) p :=
    funext fun s ↦ (hsys s p).1
  have hvel : (fun q ↦ deriv (fun s ↦ v s q) t) = fun q ↦ (ρ q)⁻¹ • ∇ (u t) q :=
    funext fun q ↦ (hsys t q).2
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq, hdiv.deriv, hvel]

private theorem hasFDerivAt_intervalIntegral_grad {ρ : Space2D → ℝ} {u : ℝ → Space2D → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hρ_ne : ∀ p, ρ p ≠ 0) (hu : ContDiff ℝ 3 (Function.uncurry u))
    (s : ℝ) (p : Space2D) :
    HasFDerivAt (fun q ↦ ∫ r in (0 : ℝ)..s, (ρ q)⁻¹ • ∇ (u r) q)
      (∫ r in (0 : ℝ)..s, fderiv ℝ (fun q ↦ (ρ q)⁻¹ • ∇ (u r) q) p) p := by
  let F : Space2D → ℝ → Space2D := fun q r ↦ (ρ q)⁻¹ • ∇ (u r) q
  have hF_cd : ContDiff ℝ 1 F.uncurry := by
    have hρinv : ContDiff ℝ 1 (fun x : Space2D × ℝ ↦ (ρ x.1)⁻¹) :=
      (hρ.comp contDiff_fst).inv (fun x ↦ hρ_ne x.1)
    have hgrad : ContDiff ℝ 1 (fun x : Space2D × ℝ ↦ ∇ (u x.2) x.1) := by
      have hu2 : ContDiff ℝ 2 (Function.uncurry u) := hu.of_le (by norm_num)
      have hfd : ContDiff ℝ 1 (fun x : Space2D × ℝ ↦ fderiv ℝ (u x.2) x.1) := by
        have hcomp := ContDiff.fderiv (𝕜 := ℝ) (n := 1)
          (f := fun (x : Space2D × ℝ) (q : Space2D) ↦ u x.2 q)
          (g := fun x : Space2D × ℝ ↦ x.1)
          (hu2.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)) contDiff_fst
          (by norm_num)
        simpa [Function.comp_def] using hcomp
      change ContDiff ℝ 1 (fun x : Space2D × ℝ ↦ (toDual ℝ Space2D).symm (fderiv ℝ (u x.2) x.1))
      exact (toDual ℝ Space2D).symm.contDiff.comp hfd
    exact hρinv.smul hgrad
  have hu_nhds : (Set.univ : Set Space2D) ∈ 𝓝 p := Filter.univ_mem
  rcases le_total 0 s with hs | hs
  · have hint := hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := F) (x₀ := p)
      hu_nhds (isCompact_Icc (a := (0 : ℝ)) (b := s)) (by simp) (Set.Subset.refl _)
      (hF_cd.contDiffOn)
    simpa only [intervalIntegral.integral_of_le hs, ← integral_Icc_eq_integral_Ioc] using hint
  · have hint := hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := F) (x₀ := p)
      hu_nhds (isCompact_Icc (a := s) (b := (0 : ℝ))) (by simp) (Set.Subset.refl _)
      (hF_cd.contDiffOn)
    have hneg := hint.neg
    have heq_f : (fun q ↦ -(∫ r in Set.Icc s 0, F q r)) =
        fun q ↦ ∫ r in (0 : ℝ)..s, F q r := funext fun q ↦ by
      rw [intervalIntegral.integral_of_ge hs, integral_Icc_eq_integral_Ioc]
    have heq_d : -(∫ r in Set.Icc s 0, fderiv ℝ (fun q ↦ F q r) p) =
        ∫ r in (0 : ℝ)..s, fderiv ℝ (fun q ↦ F q r) p := by
      rw [intervalIntegral.integral_of_ge hs, integral_Icc_eq_integral_Ioc]
    change HasFDerivAt (fun q ↦ -∫ r in Set.Icc s 0, F q r) _ p at hneg
    rwa [heq_f, heq_d] at hneg

/-- Converse equivalence: for any jointly `C³` solution `u` of the divergence-form wave equation
with `C¹` nonvanishing density `ρ` and a `C¹` initial
velocity field `v₀` matching `μ ∇ · v₀ = ∂_t u(0, ·)`, time integration of `ρ⁻¹ ∇ u` produces
a velocity field `v` solving `\label{first order equations}`. -/
theorem exists_isFirstOrderAcoustic_of_isDivergenceWaveSol {μ ρ : Space2D → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hρ_ne : ∀ p, ρ p ≠ 0) {u : ℝ → Space2D → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (hdiv : IsDivergenceWaveSol μ ρ u)
    {v₀ : Space2D → Space2D} (hv₀ : ContDiff ℝ 1 v₀)
    (hinit : ∀ p, μ p * divergence2D v₀ p = deriv (fun s ↦ u s p) 0) :
    ∃ v : ℝ → Space2D → Space2D, IsFirstOrderAcoustic μ ρ u v := by
  let v : ℝ → Space2D → Space2D := fun t p ↦ v₀ p + ∫ r in (0 : ℝ)..t, (ρ p)⁻¹ • ∇ (u r) p
  refine ⟨v, fun t p ↦ ⟨?_, ?_⟩⟩
  · have hint_cont : Continuous (fun r ↦ fderiv ℝ (fun q ↦ (ρ q)⁻¹ • ∇ (u r) q) p) := by
      have hu2 : ContDiff ℝ 2 (Function.uncurry u) := hu.of_le (by norm_num)
      have h_cd : ContDiff ℝ 1 (fun x : ℝ × Space2D ↦ (ρ x.2)⁻¹ • ∇ (u x.1) x.2) := by
        have hρinv : ContDiff ℝ 1 (fun x : ℝ × Space2D ↦ (ρ x.2)⁻¹) :=
          (hρ.comp contDiff_snd).inv (fun x ↦ hρ_ne x.2)
        have hgrad : ContDiff ℝ 1 (fun x : ℝ × Space2D ↦ ∇ (u x.1) x.2) := by
          have hfd := ContDiff.fderiv (𝕜 := ℝ) (n := 1)
            (f := fun (x : ℝ × Space2D) (q : Space2D) ↦ u x.1 q)
            (g := fun x : ℝ × Space2D ↦ x.2)
            (hu2.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd
            (by norm_num)
          exact (toDual ℝ Space2D).symm.contDiff.comp hfd
        exact hρinv.smul hgrad
      have hfd := ContDiff.fderiv (𝕜 := ℝ) (n := 0)
        (f := fun (r : ℝ) (q : Space2D) ↦ (ρ q)⁻¹ • ∇ (u r) q)
        (g := fun _ : ℝ ↦ p) h_cd contDiff_const (by norm_num)
      exact hfd.continuous
    have hfd_int := hasFDerivAt_intervalIntegral_grad hρ hρ_ne hu t p
    have hdiv_int : divergence2D (fun q ↦ ∫ r in (0 : ℝ)..t, (ρ q)⁻¹ • ∇ (u r) q) p =
        ∫ r in (0 : ℝ)..t, divergence2D (fun q ↦ (ρ q)⁻¹ • ∇ (u r) q) p := by
      let LX : (Space2D →L[ℝ] Space2D) →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).comp (ContinuousLinearMap.apply ℝ Space2D eX)
      let LY : (Space2D →L[ℝ] Space2D) →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).comp (ContinuousLinearMap.apply ℝ Space2D eY)
      have h0 := (LX.intervalIntegral_comp_comm (μ := volume)
        (hint_cont.intervalIntegrable 0 t)).symm
      have h1 := (LY.intervalIntegral_comp_comm (μ := volume)
        (hint_cont.intervalIntegrable 0 t)).symm
      have hadd_int := (intervalIntegral.integral_add (μ := volume)
        ((LX.continuous.comp hint_cont).intervalIntegrable 0 t)
        ((LY.continuous.comp hint_cont).intervalIntegrable 0 t)).symm
      dsimp only [Function.comp_def] at hadd_int
      have hdiv_eval : ∀ r, divergence2D (fun q ↦ (ρ q)⁻¹ • ∇ (u r) q) p =
          LX (fderiv ℝ (fun q ↦ (ρ q)⁻¹ • ∇ (u r) q) p) +
            LY (fderiv ℝ (fun q ↦ (ρ q)⁻¹ • ∇ (u r) q) p) := fun _ ↦ rfl
      rw [divergence2D_def, hfd_int.fderiv]
      change LX (∫ r in (0 : ℝ)..t, fderiv ℝ (fun q ↦ (ρ q)⁻¹ • ∇ (u r) q) p) +
          LY (∫ r in (0 : ℝ)..t, fderiv ℝ (fun q ↦ (ρ q)⁻¹ • ∇ (u r) q) p) = _
      rw [h0, h1, hadd_int]
      refine intervalIntegral.integral_congr fun r _ ↦ (hdiv_eval r).symm
    have hv₀_diff : DifferentiableAt ℝ v₀ p :=
      (hv₀.differentiable (by norm_num)).differentiableAt
    have hadd : divergence2D (v t) p =
        divergence2D v₀ p +
          divergence2D (fun q ↦ ∫ r in (0 : ℝ)..t, (ρ q)⁻¹ • ∇ (u r) q) p :=
      divergence2D_add hv₀_diff hfd_int.differentiableAt
    have hu_t2 : ContDiff ℝ 2 (fun s ↦ u s p) :=
      (hu.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
    have hdu_cont : Continuous (fun r ↦ iteratedDeriv 2 (fun s ↦ u s p) r) :=
      hu_t2.continuous_iteratedDeriv 2 (by norm_num)
    have hftc : ∫ r in (0 : ℝ)..t, iteratedDeriv 2 (fun s ↦ u s p) r =
        deriv (fun s ↦ u s p) t - deriv (fun s ↦ u s p) 0 := by
      have hder1 : iteratedDeriv 1 (fun s ↦ u s p) = deriv (fun s ↦ u s p) :=
        iteratedDeriv_one
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ ?_)
        (hdu_cont.intervalIntegrable 0 t)
      rw [iteratedDeriv_succ (n := 1), ← hder1]
      exact (hu_t2.differentiable_iteratedDeriv 1 (by norm_num) r).hasDerivAt
    have hcongr : ∫ r in (0 : ℝ)..t, μ p * divergence2D (fun q ↦ (ρ q)⁻¹ • ∇ (u r) q) p =
        ∫ r in (0 : ℝ)..t, iteratedDeriv 2 (fun s ↦ u s p) r :=
      intervalIntegral.integral_congr fun r _ ↦ (hdiv r p).symm
    rw [hadd, hdiv_int, mul_add, ← intervalIntegral.integral_const_mul, hcongr, hftc, hinit p]
    ring
  · have hgrad_cont : Continuous (fun r ↦ (ρ p)⁻¹ • ∇ (u r) p) := by
      have hu2 : ContDiff ℝ 2 (Function.uncurry u) := hu.of_le (by norm_num)
      have hfd := ContDiff.fderiv (𝕜 := ℝ) (n := 0) (f := fun (r : ℝ) (q : Space2D) ↦ u r q)
        (g := fun _ : ℝ ↦ p) hu2 contDiff_const (by norm_num)
      exact (continuous_const (y := (ρ p)⁻¹)).smul
        ((toDual ℝ Space2D).symm.continuous.comp hfd.continuous)
    have hd := (intervalIntegral.integral_hasDerivAt_right
      (hgrad_cont.intervalIntegrable 0 t) (hgrad_cont.stronglyMeasurableAtFilter _ _)
      hgrad_cont.continuousAt).const_add (v₀ p)
    simpa only [v] using hd.deriv

end AcousticPDEs

/-! ### 2. Analytical Verifications of Section 4 Examples -/

section Section4ExactSolutions

private theorem exactWaveSol_separable (t : ℝ) (p : Space2D) :
    exactWaveSol t p =
      Real.cos (10 * Real.pi * p 0 + 1) * Real.cos (10 * Real.pi * p 1 + 2) *
        Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3) :=
  exactWaveSol_def t p

/-- Smoothness (`C^∞`) of the manufactured exact solution `exactWaveSol` from Examples 1 & 2. -/
theorem contDiff_exactWaveSol : ContDiff ℝ ∞ (Function.uncurry exactWaveSol) := by
  have h0 : ContDiff ℝ ∞ (fun x : ℝ × Space2D ↦ 10 * Real.pi * x.2 0 + 1) :=
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp
      contDiff_snd)).add contDiff_const
  have h1 : ContDiff ℝ ∞ (fun x : ℝ × Space2D ↦ 10 * Real.pi * x.2 1 + 2) :=
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp
      contDiff_snd)).add contDiff_const
  have h2 : ContDiff ℝ ∞ (fun x : ℝ × Space2D ↦ 10 * Real.pi * Real.sqrt 2 * x.1 + 3) :=
    (contDiff_const.mul contDiff_fst).add contDiff_const
  exact ((Real.contDiff_cos.comp h0).mul (Real.contDiff_cos.comp h1)).mul
    (Real.contDiff_cos.comp h2)

private theorem hasDerivAt_cos_linear (a b x : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (a * s + b)) (-a * Real.sin (a * x + b)) x := by
  have h1 := ((hasDerivAt_id' x).const_mul a).add_const b
  rw [mul_one] at h1
  convert ((Real.hasDerivAt_cos (a * x + b)).comp x h1) using 1
  · rfl
  · ring

private theorem iteratedDeriv_two_cos_linear (a b x : ℝ) :
    iteratedDeriv 2 (fun s ↦ Real.cos (a * s + b)) x =
      -(a ^ 2) * Real.cos (a * x + b) := by
  have hd1 : deriv (fun s ↦ Real.cos (a * s + b)) =
      fun s ↦ -a * Real.sin (a * s + b) :=
    funext fun s ↦ (hasDerivAt_cos_linear a b s).deriv
  have hd2 : HasDerivAt (fun s ↦ -a * Real.sin (a * s + b))
      (-(a ^ 2) * Real.cos (a * x + b)) x := by
    have h1 := ((hasDerivAt_id' x).const_mul a).add_const b
    rw [mul_one] at h1
    convert ((Real.hasDerivAt_sin (a * x + b)).comp x h1).const_mul (-a) using 1
    · rfl
    · ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv]

private theorem partialX_exactWaveSol (t : ℝ) (p : Space2D) :
    partialX (exactWaveSol t) p =
      -(10 * Real.pi) * Real.sin (10 * Real.pi * p 0 + 1) *
        Real.cos (10 * Real.pi * p 1 + 2) *
        Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3) := by
  have h0 := (hasDerivAt_cos_linear (10 * Real.pi) 1 (p 0)).comp_hasFDerivAt p
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have h1 := (hasDerivAt_cos_linear (10 * Real.pi) 2 (p 1)).comp_hasFDerivAt p
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hmul := (h0.mul h1).mul_const (Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3))
  have heq : exactWaveSol t = fun q ↦
      ((fun s ↦ Real.cos (10 * Real.pi * s + 1)) ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) *
       (fun s ↦ Real.cos (10 * Real.pi * s + 2)) ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1))
        q * Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3) :=
    funext fun q ↦ exactWaveSol_def t q
  rw [partialX_def, heq, hmul.fderiv]
  simp only [smul_apply, add_apply, Function.comp_apply, PiLp.proj_apply, eX_zero, eX_one,
    smul_eq_mul]
  ring

private theorem partialY_exactWaveSol (t : ℝ) (p : Space2D) :
    partialY (exactWaveSol t) p =
      -(10 * Real.pi) * Real.cos (10 * Real.pi * p 0 + 1) *
        Real.sin (10 * Real.pi * p 1 + 2) *
        Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3) := by
  have h0 := (hasDerivAt_cos_linear (10 * Real.pi) 1 (p 0)).comp_hasFDerivAt p
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have h1 := (hasDerivAt_cos_linear (10 * Real.pi) 2 (p 1)).comp_hasFDerivAt p
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hmul := (h0.mul h1).mul_const (Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3))
  have heq : exactWaveSol t = fun q ↦
      ((fun s ↦ Real.cos (10 * Real.pi * s + 1)) ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) *
       (fun s ↦ Real.cos (10 * Real.pi * s + 2)) ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1))
        q * Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3) :=
    funext fun q ↦ exactWaveSol_def t q
  rw [partialY_def, heq, hmul.fderiv]
  simp only [smul_apply, add_apply, Function.comp_apply, PiLp.proj_apply, eY_zero, eY_one,
    smul_eq_mul]
  ring

private theorem laplacian_exactWaveSol (t : ℝ) (p : Space2D) :
    Δ (exactWaveSol t) p = -(2 * (10 * Real.pi) ^ 2) * exactWaveSol t p := by
  have hct : ContDiffAt ℝ 2 (exactWaveSol t) p :=
    (contDiff_exactWaveSol.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by norm_num)
  rw [laplacian_eq_secondPartialX_add_secondPartialY hct, secondPartialX_def, secondPartialY_def]
  have hpx : partialX (exactWaveSol t) = fun q ↦
      -(10 * Real.pi) * Real.sin (10 * Real.pi * q 0 + 1) *
        Real.cos (10 * Real.pi * q 1 + 2) *
        Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3) :=
    funext (partialX_exactWaveSol t)
  have hpy : partialY (exactWaveSol t) = fun q ↦
      -(10 * Real.pi) * Real.cos (10 * Real.pi * q 0 + 1) *
        Real.sin (10 * Real.pi * q 1 + 2) *
        Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3) :=
    funext (partialY_exactWaveSol t)
  have hdx : HasDerivAt (fun s ↦ Real.sin (10 * Real.pi * s + 1))
      ((10 * Real.pi) * Real.cos (10 * Real.pi * p 0 + 1)) (p 0) := by
    have h1 := ((hasDerivAt_id' (p 0)).const_mul (10 * Real.pi)).add_const 1
    rw [mul_one] at h1
    convert (Real.hasDerivAt_sin (10 * Real.pi * p 0 + 1)).comp (p 0) h1 using 1
    · rfl
    · ring
  have hdy : HasDerivAt (fun s ↦ Real.sin (10 * Real.pi * s + 2))
      ((10 * Real.pi) * Real.cos (10 * Real.pi * p 1 + 2)) (p 1) := by
    have h1 := ((hasDerivAt_id' (p 1)).const_mul (10 * Real.pi)).add_const 2
    rw [mul_one] at h1
    convert (Real.hasDerivAt_sin (10 * Real.pi * p 1 + 2)).comp (p 1) h1 using 1
    · rfl
    · ring
  have hf_x : fderiv ℝ (partialX (exactWaveSol t)) p eX =
      -((10 * Real.pi) ^ 2) * exactWaveSol t p := by
    have hx0 := (hdx.const_mul (-(10 * Real.pi))).comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
    have hy0 := (hasDerivAt_cos_linear (10 * Real.pi) 2 (p 1)).comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
    have hmul := (hx0.mul hy0).mul_const (Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3))
    have hpx_eq : partialX (exactWaveSol t) = fun y ↦
        ((fun s ↦ -(10 * Real.pi) * Real.sin (10 * Real.pi * s + 1)) ∘
          ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) *
         (fun s ↦ Real.cos (10 * Real.pi * s + 2)) ∘
          ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) y *
          Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3) := by
      rw [hpx]; funext q; dsimp
    rw [hpx_eq, hmul.fderiv]
    simp only [smul_apply, add_apply, Function.comp_apply, PiLp.proj_apply, smul_eq_mul,
      eX_zero, eX_one, exactWaveSol_def]
    ring
  have hf_y : fderiv ℝ (partialY (exactWaveSol t)) p eY =
      -((10 * Real.pi) ^ 2) * exactWaveSol t p := by
    have hx0 := ((hasDerivAt_cos_linear (10 * Real.pi) 1 (p 0)).const_mul
      (-(10 * Real.pi))).comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
    have hy0 := hdy.comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
    have hmul := (hx0.mul hy0).mul_const (Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3))
    have hpy_eq : partialY (exactWaveSol t) = fun y ↦
        ((fun s ↦ -(10 * Real.pi) * Real.cos (10 * Real.pi * s + 1)) ∘
          ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) *
         (fun s ↦ Real.sin (10 * Real.pi * s + 2)) ∘
          ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)) y *
          Real.cos (10 * Real.pi * Real.sqrt 2 * t + 3) := by
      rw [hpy]; funext q; dsimp
    rw [hpy_eq, hmul.fderiv]
    simp only [smul_apply, add_apply, Function.comp_apply, PiLp.proj_apply, smul_eq_mul,
      eY_zero, eY_one, exactWaveSol_def]
    ring
  rw [hf_x, hf_y]
  ring

private theorem iteratedDeriv_two_exactWaveSol (t : ℝ) (p : Space2D) :
    iteratedDeriv 2 (fun s ↦ exactWaveSol s p) t =
      -(2 * (10 * Real.pi) ^ 2) * exactWaveSol t p := by
  have heq : (fun s ↦ exactWaveSol s p) =
      fun s ↦ (Real.cos (10 * Real.pi * p 0 + 1) * Real.cos (10 * Real.pi * p 1 + 2)) *
        Real.cos (10 * Real.pi * Real.sqrt 2 * s + 3) := funext fun s ↦ by
    rw [exactWaveSol_def]
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_two_cos_linear, exactWaveSol_def]
  have hsq : (10 * Real.pi * Real.sqrt 2) ^ 2 = 2 * (10 * Real.pi) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [hsq]
  ring

/-- Verification of Example 1: `exactWaveSol` solves the homogeneous
acoustic wave equation `\label{acoustic wave equation}` with `c = 1` (`ρ = 1`, `μ = 1`). -/
theorem isAcousticWaveSol_exactWaveSol : IsAcousticWaveSol 1 exactWaveSol := by
  intro t p
  rw [iteratedDeriv_two_exactWaveSol, laplacian_exactWaveSol]
  ring

/-- Strict positivity and bounds `1 / 2 ≤ nonConstBulkModulus p ≤ 3 / 2` for Example 2. -/
theorem nonConstBulkModulus_mem_Icc (p : Space2D) :
    nonConstBulkModulus p ∈ Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ) := by
  rw [nonConstBulkModulus_def, Set.mem_Icc]
  have h1 : |Real.cos (2 * Real.pi * p 0) * Real.cos (2 * Real.pi * p 1)| ≤ 1 := by
    rw [abs_mul]
    calc |Real.cos (2 * Real.pi * p 0)| * |Real.cos (2 * Real.pi * p 1)|
        ≤ 1 * 1 := by gcongr <;> exact Real.abs_cos_le_one _
      _ = 1 := one_mul 1
  obtain ⟨hlo, hhi⟩ := abs_le.mp h1
  constructor <;> linarith

/-- Verification of Example 2: `exactWaveSol` solves the forced variable-coefficient acoustic wave
equation `∂_t^2 u = c²(x,y) Δ u + f` with `c²(x,y) = nonConstBulkModulus` and `f = ex2Source`. -/
theorem isForcedAcousticWaveSol_exactWaveSol_ex2 :
    IsForcedAcousticWaveSol nonConstBulkModulus ex2Source exactWaveSol := by
  intro t p
  rw [iteratedDeriv_two_exactWaveSol, laplacian_exactWaveSol, nonConstBulkModulus_def,
    ex2Source_def]
  ring

/-- Smoothness (`C^∞`) of `gaussianCosSource`. -/
theorem contDiff_gaussianCosSource : ContDiff ℝ ∞ (Function.uncurry gaussianCosSource) := by
  have hexp : ContDiff ℝ ∞ (fun x : ℝ × Space2D ↦ -((x.2 0) ^ 2 + (x.2 1) ^ 2) / 2) :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.comp contDiff_snd).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp
        contDiff_snd).pow 2)).neg.div_const 2
  have hcos : ContDiff ℝ ∞ (fun x : ℝ × Space2D ↦ Real.cos x.1) :=
    Real.contDiff_cos.comp contDiff_fst
  exact (contDiff_const.mul (Real.contDiff_exp.comp hexp)).mul hcos

/-- Pointwise bound `|gaussianCosSource t p| ≤ (2π)⁻¹`. -/
theorem abs_gaussianCosSource_le (t : ℝ) (p : Space2D) :
    |gaussianCosSource t p| ≤ (2 * Real.pi)⁻¹ := by
  rw [gaussianCosSource_def, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (mul_nonneg two_pos.le Real.pi_pos.le)),
    abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-((p 0) ^ 2 + (p 1) ^ 2) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      two_pos.le)
  calc (2 * Real.pi)⁻¹ * Real.exp (-((p 0) ^ 2 + (p 1) ^ 2) / 2) * |Real.cos t|
      ≤ (2 * Real.pi)⁻¹ * 1 * 1 := by
        gcongr
        exact Real.abs_cos_le_one t
    _ = (2 * Real.pi)⁻¹ := by ring

/-- Exact spatial normalization of `gaussianCosSource`: `∫_{ℝ²} f(x, y, t) dx dy = cos t`. -/
theorem integral_gaussianCosSource (t : ℝ) :
    ∫ p : Space2D, gaussianCosSource t p = Real.cos t := by
  have hfactor : ∀ p : Space2D, gaussianCosSource t p =
      (2 * Real.pi)⁻¹ * Real.cos t *
        (Real.exp (-(1 / 2 : ℝ) * (p 0) ^ 2) * Real.exp (-(1 / 2 : ℝ) * (p 1) ^ 2)) := by
    intro p
    rw [gaussianCosSource_def, ← Real.exp_add,
      show -(1 / 2 : ℝ) * (p 0) ^ 2 + -(1 / 2 : ℝ) * (p 1) ^ 2 =
        -((p 0) ^ 2 + (p 1) ^ 2) / 2 by ring]
    ring
  simp_rw [hfactor, integral_const_mul]
  have hp1 : ∫ p : Space2D, Real.exp (-(1 / 2 : ℝ) * (p 0) ^ 2) *
        Real.exp (-(1 / 2 : ℝ) * (p 1) ^ 2) =
      ∫ x : Fin 2 → ℝ, Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) *
        Real.exp (-(1 / 2 : ℝ) * (x 1) ^ 2) := by
    simpa only [MeasurableEquiv.coe_toLp_symm] using
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).integral_comp'
        (fun x : Fin 2 → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * (x 1) ^ 2))
  have hp2 : ∫ x : Fin 2 → ℝ, Real.exp (-(1 / 2 : ℝ) * (x 0) ^ 2) *
        Real.exp (-(1 / 2 : ℝ) * (x 1) ^ 2) =
      ∫ q : ℝ × ℝ, Real.exp (-(1 / 2 : ℝ) * q.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * q.2 ^ 2) := by
    simpa only [MeasurableEquiv.piFinTwo_apply] using
      (MeasureTheory.volume_preserving_piFinTwo (fun _ ↦ ℝ)).integral_comp'
        (fun q : ℝ × ℝ ↦ Real.exp (-(1 / 2 : ℝ) * q.1 ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * q.2 ^ 2))
  have hp3 : ∫ q : ℝ × ℝ,
        Real.exp (-(1 / 2 : ℝ) * q.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * q.2 ^ 2) =
      (∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2)) *
        (∫ y : ℝ, Real.exp (-(1 / 2 : ℝ) * y ^ 2)) :=
    MeasureTheory.integral_prod_mul (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2))
      (fun y : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * y ^ 2))
  have hg : ∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2) = Real.sqrt (2 * Real.pi) := by
    rw [integral_gaussian (1 / 2 : ℝ)]
    congr 1
    ring
  rw [hp1, hp2, hp3, hg, Real.mul_self_sqrt (by positivity)]
  field_simp [Real.pi_ne_zero]

/-- Joint intended-domain non-vacuity witness: `exactWaveSol` provides a non-constant solution
jointly satisfying `IsAcousticWaveSol 1`, `IsDivergenceWaveSol 1 1`, and `IsFirstOrderAcoustic`
with an explicit velocity field `v`. -/
theorem exists_nonTrivial_firstOrder_and_divergence_sol :
    ∃ u : ℝ → Space2D → ℝ, ∃ v : ℝ → Space2D → Space2D,
      u 0 (pt2D 0 0) ≠ u 0 (pt2D (1 / 10 : ℝ) 0) ∧
      IsAcousticWaveSol 1 u ∧
      IsDivergenceWaveSol (fun _ ↦ 1) (fun _ ↦ 1) u ∧
      IsFirstOrderAcoustic (fun _ ↦ 1) (fun _ ↦ 1) u v := by
  have hdiv : IsDivergenceWaveSol (fun _ ↦ 1) (fun _ ↦ 1) exactWaveSol :=
    (isDivergenceWaveSol_const_iff_isAcousticWaveSol (ρ₀ := 1) (μ₀ := 1) (c := 1)
      (by norm_num) (fun t ↦ (contDiff_exactWaveSol.comp (contDiff_const.prodMk contDiff_id)).of_le
        (by norm_num))).mpr isAcousticWaveSol_exactWaveSol
  have hex : ∃ v₀ : Space2D → Space2D, ContDiff ℝ 1 v₀ ∧
      ∀ p, (1 : ℝ) * divergence2D v₀ p = deriv (fun s ↦ exactWaveSol s p) 0 := by
    let φ : Space2D → ℝ := fun q ↦
      Real.cos (10 * Real.pi * q 0 + 1) * Real.cos (10 * Real.pi * q 1 + 2)
    let c₀ : ℝ := (10 * Real.pi * Real.sqrt 2 * Real.sin 3) / (2 * (10 * Real.pi) ^ 2)
    let v₀ : Space2D → Space2D := fun q ↦ c₀ • ∇ φ q
    have hφ_cd : ContDiff ℝ ∞ φ :=
      (Real.contDiff_cos.comp ((contDiff_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff)).add contDiff_const)).mul
        (Real.contDiff_cos.comp ((contDiff_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff)).add contDiff_const))
    have hφ_grad : ContDiff ℝ 1 (∇ φ) := by
      have hfd : ContDiff ℝ 1 (fderiv ℝ φ) :=
        hφ_cd.fderiv_right (by simp)
      change ContDiff ℝ 1 (fun q ↦ (toDual ℝ Space2D).symm (fderiv ℝ φ q))
      exact (toDual ℝ Space2D).symm.contDiff.comp hfd
    refine ⟨v₀, (contDiff_const (c := c₀)).smul hφ_grad, fun p ↦ ?_⟩
    have hdiv_φ : divergence2D (∇ φ) p = -(2 * (10 * Real.pi) ^ 2) * φ p := by
      rw [divergence2D_gradient_eq_laplacian (hφ_cd.of_le (by norm_num)).contDiffAt]
      have hsec := laplacian_exactWaveSol 0 p
      have hcos3 : Real.cos (10 * Real.pi * Real.sqrt 2 * 0 + 3) = Real.cos 3 := by
        simp only [mul_zero, zero_add]
      have heq_w : exactWaveSol 0 = fun q ↦ Real.cos 3 * φ q := funext fun q ↦ by
        rw [exactWaveSol_def, hcos3]; simp only [φ]; ring
      have hcos3_ne : Real.cos 3 ≠ 0 := by
        have hlo : Real.pi / 2 < 3 := by linarith [Real.pi_lt_four]
        have hhi : (3 : ℝ) < Real.pi + Real.pi / 2 := by linarith [Real.pi_gt_three]
        exact (Real.cos_neg_of_pi_div_two_lt_of_lt hlo hhi).ne
      have hΔ : Δ (exactWaveSol 0) p = Real.cos 3 * Δ φ p := by
        rw [heq_w]
        have h2 : ContDiffAt ℝ 2 φ p := (hφ_cd.of_le (by norm_num)).contDiffAt
        rw [laplacian_eq_secondPartialX_add_secondPartialY (contDiffAt_const.mul h2),
          laplacian_eq_secondPartialX_add_secondPartialY h2, secondPartialX_def, secondPartialY_def]
        have hpx : partialX (fun q ↦ Real.cos 3 * φ q) = fun q ↦ Real.cos 3 * partialX φ q :=
          funext (partialX_const_mul (Real.cos 3) φ)
        have hpy : partialY (fun q ↦ Real.cos 3 * φ q) = fun q ↦ Real.cos 3 * partialY φ q :=
          funext (partialY_const_mul (Real.cos 3) φ)
        rw [hpx, hpy, ← partialX_def, ← partialY_def, partialX_const_mul, partialY_const_mul]
        change Real.cos 3 * secondPartialX φ p + Real.cos 3 * secondPartialY φ p =
          Real.cos 3 * (secondPartialX φ p + secondPartialY φ p)
        ring
      rw [hΔ, heq_w] at hsec
      exact mul_left_cancel₀ hcos3_ne (by linarith)
    have hd0 : deriv (fun s ↦ exactWaveSol s p) 0 =
        -(10 * Real.pi * Real.sqrt 2) * Real.sin 3 * φ p := by
      have heq : (fun s ↦ exactWaveSol s p) =
          fun s ↦ φ p * Real.cos (10 * Real.pi * Real.sqrt 2 * s + 3) := funext fun s ↦ by
        rw [exactWaveSol_def]
      rw [heq]
      have hd := (hasDerivAt_cos_linear (10 * Real.pi * Real.sqrt 2) 3 0).const_mul (φ p)
      convert hd.deriv using 1
      · simp only [mul_zero, zero_add]; ring
    have hdiv_v₀ : divergence2D v₀ p = c₀ * divergence2D (∇ φ) p :=
      divergence2D_const_smul c₀ (∇ φ) p
    rw [one_mul, hdiv_v₀, hdiv_φ, hd0]
    dsimp only [c₀]
    field_simp [Real.pi_ne_zero]
  obtain ⟨v₀, hv₀, hinit⟩ := hex
  obtain ⟨v, hv⟩ := exists_isFirstOrderAcoustic_of_isDivergenceWaveSol
    (μ := fun _ ↦ 1) (ρ := fun _ ↦ 1) contDiff_const (fun _ ↦ one_ne_zero)
    (contDiff_exactWaveSol.of_le (by norm_num)) hdiv hv₀ hinit
  refine ⟨exactWaveSol, v, ?_, isAcousticWaveSol_exactWaveSol, hdiv, hv⟩
  rw [exactWaveSol_def, exactWaveSol_def]
  simp only [pt2D_zero, pt2D_one, mul_zero, zero_add]
  have hcos10 : Real.cos (10 * Real.pi * (1 / 10 : ℝ) + 1) = -Real.cos 1 := by
    rw [show 10 * Real.pi * (1 / 10 : ℝ) + 1 = 1 + Real.pi by ring, Real.cos_add_pi]
  rw [hcos10]
  have h1 : 0 < Real.cos 1 :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have h2 : Real.cos 2 < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_lt_four])
      (by linarith [Real.pi_gt_three])
  have h3 : Real.cos 3 < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_lt_four])
      (by linarith [Real.pi_gt_three])
  have h23 : 0 < Real.cos 2 * Real.cos 3 := mul_pos_of_neg_of_neg h2 h3
  have hpos : 0 < Real.cos 1 * Real.cos 2 * Real.cos 3 := by
    rw [mul_assoc]; exact mul_pos h1 h23
  linarith

end Section4ExactSolutions

end

end Papers.arxiv_2411_12443
