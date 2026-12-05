module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "Stability
   of the Poincaré–Korn Inequality", arXiv:2405.01441, https://arxiv.org/abs/2405.01441, DOI:
   https://doi.org/10.1007/s00205-025-02127-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01441.MomentAssumption
public import Papers.arxiv_2405_01441.SteinRegularity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Centered Stein Test Function, Sharp Regularity Bounds, and Three Erratum Witnesses

Centered test function $g$, Barbour solution $\varphi_g$, moment-difference invariance, sharp
regularity bounds (`main.tex` lines 495--533), and counterexamples to the three source discrepancies
(`main.tex:506, 527, 531`) for Thomas A. Courtade and Max Fathi, *Stability of the Poincaré--Korn
inequality* (`arXiv:2405.01441v1`), proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

universe u

private abbrev ouPt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (x z : E) : E :=
  Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • z

section CenteredDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Repaired centered test function $g(x) = f(x) - \langle \varphi_f(0), x \rangle -
\langle D\varphi_f(0) x, x \rangle$ corresponding to $Q = 2 D\varphi_f(0)$ (`main.tex:506--510`).
-/
def centeredTestFn (f : E → ℝ) (x : E) : ℝ :=
  f x - ⟪barbourSol f 0, x⟫_ℝ - ⟪fderiv ℝ (barbourSol f) 0 x, x⟫_ℝ

/-- Definitional unfolding of `centeredTestFn`. -/
theorem centeredTestFn_def (f : E → ℝ) (x : E) :
    centeredTestFn f x = f x - ⟪barbourSol f 0, x⟫_ℝ - ⟪fderiv ℝ (barbourSol f) 0 x, x⟫_ℝ := by
  rfl

private lemma clm_apply_coord {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (A x) i = ∑ j : Fin n, x j * (A (EuclideanSpace.single j (1 : ℝ))) i := by
  have hx : x = ∑ j : Fin n, x j • EuclideanSpace.single j (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' x).symm
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (A x) = _
  conv_lhs => rw [hx, map_sum, map_sum]
  simp [map_smul, smul_eq_mul]

/-- Repaired matrix expansion $g(x) = f(x) - a^T x - \frac{1}{2} x^T Q x$ on
`EuclideanSpace ℝ (Fin n)` with $a = \varphi_f(0)$ and $Q_{ij} = 2 [D\varphi_f(0)]_{ij}$. -/
theorem centeredTestFn_eq_matrix {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    let a : EuclideanSpace ℝ (Fin n) := barbourSol f 0
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
      2 * (fderiv ℝ (barbourSol f) 0 (EuclideanSpace.single j (1 : ℝ))) i
    centeredTestFn f x = f x - (a.ofLp ⬝ᵥ x.ofLp) - (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ Q.mulVec x.ofLp) := by
  intro a Q; rw [centeredTestFn_def, show ⟪a, x⟫_ℝ = a.ofLp ⬝ᵥ x.ofLp by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]]
  congr 1; rw [PiLp.inner_apply]; dsimp only [Q, dotProduct, Matrix.mulVec]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [clm_apply_coord (fderiv ℝ (barbourSol f) 0) x i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Centered Barbour solution $\varphi_g(x) = \varphi_f(x) - \varphi_f(0) - D\varphi_f(0) x$. -/
def barbourCenteredSol (f : E → ℝ) (x : E) : E :=
  barbourSol f x - barbourSol f 0 - fderiv ℝ (barbourSol f) 0 x

/-- Definitional unfolding of `barbourCenteredSol`. -/
theorem barbourCenteredSol_def (f : E → ℝ) (x : E) :
    barbourCenteredSol f x = barbourSol f x - barbourSol f 0 - fderiv ℝ (barbourSol f) 0 x := by
  rfl

@[simp] theorem barbourCenteredSol_zero (f : E → ℝ) : barbourCenteredSol f 0 = 0 := by
  simp [barbourCenteredSol_def]

/-- Smoothness `ContDiff ℝ 2 (centeredTestFn f)` for `f ∈ C²`. -/
theorem centeredTestFn_contDiff {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (centeredTestFn f) := (hf.sub (innerSL ℝ (barbourSol f 0)).contDiff).sub
  ((fderiv ℝ (barbourSol f) 0).contDiff.inner ℝ contDiff_id)

end CenteredDefs

section CenteredPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma contDiff_one_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) :=
  (((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).contDiff.comp
    (hf.fderiv_right (m := 1) (by decide)))

private lemma gradient_centeredTestFn {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∃ M, ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) :
    gradient (centeredTestFn f) =
      fun y ↦ gradient f y - (barbourSol f 0 + ((2 : ℝ) • fderiv ℝ (barbourSol f) 0) y) := by
  obtain ⟨_, hadj, _, _⟩ := barbourSol_stein_pde hf hH
  let A := fderiv ℝ (barbourSol f) 0; refine gradient_eq fun y ↦ ?_
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  refine (((hf.differentiable (by decide) y).hasGradientAt.hasFDerivAt).sub
    ((((innerSL ℝ (barbourSol f 0)).hasFDerivAt).add ((A.hasFDerivAt (x := y)).inner ℝ
      (hasFDerivAt_id y))).congr_fderiv ?_)).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ by dsimp [centeredTestFn, A]; ring)
  ext w; have hsym : ⟪A w, y⟫_ℝ = ⟪w, A y⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right A w y).symm.trans (by rw [hadj 0])
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_apply, real_inner_smul_left, inner_add_left]
  rw [hsym, real_inner_comm w (A y)]; ring

/-- Boundedness of the Hilbert--Schmidt Hessian of `centeredTestFn f` when `f ∈ C²` has bounded
Hessian. -/
theorem centeredTestFn_hessian_bounded {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∃ M, ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) :
    ∃ M', ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient (centeredTestFn f)) y) ≤ M' := by
  obtain ⟨M, hM⟩ := hH; let A := fderiv ℝ (barbourSol f) 0
  refine ⟨2 * M + 8 * TauCeti.PDE.eucHsSq A, fun y ↦ ?_⟩
  rw [show fderiv ℝ (gradient (centeredTestFn f)) y = fderiv ℝ (gradient f) y + (-((2 : ℝ) • A))
    by rw [gradient_centeredTestFn hf ⟨M, hM⟩]
       exact ((((contDiff_one_gradient hf).differentiable one_ne_zero y).hasFDerivAt).sub (by
         simpa using ((2 : ℝ) • A).hasFDerivAt.const_add (barbourSol f 0) : HasFDerivAt
           (fun x ↦ barbourSol f 0 + ((2 : ℝ) • A) x) ((2 : ℝ) • A) y)).fderiv.trans
         (sub_eq_add_neg _ _)]
  refine (TauCeti.PDE.eucHsSq_add_le _ _).trans ?_
  rw [TauCeti.PDE.hsNormSq_neg, TauCeti.PDE.hsNormSq_smul]; nlinarith [hM y]

private lemma barbourGen_affine_slices (a : E) (L : E →L[ℝ] E) (x : E) :
    (∀ t : ℝ, Integrable (fun z ↦ a + L (ouPt t x z)) (stdGaussian E) ∧
      ∫ z, (a + L (ouPt t x z)) ∂stdGaussian E = a + Real.exp (-t) • L x) ∧
      IntegrableOn (fun t : ℝ ↦ Real.exp (-t) • (a + Real.exp (-t) • L x)) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) • (a + Real.exp (-t) • L x) = a + (1 / 2 : ℝ) • L x := by
  have hz := (isProbIsotropicMeasure_stdGaussian E).isCenteredMeasure
  have hst (t : ℝ) : Real.exp (-t) • (a + Real.exp (-t) • L x) =
      Real.exp (-t) • a + Real.exp (-(2 * t)) • L x := by
    rw [smul_add, smul_smul, ← Real.exp_add, show -t + -t = -(2 * t) by ring]
  have hc : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) • a) (Ioi 0) volume :=
    IntegrableOn.congr_fun ((integrableOn_exp_neg_c_Ioi zero_lt_one).smul_const a)
      (fun _ _ ↦ by simp) measurableSet_Ioi
  have hl := (integrableOn_exp_neg_c_Ioi (by norm_num : (0 : ℝ) < 2)).smul_const (L x)
  refine ⟨fun t ↦ ?_, (hc.add hl).congr_fun (fun t _ ↦ (hst t).symm) measurableSet_Ioi, ?_⟩
  · have hσL : Integrable (fun z : E ↦ (Real.sqrt (1 - Real.exp (-2 * t)) • L) z)
        (stdGaussian E) := (Real.sqrt (1 - Real.exp (-2 * t)) • L).integrable_comp hz.integrable_id
    simp_rw [show ∀ z : E, a + L (ouPt t x z) =
        (a + Real.exp (-t) • L x) + (Real.sqrt (1 - Real.exp (-2 * t)) • L) z from
      fun z ↦ by simp [ouPt, map_add, map_smul, add_assoc]]
    have hm : ∫ z : E, (Real.sqrt (1 - Real.exp (-2 * t)) • L) z ∂stdGaussian E = 0 := by
      simpa [hz.integral_id] using
        (Real.sqrt (1 - Real.exp (-2 * t)) • L).integral_comp_comm hz.integrable_id
    exact ⟨(integrable_const _).add hσL, by
      rw [integral_add (integrable_const _) hσL, integral_const, hm]; simp⟩
  · simp_rw [hst]; rw [integral_add hc hl, integral_smul_const, integral_smul_const,
      show (fun t : ℝ ↦ Real.exp (-t)) = fun t ↦ Real.exp (-(1 * t)) by ext t; simp,
      integral_exp_neg_c_Ioi zero_lt_one, integral_exp_neg_c_Ioi (by norm_num)]; norm_num

/-- Identification `barbourCenteredSol f = barbourSol (centeredTestFn f)` (`main.tex:518`). -/
theorem barbourCenteredSol_eq_barbourSol_centeredTestFn {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∃ M, ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) :
    barbourCenteredSol f = barbourSol (centeredTestFn f) := by
  obtain ⟨M, hM⟩ := hH; have hgc := (contDiff_one_gradient hf).continuous
  have hg_poly : ∀ y, ‖gradient f y‖ ≤ (‖gradient f 0‖ + Real.sqrt M) * (1 + ‖y‖) ^ 1 := fun y ↦
    by rw [pow_one]; nlinarith [norm_gradient_le_of_eucHsSq_le hf hM y,
      norm_nonneg (gradient f 0), Real.sqrt_nonneg M, norm_nonneg y]
  ext x; have hint_t1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) • ∫ z,
      gradient f (ouPt t x z) ∂stdGaussian E) (Ioi 0) volume := by
    simpa [ouPt] using integrableOn_barbourGen_of_poly zero_lt_one hgc (by positivity) hg_poly x
  obtain ⟨haff_z, hint_t2, haff_int⟩ :=
    barbourGen_affine_slices (barbourSol f 0) ((2 : ℝ) • fderiv ℝ (barbourSol f) 0) x
  have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-t) • ∫ z, gradient (centeredTestFn f)
      (ouPt t x z) ∂stdGaussian E) = ∫ t in Ioi (0 : ℝ), (Real.exp (-t) • ∫ z,
      gradient f (ouPt t x z) ∂stdGaussian E - Real.exp (-t) • (barbourSol f 0 +
        Real.exp (-t) • ((2 : ℝ) • fderiv ℝ (barbourSol f) 0) x)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ by
      have hf_z := (integrable_gaussian_poly_slice hgc (by positivity) hg_poly ht.le x).1
      rw [gradient_centeredTestFn hf ⟨M, hM⟩]; dsimp only
      rw [integral_sub hf_z (haff_z t).1, (haff_z t).2, smul_sub]
  rw [barbourCenteredSol_def, barbourSol_def (centeredTestFn f) x, hcongr,
    integral_sub hint_t1 hint_t2, ← barbourSol_def, haff_int]
  simp only [smul_apply, smul_smul]; norm_num; abel

/-- First Fréchet derivative `fderiv ℝ (barbourCenteredSol f) x = Dφ_f(x) - Dφ_f(0)`. -/
theorem fderiv_barbourCenteredSol {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∃ M, ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) (x : E) :
    fderiv ℝ (barbourCenteredSol f) x = fderiv ℝ (barbourSol f) x - fderiv ℝ (barbourSol f) 0 := by
  obtain ⟨hcd2, _, _, _⟩ := barbourSol_stein_pde hf hH
  rw [show barbourCenteredSol f = fun y ↦ barbourSol f y - barbourSol f 0 -
      fderiv ℝ (barbourSol f) 0 y from funext fun y ↦ barbourCenteredSol_def f y]
  exact (((hcd2.differentiable (by decide) x).hasFDerivAt.sub_const _).sub
    (fderiv ℝ (barbourSol f) 0).hasFDerivAt).fderiv

/-- Zero derivative at the origin `fderiv ℝ (barbourCenteredSol f) 0 = 0`
(`main.tex:522`). -/
theorem fderiv_barbourCenteredSol_zero {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∃ M, ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) :
    fderiv ℝ (barbourCenteredSol f) 0 = 0 := by rw [fderiv_barbourCenteredSol hf hH 0, sub_self]

/-- Second Fréchet derivative equality `D² φ_g(x) = D² φ_f(x)` (`main.tex:522`). -/
theorem fderiv_fderiv_barbourCenteredSol {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∃ M, ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) (x : E) :
    fderiv ℝ (fderiv ℝ (barbourCenteredSol f)) x = fderiv ℝ (fderiv ℝ (barbourSol f)) x := by
  obtain ⟨hcd2, _, _, _⟩ := barbourSol_stein_pde hf hH
  rw [show fderiv ℝ (barbourCenteredSol f) = fun y ↦ fderiv ℝ (barbourSol f) y -
      fderiv ℝ (barbourSol f) 0 from funext fun y ↦ fderiv_barbourCenteredSol hf hH y]
  exact (((hcd2.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero
    x).hasFDerivAt.sub_const _).fderiv

/-- **Centered Stein PDE and boundary data** (`main.tex:514, 522`). -/
theorem barbourCenteredSol_stein_pde {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∃ M, ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) :
    ContDiff ℝ 2 (barbourCenteredSol f) ∧ barbourCenteredSol f 0 = 0 ∧
      fderiv ℝ (barbourCenteredSol f) 0 = 0 ∧
      (∀ x, fderiv ℝ (fderiv ℝ (barbourCenteredSol f)) x = fderiv ℝ (fderiv ℝ (barbourSol f)) x) ∧
      (∀ x, centeredTestFn f x - ∫ z, centeredTestFn f z ∂stdGaussian E =
        ⟪x, barbourCenteredSol f x⟫_ℝ -
          LinearMap.trace ℝ E (fderiv ℝ (barbourCenteredSol f) x).toLinearMap) := by
  obtain ⟨hsol_cd, _, _, hpde⟩ :=
    barbourSol_stein_pde (centeredTestFn_contDiff hf) (centeredTestFn_hessian_bounded hf hH)
  rw [← barbourCenteredSol_eq_barbourSol_centeredTestFn hf hH] at hsol_cd hpde
  exact ⟨hsol_cd, barbourCenteredSol_zero f, fderiv_barbourCenteredSol_zero hf hH,
    fderiv_fderiv_barbourCenteredSol hf hH, hpde⟩

end CenteredPDE

section MomentMatching

/-- Moment-difference invariance (`main.tex:567`): under
`MomentAssumption μ`, replacing $f$ by `centeredTestFn f` preserves $\int (\cdot)\,d\mu -
\int (\cdot)\,d\gamma$. -/
theorem integral_sub_centeredTestFn_eq {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : MomentAssumption μ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∃ M, ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ M) :
    ∫ x, centeredTestFn f x ∂μ - ∫ x, centeredTestFn f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) =
      ∫ x, f x ∂μ - ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  let a := barbourSol f 0; let A := fderiv ℝ (barbourSol f) 0
  have hint_fn (ν : Measure (EuclideanSpace ℝ (Fin n))) (hν : MomentAssumption ν) :
      ∫ x, centeredTestFn f x ∂ν =
        ∫ x, f x ∂ν - ∑ i : Fin n, (A (EuclideanSpace.single i (1 : ℝ))) i := by
    have _ := hν.isProbabilityMeasure; obtain ⟨M, hM⟩ := hH
    have h2 := (memLp_two_iff_integrable_sq_norm hν.memLp_id_two.aestronglyMeasurable).mp
      hν.memLp_id_two
    have hf_int : Integrable f ν := (((integrable_const |f 0|).add
      (hν.integrable_id.norm.const_mul ‖gradient f 0‖)).add (h2.const_mul
        ((1 / 2) * (Real.sqrt M + 1)))).mono' hf.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_le_quadratic_of_eucHsSq_le hf hM x)
    have ha_int : Integrable (fun x ↦ ⟪a, x⟫_ℝ) ν := (innerSL ℝ a).integrable_comp hν.integrable_id
    have hexp (x : EuclideanSpace ℝ (Fin n)) : ⟪A x, x⟫_ℝ =
        ∑ i : Fin n, ∑ j : Fin n, (A (EuclideanSpace.single j (1 : ℝ))) i * (x j * x i) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      rw [clm_apply_coord A x i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hq_s (i : Fin n) : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin n, (A (EuclideanSpace.single j (1 : ℝ))) i * (x j * x i)) ν :=
      integrable_finsetSum Finset.univ fun j _ ↦ (hν.integrable_mul_eval j i).const_mul _
    have hq_int : Integrable (fun x ↦ ⟪A x, x⟫_ℝ) ν := by
      simp_rw [hexp]; exact integrable_finsetSum Finset.univ fun i _ ↦ hq_s i
    have hq_mean : ∫ x, ⟪A x, x⟫_ℝ ∂ν = ∑ i : Fin n, (A (EuclideanSpace.single i (1 : ℝ))) i := by
      simp_rw [hexp]; rw [integral_finsetSum Finset.univ fun i _ ↦ hq_s i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hν.integrable_mul_eval j i).const_mul _]
      simp [integral_const_mul, hν.integral_mul_eval]
    have hfa_int : Integrable (fun x ↦ f x - ⟪a, x⟫_ℝ) ν := hf_int.sub ha_int
    have ha_zero : ∫ x, ⟪a, x⟫_ℝ ∂ν = 0 := by
      simpa [real_inner_comm] using hν.isCenteredMeasure.integral_inner a
    simp_rw [centeredTestFn_def]
    rw [integral_sub hfa_int hq_int, integral_sub hf_int ha_int, ha_zero, hq_mean, sub_zero]
  rw [hint_fn μ hμ, hint_fn _ (momentAssumption_stdGaussian n)]; ring

end MomentMatching

section RegularityBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma multilinearHsSq_curryFin1_symm (L : E →L[ℝ] E) :
    multilinearHsSq ((continuousMultilinearCurryFin1 ℝ E E).symm L) = TauCeti.PDE.eucHsSq L := by
  let e := stdOrthonormalBasis ℝ E; rw [multilinearHsSq_def,
    TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis e L,
    ← (Equiv.funUnique (Fin 1) (Fin (Module.finrank ℝ E))).symm.sum_comp]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [continuousMultilinearCurryFin1_symm_apply]; simp [e]

/-- Hilbert--Schmidt bound $\|D\varphi_f(x)\|_{\mathrm{HS}}^2 \le \frac{1}{4}$
(`main.tex:502`). -/
theorem eucHsSq_fderiv_barbourSol_le {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1) (x : E) :
    TauCeti.PDE.eucHsSq (fderiv ℝ (barbourSol f) x) ≤ (1 / 2 : ℝ) ^ 2 := by
  let toM := (continuousMultilinearCurryFin1 ℝ E E).symm.toLinearIsometry.toContinuousLinearMap
  have hdG_c := (contDiff_one_gradient hf).continuous_fderiv one_ne_zero
  have hdG_p : ∀ y, ‖fderiv ℝ (gradient f) y‖ ≤ (1 : ℝ) * (1 + ‖y‖) ^ 0 := fun y ↦ by
    simpa using norm_fderiv_gradient_le_of_eucHsSq_le hH y
  let B (t : ℝ) : E →L[ℝ] E := ∫ z, fderiv ℝ (gradient f) (ouPt t x z) ∂stdGaussian E
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hint_t : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t) • B t) (Ioi 0) volume := by
    simpa [B, ouPt, neg_mul] using integrableOn_barbourGen_of_poly h2 hdG_c zero_le_one hdG_p x
  have hpt_hs (t : ℝ) (ht : 0 ≤ t) :
      multilinearHsNorm (toM (Real.exp (-2 * t) • B t)) ≤ Real.exp (-(2 * t)) := by
    have hB_int := (integrable_gaussian_poly_slice hdG_c zero_le_one hdG_p ht x).1
    have hpt_z (z : E) : multilinearHsNorm (toM (fderiv ℝ (gradient f) (ouPt t x z))) ≤ 1 := by
      dsimp [toM]; rw [multilinearHsNorm_def, multilinearHsSq_curryFin1_symm]
      exact Real.sqrt_le_one.mpr (hH _)
    have hint_nz : Integrable (fun z ↦ multilinearHsNorm (toM (fderiv ℝ (gradient f)
        (ouPt t x z)))) (stdGaussian E) := (integrable_const (1 : ℝ)).mono'
      (continuous_multilinearHsNorm.comp_aestronglyMeasurable
        (toM.integrable_comp hB_int).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (multilinearHsNorm_nonneg _)]; exact hpt_z z)
    have hBt : multilinearHsNorm (toM (B t)) ≤ 1 := by
      rw [← toM.integral_comp_comm hB_int]
      exact (multilinearHsNorm_integral_le (toM.integrable_comp hB_int) hint_nz).trans
        ((integral_mono hint_nz (integrable_const (1 : ℝ)) hpt_z).trans_eq (by simp))
    rw [map_smul, multilinearHsNorm_smul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hBt (Real.exp_pos _).le).trans_eq (by ring_nf)
  have hint_hs : IntegrableOn (fun t : ℝ ↦ multilinearHsNorm (toM (Real.exp (-2 * t) • B t)))
      (Ioi 0) volume := (integrableOn_exp_neg_c_Ioi h2).mono'
    (continuous_multilinearHsNorm.comp_aestronglyMeasurable
      (toM.integrable_comp hint_t).aestronglyMeasurable)
    (by filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        rw [Real.norm_of_nonneg (multilinearHsNorm_nonneg _)]; exact hpt_hs t ht.le)
  obtain ⟨_, _, hfderiv_eq, _⟩ := barbourSol_stein_pde hf ⟨1, hH⟩
  have hnorm_le : multilinearHsNorm (toM (fderiv ℝ (barbourSol f) x)) ≤ 1 / 2 := by
    rw [hfderiv_eq x, ← toM.integral_comp_comm hint_t]
    exact (multilinearHsNorm_integral_le (toM.integrable_comp hint_t) hint_hs).trans
      ((setIntegral_mono_on hint_hs (integrableOn_exp_neg_c_Ioi h2) measurableSet_Ioi
        fun t ht ↦ hpt_hs t ht.le).trans_eq (by rw [integral_exp_neg_c_Ioi h2]; norm_num))
  simpa [toM, sq_multilinearHsNorm, multilinearHsSq_curryFin1_symm] using
    pow_le_pow_left₀ (multilinearHsNorm_nonneg _) hnorm_le 2

/-- Operator-norm bound $\|D\varphi_f(x)\| \le \frac{1}{2}$ (`main.tex:502`). -/
theorem norm_fderiv_barbourSol_le_half {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1) (x : E) :
    ‖fderiv ℝ (barbourSol f) x‖ ≤ 1 / 2 := by
  nlinarith [(TauCeti.PDE.opNorm_sq_le_eucHsSq _).trans (eucHsSq_fderiv_barbourSol_le hf hH x),
    norm_nonneg (fderiv ℝ (barbourSol f) x)]

/-- Repaired first-derivative bound $\|D\varphi_g(x)\| \le \|x\|$ (`main.tex:527`). -/
theorem norm_fderiv_barbourCenteredSol_le {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1) (x : E) :
    ‖fderiv ℝ (barbourCenteredSol f) x‖ ≤ ‖x‖ := by
  obtain ⟨hcd2, _, _, _⟩ := barbourSol_stein_pde hf ⟨1, hH⟩
  have hf_hs : ∀ y, multilinearHsNorm (iteratedFDeriv ℝ 2 f y) ≤ 1 := fun y ↦ by
    rw [multilinearHsNorm_def, multilinearHsSq_iteratedFDeriv_two_scalar hf y]
    exact Real.sqrt_le_one.mpr (hH y)
  have h2_le (y : E) : ‖fderiv ℝ (fderiv ℝ (barbourSol f)) y‖ ≤ 1 := by
    have hm := (norm_le_multilinearHsNorm _).trans ((multilinearHsNorm_iteratedFDeriv_barbourSol_le
      (by decide) hf ⟨1, hf_hs⟩ y).trans (ciSup_le hf_hs))
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at hm
  rw [fderiv_barbourCenteredSol hf ⟨1, hH⟩ x]
  simpa using convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦
    (hcd2.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero y) (fun y _ ↦ h2_le y)
    (mem_univ (0 : E)) (mem_univ x)

/-- Coordinatewise gradient bound $\|\nabla\langle \varphi_g(x), e \rangle\| \le \|x\|$ for
$\|e\| \le 1$ (`main.tex:527`). -/
theorem norm_gradient_barbourCenteredSol_coord_le {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1) (x : E) {e : E} (he : ‖e‖ ≤ 1) :
    ‖gradient (fun y ↦ ⟪barbourCenteredSol f y, e⟫_ℝ) x‖ ≤ ‖x‖ := by
  obtain ⟨hcd, _, _, _, _⟩ := barbourCenteredSol_stein_pde hf ⟨1, hH⟩
  have hfd := ((innerSL ℝ e).hasFDerivAt.comp x
    (hcd.differentiable (by decide) x).hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ real_inner_comm e _) |>.fderiv
  rw [show ‖gradient (fun y ↦ ⟪barbourCenteredSol f y, e⟫_ℝ) x‖ =
      ‖fderiv ℝ (fun y ↦ ⟪barbourCenteredSol f y, e⟫_ℝ) x‖ by simp [gradient], hfd]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_; rw [innerSL_apply_norm]
  simpa using mul_le_mul he (norm_fderiv_barbourCenteredSol_le hf hH x) (norm_nonneg _) zero_le_one

/-- Repaired sharp linear growth bound $\|\varphi_g(x)\| \le \|x\|$ (`main.tex:527`). -/
theorem norm_barbourCenteredSol_le {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1) (x : E) :
    ‖barbourCenteredSol f x‖ ≤ ‖x‖ := by
  obtain ⟨hcd2, _, _, _⟩ := barbourSol_stein_pde hf ⟨1, hH⟩
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hcd2.differentiable
    (by decide) y) (fun y _ ↦ norm_fderiv_barbourSol_le_half hf hH y) (mem_univ (0 : E))
    (mem_univ x)
  have hlin : ‖fderiv ℝ (barbourSol f) 0 x‖ ≤ (1 / 2 : ℝ) * ‖x‖ :=
    ((fderiv ℝ (barbourSol f) 0).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_barbourSol_le_half hf hH 0) (norm_nonneg x))
  rw [sub_zero] at hmvt; rw [barbourCenteredSol_def]; exact (norm_sub_le _ _).trans (by linarith)

/-- Quadratic growth estimate $\|\varphi_g(x)\| \le \frac{1}{2}\|x\|^2$ (`main.tex:531`). -/
theorem norm_barbourCenteredSol_le_half_sq {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hH : ∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1) (x : E) :
    ‖barbourCenteredSol f x‖ ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  obtain ⟨hcd, h0, _, _, _⟩ := barbourCenteredSol_stein_pde hf ⟨1, hH⟩
  have hcont : Continuous fun t : ℝ ↦ fderiv ℝ (barbourCenteredSol f) (t • x) x :=
    ((hcd.continuous_fderiv (by decide)).comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const
  rw [show barbourCenteredSol f x = ∫ t in (0 : ℝ)..1, fderiv ℝ (barbourCenteredSol f) (t • x) x
    by simpa [h0] using (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun t _ ↦ (hcd.differentiable (by decide) (t • x)).hasFDerivAt.comp_hasDerivAt t
        (by simpa using (hasDerivAt_id t).smul_const x)) (hcont.intervalIntegrable 0 1)).symm]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one (hcont.norm.intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ t * ‖x‖ ^ 2).intervalIntegrable 0 1) fun t ht ↦
      ((fderiv ℝ (barbourCenteredSol f) (t • x)).le_opNorm x).trans ((mul_le_mul_of_nonneg_right
        (norm_fderiv_barbourCenteredSol_le hf hH (t • x)) (norm_nonneg x)).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg ht.1]; ring))).trans_eq
      (by rw [intervalIntegral.integral_mul_const, integral_id]; norm_num))

end RegularityBounds

section ErrataWitnesses

private lemma stdGaussian_map_neg (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (stdGaussian E).map (fun z : E ↦ -z) = stdGaussian E := by
  have h := stdGaussian_map_linear_combination (E := E) (a := (-1 : ℝ)) (b := 0) (by norm_num)
  rwa [show (fun p : E × E ↦ (-1 : ℝ) • p.1 + (0 : ℝ) • p.2) = (fun z : E ↦ -z) ∘ Prod.fst
    from by ext p; simp, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul] at h

private lemma eq_zero_of_neg_eq_vec {W : Type*} [AddCommGroup W] [Module ℝ W]
    {w : W} (h : -w = w) : w = 0 := by
  have h2 : (2 : ℝ) • w = 0 := by rw [two_smul]; nth_rw 1 [← h]; exact neg_add_cancel w
  simpa using congrArg ((2 : ℝ)⁻¹ • ·) h2

private lemma barbourSol_neg_of_gradient_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hodd : ∀ y, gradient f (-y) = -gradient f y) (x : E) :
    barbourSol f (-x) = -barbourSol f x := by
  have hgc := (contDiff_one_gradient hf).continuous
  rw [barbourSol_def, barbourSol_def, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; rw [← smul_neg, ← integral_neg]
  have hmap := integral_map (μ := stdGaussian E) (φ := fun z : E ↦ -z) (by fun_prop)
    (f := fun w ↦ gradient f (ouPt t (-x) w)) (hgc.comp (by fun_prop)).aestronglyMeasurable
  rw [stdGaussian_map_neg E] at hmap; congr 1; rw [hmap]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [ouPt, smul_neg, ← neg_add, hodd])

private lemma radial_grad_hess {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E} (hv : ‖v‖ = 1) {h h' h'' : ℝ → ℝ}
    (hh' : ∀ s, HasDerivAt h (h' s) s) (hh'' : ∀ s, HasDerivAt h' (h'' s) s)
    (hbd : ∀ s, h'' s ^ 2 ≤ 1) :
    (∀ y, gradient (fun z ↦ h ⟪v, z⟫_ℝ) y = h' ⟪v, y⟫_ℝ • v) ∧
      (∀ y, fderiv ℝ (gradient (fun z ↦ h ⟪v, z⟫_ℝ)) y =
        h'' ⟪v, y⟫_ℝ • (innerSL ℝ v).smulRight v) ∧
      (∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient (fun z ↦ h ⟪v, z⟫_ℝ)) y) ≤ 1) := by
  have hg (y : E) : gradient (fun z ↦ h ⟪v, z⟫_ℝ) y = h' ⟪v, y⟫_ℝ • v := HasGradientAt.gradient
    (hasGradientAt_iff_hasFDerivAt.mpr (((hh' ⟪v, y⟫_ℝ).comp_hasFDerivAt y
      (innerSL ℝ v).hasFDerivAt).congr_fderiv
        (by ext w; simp [InnerProductSpace.toDual_apply_apply])))
  have hh (y : E) : fderiv ℝ (gradient (fun z ↦ h ⟪v, z⟫_ℝ)) y =
      h'' ⟪v, y⟫_ℝ • (innerSL ℝ v).smulRight v :=
    ((((hh'' ⟪v, y⟫_ℝ).comp_hasFDerivAt y (innerSL ℝ v).hasFDerivAt).smul_const v).congr_fderiv
      (by ext w; simp [smul_smul])).congr_of_eventuallyEq (Eventually.of_forall hg) |>.fderiv
  refine ⟨hg, hh, fun y ↦ ?_⟩
  rw [hh y, TauCeti.PDE.hsNormSq_smul, TauCeti.PDE.hsNormSq_smulRight_innerSL, hv]
  simpa using hbd _

private lemma eval_barbourGen_poly {E W : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) {G : E → W}
    (hGc : Continuous G) (hGp : ∀ y, ‖G y‖ ≤ C * (1 + ‖y‖) ^ 1) (ℓ : W →L[ℝ] ℝ) (x : E) :
    (∀ t ≥ 0, Integrable (fun z ↦ ℓ (G (ouPt t x z))) (stdGaussian E)) ∧
      IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t) * ∫ z, ℓ (G (ouPt t x z)) ∂stdGaussian E)
        (Ioi 0) volume ∧
      ℓ (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) • ∫ z, G (ouPt t x z) ∂stdGaussian E) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * ∫ z, ℓ (G (ouPt t x z)) ∂stdGaussian E := by
  have hint_t : IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t) • ∫ z, G (ouPt t x z) ∂stdGaussian E)
      (Ioi 0) volume := by
    simpa [ouPt, neg_mul] using integrableOn_barbourGen_of_poly hr hGc hC hGp x
  have hint_z (t : ℝ) (ht : 0 ≤ t) := (integrable_gaussian_poly_slice hGc hC hGp ht x).1
  refine ⟨fun t ht ↦ ℓ.integrable_comp (hint_z t ht), IntegrableOn.congr_fun
    (ℓ.integrable_comp hint_t) (fun t ht ↦ by
      simp only [map_smul, smul_eq_mul]; rw [ℓ.integral_comp_comm (hint_z t ht.le)])
    measurableSet_Ioi, (ℓ.integral_comp_comm hint_t).symm.trans (setIntegral_congr_fun
    measurableSet_Ioi fun t ht ↦ by
      simp only [map_smul, smul_eq_mul]; rw [ℓ.integral_comp_comm (hint_z t ht.le)])⟩

private lemma stdGaussian_inner_moments {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {v : E} (hv : ‖v‖ = 1) :
    Integrable (fun z : E ↦ ⟪v, z⟫_ℝ) (stdGaussian E) ∧ (∫ z : E, ⟪v, z⟫_ℝ ∂stdGaussian E = 0) ∧
      Integrable (fun z : E ↦ ⟪v, z⟫_ℝ ^ 2) (stdGaussian E) ∧
      (∫ z : E, ⟪v, z⟫_ℝ ^ 2 ∂stdGaussian E = 1) := by
  have hz := (isProbIsotropicMeasure_stdGaussian E).isCenteredMeasure
  refine ⟨(innerSL ℝ v).integrable_comp hz.integrable_id,
    (by simpa [hz.integral_id] using (innerSL ℝ v).integral_comp_comm hz.integrable_id),
    (integrable_norm_pow_stdGaussian (E := E) 2).mono'
      ((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_real_inner_le_norm v z).trans_eq (by rw [hv, one_mul])) 2),
    by simpa [hv, real_inner_comm] using (isProbIsotropicMeasure_stdGaussian E).2.2 v⟩

/-- **Erratum 1 counterexample (`main.tex:506`)**: for $n \ge 2$, $f(x) = \frac{1}{2} x_0 x_1$
has unit-bounded Hessian, yet the paper's $(1 + \delta_{ij})[D\varphi_f(0)]_{ij}$ yields a
centered test function violating Stein's PDE with $\varphi_g$. -/
theorem exists_counterexample_centeredTestFn_offDiag {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 f ∧
      (∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1) ∧
      ∃ x : EuclideanSpace ℝ (Fin n),
        let Q_paper : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
          (1 + if i = j then (1 : ℝ) else 0) *
            (fderiv ℝ (barbourSol f) 0 (EuclideanSpace.single j (1 : ℝ))) i
        let g_paper : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun y ↦ f y - ⟪barbourSol f 0, y⟫_ℝ - (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ Q_paper.mulVec y.ofLp)
        g_paper x - ∫ z, g_paper z ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≠
          ⟪x, barbourCenteredSol f x⟫_ℝ - LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (fderiv ℝ (barbourCenteredSol f) x).toLinearMap := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ by simp [i₀, i₁, Fin.ext_iff] at h
  let e₀ := EuclideanSpace.single i₀ (1 : ℝ); let e₁ := EuclideanSpace.single i₁ (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y i₀ * y i₁)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (1 / 2 : ℝ) • ((innerSL ℝ e₁).smulRight e₀ + (innerSL ℝ e₀).smulRight e₁)
  have hL_ev (y : EuclideanSpace ℝ (Fin n)) : L y = (1 / 2 : ℝ) • (y i₁ • e₀ + y i₀ • e₁) := by
    simp [L, e₀, e₁, EuclideanSpace.inner_single_left]
  have hf_cd : ContDiff ℝ 2 f := contDiff_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff.mul (EuclideanSpace.proj (𝕜 := ℝ) i₁).contDiff)
  have hgrad_f : gradient f = L := gradient_eq fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]; exact (((EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt
      (x := y)).mul ((EuclideanSpace.proj (𝕜 := ℝ) i₁).hasFDerivAt (x := y))).const_mul (1 / 2)
      |>.congr_fderiv (by ext w; simp [hL_ev, e₀, e₁, EuclideanSpace.inner_single_left]; ring)
  have hH (y : EuclideanSpace ℝ (Fin n)) : TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1 := by
    rw [show fderiv ℝ (gradient f) y = L from by rw [hgrad_f]; exact L.hasFDerivAt.fderiv]
    dsimp [L]; rw [TauCeti.PDE.hsNormSq_smul]
    refine (mul_le_mul_of_nonneg_left (TauCeti.PDE.eucHsSq_add_le _ _) (by positivity)).trans ?_
    rw [TauCeti.PDE.hsNormSq_smulRight_innerSL, TauCeti.PDE.hsNormSq_smulRight_innerSL,
      show ‖e₀‖ = 1 by simp [e₀, ← EuclideanSpace.basisFun_apply],
      show ‖e₁‖ = 1 by simp [e₁, ← EuclideanSpace.basisFun_apply]]; norm_num
  have hsol : barbourSol f = fun y ↦ (1 / 2 : ℝ) • L y := funext fun y ↦ by
    obtain ⟨hz, _, hi⟩ := barbourGen_affine_slices 0 L y; rw [barbourSol_def]; simp_rw [hgrad_f,
      show ∀ t, ∫ z, L (ouPt t y z) ∂stdGaussian _ = Real.exp (-t) • L y from
        fun t ↦ by simpa using (hz t).2]; simpa using hi
  have hsol0 : barbourSol f 0 = 0 := by rw [hsol]; simp
  have hfd0 : fderiv ℝ (barbourSol f) 0 = (1 / 2 : ℝ) • L := by
    rw [hsol]; exact (L.hasFDerivAt.const_smul (1 / 2 : ℝ)).fderiv
  have hcz (y : EuclideanSpace ℝ (Fin n)) : barbourCenteredSol f y = 0 := by
    rw [barbourCenteredSol_def, hsol0, hfd0, hsol]; dsimp only; simp
  have hfdc : fderiv ℝ (barbourCenteredSol f) (e₀ + e₁) = 0 := by
    rw [show barbourCenteredSol f = 0 from funext hcz]; simp
  let Q_p : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (1 + if i = j then (1 : ℝ) else 0) *
    (fderiv ℝ (barbourSol f) 0 (EuclideanSpace.single j (1 : ℝ))) i
  have hQ_eq (i j : Fin n) : Q_p i j = (if i = i₀ ∧ j = i₁ then (1 / 4 : ℝ) else 0) +
      (if i = i₁ ∧ j = i₀ then 1 / 4 else 0) := by
    dsimp [Q_p]; rw [hfd0, smul_apply, hL_ev]
    simp only [e₀, e₁, PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply, smul_eq_mul]
    by_cases hi0 : i = i₀
    · subst hi0
      by_cases hj1 : j = i₁
      · subst hj1; simp [hi01, hi01.symm]; norm_num
      · by_cases hj0 : j = i₀
        · subst hj0; simp [hi01, hi01.symm]
        · simp [hi01, hj1, Ne.symm hj1, hj0, Ne.symm hj0]
    · by_cases hi1 : i = i₁
      · subst hi1
        by_cases hj0 : j = i₀
        · subst hj0; simp [hi01, hi01.symm]; norm_num
        · by_cases hj1 : j = i₁
          · subst hj1; simp [hi01, hi01.symm]
          · simp [hi01.symm, hj0, Ne.symm hj0, hj1, Ne.symm hj1]
      · simp [hi0, hi1]
  have hQ_eval (y : EuclideanSpace ℝ (Fin n)) :
      y.ofLp ⬝ᵥ Q_p.mulVec y.ofLp = (1 / 2 : ℝ) * (y i₀ * y i₁) := by
    dsimp only [dotProduct, Matrix.mulVec]; simp_rw [hQ_eq]
    have hrow (i : Fin n) : ∑ j : Fin n, ((if i = i₀ ∧ j = i₁ then (1 / 4 : ℝ) else 0) +
        (if i = i₁ ∧ j = i₀ then 1 / 4 else 0)) * y j =
        (if i = i₀ then (1 / 4 : ℝ) * y i₁ else 0) + (if i = i₁ then (1 / 4 : ℝ) * y i₀ else 0) :=
      by
      by_cases h0 : i = i₀
      · subst h0; simp [hi01]
      · by_cases h1 : i = i₁
        · subst h1; simp [hi01.symm]
        · simp [h0, h1]
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hrow i]]
    simp [mul_add, Finset.sum_add_distrib]; ring
  let g_p : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ f y - ⟪barbourSol f 0, y⟫_ℝ - (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ Q_p.mulVec y.ofLp)
  have hg_eq : g_p = fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 4 : ℝ) * (y i₀ * y i₁) :=
    funext fun y ↦ by dsimp [g_p, f]; rw [hsol0, inner_zero_left, hQ_eval y]; ring
  refine ⟨f, hf_cd, hH, e₀ + e₁, ?_⟩
  change g_p (e₀ + e₁) - ∫ z, g_p z ∂stdGaussian _ ≠ _
  rw [hg_eq, integral_const_mul, (momentAssumption_stdGaussian n).integral_mul_eval i₀ i₁]
  simp only [hi01, ↓reduceIte, mul_zero, sub_zero, hcz, inner_zero_right, hfdc,
    ContinuousLinearMap.toLinearMap_zero, map_zero]
  simp [e₀, e₁, PiLp.add_apply, hi01, hi01.symm]

/-- **Erratum 2 counterexample (`main.tex:527`)**: $|\varphi_g(x)| \le \frac{1}{2}|x|$ fails even
for $C^2$ test functions with unit-bounded Hessian (`R = 10`, $x = 1000 v$). -/
theorem exists_counterexample_barbourCenteredSol_half_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∃ f : E → ℝ, ContDiff ℝ 2 f ∧ (∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1) ∧
      ∃ x : E, (1 / 2 : ℝ) * ‖x‖ < ‖barbourCenteredSol f x‖ := by
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  let h (s : ℝ) := 20 * s * Real.arctan (s / 10) - 100 * Real.log (1 + (s / 10) ^ 2) - s ^ 2 / 2
  let h' (s : ℝ) := 20 * Real.arctan (s / 10) - s; let h'' (s : ℝ) := 2 / (1 + (s / 10) ^ 2) - 1
  have hpos (s : ℝ) : 0 < 1 + (s / 10) ^ 2 := by positivity
  have hdiv (s : ℝ) : HasDerivAt (fun t : ℝ ↦ t / 10) (1 / 10) s := (hasDerivAt_id s).div_const 10
  have hh_deriv (s : ℝ) : HasDerivAt h (h' s) s := by
    have hsq := (((hdiv s).pow 2).const_add 1).log (ne_of_gt (hpos s))
    refine ((((hasDerivAt_id s).const_mul 20).mul ((Real.hasDerivAt_arctan _).comp s
      (hdiv s))).sub (hsq.const_mul 100)).sub (((hasDerivAt_id s).pow 2).div_const 2)
      |>.congr_deriv ?_
    have hne := ne_of_gt (hpos s); dsimp [h'] at hne ⊢; field_simp [hne]; ring
  have hh'_deriv (s : ℝ) : HasDerivAt h' (h'' s) s := by
    refine ((((Real.hasDerivAt_arctan _).comp s (hdiv s)).const_mul 20).sub
      (hasDerivAt_id s)).congr_deriv ?_
    have hne := ne_of_gt (hpos s); dsimp [h''] at hne ⊢; field_simp [hne]; ring
  have hh_cd : ContDiff ℝ 2 h := (((contDiff_const.mul contDiff_id).mul (Real.contDiff_arctan.comp
    (contDiff_id.div_const 10))).sub (contDiff_const.mul ((contDiff_const.add
      ((contDiff_id.div_const 10).pow 2)).log fun u ↦ ne_of_gt (hpos u)))).sub
    ((contDiff_id.pow 2).div_const 2)
  let f : E → ℝ := fun y ↦ h ⟪v, y⟫_ℝ
  have hf_cd : ContDiff ℝ 2 f := hh_cd.comp (innerSL ℝ v).contDiff
  obtain ⟨hgrad_f, hhess_f, hH⟩ := radial_grad_hess hv hh_deriv hh'_deriv fun s ↦ by
    dsimp [h'']; nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hpos s).le,
      div_le_self (by norm_num : (0 : ℝ) ≤ 2) (by linarith [sq_nonneg (s / 10)] :
        1 ≤ 1 + (s / 10) ^ 2)]
  have hsol0 : barbourSol f 0 = 0 := eq_zero_of_neg_eq_vec (by
    simpa using (barbourSol_neg_of_gradient_neg hf_cd (fun y ↦ by
      rw [hgrad_f (-y), hgrad_f y, inner_neg_right, ← neg_smul]; congr 1
      dsimp [h']; rw [neg_div, Real.arctan_neg]; ring) 0).symm)
  let x : E := (1000 : ℝ) • v
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hgrad_cd1 := contDiff_one_gradient hf_cd
  have hg_poly : ∀ y, ‖gradient f y‖ ≤ (‖gradient f 0‖ + 1) * (1 + ‖y‖) ^ 1 := fun y ↦ by
    rw [pow_one]; nlinarith [norm_gradient_le_of_eucHsSq_le hf_cd hH y,
      norm_nonneg (gradient f 0), Real.sqrt_one, norm_nonneg y]
  have hr1 := eval_barbourGen_poly zero_lt_one (by positivity) hgrad_cd1.continuous hg_poly
    (innerSL ℝ v) x
  obtain ⟨hz_in, hz_mean, hz2_int, hz2_mean⟩ := stdGaussian_inner_moments hv
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hsol_x_le : ⟪barbourSol f x, v⟫_ℝ ≤ -460 := by
    have h1 := hr1.2.2; simp only [neg_one_mul, innerSL_apply_apply] at h1
    rw [real_inner_comm, barbourSol_def, h1]
    have hpt (t : ℝ) (ht : 0 ≤ t) : ∫ z : E, ⟪v, gradient f (ouPt t x z)⟫_ℝ ∂stdGaussian E ≤
        40 - 1000 * Real.exp (-t) := by
      let σ := Real.sqrt (1 - Real.exp (-2 * t))
      have hsub : Integrable (fun z ↦ 40 - 1000 * Real.exp (-t) - σ * ⟪v, z⟫_ℝ) (stdGaussian E) :=
        (integrable_const _).sub (hz_in.const_mul σ)
      refine (integral_mono (hr1.1 t ht) hsub fun z ↦ ?_).trans_eq (by
        rw [integral_sub (integrable_const _) (hz_in.const_mul σ), integral_const,
          integral_const_mul, hz_mean]; simp)
      dsimp only [f]; rw [innerSL_apply_apply, hgrad_f, inner_smul_right, hvv, mul_one]
      simp only [ouPt, x, inner_add_right, inner_smul_right, hvv, mul_one, h']
      linarith [Real.arctan_lt_pi_div_two ((Real.exp (-t) * 1000 + σ * ⟪v, z⟫_ℝ) / 10),
        Real.pi_lt_four]
    have hi1 : IntegrableOn (fun t : ℝ ↦ 40 * Real.exp (-t)) (Ioi 0) volume :=
      IntegrableOn.congr_fun ((integrableOn_exp_neg_c_Ioi zero_lt_one).const_mul 40)
        (fun _ _ ↦ by simp) measurableSet_Ioi
    have hi2 := (integrableOn_exp_neg_c_Ioi h2_pos).const_mul 1000
    refine (setIntegral_mono_on (by simpa [one_mul] using hr1.2.1) (hi1.sub hi2) measurableSet_Ioi
      fun t ht ↦ (mul_le_mul_of_nonneg_left (hpt t ht.le) (Real.exp_pos _).le).trans_eq (by
        rw [mul_sub, mul_comm (Real.exp (-t)) 40, mul_left_comm (Real.exp (-t)),
          ← Real.exp_add]; congr 3; ring)).trans_eq (by
      change ∫ t in Ioi (0 : ℝ), (40 * Real.exp (-t) - 1000 * Real.exp (-(2 * t))) = -460
      rw [integral_sub (f := fun t ↦ 40 * Real.exp (-t))
        (g := fun t ↦ 1000 * Real.exp (-(2 * t))) hi1 hi2, integral_const_mul, integral_const_mul,
        show (fun t : ℝ ↦ Real.exp (-t)) = fun t ↦ Real.exp (-(1 * t)) by ext t; simp,
        integral_exp_neg_c_Ioi zero_lt_one, integral_exp_neg_c_Ioi h2_pos]; norm_num)
  have hder_ge : 490 ≤ ⟪fderiv ℝ (barbourSol f) 0 x, v⟫_ℝ := by
    obtain ⟨_, _, hfd_eq, _⟩ := barbourSol_stein_pde hf_cd ⟨1, hH⟩
    have hzero_poly : ∀ y : E, ‖fderiv ℝ (gradient f) y‖ ≤ (1 : ℝ) * (1 + ‖y‖) ^ 1 := fun y ↦ by
      linarith [norm_fderiv_gradient_le_of_eucHsSq_le hH y, Real.sqrt_one, norm_nonneg y]
    let ℓ : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ E v)
    have hr2 := eval_barbourGen_poly h2_pos zero_le_one
      (hgrad_cd1.continuous_fderiv one_ne_zero) hzero_poly ℓ 0
    have hv_ge : (49 / 100 : ℝ) ≤ ⟪fderiv ℝ (barbourSol f) 0 v, v⟫_ℝ := by
      rw [real_inner_comm, show ⟪v, fderiv ℝ (barbourSol f) 0 v⟫_ℝ = ℓ (fderiv ℝ (barbourSol f) 0)
          from rfl, hfd_eq 0, hr2.2.2]
      have hlo : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * t) * (49 / 50)) (Ioi 0) volume :=
        IntegrableOn.congr_fun ((integrableOn_exp_neg_c_Ioi h2_pos).mul_const (49 / 50 : ℝ))
          (fun _ _ ↦ by simp [neg_mul]) measurableSet_Ioi
      refine le_trans (by
          rw [integral_mul_const, show (fun t : ℝ ↦ Real.exp (-2 * t)) = fun t ↦ Real.exp (-(2 * t))
            by ext t; ring_nf, integral_exp_neg_c_Ioi h2_pos]; norm_num)
        (setIntegral_mono_on hlo hr2.2.1 measurableSet_Ioi fun t ht ↦
          mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      let σ := Real.sqrt (1 - Real.exp (-2 * t))
      have hsub : Integrable (fun z : E ↦ 1 - (1 / 50 : ℝ) * ⟪v, z⟫_ℝ ^ 2) (stdGaussian E) :=
        (integrable_const (1 : ℝ)).sub (hz2_int.const_mul (1 / 50 : ℝ))
      refine le_trans (by
          rw [integral_sub (integrable_const _) (hz2_int.const_mul _), integral_const,
            integral_const_mul, hz2_mean]; simp; norm_num)
        (integral_mono hsub (hr2.1 t ht.le) fun z ↦ ?_)
      simp only [ℓ, f, ouPt, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        innerSL_apply_apply, hhess_f, smul_apply, ContinuousLinearMap.smulRight_apply,
        smul_zero, zero_add, inner_smul_right, hvv, mul_one, h'']
      set u := σ * ⟪v, z⟫_ℝ / 10
      have hσ2 : σ ^ 2 ≤ 1 := by
        dsimp [σ]
        rw [Real.sq_sqrt (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [ht.out])))]
        linarith [Real.exp_pos (-2 * t)]
      have hu2 : u ^ 2 ≤ ⟪v, z⟫_ℝ ^ 2 / 100 := by dsimp [u]; nlinarith [sq_nonneg ⟪v, z⟫_ℝ]
      have hlow : 1 - 2 * u ^ 2 ≤ 2 / (1 + u ^ 2) - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (u ^ 2)]
      linarith
    rw [show x = (1000 : ℝ) • v from rfl, map_smul, inner_smul_left]; simp; linarith
  refine ⟨f, hf_cd, hH, x, ?_⟩
  have hnorm_x : ‖x‖ = 1000 := by
    dsimp [x]; rw [norm_smul, hv, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hc_le : ⟪barbourCenteredSol f x, v⟫_ℝ ≤ -950 := by
    rw [barbourCenteredSol_def, inner_sub_left, inner_sub_left, hsol0, inner_zero_left]; linarith
  have hcs := abs_real_inner_le_norm (barbourCenteredSol f x) v; rw [hv, mul_one] at hcs
  linarith [neg_le_abs ⟪barbourCenteredSol f x, v⟫_ℝ]

/-- **Erratum 3 counterexample (`main.tex:531`)**: local Hessian at $0$ does not control
$\varphi_g$, witnessed by $f(y) = \cos \langle v, y \rangle$ ($\|v\| = 1$). -/
theorem exists_counterexample_barbourCenteredSol_hessAtZero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∃ f : E → ℝ, ContDiff ℝ 2 f ∧ (∀ y, TauCeti.PDE.eucHsSq (fderiv ℝ (gradient f) y) ≤ 1) ∧
      fderiv ℝ (fderiv ℝ (barbourSol f)) 0 = 0 ∧ ∃ x : E, barbourCenteredSol f x ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one; let f : E → ℝ := fun y ↦ Real.cos ⟪v, y⟫_ℝ
  have hf_cd : ContDiff ℝ 2 f := Real.contDiff_cos.comp (innerSL ℝ v).contDiff
  obtain ⟨hgrad_f, _, hH⟩ := radial_grad_hess hv (fun s ↦ Real.hasDerivAt_cos s)
    (fun s ↦ (Real.hasDerivAt_sin s).neg) (fun s ↦ by simpa using Real.cos_sq_le_one s)
  have hodd (x : E) : barbourSol f (-x) = -barbourSol f x :=
    barbourSol_neg_of_gradient_neg hf_cd (fun y ↦ by
      rw [hgrad_f (-y), hgrad_f y, inner_neg_right, Real.sin_neg, neg_smul]) x
  obtain ⟨hsol_cd, _, _, _⟩ := barbourSol_stein_pde hf_cd ⟨1, hH⟩
  have hsol_d := hsol_cd.differentiable (by decide)
  have hfd_even (x : E) : fderiv ℝ (barbourSol f) (-x) = fderiv ℝ (barbourSol f) x := by
    have hc : (fun y ↦ barbourSol f (-y)) = fun y ↦ -barbourSol f y := funext hodd
    have hL : HasFDerivAt (fun y ↦ barbourSol f (-y)) ((fderiv ℝ (barbourSol f) (-x)).comp
        (-ContinuousLinearMap.id ℝ E)) x :=
      (hsol_d (-x)).hasFDerivAt.comp x (ContinuousLinearMap.id ℝ E).hasFDerivAt.neg
    have hu := (hc ▸ hL).unique (hsol_d x).hasFDerivAt.neg
    ext w; simpa using congrArg (fun M : E →L[ℝ] E ↦ M (-w)) hu
  have hfd_d := (hsol_cd.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero
  have hhess0 : fderiv ℝ (fderiv ℝ (barbourSol f)) 0 = 0 := by
    have hc : (fun y ↦ fderiv ℝ (barbourSol f) (-y)) = fderiv ℝ (barbourSol f) := funext hfd_even
    have hL : HasFDerivAt (fun y ↦ fderiv ℝ (barbourSol f) (-y))
        (-(fderiv ℝ (fderiv ℝ (barbourSol f)) 0)) 0 :=
      (((hfd_d (-0)).hasFDerivAt.comp 0 (ContinuousLinearMap.id ℝ E).hasFDerivAt.neg).congr_fderiv
        (by ext w; simp)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact eq_zero_of_neg_eq_vec ((hc ▸ hL).unique (hfd_d 0).hasFDerivAt)
  refine ⟨f, hf_cd, hH, hhess0, ?_⟩
  by_contra hnone; push Not at hnone; have hzero : barbourCenteredSol f = 0 := funext hnone
  obtain ⟨_, _, _, _, hpde⟩ := barbourCenteredSol_stein_pde hf_cd ⟨1, hH⟩
  have hconst (x : E) : centeredTestFn f x = centeredTestFn f 0 := by
    have h1 := hpde x; have h2 := hpde 0; have hfdz : fderiv ℝ (0 : E → E) = 0 := by ext y w; simp
    simp only [hzero, Pi.zero_apply, inner_zero_right, hfdz,
      ContinuousLinearMap.toLinearMap_zero, map_zero, sub_self] at h1 h2; linarith
  have hsol0 : barbourSol f 0 = 0 := eq_zero_of_neg_eq_vec (by simpa using (hodd 0).symm)
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have heval (t : ℝ) : Real.cos t - t ^ 2 * ⟪fderiv ℝ (barbourSol f) 0 v, v⟫_ℝ = 1 := by
    have hc := hconst (t • v)
    rw [show centeredTestFn f 0 = 1 by simp [centeredTestFn_def, f]] at hc
    simpa [centeredTestFn_def, f, hsol0, hv, inner_smul_left, inner_smul_right, hvv, sq, mul_assoc]
      using hc
  have h2pi := heval (2 * Real.pi); rw [Real.cos_two_pi] at h2pi
  have hquad0 : ⟪fderiv ℝ (barbourSol f) 0 v, v⟫_ℝ = 0 := by
    nlinarith [sq_pos_iff.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  have hpi := heval Real.pi; rw [Real.cos_pi, hquad0, mul_zero, sub_zero] at hpi; norm_num at hpi

end ErrataWitnesses

end Papers.arxiv_2405_01441
