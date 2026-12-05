module

public import Papers.arxiv_2401_02877.Defs
public import Papers.arxiv_2401_02877.KernelCalculus
public import Papers.arxiv_2401_02877.DecayLemma
public import Papers.arxiv_2401_02877.LandauEstimate
public import Papers.arxiv_2401_02877.LfdEstimate
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Exponential Convergence for the Landau Equation

This file formalizes Section 3 of Laurent Desvillettes, *Some remarks about the
Link between the Fisher information and Landau or Landau-Fermi-Dirac entropy dissipation*
(`arXiv:2401.02877`):

1. **Standard Maxwellian & Landau relative entropy**:
   - `standardMaxwellian`: $M(v) = (2\pi)^{-3/2} e^{-|v|^2/2}$, normalized (`IsNormalizedDensity`).
   - `relEntropyLandau`:
     $H(f|M) := \int_{\mathbb{R}^3} f(v)\log f(v)\,dv - \int_{\mathbb{R}^3} M(v)\log M(v)\,dv$,
     the integral identity $H(f|M) = \int_{\mathbb{R}^3} f(v)\log(f(v)/M(v))\,dv$ for normalized
     densities, and nonnegativity $H(f|M) \ge 0$.
2. **Section 3 Landau exponential convergence**:
   - `remark1_threshold_lt_022` and `exists_remark1_threshold_exceeded_by_022`: verification that
     the Remark 1 threshold constant $(27/32) / (2\pi\sqrt{\pi} + \pi^2/4) < 0.063 < 0.22$, so
     $q := 0.062 \|f\|_{L^\infty([1,\infty); L^2_6(\mathbb{R}^3))}^{-2}$ is required (rather than
     $0.22$ as printed in `main.tex`).
   - `landau_exponential_decay_of_threshold`: combining Remark 1, Gross's logarithmic Sobolev
     inequality (`\cite{gross}`), and Lemma 1 (`exp_decay_of_threshold_dissipation_shift`) yields
     exponential decay of $H(f(t,\cdot)|M)$ with explicit rate $c_0 = c_1 200^{-1} C_\infty^{-2}$.
3. **Galilean and scaling change of unknown**:
   - `galileanNormalizedDensity` and `generalMaxwellian`: reduction of general positive-mass,
     finite-energy densities to normalized densities via $v \mapsto u + \sqrt{T}\,w$, together
     with exact scaling identities for relative Fisher information and Landau entropy dissipation.
-/

@[expose] public section

namespace Papers.arxiv_2401_02877

open MeasureTheory Set
open scoped Gradient InnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private lemma grad_coord_eq_fderiv (g : E3 → ℝ) (v : E3) (i : Fin 3) :
    ∇ g v i = fderiv ℝ g v (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

/-! ### 1. Standard Maxwellian and Landau Relative Entropy -/

section LandauRelativeEntropy

/-- Standard centered Maxwellian equilibrium $M(v) = (2\pi)^{-3/2} e^{-|v|^2/2}$. -/
noncomputable def standardMaxwellian (v : E3) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2)

/-- Unfolding lemma for `standardMaxwellian`. -/
theorem standardMaxwellian_def (v : E3) :
    standardMaxwellian v = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2) := rfl

/-- Positivity of `standardMaxwellian`. -/
theorem standardMaxwellian_pos (v : E3) : 0 < standardMaxwellian v :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- `standardMaxwellian` is `C¹` smooth. -/
theorem contDiff_standardMaxwellian : ContDiff ℝ 1 standardMaxwellian := by
  have hp : ∀ k : Fin 3, ContDiff ℝ 1 (fun v : E3 ↦ v k) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hsq : ContDiff ℝ 1 (fun v : E3 ↦ ‖v‖ ^ 2) := by
    rw [show (fun v : E3 ↦ ‖v‖ ^ 2) = fun v ↦ (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 by
      funext v; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs]]
    exact (((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)
  exact contDiff_const.mul (hsq.neg.div_const 2).exp

/-- Gradient of `standardMaxwellian`: `∇ M v = - M v • v`. -/
theorem grad_standardMaxwellian (v : E3) :
    ∇ standardMaxwellian v = (-standardMaxwellian v) • v := by
  ext i
  rw [grad_coord_eq_fderiv, PiLp.smul_apply, smul_eq_mul]
  let γ : ℝ → E3 := fun t ↦ v + t • EuclideanSpace.single i (1 : ℝ)
  have hγ0 : γ 0 = v := by simp [γ]
  have hγ_d : HasDerivAt γ (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa [γ] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add v
  have hline : ∀ k : Fin 3, HasDerivAt (fun t : ℝ ↦ γ t k) (if k = i then 1 else 0) 0 :=
    fun k ↦ by
      have hval : (EuclideanSpace.proj (𝕜 := ℝ) k) (EuclideanSpace.single i (1 : ℝ)) =
          if k = i then 1 else 0 := by
        split_ifs with hki
        · subst hki; simp
        · simp [hki]
      rw [← hval]
      exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt 0 hγ_d
  have hnorm_γ : ∀ t : ℝ, ‖γ t‖ ^ 2 = (γ t 0) ^ 2 + ((γ t 1) ^ 2 + (γ t 2) ^ 2) := fun t ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs]; ring
  have hcomp : HasDerivAt (standardMaxwellian ∘ γ) (-standardMaxwellian v * v i) 0 := by
    have hraw := (((((hline 0).pow 2).add ((hline 1).pow 2)).add
      ((hline 2).pow 2)).neg.div_const 2).exp.const_mul ((2 * Real.pi) ^ (-(3 : ℝ) / 2))
    have hval : (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
        (Real.exp (-((γ 0 0) ^ 2 + ((γ 0 1) ^ 2 + (γ 0 2) ^ 2)) / 2) *
          (-((2 * γ 0 0 ^ 1 * if (0 : Fin 3) = i then 1 else 0) +
            ((2 * γ 0 1 ^ 1 * if (1 : Fin 3) = i then 1 else 0) +
              2 * γ 0 2 ^ 1 * if (2 : Fin 3) = i then 1 else 0)) / 2)) =
        -standardMaxwellian v * v i := by
      rw [hγ0, standardMaxwellian_def]
      fin_cases i <;> dsimp only <;>
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
          add_assoc] <;> ring
    have heq_fn : standardMaxwellian ∘ γ = fun t : ℝ ↦
        (2 * Real.pi) ^ (-(3 : ℝ) / 2) *
          Real.exp (-((γ t 0) ^ 2 + ((γ t 1) ^ 2 + (γ t 2) ^ 2)) / 2) := by
      funext t; simp [standardMaxwellian_def, hnorm_γ t]
    rw [heq_fn, ← hval]
    simpa only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply, Nat.add_one_sub_one, pow_one,
      Nat.cast_ofNat, add_assoc] using hraw
  have hf_at : HasFDerivAt standardMaxwellian (fderiv ℝ standardMaxwellian v) (γ 0) := by
    rw [hγ0]; exact (contDiff_standardMaxwellian.differentiable one_ne_zero v).hasFDerivAt
  simpa [hγ0] using (hf_at.comp_hasDerivAt 0 hγ_d).unique hcomp

/-- Logarithmic gradient of `standardMaxwellian`: `(M v)⁻¹ • ∇ M v = -v`. -/
theorem inv_mul_grad_standardMaxwellian (v : E3) :
    (standardMaxwellian v)⁻¹ • ∇ standardMaxwellian v = -v := by
  rw [grad_standardMaxwellian, smul_smul, mul_neg,
    inv_mul_cancel₀ (standardMaxwellian_pos v).ne', neg_one_smul]

/-- Relative Fisher information with respect to `standardMaxwellian` equals `relFisherInfo`. -/
theorem relFisherInfoWRT_standardMaxwellian (f : E3 → ℝ) :
    relFisherInfoWRT f standardMaxwellian = relFisherInfo f := by
  rw [relFisherInfoWRT_def, relFisherInfo_def]
  congr 1; funext v; rw [inv_mul_grad_standardMaxwellian, sub_neg_eq_add]

private lemma integral_prod_three_maxw {g : Fin 3 → ℝ → ℝ} (hg : ∀ i, Integrable (g i) volume) :
    Integrable (fun v : E3 ↦ ∏ i : Fin 3, g i (v i)) volume ∧
      ∫ v : E3, ∏ i : Fin 3, g i (v i) = ∏ i : Fin 3, ∫ x : ℝ, g i x := by
  let e1 : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  let e2 : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) :=
    ((MeasurableEquiv.refl ℝ).prodCongr e1).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm
  let e3 : ℝ × (ℝ × ℝ) ≃ᵐ E3 :=
    (((MeasurableEquiv.refl ℝ).prodCongr e2).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm).trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have he1 : MeasurePreserving e1 volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  have he2 : MeasurePreserving e2 (volume.prod volume) volume :=
    ((MeasurePreserving.id volume).prod he1).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm
  have he3 : MeasurePreserving e3 (volume.prod (volume.prod volume)) volume :=
    (((MeasurePreserving.id volume).prod he2).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm).trans
      (PiLp.volume_preserving_toLp (Fin 3))
  have hcomp : ∀ p : ℝ × (ℝ × ℝ),
      (∏ i : Fin 3, g i (e3 p i)) = g 0 p.1 * (g 1 p.2.1 * g 2 p.2.2) := fun p ↦ by
    simp only [Fin.prod_univ_three]
    have h0 : e3 p 0 = p.1 := by simp [e3, e2, e1, MeasurableEquiv.prodCongr]
    have h1 : e3 p 1 = p.2.1 := by simp [e3, e2, e1, MeasurableEquiv.prodCongr]
    have h2 : e3 p 2 = p.2.2 := by simp [e3, e2, e1, MeasurableEquiv.prodCongr]; rfl
    rw [h0, h1, h2, mul_assoc]
  have hint_prod : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ ∏ i : Fin 3, g i (e3 p i))
      (volume.prod (volume.prod volume)) := by
    simp_rw [hcomp]
    exact (hg 0).mul_prod ((hg 1).mul_prod (hg 2))
  refine ⟨(he3.integrable_comp_emb e3.measurableEmbedding).mp hint_prod, ?_⟩
  rw [← he3.integral_comp e3.measurableEmbedding (fun v : E3 ↦ ∏ i : Fin 3, g i (v i))]
  simp_rw [hcomp]
  rw [integral_prod_mul (f := g 0) (g := fun p : ℝ × ℝ ↦ g 1 p.1 * g 2 p.2),
    integral_prod_mul (f := g 1) (g := g 2), Fin.prod_univ_three]
  ring

/-- `standardMaxwellian` is integrable with unit integral. -/
theorem integrable_standardMaxwellian : Integrable standardMaxwellian volume := by
  have hg : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have heq : standardMaxwellian = fun v : E3 ↦
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∏ i : Fin 3, Real.exp (-(1 / 2 : ℝ) * (v i) ^ 2) := by
    funext v; rw [standardMaxwellian_def, Fin.prod_univ_three, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    rw [show -((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) / 2 =
      (-(1 / 2 : ℝ) * (v 0) ^ 2 + -(1 / 2 : ℝ) * (v 1) ^ 2) + -(1 / 2 : ℝ) * (v 2) ^ 2 by ring,
      Real.exp_add, Real.exp_add]
  rw [heq]; exact (integral_prod_three_maxw fun _ ↦ hg).1.const_mul _

/-- `standardMaxwellian` satisfies the normalization condition `IsNormalizedDensity`. -/
theorem isNormalizedDensity_standardMaxwellian : IsNormalizedDensity standardMaxwellian := by
  have hg : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h_int1 : ∫ v : E3, standardMaxwellian v = 1 := by
    have heq : standardMaxwellian = fun v : E3 ↦
        (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∏ i : Fin 3, Real.exp (-(1 / 2 : ℝ) * (v i) ^ 2) := by
      funext v; rw [standardMaxwellian_def, Fin.prod_univ_three, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      rw [show -((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) / 2 =
        (-(1 / 2 : ℝ) * (v 0) ^ 2 + -(1 / 2 : ℝ) * (v 1) ^ 2) + -(1 / 2 : ℝ) * (v 2) ^ 2 by ring,
        Real.exp_add, Real.exp_add]
    rw [heq, integral_const_mul, (integral_prod_three_maxw fun _ ↦ hg).2]
    simp only [Fin.prod_univ_three, integral_gaussian,
      show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.sqrt_eq_rpow]
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
      ← Real.rpow_add (by positivity)]
    norm_num
  have hint_vi : ∀ i : Fin 3, Integrable (fun v : E3 ↦ v i * standardMaxwellian v) volume := by
    intro i
    have h4 : Integrable (fun x : ℝ ↦ x ^ 4 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
      (integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num : (-1 : ℝ) < (4 : ℕ))).congr
        (ae_of_all _ fun x ↦ by dsimp only; rw [Real.rpow_natCast])
    have hg1 : Integrable (fun x : ℝ ↦ x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
      (hg.add h4).mono' (Continuous.aestronglyMeasurable (by continuity)) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Pi.add_apply]
        have hxm : |x| ≤ 1 + x ^ 4 := by
          rcases le_or_gt |x| 1 with h1 | h1
          · linarith [pow_nonneg (sq_nonneg x) 2]
          · have h2 : |x| ≤ x ^ 4 := by
              calc |x| = |x| * 1 := (mul_one _).symm
                _ ≤ |x| * |x| ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1.le) (abs_nonneg x)
                _ = |x| ^ 4 := by rw [mul_comm |x|, ← pow_succ]
                _ = x ^ 4 := by
                  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs]; ring
            linarith
        exact (mul_le_mul_of_nonneg_right hxm (Real.exp_pos _).le).trans_eq (by ring))
    let g_fn : Fin 3 → ℝ → ℝ := fun k x ↦
      (if k = i then x else 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
    have hgi : ∀ k : Fin 3, Integrable (g_fn k) volume := fun k ↦ by
      dsimp only [g_fn]
      split_ifs
      · exact hg1
      · simpa using hg
    have heq : (fun v : E3 ↦ v i * standardMaxwellian v) =
        fun v ↦ (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∏ k : Fin 3, g_fn k (v k) := by
      funext v; dsimp only [g_fn]; rw [standardMaxwellian_def, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Fin.prod_univ_three]
      rw [show -((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) / 2 =
        (-(1 / 2 : ℝ) * (v 0) ^ 2 + -(1 / 2 : ℝ) * (v 1) ^ 2) + -(1 / 2 : ℝ) * (v 2) ^ 2 by ring,
        Real.exp_add, Real.exp_add]
      fin_cases i <;> simp <;> ring
    rw [heq]; exact (integral_prod_three_maxw hgi).1.const_mul _
  have hint_v2 : Integrable (fun v : E3 ↦ ‖v‖ ^ 2 * standardMaxwellian v) volume := by
    have h4 : Integrable (fun x : ℝ ↦ x ^ 4 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
      (integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num : (-1 : ℝ) < (4 : ℕ))).congr
        (ae_of_all _ fun x ↦ by dsimp only; rw [Real.rpow_natCast])
    have hg2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
      (hg.add h4).mono' (Continuous.aestronglyMeasurable (by continuity)) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), Pi.add_apply]
        have hxm : |x| ^ 2 ≤ 1 + x ^ 4 := by
          rw [sq_abs]; nlinarith [sq_nonneg (x ^ 2 - 1)]
        exact (mul_le_mul_of_nonneg_right hxm (Real.exp_pos _).le).trans_eq (by ring))
    have hint_vi2 : ∀ i : Fin 3,
        Integrable (fun v : E3 ↦ (v i) ^ 2 * standardMaxwellian v) volume := fun i ↦ by
      let g_fn : Fin 3 → ℝ → ℝ := fun k x ↦
        (if k = i then x ^ 2 else 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
      have hgi : ∀ k : Fin 3, Integrable (g_fn k) volume := fun k ↦ by
        dsimp only [g_fn]
        split_ifs
        · exact hg2
        · simpa using hg
      have heq : (fun v : E3 ↦ (v i) ^ 2 * standardMaxwellian v) =
          fun v ↦ (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∏ k : Fin 3, g_fn k (v k) := by
        funext v; dsimp only [g_fn]; rw [standardMaxwellian_def, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Fin.prod_univ_three]
        rw [show -((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) / 2 =
          (-(1 / 2 : ℝ) * (v 0) ^ 2 + -(1 / 2 : ℝ) * (v 1) ^ 2) + -(1 / 2 : ℝ) * (v 2) ^ 2 by ring,
          Real.exp_add, Real.exp_add]
        fin_cases i <;> simp <;> ring
      rw [heq]; exact (integral_prod_three_maxw hgi).1.const_mul _
    rw [show (fun v : E3 ↦ ‖v‖ ^ 2 * standardMaxwellian v) =
        fun v ↦ (v 0) ^ 2 * standardMaxwellian v + (v 1) ^ 2 * standardMaxwellian v +
          (v 2) ^ 2 * standardMaxwellian v by
      funext v; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs]; ring]
    exact ((hint_vi2 0).add (hint_vi2 1)).add (hint_vi2 2)
  have h_int_v : ∫ v : E3, standardMaxwellian v • v = 0 := by
    ext i
    have hsmul : Integrable (fun v : E3 ↦ standardMaxwellian v • v) volume := by
      have heq_sum : (fun v : E3 ↦ standardMaxwellian v • v) =
          fun v ↦ (v 0 * standardMaxwellian v) • EuclideanSpace.single 0 (1 : ℝ) +
            (v 1 * standardMaxwellian v) • EuclideanSpace.single 1 (1 : ℝ) +
            (v 2 * standardMaxwellian v) • EuclideanSpace.single 2 (1 : ℝ) := by
        funext v; ext j; fin_cases j <;> simp [PiLp.smul_apply, smul_eq_mul, mul_comm]
      rw [heq_sum]
      exact (((hint_vi 0).smul_const _).add ((hint_vi 1).smul_const _)).add
        ((hint_vi 2).smul_const _)
    have hproj : (∫ v : E3, standardMaxwellian v • v) i =
        ∫ v : E3, (standardMaxwellian v • v) i := by
      have hc := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) hsmul
      simpa using hc.symm
    have hgrad_one : ∀ v : E3, ∇ (fun _ : E3 ↦ (1 : ℝ)) v i = 0 := fun v ↦ by
      rw [grad_coord_eq_fderiv]; simp
    have h0 := integral_mul_coord_grad_eq_neg (φ := fun _ : E3 ↦ (1 : ℝ)) contDiff_const
      contDiff_standardMaxwellian i (integrable_standardMaxwellian.const_mul 1)
      (by simp_rw [hgrad_one, zero_mul]; exact integrable_zero E3 ℝ volume)
      ((hint_vi i).neg.congr (ae_of_all _ fun v ↦ by
        simp only [grad_standardMaxwellian, PiLp.smul_apply, smul_eq_mul, Pi.neg_apply]; ring))
    simp only [grad_standardMaxwellian, PiLp.smul_apply, smul_eq_mul, hgrad_one, zero_mul,
      integral_zero, neg_zero, one_mul] at h0
    have hvi0 : ∫ v : E3, v i * standardMaxwellian v = 0 := by
      have hcomm : (∫ v : E3, -standardMaxwellian v * v i) =
          -(∫ v : E3, v i * standardMaxwellian v) := by
        rw [← integral_neg]; congr 1; funext v; ring
      linarith
    rw [hproj]; simpa [PiLp.smul_apply, smul_eq_mul, mul_comm] using hvi0
  have h_int_norm : ∫ v : E3, ‖v‖ ^ 2 * standardMaxwellian v = 3 := by
    have hgrad_vi : ∀ (i : Fin 3) (v : E3), ∇ (fun u : E3 ↦ u i) v i = 1 := fun i v ↦ by
      rw [grad_coord_eq_fderiv]
      change (fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) i) v) (EuclideanSpace.single i 1) = 1
      rw [(EuclideanSpace.proj (𝕜 := ℝ) i).fderiv]; simp
    have hcoord_sq : ∀ i : Fin 3, ∫ v : E3, (v i) ^ 2 * standardMaxwellian v = 1 := fun i ↦ by
      have h0 := integral_mul_coord_grad_eq_neg (φ := fun v : E3 ↦ v i)
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff contDiff_standardMaxwellian i
        (hint_vi i) (by simp_rw [hgrad_vi, one_mul]; exact integrable_standardMaxwellian)
        (by
          simp_rw [grad_standardMaxwellian, PiLp.smul_apply, smul_eq_mul]
          exact hint_v2.mono'
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable.mul
              ((continuous_neg.comp contDiff_standardMaxwellian.continuous).aestronglyMeasurable.mul
                (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable))
            (ae_of_all _ fun v ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
                abs_of_pos (standardMaxwellian_pos v),
                show |v i| * (standardMaxwellian v * |v i|) =
                  |v i| ^ 2 * standardMaxwellian v by ring]
              have hvi : |v i| ≤ ‖v‖ := by
                rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i
              have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [abs_nonneg (v i), norm_nonneg v]
              exact mul_le_mul_of_nonneg_right hsq (standardMaxwellian_pos v).le))
      simp only [grad_standardMaxwellian, PiLp.smul_apply, smul_eq_mul, hgrad_vi, one_mul,
        h_int1] at h0
      have hrew : (∫ v : E3, v i * (-standardMaxwellian v * v i)) =
          -(∫ v : E3, (v i) ^ 2 * standardMaxwellian v) := by
        rw [← integral_neg]; congr 1; funext v; ring
      linarith
    have hint_vi2 : ∀ i : Fin 3,
        Integrable (fun v : E3 ↦ (v i) ^ 2 * standardMaxwellian v) volume := fun i ↦
      hint_v2.mono'
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.pow 2).aestronglyMeasurable.mul
          integrable_standardMaxwellian.aestronglyMeasurable)
        (ae_of_all _ fun v ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (standardMaxwellian_pos v)]
          have hvi : |v i| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i
          have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [abs_nonneg (v i), norm_nonneg v]
          exact mul_le_mul_of_nonneg_right hsq (standardMaxwellian_pos v).le)
    have hsplit : (fun v : E3 ↦ ‖v‖ ^ 2 * standardMaxwellian v) =
        fun v ↦ (v 0) ^ 2 * standardMaxwellian v + (v 1) ^ 2 * standardMaxwellian v +
          (v 2) ^ 2 * standardMaxwellian v := by
      funext v; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs]; ring
    rw [hsplit,
      integral_add
        (f := fun v : E3 ↦ (v 0) ^ 2 * standardMaxwellian v + (v 1) ^ 2 * standardMaxwellian v)
        (g := fun v : E3 ↦ (v 2) ^ 2 * standardMaxwellian v)
        ((hint_vi2 0).add (hint_vi2 1)) (hint_vi2 2),
      integral_add
        (f := fun v : E3 ↦ (v 0) ^ 2 * standardMaxwellian v)
        (g := fun v : E3 ↦ (v 1) ^ 2 * standardMaxwellian v)
        (hint_vi2 0) (hint_vi2 1),
      hcoord_sq 0, hcoord_sq 1, hcoord_sq 2]
    norm_num
  exact ⟨h_int1, h_int_v, h_int_norm⟩

/-- Relative entropy of `f` with respect to `standardMaxwellian`:
$H(f|M) := \int_{\mathbb{R}^3} f(v) \log f(v)\,dv - \int_{\mathbb{R}^3} M(v) \log M(v)\,dv$. -/
noncomputable def relEntropyLandau (f : E3 → ℝ) : ℝ :=
  (∫ v, f v * Real.log (f v)) - (∫ v, standardMaxwellian v * Real.log (standardMaxwellian v))

/-- Unfolding lemma for `relEntropyLandau`. -/
theorem relEntropyLandau_def (f : E3 → ℝ) :
    relEntropyLandau f =
      (∫ v, f v * Real.log (f v)) - (∫ v, standardMaxwellian v * Real.log (standardMaxwellian v)) :=
  rfl

private lemma log_standardMaxwellian (v : E3) :
    Real.log (standardMaxwellian v) = -(3 / 2 : ℝ) * Real.log (2 * Real.pi) - ‖v‖ ^ 2 / 2 := by
  rw [standardMaxwellian_def, Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
    (Real.exp_pos _).ne', Real.log_rpow (by positivity), Real.log_exp]; ring

private lemma integrable_mul_log_standardMaxwellian {f : E3 → ℝ} (hf : IsNormalizedDensity f) :
    Integrable (fun v ↦ f v * Real.log (standardMaxwellian v)) volume ∧
      ∫ v, f v * Real.log (standardMaxwellian v) =
        -(3 / 2 : ℝ) * Real.log (2 * Real.pi) - 3 / 2 := by
  have heq : (fun v : E3 ↦ f v * Real.log (standardMaxwellian v)) =
      fun v ↦ (-(3 / 2 : ℝ) * Real.log (2 * Real.pi)) * f v - (1 / 2 : ℝ) * (‖v‖ ^ 2 * f v) := by
    funext v; rw [log_standardMaxwellian]; ring
  rw [heq]
  have hint : Integrable (fun v ↦
      (-(3 / 2 : ℝ) * Real.log (2 * Real.pi)) * f v - (1 / 2 : ℝ) * (‖v‖ ^ 2 * f v)) volume :=
    (hf.integrable.const_mul _).sub (hf.integrable_norm_sq.const_mul _)
  refine ⟨hint, ?_⟩
  rw [integral_sub (hf.integrable.const_mul _) (hf.integrable_norm_sq.const_mul _),
    integral_const_mul, integral_const_mul, hf.1, hf.2.2]
  ring

/-- For any positive normalized density `f` with `f * log f` integrable,
`relEntropyLandau f = ∫ v, f v * log (f v / standardMaxwellian v)`. -/
theorem relEntropyLandau_eq_integral_log_div {f : E3 → ℝ} (hf : IsNormalizedDensity f)
    (hf_pos : ∀ v, 0 < f v) (hf_log : Integrable (fun v ↦ f v * Real.log (f v)) volume) :
    relEntropyLandau f = ∫ v, f v * Real.log (f v / standardMaxwellian v) := by
  have hM := integrable_mul_log_standardMaxwellian isNormalizedDensity_standardMaxwellian
  have hfM := integrable_mul_log_standardMaxwellian hf
  rw [relEntropyLandau_def, hM.2, ← hfM.2]
  have heq : (fun v : E3 ↦ f v * Real.log (f v) - f v * Real.log (standardMaxwellian v)) =
      fun v ↦ f v * Real.log (f v / standardMaxwellian v) := by
    funext v
    rw [Real.log_div (hf_pos v).ne' (standardMaxwellian_pos v).ne']; ring
  rw [← integral_sub hf_log hfM.1, heq]

/-- Nonnegativity of `relEntropyLandau f` for any positive normalized density `f` with
`f * log f` integrable (Gibbs' inequality). -/
theorem relEntropyLandau_nonneg {f : E3 → ℝ} (hf : IsNormalizedDensity f)
    (hf_pos : ∀ v, 0 < f v) (hf_log : Integrable (fun v ↦ f v * Real.log (f v)) volume) :
    0 ≤ relEntropyLandau f := by
  rw [relEntropyLandau_eq_integral_log_div hf hf_pos hf_log]
  have hfM := integrable_mul_log_standardMaxwellian hf
  have hint_log_div : Integrable (fun v ↦ f v * Real.log (f v / standardMaxwellian v)) volume := by
    have heq : (fun v : E3 ↦ f v * Real.log (f v / standardMaxwellian v)) =
        fun v ↦ f v * Real.log (f v) - f v * Real.log (standardMaxwellian v) := by
      funext v; rw [Real.log_div (hf_pos v).ne' (standardMaxwellian_pos v).ne']; ring
    rw [heq]; exact hf_log.sub hfM.1
  have hsub_int : Integrable (fun v ↦ f v - standardMaxwellian v) volume :=
    hf.integrable.sub integrable_standardMaxwellian
  have h0 : ∫ v : E3, (f v - standardMaxwellian v) = 0 := by
    rw [integral_sub hf.integrable integrable_standardMaxwellian, hf.1,
      isNormalizedDensity_standardMaxwellian.1, sub_self]
  rw [← h0]
  refine integral_mono hsub_int hint_log_div fun v ↦ ?_
  have hfv := hf_pos v
  have hMv := standardMaxwellian_pos v
  have hx : 0 < standardMaxwellian v / f v := div_pos hMv hfv
  have hlog_inv : Real.log (standardMaxwellian v / f v) ≤ standardMaxwellian v / f v - 1 :=
    Real.log_le_sub_one_of_pos hx
  have hlog_flip : -Real.log (f v / standardMaxwellian v) ≤ standardMaxwellian v / f v - 1 := by
    conv_lhs at hlog_inv => rw [← inv_div (f v) (standardMaxwellian v), Real.log_inv]
    exact hlog_inv
  have hmul := mul_le_mul_of_nonneg_left hlog_flip hfv.le
  have hsimp : f v * (standardMaxwellian v / f v - 1) = standardMaxwellian v - f v := by
    field_simp [hfv.ne']
  linarith

end LandauRelativeEntropy

/-! ### 2. Section 3 Threshold Constant & Landau Exponential Convergence -/

section LandauExponentialDecay

/-- Sharp Remark 1 smallness constant `(27 / 32) / (2 * π * √π + π² / 4)` is strictly below `0.063`
(and hence strictly below `0.22` as printed on line 458 of `main.tex`). -/
theorem remark1_threshold_lt_022 :
    (27 / 32 : ℝ) / (2 * Real.pi * √Real.pi + Real.pi ^ 2 / 4) < 0.063 ∧ (0.063 : ℝ) < 0.22 := by
  refine ⟨?_, by norm_num⟩
  have hpi3 : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hsqrt : (1.772 : ℝ) < √Real.pi := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.772)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num at hpi3 ⊢; linarith)
  have hdenom : (13.6 : ℝ) < 2 * Real.pi * √Real.pi + Real.pi ^ 2 / 4 := by
    nlinarith [Real.sqrt_nonneg Real.pi]
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Counterexample showing that defining `q := 0.22 * C_inf ^ (-2)` (as printed in Section 3 of
`main.tex`) exceeds the Remark 1 smallness bound `(27 / 32) / (2 * π * √π + π² / 4)` for every
`C_inf > 0`. -/
theorem exists_remark1_threshold_exceeded_by_022 {C_inf : ℝ} (hC : 0 < C_inf) :
    let q := (0.22 : ℝ) * C_inf ^ (-(2 : ℝ))
    (27 / 32 : ℝ) < (2 * Real.pi * √Real.pi + Real.pi ^ 2 / 4) * (C_inf ^ 2 * q) := by
  intro q
  have hCsq : C_inf ^ 2 * C_inf ^ (-(2 : ℝ)) = 1 := by
    rw [← Real.rpow_natCast C_inf 2, ← Real.rpow_add hC]; norm_num
  have hprod : C_inf ^ 2 * q = 0.22 := by
    dsimp only [q]; linear_combination 0.22 * hCsq
  rw [hprod]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt : (1 : ℝ) < √Real.pi := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  nlinarith [Real.sqrt_nonneg Real.pi]

/-- **Section 3 Exponential Convergence for the Landau Equation**:
for $\gamma \in [0, 1]$, let $f(t, \cdot) > 0$ be a normalized $C^1$ solution on $[1, \infty)$
satisfying the entropy dissipation identity $-\frac{d}{dt} H(f(t,\cdot)|M) = D_\gamma(f(t,\cdot))$,
the uniform-in-time bound $\|f(t,\cdot)\|_{L^2_6(\mathbb{R}^3)} \le C_\infty$ on $[1, \infty)$, and
Gross's logarithmic Sobolev inequality $c_1 H(f(t,\cdot)|M) \le F_{\mathrm{rel}}(f(t,\cdot))$
(`\cite{gross}`). Then with $q := 0.062\,C_\infty^{-2}$ and $c_0 := c_1 200^{-1} C_\infty^{-2}$,
for all $t \ge 1 + H(f(1,\cdot)|M)/q$,
$$H(f(t,\cdot)|M) \le H(f(1,\cdot)|M)\,\exp(c_0\,H(f(1,\cdot)|M)/q)\,e^{-c_0 (t - 1)}.$$ -/
theorem landau_exponential_decay_of_threshold {γ C_inf c₁ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    (hC : 0 < C_inf) (hc₁ : 0 < c₁) {f : ℝ → E3 → ℝ}
    (hH_c1 : ContDiffOn ℝ 1 (fun t ↦ relEntropyLandau (f t)) (Ici 1))
    (hD_cont : ContinuousOn (fun t ↦ landauDissipation γ (f t)) (Ici 1))
    (hode : ∀ t ∈ Ici (1 : ℝ),
      -derivWithin (fun s ↦ relEntropyLandau (f s)) (Ici 1) t = landauDissipation γ (f t))
    (hf_norm : ∀ t ∈ Ici (1 : ℝ), IsNormalizedDensity (f t))
    (hf_pos : ∀ t ∈ Ici (1 : ℝ), ∀ v, 0 < f t v)
    (hf_cd : ∀ t ∈ Ici (1 : ℝ), ContDiff ℝ 1 (f t))
    (hf_log : ∀ t ∈ Ici (1 : ℝ), Integrable (fun v ↦ f t v * Real.log (f t v)) volume)
    (hf4 : ∀ t ∈ Ici (1 : ℝ), Integrable (fun v ↦ ‖v‖ ^ 4 * f t v) volume)
    (hf_w : ∀ t ∈ Ici (1 : ℝ), MemWeightedLp 2 6 (f t))
    (hd : ∀ t ∈ Ici (1 : ℝ), Integrable (fun v ↦ ‖∇ (f t) v‖) volume)
    (hv3d : ∀ t ∈ Ici (1 : ℝ), Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ (f t) v‖) volume)
    (hfisher : ∀ t ∈ Ici (1 : ℝ),
      Integrable (fun v ↦ ‖(f t v)⁻¹ • ∇ (f t) v + v‖ ^ 2 * f t v) volume)
    (hdiss_int : ∀ t ∈ Ici (1 : ℝ),
      Integrable (landauDissipationIntegrand γ (f t)) (volume.prod volume))
    (hunif : ∀ t ∈ Ici (1 : ℝ), weightedLpNorm 2 6 (f t) ≤ C_inf)
    (hgross : ∀ t ∈ Ici (1 : ℝ), c₁ * relEntropyLandau (f t) ≤ relFisherInfo (f t)) :
    let q : ℝ := 0.062 * C_inf ^ (-(2 : ℝ))
    let c₀ : ℝ := c₁ * 200⁻¹ * C_inf ^ (-(2 : ℝ))
    0 < q ∧ 0 < c₀ ∧
      (∀ t ∈ Ici (1 : ℝ),
        landauDissipation γ (f t) ≤ q → c₀ * relEntropyLandau (f t) ≤ landauDissipation γ (f t)) ∧
      ∀ t : ℝ, 1 + relEntropyLandau (f 1) / q ≤ t →
        relEntropyLandau (f t) ≤
          relEntropyLandau (f 1) * Real.exp (c₀ * relEntropyLandau (f 1) / q) *
            Real.exp (-c₀ * (t - 1)) := by
  intro q c₀
  have hC_inv2_pos : 0 < C_inf ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos hC _
  have hq : 0 < q := mul_pos (by norm_num) hC_inv2_pos
  have hc₀ : 0 < c₀ := mul_pos (mul_pos hc₁ (by norm_num)) hC_inv2_pos
  have hCsq_inv : C_inf ^ 2 * C_inf ^ (-(2 : ℝ)) = 1 := by
    rw [← Real.rpow_natCast C_inf 2, ← Real.rpow_add hC]; norm_num
  have hthresh : ∀ t ∈ Ici (1 : ℝ),
      landauDissipation γ (f t) ≤ q → c₀ * relEntropyLandau (f t) ≤ landauDissipation γ (f t) := by
    intro t ht hDt
    have hw_nn := weightedLpNorm_nonneg 2 6 (f t)
    have hD_nn := landauDissipation_nonneg (γ := γ) (fun v ↦ (hf_pos t ht v).le)
    have hw_sq : weightedLpNorm 2 6 (f t) ^ 2 ≤ C_inf ^ 2 :=
      pow_le_pow_left₀ hw_nn (hunif t ht) 2
    have hsmall_w : weightedLpNorm 2 6 (f t) ^ 2 * landauDissipation γ (f t) ≤ 0.062 := by
      calc weightedLpNorm 2 6 (f t) ^ 2 * landauDissipation γ (f t)
          ≤ C_inf ^ 2 * q := mul_le_mul hw_sq hDt hD_nn (sq_nonneg C_inf)
        _ = 0.062 * (C_inf ^ 2 * C_inf ^ (-(2 : ℝ))) := by dsimp only [q]; ring
        _ = 0.062 := by rw [hCsq_inv, mul_one]
    have hrem1 := relFisherInfo_le_weightedLp_two_six hγ (hf_norm t ht) (hf_pos t ht) (hf_cd t ht)
      (hf4 t ht) (hf_w t ht) (hd t ht) (hv3d t ht) (hfisher t ht) (hdiss_int t ht) hsmall_w
    have hgross_t := hgross t ht
    have h200 : 200 * weightedLpNorm 2 6 (f t) ^ 2 * landauDissipation γ (f t) ≤
        200 * C_inf ^ 2 * landauDissipation γ (f t) := by
      have h1 := mul_le_mul_of_nonneg_left hw_sq (by norm_num : (0 : ℝ) ≤ 200)
      exact mul_le_mul_of_nonneg_right h1 hD_nn
    have hchain : c₁ * relEntropyLandau (f t) ≤ 200 * C_inf ^ 2 * landauDissipation γ (f t) :=
      hgross_t.trans (hrem1.trans h200)
    have hmul := mul_le_mul_of_nonneg_left hchain
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 200⁻¹) hC_inv2_pos.le)
    have hlhs : 200⁻¹ * C_inf ^ (-(2 : ℝ)) * (c₁ * relEntropyLandau (f t)) =
        c₀ * relEntropyLandau (f t) := by dsimp only [c₀]; ring
    have hrhs : 200⁻¹ * C_inf ^ (-(2 : ℝ)) * (200 * C_inf ^ 2 * landauDissipation γ (f t)) =
        landauDissipation γ (f t) := by
      calc 200⁻¹ * C_inf ^ (-(2 : ℝ)) * (200 * C_inf ^ 2 * landauDissipation γ (f t))
          = (200⁻¹ * 200) * (C_inf ^ 2 * C_inf ^ (-(2 : ℝ))) * landauDissipation γ (f t) := by ring
        _ = landauDissipation γ (f t) := by rw [hCsq_inv]; ring
    linarith
  refine ⟨hq, hc₀, hthresh, fun t ht ↦ ?_⟩
  exact exp_decay_of_threshold_dissipation_shift hH_c1 hD_cont
    (fun s hs ↦ relEntropyLandau_nonneg (hf_norm s hs) (hf_pos s hs) (hf_log s hs))
    (fun s hs ↦ landauDissipation_nonneg (fun v ↦ (hf_pos s hs v).le))
    hode hq hc₀ hthresh ht

end LandauExponentialDecay

/-! ### 3. Galilean and Scaling Change of Unknown -/

section GalileanScaling

/-- Galilean and temperature-rescaled density: given mass `ρ > 0`, temperature
`T > 0`, bulk velocity `u ∈ ℝ³`, and density `g`, defines
`f(w) = ρ⁻¹ T^{3/2} g(u + √T w)`. -/
noncomputable def galileanNormalizedDensity (ρ T : ℝ) (u : E3) (g : E3 → ℝ) (w : E3) : ℝ :=
  (ρ⁻¹ * T ^ ((3 : ℝ) / 2)) * g (u + √T • w)

/-- Unfolding lemma for `galileanNormalizedDensity`. -/
theorem galileanNormalizedDensity_def (ρ T : ℝ) (u : E3) (g : E3 → ℝ) (w : E3) :
    galileanNormalizedDensity ρ T u g w = (ρ⁻¹ * T ^ ((3 : ℝ) / 2)) * g (u + √T • w) := rfl

/-- General Maxwellian equilibrium:
`M_{ρ,u,T}(v) = ρ (2 π T)^{-3/2} exp(-|v - u|² / (2 T))`. -/
noncomputable def generalMaxwellian (ρ T : ℝ) (u : E3) (v : E3) : ℝ :=
  ρ * (2 * Real.pi * T) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * T))

/-- Unfolding lemma for `generalMaxwellian`. -/
theorem generalMaxwellian_def (ρ T : ℝ) (u : E3) (v : E3) :
    generalMaxwellian ρ T u v =
      ρ * (2 * Real.pi * T) ^ (-(3 : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * T)) := rfl

/-- Positivity of `generalMaxwellian` when `0 < ρ` and `0 < T`. -/
theorem generalMaxwellian_pos {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u v : E3) :
    0 < generalMaxwellian ρ T u v :=
  mul_pos (mul_pos hρ (Real.rpow_pos_of_pos (by positivity) _)) (Real.exp_pos _)

private lemma integral_comp_add_smul_e3 {c : ℝ} (hc : 0 < c) (u : E3) {h : E3 → ℝ}
    (hh : Integrable h volume) :
    Integrable (fun w : E3 ↦ h (u + c • w)) volume ∧
      ∫ w : E3, h (u + c • w) = c ^ (-(3 : ℝ)) * ∫ v : E3, h v := by
  have hshift : Integrable (fun y : E3 ↦ h (u + y)) volume ∧
      ∫ y : E3, h (u + y) = ∫ v : E3, h v :=
    ⟨hh.comp_add_left u, integral_add_left_eq_self h u⟩
  let φ : E3 ≃ᵐ E3 := (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
  have hmap : Measure.map φ volume = ENNReal.ofReal ((c ^ Module.finrank ℝ E3)⁻¹) • volume := by
    change Measure.map (fun x : E3 ↦ c • x) volume = _
    rw [Measure.map_addHaar_smul volume hc.ne', abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le _))]
  have hint_smul : Integrable (fun w : E3 ↦ h (u + c • w)) volume := by
    have h1 : Integrable (fun y : E3 ↦ h (u + y)) (Measure.map φ volume) := by
      rw [hmap]
      exact hshift.1.smul_measure ENNReal.ofReal_ne_top
    exact (φ.measurableEmbedding.integrable_map_iff).mp h1
  refine ⟨hint_smul, ?_⟩
  have hmp : MeasurePreserving φ volume (Measure.map φ volume) := ⟨φ.measurable, rfl⟩
  rw [show (fun w : E3 ↦ h (u + c • w)) = fun w ↦ h (u + φ w) from rfl,
    hmp.integral_comp' (fun y : E3 ↦ h (u + y)), hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hc.le _)), smul_eq_mul, hshift.2,
    finrank_euclideanSpace_fin,
    show (c ^ (3 : ℕ))⁻¹ = c ^ (-(3 : ℝ)) by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hc.le]; norm_num]

private lemma sqrt_rpow_neg_three_mul_rpow_three_halves {T : ℝ} (hT : 0 < T) :
    √T ^ (-(3 : ℝ)) * T ^ ((3 : ℝ) / 2) = 1 := by
  have hsqT : 0 < √T := Real.sqrt_pos.mpr hT
  have hT_sq : T = √T ^ (2 : ℝ) := by rw [Real.rpow_two, Real.sq_sqrt hT.le]
  have hT_32 : T ^ ((3 : ℝ) / 2) = √T ^ (3 : ℝ) := by
    conv_lhs => rw [hT_sq]
    rw [← Real.rpow_mul hsqT.le]
    norm_num
  rw [hT_32, ← Real.rpow_add hsqT]
  norm_num

/-- **Galilean and scaling normalization**: if $g$ has mass $\rho > 0$, bulk
velocity $u \in \mathbb{R}^3$, and temperature $T > 0$ (i.e. $\int g = \rho$,
$\int v g(v) = \rho u$, $\int |v - u|^2 g(v) = 3\rho T$), then
$f(w) := \rho^{-1} T^{3/2} g(u + \sqrt{T}\,w)$ satisfies `IsNormalizedDensity f`. -/
theorem isNormalizedDensity_galileanNormalizedDensity {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T)
    (u : E3) {g : E3 → ℝ}
    (hg_int : Integrable g volume)
    (hg_mom : Integrable (fun v ↦ g v • v) volume)
    (hg_eng : Integrable (fun v ↦ ‖v - u‖ ^ 2 * g v) volume)
    (hmass : ∫ v, g v = ρ)
    (hmom : ∫ v, g v • v = ρ • u)
    (heng : ∫ v, ‖v - u‖ ^ 2 * g v = 3 * ρ * T) :
    IsNormalizedDensity (galileanNormalizedDensity ρ T u g) := by
  have hsqT : 0 < √T := Real.sqrt_pos.mpr hT
  have hcancel : √T ^ (-(3 : ℝ)) * T ^ ((3 : ℝ) / 2) = 1 :=
    sqrt_rpow_neg_three_mul_rpow_three_halves hT
  let c : ℝ := ρ⁻¹ * T ^ ((3 : ℝ) / 2)
  have h0 := integral_comp_add_smul_e3 hsqT u hg_int
  have h_int_f : ∫ w, galileanNormalizedDensity ρ T u g w = 1 := by
    rw [show galileanNormalizedDensity ρ T u g = fun w ↦ c * g (u + √T • w) from rfl,
      integral_const_mul, h0.2, hmass]
    dsimp only [c]
    calc ρ⁻¹ * T ^ ((3 : ℝ) / 2) * (√T ^ (-(3 : ℝ)) * ρ)
        = ρ⁻¹ * ρ * (√T ^ (-(3 : ℝ)) * T ^ ((3 : ℝ) / 2)) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hρ.ne', hcancel, mul_one]
  have hg_coord : ∀ i : Fin 3, Integrable (fun v : E3 ↦ g v * v i) volume := fun i ↦ by
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).integrable_comp hg_mom
    refine hcomp.congr (ae_of_all _ fun v ↦ ?_)
    simp [smul_eq_mul]
  have hg_coord_val : ∀ i : Fin 3, ∫ v : E3, g v * v i = ρ * u i := fun i ↦ by
    have hcomm :=
      ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ) hg_mom
    have heq : (fun v : E3 ↦ (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ) (g v • v)) =
        fun v ↦ g v * v i := funext fun v ↦ by simp [smul_eq_mul]
    rw [heq, hmom] at hcomm
    simpa [PiLp.smul_apply, smul_eq_mul, mul_comm] using hcomm
  have h_int_coord : ∀ i : Fin 3,
      Integrable (fun w : E3 ↦ galileanNormalizedDensity ρ T u g w * w i) volume ∧
        ∫ w : E3, galileanNormalizedDensity ρ T u g w * w i = 0 := fun i ↦ by
    have hsub_int : Integrable (fun v : E3 ↦ g v * (v i - u i)) volume :=
      ((hg_coord i).sub (hg_int.mul_const (u i))).congr
        (ae_of_all _ fun v ↦ by dsimp only [Pi.sub_apply]; ring)
    have hsub_val : ∫ v : E3, g v * (v i - u i) = 0 := by
      simp_rw [mul_sub]
      rw [integral_sub (hg_coord i) (hg_int.mul_const (u i)), integral_mul_const,
        hg_coord_val i, hmass]
      ring
    have hsc := integral_comp_add_smul_e3 hsqT u hsub_int
    have heq : (fun w : E3 ↦ galileanNormalizedDensity ρ T u g w * w i) =
        fun w ↦ (c * (√T)⁻¹) * (g (u + √T • w) * ((u + √T • w) i - u i)) := by
      funext w
      dsimp only [galileanNormalizedDensity, c]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
      field_simp [hsqT.ne']
    refine ⟨by rw [heq]; exact hsc.1.const_mul _, ?_⟩
    rw [heq, integral_const_mul, hsc.2, hsub_val, mul_zero, mul_zero]
  have h_int_v : ∫ w : E3, galileanNormalizedDensity ρ T u g w • w = 0 := by
    have hint_vec : Integrable (fun w : E3 ↦ galileanNormalizedDensity ρ T u g w • w) volume := by
      have heq_sum : (fun w : E3 ↦ galileanNormalizedDensity ρ T u g w • w) =
          fun w ↦ (galileanNormalizedDensity ρ T u g w * w 0) • EuclideanSpace.single 0 (1 : ℝ) +
            (galileanNormalizedDensity ρ T u g w * w 1) • EuclideanSpace.single 1 (1 : ℝ) +
            (galileanNormalizedDensity ρ T u g w * w 2) • EuclideanSpace.single 2 (1 : ℝ) := by
        funext w; ext j; fin_cases j <;> simp [PiLp.smul_apply, smul_eq_mul, mul_comm]
      rw [heq_sum]
      exact (((h_int_coord 0).1.smul_const _).add ((h_int_coord 1).1.smul_const _)).add
        ((h_int_coord 2).1.smul_const _)
    ext i
    have hcomm := ContinuousLinearMap.integral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ) hint_vec
    have heq : (fun w : E3 ↦ (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ)
        (galileanNormalizedDensity ρ T u g w • w)) =
        fun w ↦ galileanNormalizedDensity ρ T u g w * w i :=
      funext fun w ↦ by simp [smul_eq_mul]
    rw [heq, (h_int_coord i).2] at hcomm
    simpa using hcomm.symm
  have hsc_eng := integral_comp_add_smul_e3 hsqT u hg_eng
  have heq_eng : (fun w : E3 ↦ ‖w‖ ^ 2 * galileanNormalizedDensity ρ T u g w) =
      fun w ↦ (c * T⁻¹) * (‖(u + √T • w) - u‖ ^ 2 * g (u + √T • w)) := by
    funext w
    dsimp only [galileanNormalizedDensity, c]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsqT.le, mul_pow, Real.sq_sqrt hT.le]
    field_simp [hT.ne']
  have h_int_w2 : ∫ w : E3, ‖w‖ ^ 2 * galileanNormalizedDensity ρ T u g w = 3 := by
    rw [heq_eng, integral_const_mul, hsc_eng.2, heng]
    dsimp only [c]
    calc ρ⁻¹ * T ^ ((3 : ℝ) / 2) * T⁻¹ * (√T ^ (-(3 : ℝ)) * (3 * ρ * T))
        = 3 * (ρ⁻¹ * ρ) * (T⁻¹ * T) * (√T ^ (-(3 : ℝ)) * T ^ ((3 : ℝ) / 2)) := by ring
      _ = 3 := by rw [inv_mul_cancel₀ hρ.ne', inv_mul_cancel₀ hT.ne', hcancel]; ring
  exact ⟨h_int_f, h_int_v, h_int_w2⟩

/-- Relative Boltzmann entropy
$H(g|M_{\mathrm{eq}}) := \int g\log g - \int M_{\mathrm{eq}}\log M_{\mathrm{eq}}$
with respect to a general Maxwellian equilibrium. -/
noncomputable def relEntropyWRT (g M_eq : E3 → ℝ) : ℝ :=
  (∫ v, g v * Real.log (g v)) - (∫ v, M_eq v * Real.log (M_eq v))

/-- Unfolding lemma for `relEntropyWRT`. -/
theorem relEntropyWRT_def (g M_eq : E3 → ℝ) :
    relEntropyWRT g M_eq = (∫ v, g v * Real.log (g v)) - (∫ v, M_eq v * Real.log (M_eq v)) := rfl

private lemma generalMaxwellian_comp_add_sqrt_smul {ρ T : ℝ} (hT : 0 < T) (u w : E3) :
    generalMaxwellian ρ T u (u + √T • w) =
      (ρ⁻¹ * T ^ ((3 : ℝ) / 2))⁻¹ * standardMaxwellian w := by
  have hsqT : 0 < √T := Real.sqrt_pos.mpr hT
  have h2pi : (2 * Real.pi * T) ^ (-(3 : ℝ) / 2) =
      (2 * Real.pi) ^ (-3 / 2 : ℝ) * (T ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [Real.mul_rpow (by positivity) hT.le, ← Real.rpow_neg hT.le]
    congr 1; norm_num
  dsimp only [generalMaxwellian, standardMaxwellian]
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsqT.le, mul_pow, Real.sq_sqrt hT.le,
    show -(T * ‖w‖ ^ 2) / (2 * T) = -‖w‖ ^ 2 / 2 by field_simp [hT.ne'],
    mul_inv, inv_inv, h2pi]
  ring

private lemma galilean_scale_params {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) :
    0 < √T ∧ √T ^ (-(3 : ℝ)) * T ^ ((3 : ℝ) / 2) = 1 ∧ 0 < ρ⁻¹ * T ^ ((3 : ℝ) / 2) :=
  ⟨Real.sqrt_pos.mpr hT, sqrt_rpow_neg_three_mul_rpow_three_halves hT,
    mul_pos (inv_pos.mpr hρ) (Real.rpow_pos_of_pos hT _)⟩

/-- Scaling identity for relative entropy under Galilean and temperature normalization:
$H(g|M_{\rho,u,T}) = \rho\,H(f|M)$. -/
theorem relEntropyWRT_generalMaxwellian_eq {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u : E3)
    {g : E3 → ℝ} (hg_pos : ∀ v, 0 < g v)
    (hg_int : Integrable g volume)
    (hg_log : Integrable (fun v ↦ g v * Real.log (g v)) volume)
    (hmass : ∫ v, g v = ρ) :
    relEntropyWRT g (generalMaxwellian ρ T u) =
      ρ * relEntropyLandau (galileanNormalizedDensity ρ T u g) := by
  obtain ⟨hsqT, hcancel, hc_pos⟩ := galilean_scale_params hρ hT
  let c : ℝ := ρ⁻¹ * T ^ ((3 : ℝ) / 2)
  let f : E3 → ℝ := galileanNormalizedDensity ρ T u g
  have hf_pos : ∀ w, 0 < f w := fun w ↦ mul_pos hc_pos (hg_pos _)
  have hf_int_pair := integral_comp_add_smul_e3 hsqT u hg_int
  have hf_int : Integrable f volume := by
    change Integrable (fun w ↦ c * g (u + √T • w)) volume
    exact hf_int_pair.1.const_mul c
  have hf_int_val : ∫ w, f w = 1 := by
    rw [show f = fun w ↦ c * g (u + √T • w) from rfl, integral_const_mul, hf_int_pair.2, hmass]
    dsimp only [c]
    calc ρ⁻¹ * T ^ ((3 : ℝ) / 2) * (√T ^ (-(3 : ℝ)) * ρ)
        = ρ⁻¹ * ρ * (√T ^ (-(3 : ℝ)) * T ^ ((3 : ℝ) / 2)) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hρ.ne', hcancel, mul_one]
  have hT32_inv : (√T ^ (-(3 : ℝ)))⁻¹ = T ^ ((3 : ℝ) / 2) :=
    inv_eq_of_mul_eq_one_right hcancel
  have hg_log_sc := integral_comp_add_smul_e3 hsqT u hg_log
  have h_glog : ∫ v, g v * Real.log (g v) =
      ρ * ((∫ w, f w * Real.log (f w)) + Real.log c⁻¹) := by
    have h1 : ∫ v, g v * Real.log (g v) =
        T ^ ((3 : ℝ) / 2) * ∫ w, g (u + √T • w) * Real.log (g (u + √T • w)) := by
      rw [← hT32_inv, hg_log_sc.2]
      have hne : √T ^ (-(3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hsqT _).ne'
      field_simp [hne]
    have hrew : (fun w : E3 ↦ g (u + √T • w) * Real.log (g (u + √T • w))) =
        fun w ↦ c⁻¹ * (f w * Real.log (f w)) + (c⁻¹ * Real.log c⁻¹) * f w := by
      funext w
      have hgw : g (u + √T • w) = c⁻¹ * f w := by
        dsimp only [f, galileanNormalizedDensity, c]
        field_simp [hc_pos.ne']
      rw [hgw, Real.log_mul (inv_ne_zero hc_pos.ne') (hf_pos w).ne']
      ring
    have hflog_int : Integrable (fun w ↦ f w * Real.log (f w)) volume := by
      have hsub : (fun w : E3 ↦ f w * Real.log (f w)) =
          fun w ↦ c * (g (u + √T • w) * Real.log (g (u + √T • w))) - Real.log c⁻¹ * f w := by
        funext w
        rw [congrFun hrew w, mul_add]
        have h1 : c * (c⁻¹ * (f w * Real.log (f w))) = f w * Real.log (f w) := by
          rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
        have h2 : c * (c⁻¹ * Real.log c⁻¹ * f w) = Real.log c⁻¹ * f w := by
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
        rw [h1, h2, add_sub_cancel_right]
      rw [hsub]
      exact (hg_log_sc.1.const_mul c).sub (hf_int.const_mul _)
    rw [h1, hrew, integral_add (hflog_int.const_mul c⁻¹) (hf_int.const_mul _),
      integral_const_mul, integral_const_mul, hf_int_val]
    dsimp only [c]
    calc T ^ ((3 : ℝ) / 2) *
          ((ρ⁻¹ * T ^ ((3 : ℝ) / 2))⁻¹ * (∫ w, f w * Real.log (f w)) +
            (ρ⁻¹ * T ^ ((3 : ℝ) / 2))⁻¹ * Real.log (ρ⁻¹ * T ^ ((3 : ℝ) / 2))⁻¹ * 1)
        = ρ * (T ^ ((3 : ℝ) / 2) * (T ^ ((3 : ℝ) / 2))⁻¹) *
            ((∫ w, f w * Real.log (f w)) + Real.log (ρ⁻¹ * T ^ ((3 : ℝ) / 2))⁻¹) := by
          rw [mul_inv, inv_inv]; ring
      _ = ρ * ((∫ w, f w * Real.log (f w)) + Real.log (ρ⁻¹ * T ^ ((3 : ℝ) / 2))⁻¹) := by
          rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hT _).ne', mul_one]
  have hM_log_int :
      Integrable (fun w : E3 ↦ standardMaxwellian w * Real.log (standardMaxwellian w)) volume :=
    (integrable_mul_log_standardMaxwellian isNormalizedDensity_standardMaxwellian).1
  have hM_log : ∫ v, generalMaxwellian ρ T u v * Real.log (generalMaxwellian ρ T u v) =
      ρ * ((∫ w, standardMaxwellian w * Real.log (standardMaxwellian w)) + Real.log c⁻¹) := by
    have hM_int :
        Integrable (fun v ↦ generalMaxwellian ρ T u v * Real.log (generalMaxwellian ρ T u v))
          volume := by
      have hsc_back := integral_comp_add_smul_e3 (inv_pos.mpr hsqT) (-((√T)⁻¹ • u)) hM_log_int
      have hback_eq :
          (fun v : E3 ↦ generalMaxwellian ρ T u v * Real.log (generalMaxwellian ρ T u v)) =
          fun v ↦ c⁻¹ * (standardMaxwellian (-((√T)⁻¹ • u) + (√T)⁻¹ • v) *
              Real.log (standardMaxwellian (-((√T)⁻¹ • u) + (√T)⁻¹ • v))) +
            (c⁻¹ * Real.log c⁻¹) * standardMaxwellian (-((√T)⁻¹ • u) + (√T)⁻¹ • v) := by
        funext v
        have hv_eq : u + √T • (-((√T)⁻¹ • u) + (√T)⁻¹ • v) = v := by
          rw [smul_add, smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ hsqT.ne', one_smul,
            one_smul, add_neg_cancel_left]
        have hMv : generalMaxwellian ρ T u v =
            c⁻¹ * standardMaxwellian (-((√T)⁻¹ • u) + (√T)⁻¹ • v) := by
          conv_lhs => rw [← hv_eq]
          exact generalMaxwellian_comp_add_sqrt_smul hT u _
        rw [hMv, Real.log_mul (inv_ne_zero hc_pos.ne') (standardMaxwellian_pos _).ne']
        ring
      have hM_base := integral_comp_add_smul_e3 (inv_pos.mpr hsqT) (-((√T)⁻¹ • u))
        integrable_standardMaxwellian
      rw [hback_eq]
      exact (hsc_back.1.const_mul c⁻¹).add (hM_base.1.const_mul (c⁻¹ * Real.log c⁻¹))
    have hM_sc := integral_comp_add_smul_e3 hsqT u hM_int
    have h1 : ∫ v, generalMaxwellian ρ T u v * Real.log (generalMaxwellian ρ T u v) =
        T ^ ((3 : ℝ) / 2) * ∫ w, generalMaxwellian ρ T u (u + √T • w) *
          Real.log (generalMaxwellian ρ T u (u + √T • w)) := by
      rw [← hT32_inv, hM_sc.2]
      have hne : √T ^ (-(3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hsqT _).ne'
      field_simp [hne]
    have hrew : (fun w : E3 ↦ generalMaxwellian ρ T u (u + √T • w) *
          Real.log (generalMaxwellian ρ T u (u + √T • w))) =
        fun w ↦ c⁻¹ * (standardMaxwellian w * Real.log (standardMaxwellian w)) +
          (c⁻¹ * Real.log c⁻¹) * standardMaxwellian w := by
      funext w
      rw [generalMaxwellian_comp_add_sqrt_smul hT,
        Real.log_mul (inv_ne_zero hc_pos.ne') (standardMaxwellian_pos w).ne']
      ring
    rw [h1, hrew, integral_add (hM_log_int.const_mul c⁻¹)
      (integrable_standardMaxwellian.const_mul _), integral_const_mul, integral_const_mul,
      isNormalizedDensity_standardMaxwellian.1]
    dsimp only [c]
    calc T ^ ((3 : ℝ) / 2) *
          ((ρ⁻¹ * T ^ ((3 : ℝ) / 2))⁻¹ *
              (∫ w, standardMaxwellian w * Real.log (standardMaxwellian w)) +
            (ρ⁻¹ * T ^ ((3 : ℝ) / 2))⁻¹ * Real.log (ρ⁻¹ * T ^ ((3 : ℝ) / 2))⁻¹ * 1)
        = ρ * (T ^ ((3 : ℝ) / 2) * (T ^ ((3 : ℝ) / 2))⁻¹) *
            ((∫ w, standardMaxwellian w * Real.log (standardMaxwellian w)) +
              Real.log (ρ⁻¹ * T ^ ((3 : ℝ) / 2))⁻¹) := by
          rw [mul_inv, inv_inv]; ring
      _ = ρ * ((∫ w, standardMaxwellian w * Real.log (standardMaxwellian w)) +
            Real.log (ρ⁻¹ * T ^ ((3 : ℝ) / 2))⁻¹) := by
          rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hT _).ne', mul_one]
  rw [relEntropyWRT_def, h_glog, hM_log]
  dsimp only [relEntropyLandau, f]
  ring

private lemma grad_galileanNormalizedDensity {ρ T : ℝ} (_hT : 0 < T) (u : E3) {g : E3 → ℝ}
    (hg_cd : ContDiff ℝ 1 g) (w : E3) :
    ∇ (galileanNormalizedDensity ρ T u g) w =
      ((ρ⁻¹ * T ^ ((3 : ℝ) / 2)) * √T) • ∇ g (u + √T • w) := by
  ext i
  rw [grad_coord_eq_fderiv, PiLp.smul_apply, smul_eq_mul]
  let γ : ℝ → E3 := fun t ↦ w + t • EuclideanSpace.single i (1 : ℝ)
  have hγ0 : γ 0 = w := by simp [γ]
  have hγ_d : HasDerivAt γ (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa [γ] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add w
  let η : ℝ → E3 := fun t ↦ u + √T • γ t
  have hη0 : η 0 = u + √T • w := by simp [η, hγ0]
  have hη_d : HasDerivAt η (√T • EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa [η] using (hγ_d.const_smul √T).const_add u
  have hg_at : HasFDerivAt g (fderiv ℝ g (u + √T • w)) (η 0) := by
    rw [hη0]; exact (hg_cd.differentiable one_ne_zero _).hasFDerivAt
  have hcomp : HasDerivAt (galileanNormalizedDensity ρ T u g ∘ γ)
      ((ρ⁻¹ * T ^ ((3 : ℝ) / 2)) * (√T * ∇ g (u + √T • w) i)) 0 := by
    have hc := (hg_at.comp_hasDerivAt 0 hη_d).const_mul (ρ⁻¹ * T ^ ((3 : ℝ) / 2))
    rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← grad_coord_eq_fderiv] at hc
    exact hc
  have hf_cd : ContDiff ℝ 1 (galileanNormalizedDensity ρ T u g) :=
    contDiff_const.mul (hg_cd.comp (contDiff_const.add (contDiff_id.const_smul √T)))
  have hf_at : HasFDerivAt (galileanNormalizedDensity ρ T u g)
      (fderiv ℝ (galileanNormalizedDensity ρ T u g) w) (γ 0) := by
    rw [hγ0]; exact (hf_cd.differentiable one_ne_zero w).hasFDerivAt
  have hu := (hf_at.comp_hasDerivAt 0 hγ_d).unique hcomp
  linarith

private lemma grad_generalMaxwellian {ρ T : ℝ} (hT : 0 < T) (u v : E3) :
    ∇ (generalMaxwellian ρ T u) v = (-(generalMaxwellian ρ T u v * T⁻¹)) • (v - u) := by
  ext i
  rw [grad_coord_eq_fderiv, PiLp.smul_apply, smul_eq_mul]
  let γ : ℝ → E3 := fun t ↦ v + t • EuclideanSpace.single i (1 : ℝ)
  have hγ0 : γ 0 = v := by simp [γ]
  have hγ_d : HasDerivAt γ (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa [γ] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add v
  have hline : ∀ j : Fin 3,
      HasDerivAt (fun t : ℝ ↦ γ t j - u j) (if j = i then 1 else 0) 0 := fun j ↦ by
    have hc : (fun t : ℝ ↦ γ t j - u j) =
        fun t ↦ (v j - u j) + t * (if j = i then 1 else 0) := by
      funext t; simp [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hc]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then (1 : ℝ) else 0)).const_add
      (v j - u j)
  have hnorm_γ : ∀ t : ℝ,
      ‖γ t - u‖ ^ 2 = (γ t 0 - u 0) ^ 2 + ((γ t 1 - u 1) ^ 2 + (γ t 2 - u 2) ^ 2) := fun t ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs]; ring
  have hcomp : HasDerivAt (generalMaxwellian ρ T u ∘ γ)
      (-(generalMaxwellian ρ T u v * T⁻¹) * (v i - u i)) 0 := by
    have hraw := (((((hline 0).pow 2).add ((hline 1).pow 2)).add
      ((hline 2).pow 2)).neg.div_const (2 * T)).exp.const_mul
      (ρ * (2 * Real.pi * T) ^ (-(3 : ℝ) / 2))
    have hval : (ρ * (2 * Real.pi * T) ^ (-(3 : ℝ) / 2)) *
        (Real.exp (-((γ 0 0 - u 0) ^ 2 + ((γ 0 1 - u 1) ^ 2 + (γ 0 2 - u 2) ^ 2)) / (2 * T)) *
          (-((2 * (γ 0 0 - u 0) ^ 1 * if (0 : Fin 3) = i then 1 else 0) +
            ((2 * (γ 0 1 - u 1) ^ 1 * if (1 : Fin 3) = i then 1 else 0) +
              2 * (γ 0 2 - u 2) ^ 1 * if (2 : Fin 3) = i then 1 else 0)) / (2 * T))) =
        -(generalMaxwellian ρ T u v * T⁻¹) * (v i - u i) := by
      rw [hγ0, generalMaxwellian_def]
      fin_cases i <;> dsimp only <;>
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
          add_assoc] <;> field_simp [hT.ne']
    have heq_fn : generalMaxwellian ρ T u ∘ γ = fun t : ℝ ↦
        (ρ * (2 * Real.pi * T) ^ (-(3 : ℝ) / 2)) *
          Real.exp (-((γ t 0 - u 0) ^ 2 + ((γ t 1 - u 1) ^ 2 + (γ t 2 - u 2) ^ 2)) / (2 * T)) := by
      funext t; simp [generalMaxwellian_def, hnorm_γ t]
    rw [heq_fn, ← hval]
    simpa only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply, Nat.add_one_sub_one, pow_one,
      Nat.cast_ofNat, add_assoc] using hraw
  have hf_cd : ContDiff ℝ 1 (generalMaxwellian ρ T u) :=
    contDiff_const.mul
      ((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg.div_const (2 * T)).exp)
  have hf_at : HasFDerivAt (generalMaxwellian ρ T u)
      (fderiv ℝ (generalMaxwellian ρ T u) v) (γ 0) := by
    rw [hγ0]; exact (hf_cd.differentiable one_ne_zero v).hasFDerivAt
  simpa [hγ0] using (hf_at.comp_hasDerivAt 0 hγ_d).unique hcomp

/-- Scaling identity for relative Fisher information under Galilean and temperature
normalization: $F_{\mathrm{rel}}(f) = \rho^{-1} T\,F_{\mathrm{rel}}(g|M_{\rho,u,T})$. -/
theorem relFisherInfo_galileanNormalizedDensity {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u : E3)
    {g : E3 → ℝ} (hg_pos : ∀ v, 0 < g v) (hg_cd : ContDiff ℝ 1 g)
    (hg_fisher : Integrable (fun v ↦
      ‖(g v)⁻¹ • ∇ g v - (generalMaxwellian ρ T u v)⁻¹ • ∇ (generalMaxwellian ρ T u) v‖ ^ 2 * g v)
      volume) :
    relFisherInfo (galileanNormalizedDensity ρ T u g) =
      ρ⁻¹ * T * relFisherInfoWRT g (generalMaxwellian ρ T u) := by
  obtain ⟨hsqT, hcancel, hc_pos⟩ := galilean_scale_params hρ hT
  let c : ℝ := ρ⁻¹ * T ^ ((3 : ℝ) / 2)
  let f : E3 → ℝ := galileanNormalizedDensity ρ T u g
  have hvec : ∀ w : E3, (f w)⁻¹ • ∇ f w + w =
      √T • ((g (u + √T • w))⁻¹ • ∇ g (u + √T • w) -
        (generalMaxwellian ρ T u (u + √T • w))⁻¹ • ∇ (generalMaxwellian ρ T u) (u + √T • w)) := by
    intro w
    have hgrad_f : ∇ f w = (c * √T) • ∇ g (u + √T • w) :=
      grad_galileanNormalizedDensity hT u hg_cd w
    have hfw : f w = c * g (u + √T • w) := rfl
    have hgrad_M := grad_generalMaxwellian (ρ := ρ) hT u (u + √T • w)
    have hM_ne : generalMaxwellian ρ T u (u + √T • w) ≠ 0 :=
      (generalMaxwellian_pos hρ hT u _).ne'
    rw [hfw, hgrad_f, hgrad_M, add_sub_cancel_left, smul_smul, smul_smul, smul_sub, smul_smul,
      smul_smul, smul_smul]
    have hc1 : (c * g (u + √T • w))⁻¹ * (c * √T) = √T * (g (u + √T • w))⁻¹ := by
      field_simp [hc_pos.ne', (hg_pos _).ne']
      exact div_self hc_pos.ne'
    have hc2 : √T * ((generalMaxwellian ρ T u (u + √T • w))⁻¹ *
        -(generalMaxwellian ρ T u (u + √T • w) * T⁻¹)) * √T = -1 := by
      have hsq : √T * √T = T := Real.mul_self_sqrt hT.le
      field_simp [hM_ne, hT.ne']
      nlinarith
    rw [hc1, hc2, neg_one_smul, sub_neg_eq_add]
  have hpt : (fun w : E3 ↦ ‖(f w)⁻¹ • ∇ f w + w‖ ^ 2 * f w) =
      fun w ↦ (T * c) *
        (‖(g (u + √T • w))⁻¹ • ∇ g (u + √T • w) -
          (generalMaxwellian ρ T u (u + √T • w))⁻¹ • ∇ (generalMaxwellian ρ T u) (u + √T • w)‖ ^ 2 *
          g (u + √T • w)) := by
    funext w
    rw [hvec w, norm_smul, Real.norm_of_nonneg hsqT.le, mul_pow, Real.sq_sqrt hT.le]
    dsimp only [f, galileanNormalizedDensity, c]
    ring
  have hsc := integral_comp_add_smul_e3 hsqT u hg_fisher
  rw [relFisherInfo_def, hpt, integral_const_mul, hsc.2, relFisherInfoWRT_def]
  dsimp only [c]
  calc T * (ρ⁻¹ * T ^ ((3 : ℝ) / 2)) *
        (√T ^ (-(3 : ℝ)) * relFisherInfoWRT g (generalMaxwellian ρ T u))
      = ρ⁻¹ * T * (√T ^ (-(3 : ℝ)) * T ^ ((3 : ℝ) / 2)) *
          relFisherInfoWRT g (generalMaxwellian ρ T u) := by ring
    _ = ρ⁻¹ * T * relFisherInfoWRT g (generalMaxwellian ρ T u) := by rw [hcancel, mul_one]

/-- Scaling identity for Landau entropy dissipation under Galilean and temperature normalization:
$D_\gamma(f) = \rho^{-2} T^{-\gamma/2}\,D_\gamma(g)$. -/
theorem landauDissipation_galileanNormalizedDensity {γ ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (u : E3)
    {g : E3 → ℝ} (hg_pos : ∀ v, 0 < g v) (hg_cd : ContDiff ℝ 1 g) :
    landauDissipation γ (galileanNormalizedDensity ρ T u g) =
      ρ ^ (-(2 : ℝ)) * T ^ (-γ / 2) * landauDissipation γ g := by
  obtain ⟨hsqT, hcancel, hc_pos⟩ := galilean_scale_params hρ hT
  let c : ℝ := ρ⁻¹ * T ^ ((3 : ℝ) / 2)
  let f : E3 → ℝ := galileanNormalizedDensity ρ T u g
  have hlog_grad : ∀ w : E3, (f w)⁻¹ • ∇ f w = √T • ((g (u + √T • w))⁻¹ • ∇ g (u + √T • w)) := by
    intro w
    have hgrad_f : ∇ f w = (c * √T) • ∇ g (u + √T • w) :=
      grad_galileanNormalizedDensity hT u hg_cd w
    have hfw : f w = c * g (u + √T • w) := rfl
    rw [hfw, hgrad_f, smul_smul, smul_smul]
    congr 1
    field_simp [hc_pos.ne', (hg_pos _).ne']
    exact div_self hc_pos.ne'
  have hproj_scale : ∀ (x y : E3), orthProjPerp (√T • x) y = orthProjPerp x y := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    · have hsx : √T • x ≠ 0 := smul_ne_zero hsqT.ne' hx
      have hnx : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
      rw [orthProjPerp_of_ne_zero hsx, orthProjPerp_of_ne_zero hx, inner_smul_left,
        starRingEnd_apply, star_trivial, norm_smul, Real.norm_of_nonneg hsqT.le, mul_pow,
        Real.sq_sqrt hT.le, smul_smul]
      congr 2
      field_simp [hT.ne', hnx]
      rw [Real.sq_sqrt hT.le]
      ring
  let α : ℝ := c ^ 2 * √T ^ (-(γ + 2)) * T
  have hpt : ∀ w₁ w₂ : E3,
      landauDissipationIntegrand γ f (w₁, w₂) =
        α * landauDissipationIntegrand γ g (u + √T • w₁, u + √T • w₂) := by
    intro w₁ w₂
    rw [landauDissipationIntegrand_def, landauDissipationIntegrand_def]
    dsimp only
    have hdiff : (u + √T • w₁) - (u + √T • w₂) = √T • (w₁ - w₂) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub]
    have hnorm : ‖w₁ - w₂‖ ^ (2 + γ) =
        √T ^ (-(γ + 2)) * ‖(u + √T • w₁) - (u + √T • w₂)‖ ^ (2 + γ) := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg hsqT.le,
        Real.mul_rpow hsqT.le (norm_nonneg _), ← mul_assoc, ← Real.rpow_add hsqT]
      have hexp : -(γ + 2) + (2 + γ) = 0 := by ring
      rw [hexp, Real.rpow_zero, one_mul]
    have hproj : orthProjPerp (w₁ - w₂) = orthProjPerp ((u + √T • w₁) - (u + √T • w₂)) := by
      ext y; rw [hdiff, hproj_scale]
    rw [hlog_grad w₁, hlog_grad w₂, ← smul_sub, map_smul, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, hnorm, hproj]
    have hfw1 : f w₁ = c * g (u + √T • w₁) := rfl
    have hfw2 : f w₂ = c * g (u + √T • w₂) := rfl
    rw [hfw1, hfw2, ← mul_assoc √T √T, Real.mul_self_sqrt hT.le]
    dsimp only [α]
    ring
  have hα_eq : α * (√T ^ (-(3 : ℝ)) * √T ^ (-(3 : ℝ))) = ρ ^ (-(2 : ℝ)) * T ^ (-γ / 2) := by
    dsimp only [α, c]
    have hT_sq : T = √T ^ (2 : ℝ) := by rw [Real.rpow_two, Real.sq_sqrt hT.le]
    have hT_pow : T ^ (-γ / 2) = √T ^ (-γ) := by
      conv_lhs => rw [hT_sq]
      rw [← Real.rpow_mul hsqT.le]
      congr 1; ring
    rw [hT_pow]
    calc (ρ⁻¹ * T ^ ((3 : ℝ) / 2)) ^ 2 * √T ^ (-(γ + 2)) * T * (√T ^ (-(3 : ℝ)) * √T ^ (-(3 : ℝ)))
        = (ρ⁻¹) ^ 2 * (√T ^ (-(3 : ℝ)) * T ^ ((3 : ℝ) / 2)) ^ 2 *
            (√T ^ (-(γ + 2)) * T) := by ring
      _ = (ρ⁻¹) ^ 2 * 1 ^ 2 * (√T ^ (-(γ + 2)) * √T ^ (2 : ℝ)) := by
            rw [hcancel, ← hT_sq]
      _ = ρ ^ (-(2 : ℝ)) * √T ^ (-γ) := by
            rw [one_pow, mul_one, ← Real.rpow_add hsqT, Real.rpow_neg hρ.le,
              show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, inv_pow]
            congr 2; ring
  let T_aff : E3 ≃ᵐ E3 :=
    ((Homeomorph.smulOfNeZero √T hsqT.ne').trans (Homeomorph.addLeft u)).toMeasurableEquiv
  have hT_aff_apply : ∀ w : E3, T_aff w = u + √T • w := fun _ ↦ rfl
  have hmap_aff : Measure.map T_aff volume = ENNReal.ofReal (√T ^ (-(3 : ℝ))) • volume := by
    let φ₁ : E3 → E3 := fun x ↦ √T • x
    let φ₂ : E3 → E3 := fun x ↦ u + x
    have hcomp : (⇑T_aff : E3 → E3) = φ₂ ∘ φ₁ := rfl
    have hmap_comp : Measure.map (φ₂ ∘ φ₁) volume = Measure.map φ₂ (Measure.map φ₁ volume) :=
      (Measure.map_map (continuous_const_add u).measurable
        (continuous_const_smul √T).measurable).symm
    have hmap₁ : Measure.map φ₁ volume = ENNReal.ofReal (√T ^ (-(3 : ℝ))) • volume := by
      rw [Measure.map_addHaar_smul volume hsqT.ne',
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hsqT.le _)), finrank_euclideanSpace_fin,
        show (√T ^ (3 : ℕ))⁻¹ = √T ^ (-(3 : ℝ)) by
          rw [← Real.rpow_natCast, ← Real.rpow_neg hsqT.le]; norm_num]
    have hmap₂ : Measure.map φ₂ volume = volume := map_add_left_eq_self volume u
    calc Measure.map T_aff volume
        = Measure.map φ₂ (Measure.map φ₁ volume) := by rw [hcomp, hmap_comp]
      _ = Measure.map φ₂ (ENNReal.ofReal (√T ^ (-(3 : ℝ))) • volume) := by rw [hmap₁]
      _ = ENNReal.ofReal (√T ^ (-(3 : ℝ))) • Measure.map φ₂ volume :=
          Measure.map_smul (ENNReal.ofReal (√T ^ (-(3 : ℝ))))
            (continuous_const_add u).measurable.aemeasurable
      _ = ENNReal.ofReal (√T ^ (-(3 : ℝ))) • volume := by rw [hmap₂]
  let Φ : (E3 × E3) ≃ᵐ (E3 × E3) := T_aff.prodCongr T_aff
  have hmap_Φ : Measure.map Φ (volume.prod volume) =
      ENNReal.ofReal (√T ^ (-(3 : ℝ)) * √T ^ (-(3 : ℝ))) • (volume.prod volume) := by
    have hΦ_eq : (⇑Φ : E3 × E3 → E3 × E3) = Prod.map (⇑T_aff) (⇑T_aff) := rfl
    rw [hΦ_eq, ← Measure.map_prod_map _ _ T_aff.measurable T_aff.measurable, hmap_aff,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hsqT.le _)]
  have hint_prod : ∫ p : E3 × E3, landauDissipationIntegrand γ g (u + √T • p.1, u + √T • p.2)
      ∂(volume.prod volume) =
      (√T ^ (-(3 : ℝ)) * √T ^ (-(3 : ℝ))) * landauDissipation γ g := by
    have h1 : (fun p : E3 × E3 ↦ landauDissipationIntegrand γ g (u + √T • p.1, u + √T • p.2)) =
        fun p ↦ landauDissipationIntegrand γ g (Φ p) := rfl
    rw [h1, ← integral_map_equiv Φ (landauDissipationIntegrand γ g), hmap_Φ,
      integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hsqT.le _)
        (Real.rpow_nonneg hsqT.le _)), smul_eq_mul, landauDissipation_def]
  rw [landauDissipation_def,
    show landauDissipationIntegrand γ f =
      fun p ↦ α * landauDissipationIntegrand γ g (u + √T • p.1, u + √T • p.2) from
        funext fun p ↦ hpt p.1 p.2,
    integral_const_mul, hint_prod, ← mul_assoc, hα_eq]

end GalileanScaling

end Papers.arxiv_2401_02877

