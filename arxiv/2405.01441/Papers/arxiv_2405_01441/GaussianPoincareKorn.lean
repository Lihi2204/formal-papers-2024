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

public import Papers.arxiv_2405_01441.GaussianAdmissibleApprox

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2405_01441.MehlerSemigroup
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Poincare

/-!
# Sharp Gaussian Poincaré--Korn Inequality and Constant

Sharp Gaussian Poincaré--Korn constant $C_{PK}(\gamma) = 1$ in dimensions $n \ge 2$
(Proposition 1, Part A) together with the universal upper bound $C_{PK}(\gamma) \le 1$ in all
finite dimensions, proved for Thomas A. Courtade and Max Fathi, *Stability of the Poincaré--Korn
inequality* (`arXiv:2405.01441v1`, `main.tex`), under standard Lean
axioms.

## Main declarations

- Universal Gaussian Poincaré--Korn upper bound:
  `Papers.arxiv_2405_01441.poincareKornInequality_stdGaussian`,
  `Papers.arxiv_2405_01441.poincareKornConstant_stdGaussian_le_one`.
- Sharp Gaussian Poincaré--Korn constant in dimension $\ge 2$:
  `Papers.arxiv_2405_01441.one_le_poincareKornConstant_stdGaussian`,
  `Papers.arxiv_2405_01441.poincareKornConstant_stdGaussian`,
  `Papers.arxiv_2405_01441.poincareKornConstant_stdGaussian_euclideanSpace`.

## Source correspondence

- Section 1 (`main.tex` lines 105--110, Proposition 1 Part A): standard Gaussian normalization
  $C_{PK}(\gamma) = 1$ for $n \ge 2$.

## Formalization Notes

See `Papers/arxiv_2405_01441/PoincareKorn.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Universal Gaussian Poincaré--Korn upper bound** (Proposition 1, Part A upper bound):
on any finite-dimensional real inner product space $E$, the standard Gaussian measure $\gamma$
satisfies the Poincaré--Korn inequality with constant $C = 1$. -/
theorem poincareKornInequality_stdGaussian :
    PoincareKornInequality (stdGaussian E) 1 := by
  rw [poincareKornInequality_iff_of_memLp_id
    (isProbIsotropicMeasure_stdGaussian E).memLp_two_id]
  intro u hu
  simpa using poincareKorn_isAdmissiblePKField hu

/-- **Upper bound $C_{PK}(\gamma) \le 1$** for the standard Gaussian measure in every finite
dimension. -/
theorem poincareKornConstant_stdGaussian_le_one :
    poincareKornConstant (stdGaussian E) ≤ 1 := by
  simpa using (poincareKornInequality_stdGaussian (E := E)).poincareKornConstant_le (C := 1)

/-- **Sharp lower bound $1 \le C_{PK}(\gamma)$ in dimension $n \ge 2$** (Proposition 1, Part A
lower bound): when $\dim E \ge 2$, the explicit incompressible-type vector field
$u(x) = (1 - \langle x, e_1 \rangle^2) e_0 + \langle x, e_0 \rangle \langle x, e_1 \rangle e_1$
is admissible with $a_u = 0$, $\int \|u\|^2 \, d\gamma = 3$, and
$2 \int \|\nabla_s u\|_{\mathrm{HS}}^2 \, d\gamma = 3$, forcing $C_{PK}(\gamma) \ge 1$. -/
theorem one_le_poincareKornConstant_stdGaussian (hfin : 2 ≤ Module.finrank ℝ E) :
    1 ≤ poincareKornConstant (stdGaussian E) := by
  let γ := stdGaussian E
  let b := stdOrthonormalBasis ℝ E
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  let e₀ : E := b i₀
  let e₁ : E := b i₁
  let p₀ : E →L[ℝ] ℝ := innerSL ℝ e₀
  let p₁ : E →L[ℝ] ℝ := innerSL ℝ e₁
  let u : E → E := fun x ↦ (1 - (p₁ x) ^ 2) • e₀ + (p₀ x * p₁ x) • e₁
  have hp₀_apply (x : E) : p₀ x = ⟪e₀, x⟫_ℝ := rfl
  have hp₁_apply (x : E) : p₁ x = ⟪e₁, x⟫_ℝ := rfl
  have he₀_norm : ‖e₀‖ = 1 := b.orthonormal.1 i₀
  have he₁_norm : ‖e₁‖ = 1 := b.orthonormal.1 i₁
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := b.orthonormal.2 hne
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := b.orthonormal.2 hne.symm
  let T₀ : E →L[ℝ] E := p₁.smulRight e₀
  let T₁ : E →L[ℝ] E := p₀.smulRight e₁
  let T₂ : E →L[ℝ] E := p₁.smulRight e₁
  have hu_fderiv (x : E) :
      HasFDerivAt u
        (-(2 * p₁ x) • T₀ + (p₁ x) • T₁ + (p₀ x) • T₂) x := by
    have h1 : HasFDerivAt (fun y : E ↦ 1 - (p₁ y) ^ 2) (-(2 * p₁ x) • p₁) x := by
      have hsq : HasFDerivAt (fun y : E ↦ (p₁ y) ^ 2) ((2 * p₁ x) • p₁) x := by
        refine ((p₁.hasFDerivAt (x := x)).pow 2).congr_fderiv ?_
        ext v; simp
      exact ((hasFDerivAt_const (1 : ℝ) x).sub hsq).congr_fderiv (by ext v; simp)
    have h2 : HasFDerivAt (fun y : E ↦ p₀ y * p₁ y) ((p₁ x) • p₀ + (p₀ x) • p₁) x := by
      refine ((p₀.hasFDerivAt (x := x)).mul (p₁.hasFDerivAt (x := x))).congr_fderiv ?_
      ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    refine ((h1.smul_const e₀).add (h2.smul_const e₁)).congr_fderiv ?_
    ext v
    simp only [T₀, T₁, T₂, add_apply, neg_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, add_smul, neg_smul]
    module
  have hu_diff : Differentiable ℝ u := fun x ↦ (hu_fderiv x).differentiableAt
  have hadj_T₀ : ContinuousLinearMap.adjoint T₀ = T₁ := by
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [T₀, T₁, ContinuousLinearMap.smulRight_apply, hp₀_apply, hp₁_apply,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm v e₀]
    ring
  have hadj_T₁ : ContinuousLinearMap.adjoint T₁ = T₀ := by
    rw [← hadj_T₀, ContinuousLinearMap.adjoint_adjoint]
  have hadj_T₂ : ContinuousLinearMap.adjoint T₂ = T₂ := by
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [T₂, ContinuousLinearMap.smulRight_apply, hp₁_apply,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm v e₁]
    ring
  have hsym_u (x : E) :
      symGrad u x = (-(1 / 2 : ℝ) * p₁ x) • (T₀ + T₁) + (p₀ x) • T₂ := by
    rw [symGrad_def, (hu_fderiv x).fderiv, TauCeti.PDE.symPartL_apply, map_add, map_add,
      map_smul, map_smul, map_smul, hadj_T₀, hadj_T₁, hadj_T₂]
    ext v
    simp only [add_apply, smul_apply]
    module
  have hu_norm_sq (x : E) : ‖u x‖ ^ 2 = (1 - (p₁ x) ^ 2) ^ 2 + (p₀ x) ^ 2 * (p₁ x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀_norm, he₁_norm, he₀₁, he₁₀]
    ring
  have hsym_hs_sq (x : E) :
      TauCeti.PDE.eucHsSq (symGrad u x) = (1 / 2 : ℝ) * (p₁ x) ^ 2 + (p₀ x) ^ 2 := by
    rw [TauCeti.PDE.hsNormSq_eq_sum_orthonormalBasis b]
    have hterm (j : Fin (Module.finrank ℝ E)) :
        ‖symGrad u x (b j)‖ ^ 2 =
          (if j = i₀ then (1 / 4 : ℝ) * (p₁ x) ^ 2 else 0) +
          (if j = i₁ then (1 / 4 : ℝ) * (p₁ x) ^ 2 + (p₀ x) ^ 2 else 0) := by
      by_cases hj0 : j = i₀
      · subst hj0
        have hp0 : p₀ (b i₀) = 1 := by simp [p₀, e₀, he₀_norm]
        have hp1 : p₁ (b i₀) = 0 := by simp [p₁, e₁, e₀, he₁₀]
        have hval : symGrad u x (b i₀) = (-(1 / 2 : ℝ) * p₁ x) • e₁ := by
          simp [hsym_u, T₀, T₁, T₂, hp0, hp1]
        rw [hval, norm_smul, Real.norm_eq_abs, he₁_norm, mul_one, sq_abs]
        simp [hne]; ring
      · by_cases hj1 : j = i₁
        · subst hj1
          have hp0 : p₀ (b i₁) = 0 := by simp [p₀, e₀, e₁, he₀₁]
          have hp1 : p₁ (b i₁) = 1 := by simp [p₁, e₁, he₁_norm]
          have hval : symGrad u x (b i₁) = (-(1 / 2 : ℝ) * p₁ x) • e₀ + (p₀ x) • e₁ := by
            simp [hsym_u, T₀, T₁, T₂, hp0, hp1]
          rw [hval, ← real_inner_self_eq_norm_sq]
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₀_norm, he₁_norm, he₀₁, he₁₀,
            hj0, ↓reduceIte]
          ring
        · have hp0 : p₀ (b j) = 0 := b.orthonormal.2 (Ne.symm hj0)
          have hp1 : p₁ (b j) = 0 := b.orthonormal.2 (Ne.symm hj1)
          have hval : symGrad u x (b j) = 0 := by
            simp [hsym_u, T₀, T₁, T₂, hp0, hp1]
          simp [hval, hj0, hj1]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
    ring
  let μπ : Measure (Fin (Module.finrank ℝ E) → ℝ) :=
    Measure.pi fun _ ↦ gaussianReal 0 1
  let Φ : (Fin (Module.finrank ℝ E) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    MeasurableEquiv.toLp 2 (Fin (Module.finrank ℝ E) → ℝ)
  have hmap_γ : μπ.map (fun y ↦ b.repr.symm (Φ y)) = γ := by
    change μπ.map (b.repr.symm ∘ Φ) = γ
    rw [← Measure.map_map b.repr.symm.continuous.measurable Φ.measurable]
    have hΦ : (Φ : (Fin (Module.finrank ℝ E) → ℝ) → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =
        WithLp.toLp 2 := rfl
    rw [hΦ, map_pi_eq_stdGaussian, stdGaussian_map b.repr.symm]
  have hp₀_Φ (y : Fin (Module.finrank ℝ E) → ℝ) : p₀ (b.repr.symm (Φ y)) = y i₀ := by
    rw [hp₀_apply, ← b.repr_apply_apply, b.repr.apply_symm_apply]; rfl
  have hp₁_Φ (y : Fin (Module.finrank ℝ E) → ℝ) : p₁ (b.repr.symm (Φ y)) = y i₁ := by
    rw [hp₁_apply, ← b.repr_apply_apply, b.repr.apply_symm_apply]; rfl
  have hmargin (k : Fin (Module.finrank ℝ E)) :
      μπ.map (fun y ↦ y k) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1) k).map_eq
  have h1_int (k : Fin (Module.finrank ℝ E)) : Integrable (fun y ↦ y k) μπ := by
    have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl
    rw [← hmargin k] at h
    exact (integrable_map_measure h.aestronglyMeasurable
      (measurable_pi_apply k).aemeasurable).mp h
  have h2_int (k : Fin (Module.finrank ℝ E)) : Integrable (fun y ↦ (y k) ^ 2) μπ := by
    have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq
    rw [← hmargin k] at h
    exact (integrable_map_measure h.aestronglyMeasurable
      (measurable_pi_apply k).aemeasurable).mp h
  have h4_int (k : Fin (Module.finrank ℝ E)) : Integrable (fun y ↦ (y k) ^ 4) μπ := by
    have h0 : Integrable (fun t : ℝ ↦ t ^ 4) (gaussianReal 0 1) := by
      have h4 := (integrable_norm_rpow_iff aestronglyMeasurable_id (by norm_num) (by simp)).mpr
        (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by simp))
      refine h4.congr (ae_of_all _ fun t ↦ ?_)
      dsimp
      rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]
      ring
    rw [← hmargin k] at h0
    exact (integrable_map_measure h0.aestronglyMeasurable
      (measurable_pi_apply k).aemeasurable).mp h0
  have h1_val (k : Fin (Module.finrank ℝ E)) : ∫ y, y k ∂μπ = 0 := by
    have h : ∫ t : ℝ, t ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
    rw [← hmargin k] at h
    simpa using (integral_map (measurable_pi_apply k).aemeasurable
      (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) _)).symm.trans h
  have h2_val (k : Fin (Module.finrank ℝ E)) : ∫ y, (y k) ^ 2 ∂μπ = 1 := by
    have h : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
      simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
    rw [← hmargin k] at h
    exact (integral_map (measurable_pi_apply k).aemeasurable
      ((measurable_id : Measurable (id : ℝ → ℝ)).pow_const 2).aestronglyMeasurable).symm.trans h
  have h4_val (k : Fin (Module.finrank ℝ E)) : ∫ y, (y k) ^ 4 ∂μπ = 3 := by
    have h : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
      simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    rw [← hmargin k] at h
    exact (integral_map (measurable_pi_apply k).aemeasurable
      ((measurable_id : Measurable (id : ℝ → ℝ)).pow_const 4).aestronglyMeasurable).symm.trans h
  have hindep :
      IndepFun (fun y : Fin (Module.finrank ℝ E) → ℝ ↦ y i₀) (fun y ↦ y i₁) μπ :=
    (iIndepFun_pi (fun i ↦ measurable_id.aemeasurable)).indepFun hne
  have hindep_sq :
      IndepFun (fun y : Fin (Module.finrank ℝ E) → ℝ ↦ (y i₀) ^ 2) (fun y ↦ (y i₁) ^ 2) μπ :=
    hindep.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hprod1_int : Integrable (fun y ↦ y i₀ * y i₁) μπ :=
    IndepFun.integrable_mul hindep (h1_int i₀) (h1_int i₁)
  have hprod1_val : ∫ y, y i₀ * y i₁ ∂μπ = 0 := by
    rw [IndepFun.integral_fun_mul_eq_mul_integral hindep (h1_int i₀).aestronglyMeasurable
      (h1_int i₁).aestronglyMeasurable, h1_val i₀, h1_val i₁, mul_zero]
  have hprod2_int : Integrable (fun y ↦ (y i₀) ^ 2 * (y i₁) ^ 2) μπ :=
    IndepFun.integrable_mul hindep_sq (h2_int i₀) (h2_int i₁)
  have hprod2_val : ∫ y, (y i₀) ^ 2 * (y i₁) ^ 2 ∂μπ = 1 := by
    rw [IndepFun.integral_fun_mul_eq_mul_integral hindep_sq (h2_int i₀).aestronglyMeasurable
      (h2_int i₁).aestronglyMeasurable, h2_val i₀, h2_val i₁, mul_one]
  let ψ : (Fin (Module.finrank ℝ E) → ℝ) → E := fun y ↦ b.repr.symm (Φ y)
  have hmap_ψ : μπ.map ψ = γ := hmap_γ
  have hψ_meas : Measurable ψ := b.repr.symm.continuous.measurable.comp Φ.measurable
  have hu_lp : MemLp u 2 γ := by
    refine memLp_two_of_poly_bound_stdGaussian hu_diff.continuous.aestronglyMeasurable
      (C := 2) (k := 2) fun x ↦ ?_
    have hp0 : |p₀ x| ≤ ‖x‖ := by
      simpa [p₀, he₀_norm] using abs_real_inner_le_norm e₀ x
    have hp1 : |p₁ x| ≤ ‖x‖ := by
      simpa [p₁, he₁_norm] using abs_real_inner_le_norm e₁ x
    calc ‖u x‖ ≤ ‖(1 - (p₁ x) ^ 2) • e₀‖ + ‖(p₀ x * p₁ x) • e₁‖ := norm_add_le _ _
      _ = |1 - (p₁ x) ^ 2| + |p₀ x| * |p₁ x| := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₀_norm, he₁_norm,
            mul_one, mul_one, abs_mul]
      _ ≤ (1 + (p₁ x) ^ 2) + ‖x‖ ^ 2 := by
          have habs : |1 - (p₁ x) ^ 2| ≤ 1 + (p₁ x) ^ 2 := by
            calc |1 - (p₁ x) ^ 2| ≤ |(1 : ℝ)| + |(p₁ x) ^ 2| := abs_sub _ _
              _ = 1 + (p₁ x) ^ 2 := by simp [sq_abs]
          have hmul : |p₀ x| * |p₁ x| ≤ ‖x‖ * ‖x‖ :=
            mul_le_mul hp0 hp1 (abs_nonneg _) (norm_nonneg _)
          linarith [show ‖x‖ * ‖x‖ = ‖x‖ ^ 2 by ring]
      _ ≤ 2 * (1 + ‖x‖ ^ 2) := by
          have hp1_sq : (p₁ x) ^ 2 ≤ ‖x‖ ^ 2 := by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp1 2
          linarith
  have hu_mean : ∫ x, u x ∂γ = 0 := by
    rw [← hmap_ψ, integral_map hψ_meas.aemeasurable hu_diff.continuous.aestronglyMeasurable]
    have hpt : (fun y ↦ u (ψ y)) = fun y ↦ (1 - (y i₁) ^ 2) • e₀ + (y i₀ * y i₁) • e₁ := by
      ext y; dsimp only [u, ψ]; rw [hp₀_Φ, hp₁_Φ]
    have hit1 : Integrable (fun y ↦ (1 - (y i₁) ^ 2) • e₀) μπ :=
      ((integrable_const (1 : ℝ)).sub (h2_int i₁)).smul_const e₀
    rw [hpt, integral_add hit1 (hprod1_int.smul_const e₁),
      integral_smul_const, integral_smul_const,
      integral_sub (integrable_const (1 : ℝ)) (h2_int i₁), integral_const, h2_val i₁, hprod1_val]
    simp [μπ]
  have hu_sym_lp : MemLp (symGrad u) 2 γ := by
    rw [memLp_symGrad_two_iff_integrable_eucHsSq u]
    refine integrable_of_poly_bound_stdGaussian
      (TauCeti.PDE.continuous_eucHsSq.measurable.comp (measurable_symGrad u)).aestronglyMeasurable
      (C := 2) (k := 2) fun x ↦ ?_
    rw [abs_of_nonneg (TauCeti.PDE.eucHsSq_nonneg _), hsym_hs_sq]
    have hp0 : |p₀ x| ≤ ‖x‖ := by
      simpa [p₀, he₀_norm] using abs_real_inner_le_norm e₀ x
    have hp1 : |p₁ x| ≤ ‖x‖ := by
      simpa [p₁, he₁_norm] using abs_real_inner_le_norm e₁ x
    have hp0_sq : (p₀ x) ^ 2 ≤ ‖x‖ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp0 2
    have hp1_sq : (p₁ x) ^ 2 ≤ ‖x‖ ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp1 2
    linarith [sq_nonneg ‖x‖]
  have hu_adm : IsAdmissiblePKField γ u :=
    isAdmissiblePKField_iff.mpr ⟨hu_diff, hu_lp, hu_mean, hu_sym_lp⟩
  have hproj_zero : antisymProj γ u = 0 := by
    symm
    refine eq_antisymProj_of_isProbIsotropicMeasure (isProbIsotropicMeasure_stdGaussian E)
      hu_lp (antisymCLMSubmodule E).zero_mem fun A _ ↦ ?_
    simp only [zero_apply, sub_zero]
    have hneg_map : γ.map (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) = γ :=
      stdGaussian_map (LinearIsometryEquiv.neg ℝ)
    have hint_inner : Integrable (fun x ↦ ⟪u x, A x⟫_ℝ) γ := by
      have hA_lp := (isProbIsotropicMeasure_stdGaussian E).memLp_two_id.continuousLinearMap_comp A
      refine (L2.integrable_inner (𝕜 := ℝ) (hu_lp.toLp u)
        (hA_lp.toLp (fun x ↦ A (id x)))).congr ?_
      filter_upwards [hu_lp.coeFn_toLp, hA_lp.coeFn_toLp] with x h1 h2
      rw [h1, h2]; rfl
    have hflip : ∫ x, ⟪u x, A x⟫_ℝ ∂γ = -∫ x, ⟪u x, A x⟫_ℝ ∂γ := by
      calc ∫ x, ⟪u x, A x⟫_ℝ ∂γ
          = ∫ x, ⟪u x, A x⟫_ℝ ∂γ.map (LinearIsometryEquiv.neg ℝ) := by rw [hneg_map]
        _ = ∫ x, ⟪u (-x), A (-x)⟫_ℝ ∂γ := by
            rw [integral_map (LinearIsometryEquiv.neg ℝ).continuous.measurable.aemeasurable
              (hneg_map.symm ▸ hint_inner.aestronglyMeasurable)]; rfl
        _ = ∫ x, -⟪u x, A x⟫_ℝ ∂γ :=
            integral_congr_ae (ae_of_all _ fun x ↦ by
              have hu_even : u (-x) = u x := by
                simp only [u, p₀, p₁, innerSL_apply_apply, inner_neg_right, even_two.neg_pow,
                  neg_mul_neg]
              dsimp only; rw [hu_even, map_neg, inner_neg_right])
        _ = -∫ x, ⟪u x, A x⟫_ℝ ∂γ := integral_neg _
    linarith
  have hu_sq_val : ∫ x, ‖u x‖ ^ 2 ∂γ = 3 := by
    have hu_sq_aem : AEStronglyMeasurable (fun x ↦ ‖u x‖ ^ 2) γ :=
      (hu_diff.continuous.norm.pow 2).aestronglyMeasurable
    rw [← hmap_ψ, integral_map hψ_meas.aemeasurable (hmap_ψ.symm ▸ hu_sq_aem)]
    have hpt : (fun y ↦ ‖u (ψ y)‖ ^ 2) =
        fun y ↦ ((y i₁) ^ 4 - 2 * (y i₁) ^ 2 + 1) + (y i₀) ^ 2 * (y i₁) ^ 2 := by
      ext y; rw [hu_norm_sq, hp₀_Φ, hp₁_Φ]; ring
    have hint1_sub : Integrable (fun y ↦ (y i₁) ^ 4 - 2 * (y i₁) ^ 2) μπ :=
      (h4_int i₁).sub ((h2_int i₁).const_mul 2)
    have hint1 : Integrable (fun y ↦ (y i₁) ^ 4 - 2 * (y i₁) ^ 2 + 1) μπ :=
      hint1_sub.add (integrable_const 1)
    rw [hpt, integral_add hint1 hprod2_int, integral_add hint1_sub (integrable_const 1),
      integral_sub (h4_int i₁) ((h2_int i₁).const_mul 2), integral_const_mul, integral_const,
      h4_val i₁, h2_val i₁, hprod2_val]
    norm_num [μπ]
  have hsym_val : ∫ x, TauCeti.PDE.eucHsSq (symGrad u x) ∂γ = 3 / 2 := by
    have hsym_aem : AEStronglyMeasurable (fun x ↦ TauCeti.PDE.eucHsSq (symGrad u x)) γ :=
      (TauCeti.PDE.continuous_eucHsSq.measurable.comp
        (measurable_symGrad u)).aestronglyMeasurable
    rw [← hmap_ψ, integral_map hψ_meas.aemeasurable (hmap_ψ.symm ▸ hsym_aem)]
    have hpt : (fun y ↦ TauCeti.PDE.eucHsSq (symGrad u (ψ y))) =
        fun y ↦ (1 / 2 : ℝ) * (y i₁) ^ 2 + (y i₀) ^ 2 := by
      ext y; rw [hsym_hs_sq, hp₀_Φ, hp₁_Φ]
    have hit_sym : Integrable (fun y ↦ (1 / 2 : ℝ) * (y i₁) ^ 2) μπ :=
      (h2_int i₁).const_mul (1 / 2)
    rw [hpt, integral_add hit_sym (h2_int i₀),
      integral_const_mul, h2_val i₁, h2_val i₀]
    norm_num
  refine le_poincareKornConstant fun C hC ↦ ?_
  have hpk := (poincareKornInequality_iff_of_memLp_id
    (isProbIsotropicMeasure_stdGaussian E).memLp_two_id).mp hC u hu_adm
  rw [← integral_norm_sub_antisymProj_sq_eq_iInf
    (isProbIsotropicMeasure_stdGaussian E).memLp_two_id hu_lp,
    hproj_zero] at hpk
  simp only [zero_apply, sub_zero] at hpk
  dsimp only [γ] at hu_sq_val hsym_val
  rw [hu_sq_val, hsym_val] at hpk
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := by linarith
  exact_mod_cast hC1

/-- **Sharp Gaussian Poincaré--Korn constant in dimension $\ge 2$** (Proposition 1, Part A):
for every finite-dimensional real inner product space $E$ with $\dim E \ge 2$,
$C_{PK}(\gamma) = 1$. -/
theorem poincareKornConstant_stdGaussian (hfin : 2 ≤ Module.finrank ℝ E) :
    poincareKornConstant (stdGaussian E) = 1 :=
  le_antisymm poincareKornConstant_stdGaussian_le_one
    (one_le_poincareKornConstant_stdGaussian hfin)

/-- **Sharp Gaussian Poincaré--Korn constant on $\mathbb{R}^n$ for $n \ge 2$**
(Proposition 1, Part A): `poincareKornConstant (stdGaussian (EuclideanSpace ℝ (Fin n))) = 1`. -/
theorem poincareKornConstant_stdGaussian_euclideanSpace {n : ℕ} (hn : 2 ≤ n) :
    poincareKornConstant (stdGaussian (EuclideanSpace ℝ (Fin n))) = 1 :=
  poincareKornConstant_stdGaussian (by simpa using hn)

end MainTheorems

end Papers.arxiv_2405_01441
