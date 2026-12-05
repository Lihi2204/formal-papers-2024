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

public import PaperLib.Geometry.IsotropicConvex.SteinKernel
public import Mathlib.Analysis.Convex.Strong

import PaperLib.MeasureTheory.Integral.StrongLogConcave.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Hessian Strong Convexity and Orthogonal-Slice Integration by Parts

$C^2$ Hessian lower-bound characterizations of $1$-strong convexity and coordinate-free
integration by parts for $\kappa$-strongly log-concave potentials over finite-dimensional real
inner product spaces, supporting the log-concave Gaussian rigidity theorem in Thomas A. Courtade
and Max Fathi, *Stability of the Poincaré--Korn inequality* (`arXiv:2405.01441v1`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_01441.inner_fderiv_gradient_eq_fderiv2`,
  `Papers.arxiv_2405_01441.hessian_ge_id_iff_fderiv2_ge_norm_sq`: equivalence between the
  Hilbert gradient Hessian lower bound $\langle D(\nabla \varphi)(x) v, v\rangle \ge \|v\|^2$ and
  the second Fréchet derivative bound $D^2 \varphi(x)(v, v) \ge \|v\|^2$ for $C^2$ potentials.
- `Papers.arxiv_2405_01441.strongConvexOn_one_of_fderiv2_ge_norm_sq`,
  `Papers.arxiv_2405_01441.strongConvexOn_one_of_hessian_ge_id`: $1$-strong convexity of $C^2$
  potentials satisfying $\nabla^2 \varphi \ge \mathrm{Id}$.
- `Papers.arxiv_2405_01441.integral_inner_gradient_mul_exp_neg_eq`: coordinate-free
  integration-by-parts identity $\int_E \langle \nabla \varphi(x), x\rangle e^{-\varphi(x)}\,dx =
  (\dim_{\mathbb{R}} E) \int_E e^{-\varphi(x)}\,dx$ for any $\kappa$-strongly convex potential
  ($\kappa > 0$), proved without upper Hessian or gradient-growth assumptions.

## Source correspondence

- `main.tex`, Proposition 2 (`\label{prop_conj_triviale}`,
  lines 123--125): potential convexity and integration-by-parts prerequisites.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01441

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

/-! ### 1. $C^2$ Hessian Characterizations and $1$-Strong Convexity -/

section HessianBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a $C^2$ scalar function $\varphi : E \to \mathbb{R}$ on a real Hilbert space, the inner
product $\langle D(\nabla \varphi)(x) v, w\rangle$ coincides with the second Fréchet derivative
$D^2 \varphi(x)(v, w)$. -/
theorem inner_fderiv_gradient_eq_fderiv2 {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (x v w : E) :
    ⟪fderiv ℝ (gradient φ) x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ φ) x v w := by
  let D : StrongDual ℝ E ≃ₗᵢ[ℝ] E := (InnerProductSpace.toDual ℝ E).symm
  have hgrad_eq : gradient φ = fun y ↦ D (fderiv ℝ φ y) := rfl
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hfd : HasFDerivAt (gradient φ)
      (D.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ φ) x)) x := by
    rw [hgrad_eq]
    exact D.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x hdf.hasFDerivAt
  rw [hfd.fderiv, ContinuousLinearMap.comp_apply]
  exact InnerProductSpace.toDual_symm_apply

/-- Equivalence between the gradient-derivative Hessian bound
$\forall x\,v,\ \|v\|^2 \le \langle D(\nabla \varphi)(x) v, v\rangle$ and the bilinear second
Fréchet derivative bound $\forall x\,v,\ \|v\|^2 \le D^2 \varphi(x)(v, v)$ for $C^2$ functions on
a real Hilbert space. -/
theorem hessian_ge_id_iff_fderiv2_ge_norm_sq {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (∀ x v : E, ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient φ) x v, v⟫_ℝ) ↔
      ∀ x v : E, ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v := by
  simp_rw [inner_fderiv_gradient_eq_fderiv2 hφ]

end HessianBridges

section StrongConvexOfHessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any $C^2$ function $\varphi : E \to \mathbb{R}$ on a real inner product space satisfying
$D^2 \varphi(x)(v, v) \ge \|v\|^2$ for all $x, v \in E$ is $1$-strongly convex on `Set.univ`. -/
theorem strongConvexOn_one_of_fderiv2_ge_norm_sq {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hhess : ∀ x v : E, ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v) :
    StrongConvexOn Set.univ 1 φ := by
  rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set v : E := y - x
  set h : ℝ → ℝ := fun t ↦ φ (x + t • v) - (1 / 2 : ℝ) * ‖x + t • v‖ ^ 2
  have hline_cd : ContDiff ℝ 2 (fun t : ℝ ↦ x + t • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hh_cd : ContDiff ℝ 2 h :=
    (hφ.comp hline_cd).sub (contDiff_const.mul ((contDiff_norm_sq ℝ).comp hline_cd))
  have hdf1 : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hd1 : ∀ t : ℝ, HasDerivAt h (fderiv ℝ φ (x + t • v) v - ⟪x + t • v, v⟫_ℝ) t := fun t ↦ by
    have hlt : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hp1 : HasDerivAt (fun s : ℝ ↦ φ (x + s • v)) (fderiv ℝ φ (x + t • v) v) t :=
      (hφ.differentiable two_ne_zero (x + t • v)).hasFDerivAt.comp_hasDerivAt t hlt
    have hq1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * ‖x + s • v‖ ^ 2) ⟪x + t • v, v⟫_ℝ t := by
      convert (hlt.norm_sq.const_mul (1 / 2 : ℝ)) using 1; ring
    exact hp1.sub hq1
  have hderiv_eq : deriv h = fun t ↦ fderiv ℝ φ (x + t • v) v - ⟪x + t • v, v⟫_ℝ :=
    funext fun t ↦ (hd1 t).deriv
  have hd2 : ∀ t : ℝ, 0 ≤ deriv (deriv h) t := fun t ↦ by
    rw [hderiv_eq]
    have hlt : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hp2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ φ (x + s • v) v)
        (fderiv ℝ (fderiv ℝ φ) (x + t • v) v v) t := by
      have hf := (hdf1 (x + t • v)).hasFDerivAt.comp_hasDerivAt t hlt
      simpa using hf.clm_apply (hasDerivAt_const t v)
    have hq2 : HasDerivAt (fun s : ℝ ↦ ⟪x + s • v, v⟫_ℝ) (‖v‖ ^ 2) t := by
      have heq : (fun s : ℝ ↦ ⟪x + s • v, v⟫_ℝ) = fun s ↦ ⟪x, v⟫_ℝ + s * ‖v‖ ^ 2 := by
        ext s; rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp
      rw [heq]
      simpa using ((hasDerivAt_id t).mul_const (‖v‖ ^ 2)).const_add ⟪x, v⟫_ℝ
    have hsub_d : deriv (fun s : ℝ ↦ fderiv ℝ φ (x + s • v) v - ⟪x + s • v, v⟫_ℝ) t =
        fderiv ℝ (fderiv ℝ φ) (x + t • v) v v - ‖v‖ ^ 2 := (hp2.sub hq2).deriv
    rw [hsub_d]
    linarith [hhess (x + t • v) v]
  have hh_conv : ConvexOn ℝ Set.univ h :=
    convexOn_of_deriv2_nonneg convex_univ hh_cd.continuous.continuousOn
      (hh_cd.differentiable two_ne_zero).differentiableOn
      ((hh_cd.deriv' (n := 1)).differentiable one_ne_zero).differentiableOn fun t _ ↦ hd2 t
  have hstep := hh_conv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab
  have hx0 : x + (0 : ℝ) • v = x := by simp
  have hx1 : x + (1 : ℝ) • v = y := by simp [v]
  have hxb : x + (a * 0 + b * 1) • v = a • x + b • y := by
    have ha_eq : a = 1 - b := by linarith
    simp only [mul_zero, mul_one, zero_add, v, smul_sub, ha_eq, sub_smul, one_smul]
    abel
  simpa only [h, smul_eq_mul, hx0, hx1, hxb, one_div] using hstep

/-- Any $C^2$ function $\varphi : E \to \mathbb{R}$ on a real Hilbert space satisfying
$\langle D(\nabla \varphi)(x) v, v\rangle \ge \|v\|^2$ for all $x, v \in E$ is $1$-strongly convex
on `Set.univ`. -/
theorem strongConvexOn_one_of_hessian_ge_id [CompleteSpace E] {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hhess : ∀ x v : E, ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient φ) x v, v⟫_ℝ) :
    StrongConvexOn Set.univ 1 φ :=
  strongConvexOn_one_of_fderiv2_ge_norm_sq hφ ((hessian_ge_id_iff_fderiv2_ge_norm_sq hφ).mp hhess)

end StrongConvexOfHessian

/-! ### 2. Orthogonal-Slice Integration by Parts -/

section OrthogonalSliceIBP

private lemma abs_mul_exp_neg_mul_sq_le {α : ℝ} (hα : 0 < α) (u : ℝ) :
    |u| * Real.exp (-α * u ^ 2) ≤ 1 + α⁻¹ := by
  by_cases hu : |u| ≤ 1
  · have hexp : Real.exp (-α * u ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
    have hmul : |u| * Real.exp (-α * u ^ 2) ≤ 1 * 1 :=
      mul_le_mul hu hexp (Real.exp_pos _).le zero_le_one
    linarith [inv_pos.mpr hα]
  · push Not at hu
    have hu_sq : |u| ≤ u ^ 2 := by rw [← sq_abs]; nlinarith
    have hprod : (α * u ^ 2) * Real.exp (-α * u ^ 2) ≤ 1 := by
      have h1 : α * u ^ 2 ≤ Real.exp (α * u ^ 2) := by
        linarith [Real.add_one_le_exp (α * u ^ 2)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-α * u ^ 2)).le
      have h3 : Real.exp (α * u ^ 2) * Real.exp (-α * u ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      linarith
    have hu2_le : u ^ 2 * Real.exp (-α * u ^ 2) ≤ α⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left hprod (inv_pos.mpr hα).le
      have hcancel : α⁻¹ * (α * u ^ 2 * Real.exp (-α * u ^ 2)) =
          u ^ 2 * Real.exp (-α * u ^ 2) := by field_simp [hα.ne']
      linarith
    have hmon := mul_le_mul_of_nonneg_right hu_sq (Real.exp_pos (-α * u ^ 2)).le
    linarith

private lemma line_ibp_exp_neg {κ : ℝ} {w : ℝ → ℝ} (hκ : 0 < κ) (hw : StrongConvexOn Set.univ κ w)
    {t₀ : ℝ} (ht₀ : IsMinOn w Set.univ t₀) :
    let g : ℝ → ℝ := fun s ↦ Real.exp (-w s)
    (∫⁻ s : ℝ, ‖-s * deriv g s‖ₑ ≤
      ENNReal.ofReal ((∫ s : ℝ, g s) + 2 * |t₀| * g t₀)) ∧
    Integrable (fun s : ℝ ↦ -s * deriv g s) volume ∧
    ∫ s : ℝ, -s * deriv g s = ∫ s : ℝ, g s := by
  intro g
  have hw_conv : ConvexOn ℝ Set.univ w := strongConvexOn_zero.mp (hw.mono hκ.le)
  have hg_loc : LocallyLipschitz g :=
    (Real.contDiff_exp.comp contDiff_neg).locallyLipschitz.comp hw_conv.locallyLipschitz
  have hg_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval g a b := fun a b ↦ by
    obtain ⟨K, hK⟩ := hg_loc.locallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_uIcc
    exact hK.absolutelyContinuousOnInterval
  have hw_anti : AntitoneOn w (Iic t₀) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · by_cases h2t : s₂ = t₀
      · subst h2t; exact ht₀ (mem_univ s₁)
      · have hs₂t : s₂ < t₀ := lt_of_le_of_ne hs₂ h2t
        have hden : 0 < t₀ - s₁ := by linarith
        set θ : ℝ := (s₂ - s₁) / (t₀ - s₁)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
        have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
        have hs₂eq : (1 - θ) • s₁ + θ • t₀ = s₂ := by
          simp only [smul_eq_mul, θ]; field_simp; ring
        have hcv := hw_conv.2 (mem_univ s₁) (mem_univ t₀) hθ1 hθ0 (by ring)
        rw [hs₂eq] at hcv
        simp only [smul_eq_mul] at hcv
        have hmul := mul_le_mul_of_nonneg_left (ht₀ (mem_univ s₁)) hθ0
        have hcomb : (1 - θ) * w s₁ + θ * w s₁ = w s₁ := by ring
        linarith
  have hw_mono : MonotoneOn w (Ici t₀) := fun s₁ hs₁ s₂ hs₂ h12 ↦ by
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · rfl
    · by_cases h1t : s₁ = t₀
      · subst h1t; exact ht₀ (mem_univ s₂)
      · have hs₁t : t₀ < s₁ := lt_of_le_of_ne hs₁ (Ne.symm h1t)
        have hden : 0 < s₂ - t₀ := by linarith
        set θ : ℝ := (s₁ - t₀) / (s₂ - t₀)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hden.le
        have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
        have hs₁eq : (1 - θ) • t₀ + θ • s₂ = s₁ := by
          simp only [smul_eq_mul, θ]; field_simp; ring
        have hcv := hw_conv.2 (mem_univ t₀) (mem_univ s₂) hθ1 hθ0 (by ring)
        rw [hs₁eq] at hcv
        simp only [smul_eq_mul] at hcv
        have hmul := mul_le_mul_of_nonneg_left (ht₀ (mem_univ s₂)) hθ1
        have hcomb : (1 - θ) * w s₂ + θ * w s₂ = w s₂ := by ring
        linarith
  have hg_mono : MonotoneOn g (Iic t₀) := fun s₁ hs₁ s₂ hs₂ h12 ↦
    Real.exp_le_exp.mpr (neg_le_neg (hw_anti hs₁ hs₂ h12))
  have hg_anti : AntitoneOn g (Ici t₀) := fun s₁ hs₁ s₂ hs₂ h12 ↦
    Real.exp_le_exp.mpr (neg_le_neg (hw_mono hs₁ hs₂ h12))
  have hderiv_left : ∀ s < t₀, 0 ≤ deriv g s := fun s hs ↦ by
    rw [← derivWithin_of_mem_nhds (Iic_mem_nhds hs)]
    exact hg_mono.derivWithin_nonneg
  have hderiv_right : ∀ s > t₀, deriv g s ≤ 0 := fun s hs ↦ by
    have hnn : 0 ≤ deriv (-g) s := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hs)]
      exact hg_anti.neg.derivWithin_nonneg
    rw [deriv.neg] at hnn; linarith
  have hprod_nn : ∀ s : ℝ, 0 ≤ -(s - t₀) * deriv g s := fun s ↦ by
    rcases lt_trichotomy s t₀ with hs | rfl | hs
    · exact mul_nonneg (by linarith) (hderiv_left s hs)
    · simp
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (hderiv_right s hs)
  have hleft_tv : ∫⁻ s in Iic t₀, ‖deriv g s‖ₑ ≤ ENNReal.ofReal (g t₀) := by
    have hIic : Iic t₀ = ⋃ n : ℕ, Icc (t₀ - (n : ℝ)) t₀ := by
      ext s; simp only [mem_Iic, mem_iUnion, mem_Icc]
      exact ⟨fun hs ↦ let ⟨n, hn⟩ := exists_nat_ge (t₀ - s); ⟨n, by linarith, hs⟩,
        fun ⟨_, _, h⟩ ↦ h⟩
    have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Icc (t₀ - (n : ℝ)) t₀) :=
      (monotone_nat_of_le_succ fun n s hs ↦ ⟨by push_cast; linarith [hs.1], hs.2⟩).directed_le
    rw [hIic, setLIntegral_iUnion_of_directed _ hdir]
    refine iSup_le fun n ↦ ?_
    have hle : t₀ - (n : ℝ) ≤ t₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp
      (hg_ac (t₀ - n) t₀).intervalIntegrable_deriv
    rw [← restrict_Ioo_eq_restrict_Icc]
    have hcongr : ∫⁻ s in Ioo (t₀ - (n : ℝ)) t₀, ‖deriv g s‖ₑ =
        ENNReal.ofReal (∫ s in Ioo (t₀ - (n : ℝ)) t₀, deriv g s) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs ↦ hderiv_left s hs.2))]
      exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        Real.eNorm_eq_ofReal (hderiv_left s hs.2)
    rw [hcongr, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hle,
      (hg_ac (t₀ - n) t₀).integral_deriv_eq_sub]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-w (t₀ - n))])
  have hright_tv : ∫⁻ s in Ici t₀, ‖deriv g s‖ₑ ≤ ENNReal.ofReal (g t₀) := by
    have hIci : Ici t₀ = ⋃ n : ℕ, Icc t₀ (t₀ + (n : ℝ)) := by
      ext s; simp only [mem_Ici, mem_iUnion, mem_Icc]
      exact ⟨fun hs ↦ let ⟨n, hn⟩ := exists_nat_ge (s - t₀); ⟨n, hs, by linarith⟩,
        fun ⟨_, h, _⟩ ↦ h⟩
    have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Icc t₀ (t₀ + (n : ℝ))) :=
      (monotone_nat_of_le_succ fun n s hs ↦ ⟨hs.1, by push_cast; linarith [hs.2]⟩).directed_le
    rw [hIci, setLIntegral_iUnion_of_directed _ hdir]
    refine iSup_le fun n ↦ ?_
    have hle : t₀ ≤ t₀ + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hint : IntegrableOn (fun s ↦ -deriv g s) (Icc t₀ (t₀ + (n : ℝ))) volume :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp
        (hg_ac t₀ (t₀ + n)).intervalIntegrable_deriv).neg
    rw [← restrict_Ioo_eq_restrict_Icc]
    have hcongr : ∫⁻ s in Ioo t₀ (t₀ + (n : ℝ)), ‖deriv g s‖ₑ =
        ENNReal.ofReal (∫ s in Ioo t₀ (t₀ + (n : ℝ)), -deriv g s) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).mpr
          (ae_of_all _ fun s hs ↦ neg_nonneg.mpr (hderiv_right s hs.1)))]
      exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [← Real.eNorm_eq_ofReal (neg_nonneg.mpr (hderiv_right s hs.1)), eNorm_neg]
    rw [hcongr, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_neg, (hg_ac t₀ (t₀ + n)).integral_deriv_eq_sub]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-w (t₀ + n))])
  have htv : ∫⁻ s : ℝ, ‖deriv g s‖ₑ ≤ ENNReal.ofReal (2 * g t₀) := by
    calc ∫⁻ s : ℝ, ‖deriv g s‖ₑ
        = ∫⁻ s in Iic t₀ ∪ Ici t₀, ‖deriv g s‖ₑ := by rw [Iic_union_Ici, Measure.restrict_univ]
      _ ≤ (∫⁻ s in Iic t₀, ‖deriv g s‖ₑ) + ∫⁻ s in Ici t₀, ‖deriv g s‖ₑ := lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (g t₀) + ENNReal.ofReal (g t₀) := add_le_add hleft_tv hright_tv
      _ = ENNReal.ofReal (2 * g t₀) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]
  have hg_int : Integrable g volume := hw.integrable_exp_neg hκ
  have hshift_lint : ∫⁻ s : ℝ, ‖-(s - t₀) * deriv g s‖ₑ ≤ ENNReal.ofReal (∫ s : ℝ, g s) := by
    have huniv : (Set.univ : Set ℝ) = ⋃ n : ℕ, Ioc (t₀ - ((n : ℝ) + 1)) (t₀ + ((n : ℝ) + 1)) := by
      ext s; simp only [mem_univ, mem_iUnion, mem_Ioc, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_ge |s - t₀|
      refine ⟨n, ?_, ?_⟩ <;> linarith [abs_le.mp hn]
    have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Ioc (t₀ - ((n : ℝ) + 1)) (t₀ + ((n : ℝ) + 1))) :=
      (monotone_nat_of_le_succ fun n s hs ↦
        ⟨by push_cast; linarith [hs.1], by push_cast; linarith [hs.2]⟩).directed_le
    rw [← setLIntegral_univ, huniv, setLIntegral_iUnion_of_directed _ hdir]
    refine iSup_le fun n ↦ ?_
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hle : t₀ - R ≤ t₀ + R := by linarith
    let f₀ : ℝ → ℝ := fun s ↦ -(s - t₀)
    have hf₀_ac : AbsolutelyContinuousOnInterval f₀ (t₀ - R) (t₀ + R) :=
      ((contDiff_id.sub contDiff_const).neg.contDiffOn (n := 1)).absolutelyContinuousOnInterval
    have hf₀_deriv : deriv f₀ = fun _ ↦ (-1 : ℝ) := by
      ext s; exact (((hasDerivAt_id s).sub_const t₀).neg).deriv
    have hint_prod : IntegrableOn (fun s ↦ f₀ s * deriv g s) (Ioc (t₀ - R) (t₀ + R)) volume := by
      simpa only [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] using
        (hg_ac (t₀ - R) (t₀ + R)).intervalIntegrable_deriv.continuousOn_mul hf₀_ac.continuousOn
    have hcongr : ∫⁻ s in Ioc (t₀ - R) (t₀ + R), ‖f₀ s * deriv g s‖ₑ =
        ENNReal.ofReal (∫ s in (t₀ - R)..(t₀ + R), f₀ s * deriv g s) := by
      rw [intervalIntegral.integral_of_le hle,
        ofReal_integral_eq_lintegral_ofReal hint_prod (ae_of_all _ hprod_nn)]
      exact setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ Real.eNorm_eq_ofReal (hprod_nn s)
    rw [hcongr, hf₀_ac.integral_mul_deriv_eq_deriv_mul (hg_ac (t₀ - R) (t₀ + R)), hf₀_deriv]
    have hsub_int : ∫ s in (t₀ - R)..(t₀ + R), (-1 : ℝ) * g s =
        -(∫ s in Ioc (t₀ - R) (t₀ + R), g s) := by
      simp only [neg_one_mul]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le hle]
    rw [hsub_int]
    have hbd : f₀ (t₀ + R) * g (t₀ + R) - f₀ (t₀ - R) * g (t₀ - R) -
        -(∫ s in Ioc (t₀ - R) (t₀ + R), g s) ≤ ∫ s : ℝ, g s := by
      have hset_le : ∫ s in Ioc (t₀ - R) (t₀ + R), g s ≤ ∫ s : ℝ, g s :=
        setIntegral_le_integral hg_int (ae_of_all _ fun s ↦ (Real.exp_pos _).le)
      have hb1 : 0 ≤ R * g (t₀ + R) := mul_nonneg hR.le (Real.exp_pos _).le
      have hb2 : 0 ≤ R * g (t₀ - R) := mul_nonneg hR.le (Real.exp_pos _).le
      simp only [f₀]
      linarith
    exact ENNReal.ofReal_le_ofReal hbd
  have hmeas_dg : Measurable (deriv g) := measurable_deriv g
  have hlint_tot : ∫⁻ s : ℝ, ‖-s * deriv g s‖ₑ ≤
      ENNReal.ofReal ((∫ s : ℝ, g s) + 2 * |t₀| * g t₀) := by
    have hpt : ∀ s : ℝ, ‖-s * deriv g s‖ₑ ≤
        ‖-(s - t₀) * deriv g s‖ₑ + ENNReal.ofReal |t₀| * ‖deriv g s‖ₑ := fun s ↦ by
      have hsplit : -s * deriv g s = -(s - t₀) * deriv g s + (-t₀) * deriv g s := by ring
      have h2 : ‖(-t₀) * deriv g s‖ₑ = ENNReal.ofReal |t₀| * ‖deriv g s‖ₑ := by
        rw [eNorm_mul, eNorm_neg, ← ofReal_norm, Real.norm_eq_abs]
      rw [hsplit]
      exact (eNorm_add_le _ _).trans (by rw [h2])
    have hm1 : Measurable (fun s : ℝ ↦ ‖-(s - t₀) * deriv g s‖ₑ) :=
      (((measurable_id.sub measurable_const).neg).mul hmeas_dg).eNorm
    calc ∫⁻ s : ℝ, ‖-s * deriv g s‖ₑ
        ≤ ∫⁻ s : ℝ, (‖-(s - t₀) * deriv g s‖ₑ + ENNReal.ofReal |t₀| * ‖deriv g s‖ₑ) :=
          lintegral_mono hpt
      _ = (∫⁻ s : ℝ, ‖-(s - t₀) * deriv g s‖ₑ) +
            ENNReal.ofReal |t₀| * ∫⁻ s : ℝ, ‖deriv g s‖ₑ := by
          rw [lintegral_add_left hm1, lintegral_const_mul _ hmeas_dg.eNorm]
      _ ≤ ENNReal.ofReal (∫ s : ℝ, g s) + ENNReal.ofReal |t₀| * ENNReal.ofReal (2 * g t₀) :=
          add_le_add hshift_lint (mul_le_mul_right htv _)
      _ = ENNReal.ofReal ((∫ s : ℝ, g s) + 2 * |t₀| * g t₀) := by
          have hgi_nn : 0 ≤ ∫ s : ℝ, g s := integral_nonneg fun s ↦ (Real.exp_pos _).le
          rw [← ENNReal.ofReal_mul (abs_nonneg t₀),
            ← ENNReal.ofReal_add hgi_nn (by positivity)]
          congr 1; ring
  have hint_tot : Integrable (fun s : ℝ ↦ -s * deriv g s) volume :=
    ⟨(measurable_id.neg.mul hmeas_dg).aestronglyMeasurable,
      hlint_tot.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hlint_tot, hint_tot, ?_⟩
  obtain ⟨C, α, hC, hα, hbound⟩ := hw.exists_gaussian_envelope_logConcaveDensity hκ
  set M : ℝ := logConcavePartition w * C
  have hM : 0 < M := mul_pos (hw.logConcavePartition_pos hκ) hC
  have hg_env : ∀ s : ℝ, g s ≤ M * Real.exp (-α * s ^ 2) := fun s ↦ by
    have hb := hbound s
    rw [logConcaveDensity_apply, Real.norm_eq_abs, sq_abs] at hb
    have hZ := hw.logConcavePartition_pos hκ
    have hmul := mul_le_mul_of_nonneg_left hb hZ.le
    rw [← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul, ← mul_assoc] at hmul
    exact hmul
  have hR_to : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hmR_to : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hR_to
  have hbd_zero : ∀ ε : ℝ, |ε| = 1 →
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * g (ε * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    intro ε hε
    have hlim_zero : Tendsto (fun n : ℕ ↦ (M * α⁻¹) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hR_to).const_mul (M * α⁻¹)
    refine squeeze_zero (fun n ↦ mul_nonneg (by positivity) (Real.exp_pos _).le) (fun n ↦ ?_)
      hlim_zero
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hsq : (ε * R) ^ 2 = R ^ 2 := by rw [mul_pow, ← sq_abs ε, hε, one_pow, one_mul]
    have h1 : R * g (ε * R) ≤ M * (R * Real.exp (-α * R ^ 2)) := by
      have hge := mul_le_mul_of_nonneg_left (hg_env (ε * R)) hR.le
      rw [hsq] at hge; linarith
    have h2 : (α * R ^ 2) * Real.exp (-α * R ^ 2) ≤ 1 := by
      have ha : α * R ^ 2 ≤ Real.exp (α * R ^ 2) := by
        linarith [Real.add_one_le_exp (α * R ^ 2)]
      have hb := mul_le_mul_of_nonneg_right ha (Real.exp_pos (-α * R ^ 2)).le
      have hc : Real.exp (α * R ^ 2) * Real.exp (-α * R ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      linarith
    have h3 : R * Real.exp (-α * R ^ 2) ≤ α⁻¹ * R⁻¹ := by
      have hm := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (mul_pos hα hR).le)
      have hc : (α * R)⁻¹ * (α * R ^ 2 * Real.exp (-α * R ^ 2)) =
          R * Real.exp (-α * R ^ 2) := by field_simp [hα.ne', hR.ne']
      rw [hc, mul_one, mul_inv] at hm
      exact hm
    calc R * g (ε * R) ≤ M * (R * Real.exp (-α * R ^ 2)) := h1
      _ ≤ M * (α⁻¹ * R⁻¹) := mul_le_mul_of_nonneg_left h3 hM.le
      _ = (M * α⁻¹) * R⁻¹ := by ring
  have hlhs_lim : Tendsto (fun n : ℕ ↦ ∫ s in (-((n : ℝ) + 1))..((n : ℝ) + 1), -s * deriv g s)
      atTop (𝓝 (∫ s : ℝ, -s * deriv g s)) :=
    intervalIntegral_tendsto_integral hint_tot hmR_to hR_to
  have hb_pos : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * g ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [one_mul] using hbd_zero 1 (by simp)
  have hb_neg : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * g (-((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [neg_one_mul] using hbd_zero (-1) (by simp)
  have hrhs_lim : Tendsto (fun n : ℕ ↦
      -(((n : ℝ) + 1) * g ((n : ℝ) + 1)) -
      ((n : ℝ) + 1) * g (-((n : ℝ) + 1)) +
      ∫ s in (-((n : ℝ) + 1))..((n : ℝ) + 1), g s)
      atTop (𝓝 (∫ s : ℝ, g s)) := by
    simpa using (hb_pos.neg.sub hb_neg).add (intervalIntegral_tendsto_integral hg_int hmR_to hR_to)
  refine tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun n ↦ ?_)
  set R : ℝ := (n : ℝ) + 1
  let f₁ : ℝ → ℝ := fun s ↦ -s
  have hf₁_ac : AbsolutelyContinuousOnInterval f₁ (-R) R :=
    (contDiff_id.neg.contDiffOn (n := 1)).absolutelyContinuousOnInterval
  have hf₁_deriv : deriv f₁ = fun _ ↦ (-1 : ℝ) := funext fun s ↦ (hasDerivAt_id s).neg.deriv
  have hibp := hf₁_ac.integral_mul_deriv_eq_deriv_mul (hg_ac (-R) R)
  rw [hf₁_deriv] at hibp
  have hsub : ∫ s in (-R)..R, (-1 : ℝ) * g s = -(∫ s in (-R)..R, g s) := by
    simp only [neg_one_mul, intervalIntegral.integral_neg]
  rw [hsub] at hibp
  simp only [f₁] at hibp
  linarith

private lemma strongConvexOn_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {κ : ℝ} {φ : E → ℝ} (hφ : StrongConvexOn Set.univ κ φ) {e : E} (he : ‖e‖ = 1) (y : E) :
    StrongConvexOn Set.univ κ (fun s : ℝ ↦ φ (y + s • e)) := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  have haff : y + (a • s + b • t) • e = a • (y + s • e) + b • (y + t • e) := by
    have hy : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
    calc y + (a • s + b • t) • e
        = (a • y + b • y) + ((a * s) • e + (b * t) • e) := by
          rw [hy]; simp only [smul_eq_mul, add_smul]
      _ = a • (y + s • e) + b • (y + t • e) := by
          simp only [smul_add, smul_smul]; abel
  have hdist : ‖(y + s • e) - (y + t • e)‖ = ‖s - t‖ := by
    have hsub : (y + s • e) - (y + t • e) = (s - t) • e := by rw [sub_smul]; abel
    rw [hsub, norm_smul, he, mul_one]
  simpa only [haff, hdist] using hφ.2 (mem_univ (y + s • e)) (mem_univ (y + t • e)) ha hb hab

/-- **Coordinate-free integration by parts for strongly log-concave potentials**: if
$\varphi : E \to \mathbb{R}$ is $\kappa$-strongly convex ($\kappa > 0$) on a finite-dimensional
real inner product space $E$, then $x \mapsto \langle \nabla \varphi(x), x\rangle e^{-\varphi(x)}$
is Lebesgue integrable and
$\int_E \langle \nabla \varphi(x), x\rangle e^{-\varphi(x)}\,dx =
(\dim_{\mathbb{R}} E) \int_E e^{-\varphi(x)}\,dx$. -/
theorem integral_inner_gradient_mul_exp_neg_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {κ : ℝ} {φ : E → ℝ} (hκ : 0 < κ) (hφ : StrongConvexOn Set.univ κ φ) :
    Integrable (fun x : E ↦ ⟪gradient φ x, x⟫_ℝ * Real.exp (-φ x)) volume ∧
      ∫ x : E, ⟪gradient φ x, x⟫_ℝ * Real.exp (-φ x) =
        (Module.finrank ℝ E : ℝ) * ∫ x : E, Real.exp (-φ x) := by
  set G : E → ℝ := fun x ↦ Real.exp (-φ x)
  have hφ_conv : ConvexOn ℝ Set.univ φ := strongConvexOn_zero.mp (hφ.mono hκ.le)
  have hG_loc : LocallyLipschitz G :=
    (Real.contDiff_exp.comp contDiff_neg).locallyLipschitz.comp hφ_conv.locallyLipschitz
  have hG_int : Integrable G volume := hφ.integrable_exp_neg hκ
  obtain ⟨x₀, hx₀, _⟩ := hφ.existsUnique_isMinOn_univ hκ
  have hdir_ibp : ∀ e : E, ‖e‖ = 1 →
      Integrable (fun x : E ↦ -⟪x, e⟫_ℝ * fderiv ℝ G x e) volume ∧
        ∫ x : E, -⟪x, e⟫_ℝ * fderiv ℝ G x e = ∫ x : E, G x := by
    intro e he
    let h_e : E → ℝ := fun x ↦ -⟪x, e⟫_ℝ * fderiv ℝ G x e
    have hh_meas : Measurable h_e :=
      ((continuous_id.inner continuous_const).neg.measurable).mul
        ((ContinuousLinearMap.apply ℝ ℝ e).continuous.measurable.comp (measurable_fderiv ℝ G))
    have hL := TauCeti.measurePreserving_orthogonalLineEquiv e he
    have hdiff_ae : ∀ᵐ x : E ∂volume, DifferentiableAt ℝ G x := by
      filter_upwards [hG_loc.locallyLipschitzOn.ae_differentiableAt_of_mem isOpen_univ] with x hx
      exact hx (mem_univ x)
    have hdiff_line : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, ∀ᵐ s : ℝ ∂volume,
        DifferentiableAt ℝ G ((y : E) + s • e) := by
      filter_upwards [Measure.ae_ae_of_ae_prod (hL.quasiMeasurePreserving.ae hdiff_ae)] with y hy
      filter_upwards [hy] with s hs
      simpa only [TauCeti.orthogonalLineEquiv_apply] using hs
    have hinner_line : ∀ (y : (ℝ ∙ e)ᗮ) (s : ℝ), ⟪(y : E) + s • e, e⟫_ℝ = s := fun y s ↦ by
      have hy0 : ⟪(y : E), e⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
      rw [inner_add_left, hy0, zero_add, inner_smul_left, real_inner_self_eq_norm_sq, he]
      simp
    have hline_ae : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume,
        (fun s : ℝ ↦ h_e ((y : E) + s • e)) =ᵐ[volume]
          fun s : ℝ ↦ -s * deriv (fun u : ℝ ↦ G ((y : E) + u • e)) s := by
      filter_upwards [hdiff_line] with y hy
      filter_upwards [hy] with s hs
      have hcomp : HasDerivAt (fun u : ℝ ↦ G ((y : E) + u • e))
          (fderiv ℝ G ((y : E) + s • e) e) s := by
        have hl : HasDerivAt (fun u : ℝ ↦ (y : E) + u • e) e s := by
          simpa using ((hasDerivAt_id s).smul_const e).const_add (y : E)
        exact hs.hasFDerivAt.comp_hasDerivAt s hl
      simp only [h_e, hinner_line y s, hcomp.deriv]
    let y₀ : (ℝ ∙ e)ᗮ := Submodule.orthogonalProjectionOnto (ℝ ∙ e)ᗮ x₀
    have hx₀_decomp : x₀ = (y₀ : E) + ⟪x₀, e⟫_ℝ • e := by
      have h1 := Submodule.starProjection_add_starProjection_orthogonal (K := (ℝ ∙ e)) x₀
      have hspan : Submodule.starProjection (ℝ ∙ e) x₀ = ⟪x₀, e⟫_ℝ • e := by
        rw [Submodule.starProjection_unit_singleton ℝ he x₀, real_inner_comm]
      have horth : (y₀ : E) = Submodule.starProjection (ℝ ∙ e)ᗮ x₀ := rfl
      rw [hspan, ← horth, add_comm] at h1
      exact h1.symm
    have hquad_perp : Integrable (fun y : (ℝ ∙ e)ᗮ ↦
        Real.exp (-(κ / 2) * ‖y - y₀‖ ^ 2)) volume := by
      have hsc : StrongConvexOn Set.univ κ (fun y : (ℝ ∙ e)ᗮ ↦ (κ / 2) * ‖y - y₀‖ ^ 2) := by
        rw [strongConvexOn_univ_iff_convexOn_sub_norm_sq]
        have heq : (fun y : (ℝ ∙ e)ᗮ ↦ (κ / 2) * ‖y - y₀‖ ^ 2 - (κ / 2) * ‖y‖ ^ 2) =
            fun y ↦ (-(κ • (innerSL ℝ y₀).toLinearMap)) y + (κ / 2) * ‖y₀‖ ^ 2 := by
          ext y
          simp only [LinearMap.neg_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
            innerSL_apply_apply, smul_eq_mul, norm_sub_sq_real, real_inner_comm y y₀]
          ring
        rw [heq]
        exact ((-(κ • (innerSL ℝ y₀).toLinearMap)).convexOn convex_univ).add_const _
      simpa [neg_mul] using hsc.integrable_exp_neg hκ
    have hG_prod : Integrable (G ∘ TauCeti.orthogonalLineEquiv e he) (volume.prod volume) :=
      hL.integrable_comp_of_integrable hG_int
    have hG_slice_int : Integrable (fun y : (ℝ ∙ e)ᗮ ↦ ∫ s : ℝ, G ((y : E) + s • e)) volume := by
      simpa only [Function.comp_apply, TauCeti.orthogonalLineEquiv_apply] using
        hG_prod.integral_prod_left
    set K₀ : ℝ := 2 * (1 + (κ / 2)⁻¹ + |⟪x₀, e⟫_ℝ|) * Real.exp (-φ x₀)
    have hdom_y : Integrable (fun y : (ℝ ∙ e)ᗮ ↦
        (∫ s : ℝ, G ((y : E) + s • e)) + K₀ * Real.exp (-(κ / 2) * ‖y - y₀‖ ^ 2)) volume :=
      hG_slice_int.add (hquad_perp.const_mul K₀)
    have hlint_lt : ∫⁻ x : E, ‖h_e x‖ₑ < ⊤ := by
      rw [TauCeti.lintegral_eq_lintegral_lintegral_line e he hh_meas.eNorm.aemeasurable]
      have hae_le : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume,
          ∫⁻ s : ℝ, ‖h_e ((y : E) + s • e)‖ₑ ≤
            ENNReal.ofReal ((∫ s : ℝ, G ((y : E) + s • e)) +
              K₀ * Real.exp (-(κ / 2) * ‖y - y₀‖ ^ 2)) := by
        filter_upwards [hline_ae] with y hy
        have hw_y : StrongConvexOn Set.univ κ (fun s : ℝ ↦ φ ((y : E) + s • e)) :=
          strongConvexOn_line hφ he (y : E)
        obtain ⟨t₀, ht₀, _⟩ := hw_y.existsUnique_isMinOn_univ hκ
        have hibp := (line_ibp_exp_neg hκ hw_y ht₀).1
        have hl_eq : ∫⁻ s : ℝ, ‖h_e ((y : E) + s • e)‖ₑ =
            ∫⁻ s : ℝ, ‖-s * deriv (fun u : ℝ ↦ G ((y : E) + u • e)) s‖ₑ :=
          lintegral_congr_ae (hy.mono fun s hs ↦ by dsimp only at hs ⊢; rw [hs])
        rw [hl_eq]
        refine hibp.trans (ENNReal.ofReal_le_ofReal ?_)
        have hnorm_sq : ‖((y : E) + t₀ • e) - x₀‖ ^ 2 =
            ‖y - y₀‖ ^ 2 + (t₀ - ⟪x₀, e⟫_ℝ) ^ 2 := by
          have hsub : ((y : E) + t₀ • e) - x₀ =
              ((y - y₀ : (ℝ ∙ e)ᗮ) : E) + (t₀ - ⟪x₀, e⟫_ℝ) • e := by
            nth_rw 1 [hx₀_decomp]
            rw [Submodule.coe_sub, sub_smul]; abel
          rw [hsub, TauCeti.norm_add_smul_sq e he]
        have hgt₀ : G ((y : E) + t₀ • e) ≤
            Real.exp (-φ x₀) * Real.exp (-(κ / 2) * ‖y - y₀‖ ^ 2) *
              Real.exp (-(κ / 2) * (t₀ - ⟪x₀, e⟫_ℝ) ^ 2) := by
          have hmin := hφ.le_of_isMinOn_univ hx₀ ((y : E) + t₀ • e)
          rw [hnorm_sq] at hmin
          simp only [G]
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have h_abs : |t₀| ≤ |t₀ - ⟪x₀, e⟫_ℝ| + |⟪x₀, e⟫_ℝ| := by
          simpa using abs_add_le (t₀ - ⟪x₀, e⟫_ℝ) ⟪x₀, e⟫_ℝ
        have hbound_t₀ : 2 * |t₀| * G ((y : E) + t₀ • e) ≤
            K₀ * Real.exp (-(κ / 2) * ‖y - y₀‖ ^ 2) := by
          have hu := abs_mul_exp_neg_mul_sq_le (half_pos hκ) (t₀ - ⟪x₀, e⟫_ℝ)
          have hexp_le1 : Real.exp (-(κ / 2) * (t₀ - ⟪x₀, e⟫_ℝ) ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t₀ - ⟪x₀, e⟫_ℝ)])
          calc 2 * |t₀| * G ((y : E) + t₀ • e)
              ≤ 2 * (|t₀ - ⟪x₀, e⟫_ℝ| + |⟪x₀, e⟫_ℝ|) *
                  (Real.exp (-φ x₀) * Real.exp (-(κ / 2) * ‖y - y₀‖ ^ 2) *
                    Real.exp (-(κ / 2) * (t₀ - ⟪x₀, e⟫_ℝ) ^ 2)) :=
                mul_le_mul (by linarith) hgt₀ (Real.exp_pos _).le (by positivity)
            _ = 2 * Real.exp (-φ x₀) * Real.exp (-(κ / 2) * ‖y - y₀‖ ^ 2) *
                  (|t₀ - ⟪x₀, e⟫_ℝ| * Real.exp (-(κ / 2) * (t₀ - ⟪x₀, e⟫_ℝ) ^ 2) +
                    |⟪x₀, e⟫_ℝ| * Real.exp (-(κ / 2) * (t₀ - ⟪x₀, e⟫_ℝ) ^ 2)) := by ring
            _ ≤ 2 * Real.exp (-φ x₀) * Real.exp (-(κ / 2) * ‖y - y₀‖ ^ 2) *
                  ((1 + (κ / 2)⁻¹) + |⟪x₀, e⟫_ℝ| * 1) := by
                refine mul_le_mul_of_nonneg_left (add_le_add hu ?_) (by positivity)
                exact mul_le_mul_of_nonneg_left hexp_le1 (abs_nonneg _)
            _ = K₀ * Real.exp (-(κ / 2) * ‖y - y₀‖ ^ 2) := by simp only [K₀]; ring
        linarith
      refine (lintegral_mono_ae hae_le).trans_lt ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hdom_y
        (ae_of_all _ fun y ↦ add_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          (mul_nonneg (by positivity [K₀]) (Real.exp_pos _).le))]
      exact ENNReal.ofReal_lt_top
    have hh_int : Integrable h_e volume := ⟨hh_meas.aestronglyMeasurable, hlint_lt⟩
    refine ⟨hh_int, ?_⟩
    let me : (ℝ ∙ e)ᗮ × ℝ ≃ᵐ E :=
      (TauCeti.orthogonalLineEquiv e he).toHomeomorph.toMeasurableEquiv
    have hL' : MeasurePreserving me (volume.prod volume) volume := hL
    have hh_prod : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ h_e (me p)) (volume.prod volume) :=
      hL'.integrable_comp_of_integrable hh_int
    have hG_prod' : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦ G (me p)) (volume.prod volume) :=
      hL'.integrable_comp_of_integrable hG_int
    rw [← hL'.integral_comp' h_e, integral_prod _ hh_prod, ← hL'.integral_comp' G,
      integral_prod _ hG_prod']
    refine integral_congr_ae ?_
    filter_upwards [hline_ae] with y hy
    simp only [me, Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
      TauCeti.orthogonalLineEquiv_apply]
    have hw_y : StrongConvexOn Set.univ κ (fun s : ℝ ↦ φ ((y : E) + s • e)) :=
      strongConvexOn_line hφ he (y : E)
    obtain ⟨t₀, ht₀, _⟩ := hw_y.existsUnique_isMinOn_univ hκ
    rw [integral_congr_ae hy, (line_ibp_exp_neg hκ hw_y ht₀).2.2]
  set d := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  have hsum_ae : (fun x : E ↦ ∑ j : Fin d, -⟪x, b j⟫_ℝ * fderiv ℝ G x (b j)) =ᵐ[volume]
      fun x : E ↦ ⟪gradient φ x, x⟫_ℝ * Real.exp (-φ x) := by
    filter_upwards [hφ_conv.ae_differentiableAt_of_mem] with x hx_mem
    have hx : DifferentiableAt ℝ φ x := hx_mem (mem_univ x)
    have hG_fderiv : ∀ v : E, fderiv ℝ G x v = -Real.exp (-φ x) * ⟪gradient φ x, v⟫_ℝ := by
      intro v
      have hexp_d : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-φ x)) (φ x) := by
        simpa using (hasDerivAt_id (φ x)).neg.exp
      have hcomp : HasFDerivAt G ((-Real.exp (-φ x)) • fderiv ℝ φ x) x :=
        hexp_d.comp_hasFDerivAt x hx.hasFDerivAt
      have hgrad := hx.hasGradientAt.hasFDerivAt
      rw [hcomp.fderiv, smul_apply, hgrad.fderiv,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    have hterm : ∀ j : Fin d,
        -⟪x, b j⟫_ℝ * fderiv ℝ G x (b j) =
          (⟪gradient φ x, b j⟫_ℝ * ⟪b j, x⟫_ℝ) * Real.exp (-φ x) := fun j ↦ by
      rw [hG_fderiv (b j), real_inner_comm x (b j)]; ring
    simp_rw [hterm, ← Finset.sum_mul]
    rw [OrthonormalBasis.sum_inner_mul_inner b (gradient φ x) x]
  have hint_sum : Integrable (fun x : E ↦ ∑ j : Fin d, -⟪x, b j⟫_ℝ * fderiv ℝ G x (b j)) volume :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hdir_ibp (b j) (b.orthonormal.1 j)).1
  refine ⟨hint_sum.congr hsum_ae, ?_⟩
  rw [← integral_congr_ae hsum_ae,
    integral_finsetSum Finset.univ fun j _ ↦ (hdir_ibp (b j) (b.orthonormal.1 j)).1]
  calc ∑ j ∈ Finset.univ, ∫ x : E, -⟪x, b j⟫_ℝ * fderiv ℝ G x (b j)
      = ∑ _j : Fin d, ∫ x : E, G x :=
        Finset.sum_congr rfl fun j _ ↦ (hdir_ibp (b j) (b.orthonormal.1 j)).2
    _ = (d : ℝ) * ∫ x : E, G x := by simp

end OrthogonalSliceIBP

end Papers.arxiv_2405_01441
