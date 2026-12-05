module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Francisco J.
   Cruz-Zamorano, Luis Rodríguez-Piazza, "Examples in Discrete Iteration of Arbitrary Intervals
   of Slopes", arXiv:2411.11975, https://arxiv.org/abs/2411.11975v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2411_11975.Basic
public import TauCeti.Analysis.Complex.Pick.Nevanlinna

import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Complex.Pick.Basic

/-!
# Herglotz Representation for Holomorphic and Parabolic Self-Maps of `ℍ`

Section 3 Herglotz integral representation results:

1. **General Herglotz Representation**:
   `existsUnique_herglotz_representation`, proving that every holomorphic function `f : ℍ → ℍ`
   can uniquely be written as
   `f(z) = α z + β + ∫ t, (1 + t * z) / (t - z) ∂μ(t)`
   with `α ≥ 0`, `β ∈ ℝ`, and `μ` a positive finite Borel measure on `ℝ`.
2. **Parabolic Herglotz Characterization**:
   `isUHPParabolic_iff_exists_herglotz`, proving that a holomorphic self-map `f : ℍ → ℍ` is
   parabolic with Denjoy–Wolff point `∞` if and only if `f` is represented by `(β, μ)`
   (`IsRepresentedByPair f β μ`), i.e.,
   `f(z) = z + β + ∫ t, (1 + t * z) / (t - z) ∂μ(t)`
   with `β ∈ ℝ`, `μ` a finite positive measure on `ℝ`, and `β ≠ 0 ∨ μ ≠ 0`.

## Main declarations

* `Papers.arxiv_2411_11975.herglotzGeneralExpr`,
  `Papers.arxiv_2411_11975.IsRepresentedByPair`.
* `Papers.arxiv_2411_11975.existsUnique_herglotz_representation`.
* `Papers.arxiv_2411_11975.isUHPParabolic_iff_exists_herglotz`.

## Source correspondence

* Section 3 (`arXiv:2411.11975v1`): `\label{thm:Herglotz-general}`, and
  the definition of representation by `(β, μ)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real UpperHalfPlane

namespace Papers.arxiv_2411_11975

/-- The general Herglotz–Nevanlinna integral expression
`α * z + β + ∫ t, (1 + t * z) / (t - z) ∂μ(t)` on `ℍ`. -/
def herglotzGeneralExpr (α β : ℝ) (μ : Measure ℝ) (z : ℂ) : ℂ :=
  (α : ℂ) * z + (β : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ

/-- Unfolding lemma for `herglotzGeneralExpr`. -/
theorem herglotzGeneralExpr_def (α β : ℝ) (μ : Measure ℝ) (z : ℂ) :
    herglotzGeneralExpr α β μ z =
      (α : ℂ) * z + (β : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ := by rfl

/-- A self-map `f : ℍ → ℍ` is **represented by the pair `(β, μ)`** if `μ` is a finite measure on
`ℝ` and `f(z) = z + β + ∫ t, (1 + t * z) / (t - z) ∂μ(t)` for all `z ∈ ℍ`. -/
def IsRepresentedByPair (f : ℂ → ℂ) (β : ℝ) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, f z = herglotzGeneralExpr 1 β μ z

/-- Unfolding lemma for `IsRepresentedByPair`. -/
theorem isRepresentedByPair_def (f : ℂ → ℂ) (β : ℝ) (μ : Measure ℝ) :
    IsRepresentedByPair f β μ ↔
      IsFiniteMeasure μ ∧
        ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, f z = herglotzGeneralExpr 1 β μ z :=
  Iff.rfl

private lemma nevanlinnaKernel_I (t : ℝ) : TauCeti.nevanlinnaKernel I t = I := by
  have hti : (t : ℂ) - I ≠ 0 := by
    intro h; have := congrArg im h; simp at this
  rw [TauCeti.nevanlinnaKernel_def, div_eq_iff hti]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma herglotzGeneralExpr_I_re {α β : ℝ} {μ : Measure ℝ} :
    (herglotzGeneralExpr α β μ I).re = β := by
  have hint : (∫ t : ℝ, TauCeti.nevanlinnaKernel I t ∂μ) = (μ.real univ : ℂ) * I := by
    simp_rw [nevanlinnaKernel_I]
    rw [integral_const]
    simp [Measure.real]
  rw [herglotzGeneralExpr_def, hint]
  simp

private lemma tendsto_herglotzGeneralExpr_div_I {α β : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Tendsto (fun y : ℝ ↦ (herglotzGeneralExpr α β μ ((y : ℂ) * I)).im / y) atTop (𝓝 α) := by
  have him_eq : ∀ᶠ y : ℝ in atTop,
      (herglotzGeneralExpr α β μ ((y : ℂ) * I)).im / y =
        α + ∫ t : ℝ, (1 + t ^ 2) / (t ^ 2 + y ^ 2) ∂μ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hz : (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp [hy]
    have hint := TauCeti.integrable_nevanlinnaKernel hz μ
    have him_int : (∫ t : ℝ, TauCeti.nevanlinnaKernel ((y : ℂ) * I) t ∂μ).im =
        ∫ t : ℝ, (TauCeti.nevanlinnaKernel ((y : ℂ) * I) t).im ∂μ :=
      (Complex.imCLM.integral_comp_comm hint).symm
    rw [herglotzGeneralExpr_def, add_im, add_im, him_int]
    simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
      sub_zero, add_zero, TauCeti.nevanlinnaKernel_im, normSq_apply, sub_re, sub_im]
    rw [add_div, mul_div_cancel_right₀ _ hy.ne', ← integral_div]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hsq : t * t + (0 - y) * (0 - y) = t ^ 2 + y ^ 2 := by ring
    dsimp only
    rw [hsq]
    field_simp [hy.ne']
  have hdom : Tendsto (fun y : ℝ ↦ ∫ t : ℝ, (1 + t ^ 2) / (t ^ 2 + y ^ 2) ∂μ) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂μ := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      ?_ ?_ (integrable_const (1 : ℝ)) (ae_of_all _ fun t ↦ ?_)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy1
      refine Continuous.aestronglyMeasurable ?_
      refine (continuous_const.add (continuous_pow 2)).div
        ((continuous_pow 2).add continuous_const) fun t ↦ ?_
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy1
      refine ae_of_all _ fun t ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
      have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy1
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    · have hden : Tendsto (fun y : ℝ ↦ t ^ 2 + y ^ 2) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
      exact tendsto_const_nhds.div_atTop hden
  exact (tendsto_const_nhds.add hdom).congr' (him_eq.mono fun _ h ↦ h.symm) |>.trans (by simp)

private def circleZpowC (m : ℤ) : C(Circle, ℂ) where
  toFun ζ := (ζ : ℂ) ^ m
  continuous_toFun := (continuous_subtype_val.comp (continuous_zpow (G := Circle) m)).congr
    fun ζ ↦ Circle.coe_zpow ζ m

private lemma eq_of_integral_zpow_circle_eq {ν₁ ν₂ : Measure Circle}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hfourier : ∀ m : ℤ, ∫ ζ : Circle, (ζ : ℂ) ^ m ∂ν₁ = ∫ ζ : Circle, (ζ : ℂ) ^ m ∂ν₂) :
    ν₁ = ν₂ := by
  let S : Submodule ℂ C(Circle, ℂ) := Submodule.span ℂ (range circleZpowC)
  have hone : (1 : C(Circle, ℂ)) ∈ S := by
    have h0 : circleZpowC 0 = 1 := by ext ζ; simp [circleZpowC]
    rw [← h0]; exact Submodule.subset_span ⟨0, rfl⟩
  have hmul_gen : ∀ m₁ m₂ : ℤ, circleZpowC m₁ * circleZpowC m₂ = circleZpowC (m₁ + m₂) := by
    intro m₁ m₂; ext ζ
    simp only [ContinuousMap.mul_apply, circleZpowC, ContinuousMap.coe_mk]
    exact (zpow_add₀ (Circle.coe_ne_zero ζ) m₁ m₂).symm
  have hmul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S := by
    intro f hf g hg
    refine Submodule.span_induction (s := range circleZpowC) (p := fun f _ ↦ f * g ∈ S)
      (fun _ ⟨m₁, hm₁⟩ ↦ ?_) (by simp)
      (fun a b _ _ iha ihb ↦ by rw [add_mul]; exact S.add_mem iha ihb)
      (fun c a _ iha ↦ by rw [smul_mul_assoc]; exact S.smul_mem c iha) hf
    subst hm₁
    refine Submodule.span_induction (s := range circleZpowC)
      (p := fun g _ ↦ circleZpowC m₁ * g ∈ S)
      (fun _ ⟨m₂, hm₂⟩ ↦ ?_) (by simp)
      (fun a b _ _ iha ihb ↦ by rw [mul_add]; exact S.add_mem iha ihb)
      (fun c a _ iha ↦ by rw [mul_smul_comm]; exact S.smul_mem c iha) hg
    subst hm₂
    rw [hmul_gen]
    exact Submodule.subset_span ⟨m₁ + m₂, rfl⟩
  have hstar_gen : ∀ m : ℤ, star (circleZpowC m) = circleZpowC (-m) := by
    intro m; ext ζ
    change starRingEnd ℂ ((ζ : ℂ) ^ m) = (ζ : ℂ) ^ (-m)
    rw [map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, zpow_neg, inv_zpow]
  have hstar : ∀ f ∈ S, star f ∈ S := by
    intro f hf
    refine Submodule.span_induction (s := range circleZpowC) (p := fun f _ ↦ star f ∈ S)
      (fun _ ⟨m, hm⟩ ↦ ?_) (by simp)
      (fun a b _ _ iha ihb ↦ by rw [star_add]; exact S.add_mem iha ihb)
      (fun c a _ iha ↦ by rw [star_smul]; exact S.smul_mem _ iha) hf
    subst hm
    rw [hstar_gen]
    exact Submodule.subset_span ⟨-m, rfl⟩
  let A : StarSubalgebra ℂ C(Circle, ℂ) :=
    { carrier := (S : Set C(Circle, ℂ))
      mul_mem' := fun hf hg ↦ hmul _ hf _ hg
      add_mem' := fun hf hg ↦ S.add_mem hf hg
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]; exact S.smul_mem r hone
      star_mem' := fun hf ↦ hstar _ hf }
  have hA_sep : A.SeparatesPoints := by
    intro ζ₁ ζ₂ hne
    have hmem : circleZpowC 1 ∈ A := Submodule.subset_span (s := range circleZpowC) ⟨1, rfl⟩
    refine ⟨⇑(circleZpowC 1), ⟨circleZpowC 1, hmem, rfl⟩, ?_⟩
    change (ζ₁ : ℂ) ^ (1 : ℤ) ≠ (ζ₂ : ℂ) ^ (1 : ℤ)
    rw [zpow_one, zpow_one]
    exact fun h ↦ hne (Subtype.ext h)
  have hA_cl : closure (A : Set C(Circle, ℂ)) = univ := by
    have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
    rw [SetLike.ext'_iff, StarSubalgebra.topologicalClosure_coe] at htop
    exact htop
  have hintC : ∀ {ν : Measure Circle} [IsFiniteMeasure ν] {f : Circle → ℂ},
      Continuous f → Integrable f ν :=
    fun hf ↦ hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintR : ∀ {ν : Measure Circle} [IsFiniteMeasure ν] {f : Circle → ℝ},
      Continuous f → Integrable f ν :=
    fun hf ↦ hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hS_eq : ∀ f ∈ S, ∫ ζ : Circle, f ζ ∂ν₁ = ∫ ζ : Circle, f ζ ∂ν₂ := by
    intro f hf
    refine Submodule.span_induction (s := range circleZpowC)
      (p := fun f _ ↦ ∫ ζ : Circle, f ζ ∂ν₁ = ∫ ζ : Circle, f ζ ∂ν₂)
      (fun _ ⟨m, hm⟩ ↦ ?_) (by simp)
      (fun a b _ _ iha ihb ↦ ?_) (fun c a _ iha ↦ ?_) hf
    · subst hm; exact hfourier m
    · simp only [ContinuousMap.add_apply]
      rw [integral_add (hintC a.continuous) (hintC b.continuous),
        integral_add (hintC a.continuous) (hintC b.continuous), iha, ihb]
    · simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul, iha]
  have hcont_int : ∀ (ν : Measure Circle) [IsFiniteMeasure ν],
      Continuous (fun f : C(Circle, ℂ) ↦ ∫ ζ : Circle, f ζ ∂ν) := fun ν _ ↦ by
    rw [Metric.continuous_iff]
    intro f ε hε
    let M := ν.real univ + 1
    have hM_pos : 0 < M := by dsimp [M]; linarith [measureReal_nonneg (μ := ν) (s := univ)]
    refine ⟨ε / M, div_pos hε hM_pos, fun g hfg ↦ ?_⟩
    have hdiff : (∫ ζ : Circle, g ζ ∂ν) - ∫ ζ : Circle, f ζ ∂ν =
        ∫ ζ : Circle, (g ζ - f ζ) ∂ν :=
      (integral_sub (hintC g.continuous) (hintC f.continuous)).symm
    rw [dist_eq_norm, hdiff]
    calc ‖∫ ζ : Circle, (g ζ - f ζ) ∂ν‖
        ≤ ∫ ζ : Circle, ‖g ζ - f ζ‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Circle, dist g f ∂ν := by
          refine integral_mono (hintR (g.continuous.sub f.continuous).norm)
            (integrable_const _) fun ζ ↦ ?_
          rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist ζ
      _ = ν.real univ * dist g f := by simp [Measure.real, smul_eq_mul]
      _ ≤ M * dist g f := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) dist_nonneg
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hfg hM_pos
      _ = ε := mul_div_cancel₀ _ hM_pos.ne'
  have hall_C : ∀ f : C(Circle, ℂ), ∫ ζ : Circle, f ζ ∂ν₁ = ∫ ζ : Circle, f ζ ∂ν₂ := by
    have hsub : (A : Set C(Circle, ℂ)) ⊆
        {f : C(Circle, ℂ) | ∫ ζ : Circle, f ζ ∂ν₁ = ∫ ζ : Circle, f ζ ∂ν₂} :=
      fun g hg ↦ hS_eq g hg
    have hcl := closure_minimal hsub (isClosed_eq (hcont_int ν₁) (hcont_int ν₂))
    rw [hA_cl] at hcl
    exact fun f ↦ hcl (mem_univ f)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  let fc : C(Circle, ℂ) := ⟨fun ζ ↦ (f ζ : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have h := congrArg Complex.re (hall_C fc)
  have hre₁ : (∫ ζ : Circle, fc ζ ∂ν₁).re = ∫ ζ : Circle, f ζ ∂ν₁ := by
    simpa [fc] using (Complex.reCLM.integral_comp_comm (hintC fc.continuous)).symm
  have hre₂ : (∫ ζ : Circle, fc ζ ∂ν₂).re = ∫ ζ : Circle, f ζ ∂ν₂ := by
    simpa [fc] using (Complex.reCLM.integral_comp_comm (hintC fc.continuous)).symm
  rwa [hre₁, hre₂] at h

private lemma cayleyPushforward_map_boundaryCayley (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (μ.map TauCeti.boundaryCayley).cayleyPushforward = μ := by
  classical
  let ν : Measure Circle := μ.map TauCeti.boundaryCayley
  have hν_fin : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hν_one : ν {1} = 0 := by
    rw [Measure.map_apply TauCeti.continuous_boundaryCayley.measurable (measurableSet_singleton 1)]
    have hemp : TauCeti.boundaryCayley ⁻¹' {1} = ∅ := by
      ext x; simp [TauCeti.boundaryCayley_ne_one x]
    rw [hemp, measure_empty]
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
  let f : Circle → ℝ := fun z ↦ if z = 1 then 0 else g (TauCeti.circleCayleyInv z)
  have hf_bc : ∀ x : ℝ, f (TauCeti.boundaryCayley x) = g x := fun x ↦ by
    simp [f, TauCeti.boundaryCayley_ne_one x, TauCeti.circleCayleyInv_boundaryCayley]
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 1
    · subst hz
      have hK : IsCompact (TauCeti.boundaryCayley '' tsupport g) :=
        g.hasCompactSupport.isCompact.image TauCeti.continuous_boundaryCayley
      have h1_not : (1 : Circle) ∉ TauCeti.boundaryCayley '' tsupport g := by
        rintro ⟨x, _, hx⟩; exact TauCeti.boundaryCayley_ne_one x hx
      have hU : (TauCeti.boundaryCayley '' tsupport g)ᶜ ∈ 𝓝 (1 : Circle) :=
        hK.isClosed.isOpen_compl.mem_nhds h1_not
      refine ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) ?_
      filter_upwards [hU] with w hw
      by_cases hw1 : w = 1
      · simp [f, hw1]
      · simp only [f, hw1, ↓reduceIte]
        have hnot : TauCeti.circleCayleyInv w ∉ tsupport g := fun hmem ↦
          hw ⟨TauCeti.circleCayleyInv w, hmem, TauCeti.boundaryCayley_circleCayleyInv hw1⟩
        exact (image_eq_zero_of_notMem_tsupport hnot).symm
    · have hopen : IsOpen {w : Circle | w ≠ 1} := isOpen_ne
      have hcont_on : ContinuousOn f {w : Circle | w ≠ 1} := by
        have hc : Continuous (fun w : {w : Circle // w ≠ 1} ↦ g (TauCeti.circleCayleyInv w)) :=
          g.continuous.comp TauCeti.continuous_circleCayleyInv_restrict
        rw [continuousOn_iff_continuous_domRestrict]
        refine hc.congr fun w ↦ ?_
        simp [f, w.2]
      exact hcont_on.continuousAt (hopen.mem_nhds hz)
  have h1 := TauCeti.integral_circle_eq_atom_add_integral_cayleyPushforward ν f hf_cont
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf1, smul_zero, zero_add] at h1
  have h2 : ∫ z : Circle, f z ∂ν = ∫ x : ℝ, g x ∂μ := by
    rw [integral_map TauCeti.continuous_boundaryCayley.measurable.aemeasurable
      hf_cont.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hf_bc)
  have h3 : ∫ x : ℝ, f (TauCeti.boundaryCayley x) ∂ν.cayleyPushforward =
      ∫ x : ℝ, g x ∂ν.cayleyPushforward := integral_congr_ae (ae_of_all _ hf_bc)
  linarith

private lemma eq_of_integral_nevanlinnaKernel_eq {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ₁ = ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ₂) :
    μ₁ = μ₂ := by
  let ν₁ : Measure Circle := μ₁.map TauCeti.boundaryCayley
  let ν₂ : Measure Circle := μ₂.map TauCeti.boundaryCayley
  have hν₁_fin : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ _
  have hν₂_fin : IsFiniteMeasure ν₂ := Measure.isFiniteMeasure_map _ _
  have hν₁_one : ν₁ {1} = 0 := by
    rw [Measure.map_apply TauCeti.continuous_boundaryCayley.measurable (measurableSet_singleton 1)]
    have hemp : TauCeti.boundaryCayley ⁻¹' {1} = ∅ := by
      ext x; simp [TauCeti.boundaryCayley_ne_one x]
    rw [hemp, measure_empty]
  have hν₂_one : ν₂ {1} = 0 := by
    rw [Measure.map_apply TauCeti.continuous_boundaryCayley.measurable (measurableSet_singleton 1)]
    have hemp : TauCeti.boundaryCayley ⁻¹' {1} = ∅ := by
      ext x; simp [TauCeti.boundaryCayley_ne_one x]
    rw [hemp, measure_empty]
  have hpush₁ : ν₁.cayleyPushforward = μ₁ := cayleyPushforward_map_boundaryCayley μ₁
  have hpush₂ : ν₂.cayleyPushforward = μ₂ := cayleyPushforward_map_boundaryCayley μ₂
  have hherg_eq : ∀ w ∈ ball (0 : ℂ) 1,
      ν₁.herglotzTransform w = ν₂.herglotzTransform w := by
    intro w hw
    let z : ℂ := I * (1 + w) / (1 - w)
    have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet :=
      TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw
    have hw_eq : (z - I) / (z + I) = w := by
      have h1w : (1 : ℂ) - w ≠ 0 := by
        intro h0
        have hw1 : w = 1 := (sub_eq_zero.mp h0).symm
        rw [hw1, mem_ball_zero_iff, norm_one] at hw
        exact lt_irrefl 1 hw
      have hden : z + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz)
      dsimp only [z] at hden ⊢
      rw [div_eq_iff hden]; field_simp [h1w]; ring
    have hc1 := TauCeti.I_mul_herglotzTransform_cayley_eq ν₁ hz
    have hc2 := TauCeti.I_mul_herglotzTransform_cayley_eq ν₂ hz
    rw [hw_eq, hpush₁, show ν₁.real {1} = 0 by simp [Measure.real, hν₁_one]] at hc1
    rw [hw_eq, hpush₂, show ν₂.real {1} = 0 by simp [Measure.real, hν₂_one]] at hc2
    simp only [Complex.ofReal_zero, zero_mul, zero_add] at hc1 hc2
    have hI : I * ν₁.herglotzTransform w = I * ν₂.herglotzTransform w := by
      rw [hc1, hc2, h z hz]
    exact mul_left_cancel₀ I_ne_zero hI
  have hν_eq : ν₁ = ν₂ := by
    have hmom₁ := Complex.re_zero_and_taylorCoeff_eq_of_eq_herglotzTransform_add
      (F := fun w ↦ ν₁.herglotzTransform w) ν₁ fun w _ ↦ by
        rw [Measure.herglotzTransform_zero]
        have hre : (ν₁.real univ : ℂ).im = 0 := Complex.ofReal_im _
        rw [hre]; simp
    have hmom₂ := Complex.re_zero_and_taylorCoeff_eq_of_eq_herglotzTransform_add
      (F := fun w ↦ ν₁.herglotzTransform w) ν₂ fun w hw ↦ by
        rw [hherg_eq w hw, Measure.herglotzTransform_zero]
        have hre : (ν₁.real univ : ℂ).im = 0 := Complex.ofReal_im _
        rw [hre]; simp
    have hmass : ν₁.real univ = ν₂.real univ := by
      simpa [Measure.herglotzTransform_zero] using hmom₂.1
    have hfourier_neg : ∀ n : ℕ, 1 ≤ n →
        ∫ ζ : Circle, (ζ : ℂ) ^ (-(n : ℤ)) ∂ν₁ = ∫ ζ : Circle, (ζ : ℂ) ^ (-(n : ℤ)) ∂ν₂ := by
      intro n hn
      have h2 := (hmom₁.2 n hn).symm.trans (hmom₂.2 n hn)
      have hcancel := mul_left_cancel₀ (two_ne_zero' ℂ) h2
      have hconv : ∀ (ν : Measure Circle),
          ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ n ∂ν =
            ∫ ζ : Circle, (ζ : ℂ) ^ (-(n : ℤ)) ∂ν := fun ν ↦ by
        refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
        dsimp only
        rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, zpow_neg, zpow_natCast, inv_pow]
      rwa [hconv ν₁, hconv ν₂] at hcancel
    have hfourier_pos : ∀ n : ℕ, 1 ≤ n →
        ∫ ζ : Circle, (ζ : ℂ) ^ (n : ℤ) ∂ν₁ = ∫ ζ : Circle, (ζ : ℂ) ^ (n : ℤ) ∂ν₂ := by
      intro n hn
      have hconj := congrArg (starRingEnd ℂ) (hfourier_neg n hn)
      rw [← integral_conj, ← integral_conj] at hconj
      have hconv : ∀ (ν : Measure Circle),
          ∫ ζ : Circle, starRingEnd ℂ ((ζ : ℂ) ^ (-(n : ℤ))) ∂ν =
            ∫ ζ : Circle, (ζ : ℂ) ^ (n : ℤ) ∂ν := fun ν ↦ by
        refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
        dsimp only
        rw [map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, zpow_neg, inv_zpow, inv_inv]
      rwa [hconv ν₁, hconv ν₂] at hconj
    refine eq_of_integral_zpow_circle_eq fun m ↦ ?_
    cases m with
    | ofNat n =>
        rcases n with _ | n
        · simp only [Int.ofNat_eq_natCast, Nat.cast_zero, zpow_zero, integral_const,
            Complex.real_smul, mul_one]
          exact congrArg Complex.ofReal hmass
        · exact hfourier_pos (n + 1) (Nat.succ_pos n)
    | negSucc n =>
        rw [Int.negSucc_eq]
        exact hfourier_neg (n + 1) (Nat.succ_pos n)
  rw [← hpush₁, ← hpush₂, hν_eq]

/-- **Theorem 3.1 (`\label{thm:Herglotz-general}`, Herglotz Representation on `ℍ`)**:
Every holomorphic function `f : ℍ → ℍ` can uniquely be written as
`f(z) = α * z + β + ∫ t, (1 + t * z) / (t - z) ∂μ(t)` for `z ∈ ℍ`,
with `α ≥ 0`, `β ∈ ℝ`, and `μ` a positive finite Borel measure on `ℝ`. -/
theorem existsUnique_herglotz_representation {f : ℂ → ℂ} (hf : IsUHPSelfMap f) :
    ∃! triple : ℝ × ℝ × Measure ℝ,
      0 ≤ triple.1 ∧ IsFiniteMeasure triple.2.2 ∧
        ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
          f z = herglotzGeneralExpr triple.1 triple.2.1 triple.2.2 z := by
  obtain ⟨μ, α, hμ, hα, hrep⟩ :=
    TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hf.differentiableOn
      fun z hz ↦ (hf.mapsTo hz).le
  refine ⟨⟨α, (f I).re, μ⟩, ⟨hα, hμ, fun z hz ↦ ?_⟩, ?_⟩
  · rw [herglotzGeneralExpr_def, hrep z hz]
    ring
  · rintro ⟨α', β', μ'⟩ ⟨_, hμ', hrep'⟩
    dsimp only at hμ' hrep'
    have hα_eq : α' = α := by
      have ht₁ : Tendsto (fun y : ℝ ↦ (f ((y : ℂ) * I)).im / y) atTop (𝓝 α') := by
        refine (tendsto_herglotzGeneralExpr_div_I (α := α') (β := β') (μ := μ')).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        rw [hrep' ((y : ℂ) * I) (by simp [hy])]
      have ht₂ : Tendsto (fun y : ℝ ↦ (f ((y : ℂ) * I)).im / y) atTop (𝓝 α) := by
        refine (tendsto_herglotzGeneralExpr_div_I (α := α) (β := (f I).re) (μ := μ)).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        rw [hrep ((y : ℂ) * I) (by simp [hy]), herglotzGeneralExpr_def]
        congr 2; ring
      exact tendsto_nhds_unique ht₁ ht₂
    have hβ_eq : β' = (f I).re := by
      have hzI : I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp
      rw [hrep' I hzI, herglotzGeneralExpr_I_re]
    have hμ_eq : μ' = μ := by
      refine eq_of_integral_nevanlinnaKernel_eq fun z hz ↦ ?_
      have h1 := hrep' z hz
      rw [hα_eq, hβ_eq, herglotzGeneralExpr_def, hrep z hz] at h1
      linear_combination -h1
    simp [hα_eq, hβ_eq, hμ_eq]

private lemma tendsto_one_add_div_one_sub_atTop :
    Tendsto (fun r : ℝ ↦ (1 + r) / (1 - r)) (𝓝[<] 1) atTop := by
  have hnum : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] 1) (𝓝 2) := by
    have hc : ContinuousAt (fun r : ℝ ↦ 1 + r) 1 := by fun_prop
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h1
  have hden : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun r : ℝ ↦ 1 - r) 1 := by fun_prop
      have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      simpa using h1
    · filter_upwards [self_mem_nhdsWithin] with r hr; exact sub_pos.mpr hr
  have hinv : Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  simpa [div_eq_mul_inv] using hnum.pos_mul_atTop (by norm_num : (0 : ℝ) < 2) hinv

/-- **Theorem 3.2 (`\label{thm:Herglotz}`, Parabolic Herglotz Characterization)**:
A holomorphic self-map `f : ℍ → ℍ` is parabolic with Denjoy–Wolff point `∞` if and only if
`f` is represented by `(β, μ)` for some `β ∈ ℝ` and finite positive measure `μ` on `ℝ` not both
zero (`β ≠ 0 ∨ μ ≠ 0`). -/
theorem isUHPParabolic_iff_exists_herglotz {f : ℂ → ℂ} (hf : IsUHPSelfMap f) :
    IsUHPParabolic f ↔
      ∃ (β : ℝ) (μ : Measure ℝ), IsRepresentedByPair f β μ ∧ (β ≠ 0 ∨ μ ≠ 0) := by
  let g : ℂ → ℂ := fun w ↦ cayleyFromUHP 1 (f (cayleyToUHP 1 w))
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (differentiableOn_cayleyFromUHP 1).comp
      (hf.differentiableOn.comp (differentiableOn_cayleyToUHP h1) (cayleyToUHP_mapsTo h1))
      (fun w hw ↦ hf.mapsTo (cayleyToUHP_mapsTo h1 hw))
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦
    cayleyFromUHP_mapsTo h1 (hf.mapsTo (cayleyToUHP_mapsTo h1 hw))
  constructor
  · intro hpar
    rcases isUHPParabolic_iff.mp hpar with ⟨_, hnofix_par, _, hang_par⟩
    obtain ⟨⟨α, β, μ⟩, ⟨_, hμ, hrep⟩, _⟩ := existsUnique_herglotz_representation hf
    have hrad : Tendsto (fun r : ℝ ↦ (1 - g ((r : ℂ) * 1)) / (1 - (r : ℂ) * 1)) (𝓝[<] 1) (𝓝 1) :=
      hang_par.tendsto_radial_div
    have hα1 : α = 1 := by
      have him_eq : ∀ᶠ r : ℝ in 𝓝[<] 1,
          (f ((((1 + r) / (1 - r) : ℝ) : ℂ) * I)).im / ((1 + r) / (1 - r)) =
            (((1 - (r : ℂ) * 1) / (1 - g ((r : ℂ) * 1))).re * (2 / (1 + r)) -
              (1 - r) / (1 + r)) := by
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
        have hr_ball : (r : ℂ) * 1 ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
        have hS_eq : cayleyToUHP 1 ((r : ℂ) * 1) = (((1 + r) / (1 - r) : ℝ) : ℂ) * I := by
          rw [cayleyToUHP_def]
          have h1r : (1 - (r : ℂ)) ≠ 0 := by
            intro h0; have := congrArg re h0; simp at this; linarith
          push_cast; field_simp [h1r]
        let z := cayleyToUHP 1 ((r : ℂ) * 1)
        have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := cayleyToUHP_mapsTo h1 hr_ball
        have hzI : z + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz)
        have hfz : f z ∈ UpperHalfPlane.upperHalfPlaneSet := hf.mapsTo hz
        have hfzI : f z + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hfz)
        have h1g : 1 - g ((r : ℂ) * 1) = 2 * I / (f z + I) := by
          dsimp only [g, z]
          rw [cayleyFromUHP_def, one_mul, one_sub_div hfzI]; ring
        have h1r_c : 1 - (r : ℂ) * 1 = 2 * I / (z + I) := by
          dsimp only [z]
          rw [hS_eq]
          have h1r : (1 - (r : ℂ)) ≠ 0 := by
            intro h0; have := congrArg re h0; simp at this; linarith
          push_cast; field_simp [h1r, I_ne_zero]; ring
        have hquot : (1 - (r : ℂ) * 1) / (1 - g ((r : ℂ) * 1)) = (f z + I) / (z + I) := by
          rw [h1r_c, h1g]; field_simp [hzI, hfzI, I_ne_zero]
        have hz_val : z = (((1 + r) / (1 - r) : ℝ) : ℂ) * I := hS_eq
        have hfz_im : ((f z + I) / (z + I)).re =
            ((f z).im + 1) / ((1 + r) / (1 - r) + 1) := by
          rw [hz_val]
          have hy : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (sub_pos.mpr hr1)
          have hden : (((1 + r) / (1 - r) : ℝ) : ℂ) * I + I =
              (((1 + r) / (1 - r) + 1 : ℝ) : ℂ) * I := by push_cast; ring
          rw [hden, div_re]
          simp only [add_re, add_im, I_re, I_im, mul_re, mul_im, ofReal_re, ofReal_im,
            zero_mul, mul_one, add_zero, normSq_apply]
          have hne : (1 + r) / (1 - r) + 1 ≠ 0 := by positivity
          field_simp [hne]; ring
        rw [← hz_val, hquot, hfz_im]
        have h1r' : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
        have h1pr' : 1 + r ≠ 0 := by positivity
        field_simp [h1r', h1pr']
        ring
      have hlim_rhs : Tendsto (fun r : ℝ ↦
          (((1 - (r : ℂ) * 1) / (1 - g ((r : ℂ) * 1))).re * (2 / (1 + r)) -
            (1 - r) / (1 + r))) (𝓝[<] 1) (𝓝 1) := by
        have hinv : Tendsto (fun r : ℝ ↦ (1 - (r : ℂ) * 1) / (1 - g ((r : ℂ) * 1)))
            (𝓝[<] 1) (𝓝 1) := by
          simpa using (hrad.inv₀ one_ne_zero).congr fun r ↦ inv_div _ _
        have hre_inv : Tendsto (fun r : ℝ ↦ ((1 - (r : ℂ) * 1) / (1 - g ((r : ℂ) * 1))).re)
            (𝓝[<] 1) (𝓝 1) := by
          simpa [Function.comp_def] using (Complex.continuous_re.tendsto 1).comp hinv
        have h2p : Tendsto (fun r : ℝ ↦ 2 / (1 + r)) (𝓝[<] 1) (𝓝 1) := by
          have hc : ContinuousAt (fun r : ℝ ↦ 2 / (1 + r)) 1 := by fun_prop (disch := norm_num)
          have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
          simpa [show (2 : ℝ) / (1 + 1) = 1 by norm_num] using h1
        have h0p : Tendsto (fun r : ℝ ↦ (1 - r) / (1 + r)) (𝓝[<] 1) (𝓝 0) := by
          have hc : ContinuousAt (fun r : ℝ ↦ (1 - r) / (1 + r)) 1 := by
            fun_prop (disch := norm_num)
          have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
          simpa using h1
        simpa using (hre_inv.mul h2p).sub h0p
      have hlim_lhs : Tendsto (fun r : ℝ ↦
          (f ((((1 + r) / (1 - r) : ℝ) : ℂ) * I)).im / ((1 + r) / (1 - r))) (𝓝[<] 1) (𝓝 α) := by
        have hcomp := (tendsto_herglotzGeneralExpr_div_I (α := α) (β := β) (μ := μ)).comp
          tendsto_one_add_div_one_sub_atTop
        refine hcomp.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
        have hy : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (sub_pos.mpr hr1)
        dsimp only [Function.comp_def]
        have hz : (((1 + r) / (1 - r) : ℝ) : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by
          change 0 < ((((1 + r) / (1 - r) : ℝ) : ℂ) * I).im
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, mul_one, mul_zero, add_zero]
          exact hy
        rw [hrep _ hz]
      exact tendsto_nhds_unique (hlim_lhs.congr' him_eq) hlim_rhs
    refine ⟨β, μ, ⟨hμ, fun z hz ↦ by simpa [hα1] using hrep z hz⟩, ?_⟩
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨rfl, rfl⟩
    have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hI : I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp
    have hfI : f I = I := by
      rw [hrep I hI]; simp [herglotzGeneralExpr_def, hα1]
    apply hnofix_par 0 h0_ball
    simp [cayleyFromUHP_def, cayleyToUHP_def, hfI]
  · rintro ⟨β, μ, ⟨hμ, hrep⟩, hne⟩
    have hnofix : ∀ w ∈ ball (0 : ℂ) 1, g w ≠ w := by
      intro w hw hgw
      let z := cayleyToUHP 1 w
      have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := cayleyToUHP_mapsTo h1 hw
      have hfz : f z = z := by
        have := congrArg (cayleyToUHP 1) hgw
        simpa [g, z, cayleyToUHP_cayleyFromUHP h1 (hf.mapsTo hz)] using this
      have him_eq : (f z - z).im =
          ∫ t : ℝ, z.im * (1 + t ^ 2) / normSq ((t : ℂ) - z) ∂μ := by
        rw [hrep z hz, herglotzGeneralExpr_def]
        have hint := TauCeti.integrable_nevanlinnaKernel hz μ
        have him_int : (∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ).im =
            ∫ t : ℝ, (TauCeti.nevanlinnaKernel z t).im ∂μ :=
          (Complex.imCLM.integral_comp_comm hint).symm
        have hsub : ((1 : ℝ) : ℂ) * z + (β : ℂ) +
            ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ - z =
            (β : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel z t ∂μ := by
          push_cast; ring
        rw [hsub, add_im, ofReal_im, zero_add, him_int]
        simp_rw [TauCeti.nevanlinnaKernel_im]
      rw [hfz, sub_self, zero_im] at him_eq
      have hpos_int : ∀ t : ℝ, 0 < z.im * (1 + t ^ 2) / normSq ((t : ℂ) - z) := by
        intro t
        have hnz : (t : ℂ) - z ≠ 0 := by
          intro h0; have := congrArg im h0; simp at this; linarith [show 0 < z.im from hz]
        exact div_pos (mul_pos hz (by positivity)) (Complex.normSq_pos.mpr hnz)
      have hμ0 : μ = 0 := by
        have hae0 : (fun t : ℝ ↦ z.im * (1 + t ^ 2) / normSq ((t : ℂ) - z)) =ᵐ[μ] 0 := by
          refine (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun t ↦ (hpos_int t).le)
            ?_).mp him_eq.symm
          have hint := TauCeti.integrable_nevanlinnaKernel hz μ
          simpa [TauCeti.nevanlinnaKernel_im] using Complex.imCLM.integrable_comp hint
        have hnull_univ : μ univ = 0 := by
          have hsub : (univ : Set ℝ) ⊆
              {t : ℝ | ¬ z.im * (1 + t ^ 2) / normSq ((t : ℂ) - z) = 0} :=
            fun t _ ↦ (hpos_int t).ne'
          exact measure_mono_null hsub (ae_iff.mp hae0)
        exact Measure.measure_univ_eq_zero.mp hnull_univ
      subst hμ0
      have hβ0 : β = 0 := by
        have h1 := hrep z hz
        rw [hfz, herglotzGeneralExpr_def] at h1
        simp only [integral_zero_measure, add_zero, Complex.ofReal_one, one_mul] at h1
        have hβc : (β : ℂ) = 0 := by linear_combination -h1
        exact Complex.ofReal_eq_zero.mp hβc
      rcases hne with hβ | hμ
      · exact hβ hβ0
      · exact hμ rfl
    obtain ⟨τ, ⟨hτ, hconv, _⟩, _⟩ :=
      denjoy_wolff_disc (isNonEllipticDiscSelfMap_iff.mpr ⟨hg_diff, hg_maps, hnofix⟩)
    have hnot_aut : ¬ Complex.IsEllipticAut g := fun haut ↦ by
      obtain ⟨_, _, w, hw, hgw⟩ := Complex.isEllipticAut_iff.mp haut
      exact hnofix w hw hgw
    have hy_top : Tendsto (fun r : ℝ ↦ (1 + r) / (1 - r)) (𝓝[<] 1) atTop :=
      tendsto_one_add_div_one_sub_atTop
    have hdom_y : Tendsto (fun y : ℝ ↦
        (f ((y : ℂ) * I) - (y : ℂ) * I) / ((y : ℂ) * I)) atTop (𝓝 0) := by
      have hdom_int : Tendsto (fun y : ℝ ↦
          ∫ t : ℝ, TauCeti.nevanlinnaKernel ((y : ℂ) * I) t / ((y : ℂ) * I) ∂μ)
          atTop (𝓝 0) := by
        have h0' : (0 : ℂ) = ∫ _ : ℝ, (0 : ℂ) ∂μ := by simp
        rw [h0']
        refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (2 : ℝ))
          ?_ ?_ (integrable_const (2 : ℝ)) (ae_of_all _ fun t ↦ ?_)
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
          exact ((TauCeti.continuous_nevanlinnaKernel (by simp [hy.ne'])).div_const
            _).aestronglyMeasurable
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy1
          refine ae_of_all _ fun t ↦ ?_
          have hy0 : (0 : ℝ) < y := by linarith
          rw [norm_div, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le,
            norm_I, mul_one, TauCeti.nevanlinnaKernel_def, norm_div]
          have hnum : ‖(1 : ℂ) + (t : ℂ) * ((y : ℂ) * I)‖ ≤ 1 + |t| * y := by
            calc ‖(1 : ℂ) + (t : ℂ) * ((y : ℂ) * I)‖
                ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * ((y : ℂ) * I)‖ := norm_add_le _ _
              _ = 1 + |t| * y := by
                  simp [Complex.norm_real, Real.norm_of_nonneg hy0.le]
          have hden_ge : max |t| y ≤ ‖(t : ℂ) - (y : ℂ) * I‖ := by
            refine max_le ?_ ?_
            · have hre := abs_re_le_norm ((t : ℂ) - (y : ℂ) * I)
              simpa using hre
            · have him := abs_im_le_norm ((t : ℂ) - (y : ℂ) * I)
              have him_eq' : ((t : ℂ) - (y : ℂ) * I).im = -y := by simp
              rwa [him_eq', abs_neg, abs_of_pos hy0] at him
          have hden_pos : 0 < ‖(t : ℂ) - (y : ℂ) * I‖ * y :=
            mul_pos (lt_of_lt_of_le (lt_max_of_lt_right hy0) hden_ge) hy0
          rw [div_div, div_le_iff₀ hden_pos]
          have ht_le := le_max_left |t| y
          have hy_le := le_max_right |t| y
          nlinarith [abs_nonneg t]
        · rw [tendsto_zero_iff_norm_tendsto_zero]
          have hle : ∀ᶠ y : ℝ in atTop,
              ‖TauCeti.nevanlinnaKernel ((y : ℂ) * I) t / ((y : ℂ) * I)‖ ≤
                (1 + |t| * y) / y ^ 2 := by
            filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy1
            have hy0 : (0 : ℝ) < y := by linarith
            rw [norm_div, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le,
              norm_I, mul_one, TauCeti.nevanlinnaKernel_def, norm_div, div_div]
            have hnum : ‖(1 : ℂ) + (t : ℂ) * ((y : ℂ) * I)‖ ≤ 1 + |t| * y := by
              calc ‖(1 : ℂ) + (t : ℂ) * ((y : ℂ) * I)‖
                  ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * ((y : ℂ) * I)‖ := norm_add_le _ _
                _ = 1 + |t| * y := by
                    simp [Complex.norm_real, Real.norm_of_nonneg hy0.le]
            have hden : y ≤ ‖(t : ℂ) - (y : ℂ) * I‖ := by
              have h := abs_im_le_norm ((t : ℂ) - (y : ℂ) * I)
              have him : ((t : ℂ) - (y : ℂ) * I).im = -y := by simp
              rw [him, abs_neg, abs_of_pos hy0] at h
              exact h
            exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hy0) (by nlinarith)
          have h0_rhs : Tendsto (fun y : ℝ ↦ (1 + |t| * y) / y ^ 2) atTop (𝓝 0) := by
            have hsplit : (fun y : ℝ ↦ (1 + |t| * y) / y ^ 2) =ᶠ[atTop]
                fun y ↦ 1 / y ^ 2 + |t| / y := by
              filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
              field_simp [hy.ne']
            refine Tendsto.congr' hsplit.symm ?_
            have h1_lim : Tendsto (fun y : ℝ ↦ (1 : ℝ) / y ^ 2) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
            have h2_lim : Tendsto (fun y : ℝ ↦ |t| / y) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop tendsto_id
            simpa using h1_lim.add h2_lim
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0_rhs
            (Eventually.of_forall fun _ ↦ norm_nonneg _) hle
      have hβ_lim : Tendsto (fun y : ℝ ↦ (β : ℂ) / ((y : ℂ) * I)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : (fun y : ℝ ↦ ‖(β : ℂ) / ((y : ℂ) * I)‖) =ᶠ[atTop] fun y : ℝ ↦ |β| / y := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
          simp [Complex.norm_real, Real.norm_of_nonneg hy.le]
        exact (tendsto_const_nhds.div_atTop tendsto_id).congr' hnorm.symm
      have hlim_tot : Tendsto (fun y : ℝ ↦
          (β : ℂ) / ((y : ℂ) * I) +
            ∫ t : ℝ, TauCeti.nevanlinnaKernel ((y : ℂ) * I) t / ((y : ℂ) * I) ∂μ)
          atTop (𝓝 0) := by
        simpa using hβ_lim.add hdom_int
      refine hlim_tot.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hz : (y : ℂ) * I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp [hy]
      rw [hrep _ hz, herglotzGeneralExpr_def, Complex.ofReal_one, one_mul,
        show (y : ℂ) * I + (β : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel ((y : ℂ) * I) t ∂μ -
          (y : ℂ) * I = (β : ℂ) + ∫ t : ℝ, TauCeti.nevanlinnaKernel ((y : ℂ) * I) t ∂μ by ring,
        add_div, integral_div]
    have hrad_diff : Tendsto (fun r : ℝ ↦
        (f ((((1 + r) / (1 - r) : ℝ) : ℂ) * I) - (((1 + r) / (1 - r) : ℝ) : ℂ) * I) /
          ((((1 + r) / (1 - r) : ℝ) : ℂ) * I)) (𝓝[<] 1) (𝓝 0) := hdom_y.comp hy_top
    have h1y_lim : Tendsto (fun r : ℝ ↦
        I / ((((1 + r) / (1 - r) : ℝ) : ℂ) * I)) (𝓝[<] 1) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun r : ℝ ↦ ‖I / ((((1 + r) / (1 - r) : ℝ) : ℂ) * I)‖) =ᶠ[𝓝[<] 1]
          fun r : ℝ ↦ ((1 + r) / (1 - r))⁻¹ := by
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
        have hy : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (sub_pos.mpr hr1)
        rw [norm_div, norm_mul, Complex.norm_real, norm_I, mul_one,
          Real.norm_of_nonneg hy.le, one_div]
      exact (tendsto_inv_atTop_zero.comp hy_top).congr' hnorm.symm
    have hg_r_one : Tendsto (fun r : ℝ ↦ g ((r : ℂ) * 1)) (𝓝[<] 1) (𝓝 1) := by
      have hcongr : (fun r : ℝ ↦ g ((r : ℂ) * 1)) =ᶠ[𝓝[<] 1]
          fun r : ℝ ↦
            (1 + (f ((((1 + r) / (1 - r) : ℝ) : ℂ) * I) -
              (((1 + r) / (1 - r) : ℝ) : ℂ) * I) / ((((1 + r) / (1 - r) : ℝ) : ℂ) * I) -
              I / ((((1 + r) / (1 - r) : ℝ) : ℂ) * I)) /
            (1 + (f ((((1 + r) / (1 - r) : ℝ) : ℂ) * I) -
              (((1 + r) / (1 - r) : ℝ) : ℂ) * I) / ((((1 + r) / (1 - r) : ℝ) : ℂ) * I) +
              I / ((((1 + r) / (1 - r) : ℝ) : ℂ) * I)) := by
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
        have hS_eq : cayleyToUHP 1 ((r : ℂ) * 1) = (((1 + r) / (1 - r) : ℝ) : ℂ) * I := by
          rw [cayleyToUHP_def]
          have h1r : (1 - (r : ℂ)) ≠ 0 := by
            intro h0; have := congrArg re h0; simp at this; linarith
          push_cast; field_simp [h1r]
        set y : ℝ := (1 + r) / (1 - r)
        have hy : 0 < y := div_pos (by linarith) (sub_pos.mpr hr1)
        have hyI0 : ((y : ℂ) * I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') I_ne_zero
        have hnum_rw : (1 : ℂ) + (f ((y : ℂ) * I) - (y : ℂ) * I) / ((y : ℂ) * I) -
            I / ((y : ℂ) * I) = (f ((y : ℂ) * I) - I) / ((y : ℂ) * I) := by
          have h1' : (1 : ℂ) = ((y : ℂ) * I) / ((y : ℂ) * I) := (div_self hyI0).symm
          conv_lhs => rw [h1', ← add_div, ← sub_div]
          congr 1; ring
        have hden_rw : (1 : ℂ) + (f ((y : ℂ) * I) - (y : ℂ) * I) / ((y : ℂ) * I) +
            I / ((y : ℂ) * I) = (f ((y : ℂ) * I) + I) / ((y : ℂ) * I) := by
          have h1' : (1 : ℂ) = ((y : ℂ) * I) / ((y : ℂ) * I) := (div_self hyI0).symm
          conv_lhs => rw [h1', ← add_div, ← add_div]
          congr 1; ring
        dsimp only [g]
        rw [cayleyFromUHP_def, hS_eq, one_mul, hnum_rw, hden_rw,
          div_div_div_cancel_right₀ hyI0]
      have hnum_lim := ((tendsto_const_nhds (x := (1 : ℂ))).add hrad_diff).sub h1y_lim
      have hden_lim := ((tendsto_const_nhds (x := (1 : ℂ))).add hrad_diff).add h1y_lim
      simpa using (hnum_lim.div hden_lim (by norm_num : (1 : ℂ) + 0 + 0 ≠ 0)).congr' hcongr.symm
    have hquot_rad : Tendsto (fun r : ℝ ↦
        (1 - g ((r : ℂ) * 1)) / (1 - (r : ℂ) * 1)) (𝓝[<] 1) (𝓝 1) := by
      have hcongr : (fun r : ℝ ↦ (1 - g ((r : ℂ) * 1)) / (1 - (r : ℂ) * 1)) =ᶠ[𝓝[<] 1]
          fun r : ℝ ↦
            (1 + I / ((((1 + r) / (1 - r) : ℝ) : ℂ) * I)) /
            (1 + (f ((((1 + r) / (1 - r) : ℝ) : ℂ) * I) -
              (((1 + r) / (1 - r) : ℝ) : ℂ) * I) / ((((1 + r) / (1 - r) : ℝ) : ℂ) * I) +
              I / ((((1 + r) / (1 - r) : ℝ) : ℂ) * I)) := by
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
        have hS_eq : cayleyToUHP 1 ((r : ℂ) * 1) = (((1 + r) / (1 - r) : ℝ) : ℂ) * I := by
          rw [cayleyToUHP_def]
          have h1r : (1 - (r : ℂ)) ≠ 0 := by
            intro h0; have := congrArg re h0; simp at this; linarith
          push_cast; field_simp [h1r]
        set y : ℝ := (1 + r) / (1 - r)
        have hy : 0 < y := div_pos (by linarith) (sub_pos.mpr hr1)
        have hyI0 : ((y : ℂ) * I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') I_ne_zero
        have hfz_im : 0 < (f ((y : ℂ) * I)).im := hf.mapsTo (by simp [hy])
        have hden1 : f ((y : ℂ) * I) + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hfz_im.le
        have h1r : (1 - (r : ℂ)) ≠ 0 := by
          intro h0; have := congrArg re h0; simp at this; linarith
        have hnum_rw : (1 : ℂ) + I / ((y : ℂ) * I) = ((y : ℂ) * I + I) / ((y : ℂ) * I) := by
          have h1' : (1 : ℂ) = ((y : ℂ) * I) / ((y : ℂ) * I) := (div_self hyI0).symm
          conv_lhs => rw [h1', ← add_div]
        have hden_rw : (1 : ℂ) + (f ((y : ℂ) * I) - (y : ℂ) * I) / ((y : ℂ) * I) +
            I / ((y : ℂ) * I) = (f ((y : ℂ) * I) + I) / ((y : ℂ) * I) := by
          have h1' : (1 : ℂ) = ((y : ℂ) * I) / ((y : ℂ) * I) := (div_self hyI0).symm
          conv_lhs => rw [h1', ← add_div, ← add_div]
          congr 1; ring
        have hrel : (1 - (r : ℂ)) * ((y : ℂ) * I + I) = 2 * I := by
          change (1 - (r : ℂ)) * ((((1 + r) / (1 - r) : ℝ) : ℂ) * I + I) = 2 * I
          push_cast; field_simp [h1r]; ring
        dsimp only [g]
        rw [cayleyFromUHP_def, hS_eq, one_mul, mul_one, hnum_rw, hden_rw,
          div_div_div_cancel_right₀ hyI0, one_sub_div hden1]
        have hnum_g : f ((y : ℂ) * I) + I - (f ((y : ℂ) * I) - I) = 2 * I := by ring
        rw [hnum_g, ← hrel, div_div, mul_comm (f ((y : ℂ) * I) + I),
          mul_div_mul_left _ _ h1r]
      have hnum_lim := (tendsto_const_nhds (x := (1 : ℂ))).add h1y_lim
      have hden_lim := ((tendsto_const_nhds (x := (1 : ℂ))).add hrad_diff).add h1y_lim
      simpa using (hnum_lim.div hden_lim (by norm_num : (1 : ℂ) + 0 + 0 ≠ 0)).congr' hcongr.symm
    have hrad_seq : ∃ (z : ℕ → ℂ) (d : ℝ), (∀ n, z n ∈ ball (0 : ℂ) 1) ∧
        Tendsto z atTop (𝓝 (1 : ℂ)) ∧
        Tendsto (fun n ↦ (1 - ‖g (z n)‖) / (1 - ‖z n‖)) atTop (𝓝 d) := by
      let r : ℕ → ℝ := fun n ↦ 1 - 1 / (n + 2 : ℝ)
      have hr0 : ∀ n, 0 < r n := fun n ↦ by
        dsimp [r]
        have : (1 : ℝ) / (n + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith
      have hr1 : ∀ n, r n < 1 := fun n ↦ by
        dsimp [r]; linarith [show (0 : ℝ) < 1 / (n + 2 : ℝ) by positivity]
      have hr_tend : Tendsto r atTop (𝓝[<] 1) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall hr1⟩
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      have hq_norm : Tendsto (fun n : ℕ ↦
          ‖(1 - g ((r n : ℂ) * 1)) / (1 - (r n : ℂ) * 1)‖) atTop (𝓝 1) := by
        have hcomp := (hquot_rad.comp hr_tend).norm
        simpa [Function.comp_def] using hcomp
      have hbdd_ev : ∀ᶠ n : ℕ in atTop,
          ‖(1 - g ((r n : ℂ) * 1)) / (1 - (r n : ℂ) * 1)‖ < 2 :=
        hq_norm.eventually (gt_mem_nhds (by norm_num))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hbdd_ev
      let q : ℕ → ℝ := fun n ↦ (1 - ‖g (((r (n + N) : ℂ) * 1))‖) / (1 - ‖(r (n + N) : ℂ) * 1‖)
      have hq_mem : ∀ n, q n ∈ Icc (0 : ℝ) 2 := fun n ↦ by
        have hr_ball : (r (n + N) : ℂ) * 1 ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (hr0 (n + N)).le]
          exact hr1 (n + N)
        have hnorm_r : ‖(r (n + N) : ℂ) * 1‖ = r (n + N) := by
          rw [mul_one, Complex.norm_real, Real.norm_of_nonneg (hr0 (n + N)).le]
        have h1m_pos : 0 < 1 - r (n + N) := sub_pos.mpr (hr1 (n + N))
        refine ⟨div_nonneg (sub_nonneg.mpr (mem_ball_zero_iff.mp (hg_maps hr_ball)).le)
          (by rw [hnorm_r]; exact h1m_pos.le), ?_⟩
        have h1rn : ‖(1 : ℂ) - (r (n + N) : ℂ) * 1‖ = 1 - r (n + N) := by
          rw [mul_one, show (1 : ℂ) - (r (n + N) : ℂ) = ((1 - r (n + N) : ℝ) : ℂ) by
            push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg h1m_pos.le]
        have hle : q n ≤ ‖(1 - g ((r (n + N) : ℂ) * 1)) / (1 - (r (n + N) : ℂ) * 1)‖ := by
          dsimp [q]
          rw [norm_div, hnorm_r, h1rn]
          refine div_le_div_of_nonneg_right ?_ h1m_pos.le
          calc 1 - ‖g ((r (n + N) : ℂ) * 1)‖ = ‖(1 : ℂ)‖ - ‖g ((r (n + N) : ℂ) * 1)‖ := by simp
            _ ≤ ‖(1 : ℂ) - g ((r (n + N) : ℂ) * 1)‖ := norm_sub_norm_le _ _
        exact hle.trans (hN (n + N) (Nat.le_add_left N n)).le
      obtain ⟨d, _, φ, hφ, hlim_q⟩ := isCompact_Icc.tendsto_subseq hq_mem
      refine ⟨fun k ↦ (r (φ k + N) : ℂ) * 1, d, fun k ↦ ?_, ?_, hlim_q⟩
      · dsimp only
        rw [mem_ball_zero_iff, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hr0 (φ k + N)).le]
        exact hr1 (φ k + N)
      · have hshift : Tendsto (fun k : ℕ ↦ φ k + N) atTop atTop :=
          (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
        have hr_sub : Tendsto (fun k : ℕ ↦ r (φ k + N)) atTop (𝓝 1) :=
          (hr_tend.mono_right nhdsWithin_le_nhds).comp hshift
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hr_sub
    have hang_exists : ∃ η c, Complex.HasAngularDerivAt g 1 η c :=
      ((Complex.julia_caratheodory_tfae hg_diff hg_maps h1).out 2 3).mp hrad_seq
    obtain ⟨η, c, hang1⟩ := hang_exists
    have hη1 : η = 1 := tendsto_nhds_unique (hang1.hasNontangentialLimit.tendsto_radial h1) hg_r_one
    subst hη1
    have hc1 : c = 1 := tendsto_nhds_unique hang1.tendsto_radial_div hquot_rad
    subst hc1
    have hτ1 : τ = 1 := Complex.eq_of_tendstoLocallyUniformlyOn_iterate_of_hasAngularDerivAt
      hg_diff hg_maps (sphere_subset_closedBall hτ) hconv le_rfl hang1
    subst hτ1
    exact isUHPParabolic_iff.mpr ⟨hf, hnofix, hconv, hang1⟩

end Papers.arxiv_2411_11975
