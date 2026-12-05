module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Afonso Barrionuevo, Felipe Gonçalves, José Victor Medeiros, Lucas Oliveira, "On the Uniqueness
of the Norton-Sullivan Quasiconformal extension", arXiv:2409.19805v2 (2026-01-30),
https://arxiv.org/abs/2409.19805v2. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2409.19805/README.md. -/

public import PaperLib.Analysis.C1Vanishing.Basic
public import PaperLib.MeasureTheory.Integral.LocallyCompactRiesz
public import Papers.arxiv_2409_19805.Basic
public import TauCeti.Analysis.Complex.Pick.Nevanlinna

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.Analysis.Complex.Pick.Boundary

/-!
# Final Remarks and Source Discrepancy Counterexamples (`arxiv-2409.19805`)

Formalizes Section 5 (Final Remarks) of Barrionuevo, Gonçalves, Medeiros, and Oliveira,
*On the Uniqueness of the Norton-Sullivan Quasiconformal extension* (`arXiv:2409.19805`),
together with explicit counterexamples on genuine carriers witnessing the four source-paper
statement discrepancies:

## Main declarations

1. **Section 5.1 — Alternative condition `(P2*)`**: `HasUniformBoundaryLimit` (`(P1)`),
   `PreservesAffineMaps` (`(P2)`), `IsAnalyticOnAffineMaps` (`(P2*)`), and
   `preservesAffineMaps_iff_isAnalyticOnAffineMaps` (equivalence `(P2) ↔ (P2*)` under `(P1)` via
   the Nevanlinna–Pick representation and Stieltjes–Perron vanishing theorem).
2. **Test-function perturbation helper**: `isBiLipschitzC1_id_add_testFunction`.
3. **Section 5.3 — Cauchy problem PDE**: `cauchyMatrix`, `cauchyMatrix_one_two`,
   `nortonSullivanPlanar`, `coordBasis`, `hessianTrace`, `hessianTrace_eq_sum_fderiv`,
   `nortonSullivanPlanar_eq_nortonSullivanMap`, `nortonSullivanPlanar_solves_cauchyProblem_of_pos`
   (`α > 0`, `f ∈ C²(ℝ)`), `nortonSullivanPlanar_one_two_wave_eq`, and the repaired regularity
   `nortonSullivanPlanar_solves_cauchyProblem_zero` (`α = 0`, `f ∈ C³(ℝ)`).
4. **Source discrepancy counterexamples**: `counterexample_stieltjes_inversion_factor`,
   `counterexample_cauchyProblem_zero_c2_not_c2`, `counterexample_step5_matrix_row_zero`, and
   `counterexample_step3_non_c1_representation`.

## Source correspondence

- `FinalBGOM.tex`: Section 5.1 (lines 893–907), Section 5.3
  (lines 916–930), Section 4 Step 3 (lines 804–831, `\label{eq:varidentity}`, `\label{Enewfunc}`),
  Section 4 Step 5 (lines 859–889, `\label{eq:lineareq}`).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace Topology UpperHalfPlane
open scoped ContDiff Distributions Topology UpperHalfPlane ZeroAtInfty

namespace Papers.arxiv_2409_19805

/-! ### 1. Section 5.1: Alternative Version of `(P2)` (`(P2) ↔ (P2*)` under `(P1)`) -/

section AlternativeP2

/-- Property `(P1)` from Definition 1: `E f (x + i y) → f x` as `y → 0⁺`, uniformly on compact
subsets `K ⊆ ℝ`. -/
def HasUniformBoundaryLimit (E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)) : Prop :=
  ∀ (f : BiLipschitzC1) (K : Set ℝ), IsCompact K →
    ∀ ε > 0, ∃ δ > 0, ∀ y (hy : y ∈ Set.Ioo 0 δ), ∀ x ∈ K,
      ‖((E f (uhpPt x y hy.1) : ℍ) : ℂ) - (f x : ℂ)‖ < ε

/-- Definitional unfolding of `HasUniformBoundaryLimit`. -/
lemma hasUniformBoundaryLimit_def (E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)) :
    HasUniformBoundaryLimit E =
      (∀ (f : BiLipschitzC1) (K : Set ℝ), IsCompact K →
        ∀ ε > 0, ∃ δ > 0, ∀ y (hy : y ∈ Set.Ioo 0 δ), ∀ x ∈ K,
          ‖((E f (uhpPt x y hy.1) : ℍ) : ℂ) - (f x : ℂ)‖ < ε) := rfl

@[simp, grind =]
lemma hasUniformBoundaryLimit_iff {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)} :
    HasUniformBoundaryLimit E ↔
      ∀ (f : BiLipschitzC1) (K : Set ℝ), IsCompact K →
        ∀ ε > 0, ∃ δ > 0, ∀ y (hy : y ∈ Set.Ioo 0 δ), ∀ x ∈ K,
          ‖((E f (uhpPt x y hy.1) : ℍ) : ℂ) - (f x : ℂ)‖ < ε := Iff.rfl

/-- Any admissible extension satisfies `(P1)`. -/
theorem IsAdmissibleExtension.hasUniformBoundaryLimit {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)}
    (hE : IsAdmissibleExtension E) : HasUniformBoundaryLimit E := hE.1

/-- Property `(P2)` from Definition 1: `E (a * id + b) z = a * z + b` for all `a > 0`, `b ∈ ℝ`,
and `z ∈ ℍ`. -/
def PreservesAffineMaps (E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)) : Prop :=
  ∀ (a b : ℝ) (ha : 0 < a) (z : ℍ),
    (E (BiLipschitzC1.affine a b ha) z : ℂ) = (a : ℂ) * (z : ℂ) + (b : ℂ)

/-- Definitional unfolding of `PreservesAffineMaps`. -/
lemma preservesAffineMaps_def (E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)) :
    PreservesAffineMaps E =
      (∀ (a b : ℝ) (ha : 0 < a) (z : ℍ),
        (E (BiLipschitzC1.affine a b ha) z : ℂ) = (a : ℂ) * (z : ℂ) + (b : ℂ)) := rfl

@[simp, grind =]
lemma preservesAffineMaps_iff {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)} :
    PreservesAffineMaps E ↔
      ∀ (a b : ℝ) (ha : 0 < a) (z : ℍ),
        (E (BiLipschitzC1.affine a b ha) z : ℂ) = (a : ℂ) * (z : ℂ) + (b : ℂ) := Iff.rfl

/-- Any admissible extension satisfies `(P2)`. -/
theorem IsAdmissibleExtension.preservesAffineMaps {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)}
    (hE : IsAdmissibleExtension E) : PreservesAffineMaps E := hE.2.1

/-- Property `(P2*)` from Section 5.1: `E f` is holomorphic on `ℍ` whenever `f` is a positive
affine map `x ↦ a * x + b` (`a > 0`). -/
def IsAnalyticOnAffineMaps (E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)) : Prop :=
  ∀ (a b : ℝ) (ha : 0 < a),
    DifferentiableOn ℂ (extendUHP (E (BiLipschitzC1.affine a b ha)))
      UpperHalfPlane.upperHalfPlaneSet

/-- Definitional unfolding of `IsAnalyticOnAffineMaps`. -/
lemma isAnalyticOnAffineMaps_def (E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)) :
    IsAnalyticOnAffineMaps E =
      (∀ (a b : ℝ) (ha : 0 < a),
        DifferentiableOn ℂ (extendUHP (E (BiLipschitzC1.affine a b ha)))
          UpperHalfPlane.upperHalfPlaneSet) := rfl

@[simp, grind =]
lemma isAnalyticOnAffineMaps_iff {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)} :
    IsAnalyticOnAffineMaps E ↔
      ∀ (a b : ℝ) (ha : 0 < a),
        DifferentiableOn ℂ (extendUHP (E (BiLipschitzC1.affine a b ha)))
          UpperHalfPlane.upperHalfPlaneSet := Iff.rfl

/-- **Section 5.1 equivalence**: under `(P1)` (`HasUniformBoundaryLimit E`), condition `(P2)`
(`PreservesAffineMaps E`) is equivalent to `(P2*)` (`IsAnalyticOnAffineMaps E`). -/
theorem preservesAffineMaps_iff_isAnalyticOnAffineMaps {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)}
    (hP1 : HasUniformBoundaryLimit E) :
    PreservesAffineMaps E ↔ IsAnalyticOnAffineMaps E := by
  refine ⟨fun hP2 a b ha ↦ ?_, fun hP2s a b ha ↦ ?_⟩
  · have haff : DifferentiableOn ℂ (fun z : ℂ ↦ (a : ℂ) * z + (b : ℂ))
        UpperHalfPlane.upperHalfPlaneSet :=
      ((differentiable_const (a : ℂ)).mul differentiable_id |>.add
        (differentiable_const (b : ℂ))).differentiableOn
    exact haff.congr fun z hz ↦ by rw [extendUHP_apply_of_pos _ hz]; exact hP2 a b ha ⟨z, hz⟩
  · let f := BiLipschitzC1.affine a b ha
    let F : ℂ → ℂ := fun z ↦
      if hz : 0 < z.im then (E f ⟨z, hz⟩ : ℂ) else (a : ℂ) * (z.re : ℂ) + (b : ℂ)
    have hF_pt (x y : ℝ) (hy : 0 < y) :
        F (uhpPt x y hy : ℂ) = ((E f (uhpPt x y hy) : ℍ) : ℂ) := by
      dsimp only [F]
      split_ifs with h
      · exact congrArg UpperHalfPlane.coe (congrArg (E f) (UpperHalfPlane.ext rfl))
      · exact absurd (by simpa using hy : 0 < (uhpPt x y hy : ℂ).im) h
    have hF_diff : DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet :=
      (hP2s a b ha).congr fun z hz ↦ by
        have hz' : 0 < z.im := hz
        dsimp only [F]; split_ifs; rw [extendUHP_apply_of_pos _ hz']
    have hF_im : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (F z).im := fun z hz ↦ by
      have hz' : 0 < z.im := hz
      simp only [F, hz', ↓reduceDIte]; exact (E f ⟨z, hz'⟩).im_pos.le
    obtain ⟨rho, p, _, _, hrep⟩ :=
      TauCeti.exists_isFiniteMeasure_eq_nevanlinnaKernel_add hF_diff hF_im
    have hrho_Icc : ∀ n : ℕ, rho (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) = 0 := fun n ↦ by
      let a₁ : ℝ := -((n : ℝ) + 1)
      let b₁ : ℝ := (n : ℝ) + 1
      have hcont : ContinuousOn (fun z ↦ (F z).im) (Icc a₁ b₁ ×ℂ Icc 0 1) := by
        intro z₀ hz₀
        by_cases hz₀_pos : 0 < z₀.im
        · exact (Complex.continuous_im.continuousAt.comp (hF_diff.continuousOn.continuousAt
            (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz₀_pos))).continuousWithinAt
        · have hz₀_im : z₀.im = 0 :=
            le_antisymm (not_lt.mp hz₀_pos) (Complex.mem_reProdIm.mp hz₀).2.1
          have hFim0 : (F z₀).im = 0 := by simp [F, hz₀_pos]
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          obtain ⟨δ, hδ, hP1_bd⟩ := hP1 f (Icc a₁ b₁) isCompact_Icc ε hε
          refine ⟨δ, hδ, fun z hz_rect hz_dist ↦ ?_⟩
          rw [Real.dist_eq, hFim0, sub_zero]
          have hz_re : z.re ∈ Icc a₁ b₁ := (Complex.mem_reProdIm.mp hz_rect).1
          by_cases hz_pos : 0 < z.im
          · have hz_lt : z.im < δ := by
              have him_le : |z.im| ≤ ‖z - z₀‖ := by
                simpa [hz₀_im] using Complex.abs_im_le_norm (z - z₀)
              exact (le_abs_self z.im).trans_lt
                (him_le.trans_lt (by simpa [dist_eq_norm] using hz_dist))
            have hpt : (uhpPt z.re z.im hz_pos : ℂ) = z := by simp [coe_uhpPt]
            have hFz : F z = ((E f (uhpPt z.re z.im hz_pos) : ℍ) : ℂ) := by
              simpa only [hpt] using hF_pt z.re z.im hz_pos
            have him_diff : |(F z).im| ≤ ‖F z - (f z.re : ℂ)‖ := by
              simpa using Complex.abs_im_le_norm (F z - (f z.re : ℂ))
            exact him_diff.trans_lt (hFz ▸ hP1_bd z.im ⟨hz_pos, hz_lt⟩ z.re hz_re)
          · have hFimz : (F z).im = 0 := by simp [F, hz_pos]
            simpa [hFimz] using hε
      exact TauCeti.measure_Icc_eq_zero_of_eq_nevanlinnaKernel_add hrep
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) one_pos hcont
        fun u _ ↦ by simp [F]
    have hcover : (univ : Set ℝ) = ⋃ n : ℕ, Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) :=
      (eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr (by
        obtain ⟨n, hn⟩ := exists_nat_ge |x|
        exact ⟨n, by linarith [abs_le.mp hn], by linarith [abs_le.mp hn]⟩)).symm
    have hrho_zero : rho = 0 :=
      Measure.measure_univ_eq_zero.mp (hcover ▸ measure_iUnion_null hrho_Icc)
    let c : ℝ := (F Complex.I).re
    have hF_aff : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, F z = (p : ℂ) * z + (c : ℂ) :=
      fun z hz ↦ by simpa [hrho_zero, c] using hrep z hz
    have hre_at (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : p * x + c = a * x + b := by
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hP1_bd⟩ := hP1 f (Icc 0 1) isCompact_Icc ε hε
      let y : ℝ := min (δ / 2) 1
      have hy_pos : 0 < y := lt_min (half_pos hδ) one_pos
      have hP1_x := hP1_bd y ⟨hy_pos, (min_le_left _ _).trans_lt (half_lt_self hδ)⟩ x hx
      rw [← hF_pt x y hy_pos, hF_aff _ (uhpPt x y hy_pos).im_pos, coe_uhpPt] at hP1_x
      have hre : |((p : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + (c : ℂ) - (f x : ℂ)).re| ≤
          ‖(p : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + (c : ℂ) - (f x : ℂ)‖ :=
        Complex.abs_re_le_norm _
      have hre_calc : ((p : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) + (c : ℂ) - (f x : ℂ)).re =
          p * x + c - (a * x + b) := by simp [f, BiLipschitzC1.affine_apply]
      rw [hre_calc] at hre
      exact (Real.dist_eq _ _).symm ▸ (hre.trans_lt hP1_x).le
    have hc_eq : c = b := by simpa using hre_at 0 (by simp)
    have hp_eq : p = a := by linarith [hre_at 1 (by simp), hc_eq]
    intro z
    have hFz : F (z : ℂ) = (E f z : ℂ) := by simp [F, z.im_pos]
    rw [← hFz, hF_aff (z : ℂ) z.im_pos, hp_eq, hc_eq]

/-- **Errata witness for Section 5.1 Stieltjes inversion**:
the Pick function `F(z) = -z⁻¹` has Nevanlinna measure `μ = Measure.dirac 0` (so `-1` and `1` are
continuity points with `μ((-∞, -1]) - μ((-∞, 1]) = -1` and `μ((-1, 1]) = 1`), yet
`∫_{-1}^{1} Im F(t + i y) dt → π` (and `∫_{1}^{-1} Im F(t + i y) dt → -π`) as `y → 0⁺`,
witnessing the missing `1 / π` normalization factor and the `μ((t₁, t₂])` sign/limit order. -/
theorem counterexample_stieltjes_inversion_factor :
    DifferentiableOn ℂ (fun z : ℂ ↦ -z⁻¹) UpperHalfPlane.upperHalfPlaneSet ∧
    (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 < (-z⁻¹).im) ∧
    (∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      -z⁻¹ = (0 : ℂ) * z +
        ∫ t, TauCeti.nevanlinnaKernel z t * (((1 + t ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)
          ∂(Measure.dirac (0 : ℝ)) + 0) ∧
    (Measure.dirac (0 : ℝ)) {(-1 : ℝ)} = 0 ∧
    (Measure.dirac (0 : ℝ)) {(1 : ℝ)} = 0 ∧
    (Measure.dirac (0 : ℝ)).real (Set.Ioc (-1) 1) = 1 ∧
    (Measure.dirac (0 : ℝ)).real (Set.Iic (-1)) -
      (Measure.dirac (0 : ℝ)).real (Set.Iic 1) = -1 ∧
    Tendsto (fun y : ℝ ↦ ∫ t in (-1 : ℝ)..1, (-((t : ℂ) + (y : ℂ) * Complex.I)⁻¹).im)
      (𝓝[>] 0) (𝓝 Real.pi) ∧
    Tendsto (fun y : ℝ ↦ ∫ t in (1 : ℝ)..(-1), (-((t : ℂ) + (y : ℂ) * Complex.I)⁻¹).im)
      (𝓝[>] 0) (𝓝 (-Real.pi)) ∧
    Real.pi ≠ 1 ∧ Real.pi ≠ -1 ∧ Real.pi⁻¹ * Real.pi = 1 := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ -z⁻¹) UpperHalfPlane.upperHalfPlaneSet := by
    refine DifferentiableOn.neg (DifferentiableOn.inv differentiableOn_id fun z hz ↦ ?_)
    intro hz0; have hzim : 0 < z.im := hz; simp [hz0] at hzim
  have him : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 < (-z⁻¹).im := fun z hz ↦ by
    have hzim : 0 < z.im := hz
    rw [Complex.neg_im, Complex.inv_im]
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr fun hz0 ↦ by simp [hz0] at hzim
    simpa only [neg_div, neg_neg] using div_pos hzim hns
  have hrep : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      -z⁻¹ = (0 : ℂ) * z +
        ∫ t, TauCeti.nevanlinnaKernel z t * (((1 + t ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)
          ∂(Measure.dirac (0 : ℝ)) + 0 := fun z _ ↦ by
    rw [zero_mul, zero_add, add_zero, integral_dirac, TauCeti.nevanlinnaKernel_def]
    simp [div_eq_mul_inv]
  have hint_eq : ∀ {y : ℝ}, 0 < y →
      ∫ t in (-1 : ℝ)..1, (-((t : ℂ) + (y : ℂ) * Complex.I)⁻¹).im = 2 * Real.arctan y⁻¹ := by
    intro y hy
    have hfn_eq : ∀ t : ℝ, (-((t : ℂ) + (y : ℂ) * Complex.I)⁻¹).im = y / (t ^ 2 + y ^ 2) := by
      intro t
      rw [Complex.neg_im, Complex.inv_im, Complex.normSq_apply]
      simp [Complex.add_re, Complex.add_im]
      ring
    simp_rw [hfn_eq]
    have hderiv : ∀ t ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.arctan (s / y)) (y / (t ^ 2 + y ^ 2)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s / y) y⁻¹ t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const y⁻¹
      refine ((Real.hasDerivAt_arctan (t / y)).comp t h1).congr_deriv ?_
      field_simp [hy.ne']; ring
    have hcont : Continuous (fun t : ℝ ↦ y / (t ^ 2 + y ^ 2)) :=
      continuous_const.div (by fun_prop) fun t ↦ by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-1) 1),
      show (1 : ℝ) / y = y⁻¹ by ring, show (-1 : ℝ) / y = -y⁻¹ by ring, Real.arctan_neg]
    ring
  have htend_pos : Tendsto
      (fun y : ℝ ↦ ∫ t in (-1 : ℝ)..1, (-((t : ℂ) + (y : ℂ) * Complex.I)⁻¹).im)
      (𝓝[>] 0) (𝓝 Real.pi) := by
    have harctan : Tendsto (fun y : ℝ ↦ 2 * Real.arctan y⁻¹) (𝓝[>] 0) (𝓝 (2 * (Real.pi / 2))) :=
      tendsto_const_nhds.mul
        ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_inv_nhdsGT_zero)
    rw [show 2 * (Real.pi / 2) = Real.pi by ring] at harctan
    exact harctan.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hint_eq hy).symm)
  have htend_neg : Tendsto
      (fun y : ℝ ↦ ∫ t in (1 : ℝ)..(-1), (-((t : ℂ) + (y : ℂ) * Complex.I)⁻¹).im)
      (𝓝[>] 0) (𝓝 (-Real.pi)) := by
    have hswap : (fun y : ℝ ↦ ∫ t in (1 : ℝ)..(-1), (-((t : ℂ) + (y : ℂ) * Complex.I)⁻¹).im) =
        fun y : ℝ ↦ -(∫ t in (-1 : ℝ)..1, (-((t : ℂ) + (y : ℂ) * Complex.I)⁻¹).im) :=
      funext fun y ↦ intervalIntegral.integral_symm _ _
    exact hswap ▸ htend_pos.neg
  refine ⟨hdiff, him, hrep, ?_, ?_, ?_, ?_, htend_pos, htend_neg,
    by linarith [Real.two_le_pi], by linarith [Real.two_le_pi], inv_mul_cancel₀ Real.pi_ne_zero⟩
  · rw [Measure.dirac_apply' _ (measurableSet_singleton _)]; simp [Set.indicator]
  · rw [Measure.dirac_apply' _ (measurableSet_singleton _)]; simp [Set.indicator]
  · rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioc]; simp [Set.indicator]
  · rw [measureReal_def, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
      Measure.dirac_apply' _ measurableSet_Iic]; norm_num [Set.indicator]

end AlternativeP2

/-! ### 2. Admissibility Helpers for `nortonSullivanMap` and Test-Function Perturbations -/

section Helpers

/-- For a test function `φ : 𝓓(⊤, ℝ)` with `derivNorm φ < 1 / 2`, `x ↦ x + φ x` belongs to
`BL₊(ℝ)`. -/
theorem isBiLipschitzC1_id_add_testFunction {φ : 𝓓((⊤ : Opens ℝ), ℝ)}
    (hφ : C1VanishingMap.derivNorm φ < 1 / 2) :
    IsBiLipschitzC1 (fun x : ℝ ↦ x + φ x) := by
  refine ⟨contDiff_id.add (φ.contDiff.of_le (by simp)), 1 / 2, 3 / 2, by norm_num, fun x ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ (φ : ℝ → ℝ) x := (φ.contDiff.differentiable (by simp)) x
  have hder : deriv (fun x : ℝ ↦ x + φ x) x = 1 + deriv φ x :=
    ((hasDerivAt_id x).add hdiff.hasDerivAt).deriv
  rw [hder]
  obtain ⟨hlo, hhi⟩ := abs_le.mp ((C1VanishingMap.abs_deriv_le_derivNorm φ x).trans hφ.le)
  constructor <;> linarith

end Helpers

/-! ### 3. Section 5.3: Cauchy Problem PDE for `ℰ_{a, α}` and `C²` Counterexample -/

section CauchyProblem

/-- The `2 × 2` symmetric coefficient matrix
`A = [[(α - a) * a, (2 * a - α) / 2], [(2 * a - α) / 2, -1]]` for the Cauchy problem of
Section 5.3. -/
noncomputable def cauchyMatrix (a α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (α - a) * a
    | 0, 1 => (2 * a - α) / 2
    | 1, 0 => (2 * a - α) / 2
    | 1, 1 => -1

/-- Definitional unfolding of `cauchyMatrix`. -/
lemma cauchyMatrix_def (a α : ℝ) :
    cauchyMatrix a α = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (α - a) * a
      | 0, 1 => (2 * a - α) / 2
      | 1, 0 => (2 * a - α) / 2
      | 1, 1 => -1 := rfl

@[simp] lemma cauchyMatrix_0_0 (a α : ℝ) : cauchyMatrix a α 0 0 = (α - a) * a := rfl
@[simp] lemma cauchyMatrix_0_1 (a α : ℝ) : cauchyMatrix a α 0 1 = (2 * a - α) / 2 := rfl
@[simp] lemma cauchyMatrix_1_0 (a α : ℝ) : cauchyMatrix a α 1 0 = (2 * a - α) / 2 := rfl
@[simp] lemma cauchyMatrix_1_1 (a α : ℝ) : cauchyMatrix a α 1 1 = -1 := rfl

/-- At `(a, α) = (1, 2)` (corresponding to `ℰ_{NS} = ℰ_{1, 2}`), `cauchyMatrix 1 2` is the
wave-equation matrix `diag(1, -1)`. -/
theorem cauchyMatrix_one_two :
    cauchyMatrix 1 2 0 0 = 1 ∧ cauchyMatrix 1 2 0 1 = 0 ∧
    cauchyMatrix 1 2 1 0 = 0 ∧ cauchyMatrix 1 2 1 1 = -1 := by
  norm_num

/-- Planar formula `F(x, y) = ℰ_{a, α}(f)(x + i y)` defined on all of `ℝ × ℝ` for any real
function `f : ℝ → ℝ`. -/
noncomputable def nortonSullivanPlanar (a α : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  if α = 0 then
    ((f (p.1 + a * p.2) - a * p.2 * deriv f (p.1 + a * p.2) : ℝ) : ℂ) +
      Complex.I * ((p.2 * deriv f (p.1 + a * p.2) : ℝ) : ℂ)
  else
    (((1 - a / α) * f (p.1 + a * p.2) + (a / α) * f (p.1 - (α - a) * p.2) : ℝ) : ℂ) +
      Complex.I * ((α⁻¹ * (f (p.1 + a * p.2) - f (p.1 - (α - a) * p.2)) : ℝ) : ℂ)

/-- Definitional unfolding of `nortonSullivanPlanar`. -/
lemma nortonSullivanPlanar_def (a α : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) :
    nortonSullivanPlanar a α f p =
      if α = 0 then
        ((f (p.1 + a * p.2) - a * p.2 * deriv f (p.1 + a * p.2) : ℝ) : ℂ) +
          Complex.I * ((p.2 * deriv f (p.1 + a * p.2) : ℝ) : ℂ)
      else
        (((1 - a / α) * f (p.1 + a * p.2) + (a / α) * f (p.1 - (α - a) * p.2) : ℝ) : ℂ) +
          Complex.I * ((α⁻¹ * (f (p.1 + a * p.2) - f (p.1 - (α - a) * p.2)) : ℝ) : ℂ) := rfl

@[simp]
lemma nortonSullivanPlanar_zero (a : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) :
    nortonSullivanPlanar a 0 f p =
      ((f (p.1 + a * p.2) - a * p.2 * deriv f (p.1 + a * p.2) : ℝ) : ℂ) +
        Complex.I * ((p.2 * deriv f (p.1 + a * p.2) : ℝ) : ℂ) := by
  simp [nortonSullivanPlanar_def]

/-- Evaluation formula for `nortonSullivanPlanar a α f p` when `α ≠ 0`. -/
@[grind =]
lemma nortonSullivanPlanar_of_ne_zero (a : ℝ) {α : ℝ} (hα : α ≠ 0) (f : ℝ → ℝ) (p : ℝ × ℝ) :
    nortonSullivanPlanar a α f p =
      (((1 - a / α) * f (p.1 + a * p.2) + (a / α) * f (p.1 - (α - a) * p.2) : ℝ) : ℂ) +
        Complex.I * ((α⁻¹ * (f (p.1 + a * p.2) - f (p.1 - (α - a) * p.2)) : ℝ) : ℂ) := by
  simp [nortonSullivanPlanar_def, hα]

/-- On the upper half-plane, `nortonSullivanPlanar a α f (x, y)` agrees with
`nortonSullivanMap a α hα f (uhpPt x y hy)`. -/
theorem nortonSullivanPlanar_eq_nortonSullivanMap (a α : ℝ) (hα : 0 ≤ α) (f : BiLipschitzC1)
    (x y : ℝ) (hy : 0 < y) :
    nortonSullivanPlanar a α f (x, y) = (nortonSullivanMap a α hα f (uhpPt x y hy) : ℂ) := by
  rcases hα.eq_or_lt with rfl | hpos
  · simp [nortonSullivanMap_apply_zero]
  · rw [nortonSullivanPlanar_of_ne_zero a hpos.ne', nortonSullivanMap_apply_of_pos a hpos]; simp

/-- Standard coordinate basis of `ℝ × ℝ`. -/
def coordBasis : Fin 2 → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (0, 1)

@[simp] lemma coordBasis_zero : coordBasis 0 = (1, 0) := rfl
@[simp] lemma coordBasis_one : coordBasis 1 = (0, 1) := rfl

/-- Second-order differential trace operator
`Tr(A Hess F)(x, y) = A₀₀ ∂ₓₓ F + (A₀₁ + A₁₀) ∂ᵧ∂ₓ F + A₁₁ ∂ᵧᵧ F`. -/
noncomputable def hessianTrace (A : Matrix (Fin 2) (Fin 2) ℝ) (F : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) : ℂ :=
  (A 0 0 : ℂ) * deriv (fun x ↦ deriv (fun x' ↦ F (x', p.2)) x) p.1 +
    (A 0 1 + A 1 0 : ℂ) * deriv (fun y ↦ deriv (fun x' ↦ F (x', y)) p.1) p.2 +
    (A 1 1 : ℂ) * deriv (fun y ↦ deriv (fun y' ↦ F (p.1, y')) y) p.2

/-- Definitional unfolding of `hessianTrace`. -/
lemma hessianTrace_def (A : Matrix (Fin 2) (Fin 2) ℝ) (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    hessianTrace A F p =
      (A 0 0 : ℂ) * deriv (fun x ↦ deriv (fun x' ↦ F (x', p.2)) x) p.1 +
        (A 0 1 + A 1 0 : ℂ) * deriv (fun y ↦ deriv (fun x' ↦ F (x', y)) p.1) p.2 +
        (A 1 1 : ℂ) * deriv (fun y ↦ deriv (fun y' ↦ F (p.1, y')) y) p.2 := rfl

/-- For any `C²` map `F : ℝ × ℝ → ℂ`, `hessianTrace A F p` coincides with the intrinsic Fréchet
Hessian trace `∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ F) p (coordBasis i) (coordBasis j)`. -/
theorem hessianTrace_eq_sum_fderiv (A : Matrix (Fin 2) (Fin 2) ℝ) {F : ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ 2 F) (p : ℝ × ℝ) :
    hessianTrace A F p =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (A i j : ℂ) * fderiv ℝ (fderiv ℝ F) p (coordBasis i) (coordBasis j) := by
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hDF_diff : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hdx (x y : ℝ) : deriv (fun x' ↦ F (x', y)) x = fderiv ℝ F (x, y) (1, 0) :=
    ((hF_diff (x, y)).hasFDerivAt.comp_hasDerivAt x
      (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x y))).deriv
  have hdy (x y : ℝ) : deriv (fun y' ↦ F (x, y')) y = fderiv ℝ F (x, y) (0, 1) :=
    ((hF_diff (x, y)).hasFDerivAt.comp_hasDerivAt y
      (HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id y))).deriv
  have happly (v : ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ) (w : ℝ × ℝ) (hγ : HasDerivAt γ w t) :
      HasDerivAt (fun s ↦ fderiv ℝ F (γ s) v) (fderiv ℝ (fderiv ℝ F) (γ t) w v) t :=
    ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp (γ t)
      (hDF_diff (γ t)).hasFDerivAt).comp_hasDerivAt t hγ
  have hxx : deriv (fun x ↦ deriv (fun x' ↦ F (x', p.2)) x) p.1 =
      fderiv ℝ (fderiv ℝ F) p (1, 0) (1, 0) := by
    simp_rw [hdx]
    exact (happly (1, 0) (fun x ↦ (x, p.2)) p.1 (1, 0)
      (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv
  have hxy : deriv (fun y ↦ deriv (fun x' ↦ F (x', y)) p.1) p.2 =
      fderiv ℝ (fderiv ℝ F) p (0, 1) (1, 0) := by
    simp_rw [hdx]
    exact (happly (1, 0) (fun y ↦ (p.1, y)) p.2 (0, 1)
      (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv
  have hyy : deriv (fun y ↦ deriv (fun y' ↦ F (p.1, y')) y) p.2 =
      fderiv ℝ (fderiv ℝ F) p (0, 1) (0, 1) := by
    simp_rw [hdy]
    exact (happly (0, 1) (fun y ↦ (p.1, y)) p.2 (0, 1)
      (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv
  have hsymm : fderiv ℝ (fderiv ℝ F) p (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ F) p (1, 0) (0, 1) :=
    (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  rw [hessianTrace_def, hxx, hxy, hyy, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, coordBasis_zero, coordBasis_one]
  rw [hsymm]; ring

private lemma hasDerivAt_comp_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Differentiable ℝ g) (x b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ g (t + b)) (deriv g (x + b)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t + b) 1 x := (hasDerivAt_id x).add_const b
  simpa only [Function.comp_def, one_smul] using (hg (x + b)).hasDerivAt.scomp x h1

private lemma hasDerivAt_comp_const_add_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Differentiable ℝ g) (a c y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ g (a + c * t)) (c • deriv g (a + c * y)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ a + c * t) c y := by
    simpa using ((hasDerivAt_id y).const_mul c).const_add a
  simpa only [Function.comp_def] using (hg (a + c * y)).hasDerivAt.scomp y h1

private lemma hessianTrace_add {A : Matrix (Fin 2) (Fin 2) ℝ} {F G : ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (p : ℝ × ℝ) :
    hessianTrace A (fun q ↦ F q + G q) p = hessianTrace A F p + hessianTrace A G p := by
  rw [hessianTrace_eq_sum_fderiv A (hF.add hG), hessianTrace_eq_sum_fderiv A hF,
    hessianTrace_eq_sum_fderiv A hG]
  have hfg : fderiv ℝ (fun q ↦ F q + G q) = fun q ↦ fderiv ℝ F q + fderiv ℝ G q :=
    funext fun q ↦
      fderiv_add (hF.differentiable (by norm_num) q) (hG.differentiable (by norm_num) q)
  have hfderiv2 : fderiv ℝ (fderiv ℝ (fun q ↦ F q + G q)) p =
      fderiv ℝ (fderiv ℝ F) p + fderiv ℝ (fderiv ℝ G) p := by
    rw [hfg]
    exact fderiv_add ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p)
      ((hG.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p)
  simp_rw [hfderiv2, add_apply, mul_add, Finset.sum_add_distrib]

private lemma hessianTrace_const_mul {A : Matrix (Fin 2) (Fin 2) ℝ} (c : ℂ) {F : ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ 2 F) (p : ℝ × ℝ) :
    hessianTrace A (fun q ↦ c * F q) p = c * hessianTrace A F p := by
  rw [hessianTrace_eq_sum_fderiv A (contDiff_const.mul hF), hessianTrace_eq_sum_fderiv A hF]
  have hcf : fderiv ℝ (fun q ↦ c * F q) = fun q ↦ c • fderiv ℝ F q :=
    funext fun q ↦ fderiv_const_mul (hF.differentiable (by norm_num) q) c
  have hfderiv2 : fderiv ℝ (fderiv ℝ (fun q ↦ c * F q)) p = c • fderiv ℝ (fderiv ℝ F) p := by
    rw [hcf]
    exact fderiv_const_smul
      ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p) c
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hfderiv2, smul_apply, smul_apply, smul_eq_mul]; ring

private lemma hessianTrace_comp_linear {A : Matrix (Fin 2) (Fin 2) ℝ} (c : ℝ)
    (hchar : A 0 0 + (A 0 1 + A 1 0) * c + A 1 1 * c ^ 2 = 0)
    {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (p : ℝ × ℝ) :
    hessianTrace A (fun q ↦ g (q.1 + c * q.2)) p = 0 := by
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdg_diff : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have hdx (x y : ℝ) : deriv (fun x' ↦ g (x' + c * y)) x = deriv g (x + c * y) :=
    (hasDerivAt_comp_add_const hg_diff x (c * y)).deriv
  have hdy (x y : ℝ) : deriv (fun y' ↦ g (x + c * y')) y = (c : ℂ) * deriv g (x + c * y) := by
    simpa [Complex.real_smul] using (hasDerivAt_comp_const_add_mul hg_diff x c y).deriv
  have hxx : deriv (fun x ↦ deriv (fun x' ↦ g (x' + c * p.2)) x) p.1 =
      deriv (deriv g) (p.1 + c * p.2) := by
    simp_rw [hdx]; exact (hasDerivAt_comp_add_const hdg_diff p.1 (c * p.2)).deriv
  have hxy : deriv (fun y ↦ deriv (fun x' ↦ g (x' + c * y)) p.1) p.2 =
      (c : ℂ) * deriv (deriv g) (p.1 + c * p.2) := by
    simp_rw [hdx]
    simpa [Complex.real_smul] using (hasDerivAt_comp_const_add_mul hdg_diff p.1 c p.2).deriv
  have hyy : deriv (fun y ↦ deriv (fun y' ↦ g (p.1 + c * y')) y) p.2 =
      (c : ℂ) ^ 2 * deriv (deriv g) (p.1 + c * p.2) := by
    simp_rw [hdy]
    rw [((hasDerivAt_comp_const_add_mul hdg_diff p.1 c p.2).const_mul (c : ℂ)).deriv]
    simp only [Complex.real_smul]; ring
  rw [hessianTrace_def, hxx, hxy, hyy]
  have hcalc : (A 0 0 : ℂ) * deriv (deriv g) (p.1 + c * p.2) +
      (A 0 1 + A 1 0 : ℂ) * ((c : ℂ) * deriv (deriv g) (p.1 + c * p.2)) +
      (A 1 1 : ℂ) * ((c : ℂ) ^ 2 * deriv (deriv g) (p.1 + c * p.2)) =
      (((A 0 0 + (A 0 1 + A 1 0) * c + A 1 1 * c ^ 2 : ℝ) : ℂ)) *
        deriv (deriv g) (p.1 + c * p.2) := by push_cast; ring
  rw [hcalc, hchar, Complex.ofReal_zero, zero_mul]

private lemma hessianTrace_snd_mul_comp_linear (a : ℝ) {h : ℝ → ℂ} (hh : ContDiff ℝ 2 h)
    (p : ℝ × ℝ) :
    hessianTrace (cauchyMatrix a 0) (fun q ↦ (q.2 : ℂ) * h (q.1 + a * q.2)) p = 0 := by
  have hh_diff : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hdh_diff : Differentiable ℝ (deriv h) := hh.differentiable_deriv_two
  have hof (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hdx (x y : ℝ) : deriv (fun x' : ℝ ↦ (y : ℂ) * h (x' + a * y)) x =
      (y : ℂ) * deriv h (x + a * y) :=
    ((hasDerivAt_comp_add_const hh_diff x (a * y)).const_mul (y : ℂ)).deriv
  have hdy (x y : ℝ) : deriv (fun y' : ℝ ↦ (y' : ℂ) * h (x + a * y')) y =
      h (x + a * y) + (y : ℂ) * (a : ℂ) * deriv h (x + a * y) := by
    exact ((hof y).mul (hasDerivAt_comp_const_add_mul hh_diff x a y)).deriv.trans
      (by simp only [Complex.real_smul]; ring)
  have hxx : deriv (fun x : ℝ ↦ deriv (fun x' : ℝ ↦ (p.2 : ℂ) * h (x' + a * p.2)) x) p.1 =
      (p.2 : ℂ) * deriv (deriv h) (p.1 + a * p.2) := by
    simp_rw [hdx]
    exact ((hasDerivAt_comp_add_const hdh_diff p.1 (a * p.2)).const_mul (p.2 : ℂ)).deriv
  have hxy : deriv (fun y : ℝ ↦ deriv (fun x' : ℝ ↦ (y : ℂ) * h (x' + a * y)) p.1) p.2 =
      deriv h (p.1 + a * p.2) + (p.2 : ℂ) * (a : ℂ) * deriv (deriv h) (p.1 + a * p.2) := by
    simp_rw [hdx]
    exact ((hof p.2).mul (hasDerivAt_comp_const_add_mul hdh_diff p.1 a p.2)).deriv.trans
      (by simp only [Complex.real_smul]; ring)
  have hyy : deriv (fun y : ℝ ↦ deriv (fun y' : ℝ ↦ (y' : ℂ) * h (p.1 + a * y')) y) p.2 =
      2 * (a : ℂ) * deriv h (p.1 + a * p.2) +
        (p.2 : ℂ) * (a : ℂ) ^ 2 * deriv (deriv h) (p.1 + a * p.2) := by
    simp_rw [hdy]
    have h2 := hasDerivAt_comp_const_add_mul hh_diff p.1 a p.2
    have h3 := hasDerivAt_comp_const_add_mul hdh_diff p.1 a p.2
    have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * (a : ℂ)) (a : ℂ) p.2 := by
      simpa using (hof p.2).mul_const (a : ℂ)
    have hsum : HasDerivAt (fun y : ℝ ↦ h (p.1 + a * y) + (y : ℂ) * (a : ℂ) * deriv h (p.1 + a * y))
        (a • deriv h (p.1 + a * p.2) +
          ((a : ℂ) * deriv h (p.1 + a * p.2) +
            (p.2 : ℂ) * (a : ℂ) * (a • deriv (deriv h) (p.1 + a * p.2)))) p.2 :=
      h2.add (hid.mul h3)
    rw [hsum.deriv]; simp only [Complex.real_smul]; ring
  rw [hessianTrace_def, hxx, hxy, hyy]
  simp only [cauchyMatrix_0_0, cauchyMatrix_0_1, cauchyMatrix_1_0, cauchyMatrix_1_1]
  push_cast; ring

/-- **Section 5.3 Cauchy problem (`α > 0`, `f ∈ C²(ℝ)`)**: for `α > 0` and `ContDiff ℝ 2 f`,
the planar extension `nortonSullivanPlanar a α f` is `C²` on `ℝ × ℝ`, solves `Tr(A Hess F) = 0`,
and satisfies the Cauchy data `F(x, 0) = f x` and `∂ᵧ F(x, 0) = i f'(x)`. -/
theorem nortonSullivanPlanar_solves_cauchyProblem_of_pos (a : ℝ) {α : ℝ} (hα : 0 < α)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (nortonSullivanPlanar a α f) ∧
    (∀ p : ℝ × ℝ, hessianTrace (cauchyMatrix a α) (nortonSullivanPlanar a α f) p = 0) ∧
    (∀ p : ℝ × ℝ, ∑ i : Fin 2, ∑ j : Fin 2,
      (cauchyMatrix a α i j : ℂ) *
        fderiv ℝ (fderiv ℝ (nortonSullivanPlanar a α f)) p (coordBasis i) (coordBasis j) = 0) ∧
    (∀ x : ℝ, nortonSullivanPlanar a α f (x, 0) = (f x : ℂ)) ∧
    (∀ x : ℝ, deriv (fun y ↦ nortonSullivanPlanar a α f (x, y)) 0 =
      Complex.I * ((deriv f x : ℝ) : ℂ)) := by
  let g : ℝ → ℂ := fun t ↦ (f t : ℂ)
  have hg : ContDiff ℝ 2 g := Complex.ofRealCLM.contDiff.comp hf
  have hc1 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ g (q.1 + a * q.2)) :=
    hg.comp (contDiff_fst.add (contDiff_const.mul contDiff_snd))
  have hc2 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ g (q.1 + (a - α) * q.2)) :=
    hg.comp (contDiff_fst.add (contDiff_const.mul contDiff_snd))
  let w₁ : ℂ := ((1 - a / α : ℝ) : ℂ) + Complex.I * ((α⁻¹ : ℝ) : ℂ)
  let w₂ : ℂ := ((a / α : ℝ) : ℂ) - Complex.I * ((α⁻¹ : ℝ) : ℂ)
  have hF_eq : nortonSullivanPlanar a α f =
      fun q : ℝ × ℝ ↦ w₁ * g (q.1 + a * q.2) + w₂ * g (q.1 + (a - α) * q.2) := by
    ext q; rw [nortonSullivanPlanar_of_ne_zero a hα.ne']
    simp only [g, w₁, w₂, show q.1 - (α - a) * q.2 = q.1 + (a - α) * q.2 by ring]
    push_cast; ring
  have hF_c2 : ContDiff ℝ 2 (nortonSullivanPlanar a α f) :=
    hF_eq ▸ (contDiff_const.mul hc1).add (contDiff_const.mul hc2)
  have hchar1 : cauchyMatrix a α 0 0 + (cauchyMatrix a α 0 1 + cauchyMatrix a α 1 0) * a +
      cauchyMatrix a α 1 1 * a ^ 2 = 0 := by simp [cauchyMatrix]; ring
  have hchar2 : cauchyMatrix a α 0 0 + (cauchyMatrix a α 0 1 + cauchyMatrix a α 1 0) * (a - α) +
      cauchyMatrix a α 1 1 * (a - α) ^ 2 = 0 := by simp [cauchyMatrix]; ring
  have hpde : ∀ p : ℝ × ℝ,
      hessianTrace (cauchyMatrix a α) (nortonSullivanPlanar a α f) p = 0 := fun p ↦ by
    rw [hF_eq, hessianTrace_add (contDiff_const.mul hc1) (contDiff_const.mul hc2),
      hessianTrace_const_mul w₁ hc1, hessianTrace_const_mul w₂ hc2,
      hessianTrace_comp_linear a hchar1 hg, hessianTrace_comp_linear (a - α) hchar2 hg,
      mul_zero, mul_zero, add_zero]
  refine ⟨hF_c2, hpde,
    fun p ↦ (hessianTrace_eq_sum_fderiv (cauchyMatrix a α) hF_c2 p).symm.trans (hpde p),
    fun x ↦ by rw [nortonSullivanPlanar_of_ne_zero a hα.ne']; simp; ring, fun x ↦ ?_⟩
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf_diff : DifferentiableAt ℝ f x := (hf.differentiable (by norm_num)) x
  have hdg : deriv g x = ((deriv f x : ℝ) : ℂ) := by
    change deriv (Complex.ofRealCLM ∘ f) x = _
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf_diff.hasDerivAt).deriv
  have h1 := (hasDerivAt_comp_const_add_mul hg_diff x a 0).const_mul w₁
  have h2 := (hasDerivAt_comp_const_add_mul hg_diff x (a - α) 0).const_mul w₂
  have hsum : HasDerivAt (fun y : ℝ ↦ w₁ * g (x + a * y) + w₂ * g (x + (a - α) * y))
      (w₁ * (a • deriv g (x + a * 0)) + w₂ * ((a - α) • deriv g (x + (a - α) * 0))) 0 :=
    h1.add h2
  have hF_slice : (fun y : ℝ ↦ nortonSullivanPlanar a α f (x, y)) =
      fun y : ℝ ↦ w₁ * g (x + a * y) + w₂ * g (x + (a - α) * y) :=
    funext fun y ↦ congrFun hF_eq (x, y)
  rw [hF_slice, hsum.deriv]
  simp only [mul_zero, add_zero, hdg, w₁, w₂, Complex.real_smul]
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  push_cast; field_simp [hαc]; ring

/-- **Section 5.3 specialization (`(a, α) = (1, 2)`)**: for `f ∈ C²(ℝ)`, the Norton–Sullivan
planar extension `ℰ_{NS}(f)` solves the linear wave equation `∂ₓₓ F - ∂ᵧᵧ F = 0`. -/
theorem nortonSullivanPlanar_one_two_wave_eq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ) :
    deriv (fun x ↦ deriv (fun x' ↦ nortonSullivanPlanar 1 2 f (x', p.2)) x) p.1 -
      deriv (fun y ↦ deriv (fun y' ↦ nortonSullivanPlanar 1 2 f (p.1, y')) y) p.2 = 0 := by
  have hpde := (nortonSullivanPlanar_solves_cauchyProblem_of_pos 1 zero_lt_two hf).2.1 p
  rw [hessianTrace_def, cauchyMatrix_one_two.1, cauchyMatrix_one_two.2.1,
    cauchyMatrix_one_two.2.2.1, cauchyMatrix_one_two.2.2.2] at hpde
  simpa [sub_eq_add_neg] using hpde

/-- **Repaired Section 5.3 Cauchy problem at `α = 0` (`f ∈ C³(ℝ)`)**: when `α = 0` and
`ContDiff ℝ 3 f`, `nortonSullivanPlanar a 0 f` is `C²` on `ℝ × ℝ`, solves `Tr(A Hess F) = 0`,
and satisfies `F(x, 0) = f x` and `∂ᵧ F(x, 0) = i f'(x)`. -/
theorem nortonSullivanPlanar_solves_cauchyProblem_zero (a : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 2 (nortonSullivanPlanar a 0 f) ∧
    (∀ p : ℝ × ℝ, hessianTrace (cauchyMatrix a 0) (nortonSullivanPlanar a 0 f) p = 0) ∧
    (∀ p : ℝ × ℝ, ∑ i : Fin 2, ∑ j : Fin 2,
      (cauchyMatrix a 0 i j : ℂ) *
        fderiv ℝ (fderiv ℝ (nortonSullivanPlanar a 0 f)) p (coordBasis i) (coordBasis j) = 0) ∧
    (∀ x : ℝ, nortonSullivanPlanar a 0 f (x, 0) = (f x : ℂ)) ∧
    (∀ x : ℝ, deriv (fun y ↦ nortonSullivanPlanar a 0 f (x, y)) 0 =
      Complex.I * ((deriv f x : ℝ) : ℂ)) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hdf2 : ContDiff ℝ 2 (deriv f) := (show ContDiff ℝ (2 + 1) f from hf).deriv'
  let g : ℝ → ℂ := fun t ↦ (f t : ℂ)
  let h : ℝ → ℂ := fun t ↦ ((deriv f t : ℝ) : ℂ)
  have hg : ContDiff ℝ 2 g := Complex.ofRealCLM.contDiff.comp hf2
  have hh : ContDiff ℝ 2 h := Complex.ofRealCLM.contDiff.comp hdf2
  have hc1 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ g (q.1 + a * q.2)) :=
    hg.comp (contDiff_fst.add (contDiff_const.mul contDiff_snd))
  have hc2 : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (q.2 : ℂ) * h (q.1 + a * q.2)) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
      (hh.comp (contDiff_fst.add (contDiff_const.mul contDiff_snd)))
  let w : ℂ := -(a : ℂ) + Complex.I
  have hF_eq : nortonSullivanPlanar a 0 f =
      fun q : ℝ × ℝ ↦ g (q.1 + a * q.2) + w * ((q.2 : ℂ) * h (q.1 + a * q.2)) := by
    ext q; rw [nortonSullivanPlanar_zero]; simp only [g, h, w]; push_cast; ring
  have hF_c2 : ContDiff ℝ 2 (nortonSullivanPlanar a 0 f) := hF_eq ▸ hc1.add (contDiff_const.mul hc2)
  have hchar : cauchyMatrix a 0 0 0 + (cauchyMatrix a 0 0 1 + cauchyMatrix a 0 1 0) * a +
      cauchyMatrix a 0 1 1 * a ^ 2 = 0 := by simp [cauchyMatrix]; ring
  have hpde : ∀ p : ℝ × ℝ,
      hessianTrace (cauchyMatrix a 0) (nortonSullivanPlanar a 0 f) p = 0 := fun p ↦ by
    rw [hF_eq, hessianTrace_add hc1 (contDiff_const.mul hc2),
      hessianTrace_comp_linear a hchar hg, hessianTrace_const_mul w hc2,
      hessianTrace_snd_mul_comp_linear a hh, mul_zero, add_zero]
  refine ⟨hF_c2, hpde,
    fun p ↦ (hessianTrace_eq_sum_fderiv (cauchyMatrix a 0) hF_c2 p).symm.trans (hpde p),
    fun x ↦ by simp, fun x ↦ ?_⟩
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hf_diff : DifferentiableAt ℝ f x := (hf2.differentiable (by norm_num)) x
  have hdg : deriv g x = ((deriv f x : ℝ) : ℂ) := by
    change deriv (Complex.ofRealCLM ∘ f) x = _
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf_diff.hasDerivAt).deriv
  have h1 := hasDerivAt_comp_const_add_mul hg_diff x a 0
  have h2 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * h (x + a * y)) (h x) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hcont : Tendsto (fun t : ℝ ↦ h (x + a * t)) (𝓝 0) (𝓝 (h x)) := by
      have hlin : Continuous (fun t : ℝ ↦ x + a * t) := by fun_prop
      have hca : ContinuousAt (fun t : ℝ ↦ h (x + a * t)) 0 :=
        hh.continuous.continuousAt.comp hlin.continuousAt
      simpa only [mul_zero, add_zero] using hca.tendsto
    refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp only [slope, vsub_eq_sub, sub_zero, Complex.ofReal_zero, zero_mul, Complex.real_smul]
    rw [← mul_assoc]
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    push_cast; rw [inv_mul_cancel₀ htc, one_mul]
  have hsum : HasDerivAt (fun y : ℝ ↦ g (x + a * y) + w * ((y : ℂ) * h (x + a * y)))
      (a • deriv g (x + a * 0) + w * h x) 0 := h1.add (h2.const_mul w)
  have hF_slice : (fun y : ℝ ↦ nortonSullivanPlanar a 0 f (x, y)) =
      fun y : ℝ ↦ g (x + a * y) + w * ((y : ℂ) * h (x + a * y)) :=
    funext fun y ↦ congrFun hF_eq (x, y)
  rw [hF_slice, hsum.deriv]
  simp only [mul_zero, add_zero, hdg, Complex.real_smul]; dsimp [h, w]; ring

private lemma hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t * |t|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 x] fun t ↦ -1 * t ^ 2 := by
      filter_upwards [eventually_lt_nhds hx] with t ht; rw [abs_of_neg ht]; ring
    rw [abs_of_neg hx]
    simpa [mul_neg, neg_mul] using ((hasDerivAt_pow 2 x).const_mul (-1)).congr_of_eventuallyEq hev
  · rw [abs_zero, mul_zero, hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with t ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    simpa only [sub_zero, zero_mul, smul_zero, Real.norm_eq_abs, abs_mul, abs_abs] using
      mul_le_mul_of_nonneg_right ht.le (abs_nonneg t)
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 x] fun t ↦ t ^ 2 := by
      filter_upwards [eventually_gt_nhds hx] with t ht; rw [abs_of_pos ht]; ring
    rw [abs_of_pos hx]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact hd.congr_of_eventuallyEq hev

/-- **Errata witness for Section 5.3 (`α = 0` regularity)**: there exists `f ∈ BL₊(ℝ)` with
`ContDiff ℝ 2 (f : ℝ → ℝ)` such that for every `a : ℝ`, the limiting extension
`nortonSullivanPlanar a 0 f` (which equals `extendUHP (nortonSullivanMap a 0 le_rfl f)` on
`upperHalfPlaneSet`) fails to be `C²` on `upperHalfPlaneSet` (and at `(-a, 1)`). -/
theorem counterexample_cauchyProblem_zero_c2_not_c2 :
    ∃ f : BiLipschitzC1, ContDiff ℝ 2 (f : ℝ → ℝ) ∧
      ∀ a : ℝ, ¬ ContDiffAt ℝ 2 (nortonSullivanPlanar a 0 f) (-a, 1) ∧
        ¬ ContDiffOn ℝ 2 (nortonSullivanPlanar a 0 f) {p : ℝ × ℝ | 0 < p.2} ∧
        ¬ ContDiffOn ℝ 2 (extendUHP (nortonSullivanMap a 0 le_rfl f))
          UpperHalfPlane.upperHalfPlaneSet := by
  let k : ℝ → ℝ := fun x ↦ x * (x * |x|)
  have hk_deriv : ∀ x : ℝ, HasDerivAt k (3 * (x * |x|)) x := fun x ↦ by
    have hd : HasDerivAt k (1 * (x * |x|) + x * (2 * |x|)) x :=
      (hasDerivAt_id x).mul (hasDerivAt_mul_abs x)
    exact hd.congr_deriv (by ring)
  have hk_deriv_eq : deriv k = fun x ↦ 3 * (x * |x|) := funext fun x ↦ (hk_deriv x).deriv
  have hk_c2 : ContDiff ℝ 2 k := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hk_deriv x).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    rw [hk_deriv_eq, contDiff_one_iff_deriv]
    refine ⟨fun x ↦ ((hasDerivAt_mul_abs x).const_mul 3).differentiableAt, ?_⟩
    have hdk : deriv (fun x : ℝ ↦ 3 * (x * |x|)) = fun x : ℝ ↦ 6 * |x| := funext fun x ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 3 * (t * |t|)) (6 * |x|) x :=
        ((hasDerivAt_mul_abs x).const_mul 3).congr_deriv (by ring)
      exact h1.deriv
    rw [hdk]; fun_prop
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let w : ℝ → ℝ := fun x ↦ k x * b x
  have hw_c2 : ContDiff ℝ 2 w := hk_c2.mul b.contDiff
  have hw_diff : Differentiable ℝ w := hw_c2.differentiable (by norm_num)
  have hdw_cont : Continuous (deriv w) := hw_c2.continuous_deriv (by norm_num)
  obtain ⟨x₀, -, hx₀⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_isMaxOn
    ⟨0, by norm_num⟩ hdw_cont.abs.continuousOn
  let M : ℝ := max |deriv w x₀| 0
  have hM_bound : ∀ x : ℝ, |deriv w x| ≤ M := fun x ↦ by
    by_cases hx : x ∈ Icc (-2 : ℝ) 2
    · exact (hx₀ hx).trans (le_max_left _ _)
    · have hev : w =ᶠ[𝓝 x] 0 := by
        have hnot : x ∉ Metric.closedBall (0 : ℝ) 2 := by simpa [Real.closedBall_eq_Icc] using hx
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with t ht
        change ¬ t ∈ Metric.closedBall (0 : ℝ) 2 at ht
        rw [Metric.mem_closedBall, not_le] at ht
        simp [w, b.zero_of_le_dist ht.le]
      rw [hev.deriv_eq, deriv_zero, Pi.zero_apply, abs_zero]
      exact le_max_right _ _
  let c : ℝ := (2 * (M + 1))⁻¹
  have hc_pos : 0 < c := by have : 0 ≤ M := le_max_right _ _; positivity
  let fFun : ℝ → ℝ := fun x ↦ x + c * w x
  have hf_c2 : ContDiff ℝ 2 fFun := contDiff_id.add (contDiff_const.mul hw_c2)
  have hf_deriv : ∀ x : ℝ, deriv fFun x = 1 + c * deriv w x := fun x ↦
    ((hasDerivAt_id' x).add ((hw_diff x).hasDerivAt.const_mul c) :
      HasDerivAt fFun (1 + c * deriv w x) x).deriv
  have hf_bilip : IsBiLipschitzC1 fFun := by
    refine ⟨hf_c2.of_le one_le_two, 1 / 2, 3 / 2, by norm_num, fun x ↦ ?_⟩
    rw [hf_deriv x]
    have hcw : |c * deriv w x| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hc_pos]
      have : 0 ≤ M := le_max_right _ _
      calc c * |deriv w x| ≤ c * M := mul_le_mul_of_nonneg_left (hM_bound x) hc_pos.le
        _ ≤ c * (M + 1) := by linarith
        _ = 1 / 2 := by dsimp [c]; field_simp
    obtain ⟨hlo, hhi⟩ := abs_le.mp hcw
    constructor <;> linarith
  let f : BiLipschitzC1 := ⟨fFun, hf_bilip⟩
  refine ⟨f, hf_c2, fun a ↦ ?_⟩
  have hnot_at : ¬ ContDiffAt ℝ 2 (nortonSullivanPlanar a 0 f) (-a, 1) := by
    intro hca
    let ψ : ℝ → ℝ := fun x ↦ (nortonSullivanPlanar a 0 f (x, 1)).im
    have hψ_c2 : ContDiffAt ℝ 2 ψ (-a) :=
      Complex.imCLM.contDiff.contDiffAt.comp (-a)
        (hca.comp (-a) (contDiffAt_id.prodMk contDiffAt_const))
    have hψ_d1 : DifferentiableAt ℝ (deriv ψ) (-a) :=
      ((show ContDiffAt ℝ (1 + 1) ψ (-a) from hψ_c2).derivWithin (m := 1) le_rfl).differentiableAt
        one_ne_zero
    have hψ_eq : ∀ x ∈ Ioo (-a - 1) (-a + 1), deriv ψ x = 6 * c * |x + a| := fun x hx ↦ by
      have hnb : ψ =ᶠ[𝓝 x] fun t ↦ 1 + 3 * c * ((t + a) * |t + a|) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        have hmem_ball : t + a ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hbw : w =ᶠ[𝓝 (t + a)] k := by
          filter_upwards [isOpen_Ioo.mem_nhds hmem_ball] with s hs
          have hsb : s ∈ Metric.closedBall (0 : ℝ) 1 := by
            rw [Real.closedBall_eq_Icc, mem_Icc]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
          simp [w, b.one_of_mem_closedBall hsb]
        have hf_pt : deriv fFun (t + a) = 1 + 3 * c * ((t + a) * |t + a|) := by
          rw [hf_deriv, hbw.deriv_eq, hk_deriv_eq]; ring
        simpa [ψ, nortonSullivanPlanar_zero, f] using hf_pt
      have hd : HasDerivAt (fun t : ℝ ↦ 1 + 3 * c * ((t + a) * |t + a|)) (6 * c * |x + a|) x := by
        have hcomp := (hasDerivAt_mul_abs (x + a)).comp x ((hasDerivAt_id' x).add_const a)
        have h1 : HasDerivAt (fun t : ℝ ↦ (t + a) * |t + a|) (2 * |x + a|) x :=
          hcomp.congr_deriv (by ring)
        exact ((h1.const_mul (3 * c)).const_add 1).congr_deriv (by ring)
      rw [hnb.deriv_eq, hd.deriv]
    have hdiff_abs0 : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
      have hev : deriv ψ =ᶠ[𝓝 (-a)] fun x ↦ 6 * c * |x + a| :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) hψ_eq
      have hd_shift : DifferentiableAt ℝ (fun x : ℝ ↦ 6 * c * |x + a|) (-a + 0) := by
        simpa using hψ_d1.congr_of_eventuallyEq hev.symm
      have hd_comp_raw := hd_shift.comp 0 (differentiableAt_id.const_add (-a))
      have hd_comp : DifferentiableAt ℝ (fun y : ℝ ↦ 6 * c * |y|) 0 := by
        have hfun : (fun x : ℝ ↦ 6 * c * |x + a|) ∘ (fun y : ℝ ↦ -a + y) =
            fun y : ℝ ↦ 6 * c * |y| := funext fun y ↦ by simp [Function.comp_apply]
        rwa [hfun] at hd_comp_raw
      have hfinal := hd_comp.const_mul (6 * c)⁻¹
      have hfun2 : (fun y : ℝ ↦ (6 * c)⁻¹ * (6 * c * |y|)) = abs :=
        funext fun y ↦ by rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      rwa [hfun2] at hfinal
    exact not_differentiableAt_abs_zero hdiff_abs0
  refine ⟨hnot_at, fun hon ↦ ?_, fun hon ↦ ?_⟩
  · exact hnot_at (hon.contDiffAt ((isOpen_lt continuous_const continuous_snd).mem_nhds
      (by simp : (-a, (1 : ℝ)) ∈ {p : ℝ × ℝ | 0 < p.2})))
  · let z₀ : ℂ := (-a : ℂ) + Complex.I
    have hcat : ContDiffAt ℝ 2 (extendUHP (nortonSullivanMap a 0 le_rfl f)) z₀ :=
      hon.contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simp [z₀]))
    have hcat' : ContDiffAt ℝ 2 (extendUHP (nortonSullivanMap a 0 le_rfl f))
        (((-a : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) := by
      simpa [z₀] using hcat
    have hmap : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
    have hcomp : ContDiffAt ℝ 2
        (fun p : ℝ × ℝ ↦ extendUHP (nortonSullivanMap a 0 le_rfl f)
          ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (-a, 1) := by
      change ContDiffAt ℝ 2
        ((extendUHP (nortonSullivanMap a 0 le_rfl f)) ∘
          fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) (-a, 1)
      exact hcat'.comp (-a, 1) hmap.contDiffAt
    have hev : (fun p : ℝ × ℝ ↦ extendUHP (nortonSullivanMap a 0 le_rfl f)
          ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) =ᶠ[𝓝 (-a, (1 : ℝ))]
        nortonSullivanPlanar a 0 f := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (by simp : (-a, (1 : ℝ)) ∈ {p : ℝ × ℝ | 0 < p.2})] with p hp
      rw [← coe_uhpPt p.1 p.2 hp, extendUHP_coe,
        nortonSullivanPlanar_eq_nortonSullivanMap a 0 le_rfl]
    exact hnot_at (hcomp.congr_of_eventuallyEq hev.symm)

end CauchyProblem

/-! ### 4. Source Discrepancy Counterexamples for Section 4 (Steps 3 and 5) -/

section Section4Counterexamples

/-- **Errata witness for Section 4 Step 5 (matrix row argument)**:
for the genuine admissible extension `E := nortonSullivanMap 1 0 le_rfl`, the distinct two-point
parameters `u = 0 ≠ 1 = v` and weights `(z₁, z₂, z₃, z₄) = (0, 1, 0, 1 + i)` satisfy the exact
first-order representation (with zero remainder), the linear equations `z₁ + z₂ = 1` and
`z₁ u + z₂ v + i z₃ + i z₄ = i`, and the variational identity for all `φ, ψ ∈ 𝓓(⊤, ℝ)`.
Nevertheless, `z₄ = 1 + i ≠ 0`, the true second matrix row vanishes identically (`η(v) = 0` for
all `ψ`), and the alternative second row `(-1, 1, 0, 0)` disagrees with `-η(v)`. -/
theorem counterexample_step5_matrix_row_zero :
    let u : ℝ := 0
    let v : ℝ := 1
    let a₁ : ℝ := 0; let b₁ : ℝ := 0
    let a₂ : ℝ := 1; let b₂ : ℝ := 0
    let a₃ : ℝ := 0; let b₃ : ℝ := 0
    let a₄ : ℝ := 1; let b₄ : ℝ := 1
    let z₁ : ℂ := (a₁ : ℂ) + Complex.I * (b₁ : ℂ)
    let z₂ : ℂ := (a₂ : ℂ) + Complex.I * (b₂ : ℂ)
    let z₃ : ℂ := (a₃ : ℂ) + Complex.I * (b₃ : ℂ)
    let z₄ : ℂ := (a₄ : ℂ) + Complex.I * (b₄ : ℂ)
    IsAdmissibleExtension (nortonSullivanMap 1 0 le_rfl) ∧
    u ≠ v ∧
    (∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : C1VanishingMap.derivNorm φ < 1 / 2) (z : ℍ),
      (nortonSullivanMap 1 0 le_rfl
        ⟨fun x ↦ x + φ x, isBiLipschitzC1_id_add_testFunction hφ⟩ z : ℂ) - (z : ℂ) =
        z₁ * (φ (z.re + u * z.im) : ℂ) + z₂ * (φ (z.re + v * z.im) : ℂ) +
        Complex.I * z₃ * (z.im : ℂ) * ((deriv (φ : ℝ → ℝ) (z.re + u * z.im) : ℝ) : ℂ) +
        Complex.I * z₄ * (z.im : ℂ) * ((deriv (φ : ℝ → ℝ) (z.re + v * z.im) : ℝ) : ℂ)) ∧
    z₁ + z₂ = 1 ∧
    z₁ * (u : ℂ) + z₂ * (v : ℂ) + Complex.I * z₃ + Complex.I * z₄ = Complex.I ∧
    (∀ (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)),
      let A : ℝ := ψ 1 - deriv ψ 1
      let B : ℝ := deriv ψ 1
      let η : ℝ → ℝ := fun t ↦ ψ t - A - B * t
      ((deriv (φ : ℝ → ℝ) u : ℝ) : ℂ) * (z₁ * (η u : ℂ) + Complex.I * z₃ * ((deriv η u : ℝ) : ℂ)) +
      ((deriv (φ : ℝ → ℝ) v : ℝ) : ℂ) * (z₂ * (η v : ℂ) + Complex.I * z₄ * ((deriv η v : ℝ) : ℂ)) +
      Complex.I * z₃ * ((deriv (deriv (φ : ℝ → ℝ)) u : ℝ) : ℂ) * (η u : ℂ) +
      Complex.I * z₄ * ((deriv (deriv (φ : ℝ → ℝ)) v : ℝ) : ℂ) * (η v : ℂ) = 0) ∧
    (∀ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
      let A : ℝ := ψ 1 - deriv ψ 1
      let B : ℝ := deriv ψ 1
      ψ v - A - B * v = 0) ∧
    (a₁ + b₁ * v = 0 ∧ a₂ + b₂ * v - 1 = 0 ∧ -b₃ + a₃ * v = 0 ∧ -b₄ + a₄ * v = 0) ∧
    (a₁ + b₁ * v - 1 = -1 ∧ a₂ + b₂ * v = 1 ∧ -b₃ + a₃ * v = 0 ∧ -b₄ + a₄ * v = 0) ∧
    (∃ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
      (a₁ + b₁ * v - 1) * ψ u + (a₂ + b₂ * v) * ψ v +
        (-b₃ + a₃ * v) * deriv ψ u + (-b₄ + a₄ * v) * deriv ψ v ≠
        -(ψ v - (ψ 1 - deriv ψ 1) - deriv ψ 1 * v)) ∧
    z₄ ≠ 0 := by
  intro u v a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ z₁ z₂ z₃ z₄
  refine ⟨isAdmissibleExtension_nortonSullivanMap 1 0 le_rfl, zero_ne_one, ?_, ?_, ?_, ?_,
    fun ψ ↦ by dsimp [v]; ring,
    by dsimp [v, a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄]; norm_num,
    by dsimp [v, a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄]; norm_num, ?_, ?_⟩
  · intro φ hφ z
    have hf_deriv (t : ℝ) : deriv (fun x : ℝ ↦ x + φ x) t = 1 + deriv φ t := by
      have hd : DifferentiableAt ℝ (φ : ℝ → ℝ) t := (φ.contDiff.differentiable (by simp)) t
      exact ((hasDerivAt_id' t).add hd.hasDerivAt :
        HasDerivAt (fun x : ℝ ↦ x + φ x) (1 + deriv φ t) t).deriv
    rw [nortonSullivanMap_apply_zero]
    have hre_im : (z : ℂ) = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
      simpa [mul_comm Complex.I] using (Complex.re_add_im (z : ℂ)).symm
    conv_lhs => rhs; rw [hre_im]
    simp only [BiLipschitzC1.coe_mk, hf_deriv, one_mul, u, v, z₁, z₂, z₃, z₄, a₁, b₁, a₂, b₂,
      a₃, b₃, a₄, b₄, zero_mul, add_zero]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  · simp [z₁, z₂, a₁, b₁, a₂, b₂]
  · simp [z₁, z₂, z₃, z₄, u, v, a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄]
    ring_nf; rw [Complex.I_sq]; ring
  · intro φ ψ A B η
    have hη_v : η v = 0 := by dsimp [η, A, B, v]; ring
    have hdη_v : deriv η v = 0 := by
      have hψ_diff : DifferentiableAt ℝ (ψ : ℝ → ℝ) v := (ψ.contDiff.differentiable (by simp)) v
      have hlin : HasDerivAt (fun t : ℝ ↦ B * t) B v := by
        simpa using (hasDerivAt_id v).const_mul B
      have h1 := (hψ_diff.hasDerivAt.sub_const A).sub hlin
      change deriv (fun t : ℝ ↦ ψ t - A - B * t) v = 0
      exact h1.deriv.trans (by simp [B, v])
    simp [z₁, z₃, a₁, b₁, a₃, b₃, hη_v, hdη_v]
  · let bump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨bump, bump.contDiff, bump.hasCompactSupport, by simp⟩
    have hψ0 : ψ u = 1 := bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    have hψ1 : ψ v = 0 := bump.zero_of_le_dist (by norm_num [v, bump])
    refine ⟨ψ, ?_⟩
    rw [show -(ψ v - (ψ 1 - deriv ψ 1) - deriv ψ 1 * v) = 0 by dsimp [v]; ring]
    simp only [u, v, a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄, hψ0, hψ1]; norm_num
  · intro hz4; have him := congrArg Complex.im hz4; simp [z₄, a₄, b₄] at him

/-- **Errata witness for Section 4 Step 3 (`C¹` density claim)**:
the admissible extension `E := nortonSullivanMap 0 1 zero_le_one` has Gateaux derivative at `id`
at `z₀ = i` given by `Λ(φ) = φ(0) + i (φ(0) - φ(-1))`. The explicit regular complex Borel
measures `ν = (1+i)δ₀ - i δ₋₁ + i δ₂ - i δ₃` and `μ = 1_{[2, 3]} dt` represent `Λ` on all of
`C¹₀(ℝ)` (and match `E(id + φ)(i) - i` for all small `φ ∈ 𝓓(⊤, ℝ)`), yet `μ` admits no
decomposition `z₃ δ_u + z₄ δ_v + κ' dt` with `κ ∈ C¹(ℝ)` (even locally on `(1, 4)`). -/
theorem counterexample_step3_non_c1_representation :
    let ν : ComplexMeasure ℝ :=
      VectorMeasure.dirac (0 : ℝ) (1 + Complex.I) + VectorMeasure.dirac (-1 : ℝ) (-Complex.I) +
        VectorMeasure.dirac (2 : ℝ) Complex.I + VectorMeasure.dirac (3 : ℝ) (-Complex.I)
    let μ : ComplexMeasure ℝ := (volume.restrict (Set.Icc (2 : ℝ) 3)).withDensityᵥ (fun _ ↦ (1 : ℂ))
    IsAdmissibleExtension (nortonSullivanMap 0 1 zero_le_one) ∧
    ν.variation.Regular ∧
    μ.variation.Regular ∧
    (∀ φ : C1VanishingMap,
      ν.toC0DualCLM φ.toC0 + Complex.I * μ.toC0DualCLM φ.derivC0 =
        (φ 0 : ℂ) + Complex.I * ((φ 0 - φ (-1) : ℝ) : ℂ)) ∧
    (∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : C1VanishingMap.derivNorm φ < 1 / 2),
      (nortonSullivanMap 0 1 zero_le_one
        ⟨fun x ↦ x + φ x, isBiLipschitzC1_id_add_testFunction hφ⟩ UpperHalfPlane.I : ℂ) -
        Complex.I =
        ν.toC0DualCLM (C1VanishingMap.ofTestFunction φ).toC0 +
          Complex.I * μ.toC0DualCLM (C1VanishingMap.ofTestFunction φ).derivC0) ∧
    (¬ ∃ (u v : ℝ) (z₃ z₄ : ℂ) (κ : ℝ → ℂ), ContDiff ℝ 1 κ ∧
      μ = VectorMeasure.dirac u z₃ + VectorMeasure.dirac v z₄ +
        volume.withDensityᵥ (deriv κ)) ∧
    (¬ ∃ (u v : ℝ) (z₃ z₄ : ℂ) (κ : ℝ → ℂ), ContDiff ℝ 1 κ ∧
      ∀ s : Set ℝ, MeasurableSet s → s ⊆ Set.Ioo 1 4 →
        μ s = (VectorMeasure.dirac u z₃ + VectorMeasure.dirac v z₄) s + ∫ t in s, deriv κ t) := by
  intro ν μ
  let ρ : Measure ℝ := volume.restrict (Set.Icc (2 : ℝ) 3)
  have hρ_fin : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hrep_c1 : ∀ φ : C1VanishingMap,
      ν.toC0DualCLM φ.toC0 + Complex.I * μ.toC0DualCLM φ.derivC0 =
        (φ 0 : ℂ) + Complex.I * ((φ 0 - φ (-1) : ℝ) : ℂ) := fun φ ↦ by
    have hdirac (x : ℝ) (c : ℂ) (f : C₀(ℝ, ℝ)) :
        ComplexMeasure.toC0DualCLM (VectorMeasure.dirac x c) f = (f x : ℂ) * c := by
      rw [ComplexMeasure.toC0DualCLM_apply]
      change ∫ᵛ y, (Complex.ofReal ∘ ⇑f) y
        ∂[ContinuousLinearMap.mul ℝ ℂ; VectorMeasure.dirac x c] = _
      rw [VectorMeasure.integral_dirac'
        (Complex.continuous_ofReal.comp (map_continuous f)).stronglyMeasurable]
      simp
    have hν_eval : ν.toC0DualCLM φ.toC0 =
        (φ 0 : ℂ) * (1 + Complex.I) + (φ (-1) : ℂ) * (-Complex.I) +
        (φ 2 : ℂ) * Complex.I + (φ 3 : ℂ) * (-Complex.I) := by
      change ComplexMeasure.toC0DualCLM
          (VectorMeasure.dirac (0 : ℝ) (1 + Complex.I) + VectorMeasure.dirac (-1 : ℝ) (-Complex.I) +
            VectorMeasure.dirac (2 : ℝ) Complex.I + VectorMeasure.dirac (3 : ℝ) (-Complex.I))
          φ.toC0 = _
      simp only [map_add, add_apply, hdirac, C1VanishingMap.toC0_apply]
    have hμ_eval : μ.toC0DualCLM φ.derivC0 = ((φ 3 - φ 2 : ℝ) : ℂ) := by
      rw [ComplexMeasure.toC0DualCLM_apply]
      change ∫ᵛ x, ((φ.derivC0 x : ℝ) : ℂ)
        ∂[ContinuousLinearMap.mul ℝ ℂ; ρ.withDensityᵥ (fun _ ↦ (1 : ℂ))] = _
      rw [VectorMeasure.integral_mul_withDensityᵥ_one,
        show ∫ x, ((φ.derivC0 x : ℝ) : ℂ) ∂ρ = ((∫ x, φ.derivC0 x ∂ρ : ℝ) : ℂ) from integral_ofReal]
      congr 1
      change ∫ x in Set.Icc (2 : ℝ) 3, deriv φ x = φ 3 - φ 2
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 3)]
      exact intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ (φ.hasDerivAt x).differentiableAt)
        (φ.continuous_deriv.intervalIntegrable 2 3)
    rw [hν_eval, hμ_eval]; push_cast; ring
  have hrep_test : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : C1VanishingMap.derivNorm φ < 1 / 2),
      (nortonSullivanMap 0 1 zero_le_one
        ⟨fun x ↦ x + φ x, isBiLipschitzC1_id_add_testFunction hφ⟩ UpperHalfPlane.I : ℂ) -
        Complex.I =
        ν.toC0DualCLM (C1VanishingMap.ofTestFunction φ).toC0 +
          Complex.I * μ.toC0DualCLM (C1VanishingMap.ofTestFunction φ).derivC0 := fun φ hφ ↦ by
    rw [hrep_c1 (C1VanishingMap.ofTestFunction φ)]
    simp only [C1VanishingMap.ofTestFunction_apply]
    rw [nortonSullivanMap_zero_one, coe_nortonSullivanBase]
    simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, BiLipschitzC1.coe_mk, zero_add, zero_sub]
    push_cast; ring
  have hnot_local : ¬ ∃ (u v : ℝ) (z₃ z₄ : ℂ) (κ : ℝ → ℂ), ContDiff ℝ 1 κ ∧
      ∀ s : Set ℝ, MeasurableSet s → s ⊆ Set.Ioo 1 4 →
        μ s = (VectorMeasure.dirac u z₃ + VectorMeasure.dirac v z₄) s + ∫ t in s, deriv κ t := by
    rintro ⟨u, v, z₃, z₄, κ, hκ, hlocal⟩
    let d₁ : ℝ := if u = 2 then 1 else |u - 2| / 2
    let d₂ : ℝ := if v = 2 then 1 else |v - 2| / 2
    let δ₀ : ℝ := min 1 (min d₁ d₂)
    have hd₁_pos : 0 < d₁ := by
      by_cases hu : u = 2
      · simp [d₁, hu]
      · simp [d₁, hu, abs_pos.mpr (sub_ne_zero.mpr hu)]
    have hd₂_pos : 0 < d₂ := by
      by_cases hv : v = 2
      · simp [d₂, hv]
      · simp [d₂, hv, abs_pos.mpr (sub_ne_zero.mpr hv)]
    have hδ₀_pos : 0 < δ₀ := lt_min one_pos (lt_min hd₁_pos hd₂_pos)
    have hu_out : ∀ {δ : ℝ}, 0 < δ → δ < δ₀ → u ∉ Ioo (2 - δ) 2 ∧ u ∉ Ioo 2 (2 + δ) := by
      intro δ _ hδ₀
      by_cases hu : u = 2
      · subst hu; exact ⟨fun h ↦ by linarith [h.2], fun h ↦ by linarith [h.1]⟩
      · have hhalf : δ < |u - 2| / 2 :=
          hδ₀.trans_le ((min_le_right _ _).trans (min_le_left _ _)) |>.trans_eq (by simp [d₁, hu])
        exact ⟨fun h ↦ by rw [abs_of_neg (by linarith [h.2])] at hhalf; linarith [h.1],
          fun h ↦ by rw [abs_of_pos (by linarith [h.1])] at hhalf; linarith [h.2]⟩
    have hv_out : ∀ {δ : ℝ}, 0 < δ → δ < δ₀ → v ∉ Ioo (2 - δ) 2 ∧ v ∉ Ioo 2 (2 + δ) := by
      intro δ _ hδ₀
      by_cases hv : v = 2
      · subst hv; exact ⟨fun h ↦ by linarith [h.2], fun h ↦ by linarith [h.1]⟩
      · have hhalf : δ < |v - 2| / 2 :=
          hδ₀.trans_le ((min_le_right _ _).trans (min_le_right _ _)) |>.trans_eq (by simp [d₂, hv])
        exact ⟨fun h ↦ by rw [abs_of_neg (by linarith [h.2])] at hhalf; linarith [h.1],
          fun h ↦ by rw [abs_of_pos (by linarith [h.1])] at hhalf; linarith [h.2]⟩
    have hκ_diff : Differentiable ℝ κ := hκ.differentiable one_ne_zero
    have hκ_dcont : Continuous (deriv κ) := hκ.continuous_deriv le_rfl
    have hslope_left : ∀ δ ∈ Ioo 0 δ₀, slope κ 2 (2 - δ) = 0 := fun δ hδ ↦ by
      have hδ_le1 : δ ≤ 1 := hδ.2.le.trans (min_le_left _ _)
      have hμ0 : μ (Ioo (2 - δ) 2) = 0 := by
        change ρ.withDensityᵥ (fun _ ↦ (1 : ℂ)) (Ioo (2 - δ) 2) = 0
        rw [withDensityᵥ_one_apply measurableSet_Ioo]
        have hempty : Ioo (2 - δ) 2 ∩ Icc 2 3 = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun t ht ↦ by linarith [ht.1.2, ht.2.1]
        have hρ0 : ρ (Ioo (2 - δ) 2) = 0 := by
          rw [Measure.restrict_apply measurableSet_Ioo, hempty, measure_empty]
        simp [measureReal_def, hρ0]
      have hdirac0 : (VectorMeasure.dirac u z₃ + VectorMeasure.dirac v z₄) (Ioo (2 - δ) 2) = 0 := by
        rw [add_apply, VectorMeasure.dirac_apply_of_notMem (hu_out hδ.1 hδ.2).1,
          VectorMeasure.dirac_apply_of_notMem (hv_out hδ.1 hδ.2).1, add_zero]
      have hint0 : ∫ t in Ioo (2 - δ) 2, deriv κ t = 0 := by
        have hl := hlocal (Ioo (2 - δ) 2) measurableSet_Ioo
          (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        rw [hμ0, hdirac0, zero_add] at hl; exact hl.symm
      have hftc : ∫ t in Ioo (2 - δ) 2, deriv κ t = κ 2 - κ (2 - δ) := by
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [hδ.1] : 2 - δ ≤ 2)]
        exact intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hκ_diff t)
          (hκ_dcont.intervalIntegrable (2 - δ) 2)
      rw [hftc] at hint0
      have hκ_eq : κ (2 - δ) = κ 2 := (sub_eq_zero.mp hint0).symm
      simp [slope, vsub_eq_sub, hκ_eq]
    have hslope_right : ∀ δ ∈ Ioo 0 δ₀, slope κ 2 (2 + δ) = 1 := fun δ hδ ↦ by
      have hδ_le1 : δ ≤ 1 := hδ.2.le.trans (min_le_left _ _)
      have hsub23 : Ioo 2 (2 + δ) ⊆ Icc 2 3 := fun t ht ↦ ⟨ht.1.le, by linarith [ht.2]⟩
      have hμ_val : μ (Ioo 2 (2 + δ)) = (δ : ℂ) := by
        change ρ.withDensityᵥ (fun _ ↦ (1 : ℂ)) (Ioo 2 (2 + δ)) = (δ : ℂ)
        rw [withDensityᵥ_one_apply measurableSet_Ioo]
        have hρ_val : ρ (Ioo 2 (2 + δ)) = ENNReal.ofReal δ := by
          rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub23, Real.volume_Ioo]
          congr 1; ring
        simp [measureReal_def, hρ_val, ENNReal.toReal_ofReal hδ.1.le]
      have hdirac0 : (VectorMeasure.dirac u z₃ + VectorMeasure.dirac v z₄) (Ioo 2 (2 + δ)) = 0 := by
        rw [add_apply, VectorMeasure.dirac_apply_of_notMem (hu_out hδ.1 hδ.2).2,
          VectorMeasure.dirac_apply_of_notMem (hv_out hδ.1 hδ.2).2, add_zero]
      have hint_val : ∫ t in Ioo 2 (2 + δ), deriv κ t = (δ : ℂ) := by
        have hl := hlocal (Ioo 2 (2 + δ)) measurableSet_Ioo
          (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        rw [hμ_val, hdirac0, zero_add] at hl; exact hl.symm
      have hftc : ∫ t in Ioo 2 (2 + δ), deriv κ t = κ (2 + δ) - κ 2 := by
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [hδ.1] : 2 ≤ 2 + δ)]
        exact intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hκ_diff t)
          (hκ_dcont.intervalIntegrable 2 (2 + δ))
      rw [hftc] at hint_val
      rw [slope, vsub_eq_sub, hint_val, show (2 + δ) - 2 = δ by ring, Complex.real_smul]
      push_cast; field_simp [hδ.1.ne']
    have htend_slope := hasDerivAt_iff_tendsto_slope.mp (hκ_diff 2).hasDerivAt
    have h0_eq : deriv κ 2 = 0 := by
      refine tendsto_nhds_unique (htend_slope.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩))
        (tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with δ hδ; exact (hslope_left δ hδ).symm))
      · simpa using
          (tendsto_const_nhds (x := (2 : ℝ))).sub (continuousWithinAt_id (s := Ioi 0) (x := 0))
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        simp [mem_compl_iff, mem_singleton_iff, ne_of_gt hδ]
    have h1_eq : deriv κ 2 = 1 := by
      refine tendsto_nhds_unique (htend_slope.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩))
        (tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with δ hδ; exact (hslope_right δ hδ).symm))
      · simpa using
          (tendsto_const_nhds (x := (2 : ℝ))).add (continuousWithinAt_id (s := Ioi 0) (x := 0))
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        simp [mem_compl_iff, mem_singleton_iff, ne_of_gt hδ]
    exact zero_ne_one (h0_eq.symm.trans h1_eq)
  have hnot_global : ¬ ∃ (u v : ℝ) (z₃ z₄ : ℂ) (κ : ℝ → ℂ), ContDiff ℝ 1 κ ∧
      μ = VectorMeasure.dirac u z₃ + VectorMeasure.dirac v z₄ +
        volume.withDensityᵥ (deriv κ) := by
    rintro ⟨u, v, z₃, z₄, κ, hκ, heq⟩
    by_cases hInt : Integrable (deriv κ) volume
    · refine hnot_local ⟨u, v, z₃, z₄, κ, hκ, fun s hs _ ↦ ?_⟩
      rw [heq, add_apply, MeasureTheory.withDensityᵥ_apply hInt hs]
    · have hdens0 : volume.withDensityᵥ (deriv κ) = 0 := by simp [Measure.withDensityᵥ, hInt]
      rw [hdens0, add_zero] at heq
      have hdisj : ∃ a b : ℝ, 2 ≤ a ∧ a < b ∧ b ≤ 3 ∧ u ∉ Ioo a b ∧ v ∉ Ioo a b := by
        by_cases h1 : u ∉ Ioo (2 : ℝ) 2.3 ∧ v ∉ Ioo (2 : ℝ) 2.3
        · exact ⟨2, 2.3, by norm_num, by norm_num, by norm_num, h1.1, h1.2⟩
        · by_cases h2 : u ∉ Ioo (2.3 : ℝ) 2.6 ∧ v ∉ Ioo (2.3 : ℝ) 2.6
          · exact ⟨2.3, 2.6, by norm_num, by norm_num, by norm_num, h2.1, h2.2⟩
          · refine ⟨2.6, 3, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
            · intro hu3
              rw [not_and_or, not_not, not_not] at h1 h2
              rcases h1 with hu1 | hv1 <;> rcases h2 with hu2 | hv2
              · linarith [hu1.2, hu3.1]
              · linarith [hu1.2, hu3.1]
              · linarith [hu2.2, hu3.1]
              · linarith [hv1.2, hv2.1]
            · intro hv3
              rw [not_and_or, not_not, not_not] at h1 h2
              rcases h1 with hu1 | hv1 <;> rcases h2 with hu2 | hv2
              · linarith [hu1.2, hu2.1]
              · linarith [hv2.2, hv3.1]
              · linarith [hv1.2, hv3.1]
              · linarith [hv1.2, hv3.1]
      obtain ⟨a, b, ha2, hab, hb3, hu_out, hv_out⟩ := hdisj
      have hsub23 : Ioo a b ⊆ Icc 2 3 := fun t ht ↦ ⟨ha2.trans ht.1.le, ht.2.le.trans hb3⟩
      have hμ_ab : μ (Ioo a b) = ((b - a : ℝ) : ℂ) := by
        change ρ.withDensityᵥ (fun _ ↦ (1 : ℂ)) (Ioo a b) = ((b - a : ℝ) : ℂ)
        rw [withDensityᵥ_one_apply measurableSet_Ioo]
        have hρ_ab : ρ (Ioo a b) = ENNReal.ofReal (b - a) := by
          rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub23, Real.volume_Ioo]
        simp [measureReal_def, hρ_ab, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
      have heq_ab := congrArg (fun ν : ComplexMeasure ℝ ↦ ν (Ioo a b)) heq
      rw [hμ_ab, show (VectorMeasure.dirac u z₃ + VectorMeasure.dirac v z₄) (Ioo a b) = 0 by
        rw [add_apply, VectorMeasure.dirac_apply_of_notMem hu_out,
          VectorMeasure.dirac_apply_of_notMem hv_out, add_zero]] at heq_ab
      exact (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab.ne')) heq_ab
  exact ⟨isAdmissibleExtension_nortonSullivanMap 0 1 zero_le_one,
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν.variation,
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ.variation,
    hrep_c1, hrep_test, hnot_global, hnot_local⟩

end Section4Counterexamples

end Papers.arxiv_2409_19805
