module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls through renormalization",
   arXiv:2410.24109 (v2), https://arxiv.org/abs/2410.24109v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24109.Lagrangian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex $\phi^4$ and Complex Sine-Gordon Euler-Lagrange Equivalences

First-variation formulas and Euler-Lagrange PDE equivalences on 1+1-dimensional rectangles for the
universal renormalization-group $Q$-ball ($\phi^4$) Lagrangian and the complex sine-Gordon
($\mathbb{C}$sG) Lagrangian in `arXiv:2410.24109v2`.

## Main declarations

* `hasDerivAt_rectAction_rgLagrangian`, `isStationaryRect_rgLagrangian_iff`: first variation and
  Euler-Lagrange equivalence for the complex $\phi^4$ action `rectAction rgLagrangian`.
* `hasDerivAt_rectAction_csgLagrangian`, `isStationaryRect_csgLagrangian_iff`: first variation and
  Euler-Lagrange equivalence for the complex sine-Gordon action `rectAction csgLagrangian` on
  sub-unit-amplitude fields `‖ψ‖ < 1`.

## Source correspondence

* `RG_oscillon_short_v8.tex` Sections III and IV (lines 316-320,
  353-360): complex $\phi^4$ Lagrangian (Eq. (16)), complex sine-Gordon equation (Eq. (19)), and
  complex sine-Gordon Lagrangian (Eq. (20)).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_24109

open Complex Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval

section Helpers

private lemma continuousOn_conj_mul_re {U : Set (ℝ × ℝ)} {F η : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F U) (hη : Continuous η) :
    ContinuousOn (fun q ↦ (starRingEnd ℂ (F q) * η q).re) U :=
  Complex.continuous_re.comp_continuousOn
    ((Complex.continuous_conj.comp_continuousOn hF).mul hη.continuousOn)

private lemma continuousOn_kleinGordonOp {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ψ : ℝ × ℝ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ U) : ContinuousOn (kleinGordonOp ψ) U := by
  have h1 := continuousOn_partialFst hU (contDiffOn_partialFst_one hU hψ)
  have h2 := continuousOn_partialSnd hU (contDiffOn_partialSnd_one hU hψ)
  have heq : EqOn (kleinGordonOp ψ)
      (fun q ↦ partialFst (partialFst ψ) q - partialSnd (partialSnd ψ) q + ψ q) U :=
    fun q _ ↦ by rw [kleinGordonOp_def, waveOp_def]
  exact ((h1.fun_sub h2).fun_add hψ.continuousOn).congr heq

private lemma continuousOn_rgResidual {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ψ : ℝ × ℝ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ U) : ContinuousOn (rgResidual ψ) U := by
  have hnorm : ContinuousOn (fun q ↦ 2 * ψ q * ((‖ψ q‖ ^ 2 : ℝ) : ℂ)) U :=
    (continuousOn_const.mul hψ.continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn (hψ.norm_sq ℝ).continuousOn)
  have hres : EqOn (rgResidual ψ)
      (fun q ↦ kleinGordonOp ψ q - 2 * ψ q * ((‖ψ q‖ ^ 2 : ℝ) : ℂ)) U :=
    fun q _ ↦ rgResidual_def ψ q
  exact ((continuousOn_kleinGordonOp hU hψ).fun_sub hnorm).congr hres

private lemma continuousOn_csgResidual {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ψ : ℝ × ℝ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ U) (hbound : ∀ p ∈ U, ‖ψ p‖ < 1) :
    ContinuousOn (csgResidual ψ) U := by
  have hmgs : ContinuousOn (minkowskiGradSq ψ) U := by
    have heq : EqOn (minkowskiGradSq ψ)
        (fun q ↦ partialFst ψ q ^ 2 - partialSnd ψ q ^ 2) U :=
      fun q _ ↦ minkowskiGradSq_def ψ q
    exact (((contDiffOn_partialFst_one hU hψ).continuousOn.pow 2).fun_sub
      ((contDiffOn_partialSnd_one hU hψ).continuousOn.pow 2)).congr heq
  have hden : ContinuousOn (fun q ↦ (1 : ℂ) - ((‖ψ q‖ ^ 2 : ℝ) : ℂ)) U :=
    continuousOn_const.sub
      (Complex.continuous_ofReal.comp_continuousOn (hψ.norm_sq ℝ).continuousOn)
  have hden_ne : ∀ q ∈ U, (1 : ℂ) - ((‖ψ q‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    intro q hq
    have hpos : 0 < 1 - ‖ψ q‖ ^ 2 := one_sub_norm_sq_pos (hbound q hq)
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hnum : ContinuousOn (fun q ↦ starRingEnd ℂ (ψ q) * minkowskiGradSq ψ q) U :=
    (Complex.continuous_conj.comp_continuousOn hψ.continuousOn).mul hmgs
  have hterm1 : ContinuousOn (fun q ↦ ψ q * ((‖ψ q‖ ^ 2 : ℝ) : ℂ)) U :=
    hψ.continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn (hψ.norm_sq ℝ).continuousOn)
  have hres : EqOn (csgResidual ψ)
      (fun q ↦ kleinGordonOp ψ q - ψ q * ((‖ψ q‖ ^ 2 : ℝ) : ℂ) +
        starRingEnd ℂ (ψ q) * minkowskiGradSq ψ q / (1 - ((‖ψ q‖ ^ 2 : ℝ) : ℂ))) U :=
    fun q _ ↦ csgResidual_def ψ q
  exact (((continuousOn_kleinGordonOp hU hψ).fun_sub hterm1).fun_add
    (hnum.div hden hden_ne)).congr hres

private lemma forall_residual_eq_zero_of_weighted_integral_zero
    {t₁ t₂ x₁ x₂ : ℝ} (ht : t₁ < t₂) (hx : x₁ < x₂)
    {W₀ : Set (ℝ × ℝ)} (hW₀ : IsOpen W₀) (hW₀sub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ W₀)
    {weight : ℝ × ℝ → ℝ} (hw_cont : ContinuousOn weight W₀) (hw_pos : ∀ p ∈ W₀, 0 < weight p)
    {resid : ℝ × ℝ → ℂ} (hres_cont : ContinuousOn resid W₀)
    (hzero : ∀ η : ℝ × ℝ → ℂ, ContDiff ℝ 2 η →
      tsupport η ⊆ Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂ →
      (∫ t in t₁..t₂, ∫ x in x₁..x₂,
        weight (t, x) * (starRingEnd ℂ (resid (t, x)) * η (t, x)).re) = 0) :
    ∀ p ∈ Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂, resid p = 0 := by
  intro p₀ hp₀
  by_contra hne
  let v : ℂ := resid p₀
  let f : ℝ × ℝ → ℝ := fun p ↦ weight p * (starRingEnd ℂ (resid p) * v).re
  have hf_cont : ContinuousOn f W₀ :=
    hw_cont.mul (continuousOn_conj_mul_re hres_cont continuous_const)
  have hf_pos : 0 < f p₀ := by
    have hp₀W₀ : p₀ ∈ W₀ :=
      hW₀sub ⟨Set.Ioo_subset_Icc_self hp₀.1, Set.Ioo_subset_Icc_self hp₀.2⟩
    have hsq : (starRingEnd ℂ v * v).re = ‖v‖ ^ 2 := by
      rw [mul_comm, ← Complex.inner, real_inner_self_eq_norm_sq]
    dsimp only [f, v]
    rw [hsq]
    exact mul_pos (hw_pos p₀ hp₀W₀) (sq_pos_of_pos (norm_pos_iff.mpr hne))
  let R : Set (ℝ × ℝ) := Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂
  have hR_open : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  have hR_sub : R ⊆ W₀ :=
    (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self).trans hW₀sub
  let W : Set (ℝ × ℝ) := R ∩ f ⁻¹' Set.Ioi 0
  have hW_open : IsOpen W := (hf_cont.mono hR_sub).isOpen_inter_preimage hR_open isOpen_Ioi
  obtain ⟨χ, hχ_cd, hχ_nn, hχ_one, hχ_supp⟩ := exists_rect_bump hW_open ⟨hp₀, hf_pos⟩
  let η : ℝ × ℝ → ℂ := fun p ↦ (χ p : ℂ) * v
  have hη_cd : ContDiff ℝ 2 η :=
    (Complex.ofRealCLM.contDiff.comp (hχ_cd.of_le (by simp))).mul contDiff_const
  have hη_supp : tsupport η ⊆ Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂ := by
    have hsup : support η ⊆ support χ := fun q hq hz ↦ hq (by simp [η, hz])
    exact (closure_mono hsup).trans (hχ_supp.trans Set.inter_subset_left)
  have hint0 := hzero η hη_cd hη_supp
  have hpt : ∀ q : ℝ × ℝ, weight q * (starRingEnd ℂ (resid q) * η q).re = χ q * f q := by
    intro q
    dsimp only [η, f]
    rw [← mul_assoc (starRingEnd ℂ (resid q)) ((χ q : ℝ) : ℂ) v,
      mul_comm (starRingEnd ℂ (resid q)) ((χ q : ℝ) : ℂ), mul_assoc, Complex.re_ofReal_mul]
    ring
  simp_rw [hpt] at hint0
  let g : ℝ × ℝ → ℝ := fun q ↦ χ q * f q
  have hg_cont : ContinuousOn g W₀ := hχ_cd.continuous.continuousOn.mul hf_cont
  have hg_nn : ∀ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂, 0 ≤ g q := by
    intro q _
    by_cases hq : q ∈ W
    · exact mul_nonneg (hχ_nn q) hq.2.le
    · have hzero_χ : χ q = 0 := Function.notMem_support.mp fun hs ↦
        hq (hχ_supp (subset_tsupport χ hs))
      simp [g, hzero_χ]
  have hg_pos : 0 < g p₀ := by dsimp only [g]; rw [hχ_one, one_mul]; exact hf_pos
  have hpos_int := doubleIntegral_pos_of_continuousOn ht hx hW₀ hW₀sub hg_cont hg_nn hp₀ hg_pos
  linarith

end Helpers

/-! ### 1. Complex $\phi^4$ (RG) Euler-Lagrange Equivalence -/

section RGEulerLagrange

/-- Exact first-variation formula for `rectAction rgLagrangian t₁ t₂ x₁ x₂` against `C²`
variations `η` compactly supported in `(t₁, t₂) × (x₁, x₂)`. -/
theorem hasDerivAt_rectAction_rgLagrangian {t₁ t₂ x₁ x₂ : ℝ}
    (ht : t₁ < t₂) (hx : x₁ < x₂)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ U)
    {ψ η : ℝ × ℝ → ℂ} (hψ : ContDiffOn ℝ 2 ψ U) (hη : ContDiff ℝ 2 η)
    (htsupp : tsupport η ⊆ Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂) :
    HasDerivAt
      (fun s : ℝ ↦ rectAction rgLagrangian t₁ t₂ x₁ x₂ (fun q ↦ ψ q + (s : ℂ) * η q))
      (-2 * ∫ t in t₁..t₂, ∫ x in x₁..x₂,
        (starRingEnd ℂ (rgResidual ψ (t, x)) * η (t, x)).re) 0 := by
  let G : ℝ → ℝ × ℝ → ℝ := fun s q ↦
    (‖partialFst ψ q + (s : ℂ) * partialFst η q‖ ^ 2 -
      ‖partialSnd ψ q + (s : ℂ) * partialSnd η q‖ ^ 2) -
      ‖ψ q + (s : ℂ) * η q‖ ^ 2 + (‖ψ q + (s : ℂ) * η q‖ ^ 2) ^ 2
  let G' : ℝ × ℝ → ℝ := fun q ↦
    2 * (starRingEnd ℂ (partialFst ψ q) * partialFst η q).re -
      2 * (starRingEnd ℂ (partialSnd ψ q) * partialSnd η q).re -
      2 * (starRingEnd ℂ (ψ q) * η q).re +
      4 * ‖ψ q‖ ^ 2 * (starRingEnd ℂ (ψ q) * η q).re
  have hG_eq : ∀ s : ℝ,
      rectAction rgLagrangian t₁ t₂ x₁ x₂ (fun q ↦ ψ q + (s : ℂ) * η q) =
        ∫ t in t₁..t₂, ∫ x in x₁..x₂, G s (t, x) := by
    intro s
    rw [rectAction_apply]
    refine intervalIntegral.integral_congr fun t ht' ↦ ?_
    rw [Set.uIcc_of_le ht.le] at ht'
    refine intervalIntegral.integral_congr fun x hx' ↦ ?_
    rw [Set.uIcc_of_le hx.le] at hx'
    have htx : (t, x) ∈ U := hsub ⟨ht', hx'⟩
    rw [rgLagrangian_apply, minkowskiNormGradSq_def,
      partialFst_add_const_mul hU hψ hη s htx, partialSnd_add_const_mul hU hψ hη s htx]
    dsimp only [G]
    ring
  have h_ofReal : ContDiff ℝ 1 (fun s : ℝ ↦ (s : ℂ)) := Complex.ofRealCLM.contDiff
  have hψ1 : ContDiffOn ℝ 1 ψ U := hψ.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  let S₀ : Set (ℝ × (ℝ × ℝ)) := Set.Ioo (-1 : ℝ) 1 ×ˢ U
  have h1 : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ ψ p.2 + (p.1 : ℂ) * η p.2) S₀ :=
    (hψ1.comp (contDiffOn_snd (s := S₀)) fun _ hp ↦ hp.2).add
      ((h_ofReal.comp contDiff_fst).contDiffOn.mul (hη1.comp contDiff_snd).contDiffOn)
  have h2 : ContDiffOn ℝ 1
      (fun p : ℝ × (ℝ × ℝ) ↦ partialFst ψ p.2 + (p.1 : ℂ) * partialFst η p.2) S₀ :=
    ((contDiffOn_partialFst_one hU hψ).comp (contDiffOn_snd (s := S₀)) fun _ hp ↦ hp.2).add
      ((h_ofReal.comp contDiff_fst).contDiffOn.mul
        ((contDiff_partialFst_one hη).comp contDiff_snd).contDiffOn)
  have h3 : ContDiffOn ℝ 1
      (fun p : ℝ × (ℝ × ℝ) ↦ partialSnd ψ p.2 + (p.1 : ℂ) * partialSnd η p.2) S₀ :=
    ((contDiffOn_partialSnd_one hU hψ).comp (contDiffOn_snd (s := S₀)) fun _ hp ↦ hp.2).add
      ((h_ofReal.comp contDiff_fst).contDiffOn.mul
        ((contDiff_partialSnd_one hη).comp contDiff_snd).contDiffOn)
  have hG_cd : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ G p.1 p.2) S₀ :=
    (((h2.norm_sq ℝ).sub (h3.norm_sq ℝ)).sub (h1.norm_sq ℝ)).add ((h1.norm_sq ℝ).pow 2)
  have hG_deriv : ∀ t ∈ Set.Icc t₁ t₂, ∀ x ∈ Set.Icc x₁ x₂,
      HasDerivAt (fun s ↦ G s (t, x)) (G' (t, x)) 0 := by
    intro t ht' x hx'
    have d_ft := hasDerivAt_normSq_linear (partialFst ψ (t, x)) (partialFst η (t, x)) 0
    have d_fx := hasDerivAt_normSq_linear (partialSnd ψ (t, x)) (partialSnd η (t, x)) 0
    have d_0 := hasDerivAt_normSq_linear (ψ (t, x)) (η (t, x)) 0
    have d_pow : HasDerivAt (fun s : ℝ ↦ (‖ψ (t, x) + (s : ℂ) * η (t, x)‖ ^ 2) ^ 2)
        (4 * ‖ψ (t, x)‖ ^ 2 * (starRingEnd ℂ (ψ (t, x)) * η (t, x)).re) 0 := by
      convert d_0.fun_pow 2 using 1
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      ring
    convert ((d_ft.fun_sub d_fx).fun_sub d_0).fun_add d_pow using 1
    dsimp only [G']
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
  have hderiv_G := hasDerivAt_rectAction_of_contDiffOn one_pos hU hsub ht.le hx.le hG_cd hG_deriv
  have h_ibp_t := ibp_partialFst_re ht.le hx.le hU hsub
    (contDiffOn_partialFst_one hU hψ) hη1 htsupp
  have h_ibp_x := ibp_partialSnd_re ht.le hx.le hU hsub
    (contDiffOn_partialSnd_one hU hψ) hη1 htsupp
  let T1 : ℝ × ℝ → ℝ := fun q ↦ 2 * (starRingEnd ℂ (partialFst ψ q) * partialFst η q).re
  let T2 : ℝ × ℝ → ℝ := fun q ↦ 2 * (starRingEnd ℂ (partialSnd ψ q) * partialSnd η q).re
  let T3 : ℝ × ℝ → ℝ := fun q ↦ 2 * (starRingEnd ℂ (ψ q) * η q).re
  let T4 : ℝ × ℝ → ℝ := fun q ↦ 4 * ‖ψ q‖ ^ 2 * (starRingEnd ℂ (ψ q) * η q).re
  have hS1 : ContinuousOn (fun q ↦ (starRingEnd ℂ (partialFst (partialFst ψ) q) * η q).re) U :=
    continuousOn_conj_mul_re
      (continuousOn_partialFst hU (contDiffOn_partialFst_one hU hψ)) hη.continuous
  have hS2 : ContinuousOn (fun q ↦ (starRingEnd ℂ (partialSnd (partialSnd ψ) q) * η q).re) U :=
    continuousOn_conj_mul_re
      (continuousOn_partialSnd hU (contDiffOn_partialSnd_one hU hψ)) hη.continuous
  have hS3 : ContinuousOn (fun q ↦ (starRingEnd ℂ (ψ q) * η q).re) U :=
    continuousOn_conj_mul_re hψ.continuousOn hη.continuous
  have hS4 : ContinuousOn
      (fun q ↦ (starRingEnd ℂ (2 * ψ q * ((‖ψ q‖ ^ 2 : ℝ) : ℂ)) * η q).re) U :=
    continuousOn_conj_mul_re ((continuousOn_const.mul hψ.continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn (hψ.norm_sq ℝ).continuousOn)) hη.continuous
  have hT1 : ContinuousOn T1 U := continuousOn_const.mul
    (continuousOn_conj_mul_re (contDiffOn_partialFst_one hU hψ).continuousOn
      (contDiff_partialFst_one hη).continuous)
  have hT2 : ContinuousOn T2 U := continuousOn_const.mul
    (continuousOn_conj_mul_re (contDiffOn_partialSnd_one hU hψ).continuousOn
      (contDiff_partialSnd_one hη).continuous)
  have hT3 : ContinuousOn T3 U := continuousOn_const.mul hS3
  have hT4 : ContinuousOn T4 U :=
    (continuousOn_const.mul (hψ.norm_sq ℝ).continuousOn).mul hS3
  have hG'_split :
      (∫ t in t₁..t₂, ∫ x in x₁..x₂, G' (t, x)) =
        -2 * ∫ t in t₁..t₂, ∫ x in x₁..x₂,
          (starRingEnd ℂ (rgResidual ψ (t, x)) * η (t, x)).re := by
    have hsp : (∫ t in t₁..t₂, ∫ x in x₁..x₂, G' (t, x)) =
        ((∫ t in t₁..t₂, ∫ x in x₁..x₂, T1 (t, x)) -
          (∫ t in t₁..t₂, ∫ x in x₁..x₂, T2 (t, x)) -
          (∫ t in t₁..t₂, ∫ x in x₁..x₂, T3 (t, x))) +
          (∫ t in t₁..t₂, ∫ x in x₁..x₂, T4 (t, x)) := by
      rw [doubleIntegral_add ht.le hx.le hU hsub ((hT1.fun_sub hT2).fun_sub hT3) hT4,
        doubleIntegral_sub ht.le hx.le hU hsub (hT1.fun_sub hT2) hT3,
        doubleIntegral_sub ht.le hx.le hU hsub hT1 hT2]
    have hT1_eq : (∫ t in t₁..t₂, ∫ x in x₁..x₂, T1 (t, x)) =
        -2 * ∫ t in t₁..t₂, ∫ x in x₁..x₂,
          (starRingEnd ℂ (partialFst (partialFst ψ) (t, x)) * η (t, x)).re := by
      dsimp only [T1]
      rw [doubleIntegral_const_mul 2
        (fun q ↦ (starRingEnd ℂ (partialFst ψ q) * partialFst η q).re), h_ibp_t]
      ring
    have hT2_eq : (∫ t in t₁..t₂, ∫ x in x₁..x₂, T2 (t, x)) =
        -2 * ∫ t in t₁..t₂, ∫ x in x₁..x₂,
          (starRingEnd ℂ (partialSnd (partialSnd ψ) (t, x)) * η (t, x)).re := by
      dsimp only [T2]
      rw [doubleIntegral_const_mul 2
        (fun q ↦ (starRingEnd ℂ (partialSnd ψ q) * partialSnd η q).re), h_ibp_x]
      ring
    have hT3_eq : (∫ t in t₁..t₂, ∫ x in x₁..x₂, T3 (t, x)) =
        2 * ∫ t in t₁..t₂, ∫ x in x₁..x₂, (starRingEnd ℂ (ψ (t, x)) * η (t, x)).re :=
      doubleIntegral_const_mul 2 (fun q ↦ (starRingEnd ℂ (ψ q) * η q).re)
    have hT4_eq : (∫ t in t₁..t₂, ∫ x in x₁..x₂, T4 (t, x)) =
        2 * ∫ t in t₁..t₂, ∫ x in x₁..x₂,
          (starRingEnd ℂ (2 * ψ (t, x) * ((‖ψ (t, x)‖ ^ 2 : ℝ) : ℂ)) * η (t, x)).re := by
      have hpt : ∀ q : ℝ × ℝ,
          T4 q = 2 * (starRingEnd ℂ (2 * ψ q * ((‖ψ q‖ ^ 2 : ℝ) : ℂ)) * η q).re := by
        intro q
        dsimp only [T4]
        have hconj : starRingEnd ℂ (2 * ψ q * ((‖ψ q‖ ^ 2 : ℝ) : ℂ)) =
            ((2 * ‖ψ q‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (ψ q) := by
          simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_ofNat,
            map_ofNat]
          ring
        rw [hconj, mul_assoc ((2 * ‖ψ q‖ ^ 2 : ℝ) : ℂ), Complex.re_ofReal_mul]
        ring
      simp_rw [hpt, intervalIntegral.integral_const_mul]
    have hres_pt : ∀ q : ℝ × ℝ,
        (starRingEnd ℂ (rgResidual ψ q) * η q).re =
          ((starRingEnd ℂ (partialFst (partialFst ψ) q) * η q).re -
            (starRingEnd ℂ (partialSnd (partialSnd ψ) q) * η q).re +
            (starRingEnd ℂ (ψ q) * η q).re) -
            (starRingEnd ℂ (2 * ψ q * ((‖ψ q‖ ^ 2 : ℝ) : ℂ)) * η q).re := by
      intro q
      rw [rgResidual_def, kleinGordonOp_def, waveOp_def]
      simp only [map_sub, map_add, sub_mul, add_mul, Complex.sub_re, Complex.add_re]
    have hres_int : (∫ t in t₁..t₂, ∫ x in x₁..x₂,
          (starRingEnd ℂ (rgResidual ψ (t, x)) * η (t, x)).re) =
        ((∫ t in t₁..t₂, ∫ x in x₁..x₂,
            (starRingEnd ℂ (partialFst (partialFst ψ) (t, x)) * η (t, x)).re) -
          (∫ t in t₁..t₂, ∫ x in x₁..x₂,
            (starRingEnd ℂ (partialSnd (partialSnd ψ) (t, x)) * η (t, x)).re) +
          (∫ t in t₁..t₂, ∫ x in x₁..x₂, (starRingEnd ℂ (ψ (t, x)) * η (t, x)).re)) -
          (∫ t in t₁..t₂, ∫ x in x₁..x₂,
            (starRingEnd ℂ (2 * ψ (t, x) * ((‖ψ (t, x)‖ ^ 2 : ℝ) : ℂ)) * η (t, x)).re) := by
      simp_rw [hres_pt]
      rw [doubleIntegral_sub ht.le hx.le hU hsub ((hS1.fun_sub hS2).fun_add hS3) hS4,
        doubleIntegral_add ht.le hx.le hU hsub (hS1.fun_sub hS2) hS3,
        doubleIntegral_sub ht.le hx.le hU hsub hS1 hS2]
    rw [hsp, hT1_eq, hT2_eq, hT3_eq, hT4_eq, hres_int]
    ring
  rw [hG'_split] at hderiv_G
  exact (funext hG_eq) ▸ hderiv_G

/-- **Euler-Lagrange equivalence for the complex $\phi^4$ Lagrangian**: a `C²` complex field `ψ`
on an open neighborhood `U` of `[t₁, t₂] × [x₁, x₂]` is stationary for `rectAction rgLagrangian`
if and only if `rgResidual ψ p = 0` everywhere on `(t₁, t₂) × (x₁, x₂)`. -/
theorem isStationaryRect_rgLagrangian_iff {t₁ t₂ x₁ x₂ : ℝ}
    (ht : t₁ < t₂) (hx : x₁ < x₂)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ U)
    {ψ : ℝ × ℝ → ℂ} (hψ : ContDiffOn ℝ 2 ψ U) :
    IsStationaryRect rgLagrangian t₁ t₂ x₁ x₂ ψ ↔
      ∀ p ∈ Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂, rgResidual ψ p = 0 := by
  constructor
  · intro hstat
    refine forall_residual_eq_zero_of_weighted_integral_zero ht hx hU hsub
      (weight := fun _ ↦ (1 : ℝ)) continuousOn_const (fun _ _ ↦ zero_lt_one)
      (continuousOn_rgResidual hU hψ) fun η hη htsupp ↦ ?_
    have h0 := (isStationaryRect_iff _ _ _ _ _ ψ).mp hstat η hη htsupp
    have h1 := hasDerivAt_rectAction_rgLagrangian ht hx hU hsub hψ hη htsupp
    have heq : (-2 * ∫ t in t₁..t₂, ∫ x in x₁..x₂,
        (starRingEnd ℂ (rgResidual ψ (t, x)) * η (t, x)).re) = 0 := h1.unique h0
    simp only [one_mul]
    linarith
  · intro hpde
    rw [isStationaryRect_iff]
    intro η hη htsupp
    have h1 := hasDerivAt_rectAction_rgLagrangian ht hx hU hsub hψ hη htsupp
    have hzero : ∀ q : ℝ × ℝ, (starRingEnd ℂ (rgResidual ψ q) * η q).re = 0 := by
      intro q
      by_cases hq : q ∈ Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂
      · rw [hpde q hq, map_zero, zero_mul, Complex.zero_re]
      · rw [eta_eq_zero_of_notMem_Ioo htsupp hq, mul_zero, Complex.zero_re]
    simp_rw [hzero, intervalIntegral.integral_zero, mul_zero] at h1
    exact h1

end RGEulerLagrange

/-! ### 2. Complex Sine-Gordon Euler-Lagrange Equivalence -/

section CsGEulerLagrange

private lemma hasDerivAt_inv_one_sub_normSq {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ψ : ℝ × ℝ → ℂ}
    (hψ : ContDiffOn ℝ 2 ψ U) (hbound : ∀ p ∈ U, ‖ψ p‖ < 1) {q : ℝ × ℝ} (hq : q ∈ U) :
    HasDerivAt (fun t ↦ (1 - ‖ψ (t, q.2)‖ ^ 2)⁻¹)
      (2 * (starRingEnd ℂ (ψ q) * partialFst ψ q).re / (1 - ‖ψ q‖ ^ 2) ^ 2) q.1 ∧
    HasDerivAt (fun x ↦ (1 - ‖ψ (q.1, x)‖ ^ 2)⁻¹)
      (2 * (starRingEnd ℂ (ψ q) * partialSnd ψ q).re / (1 - ‖ψ q‖ ^ 2) ^ 2) q.2 := by
  have hne : 1 - ‖ψ q‖ ^ 2 ≠ 0 := (one_sub_norm_sq_pos (hbound q hq)).ne'
  refine ⟨?_, ?_⟩
  · have dψ : HasDerivAt (fun t ↦ ψ (t, q.2)) (partialFst ψ q) q.1 :=
      (hψ.differentiableAt_fst hU (by norm_num) hq).hasDerivAt
    have dden : HasDerivAt (fun t ↦ 1 - ‖ψ (t, q.2)‖ ^ 2)
        (-(2 * (starRingEnd ℂ (ψ q) * partialFst ψ q).re)) q.1 := by
      simpa [Complex.inner, mul_comm] using (hasDerivAt_const q.1 (1 : ℝ)).fun_sub dψ.norm_sq
    convert dden.inv hne using 1
    ring
  · have dψ : HasDerivAt (fun x ↦ ψ (q.1, x)) (partialSnd ψ q) q.2 :=
      (hψ.differentiableAt_snd hU (by norm_num) hq).hasDerivAt
    have dden : HasDerivAt (fun x ↦ 1 - ‖ψ (q.1, x)‖ ^ 2)
        (-(2 * (starRingEnd ℂ (ψ q) * partialSnd ψ q).re)) q.2 := by
      simpa [Complex.inner, mul_comm] using (hasDerivAt_const q.2 (1 : ℝ)).fun_sub dψ.norm_sq
    convert dden.inv hne using 1
    ring

private lemma ofReal_two_mul_re_conj_mul (a b : ℂ) :
    ((2 * (starRingEnd ℂ a * b).re : ℝ) : ℂ) = starRingEnd ℂ a * b + a * starRingEnd ℂ b := by
  rw [← Complex.add_conj (starRingEnd ℂ a * b)]
  simp [map_mul]

private lemma csg_ibp_combinatorial_id (ψ0 dψt dψx d2ψt d2ψx : ℂ)
    (D K : ℝ) (hD_def : ((D : ℝ) : ℂ) = 1 - ψ0 * starRingEnd ℂ ψ0)
    (hK_def : ((K : ℝ) : ℂ) = dψt * starRingEnd ℂ dψt - dψx * starRingEnd ℂ dψx)
    (hD_ne : D ≠ 0) :
    starRingEnd ℂ
        ((((2 * (starRingEnd ℂ ψ0 * dψt).re / D ^ 2 : ℝ) : ℂ) * dψt +
            ((D⁻¹ : ℝ) : ℂ) * d2ψt) -
          (((2 * (starRingEnd ℂ ψ0 * dψx).re / D ^ 2 : ℝ) : ℂ) * dψx +
            ((D⁻¹ : ℝ) : ℂ) * d2ψx)) -
        (((K / D ^ 2 - 1 : ℝ) : ℂ) * starRingEnd ℂ ψ0) =
      ((D⁻¹ : ℝ) : ℂ) *
        starRingEnd ℂ
          (d2ψt - d2ψx + ψ0 - ψ0 * (ψ0 * starRingEnd ℂ ψ0) +
            starRingEnd ℂ ψ0 * (dψt ^ 2 - dψx ^ 2) / (1 - ψ0 * starRingEnd ℂ ψ0)) := by
  have hDc : ((D : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_ne
  have hD_inv : ((D⁻¹ : ℝ) : ℂ) = ((D : ℝ) : ℂ)⁻¹ := Complex.ofReal_inv D
  have hD_conj : ((D : ℝ) : ℂ) = 1 - starRingEnd ℂ ψ0 * ψ0 := by rw [hD_def]; ring
  have h1 :
      ((2 * (starRingEnd ℂ ψ0 * dψt).re / D ^ 2 : ℝ) : ℂ) =
        (starRingEnd ℂ ψ0 * dψt + ψ0 * starRingEnd ℂ dψt) / ((D : ℝ) : ℂ) ^ 2 := by
    rw [Complex.ofReal_div, Complex.ofReal_pow, ofReal_two_mul_re_conj_mul]
  have h2 :
      ((2 * (starRingEnd ℂ ψ0 * dψx).re / D ^ 2 : ℝ) : ℂ) =
        (starRingEnd ℂ ψ0 * dψx + ψ0 * starRingEnd ℂ dψx) / ((D : ℝ) : ℂ) ^ 2 := by
    rw [Complex.ofReal_div, Complex.ofReal_pow, ofReal_two_mul_re_conj_mul]
  have h3 :
      ((K / D ^ 2 - 1 : ℝ) : ℂ) = ((K : ℝ) : ℂ) / ((D : ℝ) : ℂ) ^ 2 - 1 := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one]
  rw [h1, h2, h3, hD_inv]
  simp only [map_sub, map_add, map_mul, map_div₀, map_pow, map_one,
    Complex.conj_ofReal, Complex.conj_inv, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [← hD_conj, hK_def]
  field_simp [hDc]
  rw [hD_def]
  ring

/-- Exact first-variation formula for `rectAction csgLagrangian t₁ t₂ x₁ x₂` against `C²`
variations `η` compactly supported in `(t₁, t₂) × (x₁, x₂)`, assuming `‖ψ‖ < 1` on `[t₁, t₂] ×
[x₁, x₂]`. -/
theorem hasDerivAt_rectAction_csgLagrangian {t₁ t₂ x₁ x₂ : ℝ}
    (ht : t₁ < t₂) (hx : x₁ < x₂)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ U)
    {ψ η : ℝ × ℝ → ℂ} (hψ : ContDiffOn ℝ 2 ψ U)
    (hbound : ∀ p ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂, ‖ψ p‖ < 1)
    (hη : ContDiff ℝ 2 η)
    (htsupp : tsupport η ⊆ Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂) :
    HasDerivAt
      (fun s : ℝ ↦ rectAction csgLagrangian t₁ t₂ x₁ x₂ (fun q ↦ ψ q + (s : ℂ) * η q))
      (-2 * ∫ t in t₁..t₂, ∫ x in x₁..x₂,
        (1 - ‖ψ (t, x)‖ ^ 2)⁻¹ * (starRingEnd ℂ (csgResidual ψ (t, x)) * η (t, x)).re) 0 := by
  let W : Set (ℝ × ℝ) := U ∩ ψ ⁻¹' Metric.ball 0 1
  have hW : IsOpen W := hψ.continuousOn.isOpen_inter_preimage hU Metric.isOpen_ball
  have hWsub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ W :=
    fun p hp ↦ ⟨hsub hp, by simpa using hbound p hp⟩
  have hψW : ContDiffOn ℝ 2 ψ W := hψ.mono Set.inter_subset_left
  have hWbound : ∀ p ∈ W, ‖ψ p‖ < 1 := fun p hp ↦ by simpa using hp.2
  let Ω : Set (ℝ × (ℝ × ℝ)) :=
    (Set.univ ×ˢ W) ∩ (fun p : ℝ × (ℝ × ℝ) ↦ ψ p.2 + (p.1 : ℂ) * η p.2) ⁻¹' Metric.ball 0 1
  have h_pert_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ ψ p.2 + (p.1 : ℂ) * η p.2)
      (Set.univ ×ˢ W) :=
    (hψW.continuousOn.comp (continuousOn_snd (s := Set.univ ×ˢ W)) fun _ hp ↦ hp.2).fun_add
      ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        (hη.continuous.comp continuous_snd).continuousOn)
  have hΩ : IsOpen Ω := h_pert_cont.isOpen_inter_preimage (isOpen_univ.prod hW) Metric.isOpen_ball
  have hΩsub : {(0 : ℝ)} ×ˢ (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) ⊆ Ω := by
    rintro ⟨s, q⟩ ⟨hs, hq⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    refine ⟨⟨Set.mem_univ _, hWsub hq⟩, ?_⟩
    simpa [Metric.mem_ball, dist_zero_right] using hbound q hq
  obtain ⟨S, V, hS, hV, h0S, hVsub, hSV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_Icc.prod isCompact_Icc) hΩ hΩsub
  obtain ⟨δ, hδ, hball_S⟩ := Metric.isOpen_iff.mp hS 0 (h0S (Set.mem_singleton 0))
  let W₁ : Set (ℝ × ℝ) := W ∩ V
  have hW₁ : IsOpen W₁ := hW.inter hV
  have hW₁sub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ W₁ := fun p hp ↦ ⟨hWsub hp, hVsub hp⟩
  have hψW₁ : ContDiffOn ℝ 2 ψ W₁ := hψW.mono Set.inter_subset_left
  have hW₁bound : ∀ p ∈ W₁, ‖ψ p‖ < 1 := fun p hp ↦ hWbound p hp.1
  have hSV_bound : ∀ s ∈ Set.Ioo (-δ) δ, ∀ q ∈ W₁, ‖ψ q + (s : ℂ) * η q‖ < 1 := by
    intro s hs q hq
    have hsS : s ∈ S := hball_S (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])
    have hmem : (s, q) ∈ Ω := hSV ⟨hsS, hq.2⟩
    simpa [Ω] using hmem.2
  let G : ℝ → ℝ × ℝ → ℝ := fun s q ↦
    (‖partialFst ψ q + (s : ℂ) * partialFst η q‖ ^ 2 -
      ‖partialSnd ψ q + (s : ℂ) * partialSnd η q‖ ^ 2) /
      (1 - ‖ψ q + (s : ℂ) * η q‖ ^ 2) - ‖ψ q + (s : ℂ) * η q‖ ^ 2
  let D : ℝ × ℝ → ℝ := fun q ↦ 1 - ‖ψ q‖ ^ 2
  let K : ℝ × ℝ → ℝ := fun q ↦ minkowskiNormGradSq ψ q
  let G' : ℝ × ℝ → ℝ := fun q ↦
    2 * (starRingEnd ℂ (partialFst ψ q) * partialFst η q).re / D q -
      2 * (starRingEnd ℂ (partialSnd ψ q) * partialSnd η q).re / D q +
      2 * (K q / D q ^ 2 - 1) * (starRingEnd ℂ (ψ q) * η q).re
  have hG_ev :
      (fun s : ℝ ↦ rectAction csgLagrangian t₁ t₂ x₁ x₂ (fun q ↦ ψ q + (s : ℂ) * η q)) =ᶠ[𝓝 0]
        (fun s : ℝ ↦ ∫ t in t₁..t₂, ∫ x in x₁..x₂, G s (t, x)) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with s hs
    rw [rectAction_apply]
    refine intervalIntegral.integral_congr fun t ht' ↦ ?_
    rw [Set.uIcc_of_le ht.le] at ht'
    refine intervalIntegral.integral_congr fun x hx' ↦ ?_
    rw [Set.uIcc_of_le hx.le] at hx'
    have htx : (t, x) ∈ W₁ := hW₁sub ⟨ht', hx'⟩
    have htxU : (t, x) ∈ U := hsub ⟨ht', hx'⟩
    have hlt1 : ‖ψ (t, x) + (s : ℂ) * η (t, x)‖ < 1 := hSV_bound s hs (t, x) htx
    rw [csgLagrangian_eq_div_sub hlt1.ne, minkowskiNormGradSq_def,
      partialFst_add_const_mul hU hψ hη s htxU, partialSnd_add_const_mul hU hψ hη s htxU]
  have h_ofReal : ContDiff ℝ 1 (fun s : ℝ ↦ (s : ℂ)) := Complex.ofRealCLM.contDiff
  have hψW₁1 : ContDiffOn ℝ 1 ψ W₁ := hψW₁.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  let S₁ : Set (ℝ × (ℝ × ℝ)) := Set.Ioo (-δ) δ ×ˢ W₁
  have h1 : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ ψ p.2 + (p.1 : ℂ) * η p.2) S₁ :=
    (hψW₁1.comp (contDiffOn_snd (s := S₁)) fun _ hp ↦ hp.2).add
      ((h_ofReal.comp contDiff_fst).contDiffOn.mul (hη1.comp contDiff_snd).contDiffOn)
  have h2 : ContDiffOn ℝ 1
      (fun p : ℝ × (ℝ × ℝ) ↦ partialFst ψ p.2 + (p.1 : ℂ) * partialFst η p.2) S₁ :=
    ((contDiffOn_partialFst_one hW₁ hψW₁).comp (contDiffOn_snd (s := S₁)) fun _ hp ↦ hp.2).add
      ((h_ofReal.comp contDiff_fst).contDiffOn.mul
        ((contDiff_partialFst_one hη).comp contDiff_snd).contDiffOn)
  have h3 : ContDiffOn ℝ 1
      (fun p : ℝ × (ℝ × ℝ) ↦ partialSnd ψ p.2 + (p.1 : ℂ) * partialSnd η p.2) S₁ :=
    ((contDiffOn_partialSnd_one hW₁ hψW₁).comp (contDiffOn_snd (s := S₁)) fun _ hp ↦ hp.2).add
      ((h_ofReal.comp contDiff_fst).contDiffOn.mul
        ((contDiff_partialSnd_one hη).comp contDiff_snd).contDiffOn)
  have hden_cd : ContDiffOn ℝ 1
      (fun p : ℝ × (ℝ × ℝ) ↦ 1 - ‖ψ p.2 + (p.1 : ℂ) * η p.2‖ ^ 2) S₁ :=
    contDiffOn_const.sub (h1.norm_sq ℝ)
  have hden_ne : ∀ p ∈ S₁, 1 - ‖ψ p.2 + (p.1 : ℂ) * η p.2‖ ^ 2 ≠ 0 :=
    fun p hp ↦ (one_sub_norm_sq_pos (hSV_bound p.1 hp.1 p.2 hp.2)).ne'
  have hG_cd : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ G p.1 p.2) S₁ :=
    (((h2.norm_sq ℝ).sub (h3.norm_sq ℝ)).div hden_cd hden_ne).sub (h1.norm_sq ℝ)
  have hG_deriv : ∀ t ∈ Set.Icc t₁ t₂, ∀ x ∈ Set.Icc x₁ x₂,
      HasDerivAt (fun s ↦ G s (t, x)) (G' (t, x)) 0 := by
    intro t ht' x hx'
    have hq : (t, x) ∈ W₁ := hW₁sub ⟨ht', hx'⟩
    have hD_ne : 1 - ‖ψ (t, x)‖ ^ 2 ≠ 0 := (one_sub_norm_sq_pos (hW₁bound (t, x) hq)).ne'
    have hD0 : 1 - ‖ψ (t, x) + ((0 : ℝ) : ℂ) * η (t, x)‖ ^ 2 ≠ 0 := by simpa using hD_ne
    have d_ft := hasDerivAt_normSq_linear (partialFst ψ (t, x)) (partialFst η (t, x)) 0
    have d_fx := hasDerivAt_normSq_linear (partialSnd ψ (t, x)) (partialSnd η (t, x)) 0
    have d_0 := hasDerivAt_normSq_linear (ψ (t, x)) (η (t, x)) 0
    have d_den : HasDerivAt (fun s : ℝ ↦ 1 - ‖ψ (t, x) + (s : ℂ) * η (t, x)‖ ^ 2)
        (-(2 * (starRingEnd ℂ (ψ (t, x)) * η (t, x)).re)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub d_0
    have hsub_0 := ((d_ft.fun_sub d_fx).div d_den hD0).fun_sub d_0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hsub_0
    refine hsub_0.congr_deriv ?_
    dsimp only [G', D, K]
    rw [minkowskiNormGradSq_def]
    field_simp [hD_ne]
    ring
  have hderiv_G := hasDerivAt_rectAction_of_contDiffOn hδ hW₁ hW₁sub ht.le hx.le hG_cd hG_deriv
  let Ft : ℝ × ℝ → ℂ := fun q ↦ (((D q)⁻¹ : ℝ) : ℂ) * partialFst ψ q
  let Fx : ℝ × ℝ → ℂ := fun q ↦ (((D q)⁻¹ : ℝ) : ℂ) * partialSnd ψ q
  have hD_cdW₁ : ContDiffOn ℝ 1 D W₁ := contDiffOn_const.sub (hψW₁1.norm_sq ℝ)
  have hD_neW₁ : ∀ q ∈ W₁, D q ≠ 0 := fun q hq ↦ (one_sub_norm_sq_pos (hW₁bound q hq)).ne'
  have hD_inv_cd : ContDiffOn ℝ 1 (fun q ↦ (((D q)⁻¹ : ℝ) : ℂ)) W₁ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hD_cdW₁.inv hD_neW₁)
  have hFt_cd : ContDiffOn ℝ 1 Ft W₁ := hD_inv_cd.mul (contDiffOn_partialFst_one hW₁ hψW₁)
  have hFx_cd : ContDiffOn ℝ 1 Fx W₁ := hD_inv_cd.mul (contDiffOn_partialSnd_one hW₁ hψW₁)
  have h_ibp_t := ibp_partialFst_re ht.le hx.le hW₁ hW₁sub hFt_cd hη1 htsupp
  have h_ibp_x := ibp_partialSnd_re ht.le hx.le hW₁ hW₁sub hFx_cd hη1 htsupp
  have hFt_deriv : ∀ q ∈ W₁,
      partialFst Ft q =
        ((2 * (starRingEnd ℂ (ψ q) * partialFst ψ q).re / D q ^ 2 : ℝ) : ℂ) * partialFst ψ q +
          (((D q)⁻¹ : ℝ) : ℂ) * partialFst (partialFst ψ) q := fun q hq ↦
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt q.1
        (hasDerivAt_inv_one_sub_normSq hW₁ hψW₁ hW₁bound hq).1).mul
      ((contDiffOn_partialFst_one hW₁ hψW₁).differentiableAt_fst hW₁ le_rfl
        hq).hasDerivAt).deriv
  have hFx_deriv : ∀ q ∈ W₁,
      partialSnd Fx q =
        ((2 * (starRingEnd ℂ (ψ q) * partialSnd ψ q).re / D q ^ 2 : ℝ) : ℂ) * partialSnd ψ q +
          (((D q)⁻¹ : ℝ) : ℂ) * partialSnd (partialSnd ψ) q := fun q hq ↦
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt q.2
        (hasDerivAt_inv_one_sub_normSq hW₁ hψW₁ hW₁bound hq).2).mul
      ((contDiffOn_partialSnd_one hW₁ hψW₁).differentiableAt_snd hW₁ le_rfl
        hq).hasDerivAt).deriv
  let T1 : ℝ × ℝ → ℝ := fun q ↦ 2 * (starRingEnd ℂ (partialFst ψ q) * partialFst η q).re / D q
  let T2 : ℝ × ℝ → ℝ := fun q ↦ 2 * (starRingEnd ℂ (partialSnd ψ q) * partialSnd η q).re / D q
  let T3 : ℝ × ℝ → ℝ := fun q ↦ 2 * (K q / D q ^ 2 - 1) * (starRingEnd ℂ (ψ q) * η q).re
  have hK_cd : ContinuousOn K W₁ := by
    have heq : EqOn K (fun q ↦ ‖partialFst ψ q‖ ^ 2 - ‖partialSnd ψ q‖ ^ 2) W₁ :=
      fun q _ ↦ minkowskiNormGradSq_def ψ q
    exact (((contDiffOn_partialFst_one hW₁ hψW₁).norm_sq ℝ).continuousOn.fun_sub
      ((contDiffOn_partialSnd_one hW₁ hψW₁).norm_sq ℝ).continuousOn).congr heq
  have hS_c := continuousOn_conj_mul_re hψW₁.continuousOn hη.continuous
  have hW_f : ContinuousOn (fun q ↦ K q / D q ^ 2 - 1) W₁ :=
    (hK_cd.div (hD_cdW₁.continuousOn.pow 2) fun q hq ↦ pow_ne_zero 2 (hD_neW₁ q hq)).sub
      continuousOn_const
  have hT1 : ContinuousOn T1 W₁ := (continuousOn_const.mul
    (continuousOn_conj_mul_re (contDiffOn_partialFst_one hW₁ hψW₁).continuousOn
      (contDiff_partialFst_one hη).continuous)).div hD_cdW₁.continuousOn hD_neW₁
  have hT2 : ContinuousOn T2 W₁ := (continuousOn_const.mul
    (continuousOn_conj_mul_re (contDiffOn_partialSnd_one hW₁ hψW₁).continuousOn
      (contDiff_partialSnd_one hη).continuous)).div hD_cdW₁.continuousOn hD_neW₁
  have hT3 : ContinuousOn T3 W₁ := (continuousOn_const.mul hW_f).mul hS_c
  have hS_t : ContinuousOn (fun q ↦ (starRingEnd ℂ (partialFst Ft q) * η q).re) W₁ :=
    continuousOn_conj_mul_re (continuousOn_partialFst hW₁ hFt_cd) hη.continuous
  have hS_x : ContinuousOn (fun q ↦ (starRingEnd ℂ (partialSnd Fx q) * η q).re) W₁ :=
    continuousOn_conj_mul_re (continuousOn_partialSnd hW₁ hFx_cd) hη.continuous
  have hS_3 : ContinuousOn (fun q ↦ (K q / D q ^ 2 - 1) * (starRingEnd ℂ (ψ q) * η q).re) W₁ :=
    hW_f.mul hS_c
  have hT1_eq : (∫ t in t₁..t₂, ∫ x in x₁..x₂, T1 (t, x)) =
      -2 * ∫ t in t₁..t₂, ∫ x in x₁..x₂, (starRingEnd ℂ (partialFst Ft (t, x)) * η (t, x)).re := by
    have hpt : ∀ q : ℝ × ℝ, T1 q = 2 * (starRingEnd ℂ (Ft q) * partialFst η q).re := by
      intro q; dsimp only [T1, Ft]
      rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul, div_eq_mul_inv]; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]; rw [h_ibp_t]; ring
  have hT2_eq : (∫ t in t₁..t₂, ∫ x in x₁..x₂, T2 (t, x)) =
      -2 * ∫ t in t₁..t₂, ∫ x in x₁..x₂, (starRingEnd ℂ (partialSnd Fx (t, x)) * η (t, x)).re := by
    have hpt : ∀ q : ℝ × ℝ, T2 q = 2 * (starRingEnd ℂ (Fx q) * partialSnd η q).re := by
      intro q; dsimp only [T2, Fx]
      rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul, div_eq_mul_inv]; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]; rw [h_ibp_x]; ring
  have hT3_eq : (∫ t in t₁..t₂, ∫ x in x₁..x₂, T3 (t, x)) =
      2 * ∫ t in t₁..t₂, ∫ x in x₁..x₂,
        (K (t, x) / D (t, x) ^ 2 - 1) * (starRingEnd ℂ (ψ (t, x)) * η (t, x)).re := by
    have hpt : ∀ q : ℝ × ℝ,
        T3 q = 2 * ((K q / D q ^ 2 - 1) * (starRingEnd ℂ (ψ q) * η q).re) :=
      fun q ↦ by dsimp only [T3]; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]
  have hcomb : ∀ q ∈ W₁,
      (starRingEnd ℂ (partialFst Ft q) * η q).re -
          (starRingEnd ℂ (partialSnd Fx q) * η q).re -
          (K q / D q ^ 2 - 1) * (starRingEnd ℂ (ψ q) * η q).re =
        (D q)⁻¹ * (starRingEnd ℂ (csgResidual ψ q) * η q).re := by
    intro q hq
    have hD_def : ((D q : ℝ) : ℂ) = 1 - ψ q * starRingEnd ℂ (ψ q) := by
      dsimp only [D]
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hK_def : ((K q : ℝ) : ℂ) =
        partialFst ψ q * starRingEnd ℂ (partialFst ψ q) -
          partialSnd ψ q * starRingEnd ℂ (partialSnd ψ q) := by
      dsimp only [K]
      rw [minkowskiNormGradSq_def, Complex.ofReal_sub, Complex.mul_conj, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have hid := csg_ibp_combinatorial_id (ψ q) (partialFst ψ q) (partialSnd ψ q)
      (partialFst (partialFst ψ) q) (partialSnd (partialSnd ψ) q) (D q) (K q)
      hD_def hK_def (hD_neW₁ q hq)
    rw [← hFt_deriv q hq, ← hFx_deriv q hq] at hid
    have h_csg_eq :
        csgResidual ψ q =
          partialFst (partialFst ψ) q - partialSnd (partialSnd ψ) q + ψ q -
            ψ q * (ψ q * starRingEnd ℂ (ψ q)) +
            starRingEnd ℂ (ψ q) * (partialFst ψ q ^ 2 - partialSnd ψ q ^ 2) /
              (1 - ψ q * starRingEnd ℂ (ψ q)) := by
      rw [csgResidual_def, kleinGordonOp_def, waveOp_def, minkowskiGradSq_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← h_csg_eq] at hid
    have hre := congrArg (fun z : ℂ ↦ (z * η q).re) hid
    simp only [map_sub, sub_mul, Complex.sub_re, mul_assoc, Complex.re_ofReal_mul] at hre
    linarith
  have hG'_split :
      (∫ t in t₁..t₂, ∫ x in x₁..x₂, G' (t, x)) =
        -2 * ∫ t in t₁..t₂, ∫ x in x₁..x₂,
          (1 - ‖ψ (t, x)‖ ^ 2)⁻¹ * (starRingEnd ℂ (csgResidual ψ (t, x)) * η (t, x)).re := by
    have hsp : (∫ t in t₁..t₂, ∫ x in x₁..x₂, G' (t, x)) =
        (∫ t in t₁..t₂, ∫ x in x₁..x₂, T1 (t, x)) -
          (∫ t in t₁..t₂, ∫ x in x₁..x₂, T2 (t, x)) +
          (∫ t in t₁..t₂, ∫ x in x₁..x₂, T3 (t, x)) := by
      rw [doubleIntegral_add ht.le hx.le hW₁ hW₁sub (hT1.fun_sub hT2) hT3,
        doubleIntegral_sub ht.le hx.le hW₁ hW₁sub hT1 hT2]
    have h_rhs_split :
        (∫ t in t₁..t₂, ∫ x in x₁..x₂,
            (D (t, x))⁻¹ * (starRingEnd ℂ (csgResidual ψ (t, x)) * η (t, x)).re) =
          (∫ t in t₁..t₂, ∫ x in x₁..x₂, (starRingEnd ℂ (partialFst Ft (t, x)) * η (t, x)).re) -
            (∫ t in t₁..t₂, ∫ x in x₁..x₂,
              (starRingEnd ℂ (partialSnd Fx (t, x)) * η (t, x)).re) -
            (∫ t in t₁..t₂, ∫ x in x₁..x₂,
              (K (t, x) / D (t, x) ^ 2 - 1) * (starRingEnd ℂ (ψ (t, x)) * η (t, x)).re) := by
      have hcongr : ∀ t ∈ [[t₁, t₂]],
          (∫ x in x₁..x₂, (D (t, x))⁻¹ * (starRingEnd ℂ (csgResidual ψ (t, x)) * η (t, x)).re) =
            ∫ x in x₁..x₂, (starRingEnd ℂ (partialFst Ft (t, x)) * η (t, x)).re -
              (starRingEnd ℂ (partialSnd Fx (t, x)) * η (t, x)).re -
              (K (t, x) / D (t, x) ^ 2 - 1) * (starRingEnd ℂ (ψ (t, x)) * η (t, x)).re := by
        intro t ht'
        rw [Set.uIcc_of_le ht.le] at ht'
        refine intervalIntegral.integral_congr fun x hx' ↦ ?_
        rw [Set.uIcc_of_le hx.le] at hx'
        exact (hcomb (t, x) (hW₁sub ⟨ht', hx'⟩)).symm
      rw [intervalIntegral.integral_congr hcongr,
        doubleIntegral_sub ht.le hx.le hW₁ hW₁sub (hS_t.fun_sub hS_x) hS_3,
        doubleIntegral_sub ht.le hx.le hW₁ hW₁sub hS_t hS_x]
    rw [hsp, hT1_eq, hT2_eq, hT3_eq]
    have hD_eq : ∀ q : ℝ × ℝ, (1 - ‖ψ q‖ ^ 2)⁻¹ = (D q)⁻¹ := fun _ ↦ rfl
    simp_rw [hD_eq, h_rhs_split]
    ring
  rw [hG'_split] at hderiv_G
  exact hderiv_G.congr_of_eventuallyEq hG_ev

/-- **Euler-Lagrange equivalence for the complex sine-Gordon Lagrangian**: for a `C²` complex
field `ψ` on an open neighborhood `U` of `[t₁, t₂] × [x₁, x₂]` with `‖ψ‖ < 1` on `[t₁, t₂] ×
[x₁, x₂]`, `ψ` is stationary for `rectAction csgLagrangian` if and only if `csgResidual ψ p = 0`
everywhere on `(t₁, t₂) × (x₁, x₂)`. -/
theorem isStationaryRect_csgLagrangian_iff {t₁ t₂ x₁ x₂ : ℝ}
    (ht : t₁ < t₂) (hx : x₁ < x₂)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hsub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ U)
    {ψ : ℝ × ℝ → ℂ} (hψ : ContDiffOn ℝ 2 ψ U)
    (hbound : ∀ p ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂, ‖ψ p‖ < 1) :
    IsStationaryRect csgLagrangian t₁ t₂ x₁ x₂ ψ ↔
      ∀ p ∈ Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂, csgResidual ψ p = 0 := by
  let W₀ : Set (ℝ × ℝ) := U ∩ ψ ⁻¹' Metric.ball 0 1
  have hW₀ : IsOpen W₀ := hψ.continuousOn.isOpen_inter_preimage hU Metric.isOpen_ball
  have hW₀sub : Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ ⊆ W₀ :=
    fun p hp ↦ ⟨hsub hp, by simpa using hbound p hp⟩
  have hψW₀ : ContDiffOn ℝ 2 ψ W₀ := hψ.mono Set.inter_subset_left
  have hW₀bound : ∀ p ∈ W₀, ‖ψ p‖ < 1 := fun p hp ↦ by simpa using hp.2
  constructor
  · intro hstat
    have hw_cont : ContinuousOn (fun p ↦ (1 - ‖ψ p‖ ^ 2)⁻¹) W₀ :=
      (continuousOn_const.sub (hψW₀.norm_sq ℝ).continuousOn).inv₀
        fun p hp ↦ (one_sub_norm_sq_pos (hW₀bound p hp)).ne'
    have hw_pos : ∀ p ∈ W₀, 0 < (1 - ‖ψ p‖ ^ 2)⁻¹ :=
      fun p hp ↦ inv_pos.mpr (one_sub_norm_sq_pos (hW₀bound p hp))
    refine forall_residual_eq_zero_of_weighted_integral_zero ht hx hW₀ hW₀sub
      hw_cont hw_pos (continuousOn_csgResidual hW₀ hψW₀ hW₀bound) fun η hη htsupp ↦ ?_
    have h0 := (isStationaryRect_iff _ _ _ _ _ ψ).mp hstat η hη htsupp
    have h1 := hasDerivAt_rectAction_csgLagrangian ht hx hU hsub hψ hbound hη htsupp
    have heq : (-2 * ∫ t in t₁..t₂, ∫ x in x₁..x₂,
        (1 - ‖ψ (t, x)‖ ^ 2)⁻¹ * (starRingEnd ℂ (csgResidual ψ (t, x)) * η (t, x)).re) = 0 :=
      h1.unique h0
    linarith
  · intro hpde
    rw [isStationaryRect_iff]
    intro η hη htsupp
    have h1 := hasDerivAt_rectAction_csgLagrangian ht hx hU hsub hψ hbound hη htsupp
    have hzero : ∀ q : ℝ × ℝ,
        (1 - ‖ψ q‖ ^ 2)⁻¹ * (starRingEnd ℂ (csgResidual ψ q) * η q).re = 0 := by
      intro q
      by_cases hq : q ∈ Set.Ioo t₁ t₂ ×ˢ Set.Ioo x₁ x₂
      · rw [hpde q hq, map_zero, zero_mul, Complex.zero_re, mul_zero]
      · rw [eta_eq_zero_of_notMem_Ioo htsupp hq, mul_zero, Complex.zero_re, mul_zero]
    simp_rw [hzero, intervalIntegral.integral_zero, mul_zero] at h1
    exact h1

end CsGEulerLagrange

end Papers.arxiv_2410_24109
