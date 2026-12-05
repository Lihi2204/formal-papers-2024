module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.LQCost

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Cost Functional Equivalence Family `J_h` and Fluctuation-Mean Orthogonal Splitting

This module formalizes the fluctuation-mean orthogonal splitting of quadratic LQ functionals,
the Schur-complement shift identity, the equivalent cost functional family `J_h`
(`\eqref{eq:equicoeff}`, `\eqref{eq:equi}`, `lines 1326–1365`) for symmetric absolutely
continuous matrix pairs `(H, \widetilde{H})` with `MemDetLinfty` derivatives, and the homogeneous
invariance `J_0(0; u) = J_{0, h}(0; u)` for Wencan Wang and Huanjun Zhang, *Indefinite linear
quadratic control of mean-field backward stochastic differential equation* (`arXiv:2412.20650v1`).

## Main declarations

- **Fluctuation-mean & Schur helpers**:
  `Papers.arxiv_2412_20650.isSymm_conj_inv`,
  `Papers.arxiv_2412_20650.ae_memLp_two_of_memProgressiveL2`,
  `Papers.arxiv_2412_20650.integral_prod_inner_det_shift`,
  `Papers.arxiv_2412_20650.quadraticCostOfTriple_eq_fluct_add_mean`,
  `Papers.arxiv_2412_20650.runningQuadForm_schur_shift`.
- **Equivalent cost functional family (`\eqref{eq:equicoeff}`, `\eqref{eq:equi}`)**:
  `Papers.arxiv_2412_20650.equivWeights`, `Papers.arxiv_2412_20650.equivNonhomog`,
  `Papers.arxiv_2412_20650.equivCostFunctional`,
  `Papers.arxiv_2412_20650.isBoundedSymmWeights_equivWeights`,
  `Papers.arxiv_2412_20650.isAssumptionA2_equiv`,
  `Papers.arxiv_2412_20650.costFunctional_eq_equivCostFunctional`,
  `Papers.arxiv_2412_20650.homogCostFunctional_zero_eq_equiv`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 4 (`\eqref{eq:equicoeff}`, `\eqref{eq:equi}`, `lines 1326–1365`).

## Formalization Notes

- In `main.tex` (`line 1348`), the display for $J_h(\zeta; u)$ writes
  `\widetilde{q}` in place of `\widetilde{q}_h` defined in `\eqref{eq:equicoeff}` (`line 1334`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 1. Matrix Derivative Symmetry, Expectation Itô, and Fluctuation Helpers -/

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m d d₁ d₂ : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private def innerRightCLM {k : ℕ} (y : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟪x, y⟫_ℝ, map_add' := fun a b ↦ inner_add_left a b y,
      map_smul' := fun c a ↦ by simp [real_inner_smul_left] } ‖y‖
    (fun x ↦ by rw [Real.norm_eq_abs, mul_comm]; exact abs_real_inner_le_norm x y)

@[simp] private lemma innerRightCLM_apply {k : ℕ} (y x : EuclideanSpace ℝ (Fin k)) :
    innerRightCLM y x = ⟪x, y⟫_ℝ := rfl

private lemma memDetLinfty_of_ac_mat {T : ℝ≥0} {H : ℝ → Matrix (Fin n) (Fin m) ℝ}
    (hH : AbsolutelyContinuousOnInterval H 0 T) : MemDetLinfty T H :=
  memDetLinfty_of_continuousOn (by simpa only [uIcc_of_le T.coe_nonneg] using hH.continuousOn)

private lemma isSymm_transpose_mul_add {H A : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) :
    (H * A + Aᵀ * H).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hH.eq, add_comm]

/-- Symmetry of the congruence `R₁₂ * R₂₂⁻¹ * R₁₂ᵀ` for symmetric `R₂₂`. -/
theorem isSymm_conj_inv {R₁₂ : Matrix (Fin n) (Fin m) ℝ} {R₂₂ : Matrix (Fin m) (Fin m) ℝ}
    (hR : R₂₂.IsSymm) : (R₁₂ * R₂₂⁻¹ * R₁₂ᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, show R₂₂ᵀ = R₂₂ from hR.eq, Matrix.mul_assoc]

private lemma ae_isSymm_deriv_of_ac {T : ℝ≥0} {H H' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hH_symm : ∀ t ∈ Icc (0 : ℝ) T, (H t).IsSymm)
    (hH_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt H (H' t) t) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (H' t).IsSymm := by
  by_cases hT0 : (T : ℝ) = 0
  · have hzero : volume.restrict (Icc (0 : ℝ) T) = 0 := by
      rw [hT0, Icc_self, Measure.restrict_eq_zero, measure_singleton]
    rw [hzero]; simp
  · have hIoo : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), t ∈ Ioo (0 : ℝ) T := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ 0),
        (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ (T : ℝ))] with t h0 hT ht
      exact ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 hT⟩
    let trCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      ({ toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
         map_smul' := fun c A ↦ Matrix.transpose_smul c A } :
        Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ).toContinuousLinearMap
    filter_upwards [hH_deriv, hIoo] with t hd ht
    have hev : (fun s ↦ (H s)ᵀ) =ᶠ[𝓝 t] H :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs ↦
        (hH_symm s (Ioo_subset_Icc_self hs)).eq
    rw [Matrix.IsSymm]
    exact ((trCLM.hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq hev.symm).unique hd

private lemma continuousOn_expectedProcess_of_memContinuousL2 [IsProbabilityMeasure P] {T : ℝ≥0}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : MemContinuousL2 ℱ P T X) :
    ContinuousOn (expectedProcess P X) (Icc 0 T) := by
  let S : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)
  refine continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_seqContinuous.mpr fun u t₀ hu ↦
    ?_)
  simpa only [Function.comp_def, Set.domRestrict_apply, expectedProcess_apply] using
    tendsto_integral_of_dominated_convergence S
      (fun k ↦ ((hX.1.stronglyMeasurable_eval (u k).2.2).mono (ℱ.le _)).aestronglyMeasurable)
      (hX.2.2.integrable one_le_two)
      (fun k ↦ hX.2.1.mono fun ω hcX ↦
        le_csSup (isCompact_Icc.image_of_continuousOn hcX.norm).bddAbove ⟨u k, (u k).2, rfl⟩)
      (hX.2.1.mono fun ω hcX ↦ (hcX t₀ t₀.2).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_subtype_val.tendsto t₀).comp hu) (.of_forall fun k ↦ (u k).2)))

private lemma isVecItoProcessOn_expectedProcess {hW : IsFilteredPreBrownianReal ℱ W P}
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {T : ℝ≥0}
    {X₀ : Ω → EuclideanSpace ℝ (Fin d)} {b σ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (h : IsVecItoProcessOn hW T X₀ b σ X) :
    IsVecItoProcessOn hW T (fun _ ↦ ∫ ω, X₀ ω ∂P) (fun t _ ↦ expectedProcess P b t) 0
      (fun t _ ↦ expectedProcess P X t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X₀' : Ω → EuclideanSpace ℝ (Fin d) := fun _ ↦ ∫ ω, X₀ ω ∂P
  let b' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t _ ↦ expectedProcess P b t
  let X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t _ ↦ expectedProcess P X t
  let E_X := vecItoProcessOn hW T X₀' b' 0
  have hb' := h.memProgressiveL2_drift.expectedProcess
  have h0' : MemProgressiveL2 ℱ P T (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) :=
    memProgressiveL2_zero ℱ P T
  have hE_ito := isVecItoProcessOn_vecItoProcessOn hW hc
    (memAtTimeL2_const ℱ P 0 (∫ ω, X₀ ω ∂P)) hb' h0'
  change IsVecItoProcessOn hW T X₀' b' 0 X'
  have hEX_ae : ∀ t ≤ T, E_X t =ᵐ[P] X' t := fun t ht ↦ by
    have hcoord (i : Fin d) : (fun ω ↦ (E_X t ω).ofLp i) =ᵐ[P] fun ω ↦ (X' t ω).ofLp i := by
      obtain ⟨bi', σi', hbi', hσi', hi'⟩ := hE_ito.2.2.2.2.2 i
      obtain ⟨bi, σi, hbi, _, hi⟩ := h.2.2.2.2.2 i
      have h_int_0 : hW.itoIntegral σi' t =ᵐ[P] 0 := (eLpNorm_eq_zero_iff two_ne_zero).mp <| by
        rw [hW.eLpNorm_itoIntegral_eq hc hi'.brownianIntegrable_diffusion t,
          eLpNorm_congr_ae ((hσi'.filter_mono (ae_mono (prod_timeMeasure_mono P ht))).mono
            fun p hp ↦ by simpa [Function.uncurry] using hp),
          show (fun _ : ℝ≥0 × Ω ↦ (0 : ℝ)) = 0 from rfl, eLpNorm_zero]
      have hbi'_int : Integrable (Function.uncurry bi') ((timeMeasure t).prod P) :=
        ((memLp_coord_timeMeasure ht hb'.2 i).ae_eq
          (hbi'.filter_mono (ae_mono (prod_timeMeasure_mono P ht))).symm).integrable one_le_two
      have hb'_int : Integrable (fun p : ℝ≥0 × Ω ↦ (b' p.1 p.2).ofLp i)
          ((timeMeasure t).prod P) := (memLp_coord_timeMeasure ht hb'.2 i).integrable one_le_two
      have hb_int : Integrable (fun p : ℝ≥0 × Ω ↦ (b p.1 p.2).ofLp i)
          ((timeMeasure t).prod P) :=
        (memLp_coord_timeMeasure ht h.memProgressiveL2_drift.2 i).integrable one_le_two
      have hdiff_int := (hbi'_int.sub hb'_int).norm
      have hae_ω : ∀ᵐ ω ∂P, ∫ s, |bi' s ω - (b' s ω).ofLp i| ∂(timeMeasure t) = 0 := by
        simp_rw [← Real.norm_eq_abs]
        refine (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ integral_nonneg fun _ ↦
          norm_nonneg _) hdiff_int.integral_prod_right).mp ?_ |>.mono fun _ hω ↦
          le_antisymm hω.le (integral_nonneg fun _ ↦ norm_nonneg _)
        rw [← integral_prod_symm _ hdiff_int]
        have hzero : (fun a : ℝ≥0 × Ω ↦ ‖(Function.uncurry bi' -
            fun (p : ℝ≥0 × Ω) ↦ (b' p.1 p.2).ofLp i) a‖) =ᵐ[(timeMeasure t).prod P] 0 := by
          filter_upwards [hbi'.filter_mono (ae_mono (prod_timeMeasure_mono P ht))] with p hp
          dsimp only [Function.uncurry, Pi.sub_apply, Pi.zero_apply] at hp ⊢
          rw [hp, sub_self, norm_zero]
        rw [integral_congr_ae hzero]; simp only [Pi.zero_apply, integral_zero]
      have h_prod_b : ∫ p, (b' p.1 p.2).ofLp i ∂((timeMeasure t).prod P) =
          ∫ p, (b p.1 p.2).ofLp i ∂((timeMeasure t).prod P) := by
        rw [integral_prod _ hb'_int, integral_prod _ hb_int]
        refine integral_congr_ae (((h.memProgressiveL2_drift.2.mono_measure
          (prod_timeMeasure_mono P ht) |>.integrable one_le_two).prod_right_ae).mono fun s hs ↦ ?_)
        change (∫ _, (expectedProcess P b s).ofLp i ∂P) = ∫ ω, (b s ω).ofLp i ∂P
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul, expectedProcess_apply]
        exact ((EuclideanSpace.proj i).integral_comp_comm hs).symm
      have hbi'_eq : ∀ᵐ ω ∂P,
          ∫ s, bi' s ω ∂(timeMeasure t) = ∫ p, (b p.1 p.2).ofLp i ∂((timeMeasure t).prod P) := by
        filter_upwards [hae_ω, hbi'_int.prod_left_ae, hb'_int.prod_left_ae] with ω hω hb1 hb2
        have hsub0 : ∫ s, (bi' s ω - (b' s ω).ofLp i) ∂(timeMeasure t) = 0 := norm_eq_zero.mp
          (le_antisymm ((norm_integral_le_integral_norm _).trans_eq (by
            simpa [Real.norm_eq_abs] using hω)) (norm_nonneg _))
        have hsub_eq : ∫ s, bi' s ω ∂(timeMeasure t) = ∫ s, (b' s ω).ofLp i ∂(timeMeasure t) :=
          sub_eq_zero.mp ((integral_sub hb1 hb2).symm.trans hsub0)
        rw [hsub_eq, ← h_prod_b, integral_prod _ hb'_int]
        refine (integral_congr_ae (.of_forall fun s ↦ ?_)).symm
        change (∫ _, (expectedProcess P b s).ofLp i ∂P) = (expectedProcess P b s).ofLp i
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hEX_int := hi.integral_eq hc t
      simp only [min_eq_left ht] at hEX_int
      have hX0_eq : ∫ ω, (X₀ ω).ofLp i ∂P = (∫ ω, X₀ ω ∂P).ofLp i :=
        (EuclideanSpace.proj i).integral_comp_comm (h.memAtTimeL2_init.2.integrable one_le_two)
      have hXt_eq : ∫ ω, (X t ω).ofLp i ∂P = (∫ ω, X t ω ∂P).ofLp i :=
        (EuclideanSpace.proj i).integral_comp_comm
          (((h.memContinuousL2 hc).memAtTimeL2 ht).2.integrable one_le_two)
      filter_upwards [hi'.ae_eq_decomp t, h_int_0, hbi'_eq] with ω hdec h0 hb
      rw [min_eq_left ht] at hdec
      change (E_X t ω).ofLp i = (expectedProcess P X t).ofLp i
      have hX0'i : (X₀' ω).ofLp i = ∫ ω', (X₀ ω').ofLp i ∂P := hX0_eq.symm
      have hbi_int_eq : ∫ p, bi p.1 p.2 ∂((timeMeasure t).prod P) =
          ∫ p, (b p.1 p.2).ofLp i ∂((timeMeasure t).prod P) :=
        integral_congr_ae (hbi.filter_mono (ae_mono (prod_timeMeasure_mono P ht)))
      rw [hdec, hX0'i, hb, h0, Pi.zero_apply, add_zero, ← hbi_int_eq, ← hEX_int]
      simpa only [expectedProcess_apply] using hXt_eq
    exact (eventually_all.mpr hcoord).mono fun _ hω ↦ by ext i; exact hω i
  exact hE_ito.congr (memAtTimeL2_const ℱ P 0 _) .rfl hb' .rfl h0' .rfl
    ((h.memContinuousL2 hc).memProgressiveL2.expectedProcess.1)
    (.of_forall fun _ ↦ continuousOn_expectedProcess_of_memContinuousL2 (h.memContinuousL2 hc))
    hEX_ae

/-- Almost-everywhere `MemLp 2` slices for `MemProgressiveL2`. -/
theorem ae_memLp_two_of_memProgressiveL2 [SFinite P] {T : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] {v : ℝ≥0 → Ω → E} (hv : MemProgressiveL2 ℱ P T v) :
    ∀ᵐ t ∂(timeMeasure T), MemLp (v t) 2 P := by
  have hv_sq : Integrable (fun p : ℝ≥0 × Ω ↦ ‖v p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) := by
    simpa [Function.uncurry] using
      memLp_one_iff_integrable.mp (hv.2.norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
  filter_upwards [ae_timeMeasure_mem_Ioc T, hv_sq.prod_right_ae] with t ht hsq
  exact (memLp_two_iff_integrable_sq_norm
    ((hv.1.stronglyMeasurable_eval ht.2).mono (ℱ.le t)).aestronglyMeasurable).mpr hsq

private lemma expectedProcess_meanFieldBSDEDrift_ae [IsProbabilityMeasure P] {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {f Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hc : IsAssumptionA1 ℱ P T c f)
    (hY : MemProgressiveL2 ℱ P T Y) (hZ : MemProgressiveL2 ℱ P T Z)
    (hu : MemProgressiveL2 ℱ P T u) :
    ∀ᵐ t ∂(timeMeasure T),
      expectedProcess P (meanFieldBSDEDrift P c.A c.AHat c.C c.CHat (stateBSDEInhomog P c f u)
        Y Z) t =
        matVecMul (c.ATilde (t : ℝ)) (expectedProcess P Y t) +
          matVecMul (c.CTilde (t : ℝ)) (expectedProcess P Z t) +
          matVecMul (c.BTilde (t : ℝ)) (expectedProcess P u t) + expectedProcess P f t := by
  filter_upwards [ae_memLp_two_of_memProgressiveL2 hY, ae_memLp_two_of_memProgressiveL2 hZ,
    ae_memLp_two_of_memProgressiveL2 hu, ae_memLp_two_of_memProgressiveL2 hc.2] with t hYt hZt hut
    hft
  have iY := hYt.integrable one_le_two; have iZ := hZt.integrable one_le_two
  have iu := hut.integrable one_le_two; have if_ := hft.integrable one_le_two
  have mM {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {v : Ω → EuclideanSpace ℝ (Fin l)}
      (hv : Integrable v P) : Integrable (fun ω ↦ matVecMul M (v ω)) P := by
    simpa only [matVecCLM_apply] using (matVecCLM M).integrable_comp hv
  have eM {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {v : Ω → EuclideanSpace ℝ (Fin l)}
      (hv : Integrable v P) : ∫ ω, matVecMul M (v ω) ∂P = matVecMul M (∫ ω, v ω ∂P) := by
    simpa only [matVecCLM_apply] using (matVecCLM M).integral_comp_comm hv
  have a1 : Integrable (fun ω ↦ matVecMul (c.A (t : ℝ)) (Y t ω)) P := mM _ iY
  have a2 : Integrable (fun ω ↦ matVecMul (c.AHat (t : ℝ)) (∫ ω', Y t ω' ∂P)) P :=
    integrable_const _
  have a3 : Integrable (fun ω ↦ matVecMul (c.C (t : ℝ)) (Z t ω)) P := mM _ iZ
  have a4 : Integrable (fun ω ↦ matVecMul (c.CHat (t : ℝ)) (∫ ω', Z t ω' ∂P)) P :=
    integrable_const _
  have a5 : Integrable (fun ω ↦ matVecMul (c.B (t : ℝ)) (u t ω)) P := mM _ iu
  have a6 : Integrable (fun ω ↦ matVecMul (c.BHat (t : ℝ)) (∫ ω', u t ω' ∂P)) P :=
    integrable_const _
  have a12 : Integrable (fun ω ↦ matVecMul (c.A (t : ℝ)) (Y t ω) +
      matVecMul (c.AHat (t : ℝ)) (∫ ω', Y t ω' ∂P)) P := a1.add a2
  have a123 : Integrable (fun ω ↦ matVecMul (c.A (t : ℝ)) (Y t ω) +
      matVecMul (c.AHat (t : ℝ)) (∫ ω', Y t ω' ∂P) + matVecMul (c.C (t : ℝ)) (Z t ω)) P :=
    a12.add a3
  have a1234 : Integrable (fun ω ↦ matVecMul (c.A (t : ℝ)) (Y t ω) +
      matVecMul (c.AHat (t : ℝ)) (∫ ω', Y t ω' ∂P) + matVecMul (c.C (t : ℝ)) (Z t ω) +
      matVecMul (c.CHat (t : ℝ)) (∫ ω', Z t ω' ∂P)) P := a123.add a4
  have a56 : Integrable (fun ω ↦ matVecMul (c.B (t : ℝ)) (u t ω) +
      matVecMul (c.BHat (t : ℝ)) (∫ ω', u t ω' ∂P)) P := a5.add a6
  have a567 : Integrable (fun ω ↦ matVecMul (c.B (t : ℝ)) (u t ω) +
      matVecMul (c.BHat (t : ℝ)) (∫ ω', u t ω' ∂P) + f t ω) P := a56.add if_
  simp only [expectedProcess_apply, meanFieldBSDEDrift_apply, stateBSDEInhomog_apply]
  rw [integral_add a1234 a567, integral_add a123 a4, integral_add a12 a3, integral_add a1 a2,
    integral_add a56 if_, integral_add a5 a6, eM _ iY, eM _ iZ, eM _ iu]
  simp only [integral_const, probReal_univ, one_smul, MeanFieldCoeffs.ATilde_apply,
    MeanFieldCoeffs.BTilde_apply, MeanFieldCoeffs.CTilde_apply, add_matVecMul]
  abel

private lemma memLp_matVecMul {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    {v : Ω → EuclideanSpace ℝ (Fin l)} (hv : MemLp v 2 P) :
    MemLp (fun ω ↦ matVecMul M (v ω)) 2 P :=
  hv.of_le_mul (c := ‖M‖) (by
    simpa only [matVecCLM_apply] using
      (matVecCLM M).continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
    (.of_forall fun ω ↦ norm_matVecMul_le M (v ω))

private lemma integral_inner_matVecMul_fluct_at [IsProbabilityMeasure P]
    (M : Matrix (Fin d₂) (Fin d₁) ℝ) {X : Ω → EuclideanSpace ℝ (Fin d₁)}
    {Y : Ω → EuclideanSpace ℝ (Fin d₂)} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, ⟪matVecMul M (X ω), Y ω⟫_ℝ ∂P =
      ∫ ω, ⟪matVecMul M (X ω - ∫ ω', X ω' ∂P), Y ω - ∫ ω', Y ω' ∂P⟫_ℝ ∂P +
        ⟪matVecMul M (∫ ω', X ω' ∂P), ∫ ω', Y ω' ∂P⟫_ℝ := by
  set μX := ∫ ω', X ω' ∂P; set μY := ∫ ω', Y ω' ∂P
  have iX := hX.integrable one_le_two; have iY := hY.integrable one_le_two
  have iXY := (memLp_matVecMul M hX).integrable_inner (𝕜 := ℝ) hY
  have iXμ : Integrable (fun ω ↦ ⟪matVecMul M (X ω), μY⟫_ℝ) P := by
    simpa only [ContinuousLinearMap.comp_apply, innerRightCLM_apply, matVecCLM_apply] using
      ((innerRightCLM μY).comp (matVecCLM M)).integrable_comp iX
  have iμY : Integrable (fun ω ↦ ⟪matVecMul M μX, Y ω⟫_ℝ) P := by
    simpa only [innerRightCLM_apply, real_inner_comm] using
      (innerRightCLM (matVecMul M μX)).integrable_comp iY
  have h1 : ∫ ω, ⟪matVecMul M (X ω), μY⟫_ℝ ∂P = ⟪matVecMul M μX, μY⟫_ℝ := by
    simpa only [ContinuousLinearMap.comp_apply, innerRightCLM_apply, matVecCLM_apply] using
      ((innerRightCLM μY).comp (matVecCLM M)).integral_comp_comm iX
  have h2 : ∫ ω, ⟪matVecMul M μX, Y ω⟫_ℝ ∂P = ⟪matVecMul M μX, μY⟫_ℝ := by
    simpa only [innerRightCLM_apply, real_inner_comm] using
      (innerRightCLM (matVecMul M μX)).integral_comp_comm iY
  have h3 : ∫ _ : Ω, ⟪matVecMul M μX, μY⟫_ℝ ∂P = ⟪matVecMul M μX, μY⟫_ℝ := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have iXY1 : Integrable (fun ω ↦ ⟪matVecMul M (X ω), Y ω⟫_ℝ - ⟪matVecMul M (X ω), μY⟫_ℝ) P :=
    iXY.sub iXμ
  have iXY2 : Integrable (fun ω ↦ (⟪matVecMul M (X ω), Y ω⟫_ℝ - ⟪matVecMul M (X ω), μY⟫_ℝ) -
      ⟪matVecMul M μX, Y ω⟫_ℝ) P := iXY1.sub iμY
  have heq : (fun ω ↦ ⟪matVecMul M (X ω - μX), Y ω - μY⟫_ℝ) = fun ω ↦
      ((⟪matVecMul M (X ω), Y ω⟫_ℝ - ⟪matVecMul M (X ω), μY⟫_ℝ) -
        ⟪matVecMul M μX, Y ω⟫_ℝ) + ⟪matVecMul M μX, μY⟫_ℝ := by
    funext ω; simp only [matVecMul_sub, inner_sub_left, inner_sub_right]; ring
  rw [heq, integral_add iXY2 (integrable_const _), integral_sub iXY1 iμY,
    integral_sub iXY iXμ, h1, h2, h3]; ring

private lemma integral_prod_inner_fluct_plus_mean [IsProbabilityMeasure P] {T : ℝ≥0}
    {M₁ M₂ : ℝ → Matrix (Fin d₂) (Fin d₁) ℝ} (hM₁ : MemDetLinfty T M₁) (hM₂ : MemDetLinfty T M₂)
    {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d₁)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d₂)}
    (hU : MemProgressiveL2 ℱ P T U) (hV : MemProgressiveL2 ℱ P T V) :
    ∫ p, ⟪matVecMul (M₁ (p.1 : ℝ)) (U p.1 p.2) +
        matVecMul (M₂ (p.1 : ℝ) - M₁ (p.1 : ℝ)) (expectedProcess P U p.1),
      V p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) =
      ∫ p, ⟪matVecMul (M₁ (p.1 : ℝ)) (U p.1 p.2 - expectedProcess P U p.1),
          V p.1 p.2 - expectedProcess P V p.1⟫_ℝ ∂((timeMeasure T).prod P) +
        ∫ t, ⟪matVecMul (M₂ (t : ℝ)) (expectedProcess P U t),
          expectedProcess P V t⟫_ℝ ∂(timeMeasure T) := by
  have i1 : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪matVecMul (M₁ (p.1 : ℝ)) (U p.1 p.2), V p.1 p.2⟫_ℝ)
      ((timeMeasure T).prod P) := (hU.matVecMul hM₁).2.integrable_inner (𝕜 := ℝ) hV.2
  have i2 : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪matVecMul (M₂ (p.1 : ℝ) - M₁ (p.1 : ℝ)) (expectedProcess P U p.1), V p.1 p.2⟫_ℝ)
      ((timeMeasure T).prod P) :=
    (hU.expectedProcess.matVecMul (hM₂.sub hM₁)).2.integrable_inner (𝕜 := ℝ) hV.2
  have ifl : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪matVecMul (M₁ (p.1 : ℝ)) (U p.1 p.2 - expectedProcess P U p.1),
        V p.1 p.2 - expectedProcess P V p.1⟫_ℝ) ((timeMeasure T).prod P) :=
    ((hU.sub hU.expectedProcess).matVecMul hM₁).2.integrable_inner (𝕜 := ℝ)
      (hV.sub hV.expectedProcess).2
  have it1 : Integrable (fun t : ℝ≥0 ↦ ⟪matVecMul (M₁ (t : ℝ)) (expectedProcess P U t),
      expectedProcess P V t⟫_ℝ) (timeMeasure T) := by
    simpa [integral_const, probReal_univ] using
      ((hU.expectedProcess.matVecMul hM₁).2.integrable_inner (𝕜 := ℝ)
        hV.expectedProcess.2).integral_prod_left
  have it2 : Integrable (fun t : ℝ≥0 ↦ ⟪matVecMul (M₂ (t : ℝ)) (expectedProcess P U t),
      expectedProcess P V t⟫_ℝ) (timeMeasure T) := by
    simpa [integral_const, probReal_univ] using
      ((hU.expectedProcess.matVecMul hM₂).2.integrable_inner (𝕜 := ℝ)
        hV.expectedProcess.2).integral_prod_left
  have h1_eq : ∫ p, ⟪matVecMul (M₁ (p.1 : ℝ)) (U p.1 p.2), V p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) =
      ∫ p, ⟪matVecMul (M₁ (p.1 : ℝ)) (U p.1 p.2 - expectedProcess P U p.1),
          V p.1 p.2 - expectedProcess P V p.1⟫_ℝ ∂((timeMeasure T).prod P) +
        ∫ t, ⟪matVecMul (M₁ (t : ℝ)) (expectedProcess P U t),
          expectedProcess P V t⟫_ℝ ∂(timeMeasure T) := by
    rw [integral_prod _ i1, integral_prod _ ifl, ← integral_add ifl.integral_prod_left it1]
    refine integral_congr_ae (((ae_memLp_two_of_memProgressiveL2 hU).and
      (ae_memLp_two_of_memProgressiveL2 hV)).mono fun t ⟨hUt, hVt⟩ ↦ ?_)
    simpa only [expectedProcess_apply] using integral_inner_matVecMul_fluct_at (M₁ t) hUt hVt
  have h2_eq : ∫ p, ⟪matVecMul (M₂ (p.1 : ℝ) - M₁ (p.1 : ℝ)) (expectedProcess P U p.1),
        V p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) =
      ∫ t, ⟪matVecMul (M₂ (t : ℝ) - M₁ (t : ℝ)) (expectedProcess P U t),
        expectedProcess P V t⟫_ℝ ∂(timeMeasure T) := by
    rw [integral_prod _ i2]
    refine integral_congr_ae ((ae_memLp_two_of_memProgressiveL2 hV).mono fun t hVt ↦ ?_)
    simpa only [innerRightCLM_apply, expectedProcess_apply, real_inner_comm] using
      (innerRightCLM (matVecMul (M₂ t - M₁ t) (expectedProcess P U t))).integral_comp_comm
        (hVt.integrable one_le_two)
  have hsum_t : ∫ t, ⟪matVecMul (M₁ (t : ℝ)) (expectedProcess P U t),
        expectedProcess P V t⟫_ℝ ∂(timeMeasure T) +
      ∫ t, ⟪matVecMul (M₂ (t : ℝ) - M₁ (t : ℝ)) (expectedProcess P U t),
        expectedProcess P V t⟫_ℝ ∂(timeMeasure T) =
      ∫ t, ⟪matVecMul (M₂ (t : ℝ)) (expectedProcess P U t),
        expectedProcess P V t⟫_ℝ ∂(timeMeasure T) := by
    rw [← integral_add it1 ((it2.sub it1).congr (.of_forall fun t ↦ by
      simp [sub_matVecMul, inner_sub_left]))]
    exact integral_congr_ae (.of_forall fun t ↦ by simp only [sub_matVecMul, inner_sub_left]; ring)
  have hsplit : (fun p : ℝ≥0 × Ω ↦ ⟪matVecMul (M₁ (p.1 : ℝ)) (U p.1 p.2) +
        matVecMul (M₂ (p.1 : ℝ) - M₁ (p.1 : ℝ)) (expectedProcess P U p.1), V p.1 p.2⟫_ℝ) =
      fun p ↦ ⟪matVecMul (M₁ (p.1 : ℝ)) (U p.1 p.2), V p.1 p.2⟫_ℝ +
        ⟪matVecMul (M₂ (p.1 : ℝ) - M₁ (p.1 : ℝ)) (expectedProcess P U p.1), V p.1 p.2⟫_ℝ := by
    funext p; exact inner_add_left _ _ _
  rw [hsplit, integral_add i1 i2, h1_eq, h2_eq, add_assoc, hsum_t]

private lemma integral_prod_inner_matVecMul_fluct [IsProbabilityMeasure P] {T : ℝ≥0}
    {M : ℝ → Matrix (Fin d₂) (Fin d₁) ℝ} (hM : MemDetLinfty T M)
    {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d₁)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d₂)}
    (hU : MemProgressiveL2 ℱ P T U) (hV : MemProgressiveL2 ℱ P T V) :
    ∫ p, ⟪matVecMul (M (p.1 : ℝ)) (U p.1 p.2), V p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) =
      ∫ p, ⟪matVecMul (M (p.1 : ℝ)) (U p.1 p.2 - expectedProcess P U p.1),
          V p.1 p.2 - expectedProcess P V p.1⟫_ℝ ∂((timeMeasure T).prod P) +
        ∫ t, ⟪matVecMul (M (t : ℝ)) (expectedProcess P U t),
          expectedProcess P V t⟫_ℝ ∂(timeMeasure T) := by
  simpa only [sub_self, zero_matVecMul, add_zero] using
    integral_prod_inner_fluct_plus_mean hM hM hU hV

/-- Adjoint deterministic shift identity separating fluctuation and mean components. -/
theorem integral_prod_inner_det_shift [IsProbabilityMeasure P] {T : ℝ≥0}
    {M₁ M₂ : ℝ → Matrix (Fin d₂) (Fin d₁) ℝ} (hM₁ : MemDetLinfty T M₁) (hM₂ : MemDetLinfty T M₂)
    {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d₁)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d₂)}
    (hU : MemProgressiveL2 ℱ P T U) (hV : MemProgressiveL2 ℱ P T V) :
    ∫ p, ⟪U p.1 p.2, matVecMul (M₁ (p.1 : ℝ))ᵀ (V p.1 p.2 - expectedProcess P V p.1) +
        matVecMul (M₂ (p.1 : ℝ))ᵀ (expectedProcess P V p.1)⟫_ℝ ∂((timeMeasure T).prod P) =
      ∫ p, ⟪matVecMul (M₁ (p.1 : ℝ)) (U p.1 p.2) +
          matVecMul (M₂ (p.1 : ℝ) - M₁ (p.1 : ℝ)) (expectedProcess P U p.1),
        V p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) := by
  rw [integral_prod_inner_fluct_plus_mean hM₁ hM₂ hU hV]
  have i1 : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪U p.1 p.2,
      matVecMul (M₁ (p.1 : ℝ))ᵀ (V p.1 p.2 - expectedProcess P V p.1)⟫_ℝ)
      ((timeMeasure T).prod P) :=
    hU.2.integrable_inner (𝕜 := ℝ) ((hV.sub hV.expectedProcess).matVecMul hM₁.transpose).2
  have i2 : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪U p.1 p.2,
      matVecMul (M₂ (p.1 : ℝ))ᵀ (expectedProcess P V p.1)⟫_ℝ) ((timeMeasure T).prod P) :=
    hU.2.integrable_inner (𝕜 := ℝ) (hV.expectedProcess.matVecMul hM₂.transpose).2
  have i_fl : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪matVecMul (M₁ (p.1 : ℝ)) (U p.1 p.2 - expectedProcess P U p.1),
        V p.1 p.2 - expectedProcess P V p.1⟫_ℝ) ((timeMeasure T).prod P) :=
    ((hU.sub hU.expectedProcess).matVecMul hM₁).2.integrable_inner (𝕜 := ℝ)
      (hV.sub hV.expectedProcess).2
  have h1_eq : ∫ p, ⟪U p.1 p.2,
        matVecMul (M₁ (p.1 : ℝ))ᵀ (V p.1 p.2 - expectedProcess P V p.1)⟫_ℝ
        ∂((timeMeasure T).prod P) =
      ∫ p, ⟪matVecMul (M₁ (p.1 : ℝ)) (U p.1 p.2 - expectedProcess P U p.1),
        V p.1 p.2 - expectedProcess P V p.1⟫_ℝ ∂((timeMeasure T).prod P) := by
    rw [integral_prod _ i1, integral_prod _ i_fl]
    refine integral_congr_ae (((ae_memLp_two_of_memProgressiveL2 hU).and
      (ae_memLp_two_of_memProgressiveL2 hV)).mono fun t ⟨hUt, hVt⟩ ↦ ?_)
    dsimp only
    have hVf : MemLp (fun ω ↦ V t ω - expectedProcess P V t) 2 P := hVt.sub (memLp_const _)
    have hUf : MemLp (fun ω ↦ U t ω - expectedProcess P U t) 2 P := hUt.sub (memLp_const _)
    have iA := (memLp_matVecMul (M₁ t) hUf).integrable_inner (𝕜 := ℝ) hVf
    have iB : Integrable (fun ω ↦ ⟪matVecMul (M₁ t) (expectedProcess P U t),
        V t ω - expectedProcess P V t⟫_ℝ) P := by
      simpa only [innerRightCLM_apply, real_inner_comm] using
        (innerRightCLM (matVecMul (M₁ t) (expectedProcess P U t))).integrable_comp
          (hVf.integrable one_le_two)
    have h0 : ∫ ω, ⟪matVecMul (M₁ t) (expectedProcess P U t),
        V t ω - expectedProcess P V t⟫_ℝ ∂P = 0 := by
      have hint0 : ∫ ω, (V t ω - expectedProcess P V t) ∂P = 0 := by
        rw [integral_sub (hVt.integrable one_le_two) (integrable_const _), integral_const,
          probReal_univ, one_smul, expectedProcess_apply, sub_self]
      simpa only [innerRightCLM_apply, real_inner_comm, hint0, map_zero] using
        (innerRightCLM (matVecMul (M₁ t) (expectedProcess P U t))).integral_comp_comm
          (hVf.integrable one_le_two)
    have hsplit : (fun ω ↦ ⟪U t ω, matVecMul (M₁ t)ᵀ (V t ω - expectedProcess P V t)⟫_ℝ) =
        fun ω ↦ ⟪matVecMul (M₁ t) (U t ω - expectedProcess P U t),
          V t ω - expectedProcess P V t⟫_ℝ +
          ⟪matVecMul (M₁ t) (expectedProcess P U t), V t ω - expectedProcess P V t⟫_ℝ := by
      funext ω
      rw [inner_matVecMul_right, Matrix.transpose_transpose, matVecMul_sub, inner_sub_left]; ring
    rw [hsplit, integral_add iA iB, h0, add_zero]
  have h2_eq : ∫ p, ⟪U p.1 p.2,
        matVecMul (M₂ (p.1 : ℝ))ᵀ (expectedProcess P V p.1)⟫_ℝ ∂((timeMeasure T).prod P) =
      ∫ t, ⟪matVecMul (M₂ (t : ℝ)) (expectedProcess P U t),
        expectedProcess P V t⟫_ℝ ∂(timeMeasure T) := by
    rw [integral_prod _ i2]
    refine integral_congr_ae ((ae_memLp_two_of_memProgressiveL2 hU).mono fun t hUt ↦ ?_)
    simpa only [innerRightCLM_apply, expectedProcess_apply, inner_matVecMul_left] using
      (innerRightCLM (matVecMul (M₂ t)ᵀ (expectedProcess P V t))).integral_comp_comm
        (hUt.integrable one_le_two)
  have hL_eq : (fun p : ℝ≥0 × Ω ↦ ⟪U p.1 p.2,
        matVecMul (M₁ (p.1 : ℝ))ᵀ (V p.1 p.2 - expectedProcess P V p.1) +
          matVecMul (M₂ (p.1 : ℝ))ᵀ (expectedProcess P V p.1)⟫_ℝ) =
      fun p ↦ ⟪U p.1 p.2, matVecMul (M₁ (p.1 : ℝ))ᵀ (V p.1 p.2 - expectedProcess P V p.1)⟫_ℝ +
        ⟪U p.1 p.2, matVecMul (M₂ (p.1 : ℝ))ᵀ (expectedProcess P V p.1)⟫_ℝ := by
    funext p; exact inner_add_right _ _ _
  rw [hL_eq, integral_add i1 i2, h1_eq, h2_eq]

private lemma integrable_runningQuadForm_prod' {T : ℝ≥0}
    {Q S₁ : ℝ → Matrix (Fin n) (Fin n) ℝ} {S₂ : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {R₁₁ : ℝ → Matrix (Fin n) (Fin n) ℝ} {R₁₂ : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {R₂₂ : ℝ → Matrix (Fin m) (Fin m) ℝ} (hQ : MemDetLinfty T Q) (hS₁ : MemDetLinfty T S₁)
    (hS₂ : MemDetLinfty T S₂) (hR₁₁ : MemDetLinfty T R₁₁) (hR₁₂ : MemDetLinfty T R₁₂)
    (hR₂₂ : MemDetLinfty T R₂₂) {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hY : MemProgressiveL2 ℱ P T Y)
    (hZ : MemProgressiveL2 ℱ P T Z) (hu : MemProgressiveL2 ℱ P T u) :
    Integrable (fun p : ℝ≥0 × Ω ↦ runningQuadForm (Q (p.1 : ℝ)) (S₁ (p.1 : ℝ)) (S₂ (p.1 : ℝ))
      (R₁₁ (p.1 : ℝ)) (R₁₂ (p.1 : ℝ)) (R₂₂ (p.1 : ℝ)) (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2))
      ((timeMeasure T).prod P) := by
  have iQ : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪matVecMul (Q (p.1 : ℝ)) (Y p.1 p.2), Y p.1 p.2⟫_ℝ)
      ((timeMeasure T).prod P) := (hY.matVecMul hQ).2.integrable_inner (𝕜 := ℝ) hY.2
  have iS1 : Integrable (fun p : ℝ≥0 × Ω ↦
      2 * ⟪matVecMul (S₁ (p.1 : ℝ)) (Z p.1 p.2), Y p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
    ((hZ.matVecMul hS₁).2.integrable_inner (𝕜 := ℝ) hY.2).const_mul 2
  have iS2 : Integrable (fun p : ℝ≥0 × Ω ↦
      2 * ⟪matVecMul (S₂ (p.1 : ℝ)) (u p.1 p.2), Y p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
    ((hu.matVecMul hS₂).2.integrable_inner (𝕜 := ℝ) hY.2).const_mul 2
  have iR11 : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪matVecMul (R₁₁ (p.1 : ℝ)) (Z p.1 p.2), Z p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
    (hZ.matVecMul hR₁₁).2.integrable_inner (𝕜 := ℝ) hZ.2
  have iR12 : Integrable (fun p : ℝ≥0 × Ω ↦
      2 * ⟪matVecMul (R₁₂ (p.1 : ℝ)) (u p.1 p.2), Z p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
    ((hu.matVecMul hR₁₂).2.integrable_inner (𝕜 := ℝ) hZ.2).const_mul 2
  have iR22 : Integrable (fun p : ℝ≥0 × Ω ↦
      ⟪matVecMul (R₂₂ (p.1 : ℝ)) (u p.1 p.2), u p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
    (hu.matVecMul hR₂₂).2.integrable_inner (𝕜 := ℝ) hu.2
  exact ((((iQ.add iS1).add iS2).add iR11).add iR12).add iR22 |>.congr
    (.of_forall fun p ↦ (runningQuadForm_def _ _ _ _ _ _ _ _ _).symm)

private lemma integrable_runningQuadForm_time [IsProbabilityMeasure P] {T : ℝ≥0}
    {Q S₁ : ℝ → Matrix (Fin n) (Fin n) ℝ} {S₂ : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {R₁₁ : ℝ → Matrix (Fin n) (Fin n) ℝ} {R₁₂ : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {R₂₂ : ℝ → Matrix (Fin m) (Fin m) ℝ} (hQ : MemDetLinfty T Q) (hS₁ : MemDetLinfty T S₁)
    (hS₂ : MemDetLinfty T S₂) (hR₁₁ : MemDetLinfty T R₁₁) (hR₁₂ : MemDetLinfty T R₁₂)
    (hR₂₂ : MemDetLinfty T R₂₂) {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} (hY : MemProgressiveL2 ℱ P T Y)
    (hZ : MemProgressiveL2 ℱ P T Z) (hu : MemProgressiveL2 ℱ P T u) :
    Integrable (fun t : ℝ≥0 ↦ runningQuadForm (Q (t : ℝ)) (S₁ (t : ℝ)) (S₂ (t : ℝ))
      (R₁₁ (t : ℝ)) (R₁₂ (t : ℝ)) (R₂₂ (t : ℝ)) (expectedProcess P Y t)
      (expectedProcess P Z t) (expectedProcess P u t)) (timeMeasure T) := by
  simpa [integral_const, probReal_univ] using
    (integrable_runningQuadForm_prod' hQ hS₁ hS₂ hR₁₁ hR₁₂ hR₂₂ hY.expectedProcess
      hZ.expectedProcess hu.expectedProcess).integral_prod_left

/-- Orthogonal fluctuation-mean decomposition of `quadraticCostOfTriple`. -/
theorem quadraticCostOfTriple_eq_fluct_add_mean [IsProbabilityMeasure P] {T : ℝ≥0}
    {w : MeanFieldWeights n m} (hw : IsBoundedSymmWeights T w) {nh : NonhomogTerms Ω n m}
    {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hY0 : MemAtTimeL2 ℱ P 0 (Y 0)) (hY : MemProgressiveL2 ℱ P T Y)
    (hZ : MemProgressiveL2 ℱ P T Z) (hu : MemProgressiveL2 ℱ P T u) :
    quadraticCostOfTriple P T w nh Y Z u =
      (1 / 2 : ℝ) * (∫ ω, ⟪matVecMul w.G (Y 0 ω - expectedProcess P Y 0),
          Y 0 ω - expectedProcess P Y 0⟫_ℝ ∂P +
        ⟪matVecMul w.GTilde (expectedProcess P Y 0), expectedProcess P Y 0⟫_ℝ +
        2 * ∫ ω, ⟪nh.g ω, Y 0 ω⟫_ℝ ∂P +
        2 * ∫ p, (⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ +
          ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) +
        ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ))
          (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (Y p.1 p.2 - expectedProcess P Y p.1)
          (Z p.1 p.2 - expectedProcess P Z p.1) (u p.1 p.2 - expectedProcess P u p.1)
          ∂((timeMeasure T).prod P) +
        ∫ t, runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ)) (w.S2Tilde (t : ℝ))
          (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ))
          (expectedProcess P Y t) (expectedProcess P Z t) (expectedProcess P u t)
          ∂(timeMeasure T)) := by
  have hG := integral_inner_matVecMul_fluct_at w.G hY0.2 hY0.2
  simp_rw [← expectedProcess_apply P Y 0] at hG
  have hYf := hY.sub hY.expectedProcess; have hZf := hZ.sub hZ.expectedProcess
  have huf := hu.sub hu.expectedProcess
  have hdiff_p : ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ))
        (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (Y p.1 p.2) (Z p.1 p.2) (u p.1 p.2)
        ∂((timeMeasure T).prod P) =
      ∫ p, runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ)) (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ))
        (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ)) (Y p.1 p.2 - expectedProcess P Y p.1)
        (Z p.1 p.2 - expectedProcess P Z p.1) (u p.1 p.2 - expectedProcess P u p.1)
        ∂((timeMeasure T).prod P) +
      ∫ t, runningQuadForm (w.Q (t : ℝ)) (w.S1 (t : ℝ)) (w.S2 (t : ℝ)) (w.R11 (t : ℝ))
        (w.R12 (t : ℝ)) (w.R22 (t : ℝ)) (expectedProcess P Y t) (expectedProcess P Z t)
        (expectedProcess P u t) ∂(timeMeasure T) := by
    have ip1 := integrable_runningQuadForm_prod' hw.memDetLinfty_Q hw.memDetLinfty_S1
      hw.memDetLinfty_S2 hw.memDetLinfty_R11 hw.memDetLinfty_R12 hw.memDetLinfty_R22 hY hZ hu
    have ip2 : Integrable (fun p : ℝ≥0 × Ω ↦ runningQuadForm (w.Q (p.1 : ℝ)) (w.S1 (p.1 : ℝ))
        (w.S2 (p.1 : ℝ)) (w.R11 (p.1 : ℝ)) (w.R12 (p.1 : ℝ)) (w.R22 (p.1 : ℝ))
        (Y p.1 p.2 - expectedProcess P Y p.1) (Z p.1 p.2 - expectedProcess P Z p.1)
        (u p.1 p.2 - expectedProcess P u p.1)) ((timeMeasure T).prod P) := by
      simpa only [Pi.sub_apply] using integrable_runningQuadForm_prod' hw.memDetLinfty_Q
        hw.memDetLinfty_S1 hw.memDetLinfty_S2 hw.memDetLinfty_R11 hw.memDetLinfty_R12
        hw.memDetLinfty_R22 hYf hZf huf
    have it := integrable_runningQuadForm_time hw.memDetLinfty_Q hw.memDetLinfty_S1
      hw.memDetLinfty_S2 hw.memDetLinfty_R11 hw.memDetLinfty_R12 hw.memDetLinfty_R22 hY hZ hu
    rw [integral_prod _ ip1, integral_prod _ ip2, ← integral_add ip2.integral_prod_left it]
    refine integral_congr_ae (((ae_memLp_two_of_memProgressiveL2 hY).and
      ((ae_memLp_two_of_memProgressiveL2 hZ).and (ae_memLp_two_of_memProgressiveL2 hu))).mono
      fun t ⟨hYt, hZt, hut⟩ ↦ ?_)
    dsimp only
    have hsp {U Z' : Ω → EuclideanSpace ℝ (Fin n)} {V : Ω → EuclideanSpace ℝ (Fin m)}
        (hU : MemLp U 2 P) (hZ' : MemLp Z' 2 P) (hV : MemLp V 2 P)
        (Q S1 : Matrix (Fin n) (Fin n) ℝ) (S2 : Matrix (Fin n) (Fin m) ℝ)
        (R11 : Matrix (Fin n) (Fin n) ℝ) (R12 : Matrix (Fin n) (Fin m) ℝ)
        (R22 : Matrix (Fin m) (Fin m) ℝ) :
        ∫ ω, runningQuadForm Q S1 S2 R11 R12 R22 (U ω) (Z' ω) (V ω) ∂P =
          ∫ ω, ⟪matVecMul Q (U ω), U ω⟫_ℝ ∂P + 2 * ∫ ω, ⟪matVecMul S1 (Z' ω), U ω⟫_ℝ ∂P +
          2 * ∫ ω, ⟪matVecMul S2 (V ω), U ω⟫_ℝ ∂P + ∫ ω, ⟪matVecMul R11 (Z' ω), Z' ω⟫_ℝ ∂P +
          2 * ∫ ω, ⟪matVecMul R12 (V ω), Z' ω⟫_ℝ ∂P + ∫ ω, ⟪matVecMul R22 (V ω), V ω⟫_ℝ ∂P := by
      have iQ : Integrable (fun ω ↦ ⟪matVecMul Q (U ω), U ω⟫_ℝ) P :=
        (memLp_matVecMul Q hU).integrable_inner (𝕜 := ℝ) hU
      have iS1 : Integrable (fun ω ↦ 2 * ⟪matVecMul S1 (Z' ω), U ω⟫_ℝ) P :=
        ((memLp_matVecMul S1 hZ').integrable_inner (𝕜 := ℝ) hU).const_mul 2
      have iS2 : Integrable (fun ω ↦ 2 * ⟪matVecMul S2 (V ω), U ω⟫_ℝ) P :=
        ((memLp_matVecMul S2 hV).integrable_inner (𝕜 := ℝ) hU).const_mul 2
      have iR11 : Integrable (fun ω ↦ ⟪matVecMul R11 (Z' ω), Z' ω⟫_ℝ) P :=
        (memLp_matVecMul R11 hZ').integrable_inner (𝕜 := ℝ) hZ'
      have iR12 : Integrable (fun ω ↦ 2 * ⟪matVecMul R12 (V ω), Z' ω⟫_ℝ) P :=
        ((memLp_matVecMul R12 hV).integrable_inner (𝕜 := ℝ) hZ').const_mul 2
      have iR22 : Integrable (fun ω ↦ ⟪matVecMul R22 (V ω), V ω⟫_ℝ) P :=
        (memLp_matVecMul R22 hV).integrable_inner (𝕜 := ℝ) hV
      have is1 : Integrable (fun ω ↦ ⟪matVecMul Q (U ω), U ω⟫_ℝ +
          2 * ⟪matVecMul S1 (Z' ω), U ω⟫_ℝ) P := iQ.add iS1
      have is2 : Integrable (fun ω ↦ ⟪matVecMul Q (U ω), U ω⟫_ℝ +
          2 * ⟪matVecMul S1 (Z' ω), U ω⟫_ℝ + 2 * ⟪matVecMul S2 (V ω), U ω⟫_ℝ) P := is1.add iS2
      have is3 : Integrable (fun ω ↦ ⟪matVecMul Q (U ω), U ω⟫_ℝ +
          2 * ⟪matVecMul S1 (Z' ω), U ω⟫_ℝ + 2 * ⟪matVecMul S2 (V ω), U ω⟫_ℝ +
          ⟪matVecMul R11 (Z' ω), Z' ω⟫_ℝ) P := is2.add iR11
      have is4 : Integrable (fun ω ↦ ⟪matVecMul Q (U ω), U ω⟫_ℝ +
          2 * ⟪matVecMul S1 (Z' ω), U ω⟫_ℝ + 2 * ⟪matVecMul S2 (V ω), U ω⟫_ℝ +
          ⟪matVecMul R11 (Z' ω), Z' ω⟫_ℝ + 2 * ⟪matVecMul R12 (V ω), Z' ω⟫_ℝ) P := is3.add iR12
      simp_rw [runningQuadForm_def]
      rw [integral_add is4 iR22, integral_add is3 iR12, integral_add is2 iR11,
        integral_add is1 iS2, integral_add iQ iS1, integral_const_mul, integral_const_mul,
        integral_const_mul]
    have hYt_f : MemLp (fun ω ↦ Y t ω - expectedProcess P Y t) 2 P := hYt.sub (memLp_const _)
    have hZt_f : MemLp (fun ω ↦ Z t ω - expectedProcess P Z t) 2 P := hZt.sub (memLp_const _)
    have hut_f : MemLp (fun ω ↦ u t ω - expectedProcess P u t) 2 P := hut.sub (memLp_const _)
    rw [hsp hYt hZt hut (w.Q t) (w.S1 t) (w.S2 t) (w.R11 t) (w.R12 t) (w.R22 t),
      hsp hYt_f hZt_f hut_f (w.Q t) (w.S1 t) (w.S2 t) (w.R11 t) (w.R12 t) (w.R22 t),
      integral_inner_matVecMul_fluct_at (w.Q t) hYt hYt,
      integral_inner_matVecMul_fluct_at (w.S1 t) hZt hYt,
      integral_inner_matVecMul_fluct_at (w.S2 t) hut hYt,
      integral_inner_matVecMul_fluct_at (w.R11 t) hZt hZt,
      integral_inner_matVecMul_fluct_at (w.R12 t) hut hZt,
      integral_inner_matVecMul_fluct_at (w.R22 t) hut hut]
    simp only [runningQuadForm_def, ← expectedProcess_apply]; ring
  have it_sum : ∫ t, runningQuadForm (w.Q (t : ℝ)) (w.S1 (t : ℝ)) (w.S2 (t : ℝ)) (w.R11 (t : ℝ))
        (w.R12 (t : ℝ)) (w.R22 (t : ℝ)) (expectedProcess P Y t) (expectedProcess P Z t)
        (expectedProcess P u t) ∂(timeMeasure T) +
      ∫ t, runningQuadForm (w.QHat (t : ℝ)) (w.S1Hat (t : ℝ)) (w.S2Hat (t : ℝ)) (w.R11Hat (t : ℝ))
        (w.R12Hat (t : ℝ)) (w.R22Hat (t : ℝ)) (expectedProcess P Y t) (expectedProcess P Z t)
        (expectedProcess P u t) ∂(timeMeasure T) =
      ∫ t, runningQuadForm (w.QTilde (t : ℝ)) (w.S1Tilde (t : ℝ)) (w.S2Tilde (t : ℝ))
        (w.R11Tilde (t : ℝ)) (w.R12Tilde (t : ℝ)) (w.R22Tilde (t : ℝ)) (expectedProcess P Y t)
        (expectedProcess P Z t) (expectedProcess P u t) ∂(timeMeasure T) := by
    have it1 := integrable_runningQuadForm_time hw.memDetLinfty_Q hw.memDetLinfty_S1
      hw.memDetLinfty_S2 hw.memDetLinfty_R11 hw.memDetLinfty_R12 hw.memDetLinfty_R22 hY hZ hu
    have it2 := integrable_runningQuadForm_time hw.memDetLinfty_QHat hw.memDetLinfty_S1Hat
      hw.memDetLinfty_S2Hat hw.memDetLinfty_R11Hat hw.memDetLinfty_R12Hat hw.memDetLinfty_R22Hat
      hY hZ hu
    rw [← integral_add it1 it2]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [runningQuadForm_def, MeanFieldWeights.QTilde_apply, MeanFieldWeights.S1Tilde_apply,
      MeanFieldWeights.S2Tilde_apply, MeanFieldWeights.R11Tilde_apply,
      MeanFieldWeights.R12Tilde_apply, MeanFieldWeights.R22Tilde_apply, add_matVecMul,
      inner_add_left]; ring
  rw [quadraticCostOfTriple_def, hG, hdiff_p]
  simp only [MeanFieldWeights.GTilde_def, add_matVecMul, inner_add_left]; linarith

/-- Pointwise Schur-complement shift identity for `runningQuadForm` with `Q = 0`. -/
theorem runningQuadForm_schur_shift {S₁ : Matrix (Fin n) (Fin n) ℝ}
    {S₂ : Matrix (Fin n) (Fin m) ℝ} {R₁₁ : Matrix (Fin n) (Fin n) ℝ}
    {R₁₂ : Matrix (Fin n) (Fin m) ℝ} {R₂₂ : Matrix (Fin m) (Fin m) ℝ}
    (hR22_symm : R₂₂.IsSymm) (hR22_unit : IsUnit R₂₂) (y z : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin m)) :
    runningQuadForm 0 S₁ S₂ R₁₁ R₁₂ R₂₂ y z (u₀ - matVecMul (R₂₂⁻¹ * R₁₂ᵀ) z) =
      runningQuadForm 0 (S₁ - S₂ * (R₂₂⁻¹ * R₁₂ᵀ)) S₂ (R₁₁ - R₁₂ * (R₂₂⁻¹ * R₁₂ᵀ)) 0 R₂₂
        y z u₀ := by
  set K := R₂₂⁻¹ * R₁₂ᵀ
  have hd : IsUnit R₂₂.det := (Matrix.isUnit_iff_isUnit_det R₂₂).mp hR22_unit
  have hR22K : R₂₂ * K = R₁₂ᵀ := by
    dsimp only [K]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul]
  have hKR22K : Kᵀ * R₂₂ * K = R₁₂ * K := by
    dsimp only [K]
    rw [Matrix.mul_assoc Kᵀ R₂₂, hR22K, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, show R₂₂ᵀ = R₂₂ from hR22_symm.eq, Matrix.mul_assoc]
  have h1 : ⟪matVecMul R₂₂ u₀, matVecMul K z⟫_ℝ = ⟪matVecMul R₁₂ u₀, z⟫_ℝ := by
    rw [inner_matVecMul_symm hR22_symm, matVecMul_matVecMul, hR22K,
      ← inner_matVecMul_left R₁₂ u₀ z]
  have h2 : ⟪matVecMul R₂₂ (matVecMul K z), u₀⟫_ℝ = ⟪matVecMul R₁₂ u₀, z⟫_ℝ := by
    rw [matVecMul_matVecMul, hR22K, inner_matVecMul_left, Matrix.transpose_transpose,
      real_inner_comm]
  have h3 : ⟪matVecMul R₂₂ (matVecMul K z), matVecMul K z⟫_ℝ = ⟪matVecMul (R₁₂ * K) z, z⟫_ℝ := by
    rw [inner_matVecMul_left, inner_matVecMul_left, real_inner_comm, matVecMul_matVecMul,
      matVecMul_matVecMul, show R₂₂ᵀ = R₂₂ from hR22_symm.eq, hKR22K]
  simp only [runningQuadForm_def, zero_matVecMul, inner_zero_left, zero_add, matVecMul_sub,
    sub_matVecMul, inner_sub_left, inner_sub_right]
  rw [h1, h2, h3, matVecMul_matVecMul, matVecMul_matVecMul]; ring

end Helpers

/-! ### 2. Equivalent Cost Functional Family `J_h` (`\eqref{eq:equicoeff}`, `\eqref{eq:equi}`) -/

section EquivCostFunctional

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Transformed weighting matrices `w_h` (`\eqref{eq:equicoeff}`, `lines 1332–1333` of `main.tex`),
generalized from `G = \widetilde{G} = Q = \widetilde{Q} = 0` to arbitrary `w`. -/
def equivWeights (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ) : MeanFieldWeights n m where
  G := w.G + H 0
  GHat := w.GHat + HTilde 0 - H 0
  Q := fun t ↦ w.Q t + H' t + H t * c.A t + (c.A t)ᵀ * H t
  QHat := fun t ↦ w.QHat t +
    (HTilde' t + HTilde t * c.ATilde t + (c.ATilde t)ᵀ * HTilde t) -
    (H' t + H t * c.A t + (c.A t)ᵀ * H t)
  S1 := fun t ↦ w.S1 t + H t * c.C t
  S1Hat := fun t ↦ w.S1Hat t + HTilde t * c.CTilde t - H t * c.C t
  S2 := fun t ↦ w.S2 t + H t * c.B t
  S2Hat := fun t ↦ w.S2Hat t + HTilde t * c.BTilde t - H t * c.B t
  R11 := fun t ↦ w.R11 t + H t
  R11Hat := w.R11Hat
  R12 := w.R12
  R12Hat := w.R12Hat
  R22 := w.R22
  R22Hat := w.R22Hat

/-- Definitional expansion of `equivWeights`. -/
theorem equivWeights_def (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    equivWeights c w H H' HTilde HTilde' =
      ⟨w.G + H 0, w.GHat + HTilde 0 - H 0,
        fun t ↦ w.Q t + H' t + H t * c.A t + (c.A t)ᵀ * H t,
        fun t ↦ w.QHat t + (HTilde' t + HTilde t * c.ATilde t + (c.ATilde t)ᵀ * HTilde t) -
          (H' t + H t * c.A t + (c.A t)ᵀ * H t),
        fun t ↦ w.S1 t + H t * c.C t, fun t ↦ w.S1Hat t + HTilde t * c.CTilde t - H t * c.C t,
        fun t ↦ w.S2 t + H t * c.B t, fun t ↦ w.S2Hat t + HTilde t * c.BTilde t - H t * c.B t,
        fun t ↦ w.R11 t + H t, w.R11Hat, w.R12, w.R12Hat, w.R22, w.R22Hat⟩ := by rfl

@[simp] theorem equivWeights_G (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (equivWeights c w H H' HTilde HTilde').G = w.G + H 0 := by rfl
@[simp] theorem equivWeights_GTilde (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (equivWeights c w H H' HTilde HTilde').GTilde = w.GTilde + HTilde 0 := by
  ext i j; simp [MeanFieldWeights.GTilde_def, equivWeights_def]; ring
@[simp] theorem equivWeights_Q (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (equivWeights c w H H' HTilde HTilde').Q t = w.Q t + H' t + H t * c.A t + (c.A t)ᵀ * H t :=
  by rfl
theorem equivWeights_QTilde (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (equivWeights c w H H' HTilde HTilde').QTilde t =
      w.QTilde t + HTilde' t + HTilde t * c.ATilde t + (c.ATilde t)ᵀ * HTilde t := by
  rw [MeanFieldWeights.QTilde_apply, equivWeights_def, MeanFieldWeights.QTilde_apply]; dsimp; abel
@[simp] theorem equivWeights_S1 (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (equivWeights c w H H' HTilde HTilde').S1 t = w.S1 t + H t * c.C t := by rfl
theorem equivWeights_S1Tilde (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (equivWeights c w H H' HTilde HTilde').S1Tilde t = w.S1Tilde t + HTilde t * c.CTilde t := by
  rw [MeanFieldWeights.S1Tilde_apply, equivWeights_def, MeanFieldWeights.S1Tilde_apply]; dsimp; abel
@[simp] theorem equivWeights_S2 (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (equivWeights c w H H' HTilde HTilde').S2 t = w.S2 t + H t * c.B t := by rfl
theorem equivWeights_S2Tilde (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (equivWeights c w H H' HTilde HTilde').S2Tilde t = w.S2Tilde t + HTilde t * c.BTilde t := by
  rw [MeanFieldWeights.S2Tilde_apply, equivWeights_def, MeanFieldWeights.S2Tilde_apply]; dsimp; abel
@[simp] theorem equivWeights_R11 (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (equivWeights c w H H' HTilde HTilde').R11 t = w.R11 t + H t := by rfl
theorem equivWeights_R11Tilde (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (equivWeights c w H H' HTilde HTilde').R11Tilde t = w.R11Tilde t + H t := by
  rw [MeanFieldWeights.R11Tilde_apply, equivWeights_def, MeanFieldWeights.R11Tilde_apply]
  dsimp; abel
@[simp] theorem equivWeights_R12 (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (equivWeights c w H H' HTilde HTilde').R12 = w.R12 := by rfl
@[simp] theorem equivWeights_R12Tilde (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (equivWeights c w H H' HTilde HTilde').R12Tilde = w.R12Tilde := by
  ext t i j; simp [MeanFieldWeights.R12Tilde_apply, equivWeights_def]
@[simp] theorem equivWeights_R22 (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (equivWeights c w H H' HTilde HTilde').R22 = w.R22 := by rfl
@[simp] theorem equivWeights_R22Tilde (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (equivWeights c w H H' HTilde HTilde').R22Tilde = w.R22Tilde := by
  ext t i j; simp [MeanFieldWeights.R22Tilde_apply, equivWeights_def]

/-- Shifted nonhomogeneous linear cost terms `nh_h` (`\eqref{eq:equicoeff}`, `line 1334` of
`main.tex`), updating `q ↦ q + H f + (\widetilde{H} - H) \mathbb{E}[f]`. -/
def equivNonhomog (P : Measure Ω) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) (H HTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    NonhomogTerms Ω n m where
  g := nh.g
  q := fun t ω ↦ nh.q t ω + matVecMul (H (t : ℝ)) (f t ω) +
    matVecMul (HTilde (t : ℝ) - H (t : ℝ)) (expectedProcess P f t)
  rho1 := nh.rho1
  rho2 := nh.rho2

/-- Definitional expansion of `equivNonhomog`. -/
theorem equivNonhomog_def (P : Measure Ω) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) (H HTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    equivNonhomog P f nh H HTilde =
      ⟨nh.g, fun t ω ↦ nh.q t ω + matVecMul (H (t : ℝ)) (f t ω) +
        matVecMul (HTilde (t : ℝ) - H (t : ℝ)) (expectedProcess P f t), nh.rho1, nh.rho2⟩ := by
  rfl

@[simp] theorem equivNonhomog_zero (P : Measure Ω) (H HTilde : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    equivNonhomog P (0 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (0 : NonhomogTerms Ω n m) H HTilde =
      0 := by
  ext <;> simp [equivNonhomog_def, expectedProcess_apply]

/-- Equivalent cost functional $J_h(\zeta; u)$ (`\eqref{eq:equicoeff}`–`\eqref{eq:equi}`,
`lines 1337–1353` of `main.tex`). -/
def equivCostFunctional (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (ζ : Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) : ℝ :=
  costFunctional hSW T c (equivWeights c w H H' HTilde HTilde') f
    (equivNonhomog P f nh H HTilde) ζ u

/-- Definitional expansion of `equivCostFunctional`. -/
theorem equivCostFunctional_def (hSW : IsStandardWienerFiltration ℱ W P) (T : ℝ≥0)
    (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m) (f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (nh : NonhomogTerms Ω n m) (H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (ζ : Ω → EuclideanSpace ℝ (Fin n)) (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) :
    equivCostFunctional hSW T c w f nh H H' HTilde HTilde' ζ u =
      costFunctional hSW T c (equivWeights c w H H' HTilde HTilde') f
        (equivNonhomog P f nh H HTilde) ζ u := by rfl

/-- Preservation of `IsBoundedSymmWeights` under `equivWeights`. -/
theorem isBoundedSymmWeights_equivWeights {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hH_ac : AbsolutelyContinuousOnInterval H 0 T)
    (hH_symm : ∀ t ∈ Icc (0 : ℝ) T, (H t).IsSymm) (hH' : MemDetLinfty T H')
    (hH_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt H (H' t) t)
    (hHT_ac : AbsolutelyContinuousOnInterval HTilde 0 T)
    (hHT_symm : ∀ t ∈ Icc (0 : ℝ) T, (HTilde t).IsSymm) (hHT' : MemDetLinfty T HTilde')
    (hHT_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt HTilde (HTilde' t) t) :
    IsBoundedSymmWeights T (equivWeights c w H H' HTilde HTilde') := by
  have hH_m := memDetLinfty_of_ac_mat hH_ac; have hHT_m := memDetLinfty_of_ac_mat hHT_ac
  have hH'_s := ae_isSymm_deriv_of_ac hH_symm hH_deriv
  have hHT'_s := ae_isSymm_deriv_of_ac hHT_symm hHT_deriv
  have hmem : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), t ∈ Icc (0 : ℝ) T :=
    ae_restrict_mem measurableSet_Icc
  have hQ_s : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ((equivWeights c w H H' HTilde HTilde').Q t).IsSymm := by
    filter_upwards [hw.ae_isSymm_Q, hH'_s, hmem] with t hQt hH't ht
    simpa only [equivWeights_Q, add_assoc] using
      (hQt.add hH't).add (isSymm_transpose_mul_add (hH_symm t ht))
  have hQH_s : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ((equivWeights c w H H' HTilde HTilde').QHat t).IsSymm := by
    filter_upwards [hw.ae_isSymm_QHat, hH'_s, hHT'_s, hmem] with t hQHt hH't hHT't ht
    simpa only [equivWeights, add_assoc] using
      (hQHt.add (hHT't.add (isSymm_transpose_mul_add (A := c.ATilde t) (hHT_symm t ht)))).sub
        (hH't.add (isSymm_transpose_mul_add (A := c.A t) (hH_symm t ht)))
  have hR11_s : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ((equivWeights c w H H' HTilde HTilde').R11 t).IsSymm := by
    filter_upwards [hw.ae_isSymm_R11, hmem] with t hRt ht; exact hRt.add (hH_symm t ht)
  exact ⟨hw.isSymm_G.add (hH_symm 0 ⟨le_rfl, T.coe_nonneg⟩),
    (hw.isSymm_GHat.add (hHT_symm 0 ⟨le_rfl, T.coe_nonneg⟩)).sub
      (hH_symm 0 ⟨le_rfl, T.coe_nonneg⟩),
    ((hw.memDetLinfty_Q.add hH').add (hH_m.mul hc.1)).add (hc.1.transpose.mul hH_m), hQ_s,
    (hw.memDetLinfty_QHat.add ((hHT'.add (hHT_m.mul hc.memDetLinfty_ATilde)).add
      (hc.memDetLinfty_ATilde.transpose.mul hHT_m))).sub
      ((hH'.add (hH_m.mul hc.1)).add (hc.1.transpose.mul hH_m)), hQH_s,
    hw.memDetLinfty_S1.add (hH_m.mul hc.2.2.2.2.1),
    (hw.memDetLinfty_S1Hat.add (hHT_m.mul hc.memDetLinfty_CTilde)).sub (hH_m.mul hc.2.2.2.2.1),
    hw.memDetLinfty_S2.add (hH_m.mul hc.2.2.1),
    (hw.memDetLinfty_S2Hat.add (hHT_m.mul hc.memDetLinfty_BTilde)).sub (hH_m.mul hc.2.2.1),
    hw.memDetLinfty_R11.add hH_m, hR11_s, hw.memDetLinfty_R11Hat, hw.ae_isSymm_R11Hat,
    hw.memDetLinfty_R12, hw.memDetLinfty_R12Hat, hw.memDetLinfty_R22, hw.ae_isSymm_R22,
    hw.memDetLinfty_R22Hat, hw.ae_isSymm_R22Hat⟩

/-- Preservation of `IsAssumptionA2` under `(equivWeights, equivNonhomog)`. -/
theorem isAssumptionA2_equiv [IsProbabilityMeasure P] {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {nh : NonhomogTerms Ω n m} {H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hH_ac : AbsolutelyContinuousOnInterval H 0 T)
    (hH_symm : ∀ t ∈ Icc (0 : ℝ) T, (H t).IsSymm) (hH' : MemDetLinfty T H')
    (hH_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt H (H' t) t)
    (hHT_ac : AbsolutelyContinuousOnInterval HTilde 0 T)
    (hHT_symm : ∀ t ∈ Icc (0 : ℝ) T, (HTilde t).IsSymm) (hHT' : MemDetLinfty T HTilde')
    (hHT_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt HTilde (HTilde' t) t) :
    IsAssumptionA2 ℱ P T (equivWeights c w H H' HTilde HTilde') (equivNonhomog P f nh H HTilde) :=
  ⟨isBoundedSymmWeights_equivWeights hc.1 hnh.1 hH_ac hH_symm hH' hH_deriv hHT_ac hHT_symm hHT'
      hHT_deriv,
    hnh.2.1,
    (hnh.2.2.1.add (hc.2.matVecMul (memDetLinfty_of_ac_mat hH_ac))).add
      (hc.2.expectedProcess.matVecMul
        ((memDetLinfty_of_ac_mat hHT_ac).sub (memDetLinfty_of_ac_mat hH_ac))),
    hnh.2.2.2.1, hnh.2.2.2.2⟩

private lemma quadraticCostOfTriple_eq_equiv [IsProbabilityMeasure P]
    (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    {nh : NonhomogTerms Ω n m} {ζ : Ω → EuclideanSpace ℝ (Fin n)}
    {Y Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hu : MemProgressiveL2 ℱ P T u) (hsol : IsStateBSDESol hSW.isFilteredPreBrownian T c f ζ u Y Z)
    (hH_ac : AbsolutelyContinuousOnInterval H 0 T)
    (hH_symm : ∀ t ∈ Icc (0 : ℝ) T, (H t).IsSymm) (hH' : MemDetLinfty T H')
    (hH_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt H (H' t) t)
    (hHT_ac : AbsolutelyContinuousOnInterval HTilde 0 T)
    (hHT_symm : ∀ t ∈ Icc (0 : ℝ) T, (HTilde t).IsSymm) (hHT' : MemDetLinfty T HTilde')
    (hHT_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt HTilde (HTilde' t) t) :
    quadraticCostOfTriple P T w nh Y Z u =
      quadraticCostOfTriple P T (equivWeights c w H H' HTilde HTilde')
          (equivNonhomog P f nh H HTilde) Y Z u -
        (1 / 2 : ℝ) * ∫ ω, (⟪matVecMul (H T) (ζ ω - ∫ ω', ζ ω' ∂P), ζ ω - ∫ ω', ζ ω' ∂P⟫_ℝ +
          ⟪matVecMul (HTilde T) (∫ ω', ζ ω' ∂P), ∫ ω', ζ ω' ∂P⟫_ℝ) ∂P := by
  have hH_m := memDetLinfty_of_ac_mat hH_ac; have hHT_m := memDetLinfty_of_ac_mat hHT_ac
  have hY := hsol.1.memProgressiveL2; have hZ := hsol.2.1; have hY0 := hsol.1.memAtTimeL2 zero_le
  have hwh := isBoundedSymmWeights_equivWeights hc.1 hnh.1 hH_ac hH_symm hH' hH_deriv hHT_ac
    hHT_symm hHT' hHT_deriv
  obtain ⟨Y₀, hY_ito⟩ := hsol.2.2.2
  let bMean : ℝ≥0 → EuclideanSpace ℝ (Fin n) := fun t ↦
    matVecMul (c.ATilde t) (expectedProcess P Y t) +
      matVecMul (c.CTilde t) (expectedProcess P Z t) +
      matVecMul (c.BTilde t) (expectedProcess P u t) + expectedProcess P f t
  let bFluct : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦
    matVecMul (c.A t) (Y t ω - expectedProcess P Y t) +
      matVecMul (c.C t) (Z t ω - expectedProcess P Z t) +
      matVecMul (c.B t) (u t ω - expectedProcess P u t) + (f t ω - expectedProcess P f t)
  have hbMean : MemProgressiveL2 ℱ P T (fun t _ ↦ bMean t) :=
    (((hY.expectedProcess.matVecMul hc.1.memDetLinfty_ATilde).add
      (hZ.expectedProcess.matVecMul hc.1.memDetLinfty_CTilde)).add
      (hu.expectedProcess.matVecMul hc.1.memDetLinfty_BTilde)).add hc.2.expectedProcess
  have hbFluct : MemProgressiveL2 ℱ P T bFluct :=
    ((((hY.sub hY.expectedProcess).matVecMul hc.1.1).add
      ((hZ.sub hZ.expectedProcess).matVecMul hc.1.2.2.2.2.1)).add
      ((hu.sub hu.expectedProcess).matVecMul hc.1.2.2.1)).add (hc.2.sub hc.2.expectedProcess)
  have hEY_ito : IsVecItoProcessOn hSW.isFilteredPreBrownian T (fun _ ↦ ∫ ω, Y₀ ω ∂P)
      (fun t _ ↦ bMean t) 0 (fun t _ ↦ expectedProcess P Y t) := by
    have hE0 := isVecItoProcessOn_expectedProcess hSW.ae_continuous hY_ito
    refine hE0.congr hE0.memAtTimeL2_init .rfl hbMean ?_ hE0.memProgressiveL2_diffusion .rfl
      hE0.isProgMeasurableOn hE0.ae_continuousOn fun _ _ ↦ .rfl
    exact (Measure.quasiMeasurePreserving_fst.ae
      (expectedProcess_meanFieldBSDEDrift_ae hc hY hZ hu)).mono fun p hp ↦ by
      dsimp only [Function.uncurry]; exact hp
  have hYf_ito : IsVecItoProcessOn hSW.isFilteredPreBrownian T (fun ω ↦ Y₀ ω - ∫ ω', Y₀ ω' ∂P)
      bFluct Z (fun t ω ↦ Y t ω - expectedProcess P Y t) := by
    have hsub := hY_ito.sub hSW.ae_continuous hEY_ito
    refine hsub.congr hsub.memAtTimeL2_init .rfl hbFluct ?_ hZ
      (.of_forall fun p ↦ by simp [Function.uncurry])
      (hY.sub hY.expectedProcess).1 hsub.ae_continuousOn fun _ _ ↦ .rfl
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_mem_Ioc T)] with p _
    simp only [Function.uncurry, Pi.sub_apply, meanFieldBSDEDrift_apply, stateBSDEInhomog_apply,
      bMean, bFluct, MeanFieldCoeffs.ATilde_apply, MeanFieldCoeffs.BTilde_apply,
      MeanFieldCoeffs.CTilde_apply, add_matVecMul, matVecMul_sub]; abel
  have hito_f := hYf_ito.integral_inner_matVecMul_eq hSW.ae_continuous hYf_ito hH_ac hH' hH_deriv
    le_rfl
  have hito_m := hEY_ito.integral_inner_matVecMul_eq hSW.ae_continuous hEY_ito hHT_ac hHT' hHT_deriv
    le_rfl
  simp only [Pi.zero_apply, matVecMul_zero, inner_zero_left, add_zero] at hito_m
  have hET : expectedProcess P Y T = ∫ ω', ζ ω' ∂P := by
    simp only [expectedProcess_apply]; exact integral_congr_ae hsol.2.2.1
  have hE0 : ∫ ω', Y₀ ω' ∂P = expectedProcess P Y 0 := by
    simp only [expectedProcess_apply]; exact (integral_congr_ae (hY_ito.zero_ae_eq
      hSW.ae_continuous)).symm
  have hT_f : ∫ ω, ⟪matVecMul (H T) (Y T ω - expectedProcess P Y T),
        Y T ω - expectedProcess P Y T⟫_ℝ ∂P =
      ∫ ω, ⟪matVecMul (H T) (ζ ω - ∫ ω', ζ ω' ∂P), ζ ω - ∫ ω', ζ ω' ∂P⟫_ℝ ∂P :=
    integral_congr_ae (hsol.2.2.1.mono fun ω hω ↦ by dsimp only; rw [hω, hET])
  have h0_f : ∫ ω, ⟪matVecMul (H 0) (Y₀ ω - ∫ ω', Y₀ ω' ∂P), Y₀ ω - ∫ ω', Y₀ ω' ∂P⟫_ℝ ∂P =
      ∫ ω, ⟪matVecMul (H 0) (Y 0 ω - expectedProcess P Y 0),
        Y 0 ω - expectedProcess P Y 0⟫_ℝ ∂P :=
    integral_congr_ae ((hY_ito.zero_ae_eq hSW.ae_continuous).mono fun ω hω ↦ by
      dsimp only; rw [← hω, hE0])
  have hT_m : ∫ _ : Ω, ⟪matVecMul (HTilde T) (expectedProcess P Y T),
        expectedProcess P Y T⟫_ℝ ∂P =
      ∫ _ : Ω, ⟪matVecMul (HTilde T) (∫ ω', ζ ω' ∂P), ∫ ω', ζ ω' ∂P⟫_ℝ ∂P := by rw [hET]
  have h0_m : ∫ _ : Ω, ⟪matVecMul (HTilde 0) (∫ ω', Y₀ ω' ∂P), ∫ ω', Y₀ ω' ∂P⟫_ℝ ∂P =
      ⟪matVecMul (HTilde 0) (expectedProcess P Y 0), expectedProcess P Y 0⟫_ℝ := by
    rw [hE0, integral_const, probReal_univ, smul_eq_mul, one_mul]
  let Yf := fun t ω ↦ Y t ω - expectedProcess P Y t
  let Zf := fun t ω ↦ Z t ω - expectedProcess P Z t
  let uf := fun t ω ↦ u t ω - expectedProcess P u t
  let ff := fun t ω ↦ f t ω - expectedProcess P f t
  have hYf := hY.sub hY.expectedProcess; have hZf := hZ.sub hZ.expectedProcess
  have huf := hu.sub hu.expectedProcess; have hff := hc.2.sub hc.2.expectedProcess
  let wh := equivWeights c w H H' HTilde HTilde'
  have ip_h := integrable_runningQuadForm_prod' hwh.memDetLinfty_Q hwh.memDetLinfty_S1
    hwh.memDetLinfty_S2 hwh.memDetLinfty_R11 hwh.memDetLinfty_R12 hwh.memDetLinfty_R22 hYf hZf huf
  have ip_w := integrable_runningQuadForm_prod' hnh.1.memDetLinfty_Q hnh.1.memDetLinfty_S1
    hnh.1.memDetLinfty_S2 hnh.1.memDetLinfty_R11 hnh.1.memDetLinfty_R12 hnh.1.memDetLinfty_R22
    hYf hZf huf
  have it_h := integrable_runningQuadForm_time hwh.memDetLinfty_QTilde hwh.memDetLinfty_S1Tilde
    hwh.memDetLinfty_S2Tilde hwh.memDetLinfty_R11Tilde hwh.memDetLinfty_R12Tilde
    hwh.memDetLinfty_R22Tilde hY hZ hu
  have it_w := integrable_runningQuadForm_time hnh.1.memDetLinfty_QTilde hnh.1.memDetLinfty_S1Tilde
    hnh.1.memDetLinfty_S2Tilde hnh.1.memDetLinfty_R11Tilde hnh.1.memDetLinfty_R12Tilde
    hnh.1.memDetLinfty_R22Tilde hY hZ hu
  have hRHS_f : ∫ p, (runningQuadForm (wh.Q p.1) (wh.S1 p.1) (wh.S2 p.1) (wh.R11 p.1) (wh.R12 p.1)
        (wh.R22 p.1) (Yf p.1 p.2) (Zf p.1 p.2) (uf p.1 p.2) -
        runningQuadForm (w.Q p.1) (w.S1 p.1) (w.S2 p.1) (w.R11 p.1) (w.R12 p.1) (w.R22 p.1)
        (Yf p.1 p.2) (Zf p.1 p.2) (uf p.1 p.2)) ∂((timeMeasure T).prod P) +
      2 * ∫ p, ⟪matVecMul (H p.1) (ff p.1 p.2), Yf p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) +
      ∫ t, ⟪matVecMul (H t) (expectedProcess P Z t), expectedProcess P Z t⟫_ℝ ∂(timeMeasure T) =
      ∫ p, (⟪matVecMul (H' p.1) (Yf p.1 p.2), Yf p.1 p.2⟫_ℝ +
        ⟪matVecMul (H p.1) (bFluct p.1 p.2), Yf p.1 p.2⟫_ℝ +
        ⟪matVecMul (H p.1) (Yf p.1 p.2), bFluct p.1 p.2⟫_ℝ +
        ⟪matVecMul (H p.1) (Z p.1 p.2), Z p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) := by
    have iffY : Integrable (fun p : ℝ≥0 × Ω ↦ 2 * ⟪matVecMul (H p.1) (ff p.1 p.2),
        Yf p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
      ((hff.matVecMul hH_m).2.integrable_inner hYf.2).const_mul 2
    have ip_sub : Integrable (fun p : ℝ≥0 × Ω ↦
        runningQuadForm (wh.Q p.1) (wh.S1 p.1) (wh.S2 p.1) (wh.R11 p.1) (wh.R12 p.1) (wh.R22 p.1)
          (Yf p.1 p.2) (Zf p.1 p.2) (uf p.1 p.2) -
        runningQuadForm (w.Q p.1) (w.S1 p.1) (w.S2 p.1) (w.R11 p.1) (w.R12 p.1) (w.R22 p.1)
          (Yf p.1 p.2) (Zf p.1 p.2) (uf p.1 p.2)) ((timeMeasure T).prod P) := ip_h.sub ip_w
    have hZsp := integral_prod_inner_matVecMul_fluct hH_m hZ hZ
    have hcomb : ∫ p, (runningQuadForm (wh.Q p.1) (wh.S1 p.1) (wh.S2 p.1) (wh.R11 p.1)
          (wh.R12 p.1) (wh.R22 p.1) (Yf p.1 p.2) (Zf p.1 p.2) (uf p.1 p.2) -
          runningQuadForm (w.Q p.1) (w.S1 p.1) (w.S2 p.1) (w.R11 p.1) (w.R12 p.1) (w.R22 p.1)
          (Yf p.1 p.2) (Zf p.1 p.2) (uf p.1 p.2) +
          2 * ⟪matVecMul (H p.1) (ff p.1 p.2), Yf p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) =
        ∫ p, (⟪matVecMul (H' p.1) (Yf p.1 p.2), Yf p.1 p.2⟫_ℝ +
          ⟪matVecMul (H p.1) (bFluct p.1 p.2), Yf p.1 p.2⟫_ℝ +
          ⟪matVecMul (H p.1) (Yf p.1 p.2), bFluct p.1 p.2⟫_ℝ +
          ⟪matVecMul (H p.1) (Zf p.1 p.2), Zf p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) := by
      refine integral_congr_ae
        ((Measure.quasiMeasurePreserving_fst.ae (ae_timeMeasure_mem_Ioc T)).mono fun p hp ↦ ?_)
      have hHs := hH_symm p.1 ⟨p.1.coe_nonneg, hp.2⟩
      have hHsym_b := inner_matVecMul_symm hHs (Yf p.1 p.2) (bFluct p.1 p.2)
      have hHA1 : ⟪matVecMul (H p.1 * c.A p.1) (Yf p.1 p.2), Yf p.1 p.2⟫_ℝ =
          ⟪matVecMul (H p.1) (matVecMul (c.A p.1) (Yf p.1 p.2)), Yf p.1 p.2⟫_ℝ := by
        rw [← matVecMul_matVecMul]
      have hHA2 : ⟪matVecMul ((c.A p.1)ᵀ * H p.1) (Yf p.1 p.2), Yf p.1 p.2⟫_ℝ =
          ⟪matVecMul (H p.1) (matVecMul (c.A p.1) (Yf p.1 p.2)), Yf p.1 p.2⟫_ℝ := by
        rw [← matVecMul_matVecMul, inner_matVecMul_left, Matrix.transpose_transpose,
          inner_matVecMul_symm hHs, real_inner_comm]
      have hHC : ⟪matVecMul (H p.1 * c.C p.1) (Zf p.1 p.2), Yf p.1 p.2⟫_ℝ =
          ⟪matVecMul (H p.1) (matVecMul (c.C p.1) (Zf p.1 p.2)), Yf p.1 p.2⟫_ℝ := by
        rw [← matVecMul_matVecMul]
      have hHB : ⟪matVecMul (H p.1 * c.B p.1) (uf p.1 p.2), Yf p.1 p.2⟫_ℝ =
          ⟪matVecMul (H p.1) (matVecMul (c.B p.1) (uf p.1 p.2)), Yf p.1 p.2⟫_ℝ := by
        rw [← matVecMul_matVecMul]
      have hcomm1 : ∀ v, ⟪Yf p.1 p.2, matVecMul (H p.1) v⟫_ℝ =
          ⟪matVecMul (H p.1) v, Yf p.1 p.2⟫_ℝ := fun v ↦ real_inner_comm _ _
      simp only [wh, equivWeights_Q, equivWeights_S1, equivWeights_S2, equivWeights_R11,
        equivWeights_R12, equivWeights_R22, runningQuadForm_def, add_matVecMul, inner_add_left,
        hHA1, hHA2, hHC, hHB, hHsym_b, bFluct, matVecMul_add, inner_add_right, hcomm1]
      ring
    rw [← integral_const_mul, ← integral_add ip_sub iffY, hcomb]
    have iZfl : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪matVecMul (H p.1) (Zf p.1 p.2), Zf p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) := (hZf.matVecMul hH_m).2.integrable_inner (𝕜 := ℝ) hZf.2
    have iZfull : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪matVecMul (H p.1) (Z p.1 p.2), Z p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) := (hZ.matVecMul hH_m).2.integrable_inner (𝕜 := ℝ) hZ.2
    have iRest : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪matVecMul (H' p.1) (Yf p.1 p.2), Yf p.1 p.2⟫_ℝ +
        ⟪matVecMul (H p.1) (bFluct p.1 p.2), Yf p.1 p.2⟫_ℝ +
        ⟪matVecMul (H p.1) (Yf p.1 p.2), bFluct p.1 p.2⟫_ℝ) ((timeMeasure T).prod P) :=
      (((hYf.matVecMul hH').2.integrable_inner (𝕜 := ℝ) hYf.2).add
        ((hbFluct.matVecMul hH_m).2.integrable_inner (𝕜 := ℝ) hYf.2)).add
        ((hYf.matVecMul hH_m).2.integrable_inner (𝕜 := ℝ) hbFluct.2)
    rw [integral_add iRest iZfull, hZsp, integral_add iRest iZfl]; ring
  have hRHS_m : ∫ t, (runningQuadForm (wh.QTilde t) (wh.S1Tilde t) (wh.S2Tilde t) (wh.R11Tilde t)
        (wh.R12Tilde t) (wh.R22Tilde t) (expectedProcess P Y t) (expectedProcess P Z t)
        (expectedProcess P u t) -
        runningQuadForm (w.QTilde t) (w.S1Tilde t) (w.S2Tilde t) (w.R11Tilde t) (w.R12Tilde t)
        (w.R22Tilde t) (expectedProcess P Y t) (expectedProcess P Z t) (expectedProcess P u t))
        ∂(timeMeasure T) -
      ∫ t, ⟪matVecMul (H t) (expectedProcess P Z t), expectedProcess P Z t⟫_ℝ ∂(timeMeasure T) +
      2 * ∫ t, ⟪matVecMul (HTilde t) (expectedProcess P f t), expectedProcess P Y t⟫_ℝ
        ∂(timeMeasure T) =
      ∫ p, (⟪matVecMul (HTilde' p.1) (expectedProcess P Y p.1), expectedProcess P Y p.1⟫_ℝ +
        ⟪matVecMul (HTilde p.1) (bMean p.1), expectedProcess P Y p.1⟫_ℝ +
        ⟪matVecMul (HTilde p.1) (expectedProcess P Y p.1), bMean p.1⟫_ℝ)
        ∂((timeMeasure T).prod P) := by
    have i_mean : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪matVecMul (HTilde' p.1) (expectedProcess P Y p.1), expectedProcess P Y p.1⟫_ℝ +
        ⟪matVecMul (HTilde p.1) (bMean p.1), expectedProcess P Y p.1⟫_ℝ +
        ⟪matVecMul (HTilde p.1) (expectedProcess P Y p.1), bMean p.1⟫_ℝ)
        ((timeMeasure T).prod P) :=
      (((hY.expectedProcess.matVecMul hHT').2.integrable_inner (𝕜 := ℝ) hY.expectedProcess.2).add
        ((hbMean.matVecMul hHT_m).2.integrable_inner (𝕜 := ℝ) hY.expectedProcess.2)).add
        ((hY.expectedProcess.matVecMul hHT_m).2.integrable_inner (𝕜 := ℝ) hbMean.2)
    rw [integral_prod _ i_mean]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have iEf : Integrable (fun t : ℝ≥0 ↦ 2 * ⟪matVecMul (HTilde t) (expectedProcess P f t),
        expectedProcess P Y t⟫_ℝ) (timeMeasure T) := by
      refine (Integrable.const_mul ?_ 2)
      simpa [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        ((hc.2.expectedProcess.matVecMul hHT_m).2.integrable_inner (𝕜 := ℝ)
          hY.expectedProcess.2).integral_prod_left
    have iHZ : Integrable (fun t : ℝ≥0 ↦ ⟪matVecMul (H t) (expectedProcess P Z t),
        expectedProcess P Z t⟫_ℝ) (timeMeasure T) := by
      simpa [integral_const, probReal_univ, smul_eq_mul, one_mul] using
        ((hZ.expectedProcess.matVecMul hH_m).2.integrable_inner (𝕜 := ℝ)
          hZ.expectedProcess.2).integral_prod_left
    have it_sub : Integrable (fun t : ℝ≥0 ↦
        runningQuadForm (wh.QTilde t) (wh.S1Tilde t) (wh.S2Tilde t) (wh.R11Tilde t)
          (wh.R12Tilde t) (wh.R22Tilde t) (expectedProcess P Y t) (expectedProcess P Z t)
          (expectedProcess P u t) -
        runningQuadForm (w.QTilde t) (w.S1Tilde t) (w.S2Tilde t) (w.R11Tilde t) (w.R12Tilde t)
          (w.R22Tilde t) (expectedProcess P Y t) (expectedProcess P Z t)
          (expectedProcess P u t)) (timeMeasure T) := it_h.sub it_w
    have it_sub2 : Integrable (fun t : ℝ≥0 ↦
        (runningQuadForm (wh.QTilde t) (wh.S1Tilde t) (wh.S2Tilde t) (wh.R11Tilde t)
          (wh.R12Tilde t) (wh.R22Tilde t) (expectedProcess P Y t) (expectedProcess P Z t)
          (expectedProcess P u t) -
        runningQuadForm (w.QTilde t) (w.S1Tilde t) (w.S2Tilde t) (w.R11Tilde t) (w.R12Tilde t)
          (w.R22Tilde t) (expectedProcess P Y t) (expectedProcess P Z t)
          (expectedProcess P u t)) -
        ⟪matVecMul (H t) (expectedProcess P Z t), expectedProcess P Z t⟫_ℝ) (timeMeasure T) :=
      it_sub.sub iHZ
    rw [← integral_sub it_sub iHZ, ← integral_const_mul, ← integral_add it_sub2 iEf]
    refine integral_congr_ae ((ae_timeMeasure_mem_Ioc T).mono fun t ht ↦ ?_)
    have hHTs := hHT_symm t ⟨t.coe_nonneg, ht.2⟩
    have hHTsym_b := inner_matVecMul_symm hHTs (expectedProcess P Y t) (bMean t)
    have hHTA1 : ⟪matVecMul (HTilde t * c.ATilde t) (expectedProcess P Y t),
          expectedProcess P Y t⟫_ℝ =
        ⟪matVecMul (HTilde t) (matVecMul (c.ATilde t) (expectedProcess P Y t)),
          expectedProcess P Y t⟫_ℝ := by
      rw [← matVecMul_matVecMul]
    have hHTA2 : ⟪matVecMul ((c.ATilde t)ᵀ * HTilde t) (expectedProcess P Y t),
          expectedProcess P Y t⟫_ℝ =
        ⟪matVecMul (HTilde t) (matVecMul (c.ATilde t) (expectedProcess P Y t)),
          expectedProcess P Y t⟫_ℝ := by
      rw [← matVecMul_matVecMul, inner_matVecMul_left, Matrix.transpose_transpose,
        inner_matVecMul_symm hHTs, real_inner_comm]
    have hHTC : ⟪matVecMul (HTilde t * c.CTilde t) (expectedProcess P Z t),
          expectedProcess P Y t⟫_ℝ =
        ⟪matVecMul (HTilde t) (matVecMul (c.CTilde t) (expectedProcess P Z t)),
          expectedProcess P Y t⟫_ℝ := by
      rw [← matVecMul_matVecMul]
    have hHTB : ⟪matVecMul (HTilde t * c.BTilde t) (expectedProcess P u t),
          expectedProcess P Y t⟫_ℝ =
        ⟪matVecMul (HTilde t) (matVecMul (c.BTilde t) (expectedProcess P u t)),
          expectedProcess P Y t⟫_ℝ := by
      rw [← matVecMul_matVecMul]
    have hcomm1 : ∀ v, ⟪expectedProcess P Y t, matVecMul (HTilde t) v⟫_ℝ =
        ⟪matVecMul (HTilde t) v, expectedProcess P Y t⟫_ℝ := fun v ↦ real_inner_comm _ _
    simp only [wh, equivWeights_QTilde, equivWeights_S1Tilde, equivWeights_S2Tilde,
      equivWeights_R11Tilde, equivWeights_R12Tilde, equivWeights_R22Tilde, runningQuadForm_def,
      add_matVecMul, inner_add_left, hHTA1, hHTA2, hHTC, hHTB, hHTsym_b, bMean, matVecMul_add,
      inner_add_right, hcomm1]
    ring
  have hlin_f : ∫ p, (⟪(equivNonhomog P f nh H HTilde).q p.1 p.2, Y p.1 p.2⟫_ℝ +
        ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ + ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) -
      ∫ p, (⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ +
        ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ) ∂((timeMeasure T).prod P) =
      ∫ p, ⟪matVecMul (H p.1) (ff p.1 p.2), Yf p.1 p.2⟫_ℝ ∂((timeMeasure T).prod P) +
      ∫ t, ⟪matVecMul (HTilde t) (expectedProcess P f t), expectedProcess P Y t⟫_ℝ
        ∂(timeMeasure T) := by
    have iq_h : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪(equivNonhomog P f nh H HTilde).q p.1 p.2,
        Y p.1 p.2⟫_ℝ + ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ + ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) := by
      have ha2 := isAssumptionA2_equiv hc hnh hH_ac hH_symm hH' hH_deriv hHT_ac hHT_symm hHT'
        hHT_deriv
      exact ((ha2.2.2.1.2.integrable_inner hY.2).add (hnh.2.2.2.1.2.integrable_inner hZ.2)).add
        (hnh.2.2.2.2.2.integrable_inner hu.2)
    have iq_w : Integrable (fun p : ℝ≥0 × Ω ↦ ⟪nh.q p.1 p.2, Y p.1 p.2⟫_ℝ +
        ⟪nh.rho1 p.1 p.2, Z p.1 p.2⟫_ℝ + ⟪nh.rho2 p.1 p.2, u p.1 p.2⟫_ℝ)
        ((timeMeasure T).prod P) :=
      ((hnh.2.2.1.2.integrable_inner hY.2).add (hnh.2.2.2.1.2.integrable_inner hZ.2)).add
        (hnh.2.2.2.2.2.integrable_inner hu.2)
    rw [← integral_sub iq_h iq_w, ← integral_prod_inner_fluct_plus_mean hH_m hHT_m hc.2 hY]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [equivNonhomog, inner_add_left, add_assoc]; ring
  have hinit_f : ∫ ω, ⟪matVecMul (wh.G) (Yf 0 ω), Yf 0 ω⟫_ℝ ∂P -
      ∫ ω, ⟪matVecMul w.G (Yf 0 ω), Yf 0 ω⟫_ℝ ∂P =
      ∫ ω, ⟪matVecMul (H 0) (Yf 0 ω), Yf 0 ω⟫_ℝ ∂P := by
    have i1 : Integrable (fun ω ↦ ⟪matVecMul (wh.G) (Yf 0 ω), Yf 0 ω⟫_ℝ) P :=
      ((hY0.sub (memAtTimeL2_const ℱ P 0 _)).matVecMul wh.G).2.integrable_inner
        (hY0.sub (memAtTimeL2_const ℱ P 0 _)).2
    have i2 : Integrable (fun ω ↦ ⟪matVecMul w.G (Yf 0 ω), Yf 0 ω⟫_ℝ) P :=
      ((hY0.sub (memAtTimeL2_const ℱ P 0 _)).matVecMul w.G).2.integrable_inner
        (hY0.sub (memAtTimeL2_const ℱ P 0 _)).2
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [wh, equivWeights_G, add_matVecMul, inner_add_left]; ring
  have hinit_m : ⟪matVecMul wh.GTilde (expectedProcess P Y 0), expectedProcess P Y 0⟫_ℝ -
      ⟪matVecMul w.GTilde (expectedProcess P Y 0), expectedProcess P Y 0⟫_ℝ =
      ⟪matVecMul (HTilde 0) (expectedProcess P Y 0), expectedProcess P Y 0⟫_ℝ := by
    simp only [wh, equivWeights_GTilde, add_matVecMul, inner_add_left]; ring
  have hcost_w := quadraticCostOfTriple_eq_fluct_add_mean hnh.1 (nh := nh) hY0 hY hZ hu
  have hcost_h := quadraticCostOfTriple_eq_fluct_add_mean hwh
    (nh := equivNonhomog P f nh H HTilde) hY0 hY hZ hu
  have hg_eq : (equivNonhomog P f nh H HTilde).g = nh.g := rfl
  have hr1_eq : (equivNonhomog P f nh H HTilde).rho1 = nh.rho1 := rfl
  have hr2_eq : (equivNonhomog P f nh H HTilde).rho2 = nh.rho2 := rfl
  rw [hg_eq, hr1_eq, hr2_eq] at hcost_h
  have i_T_f : Integrable (fun ω ↦ ⟪matVecMul (H T) (ζ ω - ∫ ω', ζ ω' ∂P),
      ζ ω - ∫ ω', ζ ω' ∂P⟫_ℝ) P := by
    have hζ_mem : MemLp (fun ω ↦ ζ ω - ∫ ω', ζ ω' ∂P) 2 P :=
      ((hsol.1.memAtTimeL2 le_rfl).2.ae_eq hsol.2.2.1).sub (memLp_const _)
    have hHz_mem : MemLp (fun ω ↦ matVecMul (H T) (ζ ω - ∫ ω', ζ ω' ∂P)) 2 P := by
      simp_rw [← matVecCLM_apply]
      exact hζ_mem.of_le_mul (c := ‖H T‖)
        ((matVecCLM (H T)).continuous.comp_aestronglyMeasurable hζ_mem.aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          simpa only [matVecCLM_apply] using norm_matVecMul_le (H T) (ζ ω - ∫ ω', ζ ω' ∂P))
    exact hHz_mem.integrable_inner (𝕜 := ℝ) hζ_mem
  have hT_split : ∫ ω, (⟪matVecMul (H T) (ζ ω - ∫ ω', ζ ω' ∂P), ζ ω - ∫ ω', ζ ω' ∂P⟫_ℝ +
        ⟪matVecMul (HTilde T) (∫ ω', ζ ω' ∂P), ∫ ω', ζ ω' ∂P⟫_ℝ) ∂P =
      ∫ ω, ⟪matVecMul (H T) (ζ ω - ∫ ω', ζ ω' ∂P), ζ ω - ∫ ω', ζ ω' ∂P⟫_ℝ ∂P +
        ∫ _ : Ω, ⟪matVecMul (HTilde T) (∫ ω', ζ ω' ∂P), ∫ ω', ζ ω' ∂P⟫_ℝ ∂P :=
    integral_add i_T_f (integrable_const _)
  rw [hcost_w, hcost_h, hT_split]
  rw [hT_f, h0_f] at hito_f
  rw [hT_m, h0_m] at hito_m
  have hquad_p_sub := integral_sub ip_h ip_w
  simp only [Pi.sub_apply] at hquad_p_sub
  have hquad_t_sub := integral_sub it_h it_w
  dsimp only [Yf, Zf, uf, ff, wh] at hito_f hito_m hRHS_f hRHS_m hlin_f hinit_f hinit_m ⊢
  linarith

/-- Exact Itô cost-functional equivalence (`\eqref{eq:equi}`, `line 1358` of `main.tex`),
holding for any symmetric absolutely continuous `(H, \widetilde{H})` with `MemDetLinfty`
derivatives. -/
theorem costFunctional_eq_equivCostFunctional (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {f : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {nh : NonhomogTerms Ω n m}
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsAssumptionA1 ℱ P T c f) (hnh : IsAssumptionA2 ℱ P T w nh)
    (hu : MemProgressiveL2 ℱ P T u) (hζ : MemAtTimeL2 ℱ P T ζ)
    (hH_ac : AbsolutelyContinuousOnInterval H 0 T)
    (hH_symm : ∀ t ∈ Icc (0 : ℝ) T, (H t).IsSymm) (hH' : MemDetLinfty T H')
    (hH_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt H (H' t) t)
    (hHT_ac : AbsolutelyContinuousOnInterval HTilde 0 T)
    (hHT_symm : ∀ t ∈ Icc (0 : ℝ) T, (HTilde t).IsSymm) (hHT' : MemDetLinfty T HTilde')
    (hHT_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt HTilde (HTilde' t) t) :
    costFunctional hSW T c w f nh ζ u =
      equivCostFunctional hSW T c w f nh H H' HTilde HTilde' ζ u -
        (1 / 2 : ℝ) * ∫ ω, (⟪matVecMul (H T) (ζ ω - ∫ ω', ζ ω' ∂P), ζ ω - ∫ ω', ζ ω' ∂P⟫_ℝ +
          ⟪matVecMul (HTilde T) (∫ ω', ζ ω' ∂P), ∫ ω', ζ ω' ∂P⟫_ℝ) ∂P := by
  have := hSW.isProbabilityMeasure
  rw [costFunctional_def, equivCostFunctional_def, costFunctional_def]
  exact quadraticCostOfTriple_eq_equiv hSW hc hnh hu (isStateBSDESol_stateBSDE hSW hc hζ hu)
    hH_ac hH_symm hH' hH_deriv hHT_ac hHT_symm hHT' hHT_deriv

/-- Homogeneous specialization `J_0(0; u) = J_{0, h}(0; u)` (`line 1364` of `main.tex`). -/
theorem homogCostFunctional_zero_eq_equiv (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m}
    {u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {H H' HTilde HTilde' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (hu : MemProgressiveL2 ℱ P T u)
    (hH_ac : AbsolutelyContinuousOnInterval H 0 T)
    (hH_symm : ∀ t ∈ Icc (0 : ℝ) T, (H t).IsSymm) (hH' : MemDetLinfty T H')
    (hH_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt H (H' t) t)
    (hHT_ac : AbsolutelyContinuousOnInterval HTilde 0 T)
    (hHT_symm : ∀ t ∈ Icc (0 : ℝ) T, (HTilde t).IsSymm) (hHT' : MemDetLinfty T HTilde')
    (hHT_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt HTilde (HTilde' t) t) :
    homogCostFunctional hSW T c w 0 u =
      homogCostFunctional hSW T c (equivWeights c w H H' HTilde HTilde') 0 u := by
  have hA1 : IsAssumptionA1 ℱ P T c 0 := ⟨hc, memProgressiveL2_zero ℱ P T⟩
  have hA2 := hw.isAssumptionA2_zero_nh ℱ P (Ω := Ω)
  have heq := costFunctional_eq_equivCostFunctional hSW hA1 hA2 hu (memAtTimeL2_zero ℱ P T)
    hH_ac hH_symm hH' hH_deriv hHT_ac hHT_symm hHT' hHT_deriv
  simpa [homogCostFunctional_def, equivCostFunctional_def] using heq

end EquivCostFunctional

end Papers.arxiv_2412_20650

end
