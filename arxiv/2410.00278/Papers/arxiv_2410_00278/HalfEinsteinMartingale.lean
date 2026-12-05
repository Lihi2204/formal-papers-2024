module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorios Pavliotis, Renato Spacek, Gabriel
   Stoltz, Urbain Vaes, "Neural network approaches for variance reduction in fluctuation
   formulas", arXiv:2410.00278, https://arxiv.org/abs/2410.00278. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00278.HalfEinsteinHelpers

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FourthMoment
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.StochasticFubini
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Fubini Equivalence, $L^4$ Regularity, and Itô Variance of $M_T$

This module establishes the stochastic-Fubini identification, predictability, pathwise continuity,
BDG $L^4(\mathbf{P})$ / `BrownianIntegrable` regularity, and exact martingale variance identity for
the generalized half-Einstein estimator from Proposition 2.6 in `arXiv:2410.00278v1`
(*Neural network approaches for variance reduction in fluctuation formulas* by G. A. Pavliotis,
R. Spacek, G. Stoltz, and U. Vaes):

1. `heMartingaleInnerCont_ae_eq_heMartingaleInner`: $\widetilde{N}_{T, S} =_{\mathbf{P}\text{-a.s.}}
   N_S$ for $w \in C^1([0, 1])$ and $0 \le S \le T$ (`main.tex`, line 956).
2. `isStronglyPredictable_heMartingaleInnerCont_ite`, `ae_continuousOn_heMartingaleInnerCont`,
   `memLp_four_heMartingaleInner`, `integral_pow_four_heMartingaleInner_le`,
   `memLp_four_heMartingaleInnerCont`, `brownianIntegrable_heMartingaleTerm`,
   `brownianIntegrable_heRemA`, `brownianIntegrable_heRemB`: regularity and BDG $L^4$ bounds.
3. `variance_inv_mul_heMartingaleTerm_eq`:
   $\mathrm{Var}(T^{-1} M_T) = T^{-2} \int_0^T \mathbf{E}[N_t^2 \chi_G(X_t)]\,\mathrm{d}t$
   (`main.tex`, line 963).

## Source correspondence

* `main.tex` (`arXiv:2410.00278v1`), Section 2, proof of Proposition 2.6
  (`\label{prop:var_standard_HE}`, lines 830–915 and 954–965).

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability TauCeti.Semigroups
open scoped NNReal ENNReal Topology

section MartingaleProperties

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Stochastic Fubini equivalence: for $w \in C^1([0, 1])$ and $0 \le S \le T$, the
pathwise-continuous representation $\widetilde{N}_{T, S}$ (`heMartingaleInnerCont`) agrees
$\mathbf{P}$-almost surely with $N_S$ (`heMartingaleInner`). -/
theorem heMartingaleInnerCont_ae_eq_heMartingaleInner
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1))
    {T : ℝ} (hT : 0 < T) {S : ℝ≥0} (hST : (S : ℝ) ≤ T) :
    heMartingaleInnerCont D hdec hf w T S =ᵐ[P] heMartingaleInner D hdec hf w T S := by
  let F := D.poissonSol hdec hf.to_two
  let H : κ → ℝ≥0 → Ω → ℝ := fun k s ω' ↦ (D.diffGrad F k) (D.traj s ω')
  have hH_bi : ∀ k, BrownianIntegrable ℱ P (H k) := brownianIntegrable_diffGrad D F
  let M : ℝ≥0 → Ω → ℝ := indepMultiIto D.isFilteredIndepPreBrownian H
  let w₁ : ℝ → ℝ := derivWithin w (Icc 0 1)
  have hw₁_cont := continuousOn_derivWithin_Icc hw
  obtain ⟨M₁, _, hM₁⟩ := exists_nonneg_bound_Icc hw₁_cont
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_nonneg_bound_Icc hw.continuousOn
  let v : ℝ≥0 → ℝ := fun s ↦ T⁻¹ * w₁ (clampUnit (((S : ℝ) - (s : ℝ)) / T))
  have hv_cont : Continuous v := continuous_const.mul ((continuous_comp_clampUnit hw₁_cont).comp
    ((continuous_const.sub NNReal.continuous_coe).div_const T))
  have hv_bdd : ∃ C, ∀ s ∈ Ioc 0 S, |v s| ≤ C := ⟨T⁻¹ * M₁, fun s _ ↦ by
    dsimp only [v]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hT.le)]
    exact mul_le_mul_of_nonneg_left (hM₁ _) (inv_nonneg.mpr hT.le)⟩
  have hfub := D.isFilteredIndepPreBrownian.weighted_multi_stochastic_fubini_Ioc_ae_eq
    D.ae_continuous_W hH_bi (zero_le : (0 : ℝ≥0) ≤ S) hv_cont.aestronglyMeasurable hv_bdd
  have hM0 := D.isFilteredIndepPreBrownian.indepMultiIto_zero_time_ae_eq D.ae_continuous_W hH_bi
  have htail_eq (u : ℝ≥0) :
      (if u ∈ Ioc 0 S then ∫ s in Ioc u S, v s ∂nnvolume else 0) =
        if u ∈ Ioc 0 S then w (clampUnit (((S : ℝ) - (u : ℝ)) / T)) - w 0 else 0 := by
    split_ifs with hu
    · rw [← intervalIntegral_Ioc_toNNReal_eq_nnvolume v hu.2]
      have hcongr : ∫ r in (u : ℝ)..(S : ℝ), v r.toNNReal =
          ∫ r in (u : ℝ)..(S : ℝ), T⁻¹ * w₁ (((S : ℝ) - r) / T) := by
        refine intervalIntegral.integral_congr_ae (.of_forall fun r hr ↦ ?_)
        rw [uIoc_of_le (NNReal.coe_le_coe.mpr hu.2)] at hr; dsimp only [v]
        rw [Real.coe_toNNReal r (u.coe_nonneg.trans hr.1.le),
          clampUnit_sub_div_eq hT (u.coe_nonneg.trans hr.1.le) hr.2 hST]
      rw [hcongr, intervalIntegral.integral_const_mul,
        integral_derivWithin_sub_left hw hT u.coe_nonneg (NNReal.coe_le_coe.mpr hu.2) hST,
        clampUnit_sub_div_eq hT u.coe_nonneg (NNReal.coe_le_coe.mpr hu.2) hST]
    · rfl
  let φ₁ : ℝ≥0 → ℝ := fun u ↦
    if u ∈ Ioc 0 S then w (clampUnit (((S : ℝ) - (u : ℝ)) / T)) - w 0 else 0
  let φ₀ : ℝ≥0 → ℝ := fun u ↦ if u ≤ S then w 0 else 0
  let φ₂ : ℝ≥0 → ℝ := fun u ↦ if u ≤ S then w (((S : ℝ) - (u : ℝ)) / T) else 0
  let φ₂c : ℝ≥0 → ℝ := fun u ↦ if u ≤ S then w (clampUnit (((S : ℝ) - (u : ℝ)) / T)) else 0
  have hφ₂_eq : φ₂ = φ₂c := by
    ext u; by_cases hu : u ≤ S <;> simp only [φ₂, φ₂c, hu, ↓reduceIte]
    exact congrArg w (clampUnit_sub_div_eq hT u.coe_nonneg (NNReal.coe_le_coe.mpr hu) hST).symm
  have hφ_c : Continuous (fun u : ℝ≥0 ↦ w (clampUnit (((S : ℝ) - (u : ℝ)) / T))) :=
    (continuous_comp_clampUnit hw.continuousOn).comp
      ((continuous_const.sub NNReal.continuous_coe).div_const T)
  have hφ₁_bi (k : κ) : BrownianIntegrable ℱ P (fun u ω ↦ φ₁ u * H k u ω) :=
    brownianIntegrable_det_mul
      (Measurable.ite measurableSet_Ioc (hφ_c.sub continuous_const).measurable measurable_const)
      (add_nonneg hM₀_nn (abs_nonneg (w 0))) (fun u ↦ by
        split_ifs
        · exact (abs_sub _ _).trans (add_le_add (hM₀ _) le_rfl)
        · simpa only [abs_zero] using add_nonneg hM₀_nn (abs_nonneg (w 0))) (hH_bi k)
  have hφ₀_bi (k : κ) : BrownianIntegrable ℱ P (fun u ω ↦ φ₀ u * H k u ω) :=
    brownianIntegrable_det_mul (measurable_const.indicator measurableSet_Iic) (abs_nonneg (w 0))
      (fun u ↦ by by_cases hu : u ≤ S <;> simp [hu]) (hH_bi k)
  have hφ₂_pred (k : κ) : IsStronglyPredictable ℱ (fun u ω ↦ φ₂ u * H k u ω) :=
    hφ₂_eq ▸ (brownianIntegrable_det_mul (φ := φ₂c)
      (Measurable.ite measurableSet_Iic hφ_c.measurable measurable_const) hM₀_nn
      (fun u ↦ by
        dsimp only [φ₂c]; split_ifs
        exacts [hM₀ _, by simpa only [abs_zero] using hM₀_nn])
      (hH_bi k)).isStronglyPredictable
  have hw0_eq : (fun ω ↦ w 0 * M S ω) =ᵐ[P]
      indepMultiIto D.isFilteredIndepPreBrownian (fun k u ω ↦ φ₀ u * H k u ω) S := by
    let coord := D.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
    have hind (k : κ) : ∀ᵐ ω ∂P,
        (coord k).itoIntegral (fun t ω' ↦ if t ≤ S then H k t ω' else 0) S ω =
          (coord k).itoIntegral (H k) S ω := by
      have h := ((coord k).itoIntegral_indicator_Iic_indist
        (D.ae_continuous_W k) (hH_bi k) S).ae_eq_eval S
      simpa only [min_self] using h.mono fun _ hω ↦ hω
    have hind_sum : indepMultiIto D.isFilteredIndepPreBrownian
        (fun k u ω ↦ if u ≤ S then H k u ω else 0) S =ᵐ[P] M S := by
      filter_upwards [ae_all_iff.mpr hind] with ω hω
      simp only [M, indepMultiIto_apply]; exact Finset.sum_congr rfl fun k _ ↦ hω k
    have hmul2 := indepMultiIto_const_mul_ae_eq D (w 0) (fun k ↦ (hH_bi k).ite_le_const S) S
    rw [show (fun k u ω ↦ φ₀ u * H k u ω) = fun k u ω ↦ w 0 * (if u ≤ S then H k u ω else 0) by
      ext k u ω; dsimp only [φ₀]; split_ifs <;> ring]
    filter_upwards [hmul2, hind_sum] with ω h1 h2; rw [h1, h2]
  have hsum := indepMultiIto_add_ae_eq D hφ₀_bi hφ₁_bi S
  have hcongr := indepMultiIto_congr_ae_eq D (fun k ↦ (hφ₀_bi k).add (hφ₁_bi k)) hφ₂_pred
    (fun k S' ↦ by
      filter_upwards [ae_prod_timeMeasure_pos D S'] with ⟨u, ω⟩ hu
      change (φ₀ u * H k u ω + φ₁ u * H k u ω) = φ₂ u * H k u ω
      rw [← add_mul]; congr 1; dsimp only [φ₀, φ₁, φ₂]
      by_cases huS : u ≤ S
      · simp only [huS, ↓reduceIte, show u ∈ Ioc 0 S from ⟨hu, huS⟩,
          clampUnit_sub_div_eq hT u.coe_nonneg (NNReal.coe_le_coe.mpr huS) hST]; ring
      · simp only [huS, ↓reduceIte, show u ∉ Ioc 0 S from fun h ↦ huS h.2, add_zero]) S
  have hLHS :
      (fun ω ↦ T⁻¹ * ∫ s in (0 : ℝ)..(S : ℝ), w₁ (((S : ℝ) - s) / T) * M s.toNNReal ω) =ᵐ[P]
        indepMultiIto D.isFilteredIndepPreBrownian (fun k u ω ↦ φ₁ u * H k u ω) S := by
    filter_upwards [hfub, hM0] with ω hωfub hω0
    have heq_nn : T⁻¹ * ∫ s in (0 : ℝ)..(S : ℝ), w₁ (((S : ℝ) - s) / T) * M s.toNNReal ω =
        ∫ s in Ioc 0 S, v s * (M s ω - M 0 ω) ∂nnvolume := by
      rw [← intervalIntegral.integral_const_mul,
        show ∫ s in (0 : ℝ)..(S : ℝ), T⁻¹ * (w₁ (((S : ℝ) - s) / T) * M s.toNNReal ω) =
          ∫ s in (0 : ℝ)..(S : ℝ), v s.toNNReal * (M s.toNNReal ω - M 0 ω) by
          refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
          rw [uIoc_of_le S.coe_nonneg] at hs
          dsimp only [v]; rw [show M 0 ω = 0 from hω0, sub_zero, Real.coe_toNNReal s hs.1.le,
            clampUnit_sub_div_eq hT hs.1.le hs.2 hST, mul_assoc],
        intervalIntegral_toNNReal_eq_nnvolume (fun s ↦ v s * (M s ω - M 0 ω)) S.coe_nonneg,
        Real.toNNReal_coe]
    rw [heq_nn, hωfub]; simp only [htail_eq]; rfl
  filter_upwards [hw0_eq, hLHS, hsum, hcongr] with ω h1 h2 h3 h4
  rw [heMartingaleInnerCont_apply, heMartingaleInner_apply]
  change w 0 * M S ω +
    T⁻¹ * ∫ s in (0 : ℝ)..(S : ℝ), w₁ (((S : ℝ) - s) / T) * M s.toNNReal ω = _
  rw [h1, h2, ← h3, h4]

/-- Raw-filtration strong predictability of the truncated pathwise-continuous inner martingale
`(t, ω) ↦ if (t : ℝ) ≤ T then heMartingaleInnerCont D hdec hf w T t ω else 0`. -/
theorem isStronglyPredictable_heMartingaleInnerCont_ite
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1)) {T : ℝ} (hT : 0 < T) :
    IsStronglyPredictable ℱ
      (fun t ω ↦ if (t : ℝ) ≤ T then heMartingaleInnerCont D hdec hf w T t ω else 0) := by
  let F := D.poissonSol hdec hf.to_two
  let M : ℝ≥0 → Ω → ℝ := indepMultiIto D.isFilteredIndepPreBrownian
    (fun k s ω' ↦ (D.diffGrad F k) (D.traj s ω'))
  have hM_pred := D.isFilteredIndepPreBrownian.isStronglyPredictable_indepMultiIto
    D.ae_continuous_W (brownianIntegrable_diffGrad D F)
  let K : ℝ≥0 × ℝ → ℝ := fun q ↦ derivWithin w (Icc 0 1) (clampUnit (((q.1 : ℝ) - q.2) / T))
  have hK_cont : Continuous K := (continuous_comp_clampUnit (continuousOn_derivWithin_Icc hw)).comp
    (((NNReal.continuous_coe.comp continuous_fst).sub continuous_snd).div_const T)
  have hcut := isStronglyPredictable_ite_le ((hM_pred.const_mul (w 0)).add
    ((isStronglyPredictable_intervalIntegral_kernel hK_cont.measurable hM_pred).const_mul T⁻¹)) T
  have heq : (fun (t : ℝ≥0) (ω : Ω) ↦ if (t : ℝ) ≤ T then
        w 0 * M t ω + T⁻¹ * ∫ s in (0 : ℝ)..(t : ℝ), K (t, s) * M s.toNNReal ω else 0) =
      fun (t : ℝ≥0) (ω : Ω) ↦
        if (t : ℝ) ≤ T then heMartingaleInnerCont D hdec hf w T t ω else 0 := by
    ext t ω; by_cases ht : (t : ℝ) ≤ T <;> simp only [ht, ↓reduceIte, heMartingaleInnerCont_apply]
    congr 2; refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le t.coe_nonneg] at hs
    dsimp only [K]; rw [clampUnit_sub_div_eq hT hs.1.le hs.2 ht]
  exact heq ▸ hcut

/-- Almost-sure pathwise continuity on $[0, T]$ of
$S \mapsto \widetilde{N}_{T, S}(\omega)$ (`heMartingaleInnerCont`). -/
theorem ae_continuousOn_heMartingaleInnerCont
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1)) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂P, ContinuousOn (fun S : ℝ≥0 ↦ heMartingaleInnerCont D hdec hf w T S ω)
      (Icc 0 T.toNNReal) := by
  let F := D.poissonSol hdec hf.to_two
  filter_upwards [D.isFilteredIndepPreBrownian.ae_continuous_indepMultiIto D.ae_continuous_W
    (brownianIntegrable_diffGrad D F)] with ω hM_cont
  have hconv := continuousOn_conv_Icc (continuousOn_derivWithin_Icc hw) hT
    ((hM_cont.comp continuous_real_toNNReal).continuousOn.integrableOn_Icc)
  have hmap : MapsTo ((↑) : ℝ≥0 → ℝ) (Icc 0 T.toNNReal) (Icc 0 T) := fun S hS ↦
    ⟨S.coe_nonneg, (Real.le_toNNReal_iff_coe_le hT.le).mp hS.2⟩
  simp_rw [heMartingaleInnerCont_apply]
  exact (continuousOn_const.mul hM_cont.continuousOn).add
    (continuousOn_const.mul (hconv.comp NNReal.continuous_coe.continuousOn hmap))

private lemma memLp_and_integral_pow_four_heMartingaleInner_le
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    {M : ℝ} (hM : 0 ≤ M) (hw_bdd : ∀ x ∈ Icc 0 1, |w x| ≤ M)
    {T : ℝ} (hT : 0 < T) {S : ℝ≥0} (hST : (S : ℝ) ≤ T) :
    MemLp (heMartingaleInner D hdec hf w T S) 4 P ∧
      ∫ ω, (heMartingaleInner D hdec hf w T S ω) ^ 4 ∂P ≤
        36 * M ^ 4 * (S : ℝ) ^ 2 * ∫ x, (D.chi (D.poissonSol hdec hf.to_two) x) ^ 2 ∂μ := by
  have := D.isProbabilityMeasure
  let F := D.poissonSol hdec hf.to_two
  let H : κ → ℝ≥0 → Ω → ℝ := fun k s ω' ↦ (D.diffGrad F k) (D.traj s ω')
  have hH_bi : ∀ k, BrownianIntegrable ℱ P (H k) := brownianIntegrable_diffGrad D F
  let φ : ℝ≥0 → ℝ := fun s ↦ if s ≤ S then w (((S : ℝ) - (s : ℝ)) / T) else 0
  let φc : ℝ≥0 → ℝ := fun s ↦ if s ≤ S then w (clampUnit (((S : ℝ) - (s : ℝ)) / T)) else 0
  have hφ_eq : φ = φc := by
    ext s; by_cases hs : s ≤ S <;> simp only [φ, φc, hs, ↓reduceIte]
    exact congrArg w (clampUnit_sub_div_eq hT s.coe_nonneg (NNReal.coe_le_coe.mpr hs) hST).symm
  have hφ_bdd (s : ℝ≥0) : |φ s| ≤ M := by
    dsimp only [φ]; split_ifs with hs
    · exact hw_bdd _ ⟨div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs)) hT.le,
        (div_le_one hT).mpr (by linarith [s.coe_nonneg, hST])⟩
    · simpa only [abs_zero] using hM
  let K : κ → ℝ≥0 → Ω → ℝ := fun k s ω' ↦ φ s * H k s ω'
  have hK_bi (k : κ) : BrownianIntegrable ℱ P (K k) := by
    change BrownianIntegrable ℱ P (fun s ω' ↦ φ s * H k s ω'); rw [hφ_eq]
    exact brownianIntegrable_det_mul (φ := φc) (Measurable.ite measurableSet_Iic
      ((continuous_comp_clampUnit hw).comp
        ((continuous_const.sub NNReal.continuous_coe).div_const T)).measurable measurable_const)
      hM (fun s ↦ by rw [← hφ_eq]; exact hφ_bdd s) (hH_bi k)
  let τ : Measure ℝ≥0 := timeMeasure S
  have hchi2_prod := integrable_prod_traj_comp D S ((D.measurable_chi F).pow_const 2)
    hchiF.integrable_sq
  have hdom_int : Integrable
      (fun ω ↦ M ^ 4 * (S : ℝ) * ∫ s in Ioc 0 S, (D.chi F (D.traj s ω)) ^ 2 ∂nnvolume) P := by
    simpa only [τ, timeMeasure_eq_nnvolume_restrict] using
      hchi2_prod.integral_prod_right.const_mul (M ^ 4 * (S : ℝ))
  have hQ2_ae : ∀ᵐ ω ∂P, (multiItoQuadVar K S ω - multiItoQuadVar K 0 ω) ^ 2 ≤
      M ^ 4 * (S : ℝ) * ∫ s in Ioc 0 S, (D.chi F (D.traj s ω)) ^ 2 ∂nnvolume := by
    have hHsq (k : κ) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (H k s ω) ^ 2) (Ioc 0 S) nnvolume := by
      filter_upwards [((hH_bi k).memLp_timeMeasure S).integrable_sq.prod_left_ae] with ω hω
      simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
        Function.uncurry_apply_pair] using hω
    filter_upwards [ae_all_iff.mpr hHsq, hchi2_prod.prod_left_ae] with ω hωH hω2
    rw [multiItoQuadVar_zero_time, sub_zero]
    have hK_le :
        multiItoQuadVar K S ω ≤ M ^ 2 * ∫ s in Ioc 0 S, D.chi F (D.traj s ω) ∂nnvolume := by
      simp only [multiItoQuadVar_apply, itoQuadVar_apply, D.chi_apply]; dsimp only [H] at hωH
      rw [integral_finsetSum Finset.univ fun k _ ↦ hωH k, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_; rw [← integral_const_mul]
      have hpt_le (s : ℝ≥0) : (K k s ω) ^ 2 ≤ M ^ 2 * (D.diffGrad F k (D.traj s ω)) ^ 2 := by
        dsimp only [K, H]; rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [neg_abs_le (φ s), hφ_bdd s])
          ((le_abs_self (φ s)).trans (hφ_bdd s))) (sq_nonneg _)
      have hK_int : IntegrableOn (fun s ↦ (K k s ω) ^ 2) (Ioc 0 S) nnvolume :=
        ((hωH k).const_mul (M ^ 2)).mono'
          ((((hK_bi k).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
          (.of_forall fun s ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm ▸ hpt_le s)
      exact setIntegral_mono_on hK_int ((hωH k).const_mul (M ^ 2)) measurableSet_Ioc
        fun s _ ↦ hpt_le s
    have hsq_K : (multiItoQuadVar K S ω) ^ 2 ≤
        M ^ 4 * (∫ s in Ioc 0 S, D.chi F (D.traj s ω) ∂nnvolume) ^ 2 :=
      (pow_le_pow_left₀ (multiItoQuadVar_nonneg K S ω) hK_le 2).trans_eq (by ring)
    have hm_chi_m : Measurable (fun s : ℝ≥0 ↦ D.chi F (D.traj s ω)) :=
      (D.measurable_chi F).comp (D.measurable_uncurry_traj.comp
        (measurable_id.prodMk measurable_const))
    have hm_chi : MemLp (fun s : ℝ≥0 ↦ D.chi F (D.traj s ω)) 2 τ :=
      (memLp_two_iff_integrable_sq hm_chi_m.aestronglyMeasurable).mpr
        (by simpa only [τ, timeMeasure_eq_nnvolume_restrict] using hω2)
    have hcs := sq_setIntegral_Ioc_abs_le hm_chi
    rw [show (fun s : ℝ≥0 ↦ |D.chi F (D.traj s ω)|) = fun s ↦ D.chi F (D.traj s ω) from
      funext fun s ↦ abs_of_nonneg (D.chi_nonneg F _)] at hcs
    exact (hsq_K.trans (mul_le_mul_of_nonneg_left hcs (pow_nonneg hM 4))).trans_eq (by ring)
  have hQ2 : Integrable (fun ω ↦ (multiItoQuadVar K S ω - multiItoQuadVar K 0 ω) ^ 2) P :=
    hdom_int.mono' (((((isStronglyPredictable_multiItoQuadVar fun k ↦
        (hK_bi k).isStronglyPredictable).stronglyAdapted S).mono (ℱ.le S)).sub
      (((isStronglyPredictable_multiItoQuadVar fun k ↦
        (hK_bi k).isStronglyPredictable).stronglyAdapted 0).mono (ℱ.le 0))).pow
      2).aestronglyMeasurable (hQ2_ae.mono fun ω hω ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hM_sub := D.isFilteredIndepPreBrownian.memLp_four_indepMultiIto_sub D.ae_continuous_W hK_bi
    (zero_le : (0 : ℝ≥0) ≤ S) hQ2
  have hae_eq : (fun ω ↦ indepMultiIto D.isFilteredIndepPreBrownian K S ω -
      indepMultiIto D.isFilteredIndepPreBrownian K 0 ω) =ᵐ[P]
      heMartingaleInner D hdec hf w T S := by
    filter_upwards [D.isFilteredIndepPreBrownian.indepMultiIto_zero_time_ae_eq D.ae_continuous_W
      hK_bi] with ω hω
    rw [show indepMultiIto D.isFilteredIndepPreBrownian K 0 ω = 0 from hω, sub_zero,
      heMartingaleInner_apply]
  have hbdg := D.isFilteredIndepPreBrownian.integral_pow_four_indepMultiIto_sub_le D.ae_continuous_W
    hK_bi (zero_le : (0 : ℝ≥0) ≤ S) hQ2
  have hdom_eval :
      ∫ ω, (M ^ 4 * (S : ℝ) * ∫ s in Ioc 0 S, (D.chi F (D.traj s ω)) ^ 2 ∂nnvolume) ∂P =
        M ^ 4 * (S : ℝ) ^ 2 * ∫ x, (D.chi F x) ^ 2 ∂μ := by
    rw [integral_const_mul,
      integral_prod_nnvolume_eq D S (F := fun s ω ↦ (D.chi F (D.traj s ω)) ^ 2) hchi2_prod]
    have hconst (s : ℝ≥0) : ∫ ω, (D.chi F (D.traj s ω)) ^ 2 ∂P = ∫ x, (D.chi F x) ^ 2 ∂μ :=
      (D.hasLaw_traj s).integral_comp ((D.measurable_chi F).pow_const 2).aestronglyMeasurable
    simp_rw [hconst, setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal]; ring
  have hint_Q2 := (integral_mono_ae hQ2 hdom_int hQ2_ae).trans_eq hdom_eval
  refine ⟨hM_sub.ae_eq hae_eq, (integral_congr_ae (hae_eq.symm.fun_comp (· ^ 4))) ▸
    hbdg.trans ((mul_le_mul_of_nonneg_left hint_Q2 (by norm_num)).trans_eq (by ring))⟩

/-- $L^4(\mathbf{P})$ membership of $N_S$ (`heMartingaleInner`) for $w \in C^0([0, 1])$,
$\chi_F \in L^2(\mu)$, and $0 \le S \le T$. -/
theorem memLp_four_heMartingaleInner
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    {T : ℝ} (hT : 0 < T) {S : ℝ≥0} (hST : (S : ℝ) ≤ T) :
    MemLp (heMartingaleInner D hdec hf w T S) 4 P := by
  obtain ⟨_, hM, hw_bdd⟩ := exists_nonneg_bound_Icc hw
  exact (memLp_and_integral_pow_four_heMartingaleInner_le D hdec hf hchiF hw hM
    (fun x hx ↦ clampUnit_eq_of_mem hx ▸ hw_bdd x) hT hST).1

/-- Explicit $p = 4$ Burkholder–Davis–Gundy moment bound for $N_S$ (`heMartingaleInner`):
$\mathbf{E}[N_S^4] \le 36 M^4 S^2 \int_{\mathcal{X}} \chi_F^2\,\mathrm{d}\mu$ whenever
$\lvert w \rvert \le M$ on $[0, 1]$ and $0 \le S \le T$. -/
theorem integral_pow_four_heMartingaleInner_le
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    {M : ℝ} (hM : 0 ≤ M) (hw_bdd : ∀ x ∈ Icc 0 1, |w x| ≤ M)
    {T : ℝ} (hT : 0 < T) {S : ℝ≥0} (hST : (S : ℝ) ≤ T) :
    ∫ ω, (heMartingaleInner D hdec hf w T S ω) ^ 4 ∂P ≤
      36 * M ^ 4 * (S : ℝ) ^ 2 * ∫ x, (D.chi (D.poissonSol hdec hf.to_two) x) ^ 2 ∂μ :=
  (memLp_and_integral_pow_four_heMartingaleInner_le D hdec hf hchiF hw hM hw_bdd hT hST).2

/-- $L^4(\mathbf{P})$ membership of $\widetilde{N}_{T, S}$ (`heMartingaleInnerCont`) for
$w \in C^1([0, 1])$, $\chi_F \in L^2(\mu)$, and $0 \le S \le T$. -/
theorem memLp_four_heMartingaleInnerCont
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1))
    {T : ℝ} (hT : 0 < T) {S : ℝ≥0} (hST : (S : ℝ) ≤ T) :
    MemLp (heMartingaleInnerCont D hdec hf w T S) 4 P :=
  (memLp_four_heMartingaleInner D hdec hf hchiF hw.continuousOn hT hST).ae_eq
    (heMartingaleInnerCont_ae_eq_heMartingaleInner D hdec hf hw hT hST).symm

/-- `BrownianIntegrable` regularity for every coordinate of the outer martingale `heMartingaleTerm`.
-/
theorem brownianIntegrable_heMartingaleTerm
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1)) {T : ℝ} (hT : 0 < T) (k : κ) :
    BrownianIntegrable ℱ P
      (fun t ω ↦ (if (t : ℝ) ≤ T then heMartingaleInnerCont D hdec hf w T t ω else 0) *
        (D.diffGrad (D.poissonSol hdec hg.to_two) k) (D.traj t ω)) := by
  obtain ⟨M, hM, hw_bdd⟩ := exists_nonneg_bound_Icc hw.continuousOn
  let F := D.poissonSol hdec hf.to_two
  let G := D.poissonSol hdec hg.to_two
  refine brownianIntegrable_cutoff_mul_diffGrad D G hchiG
    (isStronglyPredictable_heMartingaleInnerCont_ite D hdec hf hw hT)
    (C := 36 * M ^ 4 * T ^ 2 * ∫ x, (D.chi F x) ^ 2 ∂μ) (fun t ht ↦ ?_) k
  refine ⟨memLp_four_heMartingaleInnerCont D hdec hf hchiF hw hT ht, ?_⟩
  rw [integral_congr_ae ((heMartingaleInnerCont_ae_eq_heMartingaleInner D hdec hf hw hT ht).mono
    fun _ h ↦ congrArg (· ^ 4) h)]
  exact (integral_pow_four_heMartingaleInner_le D hdec hf hchiF hw.continuousOn hM
    (fun x hx ↦ clampUnit_eq_of_mem hx ▸ hw_bdd x) hT ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t.coe_nonneg ht 2)
      (mul_nonneg (by norm_num) (pow_nonneg hM 4))) (integral_nonneg fun x ↦ sq_nonneg _))

/-- `BrownianIntegrable` regularity for every coordinate of the stochastic integral inside `heRemA`
($\mathrm{Cterm}$). -/
theorem brownianIntegrable_heRemA
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) {T : ℝ} (hT : 0 < T) (k : κ) :
    BrownianIntegrable ℱ P
      (fun t ω ↦ (if (t : ℝ) ≤ T then
        w 0 * (D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) (D.traj t ω) -
          w ((t : ℝ) / T) * (D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) (D.traj 0 ω) else 0) *
        (D.diffGrad (D.poissonSol hdec hg.to_two) k) (D.traj t ω)) := by
  have := D.isProbabilityMeasure
  let Ff : 𝒳 → ℝ := (D.poissonSol hdec hf.to_two : Lp ℝ 2 μ)
  have hFf_meas : Measurable Ff := (Lp.stronglyMeasurable _).measurable
  obtain ⟨M, hM, hw_bdd⟩ := exists_nonneg_bound_Icc hw
  have h1_pred : IsStronglyPredictable ℱ
      (fun (t : ℝ≥0) (ω : Ω) ↦ if (t : ℝ) ≤ T then w 0 * Ff (D.traj t ω) else 0) :=
    isStronglyPredictable_ite_le ((isStronglyPredictable_traj_comp D hFf_meas).const_mul (w 0)) T
  have h2_pred : IsStronglyPredictable ℱ
      (fun (t : ℝ≥0) (ω : Ω) ↦ if (t : ℝ) ≤ T then w ((t : ℝ) / T) * Ff (D.traj 0 ω) else 0) := by
    have hdet : IsStronglyPredictable ℱ (fun t (_ : Ω) ↦ w (clampUnit ((t : ℝ) / T))) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact ((((continuous_comp_clampUnit hw).comp
        (NNReal.continuous_coe.div_const T)).measurable).comp
        ℱ.measurable_fst_predictable).stronglyMeasurable
    have hdet_mul : IsStronglyPredictable ℱ
        (fun (t : ℝ≥0) (ω : Ω) ↦ w (clampUnit ((t : ℝ) / T)) * Ff (D.traj 0 ω)) :=
      hdet.mul (isStronglyPredictable_traj_zero_comp D hFf_meas)
    exact (show (fun (t : ℝ≥0) (ω : Ω) ↦
        if (t : ℝ) ≤ T then w (clampUnit ((t : ℝ) / T)) * Ff (D.traj 0 ω) else 0) =
        fun (t : ℝ≥0) (ω : Ω) ↦ if (t : ℝ) ≤ T then w ((t : ℝ) / T) * Ff (D.traj 0 ω) else 0 by
      ext t ω; by_cases ht : (t : ℝ) ≤ T <;> simp only [ht, ↓reduceIte]
      rw [clampUnit_div_eq hT t.coe_nonneg ht]) ▸
      isStronglyPredictable_ite_le hdet_mul T
  have hcut_pred : IsStronglyPredictable ℱ (fun (t : ℝ≥0) (ω : Ω) ↦ if (t : ℝ) ≤ T then
      w 0 * Ff (D.traj t ω) - w ((t : ℝ) / T) * Ff (D.traj 0 ω) else 0) :=
    (show (fun (t : ℝ≥0) (ω : Ω) ↦ (if (t : ℝ) ≤ T then w 0 * Ff (D.traj t ω) else 0) -
        (if (t : ℝ) ≤ T then w ((t : ℝ) / T) * Ff (D.traj 0 ω) else 0)) =
      fun (t : ℝ≥0) (ω : Ω) ↦ if (t : ℝ) ≤ T then
        w 0 * Ff (D.traj t ω) - w ((t : ℝ) / T) * Ff (D.traj 0 ω) else 0 by
      ext t ω; split_ifs <;> ring) ▸ h1_pred.sub h2_pred
  refine brownianIntegrable_cutoff_mul_diffGrad D (D.poissonSol hdec hg.to_two) hchiG hcut_pred
    (C := 16 * M ^ 4 * ∫ x, (Ff x) ^ 4 ∂μ) (fun t ht ↦ ?_) k
  have hFt := (D.hasLaw_traj t).memLp_comp hF_L4
  have hF0 := (D.hasLaw_traj 0).memLp_comp hF_L4
  have hmem := (hFt.const_mul (w 0)).sub (hF0.const_mul (w ((t : ℝ) / T)))
  have hw0_le : |w 0| ≤ M := clampUnit_eq_of_mem ⟨le_rfl, zero_le_one⟩ ▸ hw_bdd 0
  have hwt_le : |w ((t : ℝ) / T)| ≤ M := clampUnit_div_eq hT t.coe_nonneg ht ▸ hw_bdd _
  have hFt4 := (integrable_pow_four_iff_memLp_four hFt.aestronglyMeasurable).mpr hFt
  have hF04 := (integrable_pow_four_iff_memLp_four hF0.aestronglyMeasurable).mpr hF0
  have hpt (ω : Ω) : (w 0 * Ff (D.traj t ω) - w ((t : ℝ) / T) * Ff (D.traj 0 ω)) ^ 4 ≤
      8 * M ^ 4 * (Ff (D.traj t ω)) ^ 4 + 8 * M ^ 4 * (Ff (D.traj 0 ω)) ^ 4 := by
    set u := w 0 * Ff (D.traj t ω); set v := w ((t : ℝ) / T) * Ff (D.traj 0 ω)
    have h1 : (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u + v)]
    have h2 : (u - v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
      have hsq := mul_self_le_mul_self (sq_nonneg _) h1
      nlinarith [sq_nonneg (u ^ 2 - v ^ 2), show (u - v) ^ 2 * (u - v) ^ 2 = (u - v) ^ 4 by ring]
    have pow4_le {c : ℝ} (hc : |c| ≤ M) (x : ℝ) : (c * x) ^ 4 ≤ M ^ 4 * x ^ 4 := by
      have hc4 : c ^ 4 = |c| ^ 4 := by rw [show |c| ^ 4 = (|c| ^ 2) ^ 2 by ring, sq_abs]; ring
      rw [mul_pow, hc4]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg c) hc 4) (by positivity)
    linarith [h2, pow4_le hw0_le (Ff (D.traj t ω)), pow4_le hwt_le (Ff (D.traj 0 ω))]
  have hint_le := integral_mono
    ((integrable_pow_four_iff_memLp_four hmem.aestronglyMeasurable).mpr hmem)
    ((hFt4.const_mul (8 * M ^ 4)).add (hF04.const_mul (8 * M ^ 4))) hpt
  dsimp only [Pi.add_apply, Pi.sub_apply] at hint_le
  have hFt_eq : ∫ ω, (Ff (D.traj t ω)) ^ 4 ∂P = ∫ x, (Ff x) ^ 4 ∂μ :=
    (D.hasLaw_traj t).integral_comp (hFf_meas.pow_const 4).aestronglyMeasurable
  have hF0_eq : ∫ ω, (Ff (D.traj 0 ω)) ^ 4 ∂P = ∫ x, (Ff x) ^ 4 ∂μ :=
    (D.hasLaw_traj 0).integral_comp (hFf_meas.pow_const 4).aestronglyMeasurable
  rw [integral_add (hFt4.const_mul _) (hF04.const_mul _), integral_const_mul,
    integral_const_mul] at hint_le
  dsimp only [Function.comp_apply] at hint_le
  rw [hFt_eq, hF0_eq] at hint_le
  exact ⟨hmem, hint_le.trans_eq (by ring)⟩

/-- `BrownianIntegrable` regularity for every coordinate of the stochastic integral inside `heRemB`
($\mathrm{Fterm}$). -/
theorem brownianIntegrable_heRemB
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hF_L4 : MemLp ((D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) : 𝒳 → ℝ) 4 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1)) {T : ℝ} (hT : 0 < T) (k : κ) :
    BrownianIntegrable ℱ P
      (fun t ω ↦ (if (t : ℝ) ≤ T then
        ∫ s in (0 : ℝ)..(t : ℝ), derivWithin w (Icc 0 1) (((t : ℝ) - s) / T) *
          (D.poissonSol hdec hf.to_two : Lp ℝ 2 μ) (D.traj s.toNNReal ω) else 0) *
        (D.diffGrad (D.poissonSol hdec hg.to_two) k) (D.traj t ω)) := by
  have := D.isProbabilityMeasure
  let Ff : 𝒳 → ℝ := (D.poissonSol hdec hf.to_two : Lp ℝ 2 μ)
  have hFf_meas : Measurable Ff := (Lp.stronglyMeasurable _).measurable
  let w₁ : ℝ → ℝ := derivWithin w (Icc 0 1)
  have hw₁_cont := continuousOn_derivWithin_Icc hw
  obtain ⟨M₁, hM₁, hw₁_bdd⟩ := exists_nonneg_bound_Icc hw₁_cont
  let K : ℝ≥0 × ℝ → ℝ := fun q ↦ w₁ (clampUnit (((q.1 : ℝ) - q.2) / T))
  have hK_cont : Continuous K := (continuous_comp_clampUnit hw₁_cont).comp
    (((NNReal.continuous_coe.comp continuous_fst).sub continuous_snd).div_const T)
  have hcut_raw := isStronglyPredictable_ite_le (isStronglyPredictable_intervalIntegral_kernel
    hK_cont.measurable (isStronglyPredictable_traj_comp D hFf_meas)) T
  have hcut_pred : IsStronglyPredictable ℱ (fun (t : ℝ≥0) (ω : Ω) ↦ if (t : ℝ) ≤ T then
      ∫ s in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - s) / T) * Ff (D.traj s.toNNReal ω) else 0) :=
    (show (fun (t : ℝ≥0) (ω : Ω) ↦ if (t : ℝ) ≤ T then
          ∫ s in (0 : ℝ)..(t : ℝ), K (t, s) * Ff (D.traj s.toNNReal ω) else 0) =
        fun (t : ℝ≥0) (ω : Ω) ↦ if (t : ℝ) ≤ T then
          ∫ s in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - s) / T) * Ff (D.traj s.toNNReal ω) else 0 by
      ext t ω; by_cases ht : (t : ℝ) ≤ T <;> simp only [ht, ↓reduceIte]
      refine intervalIntegral.integral_congr_ae (.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le t.coe_nonneg] at hs
      dsimp only [K]; rw [clampUnit_sub_div_eq hT hs.1.le hs.2 ht]) ▸ hcut_raw
  refine brownianIntegrable_cutoff_mul_diffGrad D (D.poissonSol hdec hg.to_two) hchiG hcut_pred
    (C := M₁ ^ 4 * T ^ 4 * ∫ x, (Ff x) ^ 4 ∂μ) (fun t ht ↦ ?_) k
  have hsm : StronglyMeasurable
      (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), w₁ (((t : ℝ) - s) / T) * Ff (D.traj s.toNNReal ω)) := by
    simpa only [ht, ↓reduceIte] using (hcut_pred.stronglyAdapted t).mono (ℱ.le t)
  obtain ⟨hmem, hle⟩ := memLp_four_conv_traj_le D hFf_meas hF_L4 (t := t)
    (ker := fun s ↦ w₁ (((t : ℝ) - s) / T)) hM₁
    (fun s hs ↦ clampUnit_sub_div_eq hT hs.1.le hs.2 ht ▸ hw₁_bdd _) hsm.aestronglyMeasurable
  exact ⟨hmem, hle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ t.coe_nonneg ht 4) (pow_nonneg hM₁ 4))
    (integral_nonneg fun _ ↦ by positivity))⟩

/-- Exact Itô variance identity for the outer martingale `T⁻¹ * heMartingaleTerm`:
$\mathrm{Var}(T^{-1} M_T) = T^{-2} \int_0^T \mathbf{E}[N_t^2 \chi_G(X_t)]\,\mathrm{d}t$. -/
theorem variance_inv_mul_heMartingaleTerm_eq
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ}
    (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 4 μ) (hg : MemLpZero g 4 μ)
    (hchiF : MemLp (D.chi (D.poissonSol hdec hf.to_two)) 2 μ)
    (hchiG : MemLp (D.chi (D.poissonSol hdec hg.to_two)) 2 μ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1)) {T : ℝ} (hT : 0 < T) :
    variance (fun ω ↦ T⁻¹ * heMartingaleTerm D hdec hf hg w T ω) P =
      (T ^ 2)⁻¹ * ∫ t in (0 : ℝ)..T, ∫ ω,
        (heMartingaleInner D hdec hf w T t.toNNReal ω) ^ 2 *
          D.chi (D.poissonSol hdec hg.to_two) (D.traj t.toNNReal ω) ∂P := by
  have := D.isProbabilityMeasure
  let G := D.poissonSol hdec hg.to_two
  let H : κ → ℝ≥0 → Ω → ℝ := fun k t ω' ↦
    (if (t : ℝ) ≤ T then heMartingaleInnerCont D hdec hf w T t ω' else 0) *
      (D.diffGrad G k) (D.traj t ω')
  have hH_bi := brownianIntegrable_heMartingaleTerm D hdec hf hg hchiF hchiG hw hT
  have hM_mem : MemLp (heMartingaleTerm D hdec hf hg w T) 2 P := by
    rw [heMartingaleTerm_def]
    exact D.isFilteredIndepPreBrownian.memLp_indepMultiIto D.ae_continuous_W hH_bi T.toNNReal
  have hM_mean : ∫ ω, heMartingaleTerm D hdec hf hg w T ω ∂P = 0 := by
    rw [heMartingaleTerm_def]
    exact D.isFilteredIndepPreBrownian.integral_indepMultiIto_eq_zero
      D.ae_continuous_W hH_bi T.toNNReal
  rw [variance_const_mul, inv_pow,
    variance_of_integral_eq_zero hM_mem.aestronglyMeasurable.aemeasurable hM_mean]
  congr 1
  rw [heMartingaleTerm_def,
    D.isFilteredIndepPreBrownian.integral_sq_indepMultiIto D.ae_continuous_W hH_bi T.toNNReal]
  let T₀ : ℝ≥0 := T.toNNReal
  have hsq_prod : Integrable (fun q : ℝ≥0 × Ω ↦ ∑ k : κ, (H k q.1 q.2) ^ 2)
      ((timeMeasure T₀).prod P) :=
    integrable_finsetSum Finset.univ fun k _ ↦ ((hH_bi k).memLp_timeMeasure T₀).integrable_sq
  have hqv_ae : multiItoQuadVar H T₀ =ᵐ[P]
      fun ω ↦ ∫ s in Ioc 0 T₀, ∑ k : κ, (H k s ω) ^ 2 ∂nnvolume := by
    have hcoord (k : κ) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (H k s ω) ^ 2) (Ioc 0 T₀) nnvolume := by
      filter_upwards [((hH_bi k).memLp_timeMeasure T₀).integrable_sq.prod_left_ae] with ω hω
      simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
        Function.uncurry_apply_pair] using hω
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    simp only [multiItoQuadVar_apply, itoQuadVar_apply]
    exact (integral_finsetSum Finset.univ fun k _ ↦ hω k).symm
  rw [integral_congr_ae hqv_ae,
    integral_prod_nnvolume_eq D T₀ (F := fun s ω ↦ ∑ k : κ, (H k s ω) ^ 2) hsq_prod,
    ← intervalIntegral_toNNReal_eq_nnvolume _ hT.le]
  refine intervalIntegral.integral_congr_ae (.of_forall fun t ht ↦ ?_)
  rw [uIoc_of_le hT.le] at ht
  have ht_le : (t.toNNReal : ℝ) ≤ T := by rw [Real.coe_toNNReal t ht.1.le]; exact ht.2
  have hsum_eq (ω : Ω) :
      ∑ k : κ, (H k t.toNNReal ω) ^ 2 =
        (heMartingaleInnerCont D hdec hf w T t.toNNReal ω) ^ 2 * D.chi G (D.traj t.toNNReal ω) := by
    dsimp only [H]; simp only [ht_le, ↓reduceIte, mul_pow, ← Finset.mul_sum, D.chi_apply]
  simp_rw [hsum_eq]
  refine integral_congr_ae ?_
  filter_upwards [heMartingaleInnerCont_ae_eq_heMartingaleInner D hdec hf hw hT ht_le] with ω hω
  rw [hω]

end MartingaleProperties

end Papers.arxiv_2410_00278

end
end
