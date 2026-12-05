module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \\ the Gauss-Green Formula\\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.CauchyFluxGlobalRecovery
import PaperLib.MeasureTheory.Constructions.MeasureDisintegration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Hyperplane Disintegration and Uniqueness of the Representing Divergence-Measure Field

This module formalizes Section 8.2 (`\label{sec:flux_field_unique}`, Lemma 8.3 and Theorem 8.4,
lines 3652–3797) of Gui-Qiang G. Chen, Christopher Irving, and Monica Torres, *Extended
Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes* (`arXiv:2410.09214v1`),
under standard Lean axioms, together with the two-dimensional endpoint-jump counterexample to the
literal continuity domain in Lemma 7.13.

## Main declarations & source correspondence

- **Lemma 8.3 (`\label{lem:hyperplane_reconstruct}`, `\label{eq:hyperplane_trace_equality}`,
  lines 3666–3756)**:
  `coordSignedMeasure_eq_constructedFluxCoordMeasure`,
  `coordSignedMeasure_eq_integral_normalTrace_hyperplane`,
  `IsCoordHyperplaneDisintegration`, `exists_isCoordHyperplaneDisintegration`,
  `hyperplane_disintegration_of_isExtendedDivMeasure`.
- **Theorem 8.4 (`\label{thm:flux_unique}`, `\label{eq:normaltrace_unique}`, lines 3758–3796)**:
  `eq_constructedFluxField_of_forall_hasNormalTraceMeasure`,
  `eq_constructedFluxField_of_forall_adaptedOpenClass`.
- **Two-dimensional endpoint-jump counterexample for Lemma 7.13**:
  `exists_cauchyFlux_openCube_not_continuousOn_compl_subset_Ioo`.

## Formalization notes

- In Lemma 7.13 (`main.tex:3139–3143`, `arXiv:2410.09214v1`),
  `exists_cauchyFlux_openCube_not_continuousOn_compl_subset_Ioo` exhibits on $\mathbb{R}^2$
  ($n = 2 \ge 2$) a divergence-free Cauchy flux and good cube $Q = (a_1, b_1) \times (a_2, b_2)
  \Subset \Omega$ whose hyperplane slice map fails to be continuous on $\mathbb{R} \setminus N$ for
  every $\mathcal{L}^1$-null subset $N \subseteq (a_1, b_1)$, justifying the endpoint inclusion
  $\{a_j, b_j\} \subseteq \mathcal{N}_{j,Q}$ in `exists_null_set_cube_flux_continuity`.
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory MeasureTheory.Measure Metric
  ProbabilityTheory Set TopologicalSpace
open scoped CompactlySupported ContDiff ENNReal MeasureTheory NNReal RealInnerProductSpace Topology

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 1. Lemma 8.3: Coordinate hyperplane disintegration of $\mathbf{F} \in
\mathcal{DM}^{\mathrm{ext}}(\Omega)$ -/

section HyperplaneDisintegration

variable {n : ℕ}

theorem exists_mem_Ioo_of_ae_Ioi {P : ℝ → Prop}
    (hae : ∀ᵐ δ ∂(volume.restrict (Ioi (0 : ℝ))), P δ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) : ∃ δ ∈ Ioo a b, P δ := by
  by_contra! hnone
  refine (Real.volume_Ioo ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    (measure_mono_null ?_ (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioi).mp hae)))
  exact fun δ hδ himp ↦ hnone δ hδ (himp (ha.trans_lt hδ.1))

/-- **Lemma 8.3 (constructed-measure form, `\label{lem:hyperplane_reconstruct}`)**: for every
$\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$ and coordinate $j$,
$F_j = \mathrm{constructedFluxCoordMeasure}\,\Omega\,(-\mathrm{div}\,\mathbf{F})\,|\mathbf{F}|\,
(\mathrm{normalTraceCauchyFlux}\,\Omega\,\mathbf{F})\,j$. -/
theorem coordSignedMeasure_eq_constructedFluxCoordMeasure (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (j : Fin n) :
    coordSignedMeasure F j =
      constructedFluxCoordMeasure (Ω : Set (Euc (Fin n)))
        (-divMeasure (Ω : Set (Euc (Fin n))) F) F.variation
        (normalTraceCauchyFlux Ω F) j := by
  let Ωs : Set (Euc (Fin n)) := Ω
  let σ_F : SignM n := -divMeasure Ωs F
  let μ_F : Measure (Euc (Fin n)) := F.variation
  let ℱ_F := normalTraceCauchyFlux Ω F
  have hμ_conc : IsMeasureConcentratedOn μ_F Ωs :=
    isConcentratedOn_iff_isMeasureConcentratedOn_variation.mp hF.isConcentratedOn
  have hℱ_F : IsCauchyFlux Ωs σ_F μ_F ℱ_F :=
    isCauchyFlux_normalTraceCauchyFlux Ω hF hμ_conc le_rfl
  refine signedMeasure_eq_of_isConcentratedOn_of_integral_smooth_eq Ω.isOpen
    (isConcentratedOn_iff.mpr <| nonpos_iff_eq_zero.mp <|
      (variation_coordSignedMeasure_le F j Ωsᶜ).trans_eq
        (isConcentratedOn_iff.mp hF.isConcentratedOn))
    (isConcentratedOn_constructedFluxCoordMeasure Ωs σ_F μ_F ℱ_F j)
    fun ψ hψ hcψ hsψ ↦ ?_
  obtain ⟨Mψ, hMψ⟩ := hψ.continuous.norm.bddAbove_range_of_hasCompactSupport hcψ.norm
  have hψ_bdd (x : Euc (Fin n)) : |ψ x| ≤ max Mψ 0 :=
    (Real.norm_eq_abs _).symm.trans_le ((hMψ ⟨x, rfl⟩).trans (le_max_left _ _))
  rw [(integral_constructedFluxCoordMeasure_eq hℱ_F j hψ.continuous.measurable hψ_bdd).2]
  obtain ⟨R₀, hR₀⟩ := hcψ.isCompact.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0 + 1
  have hψ_R {x : Euc (Fin n)} (hx : x ∈ tsupport ψ) : |x.ofLp j| < R := by
    have hn := mem_closedBall_zero_iff.mp (hR₀ hx)
    have hj := (PiLp.norm_apply_le x j).trans hn
    rw [Real.norm_eq_abs] at hj
    exact hj.trans_lt ((le_max_left R₀ 0).trans_lt (by dsimp [R]; linarith))
  have hts_cc : IsCompactlyContained (tsupport ψ) Ωs :=
    isCompactlyContained_iff.mpr
      ⟨by rw [(isClosed_tsupport ψ).closure_eq]; exact hcψ.isCompact,
        by rw [(isClosed_tsupport ψ).closure_eq]; exact hsψ⟩
  obtain ⟨δ₀, hδ₀, hsub_δ₀⟩ := exists_pos_isCompactlyContained_exhaustionDomain Ω.isOpen hts_cc
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hE_str, -⟩ := exists_mem_Ioo_of_ae_Ioi
    (ae_exhaustionDomain_mem_strongAdaptedOpenClass Ω.isOpen hμ_conc) le_rfl hδ₀
  let E_δ := exhaustionDomain Ωs δ
  have hts_E : tsupport ψ ⊆ E_δ := subset_closure.trans (hsub_δ₀ δ hδ_pos hδ_lt.le).closure_subset
  let τ : ℝ → SignM n := hyperplaneFluxSliceMeasure Ωs σ_F μ_F ℱ_F j
  have hτ_out {t : ℝ} (ht : t ∉ Ioo (-R) R) : ∫ᵛ x, ψ x ∂[mulRR; τ t] = 0 := by
    have hconc := (isConcentratedOn_hyperplaneFluxSliceMeasure Ωs σ_F μ_F ℱ_F j t).mono
      inter_subset_right
    refine VectorMeasure.integral_eq_zero_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hconc)] with x hx
    have hxj : x.ofLp j = t := by simpa [mem_coordHyperplane] using hx
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ ht ?_
    have habs := hψ_R hm
    rw [hxj, abs_lt] at habs; exact habs
  have hset_int : (∫ t : ℝ, (∫ᵛ x, ψ x ∂[mulRR; τ t]) ∂volume) =
      ∫ t in Ioo (-R) R, (∫ᵛ x, ψ x ∂[mulRR; τ t]) ∂volume :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ ht ↦ hτ_out ht).symm
  rw [hset_int]
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hts_grad : tsupport (gradient ψ) ⊆ tsupport ψ :=
    closure_minimal (fun _ hx ↦ by
      by_contra hx'; exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hx']))
      (isClosed_tsupport ψ)
  have hae_slice : ∀ᵐ t : ℝ ∂(volume.restrict (Ioo (-R) R)),
      (∫ᵛ x, ψ x ∂[mulRR; τ t]) =
        -∫ᵛ x, (coordHalfSpacePos j t).indicator (gradient ψ) x ∂[innerSL ℝ; F] -
          ∫ᵛ x, (coordHalfSpacePos j t).indicator ψ x ∂[mulRR; divMeasure Ωs F] := by
    have hbad := volume_badHyperplaneSetK Ω.isOpen σ_F hμ_conc j
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hbad)] with t htK
    have htMu : t ∉ badHyperplaneSetMu Ωs μ_F j := fun hm ↦
      htK (badHyperplaneSetMu_union_sigma_subset_badHyperplaneSetK Ωs σ_F μ_F j (Or.inl hm))
    have htend := tendstoWeakStarOn_coordHalfSpacePos_of_notMem htMu
    let U_t := coordHalfSpacePos j t ∩ E_δ
    have hUt_ad : U_t ∈ adaptedOpenClass Ωs μ_F :=
      inter_exhaustionDomain_mem_adaptedOpenClass Ω.isOpen (isOpen_coordHalfSpacePos j t) htend
        hδ_pos hE_str
    obtain ⟨ν_t, hν_t, -⟩ := existsUnique_hasNormalTraceMeasure_of_mem_adaptedOpenClass Ω hF le_rfl
      hUt_ad
    have hres_eq : (τ t).restrict E_δ = ν_t.restrict E_δ := by
      dsimp only [τ]
      rw [hyperplaneFluxSliceMeasure_def, ite_eq_right htK,
        extendedCauchyFluxMeasure_restrict_exhaustionDomain hℱ_F (isOpen_coordHalfSpacePos j t)
          htend hδ_pos hE_str]
      have hc : cauchyFluxMeasure Ωs ℱ_F U_t = ν_t :=
        cauchyFluxMeasure_normalTraceCauchyFlux Ω hF hμ_conc le_rfl hUt_ad hν_t
      rw [hc]
    have hEm := (isOpen_exhaustionDomain Ω.isOpen δ).measurableSet
    have hint_res (v : SignM n) : ∫ᵛ x, ψ x ∂[mulRR; v.restrict E_δ] = ∫ᵛ x, ψ x ∂[mulRR; v] := by
      have h0 : ∫ᵛ x in E_δᶜ, ψ x ∂[mulRR; v] = 0 :=
        VectorMeasure.setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hts_E hm)
      have hadd := VectorMeasure.setIntegral_add_compl (B := mulRR) (μ := v) hEm
        (hψ.continuous.integrable_of_hasCompactSupport hcψ)
      rwa [h0, add_zero] at hadd
    rw [← hint_res (τ t), hres_eq, hint_res ν_t,
      ← (hasNormalTraceMeasure_iff.mp hν_t).2 ψ hψ1 hcψ hsψ, normalTraceC1_def]
    have hind_grad :
        U_t.indicator (gradient ψ) = (coordHalfSpacePos j t).indicator (gradient ψ) := by
      ext x; by_cases hx : x ∈ tsupport (gradient ψ)
      · have hxE : x ∈ E_δ := hts_E (hts_grad hx)
        by_cases hxt : x ∈ coordHalfSpacePos j t
        · have hxU : x ∈ U_t := ⟨hxt, hxE⟩
          rw [indicator_of_mem hxU, indicator_of_mem hxt]
        · have hxU : x ∉ U_t := fun h ↦ hxt h.1
          rw [indicator_of_notMem hxU, indicator_of_notMem hxt]
      · rw [indicator_apply_eq_zero.mpr fun _ ↦ image_eq_zero_of_notMem_tsupport hx,
          indicator_apply_eq_zero.mpr fun _ ↦ image_eq_zero_of_notMem_tsupport hx]
    have hind_ψ : U_t.indicator ψ = (coordHalfSpacePos j t).indicator ψ := by
      ext x; by_cases hx : x ∈ tsupport ψ
      · have hxE : x ∈ E_δ := hts_E hx
        by_cases hxt : x ∈ coordHalfSpacePos j t
        · have hxU : x ∈ U_t := ⟨hxt, hxE⟩
          rw [indicator_of_mem hxU, indicator_of_mem hxt]
        · have hxU : x ∉ U_t := fun h ↦ hxt h.1
          rw [indicator_of_notMem hxU, indicator_of_notMem hxt]
      · rw [indicator_apply_eq_zero.mpr fun _ ↦ image_eq_zero_of_notMem_tsupport hx,
          indicator_apply_eq_zero.mpr fun _ ↦ image_eq_zero_of_notMem_tsupport hx]
    rw [hind_grad, hind_ψ]
  rw [integral_congr_ae hae_slice]
  let μI : Measure ℝ := volume.restrict (Ioo (-R) R)
  have : IsFiniteMeasure μI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hgrad_hc : HasCompactSupport (gradient ψ) :=
    HasCompactSupport.of_support_subset_isCompact hcψ.isCompact
      ((subset_tsupport _).trans hts_grad)
  have hgrad_int : F.Integrable (gradient ψ) :=
    ((InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
      (hψ1.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport hgrad_hc
  obtain ⟨Mgrad, hMgrad⟩ := ((InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
    (hψ1.continuous_fderiv one_ne_zero)).norm.bddAbove_range_of_hasCompactSupport hgrad_hc.norm
  have hslice_len {x : Euc (Fin n)} (hx : |x.ofLp j| < R) :
      (∫ t : ℝ, (coordHalfSpacePos j t).indicator (fun _ ↦ (1 : ℝ)) x ∂μI) = x.ofLp j + R := by
    have hind_eq (t : ℝ) : (coordHalfSpacePos j t).indicator (fun _ : Euc (Fin n) ↦ (1 : ℝ)) x =
        (Iio (x.ofLp j)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t := by
      by_cases ht : t < x.ofLp j <;> simp [ht]
    simp_rw [hind_eq]
    rw [integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply measurableSet_Iio, Iio_inter_Ioo,
      min_eq_left (abs_lt.mp hx).2.le, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [(abs_lt.mp hx).1])]
    ring
  have hfub_scalar (v : SignM n) {f : Euc (Fin n) → ℝ} (hf_cont : Continuous f)
      (hsf : tsupport f ⊆ tsupport ψ) {Mf : ℝ} (hMf : ∀ x, |f x| ≤ Mf) :
      Integrable (fun t : ℝ ↦ ∫ᵛ x, (coordHalfSpacePos j t).indicator f x ∂[mulRR; v]) μI ∧
        (∫ t : ℝ, (∫ᵛ x, (coordHalfSpacePos j t).indicator f x ∂[mulRR; v]) ∂μI) =
          ∫ᵛ x, ((x.ofLp j + R) * f x) ∂[mulRR; v] := by
    let K : ℝ → Euc (Fin n) → ℝ := fun t x ↦ (coordHalfSpacePos j t).indicator f x
    have hK_meas : Measurable (uncurry K) := by
      have hp : MeasurableSet {p : ℝ × Euc (Fin n) | p.1 < p.2.ofLp j} :=
        isOpen_lt continuous_fst ((EuclideanSpace.proj j).continuous.comp continuous_snd)
          |>.measurableSet
      have heq : uncurry K = {p : ℝ × Euc (Fin n) | p.1 < p.2.ofLp j}.indicator
          (fun p ↦ f p.2) := by
        ext ⟨t, x⟩; by_cases h : t < x.ofLp j <;> simp [K, h]
      rw [heq]; exact (hf_cont.measurable.comp measurable_snd).indicator hp
    have hK_int : Integrable (uncurry K) (μI.prod v.variation) :=
      Integrable.of_bound hK_meas.aestronglyMeasurable (max Mf 0) (ae_of_all _ fun ⟨t, x⟩ ↦ by
        rw [Real.norm_eq_abs]; dsimp [K]
        by_cases h : x ∈ coordHalfSpacePos j t
        · simp only [h, indicator_of_mem]; exact (hMf x).trans (le_max_left _ _)
        · simp [h])
    have hint_t : Integrable (fun t : ℝ ↦ ∫ᵛ x, K t x ∂[mulRR; v]) μI := by
      have hpos_le : v.toJordanDecomposition.posPart ≤ v.variation := by
        rw [← v.totalVariation_eq_variation, SignedMeasure.totalVariation]
        exact Measure.le_intro fun _ _ _ ↦ le_self_add
      have hneg_le : v.toJordanDecomposition.negPart ≤ v.variation := by
        rw [← v.totalVariation_eq_variation, SignedMeasure.totalVariation]
        exact Measure.le_intro fun _ _ _ ↦ le_add_self
      have hp := (hK_int.mono_measure (Measure.prod_mono le_rfl hpos_le)).integral_prod_left
      have hn := (hK_int.mono_measure (Measure.prod_mono le_rfl hneg_le)).integral_prod_left
      refine (hp.sub hn).congr ?_
      filter_upwards [show ∀ᵐ t ∂μI, v.Integrable (K t) by
        simpa [uncurry] using hK_int.prod_right_ae] with t ht
      exact (integral_mulRR_eq_sub_jordan v ht).symm
    refine ⟨hint_t, ?_⟩
    rw [integral_integral_mulRR_swap μI v hK_int]
    refine VectorMeasure.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ tsupport f
    · have hpull : (fun t : ℝ ↦ K t x) = fun t ↦
          (coordHalfSpacePos j t).indicator (fun _ ↦ (1 : ℝ)) x * f x := by
        ext t; by_cases ht : x ∈ coordHalfSpacePos j t <;> simp [K, ht]
      simp_rw [hpull, integral_mul_const, hslice_len (hψ_R (hsf hx))]
    · have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hK0 (t : ℝ) : K t x = 0 := by
        by_cases ht : x ∈ coordHalfSpacePos j t <;> simp [K, ht, h0]
      simp [hK0, h0]
  obtain ⟨hint_div, hval_div⟩ := hfub_scalar (divMeasure Ωs F) hψ.continuous subset_rfl hψ_bdd
  have hfub_grad_i (i : Fin n) :
      Integrable (fun t : ℝ ↦ ∫ᵛ x, ((coordHalfSpacePos j t).indicator (gradient ψ) x).ofLp i
          ∂[mulRR; coordSignedMeasure F i]) μI ∧
        (∫ t : ℝ, (∫ᵛ x, ((coordHalfSpacePos j t).indicator (gradient ψ) x).ofLp i
            ∂[mulRR; coordSignedMeasure F i]) ∂μI) =
          ∫ᵛ x, ((x.ofLp j + R) * (gradient ψ x).ofLp i) ∂[mulRR; coordSignedMeasure F i] := by
    have hind_ofLp (t : ℝ) (x : Euc (Fin n)) :
        ((coordHalfSpacePos j t).indicator (gradient ψ) x).ofLp i =
          (coordHalfSpacePos j t).indicator (fun y ↦ (gradient ψ y).ofLp i) x := by
      by_cases ht : x ∈ coordHalfSpacePos j t <;> simp [ht]
    simp_rw [hind_ofLp]
    refine hfub_scalar (coordSignedMeasure F i)
      ((EuclideanSpace.proj i).continuous.comp
        ((InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
          (hψ1.continuous_fderiv one_ne_zero)))
      ((closure_minimal (fun x hx ↦ subset_tsupport _
          (Function.mem_support.mpr fun h0 ↦ (Function.mem_support.mp hx) (by simp [h0])))
        (isClosed_tsupport _)).trans hts_grad)
      (Mf := max Mgrad 0) fun x ↦ ?_
    exact (Real.norm_eq_abs _).symm.trans_le
      ((PiLp.norm_apply_le (gradient ψ x) i).trans ((hMgrad ⟨x, rfl⟩).trans (le_max_left _ _)))
  have hdecomp_grad (t : ℝ) :
      (∫ᵛ x, (coordHalfSpacePos j t).indicator (gradient ψ) x ∂[innerSL ℝ; F]) =
        ∑ i : Fin n, ∫ᵛ x, ((coordHalfSpacePos j t).indicator (gradient ψ) x).ofLp i
          ∂[mulRR; coordSignedMeasure F i] :=
    integral_innerSL_eq_sum_coordSignedMeasure F
      (hgrad_int.indicator (isOpen_coordHalfSpacePos j t).measurableSet)
  simp_rw [hdecomp_grad]
  have hint_grad_sum : Integrable (fun t : ℝ ↦ ∑ i : Fin n,
      ∫ᵛ x, ((coordHalfSpacePos j t).indicator (gradient ψ) x).ofLp i
        ∂[mulRR; coordSignedMeasure F i]) μI :=
    integrable_finset_sum_real _ fun i _ ↦ (hfub_grad_i i).1
  have heq_neg (t : ℝ) :
      -(∑ i : Fin n, ∫ᵛ x, ((coordHalfSpacePos j t).indicator (gradient ψ) x).ofLp i
          ∂[mulRR; coordSignedMeasure F i]) -
        (∫ᵛ x, (coordHalfSpacePos j t).indicator ψ x ∂[mulRR; divMeasure Ωs F]) =
      -((∑ i : Fin n, ∫ᵛ x, ((coordHalfSpacePos j t).indicator (gradient ψ) x).ofLp i
          ∂[mulRR; coordSignedMeasure F i]) +
        (∫ᵛ x, (coordHalfSpacePos j t).indicator ψ x ∂[mulRR; divMeasure Ωs F])) := by ring
  simp_rw [heq_neg]
  rw [integral_neg, integral_add hint_grad_sum hint_div,
    integral_finset_sum_real _ fun i _ ↦ (hfub_grad_i i).1, hval_div]
  simp_rw [(hfub_grad_i _).2]
  let proj_j : Euc (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
  let φ : Euc (Fin n) → ℝ := fun x ↦ (x.ofLp j + R) * ψ x
  have hφ_cd : ContDiff ℝ ∞ φ := (proj_j.contDiff.add contDiff_const).mul hψ
  have hφ_hc : HasCompactSupport φ := hcψ.mul_left
  have hφ_ts : tsupport φ ⊆ Ωs := tsupport_mul_subset_right.trans hsψ
  have hdiv_φ := integral_divMeasure_eq_neg_integral_gradient_smooth Ω.isOpen hF hφ_cd hφ_hc hφ_ts
  have hφ1 : ContDiff ℝ 1 φ := hφ_cd.of_le (by simp)
  have hgrad_φ_int : F.Integrable (gradient φ) :=
    ((InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
      (hφ1.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
      (hφ_hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun _ hx ↦ by
          by_contra hx'; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hx']))
          (isClosed_tsupport _)))
  have hgrad_φ_pt (x : Euc (Fin n)) (i : Fin n) :
      (gradient φ x).ofLp i =
        (if i = j then ψ x else 0) + (x.ofLp j + R) * (gradient ψ x).ofLp i := by
    let e_i : Euc (Fin n) := EuclideanSpace.single i 1
    have hg1 : (gradient φ x).ofLp i = fderiv ℝ φ x e_i := by
      rw [← inner_gradient_left (f := φ) (x := x) (y := e_i), PiLp.inner_apply]
      simp [e_i, EuclideanSpace.single]
    have hg2 : (gradient ψ x).ofLp i = fderiv ℝ ψ x e_i := by
      rw [← inner_gradient_left (f := ψ) (x := x) (y := e_i), PiLp.inner_apply]
      simp [e_i, EuclideanSpace.single]
    have hd_lin : HasFDerivAt (fun y : Euc (Fin n) ↦ y.ofLp j + R) proj_j x :=
      proj_j.hasFDerivAt.add_const R
    have hmul := (hd_lin.mul (hψ1.differentiable one_ne_zero x).hasFDerivAt).fderiv
    have happ := congrArg (fun L : Euc (Fin n) →L[ℝ] ℝ ↦ L e_i) hmul
    simp only [add_apply, smul_apply, smul_eq_mul] at happ
    rw [hg1, hg2]
    change (fderiv ℝ ((fun y : Euc (Fin n) ↦ y.ofLp j + R) * ψ) x) e_i = _
    rw [happ]
    have hpe : proj_j e_i = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp [proj_j, e_i, EuclideanSpace.single]
      · simp [proj_j, e_i, EuclideanSpace.single, hij, Ne.symm hij]
    rw [hpe]
    split_ifs <;> ring
  rw [integral_innerSL_eq_sum_coordSignedMeasure F hgrad_φ_int] at hdiv_φ
  have hsplit_i (i : Fin n) :
      (∫ᵛ x, (gradient φ x).ofLp i ∂[mulRR; coordSignedMeasure F i]) =
        (if i = j then ∫ᵛ x, ψ x ∂[mulRR; coordSignedMeasure F j] else 0) +
          ∫ᵛ x, ((x.ofLp j + R) * (gradient ψ x).ofLp i) ∂[mulRR; coordSignedMeasure F i] := by
    simp_rw [hgrad_φ_pt _ i]
    have hi1 : (coordSignedMeasure F i).Integrable (fun x ↦ if i = j then ψ x else 0) := by
      by_cases hij : i = j
      · subst hij; simpa using hψ.continuous.integrable_of_hasCompactSupport hcψ
      · simp [hij]
    have hi2 : (coordSignedMeasure F i).Integrable
        (fun x ↦ (x.ofLp j + R) * (gradient ψ x).ofLp i) :=
      (((EuclideanSpace.proj j).continuous.add continuous_const).mul
        ((EuclideanSpace.proj i).continuous.comp
          ((InnerProductSpace.toDual ℝ (Euc (Fin n))).symm.continuous.comp
            (hψ1.continuous_fderiv one_ne_zero)))).integrable_of_hasCompactSupport
        ((hcψ.isCompact.of_isClosed_subset (isClosed_tsupport _) hts_grad).of_isClosed_subset
          (isClosed_tsupport _) (tsupport_mul_subset_right.trans
            (closure_minimal (fun x hx ↦ subset_tsupport _ fun hg0 ↦
              hx (by change (gradient ψ x).ofLp i = 0; simp [hg0]))
              (isClosed_tsupport _))))
    rw [VectorMeasure.integral_fun_add hi1 hi2]
    congr 1
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simp only [hsplit_i, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    at hdiv_φ
  dsimp [φ] at hdiv_φ
  linarith

/-- **Set-level Lemma 8.3 (`\label{lem:hyperplane_reconstruct}`)**: for every
$\mathbf{F} \in \mathcal{DM}^{\mathrm{ext}}(\Omega)$, coordinate $j$, and Borel set $S$,
$F_j(S) = \int_{\mathbb{R}} \widetilde{\mathcal{F}}_{H_{j,+}^t}(S \cap \partial H_{j,+}^t)\,
\mathrm{d}t$. -/
theorem coordSignedMeasure_eq_integral_normalTrace_hyperplane (Ω : Opens (Euc (Fin n)))
    {F : VecM n} (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (j : Fin n)
    {S : Set (Euc (Fin n))} (hS : MeasurableSet S) :
    coordSignedMeasure F j S =
      ∫ t : ℝ, extendedCauchyFluxMeasure (Ω : Set (Euc (Fin n))) (normalTraceCauchyFlux Ω F)
        (coordHalfSpacePos j t) (S ∩ coordHyperplane j t) ∂volume := by
  have hμ_conc : IsMeasureConcentratedOn F.variation (Ω : Set (Euc (Fin n))) :=
    isConcentratedOn_iff_isMeasureConcentratedOn_variation.mp hF.isConcentratedOn
  have hℱ_F := isCauchyFlux_normalTraceCauchyFlux Ω hF hμ_conc le_rfl
  rw [coordSignedMeasure_eq_constructedFluxCoordMeasure Ω hF j,
    constructedFluxCoordMeasure_apply hℱ_F j hS]

/-- Disintegration $s = \tau \otimes_{\partial H_{j,+}^t} \tilde{s}_t$ of a signed Borel measure
`s` on $\mathbb{R}^n$ along the coordinate hyperplanes $\partial H_{j,+}^t = \{x : x_j = t\}$
(`main.tex` Eq. 8.11). -/
def IsCoordHyperplaneDisintegration (j : Fin n) (s : SignM n) (τ : Measure ℝ)
    (sSlice : ℝ → SignM n) : Prop :=
  IsFiniteMeasure τ ∧
    (∀ B : Set (Euc (Fin n)), MeasurableSet B → Measurable (fun t ↦ sSlice t B)) ∧
    (∀ B : Set (Euc (Fin n)), MeasurableSet B → Measurable (fun t ↦ (sSlice t).variation B)) ∧
    (∀ φ : Euc (Fin n) → ℝ, Measurable φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
      Measurable (fun t ↦ ∫ᵛ x, φ x ∂[mulRR; sSlice t])) ∧
    (∀ t : ℝ, IsConcentratedOn (sSlice t) (coordHyperplane j t)) ∧
    (∀ᵐ t ∂τ, (sSlice t).variation (coordHyperplane j t) = 1) ∧
    (∀ φ : Euc (Fin n) → ℝ, Measurable φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
      ∫ᵛ x, φ x ∂[mulRR; s] = ∫ t, (∫ᵛ x, φ x ∂[mulRR; sSlice t]) ∂τ) ∧
    (∀ B : Set (Euc (Fin n)), MeasurableSet B →
      s.variation B = ∫⁻ t, (sSlice t).variation B ∂τ)

theorem isCoordHyperplaneDisintegration_def (j : Fin n) (s : SignM n) (τ : Measure ℝ)
    (sSlice : ℝ → SignM n) :
    IsCoordHyperplaneDisintegration j s τ sSlice = (IsFiniteMeasure τ ∧
      (∀ B : Set (Euc (Fin n)), MeasurableSet B → Measurable (fun t ↦ sSlice t B)) ∧
      (∀ B : Set (Euc (Fin n)), MeasurableSet B → Measurable (fun t ↦ (sSlice t).variation B)) ∧
      (∀ φ : Euc (Fin n) → ℝ, Measurable φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
        Measurable (fun t ↦ ∫ᵛ x, φ x ∂[mulRR; sSlice t])) ∧
      (∀ t : ℝ, IsConcentratedOn (sSlice t) (coordHyperplane j t)) ∧
      (∀ᵐ t ∂τ, (sSlice t).variation (coordHyperplane j t) = 1) ∧
      (∀ φ : Euc (Fin n) → ℝ, Measurable φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
        ∫ᵛ x, φ x ∂[mulRR; s] = ∫ t, (∫ᵛ x, φ x ∂[mulRR; sSlice t]) ∂τ) ∧
      (∀ B : Set (Euc (Fin n)), MeasurableSet B →
        s.variation B = ∫⁻ t, (sSlice t).variation B ∂τ)) := (rfl)

/-- Every signed Borel measure on $\mathbb{R}^n$ admits a disintegration along the coordinate
hyperplanes $\partial H_{j,+}^t$. -/
theorem exists_isCoordHyperplaneDisintegration (j : Fin n) (s : SignM n) :
    ∃ (τ : Measure ℝ) (sSlice : ℝ → SignM n),
      IsCoordHyperplaneDisintegration j s τ sSlice := by
  let ν : Measure (Euc (Fin n)) := s.variation
  let π : Euc (Fin n) → ℝ := EuclideanSpace.proj j
  have hπ : Measurable π := (EuclideanSpace.proj j).continuous.measurable
  let g_rn := s.rnDeriv ν
  have hg_rn_m : Measurable g_rn := SignedMeasure.measurable_rnDeriv s ν
  let A₁ : Set (Euc (Fin n)) := {x | |g_rn x| = 1}
  have hA₁ : MeasurableSet A₁ :=
    (continuous_abs.measurable.comp hg_rn_m) (measurableSet_singleton 1)
  classical
  let g : Euc (Fin n) → ℝ := A₁.piecewise g_rn (fun _ ↦ 1)
  have hg_m : Measurable g := hg_rn_m.piecewise hA₁ measurable_const
  have hg_abs (x : Euc (Fin n)) : |g x| = 1 := by
    by_cases hx : x ∈ A₁
    · simp only [g, piecewise_eq_of_mem _ _ _ hx]; exact hx
    · simp [g, hx]
  have hg_ae : g =ᵐ[ν] g_rn :=
    ((VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one s).mono fun x hx ↦ by
      rwa [VectorMeasure.scalarRNDeriv_real, Real.norm_eq_abs] at hx).mono
      fun x (hx : x ∈ A₁) ↦ by simp [g, hx]
  have hs_eq : ν.withDensityᵥ g = s := by
    rw [WithDensityᵥEq.congr_ae hg_ae]
    exact SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation s ν Measure.AbsolutelyContinuous.rfl
  obtain ⟨N, κ, hdis⟩ := MeasureTheory.exists_isFiberwiseDisintegration hπ ν
  let τ : Measure ℝ := ν.map π
  let sSlice : ℝ → SignM n := fun t ↦ (κ t).withDensityᵥ g
  have hκ_fin (t : ℝ) : IsFiniteMeasure (κ t) := hdis.isFiniteMeasure t
  have hvar_slice (t : ℝ) : (sSlice t).variation = κ t :=
    variation_withDensityᵥ_of_abs_eq_one (κ t) hg_m hg_abs
  have hg_int_slice (t : ℝ) : Integrable g (κ t) :=
    Integrable.of_bound hg_m.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hg_abs x])
  have hfib_eq (t : ℝ) : π ⁻¹' {t} = coordHyperplane j t := by
    ext x; simp [π, mem_coordHyperplane]
  refine ⟨τ, sSlice, isCoordHyperplaneDisintegration_def j s τ sSlice ▸
    ⟨inferInstance, ?_, fun B hB ↦ by simp_rw [hvar_slice]; exact κ.measurable_coe hB, ?_,
      fun t ↦ ?_, ?_, ?_,
      fun B hB ↦ by simp_rw [hvar_slice]; exact (hdis.lintegral_apply_eq hB).symm⟩⟩
  · intro B hB
    have heq : (fun t ↦ sSlice t B) = fun t ↦ ∫ x, B.indicator g x ∂(κ t) := by
      ext t; change ((κ t).withDensityᵥ g) B = _
      rw [withDensityᵥ_apply (hg_int_slice t) hB, MeasureTheory.integral_indicator hB]
    rw [heq]; exact (hg_m.indicator hB).stronglyMeasurable.integral_kernel.measurable
  · intro φ hφ _
    have heq := funext fun t ↦ VectorMeasure.integral_mul_withDensityᵥ (f := φ) (hg_int_slice t)
    rw [heq]; exact (hφ.mul hg_m).stronglyMeasurable.integral_kernel.measurable
  · rw [isConcentratedOn_iff, hvar_slice t, ← hfib_eq t]
    by_cases htN : t ∈ N
    · simp [hdis.apply_eq_zero_of_mem htN]
    · exact hdis.fiber_compl_null_of_notMem htN
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hdis.map_null] with t htN
    rw [hvar_slice t, ← hfib_eq t]
    have hprob := hdis.isProbabilityMeasure_of_notMem htN
    have h0 := hdis.fiber_compl_null_of_notMem htN
    have hm : MeasurableSet (π ⁻¹' {t}) := hfib_eq t ▸ measurableSet_coordHyperplane j t
    have hu := measure_univ (μ := κ t)
    rw [← Set.union_compl_self (π ⁻¹' {t}), measure_union disjoint_compl_right hm.compl,
      h0, add_zero] at hu
    exact hu
  · intro φ hφ ⟨C, hC⟩
    have hg_int_ν : Integrable g ν := Integrable.of_bound hg_m.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hg_abs x])
    rw [← hs_eq, VectorMeasure.integral_mul_withDensityᵥ hg_int_ν,
      hdis.integral_eq_of_bounded (g := fun x ↦ φ x * g x)
        (hφ.mul hg_m).aestronglyMeasurable (C := max C 0) fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, hg_abs x, mul_one]; exact (hC x).trans (le_max_left C 0)]
    exact integral_congr_ae (ae_of_all _ fun t ↦
      (VectorMeasure.integral_mul_withDensityᵥ (hg_int_slice t)).symm)

private lemma ae_eq_zero_of_forall_setIntegral_Ioo_rat_eq_zero {h : ℝ → ℝ}
    (hh : Integrable h volume)
    (hzero : ∀ q₁ q₂ : ℚ, ∫ t in Ioo (q₁ : ℝ) (q₂ : ℝ), h t ∂volume = 0) :
    h =ᵐ[volume] 0 := by
  let h' : ℝ → ℝ := hh.1.mk h
  have hh_ae : h =ᵐ[volume] h' := hh.1.ae_eq_mk
  have hh'_m : Measurable h' := hh.1.measurable_mk
  have hh'_int : Integrable h' volume := hh.congr hh_ae
  let hp : ℝ → ℝ := fun t ↦ max (h' t) 0
  let hn : ℝ → ℝ := fun t ↦ max (-h' t) 0
  have hhp_m : Measurable hp := hh'_m.max measurable_const
  have hhn_m : Measurable hn := hh'_m.neg.max measurable_const
  have hhp_int : Integrable hp volume := hh'_int.pos_part
  have hhn_int : Integrable hn volume := hh'_int.neg.pos_part
  let νp : Measure ℝ := volume.withDensity (fun t ↦ ENNReal.ofReal (hp t))
  let νn : Measure ℝ := volume.withDensity (fun t ↦ ENNReal.ofReal (hn t))
  have hνp_fin : νp univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_ofReal_le_lintegral_eNorm hp).trans_lt hhp_int.hasFiniteIntegral
  have hνn_fin : νn univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_ofReal_le_lintegral_eNorm hn).trans_lt hhn_int.hasFiniteIntegral
  let 𝒜 : Set (Set ℝ) := {A | ∃ q₁ q₂ : ℚ, q₁ < q₂ ∧ A = Ioo (q₁ : ℝ) (q₂ : ℝ)}
  have hpi : IsPiSystem 𝒜 := by
    rintro A ⟨q₁, q₂, _, rfl⟩ B ⟨r₁, r₂, _, rfl⟩ hne
    rw [Ioo_inter_Ioo, ← Rat.cast_max, ← Rat.cast_min] at hne ⊢
    obtain ⟨z, hz1, hz2⟩ := hne
    have hlt : max q₁ r₁ < min q₂ r₂ := by
      exact_mod_cast (hz1.trans hz2 : ((max q₁ r₁ : ℚ) : ℝ) < ((min q₂ r₂ : ℚ) : ℝ))
    exact ⟨max q₁ r₁, min q₂ r₂, hlt, rfl⟩
  have hgen : MeasurableSpace.generateFrom 𝒜 = (inferInstance : MeasurableSpace ℝ) := by
    rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Ioo_rat]
    congr 1; ext A; simp [𝒜]
  have hexh : ∃ B : ℕ → Set ℝ, (∀ k, B k ∈ 𝒜 ∧ νp (B k) ≠ ⊤) ∧ (⋃ k, B k) = univ := by
    refine ⟨fun k ↦ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1),
      fun k ↦ ⟨⟨-(k + 1), k + 1, by linarith [Nat.cast_nonneg (α := ℚ) k], by push_cast; rfl⟩,
      ((measure_mono (subset_univ _)).trans_lt hνp_fin).ne⟩, eq_univ_of_forall fun t ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt |t|
    exact mem_iUnion.mpr ⟨k, by
      have habs := abs_lt.mp (hk.trans (lt_add_one (k : ℝ)))
      exact ⟨by linarith, by linarith⟩⟩
  have heq_𝒜 : ∀ A ∈ 𝒜, νp A = νn A := by
    rintro _ ⟨q₁, q₂, _, rfl⟩
    let I := Ioo (q₁ : ℝ) (q₂ : ℝ)
    have hdiff : ∫ t in I, (hp t - hn t) ∂volume = 0 := by
      have hpt (t : ℝ) : hp t - hn t = h' t := max_zero_sub_max_neg_zero_eq_self (h' t)
      simp_rw [hpt]
      rw [← setIntegral_congr_ae measurableSet_Ioo (hh_ae.mono fun _ h _ ↦ h)]
      exact hzero q₁ q₂
    rw [integral_sub hhp_int.integrableOn hhn_int.integrableOn, sub_eq_zero] at hdiff
    have hp_eq : (νp I).toReal = ∫ t in I, hp t ∂volume := by
      rw [withDensity_apply _ measurableSet_Ioo]
      exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
        hhp_m.aestronglyMeasurable.restrict).symm
    have hn_eq : (νn I).toReal = ∫ t in I, hn t ∂volume := by
      rw [withDensity_apply _ measurableSet_Ioo]
      exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
        hhn_m.aestronglyMeasurable.restrict).symm
    exact (ENNReal.toReal_eq_toReal_iff' ((measure_mono (subset_univ _)).trans_lt hνp_fin).ne
      ((measure_mono (subset_univ _)).trans_lt hνn_fin).ne).mp (by linarith)
  have hν_eq : νp = νn := measure_eq_of_eq_on_piSystem_exhausting hpi hgen hexh heq_𝒜
  have hae_enn := withDensity_eq_iff_of_sigmaFinite hhp_m.ennreal_ofReal.aemeasurable
    hhn_m.ennreal_ofReal.aemeasurable |>.mp hν_eq
  filter_upwards [hh_ae, hae_enn] with t ht henn
  rw [ht, Pi.zero_apply]
  have htr : hp t = hn t := by
    have := congrArg ENNReal.toReal henn
    rwa [ENNReal.toReal_ofReal (le_max_right _ _),
      ENNReal.toReal_ofReal (le_max_right _ _)] at this
  linarith [max_zero_sub_max_neg_zero_eq_self (h' t), htr]

/-- **Full Lemma 8.3 (`\label{lem:hyperplane_reconstruct}`)**: for any disintegration
$F_j = \tau \otimes_{\partial H_{j,+}^t} \tilde{F}_{j,t}$ of $F_j$ with $\mathbf{F} \in
\mathcal{DM}^{\mathrm{ext}}(\Omega)$, one has $\tau \ll \mathcal{L}^1$, and for
$\mathcal{L}^1$-a.e. $t \in \mathbb{R}$,
$F_{j,t} := (D_{\mathcal{L}^1}\tau(t)).\mathrm{toReal} \cdot \tilde{F}_{j,t}$ equals
$\widetilde{\mathcal{F}}_{H_{j,+}^t}$, restricts on $\widetilde{\Omega}^\delta$ to
$(\mathbf{F} \cdot \nu)_{\partial(\widetilde{\Omega}^\delta \cap H_{j,+}^t)} \mathbin{\llcorner}
\widetilde{\Omega}^\delta$ for $\mathcal{L}^1$-a.e. $\delta > 0$, and reconstructs
$F_j = \mathcal{L}^1 \otimes_{\partial H_{j,+}^t} F_{j,t}$. -/
theorem hyperplane_disintegration_of_isExtendedDivMeasure (Ω : Opens (Euc (Fin n))) {F : VecM n}
    (hF : IsExtendedDivMeasure (Ω : Set (Euc (Fin n))) F) (j : Fin n) {τ : Measure ℝ}
    {sSlice : ℝ → SignM n} (hdis : IsCoordHyperplaneDisintegration j (coordSignedMeasure F j)
      τ sSlice) :
    let FSlice : ℝ → SignM n := fun t ↦ (realMeasureDensity volume τ t).toReal • sSlice t
    τ ≪ volume ∧
      (∀ B : Set (Euc (Fin n)), MeasurableSet B →
        coordSignedMeasure F j B = ∫ t : ℝ, FSlice t B ∂volume) ∧
      ∀ᵐ t : ℝ ∂volume,
        FSlice t = extendedCauchyFluxMeasure (Ω : Set (Euc (Fin n))) (normalTraceCauchyFlux Ω F)
          (coordHalfSpacePos j t) ∧
        ∀ᵐ δ : ℝ ∂(volume.restrict (Ioi 0)),
          ∃ ν : SignM n,
            HasNormalTraceMeasure (Ω : Set (Euc (Fin n))) F
              (coordHalfSpacePos j t ∩ exhaustionDomain (Ω : Set (Euc (Fin n))) δ) ν ∧
            (FSlice t).restrict (exhaustionDomain (Ω : Set (Euc (Fin n))) δ) =
              ν.restrict (exhaustionDomain (Ω : Set (Euc (Fin n))) δ) := by
  intro FSlice
  obtain ⟨hτ_fin, hs_meas, hs_var_meas, hs_int_meas, hs_conc, hs_norm, hs_int, hs_var_eq⟩ :=
    isCoordHyperplaneDisintegration_def j (coordSignedMeasure F j) τ sSlice ▸ hdis
  let Ωs : Set (Euc (Fin n)) := Ω
  let σ_F : SignM n := -divMeasure Ωs F
  let μ_F : Measure (Euc (Fin n)) := F.variation
  let ℱ_F := normalTraceCauchyFlux Ω F
  have hμ_conc : IsMeasureConcentratedOn μ_F Ωs :=
    isConcentratedOn_iff_isMeasureConcentratedOn_variation.mp hF.isConcentratedOn
  have hℱ_F : IsCauchyFlux Ωs σ_F μ_F ℱ_F :=
    isCauchyFlux_normalTraceCauchyFlux Ω hF hμ_conc le_rfl
  have hτ_ac : τ ≪ volume := Measure.AbsolutelyContinuous.mk fun N hNm hN0 ↦ by
    let P : Set (Euc (Fin n)) := (EuclideanSpace.proj j) ⁻¹' N
    have hPm : MeasurableSet P := hNm.preimage (EuclideanSpace.proj j).continuous.measurable
    have hFj_P0 : (coordSignedMeasure F j).variation P = 0 := by
      refine (VectorMeasure.variation_apply_eq_zero hPm).mpr fun S hSP hSm ↦ ?_
      rw [coordSignedMeasure_eq_integral_normalTrace_hyperplane Ω hF j hSm]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN0] with t htN
      have hemp : S ∩ coordHyperplane j t = ∅ := eq_empty_iff_forall_notMem.mpr fun x ⟨hxS, hxt⟩ ↦
        htN (by have := hSP hxS; simpa [P, mem_coordHyperplane.mp hxt] using this)
      simp [hemp]
    rw [hs_var_eq P hPm] at hFj_P0
    have hae_one : ∀ᵐ t ∂τ.restrict N, (sSlice t).variation P = 1 := by
      filter_upwards [ae_restrict_of_ae hs_norm, ae_restrict_mem hNm] with t h1 htN
      have hsub : coordHyperplane j t ⊆ P := fun x hx ↦ by
        simpa [P, mem_coordHyperplane.mp hx] using htN
      have hcompl0 : (sSlice t).variation (P \ coordHyperplane j t) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) (isConcentratedOn_iff.mp (hs_conc t))
      rw [← Set.inter_union_sdiff P (coordHyperplane j t),
        Set.inter_eq_right.mpr hsub,
        measure_union disjoint_sdiff_self_right (hPm.diff (measurableSet_coordHyperplane j t)),
        h1, hcompl0, add_zero]
    have hlint : ∫⁻ t in N, (sSlice t).variation P ∂τ = τ N := by
      rw [lintegral_congr_ae hae_one, setLIntegral_one]
    have hle : ∫⁻ t in N, (sSlice t).variation P ∂τ ≤ ∫⁻ t, (sSlice t).variation P ∂τ :=
      setLIntegral_le_lintegral _ _
    exact nonpos_iff_eq_zero.mp ((hlint ▸ hle).trans_eq hFj_P0)
  have hτ_rn : τ = volume.withDensity (τ.rnDeriv volume) := by
    have hdecomp := realMeasure_eq_withDensity_realMeasureDensity_add_singular volume τ
    have hsing0 : realSingularMeasurePart volume τ = 0 := by
      rw [realSingularMeasurePart_eq_singularPart]; exact Measure.singularPart_eq_zero_of_ac hτ_ac
    rw [hsing0, add_zero, withDensity_congr_ae (realMeasureDensity_ae_eq_rnDeriv volume τ)]
      at hdecomp
    exact hdecomp
  have hD_ae := realMeasureDensity_ae_eq_rnDeriv volume τ
  have hFSlice_int_eq {φ : Euc (Fin n) → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) :
      Integrable (fun t : ℝ ↦ ∫ᵛ x, φ x ∂[mulRR; FSlice t]) volume ∧
        ∫ᵛ x, φ x ∂[mulRR; coordSignedMeasure F j] =
          ∫ t : ℝ, (∫ᵛ x, φ x ∂[mulRR; FSlice t]) ∂volume := by
    have hm_s := hs_int_meas φ hφ ⟨C, hC⟩
    have hint_τ : Integrable (fun t : ℝ ↦ ∫ᵛ x, φ x ∂[mulRR; sSlice t]) τ := by
      refine Integrable.of_bound hm_s.aestronglyMeasurable (max C 0) ?_
      filter_upwards [hs_norm] with t ht1
      have huniv : (sSlice t).variation univ = 1 := by
        rw [← Set.union_compl_self (coordHyperplane j t),
          measure_union disjoint_compl_right (measurableSet_coordHyperplane j t).compl,
          ht1, isConcentratedOn_iff.mp (hs_conc t), add_zero]
      have hmul_norm : ‖(mulRR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 := by simp
      calc ‖∫ᵛ x, φ x ∂[mulRR; sSlice t]‖
          ≤ max C 0 * ‖(mulRR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * (sSlice t).variation.real univ :=
            VectorMeasure.norm_integral_le_of_norm_le_const
              (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le ((hC x).trans (le_max_left _ _)))
        _ ≤ max C 0 := by
            rw [Measure.real_def, huniv, ENNReal.toReal_one, mul_one]
            exact mul_le_of_le_one_right (le_max_right C 0) hmul_norm
    rw [hτ_rn] at hint_τ
    have hint_wd : Integrable (fun t : ℝ ↦ (τ.rnDeriv volume t).toReal •
        ∫ᵛ x, φ x ∂[mulRR; sSlice t]) volume :=
      (integrable_withDensity_iff_integrable_smul₀'
        (Measure.measurable_rnDeriv τ volume).aemeasurable
        (Measure.rnDeriv_lt_top τ volume)).mp hint_τ
    have hae_congr : (fun t : ℝ ↦ (τ.rnDeriv volume t).toReal • ∫ᵛ x, φ x ∂[mulRR; sSlice t])
        =ᵐ[volume] fun t : ℝ ↦ ∫ᵛ x, φ x ∂[mulRR; FSlice t] := by
      filter_upwards [hD_ae] with t ht
      simp [FSlice, ← ht, smul_eq_mul]
    refine ⟨hint_wd.congr hae_congr, ?_⟩
    rw [hs_int φ hφ ⟨C, hC⟩, hτ_rn,
      integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv τ volume)
        (Measure.rnDeriv_lt_top τ volume),
      integral_congr_ae hae_congr]
  have hrec (B : Set (Euc (Fin n))) (hB : MeasurableSet B) :
      coordSignedMeasure F j B = ∫ t : ℝ, FSlice t B ∂volume := by
    have h1 := (hFSlice_int_eq
      ((measurable_const : Measurable fun _ : Euc (Fin n) ↦ (1 : ℝ)).indicator hB)
      (C := 1) fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]).2
    have hlhs : ∫ᵛ x, B.indicator (fun _ : Euc (Fin n) ↦ (1 : ℝ)) x
        ∂[mulRR; coordSignedMeasure F j] = coordSignedMeasure F j B := by
      rw [VectorMeasure.integral_indicator_const 1 hB, mul_apply', one_mul]
    have hrhs (t : ℝ) : ∫ᵛ x, B.indicator (fun _ : Euc (Fin n) ↦ (1 : ℝ)) x ∂[mulRR; FSlice t] =
        FSlice t B := by
      rw [VectorMeasure.integral_indicator_const 1 hB, mul_apply', one_mul]
    simpa [hlhs, hrhs] using h1
  obtain ⟨gSeq, hgSeq⟩ := MeasureTheory.exists_isInductiveLimitDenseSeq (Euc (Fin n)) ℝ
  let τ_F : ℝ → SignM n := hyperplaneFluxSliceMeasure Ωs σ_F μ_F ℱ_F j
  have hae_k (k : ℕ) : ∀ᵐ t : ℝ ∂volume,
      ∫ᵛ x, gSeq k x ∂[mulRR; FSlice t] = ∫ᵛ x, gSeq k x ∂[mulRR; τ_F t] := by
    obtain ⟨Mk, hMk⟩ := (gSeq k).continuous.norm.bddAbove_range_of_hasCompactSupport
      (gSeq k).hasCompactSupport.norm
    have hgk_bdd (x : Euc (Fin n)) : |gSeq k x| ≤ max Mk 0 :=
      (Real.norm_eq_abs _).symm.trans_le ((hMk ⟨x, rfl⟩).trans (le_max_left _ _))
    have hint1 := (hFSlice_int_eq (φ := fun x ↦ (gSeq k : Euc (Fin n) → ℝ) x)
      (gSeq k).continuous.measurable hgk_bdd).1
    have hint2 := (integral_constructedFluxCoordMeasure_eq hℱ_F j
      (g := fun x ↦ (gSeq k : Euc (Fin n) → ℝ) x) (gSeq k).continuous.measurable hgk_bdd).1
    have hdiff_zero : (fun t : ℝ ↦ (∫ᵛ x, gSeq k x ∂[mulRR; FSlice t]) -
        (∫ᵛ x, gSeq k x ∂[mulRR; τ_F t])) =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_forall_setIntegral_Ioo_rat_eq_zero (hint1.sub hint2) fun q₁ q₂ ↦ ?_
      let I := Ioo (q₁ : ℝ) (q₂ : ℝ)
      let φ : Euc (Fin n) → ℝ := fun x ↦ I.indicator 1 (x.ofLp j) * gSeq k x
      have hφ_m : Measurable φ :=
        ((measurable_const.indicator measurableSet_Ioo).comp
          (EuclideanSpace.proj j).continuous.measurable).mul (gSeq k).continuous.measurable
      have hφ_bdd (x : Euc (Fin n)) : |φ x| ≤ max Mk 0 := by
        dsimp [φ]; rw [abs_mul]
        have hi : |I.indicator (1 : ℝ → ℝ) (x.ofLp j)| ≤ 1 := by
          by_cases h : x.ofLp j ∈ I <;> simp [h]
        exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans (hgk_bdd x)
      have heq1 := (hFSlice_int_eq hφ_m hφ_bdd).2
      have heq2 := (integral_constructedFluxCoordMeasure_eq hℱ_F j hφ_m hφ_bdd).2
      rw [← coordSignedMeasure_eq_constructedFluxCoordMeasure Ω hF j] at heq2
      have hslice1 (t : ℝ) : ∫ᵛ x, φ x ∂[mulRR; FSlice t] =
          I.indicator (fun s ↦ ∫ᵛ x, gSeq k x ∂[mulRR; FSlice s]) t := by
        have hconc : IsConcentratedOn (FSlice t) (coordHyperplane j t) := (hs_conc t).smul _
        have hae : φ =ᵐ[(FSlice t).variation] fun x ↦ I.indicator 1 t * gSeq k x := by
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hconc)]
            with x hx
          have hxj : x.ofLp j = t := by simpa [mem_coordHyperplane] using hx
          simp [φ, hxj]
        rw [VectorMeasure.integral_congr_ae hae]
        by_cases ht : t ∈ I <;> simp [ht]
      have hslice2 (t : ℝ) : ∫ᵛ x, φ x ∂[mulRR; τ_F t] =
          I.indicator (fun s ↦ ∫ᵛ x, gSeq k x ∂[mulRR; τ_F s]) t := by
        have hconc := (isConcentratedOn_hyperplaneFluxSliceMeasure Ωs σ_F μ_F ℱ_F j t).mono
          inter_subset_right
        have hae : φ =ᵐ[(τ_F t).variation] fun x ↦ I.indicator 1 t * gSeq k x := by
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hconc)]
            with x hx
          have hxj : x.ofLp j = t := by simpa [mem_coordHyperplane] using hx
          simp [φ, hxj]
        rw [VectorMeasure.integral_congr_ae hae]
        by_cases ht : t ∈ I <;> simp [ht]
      dsimp only [τ_F] at hslice2 ⊢
      simp_rw [hslice1] at heq1
      simp_rw [hslice2] at heq2
      rw [integral_indicator measurableSet_Ioo] at heq1 heq2
      rw [integral_sub hint1.integrableOn hint2.integrableOn]; linarith
    exact hdiff_zero.mono fun _ ht ↦ sub_eq_zero.mp ht
  refine ⟨hτ_ac, hrec, ?_⟩
  have hbad := volume_badHyperplaneSetK Ω.isOpen σ_F hμ_conc j
  filter_upwards [ae_all_iff.mpr hae_k, measure_eq_zero_iff_ae_notMem.mp hbad] with t htk htK
  have hslice_eq : FSlice t = τ_F t := by
    rw [← sub_eq_zero]
    refine VectorMeasure.eq_zero_of_integral_eq_zero_on_compactlySupported (FSlice t - τ_F t)
      fun f ↦ ?_
    obtain ⟨L, _, happrox⟩ := hgSeq.exists_tsupport_subset_and_forall_norm_sub_lt f
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    let d := FSlice t - τ_F t
    let M : ℝ := d.variation.real univ + 1
    have hM : 0 < M := by linarith [@measureReal_nonneg _ _ d.variation univ]
    obtain ⟨i, -, hi_err⟩ := happrox (ε / M) (div_pos hε hM)
    have hi0 : ∫ᵛ x, (gSeq i : Euc (Fin n) → ℝ) x ∂[mulRR; d] = 0 := by
      rw [VectorMeasure.integral_sub_vectorMeasure (f := fun x ↦ (gSeq i : Euc (Fin n) → ℝ) x)
        ((gSeq i).continuous.integrable_of_hasCompactSupport (gSeq i).hasCompactSupport)
        ((gSeq i).continuous.integrable_of_hasCompactSupport (gSeq i).hasCompactSupport),
        htk i, sub_self]
    have hsub : ∫ᵛ x, (f : Euc (Fin n) → ℝ) x ∂[mulRR; d] =
        ∫ᵛ x, ((f : Euc (Fin n) → ℝ) x - gSeq i x) ∂[mulRR; d] := by
      rw [VectorMeasure.integral_fun_sub (f := fun x ↦ (f : Euc (Fin n) → ℝ) x)
        (g := fun x ↦ (gSeq i : Euc (Fin n) → ℝ) x)
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
        ((gSeq i).continuous.integrable_of_hasCompactSupport (gSeq i).hasCompactSupport),
        hi0, sub_zero]
    change ‖∫ᵛ x, (f : Euc (Fin n) → ℝ) x ∂[mulRR; d]‖ ≤ ε
    rw [hsub]
    have hmul_norm : ‖(mulRR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 := by simp
    calc ‖∫ᵛ x, ((f : Euc (Fin n) → ℝ) x - gSeq i x) ∂[mulRR; d]‖
        ≤ (ε / M) * ‖(mulRR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * d.variation.real univ :=
          VectorMeasure.norm_integral_le_of_norm_le_const
            (ae_of_all _ fun x ↦ by rw [norm_sub_rev]; exact (hi_err x).le)
      _ = (ε / M) * (‖(mulRR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * d.variation.real univ) := mul_assoc _ _ _
      _ ≤ (ε / M) * M := mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left (@measureReal_nonneg _ _ d.variation univ) hmul_norm).trans
            (by dsimp [M]; linarith))
          (div_nonneg hε.le hM.le)
      _ = ε := div_mul_cancel₀ ε hM.ne'
  have hτF_eq : τ_F t = extendedCauchyFluxMeasure Ωs ℱ_F (coordHalfSpacePos j t) := by
    dsimp only [τ_F]; rw [hyperplaneFluxSliceMeasure_def, ite_eq_right htK]
  rw [hslice_eq, hτF_eq]
  refine ⟨rfl, ?_⟩
  have htMu : t ∉ badHyperplaneSetMu Ωs μ_F j := fun hm ↦
    htK (badHyperplaneSetMu_union_sigma_subset_badHyperplaneSetK Ωs σ_F μ_F j (Or.inl hm))
  have htend := tendstoWeakStarOn_coordHalfSpacePos_of_notMem htMu
  filter_upwards [ae_exhaustionDomain_mem_strongAdaptedOpenClass Ω.isOpen hμ_conc,
    self_mem_ae_restrict measurableSet_Ioi] with δ hE_str (hδ_pos : 0 < δ)
  have hUt_ad : coordHalfSpacePos j t ∩ exhaustionDomain Ωs δ ∈ adaptedOpenClass Ωs μ_F :=
    inter_exhaustionDomain_mem_adaptedOpenClass Ω.isOpen (isOpen_coordHalfSpacePos j t) htend
      hδ_pos hE_str.1
  obtain ⟨ν_t, hν_t, -⟩ := existsUnique_hasNormalTraceMeasure_of_mem_adaptedOpenClass Ω hF le_rfl
    hUt_ad
  refine ⟨ν_t, hν_t, ?_⟩
  rw [extendedCauchyFluxMeasure_restrict_exhaustionDomain hℱ_F (isOpen_coordHalfSpacePos j t)
    htend hδ_pos hE_str.1,
    cauchyFluxMeasure_normalTraceCauchyFlux Ω hF hμ_conc le_rfl hUt_ad hν_t]

end HyperplaneDisintegration

/-! ### 2. Theorem 8.4: Uniqueness of the representing field -/

section Uniqueness

variable {n : ℕ}

/-- **Theorem 8.4 (uniqueness under normal-trace agreement on $\mathcal{O}_\mu$,
`\label{thm:flux_unique}`, `\label{eq:normaltrace_unique}`)**: if $\mathbf{G} \in
\mathcal{DM}^{\mathrm{ext}}(\Omega)$ agrees via its normal trace with $\mathcal{F}_U$ on every
$U \in \mathcal{O}_\mu$ admitting a normal trace measure of $\mathbf{G}$, then
$\mathbf{G} = \mathrm{constructedFluxField}\,\Omega\,\sigma\,\mu\,\mathcal{F}$. -/
theorem eq_constructedFluxField_of_forall_hasNormalTraceMeasure {Ω : Set (Euc (Fin n))}
    {σ : SignM n} {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {G : VecM n} (hG : IsExtendedDivMeasure Ω G)
    (hagree : ∀ U ∈ adaptedOpenClass Ω μ, ∀ ν : SignM n, HasNormalTraceMeasure Ω G U ν →
      ∀ S, MeasurableSet S → S ⊆ frontier U → ℱ U S = ν S) :
    G = constructedFluxField Ω σ μ ℱ := by
  let _ := hℱ.isFiniteMeasure_mu
  have hΩ := hℱ.isOpen_domain
  let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hΩ⟩
  let μ_G : Measure (Euc (Fin n)) := G.variation
  have hμG_conc : IsMeasureConcentratedOn μ_G Ω :=
    isConcentratedOn_iff_isMeasureConcentratedOn_variation.mp hG.isConcentratedOn
  let ℱ_G := normalTraceCauchyFlux Ω₀ G
  have hℱ_G : IsCauchyFlux Ω (-divMeasure Ω G) μ_G ℱ_G :=
    isCauchyFlux_normalTraceCauchyFlux Ω₀ hG hμG_conc le_rfl
  rw [← vectorMeasureOfCoords_coordSignedMeasure G, constructedFluxField_def]
  congr 1; ext j S hS
  rw [coordSignedMeasure_eq_integral_normalTrace_hyperplane Ω₀ hG j hS,
    constructedFluxCoordMeasure_apply hℱ j hS]
  refine integral_congr_ae ?_
  have hbad_μ := volume_badHyperplaneSetMu hΩ hℱ.isMeasureConcentratedOn_mu j
  have hbad_G := volume_badHyperplaneSetMu hΩ hμG_conc j
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hbad_μ,
    measure_eq_zero_iff_ae_notMem.mp hbad_G] with t ht_μ ht_G
  suffices heq_meas : extendedCauchyFluxMeasure Ω ℱ_G (coordHalfSpacePos j t) =
      extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t) by
    change extendedCauchyFluxMeasure Ω ℱ_G (coordHalfSpacePos j t) (S ∩ coordHyperplane j t) = _
    rw [heq_meas]
  have htend_μ := tendstoWeakStarOn_coordHalfSpacePos_of_notMem ht_μ
  have htend_G := tendstoWeakStarOn_coordHalfSpacePos_of_notMem ht_G
  let τ₁ := extendedCauchyFluxMeasure Ω ℱ_G (coordHalfSpacePos j t)
  let τ₂ := extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
  have hae_δ : ∀ᵐ δ : ℝ ∂(volume.restrict (Ioi 0)),
      0 < δ ∧ exhaustionDomain Ω δ ∈ strongAdaptedOpenClass Ω μ ∧
        exhaustionDomain Ω δ ∈ strongAdaptedOpenClass Ω μ_G := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi,
      ae_exhaustionDomain_mem_strongAdaptedOpenClass hΩ hℱ.isMeasureConcentratedOn_mu,
      ae_exhaustionDomain_mem_strongAdaptedOpenClass hΩ hμG_conc] with δ hδ h1 h2
    exact ⟨hδ, h1.1, h2.1⟩
  have hres_eq : ∀ k : ℕ, ∃ δ_k : ℝ, 0 < δ_k ∧ δ_k < 1 / ((k : ℝ) + 1) ∧
      τ₁.restrict (exhaustionDomain Ω δ_k) = τ₂.restrict (exhaustionDomain Ω δ_k) := fun k ↦ by
    obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, _, hE_μ, hE_G⟩ := exists_mem_Ioo_of_ae_Ioi hae_δ le_rfl
      (by positivity : 0 < 1 / ((k : ℝ) + 1))
    refine ⟨δ, hδ_pos, hδ_lt, ?_⟩
    let E := exhaustionDomain Ω δ
    let U := coordHalfSpacePos j t ∩ E
    have hU_μ : U ∈ adaptedOpenClass Ω μ :=
      inter_exhaustionDomain_mem_adaptedOpenClass hΩ (isOpen_coordHalfSpacePos j t) htend_μ
        hδ_pos hE_μ
    have hU_G : U ∈ adaptedOpenClass Ω μ_G :=
      inter_exhaustionDomain_mem_adaptedOpenClass hΩ (isOpen_coordHalfSpacePos j t) htend_G
        hδ_pos hE_G
    obtain ⟨ν, hν, -⟩ := existsUnique_hasNormalTraceMeasure_of_mem_adaptedOpenClass Ω₀ hG le_rfl
      hU_G
    rw [extendedCauchyFluxMeasure_restrict_exhaustionDomain hℱ_G (isOpen_coordHalfSpacePos j t)
        htend_G hδ_pos hE_G,
      extendedCauchyFluxMeasure_restrict_exhaustionDomain hℱ (isOpen_coordHalfSpacePos j t)
        htend_μ hδ_pos hE_μ]
    have hc_G : cauchyFluxMeasure Ω ℱ_G U = ν :=
      cauchyFluxMeasure_normalTraceCauchyFlux Ω₀ hG hμG_conc le_rfl hU_G hν
    rw [hc_G]
    have hν_eq_flux : ν = cauchyFluxMeasure Ω ℱ U := by
      ext B hB
      have hfr := isClosed_frontier (s := U).measurableSet
      have hν_fr := isConcentratedOn_frontier_of_hasNormalTraceMeasure Ω₀ hG
        (mem_adaptedOpenClass.mp hU_G).1.measurableSet (mem_adaptedOpenClass.mp hU_G).2.1 hν
      have h0 : ν (B \ frontier U) = 0 :=
        (VectorMeasure.variation_apply_eq_zero hfr.compl).mp (isConcentratedOn_iff.mp hν_fr) _
          (fun _ hx ↦ hx.2) (hB.diff hfr)
      conv_lhs => rw [← Set.inter_union_sdiff B (frontier U)]
      rw [ν.of_union (disjoint_sdiff_self_right.mono_left inter_subset_right) (hB.inter hfr)
        (hB.diff hfr), h0, add_zero,
        cauchyFluxMeasure_apply_eq_inter_frontier hℱ hU_μ hB,
        hagree U hU_μ ν hν (B ∩ frontier U) (hB.inter hfr) inter_subset_right]
    rw [hν_eq_flux]
  choose δseq hδ_pos hδ_lt hδ_res using hres_eq
  have hcov : Ω ⊆ ⋃ k : ℕ, exhaustionDomain Ω (δseq k) := fun x hx ↦ by
    obtain ⟨r, hr_pos, hxr⟩ := mem_iUnion₂.mp (biUnion_exhaustionDomain_pos hΩ ▸ hx)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr_pos
    exact mem_iUnion.mpr ⟨k, exhaustionDomain_antitoneOn Ω (hδ_pos k) ((hδ_lt k).trans hk).le hxr⟩
  let 𝒜 : Set (Set (Euc (Fin n))) :=
    {A | (∃ k : ℕ, MeasurableSet A ∧ A ⊆ exhaustionDomain Ω (δseq k)) ∨
      (MeasurableSet A ∧ Disjoint A Ω)}
  have hpi : IsPiSystem 𝒜 := by
    rintro A (⟨k, hAm, hAsub⟩ | ⟨hAm, hAd⟩) B (⟨_, hBm, _⟩ | ⟨hBm, _⟩) _
    · exact Or.inl ⟨k, hAm.inter hBm, inter_subset_left.trans hAsub⟩
    · exact Or.inl ⟨k, hAm.inter hBm, inter_subset_left.trans hAsub⟩
    · exact Or.inr ⟨hAm.inter hBm, hAd.mono_left inter_subset_left⟩
    · exact Or.inr ⟨hAm.inter hBm, hAd.mono_left inter_subset_left⟩
  have hgen : MeasurableSpace.generateFrom 𝒜 = (inferInstance : MeasurableSpace (Euc (Fin n))) := by
    refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (fun B hB ↦ ?_)
    · rintro A (⟨_, hAm, _⟩ | ⟨hAm, _⟩) <;> exact hAm
    · have hsplit : B = (⋃ k : ℕ, B ∩ exhaustionDomain Ω (δseq k)) ∪ (B \ Ω) := by
        ext x; constructor
        · intro hxB
          by_cases hxΩ : x ∈ Ω
          · obtain ⟨k, hxk⟩ := mem_iUnion.mp (hcov hxΩ)
            exact Or.inl (mem_iUnion.mpr ⟨k, hxB, hxk⟩)
          · exact Or.inr ⟨hxB, hxΩ⟩
        · rintro (hx | hx)
          · obtain ⟨_, hxB, _⟩ := mem_iUnion.mp hx; exact hxB
          · exact hx.1
      rw [hsplit]
      refine (MeasurableSet.iUnion fun k ↦ MeasurableSpace.measurableSet_generateFrom <|
        Or.inl ⟨k, hB.inter (isOpen_exhaustionDomain hΩ _).measurableSet, inter_subset_right⟩).union
        (MeasurableSpace.measurableSet_generateFrom <|
          Or.inr ⟨hB.diff hΩ.measurableSet, disjoint_sdiff_self_left⟩)
  refine signedMeasure_eq_of_eq_on_piSystem_concentrated hpi hgen
    ((isConcentratedOn_extendedCauchyFluxMeasure Ω ℱ_G _).mono inter_subset_left)
    ((isConcentratedOn_extendedCauchyFluxMeasure Ω ℱ _).mono inter_subset_left)
    ⟨fun k ↦ exhaustionDomain Ω (δseq k),
      fun k ↦ Or.inl ⟨k, (isOpen_exhaustionDomain hΩ _).measurableSet, subset_rfl⟩, hcov⟩
    ?_
  rintro A (⟨k, hAm, hAsub⟩ | ⟨hAm, hAd⟩)
  · have hEm := (isOpen_exhaustionDomain hΩ (δseq k)).measurableSet
    rw [← VectorMeasure.restrict_eq_self τ₁ hEm hAm hAsub,
      ← VectorMeasure.restrict_eq_self τ₂ hEm hAm hAsub, hδ_res k]
  · have hsub_compl : A ⊆ Ωᶜ := disjoint_left.mp hAd
    have h1 : τ₁ A = 0 :=
      (VectorMeasure.variation_apply_eq_zero hΩ.measurableSet.compl).mp
        (isConcentratedOn_iff.mp
          ((isConcentratedOn_extendedCauchyFluxMeasure Ω ℱ_G _).mono inter_subset_left))
        A hsub_compl hAm
    have h2 : τ₂ A = 0 :=
      (VectorMeasure.variation_apply_eq_zero hΩ.measurableSet.compl).mp
        (isConcentratedOn_iff.mp
          ((isConcentratedOn_extendedCauchyFluxMeasure Ω ℱ _).mono inter_subset_left))
        A hsub_compl hAm
    rw [h1, h2]

/-- **Theorem 8.4 (`\label{thm:flux_unique}`, `normalTraceCauchyFlux` form)**: if $\mathbf{G} \in
\mathcal{DM}^{\mathrm{ext}}(\Omega)$ satisfies $\mathcal{F}_U(S) =
\mathrm{normalTraceCauchyFlux}\,\Omega\,\mathbf{G}\,U\,S$ for every $U \in \mathcal{O}_\mu$ and
Borel $S \subseteq \partial U$, then $\mathbf{G} =
\mathrm{constructedFluxField}\,\Omega\,\sigma\,\mu\,\mathcal{F}$. -/
theorem eq_constructedFluxField_of_forall_adaptedOpenClass {Ω : Set (Euc (Fin n))}
    {σ : SignM n} {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {G : VecM n} (hG : IsExtendedDivMeasure Ω G)
    (hagree : ∀ U ∈ adaptedOpenClass Ω μ, ∀ S, MeasurableSet S → S ⊆ frontier U →
      ℱ U S = normalTraceCauchyFlux ⟨Ω, hℱ.isOpen_domain⟩ G U S) :
    G = constructedFluxField Ω σ μ ℱ :=
  eq_constructedFluxField_of_forall_hasNormalTraceMeasure hℱ hG fun U hU _ hν S hS hSU ↦
    (hagree U hU S hS hSU).trans
      (normalTraceCauchyFlux_eq_of_hasNormalTraceMeasure ⟨Ω, hℱ.isOpen_domain⟩ hν)

end Uniqueness

/-! ### 3. Two-dimensional endpoint-jump counterexample for Lemma 7.13 -/

section EndpointJumpCounterexample

/-- **Two-dimensional counterexample to the literal continuity domain in Lemma 7.13
(`main.tex:3139–3143`, `arXiv:2410.09214v1`)**: on $\mathbb{R}^2$ ($n = 2 \ge 2$), there exist a
bounded open domain $\Omega \subset \mathbb{R}^2$, a divergence-free Cauchy flux $\mathcal{F}$ with
$\sigma = 0$ and finite $\mu$ concentrated on $\Omega$, and a good open square $Q = Q(a, b)
\Subset \Omega$ satisfying all hypotheses of Lemma 7.13 (`hab`, `hQΩ`, `hgood`, `hskel`), such that
for *every* $\mathcal{L}^1$-null set $N \subseteq (a_1, b_1)$, the slice map
$t \mapsto \mathcal{F}_{H_{1,+}^t}(Q \cap \partial H_{1,+}^t)$ is **not** continuous on
$\mathbb{R} \setminus N$ (jump discontinuity at $t = a_1$). -/
theorem exists_cauchyFlux_openCube_not_continuousOn_compl_subset_Ioo :
    ∃ (Ω : Set (Euc (Fin 2))) (σ : SignM 2) (μ : Measure (Euc (Fin 2)))
      (ℱ : Set (Euc (Fin 2)) → Set (Euc (Fin 2)) → ℝ) (a b : Fin 2 → ℝ),
      IsCauchyFlux Ω σ μ ℱ ∧
      (∀ i : Fin 2, a i < b i) ∧
      IsCompactlyContained (openCube a b) Ω ∧
      (∀ i : Fin 2, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i) ∧
      HasNullCubeTwoSkeleton Ω μ a b ∧
      ∀ N : Set ℝ, N ⊆ Ioo (a 0) (b 0) → volume N = 0 →
        ¬ ContinuousOn
          (fun t : ℝ ↦ extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos 0 t)
            (openCube a b ∩ coordHyperplane 0 t))
          Nᶜ := by
  let Ω : Set (Euc (Fin 2)) := openCube (fun _ ↦ -2) (fun _ ↦ 2)
  have hΩ : IsOpen Ω := isOpen_openCube _ _
  let Ω₀ : Opens (Euc (Fin 2)) := ⟨Ω, hΩ⟩
  let μ : Measure (Euc (Fin 2)) := volume.restrict Ω
  have hΩ_fin : μ univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact ((isCompact_closedCube (fun _ : Fin 2 ↦ (-2 : ℝ)) (fun _ ↦ 2)).measure_lt_top).trans_le'
      (measure_mono (openCube_subset_closedCube _ _))
  let _ : IsFiniteMeasure μ := ⟨hΩ_fin⟩
  have hμ_conc : IsMeasureConcentratedOn μ Ω := by
    rw [isMeasureConcentratedOn_iff, Measure.restrict_apply hΩ.measurableSet.compl,
      compl_inter_self, measure_empty]
  let e₀ : Euc (Fin 2) := EuclideanSpace.single 0 1
  let F : VecM 2 := μ.withDensityᵥ (fun _ ↦ e₀)
  have hF_conc : IsConcentratedOn F Ω := by
    rw [isConcentratedOn_iff]
    refine nonpos_iff_eq_zero.mp <| (Measure.variation_withDensityᵥ_le _ _ _).trans ?_
    rw [withDensity_apply _ hΩ.measurableSet.compl,
      Measure.restrict_restrict hΩ.measurableSet.compl,
      compl_inter_self, setLIntegral_empty]
  have hF_div : IsExtendedDivMeasure Ω F ∧ divMeasure Ω F = 0 := by
    refine isExtendedDivMeasure_and_divMeasure_eq_of_integral_smooth_eq hΩ hF_conc
      (isConcentratedOn_zero Ω) fun φ hφ hcφ hsφ ↦ ?_
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    rw [show ∫ᵛ x, φ x ∂[mulRR; (0 : SignM 2)] = 0 by simp, eq_comm, neg_eq_zero,
      integral_gradient_withDensityᵥ_eq (integrable_const e₀) hφ1 hcφ]
    have hts_g : tsupport (gradient φ) ⊆ Ω :=
      (closure_minimal (fun _ hx ↦ by
        by_contra hx'; exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ hx']))
        (isClosed_tsupport φ)).trans hsφ
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hts_g hm), inner_zero_left]]
    have hpt (x : Euc (Fin 2)) : ⟪gradient φ x, e₀⟫ = fderiv ℝ φ x e₀ :=
      inner_gradient_left (f := φ) (x := x) (y := e₀)
    simp_rw [hpt]
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hφ1 hcφ e₀
  have hF_var_le : F.variation ≤ μ := by
    refine (Measure.variation_withDensityᵥ_le _ _).trans ?_
    have he₀ : ‖e₀‖ₑ = 1 := by simp [e₀, ← ofReal_norm, EuclideanSpace.single, PiLp.norm_single]
    simp [he₀]
  let ℱ := normalTraceCauchyFlux Ω₀ F
  have hℱ : IsCauchyFlux Ω 0 μ ℱ := by
    have h : IsCauchyFlux Ω (-divMeasure Ω F) μ ℱ :=
      isCauchyFlux_normalTraceCauchyFlux Ω₀ hF_div.1 hμ_conc hF_var_le
    rwa [hF_div.2, neg_zero] at h
  have hae := ae_translate_hasNullCubeTwoSkeleton hΩ hμ_conc (fun _ : Fin 2 ↦ (0 : ℝ))
    (fun _ : Fin 2 ↦ (1 : ℝ))
  have hball_pos : (volume : Measure (Euc (Fin 2))) (ball 0 (1 / 2)) ≠ 0 :=
    Metric.measure_ball_pos volume 0 (by norm_num) |>.ne'
  have hex_x₀ : ∃ x₀ ∈ ball (0 : Euc (Fin 2)) (1 / 2),
      (∀ i : Fin 2, x₀.ofLp i + 0 ∉ badHyperplaneSetMu Ω μ i ∧
        x₀.ofLp i + 1 ∉ badHyperplaneSetMu Ω μ i) ∧
        HasNullCubeTwoSkeleton Ω μ (fun i ↦ x₀.ofLp i + 0) (fun i ↦ x₀.ofLp i + 1) := by
    by_contra! hnone
    refine hball_pos (measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae))
    rw [mem_ofPred_eq]; exact fun hPQ ↦ hnone x hx hPQ.1 hPQ.2
  obtain ⟨x₀, hx₀_ball, hgood, hskel⟩ := hex_x₀
  let a : Fin 2 → ℝ := fun i ↦ x₀.ofLp i + 0
  let b : Fin 2 → ℝ := fun i ↦ x₀.ofLp i + 1
  have hab : ∀ i : Fin 2, a i < b i := fun i ↦ by dsimp [a, b]; linarith
  have hQΩ : IsCompactlyContained (openCube a b) Ω := by
    refine isCompactlyContained_iff.mpr ⟨(closure_openCube hab).symm ▸ isCompact_closedCube a b,
      (closure_openCube hab).symm ▸ fun y hy ↦ mem_openCube.mpr fun i ↦ ?_⟩
    rw [mem_closedCube] at hy
    have hx₀_i : |x₀.ofLp i| < 1 / 2 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x₀ i).trans_lt (mem_ball_zero_iff.mp hx₀_ball)
    have hyi := hy i; dsimp [a, b] at hyi
    simp only [mem_Ioo]
    exact ⟨by linarith [hyi.1, (abs_lt.mp hx₀_i).1], by linarith [hyi.2, (abs_lt.mp hx₀_i).2]⟩
  refine ⟨Ω, 0, μ, ℱ, a, b, hℱ, hab, hQΩ, hgood, hskel, fun N hN_sub hN0 hcont ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos 0 t)
    (openCube a b ∩ coordHyperplane 0 t)
  have ha0_notN : a 0 ∈ Nᶜ := fun haN ↦ (hN_sub haN).1.ne rfl
  have hga0 : g (a 0) = 0 := by
    have hemp : openCube a b ∩ coordHyperplane 0 (a 0) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y ⟨hyQ, hyH⟩ ↦
        (mem_openCube.mp hyQ 0).1.ne' (mem_coordHyperplane.mp hyH)
    dsimp [g]; rw [hemp, VectorMeasure.empty]
  obtain ⟨r, hr_pos, hosc⟩ := Metric.continuousWithinAt_iff.mp (hcont (a 0) ha0_notN) (1 / 2)
    (by norm_num)
  let δ : ℝ := min (r / 2) ((b 0 - a 0) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr (hab 0)))
  have hδ_le_ba : a 0 + δ ≤ b 0 := by
    have : δ ≤ (b 0 - a 0) / 2 := min_le_right _ _
    linarith [hab 0]
  let b_δ : Fin 2 → ℝ := ![a 0 + δ, b 1]
  let Q_δ : Set (Euc (Fin 2)) := openCube a b_δ
  have hQδ_sub_Ω : Q_δ ⊆ Ω := fun y hy ↦ by
    rw [mem_openCube] at hy
    refine hQΩ.subset (mem_openCube.mpr fun i ↦ ?_)
    fin_cases i
    · exact ⟨(hy 0).1, (hy 0).2.trans_le hδ_le_ba⟩
    · exact hy 1
  have hF0_Qδ : coordSignedMeasure F 0 Q_δ = δ := by
    rw [coordSignedMeasure_apply, withDensityᵥ_apply (integrable_const e₀)
      (measurableSet_openCube a b_δ), setIntegral_const]
    have he0_0 : e₀.ofLp 0 = 1 := by simp [e₀, EuclideanSpace.single]
    rw [PiLp.smul_apply, he0_0, smul_eq_mul, mul_one,
      measureReal_restrict_apply (measurableSet_openCube a b_δ),
      Set.inter_eq_left.mpr hQδ_sub_Ω]
    let ψ0 := coordSplitHomeomorph (m := 1) 0
    have hmp0 := measurePreserving_coordSplitHomeomorph (m := 1) 0
    have hvol : (volume : Measure (Euc (Fin 2))) Q_δ = ENNReal.ofReal δ := by
      rw [← hmp0.measure_preimage (measurableSet_openCube a b_δ).nullMeasurableSet]
      have hpre : ψ0 ⁻¹' Q_δ =
          Ioo (a 0) (b_δ 0) ×ˢ (univ.pi fun _ : Fin 1 ↦ Ioo (a 1) (b_δ 1)) := by
        ext ⟨s, u⟩
        have hc0 : (ψ0 (s, u)).ofLp 0 = s := by
          have h := congrArg Prod.fst (ψ0.symm_apply_apply (s, u))
          rwa [coordSplitHomeomorph_symm_apply] at h
        have hc1 : (ψ0 (s, u)).ofLp 1 = u 0 := by
          have h := congrFun (congrArg Prod.snd (ψ0.symm_apply_apply (s, u))) 0
          rwa [coordSplitHomeomorph_symm_apply] at h
        simp only [Q_δ, mem_preimage, mem_openCube, Fin.forall_fin_two, hc0, hc1, mem_prod,
          Set.mem_pi, mem_univ, forall_true_left, Fin.forall_fin_one]
      have hpi1 :
          (volume : Measure (Fin 1 → ℝ)) (univ.pi fun _ : Fin 1 ↦ Ioo (a 1) (b_δ 1)) = 1 := by
        have he1 := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
        have hp1 : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Ioo (a 1) (b_δ 1) =
            (univ.pi fun _ : Fin 1 ↦ Ioo (a 1) (b_δ 1)) := by
          ext u; simp [Set.mem_pi, Fin.forall_fin_one]
        have hvol1 : (volume : Measure (Fin 1 → ℝ))
            ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Ioo (a 1) (b_δ 1)) =
            volume (Ioo (a 1) (b_δ 1)) :=
          he1.measure_preimage measurableSet_Ioo.nullMeasurableSet
        rw [← hp1, hvol1, Real.volume_Ioo]
        have hb1 : b_δ 1 - a 1 = 1 := by simp [b_δ, a, b]
        rw [hb1, ENNReal.ofReal_one]
      rw [hpre, Measure.prod_prod, Real.volume_Ioo, hpi1, mul_one]
      have hb0 : b_δ 0 - a 0 = δ := by simp [b_δ]
      rw [hb0]
    rw [Measure.real_def, hvol, ENNReal.toReal_ofReal hδ_pos.le]
  have hint_Qδ := coordSignedMeasure_eq_integral_normalTrace_hyperplane Ω₀ hF_div.1 0
    (measurableSet_openCube a b_δ)
  rw [hF0_Qδ] at hint_Qδ
  have hslice_Qδ (t : ℝ) :
      extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos 0 t) (Q_δ ∩ coordHyperplane 0 t) =
        (Ioo (a 0) (a 0 + δ)).indicator g t := by
    by_cases ht : t ∈ Ioo (a 0) (a 0 + δ)
    · rw [indicator_of_mem ht]
      have hset : Q_δ ∩ coordHyperplane 0 t = openCube a b ∩ coordHyperplane 0 t := by
        ext y; simp only [Q_δ, mem_inter_iff, mem_openCube, Fin.forall_fin_two, b_δ,
          Matrix.cons_val_zero, Matrix.cons_val_one, mem_coordHyperplane]
        exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, hy0⟩ ↦ ⟨⟨⟨h1, h2.trans_le hδ_le_ba⟩, h3⟩, hy0⟩,
          fun ⟨⟨⟨h1, _⟩, h3⟩, hy0⟩ ↦ ⟨⟨⟨h1, hy0 ▸ ht.2⟩, h3⟩, hy0⟩⟩
      dsimp [g]; rw [hset]
    · rw [indicator_of_notMem ht]
      have hemp : Q_δ ∩ coordHyperplane 0 t = ∅ := eq_empty_iff_forall_notMem.mpr fun y ⟨hyQ, hyH⟩ ↦
        ht ⟨(mem_coordHyperplane.mp hyH) ▸ (mem_openCube.mp hyQ 0).1,
          (mem_coordHyperplane.mp hyH) ▸ (mem_openCube.mp hyQ 0).2⟩
      rw [hemp, VectorMeasure.empty]
  change δ = ∫ t : ℝ,
    extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos 0 t) (Q_δ ∩ coordHyperplane 0 t) at hint_Qδ
  simp_rw [hslice_Qδ] at hint_Qδ
  rw [integral_indicator measurableSet_Ioo] at hint_Qδ
  have hg_int : IntegrableOn g (Ioo (a 0) (a 0 + δ)) volume :=
    (integrable_extendedCauchyFluxMeasure_pos hℱ 0 (measurableSet_openCube a b)).integrableOn
  have hae_le : ∀ᵐ t : ℝ ∂(volume.restrict (Ioo (a 0) (a 0 + δ))), g t ≤ 1 / 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hN0)] with t htI htN
    have hdist : dist t (a 0) < r := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htI.1)]
      calc t - a 0 < δ := by linarith [htI.2]
        _ ≤ r / 2 := min_le_left _ _
        _ < r := half_lt_self hr_pos
    have hlt := hosc htN hdist
    change dist (g t) (g (a 0)) < 1 / 2 at hlt
    rw [Real.dist_eq, hga0, sub_zero] at hlt
    exact (le_abs_self _).trans hlt.le
  have hint_le := integral_mono_ae hg_int (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hae_le
  rw [← hint_Qδ, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
    add_sub_cancel_left, ENNReal.toReal_ofReal hδ_pos.le] at hint_le
  linarith

end EndpointJumpCounterexample

end Papers.arxiv_2410_09214
