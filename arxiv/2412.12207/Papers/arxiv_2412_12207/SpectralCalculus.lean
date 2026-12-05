module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "Spectral
   Representation and Simulation of Fractional Brownian Motion", arXiv:2412.12207 (v1),
   https://arxiv.org/abs/2412.12207, DOI: https://doi.org/10.3390/computation13010019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12207.FractionalOperators

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# General-Basis Spectral Calculus, Covariance Representation, and Appendix Norm

Formalizes the general-basis Hilbert-space spectral calculus of Section 3 (`\label{secSpBasic}`),
Propositions 4 and 6 and Remark 3 of Section 6 (`\label{secSpOper}`), and the Appendix closed-form
$L^2(\mathbb{T}^2)$ norm formula for the fractional Brownian motion covariance kernel $R_H$ in
Konstantin A. Rybakov, *Spectral Representation and Simulation of Fractional Brownian Motion*
(`arXiv:2412.12207v1`, *Computation* 2025, 13(1), 19). All results are proved under standard Lean
axioms.

## Main declarations

* General Hilbert-space spectral calculus: `hasSum_spectralChar_clm`, `spectralChar_clm_eq_tsum`,
  `hasSum_clmSpectralChar_comp`, `clmSpectralChar_comp_eq_tsum`,
  `hasSum_operSpectralChar_comp_clm`, `operSpectralChar_comp_clm_eq_tsum`.
* Hilbert–Schmidt integral operators: `hsIntegralCLM`, `hsIntegralCLM_coeFn_ae`,
  `clmSpectralChar_eq_spectralChar2D_of_hs`.
* Multiplication operator symmetry (Remark 3): `mulOper_spectralChar_symm`,
  `clmSpectralChar_mulPowerCLM_symm`.
* Propositions 4 & 6 (arbitrary orthonormal basis): `basisFracIntLeftChar_eq_clmSpectralChar`,
  `basisFracIntRightChar_eq_clmSpectralChar`, `prop_fracIntRight_eq_transpose`,
  `prop_fbmCovSpectralChar`.
* Appendix closed-form $L^2(\mathbb{T}^2)$ norm of $R_H$: `fbmCov_l2_norm_sq`,
  `fbmCov_prod_integral_sq`.

## Source correspondence

`Rybakov_arXiv_v2.tex` (`arXiv:2412.12207v1`):
* Section 3 (`\label{secSpBasic}`): `\label{eqDefOperHS}`, `\label{eqSpOper1}`,
  `\label{eqSpOper2}`.
* Section 6 (`\label{secSpOper}`): Remark 3 (`\label{remSpAOper1}`), Proposition 4
  (`\label{propSpOperIFracRExplicit}`, `\label{eqSpOperIFracRExplicit}`), Proposition 6
  (`\label{propSpFBMCov}`, `\label{eqSpFBMCov}`).
* Section 8 & Appendix: squared $L^2(\mathbb{T}^2)$ norm $\|R_H\|_{L^2(\mathbb{T}^2)}^2$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2412_12207

/-! ### Private integration helpers -/

section Helpers

private lemma integral_sub_rpow_Ioo' {β a b : ℝ} (hβ : 0 < β) (hab : a ≤ b) :
    ∫ τ in Ioo a b, (b - τ) ^ (β - 1) = (b - a) ^ β / β := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [Real.zero_rpow hβ.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (β - 1)) b, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero]

private lemma integral_rpow_sub_Ioo' {β a b : ℝ} (hβ : 0 < β) (hab : a ≤ b) :
    ∫ t in Ioo a b, (t - a) ^ (β - 1) = (b - a) ^ β / β := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [Real.zero_rpow hβ.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (β - 1)) a, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero]

private lemma integral_rpow_Ioo' {α T : ℝ} (hα : -1 < α) (hT : 0 < T) :
    ∫ t in Ioo 0 T, t ^ α = T ^ (α + 1) / (α + 1) := by
  simpa [sub_zero, add_sub_cancel_right] using
    integral_rpow_sub_Ioo' (β := α + 1) (a := 0) (b := T) (by linarith) hT.le

private lemma setIntegral_Ioo_split' {a b c : ℝ} (hac : a < c) (hcb : c < b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b)) :
    ∫ x in Ioo a b, f x = (∫ x in Ioo a c, f x) + ∫ x in Ioo c b, f x := by
  have hae : (Ioo a c ∪ Ioo c b : Set ℝ) =ᵐ[volume] Ioo a b := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · have hsub : (Ioo a c ∪ Ioo c b) \ Ioo a b = ∅ := by
        ext x
        simp only [mem_sdiff, mem_union, mem_Ioo, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, h⟩
        · exact h ⟨h1, h2.trans hcb⟩
        · exact h ⟨hac.trans h1, h2⟩
      simp [hsub]
    · have hsub : Ioo a b \ (Ioo a c ∪ Ioo c b) ⊆ {c} := by
        intro x ⟨⟨h1, h2⟩, h3⟩
        simp only [mem_union, mem_Ioo, not_or] at h3
        exact mem_singleton_iff.mpr (le_antisymm (not_lt.mp fun h ↦ h3.2 ⟨h, h2⟩)
          (not_lt.mp fun h ↦ h3.1 ⟨h1, h⟩))
      exact measure_mono_null hsub (measure_singleton c)
  have hdisj : Disjoint (Ioo a c) (Ioo c b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.1
  rw [← setIntegral_congr_set hae, setIntegral_union hdisj measurableSet_Ioo
    (hf.mono_set (Ioo_subset_Ioo_right hcb.le)) (hf.mono_set (Ioo_subset_Ioo_left hac.le))]

private lemma integral_six_terms {μ : Measure ℝ} {f1 f2 f3 f4 f5 f6 : ℝ → ℝ}
    (h1 : Integrable f1 μ) (h2 : Integrable f2 μ) (h3 : Integrable f3 μ)
    (h4 : Integrable f4 μ) (h5 : Integrable f5 μ) (h6 : Integrable f6 μ) :
    ∫ x, (f1 x + f2 x + f3 x - f4 x - f5 x + f6 x) ∂μ =
      (∫ x, f1 x ∂μ) + (∫ x, f2 x ∂μ) + (∫ x, f3 x ∂μ) -
        (∫ x, f4 x ∂μ) - (∫ x, f5 x ∂μ) + ∫ x, f6 x ∂μ := by
  have h12 : Integrable (fun x ↦ f1 x + f2 x) μ := h1.add h2
  have h123 : Integrable (fun x ↦ f1 x + f2 x + f3 x) μ := h12.add h3
  have h1234 : Integrable (fun x ↦ f1 x + f2 x + f3 x - f4 x) μ := h123.sub h4
  have h12345 : Integrable (fun x ↦ f1 x + f2 x + f3 x - f4 x - f5 x) μ := h1234.sub h5
  rw [integral_add h12345 h6, integral_sub h1234 h5, integral_sub h123 h4,
    integral_add h12 h3, integral_add h1 h2]

end Helpers

/-! ### General Hilbert-space spectral calculus and Hilbert–Schmidt integral operators -/

section SpectralCalculus

/-- **Operator action in spectral form** (`eqSpOper1`, `HasSum` version):
$\Phi_i(K \varphi) = \sum_{j=0}^\infty K_{ij}\,\Phi_j(\varphi)$. -/
theorem hasSum_spectralChar_clm {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (K : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure T))
    (φ : Lp ℝ 2 (timeMeasure T)) (i : ℕ) :
    HasSum (fun j ↦ clmSpectralChar q K i j * spectralChar q φ j)
      (spectralChar q (K φ) i) := by
  rw [spectralChar_apply]
  have h := (q.hasSum_repr φ).map (((innerSL ℝ (q i)).comp K).toLinearMap)
    ((innerSL ℝ (q i)).comp K).continuous
  refine h.congr_fun fun j ↦ ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul, HilbertBasis.repr_apply_apply,
    clmSpectralChar_def, spectralChar_apply, mul_comm]

/-- **Operator action in spectral form** (`eqSpOper1`, `tsum` version):
$\Phi_i(K \varphi) = \sum_{j=0}^\infty K_{ij}\,\Phi_j(\varphi)$. -/
theorem spectralChar_clm_eq_tsum {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (K : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure T))
    (φ : Lp ℝ 2 (timeMeasure T)) (i : ℕ) :
    spectralChar q (K φ) i = ∑' j, clmSpectralChar q K i j * spectralChar q φ j :=
  (hasSum_spectralChar_clm q K φ i).tsum_eq.symm

/-- **Composition of bounded operators in spectral form** (`eqSpOper2`, `HasSum` version):
$(L \circ M)_{ij} = \sum_{r=0}^\infty L_{ir}\,M_{rj}$. -/
theorem hasSum_clmSpectralChar_comp {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (L M : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure T)) (i j : ℕ) :
    HasSum (fun r ↦ clmSpectralChar q L i r * clmSpectralChar q M r j)
      (clmSpectralChar q (L.comp M) i j) := by
  simpa only [clmSpectralChar_def, spectralChar_apply, ContinuousLinearMap.comp_apply] using
    hasSum_spectralChar_clm q L (M (q j)) i

/-- **Composition of bounded operators in spectral form** (`eqSpOper2`, `tsum` version):
$(L \circ M)_{ij} = \sum_{r=0}^\infty L_{ir}\,M_{rj}$. -/
theorem clmSpectralChar_comp_eq_tsum {T : ℝ≥0} (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (L M : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure T)) (i j : ℕ) :
    clmSpectralChar q (L.comp M) i j =
      ∑' r, clmSpectralChar q L i r * clmSpectralChar q M r j :=
  (hasSum_clmSpectralChar_comp q L M i j).tsum_eq.symm

/-- **Bounded operator composed with an arbitrary $L^2$ vector** (`HasSum` version):
$\langle q_i, L v \rangle = \sum_{r=0}^\infty L_{ir}\,\langle q_r, v \rangle$. -/
theorem hasSum_operSpectralChar_comp_clm {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (L : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure T))
    (v : Lp ℝ 2 (timeMeasure T)) (i : ℕ) :
    HasSum (fun r ↦ clmSpectralChar q L i r * spectralChar q v r) ⟪q i, L v⟫_ℝ := by
  rw [← spectralChar_apply]
  exact hasSum_spectralChar_clm q L v i

/-- **Bounded operator composed with an arbitrary $L^2$ vector** (`tsum` version):
$\langle q_i, L v \rangle = \sum_{r=0}^\infty L_{ir}\,\langle q_r, v \rangle$. -/
theorem operSpectralChar_comp_clm_eq_tsum {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)))
    (L : Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure T))
    (v : Lp ℝ 2 (timeMeasure T)) (i : ℕ) :
    ⟪q i, L v⟫_ℝ = ∑' r, clmSpectralChar q L i r * spectralChar q v r :=
  (hasSum_operSpectralChar_comp_clm q L v i).tsum_eq.symm

private lemma hs_ae_slice_memLp (T : ℝ≥0) {k : ℝ≥0 → ℝ≥0 → ℝ}
    (hk : MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ k p.1 p.2) 2 ((timeMeasure T).prod (timeMeasure T))) :
    ∀ᵐ t ∂(timeMeasure T), MemLp (k t) 2 (timeMeasure T) := by
  have hmk := hk.aestronglyMeasurable.stronglyMeasurable_mk
  have hae := Measure.ae_ae_of_ae_prod hk.aestronglyMeasurable.ae_eq_mk
  have hsq := (integrable_prod_iff hk.integrable_sq.aestronglyMeasurable).mp hk.integrable_sq |>.1
  filter_upwards [hae, hsq] with t ht_eq ht_sq
  have hmeas_mk : AEStronglyMeasurable
      (fun y : ℝ≥0 ↦ hk.aestronglyMeasurable.mk (fun p : ℝ≥0 × ℝ≥0 ↦ k p.1 p.2) (t, y))
      (timeMeasure T) :=
    (hmk.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hmeas_t : AEStronglyMeasurable (k t) (timeMeasure T) :=
    hmeas_mk.congr (ht_eq.mono fun _ h ↦ h.symm)
  exact (memLp_two_iff_integrable_sq hmeas_t).mpr ht_sq

private lemma hs_memLp_and_bound (T : ℝ≥0) {k : ℝ≥0 → ℝ≥0 → ℝ}
    (hk : MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ k p.1 p.2) 2 ((timeMeasure T).prod (timeMeasure T)))
    (φ : Lp ℝ 2 (timeMeasure T)) :
    MemLp (fun t ↦ ∫ τ, k t τ * φ τ ∂(timeMeasure T)) 2 (timeMeasure T) ∧
      ∫ t, (∫ τ, k t τ * φ τ ∂(timeMeasure T)) ^ 2 ∂(timeMeasure T) ≤
        (∫ p, (k p.1 p.2) ^ 2 ∂((timeMeasure T).prod (timeMeasure T))) * ‖φ‖ ^ 2 := by
  have hmeas : AEStronglyMeasurable
      (fun t ↦ ∫ τ, k t τ * φ τ ∂(timeMeasure T)) (timeMeasure T) :=
    (hk.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ).comp_snd).integral_prod_right'
  have hsq_dom : Integrable
      (fun t ↦ (∫ τ, (k t τ) ^ 2 ∂(timeMeasure T)) * ‖φ‖ ^ 2) (timeMeasure T) :=
    (hk.integrable_sq.integral_prod_left).mul_const _
  have hpt : ∀ᵐ t ∂(timeMeasure T),
      (∫ τ, k t τ * φ τ ∂(timeMeasure T)) ^ 2 ≤
        (∫ τ, (k t τ) ^ 2 ∂(timeMeasure T)) * ‖φ‖ ^ 2 := by
    filter_upwards [hs_ae_slice_memLp T hk] with t hkt
    have hinner : ∫ τ, k t τ * φ τ ∂(timeMeasure T) = ⟪hkt.toLp (k t), φ⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hkt.coeFn_toLp] with τ hτ
      rw [hτ, RCLike.inner_apply, conj_trivial, mul_comm]
    have hnorm_sq : ‖hkt.toLp (k t)‖ ^ 2 = ∫ τ, (k t τ) ^ 2 ∂(timeMeasure T) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hkt.coeFn_toLp] with τ hτ
      rw [hτ, RCLike.inner_apply, conj_trivial, sq]
    have hsq_le : (∫ τ, k t τ * φ τ ∂(timeMeasure T)) ^ 2 ≤
        (‖hkt.toLp (k t)‖ * ‖φ‖) ^ 2 := by
      rw [← sq_abs, hinner]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    rwa [mul_pow, hnorm_sq] at hsq_le
  have hsq_int : Integrable
      (fun t ↦ (∫ τ, k t τ * φ τ ∂(timeMeasure T)) ^ 2) (timeMeasure T) := by
    refine hsq_dom.mono' (hmeas.pow 2) ?_
    filter_upwards [hpt] with t ht; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact ht
  refine ⟨(memLp_two_iff_integrable_sq hmeas).mpr hsq_int, ?_⟩
  calc ∫ t, (∫ τ, k t τ * φ τ ∂(timeMeasure T)) ^ 2 ∂(timeMeasure T)
      ≤ ∫ t, (∫ τ, (k t τ) ^ 2 ∂(timeMeasure T)) * ‖φ‖ ^ 2 ∂(timeMeasure T) :=
        integral_mono_ae hsq_int hsq_dom hpt
    _ = (∫ p, (k p.1 p.2) ^ 2 ∂((timeMeasure T).prod (timeMeasure T))) * ‖φ‖ ^ 2 := by
        rw [integral_mul_const, integral_prod _ hk.integrable_sq]

/-- **Hilbert–Schmidt integral operator** (`eqDefOperHS`):
$(K_k \varphi)(t) = \int_0^T k(t, \tau)\,\varphi(\tau)\,d\tau$ on `Lp ℝ 2 (timeMeasure T)` for
an $L^2(\mathbb{T}^2)$ kernel $k$. -/
def hsIntegralCLM (T : ℝ≥0) {k : ℝ≥0 → ℝ≥0 → ℝ}
    (hk : MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ k p.1 p.2) 2 ((timeMeasure T).prod (timeMeasure T))) :
    Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (timeMeasure T) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (hs_memLp_and_bound T hk φ).1.toLp
        (fun t ↦ ∫ τ, k t τ * φ τ ∂(timeMeasure T))
      map_add' := fun φ ψ ↦ by
        refine Lp.ext ?_
        filter_upwards [(hs_memLp_and_bound T hk (φ + ψ)).1.coeFn_toLp,
          (hs_memLp_and_bound T hk φ).1.coeFn_toLp,
          (hs_memLp_and_bound T hk ψ).1.coeFn_toLp,
          Lp.coeFn_add ((hs_memLp_and_bound T hk φ).1.toLp _)
            ((hs_memLp_and_bound T hk ψ).1.toLp _),
          hs_ae_slice_memLp T hk] with t h1 h2 h3 h4 hkt
        rw [h1, h4, Pi.add_apply, h2, h3]
        have hcongr : ∫ τ, k t τ * (φ + ψ) τ ∂(timeMeasure T) =
            ∫ τ, (k t τ * φ τ + k t τ * ψ τ) ∂(timeMeasure T) := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add φ ψ] with τ hτ; rw [hτ, Pi.add_apply, mul_add]
        have hi1 : Integrable (fun τ ↦ k t τ * φ τ) (timeMeasure T) :=
          hkt.integrable_mul (Lp.memLp φ)
        have hi2 : Integrable (fun τ ↦ k t τ * ψ τ) (timeMeasure T) :=
          hkt.integrable_mul (Lp.memLp ψ)
        rw [hcongr, integral_add hi1 hi2]
      map_smul' := fun c φ ↦ by
        refine Lp.ext ?_
        filter_upwards [(hs_memLp_and_bound T hk (c • φ)).1.coeFn_toLp,
          (hs_memLp_and_bound T hk φ).1.coeFn_toLp,
          Lp.coeFn_smul c ((hs_memLp_and_bound T hk φ).1.toLp _)] with t h1 h2 h3
        simp only [RingHom.id_apply]
        rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c φ] with τ hτ
        rw [hτ, Pi.smul_apply, smul_eq_mul]; ring }
    (Real.sqrt (∫ p, (k p.1 p.2) ^ 2 ∂((timeMeasure T).prod (timeMeasure T)))) fun φ ↦ by
      have hK_nn : 0 ≤ ∫ p, (k p.1 p.2) ^ 2 ∂((timeMeasure T).prod (timeMeasure T)) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hsq : ‖(hs_memLp_and_bound T hk φ).1.toLp
          (fun t ↦ ∫ τ, k t τ * φ τ ∂(timeMeasure T))‖ ^ 2 ≤
          (Real.sqrt (∫ p, (k p.1 p.2) ^ 2 ∂((timeMeasure T).prod (timeMeasure T))) * ‖φ‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hK_nn, ← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : ∫ t, ⟪(hs_memLp_and_bound T hk φ).1.toLp
            (fun s ↦ ∫ τ, k s τ * φ τ ∂(timeMeasure T)) t,
            (hs_memLp_and_bound T hk φ).1.toLp
              (fun s ↦ ∫ τ, k s τ * φ τ ∂(timeMeasure T)) t⟫_ℝ ∂(timeMeasure T) =
            ∫ t, (∫ τ, k t τ * φ τ ∂(timeMeasure T)) ^ 2 ∂(timeMeasure T) := by
          refine integral_congr_ae ?_
          filter_upwards [(hs_memLp_and_bound T hk φ).1.coeFn_toLp] with t ht
          rw [ht, RCLike.inner_apply, conj_trivial, sq]
        rw [heq]
        exact (hs_memLp_and_bound T hk φ).2
      have hnn : 0 ≤ ‖(hs_memLp_and_bound T hk φ).1.toLp
          (fun t ↦ ∫ τ, k t τ * φ τ ∂(timeMeasure T))‖ := norm_nonneg _
      have hrnn : 0 ≤ Real.sqrt
          (∫ p, (k p.1 p.2) ^ 2 ∂((timeMeasure T).prod (timeMeasure T))) * ‖φ‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg φ)
      change ‖(hs_memLp_and_bound T hk φ).1.toLp
          (fun t ↦ ∫ τ, k t τ * φ τ ∂(timeMeasure T))‖ ≤ _
      nlinarith

/-- Pointwise a.e. action of `hsIntegralCLM T hk`. -/
theorem hsIntegralCLM_coeFn_ae (T : ℝ≥0) {k : ℝ≥0 → ℝ≥0 → ℝ}
    (hk : MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ k p.1 p.2) 2 ((timeMeasure T).prod (timeMeasure T)))
    (φ : Lp ℝ 2 (timeMeasure T)) :
    ∀ᵐ t ∂(timeMeasure T),
      hsIntegralCLM T hk φ t = ∫ τ, k t τ * φ τ ∂(timeMeasure T) :=
  (hs_memLp_and_bound T hk φ).1.coeFn_toLp

/-- **Hilbert–Schmidt spectral characteristic equals 2D spectral characteristic** (Section 3):
for an $L^2(\mathbb{T}^2)$ kernel $k$, the operator spectral characteristic of $K_k$ agrees with
the two-dimensional spectral characteristic `spectralChar2D q k`. -/
theorem clmSpectralChar_eq_spectralChar2D_of_hs {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {k : ℝ≥0 → ℝ≥0 → ℝ}
    (hk : MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ k p.1 p.2) 2 ((timeMeasure T).prod (timeMeasure T)))
    (i j : ℕ) :
    clmSpectralChar q (hsIntegralCLM T hk) i j = spectralChar2D q k i j := by
  rw [clmSpectralChar_def, spectralChar2D_def, L2.inner_def]
  have hprod_memLp : MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ q i p.1 * q j p.2) 2
      ((timeMeasure T).prod (timeMeasure T)) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ≥0 × ℝ≥0 ↦ q i p.1 * q j p.2)
        ((timeMeasure T).prod (timeMeasure T)) :=
      (Lp.aestronglyMeasurable (q i)).comp_fst.mul (Lp.aestronglyMeasurable (q j)).comp_snd
    rw [memLp_two_iff_integrable_sq hmeas]
    have hsq : (fun p : ℝ≥0 × ℝ≥0 ↦ (q i p.1 * q j p.2) ^ 2) =
        fun p : ℝ≥0 × ℝ≥0 ↦ (q i p.1) ^ 2 * (q j p.2) ^ 2 := funext fun _ ↦ mul_pow _ _ 2
    rw [hsq]
    exact (Lp.memLp (q i)).integrable_sq.mul_prod (Lp.memLp (q j)).integrable_sq
  have hint : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ q i p.1 * q j p.2 * k p.1 p.2)
      ((timeMeasure T).prod (timeMeasure T)) := hprod_memLp.integrable_mul hk
  rw [integral_prod _ hint]
  refine integral_congr_ae ?_
  filter_upwards [hsIntegralCLM_coeFn_ae T hk (q j)] with t ht
  rw [ht, RCLike.inner_apply, conj_trivial, mul_comm, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun τ ↦ by ring)

/-- **Symmetry of multiplication operator spectral characteristics** (Remark 3, `remSpAOper1`). -/
theorem mulOper_spectralChar_symm {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) (w : ℝ → ℝ) (i j : ℕ) :
    ∫ t in Ioo (0 : ℝ) (T : ℝ), q i t.toNNReal * (w t * q j t.toNNReal) =
      ∫ t in Ioo (0 : ℝ) (T : ℝ), q j t.toNNReal * (w t * q i t.toNNReal) :=
  setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring

/-- Symmetry of the spectral characteristic of `mulPowerCLM T α hα`. -/
theorem clmSpectralChar_mulPowerCLM_symm {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {α : ℝ} (hα : 0 ≤ α) (i j : ℕ) :
    clmSpectralChar q (mulPowerCLM T α hα) i j =
      clmSpectralChar q (mulPowerCLM T α hα) j i := by
  rw [clmSpectralChar_def, clmSpectralChar_def, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulPowerCLM_coeFn_ae T hα (q j), mulPowerCLM_coeFn_ae T hα (q i)] with t hj hi
  rw [hj, hi, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]; ring

end SpectralCalculus

/-! ### Proposition 4 and Proposition 6 for arbitrary orthonormal bases -/

section Propositions4And6

/-- `basisFracIntLeftChar q β i j` equals the operator spectral characteristic of
`fracIntLeftCLM T β hβ`. -/
theorem basisFracIntLeftChar_eq_clmSpectralChar {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {β : ℝ} (hβ : 0 < β) (i j : ℕ) :
    basisFracIntLeftChar q β i j = clmSpectralChar q (fracIntLeftCLM T β hβ) i j := by
  rw [basisFracIntLeftChar_def, clmSpectralChar_def, L2.inner_def]
  have hrhs : ∫ a, ⟪q i a, fracIntLeftCLM T β hβ (q j) a⟫_ℝ ∂(timeMeasure T) =
      ∫ a, q i a * riemannLiouvilleIntegral β 0 (fun τ ↦ q j τ.toNNReal) (a : ℝ)
        ∂(timeMeasure T) := by
    refine integral_congr_ae ?_
    filter_upwards [fracIntLeftCLM_coeFn_ae T hβ (q j)] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hrhs, integral_timeMeasure_toNNReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [Real.coe_toNNReal t ht.1.le]

/-- `basisFracIntRightChar q β i j` equals the operator spectral characteristic of
`fracIntRightCLM T β hβ`. -/
theorem basisFracIntRightChar_eq_clmSpectralChar {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {β : ℝ} (hβ : 0 < β) (i j : ℕ) :
    basisFracIntRightChar q β i j = clmSpectralChar q (fracIntRightCLM T β hβ) i j := by
  rw [basisFracIntRightChar_def, clmSpectralChar_def, L2.inner_def]
  have hrhs : ∫ a, ⟪q i a, fracIntRightCLM T β hβ (q j) a⟫_ℝ ∂(timeMeasure T) =
      ∫ a, q i a * riemannLiouvilleRightIntegral β (T : ℝ) (fun τ ↦ q j τ.toNNReal) (a : ℝ)
        ∂(timeMeasure T) := by
    refine integral_congr_ae ?_
    filter_upwards [fracIntRightCLM_coeFn_ae T hβ (q j)] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hrhs, integral_timeMeasure_toNNReal]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [Real.coe_toNNReal t ht.1.le]

/-- **Proposition 4** (`propSpOperIFracRExplicit`, `eqSpOperIFracRExplicit`): for an arbitrary
orthonormal basis `q` of `Lp ℝ 2 (timeMeasure T)` and any $\beta > 0$,
$D_{ij}^{-\beta} = P_{ji}^{-\beta}$. -/
theorem prop_fracIntRight_eq_transpose {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {β : ℝ} (hβ : 0 < β) (i j : ℕ) :
    basisFracIntRightChar q β i j = basisFracIntLeftChar q β j i := by
  rw [basisFracIntRightChar_def, basisFracIntLeftChar_def]
  exact fractional_integration_by_parts hβ
    (memLp_toNNReal_Ioo (q i)) (memLp_toNNReal_Ioo (q j))

/-- **Proposition 6** (`propSpFBMCov`, `eqSpFBMCov`): for an arbitrary orthonormal basis `q` of
`Lp ℝ 2 (timeMeasure T)` and $H > 0$,
$$S_{ij}^H = \frac{1}{2}\Bigl(F_i^{2H}\mathbf{1}_j + \mathbf{1}_i F_j^{2H}
  - \Gamma(2H + 1) P_{ij}^{-(2H + 1)} - \Gamma(2H + 1) P_{ji}^{-(2H + 1)}\Bigr).$$ -/
theorem prop_fbmCovSpectralChar {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {H : ℝ} (hH0 : 0 < H) (i j : ℕ) :
    fbmCovSpectralChar q H i j =
      (1 / 2) * (basisPowerChar q (2 * H) i * basisPowerChar q 0 j +
        basisPowerChar q 0 i * basisPowerChar q (2 * H) j -
        Real.Gamma (2 * H + 1) * basisFracIntLeftChar q (2 * H + 1) i j -
        Real.Gamma (2 * H + 1) * basisFracIntLeftChar q (2 * H + 1) j i) := by
  have h2H : 0 < 2 * H := by positivity
  have h2H1 : 0 < 2 * H + 1 := by positivity
  have hG : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos h2H1
  have hqi := memLp_toNNReal_Ioo (q i)
  have hqj := memLp_toNNReal_Ioo (q j)
  have hqi1 : IntegrableOn (fun t : ℝ ↦ q i t.toNNReal) (Ioo 0 (T : ℝ)) :=
    hqi.integrable one_le_two
  have hqj1 : IntegrableOn (fun τ : ℝ ↦ q j τ.toNNReal) (Ioo 0 (T : ℝ)) :=
    hqj.integrable one_le_two
  have hprod_int : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ q i p.1 * q j p.2 * fbmCov H p.1 p.2)
      ((timeMeasure T).prod (timeMeasure T)) := by
    have hqprod : MemLp (fun p : ℝ≥0 × ℝ≥0 ↦ q i p.1 * q j p.2) 2
        ((timeMeasure T).prod (timeMeasure T)) := by
      have hm : AEStronglyMeasurable (fun p : ℝ≥0 × ℝ≥0 ↦ q i p.1 * q j p.2)
          ((timeMeasure T).prod (timeMeasure T)) :=
        (Lp.aestronglyMeasurable (q i)).comp_fst.mul (Lp.aestronglyMeasurable (q j)).comp_snd
      rw [memLp_two_iff_integrable_sq hm]
      have hsq : (fun p : ℝ≥0 × ℝ≥0 ↦ (q i p.1 * q j p.2) ^ 2) =
          fun p : ℝ≥0 × ℝ≥0 ↦ (q i p.1) ^ 2 * (q j p.2) ^ 2 := funext fun _ ↦ mul_pow _ _ 2
      rw [hsq]
      exact (Lp.memLp (q i)).integrable_sq.mul_prod (Lp.memLp (q j)).integrable_sq
    exact hqprod.integrable_mul (fbmCov_memLp_prod T hH0)
  rw [fbmCovSpectralChar_def, spectralChar2D_def, integral_prod _ hprod_int,
    integral_timeMeasure_toNNReal]
  have houter : ∫ t in Ioo (0 : ℝ) (T : ℝ),
      (∫ τ, q i t.toNNReal * q j τ * fbmCov H t.toNNReal τ ∂(timeMeasure T)) =
      (1 / 2) * ∫ t in Ioo (0 : ℝ) (T : ℝ),
        (q i t.toNNReal * t ^ (2 * H) * basisPowerChar q 0 j +
          q i t.toNNReal * t ^ (0 : ℝ) * basisPowerChar q (2 * H) j -
          Real.Gamma (2 * H + 1) *
            (q i t.toNNReal * riemannLiouvilleIntegral (2 * H + 1) 0 (fun τ ↦ q j τ.toNNReal) t) -
          Real.Gamma (2 * H + 1) *
            (q i t.toNNReal *
              riemannLiouvilleRightIntegral (2 * H + 1) (T : ℝ) (fun τ ↦ q j τ.toNNReal) t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [integral_timeMeasure_toNNReal]
    have ht_nn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1.le
    have hint_t1 : IntegrableOn (fun τ : ℝ ↦ q j τ.toNNReal * t ^ (2 * H)) (Ioo 0 (T : ℝ)) :=
      hqj1.mul_const _
    have hint_t2 : IntegrableOn (fun τ : ℝ ↦ q j τ.toNNReal * τ ^ (2 * H)) (Ioo 0 (T : ℝ)) := by
      refine (hqj1.norm.const_mul ((T : ℝ) ^ (2 * H))).mono'
        (hqj1.aestronglyMeasurable.mul (measurable_id.pow_const _).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hτ.1.le _), mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ.1.le hτ.2.le h2H.le) (norm_nonneg _)
    have hint_t3 : IntegrableOn (fun τ : ℝ ↦ q j τ.toNNReal * |t - τ| ^ (2 * H))
        (Ioo 0 (T : ℝ)) := by
      have hm_abs : Measurable (fun τ : ℝ ↦ |t - τ| ^ (2 * H)) :=
        (continuous_abs.measurable.comp (measurable_const.sub measurable_id)).pow_const _
      refine (hqj1.norm.const_mul ((T : ℝ) ^ (2 * H))).mono'
        (hqj1.aestronglyMeasurable.mul hm_abs.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) ?_ h2H.le)
        (norm_nonneg _)
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hτ.1, hτ.2]
    have hsplit_inner : ∫ τ in Ioo (0 : ℝ) (T : ℝ),
        q i t.toNNReal * q j τ.toNNReal * fbmCov H t.toNNReal τ.toNNReal =
        (1 / 2) * (q i t.toNNReal * (t ^ (2 * H) * ∫ τ in Ioo (0 : ℝ) (T : ℝ), q j τ.toNNReal) +
          q i t.toNNReal * (∫ τ in Ioo (0 : ℝ) (T : ℝ), q j τ.toNNReal * τ ^ (2 * H)) -
          q i t.toNNReal * (∫ τ in Ioo (0 : ℝ) (T : ℝ), q j τ.toNNReal * |t - τ| ^ (2 * H))) := by
      have hcongr : EqOn
          (fun τ : ℝ ↦ q i t.toNNReal * q j τ.toNNReal * fbmCov H t.toNNReal τ.toNNReal)
          (fun τ : ℝ ↦ ((1 / 2) * q i t.toNNReal) *
            (q j τ.toNNReal * t ^ (2 * H) + q j τ.toNNReal * τ ^ (2 * H) -
              q j τ.toNNReal * |t - τ| ^ (2 * H))) (Ioo 0 (T : ℝ)) := fun τ hτ ↦ by
        dsimp only
        rw [fbmCov_apply, ht_nn, Real.coe_toNNReal τ hτ.1.le, abs_sub_comm]; ring
      have hint_t12 : IntegrableOn
          (fun τ : ℝ ↦ q j τ.toNNReal * t ^ (2 * H) + q j τ.toNNReal * τ ^ (2 * H))
          (Ioo 0 (T : ℝ)) := hint_t1.add hint_t2
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
        integral_sub hint_t12 hint_t3, integral_add hint_t1 hint_t2,
        integral_mul_const]; ring
    rw [hsplit_inner]
    have habs_split : ∫ τ in Ioo (0 : ℝ) (T : ℝ), q j τ.toNNReal * |t - τ| ^ (2 * H) =
        Real.Gamma (2 * H + 1) *
          riemannLiouvilleIntegral (2 * H + 1) 0 (fun τ ↦ q j τ.toNNReal) t +
        Real.Gamma (2 * H + 1) *
          riemannLiouvilleRightIntegral (2 * H + 1) (T : ℝ) (fun τ ↦ q j τ.toNNReal) t := by
      rw [setIntegral_Ioo_split' ht.1 ht.2 hint_t3]
      congr 1
      · rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        rw [abs_of_pos (sub_pos.mpr hτ.2), smul_eq_mul, add_sub_cancel_right]
        field_simp [hG.ne']
      · rw [riemannLiouvilleRightIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        rw [abs_of_neg (sub_neg.mpr hτ.1), neg_sub, add_sub_cancel_right]
        field_simp [hG.ne']
    rw [habs_split, basisPowerChar_def, basisPowerChar_def]
    simp only [Real.rpow_zero, mul_one]; ring
  rw [houter]
  have hint1 : IntegrableOn (fun t : ℝ ↦ q i t.toNNReal * t ^ (2 * H) * basisPowerChar q 0 j)
      (Ioo 0 (T : ℝ)) := by
    have hbase : IntegrableOn (fun t : ℝ ↦ q i t.toNNReal * t ^ (2 * H)) (Ioo 0 (T : ℝ)) := by
      refine (hqi1.norm.const_mul ((T : ℝ) ^ (2 * H))).mono'
        (hqi1.aestronglyMeasurable.mul (measurable_id.pow_const _).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.1.le ht.2.le h2H.le) (norm_nonneg _)
    exact hbase.mul_const _
  have hint2 : IntegrableOn (fun t : ℝ ↦ q i t.toNNReal * t ^ (0 : ℝ) * basisPowerChar q (2 * H) j)
      (Ioo 0 (T : ℝ)) := by
    have hEq : (fun t : ℝ ↦ q i t.toNNReal * t ^ (0 : ℝ) * basisPowerChar q (2 * H) j) =
        fun t : ℝ ↦ q i t.toNNReal * basisPowerChar q (2 * H) j := funext fun t ↦ by simp
    rw [hEq]
    exact hqi1.mul_const _
  have hint3 : IntegrableOn
      (fun t : ℝ ↦ Real.Gamma (2 * H + 1) *
        (q i t.toNNReal * riemannLiouvilleIntegral (2 * H + 1) 0 (fun τ ↦ q j τ.toNNReal) t))
      (Ioo 0 (T : ℝ)) :=
    (hqi.integrable_mul (riemannLiouvilleIntegral_memLp h2H1 hqj)).const_mul _
  have hint4 : IntegrableOn
      (fun t : ℝ ↦ Real.Gamma (2 * H + 1) *
        (q i t.toNNReal *
          riemannLiouvilleRightIntegral (2 * H + 1) (T : ℝ) (fun τ ↦ q j τ.toNNReal) t))
      (Ioo 0 (T : ℝ)) :=
    (hqi.integrable_mul (riemannLiouvilleRightIntegral_memLp h2H1 hqj)).const_mul _
  have hint12 : IntegrableOn
      (fun t : ℝ ↦ q i t.toNNReal * t ^ (2 * H) * basisPowerChar q 0 j +
        q i t.toNNReal * t ^ (0 : ℝ) * basisPowerChar q (2 * H) j) (Ioo 0 (T : ℝ)) :=
    hint1.add hint2
  have hint123 : IntegrableOn
      (fun t : ℝ ↦ q i t.toNNReal * t ^ (2 * H) * basisPowerChar q 0 j +
        q i t.toNNReal * t ^ (0 : ℝ) * basisPowerChar q (2 * H) j -
        Real.Gamma (2 * H + 1) *
          (q i t.toNNReal * riemannLiouvilleIntegral (2 * H + 1) 0 (fun τ ↦ q j τ.toNNReal) t))
      (Ioo 0 (T : ℝ)) :=
    hint12.sub hint3
  rw [integral_sub hint123 hint4, integral_sub hint12 hint3,
    integral_add hint1 hint2, integral_mul_const, integral_mul_const, integral_const_mul,
    integral_const_mul, ← basisPowerChar_def, ← basisPowerChar_def, ← basisFracIntLeftChar_def,
    ← basisFracIntRightChar_def, prop_fracIntRight_eq_transpose q h2H1 i j]

end Propositions4And6

/-! ### Appendix: Closed-form $L^2(\mathbb{T}^2)$ norm of the fBm covariance kernel -/

section AppendixFbmCovNorm

/-- **Appendix closed-form formula for $\|R_H\|_{L^2([0, T]^2)}^2$**: for $T > 0$ and $H > 0$,
$$\int_0^T \int_0^T \left(\frac{t^{2H} + \tau^{2H} - |t - \tau|^{2H}}{2}\right)^2 d\tau\,dt
= \frac{T^{4H + 2}}{4}\left(\frac{4H + 3}{(2H + 1)(4H + 1)} -
  \frac{4\,\Gamma(2H + 1)^2}{\Gamma(4H + 3)}\right).$$ -/
theorem fbmCov_l2_norm_sq {T H : ℝ} (hT : 0 < T) (hH : 0 < H) :
    ∫ t in Ioo 0 T, ∫ τ in Ioo 0 T,
        ((t ^ (2 * H) + τ ^ (2 * H) - |t - τ| ^ (2 * H)) / 2) ^ 2 =
      (T ^ (4 * H + 2) / 4) *
        ((4 * H + 3) / ((2 * H + 1) * (4 * H + 1)) -
          4 * (Real.Gamma (2 * H + 1)) ^ 2 / Real.Gamma (4 * H + 3)) := by
  have h2H : 0 < 2 * H := by positivity
  have h4H : 0 < 4 * H := by positivity
  have h2H1 : 0 < 2 * H + 1 := by positivity
  have h4H1 : 0 < 4 * H + 1 := by positivity
  have h4H2 : 0 < 4 * H + 2 := by positivity
  have hG21 : 0 < Real.Gamma (2 * H + 1) := Real.Gamma_pos_of_pos h2H1
  have hG42 : 0 < Real.Gamma (4 * H + 2) := Real.Gamma_pos_of_pos h4H2
  have hT_pow1 : T * T ^ (4 * H + 1) = T ^ (4 * H + 2) := by
    calc T * T ^ (4 * H + 1) = T ^ (1 : ℝ) * T ^ (4 * H + 1) := by rw [Real.rpow_one]
      _ = T ^ (4 * H + 2) := by rw [← Real.rpow_add hT]; congr 1; ring
  have hT_pow2 : T ^ (2 * H + 1) * T ^ (2 * H + 1) = T ^ (4 * H + 2) := by
    rw [← Real.rpow_add hT]; congr 1; ring
  have hIoo_cont : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 T) → IntegrableOn f (Ioo 0 T) :=
    fun hf ↦ (hf.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hcont_pow : ∀ {α : ℝ}, 0 < α → ContinuousOn (fun x : ℝ ↦ x ^ α) (Icc 0 T) :=
    fun hα ↦ continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le
  have hcont_abs : ∀ {α : ℝ}, 0 < α → ∀ t : ℝ,
      ContinuousOn (fun τ : ℝ ↦ |t - τ| ^ α) (Icc 0 T) :=
    fun hα t ↦ ((continuousOn_const.sub continuousOn_id).abs).rpow_const fun _ _ ↦ Or.inr hα.le
  have hI1 : ∫ t in Ioo 0 T, ∫ _τ in Ioo 0 T, t ^ (4 * H) = T ^ (4 * H + 2) / (4 * H + 1) := by
    have hinner : ∀ t : ℝ, ∫ _τ in Ioo 0 T, t ^ (4 * H) = T * t ^ (4 * H) := fun t ↦ by
      simp [hT.le, sub_zero]
    simp_rw [hinner]
    rw [integral_const_mul, integral_rpow_Ioo' (by linarith) hT, ← mul_div_assoc, hT_pow1]
  have hI2 : ∫ t in Ioo 0 T, ∫ τ in Ioo 0 T, t ^ (2 * H) * τ ^ (2 * H) =
      T ^ (4 * H + 2) / (2 * H + 1) ^ 2 := by
    simp_rw [integral_const_mul]
    rw [integral_mul_const, integral_rpow_Ioo' (by linarith) hT, div_mul_div_comm, hT_pow2, ← sq]
  have hI3 : ∫ _t in Ioo 0 T, ∫ τ in Ioo 0 T, τ ^ (4 * H) = T ^ (4 * H + 2) / (4 * H + 1) := by
    simp [hT.le, integral_rpow_Ioo' (by linarith : -1 < 4 * H) hT, ← mul_div_assoc, hT_pow1]
  have hI4_left : ∫ t in Ioo 0 T, t ^ (2 * H) * ∫ τ in Ioo 0 t, (t - τ) ^ (2 * H) =
      T ^ (4 * H + 2) / ((2 * H + 1) * (4 * H + 2)) := by
    have hcongr : EqOn (fun t ↦ t ^ (2 * H) * ∫ τ in Ioo 0 t, (t - τ) ^ (2 * H))
        (fun t ↦ (2 * H + 1)⁻¹ * t ^ (4 * H + 1)) (Ioo 0 T) := fun t ht ↦ by
      dsimp only
      have h1 := integral_sub_rpow_Ioo' (β := 2 * H + 1) (a := 0) (b := t) h2H1 ht.1.le
      simp only [add_sub_cancel_right, sub_zero] at h1
      rw [h1, mul_div_assoc', ← Real.rpow_add ht.1, show 2 * H + (2 * H + 1) = 4 * H + 1 by ring]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      integral_rpow_Ioo' (by linarith) hT, show 4 * H + 1 + 1 = 4 * H + 2 by ring]
    field_simp [h2H1.ne', h4H2.ne']
  have hI4_right : ∫ t in Ioo 0 T, t ^ (2 * H) * ∫ τ in Ioo t T, (τ - t) ^ (2 * H) =
      T ^ (4 * H + 2) * (Real.Gamma (2 * H + 1)) ^ 2 / Real.Gamma (4 * H + 3) := by
    have hmem_pow : MemLp (powerFun (2 * H)) 2 (volume.restrict (Ioo 0 T)) := by
      have hpf : powerFun (2 * H) = fun x : ℝ ↦ x ^ (2 * H) := funext fun x ↦ powerFun_apply _ _
      rw [hpf]
      have hm : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (2 * H)) (volume.restrict (Ioo 0 T)) :=
        (measurable_id.pow_const _).aestronglyMeasurable
      exact (memLp_two_iff_integrable_sq hm).mpr (hIoo_cont ((hcont_pow h2H).pow 2))
    have hibp := fractional_integration_by_parts h2H1 hmem_pow (memLp_const 1)
    have hlhs : ∫ t in Ioo 0 T, t ^ (2 * H) * ∫ τ in Ioo t T, (τ - t) ^ (2 * H) =
        Real.Gamma (2 * H + 1) *
          ∫ t in Ioo 0 T, powerFun (2 * H) t *
            riemannLiouvilleRightIntegral (2 * H + 1) T (fun _ ↦ 1) t := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [powerFun_apply, riemannLiouvilleRightIntegral_def, ← mul_assoc, ← integral_const_mul,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
      rw [add_sub_cancel_right, mul_one]; field_simp [hG21.ne']
    rw [hlhs, hibp]
    have hrhs : ∫ t in Ioo 0 T, 1 * riemannLiouvilleIntegral (2 * H + 1) 0 (powerFun (2 * H)) t =
        (Real.Gamma (2 * H + 1) / Real.Gamma (4 * H + 2)) *
          ∫ t in Ioo 0 T, t ^ (4 * H + 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [one_mul, riemannLiouvilleIntegral_powerFun h2H1 (by linarith) ht.1,
        show 2 * H + (2 * H + 1) + 1 = 4 * H + 2 by ring,
        show 2 * H + (2 * H + 1) = 4 * H + 1 by ring]
    rw [hrhs, integral_rpow_Ioo' (by linarith) hT, show 4 * H + 1 + 1 = 4 * H + 2 by ring,
      show 4 * H + 3 = (4 * H + 2) + 1 by ring, Real.Gamma_add_one h4H2.ne']
    field_simp [h4H2.ne', hG42.ne']
  have hI4 : ∫ t in Ioo 0 T, ∫ τ in Ioo 0 T, t ^ (2 * H) * |t - τ| ^ (2 * H) =
      T ^ (4 * H + 2) / ((2 * H + 1) * (4 * H + 2)) +
        T ^ (4 * H + 2) * (Real.Gamma (2 * H + 1)) ^ 2 / Real.Gamma (4 * H + 3) := by
    have hsplit : EqOn (fun t ↦ ∫ τ in Ioo 0 T, t ^ (2 * H) * |t - τ| ^ (2 * H))
        (fun t ↦ t ^ (2 * H) * (∫ τ in Ioo 0 t, (t - τ) ^ (2 * H)) +
          t ^ (2 * H) * (∫ τ in Ioo t T, (τ - t) ^ (2 * H))) (Ioo 0 T) := fun t ht ↦ by
      dsimp only
      rw [integral_const_mul, setIntegral_Ioo_split' ht.1 ht.2 (hIoo_cont (hcont_abs h2H t)),
        mul_add]
      congr 2
      · exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
          rw [abs_of_pos (sub_pos.mpr hτ.2)]
      · exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
          rw [abs_of_neg (sub_neg.mpr hτ.1), neg_sub]
    have hli : IntegrableOn (fun t ↦ t ^ (2 * H) * ∫ τ in Ioo 0 t, (t - τ) ^ (2 * H))
        (Ioo 0 T) := by
      refine (hIoo_cont ((continuousOn_const (c := (2 * H + 1)⁻¹)).mul
        (hcont_pow (by positivity : 0 < 4 * H + 1)))).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      have h1 := integral_sub_rpow_Ioo' (β := 2 * H + 1) (a := 0) (b := t) h2H1 ht.1.le
      simp only [add_sub_cancel_right, sub_zero] at h1
      rw [h1, mul_div_assoc', ← Real.rpow_add ht.1, show 2 * H + (2 * H + 1) = 4 * H + 1 by ring,
        Pi.mul_apply]
      ring
    have hri : IntegrableOn (fun t ↦ t ^ (2 * H) * ∫ τ in Ioo t T, (τ - t) ^ (2 * H))
        (Ioo 0 T) := by
      refine (hIoo_cont ((hcont_pow h2H).mul ((((continuousOn_const (c := T)).sub
        continuousOn_id).rpow_const fun _ _ ↦ Or.inr h2H1.le).div_const (2 * H + 1)))).congr_fun
        (fun t ht ↦ ?_) measurableSet_Ioo
      have h1 := integral_rpow_sub_Ioo' (β := 2 * H + 1) (a := t) (b := T) h2H1 ht.2.le
      simp only [add_sub_cancel_right] at h1
      rw [h1]; rfl
    rw [setIntegral_congr_fun measurableSet_Ioo hsplit, integral_add hli hri, hI4_left, hI4_right]
  have hI5 : ∫ t in Ioo 0 T, ∫ τ in Ioo 0 T, τ ^ (2 * H) * |t - τ| ^ (2 * H) =
      ∫ t in Ioo 0 T, ∫ τ in Ioo 0 T, t ^ (2 * H) * |t - τ| ^ (2 * H) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 ^ (2 * H) * |p.1 - p.2| ^ (2 * H))
        (Icc 0 T ×ˢ Icc 0 T) :=
      (continuousOn_snd.rpow_const fun _ _ ↦ Or.inr h2H.le).mul
        (((continuousOn_fst.sub continuousOn_snd).abs).rpow_const fun _ _ ↦ Or.inr h2H.le)
    have hint : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ (2 * H) * |p.1 - p.2| ^ (2 * H))
        ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
      rw [Measure.prod_restrict]
      exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [integral_integral_swap hint]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦
      setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by rw [abs_sub_comm]
  have hI6 : ∫ t in Ioo 0 T, ∫ τ in Ioo 0 T, |t - τ| ^ (4 * H) =
      T ^ (4 * H + 2) / ((2 * H + 1) * (4 * H + 1)) := by
    have hsplit : EqOn (fun t ↦ ∫ τ in Ioo 0 T, |t - τ| ^ (4 * H))
        (fun t ↦ t ^ (4 * H + 1) / (4 * H + 1) + (T - t) ^ (4 * H + 1) / (4 * H + 1))
        (Ioo 0 T) := fun t ht ↦ by
      dsimp only
      rw [setIntegral_Ioo_split' ht.1 ht.2 (hIoo_cont (hcont_abs h4H t))]
      have hL : ∫ τ in Ioo 0 t, |t - τ| ^ (4 * H) = t ^ (4 * H + 1) / (4 * H + 1) := by
        rw [setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
          rw [abs_of_pos (sub_pos.mpr hτ.2)]]
        simpa [add_sub_cancel_right, sub_zero] using
          integral_sub_rpow_Ioo' (β := 4 * H + 1) (a := 0) (b := t) h4H1 ht.1.le
      have hR : ∫ τ in Ioo t T, |t - τ| ^ (4 * H) = (T - t) ^ (4 * H + 1) / (4 * H + 1) := by
        rw [setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
          rw [abs_of_neg (sub_neg.mpr hτ.1), neg_sub]]
        simpa [add_sub_cancel_right] using
          integral_rpow_sub_Ioo' (β := 4 * H + 1) (a := t) (b := T) h4H1 ht.2.le
      rw [hL, hR]
    have ha1 : IntegrableOn (fun t : ℝ ↦ t ^ (4 * H + 1) / (4 * H + 1)) (Ioo 0 T) :=
      hIoo_cont ((hcont_pow h4H1).div_const _)
    have ha2 : IntegrableOn (fun t : ℝ ↦ (T - t) ^ (4 * H + 1) / (4 * H + 1)) (Ioo 0 T) :=
      hIoo_cont ((((continuousOn_const.sub continuousOn_id).rpow_const
        fun _ _ ↦ Or.inr h4H1.le).div_const _))
    rw [setIntegral_congr_fun measurableSet_Ioo hsplit, integral_add ha1 ha2,
      integral_div, integral_div, integral_rpow_Ioo' (by linarith) hT,
      show 4 * H + 1 + 1 = 4 * H + 2 by ring]
    have hinv : ∫ t in Ioo 0 T, (T - t) ^ (4 * H + 1) = T ^ (4 * H + 2) / (4 * H + 2) := by
      have h1 := integral_sub_rpow_Ioo' (β := 4 * H + 2) (a := 0) (b := T) h4H2 hT.le
      rwa [show (4 * H + 2 : ℝ) - 1 = 4 * H + 1 by ring, sub_zero] at h1
    rw [hinv]; field_simp [h2H1.ne', h4H1.ne', h4H2.ne']; ring
  have hexpand : ∀ t ∈ Ioo 0 T,
      ∫ τ in Ioo 0 T, ((t ^ (2 * H) + τ ^ (2 * H) - |t - τ| ^ (2 * H)) / 2) ^ 2 =
        (1 / 4) * ((∫ _τ in Ioo 0 T, t ^ (4 * H)) +
          2 * (∫ τ in Ioo 0 T, t ^ (2 * H) * τ ^ (2 * H)) +
          (∫ τ in Ioo 0 T, τ ^ (4 * H)) -
          2 * (∫ τ in Ioo 0 T, t ^ (2 * H) * |t - τ| ^ (2 * H)) -
          2 * (∫ τ in Ioo 0 T, τ ^ (2 * H) * |t - τ| ^ (2 * H)) +
          (∫ τ in Ioo 0 T, |t - τ| ^ (4 * H))) := fun t ht ↦ by
    have h1 : IntegrableOn (fun _τ : ℝ ↦ t ^ (4 * H)) (Ioo 0 T) := integrableOn_const (by simp)
    have h2 : IntegrableOn (fun τ : ℝ ↦ 2 * (t ^ (2 * H) * τ ^ (2 * H))) (Ioo 0 T) :=
      ((hIoo_cont (hcont_pow h2H)).const_mul _).const_mul _
    have h3 : IntegrableOn (fun τ : ℝ ↦ τ ^ (4 * H)) (Ioo 0 T) := hIoo_cont (hcont_pow h4H)
    have h4 : IntegrableOn (fun τ : ℝ ↦ 2 * (t ^ (2 * H) * |t - τ| ^ (2 * H))) (Ioo 0 T) :=
      ((hIoo_cont (hcont_abs h2H t)).const_mul _).const_mul _
    have h5 : IntegrableOn (fun τ : ℝ ↦ 2 * (τ ^ (2 * H) * |t - τ| ^ (2 * H))) (Ioo 0 T) :=
      (hIoo_cont ((hcont_pow h2H).mul (hcont_abs h2H t))).const_mul _
    have h6 : IntegrableOn (fun τ : ℝ ↦ |t - τ| ^ (4 * H)) (Ioo 0 T) :=
      hIoo_cont (hcont_abs h4H t)
    have hpt : EqOn (fun τ ↦ ((t ^ (2 * H) + τ ^ (2 * H) - |t - τ| ^ (2 * H)) / 2) ^ 2)
        (fun τ ↦ (1 / 4) * (t ^ (4 * H) + 2 * (t ^ (2 * H) * τ ^ (2 * H)) + τ ^ (4 * H) -
          2 * (t ^ (2 * H) * |t - τ| ^ (2 * H)) - 2 * (τ ^ (2 * H) * |t - τ| ^ (2 * H)) +
          |t - τ| ^ (4 * H))) (Ioo 0 T) := fun τ hτ ↦ by
      have ht2 : (t ^ (2 * H)) ^ 2 = t ^ (4 * H) := by
        rw [sq, ← Real.rpow_add ht.1]; congr 1; ring
      have hτ2 : (τ ^ (2 * H)) ^ 2 = τ ^ (4 * H) := by
        rw [sq, ← Real.rpow_add hτ.1]; congr 1; ring
      have habs2 : (|t - τ| ^ (2 * H)) ^ 2 = |t - τ| ^ (4 * H) := by
        rcases eq_or_lt_of_le (abs_nonneg (t - τ)) with h0 | hpos
        · rw [← h0, Real.zero_rpow h2H.ne', Real.zero_rpow h4H.ne', zero_pow two_ne_zero]
        · rw [sq, ← Real.rpow_add hpos]; congr 1; ring
      calc ((t ^ (2 * H) + τ ^ (2 * H) - |t - τ| ^ (2 * H)) / 2) ^ 2
          = (1 / 4) * ((t ^ (2 * H)) ^ 2 + 2 * (t ^ (2 * H) * τ ^ (2 * H)) + (τ ^ (2 * H)) ^ 2 -
              2 * (t ^ (2 * H) * |t - τ| ^ (2 * H)) - 2 * (τ ^ (2 * H) * |t - τ| ^ (2 * H)) +
              (|t - τ| ^ (2 * H)) ^ 2) := by ring
        _ = _ := by rw [ht2, hτ2, habs2]
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul,
      integral_six_terms h1 h2 h3 h4 h5 h6,
      integral_const_mul (2 : ℝ), integral_const_mul (2 : ℝ), integral_const_mul (2 : ℝ)]
  have hprod_int : ∀ {F : ℝ × ℝ → ℝ}, ContinuousOn F (Icc 0 T ×ˢ Icc 0 T) →
      IntegrableOn (fun t ↦ ∫ τ in Ioo 0 T, F (t, τ)) (Ioo 0 T) := fun {F} hF ↦ by
    have hint : Integrable F ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
      rw [Measure.prod_restrict]
      exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    exact hint.integral_prod_left
  have ho1 : IntegrableOn (fun t ↦ ∫ _τ in Ioo 0 T, t ^ (4 * H)) (Ioo 0 T) :=
    hprod_int (continuousOn_fst.rpow_const fun _ _ ↦ Or.inr h4H.le)
  have ho2 : IntegrableOn (fun t ↦ 2 * ∫ τ in Ioo 0 T, t ^ (2 * H) * τ ^ (2 * H)) (Ioo 0 T) :=
    (hprod_int ((continuousOn_fst.rpow_const fun _ _ ↦ Or.inr h2H.le).mul
      (continuousOn_snd.rpow_const fun _ _ ↦ Or.inr h2H.le))).const_mul _
  have ho3 : IntegrableOn (fun _t ↦ ∫ τ in Ioo 0 T, τ ^ (4 * H)) (Ioo 0 T) :=
    integrableOn_const (by simp)
  have ho4 : IntegrableOn (fun t ↦ 2 * ∫ τ in Ioo 0 T, t ^ (2 * H) * |t - τ| ^ (2 * H))
      (Ioo 0 T) :=
    (hprod_int ((continuousOn_fst.rpow_const fun _ _ ↦ Or.inr h2H.le).mul
      (((continuousOn_fst.sub continuousOn_snd).abs).rpow_const fun _ _ ↦ Or.inr h2H.le))).const_mul
      _
  have ho5 : IntegrableOn (fun t ↦ 2 * ∫ τ in Ioo 0 T, τ ^ (2 * H) * |t - τ| ^ (2 * H))
      (Ioo 0 T) :=
    (hprod_int ((continuousOn_snd.rpow_const fun _ _ ↦ Or.inr h2H.le).mul
      (((continuousOn_fst.sub continuousOn_snd).abs).rpow_const fun _ _ ↦ Or.inr h2H.le))).const_mul
      _
  have ho6 : IntegrableOn (fun t ↦ ∫ τ in Ioo 0 T, |t - τ| ^ (4 * H)) (Ioo 0 T) :=
    hprod_int (((continuousOn_fst.sub continuousOn_snd).abs).rpow_const fun _ _ ↦ Or.inr h4H.le)
  rw [setIntegral_congr_fun measurableSet_Ioo hexpand, integral_const_mul,
    integral_six_terms ho1 ho2 ho3 ho4 ho5 ho6,
    integral_const_mul (2 : ℝ), integral_const_mul (2 : ℝ), integral_const_mul (2 : ℝ),
    hI1, hI2, hI3, hI5, hI4, hI6]
  have hG43 : Real.Gamma (4 * H + 3) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [h2H1.ne', h4H1.ne', h4H2.ne', hG43]; ring

/-- Product-measure corollary of `fbmCov_l2_norm_sq` on `(timeMeasure T).prod (timeMeasure T)`. -/
theorem fbmCov_prod_integral_sq {T : ℝ≥0} (hT : 0 < T) {H : ℝ} (hH : 0 < H) :
    ∫ p : ℝ≥0 × ℝ≥0, (fbmCov H p.1 p.2) ^ 2 ∂((timeMeasure T).prod (timeMeasure T)) =
      ((T : ℝ) ^ (4 * H + 2) / 4) *
        ((4 * H + 3) / ((2 * H + 1) * (4 * H + 1)) -
          4 * (Real.Gamma (2 * H + 1)) ^ 2 / Real.Gamma (4 * H + 3)) := by
  rw [integral_prod _ (fbmCov_memLp_prod T hH).integrable_sq, integral_timeMeasure_toNNReal]
  have heq : ∫ t in Ioo (0 : ℝ) (T : ℝ), (∫ τ, (fbmCov H t.toNNReal τ) ^ 2 ∂(timeMeasure T)) =
      ∫ t in Ioo (0 : ℝ) (T : ℝ), ∫ τ in Ioo (0 : ℝ) (T : ℝ),
        ((t ^ (2 * H) + τ ^ (2 * H) - |t - τ| ^ (2 * H)) / 2) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [integral_timeMeasure_toNNReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    rw [fbmCov_apply, Real.coe_toNNReal t ht.1.le, Real.coe_toNNReal τ hτ.1.le, abs_sub_comm]
    ring
  rw [heq]
  exact fbmCov_l2_norm_sq (NNReal.coe_pos.mpr hT) hH

end AppendixFbmCovNorm

end Papers.arxiv_2412_12207
