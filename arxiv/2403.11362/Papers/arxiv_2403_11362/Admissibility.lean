module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zea, Marco Laudato, Joakim Andén, "A
   boostlet transform for wave-based acoustic signal processing in space-time", arXiv:2403.11362
   (v2), https://arxiv.org/abs/2403.11362, DOI: https://doi.org/10.1016/j.sigpro.2026.110528.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2403_11362.ConePlancherel

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Admissibility and $L^2$-Isometry of the Continuous Boostlet Transform

This module formalizes Lemma 3.4 (`lmm_admissible`) and Theorem 3.1 (`thm_admissible`) of Zea,
Laudato, and Andén (`arXiv:2403.11362v2`), together with joint measurability of the boostlet
unitary coefficients and an explicit nonzero Schwartz witness:

* Joint measurability (`measurable_boostletUnitary_inner`) of $(a, \theta, \tau) \mapsto
  \mathbf{1}_{a > 0}\langle \sigma(a, \theta, \tau)\psi, f\rangle$.
* Lemma 3.4 (`lmm_admissible`, Eq. 25):
  $\int_{\mathbb{B}} (|\langle f, \psi_{a,\theta,\tau}\rangle|^2 +
  |\langle f, \psi_{a,\theta,\tau}^*\rangle|^2)\,a^{-3}\,
  \mathrm{d}a\,\mathrm{d}\theta\,\mathrm{d}\tau = \Delta(\psi) \|f\|_{L^2(\mathbb{R}^2)}^2$.
* Theorem 3.1 (`thm_admissible`, Eq. 26): if $\Delta(\psi) = 1$, then $\psi$ is an admissible
  boostlet (`IsAdmissibleBoostlet`), with an explicit nonzero Schwartz witness
  (`exists_admissibleBoostlet`).
-/

public section

open MeasureTheory Set Filter
open scoped ComplexConjugate ENNReal FourierTransform Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2403_11362


/-! ### Spatial Plancherel Identity for $L^1 \cap L^2$ Mother Boostlets (Appendix D, Eq. 67) -/

/-- Spatial Plancherel identity and $L^2(\mathbb{R}^2_\tau)$-integrability for the boostlet
coefficient at fixed $(a, \theta)$ (Appendix D, Eq. 67):
$\int_{\mathbb{R}^2} |\langle f, \psi_{a,\theta,\tau}\rangle|^2\,\mathrm{d}\tau =
a^2 \int_{\mathbb{R}^2} |(\mathcal{F}_{L^2} f)(\xi)|^2 |\hat{\psi}(M_{a,\theta}^\top \xi)|^2\,
\mathrm{d}\xi$. -/
theorem integrable_and_integral_norm_sq_inner_boostletAtom_tau
    {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) (hψ_lp : MemLp ψ_fn 2)
    (f : Lp ℂ 2 (volume : Measure SpaceTime)) {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    Integrable (fun τ : SpaceTime ↦ ‖inner ℂ (boostletAtomLp (hψ_lp.toLp ψ_fn) ha θ τ) f‖ ^ 2)
        volume ∧
      ∫ τ : SpaceTime, ‖inner ℂ (boostletAtomLp (hψ_lp.toLp ψ_fn) ha θ τ) f‖ ^ 2 =
        a ^ 2 * ∫ ξ : SpaceTime,
          ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
            ‖𝓕 ψ_fn (matAction (dilationBoostMatrix a θ)ᵀ ξ)‖ ^ 2 := by
  let ψ : Lp ℂ 2 (volume : Measure SpaceTime) := hψ_lp.toLp ψ_fn
  let B_cle := dilationBoostCLE a ha.ne' θ
  have hB_map : Measure.map B_cle (volume : Measure SpaceTime) =
      ENNReal.ofReal ((a⁻¹) ^ 2) • (volume : Measure SpaceTime) := by
    have hdet : LinearMap.det (B_cle : SpaceTime →ₗ[ℝ] SpaceTime) ≠ 0 :=
      (LinearEquiv.isUnit_det' B_cle.toLinearEquiv).ne_zero
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure SpaceTime) hdet
    simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
    change Measure.map (⇑B_cle) (volume : Measure SpaceTime) = _
    rw [hmap]
    congr 2
    change |(LinearMap.det B_cle.toLinearEquiv.toLinearMap)⁻¹| = (a⁻¹) ^ 2
    rw [det_dilationBoostCLE, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ha)), inv_pow]
  have hqmp_B : QuasiMeasurePreserving B_cle volume volume :=
    ⟨B_cle.continuous.measurable.aemeasurable,
      by rw [hB_map]; exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
  have hact_eq : ∀ ξ : SpaceTime, matAction (dilationBoostMatrix a θ)ᵀ ξ = B_cle ξ := by
    intro ξ
    rw [dilationBoostMatrix_transpose]
    rfl
  have hψhat_ae : ⇑(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) =ᵐ[volume] 𝓕 ψ_fn :=
    hψ_int.coeFn_fourier_toLp hψ_lp
  have hcomp_ae :
      (fun ξ : SpaceTime ↦
        (𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) (matAction (dilationBoostMatrix a θ)ᵀ ξ)) =ᵐ[
          volume]
        fun ξ : SpaceTime ↦ 𝓕 ψ_fn (matAction (dilationBoostMatrix a θ)ᵀ ξ) := by
    simp_rw [hact_eq]
    exact hqmp_B.ae_eq_comp hψhat_ae
  have hψhat_bdd : ∀ η : SpaceTime, ‖𝓕 ψ_fn η‖ ≤ ∫ x : SpaceTime, ‖ψ_fn x‖ := by
    intro η
    rw [Real.fourier_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact integral_congr_ae (Eventually.of_forall fun x ↦ Circle.norm_smul _ _)
  let C : ℝ := ∫ x : SpaceTime, ‖ψ_fn x‖
  have hC_nonneg : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
  have hfhat_sq_int :
      Integrable (fun ξ : SpaceTime ↦ ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2)
        volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hcomp_aem :
      AEStronglyMeasurable
        (fun ξ : SpaceTime ↦
          (𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) (matAction (dilationBoostMatrix a θ)ᵀ ξ))
        volume := by
    simp_rw [hact_eq]
    exact (Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving hqmp_B
  have hprod_int :
      Integrable
        (fun ξ : SpaceTime ↦
          ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
            ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
              (matAction (dilationBoostMatrix a θ)ᵀ ξ)‖ ^ 2)
        volume := by
    refine (hfhat_sq_int.mul_const (C ^ 2)).mono'
      (((Lp.aestronglyMeasurable _).norm.pow 2).mul (hcomp_aem.norm.pow 2)) ?_
    filter_upwards [hcomp_ae] with ξ hξ
    have hle : ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
        (matAction (dilationBoostMatrix a θ)ᵀ ξ)‖ ≤ C := by
      rw [hξ]
      exact hψhat_bdd _
    have hsq : ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
        (matAction (dilationBoostMatrix a θ)ᵀ ξ)‖ ^ 2 ≤ C ^ 2 := by
      nlinarith [norm_nonneg ((𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
        (matAction (dilationBoostMatrix a θ)ᵀ ξ)), hC_nonneg]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hfin : (∫⁻ ξ : SpaceTime,
      ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
        ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
          (matAction (dilationBoostMatrix a θ)ᵀ ξ)‖ ^ 2)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp hprod_int.hasFiniteIntegral
  obtain ⟨hint, heq⟩ :=
    integrable_and_integral_norm_sq_inner_boostletAtom_tau_lp_of_lt_top ψ f ha θ hfin
  refine ⟨hint, heq.trans ?_⟩
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hcomp_ae] with ξ hξ
  rw [hξ]

theorem integral_norm_sq_inner_boostletAtom_tau
    {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) (hψ_lp : MemLp ψ_fn 2)
    (f : Lp ℂ 2 (volume : Measure SpaceTime)) {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    ∫ τ : SpaceTime, ‖inner ℂ (boostletAtomLp (hψ_lp.toLp ψ_fn) ha θ τ) f‖ ^ 2 =
      a ^ 2 * ∫ ξ : SpaceTime,
        ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
          ‖𝓕 ψ_fn (matAction (dilationBoostMatrix a θ)ᵀ ξ)‖ ^ 2 :=
  (integrable_and_integral_norm_sq_inner_boostletAtom_tau hψ_int hψ_lp f ha θ).2

private lemma integrable_farFieldFlip {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) :
    Integrable (farFieldFlip ψ_fn) volume := by
  have hemb : MeasurableEmbedding swapST := swapST.toHomeomorph.measurableEmbedding
  have hcomp : farFieldFlip ψ_fn = ψ_fn ∘ swapST := by ext ς; rw [farFieldFlip_apply]; rfl
  rw [hcomp, ← hemb.integrable_map_iff, map_swapST_volume]
  exact hψ_int

private lemma memLp_farFieldFlip {ψ_fn : SpaceTime → ℂ} (hψ_lp : MemLp ψ_fn 2) :
    MemLp (farFieldFlip ψ_fn) 2 volume := by
  have hemb : MeasurableEmbedding swapST := swapST.toHomeomorph.measurableEmbedding
  change eLpNorm (farFieldFlip ψ_fn) 2 volume < ⊤
  have hcomp : farFieldFlip ψ_fn = ψ_fn ∘ swapST := by ext ς; rw [farFieldFlip_apply]; rfl
  rw [hcomp, ← hemb.eLpNorm_map_measure, map_swapST_volume]
  exact hψ_lp.eLpNorm_lt_top

/-- Spatial Plancherel identity and $L^2(\mathbb{R}^2_\tau)$-integrability for the far-field
boostlet coefficient at fixed $(a, \theta)$. -/
theorem integrable_and_integral_norm_sq_inner_farFieldBoostletAtom_tau
    {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) (hψ_lp : MemLp ψ_fn 2)
    (f : Lp ℂ 2 (volume : Measure SpaceTime)) {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    Integrable
        (fun τ : SpaceTime ↦ ‖inner ℂ (farFieldBoostletAtomLp (hψ_lp.toLp ψ_fn) ha θ τ) f‖ ^ 2)
        volume ∧
      ∫ τ : SpaceTime, ‖inner ℂ (farFieldBoostletAtomLp (hψ_lp.toLp ψ_fn) ha θ τ) f‖ ^ 2 =
        a ^ 2 * ∫ ξ : SpaceTime,
          ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
            ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix a θ)ᵀ ξ)‖ ^ 2 := by
  have hflip_int : Integrable (farFieldFlip ψ_fn) volume := integrable_farFieldFlip hψ_int
  have hflip_lp : MemLp (farFieldFlip ψ_fn) 2 volume := memLp_farFieldFlip hψ_lp
  have hqmp_swap : QuasiMeasurePreserving swapST volume volume := by
    refine ⟨swapST.continuous.measurable.aemeasurable, ?_⟩
    rw [map_swapST_volume]
  have hflip_eq : farFieldFlipLp (hψ_lp.toLp ψ_fn) = hflip_lp.toLp (farFieldFlip ψ_fn) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_farFieldFlipLp (hψ_lp.toLp ψ_fn),
      hqmp_swap.ae_eq_comp hψ_lp.coeFn_toLp, hflip_lp.coeFn_toLp] with ς h1 h2 h3
    rw [h1, h3, farFieldFlip_apply, farFieldFlip_apply]
    exact h2
  have hatom_eq : ∀ τ : SpaceTime,
      farFieldBoostletAtomLp (hψ_lp.toLp ψ_fn) ha θ τ =
        boostletAtomLp (hflip_lp.toLp (farFieldFlip ψ_fn)) ha θ τ := by
    intro τ
    rw [farFieldBoostletAtomLp_def, boostletAtomLp_def, hflip_eq]
  simp_rw [hatom_eq]
  exact integrable_and_integral_norm_sq_inner_boostletAtom_tau hflip_int hflip_lp f ha θ

theorem integral_norm_sq_inner_farFieldBoostletAtom_tau
    {ψ_fn : SpaceTime → ℂ} (hψ_int : Integrable ψ_fn) (hψ_lp : MemLp ψ_fn 2)
    (f : Lp ℂ 2 (volume : Measure SpaceTime)) {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    ∫ τ : SpaceTime, ‖inner ℂ (farFieldBoostletAtomLp (hψ_lp.toLp ψ_fn) ha θ τ) f‖ ^ 2 =
      a ^ 2 * ∫ ξ : SpaceTime,
        ‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
          ‖𝓕 (farFieldFlip ψ_fn) (matAction (dilationBoostMatrix a θ)ᵀ ξ)‖ ^ 2 :=
  (integrable_and_integral_norm_sq_inner_farFieldBoostletAtom_tau hψ_int hψ_lp f ha θ).2

/-! ### Lemma 3.4 and Theorem 3.1 (Admissibility and $L^2$-Isometry) -/

/-- Joint measurability in $(a, \theta, \tau) \in \mathbb{R} \times \mathbb{R} \times \mathbb{R}^2$
of the zero-extended boostlet inner product $\mathbf{1}_{a > 0} \langle \sigma(a, \theta, \tau)\psi,
f \rangle$. -/
theorem measurable_boostletUnitary_inner
    (ψ f : Lp ℂ 2 (volume : Measure SpaceTime)) :
    Measurable fun p : BoostletParamSpace ↦
      if ha : 0 < p.1 then inner ℂ (boostletUnitary ⟨p.1, ha, p.2.1, p.2.2⟩ ψ) f else 0 := by
  let U : Set BoostletParamSpace := {p : BoostletParamSpace | 0 < p.1}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_fst
  let g : U → ℂ := fun p ↦ inner ℂ (boostletUnitary ⟨p.1.1, p.2, p.1.2.1, p.1.2.2⟩ ψ) f
  have hcont_sub : Continuous g := by
    have hex : ∀ n : ℕ, ∃ φ : SpaceTime → ℂ,
        Continuous φ ∧ HasCompactSupport φ ∧ ∃ hmem : MemLp φ 2 volume,
          ‖ψ - hmem.toLp φ‖ ≤ ((n : ℝ) + 1)⁻¹ := by
      intro n
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((n : ℝ) + 1)⁻¹ :=
        ENNReal.ofReal_pos.mpr (inv_pos.mpr (by positivity))
      obtain ⟨φ, hcs, hdist, hcont, hmem⟩ :=
        (Lp.memLp ψ).exists_hasCompactSupport_eLpNorm_sub_le
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hpos.ne'
      refine ⟨φ, hcont, hcs, hmem, ?_⟩
      have hsub : ψ - hmem.toLp φ =ᵐ[volume] (ψ : SpaceTime → ℂ) - φ := by
        filter_upwards [Lp.coeFn_sub ψ (hmem.toLp φ), hmem.coeFn_toLp] with x h1 h2
        rw [h1, Pi.sub_apply, h2]
        rfl
      rw [Lp.norm_def, eLpNorm_congr_ae hsub]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hdist
    choose φ hφ_cont hφ_cs hφ_mem hφ_dist using hex
    let g_n : ℕ → U → ℂ := fun n p ↦
      inner ℂ (boostletUnitary ⟨p.1.1, p.2, p.1.2.1, p.1.2.2⟩ ((hφ_mem n).toLp (φ n))) f
    have happrox_cont : ∀ n : ℕ, Continuous (g_n n) := by
      intro n
      rw [continuous_iff_continuousAt]
      intro p₀
      obtain ⟨K, hK_comp, hK_supp⟩ := exists_compact_iff_hasCompactSupport.mpr (hφ_cs n)
      obtain ⟨Mφ, hMφ⟩ := hK_comp.exists_bound_of_continuousOn (hφ_cont n).continuousOn
      have hMφ_all : ∀ y : SpaceTime, ‖φ n y‖ ≤ max Mφ 0 := by
        intro y
        by_cases hy : y ∈ K
        · exact (hMφ y hy).trans (le_max_left _ _)
        · rw [hK_supp y hy, norm_zero]
          exact le_max_right _ _
      obtain ⟨R_K, hR_K⟩ := hK_comp.isBounded.exists_norm_le
      let R_K' : ℝ := max R_K 0
      let N_ball : Set U :=
        {p : U | p₀.1.1 / 2 < p.1.1} ∩ {p : U | p.1.1 < p₀.1.1 + 1} ∩
          {p : U | |p.1.2.1| < |p₀.1.2.1| + 1} ∩ {p : U | ‖p.1.2.2‖ < ‖p₀.1.2.2‖ + 1}
      have hN_open : IsOpen N_ball := by
        have h1 : IsOpen {p : U | p₀.1.1 / 2 < p.1.1} :=
          isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
        have h2 : IsOpen {p : U | p.1.1 < p₀.1.1 + 1} :=
          isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
        have h3 : IsOpen {p : U | |p.1.2.1| < |p₀.1.2.1| + 1} :=
          isOpen_lt (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).abs
            continuous_const
        have h4 : IsOpen {p : U | ‖p.1.2.2‖ < ‖p₀.1.2.2‖ + 1} :=
          isOpen_lt (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).norm
            continuous_const
        exact ((h1.inter h2).inter h3).inter h4
      have hN_nhds : N_ball ∈ 𝓝 p₀ := by
        refine hN_open.mem_nhds ?_
        simp only [N_ball, mem_inter_iff, mem_ofPred_eq]
        exact ⟨⟨⟨half_lt_self p₀.2, lt_add_one _⟩, lt_add_one _⟩, lt_add_one _⟩
      let E_aff : U → SpaceTime ≃ₜ SpaceTime := fun p ↦
        (Homeomorph.subRight p.1.2.2).trans
          (dilationBoostCLE p.1.1⁻¹ (inv_ne_zero p.2.ne') (-p.1.2.1)).toHomeomorph
      let F : U → SpaceTime → ℂ := fun p ς ↦
        f ς * starRingEnd ℂ (((p.1.1 : ℂ)⁻¹) * φ n (E_aff p ς))
      have heq_int : ∀ p : U, g_n n p = ∫ ς : SpaceTime, F p ς := by
        intro p
        have hmap_aff : Measure.map (E_aff p) (volume : Measure SpaceTime) =
            ENNReal.ofReal (p.1.1 ^ 2) • (volume : Measure SpaceTime) := by
          have hcomp_e : (⇑(E_aff p) : SpaceTime → SpaceTime) =
              (⇑(dilationBoostCLE p.1.1⁻¹ (inv_ne_zero p.2.ne') (-p.1.2.1))) ∘
                (fun ς : SpaceTime ↦ ς + (-p.1.2.2)) := by
            ext ς : 1
            simp [E_aff, sub_eq_add_neg]
          let Ainv := dilationBoostCLE p.1.1⁻¹ (inv_ne_zero p.2.ne') (-p.1.2.1)
          have hdet : LinearMap.det (Ainv : SpaceTime →ₗ[ℝ] SpaceTime) ≠ 0 :=
            (LinearEquiv.isUnit_det' Ainv.toLinearEquiv).ne_zero
          have hmap :=
            Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure SpaceTime) hdet
          simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
          rw [hcomp_e,
            ← Measure.map_map Ainv.continuous.measurable (measurable_add_const (-p.1.2.2)),
            (measurePreserving_add_right (volume : Measure SpaceTime) (-p.1.2.2)).map_eq, hmap]
          congr 2
          change |(LinearMap.det Ainv.toLinearEquiv.toLinearMap)⁻¹| = p.1.1 ^ 2
          rw [det_dilationBoostCLE,
            abs_of_pos (inv_pos.mpr (sq_pos_of_pos (inv_pos.mpr p.2))), inv_pow, inv_inv]
        have hqmp : QuasiMeasurePreserving (E_aff p) volume volume := by
          refine ⟨(E_aff p).measurable.aemeasurable, ?_⟩
          rw [hmap_aff]
          exact Measure.AbsolutelyContinuous.rfl.smul_left _
        dsimp only [g_n]
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_boostletUnitary ⟨p.1.1, p.2, p.1.2.1, p.1.2.2⟩
            ((hφ_mem n).toLp (φ n)),
          hqmp.ae_eq_comp ((hφ_mem n).coeFn_toLp)] with ς h1 h2
        rw [h1, boostletAtom_apply, RCLike.inner_apply (𝕜 := ℂ)]
        have hE :
            matAction (dilationBoostMatrix p.1.1⁻¹ (-p.1.2.1)) (ς - p.1.2.2) = E_aff p ς := rfl
        have h2' : (((hφ_mem n).toLp (φ n) : SpaceTime → ℂ) (E_aff p ς)) = φ n (E_aff p ς) := h2
        rw [hE, h2']
      change ContinuousAt (fun p ↦ g_n n p) p₀
      simp_rw [heq_int]
      have hF_meas : ∀ p : U, AEStronglyMeasurable (F p) volume := by
        intro p
        refine (Lp.aestronglyMeasurable f).mul ?_
        exact (Complex.continuous_conj.comp (continuous_const.mul
          ((hφ_cont n).comp (E_aff p).continuous))).aestronglyMeasurable
      let R_big : ℝ :=
        ‖p₀.1.2.2‖ + 1 + 4 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K'
      let domFn : SpaceTime → ℝ :=
        (Metric.closedBall (0 : SpaceTime) R_big).indicator
          (fun ς ↦ ((2 / p₀.1.1) * max Mφ 0) * ‖f ς‖)
      have hF_bound : ∀ᶠ p in 𝓝 p₀, ∀ᵐ ς ∂(volume : Measure SpaceTime), ‖F p ς‖ ≤ domFn ς := by
        filter_upwards [hN_nhds] with p hp
        obtain ⟨⟨⟨hp_lo, hp_hi⟩, hθ_hi⟩, hτ_hi⟩ := hp
        refine Eventually.of_forall fun ς ↦ ?_
        by_cases hE_mem : E_aff p ς ∈ K
        · have hy_norm : ‖E_aff p ς‖ ≤ R_K' := (hR_K _ hE_mem).trans (le_max_left _ _)
          have hς_eq : ς = p.1.2.2 + matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς) := by
            have hE_def : E_aff p ς =
                matAction (dilationBoostMatrix p.1.1⁻¹ (-p.1.2.1)) (ς - p.1.2.2) := rfl
            rw [hE_def, ← matAction_mul, dilationBoostMatrix_mul_inv p.1.1 p.1.2.1 p.2.ne',
              matAction_one_mat, add_sub_cancel]
          have hmat_norm :
              ‖matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς)‖ ≤
                4 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' := by
            have hp₀_pos : 0 < p₀.1.1 := p₀.2
            have h0 : |E_aff p ς 0| ≤ R_K' := by
              have hsq := norm_sq_spaceTime_eq (E_aff p ς)
              have hny := norm_nonneg (E_aff p ς)
              have hRK0 : 0 ≤ R_K' := le_max_right _ _
              nlinarith [sq_abs (E_aff p ς 0), sq_nonneg (E_aff p ς 1)]
            have h1 : |E_aff p ς 1| ≤ R_K' := by
              have hsq := norm_sq_spaceTime_eq (E_aff p ς)
              have hny := norm_nonneg (E_aff p ς)
              have hRK0 : 0 ≤ R_K' := le_max_right _ _
              nlinarith [sq_abs (E_aff p ς 1), sq_nonneg (E_aff p ς 0)]
            have hcosh_le : Real.cosh p.1.2.1 ≤ Real.cosh (|p₀.1.2.1| + 1) := by
              have habs : |p.1.2.1| ≤ |p₀.1.2.1| + 1 := hθ_hi.le
              have hy0 : 0 ≤ |p₀.1.2.1| + 1 := by positivity
              rw [← Real.cosh_abs p.1.2.1, Real.cosh_eq, Real.cosh_eq]
              have h1 : Real.exp |p.1.2.1| ≤ Real.exp (|p₀.1.2.1| + 1) :=
                Real.exp_le_exp.mpr habs
              have h2 : Real.exp (-(|p₀.1.2.1| + 1)) ≤ Real.exp (-|p.1.2.1|) :=
                Real.exp_le_exp.mpr (neg_le_neg habs)
              have hprod : 1 ≤ Real.exp (|p.1.2.1| + (|p₀.1.2.1| + 1)) :=
                Real.one_le_exp (by positivity)
              have hexp_pos : 0 < Real.exp (|p.1.2.1| + (|p₀.1.2.1| + 1)) := Real.exp_pos _
              have hmul :
                  (Real.exp (|p₀.1.2.1| + 1) - Real.exp |p.1.2.1|) *
                    (1 - Real.exp (-|p.1.2.1| - (|p₀.1.2.1| + 1))) ≥ 0 :=
                mul_nonneg (sub_nonneg.mpr h1)
                  (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg p.1.2.1])))
              have hexp_inv :
                  Real.exp |p.1.2.1| * Real.exp (-|p.1.2.1| - (|p₀.1.2.1| + 1)) =
                    Real.exp (-(|p₀.1.2.1| + 1)) := by
                rw [← Real.exp_add]; congr 1; ring
              have hexp_inv2 :
                  Real.exp (|p₀.1.2.1| + 1) * Real.exp (-|p.1.2.1| - (|p₀.1.2.1| + 1)) =
                    Real.exp (-|p.1.2.1|) := by
                rw [← Real.exp_add]; congr 1; ring
              nlinarith
            have hsinh_le_cosh : |Real.sinh p.1.2.1| ≤ Real.cosh p.1.2.1 := by
              have hsq := Real.cosh_sq_sub_sinh_sq p.1.2.1
              have hcp := Real.cosh_pos p.1.2.1
              nlinarith [sq_abs (Real.sinh p.1.2.1)]
            have hsinh_le : |Real.sinh p.1.2.1| ≤ Real.cosh (|p₀.1.2.1| + 1) :=
              hsinh_le_cosh.trans hcosh_le
            have hcosh_pos : 0 < Real.cosh (|p₀.1.2.1| + 1) := Real.cosh_pos _
            have hRK_nonneg : 0 ≤ R_K' := le_max_right _ _
            have ha_pos : 0 < p.1.1 := p.2
            have ha_le : p.1.1 ≤ p₀.1.1 + 1 := hp_hi.le
            have hcomp0 : |matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς) 0| ≤
                2 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' := by
              rw [matAction_zero, dilationBoostMatrix_def]
              dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one]
              calc |p.1.1 * Real.cosh p.1.2.1 * E_aff p ς 0 +
                      -p.1.1 * Real.sinh p.1.2.1 * E_aff p ς 1|
                  ≤ |p.1.1 * Real.cosh p.1.2.1 * E_aff p ς 0| +
                      |-p.1.1 * Real.sinh p.1.2.1 * E_aff p ς 1| := abs_add_le _ _
                _ = p.1.1 * Real.cosh p.1.2.1 * |E_aff p ς 0| +
                      p.1.1 * |Real.sinh p.1.2.1| * |E_aff p ς 1| := by
                    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos ha_pos,
                      abs_of_pos (Real.cosh_pos _)]
                _ ≤ (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' +
                      (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' := by gcongr
                _ = 2 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' := by ring
            have hcomp1 : |matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς) 1| ≤
                2 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' := by
              rw [matAction_one, dilationBoostMatrix_def]
              dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one]
              calc |-p.1.1 * Real.sinh p.1.2.1 * E_aff p ς 0 +
                      p.1.1 * Real.cosh p.1.2.1 * E_aff p ς 1|
                  ≤ |-p.1.1 * Real.sinh p.1.2.1 * E_aff p ς 0| +
                      |p.1.1 * Real.cosh p.1.2.1 * E_aff p ς 1| := abs_add_le _ _
                _ = p.1.1 * |Real.sinh p.1.2.1| * |E_aff p ς 0| +
                      p.1.1 * Real.cosh p.1.2.1 * |E_aff p ς 1| := by
                    rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos ha_pos,
                      abs_of_pos (Real.cosh_pos _)]
                _ ≤ (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' +
                      (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' := by gcongr
                _ = 2 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' := by ring
            have hsq_le :
                ‖matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς)‖ ^ 2 ≤
                  (4 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K') ^ 2 := by
              rw [norm_sq_spaceTime_eq]
              have hsq0 : (matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς) 0) ^ 2 ≤
                  (2 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K') ^ 2 :=
                sq_le_sq.mpr (by
                  rwa [abs_of_nonneg (by positivity :
                    0 ≤ 2 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K')])
              have hsq1 : (matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς) 1) ^ 2 ≤
                  (2 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K') ^ 2 :=
                sq_le_sq.mpr (by
                  rwa [abs_of_nonneg (by positivity :
                    0 ≤ 2 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K')])
              nlinarith
            nlinarith [norm_nonneg (matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς)),
              (by positivity : 0 ≤ 4 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K')]
          have hς_mem : ς ∈ Metric.closedBall (0 : SpaceTime) R_big := by
            rw [Metric.mem_closedBall, dist_zero_right, hς_eq]
            calc ‖p.1.2.2 + matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς)‖
                ≤ ‖p.1.2.2‖ + ‖matAction (dilationBoostMatrix p.1.1 p.1.2.1) (E_aff p ς)‖ :=
                  norm_add_le _ _
              _ ≤ (‖p₀.1.2.2‖ + 1) + 4 * (p₀.1.1 + 1) * Real.cosh (|p₀.1.2.1| + 1) * R_K' :=
                  add_le_add hτ_hi.le hmat_norm
              _ = R_big := rfl
          have hp₀_pos : 0 < p₀.1.1 := p₀.2
          have hM_nonneg : 0 ≤ max Mφ 0 := le_max_right _ _
          dsimp only [domFn, F]
          rw [Set.indicator_of_mem hς_mem, norm_mul, starRingEnd_apply, norm_star, norm_mul,
            norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.2]
          have hinv : p.1.1⁻¹ ≤ 2 / p₀.1.1 := by
            change p₀.1.1 / 2 < p.1.1 at hp_lo
            rw [inv_eq_one_div, div_le_div_iff₀ p.2 p₀.2]
            linarith
          have h2p : 0 ≤ 2 / p₀.1.1 := by positivity
          calc ‖f ς‖ * (p.1.1⁻¹ * ‖φ n (E_aff p ς)‖)
              ≤ ‖f ς‖ * ((2 / p₀.1.1) * max Mφ 0) := by
                gcongr
                exact hMφ_all _
            _ = ((2 / p₀.1.1) * max Mφ 0) * ‖f ς‖ := by ring
        · have hp₀_pos : 0 < p₀.1.1 := p₀.2
          have hM_nonneg : 0 ≤ max Mφ 0 := le_max_right _ _
          dsimp only [F]
          rw [hK_supp _ hE_mem, mul_zero, map_zero, mul_zero, norm_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ by positivity) ς
      have hbound_int : Integrable domFn volume := by
        have hball_lt :
            (volume : Measure SpaceTime) (Metric.closedBall (0 : SpaceTime) R_big) < ⊤ :=
          measure_closedBall_lt_top
        have hprod := (Lp.memLp f).norm.integrable_mul
          (memLp_indicator_const (μ := (volume : Measure SpaceTime)) 2
            (measurableSet_closedBall (x := (0 : SpaceTime)) (ε := R_big)).nullMeasurableSet
            ((2 / p₀.1.1) * max Mφ 0) (Or.inr hball_lt.ne))
        refine hprod.congr (Eventually.of_forall fun ς ↦ ?_)
        dsimp only [domFn]
        by_cases hς : ς ∈ Metric.closedBall (0 : SpaceTime) R_big
        · simp only [Pi.mul_apply, Set.indicator_of_mem hς]
          ring
        · simp only [Pi.mul_apply, Set.indicator_of_notMem hς, mul_zero]
      have hF_cont : ∀ᵐ ς ∂(volume : Measure SpaceTime), ContinuousAt (fun p : U ↦ F p ς) p₀ := by
        refine Eventually.of_forall fun ς ↦ Continuous.continuousAt ?_
        have ha_cont : Continuous fun p : U ↦ p.1.1 := continuous_fst.comp continuous_subtype_val
        have hθ_cont : Continuous fun p : U ↦ p.1.2.1 :=
          continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
        have hτ_cont : Continuous fun p : U ↦ p.1.2.2 :=
          continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
        have hE_cont : Continuous fun p : U ↦ E_aff p ς := by
          have hpair : Continuous fun p : U ↦
              ![p.1.1⁻¹ * (Real.cosh (-p.1.2.1) * (ς - p.1.2.2) 0 -
                  Real.sinh (-p.1.2.1) * (ς - p.1.2.2) 1),
                p.1.1⁻¹ * (-Real.sinh (-p.1.2.1) * (ς - p.1.2.2) 0 +
                  Real.cosh (-p.1.2.1) * (ς - p.1.2.2) 1)] := by
            rw [continuous_pi_iff]
            intro i
            fin_cases i
            · simp only
              refine (ha_cont.inv₀ fun p ↦ p.2.ne').mul ?_
              exact ((Real.continuous_cosh.comp hθ_cont.neg).mul
                  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
                    (continuous_const.sub hτ_cont))).sub
                ((Real.continuous_sinh.comp hθ_cont.neg).mul
                  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
                    (continuous_const.sub hτ_cont)))
            · simp only
              refine (ha_cont.inv₀ fun p ↦ p.2.ne').mul ?_
              exact ((Real.continuous_sinh.comp hθ_cont.neg).neg.mul
                  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
                    (continuous_const.sub hτ_cont))).add
                ((Real.continuous_cosh.comp hθ_cont.neg).mul
                  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
                    (continuous_const.sub hτ_cont)))
          have heqE : (fun p : U ↦ E_aff p ς) =
              (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
                (fun p : U ↦
                  ![p.1.1⁻¹ * (Real.cosh (-p.1.2.1) * (ς - p.1.2.2) 0 -
                      Real.sinh (-p.1.2.1) * (ς - p.1.2.2) 1),
                    p.1.1⁻¹ * (-Real.sinh (-p.1.2.1) * (ς - p.1.2.2) 0 +
                      Real.cosh (-p.1.2.1) * (ς - p.1.2.2) 1)]) := by
            ext p : 1
            apply spaceTime_ext <;>
              simp [E_aff, dilationBoostCLE_apply, matAction_def, dilationBoostMatrix_def] <;> ring
          rw [heqE]
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpair
        exact continuous_const.mul (Complex.continuous_conj.comp
          (((Complex.continuous_ofReal.comp ha_cont).inv₀
            fun p ↦ Complex.ofReal_ne_zero.mpr p.2.ne').mul ((hφ_cont n).comp hE_cont)))
      exact continuousAt_of_dominated
        (Eventually.of_forall hF_meas) hF_bound hbound_int hF_cont
    have hunif : TendstoUniformly g_n g atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (‖f‖ / ε)
      refine eventually_atTop.mpr ⟨N, fun n hn p ↦ ?_⟩
      dsimp only [g_n, g]
      have hnorm_symm : ‖(hφ_mem n).toLp (φ n) - ψ‖ = ‖ψ - (hφ_mem n).toLp (φ n)‖ :=
        norm_sub_rev _ _
      rw [dist_comm, dist_eq_norm, ← inner_sub_left, ← map_sub]
      calc ‖inner ℂ (boostletUnitary ⟨p.1.1, p.2, p.1.2.1, p.1.2.2⟩ ((hφ_mem n).toLp (φ n) - ψ)) f‖
          ≤ ‖boostletUnitary ⟨p.1.1, p.2, p.1.2.1, p.1.2.2⟩ ((hφ_mem n).toLp (φ n) - ψ)‖ * ‖f‖ :=
            norm_inner_le_norm _ _
        _ = ‖ψ - (hφ_mem n).toLp (φ n)‖ * ‖f‖ := by
            rw [LinearIsometryEquiv.norm_map, hnorm_symm]
        _ ≤ ((n : ℝ) + 1)⁻¹ * ‖f‖ := by
            gcongr
            exact hφ_dist n
        _ < ε := by
            have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            rw [inv_mul_lt_iff₀ hn1]
            have hlt : ‖f‖ / ε < (n : ℝ) + 1 := by
              have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
              linarith
            exact (div_lt_iff₀ hε).mp hlt
    exact hunif.continuous (Eventually.of_forall happrox_cont).frequently
  have hext_eq : (fun p : BoostletParamSpace ↦
      if ha : 0 < p.1 then inner ℂ (boostletUnitary ⟨p.1, ha, p.2.1, p.2.2⟩ ψ) f else 0) =
      Function.extend Subtype.val g 0 := by
    ext p
    by_cases ha : 0 < p.1
    · rw [dite_eq_left ha]
      have hsub : Subtype.val (⟨p, ha⟩ : U) = p := rfl
      conv_rhs => rw [← hsub]
      exact (Subtype.val_injective.extend_apply g 0 ⟨p, ha⟩).symm
    · rw [dite_eq_right ha]
      exact (Function.extend_apply' (f := Subtype.val) g 0 p
        (fun ⟨⟨q, hq⟩, hEq⟩ ↦ ha (hEq ▸ hq))).symm
  rw [hext_eq]
  exact (MeasurableEmbedding.subtype_coe hU_open.measurableSet).measurable_extend
    hcont_sub.measurable measurable_const

/-- Lemma 3.4 (Eq. 25, Appendix D): for every signal $f \in L^2(\mathbb{R}^2)$ and near-field
mother boostlet $\psi \in L^2(\mathbb{R}^2)$ with $(\mathcal{F}_{L^2}\psi)(\xi) = 0$ a.e. on
$\mathcal{C}^{\mathrm{far}}$, $|(\mathcal{F}_{L^2}\psi)(-\eta)| =
|(\mathcal{F}_{L^2}\psi)(\eta)|$ a.e., and finite admissibility constant $\Delta(\psi)$,
$\int_{\mathbb{B}} (|\langle f, \psi_{a,\theta,\tau}\rangle|^2 +
|\langle f, \psi_{a,\theta,\tau}^*\rangle|^2)\,a^{-3}\,\mathrm{d}a\,\mathrm{d}\theta\,\mathrm{d}\tau
= \Delta(\psi) \|f\|_{L^2(\mathbb{R}^2)}^2$. -/
theorem lmm_admissible
    {ψ : Lp ℂ 2 (volume : Measure SpaceTime)}
    (hcone : ∀ᵐ η : SpaceTime ∂volume,
      η ∈ farFieldCone → (𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) η = 0)
    (hsym : ∀ᵐ η : SpaceTime ∂volume,
      ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) (-η)‖ =
        ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) η‖)
    (hΔ : IntegrableOn
      (fun ξ : SpaceTime ↦
        ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 / ((ξ 0) ^ 2 - (ξ 1) ^ 2))
      posNearFieldCone volume)
    (f : Lp ℂ 2 (volume : Measure SpaceTime)) :
    IntegrableOn (boostletEnergyIntegrand ψ f) boostletParamSet volume ∧
      ∫ p in boostletParamSet, boostletEnergyIntegrand ψ f p =
        boostletAdmissibilityConstLp ψ * ‖f‖ ^ 2 := by
  let G : BoostletParamSpace → ℝ := boostletEnergyIntegrand ψ f
  have hG_nonneg : ∀ p : BoostletParamSpace, 0 ≤ G p := by
    intro p
    dsimp only [G]
    rw [boostletEnergyIntegrand_def]
    split_ifs with ha
    · positivity
    · exact le_rfl
  have hG_meas : Measurable G := by
    have heqG : G = fun p : BoostletParamSpace ↦
        p.1 ^ (-3 : ℝ) *
          (‖if ha : 0 < p.1 then inner ℂ (boostletUnitary ⟨p.1, ha, p.2.1, p.2.2⟩ ψ) f else 0‖ ^ 2 +
            ‖if ha : 0 < p.1 then
                inner ℂ (boostletUnitary ⟨p.1, ha, p.2.1, p.2.2⟩ (farFieldFlipLp ψ)) f
              else 0‖ ^ 2) := by
      ext p
      dsimp only [G]
      rw [boostletEnergyIntegrand_def]
      split_ifs with ha
      · rw [boostletAtomLp_def, farFieldBoostletAtomLp_def]
      · simp
    rw [heqG]
    refine (by fun_prop : Measurable fun p : BoostletParamSpace ↦ p.1 ^ (-3 : ℝ)).mul ?_
    exact ((measurable_boostletUnitary_inner ψ f).norm.pow_const 2).add
      ((measurable_boostletUnitary_inner (farFieldFlipLp ψ) f).norm.pow_const 2)
  let fhatLp : Lp ℂ 2 (volume : Measure SpaceTime) := 𝓕 f
  let fhat : SpaceTime → ℂ := (Lp.memLp fhatLp).aestronglyMeasurable.mk ⇑fhatLp
  have hfhat_ae : (⇑fhatLp : SpaceTime → ℂ) =ᵐ[volume] fhat :=
    (Lp.memLp fhatLp).aestronglyMeasurable.ae_eq_mk
  have hfhat_meas : Measurable fhat :=
    (Lp.memLp fhatLp).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let ψhatLp : Lp ℂ 2 (volume : Measure SpaceTime) := 𝓕 ψ
  let ψhat : SpaceTime → ℂ := (Lp.memLp ψhatLp).aestronglyMeasurable.mk ⇑ψhatLp
  have hψhat_ae : (⇑ψhatLp : SpaceTime → ℂ) =ᵐ[volume] ψhat :=
    (Lp.memLp ψhatLp).aestronglyMeasurable.ae_eq_mk
  have hψhat_meas : Measurable ψhat :=
    (Lp.memLp ψhatLp).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf2_int : Integrable (fun ξ : SpaceTime ↦ ‖fhat ξ‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp fhatLp).aestronglyMeasurable).mp
      (Lp.memLp fhatLp)).congr (hfhat_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hcone' : ∀ᵐ η : SpaceTime ∂volume, η ∈ farFieldCone → ψhat η = 0 := by
    filter_upwards [hcone, hψhat_ae] with η h1 h2 hfar
    rw [← h2]
    exact h1 hfar
  have hsym' : ∀ᵐ η : SpaceTime ∂volume, ‖ψhat (-η)‖ = ‖ψhat η‖ := by
    have hneg : (fun η : SpaceTime ↦ (ψhatLp : SpaceTime → ℂ) (-η)) =ᵐ[volume]
        fun η : SpaceTime ↦ ψhat (-η) :=
      (Measure.measurePreserving_neg (volume : Measure SpaceTime)).quasiMeasurePreserving.ae_eq_comp
        hψhat_ae
    filter_upwards [hsym, hψhat_ae, hneg] with η h1 h2 h3
    rw [← h3, ← h2]
    exact h1
  have hΔ' : IntegrableOn (fun ξ : SpaceTime ↦ ‖ψhat ξ‖ ^ 2 / ((ξ 0) ^ 2 - (ξ 1) ^ 2))
      posNearFieldCone volume := by
    refine hΔ.congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae hψhat_ae] with ξ hξ
    rw [hξ]
  have hΔ_eq_hat : coneAdmissibilityConst ψhat = boostletAdmissibilityConstLp ψ := by
    rw [boostletAdmissibilityConstLp_def, coneAdmissibilityConst_def]
    refine setIntegral_congr_ae (measurableSet_lt measurable_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable |>.inter
      (measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.norm
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)) ?_
    filter_upwards [hψhat_ae] with ξ hξ _
    rw [hξ]
  let H : (ℝ × ℝ) → SpaceTime → ℝ := fun q ξ ↦
    ‖fhat ξ‖ ^ 2 *
      ((‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
          ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2) / q.1)
  have hH_nonneg : ∀ q ξ, 0 < q.1 → 0 ≤ H q ξ := by
    intro q ξ hq
    dsimp only [H]
    positivity
  have hH_meas : Measurable (Function.uncurry H) := by
    have hact_cont : Continuous fun p : (ℝ × ℝ) × SpaceTime ↦
        matAction (dilationBoostMatrix p.1.1 p.1.2)ᵀ p.2 := by
      have hpair : Continuous fun p : (ℝ × ℝ) × SpaceTime ↦
          ![p.1.1 * (Real.cosh p.1.2 * p.2 0 - Real.sinh p.1.2 * p.2 1),
            p.1.1 * (-Real.sinh p.1.2 * p.2 0 + Real.cosh p.1.2 * p.2 1)] := by
        rw [continuous_pi_iff]
        intro i
        fin_cases i
        · simp only
          refine continuous_fst.fst.mul ?_
          exact ((Real.continuous_cosh.comp continuous_fst.snd).mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd)).sub
            ((Real.continuous_sinh.comp continuous_fst.snd).mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd))
        · simp only
          refine continuous_fst.fst.mul ?_
          exact ((Real.continuous_sinh.comp continuous_fst.snd).neg.mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd)).add
            ((Real.continuous_cosh.comp continuous_fst.snd).mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd))
      have heq : (fun p : (ℝ × ℝ) × SpaceTime ↦
          matAction (dilationBoostMatrix p.1.1 p.1.2)ᵀ p.2) =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
            (fun p : (ℝ × ℝ) × SpaceTime ↦
              ![p.1.1 * (Real.cosh p.1.2 * p.2 0 - Real.sinh p.1.2 * p.2 1),
                p.1.1 * (-Real.sinh p.1.2 * p.2 0 + Real.cosh p.1.2 * p.2 1)]) := by
        ext p : 1
        apply spaceTime_ext <;>
          simp [matAction_def, dilationBoostMatrix_def] <;> ring
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpair
    dsimp only [Function.uncurry, H]
    refine ((hfhat_meas.comp measurable_snd).norm.pow_const 2).mul ?_
    refine Measurable.div ?_ measurable_fst.fst
    exact (((hψhat_meas.comp hact_cont.measurable).norm.pow_const 2).add
      (((hψhat_meas.comp swapST.continuous.measurable).comp hact_cont.measurable).norm.pow_const
        2))
  have hΔ_nonneg : 0 ≤ boostletAdmissibilityConstLp ψ := by
    rw [boostletAdmissibilityConstLp_def]
    have hpos_meas : MeasurableSet posNearFieldCone :=
      (measurableSet_lt measurable_const
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
        (measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.norm
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)
    refine setIntegral_nonneg hpos_meas fun ξ hξ ↦ ?_
    rcases hξ with ⟨hk, hω⟩
    rw [abs_lt] at hω
    have hden : 0 < (ξ 0) ^ 2 - (ξ 1) ^ 2 := by nlinarith
    exact div_nonneg (sq_nonneg _) hden.le
  have hH_tot_lint :
      (∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ∫⁻ ξ : SpaceTime, ENNReal.ofReal (H q ξ)) =
        ENNReal.ofReal (boostletAdmissibilityConstLp ψ * ‖f‖ ^ 2) := by
    have hswap_lint :
        (∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ∫⁻ ξ : SpaceTime, ENNReal.ofReal (H q ξ)) =
          ∫⁻ ξ : SpaceTime, ∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
            ENNReal.ofReal (H q ξ) := by
      let F_H : (ℝ × ℝ) → SpaceTime → ℝ≥0∞ := fun q ξ ↦ ENNReal.ofReal (H q ξ)
      have hH_enn_aem : AEMeasurable (Function.uncurry F_H)
          (((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))).prod volume) :=
        (ENNReal.measurable_ofReal.comp hH_meas).aemeasurable.mono_measure
          (Measure.prod_mono Measure.restrict_le_self le_rfl)
      exact (lintegral_prod (Function.uncurry F_H) hH_enn_aem).symm.trans
        (lintegral_prod_symm (Function.uncurry F_H) hH_enn_aem)
    have hinner_ξ : ∀ ξ ∈ nearFieldCone ∪ farFieldCone,
        (∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ENNReal.ofReal (H q ξ)) =
          ENNReal.ofReal (‖fhat ξ‖ ^ 2 * boostletAdmissibilityConstLp ψ) := by
      intro ξ hξ
      have hint_q1 := integrableOn_coneFreqIntegralFn hcone' hsym' hΔ' hξ
      have hswap_mem : swapST ξ ∈ nearFieldCone ∪ farFieldCone := by
        rcases hξ with hnear | hfar
        · exact Or.inr (swapST_mem_farFieldCone_iff.mpr hnear)
        · exact Or.inl (swapST_mem_nearFieldCone_iff.mpr hfar)
      have hint_q2 : IntegrableOn
          (fun q : ℝ × ℝ ↦
            ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2 / q.1)
          (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
        refine (integrableOn_coneFreqIntegralFn hcone' hsym' hΔ' hswap_mem).congr_fun
          (fun q _ ↦ ?_) (measurableSet_Ioi.prod MeasurableSet.univ)
        dsimp only
        rw [matAction_dilationBoostTranspose_swapST]
      have hint_Hq : IntegrableOn (fun q : ℝ × ℝ ↦ H q ξ)
          (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
        have hfun : (fun q : ℝ × ℝ ↦ H q ξ) = fun q : ℝ × ℝ ↦ ‖fhat ξ‖ ^ 2 *
            (‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1 +
              ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2 / q.1) := by
          ext q
          dsimp only [H]
          ring
        rw [hfun]
        exact (hint_q1.add hint_q2).const_mul _
      rw [Measure.volume_eq_prod,
        ← ofReal_integral_eq_lintegral_ofReal hint_Hq
          (ae_restrict_of_forall_mem (measurableSet_Ioi.prod MeasurableSet.univ)
            fun q hq ↦ hH_nonneg q ξ hq.1)]
      congr 1
      have hfun : (fun q : ℝ × ℝ ↦ H q ξ) = fun q : ℝ × ℝ ↦ ‖fhat ξ‖ ^ 2 *
          (‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 / q.1 +
            ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2 / q.1) := by
        ext q
        dsimp only [H]
        ring
      rw [hfun, integral_const_mul, integral_add hint_q1 hint_q2, ← Measure.volume_eq_prod,
        ← coneFreqIntegralFn_def ψhat ξ,
        ← coneFreqIntegralFn_def (fun η ↦ ψhat (swapST η)) ξ,
        coneFreqIntegralFn_add_swapST_eq hcone' hsym' hξ, hΔ_eq_hat]
    have hfhat_sq_eq : ∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 = ‖f‖ ^ 2 := by
      have hcongr :
          ∫ ξ : SpaceTime, ‖fhat ξ‖ ^ 2 =
            ∫ ξ : SpaceTime, ‖(fhatLp : SpaceTime → ℂ) ξ‖ ^ 2 :=
        integral_congr_ae (hfhat_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
      rw [hcongr, integral_norm_sq_coeFn_lp fhatLp, Lp.norm_fourier_eq]
    rw [hswap_lint, lintegral_congr_ae (ae_mem_nearFieldCone_union_farFieldCone.mono hinner_ξ),
      ← ofReal_integral_eq_lintegral_ofReal (hf2_int.mul_const (boostletAdmissibilityConstLp ψ))
        (Eventually.of_forall fun ξ ↦ mul_nonneg (sq_nonneg _) hΔ_nonneg),
      integral_mul_const, hfhat_sq_eq, mul_comm]
  have hq_lt_top : ∀ᵐ q : ℝ × ℝ ∂((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      (∫⁻ ξ : SpaceTime, ENNReal.ofReal (H q ξ)) < ⊤ := by
    refine ae_lt_top ?_ ?_
    · exact (ENNReal.measurable_ofReal.comp hH_meas).lintegral_prod_right'
    · rw [← Measure.volume_eq_prod, hH_tot_lint]
      exact ENNReal.ofReal_ne_top
  have htau_lint_ae : ∀ᵐ q : ℝ × ℝ ∂((volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      (∫⁻ τ : SpaceTime, ENNReal.ofReal (G (q.1, q.2, τ))) =
        ∫⁻ ξ : SpaceTime, ENNReal.ofReal (H q ξ) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ), hq_lt_top]
      with q hq_mem hq_fin
    have hq : 0 < q.1 := hq_mem.1
    let B_cle := dilationBoostCLE q.1 hq.ne' q.2
    have hB_map : Measure.map B_cle (volume : Measure SpaceTime) =
        ENNReal.ofReal ((q.1⁻¹) ^ 2) • (volume : Measure SpaceTime) := by
      have hdet : LinearMap.det (B_cle : SpaceTime →ₗ[ℝ] SpaceTime) ≠ 0 :=
        (LinearEquiv.isUnit_det' B_cle.toLinearEquiv).ne_zero
      have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure SpaceTime) hdet
      simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
      change Measure.map (⇑B_cle) (volume : Measure SpaceTime) = _
      rw [hmap]
      congr 2
      change |(LinearMap.det B_cle.toLinearEquiv.toLinearMap)⁻¹| = (q.1⁻¹) ^ 2
      rw [det_dilationBoostCLE, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hq)), inv_pow]
    have hqmp_B : QuasiMeasurePreserving B_cle volume volume :=
      ⟨B_cle.continuous.measurable.aemeasurable,
        by rw [hB_map]; exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
    have hqmp_swap : QuasiMeasurePreserving swapST volume volume :=
      ⟨swapST.continuous.measurable.aemeasurable, by rw [map_swapST_volume]⟩
    have hact_eq : ∀ ξ : SpaceTime, matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ = B_cle ξ := by
      intro ξ
      rw [dilationBoostMatrix_transpose]
      rfl
    have hψ_comp_ae :
        (fun ξ : SpaceTime ↦ ψhatLp (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)) =ᵐ[volume]
          fun ξ : SpaceTime ↦ ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ) := by
      simp_rw [hact_eq]
      exact hqmp_B.ae_eq_comp hψhat_ae
    have hflip_comp_ae :
        (fun ξ : SpaceTime ↦
          (𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)) =ᵐ[volume]
          fun ξ : SpaceTime ↦ ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)) := by
      have hae1 := hqmp_B.ae_eq_comp (coeFn_fourier_farFieldFlipLp ψ)
      have hae2 := (hqmp_swap.comp hqmp_B).ae_eq_comp hψhat_ae
      filter_upwards [hae1, hae2] with ξ h1 h2
      simp only [Function.comp_apply, hact_eq] at h1 h2 ⊢
      exact h1.trans h2
    have hfin_near : (∫⁻ ξ : SpaceTime,
        ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
          ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2)) < ⊤ := by
      have hcongr : (∫⁻ ξ : SpaceTime,
          ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
            ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
              (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2)) =
          ∫⁻ ξ : SpaceTime,
            ENNReal.ofReal (‖fhat ξ‖ ^ 2 *
              ‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hfhat_ae, hψ_comp_ae] with ξ h1 h2
        rw [h1, h2]
      rw [hcongr]
      have hle : (∫⁻ ξ : SpaceTime,
          ENNReal.ofReal (‖fhat ξ‖ ^ 2 *
            ‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2)) ≤
          ENNReal.ofReal q.1 * ∫⁻ ξ : SpaceTime, ENNReal.ofReal (H q ξ) := by
        rw [← lintegral_const_mul' (ENNReal.ofReal q.1) (fun ξ ↦ ENNReal.ofReal (H q ξ))
          ENNReal.ofReal_ne_top]
        refine lintegral_mono fun ξ ↦ ?_
        rw [← ENNReal.ofReal_mul hq.le]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [H]
        have heq_mul : q.1 * (‖fhat ξ‖ ^ 2 *
            ((‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
              ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2) / q.1)) =
            ‖fhat ξ‖ ^ 2 * (‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
              ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2) := by
          field_simp [hq.ne']
        rw [heq_mul]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq_fin)
    have hfin_far : (∫⁻ ξ : SpaceTime,
        ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
          ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
            (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2)) < ⊤ := by
      have hcongr : (∫⁻ ξ : SpaceTime,
          ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
            ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
              (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2)) =
          ∫⁻ ξ : SpaceTime,
            ENNReal.ofReal (‖fhat ξ‖ ^ 2 *
              ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hfhat_ae, hflip_comp_ae] with ξ h1 h2
        rw [h1, h2]
      rw [hcongr]
      have hle : (∫⁻ ξ : SpaceTime,
          ENNReal.ofReal (‖fhat ξ‖ ^ 2 *
            ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2)) ≤
          ENNReal.ofReal q.1 * ∫⁻ ξ : SpaceTime, ENNReal.ofReal (H q ξ) := by
        rw [← lintegral_const_mul' (ENNReal.ofReal q.1) (fun ξ ↦ ENNReal.ofReal (H q ξ))
          ENNReal.ofReal_ne_top]
        refine lintegral_mono fun ξ ↦ ?_
        rw [← ENNReal.ofReal_mul hq.le]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [H]
        have heq_mul : q.1 * (‖fhat ξ‖ ^ 2 *
            ((‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
              ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2) / q.1)) =
            ‖fhat ξ‖ ^ 2 * (‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
              ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2) := by
          field_simp [hq.ne']
        rw [heq_mul]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq_fin)
    obtain ⟨hint1, heq1⟩ :=
      integrable_and_integral_norm_sq_inner_boostletAtom_tau_lp_of_lt_top ψ f hq q.2 hfin_near
    obtain ⟨hint2, heq2⟩ :=
      integrable_and_integral_norm_sq_inner_farFieldBoostletAtom_tau_lp_of_lt_top
        ψ f hq q.2 hfin_far
    have hG_slice : (fun τ : SpaceTime ↦ G (q.1, q.2, τ)) =
        fun τ : SpaceTime ↦ q.1 ^ (-3 : ℝ) *
          (‖inner ℂ (boostletAtomLp ψ hq q.2 τ) f‖ ^ 2 +
            ‖inner ℂ (farFieldBoostletAtomLp ψ hq q.2 τ) f‖ ^ 2) := by
      ext τ
      dsimp only [G]
      rw [boostletEnergyIntegrand_def, dite_eq_left hq]
    have hG_int : Integrable (fun τ : SpaceTime ↦ G (q.1, q.2, τ)) volume := by
      rw [hG_slice]
      exact (hint1.add hint2).const_mul _
    have hi1_meas : Measurable fun ξ : SpaceTime ↦
        ‖fhat ξ‖ ^ 2 * ‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 := by
      simp_rw [hact_eq]
      exact (hfhat_meas.norm.pow_const 2).mul
        ((hψhat_meas.comp B_cle.continuous.measurable).norm.pow_const 2)
    have hi2_meas : Measurable fun ξ : SpaceTime ↦
        ‖fhat ξ‖ ^ 2 * ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2 := by
      simp_rw [hact_eq]
      exact (hfhat_meas.norm.pow_const 2).mul
        (((hψhat_meas.comp swapST.continuous.measurable).comp
          B_cle.continuous.measurable).norm.pow_const 2)
    have hi1 : Integrable (fun ξ : SpaceTime ↦
        ‖fhat ξ‖ ^ 2 * ‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2) volume := by
      refine ⟨hi1_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hcongr : (∫⁻ ξ : SpaceTime,
          ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
            ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime))
              (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2)) =
          ∫⁻ ξ : SpaceTime,
            ENNReal.ofReal (‖fhat ξ‖ ^ 2 *
              ‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hfhat_ae, hψ_comp_ae] with ξ h1 h2
        rw [h1, h2]
      exact hcongr ▸ hfin_near
    have hi2 : Integrable (fun ξ : SpaceTime ↦
        ‖fhat ξ‖ ^ 2 *
          ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2) volume := by
      refine ⟨hi2_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hcongr : (∫⁻ ξ : SpaceTime,
          ENNReal.ofReal (‖(𝓕 f : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 *
            ‖(𝓕 (farFieldFlipLp ψ) : Lp ℂ 2 (volume : Measure SpaceTime))
              (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2)) =
          ∫⁻ ξ : SpaceTime,
            ENNReal.ofReal (‖fhat ξ‖ ^ 2 *
              ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hfhat_ae, hflip_comp_ae] with ξ h1 h2
        rw [h1, h2]
      exact hcongr ▸ hfin_far
    have hH_xi_int : Integrable (H q) volume := by
      have heq : H q = fun ξ : SpaceTime ↦
          q.1⁻¹ * (‖fhat ξ‖ ^ 2 * ‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
            ‖fhat ξ‖ ^ 2 * ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2) := by
        ext ξ
        dsimp only [H]
        ring
      rw [heq]
      exact (hi1.add hi2).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hG_int
        (Eventually.of_forall fun τ ↦ hG_nonneg (q.1, q.2, τ)),
      ← ofReal_integral_eq_lintegral_ofReal hH_xi_int
        (Eventually.of_forall fun ξ ↦ hH_nonneg q ξ hq)]
    congr 1
    have heq1' : ∫ τ : SpaceTime, ‖inner ℂ (boostletAtomLp ψ hq q.2 τ) f‖ ^ 2 =
        q.1 ^ 2 * ∫ ξ : SpaceTime,
          ‖fhat ξ‖ ^ 2 * ‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 := by
      rw [heq1]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hfhat_ae, hψ_comp_ae] with ξ h1 h2
      rw [h1, h2]
    have heq2' : ∫ τ : SpaceTime, ‖inner ℂ (farFieldBoostletAtomLp ψ hq q.2 τ) f‖ ^ 2 =
        q.1 ^ 2 * ∫ ξ : SpaceTime,
          ‖fhat ξ‖ ^ 2 * ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2 := by
      rw [heq2]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hfhat_ae, hflip_comp_ae] with ξ h1 h2
      rw [h1, h2]
    rw [hG_slice, integral_const_mul, integral_add hint1 hint2, heq1', heq2']
    have hcomb : (fun ξ : SpaceTime ↦
        ‖fhat ξ‖ ^ 2 * ‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
        ‖fhat ξ‖ ^ 2 * ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2) =
        fun ξ : SpaceTime ↦ ‖fhat ξ‖ ^ 2 *
          (‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
            ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2) := by
      ext ξ
      ring
    rw [← mul_add, ← integral_add hi1 hi2, hcomb, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [H]
    have hpow : q.1 ^ (-3 : ℝ) * q.1 ^ 2 = q.1⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hq]
      norm_num
      exact Real.rpow_neg_one q.1
    calc q.1 ^ (-3 : ℝ) * (q.1 ^ 2 * (‖fhat ξ‖ ^ 2 *
            (‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
              ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2)))
        = (q.1 ^ (-3 : ℝ) * q.1 ^ 2) * (‖fhat ξ‖ ^ 2 *
            (‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
              ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2)) := by
          ring
      _ = q.1⁻¹ * (‖fhat ξ‖ ^ 2 *
            (‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
              ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2)) := by
          rw [hpow]
      _ = ‖fhat ξ‖ ^ 2 *
            ((‖ψhat (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ)‖ ^ 2 +
              ‖ψhat (swapST (matAction (dilationBoostMatrix q.1 q.2)ᵀ ξ))‖ ^ 2) / q.1) := by
          rw [div_eq_mul_inv]
          ring
  have htot_lint :
      (∫⁻ p in boostletParamSet, ENNReal.ofReal (G p)) =
        ENNReal.ofReal (boostletAdmissibilityConstLp ψ * ‖f‖ ^ 2) := by
    have hG_enn_meas : Measurable fun p : BoostletParamSpace ↦ ENNReal.ofReal (G p) :=
      ENNReal.measurable_ofReal.comp hG_meas
    have h1 : (∫⁻ p in boostletParamSet, ENNReal.ofReal (G p)) =
        ∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
          ∫⁻ τ : SpaceTime, ENNReal.ofReal (G (q.1, q.2, τ)) := by
      have hG2_meas : Measurable fun p : (ℝ × ℝ) × SpaceTime ↦
          ENNReal.ofReal (G (p.1.1, p.1.2, p.2)) :=
        hG_enn_meas.comp ((measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd))
      have hstep1 : (∫⁻ p in boostletParamSet, ENNReal.ofReal (G p)) =
          ∫⁻ a : ℝ in Ioi (0 : ℝ),
            ∫⁻ θ : ℝ, ∫⁻ τ : SpaceTime, ENNReal.ofReal (G (a, θ, τ)) := by
        rw [boostletParamSet_def, Measure.volume_eq_prod,
          setLIntegral_prod (fun p : ℝ × ℝ × SpaceTime ↦ ENNReal.ofReal (G p))
            hG_enn_meas.aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_
        have hGa_meas : Measurable fun p2 : ℝ × SpaceTime ↦ ENNReal.ofReal (G (a, p2)) :=
          hG_enn_meas.comp (measurable_const.prodMk measurable_id)
        rw [Measure.volume_eq_prod,
          setLIntegral_prod (fun p2 : ℝ × SpaceTime ↦ ENNReal.ofReal (G (a, p2)))
            hGa_meas.aemeasurable]
        simp_rw [setLIntegral_univ]
      have hstep2 : (∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
            ∫⁻ τ : SpaceTime, ENNReal.ofReal (G (q.1, q.2, τ))) =
          ∫⁻ a : ℝ in Ioi (0 : ℝ),
            ∫⁻ θ : ℝ, ∫⁻ τ : SpaceTime, ENNReal.ofReal (G (a, θ, τ)) := by
        rw [Measure.volume_eq_prod,
          setLIntegral_prod
            (fun q : ℝ × ℝ ↦ ∫⁻ τ : SpaceTime, ENNReal.ofReal (G (q.1, q.2, τ)))
            hG2_meas.lintegral_prod_right'.aemeasurable]
        simp_rw [setLIntegral_univ]
      exact hstep1.trans hstep2.symm
    rw [← Measure.volume_eq_prod] at htau_lint_ae
    rw [h1, lintegral_congr_ae htau_lint_ae, hH_tot_lint]
  refine ⟨?_, ?_⟩
  · refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG_nonneg), htot_lint]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hG_nonneg)
        hG_meas.aestronglyMeasurable,
      htot_lint, ENNReal.toReal_ofReal (mul_nonneg hΔ_nonneg (sq_nonneg _))]

/-- Theorem 3.1 (Eq. 26, Appendix E): if $\psi \in L^2(\mathbb{R}^2)$ is a near-field mother
boostlet with $\Delta(\psi) = 1$, then $\psi$ is an admissible boostlet in 2D space-time
(`IsAdmissibleBoostlet`). -/
theorem thm_admissible
    {ψ : Lp ℂ 2 (volume : Measure SpaceTime)}
    (hcone : ∀ᵐ η : SpaceTime ∂volume,
      η ∈ farFieldCone → (𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) η = 0)
    (hsym : ∀ᵐ η : SpaceTime ∂volume,
      ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) (-η)‖ =
        ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) η‖)
    (hΔ_int : IntegrableOn
      (fun ξ : SpaceTime ↦
        ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 / ((ξ 0) ^ 2 - (ξ 1) ^ 2))
      posNearFieldCone volume)
    (hΔ_eq : boostletAdmissibilityConstLp ψ = 1) :
    IsAdmissibleBoostlet ψ := by
  refine isAdmissibleBoostlet_of_norm_sq_eq fun f ↦ ?_
  obtain ⟨hint, heq⟩ := lmm_admissible hcone hsym hΔ_int f
  rw [hΔ_eq, one_mul] at heq
  exact ⟨hint, heq⟩

/-- Joint non-vacuity witness for `lmm_admissible` and `thm_admissible`: constructs an explicit
nonzero normalized Schwartz near-field mother boostlet $\psi \in L^2(\mathbb{R}^2)$ satisfying
all admissibility hypotheses (`IsAdmissibleBoostlet` and `boostletAdmissibilityConstLp ψ = 1`). -/
theorem exists_admissibleBoostlet :
    ∃ ψ : Lp ℂ 2 (volume : Measure SpaceTime),
      ψ ≠ 0 ∧
      (∀ᵐ η : SpaceTime ∂volume,
        η ∈ farFieldCone → (𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) η = 0) ∧
      (∀ᵐ η : SpaceTime ∂volume,
        ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) (-η)‖ =
          ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) η‖) ∧
      IntegrableOn
        (fun ξ : SpaceTime ↦
          ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 / ((ξ 0) ^ 2 - (ξ 1) ^ 2))
        posNearFieldCone volume ∧
      boostletAdmissibilityConstLp ψ = 1 ∧
      IsAdmissibleBoostlet ψ := by
  let b : ContDiffBump (mkST 2 0) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let g_fn : SpaceTime → ℂ := fun η ↦ ((b η + b (-η) : ℝ) : ℂ)
  have hg_cs : HasCompactSupport g_fn :=
    (b.hasCompactSupport.add
        (b.hasCompactSupport.comp_homeomorph (Homeomorph.neg SpaceTime))).comp_left
      Complex.ofReal_zero
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g_fn :=
    Complex.ofRealCLM.contDiff.comp (b.contDiff.add (b.contDiff.comp contDiff_neg))
  let g : SchwartzMap SpaceTime ℂ := HasCompactSupport.toSchwartzMap hg_cs hg_cd
  let ψ_raw : SchwartzMap SpaceTime ℂ := 𝓕⁻ g
  let ψ₀_raw : Lp ℂ 2 (volume : Measure SpaceTime) := ψ_raw.toLp 2
  have h𝓕_raw : ⇑(𝓕 ψ₀_raw : Lp ℂ 2 (volume : Measure SpaceTime)) =ᵐ[volume] ⇑g := by
    have hinv_int : Integrable (𝓕 (g : SpaceTime → ℂ)) volume := by
      rw [← SchwartzMap.fourier_coe g]
      exact (𝓕 g).integrable
    have hinv : 𝓕 (𝓕⁻ (g : SpaceTime → ℂ)) = (g : SpaceTime → ℂ) :=
      g.continuous.fourier_fourierInv_eq g.integrable hinv_int
    have hcoe : (ψ_raw : SpaceTime → ℂ) = 𝓕⁻ (g : SpaceTime → ℂ) :=
      SchwartzMap.fourierInv_coe g
    have hlp := ψ_raw.integrable.coeFn_fourier_toLp (ψ_raw.memLp 2 volume)
    filter_upwards [hlp] with η hη
    have hη' : (𝓕 ψ₀_raw : Lp ℂ 2 (volume : Measure SpaceTime)) η = 𝓕 (ψ_raw : SpaceTime → ℂ) η :=
      hη
    rw [hη', show 𝓕 (ψ_raw : SpaceTime → ℂ) η = 𝓕 (𝓕⁻ (g : SpaceTime → ℂ)) η by rw [hcoe], hinv]
  have hball_pos : ∀ η ∈ Metric.ball (mkST 2 0) (1 / 2), η ∈ posNearFieldCone := by
    intro η hη
    rw [Metric.mem_ball, EuclideanSpace.dist_eq, Real.sqrt_lt' (by norm_num)] at hη
    have hsum : (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      have hfin : ∑ i : Fin 2, dist (η i) ((mkST 2 0) i) ^ 2 =
          (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 := by
        rw [Fin.sum_univ_two]
        simp [mkST_def, Real.dist_eq]
      linarith
    have h0sq : (η 0 - 2) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (η 1 - 0)]
    have h1sq : (η 1 - 0) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (η 0 - 2)]
    have h0_abs : |η 0 - 2| < 1 / 2 := by nlinarith [sq_abs (η 0 - 2)]
    have h1_abs : |η 1| < 1 / 2 := by
      have : |η 1 - 0| < 1 / 2 := by nlinarith [sq_abs (η 1 - 0)]
      simpa using this
    rw [abs_lt] at h0_abs h1_abs
    rw [posNearFieldCone_def, Set.mem_ofPred_eq, abs_lt]
    refine ⟨by linarith, by linarith, by linarith⟩
  have hcball_pos : ∀ η ∈ Metric.closedBall (mkST 2 0) (1 / 2), η ∈ posNearFieldCone := by
    intro η hη
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_iff] at hη
    have hsum : (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have hfin : ∑ i : Fin 2, dist (η i) ((mkST 2 0) i) ^ 2 =
          (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 := by
        rw [Fin.sum_univ_two]
        simp [mkST_def, Real.dist_eq]
      linarith [hη.2]
    have h0sq : (η 0 - 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (η 1 - 0)]
    have h1sq : (η 1 - 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (η 0 - 2)]
    have h0_abs : |η 0 - 2| ≤ 1 / 2 := by nlinarith [sq_abs (η 0 - 2)]
    have h1_abs : |η 1| ≤ 1 / 2 := by
      have : |η 1 - 0| ≤ 1 / 2 := by nlinarith [sq_abs (η 1 - 0)]
      simpa using this
    rw [abs_le] at h0_abs h1_abs
    rw [posNearFieldCone_def, Set.mem_ofPred_eq, abs_lt]
    refine ⟨by linarith, by linarith, by linarith⟩
  have hg_far : ∀ η ∈ farFieldCone, (g : SpaceTime → ℂ) η = 0 := by
    intro η hη
    have hnot1 : η ∉ Metric.ball (mkST 2 0) (1 / 2) := by
      intro hmem
      have hpos := hball_pos η hmem
      rw [posNearFieldCone_def, Set.mem_ofPred_eq] at hpos
      rw [farFieldCone_def, Set.mem_ofPred_eq, abs_of_pos hpos.1] at hη
      linarith [hpos.2]
    have hnot2 : -η ∉ Metric.ball (mkST 2 0) (1 / 2) := by
      intro hmem
      have hpos := hball_pos (-η) hmem
      rw [posNearFieldCone_def, Set.mem_ofPred_eq] at hpos
      rw [farFieldCone_def, Set.mem_ofPred_eq] at hη
      simp only [PiLp.neg_apply, abs_neg] at hpos
      rw [abs_of_neg (by linarith [hpos.1])] at hη
      linarith [hpos.1, hpos.2]
    have hb1 : b η = 0 := Function.notMem_support.mp (by rw [b.support_eq]; exact hnot1)
    have hb2 : b (-η) = 0 := Function.notMem_support.mp (by rw [b.support_eq]; exact hnot2)
    change g_fn η = 0
    simp [g_fn, hb1, hb2]
  have hg_pos : ∀ η ∈ posNearFieldCone, (g : SpaceTime → ℂ) η = (b η : ℂ) := by
    intro η hη
    have hnot : -η ∉ Metric.ball (mkST 2 0) (1 / 2) := by
      intro hmem
      have hpos := hball_pos (-η) hmem
      rw [posNearFieldCone_def, Set.mem_ofPred_eq] at hη hpos
      simp only [PiLp.neg_apply] at hpos
      linarith [hη.1, hpos.1]
    have hb2 : b (-η) = 0 := Function.notMem_support.mp (by rw [b.support_eq]; exact hnot)
    change g_fn η = (b η : ℂ)
    simp [g_fn, hb2]
  let f_int : SpaceTime → ℝ := fun η ↦ ‖(g : SpaceTime → ℂ) η‖ ^ 2 / ((η 0) ^ 2 - (η 1) ^ 2)
  have hpos_meas : MeasurableSet posNearFieldCone :=
    (measurableSet_lt measurable_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
      (measurableSet_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable.norm
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable)
  have hmeas_int : Measurable f_int :=
    (g.continuous.measurable.norm.pow_const 2).div
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.pow_const 2).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.pow_const 2))
  have hnonneg_fn : ∀ η ∈ posNearFieldCone, 0 ≤ f_int η := by
    intro η hη
    rw [posNearFieldCone_def, Set.mem_ofPred_eq, abs_lt] at hη
    have hden : 0 < (η 0) ^ 2 - (η 1) ^ 2 := by nlinarith
    exact div_nonneg (sq_nonneg _) hden.le
  have hbound_cball : ∀ η ∈ Metric.closedBall (mkST 2 0) (1 / 2), ‖f_int η‖ ≤ 1 := by
    intro η hη
    have hpos_mem : η ∈ posNearFieldCone := hcball_pos η hη
    have hpos := hpos_mem
    rw [posNearFieldCone_def, Set.mem_ofPred_eq, abs_lt] at hpos
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_iff] at hη
    have hfin : ∑ i : Fin 2, dist (η i) ((mkST 2 0) i) ^ 2 =
        (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 := by
      rw [Fin.sum_univ_two]
      simp [mkST_def, Real.dist_eq]
    have h0sq : (η 0 - 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hη.2, sq_nonneg (η 1 - 0)]
    have h1sq : (η 1 - 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hη.2, sq_nonneg (η 0 - 2)]
    have h0_abs : |η 0 - 2| ≤ 1 / 2 := by nlinarith [sq_abs (η 0 - 2)]
    have h1_abs : |η 1| ≤ 1 / 2 := by
      have : |η 1 - 0| ≤ 1 / 2 := by nlinarith [sq_abs (η 1 - 0)]
      simpa using this
    rw [abs_le] at h0_abs h1_abs
    have hden : 2 ≤ (η 0) ^ 2 - (η 1) ^ 2 := by nlinarith
    have hnum : ‖(g : SpaceTime → ℂ) η‖ ^ 2 ≤ 1 := by
      rw [hg_pos η hpos_mem, Complex.norm_real, Real.norm_of_nonneg (b.nonneg' η)]
      nlinarith [b.nonneg' η, b.le_one (x := η)]
    rw [Real.norm_of_nonneg (hnonneg_fn η hpos_mem), div_le_one (by linarith)]
    linarith
  have hint_cball : IntegrableOn f_int (Metric.closedBall (mkST 2 0) (1 / 2)) volume :=
    IntegrableOn.of_bound (measure_closedBall_lt_top (x := mkST 2 0) (r := 1 / 2))
      hmeas_int.aestronglyMeasurable 1
      (ae_restrict_of_forall_mem measurableSet_closedBall hbound_cball)
  have hind_eq : posNearFieldCone.indicator f_int =
      (Metric.closedBall (mkST 2 0) (1 / 2)).indicator f_int := by
    ext η
    by_cases hmem : η ∈ Metric.closedBall (mkST 2 0) (1 / 2)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hcball_pos η hmem)]
    · rw [Set.indicator_of_notMem hmem]
      by_cases hpos : η ∈ posNearFieldCone
      · have hnot_ball : η ∉ Metric.ball (mkST 2 0) (1 / 2) :=
          fun hb ↦ hmem (Metric.ball_subset_closedBall hb)
        have hb0 : b η = 0 := Function.notMem_support.mp (by rw [b.support_eq]; exact hnot_ball)
        have hf0 : f_int η = 0 := by simp [f_int, hg_pos η hpos, hb0]
        rw [Set.indicator_apply_eq_zero.mpr (fun _ ↦ hf0)]
      · rw [Set.indicator_of_notMem hpos]
  have hint_cone_g : IntegrableOn f_int posNearFieldCone volume := by
    rw [← integrable_indicator_iff hpos_meas, hind_eq,
      integrable_indicator_iff measurableSet_closedBall]
    exact hint_cball
  have hΔ_pos : 0 < coneAdmissibilityConst (g : SpaceTime → ℂ) := by
    have hlow_cball : ∀ η ∈ Metric.closedBall (mkST 2 0) (1 / 4), (16 / 81 : ℝ) ≤ f_int η := by
      intro η hη
      have hpos_mem : η ∈ posNearFieldCone :=
        hcball_pos η (Metric.closedBall_subset_closedBall (by norm_num) hη)
      have hpos := hpos_mem
      rw [posNearFieldCone_def, Set.mem_ofPred_eq, abs_lt] at hpos
      have hη_b : η ∈ Metric.closedBall (mkST 2 0) b.rIn := hη
      rw [Metric.mem_closedBall, EuclideanSpace.dist_eq, Real.sqrt_le_iff] at hη
      have hfin : ∑ i : Fin 2, dist (η i) ((mkST 2 0) i) ^ 2 =
          (η 0 - 2) ^ 2 + (η 1 - 0) ^ 2 := by
        rw [Fin.sum_univ_two]
        simp [mkST_def, Real.dist_eq]
      have h0sq : (η 0 - 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [hη.2, sq_nonneg (η 1 - 0)]
      have h0_abs : |η 0 - 2| ≤ 1 / 4 := by nlinarith [sq_abs (η 0 - 2)]
      rw [abs_le] at h0_abs
      have hden_pos : 0 < (η 0) ^ 2 - (η 1) ^ 2 := by nlinarith
      have hden_hi : (η 0) ^ 2 - (η 1) ^ 2 ≤ 81 / 16 := by nlinarith [sq_nonneg (η 1)]
      have hb1 : b η = 1 := b.one_of_mem_closedBall hη_b
      have hnum : ‖(g : SpaceTime → ℂ) η‖ ^ 2 = 1 := by
        rw [hg_pos η hpos_mem, hb1, Complex.ofReal_one, norm_one, one_pow]
      dsimp only [f_int]
      rw [hnum, le_div_iff₀ hden_pos]
      nlinarith
    have hint_cball_small : IntegrableOn f_int (Metric.closedBall (mkST 2 0) (1 / 4)) volume :=
      hint_cball.mono_set (Metric.closedBall_subset_closedBall (by norm_num))
    have hmono_int : (∫ η in Metric.closedBall (mkST 2 0) (1 / 4), (16 / 81 : ℝ)) ≤
        ∫ η in Metric.closedBall (mkST 2 0) (1 / 4), f_int η :=
      setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        hint_cball_small measurableSet_closedBall hlow_cball
    have hmono_set : (∫ η in Metric.closedBall (mkST 2 0) (1 / 4), f_int η) ≤
        ∫ η in posNearFieldCone, f_int η :=
      setIntegral_mono_set hint_cone_g
        (ae_restrict_of_forall_mem hpos_meas hnonneg_fn)
        (Eventually.of_forall fun η hη ↦
          hcball_pos η (Metric.closedBall_subset_closedBall (by norm_num) hη))
    have hmeas_pos : 0 < volume.real (Metric.closedBall (mkST 2 0) (1 / 4)) :=
      ENNReal.toReal_pos
        (Metric.measure_closedBall_pos volume (mkST 2 0) (by norm_num : (0 : ℝ) < 1 / 4)).ne'
        measure_closedBall_lt_top.ne
    rw [setIntegral_const, smul_eq_mul] at hmono_int
    rw [coneAdmissibilityConst_def]
    exact lt_of_lt_of_le (mul_pos hmeas_pos (by norm_num : (0 : ℝ) < 16 / 81))
      (hmono_int.trans hmono_set)
  let c : ℝ := coneAdmissibilityConst (g : SpaceTime → ℂ)
  let α : ℝ := (Real.sqrt c)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (Real.sqrt_pos.mpr hΔ_pos)
  let ψ : Lp ℂ 2 (volume : Measure SpaceTime) := (α : ℂ) • ψ₀_raw
  have h𝓕ψ : ⇑(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) =ᵐ[volume]
      fun η : SpaceTime ↦ (α : ℂ) * g η := by
    have hmap : (𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) = (α : ℂ) • 𝓕 ψ₀_raw :=
      map_smul (Lp.fourierTransformₗᵢ SpaceTime ℂ) (α : ℂ) ψ₀_raw
    rw [hmap]
    filter_upwards [Lp.coeFn_smul (α : ℂ) (𝓕 ψ₀_raw : Lp ℂ 2 volume), h𝓕_raw] with η h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
  have hcone : ∀ᵐ η : SpaceTime ∂volume,
      η ∈ farFieldCone → (𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) η = 0 := by
    filter_upwards [h𝓕ψ] with η hη hfar
    rw [hη, hg_far η hfar, mul_zero]
  have hsym : ∀ᵐ η : SpaceTime ∂volume,
      ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) (-η)‖ =
        ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) η‖ := by
    have hneg :=
      (Measure.measurePreserving_neg (volume : Measure SpaceTime)).quasiMeasurePreserving.ae_eq_comp
        h𝓕ψ
    filter_upwards [h𝓕ψ, hneg] with η h1 h2
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2]
    change ‖(α : ℂ) * g_fn (-η)‖ = ‖(α : ℂ) * g_fn η‖
    simp [g_fn, add_comm]
  have hΔ_int : IntegrableOn
      (fun ξ : SpaceTime ↦
        ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 / ((ξ 0) ^ 2 - (ξ 1) ^ 2))
      posNearFieldCone volume := by
    refine IntegrableOn.congr_fun_ae (hint_cone_g.const_mul (α ^ 2)) ?_
    filter_upwards [ae_restrict_of_ae h𝓕ψ] with ξ hξ
    rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow]
    dsimp only [f_int]
    ring
  have hΔ_eq : boostletAdmissibilityConstLp ψ = 1 := by
    rw [boostletAdmissibilityConstLp_def]
    have hcongr : (∫ ξ in posNearFieldCone,
        ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 / ((ξ 0) ^ 2 - (ξ 1) ^ 2)) =
        α ^ 2 * c := by
      calc (∫ ξ in posNearFieldCone,
            ‖(𝓕 ψ : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 / ((ξ 0) ^ 2 - (ξ 1) ^ 2))
          = ∫ ξ in posNearFieldCone, α ^ 2 * f_int ξ := by
              refine setIntegral_congr_ae hpos_meas ?_
              filter_upwards [h𝓕ψ] with ξ hξ _
              rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos, mul_pow]
              dsimp only [f_int]
              ring
        _ = α ^ 2 * ∫ ξ in posNearFieldCone, f_int ξ := integral_const_mul (α ^ 2) _
        _ = α ^ 2 * c := by rw [← coneAdmissibilityConst_def (g : SpaceTime → ℂ)]
    rw [hcongr]
    dsimp only [α]
    rw [inv_pow, Real.sq_sqrt hΔ_pos.le, inv_mul_cancel₀ hΔ_pos.ne']
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hbad : boostletAdmissibilityConstLp ψ = 0 := by
      have hf0 : (𝓕 (0 : Lp ℂ 2 (volume : Measure SpaceTime)) :
          Lp ℂ 2 (volume : Measure SpaceTime)) = 0 :=
        map_zero (Lp.fourierTransformₗᵢ SpaceTime ℂ)
      rw [h0, boostletAdmissibilityConstLp_def, hf0]
      have hbad0 : (∫ ξ in posNearFieldCone,
          ‖(0 : Lp ℂ 2 (volume : Measure SpaceTime)) ξ‖ ^ 2 / ((ξ 0) ^ 2 - (ξ 1) ^ 2)) =
          ∫ _ : SpaceTime in posNearFieldCone, (0 : ℝ) := by
        refine setIntegral_congr_ae hpos_meas ?_
        filter_upwards with ξ _
        simp
      rw [hbad0, integral_zero]
    linarith
  exact ⟨ψ, hψ_ne, hcone, hsym, hΔ_int, hΔ_eq, thm_admissible hcone hsym hΔ_int hΔ_eq⟩

end Papers.arxiv_2403_11362
