module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Apel, Philipp Zilk, "Isogeometric
   analysis of the Laplace eigenvalue problem on circular sectors: Regularity properties, graded
   meshes & variational crimes", arXiv:2402.16589, https://arxiv.org/abs/2402.16589, DOI:
   https://doi.org/10.1016/j.camwa.2024.09.018. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.16589/README.md.
-/

public import PaperLib.Analysis.Sobolev.RealOrder
public import Papers.arxiv_2402_16589.EigenmodeBounds

import PaperLib.Analysis.Sobolev.GagliardoVec
import PaperLib.Analysis.Sobolev.RealOrderCriteria
import PaperLib.Analysis.SpecialFunctions.BesselZero
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Sobolev–Slobodeckij Regularity of Circular-Sector Eigenmodes

Positive Sobolev–Slobodeckij regularity results of Section 2.3 (Lemma 1 and the smooth branch of
Lemma 2) of T. Apel and P. Zilk (`arXiv:2402.16589`). Sharpness (`s ≥ ν_k + 1` in Lemma 2),
Remark 2, the slit-disk counterexample, and Section 2.4 are in `SlitDiskRegularity`.

## Main declarations

* `Papers.«arxiv-2402.16589».memLp_iteratedFDeriv_sectorEigenfunction`,
  `Papers.«arxiv-2402.16589».memHs_sectorEigenfunction_natCast`,
  `Papers.«arxiv-2402.16589».memHs_sectorEigenfunction_of_lt_two_pi`,
  `Papers.«arxiv-2402.16589».memHs_sectorEigenfunction_of_fract_lt_half`: Lemma 1 regularity.
* `Papers.«arxiv-2402.16589».memHs_sectorEigenfunction_of_nat`: smooth branch of Lemma 2.

## Source correspondence

`2024_ApelZilk_CAMWA_preprint.tex`: Section 2.3 Lemma 1
(`\label{lemma: regularity of the eigenfunctions}`, lines 414–424) and Lemma 2 (lines 435–481).

## Formalization notes

At $\omega = 2\pi$, unrestricted Slobodeckij difference quotients integrate across the crack:
`SlitDiskRegularity.lean` proves non-membership for $u_{1/2, 1}$ on $s \in [1/2, 1)$
(`not_memHs_half_slitDisk_eigenmode`, `not_memHs_slitDisk_eigenmode_of_mem_Ico`) as well as
non-membership for $s \ge \nu_k + 1$ whenever $\nu_k \notin \mathbb{N}_0$
(`not_memHs_sectorEigenfunction_of_ge`, `not_memHs_sectorEigenfunction_two_pi_odd_of_ge`), while
this module proves positive membership for integer $j < \nu_k + 1$, all $0 \le s < \nu_k + 1$
when $\omega \in (0, 2\pi)$, and all $0 \le s < \nu_k + 1$ with $s - \lfloor s \rfloor < 1 / 2$
across $\omega \in (0, 2\pi]$.
-/

public section
noncomputable section
open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_16589

section KernelEstimates
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private lemma finrank_e2 : (Module.finrank ℝ E2 : ℝ) = 2 := by
  rw [finrank_euclideanSpace_fin]; norm_num

private lemma coord_abs_le_norm (x : E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sq_abs, Real.norm_eq_abs,
    Fin.sum_univ_two, le_add_iff_nonneg_right, le_add_iff_nonneg_left] <;> positivity

private lemma volume_coord_zero (i : Fin 2) : volume {x : E2 | x i = 0} = 0 := by
  let S : Submodule ℝ E2 := LinearMap.ker (EuclideanSpace.proj i).toLinearMap
  rw [show ({x : E2 | x i = 0} : Set E2) = (S : Set E2) by ext x; simp [S]]
  refine Measure.addHaar_submodule volume S fun htop ↦ ?_
  fin_cases i
  · have hmem : (!₂[1, 0] : E2) ∈ (⊤ : Submodule ℝ E2) := trivial
    rw [← htop] at hmem; simp [S] at hmem
  · have hmem : (!₂[0, 1] : E2) ∈ (⊤ : Submodule ℝ E2) := trivial
    rw [← htop] at hmem; simp [S] at hmem

private def e2MeasurableEquivProd : E2 ≃ᵐ ℝ × ℝ :=
  toComplexEquiv.toHomeomorph.toMeasurableEquiv.trans Complex.measurableEquivRealProd
private lemma e2MeasurableEquivProd_apply (x : E2) : e2MeasurableEquivProd x = (x 0, x 1) := by
  simp [e2MeasurableEquivProd]
private lemma measurePreserving_e2MeasurableEquivProd :
    MeasurePreserving e2MeasurableEquivProd volume volume :=
  Complex.volume_preserving_equiv_real_prod.comp toComplexEquiv.measurePreserving

private lemma setLIntegral_closedBall_zero_rpow_lt_top {α : ℝ} (hα : -2 < α) :
    ∫⁻ x in closedBall (0 : E2) 1, ‖x‖ₑ ^ α ∂volume < ⊤ := by
  have hexp : -(Module.finrank ℝ E2 : ℝ) < α := by rw [finrank_e2]; exact hα
  rw [show (∫⁻ x in closedBall (0 : E2) 1, ‖x‖ₑ ^ α ∂volume) =
      ∫⁻ x in closedBall (0 : E2) 1, ‖(0 : E2) - x‖ₑ ^ α ∂volume from
      lintegral_congr fun x ↦ by simp [zero_sub],
    TauCeti.setLIntegral_closedBall_enorm_sub_rpow (E := E2) (mu := volume) hexp zero_le_one 0]
  exact ENNReal.ofReal_lt_top

private lemma setLIntegral_compl_closedBall_enorm_inv_lt_top {σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ h in (closedBall (0 : E2) 1)ᶜ, (‖h‖ₑ ^ (2 + 2 * σ))⁻¹ ∂volume < ⊤ := by
  have hint : IntegrableOn (fun h : E2 ↦ ‖h‖ ^ (-(2 + 2 * σ))) (closedBall (0 : E2) 1)ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one, finrank_e2]; linarith
  refine (lintegral_congr_ae ?_).trans_lt ((ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun h ↦ Real.rpow_nonneg (norm_nonneg h) _)) ▸ ENNReal.ofReal_lt_top)
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with h hh
  have hh0 : 0 < ‖h‖ := zero_lt_one.trans (by simpa [mem_closedBall_zero_iff] using hh)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hh0,
    ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hh0 _), Real.rpow_neg hh0.le]

private lemma setLIntegral_compl_closedBall_sub_enorm_inv (x : E2) {R σ : ℝ} (hR : 0 < R)
    (hσ : 0 < σ) :
    ∫⁻ y in (closedBall x R)ᶜ, (‖x - y‖ₑ ^ (2 + 2 * σ))⁻¹ ∂volume =
      ENNReal.ofReal (R ^ (-2 * σ)) *
        ∫⁻ h in (closedBall (0 : E2) 1)ᶜ, (‖h‖ₑ ^ (2 + 2 * σ))⁻¹ ∂volume := by
  have htrans : (closedBall x R)ᶜ = (fun z : E2 ↦ x - z) '' (closedBall (0 : E2) R)ᶜ := by
    ext y; simp only [mem_compl_iff, mem_closedBall, mem_image, dist_eq_norm]
    exact ⟨fun hy ↦ ⟨x - y, by simpa [norm_sub_rev] using hy, sub_sub_cancel x y⟩,
      fun ⟨z, hz, hzy⟩ ↦ by subst hzy; simpa [sub_sub_cancel_left, norm_neg] using hz⟩
  rw [htrans, ← ((volume : Measure E2).measurePreserving_sub_left x).setLIntegral_comp_emb
    (Homeomorph.subLeft x).measurableEmbedding]
  simp_rw [sub_sub_cancel]
  let gR : E2 → E2 := fun h ↦ R • h
  have hgRm : Measurable gR := by dsimp [gR]; fun_prop
  have hmap : Measure.map gR (volume : Measure E2) = ENNReal.ofReal (R ^ (-2 : ℝ)) • volume := by
    change Measure.map (R • ·) (volume : Measure E2) = _
    rw [Measure.map_addHaar_smul (μ := (volume : Measure E2)) hR.ne', finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos hR 2)), ← Real.rpow_natCast R 2, ← Real.rpow_neg hR.le]
    norm_num
  have hpull : ∫⁻ z in (closedBall (0 : E2) R)ᶜ, (‖z‖ₑ ^ (2 + 2 * σ))⁻¹ ∂(Measure.map gR volume) =
      ∫⁻ h in (closedBall (0 : E2) 1)ᶜ, (‖gR h‖ₑ ^ (2 + 2 * σ))⁻¹ ∂volume := by
    rw [setLIntegral_map isClosed_closedBall.measurableSet.compl
      (by fun_prop : Measurable fun z : E2 ↦ (‖z‖ₑ ^ (2 + 2 * σ))⁻¹) hgRm,
      show gR ⁻¹' (closedBall (0 : E2) R)ᶜ = (closedBall (0 : E2) 1)ᶜ by
        ext h; simp [gR, norm_smul, Real.norm_of_nonneg hR.le, mul_le_iff_le_one_right hR]]
  rw [hmap, setLIntegral_smul_measure] at hpull
  have hσ_nn : 0 ≤ 2 + 2 * σ := by positivity
  have hpt (h : E2) : (‖gR h‖ₑ ^ (2 + 2 * σ))⁻¹ =
      ENNReal.ofReal (R ^ (-(2 + 2 * σ))) * (‖h‖ₑ ^ (2 + 2 * σ))⁻¹ := by
    change (‖R • h‖ₑ ^ (2 + 2 * σ))⁻¹ = _
    rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hR, ENNReal.mul_rpow_of_nonneg _ _ hσ_nn,
      ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hR)
        ENNReal.ofReal_ne_top).ne')
        (Or.inl (ENNReal.rpow_ne_top_of_nonneg hσ_nn ENNReal.ofReal_ne_top)),
      ENNReal.ofReal_rpow_of_pos hR, ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hR _),
      Real.rpow_neg hR.le]
  calc ∫⁻ z in (closedBall (0 : E2) R)ᶜ, (‖z‖ₑ ^ (2 + 2 * σ))⁻¹ ∂volume
      = ENNReal.ofReal (R ^ (2 : ℝ)) * (ENNReal.ofReal (R ^ (-2 : ℝ)) •
          ∫⁻ z in (closedBall (0 : E2) R)ᶜ, (‖z‖ₑ ^ (2 + 2 * σ))⁻¹ ∂volume) := by
        rw [smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le 2),
          ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (R ^ (-2 * σ)) *
          ∫⁻ h in (closedBall (0 : E2) 1)ᶜ, (‖h‖ₑ ^ (2 + 2 * σ))⁻¹ ∂volume := by
        rw [hpull]; simp_rw [hpt]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le 2), ← Real.rpow_add hR,
          show (2 : ℝ) + -(2 + 2 * σ) = -2 * σ by ring]

private lemma enorm_sq_le_of_norm_rpow_le {F : Type*} [SeminormedAddCommGroup F] {w : F} {x : E2}
    {C β : ℝ} (hx : 0 < ‖x‖) (h : ‖w‖ ≤ C * ‖x‖ ^ β) :
    ‖w‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (C ^ 2) * ‖x‖ₑ ^ (2 * β) := by
  rw [← ofReal_norm w, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two,
    ← ofReal_norm x, ENNReal.ofReal_rpow_of_pos hx, ← ENNReal.ofReal_mul (sq_nonneg C)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_)
  rw [mul_pow, ← Real.rpow_natCast (‖x‖ ^ β) 2, ← Real.rpow_mul hx.le]; ring_nf

private lemma gagliardoVecEnergy_lt_top_of_whitney_lip {F : Type*} [NormedAddCommGroup F]
    {D : Set E2} (hDm : MeasurableSet D) (hD_sub : D ⊆ sectorSlitPlane ∩ ball 0 1)
    {σ β c C₀ C₁ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hβ : -1 + σ < β)
    (hc0 : 0 < c) (hc1 : c < 1 / 2) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) {v : E2 → F}
    (hv0 : ∀ x ∈ D, ‖v x‖ ≤ C₀ * ‖x‖ ^ β)
    (hv1 : ∀ x ∈ D, ∀ y ∈ D, ‖x - y‖ ≤ c * ‖x‖ →
      ‖v x - v y‖ ≤ C₁ * ‖x‖ ^ (β - 1) * ‖x - y‖) :
    MeasureTheory.gagliardoVecEnergy 2 σ D v < ⊤ := by
  let δ : ℝ := c / 2
  have hδ0 : 0 < δ := half_pos hc0
  let Snear : Set (E2 × E2) := {p | p.2 ∈ closedBall p.1 (c * ‖p.1‖)}
  let Sfar : Set (E2 × E2) := {p | p.2 ∈ (closedBall p.1 (δ * ‖p.1‖))ᶜ}
  have hS_near : MeasurableSet Snear :=
    (isClosed_le (continuous_snd.dist continuous_fst)
      (by fun_prop : Continuous fun p : E2 × E2 ↦ c * ‖p.1‖)).measurableSet
  have hS_far : MeasurableSet Sfar := by
    rw [show Sfar = {p : E2 × E2 | δ * ‖p.1‖ < dist p.2 p.1} by ext p; simp [Sfar]]
    exact (isOpen_lt (by fun_prop : Continuous fun p : E2 × E2 ↦ δ * ‖p.1‖)
      (continuous_snd.dist continuous_fst)).measurableSet
  let Mnear : E2 × E2 → ℝ≥0∞ := Snear.indicator fun p ↦
    ENNReal.ofReal (C₁ ^ 2) * ‖p.1‖ₑ ^ (2 * (β - 1)) * ‖p.1 - p.2‖ₑ ^ (-2 * σ)
  let Mfar : E2 × E2 → ℝ≥0∞ := Sfar.indicator fun p ↦
    ENNReal.ofReal (4 * C₀ ^ 2) * ‖p.1‖ₑ ^ (2 * β) * (‖p.1 - p.2‖ₑ ^ (2 + 2 * σ))⁻¹
  have hMnear_m : Measurable Mnear := Measurable.indicator
    ((measurable_const.mul (measurable_fst.eNorm.pow_const _)).mul
      ((measurable_fst.sub measurable_snd).eNorm.pow_const _)) hS_near
  have hMfar_m : Measurable Mfar := Measurable.indicator
    ((measurable_const.mul (measurable_fst.eNorm.pow_const _)).mul
      (((measurable_fst.sub measurable_snd).eNorm.pow_const _).inv)) hS_far
  have hpt (x : E2) (hx : x ∈ D) (y : E2) (hy : y ∈ D) :
      ‖v x - v y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ E2 : ℝ) + 2 * σ) ≤
        Mnear (x, y) + (Mfar (x, y) + Mfar (y, x)) := by
    rw [finrank_e2]
    have hx_pos : 0 < ‖x‖ := norm_pos_of_mem_sectorSlitPlane (hD_sub hx).1
    have hy_pos : 0 < ‖y‖ := norm_pos_of_mem_sectorSlitPlane (hD_sub hy).1
    by_cases hxy_near : y ∈ closedBall x (c * ‖x‖)
    · refine le_trans ?_ (le_self_add (a := Mnear (x, y)))
      dsimp only [Mnear]; rw [indicator_of_mem (show (x, y) ∈ Snear from hxy_near)]
      by_cases hxy0 : x = y
      · subst hxy0; simp [ENNReal.zero_rpow_of_pos zero_lt_two]
      · have hdist_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy0)
        have hlip := hv1 x hx y hy (by simpa [mem_closedBall, dist_eq_norm, norm_sub_rev]
          using hxy_near)
        have hnum : ‖v x - v y‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal (C₁ ^ 2) * ‖x‖ₑ ^ (2 * (β - 1)) * ‖x - y‖ₑ ^ (2 : ℝ) := by
          rw [← ofReal_norm (v x - v y), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
            Real.rpow_two, ← ofReal_norm x, ENNReal.ofReal_rpow_of_pos hx_pos,
            ← ENNReal.ofReal_mul (sq_nonneg C₁), ← ofReal_norm (x - y),
            ENNReal.ofReal_rpow_of_pos hdist_pos, Real.rpow_two,
            ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg C₁) (Real.rpow_nonneg hx_pos.le _))]
          refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans_eq ?_)
          rw [mul_pow, mul_pow, ← Real.rpow_natCast (‖x‖ ^ (β - 1)) 2,
            ← Real.rpow_mul hx_pos.le]; ring_nf
        refine (ENNReal.div_le_div_right hnum _).trans_eq ?_
        rw [mul_div_assoc, div_eq_mul_inv, ← ENNReal.rpow_neg,
          ← ENNReal.rpow_add _ _ (eNorm_ne_zero.mpr (sub_ne_zero.mpr hxy0)) eNorm_lt_top.ne]
        congr 2; ring
    · refine le_trans ?_ le_add_self
      have hy_far : (x, y) ∈ Sfar := fun hy_cb ↦ hxy_near <| by
        change y ∈ closedBall x (δ * ‖x‖) at hy_cb
        rw [mem_closedBall] at hy_cb ⊢
        exact hy_cb.trans (mul_le_mul_of_nonneg_right (by dsimp [δ]; linarith) hx_pos.le)
      have hx_far : (y, x) ∈ Sfar := fun hx_cb ↦ hxy_near <| by
        have hd : ‖x - y‖ ≤ δ * ‖y‖ := by simpa [Sfar, mem_closedBall, dist_eq_norm] using hx_cb
        have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
          have h0 := norm_add_le x (y - x); rwa [add_sub_cancel, norm_sub_rev] at h0
        have hy_le : ‖y‖ ≤ 2 * ‖x‖ := by
          have : δ < 1 / 4 := by dsimp [δ]; linarith
          nlinarith
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact hd.trans (by dsimp [δ]; nlinarith)
      dsimp only [Mfar]; rw [indicator_of_mem hy_far, indicator_of_mem hx_far]
      have hpow : ‖v x - v y‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal 4 * (‖v x‖ₑ ^ (2 : ℝ) + ‖v y‖ₑ ^ (2 : ℝ)) := by
        have htri : ‖v x - v y‖ₑ ≤ 2 * max ‖v x‖ₑ ‖v y‖ₑ :=
          (eNorm_sub_le (a := v x) (b := v y)).trans ((add_le_add (le_max_left _ _)
            (le_max_right _ _)).trans_eq (two_mul _).symm)
        calc ‖v x - v y‖ₑ ^ (2 : ℝ) ≤ (2 * max ‖v x‖ₑ ‖v y‖ₑ) ^ (2 : ℝ) :=
              ENNReal.rpow_le_rpow htri zero_le_two
          _ = ENNReal.ofReal 4 * (max ‖v x‖ₑ ‖v y‖ₑ) ^ (2 : ℝ) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]; norm_num
          _ ≤ ENNReal.ofReal 4 * (‖v x‖ₑ ^ (2 : ℝ) + ‖v y‖ₑ ^ (2 : ℝ)) := by
              gcongr; rcases le_total ‖v x‖ₑ ‖v y‖ₑ with h | h <;>
                [rw [max_eq_right h]; rw [max_eq_left h]] <;> [exact le_add_self; exact le_self_add]
      have hv_sq (z : E2) (hz : z ∈ D) (hz_pos : 0 < ‖z‖) :
          ENNReal.ofReal 4 * ‖v z‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (4 * C₀ ^ 2) * ‖z‖ₑ ^ (2 * β) :=
        (mul_le_mul_of_nonneg_left (enorm_sq_le_of_norm_rpow_le hz_pos (hv0 z hz))
          zero_le).trans_eq (by rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)])
      rw [div_eq_mul_inv, eNorm_sub_rev y x]
      have hsum : ‖v x - v y‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (4 * C₀ ^ 2) * ‖x‖ₑ ^ (2 * β) +
            ENNReal.ofReal (4 * C₀ ^ 2) * ‖y‖ₑ ^ (2 * β) :=
        hpow.trans ((mul_add _ _ _).le.trans (add_le_add (hv_sq x hx hx_pos) (hv_sq y hy hy_pos)))
      exact (mul_le_mul_of_nonneg_right hsum zero_le).trans_eq (add_mul _ _ _)
  have hD_cb : D ⊆ closedBall (0 : E2) 1 := fun x hx ↦ ball_subset_closedBall (hD_sub hx).2
  have hrad_int : ∫⁻ x in closedBall (0 : E2) 1, ‖x‖ₑ ^ (2 * (β - σ)) ∂volume < ⊤ :=
    setLIntegral_closedBall_zero_rpow_lt_top (by linarith)
  have h2σ_pos : 0 < 2 - 2 * σ := by linarith
  have hI_near : ∫⁻ x in D, ∫⁻ y in D, Mnear (x, y) ∂volume ∂volume < ⊤ := by
    let K₁ : ℝ := C₁ ^ 2 * (2 * (volume : Measure E2).real (ball 0 1) *
      (c ^ (2 - 2 * σ) / (2 - 2 * σ)))
    have hK₁_nn : 0 ≤ K₁ := by dsimp [K₁]; positivity
    have hinner_bd (x : E2) (hx : x ∈ D) :
        ∫⁻ y in D, Mnear (x, y) ∂volume ≤ ENNReal.ofReal K₁ * ‖x‖ₑ ^ (2 * (β - σ)) := by
      have hx_pos : 0 < ‖x‖ := norm_pos_of_mem_sectorSlitPlane (hD_sub hx).1
      have hc_ne : ENNReal.ofReal (C₁ ^ 2) * ‖x‖ₑ ^ (2 * (β - 1)) ≠ ⊤ := by
        rw [← ofReal_norm x, ENNReal.ofReal_rpow_of_pos hx_pos,
          ← ENNReal.ofReal_mul (sq_nonneg C₁)]; exact ENNReal.ofReal_ne_top
      have hexp : -(Module.finrank ℝ E2 : ℝ) < -2 * σ := by rw [finrank_e2]; linarith
      have hcb := TauCeti.setLIntegral_closedBall_enorm_sub_rpow (E := E2) (mu := volume) hexp
        (mul_nonneg hc0.le hx_pos.le) x
      rw [finrank_e2, show (2 : ℝ) + -2 * σ = 2 - 2 * σ by ring] at hcb
      refine (setLIntegral_le_lintegral _ _).trans_eq ?_
      have hind_eq : (fun y ↦ Mnear (x, y)) = (closedBall x (c * ‖x‖)).indicator
          (fun y ↦ ENNReal.ofReal (C₁ ^ 2) * ‖x‖ₑ ^ (2 * (β - 1)) * ‖x - y‖ₑ ^ (-2 * σ)) := by
        ext y; dsimp only [Mnear]; by_cases hy : y ∈ closedBall x (c * ‖x‖)
        · rw [indicator_of_mem (show (x, y) ∈ Snear from hy), indicator_of_mem hy]
        · rw [indicator_of_notMem (show (x, y) ∉ Snear from hy), indicator_of_notMem hy]
      rw [hind_eq, lintegral_indicator isClosed_closedBall.measurableSet,
        lintegral_const_mul' _ _ hc_ne, hcb, ← ofReal_norm x, ENNReal.ofReal_rpow_of_pos hx_pos,
        ENNReal.ofReal_rpow_of_pos hx_pos, ← ENNReal.ofReal_mul (sq_nonneg C₁),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK₁_nn,
        Real.mul_rpow hc0.le hx_pos.le]
      congr 1; dsimp [K₁]
      have hadd : ‖x‖ ^ (2 * (β - 1)) * ‖x‖ ^ (2 - 2 * σ) = ‖x‖ ^ (2 * (β - σ)) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      linear_combination C₁ ^ 2 * (2 * (volume : Measure E2).real (ball 0 1) *
        (c ^ (2 - 2 * σ) / (2 - 2 * σ))) * hadd
    refine (setLIntegral_mono_ae' hDm (.of_forall hinner_bd)).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((lintegral_mono_set hD_cb).trans_lt hrad_int)
  have hI_far : ∫⁻ x in D, ∫⁻ y in D, Mfar (x, y) ∂volume ∂volume < ⊤ := by
    set Ifar0 : ℝ≥0∞ := ∫⁻ h in (closedBall (0 : E2) 1)ᶜ, (‖h‖ₑ ^ (2 + 2 * σ))⁻¹ ∂volume
    have hIfar0 : Ifar0 < ⊤ := setLIntegral_compl_closedBall_enorm_inv_lt_top hσ0
    let K₂ : ℝ := 4 * C₀ ^ 2 * δ ^ (-2 * σ)
    have hinner_far (x : E2) (hx : x ∈ D) :
        ∫⁻ y in D, Mfar (x, y) ∂volume ≤ (ENNReal.ofReal K₂ * Ifar0) * ‖x‖ₑ ^ (2 * (β - σ)) := by
      have hx_pos : 0 < ‖x‖ := norm_pos_of_mem_sectorSlitPlane (hD_sub hx).1
      have hc_ne : ENNReal.ofReal (4 * C₀ ^ 2) * ‖x‖ₑ ^ (2 * β) ≠ ⊤ := by
        rw [← ofReal_norm x, ENNReal.ofReal_rpow_of_pos hx_pos]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      refine (setLIntegral_le_lintegral _ _).trans_eq ?_
      have hind_eq : (fun y ↦ Mfar (x, y)) = (closedBall x (δ * ‖x‖))ᶜ.indicator
          (fun y ↦ ENNReal.ofReal (4 * C₀ ^ 2) * ‖x‖ₑ ^ (2 * β) *
            (‖x - y‖ₑ ^ (2 + 2 * σ))⁻¹) := by
        ext y; dsimp only [Mfar]; by_cases hy : y ∈ (closedBall x (δ * ‖x‖))ᶜ
        · rw [indicator_of_mem (show (x, y) ∈ Sfar from hy), indicator_of_mem hy]
        · rw [indicator_of_notMem (show (x, y) ∉ Sfar from hy), indicator_of_notMem hy]
      rw [hind_eq, lintegral_indicator isClosed_closedBall.measurableSet.compl,
        lintegral_const_mul' _ _ hc_ne,
        setLIntegral_compl_closedBall_sub_enorm_inv x (mul_pos hδ0 hx_pos) hσ0,
        ← ofReal_norm x, ENNReal.ofReal_rpow_of_pos hx_pos, ENNReal.ofReal_rpow_of_pos hx_pos,
        Real.mul_rpow hδ0.le hx_pos.le, ENNReal.ofReal_mul (Real.rpow_nonneg hδ0.le _)]
      have hmul_x : ENNReal.ofReal (4 * C₀ ^ 2) * ENNReal.ofReal (‖x‖ ^ (2 * β)) *
          (ENNReal.ofReal (δ ^ (-2 * σ)) * ENNReal.ofReal (‖x‖ ^ (-2 * σ)) * Ifar0) =
          (ENNReal.ofReal (4 * C₀ ^ 2) * ENNReal.ofReal (δ ^ (-2 * σ)) * Ifar0) *
          (ENNReal.ofReal (‖x‖ ^ (2 * β)) * ENNReal.ofReal (‖x‖ ^ (-2 * σ))) := by ring
      rw [hmul_x, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hx_pos.le _), ← Real.rpow_add hx_pos,
        show 2 * β + -2 * σ = 2 * (β - σ) by ring]
    refine (setLIntegral_mono_ae' hDm (.of_forall hinner_far)).trans_lt ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIfar0.ne)]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top hIfar0)
      ((lintegral_mono_set hD_cb).trans_lt hrad_int)
  have hI_far_swap : ∫⁻ x in D, ∫⁻ y in D, Mfar (y, x) ∂volume ∂volume < ⊤ := by
    have hm : AEMeasurable (Function.uncurry fun x y : E2 ↦ Mfar (y, x))
        ((volume.restrict D).prod (volume.restrict D)) :=
      (hMfar_m.comp measurable_swap).aemeasurable
    rw [lintegral_lintegral_swap hm]; exact hI_far
  rw [MeasureTheory.gagliardoVecEnergy_def]
  refine (setLIntegral_mono_ae' hDm (.of_forall fun x hx ↦
    setLIntegral_mono_ae' hDm (.of_forall fun y hy ↦ hpt x hx y hy))).trans_lt ?_
  have h1 (x : E2) : ∫⁻ y in D, (Mnear (x, y) + (Mfar (x, y) + Mfar (y, x))) ∂volume =
      (∫⁻ y in D, Mnear (x, y) ∂volume) +
        ((∫⁻ y in D, Mfar (x, y) ∂volume) + (∫⁻ y in D, Mfar (y, x) ∂volume)) := by
    rw [lintegral_add_left (show Measurable fun y ↦ Mnear (x, y) from
        hMnear_m.comp measurable_prodMk_left),
      lintegral_add_left (show Measurable fun y ↦ Mfar (x, y) from
        hMfar_m.comp measurable_prodMk_left)]
  simp_rw [h1]
  rw [lintegral_add_left (hMnear_m.lintegral_prod_right' (ν := volume.restrict D)),
    lintegral_add_left (hMfar_m.lintegral_prod_right' (ν := volume.restrict D))]
  exact ENNReal.add_lt_top.mpr ⟨hI_near, ENNReal.add_lt_top.mpr ⟨hI_far, hI_far_swap⟩⟩

private lemma setLIntegral_abs_rpow_Ioo_neg_one_one_lt_top {γ : ℝ} (hγ : -1 < γ) :
    ∫⁻ t in Ioo (-1 : ℝ) 0 ∪ Ioo 0 1, ENNReal.ofReal (|t| ^ γ) ∂volume < ⊤ := by
  have hint_pos : IntegrableOn (fun t : ℝ ↦ t ^ γ) (Ioo 0 1) volume := by
    rwa [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  have hpos_lt : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (|t| ^ γ) ∂volume < ⊤ := by
    rw [show (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (|t| ^ γ) ∂volume) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ γ) ∂volume from
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [abs_of_pos ht.1],
      ← ofReal_integral_eq_lintegral_ofReal hint_pos
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.rpow_nonneg ht.1.le _)]
    exact ENNReal.ofReal_lt_top
  have hneg_eq : ∫⁻ t in Ioo (-1 : ℝ) 0, ENNReal.ofReal (|t| ^ γ) ∂volume =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (|t| ^ γ) ∂volume := by
    rw [show Ioo (-1 : ℝ) 0 = Neg.neg '' Ioo (0 : ℝ) 1 by
        ext t; simp only [mem_image, mem_Ioo]
        exact ⟨fun ht ↦ ⟨-t, ⟨by linarith, by linarith⟩, neg_neg t⟩,
          fun ⟨u, hu, hut⟩ ↦ by subst hut; exact ⟨by linarith, by linarith⟩⟩,
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_emb
        (Homeomorph.neg ℝ).measurableEmbedding]
    exact lintegral_congr fun u ↦ by simp [abs_neg]
  exact (lintegral_union_le _ _ _).trans_lt
    (by rw [hneg_eq]; exact ENNReal.add_lt_top.mpr ⟨hpos_lt, hpos_lt⟩)

private lemma setLIntegral_ball_norm_rpow_mul_snd_rpow_lt_top {α σ : ℝ} (hσ1 : σ < 1 / 2)
    (hασ : -2 < α - 2 * σ) :
    ∫⁻ x in ball (0 : E2) 1 ∩ {x : E2 | x 1 ≠ 0},
      ‖x‖ₑ ^ α * ENNReal.ofReal (|x 1| ^ (-2 * σ)) ∂volume < ⊤ := by
  let S : Set E2 := ball (0 : E2) 1 ∩ {x : E2 | x 0 ≠ 0 ∧ x 1 ≠ 0}
  have hSm : MeasurableSet S := isOpen_ball.measurableSet.inter
    ((isClosed_eq (EuclideanSpace.proj 0).continuous continuous_const).measurableSet.compl.inter
      (isClosed_eq (EuclideanSpace.proj 1).continuous continuous_const).measurableSet.compl)
  have hae : (ball (0 : E2) 1 ∩ {x : E2 | x 1 ≠ 0} : Set E2) =ᵐ[volume] S := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (volume_coord_zero 0)
    simp only [S, mem_inter_iff, mem_ofPred_eq] at hx ⊢
    by_contra hx0; exact hx ⟨fun ⟨hb, h1⟩ ↦ ⟨hb, hx0, h1⟩, fun ⟨hb, _, h1⟩ ↦ ⟨hb, h1⟩⟩
  rw [Measure.restrict_congr_set hae]
  have hex_AB : ∃ A B : ℝ, -1 < A ∧ -1 < B ∧
      ∀ x ∈ S, ‖x‖ₑ ^ α * ENNReal.ofReal (|x 1| ^ (-2 * σ)) ≤
        ENNReal.ofReal (|x 0| ^ A) * ENNReal.ofReal (|x 1| ^ B) := by
    by_cases hα_nn : 0 ≤ α
    · refine ⟨0, -2 * σ, by norm_num, by linarith, fun x hx ↦ ?_⟩
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (abs_pos.mpr hx.2.1) (coord_abs_le_norm x 0)
      have hx_lt1 : ‖x‖ < 1 := by simpa [mem_ball_zero_iff] using hx.1
      have h1 : ‖x‖ₑ ^ α ≤ 1 := by
        rw [← ofReal_norm x, ENNReal.ofReal_rpow_of_pos hx_pos, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one hx_pos.le hx_lt1.le hα_nn)
      rw [Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      simpa using mul_le_mul_of_nonneg_right h1 zero_le
    · push Not at hα_nn
      let A : ℝ := (max α (-1) + min 0 (α + 1 - 2 * σ)) / 2; let B : ℝ := α - A
      have hmm : max α (-1) < min 0 (α + 1 - 2 * σ) :=
        max_lt (lt_min hα_nn (by linarith)) (lt_min (by norm_num) (by linarith))
      have hA_gt : -1 < A := by dsimp [A]; linarith [le_max_right α (-1)]
      have hA_lt : A < 0 := by dsimp [A]; linarith [min_le_left (0 : ℝ) (α + 1 - 2 * σ)]
      have hB_lt : B < 0 := by dsimp [B, A]; linarith [le_max_left α (-1)]
      have hBσ_gt : -1 < B - 2 * σ := by
        dsimp [B, A]; linarith [min_le_right (0 : ℝ) (α + 1 - 2 * σ)]
      refine ⟨A, B - 2 * σ, hA_gt, hBσ_gt, fun x hx ↦ ?_⟩
      have hx0_pos : 0 < |x 0| := abs_pos.mpr hx.2.1
      have hx1_pos : 0 < |x 1| := abs_pos.mpr hx.2.2
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hx0_pos (coord_abs_le_norm x 0)
      rw [← ofReal_norm x, ENNReal.ofReal_rpow_of_pos hx_pos,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hx_pos.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hx0_pos.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖x‖ ^ α * |x 1| ^ (-2 * σ)
          = (‖x‖ ^ A * ‖x‖ ^ B) * |x 1| ^ (-2 * σ) := by
            rw [← Real.rpow_add hx_pos]; congr 2; dsimp [B]; ring
        _ ≤ (|x 0| ^ A * |x 1| ^ B) * |x 1| ^ (-2 * σ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (Real.rpow_le_rpow_of_nonpos hx0_pos (coord_abs_le_norm x 0) hA_lt.le)
                (Real.rpow_le_rpow_of_nonpos hx1_pos (coord_abs_le_norm x 1) hB_lt.le)
                (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hx0_pos.le _))
              (Real.rpow_nonneg hx1_pos.le _)
        _ = |x 0| ^ A * |x 1| ^ (B - 2 * σ) := by
            rw [mul_assoc, ← Real.rpow_add hx1_pos]; congr 2; ring
  obtain ⟨A, B, hA, hB, hAB_bd⟩ := hex_AB
  let J : Set ℝ := Ioo (-1 : ℝ) 0 ∪ Ioo 0 1
  have hsub_J : S ⊆ e2MeasurableEquivProd ⁻¹' (J ×ˢ J) := fun x hx ↦ by
    have hx_lt1 : ‖x‖ < 1 := by simpa [mem_ball_zero_iff] using hx.1
    have hcoord (i : Fin 2) (hne : x i ≠ 0) : x i ∈ J := by
      have habs : |x i| < 1 := (coord_abs_le_norm x i).trans_lt hx_lt1
      exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ Or.inl ⟨by linarith [(abs_lt.mp habs).1], hlt⟩)
        fun hgt ↦ Or.inr ⟨hgt, (abs_lt.mp habs).2⟩
    rw [mem_preimage, e2MeasurableEquivProd_apply]; exact ⟨hcoord 0 hx.2.1, hcoord 1 hx.2.2⟩
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (|p.1| ^ A) * ENNReal.ofReal (|p.2| ^ B)
  have hGm : Measurable G := by dsimp [G]; fun_prop
  calc ∫⁻ x in S, ‖x‖ₑ ^ α * ENNReal.ofReal (|x 1| ^ (-2 * σ)) ∂volume
      ≤ ∫⁻ x in e2MeasurableEquivProd ⁻¹' (J ×ˢ J), G (e2MeasurableEquivProd x) ∂volume :=
        (setLIntegral_mono_ae' hSm (.of_forall fun x hx ↦ by
          simpa [G, e2MeasurableEquivProd_apply] using hAB_bd x hx)).trans
          (lintegral_mono_set hsub_J)
    _ = ∫⁻ p in J ×ˢ J, G p ∂volume :=
        measurePreserving_e2MeasurableEquivProd.setLIntegral_comp_preimage_emb
          e2MeasurableEquivProd.measurableEmbedding G (J ×ˢ J)
    _ = (∫⁻ t in J, ENNReal.ofReal (|t| ^ A) ∂volume) *
          (∫⁻ t in J, ENNReal.ofReal (|t| ^ B) ∂volume) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hGm.aemeasurable]
        have h_inner (s : ℝ) : ∫⁻ t in J, G (s, t) ∂volume =
            ENNReal.ofReal (|s| ^ A) * ∫⁻ t in J, ENNReal.ofReal (|t| ^ B) ∂volume := by
          dsimp only [G]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        simp_rw [h_inner]
        exact lintegral_mul_const _ (by fun_prop : Measurable fun s : ℝ ↦ ENNReal.ofReal (|s| ^ A))
    _ < ⊤ := ENNReal.mul_lt_top (setLIntegral_abs_rpow_Ioo_neg_one_one_lt_top hA)
        (setLIntegral_abs_rpow_Ioo_neg_one_one_lt_top hB)
end KernelEstimates
section Lemma1AndSmoothModes

/-- Classical derivative `L^2(Ω)` integrability: for `0 ≤ ω` and `(j : ℝ) < ν_k + 1`, all
Fréchet derivatives `iteratedFDeriv ℝ i (sectorEigenfunction ω k m)` (`i ≤ j`) belong to
`L^2(sectorDomain ω)`. -/
theorem memLp_iteratedFDeriv_sectorEigenfunction {ω : ℝ} (hω : 0 ≤ ω) (k m j : ℕ)
    (hj : (j : ℝ) < sectorOrder ω k + 1) :
    ∀ i ≤ j, MemLp (iteratedFDeriv ℝ i (sectorEigenfunction ω k m)) 2
      (volume.restrict (sectorDomain ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro i hi
  have haesm : AEStronglyMeasurable (iteratedFDeriv ℝ i (sectorEigenfunction ω k m))
      (volume.restrict (sectorDomain ω : Set E2)) :=
    (ContinuousOn.continuousOn_iteratedFDeriv
      (contDiffOn_sectorEigenfunction_sectorDomain hω k m) (sectorDomain ω).isOpen
      (WithTop.coe_le_coe.mpr le_top)).aestronglyMeasurable (sectorDomain ω).isOpen.measurableSet
  obtain ⟨C, _, hbd⟩ := exists_norm_iteratedFDeriv_sectorEigenfunction_sectorDomain_le hω k m i
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top haesm,
    ENNReal.toReal_ofNat]
  have hlt : ∫⁻ x in (sectorDomain ω : Set E2),
      ‖iteratedFDeriv ℝ i (sectorEigenfunction ω k m) x‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
    have hpt (x : E2) (hx : x ∈ sectorDomain ω) :
        ‖iteratedFDeriv ℝ i (sectorEigenfunction ω k m) x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (C ^ 2) * ‖x‖ₑ ^ (2 * (sectorOrder ω k - (i : ℝ))) :=
      enorm_sq_le_of_norm_rpow_le (norm_pos_of_mem_sectorSlitPlane (mem_sectorDomain_iff.mp hx).1)
        (hbd x hx)
    refine (setLIntegral_mono_ae' (sectorDomain ω).isOpen.measurableSet
      (.of_forall hpt)).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((lintegral_mono_set fun x hx ↦
      ball_subset_closedBall (sectorDomainRadius_subset_ball 1 ω
        (by rwa [← sectorDomain_def]))).trans_lt ?_)
    exact setLIntegral_closedBall_zero_rpow_lt_top
      (by have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hi; linarith)
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

/-- **Lemma 1 (integer orders, all `ω ∈ (0, 2π]`)**
(`\label{lemma: regularity of the eigenfunctions}`): for every opening angle `ω ∈ (0, 2π]` and all
`k m j : ℕ`, if `(j : ℝ) < ν_k + 1`, then `sectorEigenfunction ω k m ∈ H^j(Ω)`. -/
theorem memHs_sectorEigenfunction_natCast {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) (k m j : ℕ)
    (hj : (j : ℝ) < sectorOrder ω k + 1) :
    MeasureTheory.MemHs (sectorDomain ω) (j : ℝ) (sectorEigenfunction ω k m) :=
  MeasureTheory.memHs_of_contDiffOn_nat (sectorDomain ω) j
    ((contDiffOn_sectorEigenfunction_sectorDomain hω.1.le k m).of_le
      (WithTop.coe_le_coe.mpr le_top))
    (memLp_iteratedFDeriv_sectorEigenfunction hω.1.le k m j hj)

/-- **Lemma 1 (all real orders `s ∈ [0, ν_k + 1)` for `ω ∈ (0, 2π)`)**
(`\label{lemma: regularity of the eigenfunctions}`): for every non-slit opening angle
`ω ∈ (0, 2π)` and every real order `0 ≤ s < ν_k + 1`, `sectorEigenfunction ω k m ∈ H^s(Ω)`. -/
theorem memHs_sectorEigenfunction_of_lt_two_pi {ω : ℝ} (hω : ω ∈ Ioo 0 (2 * Real.pi)) (k m : ℕ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs_lt : s < sectorOrder ω k + 1) :
    MeasureTheory.MemHs (sectorDomain ω) s (sectorEigenfunction ω k m) := by
  set j : ℕ := ⌊s⌋₊; set σ : ℝ := s - (j : ℝ)
  have hj_lt : (j : ℝ) < sectorOrder ω k + 1 := (Nat.floor_le hs0).trans_lt hs_lt
  by_cases hσ0 : 0 < σ
  · have hσ1 : σ < 1 := by dsimp [σ]; linarith [Nat.lt_floor_add_one s]
    rw [show s = (j : ℝ) + σ by dsimp [σ]; ring]
    refine MeasureTheory.memHs_of_contDiffOn_gagliardo (sectorDomain ω) j hσ0 hσ1
      ((contDiffOn_sectorEigenfunction_sectorDomain hω.1.le k m).of_le
        (WithTop.coe_le_coe.mpr le_top))
      (memLp_iteratedFDeriv_sectorEigenfunction hω.1.le k m j hj_lt) ?_
    obtain ⟨C₀, hC₀, hbd₀⟩ :=
      exists_norm_iteratedFDeriv_sectorEigenfunction_sectorDomain_le hω.1.le k m j
    obtain ⟨C₁, hC₁, hbd₁⟩ :=
      exists_norm_iteratedFDeriv_rotatedSectorEigenfunction_ball_le hω k m (j + 1)
    let c : ℝ := sectorBallRadiusFactor ω / 2
    have hc_mem := sectorBallRadiusFactor_mem_Ioo hω
    have hlip (x : E2) (hx : x ∈ (sectorDomain ω : Set E2))
        (y : E2) (hy : y ∈ (sectorDomain ω : Set E2)) (hd : ‖x - y‖ ≤ c * ‖x‖) :
        ‖iteratedFDeriv ℝ j (sectorEigenfunction ω k m) x -
          iteratedFDeriv ℝ j (sectorEigenfunction ω k m) y‖ ≤
          C₁ * ‖x‖ ^ (sectorOrder ω k - (j : ℝ) - 1) * ‖x - y‖ := by
      have hx_pos : 0 < ‖x‖ := norm_pos_of_mem_sectorSlitPlane (mem_sectorDomain_iff.mp hx).1
      let B : Set E2 := ball x (sectorBallRadiusFactor ω * ‖x‖)
      have hxB : x ∈ B := mem_ball_self (mul_pos hc_mem.1 hx_pos)
      have hyB : y ∈ B := by
        rw [mem_ball, dist_eq_norm, norm_sub_rev]
        exact hd.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hc_mem.1) hx_pos)
      have hcdB := contDiffOn_rotatedSectorEigenfunction_ball hω k m
        (by rwa [← sectorDomain_def] : x ∈ sectorDomainRadius 1 ω)
      have hdiff : ∀ z ∈ B, DifferentiableAt ℝ
          (iteratedFDeriv ℝ j (rotatedSectorEigenfunction ω k m)) z := fun z hz ↦
        (hcdB.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt_iteratedFDeriv
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))
      have hfderiv_le : ∀ z ∈ B,
          ‖fderiv ℝ (iteratedFDeriv ℝ j (rotatedSectorEigenfunction ω k m)) z‖ ≤
            C₁ * ‖x‖ ^ (sectorOrder ω k - (j : ℝ) - 1) := fun z hz ↦ by
        rw [norm_fderiv_iteratedFDeriv]
        simpa [Nat.cast_add, Nat.cast_one, sub_sub] using hbd₁ x hx z hz (j + 1) le_rfl
      have heq_on (z : E2) (hz : z ∈ (sectorDomain ω : Set E2)) :
          iteratedFDeriv ℝ j (rotatedSectorEigenfunction ω k m) z =
            iteratedFDeriv ℝ j (sectorEigenfunction ω k m) z := by
        have hev : rotatedSectorEigenfunction ω k m =ᶠ[𝓝 z] sectorEigenfunction ω k m := by
          filter_upwards [(sectorDomain ω).isOpen.mem_nhds hz] with w hw
            using rotatedSectorEigenfunction_eq_on_sectorDomain hω k m hw
        exact (hev.iteratedFDeriv ℝ j).eq_of_nhds
      rw [← heq_on x hx, ← heq_on y hy]
      exact (convex_ball x _).norm_image_sub_le_of_norm_fderiv_le hdiff hfderiv_le hyB hxB
    exact (gagliardoVecEnergy_lt_top_of_whitney_lip (sectorDomain ω).isOpen.measurableSet
      (fun z hz ↦ ⟨(mem_sectorDomain_iff.mp hz).1,
        sectorDomainRadius_subset_ball 1 ω (by rwa [← sectorDomain_def])⟩)
      hσ0 hσ1 (by linarith : -1 + σ < sectorOrder ω k - (j : ℝ)) (half_pos hc_mem.1)
      (by linarith [hc_mem.2, show c = sectorBallRadiusFactor ω / 2 from rfl])
      hC₀ hC₁ (fun z hz ↦ hbd₀ z hz) hlip).ne
  · rw [show s = (j : ℝ) by linarith [Nat.floor_le hs0, show s - (j : ℝ) ≤ 0 by linarith]]
    exact memHs_sectorEigenfunction_natCast ⟨hω.1, hω.2.le⟩ k m j hj_lt

private lemma gagliardoVecEnergy_halfDisk_lt_top (k m j : ℕ) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (hs_lt : (j : ℝ) + σ < sectorOrder (2 * Real.pi) k + 1) (posSide : Bool) :
    let H : Set E2 := if posSide then {x : E2 | 0 < x 1} else {x : E2 | x 1 < 0}
    MeasureTheory.gagliardoVecEnergy 2 σ ((sectorDomain (2 * Real.pi) : Set E2) ∩ H)
      (iteratedFDeriv ℝ j (sectorEigenfunction (2 * Real.pi) k m)) < ⊤ := by
  intro H
  let u := sectorEigenfunction (2 * Real.pi) k m; let ν := sectorOrder (2 * Real.pi) k
  have hH_open : IsOpen H := by
    dsimp [H]; split_ifs <;> [exact isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous;
      exact isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const]
  have hH_conv : Convex ℝ H := by
    dsimp [H]; split_ifs <;>
      [exact convex_halfSpace_gt (EuclideanSpace.proj 1).toLinearMap.isLinear 0;
       exact convex_halfSpace_lt (EuclideanSpace.proj 1).toLinearMap.isLinear 0]
  have hH_slit : H ⊆ sectorSlitPlane := fun z hz ↦ by
    rw [mem_sectorSlitPlane_iff]; right
    dsimp only [H] at hz; split_ifs at hz <;> [exact ne_of_gt hz; exact ne_of_lt hz]
  let D : Set E2 := (sectorDomain (2 * Real.pi) : Set E2) ∩ H
  have hDm : MeasurableSet D := ((sectorDomain (2 * Real.pi)).isOpen.inter hH_open).measurableSet
  have hD_sub : D ⊆ sectorSlitPlane ∩ ball 0 1 := fun z hz ↦ ⟨(mem_sectorDomain_iff.mp hz.1).1,
    sectorDomainRadius_subset_ball 1 (2 * Real.pi) (by have h0 := hz.1; rwa [← sectorDomain_def])⟩
  obtain ⟨C₀, hC₀, hbd₀⟩ :=
    exists_norm_iteratedFDeriv_sectorEigenfunction_le (ω := 2 * Real.pi) (by positivity) k m j
  obtain ⟨C₁, hC₁, hbd₁⟩ :=
    exists_norm_iteratedFDeriv_sectorEigenfunction_le (ω := 2 * Real.pi) (by positivity) k m (j + 1)
  let Mscale : ℝ := max ((1 / 2 : ℝ) ^ (ν - (j : ℝ) - 1)) ((3 / 2 : ℝ) ^ (ν - (j : ℝ) - 1))
  have hMs_pos : 0 < Mscale := lt_max_of_lt_left (Real.rpow_pos_of_pos (by norm_num) _)
  refine gagliardoVecEnergy_lt_top_of_whitney_lip hDm hD_sub hσ0 hσ1
    (by linarith : -1 + σ < ν - (j : ℝ)) (c := 1 / 3) (by norm_num) (by norm_num) hC₀
    (mul_pos hC₁ hMs_pos)
    (fun x hx ↦ hbd₀ x (hD_sub hx).1 (mem_ball_zero_iff.mp (hD_sub hx).2).le) fun x hx y hy hd ↦ ?_
  have hx_pos : 0 < ‖x‖ := norm_pos_of_mem_sectorSlitPlane (hD_sub hx).1
  let U : Set E2 := H ∩ ball 0 1 ∩ ball x ((1 / 2) * ‖x‖)
  have hU_conv : Convex ℝ U := (hH_conv.inter (convex_ball 0 1)).inter (convex_ball x _)
  have hxU : x ∈ U := ⟨⟨hx.2, (hD_sub hx).2⟩, mem_ball_self (by positivity)⟩
  have hyU : y ∈ U := ⟨⟨hy.2, (hD_sub hy).2⟩, by
    rw [mem_ball, dist_eq_norm, norm_sub_rev]; linarith⟩
  have hdiff : ∀ z ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ j u) z := fun z hz ↦
    ((contDiffOn_sectorEigenfunction_sectorSlitPlane (by positivity) k m).contDiffAt
      (isOpen_sectorSlitPlane.mem_nhds (hH_slit hz.1.1))).differentiableAt_iteratedFDeriv
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))
  have hfderiv_le : ∀ z ∈ U,
      ‖fderiv ℝ (iteratedFDeriv ℝ j u) z‖ ≤ (C₁ * Mscale) * ‖x‖ ^ (ν - (j : ℝ) - 1) := fun z hz ↦ by
    rw [norm_fderiv_iteratedFDeriv]
    have hz_dist : ‖z - x‖ < (1 / 2) * ‖x‖ := by simpa [mem_ball, dist_eq_norm] using hz.2
    have hz_ge : (1 / 2) * ‖x‖ ≤ ‖z‖ := by
      have h0 := norm_add_le z (x - z); rw [add_sub_cancel, norm_sub_rev] at h0; linarith
    have hz_le : ‖z‖ ≤ (3 / 2) * ‖x‖ := by
      have h0 := norm_add_le x (z - x); rw [add_sub_cancel] at h0; linarith
    have hrpow_bd : ‖z‖ ^ (ν - (j : ℝ) - 1) ≤ Mscale * ‖x‖ ^ (ν - (j : ℝ) - 1) := by
      rcases le_or_gt 0 (ν - (j : ℝ) - 1) with hexp | hexp
      · exact (Real.rpow_le_rpow (norm_nonneg z) hz_le hexp).trans ((Real.mul_rpow (by norm_num)
          hx_pos.le).le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg hx_pos.le _)))
      · exact (Real.rpow_le_rpow_of_nonpos (by positivity) hz_ge hexp.le).trans ((Real.mul_rpow
          (by norm_num) hx_pos.le).le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg hx_pos.le _)))
    have h1 : ‖iteratedFDeriv ℝ (j + 1) u z‖ ≤ C₁ * ‖z‖ ^ (ν - (j : ℝ) - 1) := by
      simpa [u, ν, Nat.cast_add, Nat.cast_one, sub_sub] using
        hbd₁ z (hH_slit hz.1.1) (mem_ball_zero_iff.mp hz.1.2).le
    exact h1.trans ((mul_le_mul_of_nonneg_left hrpow_bd hC₁.le).trans_eq (mul_assoc _ _ _).symm)
  exact hU_conv.norm_image_sub_le_of_norm_fderiv_le hdiff hfderiv_le hyU hxU

/-- **Lemma 1 (fractional remainder `< 1 / 2`, all `ω ∈ (0, 2π]`)**
(`\label{lemma: regularity of the eigenfunctions}`): for every opening angle `ω ∈ (0, 2π]`
(including the slit unit disk `ω = 2π`), all `k m : ℕ`, and every real order `s ≥ 0` with
`s < ν_k + 1` and `s - ⌊s⌋₊ < 1 / 2`, `sectorEigenfunction ω k m ∈ H^s(Ω)`. -/
theorem memHs_sectorEigenfunction_of_fract_lt_half {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi))
    (k m : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs_lt : s < sectorOrder ω k + 1)
    (hfr : s - (⌊s⌋₊ : ℝ) < 1 / 2) :
    MeasureTheory.MemHs (sectorDomain ω) s (sectorEigenfunction ω k m) := by
  rcases hω.2.lt_or_eq with hω_lt | rfl
  · exact memHs_sectorEigenfunction_of_lt_two_pi ⟨hω.1, hω_lt⟩ k m hs0 hs_lt
  set j : ℕ := ⌊s⌋₊; set σ : ℝ := s - (j : ℝ)
  have hj_lt : (j : ℝ) < sectorOrder (2 * Real.pi) k + 1 := (Nat.floor_le hs0).trans_lt hs_lt
  by_cases hσ0 : 0 < σ
  · have hσ1 : σ < 1 := by linarith
    rw [show s = (j : ℝ) + σ by dsimp [σ]; ring]
    let Ω : Set E2 := (sectorDomain (2 * Real.pi) : Set E2)
    let v := iteratedFDeriv ℝ j (sectorEigenfunction (2 * Real.pi) k m)
    have hmem_all := memLp_iteratedFDeriv_sectorEigenfunction (ω := 2 * Real.pi) (by positivity)
      k m j hj_lt
    refine MeasureTheory.memHs_of_contDiffOn_gagliardo (sectorDomain (2 * Real.pi)) j hσ0 hσ1
      ((contDiffOn_sectorEigenfunction_sectorDomain (by positivity) k m).of_le
        (WithTop.coe_le_coe.mpr le_top)) hmem_all ?_
    let A : Set E2 := {x : E2 | 0 < x 1}; let B : Set E2 := {x : E2 | x 1 < 0}
    have hcov : ∀ᵐ x ∂volume.restrict Ω, x ∈ A ∨ x ∈ B := by
      rw [ae_restrict_iff' (sectorDomain (2 * Real.pi)).isOpen.measurableSet]
      exact (ae_iff.mpr (by simpa only [Classical.not_not] using volume_coord_zero 1)).mono
        fun x hx _ ↦ (lt_or_gt_of_ne hx).elim Or.inr Or.inl
    have hv_aesm : AEStronglyMeasurable v (volume.restrict Ω) :=
      (hmem_all j le_rfl).aestronglyMeasurable
    have hsplit := MeasureTheory.gagliardoVecEnergy_le_split 2 σ
      (sectorDomain (2 * Real.pi)).isOpen.measurableSet hcov hv_aesm
    have hdiagA := gagliardoVecEnergy_halfDisk_lt_top k m j hσ0 hσ1 (by linarith) true
    have hdiagB := gagliardoVecEnergy_halfDisk_lt_top k m j hσ0 hσ1 (by linarith) false
    obtain ⟨C₀, _, hbd₀⟩ := exists_norm_iteratedFDeriv_sectorEigenfunction_sectorDomain_le
      (ω := 2 * Real.pi) (by positivity) k m j
    set Ifar0 : ℝ≥0∞ := ∫⁻ h in (closedBall (0 : E2) 1)ᶜ, (‖h‖ₑ ^ (2 + 2 * σ))⁻¹ ∂volume
    have hIfar0 : Ifar0 < ⊤ := setLIntegral_compl_closedBall_enorm_inv_lt_top hσ0
    have hhalf_int (P Q : Set E2) (hPm : MeasurableSet P) (hP_sub : P ⊆ Ω ∩ {x : E2 | x 1 ≠ 0})
        (hopp : ∀ x ∈ P, ∀ y ∈ Q, |x 1| / 2 < ‖x - y‖) :
        ∫⁻ x in P, ‖v x‖ₑ ^ (2 : ℝ) *
          (∫⁻ y in Q, (‖x - y‖ₑ ^ ((Module.finrank ℝ E2 : ℝ) + 2 * σ))⁻¹ ∂volume) ∂volume < ⊤ := by
      rw [finrank_e2]; let K : ℝ := C₀ ^ 2 * (2 : ℝ) ^ (2 * σ)
      have hinner (x : E2) (hx : x ∈ P) :
          ‖v x‖ₑ ^ (2 : ℝ) * (∫⁻ y in Q, (‖x - y‖ₑ ^ (2 + 2 * σ))⁻¹ ∂volume) ≤
            (ENNReal.ofReal K * Ifar0) * (‖x‖ₑ ^ (2 * (sectorOrder (2 * Real.pi) k - (j : ℝ))) *
              ENNReal.ofReal (|x 1| ^ (-2 * σ))) := by
        have hx_pos : 0 < ‖x‖ :=
          norm_pos_of_mem_sectorSlitPlane (mem_sectorDomain_iff.mp (hP_sub hx).1).1
        have hQ_sub : Q ⊆ (closedBall x (|x 1| / 2))ᶜ := fun y hy hy_cb ↦ by
          linarith [hopp x hx y hy, show ‖x - y‖ ≤ |x 1| / 2 by
            simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hy_cb]
        have hQ_int : ∫⁻ y in Q, (‖x - y‖ₑ ^ (2 + 2 * σ))⁻¹ ∂volume ≤
            ENNReal.ofReal ((2 : ℝ) ^ (2 * σ)) * ENNReal.ofReal (|x 1| ^ (-2 * σ)) * Ifar0 := by
          refine (lintegral_mono_set hQ_sub).trans_eq ?_
          rw [setLIntegral_compl_closedBall_sub_enorm_inv x (half_pos (abs_pos.mpr (hP_sub hx).2))
            hσ0]; congr 1
          rw [div_eq_mul_inv, Real.mul_rpow (abs_nonneg _) (by norm_num),
            ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), mul_comm,
            show ((2 : ℝ)⁻¹) ^ (-2 * σ) = (2 : ℝ) ^ (2 * σ) by
              rw [Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; ring_nf]
        refine (mul_le_mul (enorm_sq_le_of_norm_rpow_le hx_pos (hbd₀ x (hP_sub hx).1)) hQ_int
          zero_le zero_le).trans_eq ?_
        rw [show ENNReal.ofReal K = ENNReal.ofReal (C₀ ^ 2) * ENNReal.ofReal ((2 : ℝ) ^ (2 * σ))
          from ENNReal.ofReal_mul (sq_nonneg C₀)]; ring
      have hP_ball : P ⊆ ball (0 : E2) 1 ∩ {x : E2 | x 1 ≠ 0} := fun x hx ↦
        ⟨sectorDomainRadius_subset_ball 1 (2 * Real.pi)
          (by have h0 := (hP_sub hx).1; rwa [← sectorDomain_def]), (hP_sub hx).2⟩
      refine (setLIntegral_mono_ae' hPm (.of_forall hinner)).trans_lt ?_
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIfar0.ne)]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIfar0)
        ((lintegral_mono_set hP_ball).trans_lt (setLIntegral_ball_norm_rpow_mul_snd_rpow_lt_top hfr
          (by linarith : -2 < 2 * (sectorOrder (2 * Real.pi) k - (j : ℝ)) - 2 * σ)))
    have hAm : MeasurableSet (Ω ∩ A) := ((sectorDomain (2 * Real.pi)).isOpen.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)).measurableSet
    have hBm : MeasurableSet (Ω ∩ B) := ((sectorDomain (2 * Real.pi)).isOpen.inter
      (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const)).measurableSet
    have hopp (z w : E2) (hz : z 1 * w 1 < 0) : |z 1| / 2 < ‖z - w‖ := by
      refine (lt_of_lt_of_le ?_ (coord_abs_le_norm (z - w) 1)); rw [PiLp.sub_apply]
      rcases lt_or_gt_of_ne (mul_ne_zero_iff.mp hz.ne).1 with hlt | hgt
      · have hw : 0 < w 1 := by nlinarith
        rw [abs_of_neg hlt, abs_of_neg (by linarith)]; linarith
      · have hw : w 1 < 0 := by nlinarith
        rw [abs_of_pos hgt, abs_of_pos (by linarith)]; linarith
    have hI_AB := hhalf_int (Ω ∩ A) (Ω ∩ B) hAm (fun x hx ↦ ⟨hx.1, ne_of_gt hx.2⟩)
      fun x hx y hy ↦ hopp x y (mul_neg_of_pos_of_neg hx.2 hy.2)
    have hI_BA := hhalf_int (Ω ∩ B) (Ω ∩ A) hBm (fun y hy ↦ ⟨hy.1, ne_of_lt hy.2⟩)
      fun y hy x hx ↦ hopp y x (mul_neg_of_neg_of_pos hy.2 hx.2)
    have hcross (P Q : Set E2) (hP : P ⊆ Ω) (hQ : Q ⊆ Ω)
        (h1 : ∫⁻ x in P, ‖v x‖ₑ ^ (2 : ℝ) *
          (∫⁻ y in Q, (‖x - y‖ₑ ^ ((Module.finrank ℝ E2 : ℝ) + 2 * σ))⁻¹ ∂volume) ∂volume < ⊤)
        (h2 : ∫⁻ y in Q, ‖v y‖ₑ ^ (2 : ℝ) *
          (∫⁻ x in P, (‖y - x‖ₑ ^ ((Module.finrank ℝ E2 : ℝ) + 2 * σ))⁻¹ ∂volume) ∂volume < ⊤) :
        MeasureTheory.gagliardoVecCrossEnergy 2 σ P Q v < ⊤ :=
      (MeasureTheory.gagliardoVecCrossEnergy_le_of_norm one_le_two σ
        (hv_aesm.mono_measure (Measure.restrict_mono hP le_rfl))
        (hv_aesm.mono_measure (Measure.restrict_mono hQ le_rfl))).trans_lt <|
        ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨h1, h2⟩)
    exact (hsplit.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hdiagA, hdiagB⟩,
        hcross _ _ inter_subset_left inter_subset_left hI_AB hI_BA⟩,
        hcross _ _ inter_subset_left inter_subset_left hI_BA hI_AB⟩)).ne
  · rw [show s = (j : ℝ) by linarith [Nat.floor_le hs0, show s - (j : ℝ) ≤ 0 by linarith]]
    exact memHs_sectorEigenfunction_natCast ⟨hω.1, le_rfl⟩ k m j hj_lt

/-- **Lemma 2 (smoothness when `ν_k ∈ ℕ₀`)** (`\label{lemma: smooth eigenfunctions}`): whenever
`sectorOrder ω k = (n : ℝ)` for some `n : ℕ`, `sectorEigenfunction ω k m ∈ H^s(Ω)` for every
`s ≥ 0`. -/
theorem memHs_sectorEigenfunction_of_nat (ω : ℝ) (k m : ℕ) {n : ℕ}
    (hn : sectorOrder ω k = (n : ℝ)) {s : ℝ} (hs : 0 ≤ s) :
    MeasureTheory.MemHs (sectorDomain ω) s (sectorEigenfunction ω k m) := by
  rw [funext (sectorEigenfunction_eq_unitDiskBesselCosMode hn m)]
  exact MeasureTheory.memHs_of_contDiff_of_isBounded (sectorDomain ω) (isBounded_sectorDomain ω)
    (Real.contDiff_unitDiskBesselCosMode n (sectorEigenfreq ω k m)) hs
end Lemma1AndSmoothModes
end Papers.arxiv_2402_16589
end
