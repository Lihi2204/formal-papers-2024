module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Papers.arxiv_2406_09886.ArcsineLaw
public import Papers.arxiv_2406_09886.SphericalCoordinates
public import Papers.arxiv_2406_09886.SphericalUniform
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.Distributions.UniformSphere
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Spherical Fractional Brownian Motion Kernel and Constructions

Formalization of the covariance kernel and existence constructions for spherical fractional
Brownian motion (`arXiv:2406.09886` §1.2, referencing Lévy 1965 and Istas 2005 for
`0 < H ≤ 1/2`):

* `Papers.«arxiv-2406.09886».sphericalFBMKernel`: covariance kernel
  `K(s, t) = (1 / 2) * (d(O, s)^{2H} + d(O, t)^{2H} - d(s, t)^{2H})` on `S^{d-1}`.
* `Papers.«arxiv-2406.09886».isCovarianceKernel_sphericalFBMKernel_half`: `H = 1/2`
  covariance kernel for all `d ≥ 2` via the `L²` hemisphere indicator embedding
  (`uniformSphereMeasure_symmDiff_hemispheres`).
* `Papers.«arxiv-2406.09886».isCovarianceKernel_sphericalFBMKernel`: `0 < H ≤ 1/2` covariance kernel
  for all `d ≥ 2` via Schoenberg subordination (`TauCeti.posSemidef_cexp_neg_mul_sq_norm` and
  `integrableOn_and_integral_one_sub_exp_mul_rpow`).
* `Papers.«arxiv-2406.09886».exists_jointlyMeasurable_modification_of_L2` and
  `Papers.«arxiv-2406.09886».exists_jointlyMeasurable_sphericalFBM`: jointly measurable Gaussian
  realization of spherical fBM for all `d ≥ 2`, `0 < H ≤ 1/2`.
* `Papers.«arxiv-2406.09886».circleWienerProcess`: explicit pathwise-continuous `d = 2, H = 1/2`
  spherical Brownian motion constructed from `brownianMod gluedWienerProcess stdWienerInfinitePi`.

## Source correspondence

* `occupation_time.tex`: Section 1.2 (`sec:sfBM`), eq.
  (`eq:sfbm_increment`), lines 320–340; Section 2.1, lines 569–581.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set Finset Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace Matrix Topology ComplexOrder

namespace Papers.arxiv_2406_09886

local notation:max "Euc " d:arg => EuclideanSpace ℝ (Fin d)
local notation:max "Sph " d:arg => sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-! ### 1. Spherical fBM kernel -/

section KernelBasics

/-- Covariance kernel of spherical fractional Brownian motion with Hurst index `H` anchored at
origin `O ∈ S^{d-1}`: `K(s, t) = (1 / 2) * (d(O, s)^{2H} + d(O, t)^{2H} - d(s, t)^{2H})`. -/
noncomputable def sphericalFBMKernel (d : ℕ) (H : ℝ)
    (O s t : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  (1 / 2 : ℝ) *
    (sphereDist O s ^ (2 * H) + sphereDist O t ^ (2 * H) - sphereDist s t ^ (2 * H))

/-- Definitional expansion of `sphericalFBMKernel`. -/
theorem sphericalFBMKernel_def (d : ℕ) (H : ℝ) (O s t : Sph d) :
    sphericalFBMKernel d H O s t =
      (1 / 2 : ℝ) *
        (sphereDist O s ^ (2 * H) + sphereDist O t ^ (2 * H) - sphereDist s t ^ (2 * H)) := rfl

/-- Symmetry of `sphericalFBMKernel`. -/
theorem sphericalFBMKernel_symm (d : ℕ) (H : ℝ) (O s t : Sph d) :
    sphericalFBMKernel d H O s t = sphericalFBMKernel d H O t s := by
  simp only [sphericalFBMKernel_def, sphereDist_symm s t, add_comm]

/-- Left evaluation at the anchor `O` vanishes when `0 < H`. -/
@[simp]
theorem sphericalFBMKernel_zero_left (d : ℕ) {H : ℝ} (hH : 0 < H) (O t : Sph d) :
    sphericalFBMKernel d H O O t = 0 := by
  simp [sphericalFBMKernel_def, sphereDist_self,
    Real.zero_rpow (by linarith : 2 * H ≠ 0), sphereDist_symm O t]

/-- Right evaluation at the anchor `O` vanishes when `0 < H`. -/
@[simp]
theorem sphericalFBMKernel_zero_right (d : ℕ) {H : ℝ} (hH : 0 < H) (O s : Sph d) :
    sphericalFBMKernel d H O s O = 0 := by
  rw [sphericalFBMKernel_symm, sphericalFBMKernel_zero_left d hH]

/-- Diagonal value `K(s, s) = d(O, s)^{2H}` when `0 < H`. -/
theorem sphericalFBMKernel_diag (d : ℕ) {H : ℝ} (hH : 0 < H) (O s : Sph d) :
    sphericalFBMKernel d H O s s = sphereDist O s ^ (2 * H) := by
  simp only [sphericalFBMKernel_def, sphereDist_self,
    Real.zero_rpow (by linarith : 2 * H ≠ 0), sub_zero]
  ring

/-- Variogram identity `K(s, s) + K(t, t) - 2 * K(s, t) = d(s, t)^{2H}` when `0 < H`. -/
theorem sphericalFBMKernel_variogram (d : ℕ) {H : ℝ} (hH : 0 < H) (O s t : Sph d) :
    sphericalFBMKernel d H O s s + sphericalFBMKernel d H O t t -
        2 * sphericalFBMKernel d H O s t =
      sphereDist s t ^ (2 * H) := by
  rw [sphericalFBMKernel_diag d hH, sphericalFBMKernel_diag d hH, sphericalFBMKernel_def]
  ring

end KernelBasics

/-! ### 2. `H = 1/2` covariance kernel via hemisphere `L²` embedding -/

section HemisphereEmbedding

private lemma exists_rot_pair {d : ℕ} (hd : 2 ≤ d) (s t : Sph d) :
    ∃ R : Euc d ≃ₗᵢ[ℝ] Euc d,
      R (EuclideanSpace.single ⟨d - 1, by omega⟩ 1) = (s : Euc d) ∧
      R (Real.cos (sphereDist s t) • EuclideanSpace.single ⟨d - 1, by omega⟩ 1 +
          Real.sin (sphereDist s t) • EuclideanSpace.single ⟨d - 2, by omega⟩ 1) =
        (t : Euc d) := by
  set θ := sphereDist s t
  have hcos : Real.cos θ = ⟪(s : Euc d), (t : Euc d)⟫_ℝ := cos_sphereDist s t
  have hs_norm : ‖(s : Euc d)‖ = 1 := norm_eq_of_mem_sphere s
  have ht_norm : ‖(t : Euc d)‖ = 1 := norm_eq_of_mem_sphere t
  have hdiff_sq : ‖(t : Euc d) - Real.cos θ • (s : Euc d)‖ ^ 2 = Real.sin θ ^ 2 := by
    rw [norm_sub_sq_real, ht_norm, real_inner_smul_right,
      real_inner_comm (s : Euc d) (t : Euc d), ← hcos, norm_smul, hs_norm, mul_one,
      Real.norm_eq_abs, sq_abs]
    linear_combination -Real.sin_sq_add_cos_sq θ
  have hex_orth : ∃ v₁ : Euc d, ‖v₁‖ = 1 ∧ ⟪(s : Euc d), v₁⟫_ℝ = 0 ∧
      (t : Euc d) = Real.cos θ • (s : Euc d) + Real.sin θ • v₁ := by
    by_cases hsin : Real.sin θ = 0
    · rw [hsin, zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hdiff_sq
      have hfin : Module.finrank ℝ (ℝ ∙ (s : Euc d)) = 1 :=
        finrank_span_singleton (ne_zero_of_mem_sphere one_ne_zero s)
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (s : Euc d))
      rw [finrank_euclideanSpace_fin] at hsum
      have hpos : 0 < Module.finrank ℝ (ℝ ∙ (s : Euc d))ᗮ := by omega
      have : Nontrivial (ℝ ∙ (s : Euc d))ᗮ := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨w, hw0⟩ := exists_ne (0 : (ℝ ∙ (s : Euc d))ᗮ)
      have hw_norm : (w : Euc d) ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
      have horth : ⟪(s : Euc d), (w : Euc d)⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self (s : Euc d)) w.2
      refine ⟨‖(w : Euc d)‖⁻¹ • (w : Euc d), ?_, ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_norm)]
      · rw [real_inner_smul_right, horth, mul_zero]
      · simp [hsin, hdiff_sq]
    · have hsin_pos : 0 < Real.sin θ :=
        lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi (sphereDist_nonneg s t)
          (sphereDist_le_pi s t)) (Ne.symm hsin)
      let v₁ : Euc d := (Real.sin θ)⁻¹ • ((t : Euc d) - Real.cos θ • (s : Euc d))
      refine ⟨v₁, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le),
          ← Real.sqrt_sq (norm_nonneg ((t : Euc d) - Real.cos θ • (s : Euc d))), hdiff_sq,
          Real.sqrt_sq hsin_pos.le, inv_mul_cancel₀ hsin]
      · simp only [v₁, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
          hs_norm, one_pow, mul_one, ← hcos, sub_self, mul_zero]
      · dsimp only [v₁]
        rw [smul_smul, mul_inv_cancel₀ hsin, one_smul, add_sub_cancel]
  obtain ⟨v₁, hv₁_norm, hv₁_orth, ht_eq⟩ := hex_orth
  let i₀ : Fin d := ⟨d - 1, by omega⟩
  let i₁ : Fin d := ⟨d - 2, by omega⟩
  have hi_ne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  let S : Set (Fin d) := {i₀, i₁}
  let v : Fin d → Euc d := fun i ↦ if i = i₀ then (s : Euc d) else if i = i₁ then v₁ else 0
  have hv_orth : Orthonormal ℝ (S.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro a b
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp [v, hs_norm]
    · simp only [v, ↓reduceIte, hi_ne, hi_ne.symm]; exact hv₁_orth
    · simp only [v, ↓reduceIte, hi_ne.symm]
      rw [real_inner_comm]; exact hv₁_orth
    · simp [v, hi_ne.symm, hv₁_norm]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (Euc d) = Fintype.card (Fin d)) hv_orth
  refine ⟨b.repr.symm, ?_, ?_⟩
  · rw [OrthonormalBasis.repr_symm_single, hb i₀ (by simp [S])]
    simp [v]
  · rw [map_add, map_smul, map_smul, OrthonormalBasis.repr_symm_single,
      OrthonormalBasis.repr_symm_single, hb i₀ (by simp [S]), hb i₁ (by simp [S])]
    simp only [v, ↓reduceIte, hi_ne.symm]
    exact ht_eq.symm

private lemma ae_prod_sin_sphericalPhi_pos (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ (u : Sph d) ∂uniformSphereMeasure (Euc d),
      0 < ∏ j : Fin (d - 2), Real.sin (sphericalPhi d hd (u : Euc d) j) := by
  let e : Euc d := EuclideanSpace.single ⟨d - 1, by omega⟩ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hlaw := TauCeti.Probability.map_inner_uniformSphereMeasure (E := Euc d) (by simp [hd]) e
  have hbeta0 : (betaMeasure (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)) {1 / 2} = 0 := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
      withDensity_apply _ (measurableSet_singleton _), Measure.restrict_singleton,
      measure_singleton, zero_smul, lintegral_zero_measure]
  have hzero : (uniformSphereMeasure (Euc d))
      ((fun u : Sph d ↦ ⟪e, (u : Euc d)⟫_ℝ) ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton 0), hlaw]
    simp only [finrank_euclideanSpace_fin, he_norm, one_mul]
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
    have hpre : (fun x : ℝ ↦ -1 + 2 * x) ⁻¹' {0} = {1 / 2} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rwa [hpre]
  have hae : ∀ᵐ (u : Sph d) ∂uniformSphereMeasure (Euc d),
      (u : Euc d) ⟨d - 1, by omega⟩ ≠ 0 := by
    rw [ae_iff]
    convert hzero using 2
    ext (u : Sph d)
    simp [e, EuclideanSpace.inner_single_left]
  filter_upwards [hae] with (u : Sph d) hu
  have hlt := (last_two_eq_sin_cos_sphericalTheta d hd (u : Euc d)).2
  rw [norm_eq_of_mem_sphere u, one_mul] at hlt
  have hne : (∏ j : Fin (d - 2), Real.sin (sphericalPhi d hd (u : Euc d) j)) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hlt; exact hu hlt
  have hnn : 0 ≤ ∏ j : Fin (d - 2), Real.sin (sphericalPhi d hd (u : Euc d) j) :=
    Finset.prod_nonneg fun j _ ↦
      Real.sin_nonneg_of_nonneg_of_le_pi (sphericalPhi_mem_Icc d hd u j).1
        (sphericalPhi_mem_Icc d hd u j).2
  exact lt_of_le_of_ne hnn hne.symm

private lemma cos_pos_iff_of_mem_Ioo {β : ℝ} (hlo : -Real.pi < β) (hhi : β < 2 * Real.pi)
    (hm : β ≠ -(Real.pi / 2)) (hp1 : β ≠ Real.pi / 2) (hp3 : β ≠ 3 * Real.pi / 2) :
    0 < Real.cos β ↔ (-(Real.pi / 2) < β ∧ β < Real.pi / 2) ∨ 3 * Real.pi / 2 < β := by
  rcases lt_or_gt_of_ne hm with h1 | h1
  · have hneg : Real.cos β < 0 := by
      have hc : 0 < Real.cos (β + Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      rw [Real.cos_add_pi] at hc; linarith
    constructor
    · intro h; exact absurd h hneg.not_gt
    · rintro (⟨h, _⟩ | h) <;> linarith
  · rcases lt_or_gt_of_ne hp1 with h2 | h2
    · exact iff_of_true (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩) (Or.inl ⟨h1, h2⟩)
    · rcases lt_or_gt_of_ne hp3 with h3 | h3
      · have hneg : Real.cos β < 0 := by
          have hc : 0 < Real.cos (β - Real.pi) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
          rw [Real.cos_sub_pi] at hc; linarith
        constructor
        · intro h; exact absurd h hneg.not_gt
        · rintro (⟨_, h⟩ | h) <;> linarith
      · have hpos : 0 < Real.cos β := by
          have hc : 0 < Real.cos (β - 2 * Real.pi) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
          rwa [Real.cos_sub_two_pi] at hc
        exact iff_of_true hpos (Or.inr h3)

private lemma uniformMeasure_symmDiff_cos_pos {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    (uniformMeasure 0 (2 * Real.pi)).real
        (symmDiff {α : ℝ | 0 < Real.cos α} {α : ℝ | 0 < Real.cos (α - θ)}) =
      θ / Real.pi := by
  let S₀ : Set ℝ := {α : ℝ | 0 < Real.cos α}
  let S₁ : Set ℝ := {α : ℝ | 0 < Real.cos (α - θ)}
  let F : Set ℝ :=
    {0, Real.pi / 2, 3 * Real.pi / 2, 2 * Real.pi,
      θ - Real.pi / 2, θ + Real.pi / 2, θ + 3 * Real.pi / 2}
  let T₁ : Set ℝ := Set.Ioo (Real.pi / 2) (Real.pi / 2 + θ)
  let T₂ : Set ℝ := Set.Ioo (3 * Real.pi / 2) (min (2 * Real.pi) (3 * Real.pi / 2 + θ))
  let T₃ : Set ℝ := if θ ≤ Real.pi / 2 then ∅ else Set.Ioo 0 (θ - Real.pi / 2)
  let T : Set ℝ := T₁ ∪ T₂ ∪ T₃
  have hF_fin : F.Finite := by
    repeat apply Set.Finite.insert
    exact Set.finite_singleton _
  have hT₃_meas : MeasurableSet T₃ := by
    dsimp [T₃]; split_ifs
    · exact MeasurableSet.empty
    · exact isOpen_Ioo.measurableSet
  have hae : ((symmDiff S₀ S₁) ∩ Set.Ioc 0 (2 * Real.pi) : Set ℝ) =ᵐ[volume] T := by
    have hF_ae : ∀ᵐ α ∂volume, α ∉ F := by
      rw [ae_iff]
      simp only [not_not]
      exact hF_fin.measure_zero volume
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    filter_upwards [hF_ae] with α hαF
    have hF_not :
        α ≠ 0 ∧ α ≠ Real.pi / 2 ∧ α ≠ 3 * Real.pi / 2 ∧ α ≠ 2 * Real.pi ∧
          α ≠ θ - Real.pi / 2 ∧ α ≠ θ + Real.pi / 2 ∧ α ≠ θ + 3 * Real.pi / 2 := by
      simpa only [F, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hαF
    have hne_p1 : α ≠ Real.pi / 2 := hF_not.2.1
    have hne_p3 : α ≠ 3 * Real.pi / 2 := hF_not.2.2.1
    have hne_2p : α ≠ 2 * Real.pi := hF_not.2.2.2.1
    have hne_m : α - θ ≠ -(Real.pi / 2) := fun h ↦ hF_not.2.2.2.2.1 (by linarith)
    have hne_q1 : α - θ ≠ Real.pi / 2 := fun h ↦ hF_not.2.2.2.2.2.1 (by linarith)
    have hne_q3 : α - θ ≠ 3 * Real.pi / 2 := fun h ↦ hF_not.2.2.2.2.2.2 (by linarith)
    constructor
    · rintro ⟨hmem, hα_lo, hα_hi⟩
      have hα_lt : α < 2 * Real.pi := lt_of_le_of_ne hα_hi hne_2p
      have h0 : 0 < Real.cos α ↔
          (-(Real.pi / 2) < α ∧ α < Real.pi / 2) ∨ 3 * Real.pi / 2 < α :=
        cos_pos_iff_of_mem_Ioo (by linarith) hα_lt (by linarith) hne_p1 hne_p3
      have h1 : 0 < Real.cos (α - θ) ↔
          (-(Real.pi / 2) < α - θ ∧ α - θ < Real.pi / 2) ∨ 3 * Real.pi / 2 < α - θ :=
        cos_pos_iff_of_mem_Ioo (by linarith) (by linarith) hne_m hne_q1 hne_q3
      simp only [Set.mem_symmDiff, S₀, S₁, Set.mem_ofPred_eq, h0, h1] at hmem
      rcases le_or_gt θ (Real.pi / 2) with hθ_half | hθ_half
      · have hT_eq : T = T₁ ∪ T₂ := by simp [T, T₃, hθ_half]
        rw [hT_eq, Set.mem_union]
        simp only [T₁, T₂, Set.mem_Ioo, lt_min_iff]
        rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rcases ha with ⟨h1, h2⟩ | h1
          · exfalso; exact hb (Or.inl ⟨by linarith, by linarith⟩)
          · have hnot : ¬ (α - θ < Real.pi / 2) := fun hlt ↦
              hb (Or.inl ⟨by linarith, hlt⟩)
            have hle3 : α - θ ≤ 3 * Real.pi / 2 := not_lt.mp fun hgt ↦ hb (Or.inr hgt)
            right; exact ⟨h1, ⟨hα_lt, lt_of_le_of_ne (by linarith)
              (fun h ↦ hne_q3 (by linarith))⟩⟩
        · rcases ha with ⟨h1, h2⟩ | h1
          · have hge1 : Real.pi / 2 ≤ α := not_lt.mp fun hlt ↦
              hb (Or.inl ⟨by linarith, hlt⟩)
            left; exact ⟨lt_of_le_of_ne hge1 hne_p1.symm, by linarith⟩
          · exfalso; exact hb (Or.inr (by linarith))
      · have hT_eq : T = (T₁ ∪ T₂) ∪ Set.Ioo 0 (θ - Real.pi / 2) := by
          simp [T, T₃, hθ_half.not_ge]
        rw [hT_eq, Set.mem_union, Set.mem_union]
        simp only [T₁, T₂, Set.mem_Ioo, lt_min_iff]
        rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rcases ha with ⟨h1, h2⟩ | h1
          · have hle_m : α - θ ≤ -(Real.pi / 2) := not_lt.mp fun hgt ↦
              hb (Or.inl ⟨hgt, by linarith⟩)
            right; exact ⟨hα_lo, lt_of_le_of_ne (by linarith)
              (fun h ↦ hne_m (by linarith))⟩
          · have hge_q1 : Real.pi / 2 ≤ α - θ := not_lt.mp fun hlt ↦
              hb (Or.inl ⟨by linarith, hlt⟩)
            have hle_q3 : α - θ ≤ 3 * Real.pi / 2 := not_lt.mp fun hgt ↦ hb (Or.inr hgt)
            left; right; exact ⟨h1, ⟨hα_lt, lt_of_le_of_ne (by linarith)
              (fun h ↦ hne_q3 (by linarith))⟩⟩
        · rcases ha with ⟨h1, h2⟩ | h1
          · have hge1 : Real.pi / 2 ≤ α := not_lt.mp fun hlt ↦
              hb (Or.inl ⟨by linarith, hlt⟩)
            have hle3 : α ≤ 3 * Real.pi / 2 := not_lt.mp fun hgt ↦ hb (Or.inr hgt)
            left; left; exact ⟨lt_of_le_of_ne hge1 hne_p1.symm, by linarith⟩
          · exfalso; exact hb (Or.inr (by linarith))
    · intro hαT
      have hα_Ioo : α ∈ Set.Ioo 0 (2 * Real.pi) := by
        simp only [T, T₁, T₂, T₃, Set.mem_union, Set.mem_Ioo] at hαT
        rcases hαT with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h3
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, lt_of_lt_of_le h2 (min_le_left _ _)⟩
        · split_ifs at h3 with hθ_le
          · exact False.elim h3
          · exact ⟨h3.1, by linarith [h3.2]⟩
      refine ⟨?_, hα_Ioo.1, hα_Ioo.2.le⟩
      have h0 : 0 < Real.cos α ↔
          (-(Real.pi / 2) < α ∧ α < Real.pi / 2) ∨ 3 * Real.pi / 2 < α :=
        cos_pos_iff_of_mem_Ioo (by linarith [hα_Ioo.1]) hα_Ioo.2 (by linarith [hα_Ioo.1])
          hne_p1 hne_p3
      have h1 : 0 < Real.cos (α - θ) ↔
          (-(Real.pi / 2) < α - θ ∧ α - θ < Real.pi / 2) ∨ 3 * Real.pi / 2 < α - θ :=
        cos_pos_iff_of_mem_Ioo (by linarith [hα_Ioo.1]) (by linarith [hα_Ioo.2]) hne_m hne_q1
          hne_q3
      simp only [Set.mem_symmDiff, S₀, S₁, Set.mem_ofPred_eq, h0, h1]
      rcases le_or_gt θ (Real.pi / 2) with hθ_half | hθ_half
      · have hT_eq : T = T₁ ∪ T₂ := by simp [T, T₃, hθ_half]
        rw [hT_eq, Set.mem_union] at hαT
        simp only [T₁, T₂, Set.mem_Ioo, lt_min_iff] at hαT
        rcases hαT with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · right; refine ⟨Or.inl ⟨by linarith, by linarith⟩, ?_⟩
          rintro (⟨_, _⟩ | _) <;> linarith
        · left; refine ⟨Or.inr h1', ?_⟩
          rintro (⟨_, _⟩ | _) <;> linarith
      · have hT_eq : T = (T₁ ∪ T₂) ∪ Set.Ioo 0 (θ - Real.pi / 2) := by
          simp [T, T₃, hθ_half.not_ge]
        rw [hT_eq, Set.mem_union, Set.mem_union] at hαT
        simp only [T₁, T₂, Set.mem_Ioo, lt_min_iff] at hαT
        rcases hαT with (⟨h1', h2'⟩ | ⟨h1', h2'⟩) | ⟨h1', h2'⟩
        · right; refine ⟨Or.inl ⟨by linarith, by linarith⟩, ?_⟩
          rintro (⟨_, _⟩ | _) <;> linarith
        · left; refine ⟨Or.inr h1', ?_⟩
          rintro (⟨_, _⟩ | _) <;> linarith
        · left; refine ⟨Or.inl ⟨by linarith, by linarith⟩, ?_⟩
          rintro (⟨_, _⟩ | _) <;> linarith
  have hS₁_open : IsOpen S₁ :=
    isOpen_lt continuous_const (Real.continuous_cos.comp (continuous_id.sub continuous_const))
  have hS_meas : MeasurableSet (symmDiff S₀ S₁) :=
    (isOpen_lt continuous_const Real.continuous_cos).measurableSet.symmDiff hS₁_open.measurableSet
  have hdisj12 : Disjoint T₁ T₂ := Set.disjoint_left.mpr fun α h1 h2 ↦ by
    have := h1.2; have := h2.1; linarith
  have hdisj123 : Disjoint (T₁ ∪ T₂) T₃ := Set.disjoint_left.mpr fun α h12 h3 ↦ by
    dsimp only [T₃] at h3
    split_ifs at h3
    · exact h3
    · rcases h12 with h1 | h2
      · linarith [h1.1, h3.2]
      · linarith [h2.1, h3.2]
  have hvol : volume T = ENNReal.ofReal (2 * θ) := by
    rw [show T = (T₁ ∪ T₂) ∪ T₃ from rfl, measure_union hdisj123 hT₃_meas,
      measure_union hdisj12 isOpen_Ioo.measurableSet, Real.volume_Ioo, Real.volume_Ioo]
    have hm1 : ENNReal.ofReal (Real.pi / 2 + θ - Real.pi / 2) = ENNReal.ofReal θ := by
      congr 1; ring
    have hm2 : ENNReal.ofReal (min (2 * Real.pi) (3 * Real.pi / 2 + θ) - 3 * Real.pi / 2) =
        ENNReal.ofReal (min (Real.pi / 2) θ) := by
      congr 1; rcases le_or_gt θ (Real.pi / 2) with h | h
      · rw [min_eq_right (by linarith), min_eq_right h]; ring
      · rw [min_eq_left (by linarith), min_eq_left h.le]; ring
    rw [hm1, hm2]
    rcases le_or_gt θ (Real.pi / 2) with hθ_half | hθ_half
    · simp only [T₃, hθ_half, ↓reduceIte, measure_empty, add_zero, min_eq_right hθ_half]
      rw [← ENNReal.ofReal_add hθ0 hθ0, two_mul]
    · simp only [T₃, hθ_half.not_ge, ↓reduceIte, Real.volume_Ioo, min_eq_left hθ_half.le]
      rw [← ENNReal.ofReal_add hθ0 (by positivity : (0 : ℝ) ≤ Real.pi / 2),
        ← ENNReal.ofReal_add (by positivity) (by linarith)]
      congr 1; ring
  rw [Measure.real, uniformMeasure_eq_smul, sub_zero, _root_.smul_apply, smul_eq_mul,
    Measure.restrict_apply hS_meas, measure_congr hae, hvol,
    ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
    ENNReal.toReal_ofReal (by positivity)]
  field_simp [Real.pi_pos.ne']

/-- For `2 ≤ d`, the uniform sphere measure of the symmetric difference of two open hemispheres
`{u | 0 < ⟪s, u⟫}` and `{u | 0 < ⟪t, u⟫}` equals `sphereDist s t / π`. -/
theorem uniformSphereMeasure_symmDiff_hemispheres {d : ℕ} (hd : 2 ≤ d) (s t : Sph d) :
    (uniformSphereMeasure (Euc d)).real
        (symmDiff {u : Sph d | 0 < ⟪(s : Euc d), (u : Euc d)⟫_ℝ}
          {u : Sph d | 0 < ⟪(t : Euc d), (u : Euc d)⟫_ℝ}) =
      sphereDist s t / Real.pi := by
  have : Nontrivial (Euc d) := Module.nontrivial_of_finrank_pos (by
    rw [finrank_euclideanSpace_fin]; omega)
  set θ := sphereDist s t
  obtain ⟨R, hRs, hRt⟩ := exists_rot_pair hd s t
  let g : Sph d → Sph d := Subtype.map R fun x hx ↦ by simpa using hx
  have hg_meas : Measurable g := R.continuous.measurable.subtype_map _
  have hmap := LinearIsometryEquiv.map_uniformSphereMeasure (E := Euc d) R
  let Hs : Set (Sph d) := {u : Sph d | 0 < ⟪(s : Euc d), (u : Euc d)⟫_ℝ}
  let Ht : Set (Sph d) := {u : Sph d | 0 < ⟪(t : Euc d), (u : Euc d)⟫_ℝ}
  have hHs_meas : MeasurableSet Hs :=
    (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
  have hHt_meas : MeasurableSet Ht :=
    (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
  have hpre_eq : (uniformSphereMeasure (Euc d)).real (symmDiff Hs Ht) =
      (uniformSphereMeasure (Euc d)).real (g ⁻¹' symmDiff Hs Ht) := by
    rw [Measure.real, Measure.real, ← Measure.map_apply hg_meas (hHs_meas.symmDiff hHt_meas), hmap]
  have hinner_s (u : Sph d) : ⟪(s : Euc d), (g u : Euc d)⟫_ℝ = (u : Euc d) ⟨d - 1, by omega⟩ := by
    rw [← hRs, Subtype.map_coe, LinearIsometryEquiv.inner_map_map]
    simp [EuclideanSpace.inner_single_left]
  have hinner_t (u : Sph d) :
      ⟪(t : Euc d), (g u : Euc d)⟫_ℝ =
        Real.cos θ * (u : Euc d) ⟨d - 1, by omega⟩ +
          Real.sin θ * (u : Euc d) ⟨d - 2, by omega⟩ := by
    rw [← hRt, Subtype.map_coe, LinearIsometryEquiv.inner_map_map, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
    simp [EuclideanSpace.inner_single_left, θ]
  have hae_set : g ⁻¹' symmDiff Hs Ht =ᵐ[uniformSphereMeasure (Euc d)]
      (fun u : Sph d ↦ sphericalTheta d hd (u : Euc d)) ⁻¹'
        symmDiff {α : ℝ | 0 < Real.cos α} {α : ℝ | 0 < Real.cos (α - θ)} := by
    filter_upwards [ae_prod_sin_sphericalPhi_pos d hd] with (u : Sph d) hu_pos
    obtain ⟨hu1, hu2⟩ := last_two_eq_sin_cos_sphericalTheta d hd (u : Euc d)
    rw [norm_eq_of_mem_sphere u, one_mul] at hu1 hu2
    have hgs : 0 < ⟪(s : Euc d), (g u : Euc d)⟫_ℝ ↔
        0 < Real.cos (sphericalTheta d hd (u : Euc d)) := by
      rw [hinner_s u, hu2]; exact mul_pos_iff_of_pos_right hu_pos
    have hgt : 0 < ⟪(t : Euc d), (g u : Euc d)⟫_ℝ ↔
        0 < Real.cos (sphericalTheta d hd (u : Euc d) - θ) := by
      rw [hinner_t u, hu1, hu2,
        show Real.cos θ * (Real.cos (sphericalTheta d hd (u : Euc d)) *
              ∏ j : Fin (d - 2), Real.sin (sphericalPhi d hd (u : Euc d) j)) +
            Real.sin θ * (Real.sin (sphericalTheta d hd (u : Euc d)) *
              ∏ j : Fin (d - 2), Real.sin (sphericalPhi d hd (u : Euc d) j)) =
          Real.cos (sphericalTheta d hd (u : Euc d) - θ) *
            ∏ j : Fin (d - 2), Real.sin (sphericalPhi d hd (u : Euc d) j) by
          rw [Real.cos_sub]; ring]
      exact mul_pos_iff_of_pos_right hu_pos
    simp only [Set.mem_preimage, Set.mem_symmDiff, Hs, Ht, Set.mem_ofPred_eq, hgs, hgt]
  have hcos_open : IsOpen {α : ℝ | 0 < Real.cos (α - θ)} :=
    isOpen_lt continuous_const (Real.continuous_cos.comp (continuous_id.sub continuous_const))
  have hcos_meas : MeasurableSet
      (symmDiff {α : ℝ | 0 < Real.cos α} {α : ℝ | 0 < Real.cos (α - θ)}) :=
    (isOpen_lt continuous_const Real.continuous_cos).measurableSet.symmDiff hcos_open.measurableSet
  have hlaw_θ : Measure.map (fun u : Sph d ↦ sphericalTheta d hd (u : Euc d))
      (uniformSphereMeasure (Euc d)) = uniformMeasure 0 (2 * Real.pi) :=
    (hasLaw_sphericalTheta_uniformSphere d hd ⟨measurable_id.aemeasurable, Measure.map_id⟩).map_eq
  have hmeas_θ : Measurable (fun u : Sph d ↦ sphericalTheta d hd (u : Euc d)) :=
    (measurable_sphericalTheta d hd).comp measurable_subtype_coe
  rw [hpre_eq, measureReal_congr hae_set, Measure.real,
    ← Measure.map_apply hmeas_θ hcos_meas, hlaw_θ]
  exact uniformMeasure_symmDiff_cos_pos (sphereDist_nonneg s t)
    (sphereDist_le_pi s t)

/-- `L²(uniformSphereMeasure)` hemisphere indicator embedding `Φ(s) = √π (1_{H_s} - 1_{H_O})`
realizing `sphericalFBMKernel d (1/2) O` as a Hilbert-space inner product. -/
noncomputable def hemisphereEmbedding (d : ℕ) (O s : Sph d) :
    Lp ℝ 2 (uniformSphereMeasure (Euc d)) :=
  Real.sqrt Real.pi •
    (indicatorConstLp 2 (s := {u : Sph d | 0 < ⟪(s : Euc d), (u : Euc d)⟫_ℝ})
        (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
        (measure_ne_top (uniformSphereMeasure (Euc d)) _) (1 : ℝ) -
      indicatorConstLp 2 (s := {u : Sph d | 0 < ⟪(O : Euc d), (u : Euc d)⟫_ℝ})
        (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
        (measure_ne_top (uniformSphereMeasure (Euc d)) _) (1 : ℝ))

/-- Squared `L²` distance between `hemisphereEmbedding` images equals `sphereDist`. -/
theorem norm_sq_sub_hemisphereEmbedding {d : ℕ} (hd : 2 ≤ d) (O s t : Sph d) :
    ‖hemisphereEmbedding d O s - hemisphereEmbedding d O t‖ ^ 2 = sphereDist s t := by
  let μ := uniformSphereMeasure (Euc d)
  let H : Sph d → Set (Sph d) := fun x ↦ {u | 0 < ⟪(x : Euc d), (u : Euc d)⟫_ℝ}
  have hHm (x : Sph d) : MeasurableSet (H x) :=
    (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet
  let ind (x : Sph d) : Lp ℝ 2 μ := indicatorConstLp 2 (hHm x) (measure_ne_top μ _) (1 : ℝ)
  have hsub : hemisphereEmbedding d O s - hemisphereEmbedding d O t =
      Real.sqrt Real.pi • (ind s - ind t) := by
    dsimp only [hemisphereEmbedding, ind, μ, H]
    rw [← smul_sub, sub_sub_sub_cancel_right]
  have hind_norm : ‖ind s - ind t‖ ^ 2 = μ.real (symmDiff (H s) (H t)) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hHm s) (hHm s),
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hHm t) (hHm t),
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hHm s) (hHm t),
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hHm t) (hHm s),
      Set.inter_self, Set.inter_self, Set.inter_comm (H t) (H s)]
    have hms : μ.real (H s) = μ.real (H s \ H t) + μ.real (H s ∩ H t) := by
      rw [← measureReal_union disjoint_sdiff_inter ((hHm s).inter (hHm t)),
        Set.sdiff_union_inter]
    have hmt : μ.real (H t) = μ.real (H t \ H s) + μ.real (H s ∩ H t) := by
      rw [Set.inter_comm (H s) (H t),
        ← measureReal_union disjoint_sdiff_inter ((hHm t).inter (hHm s)), Set.sdiff_union_inter]
    have hsd : μ.real (symmDiff (H s) (H t)) = μ.real (H s \ H t) + μ.real (H t \ H s) :=
      measureReal_union disjoint_sdiff_sdiff ((hHm t).diff (hHm s))
    linarith
  rw [hsub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt Real.pi_pos.le, hind_norm, uniformSphereMeasure_symmDiff_hemispheres hd s t,
    mul_div_cancel₀ _ Real.pi_pos.ne']

/-- Inner product of `hemisphereEmbedding` equals `sphericalFBMKernel d (1/2) O`. -/
theorem inner_hemisphereEmbedding {d : ℕ} (hd : 2 ≤ d) (O s t : Sph d) :
    ⟪hemisphereEmbedding d O s, hemisphereEmbedding d O t⟫_ℝ =
      sphericalFBMKernel d (1 / 2) O s t := by
  have hO : hemisphereEmbedding d O O = 0 := by
    dsimp only [hemisphereEmbedding]
    rw [sub_self, smul_zero]
  have h1 : ‖hemisphereEmbedding d O s‖ ^ 2 = sphereDist O s := by
    simpa [hO, sub_zero, norm_sub_rev] using norm_sq_sub_hemisphereEmbedding hd O O s
  have h2 : ‖hemisphereEmbedding d O t‖ ^ 2 = sphereDist O t := by
    simpa [hO, sub_zero, norm_sub_rev] using norm_sq_sub_hemisphereEmbedding hd O O t
  have hpol : ⟪hemisphereEmbedding d O s, hemisphereEmbedding d O t⟫_ℝ =
      (1 / 2 : ℝ) * (‖hemisphereEmbedding d O s‖ ^ 2 + ‖hemisphereEmbedding d O t‖ ^ 2 -
        ‖hemisphereEmbedding d O s - hemisphereEmbedding d O t‖ ^ 2) := by
    rw [norm_sub_sq_real]; ring
  rw [hpol, h1, h2, norm_sq_sub_hemisphereEmbedding hd O s t, sphericalFBMKernel_def]
  norm_num

/-- **Lévy's theorem (1965)**: for every `d ≥ 2` and anchor `O ∈ S^{d-1}`,
`sphericalFBMKernel d (1 / 2) O` is a positive-semidefinite covariance kernel. -/
theorem isCovarianceKernel_sphericalFBMKernel_half (d : ℕ) (hd : 2 ≤ d) (O : Sph d) :
    IsCovarianceKernel (sphericalFBMKernel d (1 / 2) O) := by
  have heq : sphericalFBMKernel d (1 / 2) O =
      fun s t ↦ ⟪hemisphereEmbedding d O s, hemisphereEmbedding d O t⟫_ℝ := by
    ext s t; exact (inner_hemisphereEmbedding hd O s t).symm
  rw [heq]
  exact isCovarianceKernel_inner (hemisphereEmbedding d O)

end HemisphereEmbedding

/-! ### 3. Schoenberg subordination (`0 < H ≤ 1/2`, `d ≥ 2`) -/

section SchoenbergSubordination

/-- For `d ≥ 2` and `l ≥ 0`, `exp (-l * d(s, t))` is positive semidefinite on `S^{d-1}` via
Schoenberg's negative-type criterion applied to `hemisphereEmbedding`. -/
theorem posSemidef_exp_neg_mul_sphereDist {d : ℕ} (hd : 2 ≤ d) (O : Sph d)
    {l : ℝ} (hl : 0 ≤ l) (I : Finset (Sph d)) :
    (Matrix.of fun i j : I ↦ Real.exp (-l * sphereDist i.1 j.1)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by simp [sphereDist_symm]) fun v ↦ ?_
  have hsub : (Matrix.of fun i j : I ↦ Complex.exp
      (-(l * ‖hemisphereEmbedding d O i.1 - hemisphereEmbedding d O j.1‖ ^ 2 : ℝ))).PosSemidef :=
    (TauCeti.posSemidef_cexp_neg_mul_sq_norm
      (V := Lp ℝ 2 (uniformSphereMeasure (Euc d))) hl).submatrix
      (fun i : I ↦ hemisphereEmbedding d O i.1)
  have hpsd := hsub.dotProduct_mulVec_nonneg (fun i : I ↦ (v i : ℂ))
  have hre : 0 ≤ (star (fun i : I ↦ (v i : ℂ)) ⬝ᵥ
      ((Matrix.of fun i j : I ↦
          Complex.exp
            (-(l * ‖hemisphereEmbedding d O i.1 - hemisphereEmbedding d O j.1‖ ^ 2 : ℝ))) *ᵥ
        (fun i : I ↦ (v i : ℂ)))).re :=
    (Complex.nonneg_iff.mp hpsd).1
  have hsum : (star (fun i : I ↦ (v i : ℂ)) ⬝ᵥ
      ((Matrix.of fun i j : I ↦
          Complex.exp
            (-(l * ‖hemisphereEmbedding d O i.1 - hemisphereEmbedding d O j.1‖ ^ 2 : ℝ))) *ᵥ
        (fun i : I ↦ (v i : ℂ)))).re =
      star v ⬝ᵥ ((Matrix.of fun i j : I ↦ Real.exp (-l * sphereDist i.1 j.1)) *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, star_trivial, Complex.re_sum, Finset.mul_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_sq_sub_hemisphereEmbedding hd O i.1 j.1, neg_mul]
    rw [show (-((l * sphereDist i.1 j.1 : ℝ) : ℂ)) =
        ((-(l * sphereDist i.1 j.1) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  exact hsum ▸ hre

/-- **Schoenberg integral identity**: for `α ∈ (0, 1)` and `x ≥ 0`,
`(1 - exp (-l * x)) * l ^ (-1 - α)` is integrable on `(0, ∞)` with integral
`(Gamma (1 - α) / α) * x ^ α`. -/
theorem integrableOn_and_integral_one_sub_exp_mul_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun l : ℝ ↦ (1 - Real.exp (-l * x)) * l ^ (-1 - α)) (Set.Ioi 0) ∧
      ∫ l in Set.Ioi (0 : ℝ), (1 - Real.exp (-l * x)) * l ^ (-1 - α) =
        (Real.Gamma (1 - α) / α) * x ^ α := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow hα0.ne']
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let μ₂ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) x)
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (p.1 ^ (-α) * Real.exp (-p.1 * p.2))
  have hF : Measurable F := by fun_prop
  have hton := MeasureTheory.lintegral_prod_symm' (μ := μ₁) (ν := μ₂) F hF
  have hlhs : (∫⁻ p : ℝ × ℝ, F p ∂μ₁.prod μ₂) =
      ∫⁻ l in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-l * x)) * l ^ (-1 - α)) := by
    rw [MeasureTheory.lintegral_prod F hF.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun l (hl : 0 < l) ↦ ?_
    have hcont : Continuous (fun u : ℝ ↦ l ^ (-α) * Real.exp (-l * u)) := by fun_prop
    have hint : IntegrableOn (fun u : ℝ ↦ l ^ (-α) * Real.exp (-l * u)) (Set.Ioo 0 x) :=
      hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hnn : 0 ≤ᵐ[μ₂] fun u : ℝ ↦ l ^ (-α) * Real.exp (-l * u) :=
      Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg hl.le _) (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx_pos.le, intervalIntegral.integral_const_mul]
    have hderiv (u : ℝ) : HasDerivAt (fun t : ℝ ↦ -l⁻¹ * Real.exp (-l * t))
        (Real.exp (-l * u)) u := by
      have hd := ((hasDerivAt_id u).const_mul (-l)).exp.const_mul (-l⁻¹)
      refine hd.congr_deriv ?_
      dsimp only [id_eq]
      rw [show -l * u = -l * u from rfl]
      field_simp [hl.ne']
    have hint_exp : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-l * u)) volume 0 x :=
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-l * u)).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u) hint_exp]
    have hpow : l ^ (-α) * l⁻¹ = l ^ (-1 - α) := by
      rw [← Real.rpow_neg_one l, ← Real.rpow_add hl]; ring_nf
    congr 1
    calc l ^ (-α) * (-l⁻¹ * Real.exp (-l * x) - -l⁻¹ * Real.exp (-l * 0))
        = (1 - Real.exp (-l * x)) * (l ^ (-α) * l⁻¹) := by simp; ring
      _ = (1 - Real.exp (-l * x)) * l ^ (-1 - α) := by rw [hpow]
  have hrhs : (∫⁻ u, ∫⁻ l, F (l, u) ∂μ₁ ∂μ₂) =
      ENNReal.ofReal ((Real.Gamma (1 - α) / α) * x ^ α) := by
    have hinner : Set.EqOn (fun u : ℝ ↦ ∫⁻ l, F (l, u) ∂μ₁)
        (fun u : ℝ ↦ ENNReal.ofReal (Real.Gamma (1 - α) * u ^ (α - 1))) (Set.Ioo 0 x) := by
      intro u hu
      have hu_pos : 0 < u := hu.1
      have hconv : IntegrableOn (fun l : ℝ ↦ Real.exp (-l) * l ^ ((1 - α) - 1)) (Set.Ioi 0) :=
        Real.GammaIntegral_convergent (by linarith)
      have hcomp : IntegrableOn (fun l : ℝ ↦ Real.exp (-(u * l)) * (u * l) ^ ((1 - α) - 1))
          (Set.Ioi 0) :=
        (integrableOn_Ioi_comp_mul_left_iff
          (fun l : ℝ ↦ Real.exp (-l) * l ^ ((1 - α) - 1)) 0 hu_pos).mpr
          (by simpa [mul_zero] using hconv)
      have hint_u : IntegrableOn (fun l : ℝ ↦ l ^ (-α) * Real.exp (-l * u)) (Set.Ioi 0) := by
        refine IntegrableOn.congr_fun (hcomp.const_mul (u ^ α))
          (fun l (hl : 0 < l) ↦ ?_) measurableSet_Ioi
        change u ^ α * (Real.exp (-(u * l)) * (u * l) ^ (1 - α - 1)) =
          l ^ (-α) * Real.exp (-l * u)
        rw [Real.mul_rpow hu_pos.le hl.le, show (1 - α) - 1 = -α by ring,
          show -(u * l) = -l * u by ring, mul_left_comm (u ^ α) (Real.exp (-l * u)),
          ← mul_assoc (u ^ α), ← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero, one_mul,
          mul_comm]
      have hnn : 0 ≤ᵐ[μ₁] fun l : ℝ ↦ l ^ (-α) * Real.exp (-l * u) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
        exact mul_nonneg (Real.rpow_nonneg hl.le _) (Real.exp_pos _).le
      have hval := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - α) (r := u)
        (by linarith) hu_pos
      have hval' : ∫ l in Set.Ioi (0 : ℝ), l ^ (-α) * Real.exp (-l * u) =
          Real.Gamma (1 - α) * u ^ (α - 1) := by
        have heq : (fun l : ℝ ↦ l ^ (-α) * Real.exp (-l * u)) =
            fun l : ℝ ↦ l ^ ((1 - α) - 1) * Real.exp (-(u * l)) := by
          ext l
          rw [show (1 - α) - 1 = -α by ring, show -(u * l) = -l * u by ring]
        rw [heq, hval]
        rw [one_div, Real.inv_rpow hu_pos.le, ← Real.rpow_neg hu_pos.le]
        ring_nf
      change ∫⁻ l in Set.Ioi (0 : ℝ), ENNReal.ofReal (l ^ (-α) * Real.exp (-l * u)) = _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u hnn, hval']
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
    have hgamma_nn : 0 ≤ Real.Gamma (1 - α) := Real.Gamma_nonneg_of_nonneg (by linarith)
    simp_rw [ENNReal.ofReal_mul hgamma_nn]
    rw [lintegral_const_mul _ (by fun_prop),
      TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hx_pos.le,
      ← ENNReal.ofReal_mul hgamma_nn]
    congr 1; ring_nf
  have hfin : (∫⁻ l in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-l * x)) * l ^ (-1 - α))) =
      ENNReal.ofReal ((Real.Gamma (1 - α) / α) * x ^ α) := hlhs.symm.trans (hton.trans hrhs)
  have hnn_l : 0 ≤ᵐ[μ₁] fun l : ℝ ↦ (1 - Real.exp (-l * x)) * l ^ (-1 - α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l (hl : 0 < l)
    have hexp : Real.exp (-l * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hl.le, hx_pos.le])
    exact mul_nonneg (sub_nonneg.mpr hexp) (Real.rpow_nonneg hl.le _)
  have hint_main : IntegrableOn (fun l : ℝ ↦ (1 - Real.exp (-l * x)) * l ^ (-1 - α)) (Set.Ioi 0) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnn_l).mp
      (hfin ▸ ENNReal.ofReal_lt_top.ne)
  refine ⟨hint_main, ?_⟩
  have heq_real := congrArg ENNReal.toReal hfin
  have hint_nn : 0 ≤ ∫ l in Set.Ioi (0 : ℝ), (1 - Real.exp (-l * x)) * l ^ (-1 - α) :=
    setIntegral_nonneg measurableSet_Ioi fun l hl ↦ by
      have hexp : Real.exp (-l * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hl.le, hx_pos.le])
      exact mul_nonneg (sub_nonneg.mpr hexp) (Real.rpow_nonneg hl.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_main hnn_l, ENNReal.toReal_ofReal hint_nn,
    ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (Real.Gamma_nonneg_of_nonneg (by linarith))
      hα0.le) (Real.rpow_nonneg hx_pos.le _))] at heq_real
  exact heq_real

/-- **Main Schoenberg subordination theorem (Istas 2005 / Lévy 1965)**: for ALL `d ≥ 2`,
`0 < H ≤ 1 / 2`, and `O ∈ S^{d-1}`, `sphericalFBMKernel d H O` is a covariance kernel. -/
theorem isCovarianceKernel_sphericalFBMKernel (d : ℕ) (H : ℝ) (hd : 2 ≤ d)
    (hH0 : 0 < H) (hH : H ≤ 1 / 2) (O : Sph d) :
    IsCovarianceKernel (sphericalFBMKernel d H O) := by
  rcases eq_or_lt_of_le hH with rfl | hH_lt
  · exact isCovarianceKernel_sphericalFBMKernel_half d hd O
  let α : ℝ := 2 * H
  have hα0 : 0 < α := by linarith
  have hα1 : α < 1 := by linarith
  let c : ℝ := Real.Gamma (1 - α) / α
  have hc_pos : 0 < c := div_pos (Real.Gamma_pos_of_pos (by linarith)) hα0
  intro I
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by simp [sphericalFBMKernel_symm]) fun v ↦ ?_
  classical
  let J : Finset (Sph d) := insert O I
  let a : Sph d → ℝ := fun x ↦ if h : x ∈ I then v ⟨x, h⟩ else 0
  let b : Sph d → ℝ := fun x ↦ if x = O then ∑ i : I, v i else 0
  let w : Sph d → ℝ := fun x ↦ a x - b x
  have ha_sum : ∑ x ∈ J, a x = ∑ i : I, v i := by
    have hsub : (∑ x ∈ J, a x) = ∑ x ∈ I, a x := by
      refine (Finset.sum_subset (Finset.subset_insert O I) fun x _ hxI ↦ ?_).symm
      simp [a, hxI]
    rw [hsub, ← Finset.sum_attach I fun x ↦ a x]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [a, i.2]
  have hw_sum : ∑ x ∈ J, w x = 0 := by
    simp only [w, Finset.sum_sub_distrib, ha_sum]
    rw [show (∑ x ∈ J, b x) = ∑ i : I, v i by
      simp only [b, Finset.sum_ite_eq', Finset.mem_insert_self, ↓reduceIte, J]]
    exact sub_self _
  have hquad_eq :
      star v ⬝ᵥ ((Matrix.of fun i j : I ↦ sphericalFBMKernel d H O i.1 j.1) *ᵥ v) =
        -(1 / 2 : ℝ) *
          ∑ x ∈ J, ∑ y ∈ J, w x * w y * sphereDist x y ^ α := by
    have h1 : (∑ x ∈ J, ∑ y ∈ J, a x * a y * sphereDist x y ^ α) =
        ∑ i : I, ∑ j : I, v i * v j * sphereDist i.1 j.1 ^ α := by
      have hsub1 : (∑ x ∈ J, ∑ y ∈ J, a x * a y * sphereDist x y ^ α) =
          ∑ x ∈ I, ∑ y ∈ I, a x * a y * sphereDist x y ^ α := by
        rw [← Finset.sum_subset (Finset.subset_insert O I) (fun x _ hxI ↦ by simp [a, hxI])]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        exact (Finset.sum_subset (Finset.subset_insert O I) (fun y _ hyI ↦ by simp [a, hyI])).symm
      rw [hsub1, ← Finset.sum_attach I]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_attach I]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [a, i.2, j.2]
    have h2 : (∑ x ∈ J, ∑ y ∈ J, a x * b y * sphereDist x y ^ α) =
        ∑ i : I, ∑ j : I, v i * v j * sphereDist O i.1 ^ α := by
      have hin (x : Sph d) : (∑ y ∈ J, a x * b y * sphereDist x y ^ α) =
          a x * (∑ j : I, v j) * sphereDist O x ^ α := by
        have hsum_y : (∑ y ∈ J, a x * b y * sphereDist x y ^ α) =
            ∑ y ∈ J, if y = O then a x * (∑ j : I, v j) * sphereDist O x ^ α else 0 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          dsimp only [b]; split_ifs
          · subst y; rw [sphereDist_symm]
          · simp
        rw [hsum_y, Finset.sum_ite_eq' J O, ite_eq_left (Finset.mem_insert_self O I)]
      simp_rw [hin]
      rw [← Finset.sum_subset (Finset.subset_insert O I) (fun x _ hxI ↦ by simp [a, hxI]),
        ← Finset.sum_attach I]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hai : a i.1 = v i := by simp [a, i.2]
      rw [hai, Finset.mul_sum, Finset.sum_mul]
    have h3 : (∑ x ∈ J, ∑ y ∈ J, b x * a y * sphereDist x y ^ α) =
        ∑ i : I, ∑ j : I, v i * v j * sphereDist O j.1 ^ α := by
      rw [Finset.sum_comm]
      have hcomm : (∑ y ∈ J, ∑ x ∈ J, b x * a y * sphereDist x y ^ α) =
          ∑ x ∈ J, ∑ y ∈ J, a x * b y * sphereDist x y ^ α := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sphereDist_symm y x]; ring
      rw [hcomm, h2, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h4 : (∑ x ∈ J, ∑ y ∈ J, b x * b y * sphereDist x y ^ α) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      dsimp only [b]; split_ifs
      · subst x; subst y; simp [sphereDist_self, Real.zero_rpow hα0.ne']
      · simp
      · simp
      · simp
    have hexp : (∑ x ∈ J, ∑ y ∈ J, w x * w y * sphereDist x y ^ α) =
        (∑ x ∈ J, ∑ y ∈ J, a x * a y * sphereDist x y ^ α) -
          (∑ x ∈ J, ∑ y ∈ J, a x * b y * sphereDist x y ^ α) -
          (∑ x ∈ J, ∑ y ∈ J, b x * a y * sphereDist x y ^ α) +
          (∑ x ∈ J, ∑ y ∈ J, b x * b y * sphereDist x y ^ α) := by
      simp only [w, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
    rw [hexp, h1, h2, h3, h4, add_zero]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum, sphericalFBMKernel_def]
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [α]
    ring
  rw [hquad_eq]
  let g : Sph d → Sph d → ℝ → ℝ := fun x y l ↦
    (1 - Real.exp (-l * sphereDist x y)) * l ^ (-1 - α)
  have hg_int (x y : Sph d) : IntegrableOn (g x y) (Set.Ioi 0) :=
    (integrableOn_and_integral_one_sub_exp_mul_rpow hα0 hα1 (sphereDist_nonneg x y)).1
  have hg_val (x y : Sph d) : sphereDist x y ^ α = c⁻¹ * ∫ l in Set.Ioi 0, g x y l := by
    have hv := (integrableOn_and_integral_one_sub_exp_mul_rpow hα0 hα1 (sphereDist_nonneg x y)).2
    change ∫ l in Set.Ioi 0, g x y l = c * sphereDist x y ^ α at hv
    rw [hv, inv_mul_cancel_left₀ hc_pos.ne']
  have hsum_int :
      (∑ x ∈ J, ∑ y ∈ J, w x * w y * sphereDist x y ^ α) =
        c⁻¹ * ∫ l in Set.Ioi (0 : ℝ),
          ∑ x ∈ J, ∑ y ∈ J, w x * w y * g x y l := by
    simp_rw [hg_val, ← mul_assoc, mul_comm (w _ * w _) c⁻¹, mul_assoc c⁻¹,
      ← Finset.mul_sum]
    congr 1
    symm
    rw [MeasureTheory.integral_finsetSum J
      (f := fun x l ↦ ∑ y ∈ J, w x * w y * g x y l)
      (fun x _ ↦ MeasureTheory.integrable_finsetSum J fun y _ ↦ (hg_int x y).const_mul _)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum J (f := fun y l ↦ w x * w y * g x y l)
      (fun y _ ↦ (hg_int x y).const_mul _)]
    exact Finset.sum_congr rfl fun y _ ↦ integral_const_mul _ _
  rw [hsum_int, show -(1 / 2 : ℝ) * (c⁻¹ * ∫ l in Set.Ioi 0,
      ∑ x ∈ J, ∑ y ∈ J, w x * w y * g x y l) =
      (2 * c)⁻¹ * ∫ l in Set.Ioi 0,
        -(∑ x ∈ J, ∑ y ∈ J, w x * w y * g x y l) by
      rw [integral_neg]; ring]
  refine mul_nonneg (inv_nonneg.mpr (by positivity))
    (setIntegral_nonneg measurableSet_Ioi fun l (hl : 0 < l) ↦ ?_)
  have hid : -(∑ x ∈ J, ∑ y ∈ J, w x * w y * g x y l) =
      (∑ x ∈ J, ∑ y ∈ J, w x * w y * Real.exp (-l * sphereDist x y)) *
        l ^ (-1 - α) := by
    have hzero : (∑ x ∈ J, ∑ y ∈ J, w x * w y) = 0 := by
      simp_rw [← Finset.mul_sum, hw_sum, mul_zero, Finset.sum_const_zero]
    have hexp_sum : (∑ x ∈ J, ∑ y ∈ J, w x * w y * g x y l) =
        ((∑ x ∈ J, ∑ y ∈ J, w x * w y) -
          ∑ x ∈ J, ∑ y ∈ J, w x * w y * Real.exp (-l * sphereDist x y)) *
          l ^ (-1 - α) := by
      calc ∑ x ∈ J, ∑ y ∈ J, w x * w y * g x y l
          = ∑ x ∈ J, ∑ y ∈ J,
              (w x * w y - w x * w y * Real.exp (-l * sphereDist x y)) *
                l ^ (-1 - α) := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            dsimp only [g]; ring
        _ = (∑ x ∈ J, ∑ y ∈ J,
              (w x * w y - w x * w y * Real.exp (-l * sphereDist x y))) *
              l ^ (-1 - α) := by
            simp_rw [← Finset.sum_mul]
        _ = ((∑ x ∈ J, ∑ y ∈ J, w x * w y) -
              ∑ x ∈ J, ∑ y ∈ J, w x * w y * Real.exp (-l * sphereDist x y)) *
              l ^ (-1 - α) := by
            simp only [Finset.sum_sub_distrib]
    rw [hexp_sum, hzero, zero_sub, neg_mul, neg_neg]
  rw [hid]
  refine mul_nonneg ?_ (Real.rpow_nonneg hl.le _)
  have hpsd := (posSemidef_exp_neg_mul_sphereDist hd O hl.le J).dotProduct_mulVec_nonneg
    (fun j : J ↦ w j.1)
  have hsum_j : star (fun j : J ↦ w j.1) ⬝ᵥ
      ((Matrix.of fun i j : J ↦ Real.exp (-l * sphereDist i.1 j.1)) *ᵥ
        (fun j : J ↦ w j.1)) =
      ∑ x ∈ J, ∑ y ∈ J, w x * w y * Real.exp (-l * sphereDist x y) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum, ← Finset.sum_attach J fun x ↦ ∑ y ∈ J, _]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_attach J]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact hsum_j ▸ hpsd

end SchoenbergSubordination

/-! ### 4. Jointly measurable modification (`0 < H ≤ 1/2`, `d ≥ 2`) -/

section JointlyMeasurableModification

/-- Any `L²`-Hölder stochastic process on a separable metric space under a finite measure admits
a jointly measurable modification. -/
theorem exists_jointlyMeasurable_modification_of_L2
    {T Ω : Type*} [MetricSpace T] [TopologicalSpace.SeparableSpace T] [MeasurableSpace T]
    [BorelSpace T] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : T → Ω → ℝ} (hY_meas : ∀ t, Measurable (Y t))
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hL2 : ∀ s t, Integrable (fun ω ↦ (Y s ω - Y t ω) ^ 2) P ∧
      ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P ≤ C * dist s t ^ α) :
    ∃ X : T → Ω → ℝ, Measurable (fun p : Ω × T ↦ X p.2 p.1) ∧ ∀ t, X t =ᵐ[P] Y t := by
  classical
  by_cases hT : IsEmpty T
  · refine ⟨Y, fun s _ ↦ ?_, fun t ↦ hT.elim t⟩
    rw [show (fun p : Ω × T ↦ Y p.2 p.1) ⁻¹' s = ∅ by ext p; exact hT.elim p.2]
    exact MeasurableSet.empty
  rw [not_isEmpty_iff] at hT
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq T
  let ε : ℕ → ℝ := fun n ↦ ((1 / 8 : ℝ) ^ n) ^ (1 / α)
  have hε_pos (n : ℕ) : 0 < ε n := Real.rpow_pos_of_pos (by positivity) _
  have hε_pow (n : ℕ) : ε n ^ α = (1 / 8 : ℝ) ^ n := by
    dsimp [ε]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
  have h_ex (n : ℕ) (t : T) : ∃ k : ℕ, dist t (q k) < ε n := by
    have hmem : t ∈ closure (Set.range q) := by rw [hq.closure_eq]; exact Set.mem_univ t
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp hmem (ε n) (hε_pos n)
    exact ⟨k, hk⟩
  let idx : ℕ → T → ℕ := fun n t ↦ Nat.find (h_ex n t)
  have hidx_meas (n : ℕ) : Measurable (idx n) := by
    have hsing (k : ℕ) : MeasurableSet (idx n ⁻¹' {k}) := by
      rw [show idx n ⁻¹' {k} = Metric.ball (q k) (ε n) \
          ⋃ j ∈ Finset.range k, Metric.ball (q j) (ε n) by
        ext t
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Metric.mem_ball,
          Set.mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and, Nat.find_eq_iff,
          dist_comm t, idx]]
      refine isOpen_ball.measurableSet.diff (MeasurableSet.biUnion (Finset.range k).countable_toSet
        fun j _ ↦ isOpen_ball.measurableSet)
    intro s _
    rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
    exact MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ hsing k
  let Z : ℕ → T → Ω → ℝ := fun n t ω ↦ Y (q (idx n t)) ω
  have hZ_joint (n : ℕ) : Measurable (fun p : Ω × T ↦ Z n p.2 p.1) := by
    let f : Ω × ℕ → ℝ := fun r ↦ Y (q r.2) r.1
    have hf : Measurable f := fun s hs ↦ by
      rw [show f ⁻¹' s = ⋃ k : ℕ, (Y (q k) ⁻¹' s) ×ˢ {k} by
        ext ⟨ω, j⟩; simp [f]]
      exact MeasurableSet.iUnion fun k ↦ (hY_meas (q k) hs).prod (measurableSet_singleton k)
    exact hf.comp (measurable_fst.prodMk ((hidx_meas n).comp measurable_snd))
  let X : T → Ω → ℝ := fun t ω ↦
    (Filter.liminf (fun n ↦ (Z n t ω : EReal)) Filter.atTop).toReal
  have hX_joint : Measurable (fun p : Ω × T ↦ X p.2 p.1) :=
    Measurable.ereal_toReal (Measurable.liminf fun n ↦ (hZ_joint n).coe_real_ereal)
  refine ⟨X, hX_joint, fun t ↦ ?_⟩
  let A : ℕ → Set Ω := fun n ↦ {ω | (1 / 2 : ℝ) ^ n ≤ |Z n t ω - Y t ω|}
  have hA_le (n : ℕ) : P (A n) ≤ ENNReal.ofReal C * (2⁻¹ : ℝ≥0∞) ^ n := by
    have hA_eq : A n = {ω | (1 / 4 : ℝ) ^ n ≤ (Z n t ω - Y t ω) ^ 2} := by
      ext ω
      simp only [A, Set.mem_ofPred_eq]
      rw [show (1 / 4 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n) ^ 2 by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num,
        ← sq_abs (Z n t ω - Y t ω)]
      exact ⟨fun h ↦ pow_le_pow_left₀ (by positivity) h 2,
        fun h ↦ (abs_le_of_sq_le_sq' h (abs_nonneg _)).2⟩
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (Z n t ω - Y t ω))
      (hL2 (q (idx n t)) t).1 ((1 / 4 : ℝ) ^ n)
    have hdist : dist (q (idx n t)) t < ε n := by
      rw [dist_comm]; exact Nat.find_spec (h_ex n t)
    have hint : ∫ ω, (Z n t ω - Y t ω) ^ 2 ∂P ≤ C * (1 / 8 : ℝ) ^ n :=
      (hL2 (q (idx n t)) t).2.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow dist_nonneg hdist.le hα.le).trans_eq (hε_pow n)) hC)
    have hreal : P.real (A n) ≤ C * (1 / 2 : ℝ) ^ n := by
      rw [hA_eq]
      have h4pos : (0 : ℝ) < (1 / 4 : ℝ) ^ n := by positivity
      have hmul : (1 / 4 : ℝ) ^ n * P.real {ω | (1 / 4 : ℝ) ^ n ≤ (Z n t ω - Y t ω) ^ 2} ≤
          C * (1 / 8 : ℝ) ^ n := hmarkov.trans hint
      have hdiv := (le_div_iff₀' h4pos).mpr hmul
      refine hdiv.trans_eq ?_
      rw [mul_div_assoc, ← div_pow]
      norm_num
    rw [← ofReal_measureReal]
    calc ENNReal.ofReal (P.real (A n))
        ≤ ENNReal.ofReal (C * (1 / 2 : ℝ) ^ n) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal C * ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := ENNReal.ofReal_mul hC
      _ = ENNReal.ofReal C * (2⁻¹ : ℝ≥0∞) ^ n := by
        rw [ENNReal.ofReal_pow (by positivity), one_div, ENNReal.ofReal_inv_of_pos two_pos,
          ENNReal.ofReal_ofNat]
  have hsum_ne : ∑' n : ℕ, P (A n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hA_le)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofNat_ne_top
  filter_upwards [ae_eventually_notMem hsum_ne] with ω hω
  have htend : Filter.Tendsto (fun n ↦ Z n t ω) Filter.atTop (𝓝 (Y t ω)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    rw [Filter.eventually_atTop] at hω
    obtain ⟨M, hM⟩ := hω
    refine ⟨max N M, fun n hn ↦ ?_⟩
    have hn' : |Z n t ω - Y t ω| < (1 / 2 : ℝ) ^ n := by
      simpa [A] using hM n (le_of_max_le_right hn)
    rw [Real.dist_eq]
    exact hn'.trans_le ((pow_le_pow_of_le_one (by positivity) (by norm_num)
      (le_of_max_le_left hn)).trans hN.le)
  have htend_e : Filter.Tendsto (fun n ↦ (Z n t ω : EReal)) Filter.atTop (𝓝 (Y t ω : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp htend
  simp [X, htend_e.liminf_eq]

/-- **Existence of a jointly measurable spherical fractional Brownian motion**: for all `d ≥ 2`,
`0 < H ≤ 1/2`, and `O ∈ S^{d-1}`, there exists a centered jointly measurable Gaussian process `X`
on `(Sph d → ℝ, gaussianProcessLaw 0 (sphericalFBMKernel d H O) _)` with `X O =ᵐ 0` and
`E[(X_s - X_t)^2] = d(s, t)^{2H}`. -/
theorem exists_jointlyMeasurable_sphericalFBM (d : ℕ) (hd : 2 ≤ d)
    {H : ℝ} (hH0 : 0 < H) (hH : H ≤ 1 / 2) (O : Sph d) :
    let hK := isCovarianceKernel_sphericalFBMKernel d H hd hH0 hH O
    let P := gaussianProcessLaw (0 : Sph d → ℝ) (sphericalFBMKernel d H O) hK
    ∃ X : Sph d → (Sph d → ℝ) → ℝ,
      Measurable (fun p : (Sph d → ℝ) × Sph d ↦ X p.2 p.1) ∧
      (∀ t, X t =ᵐ[P] fun ω ↦ ω t) ∧
      IsGaussianProcess X P ∧
      (∀ t, ∫ ω, X t ω ∂P = 0) ∧
      X O =ᵐ[P] 0 ∧
      (∀ s t, ∫ ω, (X s ω - X t ω) ^ 2 ∂P = sphereDist s t ^ (2 * H)) := by
  intro hK P
  let Y : Sph d → (Sph d → ℝ) → ℝ := fun t ω ↦ ω t
  have hY_gauss : IsGaussianProcess Y P :=
    isGaussianProcess_eval_gaussianProcessLaw (0 : Sph d → ℝ) (sphericalFBMKernel d H O) hK
  have hY_L2 (t : Sph d) : MemLp (Y t) 2 P :=
    (hY_gauss.hasGaussianLaw_eval t).memLp_two
  have hY_var_diff (s t : Sph d) :
      Integrable (fun ω ↦ (Y s ω - Y t ω) ^ 2) P ∧
        ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P = sphereDist s t ^ (2 * H) := by
    have hmem : MemLp (Y s - Y t) 2 P := (hY_L2 s).sub (hY_L2 t)
    have hint : Integrable (fun ω ↦ (Y s ω - Y t ω) ^ 2) P := by
      simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_sq
    have hmean0 : ∫ ω, (Y s - Y t) ω ∂P = 0 := by
      change ∫ ω, Y s ω - Y t ω ∂P = 0
      rw [integral_sub ((hY_L2 s).integrable one_le_two) ((hY_L2 t).integrable one_le_two),
        integral_eval_gaussianProcessLaw, integral_eval_gaussianProcessLaw, Pi.zero_apply,
        Pi.zero_apply, sub_self]
    have hvar : Var[Y s - Y t; P] = ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P := by
      rw [variance_eq_sub hmem, hmean0, zero_pow two_ne_zero, sub_zero]; rfl
    have hvar2 : Var[Y s - Y t; P] = sphereDist s t ^ (2 * H) := by
      rw [variance_sub (hY_L2 s) (hY_L2 t),
        variance_eval_gaussianProcessLaw, variance_eval_gaussianProcessLaw,
        covariance_eval_gaussianProcessLaw]
      have hvar_eq := sphericalFBMKernel_variogram d hH0 O s t
      linarith
    exact ⟨hint, hvar.symm.trans hvar2⟩
  obtain ⟨X, hX_joint, hXY⟩ := exists_jointlyMeasurable_modification_of_L2
    (fun t ↦ measurable_pi_apply t) (C := (Real.pi / 2) ^ (2 * H)) (α := 2 * H)
    (by positivity) (by linarith) fun s t ↦ by
      refine ⟨(hY_var_diff s t).1, le_of_eq_of_le (hY_var_diff s t).2 ?_⟩
      rw [← Real.mul_rpow (by positivity) dist_nonneg]
      refine Real.rpow_le_rpow (sphereDist_nonneg s t) ?_ (by linarith)
      have hle : sphereDist s t ≤ (Real.pi / 2) * ‖(s : Euc d) - (t : Euc d)‖ := by
        calc sphereDist s t = (Real.pi / 2) * (2 / Real.pi * sphereDist s t) := by
              field_simp [Real.pi_pos.ne']
          _ ≤ (Real.pi / 2) * ‖(s : Euc d) - (t : Euc d)‖ :=
              mul_le_mul_of_nonneg_left (two_div_pi_mul_sphereDist_le_norm_sub s t)
                (by positivity)
      simpa [Subtype.dist_eq, dist_eq_norm] using hle
  refine ⟨X, hX_joint, hXY, ?_, ?_, ?_, ?_⟩
  · exact hY_gauss.congr (fun t ↦ (hXY t).symm)
  · intro t
    rw [integral_congr_ae (hXY t)]
    exact integral_eval_gaussianProcessLaw (0 : Sph d → ℝ) (sphericalFBMKernel d H O) hK t
  · have hYO : Y O =ᵐ[P] 0 := by
      have hlaw := hasLaw_eval_gaussianProcessLaw (0 : Sph d → ℝ) (sphericalFBMKernel d H O) hK O
      rw [Pi.zero_apply, sphericalFBMKernel_zero_left d hH0, Real.toNNReal_zero,
        gaussianReal_zero_var] at hlaw
      exact hlaw.ae_eq_of_dirac
    exact (hXY O).trans hYO
  · intro s t
    have hae_sq : (fun ω ↦ (X s ω - X t ω) ^ 2) =ᵐ[P] fun ω ↦ (Y s ω - Y t ω) ^ 2 := by
      filter_upwards [hXY s, hXY t] with ω hs ht
      rw [hs, ht]
    rw [integral_congr_ae hae_sq]
    exact (hY_var_diff s t).2

end JointlyMeasurableModification

/-! ### 5. Explicit pathwise-continuous `d = 2, H = 1/2` spherical Brownian motion -/

section CircleWienerProcess

/-- Base point `O₂ = (0, 1) ∈ S¹` with `sphericalTheta 2 le_rfl O₂ = 0`. -/
noncomputable def circleOrigin : Sph 2 :=
  ⟨EuclideanSpace.single (1 : Fin 2) 1, by simp⟩

@[simp]
theorem sphericalTheta_circleOrigin :
    sphericalTheta 2 le_rfl (circleOrigin : Euc 2) = 0 := by
  simp [sphericalTheta_def, circleOrigin]

/-- Explicit pathwise-continuous Lévy spherical Brownian motion on `S¹` (`d = 2, H = 1/2`),
built from two reflected halves of `brownianMod gluedWienerProcess stdWienerInfinitePi` on
`[0, π]` and `[π, 2π)`. -/
noncomputable def circleWienerProcess (u : Sph 2) (ω : ℕ → C(unitInterval, ℝ)) : ℝ :=
  let α := sphericalTheta 2 le_rfl (u : Euc 2)
  let W := brownianMod gluedWienerProcess stdWienerInfinitePi
  if α ≤ Real.pi then W α.toNNReal ω else W Real.pi.toNNReal ω - W (α - Real.pi).toNNReal ω

/-- Definitional expansion of `circleWienerProcess`. -/
theorem circleWienerProcess_def (u : Sph 2) (ω : ℕ → C(unitInterval, ℝ)) :
    circleWienerProcess u ω =
      let α := sphericalTheta 2 le_rfl (u : Euc 2)
      let W := brownianMod gluedWienerProcess stdWienerInfinitePi
      if α ≤ Real.pi then W α.toNNReal ω else W Real.pi.toNNReal ω - W (α - Real.pi).toNNReal ω :=
  rfl

/-- `circleWienerProcess` vanishes identically at `circleOrigin`. -/
@[simp]
theorem circleWienerProcess_origin (ω : ℕ → C(unitInterval, ℝ)) :
    circleWienerProcess circleOrigin ω = 0 := by
  simp [circleWienerProcess_def, sphericalTheta_circleOrigin, Real.pi_pos.le,
    brownianMod_zero isBrownianReal_gluedWienerProcess]

private lemma sphericalTheta_eq_arg_neg_add_pi {u : Sph 2} (hu : u ≠ circleOrigin) :
    sphericalTheta 2 le_rfl (u : Euc 2) =
      Complex.arg (-((u : Euc 2) 1 : ℂ) - ((u : Euc 2) 0 : ℂ) * Complex.I) + Real.pi := by
  let w : ℂ := ((u : Euc 2) 1 : ℂ) + ((u : Euc 2) 0 : ℂ) * Complex.I
  have hw_sq : ‖w‖ ^ 2 = 1 := by
    have hn : ‖(u : Euc 2)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere u, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hn
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, zero_add,
      Complex.mul_im]
    linarith
  have hw_norm : ‖w‖ = 1 := by
    rcases sq_eq_one_iff.mp hw_sq with h1 | h1
    · exact h1
    · linarith [norm_nonneg w]
  have hw_ne1 : w ≠ 1 := by
    intro h
    apply hu; apply Subtype.ext; ext i; fin_cases i
    · have := congrArg Complex.im h; simpa [w, circleOrigin] using this
    · have := congrArg Complex.re h; simpa [w, circleOrigin] using this
  have hneg : -((u : Euc 2) 1 : ℂ) - ((u : Euc 2) 0 : ℂ) * Complex.I = -w := by simp [w]; ring
  rw [sphericalTheta_def, hneg]
  change (if w.arg < 0 then w.arg + 2 * Real.pi else w.arg) = (-w).arg + Real.pi
  rcases lt_trichotomy w.im 0 with him | him | him
  · have harg_w : w.arg = -Real.arccos w.re := by
      simpa [hw_norm] using Complex.arg_of_im_neg him
    have harg_nw : (-w).arg = Real.arccos (-w.re) := by
      simpa [hw_norm] using Complex.arg_of_im_pos (by simpa using neg_pos.mpr him : 0 < (-w).im)
    rw [ite_eq_left (Complex.arg_neg_iff.mpr him), harg_w, harg_nw, Real.arccos_neg]
    ring
  · have hw_re : w.re = -1 := by
      have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
        have hns := Complex.normSq_eq_norm_sq w
        rw [hw_norm, one_pow, Complex.normSq_apply] at hns
        linarith [sq w.re, sq w.im]
      rw [him, zero_pow two_ne_zero, add_zero, sq_eq_one_iff] at hsq
      rcases hsq with h1 | h1
      · exact False.elim (hw_ne1 (Complex.ext h1 (by simpa using him)))
      · exact h1
    have hw_eq : w = -1 := Complex.ext (by simpa using hw_re) (by simpa using him)
    simp [hw_eq, Real.pi_pos.le]
  · have harg_w : w.arg = Real.arccos w.re := by
      simpa [hw_norm] using Complex.arg_of_im_pos him
    have harg_nw : (-w).arg = -Real.arccos (-w.re) := by
      simpa [hw_norm] using Complex.arg_of_im_neg (by simpa using neg_neg_of_pos him : (-w).im < 0)
    rw [ite_eq_right (not_lt.mpr (Complex.arg_nonneg_iff.mpr him.le)), harg_w, harg_nw,
      Real.arccos_neg]
    ring

private lemma neg_complex_mem_slitPlane {u : Sph 2} (hu : u ≠ circleOrigin) :
    -((u : Euc 2) 1 : ℂ) - ((u : Euc 2) 0 : ℂ) * Complex.I ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union]
  by_cases h0 : (u : Euc 2) 0 = 0
  · left
    have hn : ‖(u : Euc 2)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere u, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h0, zero_pow two_ne_zero, zero_add,
      sq_eq_one_iff] at hn
    rcases hn with h1 | h1
    · exfalso; apply hu; apply Subtype.ext; ext i; fin_cases i <;> simp [h0, h1, circleOrigin]
    · simp [h1]
  · right
    simpa [Set.mem_ofPred_eq] using h0

/-- Every sample path `u ↦ circleWienerProcess u ω` is continuous on `S¹`. -/
theorem continuous_circleWienerProcess (ω : ℕ → C(unitInterval, ℝ)) :
    Continuous (fun u : Sph 2 ↦ circleWienerProcess u ω) := by
  have hB := isBrownianReal_gluedWienerProcess
  let W := brownianMod gluedWienerProcess stdWienerInfinitePi
  have hW_cont : Continuous (fun t : ℝ≥0 ↦ W t ω) := continuous_brownianMod hB ω
  have hW_zero : W 0 ω = 0 := brownianMod_zero hB ω
  let f : ℝ → ℝ := fun α ↦
    if α ≤ Real.pi then W α.toNNReal ω else W Real.pi.toNNReal ω - W (α - Real.pi).toNNReal ω
  have hf_cont : Continuous f := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun α hα ↦ ?_
    · exact hW_cont.comp continuous_real_toNNReal
    · exact continuous_const.sub (hW_cont.comp (continuous_real_toNNReal.comp
        (continuous_id.sub continuous_const)))
    · simp [hα, hW_zero]
  rw [continuous_iff_continuousAt]
  intro u₀
  by_cases hu : u₀ = circleOrigin
  · subst hu
    rw [ContinuousAt, circleWienerProcess_origin, Metric.tendsto_nhds]
    intro ε hε
    have hc0 : ContinuousAt (fun t : ℝ ↦ W t.toNNReal ω) 0 :=
      (hW_cont.comp continuous_real_toNNReal).continuousAt
    have hcpi : ContinuousAt (fun t : ℝ ↦ W t.toNNReal ω) Real.pi :=
      (hW_cont.comp continuous_real_toNNReal).continuousAt
    obtain ⟨η₁, hη₁, h1⟩ := Metric.continuousAt_iff.mp hc0 ε hε
    obtain ⟨η₂, hη₂, h2⟩ := Metric.continuousAt_iff.mp hcpi ε hε
    let δ : Sph 2 → ℝ := fun u ↦ Real.pi * Real.sqrt ((1 - (u : Euc 2) 1) / 2)
    have hδ_lim : Filter.Tendsto δ (𝓝 circleOrigin) (𝓝 0) := by
      have hc : Continuous δ := by
        dsimp [δ]
        exact continuous_const.mul (Real.continuous_sqrt.comp ((continuous_const.sub
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            continuous_subtype_val)).div_const _))
      simpa [δ, circleOrigin] using hc.tendsto circleOrigin
    filter_upwards [hδ_lim.eventually (Iio_mem_nhds (lt_min hη₁ hη₂))] with u hu_lt
    set α := sphericalTheta 2 le_rfl (u : Euc 2)
    have hα_mem := sphericalTheta_mem_Ico 2 le_rfl (u : Euc 2)
    have hu1_cos : (u : Euc 2) 1 = Real.cos α := by
      have hlt := (last_two_eq_sin_cos_sphericalTheta 2 le_rfl (u : Euc 2)).2
      simpa [norm_eq_of_mem_sphere u] using hlt
    have hcos_sin : (1 - (u : Euc 2) 1) / 2 = Real.sin (α / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (α / 2)
      rw [show 2 * (α / 2) = α by ring] at h2
      rw [hu1_cos, h2]
      linear_combination -Real.sin_sq_add_cos_sq (α / 2)
    have hδ_eq : δ u = Real.pi * |Real.sin (α / 2)| := by
      dsimp [δ]; rw [hcos_sin, Real.sqrt_sq_eq_abs]
    rw [Real.dist_eq, sub_zero]
    by_cases hαpi : α ≤ Real.pi
    · have hj : (2 / Real.pi) * (α / 2) ≤ Real.sin (α / 2) :=
        Real.mul_le_sin (by linarith [hα_mem.1]) (by linarith)
      have hsin_nn : 0 ≤ Real.sin (α / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα_mem.1]) (by linarith [Real.pi_pos])
      have hα_le : α ≤ δ u := by
        rw [hδ_eq, abs_of_nonneg hsin_nn]
        have hpi_mul : Real.pi * ((2 / Real.pi) * (α / 2)) = α := by field_simp [Real.pi_pos.ne']
        have hmul := mul_le_mul_of_nonneg_left hj Real.pi_pos.le
        linarith
      have hdist : dist α 0 < η₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hα_mem.1]
        exact hα_le.trans_lt (lt_of_lt_of_le hu_lt (min_le_left _ _))
      have hw := h1 hdist
      simp only [Real.dist_eq, Real.toNNReal_zero, hW_zero, sub_zero] at hw
      dsimp only [circleWienerProcess, W] at hw ⊢
      change |if α ≤ Real.pi then _ else _| < ε
      rw [ite_eq_left hαpi]
      exact hw
    · push Not at hαpi
      have hj : (2 / Real.pi) * (Real.pi - α / 2) ≤ Real.sin (Real.pi - α / 2) :=
        Real.mul_le_sin (by linarith [hα_mem.2]) (by linarith)
      have hsin_eq : Real.sin (Real.pi - α / 2) = Real.sin (α / 2) := Real.sin_pi_sub (α / 2)
      have hsin_nn : 0 ≤ Real.sin (α / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα_mem.1]) (by linarith [hα_mem.2])
      have h2pi_le : 2 * Real.pi - α ≤ δ u := by
        rw [hδ_eq, abs_of_nonneg hsin_nn, ← hsin_eq]
        have hpi_mul : Real.pi * ((2 / Real.pi) * (Real.pi - α / 2)) = 2 * Real.pi - α := by
          field_simp [Real.pi_pos.ne']
        have hmul := mul_le_mul_of_nonneg_left hj Real.pi_pos.le
        linarith
      have hdist : dist (α - Real.pi) Real.pi < η₂ := by
        rw [Real.dist_eq, show α - Real.pi - Real.pi = -(2 * Real.pi - α) by ring, abs_neg,
          abs_of_nonneg (by linarith [hα_mem.2])]
        exact h2pi_le.trans_lt (lt_of_lt_of_le hu_lt (min_le_right _ _))
      have hw := h2 hdist
      simp only [Real.dist_eq] at hw
      dsimp only [circleWienerProcess, W] at hw ⊢
      change |if α ≤ Real.pi then _ else _| < ε
      rw [ite_eq_right hαpi.not_ge, abs_sub_comm]
      exact hw
  · have hz_cont : ContinuousAt
        (fun u : Sph 2 ↦ Complex.arg (-((u : Euc 2) 1 : ℂ) - ((u : Euc 2) 0 : ℂ) * Complex.I) +
          Real.pi) u₀ := by
      refine ContinuousAt.add ?_ continuousAt_const
      have hc0 : Continuous (fun u : Sph 2 ↦ ((u : Euc 2) 0 : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)
      have hc1 : Continuous (fun u : Sph 2 ↦ ((u : Euc 2) 1 : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val)
      exact ContinuousAt.comp (f := fun u : Sph 2 ↦
          -((u : Euc 2) 1 : ℂ) - ((u : Euc 2) 0 : ℂ) * Complex.I) (g := Complex.arg)
        (Complex.continuousAt_arg (neg_complex_mem_slitPlane hu))
        ((hc1.neg.sub (hc0.mul continuous_const)).continuousAt)
    have hθ_cont : ContinuousAt (fun u : Sph 2 ↦ sphericalTheta 2 le_rfl (u : Euc 2)) u₀ := by
      refine hz_cont.congr ?_
      filter_upwards [(isOpen_ne (x := circleOrigin)).mem_nhds hu] with u hu'
      exact (sphericalTheta_eq_arg_neg_add_pi hu').symm
    exact (hf_cont.continuousAt.comp hθ_cont).congr
      (Filter.Eventually.of_forall fun u ↦ rfl)

/-- Every marginal `circleWienerProcess u` is measurable. -/
theorem measurable_circleWienerProcess_eval (u : Sph 2) :
    Measurable (circleWienerProcess u) := by
  have hm := measurable_brownianMod_eval isBrownianReal_gluedWienerProcess
  unfold circleWienerProcess
  dsimp only
  split_ifs
  · exact hm _
  · exact (hm _).sub (hm _)

/-- `circleWienerProcess` is jointly measurable on `(ℕ → C(unitInterval, ℝ)) × Sph 2`. -/
theorem measurable_uncurry_circleWienerProcess :
    Measurable (fun p : (ℕ → C(unitInterval, ℝ)) × Sph 2 ↦ circleWienerProcess p.2 p.1) :=
  measurable_uncurry_of_continuous measurable_circleWienerProcess_eval
    continuous_circleWienerProcess

/-- `circleWienerProcess` is a Gaussian stochastic process under `stdWienerInfinitePi`. -/
theorem isGaussianProcess_circleWienerProcess :
    IsGaussianProcess circleWienerProcess stdWienerInfinitePi := by
  have hB := isBrownianReal_brownianMod isBrownianReal_gluedWienerProcess
  refine hB.isGaussianProcess.of_isGaussianProcess fun u ↦ ?_
  set α := sphericalTheta 2 le_rfl (u : Euc 2)
  by_cases hα : α ≤ Real.pi
  · refine ⟨{α.toNNReal}, ContinuousLinearMap.proj ⟨α.toNNReal, by simp⟩, fun ω ↦ ?_⟩
    simp [circleWienerProcess, α, hα]
  · let I : Finset ℝ≥0 := {Real.pi.toNNReal, (α - Real.pi).toNNReal}
    refine ⟨I, ContinuousLinearMap.proj ⟨Real.pi.toNNReal, by simp [I]⟩ -
        ContinuousLinearMap.proj ⟨(α - Real.pi).toNNReal, by simp [I]⟩, fun ω ↦ ?_⟩
    simp [circleWienerProcess, α, hα]

/-- Every marginal `circleWienerProcess u` has expectation `0` under `stdWienerInfinitePi`. -/
theorem integral_circleWienerProcess (u : Sph 2) :
    ∫ ω, circleWienerProcess u ω ∂stdWienerInfinitePi = 0 := by
  have hB := isBrownianReal_brownianMod isBrownianReal_gluedWienerProcess
  unfold circleWienerProcess
  dsimp only
  split_ifs
  · exact hB.integral_eval _
  · rw [integral_sub (hB.isGaussianProcess.hasGaussianLaw_eval _).integrable
        (hB.isGaussianProcess.hasGaussianLaw_eval _).integrable,
      hB.integral_eval _, hB.integral_eval _, sub_self]

private lemma integral_mul_brownianMod (a b : ℝ≥0) :
    ∫ ω, brownianMod gluedWienerProcess stdWienerInfinitePi a ω *
        brownianMod gluedWienerProcess stdWienerInfinitePi b ω ∂stdWienerInfinitePi =
      min (a : ℝ) (b : ℝ) := by
  have hB := isBrownianReal_brownianMod isBrownianReal_gluedWienerProcess
  have hcov := hB.covariance_fun_eval a b
  rw [covariance_eq_sub (hB.isGaussianProcess.hasGaussianLaw_eval a).memLp_two
      (hB.isGaussianProcess.hasGaussianLaw_eval b).memLp_two, hB.integral_eval a,
      hB.integral_eval b, mul_zero, sub_zero] at hcov
  exact hcov

/-- On `S¹`, `E[(circleWienerProcess s - circleWienerProcess t)^2] = sphereDist s t`. -/
theorem integral_sq_sub_circleWienerProcess (s t : Sph 2) :
    ∫ ω, (circleWienerProcess s ω - circleWienerProcess t ω) ^ 2 ∂stdWienerInfinitePi =
      sphereDist s t := by
  wlog hle : sphericalTheta 2 le_rfl (s : Euc 2) ≤ sphericalTheta 2 le_rfl (t : Euc 2)
  · rw [show (fun ω ↦ (circleWienerProcess s ω - circleWienerProcess t ω) ^ 2) =
        fun ω ↦ (circleWienerProcess t ω - circleWienerProcess s ω) ^ 2 by ext ω; ring,
      sphereDist_symm]
    exact this t s (not_le.mp hle).le
  set α := sphericalTheta 2 le_rfl (s : Euc 2)
  set β := sphericalTheta 2 le_rfl (t : Euc 2)
  have hα := sphericalTheta_mem_Ico 2 le_rfl (s : Euc 2)
  have hβ := sphericalTheta_mem_Ico 2 le_rfl (t : Euc 2)
  have hd_cos : sphereDist s t = Real.arccos (Real.cos (β - α)) := by
    have hs0 := (last_two_eq_sin_cos_sphericalTheta 2 le_rfl (s : Euc 2)).1
    have hs1 := (last_two_eq_sin_cos_sphericalTheta 2 le_rfl (s : Euc 2)).2
    have ht0 := (last_two_eq_sin_cos_sphericalTheta 2 le_rfl (t : Euc 2)).1
    have ht1 := (last_two_eq_sin_cos_sphericalTheta 2 le_rfl (t : Euc 2)).2
    have hps : (∏ j : Fin (2 - 2), Real.sin (sphericalPhi 2 le_rfl (s : Euc 2) j)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ absurd j.2 (by omega)
    have hpt : (∏ j : Fin (2 - 2), Real.sin (sphericalPhi 2 le_rfl (t : Euc 2) j)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ absurd j.2 (by omega)
    rw [norm_eq_of_mem_sphere s, one_mul, hps, mul_one] at hs0 hs1
    rw [norm_eq_of_mem_sphere t, one_mul, hpt, mul_one] at ht0 ht1
    rw [sphereDist_def]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [Pi.star_apply, star_trivial, Real.cos_sub]
    change (t : Euc 2) ⟨2 - 2, by omega⟩ * (s : Euc 2) ⟨2 - 2, by omega⟩ +
      (t : Euc 2) ⟨2 - 1, by omega⟩ * (s : Euc 2) ⟨2 - 1, by omega⟩ =
      Real.cos β * Real.cos α + Real.sin β * Real.sin α
    rw [hs0, hs1, ht0, ht1]
    change Real.sin β * Real.sin α + Real.cos β * Real.cos α = _
    ring
  have hB := isBrownianReal_brownianMod isBrownianReal_gluedWienerProcess
  let W := brownianMod gluedWienerProcess stdWienerInfinitePi
  have hint_sq (a b : ℝ≥0) :
      ∫ ω, (W a ω - W b ω) ^ 2 ∂stdWienerInfinitePi = |(a : ℝ) - (b : ℝ)| := by
    have hL2a := (hB.isGaussianProcess.hasGaussianLaw_eval a).memLp_two
    have hL2b := (hB.isGaussianProcess.hasGaussianLaw_eval b).memLp_two
    have hint1 : Integrable (fun ω ↦ W a ω * W a ω) stdWienerInfinitePi := hL2a.integrable_mul hL2a
    have hint2 : Integrable (fun ω ↦ W b ω * W b ω) stdWienerInfinitePi := hL2b.integrable_mul hL2b
    have hint12 : Integrable (fun ω ↦ 2 * (W a ω * W b ω)) stdWienerInfinitePi :=
      (hL2a.integrable_mul hL2b).const_mul 2
    have heq_sq : (fun ω ↦ (W a ω - W b ω) ^ 2) =
        fun ω ↦ (W a ω * W a ω + W b ω * W b ω) - 2 * (W a ω * W b ω) := by
      ext ω; ring
    rw [heq_sq, integral_sub (f := fun ω ↦ W a ω * W a ω + W b ω * W b ω)
        (g := fun ω ↦ 2 * (W a ω * W b ω)) (hint1.add hint2) hint12,
      integral_add (f := fun ω ↦ W a ω * W a ω) (g := fun ω ↦ W b ω * W b ω) hint1 hint2,
      integral_const_mul, integral_mul_brownianMod a a, integral_mul_brownianMod b b,
      integral_mul_brownianMod a b, min_self, min_self]
    rcases le_or_gt (a : ℝ) (b : ℝ) with hab | hab
    · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]; ring
    · rw [min_eq_right hab.le, abs_of_pos (sub_pos.mpr hab)]; ring
  by_cases hαpi : α ≤ Real.pi <;> by_cases hβpi : β ≤ Real.pi
  · have hd : sphereDist s t = β - α := by
      rw [hd_cos, Real.arccos_cos (by linarith) (by linarith [hα.1])]
    rw [hd]
    simp only [circleWienerProcess, show sphericalTheta 2 le_rfl (s : Euc 2) = α from rfl,
      show sphericalTheta 2 le_rfl (t : Euc 2) = β from rfl, hαpi, hβpi, ↓reduceIte]
    rw [hint_sq α.toNNReal β.toNNReal, Real.coe_toNNReal _ hα.1, Real.coe_toNNReal _ hβ.1,
      abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  · push Not at hβpi
    have hβ_sub : 0 ≤ β - Real.pi := by linarith
    have hd : sphereDist s t = Real.pi - |α - (β - Real.pi)| := by
      rw [hd_cos]
      rcases le_or_gt (β - α) Real.pi with h | h
      · rw [Real.arccos_cos (by linarith) h, abs_of_nonneg (by linarith)]; ring
      · rw [← Real.cos_two_pi_sub, Real.arccos_cos (by linarith [hα.1, hβ.2]) (by linarith),
          abs_of_neg (by linarith)]
        ring
    rw [hd]
    simp only [circleWienerProcess, show sphericalTheta 2 le_rfl (s : Euc 2) = α from rfl,
      show sphericalTheta 2 le_rfl (t : Euc 2) = β from rfl, hαpi, hβpi.not_ge, ↓reduceIte]
    let a := α.toNNReal
    let p := Real.pi.toNNReal
    let b := (β - Real.pi).toNNReal
    have hL2a := (hB.isGaussianProcess.hasGaussianLaw_eval a).memLp_two
    have hL2p := (hB.isGaussianProcess.hasGaussianLaw_eval p).memLp_two
    have hL2b := (hB.isGaussianProcess.hasGaussianLaw_eval b).memLp_two
    have hL2pb := hL2p.sub hL2b
    have h1 : Integrable (fun ω ↦ W a ω * W a ω) stdWienerInfinitePi := hL2a.integrable_mul hL2a
    have h2 : Integrable (fun ω ↦ (W p ω - W b ω) ^ 2) stdWienerInfinitePi := by
      simpa [Real.norm_eq_abs, sq_abs] using hL2pb.integrable_sq
    have h1p : Integrable (fun ω ↦ W a ω * W p ω) stdWienerInfinitePi := hL2a.integrable_mul hL2p
    have h1b : Integrable (fun ω ↦ W a ω * W b ω) stdWienerInfinitePi := hL2a.integrable_mul hL2b
    have h3 : Integrable (fun ω ↦ 2 * (W a ω * W p ω - W a ω * W b ω)) stdWienerInfinitePi :=
      (h1p.sub h1b).const_mul 2
    have heq_fn : (fun ω ↦ (W a ω - (W p ω - W b ω)) ^ 2) =
        fun ω ↦ (W a ω * W a ω + (W p ω - W b ω) ^ 2) - 2 * (W a ω * W p ω - W a ω * W b ω) := by
      ext ω; ring
    rw [heq_fn, integral_sub (f := fun ω ↦ W a ω * W a ω + (W p ω - W b ω) ^ 2)
        (g := fun ω ↦ 2 * (W a ω * W p ω - W a ω * W b ω)) (h1.add h2) h3,
      integral_add (f := fun ω ↦ W a ω * W a ω) (g := fun ω ↦ (W p ω - W b ω) ^ 2) h1 h2,
      integral_const_mul,
      integral_sub (f := fun ω ↦ W a ω * W p ω) (g := fun ω ↦ W a ω * W b ω) h1p h1b,
      integral_mul_brownianMod a a, hint_sq p b, integral_mul_brownianMod a p,
      integral_mul_brownianMod a b, min_self]
    have ha_coe : (a : ℝ) = α := Real.coe_toNNReal _ hα.1
    have hp_coe : (p : ℝ) = Real.pi := Real.coe_toNNReal _ Real.pi_pos.le
    have hb_coe : (b : ℝ) = β - Real.pi := Real.coe_toNNReal _ hβ_sub
    rw [ha_coe, hp_coe, hb_coe, min_eq_left hαpi, abs_of_nonneg (by linarith [hβ.2])]
    rcases le_or_gt α (β - Real.pi) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h.le, abs_of_pos (sub_pos.mpr h)]; ring
  · exact False.elim (hαpi (hle.trans hβpi))
  · push Not at hαpi hβpi
    have hd : sphereDist s t = β - α := by
      rw [hd_cos, Real.arccos_cos (by linarith) (by linarith [hβ.2])]
    rw [hd]
    simp only [circleWienerProcess, show sphericalTheta 2 le_rfl (s : Euc 2) = α from rfl,
      show sphericalTheta 2 le_rfl (t : Euc 2) = β from rfl, hαpi.not_ge, hβpi.not_ge, ↓reduceIte]
    have hfun : (fun ω ↦ (W Real.pi.toNNReal ω - W (α - Real.pi).toNNReal ω -
        (W Real.pi.toNNReal ω - W (β - Real.pi).toNNReal ω)) ^ 2) =
        fun ω ↦ (W (α - Real.pi).toNNReal ω - W (β - Real.pi).toNNReal ω) ^ 2 := by
      ext ω; ring
    rw [hfun, hint_sq, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith),
      abs_of_nonpos (by linarith)]
    ring

end CircleWienerProcess

end Papers.arxiv_2406_09886
