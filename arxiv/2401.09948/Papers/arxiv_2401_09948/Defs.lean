module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaogao Feng, Ruyue Tang, Ting Peng,
   "The extremal problem for weighted combined energy and the generalization of Nitsche inequality",
   arXiv:2401.09948 (staged source, 2024-01-18), https://arxiv.org/abs/2401.09948.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PlanarPolar.Deriv
public import PaperLib.Analysis.Quasiconformal.AnnulusModulus
public import Papers.arxiv_2401_09948.RadialExtremal

import PaperLib.Analysis.Quasiconformal.BeltramiVariational
import PaperLib.Topology.BorsukUlam.InvarianceDomain
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Admissible Annulus Maps, Weighted Combined Energy & Distortion, and Extremal Radial Mappings

This module defines the admissible orientation-preserving annulus homeomorphism and diffeomorphism
classes, the weighted combined energy and weighted combined distortion functionals (in both real
Bochner and extended-nonnegative Lebesgue forms), and the planar radial extremal mappings for
`λ ≠ 1` and `λ = 1` from Xiaogao Feng, Ruyue Tang, and Ting Peng,
*The extremal problem for weighted combined energy and the generalization of Nitsche inequality*
(`arXiv:2401.09948`, staged source 2024-01-18).

## Main declarations

* `Papers.arxiv_2401_09948.IsAnnulusHomeo`: orientation-preserving homeomorphisms `h` from
  `closedAnnulusZero 1 r`
  onto `closedAnnulusZero 1 R` (`1 < r`, `1 < R`) preserving inner and outer boundary spheres with
  `C¹` regularity and nonnegative Jacobian on `openAnnulusZero 1 r`, together with open-annulus
  bijectivity (`Papers.arxiv_2401_09948.IsAnnulusHomeo.bijOn_openAnnulusZero`), continuity of
  polar derivatives and
  Jacobian, and target/domain rotation closure (`Papers.arxiv_2401_09948.IsAnnulusHomeo.rotate`,
  `Papers.arxiv_2401_09948.IsAnnulusHomeo.comp_rotate`).
* `Papers.arxiv_2401_09948.IsAnnulusDiffeo`: admissible annulus maps with strictly positive
  Jacobian on
  `openAnnulusZero 1 r`, closed under inversion
  (`Papers.arxiv_2401_09948.IsAnnulusDiffeo.invFunOn`) and rotations.
* `Papers.arxiv_2401_09948.weightedCombinedEnergyDensity`,
`Papers.arxiv_2401_09948.weightedCombinedEnergy`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergyENNReal`: pointwise density and integral
  weighted combined energy
  `𝔼_λ[h]`, with nonnegativity, measurability, `ENNReal.ofReal` bridge, and rotation invariance.
* `Papers.arxiv_2401_09948.weightedCombinedDistortionDensity`,
`Papers.arxiv_2401_09948.weightedCombinedDistortion`,
  `Papers.arxiv_2401_09948.weightedCombinedDistortionENNReal`: branch-cut-free weighted combined
  distortion
  `𝕂_λ[h]`, local polar coordinate bridge
  `Papers.arxiv_2401_09948.weightedCombinedDistortionDensity_of_eventuallyEq_polar`,
  local-inverse energy-distortion
  identity, and rotation invariance.
* `Papers.arxiv_2401_09948.radialExtremalMap`, `Papers.arxiv_2401_09948.radialExtremal`,
`Papers.arxiv_2401_09948.logPowerExtremal`: the planar
  radial extremal mappings `h*_λ` (`λ ≠ 1`) and `h*_1` (`λ = 1`), proved to inhabit
  `Papers.arxiv_2401_09948.IsAnnulusDiffeo`
  (`Papers.arxiv_2401_09948.isAnnulusDiffeo_radialExtremal`,
  `Papers.arxiv_2401_09948.isAnnulusDiffeo_logPowerExtremal`) with integrable energy density
  (`integrableOn_weightedCombinedEnergyDensity_of_contDiffOn_closedAnnulusZero`,
  `Papers.arxiv_2401_09948.integrableOn_weightedCombinedEnergyDensity_radialExtremal`,
  `Papers.arxiv_2401_09948.integrableOn_weightedCombinedEnergyDensity_logPowerExtremal`).

## Source correspondence

* Equations `(1.1)`–`(1.8)` and `(1.17)`–`(1.20)` in Section 1 of `main.tex`:
  `Papers.arxiv_2401_09948.IsAnnulusHomeo`, `Papers.arxiv_2401_09948.IsAnnulusDiffeo`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergyDensity`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergy`,
  `Papers.arxiv_2401_09948.weightedCombinedEnergyENNReal`,
  `Papers.arxiv_2401_09948.radialExtremalMap`, `Papers.arxiv_2401_09948.radialExtremal`,
  `Papers.arxiv_2401_09948.logPowerExtremal`.
* Equations `(4.1)`–`(4.2)` in Section 4 of `main.tex`:
  `Papers.arxiv_2401_09948.weightedCombinedDistortionDensity`,
  `Papers.arxiv_2401_09948.weightedCombinedDistortion`,
  `Papers.arxiv_2401_09948.weightedCombinedDistortionENNReal`,
  `Papers.arxiv_2401_09948.weightedCombinedDistortionDensity_of_eventuallyEq_polar`.

## Formalization Notes

None in this module (see `Papers/arxiv_2401_09948/ParameterAlpha.lean` and
`README.md#formalization-notes` for source notes on `(1.18)` and `(2.19)`).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

namespace Papers.arxiv_2401_09948

open Complex PaperLib.Complex

/-! ### 1. Private topological, linear-isometric, and radial helpers -/

section Helpers

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]; ring

private lemma unitDir_norm {z : ℂ} (hz : z ≠ 0) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr hz)]

private lemma ne_zero_of_mem_closedAnnulusZero_pos {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) {z : ℂ}
    (hz : z ∈ closedAnnulusZero r₀ r₁) : z ≠ 0 :=
  norm_pos_iff.mp (hr₀.trans_le (mem_closedAnnulusZero_iff.mp hz).1)

private lemma ne_zero_of_mem_openAnnulusZero_pos {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) {z : ℂ}
    (hz : z ∈ openAnnulusZero r₀ r₁) : z ≠ 0 :=
  norm_pos_iff.mp (hr₀.trans_lt (mem_openAnnulusZero_iff.mp hz).1)

private lemma continuousOn_invFunOn_of_bijOn_compact {K L : Set ℂ} (hK : IsCompact K)
    {h : ℂ → ℂ} (hbij : BijOn h K L) (hcont : ContinuousOn h K) :
    ContinuousOn (invFunOn h K) L := by
  have := isCompact_iff_compactSpace.mp hK
  let e : ↥K ≃ₜ ↥L :=
    Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv) (hcont.mapsToRestrict hbij.mapsTo)
  rw [continuousOn_iff_continuous_domRestrict, show L.domRestrict (invFunOn h K) =
      Subtype.val ∘ e.symm from funext fun y ↦ hbij.injOn (hbij.surjOn.mapsTo_invFunOn y.2)
        (e.symm y).2 ((hbij.invOn_invFunOn.2 y.2).trans
          (congrArg Subtype.val (e.apply_symm_apply y)).symm)]
  exact continuous_subtype_val.comp e.symm.continuous

private noncomputable def mulLeftLIE (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u * z
  invFun z := conj u * z
  map_add' := mul_add u
  map_smul' c z := by simp [Complex.real_smul, mul_left_comm]
  left_inv z := by
    calc conj u * (u * z) = (u * conj u) * z := by ring
      _ = z := by rw [mul_conj, normSq_eq_norm_sq, hu, one_pow, ofReal_one, one_mul]
  right_inv z := by
    calc u * (conj u * z) = (u * conj u) * z := by ring
      _ = z := by rw [mul_conj, normSq_eq_norm_sq, hu, one_pow, ofReal_one, one_mul]
  norm_map' z := by change ‖u * z‖ = ‖z‖; rw [norm_mul, hu, one_mul]

@[simp] private lemma mulLeftLIE_apply (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) :
    mulLeftLIE u hu z = u * z := rfl

private lemma preimage_mulLeft_openAnnulusZero {u : ℂ} (hu : ‖u‖ = 1) (r₀ r₁ : ℝ) :
    (fun z : ℂ ↦ u * z) ⁻¹' openAnnulusZero r₀ r₁ = openAnnulusZero r₀ r₁ := by ext z; simp [hu]

private lemma bijOn_mulLeft_closedAnnulusZero {u : ℂ} (hu : ‖u‖ = 1) (r₀ r₁ : ℝ) :
    BijOn (fun z : ℂ ↦ u * z) (closedAnnulusZero r₀ r₁) (closedAnnulusZero r₀ r₁) :=
  ⟨fun _ hz ↦ by simpa [hu] using hz, (mulLeftLIE u hu).injective.injOn,
    fun w hw ↦ ⟨conj u * w, by simpa [hu] using hw, (mulLeftLIE u hu).right_inv w⟩⟩

private lemma contDiffAt_norm_of_ne_zero {z : ℂ} {n : WithTop ℕ∞} (hz : z ≠ 0) :
    ContDiffAt ℝ n (fun w : ℂ ↦ ‖w‖) z := by
  have hsq_pos : 0 < z.re ^ 2 + z.im ^ 2 := by
    rw [← norm_sq_eq_re_sq_add_im_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hrpow : ContDiffAt ℝ n (fun w : ℂ ↦ (w.re ^ 2 + w.im ^ 2) ^ (1 / 2 : ℝ)) z :=
    (((reCLM.contDiff.pow 2).add (imCLM.contDiff.pow 2)).contDiffAt).rpow_const_of_ne hsq_pos.ne'
  have hfn : (fun w : ℂ ↦ (w.re ^ 2 + w.im ^ 2) ^ (1 / 2 : ℝ)) = fun w : ℂ ↦ ‖w‖ := by
    ext w; rw [← norm_sq_eq_re_sq_add_im_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg w)]
  rwa [hfn] at hrpow

private noncomputable def wirtingerInvCLE {a b : ℂ} (hJ : ‖a‖ ^ 2 - ‖b‖ ^ 2 ≠ 0) :
    ℂ ≃L[ℝ] ℂ where
  toFun v := a * v + b * conj v
  invFun w := (conj a * w - b * conj w) / ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ)
  map_add' u v := by rw [map_add]; ring
  map_smul' c v := by simp only [Complex.real_smul, map_mul, conj_ofReal, RingHom.id_apply]; ring
  left_inv v := by
    dsimp only
    have hid : conj a * (a * v + b * conj v) - b * conj (a * v + b * conj v) =
        ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * v := by
      simp only [map_add, map_mul, conj_conj, ofReal_sub, ofReal_pow]
      calc conj a * (a * v + b * conj v) - b * (conj a * conj v + conj b * v)
          = (a * conj a - b * conj b) * v := by ring
        _ = ((‖a‖ : ℂ) ^ 2 - (‖b‖ : ℂ) ^ 2) * v := by
            rw [mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq]; push_cast; rfl
    rw [hid, mul_div_cancel_left₀ v (ofReal_ne_zero.mpr hJ)]
  right_inv w := by
    set Jc : ℂ := ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ)
    calc a * ((conj a * w - b * conj w) / Jc) + b * conj ((conj a * w - b * conj w) / Jc)
        = (a * (conj a * w - b * conj w) + b * (a * conj w - conj b * w)) / Jc := by
            rw [map_div₀, conj_ofReal, map_sub, map_mul, map_mul, conj_conj, conj_conj]; ring
      _ = ((a * conj a - b * conj b) * w) / Jc := by ring
      _ = (Jc * w) / Jc := by
            congr 2; rw [mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq]; simp [Jc]
      _ = w := mul_div_cancel_left₀ w (ofReal_ne_zero.mpr hJ)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Helpers

/-! ### 2. Admissible annulus homeomorphisms (`IsAnnulusHomeo`) -/

section AnnulusHomeo

/-- The class `ℌ(𝔸₁, 𝔸₂)` of admissible orientation-preserving homeomorphisms `h` from
`closedAnnulusZero 1 r` onto `closedAnnulusZero 1 R` (`1 < r`, `1 < R`) preserving the inner and
outer boundary circles, `C¹` on `openAnnulusZero 1 r`, with `0 ≤ complexJacobian h z` on
`openAnnulusZero 1 r`. -/
def IsAnnulusHomeo (r R : ℝ) (h : ℂ → ℂ) : Prop :=
  1 < r ∧ 1 < R ∧ BijOn h (closedAnnulusZero 1 r) (closedAnnulusZero 1 R) ∧
    ContinuousOn h (closedAnnulusZero 1 r) ∧
    ContinuousOn (invFunOn h (closedAnnulusZero 1 r)) (closedAnnulusZero 1 R) ∧
    MapsTo h (sphere 0 1) (sphere 0 1) ∧ MapsTo h (sphere 0 r) (sphere 0 R) ∧
    ContDiffOn ℝ 1 h (openAnnulusZero 1 r) ∧ ∀ z ∈ openAnnulusZero 1 r, 0 ≤ complexJacobian h z

lemma isAnnulusHomeo_def (r R : ℝ) (h : ℂ → ℂ) :
    IsAnnulusHomeo r R h = (1 < r ∧ 1 < R ∧
      BijOn h (closedAnnulusZero 1 r) (closedAnnulusZero 1 R) ∧
      ContinuousOn h (closedAnnulusZero 1 r) ∧
      ContinuousOn (invFunOn h (closedAnnulusZero 1 r)) (closedAnnulusZero 1 R) ∧
      MapsTo h (sphere 0 1) (sphere 0 1) ∧ MapsTo h (sphere 0 r) (sphere 0 R) ∧
      ContDiffOn ℝ 1 h (openAnnulusZero 1 r) ∧
      ∀ z ∈ openAnnulusZero 1 r, 0 ≤ complexJacobian h z) := rfl

@[simp, grind =] lemma isAnnulusHomeo_iff {r R : ℝ} {h : ℂ → ℂ} :
    IsAnnulusHomeo r R h ↔ 1 < r ∧ 1 < R ∧
      BijOn h (closedAnnulusZero 1 r) (closedAnnulusZero 1 R) ∧
      ContinuousOn h (closedAnnulusZero 1 r) ∧
      ContinuousOn (invFunOn h (closedAnnulusZero 1 r)) (closedAnnulusZero 1 R) ∧
      MapsTo h (sphere 0 1) (sphere 0 1) ∧ MapsTo h (sphere 0 r) (sphere 0 R) ∧
      ContDiffOn ℝ 1 h (openAnnulusZero 1 r) ∧
      ∀ z ∈ openAnnulusZero 1 r, 0 ≤ complexJacobian h z := Iff.rfl

variable {r R : ℝ} {h : ℂ → ℂ}

/-- Domain outer radius bound `1 < r` for `IsAnnulusHomeo r R h`. -/
theorem IsAnnulusHomeo.one_lt_left (hh : IsAnnulusHomeo r R h) : 1 < r := hh.1
/-- Target outer radius bound `1 < R` for `IsAnnulusHomeo r R h`. -/
theorem IsAnnulusHomeo.one_lt_right (hh : IsAnnulusHomeo r R h) : 1 < R := hh.2.1
/-- Closed-annulus bijectivity for `IsAnnulusHomeo r R h`. -/
theorem IsAnnulusHomeo.bijOn_closedAnnulusZero (hh : IsAnnulusHomeo r R h) :
    BijOn h (closedAnnulusZero 1 r) (closedAnnulusZero 1 R) := hh.2.2.1
/-- Closed-annulus continuity for `IsAnnulusHomeo r R h`. -/
theorem IsAnnulusHomeo.continuousOn (hh : IsAnnulusHomeo r R h) :
    ContinuousOn h (closedAnnulusZero 1 r) := hh.2.2.2.1
/-- Continuity of `Function.invFunOn h (closedAnnulusZero 1 r)` on `closedAnnulusZero 1 R`. -/
theorem IsAnnulusHomeo.continuousOn_invFunOn (hh : IsAnnulusHomeo r R h) :
    ContinuousOn (invFunOn h (closedAnnulusZero 1 r)) (closedAnnulusZero 1 R) := hh.2.2.2.2.1
/-- Inner unit-circle preservation for `IsAnnulusHomeo r R h`. -/
theorem IsAnnulusHomeo.mapsTo_sphere_one (hh : IsAnnulusHomeo r R h) :
    MapsTo h (sphere 0 1) (sphere 0 1) := hh.2.2.2.2.2.1
/-- Outer boundary circle preservation for `IsAnnulusHomeo r R h`. -/
theorem IsAnnulusHomeo.mapsTo_sphere (hh : IsAnnulusHomeo r R h) :
    MapsTo h (sphere 0 r) (sphere 0 R) := hh.2.2.2.2.2.2.1
/-- `C¹` regularity on `openAnnulusZero 1 r` for `IsAnnulusHomeo r R h`. -/
theorem IsAnnulusHomeo.contDiffOn_openAnnulusZero (hh : IsAnnulusHomeo r R h) :
    ContDiffOn ℝ 1 h (openAnnulusZero 1 r) := hh.2.2.2.2.2.2.2.1
/-- Nonnegative complex Jacobian on `openAnnulusZero 1 r` for `IsAnnulusHomeo r R h`. -/
theorem IsAnnulusHomeo.complexJacobian_nonneg (hh : IsAnnulusHomeo r R h) :
    ∀ z ∈ openAnnulusZero 1 r, 0 ≤ complexJacobian h z := hh.2.2.2.2.2.2.2.2

/-- Constructor deriving continuity of `invFunOn` automatically from compactness. -/
theorem IsAnnulusHomeo.mk_of_continuousOn (hr : 1 < r) (hR : 1 < R)
    (hbij : BijOn h (closedAnnulusZero 1 r) (closedAnnulusZero 1 R))
    (hcont : ContinuousOn h (closedAnnulusZero 1 r))
    (hs1 : MapsTo h (sphere 0 1) (sphere 0 1)) (hsr : MapsTo h (sphere 0 r) (sphere 0 R))
    (hcd : ContDiffOn ℝ 1 h (openAnnulusZero 1 r))
    (hJ : ∀ z ∈ openAnnulusZero 1 r, 0 ≤ complexJacobian h z) :
    IsAnnulusHomeo r R h :=
  ⟨hr, hR, hbij, hcont,
    continuousOn_invFunOn_of_bijOn_compact (isCompact_closedAnnulusZero 1 r) hbij hcont,
    hs1, hsr, hcd, hJ⟩

/-- Every admissible annulus homeomorphism maps `openAnnulusZero 1 r` bijectively onto
`openAnnulusZero 1 R`, proved via Brouwer's invariance of domain. -/
theorem IsAnnulusHomeo.bijOn_openAnnulusZero (hh : IsAnnulusHomeo r R h) :
    BijOn h (openAnnulusZero 1 r) (openAnnulusZero 1 R) := by
  have hsub₁ := openAnnulusZero_subset_closedAnnulusZero 1 r
  have hsub₂ := openAnnulusZero_subset_closedAnnulusZero 1 R
  have hinj : InjOn h (openAnnulusZero 1 r) := hh.bijOn_closedAnnulusZero.injOn.mono hsub₁
  have himg_open : IsOpen (h '' openAnnulusZero 1 r) :=
    isOpen_image_of_continuousOn_injOn (isOpen_openAnnulusZero 1 r)
      (hh.continuousOn.mono hsub₁) hinj
  have hmaps : MapsTo h (openAnnulusZero 1 r) (openAnnulusZero 1 R) := fun z hz ↦ by
    rw [← interior_closedAnnulusZero zero_lt_one R]
    have hsub_img : h '' openAnnulusZero 1 r ⊆ closedAnnulusZero 1 R := by
      rintro _ ⟨u, hu, rfl⟩; exact hh.bijOn_closedAnnulusZero.mapsTo (hsub₁ hu)
    exact interior_maximal hsub_img himg_open ⟨z, hz, rfl⟩
  let g := invFunOn h (closedAnnulusZero 1 r)
  have hbij_g : BijOn g (closedAnnulusZero 1 R) (closedAnnulusZero 1 r) :=
    hh.bijOn_closedAnnulusZero.invOn_invFunOn.symm.bijOn
      hh.bijOn_closedAnnulusZero.surjOn.mapsTo_invFunOn hh.bijOn_closedAnnulusZero.mapsTo
  have hg_open : IsOpen (g '' openAnnulusZero 1 R) :=
    isOpen_image_of_continuousOn_injOn (isOpen_openAnnulusZero 1 R)
      (hh.continuousOn_invFunOn.mono hsub₂) (hbij_g.injOn.mono hsub₂)
  refine ⟨hmaps, hinj, fun w hw ↦ ?_⟩
  have hgw : g w ∈ openAnnulusZero 1 r := by
    rw [← interior_closedAnnulusZero zero_lt_one r]
    have hsub_g : g '' openAnnulusZero 1 R ⊆ closedAnnulusZero 1 r := by
      rintro _ ⟨v, hv, rfl⟩; exact hbij_g.mapsTo (hsub₂ hv)
    exact interior_maximal hsub_g hg_open ⟨w, hw, rfl⟩
  exact ⟨g w, hgw, hh.bijOn_closedAnnulusZero.invOn_invFunOn.2 (hsub₂ hw)⟩

/-- Every admissible annulus homeomorphism maps `openAnnulusZero 1 r` into `openAnnulusZero 1 R`. -/
theorem IsAnnulusHomeo.mapsTo_openAnnulusZero (hh : IsAnnulusHomeo r R h) :
    MapsTo h (openAnnulusZero 1 r) (openAnnulusZero 1 R) := hh.bijOn_openAnnulusZero.mapsTo

/-- Bijectivity of `Function.invFunOn h (closedAnnulusZero 1 r)` on closed annuli. -/
theorem IsAnnulusHomeo.bijOn_invFunOn_closedAnnulusZero (hh : IsAnnulusHomeo r R h) :
    BijOn (invFunOn h (closedAnnulusZero 1 r)) (closedAnnulusZero 1 R) (closedAnnulusZero 1 r) :=
  hh.bijOn_closedAnnulusZero.invOn_invFunOn.symm.bijOn
    hh.bijOn_closedAnnulusZero.surjOn.mapsTo_invFunOn hh.bijOn_closedAnnulusZero.mapsTo

/-- Bijectivity of `Function.invFunOn h (closedAnnulusZero 1 r)` on open annuli. -/
theorem IsAnnulusHomeo.bijOn_invFunOn_openAnnulusZero (hh : IsAnnulusHomeo r R h) :
    BijOn (invFunOn h (closedAnnulusZero 1 r)) (openAnnulusZero 1 R) (openAnnulusZero 1 r) := by
  have hinv := hh.bijOn_closedAnnulusZero.invOn_invFunOn
  have hmaps : MapsTo (invFunOn h (closedAnnulusZero 1 r))
      (openAnnulusZero 1 R) (openAnnulusZero 1 r) := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hh.bijOn_openAnnulusZero.surjOn hw
    rwa [hinv.1 (openAnnulusZero_subset_closedAnnulusZero 1 r hz)]
  refine ⟨hmaps, hh.bijOn_invFunOn_closedAnnulusZero.injOn.mono
    (openAnnulusZero_subset_closedAnnulusZero 1 R), fun z hz ↦
    ⟨h z, hh.mapsTo_openAnnulusZero hz, hinv.1 (openAnnulusZero_subset_closedAnnulusZero 1 r hz)⟩⟩

/-- `Function.invFunOn h (closedAnnulusZero 1 r)` preserves `sphere 0 1`. -/
theorem IsAnnulusHomeo.mapsTo_invFunOn_sphere_one (hh : IsAnnulusHomeo r R h) :
    MapsTo (invFunOn h (closedAnnulusZero 1 r)) (sphere 0 1) (sphere 0 1) := by
  intro w hw
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hw_mem : w ∈ closedAnnulusZero 1 R := ⟨hw_norm.ge, hw_norm.le.trans hh.one_lt_right.le⟩
  set z := invFunOn h (closedAnnulusZero 1 r) w
  have hz_mem : z ∈ closedAnnulusZero 1 r := hh.bijOn_invFunOn_closedAnnulusZero.mapsTo hw_mem
  have hhz : h z = w := hh.bijOn_closedAnnulusZero.invOn_invFunOn.2 hw_mem
  rw [mem_sphere_zero_iff_norm]
  rcases eq_or_lt_of_le hz_mem.1 with h1 | hgt
  · exact h1.symm
  · rcases eq_or_lt_of_le hz_mem.2 with hr_eq | hlt
    · linarith [hh.one_lt_right,
        mem_sphere_zero_iff_norm.mp (hhz ▸ hh.mapsTo_sphere (mem_sphere_zero_iff_norm.mpr hr_eq))]
    · linarith [(hhz ▸ hh.mapsTo_openAnnulusZero ⟨hgt, hlt⟩ : w ∈ openAnnulusZero 1 R).1]

/-- `Function.invFunOn h (closedAnnulusZero 1 r)` maps `sphere 0 R` into `sphere 0 r`. -/
theorem IsAnnulusHomeo.mapsTo_invFunOn_sphere (hh : IsAnnulusHomeo r R h) :
    MapsTo (invFunOn h (closedAnnulusZero 1 r)) (sphere 0 R) (sphere 0 r) := by
  intro w hw
  have hw_norm : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hw
  have hw_mem : w ∈ closedAnnulusZero 1 R := ⟨hh.one_lt_right.le.trans hw_norm.ge, hw_norm.le⟩
  set z := invFunOn h (closedAnnulusZero 1 r) w
  have hz_mem : z ∈ closedAnnulusZero 1 r := hh.bijOn_invFunOn_closedAnnulusZero.mapsTo hw_mem
  have hhz : h z = w := hh.bijOn_closedAnnulusZero.invOn_invFunOn.2 hw_mem
  rw [mem_sphere_zero_iff_norm]
  rcases eq_or_lt_of_le hz_mem.2 with hr_eq | hlt
  · exact hr_eq
  · rcases eq_or_lt_of_le hz_mem.1 with h1 | hgt
    · linarith [hh.one_lt_right, mem_sphere_zero_iff_norm.mp
        (hhz ▸ hh.mapsTo_sphere_one (mem_sphere_zero_iff_norm.mpr h1.symm))]
    · linarith [(hhz ▸ hh.mapsTo_openAnnulusZero ⟨hgt, hlt⟩ : w ∈ openAnnulusZero 1 R).2]

/-- Local left-inverse germ identity `invFunOn h (closedAnnulusZero 1 r) ∘ h =ᶠ[𝓝 z] id`. -/
theorem IsAnnulusHomeo.eventuallyEq_invFunOn_comp (hh : IsAnnulusHomeo r R h) {z : ℂ}
    (hz : z ∈ openAnnulusZero 1 r) : invFunOn h (closedAnnulusZero 1 r) ∘ h =ᶠ[𝓝 z] id := by
  filter_upwards [(isOpen_openAnnulusZero 1 r).mem_nhds hz] with u hu
  exact hh.bijOn_closedAnnulusZero.invOn_invFunOn.1
    (openAnnulusZero_subset_closedAnnulusZero 1 r hu)

/-- Local right-inverse germ identity `h ∘ invFunOn h (closedAnnulusZero 1 r) =ᶠ[𝓝 w] id`. -/
theorem IsAnnulusHomeo.eventuallyEq_comp_invFunOn (hh : IsAnnulusHomeo r R h) {w : ℂ}
    (hw : w ∈ openAnnulusZero 1 R) : h ∘ invFunOn h (closedAnnulusZero 1 r) =ᶠ[𝓝 w] id := by
  filter_upwards [(isOpen_openAnnulusZero 1 R).mem_nhds hw] with y hy
  exact hh.bijOn_closedAnnulusZero.invOn_invFunOn.2
    (openAnnulusZero_subset_closedAnnulusZero 1 R hy)

/-- Nonvanishing `h z ≠ 0` at every `z ∈ closedAnnulusZero 1 r` for `IsAnnulusHomeo r R h`. -/
theorem IsAnnulusHomeo.ne_zero_of_mem_closedAnnulusZero (hh : IsAnnulusHomeo r R h) {z : ℂ}
    (hz : z ∈ closedAnnulusZero 1 r) : h z ≠ 0 :=
  ne_zero_of_mem_closedAnnulusZero_pos zero_lt_one (hh.bijOn_closedAnnulusZero.mapsTo hz)

/-- Nonvanishing `h z ≠ 0` at every `z ∈ openAnnulusZero 1 r` for `IsAnnulusHomeo r R h`. -/
theorem IsAnnulusHomeo.ne_zero_of_mem_openAnnulusZero (hh : IsAnnulusHomeo r R h) {z : ℂ}
    (hz : z ∈ openAnnulusZero 1 r) : h z ≠ 0 :=
  hh.ne_zero_of_mem_closedAnnulusZero (openAnnulusZero_subset_closedAnnulusZero 1 r hz)

/-- Pointwise `C¹` regularity `ContDiffAt ℝ 1 h z` at `z ∈ openAnnulusZero 1 r`. -/
theorem IsAnnulusHomeo.contDiffAt (hh : IsAnnulusHomeo r R h) {z : ℂ}
    (hz : z ∈ openAnnulusZero 1 r) : ContDiffAt ℝ 1 h z :=
  hh.contDiffOn_openAnnulusZero.contDiffAt ((isOpen_openAnnulusZero 1 r).mem_nhds hz)

/-- Real differentiability on `openAnnulusZero 1 r` for `IsAnnulusHomeo r R h`. -/
theorem IsAnnulusHomeo.differentiableOn_openAnnulusZero (hh : IsAnnulusHomeo r R h) :
    DifferentiableOn ℝ h (openAnnulusZero 1 r) :=
  hh.contDiffOn_openAnnulusZero.differentiableOn one_ne_zero

/-- Pointwise real differentiability `DifferentiableAt ℝ h z` at `z ∈ openAnnulusZero 1 r`. -/
theorem IsAnnulusHomeo.differentiableAt (hh : IsAnnulusHomeo r R h) {z : ℂ}
    (hz : z ∈ openAnnulusZero 1 r) : DifferentiableAt ℝ h z :=
  (hh.contDiffAt hz).differentiableAt one_ne_zero

private lemma IsAnnulusHomeo.continuousOn_fderiv_openAnnulusZero (hh : IsAnnulusHomeo r R h) :
    ContinuousOn (fderiv ℝ h) (openAnnulusZero 1 r) :=
  (hh.contDiffOn_openAnnulusZero.continuousOn_fderivWithin
    (isOpen_openAnnulusZero 1 r).uniqueDiffOn le_rfl).congr fun _ hz ↦
      (fderivWithin_of_isOpen (isOpen_openAnnulusZero 1 r) hz).symm

/-- Continuity of `polarNormalDeriv h` on `openAnnulusZero 1 r` for `IsAnnulusHomeo r R h`. -/
theorem IsAnnulusHomeo.continuousOn_polarNormalDeriv (hh : IsAnnulusHomeo r R h) :
    ContinuousOn (polarNormalDeriv h) (openAnnulusZero 1 r) :=
  hh.continuousOn_fderiv_openAnnulusZero.clm_apply <|
    continuousOn_id.div (continuous_ofReal.comp continuous_norm).continuousOn fun _ hz ↦
      ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (ne_zero_of_mem_openAnnulusZero_pos zero_le_one hz))

/-- Continuity of `polarTangentialDeriv h` on `openAnnulusZero 1 r` for `IsAnnulusHomeo r R h`. -/
theorem IsAnnulusHomeo.continuousOn_polarTangentialDeriv (hh : IsAnnulusHomeo r R h) :
    ContinuousOn (polarTangentialDeriv h) (openAnnulusZero 1 r) :=
  hh.continuousOn_fderiv_openAnnulusZero.clm_apply <| continuousOn_const.mul <|
    continuousOn_id.div (continuous_ofReal.comp continuous_norm).continuousOn fun _ hz ↦
      ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (ne_zero_of_mem_openAnnulusZero_pos zero_le_one hz))

/-- Continuity of `complexJacobian h` on `openAnnulusZero 1 r` for `IsAnnulusHomeo r R h`. -/
theorem IsAnnulusHomeo.continuousOn_complexJacobian (hh : IsAnnulusHomeo r R h) :
    ContinuousOn (complexJacobian h) (openAnnulusZero 1 r) :=
  (continuous_im.comp_continuousOn ((continuous_star.comp_continuousOn
    hh.continuousOn_polarNormalDeriv).mul hh.continuousOn_polarTangentialDeriv)).congr fun _ hz ↦
      complexJacobian_eq_im_conj_polarNormalDeriv_mul_polarTangentialDeriv h
        (ne_zero_of_mem_openAnnulusZero_pos zero_le_one hz)

/-- Closure of `IsAnnulusHomeo` under post-rotation `z ↦ exp(β * I) * h z`. -/
theorem IsAnnulusHomeo.rotate (hh : IsAnnulusHomeo r R h) (β : ℝ) :
    IsAnnulusHomeo r R (fun z ↦ exp ((β : ℂ) * I) * h z) := by
  have hu : ‖exp ((β : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I β
  refine IsAnnulusHomeo.mk_of_continuousOn hh.one_lt_left hh.one_lt_right
    ((bijOn_mulLeft_closedAnnulusZero hu 1 R).comp hh.bijOn_closedAnnulusZero)
    (continuousOn_const.mul hh.continuousOn)
    (fun z hz ↦ by
      rw [mem_sphere_zero_iff_norm, norm_mul, hu, one_mul]
      exact mem_sphere_zero_iff_norm.mp (hh.mapsTo_sphere_one hz))
    (fun z hz ↦ by
      rw [mem_sphere_zero_iff_norm, norm_mul, hu, one_mul]
      exact mem_sphere_zero_iff_norm.mp (hh.mapsTo_sphere hz))
    (contDiffOn_const.mul hh.contDiffOn_openAnnulusZero) fun z hz ↦ ?_
  rw [complexJacobian_const_mul, hu, one_pow, one_mul]; exact hh.complexJacobian_nonneg z hz

/-- Closure of `IsAnnulusHomeo` under pre-rotation `z ↦ h (exp(β * I) * z)`. -/
theorem IsAnnulusHomeo.comp_rotate (hh : IsAnnulusHomeo r R h) (β : ℝ) :
    IsAnnulusHomeo r R (fun z ↦ h (exp ((β : ℂ) * I) * z)) := by
  have hu : ‖exp ((β : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I β
  have hmaps_open : MapsTo (fun z : ℂ ↦ exp ((β : ℂ) * I) * z)
      (openAnnulusZero 1 r) (openAnnulusZero 1 r) := fun _ hz ↦ by simpa [hu] using hz
  refine IsAnnulusHomeo.mk_of_continuousOn hh.one_lt_left hh.one_lt_right
    (hh.bijOn_closedAnnulusZero.comp (bijOn_mulLeft_closedAnnulusZero hu 1 r))
    (hh.continuousOn.comp (continuousOn_const.mul continuousOn_id)
      (bijOn_mulLeft_closedAnnulusZero hu 1 r).mapsTo)
    (fun z hz ↦ hh.mapsTo_sphere_one <| by
      rw [mem_sphere_zero_iff_norm, norm_mul, hu, one_mul]; exact mem_sphere_zero_iff_norm.mp hz)
    (fun z hz ↦ hh.mapsTo_sphere <| by
      rw [mem_sphere_zero_iff_norm, norm_mul, hu, one_mul]; exact mem_sphere_zero_iff_norm.mp hz)
    (hh.contDiffOn_openAnnulusZero.comp (contDiffOn_const.mul contDiffOn_id) hmaps_open)
    fun z hz ↦ ?_
  rw [complexJacobian_comp_mul_left hu]; exact hh.complexJacobian_nonneg _ (hmaps_open hz)

end AnnulusHomeo

/-! ### 3. Admissible annulus diffeomorphisms (`IsAnnulusDiffeo`) -/

section AnnulusDiffeo

/-- The class `𝔉(𝔸₁, 𝔸₂)` of admissible orientation-preserving annulus diffeomorphisms: maps in
`IsAnnulusHomeo r R h` whose complex Jacobian is strictly positive on `openAnnulusZero 1 r`. -/
def IsAnnulusDiffeo (r R : ℝ) (h : ℂ → ℂ) : Prop :=
  IsAnnulusHomeo r R h ∧ ∀ z ∈ openAnnulusZero 1 r, 0 < complexJacobian h z

lemma isAnnulusDiffeo_def (r R : ℝ) (h : ℂ → ℂ) :
    IsAnnulusDiffeo r R h =
      (IsAnnulusHomeo r R h ∧ ∀ z ∈ openAnnulusZero 1 r, 0 < complexJacobian h z) := rfl

@[simp, grind =] lemma isAnnulusDiffeo_iff {r R : ℝ} {h : ℂ → ℂ} :
    IsAnnulusDiffeo r R h ↔
      IsAnnulusHomeo r R h ∧ ∀ z ∈ openAnnulusZero 1 r, 0 < complexJacobian h z := Iff.rfl

variable {r R : ℝ} {h : ℂ → ℂ}

/-- Underlying `IsAnnulusHomeo` witness of `IsAnnulusDiffeo r R h`. -/
theorem IsAnnulusDiffeo.isAnnulusHomeo (hd : IsAnnulusDiffeo r R h) : IsAnnulusHomeo r R h := hd.1
/-- Strict positivity of `complexJacobian h z` on `openAnnulusZero 1 r` for `IsAnnulusDiffeo`. -/
theorem IsAnnulusDiffeo.complexJacobian_pos (hd : IsAnnulusDiffeo r R h) :
    ∀ z ∈ openAnnulusZero 1 r, 0 < complexJacobian h z := hd.2

/-- Closure of `IsAnnulusDiffeo` under inversion: if `IsAnnulusDiffeo r R h`, then
`Function.invFunOn h (closedAnnulusZero 1 r)` belongs to `IsAnnulusDiffeo R r`, proved via the `C¹`
inverse function theorem (`ContDiffAt.to_localInverse`) and `complexJacobian_mul_inv_eq_one`. -/
theorem IsAnnulusDiffeo.invFunOn (hd : IsAnnulusDiffeo r R h) :
    IsAnnulusDiffeo R r (Function.invFunOn h (closedAnnulusZero 1 r)) := by
  have hh := hd.isAnnulusHomeo
  set g := Function.invFunOn h (closedAnnulusZero 1 r)
  have hg_local : ∀ w ∈ openAnnulusZero 1 R, ContDiffAt ℝ 1 g w ∧ 0 < complexJacobian g w := by
    intro w hw
    set z := g w
    have hz : z ∈ openAnnulusZero 1 r := hh.bijOn_invFunOn_openAnnulusZero.mapsTo hw
    have hzw : h z = w :=
      hh.bijOn_closedAnnulusZero.invOn_invFunOn.2 (openAnnulusZero_subset_closedAnnulusZero 1 R hw)
    have hJz : 0 < complexJacobian h z := hd.complexJacobian_pos z hz
    have hcd_z : ContDiffAt ℝ 1 h z := hh.contDiffAt hz
    have hdiff_z : DifferentiableAt ℝ h z := hh.differentiableAt hz
    let Lz : ℂ ≃L[ℝ] ℂ :=
      wirtingerInvCLE (a := planarWirtingerDeriv h z) (b := planarWirtingerDerivBar h z)
        (by rw [← complexJacobian_apply]; exact hJz.ne')
    have hLz_eq : (Lz : ℂ →L[ℝ] ℂ) = fderiv ℝ h z :=
      ContinuousLinearMap.ext fun v ↦
        (fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar h z v).symm
    have hfdz : HasFDerivAt h (Lz : ℂ →L[ℝ] ℂ) z := hLz_eq ▸ hdiff_z.hasFDerivAt
    let e : OpenPartialHomeomorph ℂ ℂ := hcd_z.toOpenPartialHomeomorph h hfdz one_ne_zero
    have he_coe : (e : ℂ → ℂ) = h := hcd_z.toOpenPartialHomeomorph_coe hfdz one_ne_zero
    have hz_src : z ∈ e.source := hcd_z.mem_toOpenPartialHomeomorph_source hfdz one_ne_zero
    have hw_tgt : w ∈ e.target :=
      hzw ▸ hcd_z.image_mem_toOpenPartialHomeomorph_target hfdz one_ne_zero
    have hcd_loc : ContDiffAt ℝ 1 e.symm w := hzw ▸ hcd_z.to_localInverse hfdz one_ne_zero
    have hg_contAt : ContinuousAt g w :=
      hh.continuousOn_invFunOn.continuousAt (Filter.mem_of_superset
        ((isOpen_openAnnulusZero 1 R).mem_nhds hw) (openAnnulusZero_subset_closedAnnulusZero 1 R))
    have hev : g =ᶠ[𝓝 w] e.symm := by
      filter_upwards [hg_contAt.preimage_mem_nhds (e.open_source.mem_nhds hz_src),
        (isOpen_openAnnulusZero 1 R).mem_nhds hw, e.open_target.mem_nhds hw_tgt] with y hy_src
          hy_ann _
      have hgy_eq : e (g y) = y := he_coe ▸ hh.bijOn_closedAnnulusZero.invOn_invFunOn.2
        (openAnnulusZero_subset_closedAnnulusZero 1 R hy_ann)
      exact (e.left_inv hy_src).symm.trans (congrArg e.symm hgy_eq)
    have hcd_gw : ContDiffAt ℝ 1 g w := hcd_loc.congr_of_eventuallyEq hev
    have hmul_one := complexJacobian_mul_inv_eq_one (hh.eventuallyEq_invFunOn_comp hz)
      hdiff_z (hzw.symm ▸ hcd_gw.differentiableAt one_ne_zero)
    rw [hzw] at hmul_one
    exact ⟨hcd_gw, pos_of_mul_pos_right (hmul_one.symm ▸ zero_lt_one) hJz.le⟩
  exact ⟨IsAnnulusHomeo.mk_of_continuousOn hh.one_lt_right hh.one_lt_left
    hh.bijOn_invFunOn_closedAnnulusZero hh.continuousOn_invFunOn
    hh.mapsTo_invFunOn_sphere_one hh.mapsTo_invFunOn_sphere
    (fun w hw ↦ (hg_local w hw).1.contDiffWithinAt)
    (fun w hw ↦ (hg_local w hw).2.le), fun w hw ↦ (hg_local w hw).2⟩

/-- Pointwise inverse Jacobian formula on `openAnnulusZero 1 r` for `IsAnnulusDiffeo r R h`. -/
theorem IsAnnulusDiffeo.complexJacobian_invFunOn_eq (hd : IsAnnulusDiffeo r R h) {z : ℂ}
    (hz : z ∈ openAnnulusZero 1 r) :
    complexJacobian (Function.invFunOn h (closedAnnulusZero 1 r)) (h z) =
      (complexJacobian h z)⁻¹ :=
  eq_inv_of_mul_eq_one_right <| complexJacobian_mul_inv_eq_one
    (hd.isAnnulusHomeo.eventuallyEq_invFunOn_comp hz) (hd.isAnnulusHomeo.differentiableAt hz)
    (hd.invFunOn.isAnnulusHomeo.differentiableAt (hd.isAnnulusHomeo.mapsTo_openAnnulusZero hz))

/-- Closure of `IsAnnulusDiffeo` under post-rotation `z ↦ exp(β * I) * h z`. -/
theorem IsAnnulusDiffeo.rotate (hd : IsAnnulusDiffeo r R h) (β : ℝ) :
    IsAnnulusDiffeo r R (fun z ↦ exp ((β : ℂ) * I) * h z) :=
  ⟨hd.isAnnulusHomeo.rotate β, fun z hz ↦ by
    rw [complexJacobian_const_mul, norm_exp_ofReal_mul_I, one_pow, one_mul]
    exact hd.complexJacobian_pos z hz⟩

/-- Closure of `IsAnnulusDiffeo` under pre-rotation `z ↦ h (exp(β * I) * z)`. -/
theorem IsAnnulusDiffeo.comp_rotate (hd : IsAnnulusDiffeo r R h) (β : ℝ) :
    IsAnnulusDiffeo r R (fun z ↦ h (exp ((β : ℂ) * I) * z)) := by
  have hu : ‖exp ((β : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I β
  exact ⟨hd.isAnnulusHomeo.comp_rotate β, fun z hz ↦ by
    rw [complexJacobian_comp_mul_left hu]; exact hd.complexJacobian_pos _ (by simpa [hu] using hz)⟩

end AnnulusDiffeo

/-! ### 4. Weighted combined energy and weighted combined distortion -/

section EnergyAndDistortion

/-- Pointwise density `(a ^ 2 * ‖h_N(z)‖ ^ 2 + b ^ 2 * ‖h_T(z)‖ ^ 2) / ‖h z‖ ^ (2 * lam)` of the
weighted combined energy `𝔼_λ[h]` (`(1.8)`). -/
noncomputable def weightedCombinedEnergyDensity (a b lam : ℝ) (h : ℂ → ℂ) (z : ℂ) : ℝ :=
  (a ^ 2 * ‖polarNormalDeriv h z‖ ^ 2 + b ^ 2 * ‖polarTangentialDeriv h z‖ ^ 2) / ‖h z‖ ^ (2 * lam)
lemma weightedCombinedEnergyDensity_def (a b lam : ℝ) (h : ℂ → ℂ) :
    weightedCombinedEnergyDensity a b lam h = fun z ↦
      (a ^ 2 * ‖polarNormalDeriv h z‖ ^ 2 + b ^ 2 * ‖polarTangentialDeriv h z‖ ^ 2) /
        ‖h z‖ ^ (2 * lam) := rfl
@[grind =] lemma weightedCombinedEnergyDensity_apply (a b lam : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    weightedCombinedEnergyDensity a b lam h z =
      (a ^ 2 * ‖polarNormalDeriv h z‖ ^ 2 + b ^ 2 * ‖polarTangentialDeriv h z‖ ^ 2) /
        ‖h z‖ ^ (2 * lam) := rfl

/-- Real Bochner integral defining the weighted combined energy `𝔼_λ[h]` (`(1.8)`). -/
noncomputable def weightedCombinedEnergy (a b lam r : ℝ) (h : ℂ → ℂ) : ℝ :=
  ∫ z in openAnnulusZero 1 r, weightedCombinedEnergyDensity a b lam h z
lemma weightedCombinedEnergy_def (a b lam r : ℝ) (h : ℂ → ℂ) :
    weightedCombinedEnergy a b lam r h =
      ∫ z in openAnnulusZero 1 r, weightedCombinedEnergyDensity a b lam h z := rfl

/-- Extended-nonnegative Lebesgue integral of the weighted combined energy `𝔼_λ[h]`. -/
noncomputable def weightedCombinedEnergyENNReal (a b lam r : ℝ) (h : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in openAnnulusZero 1 r, ENNReal.ofReal (weightedCombinedEnergyDensity a b lam h z)
lemma weightedCombinedEnergyENNReal_def (a b lam r : ℝ) (h : ℂ → ℂ) :
    weightedCombinedEnergyENNReal a b lam r h =
      ∫⁻ z in openAnnulusZero 1 r, ENNReal.ofReal (weightedCombinedEnergyDensity a b lam h z) :=
  rfl

/-- Pointwise branch-cut-free density `(a ^ 2 * targetAngularGradSq h z +
b ^ 2 * normGradNormSq h z) / (complexJacobian h z * ‖z‖ ^ (2 * lam))` of `𝕂_λ[h]` (`(4.1)`). -/
noncomputable def weightedCombinedDistortionDensity (a b lam : ℝ) (h : ℂ → ℂ) (z : ℂ) : ℝ :=
  (a ^ 2 * targetAngularGradSq h z + b ^ 2 * normGradNormSq h z) /
    (complexJacobian h z * ‖z‖ ^ (2 * lam))
lemma weightedCombinedDistortionDensity_def (a b lam : ℝ) (h : ℂ → ℂ) :
    weightedCombinedDistortionDensity a b lam h = fun z ↦
      (a ^ 2 * targetAngularGradSq h z + b ^ 2 * normGradNormSq h z) /
        (complexJacobian h z * ‖z‖ ^ (2 * lam)) := rfl
@[grind =] lemma weightedCombinedDistortionDensity_apply (a b lam : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    weightedCombinedDistortionDensity a b lam h z =
      (a ^ 2 * targetAngularGradSq h z + b ^ 2 * normGradNormSq h z) /
        (complexJacobian h z * ‖z‖ ^ (2 * lam)) := rfl

/-- Real Bochner integral defining the weighted combined distortion `𝕂_λ[h]` (`(4.1)`). -/
noncomputable def weightedCombinedDistortion (a b lam r : ℝ) (h : ℂ → ℂ) : ℝ :=
  ∫ z in openAnnulusZero 1 r, weightedCombinedDistortionDensity a b lam h z
lemma weightedCombinedDistortion_def (a b lam r : ℝ) (h : ℂ → ℂ) :
    weightedCombinedDistortion a b lam r h =
      ∫ z in openAnnulusZero 1 r, weightedCombinedDistortionDensity a b lam h z := rfl

/-- Extended-nonnegative Lebesgue integral of the weighted combined distortion `𝕂_λ[h]`. -/
noncomputable def weightedCombinedDistortionENNReal (a b lam r : ℝ) (h : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in openAnnulusZero 1 r, ENNReal.ofReal (weightedCombinedDistortionDensity a b lam h z)
lemma weightedCombinedDistortionENNReal_def (a b lam r : ℝ) (h : ℂ → ℂ) :
    weightedCombinedDistortionENNReal a b lam r h =
      ∫⁻ z in openAnnulusZero 1 r,
        ENNReal.ofReal (weightedCombinedDistortionDensity a b lam h z) := rfl

/-- Unconditional pointwise nonnegativity of `weightedCombinedEnergyDensity`. -/
theorem weightedCombinedEnergyDensity_nonneg (a b lam : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    0 ≤ weightedCombinedEnergyDensity a b lam h z :=
  div_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Unconditional nonnegativity of `weightedCombinedEnergy`. -/
theorem weightedCombinedEnergy_nonneg (a b lam r : ℝ) (h : ℂ → ℂ) :
    0 ≤ weightedCombinedEnergy a b lam r h :=
  integral_nonneg fun z ↦ weightedCombinedEnergyDensity_nonneg a b lam h z

/-- Pointwise nonnegativity of `weightedCombinedDistortionDensity` for `0 ≤ complexJacobian h z`. -/
theorem weightedCombinedDistortionDensity_nonneg (a b lam : ℝ) {h : ℂ → ℂ} {z : ℂ}
    (hJ : 0 ≤ complexJacobian h z) : 0 ≤ weightedCombinedDistortionDensity a b lam h z := by
  have := targetAngularGradSq_nonneg h z; have := normGradNormSq_nonneg h z
  exact div_nonneg (by positivity) (mul_nonneg hJ (Real.rpow_nonneg (norm_nonneg _) _))

/-- Nonnegativity of `weightedCombinedDistortion` under nonnegative Jacobian on the annulus. -/
theorem weightedCombinedDistortion_nonneg (a b lam r : ℝ) {h : ℂ → ℂ}
    (hJ : ∀ z ∈ openAnnulusZero 1 r, 0 ≤ complexJacobian h z) :
    0 ≤ weightedCombinedDistortion a b lam r h :=
  setIntegral_nonneg (measurableSet_openAnnulusZero 1 r) fun _ hz ↦
    weightedCombinedDistortionDensity_nonneg a b lam (hJ _ hz)

/-- Borel measurability of `weightedCombinedEnergyDensity a b lam h` for measurable `h`. -/
theorem measurable_weightedCombinedEnergyDensity (a b lam : ℝ) {h : ℂ → ℂ} (hh : Measurable h) :
    Measurable (weightedCombinedEnergyDensity a b lam h) :=
  (((measurable_const.mul ((measurable_polarNormalDeriv h).norm.pow_const 2)).add
    (measurable_const.mul ((measurable_polarTangentialDeriv h).norm.pow_const 2))).div
    (hh.norm.pow_const (2 * lam)))

/-- Borel measurability of `weightedCombinedDistortionDensity a b lam h` for measurable `h`. -/
theorem measurable_weightedCombinedDistortionDensity (a b lam : ℝ) {h : ℂ → ℂ}
    (hh : Measurable h) : Measurable (weightedCombinedDistortionDensity a b lam h) :=
  ((measurable_const.mul (measurable_targetAngularGradSq hh)).add
    (measurable_const.mul (measurable_normGradNormSq hh))).div
    ((measurable_complexJacobian h).mul (measurable_norm.pow_const (2 * lam)))

/-- Continuity of `weightedCombinedEnergyDensity a b lam h` on `openAnnulusZero 1 r` for
`IsAnnulusHomeo r R h`. -/
theorem IsAnnulusHomeo.continuousOn_weightedCombinedEnergyDensity {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h) (a b lam : ℝ) :
    ContinuousOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) := by
  have hnorm_cont := (hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)).norm
  exact (((continuousOn_const.mul (hh.continuousOn_polarNormalDeriv.norm.pow 2)).add
    (continuousOn_const.mul (hh.continuousOn_polarTangentialDeriv.norm.pow 2))).div
    (hnorm_cont.rpow_const fun _ hz ↦
      Or.inl (norm_ne_zero_iff.mpr (hh.ne_zero_of_mem_openAnnulusZero hz)))
    fun _ hz ↦ (Real.rpow_pos_of_pos
      (norm_pos_iff.mpr (hh.ne_zero_of_mem_openAnnulusZero hz)) _).ne')

/-- `AEStronglyMeasurable` of `weightedCombinedEnergyDensity` on `openAnnulusZero 1 r` for
`IsAnnulusHomeo r R h`. -/
theorem IsAnnulusHomeo.aestronglyMeasurable_weightedCombinedEnergyDensity {r R : ℝ} {h : ℂ → ℂ}
    (hh : IsAnnulusHomeo r R h) (a b lam : ℝ) :
    AEStronglyMeasurable (weightedCombinedEnergyDensity a b lam h)
      (volume.restrict (openAnnulusZero 1 r)) :=
  (hh.continuousOn_weightedCombinedEnergyDensity a b lam).aestronglyMeasurable
    (measurableSet_openAnnulusZero 1 r)

/-- `AEStronglyMeasurable` of `weightedCombinedDistortionDensity` on `openAnnulusZero 1 r` for
`IsAnnulusHomeo r R h`. -/
theorem IsAnnulusHomeo.aestronglyMeasurable_weightedCombinedDistortionDensity {r R : ℝ}
    {h : ℂ → ℂ} (hh : IsAnnulusHomeo r R h) (a b lam : ℝ) :
    AEStronglyMeasurable (weightedCombinedDistortionDensity a b lam h)
      (volume.restrict (openAnnulusZero 1 r)) := by
  have hs := measurableSet_openAnnulusZero 1 r
  have hh_open := hh.continuousOn.mono (openAnnulusZero_subset_closedAnnulusZero 1 r)
  have hu : ContinuousOn (fun z : ℂ ↦ conj (h z) / (‖h z‖ : ℂ)) (openAnnulusZero 1 r) :=
    (continuous_star.comp_continuousOn hh_open).div
      (continuous_ofReal.comp_continuousOn hh_open.norm) fun _ hz ↦
        ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hh.ne_zero_of_mem_openAnnulusZero hz))
  have hf1 : ContinuousOn (fun z : ℂ ↦ fderiv ℝ h z 1) (openAnnulusZero 1 r) :=
    hh.continuousOn_fderiv_openAnnulusZero.clm_apply continuousOn_const
  have hfI : ContinuousOn (fun z : ℂ ↦ fderiv ℝ h z I) (openAnnulusZero 1 r) :=
    hh.continuousOn_fderiv_openAnnulusZero.clm_apply continuousOn_const
  have hta : ContinuousOn (targetAngularGradSq h) (openAnnulusZero 1 r) :=
    ((continuous_im.comp_continuousOn (hu.mul hf1)).pow 2).add
      ((continuous_im.comp_continuousOn (hu.mul hfI)).pow 2)
  have hng : ContinuousOn (normGradNormSq h) (openAnnulusZero 1 r) :=
    ((continuous_re.comp_continuousOn (hu.mul hf1)).pow 2).add
      ((continuous_re.comp_continuousOn (hu.mul hfI)).pow 2)
  have hnum : ContinuousOn
      (fun z : ℂ ↦ a ^ 2 * targetAngularGradSq h z + b ^ 2 * normGradNormSq h z)
      (openAnnulusZero 1 r) := (continuousOn_const.mul hta).add (continuousOn_const.mul hng)
  have hden : ContinuousOn
      (fun z : ℂ ↦ complexJacobian h z * ‖z‖ ^ (2 * lam)) (openAnnulusZero 1 r) :=
    hh.continuousOn_complexJacobian.mul (continuous_norm.continuousOn.rpow_const fun _ hz ↦
      Or.inl (norm_ne_zero_iff.mpr (ne_zero_of_mem_openAnnulusZero_pos zero_le_one hz)))
  exact ((hnum.aestronglyMeasurable hs).aemeasurable.div
    (hden.aestronglyMeasurable hs).aemeasurable).aestronglyMeasurable

/-- Under `IntegrableOn`, `ENNReal.ofReal (weightedCombinedEnergy a b lam r h)` equals
`weightedCombinedEnergyENNReal a b lam r h`. -/
theorem ofReal_weightedCombinedEnergy_eq {a b lam r : ℝ} {h : ℂ → ℂ}
    (hint : IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) volume) :
    ENNReal.ofReal (weightedCombinedEnergy a b lam r h) =
      weightedCombinedEnergyENNReal a b lam r h :=
  ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun z ↦ weightedCombinedEnergyDensity_nonneg a b lam h z)

/-- Conversion `(weightedCombinedEnergyENNReal a b lam r h).toReal = weightedCombinedEnergy ...`
under `AEStronglyMeasurable`. -/
theorem toReal_weightedCombinedEnergyENNReal_eq {a b lam r : ℝ} {h : ℂ → ℂ}
    (hmeas : AEStronglyMeasurable (weightedCombinedEnergyDensity a b lam h)
      (volume.restrict (openAnnulusZero 1 r))) :
    (weightedCombinedEnergyENNReal a b lam r h).toReal = weightedCombinedEnergy a b lam r h :=
  (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun z ↦ weightedCombinedEnergyDensity_nonneg a b lam h z) hmeas).symm

/-- Under `IntegrableOn` and nonnegative Jacobian on `openAnnulusZero 1 r`,
`ENNReal.ofReal (weightedCombinedDistortion a b lam r h)` equals
`weightedCombinedDistortionENNReal a b lam r h`. -/
theorem ofReal_weightedCombinedDistortion_eq {a b lam r : ℝ} {h : ℂ → ℂ}
    (hJ : ∀ z ∈ openAnnulusZero 1 r, 0 ≤ complexJacobian h z)
    (hint : IntegrableOn (weightedCombinedDistortionDensity a b lam h)
      (openAnnulusZero 1 r) volume) :
    ENNReal.ofReal (weightedCombinedDistortion a b lam r h) =
      weightedCombinedDistortionENNReal a b lam r h :=
  ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem (measurableSet_openAnnulusZero 1 r)).mono fun _ hz ↦
      weightedCombinedDistortionDensity_nonneg a b lam (hJ _ hz))

/-- Conversion `(weightedCombinedDistortionENNReal a b lam r h).toReal =
weightedCombinedDistortion ...` under nonnegative Jacobian and `AEStronglyMeasurable`. -/
theorem toReal_weightedCombinedDistortionENNReal_eq {a b lam r : ℝ} {h : ℂ → ℂ}
    (hJ : ∀ z ∈ openAnnulusZero 1 r, 0 ≤ complexJacobian h z)
    (hmeas : AEStronglyMeasurable (weightedCombinedDistortionDensity a b lam h)
      (volume.restrict (openAnnulusZero 1 r))) :
    (weightedCombinedDistortionENNReal a b lam r h).toReal =
      weightedCombinedDistortion a b lam r h :=
  (integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_mem (measurableSet_openAnnulusZero 1 r)).mono fun _ hz ↦
      weightedCombinedDistortionDensity_nonneg a b lam (hJ _ hz)) hmeas).symm

/-- Local polar coordinate representation of `weightedCombinedDistortionDensity`: if
`h =ᶠ[𝓝 z] fun w ↦ (ρ w : ℂ) * exp ((Θ w : ℂ) * I)` with `0 < ρ z`, `DifferentiableAt ℝ ρ z`, and
`DifferentiableAt ℝ Θ z`, then `weightedCombinedDistortionDensity a b lam h z` equals
`(a ^ 2 * ρ z ^ 2 * |∇Θ(z)| ^ 2 + b ^ 2 * |∇ρ(z)| ^ 2) / (J(z, h) * ‖z‖ ^ (2 * lam))` (`(4.1)`). -/
theorem weightedCombinedDistortionDensity_of_eventuallyEq_polar (a b lam : ℝ)
    {h : ℂ → ℂ} {ρ Θ : ℂ → ℝ} {z : ℂ}
    (hfg : h =ᶠ[𝓝 z] fun w ↦ (ρ w : ℂ) * exp ((Θ w : ℂ) * I))
    (hρpos : 0 < ρ z) (hρ : DifferentiableAt ℝ ρ z) (hΘ : DifferentiableAt ℝ Θ z) :
    weightedCombinedDistortionDensity a b lam h z =
      (a ^ 2 * ρ z ^ 2 * ((fderiv ℝ Θ z 1) ^ 2 + (fderiv ℝ Θ z I) ^ 2) +
        b ^ 2 * ((fderiv ℝ ρ z 1) ^ 2 + (fderiv ℝ ρ z I) ^ 2)) /
        (complexJacobian h z * ‖z‖ ^ (2 * lam)) := by
  rw [weightedCombinedDistortionDensity_apply,
    targetAngularGradSq_of_eventuallyEq_polar hfg hρpos hρ hΘ,
    normGradNormSq_of_eventuallyEq_polar hfg hρpos hρ hΘ, ← mul_assoc]

/-- Pointwise local-inverse duality connecting `weightedCombinedEnergyDensity` of `g` at `h z` with
`weightedCombinedDistortionDensity` of `h` at `z` when `g ∘ h =ᶠ[𝓝 z] id` and
`0 < complexJacobian h z`. -/
theorem weightedCombinedEnergyDensity_inv_mul_complexJacobian_eq (a b lam : ℝ)
    {h g : ℂ → ℂ} {z : ℂ} (hinv : g ∘ h =ᶠ[𝓝 z] id)
    (hh : DifferentiableAt ℝ h z) (hg : DifferentiableAt ℝ g (h z))
    (hJ : 0 < complexJacobian h z) :
    weightedCombinedEnergyDensity a b lam g (h z) * complexJacobian h z =
      weightedCombinedDistortionDensity a b lam h z := by
  have hgz : g (h z) = z := hinv.eq_of_nhds
  have hw := weighted_polar_energy_inv_eq a b hinv hh hg
  rw [abs_of_pos hJ] at hw
  rw [weightedCombinedEnergyDensity_apply, weightedCombinedDistortionDensity_apply,
    hgz, div_mul_eq_mul_div, hw, div_div]

private lemma conj_div_norm_mul_fderiv_const_mul {u : ℂ} (hu : ‖u‖ = 1) (h : ℂ → ℂ) (z v : ℂ) :
    (conj (u * h z) / (‖u * h z‖ : ℂ)) * fderiv ℝ (fun w ↦ u * h w) z v =
      (conj (h z) / (‖h z‖ : ℂ)) * fderiv ℝ h z v := by
  let L : ℂ ≃L[ℝ] ℂ := (mulLeftLIE u hu).toContinuousLinearEquiv
  have hv : fderiv ℝ (fun w ↦ u * h w) z v = u * fderiv ℝ h z v :=
    DFunLike.congr_fun (L.comp_fderiv (f := h) (x := z)) v
  rw [hv, norm_mul, hu, one_mul, map_mul]
  calc (conj u * conj (h z) / (‖h z‖ : ℂ)) * (u * fderiv ℝ h z v)
      = (u * conj u) * ((conj (h z) / (‖h z‖ : ℂ)) * fderiv ℝ h z v) := by ring
    _ = (conj (h z) / (‖h z‖ : ℂ)) * fderiv ℝ h z v := by
        rw [mul_conj, normSq_eq_norm_sq, hu, one_pow, ofReal_one, one_mul]

private lemma normGradNormSq_const_mul {u : ℂ} (hu : ‖u‖ = 1) (h : ℂ → ℂ) (z : ℂ) :
    normGradNormSq (fun w ↦ u * h w) z = normGradNormSq h z := by
  rw [normGradNormSq_apply, normGradNormSq_apply,
    conj_div_norm_mul_fderiv_const_mul hu, conj_div_norm_mul_fderiv_const_mul hu]

private lemma targetAngularGradSq_const_mul {u : ℂ} (hu : ‖u‖ = 1) (h : ℂ → ℂ) (z : ℂ) :
    targetAngularGradSq (fun w ↦ u * h w) z = targetAngularGradSq h z := by
  rw [targetAngularGradSq_apply, targetAngularGradSq_apply,
    conj_div_norm_mul_fderiv_const_mul hu, conj_div_norm_mul_fderiv_const_mul hu]

private lemma normGradNormSq_and_targetAngularGradSq_comp_mulLeft {u : ℂ} (hu : ‖u‖ = 1)
    (h : ℂ → ℂ) (z : ℂ) :
    normGradNormSq (fun w ↦ h (u * w)) z = normGradNormSq h (u * z) ∧
      targetAngularGradSq (fun w ↦ h (u * w)) z = targetAngularGradSq h (u * z) := by
  let L : ℂ ≃L[ℝ] ℂ := (mulLeftLIE u hu).toContinuousLinearEquiv
  have hf : fderiv ℝ (fun w ↦ h (L w)) z = (fderiv ℝ h (L z)).comp (L : ℂ →L[ℝ] ℂ) :=
    L.comp_right_fderiv
  have h1 : fderiv ℝ (fun w ↦ h (u * w)) z 1 = fderiv ℝ h (u * z) u := by
    simpa [L, mul_one] using DFunLike.congr_fun hf 1
  have hI : fderiv ℝ (fun w ↦ h (u * w)) z I = fderiv ℝ h (u * z) (u * I) :=
    DFunLike.congr_fun hf I
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by rw [← norm_sq_eq_re_sq_add_im_sq, hu, one_pow]
  have hexp : ∀ v : ℂ, fderiv ℝ h (u * z) v =
      (v.re : ℂ) * fderiv ℝ h (u * z) 1 + (v.im : ℂ) * fderiv ℝ h (u * z) I := fun v ↦ by
    conv_lhs => rw [← re_add_im v]
    have hv : (v.re : ℂ) + (v.im : ℂ) * I = v.re • (1 : ℂ) + v.im • I := by
      simp [Complex.real_smul]
    rw [hv, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  set c := conj (h (u * z)) / (‖h (u * z)‖ : ℂ)
  set A := c * fderiv ℝ h (u * z) 1; set B := c * fderiv ℝ h (u * z) I
  have hc_u : c * fderiv ℝ h (u * z) u = (u.re : ℂ) * A + (u.im : ℂ) * B := by rw [hexp u]; ring
  have hc_uI : c * fderiv ℝ h (u * z) (u * I) = -(u.im : ℂ) * A + (u.re : ℂ) * B := by
    rw [hexp (u * I), show (u * I).re = -u.im by simp, show (u * I).im = u.re by simp, ofReal_neg]
    ring
  rw [normGradNormSq_apply, normGradNormSq_apply, targetAngularGradSq_apply,
    targetAngularGradSq_apply, h1, hI]
  change ((c * fderiv ℝ h (u * z) u).re ^ 2 + (c * fderiv ℝ h (u * z) (u * I)).re ^ 2 =
      A.re ^ 2 + B.re ^ 2) ∧
    ((c * fderiv ℝ h (u * z) u).im ^ 2 + (c * fderiv ℝ h (u * z) (u * I)).im ^ 2 =
      A.im ^ 2 + B.im ^ 2)
  rw [hc_u, hc_uI]
  simp only [add_re, add_im, neg_mul, neg_re, neg_im, re_ofReal_mul, im_ofReal_mul]
  exact ⟨by linear_combination (A.re ^ 2 + B.re ^ 2) * hu_sq,
    by linear_combination (A.im ^ 2 + B.im ^ 2) * hu_sq⟩

/-- Post-rotation invariance of `weightedCombinedEnergyDensity`. -/
@[simp] theorem weightedCombinedEnergyDensity_rotate (a b lam β : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    weightedCombinedEnergyDensity a b lam (fun w ↦ exp ((β : ℂ) * I) * h w) z =
      weightedCombinedEnergyDensity a b lam h z := by
  rw [weightedCombinedEnergyDensity_apply, weightedCombinedEnergyDensity_apply,
    polarNormalDeriv_const_mul, polarTangentialDeriv_const_mul, norm_mul, norm_mul, norm_mul,
    norm_exp_ofReal_mul_I, one_mul, one_mul, one_mul]

/-- Pre-rotation equivariance of `weightedCombinedEnergyDensity`. -/
theorem weightedCombinedEnergyDensity_comp_rotate (a b lam β : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    weightedCombinedEnergyDensity a b lam (fun w ↦ h (exp ((β : ℂ) * I) * w)) z =
      weightedCombinedEnergyDensity a b lam h (exp ((β : ℂ) * I) * z) := by
  have hu : ‖exp ((β : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I β
  rw [weightedCombinedEnergyDensity_apply, weightedCombinedEnergyDensity_apply,
    polarNormalDeriv_comp_mul_left hu, polarTangentialDeriv_comp_mul_left hu]

/-- Post-rotation invariance of `weightedCombinedDistortionDensity`. -/
@[simp] theorem weightedCombinedDistortionDensity_rotate (a b lam β : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    weightedCombinedDistortionDensity a b lam (fun w ↦ exp ((β : ℂ) * I) * h w) z =
      weightedCombinedDistortionDensity a b lam h z := by
  have hu : ‖exp ((β : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I β
  rw [weightedCombinedDistortionDensity_apply, weightedCombinedDistortionDensity_apply,
    targetAngularGradSq_const_mul hu, normGradNormSq_const_mul hu, complexJacobian_const_mul,
    hu, one_pow, one_mul]

/-- Pre-rotation equivariance of `weightedCombinedDistortionDensity`. -/
theorem weightedCombinedDistortionDensity_comp_rotate (a b lam β : ℝ) (h : ℂ → ℂ) (z : ℂ) :
    weightedCombinedDistortionDensity a b lam (fun w ↦ h (exp ((β : ℂ) * I) * w)) z =
      weightedCombinedDistortionDensity a b lam h (exp ((β : ℂ) * I) * z) := by
  have hu : ‖exp ((β : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I β
  obtain ⟨hng, hta⟩ := normGradNormSq_and_targetAngularGradSq_comp_mulLeft hu h z
  rw [weightedCombinedDistortionDensity_apply, weightedCombinedDistortionDensity_apply,
    hta, hng, complexJacobian_comp_mul_left hu, norm_mul, hu, one_mul]

private lemma setIntegral_openAnnulusZero_comp_rotate (r β : ℝ) (f : ℂ → ℝ) :
    (∫ z in openAnnulusZero 1 r, f (exp ((β : ℂ) * I) * z)) = ∫ z in openAnnulusZero 1 r, f z := by
  have hu : ‖exp ((β : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I β
  let e := mulLeftLIE (exp ((β : ℂ) * I)) hu
  have h1 := e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    f (openAnnulusZero 1 r)
  rwa [show e ⁻¹' openAnnulusZero 1 r = openAnnulusZero 1 r from
    preimage_mulLeft_openAnnulusZero hu 1 r] at h1

private lemma setLIntegral_openAnnulusZero_comp_rotate (r β : ℝ) (f : ℂ → ℝ≥0∞) :
    (∫⁻ z in openAnnulusZero 1 r, f (exp ((β : ℂ) * I) * z)) =
      ∫⁻ z in openAnnulusZero 1 r, f z := by
  have hu : ‖exp ((β : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I β
  let e := mulLeftLIE (exp ((β : ℂ) * I)) hu
  have h1 := e.measurePreserving.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding
    f (openAnnulusZero 1 r)
  rwa [show e ⁻¹' openAnnulusZero 1 r = openAnnulusZero 1 r from
    preimage_mulLeft_openAnnulusZero hu 1 r] at h1

/-- Post-rotation invariance of `weightedCombinedEnergy`. -/
@[simp] theorem weightedCombinedEnergy_rotate (a b lam r β : ℝ) (h : ℂ → ℂ) :
    weightedCombinedEnergy a b lam r (fun z ↦ exp ((β : ℂ) * I) * h z) =
      weightedCombinedEnergy a b lam r h := by
  simp only [weightedCombinedEnergy_def, weightedCombinedEnergyDensity_rotate]

/-- Pre-rotation invariance of `weightedCombinedEnergy`. -/
@[simp] theorem weightedCombinedEnergy_comp_rotate (a b lam r β : ℝ) (h : ℂ → ℂ) :
    weightedCombinedEnergy a b lam r (fun z ↦ h (exp ((β : ℂ) * I) * z)) =
      weightedCombinedEnergy a b lam r h := by
  simp_rw [weightedCombinedEnergy_def, weightedCombinedEnergyDensity_comp_rotate]
  exact setIntegral_openAnnulusZero_comp_rotate r β (weightedCombinedEnergyDensity a b lam h)

/-- Post-rotation invariance of `weightedCombinedEnergyENNReal`. -/
@[simp] theorem weightedCombinedEnergyENNReal_rotate (a b lam r β : ℝ) (h : ℂ → ℂ) :
    weightedCombinedEnergyENNReal a b lam r (fun z ↦ exp ((β : ℂ) * I) * h z) =
      weightedCombinedEnergyENNReal a b lam r h := by
  simp only [weightedCombinedEnergyENNReal_def, weightedCombinedEnergyDensity_rotate]

/-- Pre-rotation invariance of `weightedCombinedEnergyENNReal`. -/
@[simp] theorem weightedCombinedEnergyENNReal_comp_rotate (a b lam r β : ℝ) (h : ℂ → ℂ) :
    weightedCombinedEnergyENNReal a b lam r (fun z ↦ h (exp ((β : ℂ) * I) * z)) =
      weightedCombinedEnergyENNReal a b lam r h := by
  simp_rw [weightedCombinedEnergyENNReal_def, weightedCombinedEnergyDensity_comp_rotate]
  exact setLIntegral_openAnnulusZero_comp_rotate r β fun z ↦
    ENNReal.ofReal (weightedCombinedEnergyDensity a b lam h z)

/-- Post-rotation invariance of `weightedCombinedDistortion`. -/
@[simp] theorem weightedCombinedDistortion_rotate (a b lam r β : ℝ) (h : ℂ → ℂ) :
    weightedCombinedDistortion a b lam r (fun z ↦ exp ((β : ℂ) * I) * h z) =
      weightedCombinedDistortion a b lam r h := by
  simp only [weightedCombinedDistortion_def, weightedCombinedDistortionDensity_rotate]

/-- Pre-rotation invariance of `weightedCombinedDistortion`. -/
@[simp] theorem weightedCombinedDistortion_comp_rotate (a b lam r β : ℝ) (h : ℂ → ℂ) :
    weightedCombinedDistortion a b lam r (fun z ↦ h (exp ((β : ℂ) * I) * z)) =
      weightedCombinedDistortion a b lam r h := by
  simp_rw [weightedCombinedDistortion_def, weightedCombinedDistortionDensity_comp_rotate]
  exact setIntegral_openAnnulusZero_comp_rotate r β (weightedCombinedDistortionDensity a b lam h)

/-- Post-rotation invariance of `weightedCombinedDistortionENNReal`. -/
@[simp] theorem weightedCombinedDistortionENNReal_rotate (a b lam r β : ℝ) (h : ℂ → ℂ) :
    weightedCombinedDistortionENNReal a b lam r (fun z ↦ exp ((β : ℂ) * I) * h z) =
      weightedCombinedDistortionENNReal a b lam r h := by
  simp only [weightedCombinedDistortionENNReal_def, weightedCombinedDistortionDensity_rotate]

/-- Pre-rotation invariance of `weightedCombinedDistortionENNReal`. -/
@[simp] theorem weightedCombinedDistortionENNReal_comp_rotate (a b lam r β : ℝ) (h : ℂ → ℂ) :
    weightedCombinedDistortionENNReal a b lam r (fun z ↦ h (exp ((β : ℂ) * I) * z)) =
      weightedCombinedDistortionENNReal a b lam r h := by
  simp_rw [weightedCombinedDistortionENNReal_def, weightedCombinedDistortionDensity_comp_rotate]
  exact setLIntegral_openAnnulusZero_comp_rotate r β fun z ↦
    ENNReal.ofReal (weightedCombinedDistortionDensity a b lam h z)

end EnergyAndDistortion

/-! ### 5. Planar radial extremal mappings (`λ ≠ 1` and `λ = 1`) and energy integrability -/

section RadialExtremalMaps

/-- The parameterized planar radial mapping `z ↦ H_α(‖z‖) * (z / ‖z‖)` (`(1.17)` / `(2.24)`). -/
noncomputable def radialExtremalMap (a b lam alpha : ℝ) (z : ℂ) : ℂ :=
  (radialExtremalProfile a b lam alpha ‖z‖ : ℂ) * (z / ‖z‖)
lemma radialExtremalMap_def (a b lam alpha : ℝ) (z : ℂ) :
    radialExtremalMap a b lam alpha z =
      (radialExtremalProfile a b lam alpha ‖z‖ : ℂ) * (z / ‖z‖) := rfl

/-- The planar radial extremal mapping `h*_λ(z)` on `closedAnnulusZero 1 r` (`λ ≠ 1`) defined at
the canonical Nitsche parameter `nitscheAlphaParam a b lam r R` (`(1.17)`). -/
noncomputable def radialExtremal (a b lam r R : ℝ) (z : ℂ) : ℂ :=
  radialExtremalMap a b lam (nitscheAlphaParam a b lam r R) z
lemma radialExtremal_def (a b lam r R : ℝ) (z : ℂ) :
    radialExtremal a b lam r R z =
      radialExtremalMap a b lam (nitscheAlphaParam a b lam r R) z := rfl
/-- Explicit profile expansion of `radialExtremal a b lam r R z`. -/
theorem radialExtremal_eq (a b lam r R : ℝ) (z : ℂ) :
    radialExtremal a b lam r R z =
      (radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R) ‖z‖ : ℂ) * (z / ‖z‖) := rfl

/-- The logarithmic-power radial extremal mapping `h*_1(z) = ‖z‖ ^ (log R / log r) * (z / ‖z‖)`
for the critical exponent `λ = 1` (`(1.20)` / `(2.29)`). -/
noncomputable def logPowerExtremal (r R : ℝ) (z : ℂ) : ℂ :=
  (logPowerProfile r R ‖z‖ : ℂ) * (z / ‖z‖)
lemma logPowerExtremal_def (r R : ℝ) (z : ℂ) :
    logPowerExtremal r R z = (logPowerProfile r R ‖z‖ : ℂ) * (z / ‖z‖) := rfl

@[simp, grind =] lemma radialExtremalMap_zero (a b lam alpha : ℝ) :
    radialExtremalMap a b lam alpha 0 = 0 := by simp [radialExtremalMap_def]
@[simp, grind =] lemma radialExtremal_zero (a b lam r R : ℝ) :
    radialExtremal a b lam r R 0 = 0 := by simp [radialExtremal_eq]
@[simp, grind =] lemma logPowerExtremal_zero (r R : ℝ) :
    logPowerExtremal r R 0 = 0 := by simp [logPowerExtremal_def]

private lemma radial_map_bijOn_closedAnnulusZero {H : ℝ → ℝ} {r R : ℝ}
    (hbij : BijOn H (Icc 1 r) (Icc 1 R)) :
    BijOn (fun z : ℂ ↦ (H ‖z‖ : ℂ) * (z / ‖z‖))
      (closedAnnulusZero 1 r) (closedAnnulusZero 1 R) := by
  refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ?_⟩
  · have hz0 : z ≠ 0 := ne_zero_of_mem_closedAnnulusZero_pos zero_lt_one hz
    have hHz : H ‖z‖ ∈ Icc 1 R := hbij.mapsTo hz
    rw [mem_closedAnnulusZero_iff, norm_mul, unitDir_norm hz0, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hHz.1)]; exact hHz
  · dsimp only at heq
    have hz₁0 : z₁ ≠ 0 := ne_zero_of_mem_closedAnnulusZero_pos zero_lt_one hz₁
    have hz₂0 : z₂ ≠ 0 := ne_zero_of_mem_closedAnnulusZero_pos zero_lt_one hz₂
    have hH₁ : H ‖z₁‖ ∈ Icc 1 R := hbij.mapsTo hz₁
    have hH₂ : H ‖z₂‖ ∈ Icc 1 R := hbij.mapsTo hz₂
    have hn_eq : H ‖z₁‖ = H ‖z₂‖ := by
      have h := congrArg norm heq
      rwa [norm_mul, norm_mul, unitDir_norm hz₁0, unitDir_norm hz₂0, mul_one, mul_one,
        norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans hH₁.1), abs_of_nonneg (zero_le_one.trans hH₂.1)] at h
    rw [← hbij.injOn hz₁ hz₂ hn_eq] at heq
    exact (div_left_inj₀ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₁0))).mp
      (mul_left_cancel₀ (ofReal_ne_zero.mpr (zero_lt_one.trans_le hH₁.1).ne') heq)
  · have hw0 : w ≠ 0 := ne_zero_of_mem_closedAnnulusZero_pos zero_lt_one hw
    obtain ⟨t, ht, hHt⟩ := hbij.surjOn hw
    have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
    set z : ℂ := (t : ℂ) * (w / ‖w‖)
    have hz_norm : ‖z‖ = t := by
      rw [norm_mul, unitDir_norm hw0, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
    refine ⟨z, by rwa [mem_closedAnnulusZero_iff, hz_norm], ?_⟩; dsimp only
    have hz_dir : z / (‖z‖ : ℂ) = w / ‖w‖ := by
      rw [hz_norm]; exact mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr ht_pos.ne')
    rw [hz_dir, hz_norm, hHt, mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0))]

private lemma contDiffAt_radial_map {H : ℝ → ℝ} {z : ℂ} {n : WithTop ℕ∞} (hz : z ≠ 0)
    (hH : ContDiffAt ℝ n H ‖z‖) :
    ContDiffAt ℝ n (fun w : ℂ ↦ (H ‖w‖ : ℂ) * (w / ‖w‖)) z := by
  have hn_cd : ContDiffAt ℝ n (fun w : ℂ ↦ ‖w‖) z := contDiffAt_norm_of_ne_zero hz
  have hsmul : ContDiffAt ℝ n (fun w : ℂ ↦ (H ‖w‖ / ‖w‖) • w) z :=
    ((hH.comp z hn_cd).div hn_cd (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id
  have hfn : (fun w : ℂ ↦ (H ‖w‖ / ‖w‖) • w) = fun w : ℂ ↦ (H ‖w‖ : ℂ) * (w / ‖w‖) := by
    ext w; simp [Complex.real_smul, ofReal_div, div_mul_eq_mul_div, mul_div_assoc]
  rwa [hfn] at hsmul

private lemma weightedCombinedEnergyDensity_radial_map (a b lam : ℝ) {H : ℝ → ℝ} {z : ℂ}
    (hz : z ≠ 0) (hHd : HasDerivAt H (deriv H ‖z‖) ‖z‖) (hHpos : 0 < H ‖z‖) :
    weightedCombinedEnergyDensity a b lam (fun w : ℂ ↦ (H ‖w‖ : ℂ) * (w / ‖w‖)) z =
      (a ^ 2 * ‖z‖ ^ 2 * deriv H ‖z‖ ^ 2 + b ^ 2 * H ‖z‖ ^ 2) /
        (‖z‖ ^ 2 * H ‖z‖ ^ (2 * lam)) := by
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hH_ne : H ‖z‖ ^ (2 * lam) ≠ 0 := (Real.rpow_pos_of_pos hHpos _).ne'
  rw [weightedCombinedEnergyDensity_apply, polarNormalDeriv_ofReal_norm_mul_div_norm hz hHd,
    polarTangentialDeriv_ofReal_norm_mul_div_norm hz hHd, norm_mul, unitDir_norm hz, mul_one,
    norm_real, Real.norm_eq_abs, sq_abs, norm_mul, norm_mul, norm_I, one_mul, unitDir_norm hz,
    mul_one, norm_real, Real.norm_eq_abs, sq_abs, norm_mul, unitDir_norm hz, mul_one, norm_real,
    Real.norm_eq_abs, abs_of_pos hHpos]
  field_simp [hzn, hH_ne]

section NitscheRadialExtremal

variable {a b lam r R : ℝ}

/-- On `closedAnnulusZero 1 r`, `‖radialExtremal a b lam r R z‖` equals
`radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R) ‖z‖`. -/
theorem norm_radialExtremal (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) {z : ℂ} (hz : z ∈ closedAnnulusZero 1 r) :
    ‖radialExtremal a b lam r R z‖ =
      radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R) ‖z‖ := by
  rw [radialExtremal_eq, norm_mul,
    unitDir_norm (ne_zero_of_mem_closedAnnulusZero_pos zero_lt_one hz), mul_one, norm_real,
    Real.norm_eq_abs, abs_of_pos (radialExtremalProfile_pos ha hb hlam hr hR hN hz)]

/-- Smoothness (`ContDiffOn ℝ n`) of `radialExtremal a b lam r R` on `closedAnnulusZero 1 r`. -/
theorem contDiffOn_closedAnnulusZero_radialExtremal {n : WithTop ℕ∞} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    ContDiffOn ℝ n (radialExtremal a b lam r R) (closedAnnulusZero 1 r) := fun z hz ↦ by
  have hz0 : z ≠ 0 := ne_zero_of_mem_closedAnnulusZero_pos zero_lt_one hz
  have ht_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz.1
  have hD_pos := radialExtremalProfile_denom_pos ha hb hlam hr hR hN hz
  have ht1 := contDiffAt_id.rpow_const_of_ne (p := b / a) ht_pos.ne' (n := n)
  have ht2 := contDiffAt_id.rpow_const_of_ne (p := 2 * (lam - 1) * b / a) ht_pos.ne' (n := n)
  have hD : ContDiffAt ℝ n
      (fun x : ℝ ↦ (1 + √(1 + nitscheAlphaParam a b lam r R / b ^ 2)) ^ 2 -
        x ^ (2 * (lam - 1) * b / a) * (nitscheAlphaParam a b lam r R / b ^ 2)) ‖z‖ :=
    contDiffAt_const.sub (ht2.mul contDiffAt_const)
  exact (contDiffAt_radial_map hz0 ((contDiffAt_const.mul ht1).div (hD.rpow_const_of_ne hD_pos.ne')
    (Real.rpow_pos_of_pos hD_pos _).ne')).contDiffWithinAt

/-- Normal derivative of `radialExtremal a b lam r R` at `z ∈ closedAnnulusZero 1 r`. -/
theorem polarNormalDeriv_radialExtremal (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r)
    (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) {z : ℂ} (hz : z ∈ closedAnnulusZero 1 r) :
    polarNormalDeriv (radialExtremal a b lam r R) z =
      ((deriv (radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R)) ‖z‖ : ℝ) : ℂ) *
        (z / ‖z‖) := by
  have hHd := hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN hz
  exact (polarNormalDeriv_ofReal_norm_mul_div_norm
    (ne_zero_of_mem_closedAnnulusZero_pos zero_lt_one hz) hHd).trans (by rw [hHd.deriv])

/-- Tangential derivative of `radialExtremal a b lam r R` at `z ∈ closedAnnulusZero 1 r`. -/
theorem polarTangentialDeriv_radialExtremal (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1)
    (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) {z : ℂ}
    (hz : z ∈ closedAnnulusZero 1 r) :
    polarTangentialDeriv (radialExtremal a b lam r R) z =
      I * ((radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R) ‖z‖ / ‖z‖ : ℝ) : ℂ) *
        (z / ‖z‖) :=
  polarTangentialDeriv_ofReal_norm_mul_div_norm
    (ne_zero_of_mem_closedAnnulusZero_pos zero_lt_one hz)
    (hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN hz)

/-- Complex Jacobian of `radialExtremal a b lam r R` at `z ∈ closedAnnulusZero 1 r`. -/
theorem complexJacobian_radialExtremal (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r)
    (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) {z : ℂ} (hz : z ∈ closedAnnulusZero 1 r) :
    complexJacobian (radialExtremal a b lam r R) z =
      deriv (radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R)) ‖z‖ *
        (radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R) ‖z‖ / ‖z‖) := by
  have hHd := hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN hz
  exact (complexJacobian_ofReal_norm_mul_div_norm
    (ne_zero_of_mem_closedAnnulusZero_pos zero_lt_one hz) hHd).trans (by rw [hHd.deriv])

/-- Pointwise energy density of `radialExtremal a b lam r R` on `closedAnnulusZero 1 r`. -/
theorem weightedCombinedEnergyDensity_radialExtremal (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1)
    (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) {z : ℂ}
    (hz : z ∈ closedAnnulusZero 1 r) :
    weightedCombinedEnergyDensity a b lam (radialExtremal a b lam r R) z =
      (a ^ 2 * ‖z‖ ^ 2 *
          deriv (radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R)) ‖z‖ ^ 2 +
        b ^ 2 * radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R) ‖z‖ ^ 2) /
        (‖z‖ ^ 2 *
          radialExtremalProfile a b lam (nitscheAlphaParam a b lam r R) ‖z‖ ^ (2 * lam)) := by
  have hHd := hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN hz
  exact weightedCombinedEnergyDensity_radial_map a b lam
    (ne_zero_of_mem_closedAnnulusZero_pos zero_lt_one hz) (hHd.deriv ▸ hHd)
    (radialExtremalProfile_pos ha hb hlam hr hR hN hz)

/-- Under `SatisfiesNitsche a b lam r R` (with `0 < a`, `0 < b`, `lam ≠ 1`, `1 < r`, `1 < R`),
`radialExtremal a b lam r R` belongs to `IsAnnulusDiffeo r R`. -/
theorem isAnnulusDiffeo_radialExtremal (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r)
    (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    IsAnnulusDiffeo r R (radialExtremal a b lam r R) := by
  have hα_ge : -b ^ 2 ≤ nitscheAlphaParam a b lam r R :=
    (neg_sq_le_alphaLowerBound hR.le).trans (nitscheAlphaParam_ge ha hb hlam hr hR hN)
  have hJ_pos : ∀ z ∈ openAnnulusZero 1 r, 0 < complexJacobian (radialExtremal a b lam r R) z := by
    intro z hz
    have hz_cc : z ∈ closedAnnulusZero 1 r := openAnnulusZero_subset_closedAnnulusZero 1 r hz
    rw [complexJacobian_radialExtremal ha hb hlam hr hR hN hz_cc,
      (hasDerivAt_radialExtremalProfile ha hb hlam hr hR hN hz_cc).deriv]
    have ht_pos : 0 < ‖z‖ := zero_lt_one.trans hz.1
    have hHt_pos := radialExtremalProfile_pos ha hb hlam hr hR hN hz_cc
    exact mul_pos (mul_pos (div_pos hHt_pos (mul_pos ha ht_pos))
      (Real.sqrt_pos.mpr (radialExtremalProfile_ode_radicand_pos ha hb hlam hr hR hN hz)))
      (div_pos hHt_pos ht_pos)
  refine ⟨IsAnnulusHomeo.mk_of_continuousOn hr hR
    (radial_map_bijOn_closedAnnulusZero (bijOn_radialExtremalProfile_Icc ha hb hlam hr hR hN))
    (contDiffOn_closedAnnulusZero_radialExtremal (n := 1) ha hb hlam hr hR hN).continuousOn
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    ((contDiffOn_closedAnnulusZero_radialExtremal (n := 1) ha hb hlam hr hR hN).mono
      (openAnnulusZero_subset_closedAnnulusZero 1 r))
    (fun z hz ↦ (hJ_pos z hz).le), hJ_pos⟩
  · have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    rw [mem_sphere_zero_iff_norm,
      norm_radialExtremal ha hb hlam hr hR hN ⟨hzn.ge, hzn.le.trans hr.le⟩, hzn]
    exact radialExtremalProfile_one hb hα_ge
  · have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    rw [mem_sphere_zero_iff_norm,
      norm_radialExtremal ha hb hlam hr hR hN ⟨hr.le.trans hzn.ge, hzn.le⟩, hzn]
    exact radialExtremalProfile_r ha hb hlam hr hR hN

/-- Under `SatisfiesNitsche a b lam r R` (with `0 < a`, `0 < b`, `lam ≠ 1`, `1 < r`, `1 < R`),
`radialExtremal a b lam r R` belongs to `IsAnnulusHomeo r R`. -/
theorem isAnnulusHomeo_radialExtremal (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r)
    (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    IsAnnulusHomeo r R (radialExtremal a b lam r R) :=
  (isAnnulusDiffeo_radialExtremal ha hb hlam hr hR hN).isAnnulusHomeo

end NitscheRadialExtremal

/-- For every `z ≠ 0`, `‖logPowerExtremal r R z‖ = logPowerProfile r R ‖z‖`. -/
@[simp, grind =] theorem norm_logPowerExtremal (r R : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ‖logPowerExtremal r R z‖ = logPowerProfile r R ‖z‖ := by
  rw [logPowerExtremal_def, norm_mul, unitDir_norm hz, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_pos (logPowerProfile_pos (norm_pos_iff.mpr hz))]

/-- Smoothness (`ContDiffOn ℝ n`) of `logPowerExtremal r R` on `closedAnnulusZero 1 r`. -/
theorem contDiffOn_closedAnnulusZero_logPowerExtremal (r R : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (logPowerExtremal r R) (closedAnnulusZero 1 r) := fun _ hz ↦
  (contDiffAt_radial_map (ne_zero_of_mem_closedAnnulusZero_pos zero_lt_one hz)
    (contDiffAt_id.rpow_const_of_ne (zero_lt_one.trans_le hz.1).ne')).contDiffWithinAt

/-- Normal derivative of `logPowerExtremal r R` at `z ≠ 0`. -/
theorem polarNormalDeriv_logPowerExtremal (r R : ℝ) {z : ℂ} (hz : z ≠ 0) :
    polarNormalDeriv (logPowerExtremal r R) z =
      ((deriv (logPowerProfile r R) ‖z‖ : ℝ) : ℂ) * (z / ‖z‖) := by
  have hHd := hasDerivAt_logPowerProfile (r := r) (R := R) (norm_pos_iff.mpr hz)
  exact (polarNormalDeriv_ofReal_norm_mul_div_norm hz hHd).trans (by rw [hHd.deriv])

/-- Tangential derivative of `logPowerExtremal r R` at `z ≠ 0`. -/
theorem polarTangentialDeriv_logPowerExtremal (r R : ℝ) {z : ℂ} (hz : z ≠ 0) :
    polarTangentialDeriv (logPowerExtremal r R) z =
      I * ((logPowerProfile r R ‖z‖ / ‖z‖ : ℝ) : ℂ) * (z / ‖z‖) :=
  polarTangentialDeriv_ofReal_norm_mul_div_norm hz
    (hasDerivAt_logPowerProfile (r := r) (R := R) (norm_pos_iff.mpr hz))

/-- Complex Jacobian of `logPowerExtremal r R` at `z ≠ 0`. -/
theorem complexJacobian_logPowerExtremal (r R : ℝ) {z : ℂ} (hz : z ≠ 0) :
    complexJacobian (logPowerExtremal r R) z =
      deriv (logPowerProfile r R) ‖z‖ * (logPowerProfile r R ‖z‖ / ‖z‖) := by
  have hHd := hasDerivAt_logPowerProfile (r := r) (R := R) (norm_pos_iff.mpr hz)
  exact (complexJacobian_ofReal_norm_mul_div_norm hz hHd).trans (by rw [hHd.deriv])

/-- Pointwise energy density of `logPowerExtremal r R` at `z ≠ 0`. -/
theorem weightedCombinedEnergyDensity_logPowerExtremal (a b lam r R : ℝ) {z : ℂ} (hz : z ≠ 0) :
    weightedCombinedEnergyDensity a b lam (logPowerExtremal r R) z =
      (a ^ 2 * ‖z‖ ^ 2 * deriv (logPowerProfile r R) ‖z‖ ^ 2 +
        b ^ 2 * logPowerProfile r R ‖z‖ ^ 2) /
        (‖z‖ ^ 2 * logPowerProfile r R ‖z‖ ^ (2 * lam)) := by
  have hHd := hasDerivAt_logPowerProfile (r := r) (R := R) (norm_pos_iff.mpr hz)
  exact weightedCombinedEnergyDensity_radial_map a b lam hz (hHd.deriv ▸ hHd)
    (logPowerProfile_pos (norm_pos_iff.mpr hz))

/-- For `1 < r` and `1 < R`, `logPowerExtremal r R` belongs to `IsAnnulusDiffeo r R`. -/
theorem isAnnulusDiffeo_logPowerExtremal {r R : ℝ} (hr : 1 < r) (hR : 1 < R) :
    IsAnnulusDiffeo r R (logPowerExtremal r R) := by
  have hJ_pos : ∀ z ∈ openAnnulusZero 1 r, 0 < complexJacobian (logPowerExtremal r R) z := by
    intro z hz
    have ht_pos : 0 < ‖z‖ := zero_lt_one.trans hz.1
    rw [complexJacobian_logPowerExtremal r R (ne_zero_of_mem_openAnnulusZero_pos zero_le_one hz),
      (hasDerivAt_logPowerProfile (r := r) (R := R) ht_pos).deriv]
    exact mul_pos
      (mul_pos (div_pos (Real.log_pos hR) (Real.log_pos hr)) (Real.rpow_pos_of_pos ht_pos _))
      (div_pos (logPowerProfile_pos ht_pos) ht_pos)
  refine ⟨IsAnnulusHomeo.mk_of_continuousOn hr hR
    (radial_map_bijOn_closedAnnulusZero (bijOn_logPowerProfile_Icc hr hR))
    (contDiffOn_closedAnnulusZero_logPowerExtremal r R (n := 1)).continuousOn
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    ((contDiffOn_closedAnnulusZero_logPowerExtremal r R (n := 1)).mono
      (openAnnulusZero_subset_closedAnnulusZero 1 r))
    (fun z hz ↦ (hJ_pos z hz).le), hJ_pos⟩
  · have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    rw [mem_sphere_zero_iff_norm, norm_logPowerExtremal r R (norm_pos_iff.mp (hzn ▸ zero_lt_one)),
      hzn, logPowerProfile_one]
  · have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    rw [mem_sphere_zero_iff_norm, norm_logPowerExtremal r R
      (norm_pos_iff.mp (hzn ▸ zero_lt_one.trans hr)), hzn,
      logPowerProfile_r hr (zero_lt_one.trans hR)]

/-- For `1 < r` and `1 < R`, `logPowerExtremal r R` belongs to `IsAnnulusHomeo r R`. -/
theorem isAnnulusHomeo_logPowerExtremal {r R : ℝ} (hr : 1 < r) (hR : 1 < R) :
    IsAnnulusHomeo r R (logPowerExtremal r R) :=
  (isAnnulusDiffeo_logPowerExtremal hr hR).isAnnulusHomeo

/-- Any map `h : ℂ → ℂ` that is `ContDiffOn ℝ 1` and nowhere-vanishing on `closedAnnulusZero 1 r`
(`1 < r`) has integrable weighted combined energy density on `openAnnulusZero 1 r`. -/
theorem integrableOn_weightedCombinedEnergyDensity_of_contDiffOn_closedAnnulusZero
    (a b lam : ℝ) {r : ℝ} {h : ℂ → ℂ} (hr : 1 < r)
    (hh : ContDiffOn ℝ 1 h (closedAnnulusZero 1 r))
    (hne : ∀ z ∈ closedAnnulusZero 1 r, h z ≠ 0) :
    IntegrableOn (weightedCombinedEnergyDensity a b lam h) (openAnnulusZero 1 r) volume := by
  have hud : UniqueDiffOn ℝ (closedAnnulusZero 1 r) := fun x hx ↦ by
    have hx0 : x ≠ 0 := ne_zero_of_mem_closedAnnulusZero_pos zero_lt_one hx
    set e : ℂ := x / ‖x‖
    have he : ‖e‖ = 1 := unitDir_norm hx0
    set m : ℝ := (1 + r) / 2; set ρ : ℝ := (r - 1) / 2
    have hρ : 0 < ρ := by dsimp [ρ]; linarith
    have hm : 0 < m := by dsimp [m]; linarith
    set c : ℂ := (m : ℂ) * e
    have hc_norm : ‖c‖ = m := by
      rw [norm_mul, he, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hm]
    have hxB : x ∈ closedBall c ρ := by
      rw [mem_closedBall, dist_eq_norm, show x - c = ((‖x‖ - m : ℝ) : ℂ) * e by
        dsimp [c, e]; push_cast; rw [sub_mul, mul_div_cancel₀]
        exact ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx0),
        norm_mul, he, mul_one, norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by dsimp [m, ρ]; linarith [hx.1], by dsimp [m, ρ]; linarith [hx.2]⟩
    have hB_sub : closedBall c ρ ⊆ closedAnnulusZero 1 r := fun y hy ↦ by
      rw [mem_closedBall, dist_eq_norm] at hy
      have htri₁ := norm_add_le c (y - c); have htri₂ := norm_add_le y (c - y)
      rw [add_sub_cancel] at htri₁; rw [add_sub_cancel, norm_sub_rev] at htri₂
      exact ⟨by dsimp [m, ρ] at hc_norm hy; linarith, by dsimp [m, ρ] at hc_norm hy; linarith⟩
    exact (uniqueDiffOn_convex (convex_closedBall c ρ)
      ⟨c, interior_closedBall c hρ.ne' ▸ mem_ball_self hρ⟩ x hxB).mono hB_sub
  have hdf := hh.continuousOn_fderivWithin hud le_rfl
  have hu : ContinuousOn (fun z : ℂ ↦ z / (‖z‖ : ℂ)) (closedAnnulusZero 1 r) :=
    continuousOn_id.div (continuous_ofReal.comp continuous_norm).continuousOn fun _ hz ↦
      ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
        (ne_zero_of_mem_closedAnnulusZero_pos zero_lt_one hz))
  set g : ℂ → ℝ := fun z ↦
    (a ^ 2 * ‖fderivWithin ℝ h (closedAnnulusZero 1 r) z (z / ‖z‖)‖ ^ 2 +
      b ^ 2 * ‖fderivWithin ℝ h (closedAnnulusZero 1 r) z (I * (z / ‖z‖))‖ ^ 2) /
      ‖h z‖ ^ (2 * lam)
  have hg_cont : ContinuousOn g (closedAnnulusZero 1 r) :=
    (((continuousOn_const.mul ((hdf.clm_apply hu).norm.pow 2)).add
      (continuousOn_const.mul ((hdf.clm_apply (continuousOn_const.mul hu)).norm.pow 2))).div
      (hh.continuousOn.norm.rpow_const fun z hz ↦ Or.inl (norm_ne_zero_iff.mpr (hne z hz)))
      fun z hz ↦ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne z hz)) _).ne')
  refine ((hg_cont.integrableOn_compact (isCompact_closedAnnulusZero 1 r)).mono_set
    (openAnnulusZero_subset_closedAnnulusZero 1 r)).congr_fun (fun z hz ↦ ?_)
    (measurableSet_openAnnulusZero 1 r)
  have hnhds : closedAnnulusZero 1 r ∈ 𝓝 z :=
    Filter.mem_of_superset ((isOpen_openAnnulusZero 1 r).mem_nhds hz)
      (openAnnulusZero_subset_closedAnnulusZero 1 r)
  simp only [g, weightedCombinedEnergyDensity_apply, polarNormalDeriv_apply,
    polarTangentialDeriv_apply, fderivWithin_of_mem_nhds hnhds]

/-- Integrability of `weightedCombinedEnergyDensity` on `openAnnulusZero 1 r` for
`radialExtremal a b lam r R`. -/
theorem integrableOn_weightedCombinedEnergyDensity_radialExtremal {a b lam r R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) :
    IntegrableOn (weightedCombinedEnergyDensity a b lam (radialExtremal a b lam r R))
      (openAnnulusZero 1 r) volume :=
  integrableOn_weightedCombinedEnergyDensity_of_contDiffOn_closedAnnulusZero a b lam hr
    (contDiffOn_closedAnnulusZero_radialExtremal ha hb hlam hr hR hN)
    fun _ hz ↦ (isAnnulusHomeo_radialExtremal ha hb hlam hr hR hN).ne_zero_of_mem_closedAnnulusZero
      hz

/-- Integrability of `weightedCombinedEnergyDensity` on `openAnnulusZero 1 r` for
`logPowerExtremal r R`. -/
theorem integrableOn_weightedCombinedEnergyDensity_logPowerExtremal (a b lam : ℝ) {r R : ℝ}
    (hr : 1 < r) :
    IntegrableOn (weightedCombinedEnergyDensity a b lam (logPowerExtremal r R))
      (openAnnulusZero 1 r) volume :=
  integrableOn_weightedCombinedEnergyDensity_of_contDiffOn_closedAnnulusZero a b lam hr
    (contDiffOn_closedAnnulusZero_logPowerExtremal r R) fun z hz ↦ by
      have hz0 : z ≠ 0 := ne_zero_of_mem_closedAnnulusZero_pos zero_lt_one hz
      exact norm_ne_zero_iff.mp
        (norm_logPowerExtremal r R hz0 ▸ (logPowerProfile_pos (zero_lt_one.trans_le hz.1)).ne')

end RadialExtremalMaps

end Papers.arxiv_2401_09948
