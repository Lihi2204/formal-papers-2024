module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Vitali Vougalter, "Existence
   of solutions for a class of integro-differential equations with the logarithmic Laplacian and
   transport", arXiv:2404.09019, https://arxiv.org/abs/2404.09019, DOI:
   https://doi.org/10.1007/s44007-024-00129-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_09019/README.md.
-/

public import PaperLib.Analysis.PDE.LogarithmicLaplacian.Operator
public import PaperLib.Analysis.Sobolev.RealLineH2
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp
public import Papers.arxiv_2404_09019.AngularFourierSymbol

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution

/-!
# Genuine Unbounded Drift-Logarithmic Laplacian on $L^2(\mathbb{R})$ (`arXiv:2404.09019`)

This module constructs the genuine unbounded real operator
$L_{a,b} = \frac{1}{2}\ln(-d^2/dx^2) - b \frac{d}{dx} - a$ on $L^2(\mathbb{R}, \mathbb{R})$ together
with its complex Fourier-multiplier realization under `MeasureTheory.Lp.bochnerPlancherelEquivReal`
and proves their exact domain and graph intertwining when $b \ne 0$:

1. **Weak derivative operator on $H^1(\mathbb{R})$** (`realLineDerivPMap`): unbounded partial
   linear operator on $L^2(\mathbb{R}, \mathbb{R})$ with domain
   $\mathrm{ran}(\mathrm{h1ValueL}) = H^1(\mathbb{R})$, together with its angular Fourier domain
   characterization $u \in \mathcal{D}(d/dx) \iff p \mapsto i p \widehat{u}(p) \in L^2$ and action
   formula $(\widehat{du/dx})(p) = i p \widehat{u}(p)$ a.e.
2. **Real and complex drift-logarithmic Laplacians** (`driftLogLaplacian`,
   `complexDriftLogLaplacian`): $L_{a,b}$ on
   $\mathcal{D}(\ln(-d^2/dx^2)_{\mathbb{R}}) \cap H^1(\mathbb{R})$, its complex angular multiplier
   counterpart on $L^2(\mathbb{R}, \mathbb{C})$ via `Lp.bochnerPlancherelEquivReal ℂ`, domain
   equivalence for $b \ne 0$, intertwining under `MeasureTheory.Lp.ofRealL2CLM`, and angular
   Fourier action $\widehat{L_{a,b} u}(p) = \lambda_{a,b}(p) \widehat{u}(p)$ a.e.

## Main declarations

* `Papers.arxiv_2404_09019.realLineDerivPMap`,
  `Papers.arxiv_2404_09019.mem_realLineDerivPMap_domain_iff`,
  `Papers.arxiv_2404_09019.bochnerPlancherelEquivReal_realLineDerivPMap_ae`.
* `Papers.arxiv_2404_09019.driftLogLaplacian`,
  `Papers.arxiv_2404_09019.mem_driftLogLaplacian_domain_iff`,
  `Papers.arxiv_2404_09019.driftLogLaplacian_apply_of_mem`,
  `Papers.arxiv_2404_09019.complexDriftLogLaplacian`,
  `Papers.arxiv_2404_09019.mem_complexDriftLogLaplacian_domain_iff`,
  `Papers.arxiv_2404_09019.bochnerPlancherelEquivReal_complexDriftLogLaplacian_apply`,
  `Papers.arxiv_2404_09019.mem_driftLogLaplacian_domain_iff_complex`,
  `Papers.arxiv_2404_09019.ofRealL2CLM_driftLogLaplacian`,
  `Papers.arxiv_2404_09019.bochnerPlancherelEquivReal_driftLogLaplacian_ae`.

## Source correspondence

* `main.tex`:
  * `\label{lab}`, `\label{ess}` (Eqs. 1.4–1.5, lines 234–247): `realLineDerivPMap`,
    `mem_realLineDerivPMap_domain_iff`, `bochnerPlancherelEquivReal_realLineDerivPMap_ae`,
    `driftLogLaplacian`, `complexDriftLogLaplacian`, `mem_driftLogLaplacian_domain_iff_complex`,
    `ofRealL2CLM_driftLogLaplacian`, `bochnerPlancherelEquivReal_driftLogLaplacian_ae`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_09019

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap PDE
open scoped ENNReal FourierTransform SchwartzMap InnerProductSpace LinearPMap LineDeriv
  ComplexConjugate Topology

/-! ### 1. Unbounded 1D Weak-Derivative Operator on $H^1(\mathbb{R})$ -/

/-- Unbounded 1D weak-derivative operator $d/dx$ on $L^2(\mathbb{R}, \mathbb{R})$ with domain
$\mathrm{ran}(\mathrm{h1ValueL}) = H^1(\mathbb{R}) \subseteq L^2(\mathbb{R}, \mathbb{R})$, mapping
$\mathrm{h1ValueL}\,w \mapsto \mathrm{h1DerivL}\,w$. -/
def realLineDerivPMap :
    Lp ℝ 2 (volume : Measure ℝ) →ₗ.[ℝ] Lp ℝ 2 (volume : Measure ℝ) where
  domain := LinearMap.range
    (TauCeti.h1ValueL : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ))
  toFun :=
    (TauCeti.h1DerivL :
      TauCeti.W1p (volume : Measure ℝ) ⊤ 2 →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ)).comp
      (LinearEquiv.ofInjective
        (TauCeti.h1ValueL :
          TauCeti.W1p (volume : Measure ℝ) ⊤ 2 →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ))
        TauCeti.h1ValueL_injective).symm.toLinearMap

/-- The domain of `realLineDerivPMap` is `LinearMap.range TauCeti.h1ValueL`. -/
theorem realLineDerivPMap_domain :
    realLineDerivPMap.domain =
      LinearMap.range
        (TauCeti.h1ValueL :
          TauCeti.W1p (volume : Measure ℝ) ⊤ 2 →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ)) := by rfl

/-- Action of `realLineDerivPMap` on an embedded $H^1(\mathbb{R})$ element $\mathrm{h1ValueL}\,w$.
-/
@[grind =]
theorem realLineDerivPMap_h1ValueL (w : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    realLineDerivPMap ⟨TauCeti.h1ValueL w, realLineDerivPMap_domain.symm ▸ ⟨w, rfl⟩⟩ =
      TauCeti.h1DerivL w := by
  let e := LinearEquiv.ofInjective
    (TauCeti.h1ValueL :
      TauCeti.W1p (volume : Measure ℝ) ⊤ 2 →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    TauCeti.h1ValueL_injective
  exact congrArg TauCeti.h1DerivL (TauCeti.h1ValueL_injective
    (congrArg Subtype.val (e.apply_symm_apply ⟨TauCeti.h1ValueL w, ⟨w, rfl⟩⟩)))

private theorem compLp_ofRealCLM_eq_ofRealL2CLM (u : Lp ℝ 2 (volume : Measure ℝ)) :
    Complex.ofRealCLM.compLp u = Lp.ofRealL2CLM volume u :=
  Lp.ext (EventuallyEq.trans (Complex.ofRealCLM.coeFn_compLp u) (Lp.coeFn_ofRealL2CLM u).symm)

private theorem fourier_ofRealL2CLM_weakDeriv_ae {u u' : Lp ℝ 2 (volume : Measure ℝ)}
    (hw : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ u u' 1) :
    ((𝓕 (Lp.ofRealL2CLM volume u') : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) *
        ((𝓕 (Lp.ofRealL2CLM volume u) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ := by
  have htd := (TauCeti.hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq
    u u' (1 : ℝ)).mp hw
  rw [compLp_ofRealCLM_eq_ofRealL2CLM u, compLp_ofRealCLM_eq_ofRealL2CLM u'] at htd
  have hF_td := congrArg (FourierTransform.fourier : 𝓢'(ℝ, ℂ) → 𝓢'(ℝ, ℂ)) htd
  rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
    Lp.fourier_toTemperedDistribution_eq] at hF_td
  have htg_re : Function.HasTemperateGrowth (inner ℝ · (1 : ℝ) : ℝ → ℝ) := by fun_prop
  have htg : Function.HasTemperateGrowth (fun ξ : ℝ ↦ (⟪ξ, (1 : ℝ)⟫_ℝ : ℂ)) :=
    Complex.ofRealCLM.hasTemperateGrowth.comp htg_re
  have hloc : LocallyIntegrable
      (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) *
        ((𝓕 (Lp.ofRealL2CLM volume u) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) volume :=
    ((Lp.memLp (𝓕 (Lp.ofRealL2CLM volume u))).locallyIntegrable
      (by norm_num)).continuous_mul (by fun_prop)
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq
    (𝓕 (Lp.ofRealL2CLM volume u') : Lp ℂ 2 (volume : Measure ℝ)) hloc fun φ ↦ ?_
  rw [← hF_td, _root_.smul_apply, Lp.smulLeftCLM_toTemperedDistribution_apply htg, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [RCLike.inner_apply (𝕜 := ℝ), conj_trivial, one_mul]
  simp only [smul_eq_mul]; ring

/-- Angular Fourier characterization of $H^1(\mathbb{R})$ as the domain of `realLineDerivPMap`:
$u \in \mathcal{D}(d/dx) \iff p \mapsto i p \widehat{u}(p) \in L^2(\mathbb{R}, \mathbb{C})$ under
`Lp.bochnerPlancherelEquivReal ℂ`. -/
theorem mem_realLineDerivPMap_domain_iff (u : Lp ℝ 2 (volume : Measure ℝ)) :
    u ∈ realLineDerivPMap.domain ↔
      MemLp (fun p : ℝ ↦ Complex.I * (p : ℂ) *
        (Lp.bochnerPlancherelEquivReal ℂ (Lp.ofRealL2CLM volume u) : ℝ → ℂ) p)
        2 (volume : Measure ℝ) := by
  rw [realLineDerivPMap_domain,
    memLp_bochnerPlancherelEquivReal_iff_fourier (fun p ↦ Complex.I * (p : ℂ)),
    show (fun ξ : ℝ ↦ Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) *
        ((𝓕 (Lp.ofRealL2CLM volume u) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) =
      fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) *
        ((𝓕 (Lp.ofRealL2CLM volume u) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ by
      ext ξ; push_cast; ring]
  constructor
  · rintro ⟨w, rfl⟩
    exact (Lp.memLp (𝓕 (Lp.ofRealL2CLM volume (TauCeti.h1DerivL w)))).ae_eq
      (fourier_ofRealL2CLM_weakDeriv_ae (TauCeti.hasWeakLineDerivOn_h1ValueL w))
  · intro hmem
    set h : Lp ℂ 2 (volume : Measure ℝ) := hmem.toLp _
    set u' : Lp ℝ 2 (volume : Measure ℝ) := Lp.reL2CLM volume (𝓕⁻ h)
    have hm_symm : ∀ᵐ ξ : ℝ ∂(volume : Measure ℝ),
        (2 * Real.pi * Complex.I * ((-ξ : ℝ) : ℂ)) = star (2 * Real.pi * Complex.I * (ξ : ℂ)) :=
      Eventually.of_forall fun ξ ↦ by apply Complex.ext <;> simp
    have hFu' : (𝓕 (Lp.ofRealL2CLM volume u') : Lp ℂ 2 (volume : Measure ℝ)) = h := by
      rw [Lp.ofRealL2CLM_reL2CLM_fourierInv_hermitian_mul_eq hm_symm hmem.coeFn_toLp,
        FourierTransform.fourier_fourierInv_eq]
    have hline : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ u u' 1 := by
      rw [TauCeti.hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq,
        compLp_ofRealCLM_eq_ofRealL2CLM u, compLp_ofRealCLM_eq_ofRealL2CLM u']
      set T₁ : 𝓢'(ℝ, ℂ) := Lp.toTemperedDistribution (Lp.ofRealL2CLM volume u)
      set T₂ : 𝓢'(ℝ, ℂ) := Lp.toTemperedDistribution (Lp.ofRealL2CLM volume u')
      suffices hF : 𝓕 (∂_{(1 : ℝ)} T₁) = 𝓕 T₂ by
        ext φ
        have hφ : (𝓕 (𝓕⁻ φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) = φ := FourierTransform.fourier_fourierInv_eq φ
        rw [← hφ, ← TemperedDistribution.fourier_apply, ← TemperedDistribution.fourier_apply, hF]
      rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
        Lp.fourier_toTemperedDistribution_eq, hFu']
      have htg_re : Function.HasTemperateGrowth (inner ℝ · (1 : ℝ) : ℝ → ℝ) := by fun_prop
      have htg : Function.HasTemperateGrowth (fun ξ : ℝ ↦ (⟪ξ, (1 : ℝ)⟫_ℝ : ℂ)) :=
        Complex.ofRealCLM.hasTemperateGrowth.comp htg_re
      ext φ
      rw [_root_.smul_apply, Lp.smulLeftCLM_toTemperedDistribution_apply htg,
        Lp.toTemperedDistribution_apply, ← integral_smul]
      refine integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ ?_)
      dsimp only [h]; rw [hξ, RCLike.inner_apply (𝕜 := ℝ), conj_trivial, one_mul]
      simp only [smul_eq_mul]; ring
    have hrest : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
      rw [Opens.coe_top, Measure.restrict_univ]
    let castIso := TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) hrest
    have hfderiv : TauCeti.HasWeakFDerivOn (volume : Measure ℝ) ⊤ (castIso.symm u)
        (fun x ↦ innerSL ℝ ((castIso.symm u') x)) := by
      refine TauCeti.hasWeakFDerivOn_iff.mpr fun t ↦ ?_
      have hs : TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤
          (u : ℝ → ℝ) (t • fun x ↦ u' x) t := by
        simpa only [smul_eq_mul, mul_one] using hline.smul_direction t
      refine (hs.congr_ae (Eventually.of_forall fun x ↦ by
        rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ])).congr_ae_deriv
        (Eventually.of_forall fun x ↦ by
          dsimp only
          rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ]
          simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply,
            conj_trivial])
    refine ⟨TauCeti.W1p.mk (castIso.symm u) (castIso.symm u') hfderiv, ?_⟩
    change TauCeti.h1ValueL _ = u
    rw [TauCeti.h1ValueL_def, comp_apply, TauCeti.W1p.valueL_apply, TauCeti.W1p.value_mk]
    exact castIso.apply_symm_apply u

/-- Angular Fourier action of `realLineDerivPMap` under `Lp.bochnerPlancherelEquivReal ℂ`:
$(\widehat{d u / dx})(p) = i p \widehat{u}(p)$ almost everywhere on $\mathbb{R}$. -/
theorem bochnerPlancherelEquivReal_realLineDerivPMap_ae (u : realLineDerivPMap.domain) :
    (Lp.bochnerPlancherelEquivReal ℂ (Lp.ofRealL2CLM volume (realLineDerivPMap u)) : ℝ → ℂ)
      =ᵐ[volume]
      fun p : ℝ ↦ Complex.I * (p : ℂ) *
        (Lp.bochnerPlancherelEquivReal ℂ
          (Lp.ofRealL2CLM volume (u : Lp ℝ 2 (volume : Measure ℝ))) : ℝ → ℂ) p := by
  obtain ⟨w, hw⟩ : (u : Lp ℝ 2 (volume : Measure ℝ)) ∈
      LinearMap.range
        (TauCeti.h1ValueL :
          TauCeti.W1p (volume : Measure ℝ) ⊤ 2 →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ)) := u.property
  have hu_eq : u = ⟨TauCeti.h1ValueL w, realLineDerivPMap_domain.symm ▸ ⟨w, rfl⟩⟩ :=
    Subtype.ext hw.symm
  rw [hu_eq, realLineDerivPMap_h1ValueL]
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hpos.ne')
  filter_upwards [coeFn_bochnerPlancherelEquivReal_eq_fourier
      (Lp.ofRealL2CLM volume (TauCeti.h1DerivL w)),
    coeFn_bochnerPlancherelEquivReal_eq_fourier (Lp.ofRealL2CLM volume (TauCeti.h1ValueL w)),
    hqmp.ae_eq_comp (fourier_ofRealL2CLM_weakDeriv_ae (TauCeti.hasWeakLineDerivOn_h1ValueL w))]
    with p h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  rw [smul_eq_mul, mul_comm (2 * Real.pi)⁻¹, ← div_eq_mul_inv] at h3
  rw [h1, h3, h2]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast; field_simp [h2pi]

/-! ### 2. Genuine Operator $L_{a,b}$ and Complex Multiplier Intertwining -/

/-- Genuine real unbounded operator
$L_{a,b} := \frac{1}{2}\ln(-d^2/dx^2) - b \frac{d}{dx} - a$ on $L^2(\mathbb{R}, \mathbb{R})$. -/
def driftLogLaplacian (a b : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) →ₗ.[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  ((1 / 2 : ℝ) • realLogLaplacian ℝ) - (b • realLineDerivPMap) -
    (a • PaperLib.LinearPMap.id ℝ (Lp ℝ 2 (volume : Measure ℝ)))

/-- Definitional unfolding of `driftLogLaplacian`. -/
theorem driftLogLaplacian_def (a b : ℝ) :
    driftLogLaplacian a b =
      ((1 / 2 : ℝ) • realLogLaplacian ℝ) - (b • realLineDerivPMap) -
        (a • PaperLib.LinearPMap.id ℝ (Lp ℝ 2 (volume : Measure ℝ))) := by rfl

/-- Domain decomposition of `driftLogLaplacian a b` into
$\mathcal{D}(\ln(-d^2/dx^2)_{\mathbb{R}}) \cap \mathcal{D}(d/dx)$. -/
theorem mem_driftLogLaplacian_domain_iff (a b : ℝ) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    u ∈ (driftLogLaplacian a b).domain ↔
      u ∈ (realLogLaplacian ℝ).domain ∧ u ∈ realLineDerivPMap.domain := by
  rw [driftLogLaplacian_def, LinearPMap.sub_domain, LinearPMap.sub_domain, LinearPMap.smul_domain,
    LinearPMap.smul_domain, LinearPMap.smul_domain, PaperLib.LinearPMap.id_domain,
    Submodule.mem_inf, Submodule.mem_inf]
  exact and_iff_left Submodule.mem_top

/-- Term-by-term action of `driftLogLaplacian a b` on an element of its domain. -/
theorem driftLogLaplacian_apply_of_mem (a b : ℝ) {u : Lp ℝ 2 (volume : Measure ℝ)}
    (hu : u ∈ (driftLogLaplacian a b).domain)
    (hu₁ : u ∈ (realLogLaplacian ℝ).domain) (hu₂ : u ∈ realLineDerivPMap.domain) :
    driftLogLaplacian a b ⟨u, hu⟩ =
      (1 / 2 : ℝ) • realLogLaplacian ℝ ⟨u, hu₁⟩ - b • realLineDerivPMap ⟨u, hu₂⟩ - a • u := by
  let u' : (((1 / 2 : ℝ) • realLogLaplacian ℝ) - (b • realLineDerivPMap) -
      (a • PaperLib.LinearPMap.id ℝ (Lp ℝ 2 (volume : Measure ℝ)))).domain := ⟨u, hu⟩
  change (((1 / 2 : ℝ) • realLogLaplacian ℝ) - (b • realLineDerivPMap) -
      (a • PaperLib.LinearPMap.id ℝ (Lp ℝ 2 (volume : Measure ℝ)))) u' = _
  rw [LinearPMap.sub_apply, LinearPMap.sub_apply, LinearPMap.smul_apply, LinearPMap.smul_apply,
    LinearPMap.smul_apply, PaperLib.LinearPMap.id_apply]

/-- Complex Fourier-multiplier realization of $L_{a,b}$ on $L^2(\mathbb{R}, \mathbb{C})$, obtained
by conjugating maximal multiplication by `driftLogSymbol a b` along
`(Lp.bochnerPlancherelEquivReal ℂ).symm`. -/
def complexDriftLogLaplacian (a b : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearPMap.unitaryConj (Lp.bochnerPlancherelEquivReal ℂ).symm
    (MeasureTheory.l2MultOp (volume : Measure ℝ) (driftLogSymbol a b))

/-- Definitional unfolding of `complexDriftLogLaplacian`. -/
theorem complexDriftLogLaplacian_def (a b : ℝ) :
    complexDriftLogLaplacian a b =
      LinearPMap.unitaryConj (Lp.bochnerPlancherelEquivReal ℂ).symm
        (MeasureTheory.l2MultOp (volume : Measure ℝ) (driftLogSymbol a b)) := by rfl

@[simp]
theorem mem_complexDriftLogLaplacian_domain_iff (a b : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    v ∈ (complexDriftLogLaplacian a b).domain ↔
      MemLp (fun p : ℝ ↦ driftLogSymbol a b p *
        (Lp.bochnerPlancherelEquivReal ℂ v : ℝ → ℂ) p) 2 (volume : Measure ℝ) := by
  rw [complexDriftLogLaplacian_def, LinearPMap.mem_unitaryConj_domain_iff,
    LinearIsometryEquiv.symm_symm, l2MultOp_domain, mem_l2MultOpDomain_iff]

/-- Angular Fourier action of `complexDriftLogLaplacian` in terms of `MeasureTheory.l2MultOp` and
`Lp.bochnerPlancherelEquivReal ℂ`. -/
theorem bochnerPlancherelEquivReal_complexDriftLogLaplacian_apply (a b : ℝ)
    (v : (complexDriftLogLaplacian a b).domain) :
    Lp.bochnerPlancherelEquivReal ℂ (complexDriftLogLaplacian a b v) =
      MeasureTheory.l2MultOp (volume : Measure ℝ) (driftLogSymbol a b)
        ⟨Lp.bochnerPlancherelEquivReal ℂ (v : Lp ℂ 2 (volume : Measure ℝ)),
          (mem_complexDriftLogLaplacian_domain_iff a b _).mp v.property⟩ := by
  set U := Lp.bochnerPlancherelEquivReal ℂ
  have hv : complexDriftLogLaplacian a b v =
      U.symm (MeasureTheory.l2MultOp (volume : Measure ℝ) (driftLogSymbol a b)
        ⟨(U.symm).symm (v : Lp ℂ 2 (volume : Measure ℝ)),
          (LinearPMap.mem_unitaryConj_domain_iff (U := U.symm)
            (A := MeasureTheory.l2MultOp (volume : Measure ℝ) (driftLogSymbol a b))).mp
            v.property⟩) :=
    LinearPMap.unitaryConj_apply U.symm
      (MeasureTheory.l2MultOp (volume : Measure ℝ) (driftLogSymbol a b)) v
  rw [hv, U.apply_symm_apply]; rfl

/-- Domain equivalence for $b \ne 0$: $u \in \mathcal{D}(L_{a,b})$ if and only if its
complexification $\iota_{\mathbb{R}} u$ belongs to $\mathcal{D}(\mathrm{complexDriftLogLaplacian})$.
-/
theorem mem_driftLogLaplacian_domain_iff_complex {a b : ℝ} (hb : b ≠ 0)
    (u : Lp ℝ 2 (volume : Measure ℝ)) :
    u ∈ (driftLogLaplacian a b).domain ↔
      Lp.ofRealL2CLM volume u ∈ (complexDriftLogLaplacian a b).domain := by
  set v : Lp ℂ 2 (volume : Measure ℝ) := Lp.ofRealL2CLM volume u
  set U := Lp.bochnerPlancherelEquivReal ℂ
  rw [mem_driftLogLaplacian_domain_iff, realLogLaplacian_domain, mem_realLogLaplacianDomain_iff,
    mem_logLaplacian_domain_iff, mem_realLineDerivPMap_domain_iff,
    mem_complexDriftLogLaplacian_domain_iff]
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
  rw [show MemLp (fun ξ : ℝ ↦ (logLaplacianSymbol ξ : ℂ) *
      ((𝓕 v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) 2 (volume : Measure ℝ) ↔
      MemLp (fun p : ℝ ↦ (logLaplacianSymbol (p / (2 * Real.pi)) : ℂ) *
        (U v : ℝ → ℂ) p) 2 (volume : Measure ℝ) by
    rw [memLp_bochnerPlancherelEquivReal_iff_fourier
      (fun p ↦ (logLaplacianSymbol (p / (2 * Real.pi)) : ℂ))]
    exact memLp_congr_ae (Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [mul_div_cancel_left₀ ξ hpos.ne'])]
  have hp_ne : ∀ᵐ p : ℝ ∂(volume : Measure ℝ), p ≠ 0 := by rw [ae_iff]; simp
  have hre_ae : ∀ᵐ p : ℝ ∂(volume : Measure ℝ), (Real.log (|p| / Real.exp a) : ℂ) =
      ((1 / 2 : ℝ) * logLaplacianSymbol (p / (2 * Real.pi)) - a : ℂ) :=
    hp_ne.mono fun p hp ↦ by
      rw [show Real.log (|p| / Real.exp a) =
          (1 / 2 : ℝ) * logLaplacianSymbol (p / (2 * Real.pi)) - a by
        rw [logLaplacianSymbol_apply, Real.norm_eq_abs, abs_div, abs_of_pos hpos,
          mul_div_cancel₀ _ hpos.ne', Real.log_div (abs_ne_zero.mpr hp) (Real.exp_ne_zero a),
          Real.log_exp]; ring]; push_cast; ring
  constructor
  · rintro ⟨hlog, hderiv⟩
    have hre_part : MemLp (fun p : ℝ ↦ (Real.log (|p| / Real.exp a) : ℂ) *
        (U v : ℝ → ℂ) p) 2 (volume : Measure ℝ) :=
      ((hlog.const_smul ((1 / 2 : ℝ) : ℂ)).sub
        ((Lp.memLp (U v)).const_smul (a : ℂ))).ae_eq <| hre_ae.mono fun p hp ↦ by
          dsimp only [Pi.sub_apply, Pi.smul_apply]; rw [smul_eq_mul, smul_eq_mul, hp]
          push_cast; ring
    refine (hre_part.sub (hderiv.const_smul (b : ℂ))).ae_eq (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Pi.sub_apply, Pi.smul_apply]; rw [smul_eq_mul, driftLogSymbol_def]; ring
  · intro htot
    have hre_part : MemLp (fun p : ℝ ↦ (Real.log (|p| / Real.exp a) : ℂ) *
        (U v : ℝ → ℂ) p) 2 (volume : Measure ℝ) :=
      htot.mono (((Complex.continuous_ofReal.measurable.comp
        ((continuous_abs.measurable.div_const _).log)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (U v))) (Eventually.of_forall fun p ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← driftLogSymbol_re a b p]
          exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _))
    refine ⟨((hre_part.add ((Lp.memLp (U v)).const_smul (a : ℂ))).const_smul
      (2 : ℂ)).ae_eq (hre_ae.mono fun p hp ↦ by
        dsimp only [Pi.smul_apply, Pi.add_apply]; rw [smul_eq_mul, smul_eq_mul, hp]
        push_cast; ring),
      htot.of_le_mul (c := |b|⁻¹)
        (((measurable_const.mul Complex.continuous_ofReal.measurable).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable (U v))) (Eventually.of_forall fun p ↦ ?_)⟩
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, ← mul_assoc]
    have him_le : |b| * |p| ≤ ‖driftLogSymbol a b p‖ := by
      simpa only [driftLogSymbol_im, abs_neg, abs_mul] using
        Complex.abs_im_le_norm (driftLogSymbol a b p)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← inv_mul_cancel_left₀ (abs_ne_zero.mpr hb) |p|]
    exact mul_le_mul_of_nonneg_left him_le (by positivity)

/-- Intertwining between the real operator `driftLogLaplacian a b` and its complex Fourier
multiplier counterpart `complexDriftLogLaplacian a b` for $b \ne 0$. -/
theorem ofRealL2CLM_driftLogLaplacian {a b : ℝ} (hb : b ≠ 0) (u : (driftLogLaplacian a b).domain) :
    Lp.ofRealL2CLM volume (driftLogLaplacian a b u) =
      complexDriftLogLaplacian a b ⟨Lp.ofRealL2CLM volume (u : Lp ℝ 2 (volume : Measure ℝ)),
        (mem_driftLogLaplacian_domain_iff_complex hb _).mp u.property⟩ := by
  obtain ⟨hu_log, hu_der⟩ := (mem_driftLogLaplacian_domain_iff a b _).mp u.property
  have hval := driftLogLaplacian_apply_of_mem a b u.property hu_log hu_der
  set U := Lp.bochnerPlancherelEquivReal ℂ
  apply U.injective
  have hsmul_real (r : ℝ) (x : Lp ℝ 2 (volume : Measure ℝ)) :
      U (Lp.ofRealL2CLM volume (r • x)) =
        (r : ℂ) • U (Lp.ofRealL2CLM volume x) := by
    rw [(Lp.ofRealL2CLM volume).map_smul, show r • Lp.ofRealL2CLM volume x =
      (r : ℂ) • Lp.ofRealL2CLM volume x from rfl, U.map_smul]
  rw [hval, map_sub, map_sub, map_sub, map_sub, hsmul_real, hsmul_real, hsmul_real,
    bochnerPlancherelEquivReal_complexDriftLogLaplacian_apply]
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hpos.ne')
  have hp_ne : ∀ᵐ p : ℝ ∂(volume : Measure ℝ), p ≠ 0 := by rw [ae_iff]; simp
  set v := Lp.ofRealL2CLM volume (u : Lp ℝ 2 (volume : Measure ℝ))
  set A₁ := U (Lp.ofRealL2CLM volume (realLogLaplacian ℝ ⟨u, hu_log⟩))
  set A₂ := U (Lp.ofRealL2CLM volume (realLineDerivPMap ⟨u, hu_der⟩))
  set A₃ := U v
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (((1 / 2 : ℝ) : ℂ) • A₁ - (b : ℂ) • A₂) ((a : ℂ) • A₃),
    Lp.coeFn_sub (((1 / 2 : ℝ) : ℂ) • A₁) ((b : ℂ) • A₂),
    Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) A₁, Lp.coeFn_smul (b : ℂ) A₂, Lp.coeFn_smul (a : ℂ) A₃,
    coeFn_bochnerPlancherelEquivReal_eq_fourier
      (Lp.ofRealL2CLM volume (realLogLaplacian ℝ ⟨u, hu_log⟩)),
    coeFn_bochnerPlancherelEquivReal_eq_fourier v,
    hqmp.ae_eq_comp (fourier_ofRealL2CLM_realLogLaplacian_ae ⟨u, hu_log⟩),
    bochnerPlancherelEquivReal_realLineDerivPMap_ae ⟨u, hu_der⟩,
    l2MultOp_apply_ae volume (driftLogSymbol a b) ⟨A₃, (mem_complexDriftLogLaplacian_domain_iff
      a b _).mp ((mem_driftLogLaplacian_domain_iff_complex hb _).mp u.property)⟩,
    hp_ne] with p hs1 hs2 hsm1 hsm2 hsm3 hA1 hA3 hlog_p hder_p hmult hp
  dsimp only [Function.comp_apply] at hlog_p
  rw [smul_eq_mul, mul_comm (2 * Real.pi)⁻¹, ← div_eq_mul_inv] at hlog_p
  have hsym := driftLogSymbol_two_pi_mul a b (div_ne_zero hp hpos.ne')
  rw [mul_div_cancel₀ p hpos.ne'] at hsym
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hsym' : driftLogSymbol a b p =
      (((1 / 2 : ℝ) * logLaplacianSymbol (p / (2 * Real.pi)) - a : ℝ) : ℂ) -
        Complex.I * (b : ℂ) * (p : ℂ) := by rw [hsym]; push_cast; field_simp [h2pi]
  rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hsm1, hsm2, hsm3, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, hA1, hlog_p, hder_p, hmult, hsym', hA3]
  push_cast; ring

/-- Angular Fourier action formula for `driftLogLaplacian a b` ($b \ne 0$) under
`Lp.bochnerPlancherelEquivReal ℂ`:
$\widehat{L_{a,b} u}(p) = \lambda_{a,b}(p) \widehat{u}(p)$ almost everywhere on $\mathbb{R}$. -/
theorem bochnerPlancherelEquivReal_driftLogLaplacian_ae {a b : ℝ} (hb : b ≠ 0)
    (u : (driftLogLaplacian a b).domain) :
    (Lp.bochnerPlancherelEquivReal ℂ (Lp.ofRealL2CLM volume (driftLogLaplacian a b u)) : ℝ → ℂ)
      =ᵐ[volume]
      fun p : ℝ ↦ driftLogSymbol a b p *
        (Lp.bochnerPlancherelEquivReal ℂ
          (Lp.ofRealL2CLM volume (u : Lp ℝ 2 (volume : Measure ℝ))) : ℝ → ℂ) p := by
  rw [ofRealL2CLM_driftLogLaplacian hb u, bochnerPlancherelEquivReal_complexDriftLogLaplacian_apply]
  exact l2MultOp_apply_ae (volume : Measure ℝ) (driftLogSymbol a b) _

end Papers.arxiv_2404_09019

end
