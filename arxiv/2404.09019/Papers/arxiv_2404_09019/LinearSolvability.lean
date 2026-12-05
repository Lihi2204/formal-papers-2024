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

public import Papers.arxiv_2404_09019.DriftLogOperator
public import TauCeti.MeasureTheory.Function.Lp.Convolution

/-!
# Unique $L^2(\mathbb{R})$ Solvability and Resolvent Bounds for $L_{a,b}$ (`arXiv:2404.09019`)

This module formalizes Section 4 (equations `(4.1)`–`(4.3)`, Lemma 5, and Remark 6) together with
the $L^2(\mathbb{R})$ and $L^1(\mathbb{R}) * L^2(\mathbb{R})$ resolvent bounds used in Sections 2
and 3 of Chen and Vougalter (`arXiv:2404.09019`):

1. **Pointwise characterization and homogeneous uniqueness**: term-by-term almost-everywhere
   characterization `driftLogLaplacian_eq_iff_ae` of the linear drift-logarithmic problem
   $\frac{1}{2}\ln(-d^2/dx^2)u - b\frac{du}{dx} - au = f$, and triviality of square-integrable
   solutions of the homogeneous problem $L_{a,b} w = 0$ when $b \ne 0$
   (`eq_zero_of_driftLogLaplacian_eq_zero`).
2. **Bounded real-linear inverse and Fourier multiplier bounds**: the continuous linear inverse
   `driftLogInverseCLM` ($L_{a,b}^{-1} : L^2(\mathbb{R}) \to L^2(\mathbb{R})$), its angular
   Fourier formula $\widehat{L_{a,b}^{-1} f}(p) = \widehat{f}(p) / \lambda_{a,b}(p)$ a.e. under
   `MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ`, right- and left-inverse identities on
   $\mathcal{D}(L_{a,b})$, bijectivity of $L_{a,b}$, pointwise a.e. Fourier bounds, the $L^2$
   operator norm estimate $\|L_{a,b}^{-1} f\|_{L^2} \le \|f\|_{L^2} / C_{a,b}$, and the
   Young--Plancherel convolution resolvent estimate
   $\|L_{a,b}^{-1}(\mathcal{K} * G)\|_{L^2} \le (\|\mathcal{K}\|_{L^1} / C_{a,b}) \|G\|_{L^2}$.
3. **Unique nontrivial square-integrable solvability**: `driftLogLinearSolution`, unique
   solvability `existsUnique_driftLogLaplacian_eq` for arbitrary $f \in L^2(\mathbb{R})$, and
   nontriviality `driftLogLinearSolution_ne_zero` and `existsUnique_ne_zero_driftLogLaplacian_eq`
   whenever $f \ne 0$.

## Main declarations

* `Papers.arxiv_2404_09019.driftLogLaplacian_eq_iff_ae`,
  `Papers.arxiv_2404_09019.eq_zero_of_driftLogLaplacian_eq_zero`.
* `Papers.arxiv_2404_09019.driftLogInverseCLM`,
  `Papers.arxiv_2404_09019.bochnerPlancherelEquivReal_driftLogInverseCLM_ae`,
  `Papers.arxiv_2404_09019.driftLogInverseCLM_mem_domain`,
  `Papers.arxiv_2404_09019.driftLogLaplacian_driftLogInverseCLM`,
  `Papers.arxiv_2404_09019.eq_driftLogInverseCLM_of_driftLogLaplacian_eq`,
  `Papers.arxiv_2404_09019.bijective_driftLogLaplacian`.
* `Papers.arxiv_2404_09019.ae_norm_bochnerPlancherelEquivReal_driftLogInverseCLM_le`,
  `Papers.arxiv_2404_09019.norm_driftLogInverseCLM_le`,
  `Papers.arxiv_2404_09019.norm_driftLogInverseCLM_convolutionLp_le`.
* `Papers.arxiv_2404_09019.driftLogLinearSolution`,
  `Papers.arxiv_2404_09019.existsUnique_driftLogLaplacian_eq`,
  `Papers.arxiv_2404_09019.driftLogLinearSolution_ne_zero`,
  `Papers.arxiv_2404_09019.existsUnique_ne_zero_driftLogLaplacian_eq`.

## Source correspondence

* `main.tex`:
  * `\label{lp}` (Eq. 4.1, lines 675–681): `driftLogLaplacian_eq_iff_ae`.
  * `\label{lnw}` (Eq. 4.2, lines 696–705): `eq_zero_of_driftLogLaplacian_eq_zero`.
  * `\label{upfp0}` and display bound in Section 4 (Eq. 4.3, lines 708–718): `driftLogInverseCLM`,
    `bochnerPlancherelEquivReal_driftLogInverseCLM_ae`,
    `ae_norm_bochnerPlancherelEquivReal_driftLogInverseCLM_le`, `norm_driftLogInverseCLM_le`.
  * `\label{uhub}`, `\label{xiup2hub}` (Eqs. 2.5–2.6, 2.15,
    3.10): `ae_norm_bochnerPlancherelEquivReal_driftLogInverseCLM_convolutionLp_le`,
    `norm_driftLogInverseCLM_convolutionLp_le`.
  * Lemma 5 and `\label{u0}` (Eq. 1.7, lines 280–283, 684–686): `driftLogLinearSolution`,
    `existsUnique_driftLogLaplacian_eq`.
  * Remark 6 (lines 722–725): `driftLogLinearSolution_ne_zero`,
    `existsUnique_ne_zero_driftLogLaplacian_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_09019

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap PDE
open scoped ENNReal FourierTransform InnerProductSpace LinearPMap ComplexConjugate Topology

/-! ### 1. Pointwise Characterization of $L_{a,b} u = f$ and Homogeneous Uniqueness -/

private theorem norm_l2_le_of_ae_norm_le {U F : Lp ℂ 2 (volume : Measure ℝ)} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ᵐ p ∂(volume : Measure ℝ), ‖(U : ℝ → ℂ) p‖ ≤ c * ‖(F : ℝ → ℂ) p‖) :
    ‖U‖ ≤ c * ‖F‖ := by
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top F)) ?_
  calc eLpNorm (U : ℝ → ℂ) 2 volume
      ≤ eLpNorm (fun p : ℝ ↦ (c : ℂ) * (F : ℝ → ℂ) p) 2 volume := by
        refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
        filter_upwards [h] with p hp
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc] using hp
    _ = ENNReal.ofReal c * eLpNorm (F : ℝ → ℂ) 2 volume := by
        have hsm : (fun p : ℝ ↦ (c : ℂ) * (F : ℝ → ℂ) p) = (c : ℂ) • (F : ℝ → ℂ) := rfl
        rw [hsm, eLpNorm_const_smul, eNorm_eq_nnNorm, Complex.nnNorm_real,
          Real.nnNorm_of_nonneg hc, ENNReal.ofReal_eq_coe_nnreal hc]

/-- Term-by-term almost-everywhere characterization of the linear equation $L_{a,b} u = f$ in
$L^2(\mathbb{R}, \mathbb{R})$. -/
theorem driftLogLaplacian_eq_iff_ae (a b : ℝ) (u f : Lp ℝ 2 (volume : Measure ℝ)) :
    (∃ hu : u ∈ (driftLogLaplacian a b).domain, driftLogLaplacian a b ⟨u, hu⟩ = f) ↔
      ∃ (hu₁ : u ∈ (realLogLaplacian ℝ).domain) (hu₂ : u ∈ realLineDerivPMap.domain),
        ∀ᵐ x ∂(volume : Measure ℝ),
          (1 / 2 : ℝ) * (realLogLaplacian ℝ ⟨u, hu₁⟩ : ℝ → ℝ) x -
            b * (realLineDerivPMap ⟨u, hu₂⟩ : ℝ → ℝ) x - a * (u : ℝ → ℝ) x =
            (f : ℝ → ℝ) x := by
  constructor
  · rintro ⟨hu, heq⟩
    obtain ⟨hu₁, hu₂⟩ := (mem_driftLogLaplacian_domain_iff a b u).mp hu
    refine ⟨hu₁, hu₂, ?_⟩
    rw [driftLogLaplacian_apply_of_mem a b hu hu₁ hu₂, Lp.ext_iff] at heq
    set L₁ := realLogLaplacian ℝ ⟨u, hu₁⟩
    set L₂ := realLineDerivPMap ⟨u, hu₂⟩
    filter_upwards [heq, Lp.coeFn_sub ((1 / 2 : ℝ) • L₁ - b • L₂) (a • u),
      Lp.coeFn_sub ((1 / 2 : ℝ) • L₁) (b • L₂), Lp.coeFn_smul (1 / 2 : ℝ) L₁,
      Lp.coeFn_smul b L₂, Lp.coeFn_smul a u] with x hx hs1 hs2 hsm1 hsm2 hsm3
    rw [← hx, hs1, Pi.sub_apply, hs2, Pi.sub_apply, hsm1, hsm2, hsm3,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  · rintro ⟨hu₁, hu₂, hae⟩
    have hu : u ∈ (driftLogLaplacian a b).domain :=
      (mem_driftLogLaplacian_domain_iff a b u).mpr ⟨hu₁, hu₂⟩
    refine ⟨hu, ?_⟩
    rw [driftLogLaplacian_apply_of_mem a b hu hu₁ hu₂]
    set L₁ := realLogLaplacian ℝ ⟨u, hu₁⟩
    set L₂ := realLineDerivPMap ⟨u, hu₂⟩
    refine Lp.ext ?_
    filter_upwards [hae, Lp.coeFn_sub ((1 / 2 : ℝ) • L₁ - b • L₂) (a • u),
      Lp.coeFn_sub ((1 / 2 : ℝ) • L₁) (b • L₂), Lp.coeFn_smul (1 / 2 : ℝ) L₁,
      Lp.coeFn_smul b L₂, Lp.coeFn_smul a u] with x hx hs1 hs2 hsm1 hsm2 hsm3
    rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hsm1, hsm2, hsm3,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, hx]

/-- Homogeneous uniqueness: for $b \ne 0$, any $w \in \mathcal{D}(L_{a,b})$ solving
$L_{a,b} w = 0$ vanishes identically in $L^2(\mathbb{R}, \mathbb{R})$. -/
theorem eq_zero_of_driftLogLaplacian_eq_zero {a b : ℝ} (hb : b ≠ 0)
    (w : (driftLogLaplacian a b).domain) (hw : driftLogLaplacian a b w = 0) :
    w = 0 := by
  set U := Lp.bochnerPlancherelEquivReal ℂ
  have h0 : U (Lp.ofRealL2CLM volume (driftLogLaplacian a b w)) = 0 := by
    rw [hw, map_zero, map_zero]
  have hae_zero : U (Lp.ofRealL2CLM volume (w : Lp ℝ 2 (volume : Measure ℝ)))
      =ᵐ[volume] (0 : Lp ℂ 2 (volume : Measure ℝ)) := by
    filter_upwards [bochnerPlancherelEquivReal_driftLogLaplacian_ae hb w,
      h0 ▸ Lp.coeFn_zero ℂ 2 (volume : Measure ℝ), Lp.coeFn_zero ℂ 2 (volume : Measure ℝ),
      ae_driftLogLowerBound_le a b] with p hmul hz hz0 hlb
    rw [hz0, Pi.zero_apply]
    exact (mul_eq_zero.mp (hmul.symm.trans hz)).resolve_left
      (norm_pos_iff.mp ((driftLogLowerBound_pos hb).trans_le hlb))
  have hF0 : U (Lp.ofRealL2CLM volume (w : Lp ℝ 2 (volume : Measure ℝ))) = 0 :=
    Lp.ext hae_zero
  apply Subtype.ext
  change (w : Lp ℝ 2 (volume : Measure ℝ)) = 0
  exact Lp.ofRealL2CLM_injective (U.injective (by rwa [map_zero, map_zero]))

/-! ### 2. Bounded Inverse $L_{a,b}^{-1}$ and Young–Plancherel Resolvent Bounds -/

/-- Bounded real-linear inverse $L_{a,b}^{-1} : L^2(\mathbb{R}, \mathbb{R}) \to
L^2(\mathbb{R}, \mathbb{R})$ for $b \ne 0$, acting on the angular Fourier side
`Lp.bochnerPlancherelEquivReal ℂ` by division by $\lambda_{a,b}(p)$. -/
def driftLogInverseCLM (a b : ℝ) (hb : b ≠ 0) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  let hmem : MemLp (fun p : ℝ ↦ (driftLogSymbol a b p)⁻¹) ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound (measurable_driftLogSymbol a b).inv.aestronglyMeasurable
      (driftLogLowerBound a b)⁻¹ (by
        filter_upwards [ae_driftLogLowerBound_le a b] with p hp
        rw [norm_inv]; exact inv_anti₀ (driftLogLowerBound_pos hb) hp)
  let multCLM : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL (volume : Measure ℝ) ∞ 2 2 (hmem.toLp _)
  let U := Lp.bochnerPlancherelEquivReal ℂ
  let complexInv : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L multCLM ∘L
      U.toContinuousLinearEquiv.toContinuousLinearMap
  (Lp.reL2CLM volume) ∘L (complexInv.restrictScalars ℝ) ∘L (Lp.ofRealL2CLM volume)

/-- Angular Fourier representation of `driftLogInverseCLM` under `Lp.bochnerPlancherelEquivReal ℂ`:
$\widehat{L_{a,b}^{-1} f}(p) = \widehat{f}(p) / \lambda_{a,b}(p)$ almost everywhere on
$\mathbb{R}$. -/
theorem bochnerPlancherelEquivReal_driftLogInverseCLM_ae (a b : ℝ) (hb : b ≠ 0)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (Lp.bochnerPlancherelEquivReal ℂ (Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb f)) : ℝ → ℂ)
      =ᵐ[volume]
      fun p : ℝ ↦ (Lp.bochnerPlancherelEquivReal ℂ (Lp.ofRealL2CLM volume f) : ℝ → ℂ) p /
        driftLogSymbol a b p := by
  set U := Lp.bochnerPlancherelEquivReal ℂ
  have hmem : MemLp (fun p : ℝ ↦ (driftLogSymbol a b p)⁻¹) ∞ (volume : Measure ℝ) :=
    memLp_top_of_bound (measurable_driftLogSymbol a b).inv.aestronglyMeasurable
      (driftLogLowerBound a b)⁻¹ ((ae_driftLogLowerBound_le a b).mono fun _ hp ↦
        (norm_inv _).trans_le (inv_anti₀ (driftLogLowerBound_pos hb) hp))
  set g : Lp ℂ 2 (volume : Measure ℝ) :=
    (lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holderL (volume : Measure ℝ) ∞ 2 2 (hmem.toLp _)
      (U (Lp.ofRealL2CLM volume f))
  have hg_ae : (g : ℝ → ℂ) =ᵐ[volume] fun p : ℝ ↦ (driftLogSymbol a b p)⁻¹ *
      (U (Lp.ofRealL2CLM volume f) : ℝ → ℂ) p := by
    filter_upwards [(lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).coeFn_holder (r := 2) (hmem.toLp _)
        (U (Lp.ofRealL2CLM volume f)), hmem.coeFn_toLp] with p h1 h2
    rw [show g = (lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).holder 2 (hmem.toLp _)
        (U (Lp.ofRealL2CLM volume f)) from rfl, h1, h2, lsmul_apply, smul_eq_mul]
  set h : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (U.symm g)
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hpos.ne'
  have hh_ae : (h : ℝ → ℂ) =ᵐ[volume] fun ξ : ℝ ↦ (driftLogSymbol a b (2 * Real.pi * ξ))⁻¹ *
      ((𝓕 (Lp.ofRealL2CLM volume f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ := by
    filter_upwards [coeFn_fourier_bochnerPlancherelEquivReal_symm g, hqmp.ae_eq_comp hg_ae,
      hqmp.ae_eq_comp (coeFn_bochnerPlancherelEquivReal_eq_fourier (Lp.ofRealL2CLM volume f))]
      with ξ h1 h2 h3
    dsimp only [Function.comp_apply] at h2 h3; rw [smul_eq_mul] at h2 h3
    rw [h1, h2, h3, mul_div_cancel_left₀ ξ hpos.ne']; field_simp [hsqrt_ne]
  have hm_symm : ∀ᵐ ξ : ℝ ∂(volume : Measure ℝ), (driftLogSymbol a b (2 * Real.pi * (-ξ)))⁻¹ =
      star ((driftLogSymbol a b (2 * Real.pi * ξ))⁻¹) :=
    Eventually.of_forall fun ξ ↦ by rw [mul_neg, driftLogSymbol_neg, star_inv₀]
  have hreal_eq : Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb f) = U.symm g := by
    change Lp.ofRealL2CLM volume (Lp.reL2CLM volume (U.symm g)) = U.symm g
    have hinv : U.symm g = 𝓕⁻ h := by
      dsimp only [h]; rw [FourierTransform.fourierInv_fourier_eq]
    exact hinv ▸ Lp.ofRealL2CLM_reL2CLM_fourierInv_hermitian_mul_eq hm_symm hh_ae
  rw [hreal_eq, U.apply_symm_apply]
  exact hg_ae.mono fun _ hp ↦ hp.trans (div_eq_inv_mul _ _).symm

/-- Every $f \in L^2(\mathbb{R}, \mathbb{R})$ is mapped by `driftLogInverseCLM a b hb` into
$\mathcal{D}(L_{a,b})$. -/
theorem driftLogInverseCLM_mem_domain (a b : ℝ) (hb : b ≠ 0) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    driftLogInverseCLM a b hb f ∈ (driftLogLaplacian a b).domain := by
  rw [mem_driftLogLaplacian_domain_iff_complex hb, mem_complexDriftLogLaplacian_domain_iff]
  refine (Lp.memLp (Lp.bochnerPlancherelEquivReal ℂ (Lp.ofRealL2CLM volume f))).ae_eq ?_
  filter_upwards [bochnerPlancherelEquivReal_driftLogInverseCLM_ae a b hb f,
    ae_driftLogLowerBound_le a b] with p hp hlb
  rw [hp, mul_div_cancel₀ _ (norm_pos_iff.mp ((driftLogLowerBound_pos hb).trans_le hlb))]

/-- Right-inverse identity $L_{a,b}(L_{a,b}^{-1} f) = f$ for every
$f \in L^2(\mathbb{R}, \mathbb{R})$. -/
theorem driftLogLaplacian_driftLogInverseCLM (a b : ℝ) (hb : b ≠ 0)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    driftLogLaplacian a b ⟨driftLogInverseCLM a b hb f, driftLogInverseCLM_mem_domain a b hb f⟩ =
      f := by
  refine Lp.ofRealL2CLM_injective ((Lp.bochnerPlancherelEquivReal ℂ).injective (Lp.ext ?_))
  filter_upwards [bochnerPlancherelEquivReal_driftLogLaplacian_ae hb
      ⟨driftLogInverseCLM a b hb f, driftLogInverseCLM_mem_domain a b hb f⟩,
    bochnerPlancherelEquivReal_driftLogInverseCLM_ae a b hb f, ae_driftLogLowerBound_le a b]
    with p hL hi hlb
  rw [hL, hi, mul_div_cancel₀ _ (norm_pos_iff.mp ((driftLogLowerBound_pos hb).trans_le hlb))]

/-- Uniqueness / left-inverse formula: if $L_{a,b} u = f$, then $u = L_{a,b}^{-1} f$. -/
theorem eq_driftLogInverseCLM_of_driftLogLaplacian_eq {a b : ℝ} (hb : b ≠ 0)
    {u : (driftLogLaplacian a b).domain} {f : Lp ℝ 2 (volume : Measure ℝ)}
    (hu : driftLogLaplacian a b u = f) :
    (u : Lp ℝ 2 (volume : Measure ℝ)) = driftLogInverseCLM a b hb f := by
  let u₀ : (driftLogLaplacian a b).domain :=
    ⟨driftLogInverseCLM a b hb f, driftLogInverseCLM_mem_domain a b hb f⟩
  exact sub_eq_zero.mp <| congrArg Subtype.val <| eq_zero_of_driftLogLaplacian_eq_zero hb (u - u₀)
    (by rw [LinearPMap.map_sub, hu, driftLogLaplacian_driftLogInverseCLM a b hb f, sub_self])

/-- When $b \ne 0$, `driftLogLaplacian a b` maps $\mathcal{D}(L_{a,b})$ bijectively onto
$L^2(\mathbb{R}, \mathbb{R})$. -/
theorem bijective_driftLogLaplacian {a b : ℝ} (hb : b ≠ 0) :
    Function.Bijective (driftLogLaplacian a b).toFun :=
  ⟨fun _ _ huv ↦ Subtype.ext <| (eq_driftLogInverseCLM_of_driftLogLaplacian_eq hb huv).trans
      (eq_driftLogInverseCLM_of_driftLogLaplacian_eq hb rfl).symm,
    fun f ↦ ⟨⟨driftLogInverseCLM a b hb f, driftLogInverseCLM_mem_domain a b hb f⟩,
      driftLogLaplacian_driftLogInverseCLM a b hb f⟩⟩

/-- Pointwise almost-everywhere angular Fourier bound
$|\widehat{L_{a,b}^{-1} f}(p)| \le |\widehat{f}(p)| / C_{a,b}$ for $b \ne 0$. -/
theorem ae_norm_bochnerPlancherelEquivReal_driftLogInverseCLM_le (a b : ℝ) (hb : b ≠ 0)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ p ∂(volume : Measure ℝ),
      ‖(Lp.bochnerPlancherelEquivReal ℂ
          (Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb f)) : ℝ → ℂ) p‖ ≤
        ‖(Lp.bochnerPlancherelEquivReal ℂ (Lp.ofRealL2CLM volume f) : ℝ → ℂ) p‖ /
          driftLogLowerBound a b := by
  have hC : 0 < driftLogLowerBound a b := driftLogLowerBound_pos hb
  filter_upwards [bochnerPlancherelEquivReal_driftLogInverseCLM_ae a b hb f,
    ae_driftLogLowerBound_le a b] with p hp hlb
  rw [hp, norm_div, div_eq_inv_mul, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hC hlb) (norm_nonneg _)

/-- $L^2$ resolvent norm bound $\|L_{a,b}^{-1} f\|_{L^2} \le \|f\|_{L^2} / C_{a,b}$ for $b \ne 0$.
-/
theorem norm_driftLogInverseCLM_le (a b : ℝ) (hb : b ≠ 0) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖driftLogInverseCLM a b hb f‖ ≤ ‖f‖ / driftLogLowerBound a b := by
  have hC : 0 < driftLogLowerBound a b := driftLogLowerBound_pos hb
  set U := Lp.bochnerPlancherelEquivReal ℂ
  rw [div_eq_inv_mul, ← Lp.norm_ofRealL2CLM (driftLogInverseCLM a b hb f),
    ← U.norm_map (Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb f)),
    ← Lp.norm_ofRealL2CLM f, ← U.norm_map (Lp.ofRealL2CLM volume f)]
  refine norm_l2_le_of_ae_norm_le (inv_nonneg.mpr hC.le) ?_
  filter_upwards [ae_norm_bochnerPlancherelEquivReal_driftLogInverseCLM_le a b hb f] with p hp
  rwa [div_eq_inv_mul] at hp

/-- Pointwise almost-everywhere angular Fourier bound for $L_{a,b}^{-1}(\mathcal{K} * G)$:
$|\widehat{L_{a,b}^{-1}(\mathcal{K} * G)}(p)| \le (\|\mathcal{K}\|_{L^1} / C_{a,b})
|\widehat{G}(p)|$ for $b \ne 0$. -/
theorem ae_norm_bochnerPlancherelEquivReal_driftLogInverseCLM_convolutionLp_le {a b : ℝ}
    (hb : b ≠ 0) (K : Lp ℝ 1 (volume : Measure ℝ)) (G : Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ p ∂(volume : Measure ℝ),
      ‖(Lp.bochnerPlancherelEquivReal ℂ (Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb
          (TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume G))) :
          ℝ → ℂ) p‖ ≤
        (‖K‖ / driftLogLowerBound a b) *
          ‖(Lp.bochnerPlancherelEquivReal ℂ (Lp.ofRealL2CLM volume G) : ℝ → ℂ) p‖ := by
  have hC : 0 < driftLogLowerBound a b := driftLogLowerBound_pos hb
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity [Real.pi_pos]
  set U := Lp.bochnerPlancherelEquivReal ℂ
  set conv := TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume G
  filter_upwards [bochnerPlancherelEquivReal_driftLogInverseCLM_ae a b hb conv,
    bochnerPlancherelEquivReal_convolutionLp_real K G, ae_driftLogLowerBound_le a b]
    with p hinv hconv hlb
  rw [hinv, hconv, norm_div, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hnum_le : Real.sqrt (2 * Real.pi) *
      ‖bochnerFourier (fun x ↦ ((K : ℝ → ℝ) x : ℂ)) p‖ ≤ ‖K‖ :=
    (mul_le_mul_of_nonneg_left (norm_bochnerFourier_ofReal_l1_le K p)
      (Real.sqrt_nonneg _)).trans_eq (mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hpos).ne' ‖K‖)
  calc Real.sqrt (2 * Real.pi) * ‖bochnerFourier (fun x ↦ ((K : ℝ → ℝ) x : ℂ)) p‖ *
        ‖(U (Lp.ofRealL2CLM volume G) : ℝ → ℂ) p‖ / ‖driftLogSymbol a b p‖
      ≤ ‖K‖ * ‖(U (Lp.ofRealL2CLM volume G) : ℝ → ℂ) p‖ /
          driftLogLowerBound a b :=
        div_le_div₀ (mul_nonneg (norm_nonneg K) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hnum_le (norm_nonneg _)) hC hlb
    _ = (‖K‖ / driftLogLowerBound a b) *
          ‖(U (Lp.ofRealL2CLM volume G) : ℝ → ℂ) p‖ := by rw [mul_div_right_comm]

/-- Convolution resolvent estimate: for $b \ne 0$, $K \in L^1(\mathbb{R}, \mathbb{R})$, and
$G \in L^2(\mathbb{R}, \mathbb{R})$,
$\|L_{a,b}^{-1}(K * G)\|_{L^2} \le (\|K\|_{L^1} / C_{a,b}) \|G\|_{L^2}$. -/
theorem norm_driftLogInverseCLM_convolutionLp_le {a b : ℝ} (hb : b ≠ 0)
    (K : Lp ℝ 1 (volume : Measure ℝ)) (G : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖driftLogInverseCLM a b hb
        (TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume G)‖ ≤
      (‖K‖ / driftLogLowerBound a b) * ‖G‖ := by
  have hC : 0 < driftLogLowerBound a b := driftLogLowerBound_pos hb
  set U := Lp.bochnerPlancherelEquivReal ℂ
  set conv := TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume G
  rw [← Lp.norm_ofRealL2CLM (driftLogInverseCLM a b hb conv),
    ← U.norm_map (Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb conv)),
    ← Lp.norm_ofRealL2CLM G, ← U.norm_map (Lp.ofRealL2CLM volume G)]
  exact norm_l2_le_of_ae_norm_le (div_nonneg (norm_nonneg K) hC.le)
    (ae_norm_bochnerPlancherelEquivReal_driftLogInverseCLM_convolutionLp_le hb K G)

/-! ### 3. Unique Nontrivial $L^2(\mathbb{R})$ Solvability of $L_{a,b} u = f$ -/

/-- Unique $L^2(\mathbb{R}, \mathbb{R})$ solution $u_0 := L_{a,b}^{-1} f$ of the linear
drift-logarithmic problem $L_{a,b} u = f$ for $b \ne 0$. -/
def driftLogLinearSolution (a b : ℝ) (hb : b ≠ 0)
    (f : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
  driftLogInverseCLM a b hb f

/-- Definitional unfolding of `driftLogLinearSolution`. -/
theorem driftLogLinearSolution_def (a b : ℝ) (hb : b ≠ 0) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    driftLogLinearSolution a b hb f = driftLogInverseCLM a b hb f := by rfl

/-- `driftLogLinearSolution a b hb f` belongs to $\mathcal{D}(L_{a,b})$. -/
theorem driftLogLinearSolution_mem_domain (a b : ℝ) (hb : b ≠ 0)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    driftLogLinearSolution a b hb f ∈ (driftLogLaplacian a b).domain :=
  driftLogInverseCLM_mem_domain a b hb f

/-- `driftLogLinearSolution a b hb f` satisfies $L_{a,b} u_0 = f$. -/
@[simp]
theorem driftLogLaplacian_driftLogLinearSolution (a b : ℝ) (hb : b ≠ 0)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    driftLogLaplacian a b
        ⟨driftLogLinearSolution a b hb f, driftLogLinearSolution_mem_domain a b hb f⟩ = f :=
  driftLogLaplacian_driftLogInverseCLM a b hb f

/-- Unique solvability of $L_{a,b} u = f$ in $\mathcal{D}(L_{a,b}) \subseteq L^2(\mathbb{R})$
for any $b \ne 0$ and any $f \in L^2(\mathbb{R}, \mathbb{R})$. -/
theorem existsUnique_driftLogLaplacian_eq {a b : ℝ} (hb : b ≠ 0)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∃! u : (driftLogLaplacian a b).domain, driftLogLaplacian a b u = f :=
  ⟨⟨driftLogLinearSolution a b hb f, driftLogLinearSolution_mem_domain a b hb f⟩,
    driftLogLaplacian_driftLogLinearSolution a b hb f,
    fun _ hu ↦ Subtype.ext ((eq_driftLogInverseCLM_of_driftLogLaplacian_eq hb hu).trans
      (driftLogLinearSolution_def a b hb f).symm)⟩

/-- Nontriviality of the linear solution: when $b \ne 0$ and $f \ne 0$ in
$L^2(\mathbb{R}, \mathbb{R})$, the unique solution $u_0 = L_{a,b}^{-1} f$ satisfies $u_0 \ne 0$. -/
theorem driftLogLinearSolution_ne_zero {a b : ℝ} (hb : b ≠ 0)
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : f ≠ 0) :
    driftLogLinearSolution a b hb f ≠ 0 := fun h0 ↦ by
  have hL := driftLogLaplacian_driftLogLinearSolution a b hb f
  rw [show (⟨driftLogLinearSolution a b hb f, driftLogLinearSolution_mem_domain a b hb f⟩ :
      (driftLogLaplacian a b).domain) = 0 from Subtype.ext h0, LinearPMap.map_zero] at hL
  exact hf hL.symm

/-- Unique nontrivial solvability of $L_{a,b} u = f$: for $b \ne 0$ and nontrivial
$f \in L^2(\mathbb{R}, \mathbb{R})$ ($f \ne 0$), there exists a unique $u \in \mathcal{D}(L_{a,b})$
such that $L_{a,b} u = f$ and $u \ne 0$. -/
theorem existsUnique_ne_zero_driftLogLaplacian_eq {a b : ℝ} (hb : b ≠ 0)
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : f ≠ 0) :
    ∃! u : (driftLogLaplacian a b).domain,
      driftLogLaplacian a b u = f ∧ (u : Lp ℝ 2 (volume : Measure ℝ)) ≠ 0 :=
  ⟨⟨driftLogLinearSolution a b hb f, driftLogLinearSolution_mem_domain a b hb f⟩,
    ⟨driftLogLaplacian_driftLogLinearSolution a b hb f, driftLogLinearSolution_ne_zero hb hf⟩,
    fun _ hu ↦ Subtype.ext ((eq_driftLogInverseCLM_of_driftLogLaplacian_eq hb hu.1).trans
      (driftLogLinearSolution_def a b hb f).symm)⟩

end Papers.arxiv_2404_09019

end
