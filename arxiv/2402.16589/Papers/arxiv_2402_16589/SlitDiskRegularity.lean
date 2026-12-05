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

public import Papers.arxiv_2402_16589.EigenfunctionRegularity
import PaperLib.Analysis.Sobolev.GagliardoVec
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Sharpness of Sector Eigenmode Regularity, Remark 2, and the Slit Unit Disk

Sharpness half and equivalence of Lemma 2, Remark 2(1)–(5) (Section 2.3), and the slit unit disk
$\omega = 2\pi$ Type (A) / Type (B) classification plus the fractional Sobolev–Slobodeckij
counterexample across the crack (Section 2.4) of T. Apel and P. Zilk (`arXiv:2402.16589`).

## Main declarations
* `Papers.«arxiv-2402.16589».not_memHs_sectorEigenfunction_of_ge`,
  `forall_memHs_sectorEigenfunction_iff`: Lemma 2 sharpness and equivalence.
* `Papers.«arxiv-2402.16589».memHs_one_sectorEigenfunction`,
  `sectorOrder_one_le_of_pos`, `not_memHs_two_sectorEigenfunction_one`,
  `memHs_two_sectorEigenfunction_of_ne_one`, `memHs_two_sectorEigenfunction_iff_ne_one`:
  Remark 2(1)–(5).
* `Papers.«arxiv-2402.16589».not_memHs_slitDisk_eigenmode_of_mem_Ico`,
  `memHs_sectorEigenfunction_two_pi_even`,
  `not_memHs_sectorEigenfunction_two_pi_odd_of_ge`: Sec. 2.4.

## Source correspondence
`2024_ApelZilk_CAMWA_preprint.tex`: Section 2.3 Lemma 2
(`\label{lemma: smooth eigenfunctions}`, lines 435–481), Remark 2 (lines 485–494), and
Section 2.4 (`\label{subsection: regularity of eigenfunctions for omega = 2pi}`, lines 496–584).

## Formalization notes
At $\omega = 2\pi$, `not_memHs_slitDisk_eigenmode_of_mem_Ico` proves $u_{1/2, 1} \notin
H^s(\Omega)$ for all $s \in [1/2, 1)$, refuting unrestricted $s < \nu_k + 1$ at $\omega = 2\pi$
when $s - \lfloor s \rfloor \in [1/2, 1)$ due to difference quotients crossing the crack.
-/

public section
noncomputable section
open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_16589
section LowerBoundHelpers
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private lemma finrank_e2 : (Module.finrank ℝ E2 : ℝ) = 2 := by
  rw [finrank_euclideanSpace_fin]; norm_num
private lemma polarPoint_mem_sectorDomain_of_lt {ω r φ : ℝ} (hω : ω ≤ 2 * Real.pi)
    (hr : r ∈ Ioo (0 : ℝ) 1) (hφ : φ ∈ Ioo 0 ω) : polarPoint r φ ∈ sectorDomain ω := by
  have hφ2π : φ ∈ Ioo 0 (2 * Real.pi) := ⟨hφ.1, hφ.2.trans_le hω⟩
  rw [mem_sectorDomain_iff, norm_polarPoint_of_nonneg hr.1.le, sectorAngle_polarPoint hr.1 hφ2π]
  exact ⟨polarPoint_mem_sectorSlitPlane hr.1 hφ2π, hr.2, hφ.2⟩
private lemma norm_polarPoint_sub_pos {r₁ r₂ φ₁ φ₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    0 < ‖polarPoint r₁ φ₁ - polarPoint r₂ φ₂‖ := by
  have htr := norm_sub_norm_le (polarPoint r₂ φ₂) (polarPoint r₁ φ₁)
  simp only [norm_sub_rev, norm_polarPoint_of_nonneg hr₁,
    norm_polarPoint_of_nonneg (hr₁.trans h.le)] at htr; linarith
private lemma norm_polarPoint_sub_le {r₁ r₂ φ₁ φ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    ‖polarPoint r₁ φ₁ - polarPoint r₂ φ₂‖ ≤ r₁ + r₂ :=
  (norm_sub_le _ _).trans <| by rw [norm_polarPoint_of_nonneg hr₁, norm_polarPoint_of_nonneg hr₂]
private lemma ofReal_sq_div_rpow_le {W : Type*} [SeminormedAddCommGroup W] {w : W} {z : E2}
    {a b p : ℝ} (ha : 0 ≤ a) (haw : a ≤ ‖w‖) (hz0 : 0 < ‖z‖) (hzb : ‖z‖ ≤ b) (hp : 0 ≤ p) :
    ENNReal.ofReal (a ^ 2 / b ^ p) ≤ ‖w‖ₑ ^ (2 : ℝ) / ‖z‖ₑ ^ p := by
  rw [← ofReal_norm w, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg w) zero_le_two, Real.rpow_two,
    ← ofReal_norm z, ENNReal.ofReal_rpow_of_pos hz0, ← ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.ofReal_le_ofReal (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ ha haw 2)
    (Real.rpow_pos_of_pos hz0 p) (Real.rpow_le_rpow hz0.le hzb hp))
private lemma ofReal_mul_le_mul_mul {a b c d e : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a * b ≤ c * d * e) : ENNReal.ofReal a * ENNReal.ofReal b ≤
      ENNReal.ofReal c * ENNReal.ofReal d * ENNReal.ofReal e := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (mul_nonneg hc hd)]
  exact ENNReal.ofReal_le_ofReal h
private lemma ofReal_mul_le_setLIntegral_Ioo {a b c : ℝ} (hca : c ≤ a) (hc0 : 0 ≤ c) :
    ENNReal.ofReal (c * (b - a)) ≤ ∫⁻ r in Ioo a b, ENNReal.ofReal r ∂volume :=
  (by rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul hc0] :
      ENNReal.ofReal (c * (b - a)) ≤ ∫⁻ _ in Ioo a b, ENNReal.ofReal c ∂volume).trans
    (setLIntegral_mono' measurableSet_Ioo fun _ hr ↦ ENNReal.ofReal_le_ofReal (hca.trans hr.1.le))
private lemma setLIntegral_Ioo_rpow_eq_top {r₀ γ : ℝ} (hr₀ : 0 < r₀) (hγ : γ ≤ -1) :
    ∫⁻ r in Ioo (0 : ℝ) r₀, ENNReal.ofReal (r ^ γ) ∂volume = ⊤ := by
  by_contra hne
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ γ) (Ioo 0 r₀) volume :=
    ⟨(continuousOn_id.rpow_const fun _ (hr : _ ∈ Ioo 0 r₀) ↦ Or.inl hr.1.ne').aestronglyMeasurable
      measurableSet_Ioo, hasFiniteIntegral_iff_eNorm.mpr <| (setLIntegral_congr_fun
      measurableSet_Ioo fun _ hr ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg hr.1.le _)).trans_lt
      (lt_top_iff_ne_top.mpr hne)⟩
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff hr₀).mp hint]
private lemma abs_ge_of_dist_lt {F : ℝ → ℝ} {δ r ε : ℝ}
    (hF : ∀ ⦃x⦄, dist x 0 < δ → dist (F x) (F 0) < ε) (hr : 0 < r) (hrδ : r < δ) :
    |F 0| - ε ≤ |F r| := by
  have h1 := hF (by rwa [Real.dist_eq, sub_zero, abs_of_pos hr])
  rw [Real.dist_eq] at h1; linarith [abs_sub_abs_le_abs_sub (F 0) (F r), abs_sub_comm (F r) (F 0)]
private lemma polar_rpow_lintegral_eq_top {r₀ c β η : ℝ} (hr₀ : 0 < r₀) (hc : 0 < c)
    (hβ : β ≤ -2) (hη : 0 < η) :
    (∫⁻ r in Ioo (0 : ℝ) r₀, ENNReal.ofReal r *
        (ENNReal.ofReal c * ENNReal.ofReal (r ^ β)) ∂volume) * ENNReal.ofReal (η - 0) = ⊤ := by
  have hcongr : ∫⁻ r in Ioo (0 : ℝ) r₀,
      ENNReal.ofReal r * (ENNReal.ofReal c * ENNReal.ofReal (r ^ β)) ∂volume =
      ENNReal.ofReal c * ∫⁻ r in Ioo (0 : ℝ) r₀, ENNReal.ofReal (r ^ (1 + β)) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal r), mul_assoc, ← ENNReal.ofReal_mul hr.1.le,
      show r * r ^ β = r ^ (1 : ℝ) * r ^ β by rw [Real.rpow_one], ← Real.rpow_add hr.1]
  rw [hcongr, setLIntegral_Ioo_rpow_eq_top hr₀ (by linarith), sub_zero,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne',
    ENNReal.top_mul (ENNReal.ofReal_pos.mpr hη).ne']
private lemma le_setLIntegral_polarBox (r₁ r₂ φ₁ φ₂ : ℝ) (hr₁ : 0 ≤ r₁) (hφ₁ : 0 ≤ φ₁)
    (hφ₂ : φ₂ ≤ 2 * Real.pi) {D : Set E2} (hDm : MeasurableSet D)
    (hsub : ∀ r ∈ Ioo r₁ r₂, ∀ φ ∈ Ioo φ₁ φ₂, polarPoint r φ ∈ D) (f : E2 → ℝ≥0∞)
    {g₁ g₂ : ℝ → ℝ≥0∞} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hfg : ∀ r ∈ Ioo r₁ r₂, ∀ φ ∈ Ioo φ₁ φ₂, g₁ r * g₂ φ ≤ f (polarPoint r φ)) :
    (∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal r * g₁ r ∂volume) * (∫⁻ φ in Ioo φ₁ φ₂, g₂ φ ∂volume) ≤
      ∫⁻ x in D, f x ∂volume := by
  let negToComplex : E2 ≃ₗᵢ[ℝ] ℂ := toComplexEquiv.trans (LinearIsometryEquiv.neg ℝ)
  let B : Set (ℝ × ℝ) := Ioo r₁ r₂ ×ˢ Ioo (φ₁ - Real.pi) (φ₂ - Real.pi)
  have hpolar_eq (r θ : ℝ) :
      negToComplex.symm (Complex.polarCoord.symm (r, θ)) = polarPoint r (θ + Real.pi) := by
    apply negToComplex.injective
    rw [negToComplex.apply_symm_apply, LinearIsometryEquiv.trans_apply,
      show (LinearIsometryEquiv.neg ℝ) (toComplexEquiv (polarPoint r (θ + Real.pi))) =
        -toComplexEquiv (polarPoint r (θ + Real.pi)) from rfl, toComplexEquiv_polarPoint,
      Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_add_pi, Real.sin_add_pi]; push_cast; ring
  have hshift : ∫⁻ θ in Ioo (φ₁ - Real.pi) (φ₂ - Real.pi), g₂ (θ + Real.pi) ∂volume =
      ∫⁻ φ in Ioo φ₁ φ₂, g₂ φ ∂volume := by
    rw [show Ioo (φ₁ - Real.pi) (φ₂ - Real.pi) = (· + Real.pi) ⁻¹' Ioo φ₁ φ₂ by
        ext θ; simp [sub_lt_iff_lt_add, lt_sub_iff_add_lt]]
    exact (measurePreserving_add_right volume Real.pi).setLIntegral_comp_preimage_emb
      (Homeomorph.addRight Real.pi).measurableEmbedding g₂ (Ioo φ₁ φ₂)
  let Fℂ : ℂ → ℝ≥0∞ := fun z ↦ D.indicator f (negToComplex.symm z)
  calc (∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal r * g₁ r ∂volume) * (∫⁻ φ in Ioo φ₁ φ₂, g₂ φ ∂volume)
      = ∫⁻ p in B, (ENNReal.ofReal p.1 * g₁ p.1) * g₂ (p.2 + Real.pi) ∂volume := by
        rw [← hshift, Measure.volume_eq_prod, ← Measure.prod_restrict, ← lintegral_prod_mul
          (f := fun r ↦ ENNReal.ofReal r * g₁ r) (g := fun θ ↦ g₂ (θ + Real.pi))
          (measurable_id.ennreal_ofReal.mul hg₁).aemeasurable
          (hg₂.comp (measurable_id.add_const _)).aemeasurable]
    _ ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • Fℂ (Complex.polarCoord.symm p) ∂volume := by
        refine (setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨r, θ⟩ ⟨hr, hθ⟩ ↦
          ?_).trans (lintegral_mono_set fun ⟨_, _⟩ ⟨hr, hθ⟩ ↦
            ⟨hr₁.trans_lt hr.1, by linarith [hθ.1], by linarith [hθ.2]⟩)
        have hφ : θ + Real.pi ∈ Ioo φ₁ φ₂ := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        dsimp only [Fℂ]; rw [smul_eq_mul, mul_assoc, hpolar_eq, indicator_of_mem (hsub r hr _ hφ)]
        exact mul_le_mul_of_nonneg_left (hfg r hr _ hφ) zero_le
    _ = ∫⁻ z : ℂ, Fℂ z ∂volume := Complex.lintegral_comp_polarCoord_symm Fℂ
    _ = ∫⁻ x in D, f x ∂volume := by
        rw [← lintegral_indicator hDm]; exact negToComplex.symm.measurePreserving.lintegral_comp_emb
          negToComplex.symm.toHomeomorph.measurableEmbedding (D.indicator f)
private lemma le_setLIntegral_polarBox_const (r₁ r₂ φ₁ φ₂ : ℝ) (hr₁ : 0 ≤ r₁) (hφ₁ : 0 ≤ φ₁)
    (hφ₂ : φ₂ ≤ 2 * Real.pi) {D : Set E2} (hDm : MeasurableSet D)
    (hsub : ∀ r ∈ Ioo r₁ r₂, ∀ φ ∈ Ioo φ₁ φ₂, polarPoint r φ ∈ D) (f : E2 → ℝ≥0∞)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hfg : ∀ r ∈ Ioo r₁ r₂, ∀ φ ∈ Ioo φ₁ φ₂, g r ≤ f (polarPoint r φ)) :
    (∫⁻ r in Ioo r₁ r₂, ENNReal.ofReal r * g r ∂volume) * ENNReal.ofReal (φ₂ - φ₁) ≤
      ∫⁻ x in D, f x ∂volume := by
  simpa [setLIntegral_const, Real.volume_Ioo] using le_setLIntegral_polarBox r₁ r₂ φ₁ φ₂ hr₁
    hφ₁ hφ₂ hDm hsub f (g₁ := g) (g₂ := fun _ ↦ 1) hg measurable_const
    (fun r hr φ hφ ↦ by rw [mul_one]; exact hfg r hr φ hφ)
private lemma iteratedDeriv_mul_const_real (f : ℝ → ℝ) (c : ℝ) :
    ∀ (l : ℕ) (r : ℝ), iteratedDeriv l (fun t ↦ f t * c) r = iteratedDeriv l f r * c
  | 0, _ => by simp
  | l + 1, r => by
    rw [iteratedDeriv_succ, funext (iteratedDeriv_mul_const_real f c l), deriv_mul_const_field,
      ← iteratedDeriv_succ]
private lemma exists_polar_iteratedFDeriv_sectorEigenfunction {ω : ℝ} (hω : 0 < ω) {k m : ℕ}
    (hm : 1 ≤ m) (hnot : ¬ ∃ n : ℕ, sectorOrder ω k = (n : ℝ)) (l : ℕ) :
    ∃ F : ℝ → ℝ, Continuous F ∧ F 0 ≠ 0 ∧ ∀ r > 0, ∀ φ ∈ Ioo 0 (2 * Real.pi),
      (iteratedFDeriv ℝ l (sectorEigenfunction ω k m) (polarPoint r φ))
          (fun _ : Fin l ↦ polarPoint 1 φ) =
        r ^ (sectorOrder ω k - (l : ℝ)) * F r * Real.cos (sectorOrder ω k * φ) := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hnot ⟨0, by subst hk0; simp⟩
  let ν := sectorOrder ω k; let μ := sectorEigenfreq ω k m
  have hν_pos : 0 < ν := sectorOrder_pos hω hk
  have hμ_pos : 0 < μ := sectorEigenfreq_pos hω.le k hm
  have hrad : ∀ j : ℕ, ∃ F : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n F) ∧ F 0 ≠ 0 ∧
      ∀ r > 0, iteratedDeriv j (radialEigenmode ω k m) r = r ^ (ν - (j : ℝ)) * F r := by
    intro j; induction j with
    | zero =>
        let F₀ : ℝ → ℝ := fun t ↦ (μ / 2) ^ ν * Real.besselJOrderReduced ν ((μ * t) ^ 2)
        refine ⟨F₀, fun _ ↦
          contDiff_const.mul (((Real.contDiff_besselJOrderReduced ν).comp ((contDiff_const.mul
            contDiff_id).pow 2)).of_le (WithTop.coe_le_coe.mpr le_top)), ?_, fun r hr ↦ ?_⟩
        · dsimp only [F₀]; rw [mul_zero, zero_pow two_ne_zero, Real.besselJOrderReduced_zero]
          exact mul_ne_zero (Real.rpow_pos_of_pos (half_pos hμ_pos) ν).ne'
            (inv_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne')
        · simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, radialEigenmode_apply,
            Real.besselJ_eq_rpow_mul_besselJOrderReduced, F₀]
          rw [show μ * r / 2 = (μ / 2) * r by ring, Real.mul_rpow (half_pos hμ_pos).le hr.le]; ring
    | succ j ih =>
        obtain ⟨F, hF, hF0, hFeq⟩ := ih
        let F' : ℝ → ℝ := fun t ↦ (ν - (j : ℝ)) * F t + t * deriv F t
        refine ⟨F', fun n ↦ (contDiff_const.mul (hF n)).add
            (contDiff_id.mul (contDiff_succ_iff_deriv.mp (hF (n + 1))).2.2), ?_, fun r hr ↦ ?_⟩
        · dsimp only [F']; rw [zero_mul, add_zero]
          exact mul_ne_zero (sub_ne_zero.mpr fun h ↦ hnot ⟨j, h⟩) hF0
        · have hev : iteratedDeriv j (radialEigenmode ω k m) =ᶠ[𝓝 r] fun s ↦ s ^ (ν - j) * F s :=
            Filter.eventually_of_mem (Ioi_mem_nhds hr) fun s hs ↦ hFeq s hs
          have hd : HasDerivAt (fun s : ℝ ↦ s ^ (ν - (j : ℝ)) * F s)
              ((ν - (j : ℝ)) * r ^ (ν - (j : ℝ) - 1) * F r + r ^ (ν - (j : ℝ)) * deriv F r) r :=
            (Real.hasDerivAt_rpow_const (p := ν - (j : ℝ)) (Or.inl hr.ne')).mul
              ((hF 1).differentiable one_ne_zero r).hasDerivAt
          rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv]
          have hr1 : r ^ (ν - ((j + 1 : ℕ) : ℝ)) * r = r ^ (ν - (j : ℝ)) := by
            rw [← Real.rpow_add_one hr.ne']; congr 1; push_cast; ring
          dsimp only [F']; rw [show ν - (j : ℝ) - 1 = ν - ((j + 1 : ℕ) : ℝ) by push_cast; ring]
          linear_combination -deriv F r * hr1
  obtain ⟨F, hF, hF0, hFeq⟩ := hrad l; refine ⟨F, (hF 0).continuous, hF0, fun r hr φ hφ ↦ ?_⟩
  let g : ℝ →L[ℝ] E2 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (polarPoint 1 φ)
  have hg_apply (t : ℝ) : g t = polarPoint t φ := by ext i; fin_cases i <;> simp [g, polarPoint_def]
  have hmem : g r ∈ sectorSlitPlane := hg_apply r ▸ polarPoint_mem_sectorSlitPlane hr hφ
  have hopen_pre : IsOpen (g ⁻¹' sectorSlitPlane) := isOpen_sectorSlitPlane.preimage g.continuous
  have hcomp : iteratedDeriv l (sectorEigenfunction ω k m ∘ g) r =
      (iteratedFDeriv ℝ l (sectorEigenfunction ω k m) (polarPoint r φ))
        (fun _ ↦ polarPoint 1 φ) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, ← iteratedFDerivWithin_of_isOpen l hopen_pre hmem,
      g.iteratedFDerivWithin_comp_right (contDiffOn_sectorEigenfunction_sectorSlitPlane hω.le k m)
        isOpen_sectorSlitPlane.uniqueDiffOn hopen_pre.uniqueDiffOn hmem
        (WithTop.coe_le_coe.mpr le_top),
      iteratedFDerivWithin_of_isOpen l isOpen_sectorSlitPlane hmem, hg_apply r]
    simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, hg_apply 1]
  have hev : (sectorEigenfunction ω k m ∘ g) =ᶠ[𝓝 r]
      fun t ↦ radialEigenmode ω k m t * angularEigenmode ω k φ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht ↦ by
      rw [Function.comp_apply, hg_apply, sectorEigenfunction_polarPoint ht hφ,
        sectorEigenfunctionPolar_apply]
  rw [← hcomp, (hev.iteratedDeriv l).eq_of_nhds, iteratedDeriv_mul_const_real, hFeq r hr,
    angularEigenmode_apply]
private lemma abs_sub_le_of_deriv {f : ℝ → ℝ} (hd : ∀ x, DifferentiableAt ℝ f x)
    (hb : ∀ x, |deriv f x| ≤ 1) (x y : ℝ) : |f x - f y| ≤ |x - y| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hd z)
    (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hb z) (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using h
private lemma one_sub_abs_le_cos (t : ℝ) : 1 - |t| ≤ Real.cos t := by
  have h := abs_sub_le_of_deriv (fun _ ↦ Real.differentiableAt_cos)
    (fun x ↦ by rw [Real.deriv_cos, abs_neg]; exact Real.abs_sin_le_one x) t 0
  rw [Real.cos_zero, sub_zero] at h; linarith [(abs_le.mp h).1]
private lemma norm_polarPoint_unit_sub_le (φ₁ φ₂ : ℝ) :
    ‖polarPoint 1 φ₁ - polarPoint 1 φ₂‖ ≤ 2 * |φ₁ - φ₂| := by
  have hc := abs_sub_le_of_deriv (fun _ ↦ Real.differentiableAt_cos)
    (fun x ↦ by rw [Real.deriv_cos, abs_neg]; exact Real.abs_sin_le_one x) φ₁ φ₂
  have hs := abs_sub_le_of_deriv (fun _ ↦ Real.differentiableAt_sin)
    (fun x ↦ by rw [Real.deriv_sin]; exact Real.abs_cos_le_one x) φ₁ φ₂
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, polarPoint_apply_zero, polarPoint_apply_one, one_mul, Real.norm_eq_abs]
  linarith [(sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hc,
    (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hs, sq_nonneg |φ₁ - φ₂|]
private lemma polar_rpow_neg_two_shell_lb {W : Type*} [NormedAddCommGroup W] {M₁ M₂ : W}
    {r₁ φ₁ r₂ φ₂ θ c₂ : ℝ} (hr₁ : 0 < r₁) (hr₂_lo : (3 / 2) * r₁ < r₂) (hr₂_hi : r₂ < 2 * r₁)
    (hc₂ : 0 < c₂) (hdiff : c₂ * r₁ ^ (θ - 1) ≤ ‖M₁ - M₂‖) (hθ : 0 < 2 + 2 * θ) :
    ENNReal.ofReal (c₂ ^ 2 / 3 ^ (2 + 2 * θ) * r₁ ^ (-4 : ℝ)) ≤
      ‖M₁ - M₂‖ₑ ^ (2 : ℝ) / ‖polarPoint r₁ φ₁ - polarPoint r₂ φ₂‖ₑ ^ (2 + 2 * θ) := by
  have hxy_ub : ‖polarPoint r₁ φ₁ - polarPoint r₂ φ₂‖ ≤ 3 * r₁ :=
    (norm_polarPoint_sub_le hr₁.le (by linarith)).trans (by linarith)
  refine (ofReal_sq_div_rpow_le (by positivity) hdiff
    (norm_polarPoint_sub_pos hr₁.le (by linarith)) hxy_ub hθ.le).trans_eq'
    (congrArg ENNReal.ofReal ?_)
  rw [mul_pow, ← Real.rpow_natCast (r₁ ^ (θ - 1)) 2, ← Real.rpow_mul hr₁.le,
    Real.mul_rpow (by norm_num) hr₁.le, mul_div_mul_comm, ← Real.rpow_sub hr₁]
  congr 2; push_cast; ring
private lemma gagliardo_sector_polar_top {ω θ : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) {k m N : ℕ}
    (hm : 1 ≤ m) (hnot : ¬ ∃ n : ℕ, sectorOrder ω k = (n : ℝ)) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hθ_eq : θ = sectorOrder ω k - (N : ℝ)) :
    MeasureTheory.gagliardoVecEnergy 2 θ (sectorDomain ω : Set E2)
        (iteratedFDeriv ℝ (N + 1) (sectorEigenfunction ω k m)) = ⊤ := by
  let ν := sectorOrder ω k; let u := sectorEigenfunction ω k m; let Ω := sectorDomain ω
  have hν_pos : 0 < ν :=
    sectorOrder_pos hω.1 (Nat.pos_of_ne_zero fun h ↦ hnot ⟨0, by subst h; simp⟩)
  obtain ⟨F, hF_cont, hF0, hF_eq⟩ :=
    exists_polar_iteratedFDeriv_sectorEigenfunction hω.1 hm hnot (N + 1)
  obtain ⟨Cop, hCop_pos, hCop_bd⟩ :=
    exists_norm_iteratedFDeriv_sectorEigenfunction_sectorDomain_le hω.1.le k m (N + 1)
  let κ : ℝ := 1 - (3 / 2 : ℝ) ^ (θ - 1)
  have hκ_pos : 0 < κ := sub_pos.mpr
    ((Real.rpow_lt_rpow_of_neg zero_lt_one (by norm_num) (by linarith)).trans_eq (Real.one_rpow _))
  have hκ_lt1 : κ < 1 := by
    dsimp [κ]; linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2) (θ - 1)]
  obtain ⟨δr, hδr_pos, hF_near⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := 0))
    (κ / 8 * |F 0|) (mul_pos (div_pos hκ_pos (by norm_num)) (abs_pos.mpr hF0))
  let r₀ : ℝ := min (δr / 3) (1 / 3); have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by norm_num)
  let δφ : ℝ := κ * |F 0| / (32 * Cop * ((N + 1 : ℕ) : ℝ))
  let η : ℝ := min (min (ω / 2) (κ / (4 * ν))) δφ
  have hη_pos : 0 < η := lt_min (lt_min (half_pos hω.1) (div_pos hκ_pos (by linarith)))
    (by dsimp [δφ]; have := abs_pos.mpr hF0; positivity)
  have hη_ω : 2 * η ≤ ω := by
    linarith [min_le_left (min (ω / 2) (κ / (4 * ν))) δφ, min_le_left (ω / 2) (κ / (4 * ν))]
  let c₂ : ℝ := κ * |F 0| / 8
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; have := abs_pos.mpr hF0; positivity
  have hsub2 (r : ℝ) (hrle : r ≤ 2 * r₀) (hr0 : 0 < r) (φ : ℝ) (hφ : φ ∈ Ioo 0 (2 * η)) :
      polarPoint r φ ∈ (Ω : Set E2) := polarPoint_mem_sectorDomain_of_lt hω.2
    ⟨hr0, by linarith [min_le_right (δr / 3) (1 / 3)]⟩ ⟨hφ.1, hφ.2.trans_le hη_ω⟩
  have hshell_lb (r₁ φ₁ r₂ φ₂ : ℝ) (hr₁ : r₁ ∈ Ioo 0 r₀) (hφ₁ : φ₁ ∈ Ioo 0 η)
      (hr₂ : r₂ ∈ Ioo ((3 / 2) * r₁) (2 * r₁)) (hφ₂ : φ₂ ∈ Ioo 0 (2 * η)) :
      ENNReal.ofReal (c₂ ^ 2 / 3 ^ (2 + 2 * θ) * r₁ ^ (-4 : ℝ)) ≤
        ‖iteratedFDeriv ℝ (N + 1) u (polarPoint r₁ φ₁) -
          iteratedFDeriv ℝ (N + 1) u (polarPoint r₂ φ₂)‖ₑ ^ (2 : ℝ) /
          ‖polarPoint r₁ φ₁ - polarPoint r₂ φ₂‖ₑ ^ ((Module.finrank ℝ E2 : ℝ) + 2 * θ) := by
    rw [finrank_e2]
    have hr₁_pos : 0 < r₁ := hr₁.1; have hr₂_pos : 0 < r₂ := by linarith [hr₁.1, hr₂.1]
    have hexp1 : sectorOrder ω k - ((N + 1 : ℕ) : ℝ) = θ - 1 := by push_cast; linarith
    have hev₁ := hF_eq r₁ hr₁_pos φ₁ ⟨hφ₁.1, by linarith [hφ₁.2, hη_ω, hω.2]⟩; rw [hexp1] at hev₁
    have hev₂ := hF_eq r₂ hr₂_pos φ₂ ⟨hφ₂.1, by linarith [hφ₂.2, hη_ω, hω.2]⟩; rw [hexp1] at hev₂
    have hFr₁ : (1 - κ / 8) * |F 0| ≤ |F r₁| := (by ring : (1 - κ / 8) * |F 0| = _).trans_le <|
      abs_ge_of_dist_lt hF_near hr₁_pos (by linarith [hr₁.2, min_le_left (δr / 3) (1 / 3)])
    have hFr₂ : |F r₂| ≤ (1 + κ / 8) * |F 0| := by
      have h1 := hF_near (show dist r₂ 0 < δr by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr₂_pos]
        linarith [hr₁.2, hr₂.2, min_le_left (δr / 3) (1 / 3)])
      rw [Real.dist_eq] at h1; linarith [abs_sub_abs_le_abs_sub (F r₂) (F 0)]
    have hcos₁ : 1 - κ / 4 ≤ Real.cos (ν * φ₁) := by
      have hc := one_sub_abs_le_cos (ν * φ₁); rw [abs_of_pos (mul_pos hν_pos hφ₁.1)] at hc
      have hle : ν * φ₁ ≤ κ / 4 := (mul_le_mul_of_nonneg_left (hφ₁.2.le.trans
        ((min_le_left _ _).trans (min_le_right _ _))) hν_pos.le).trans_eq (by field_simp)
      linarith
    have hr₂_rpow : r₂ ^ (θ - 1) ≤ (1 - κ) * r₁ ^ (θ - 1) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) hr₂.1.le (by linarith)).trans_eq
        (by rw [Real.mul_rpow (by norm_num) hr₁_pos.le]; dsimp [κ]; ring)
    let M₁ := iteratedFDeriv ℝ (N + 1) u (polarPoint r₁ φ₁)
    let M₂ := iteratedFDeriv ℝ (N + 1) u (polarPoint r₂ φ₂)
    have hM₂_norm : ‖M₂‖ ≤ Cop * r₁ ^ (θ - 1) := by
      have h0 := hCop_bd (polarPoint r₂ φ₂)
        (hsub2 r₂ (by linarith [hr₁.2, hr₂.2]) hr₂_pos φ₂ hφ₂)
      rw [norm_polarPoint_of_nonneg hr₂_pos.le, hexp1] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr₁_pos (by linarith [hr₂.1]) (by linarith)) hCop_pos.le)
    have hrot_err : |M₂ (fun _ ↦ polarPoint 1 φ₁) - M₂ (fun _ ↦ polarPoint 1 φ₂)| ≤
        (κ * |F 0| / 8) * r₁ ^ (θ - 1) := by
      have hm_sub := M₂.norm_image_sub_le' (fun _ ↦ polarPoint 1 φ₁) (fun _ ↦ polarPoint 1 φ₂)
      simp only [norm_polarPoint_of_nonneg zero_le_one, max_self, Finset.prod_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Real.norm_eq_abs] at hm_sub
      have habs : |φ₁ - φ₂| ≤ 2 * δφ := abs_le.mpr ⟨by
        linarith [hφ₁.1, hφ₂.2, min_le_right (min (ω / 2) (κ / (4 * ν))) δφ], by
        linarith [hφ₁.2, hφ₂.1, min_le_right (min (ω / 2) (κ / (4 * ν))) δφ]⟩
      have he_sub : ‖polarPoint 1 φ₁ - polarPoint 1 φ₂‖ ≤ 4 * δφ := by
        linarith [norm_polarPoint_unit_sub_le φ₁ φ₂]
      exact hm_sub.trans <| (mul_le_mul hM₂_norm
          (mul_le_mul_of_nonneg_left he_sub (Nat.cast_nonneg _)) (by positivity)
          (by positivity)).trans_eq (by dsimp [δφ]; field_simp [hCop_pos.ne']; ring)
    have hM₁_lb : ((1 - κ / 8) * (1 - κ / 4) * |F 0|) * r₁ ^ (θ - 1) ≤
        |M₁ (fun _ ↦ polarPoint 1 φ₁)| := by
      dsimp only [M₁, u]; rw [hev₁, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr₁_pos _),
        abs_of_pos (by linarith : 0 < Real.cos (ν * φ₁))]
      nlinarith [mul_le_mul hFr₁ hcos₁ (by linarith) (abs_nonneg _),
        Real.rpow_pos_of_pos hr₁_pos (θ - 1)]
    have hM₂_ub : |M₂ (fun _ ↦ polarPoint 1 φ₂)| ≤
        ((1 - κ) * (1 + κ / 8) * |F 0|) * r₁ ^ (θ - 1) := by
      dsimp only [M₂, u]; rw [hev₂, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr₂_pos _)]
      refine (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans ?_
      rw [mul_one]; exact (mul_le_mul hr₂_rpow hFr₂ (abs_nonneg _)
        (mul_nonneg (by linarith) (Real.rpow_nonneg hr₁_pos.le _))).trans_eq (by ring)
    have hdiff_lb : c₂ * r₁ ^ (θ - 1) ≤ ‖M₁ - M₂‖ := by
      have hop := (M₁ - M₂).le_opNorm (fun _ : Fin (N + 1) ↦ polarPoint 1 φ₁)
      simp only [norm_polarPoint_of_nonneg zero_le_one, Finset.prod_const_one, mul_one,
        sub_apply, Real.norm_eq_abs] at hop
      have hid : (1 - κ / 8) * (1 - κ / 4) * |F 0| - (1 - κ) * (1 + κ / 8) * |F 0| -
          κ * |F 0| / 8 - c₂ = (κ / 4 + 5 / 32 * κ ^ 2) * |F 0| := by dsimp [c₂]; ring
      have hcoef : 0 < (κ / 4 + 5 / 32 * κ ^ 2) * |F 0| := by have := abs_pos.mpr hF0; positivity
      refine le_trans ?_ hop
      nlinarith [abs_sub_abs_le_abs_sub (M₁ (fun _ ↦ polarPoint 1 φ₁))
          (M₂ (fun _ ↦ polarPoint 1 φ₁)), abs_sub_abs_le_abs_sub
          (M₂ (fun _ ↦ polarPoint 1 φ₁)) (M₂ (fun _ ↦ polarPoint 1 φ₂)),
        Real.rpow_pos_of_pos hr₁_pos (θ - 1)]
    exact polar_rpow_neg_two_shell_lb hr₁_pos hr₂.1 hr₂.2 hc₂_pos hdiff_lb (by linarith)
  rw [MeasureTheory.gagliardoVecEnergy_def, ← top_le_iff]
  let Kinner : ℝ := c₂ ^ 2 / 3 ^ (2 + 2 * θ) * η
  have hK_pos : 0 < Kinner :=
    mul_pos (div_pos (pow_pos hc₂_pos 2) (Real.rpow_pos_of_pos (by norm_num) _)) hη_pos
  exact (polar_rpow_lintegral_eq_top hr₀_pos hK_pos le_rfl hη_pos).symm.trans_le <|
    le_setLIntegral_polarBox_const 0 r₀ 0 η le_rfl le_rfl
      (by linarith [hη_pos, hη_ω, hω.2]) Ω.isOpen.measurableSet
      (fun r₁ hr₁ φ₁ hφ₁ ↦ hsub2 r₁ (by linarith [hr₁.1, hr₁.2]) hr₁.1 φ₁
        ⟨hφ₁.1, by linarith [hφ₁.2, hη_pos]⟩) _
      (g := fun r₁ ↦ ENNReal.ofReal Kinner * ENNReal.ofReal (r₁ ^ (-2 : ℝ)))
      (measurable_const.mul ((measurable_id.pow_const (-2 : ℝ)).ennreal_ofReal))
      fun r₁ hr₁ φ₁ hφ₁ ↦ by
        refine le_trans ?_ (le_setLIntegral_polarBox_const ((3 / 2) * r₁) (2 * r₁) 0 (2 * η)
          (by linarith [hr₁.1]) le_rfl (hη_ω.trans hω.2) Ω.isOpen.measurableSet
          (fun r₂ hr₂ φ₂ hφ₂ ↦ hsub2 r₂ (by linarith [hr₁.2, hr₂.2])
            (by linarith [hr₁.1, hr₂.1]) φ₂ hφ₂) _
          (g := fun _ ↦ ENNReal.ofReal (c₂ ^ 2 / 3 ^ (2 + 2 * θ) * r₁ ^ (-4 : ℝ)))
          measurable_const (fun r₂ hr₂ φ₂ hφ₂ ↦ hshell_lb r₁ φ₁ r₂ φ₂ hr₁ hφ₁ hr₂ hφ₂))
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, sub_zero]
        have hInt_r₂ : ENNReal.ofReal (r₁ ^ 2 / 2) ≤
            ∫⁻ r₂ in Ioo ((3 / 2) * r₁) (2 * r₁), ENNReal.ofReal r₂ ∂volume :=
          (ofReal_mul_le_setLIntegral_Ioo (by linarith [hr₁.1]) hr₁.1.le).trans_eq'
            (congrArg ENNReal.ofReal (by ring))
        refine le_trans (ofReal_mul_le_mul_mul hK_pos.le (div_nonneg (sq_nonneg r₁) zero_le_two)
          (mul_nonneg (div_nonneg (sq_nonneg c₂) (Real.rpow_nonneg (by norm_num) _))
            (Real.rpow_nonneg hr₁.1.le _)) (le_of_eq ?_))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hInt_r₂ zero_le) zero_le)
        have hrp : r₁ ^ 2 * r₁ ^ (-4 : ℝ) = r₁ ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast r₁ 2, ← Real.rpow_add hr₁.1]; norm_num
        dsimp [Kinner]; rw [← hrp]; ring
end LowerBoundHelpers
/-! ### Lemma 2 Sharpness, Equivalence, and Remark 2(1)–(5) -/
section Lemma2AndRemark2
/-- **Lemma 2 (sharpness for `ν_k ∉ ℕ₀`)** (`\label{lemma: smooth eigenfunctions}`): if
`ω ∈ (0, 2π]`, `1 ≤ m`, and `ν_k ∉ ℕ₀`, then `sectorEigenfunction ω k m ∉ H^s(Ω)` for
`s ≥ ν_k + 1`. -/
theorem not_memHs_sectorEigenfunction_of_ge {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) {k m : ℕ}
    (hm : 1 ≤ m) (hnot : ¬ ∃ n : ℕ, sectorOrder ω k = (n : ℝ)) {s : ℝ}
    (hs : sectorOrder ω k + 1 ≤ s) :
    ¬ MeasureTheory.MemHs (sectorDomain ω) s (sectorEigenfunction ω k m) := by
  intro hmem
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hnot ⟨0, by subst hk0; simp⟩
  let ν := sectorOrder ω k; have hν_pos : 0 < ν := sectorOrder_pos hω.1 hk
  let N : ℕ := ⌊ν⌋₊; let θ : ℝ := ν - (N : ℝ)
  have hθ0 : 0 < θ := sub_pos.mpr ((Nat.floor_le hν_pos.le).lt_of_ne fun h ↦ hnot ⟨N, h.symm⟩)
  have hθ1 : θ < 1 := by dsimp [θ, N]; linarith [Nat.lt_floor_add_one ν]
  let Ω := sectorDomain ω; let u := sectorEigenfunction ω k m
  by_cases hsN2 : ((N + 2 : ℕ) : ℝ) ≤ s
  · obtain ⟨w, hw⟩ := (MeasureTheory.memHs_natCast_iff Ω (N + 2) u).mp <| by
      obtain ⟨w₀, hw₀⟩ := hmem.exists_wkp
      exact ((MeasureTheory.memHs_natCast_iff Ω ⌊s⌋₊ u).mpr ⟨w₀, hw₀⟩).of_natCast_le
        (Nat.le_floor hsN2)
    have hlp := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn (N + 2) w
      ((contDiffOn_sectorEigenfunction_sectorDomain hω.1.le k m).of_le
        (WithTop.coe_le_coe.mpr le_top)) hw (N + 2) le_rfl
    obtain ⟨F, hF_cont, hF0, hF_eq⟩ :=
      exists_polar_iteratedFDeriv_sectorEigenfunction hω.1 hm hnot (N + 2)
    obtain ⟨δr, hδr_pos, hF_near⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := 0))
      (|F 0| / 2) (half_pos (abs_pos.mpr hF0))
    let r₀ : ℝ := min (δr / 2) (1 / 2); let η : ℝ := min (ω / 2) (1 / (2 * ν))
    have hr₀_pos : 0 < r₀ := lt_min (half_pos hδr_pos) (by norm_num)
    have hη_pos : 0 < η := lt_min (half_pos hω.1) (div_pos zero_lt_one (by linarith))
    let c₁ : ℝ := |F 0| / 4; have hc₁_pos : 0 < c₁ := div_pos (abs_pos.mpr hF0) (by norm_num)
    have hpol := le_setLIntegral_polarBox_const 0 r₀ 0 η le_rfl le_rfl
      ((min_le_left _ _).trans (by linarith [hω.1, hω.2])) Ω.isOpen.measurableSet
      (fun r hr φ hφ ↦ polarPoint_mem_sectorDomain_of_lt hω.2
        ⟨hr.1, hr.2.trans_le ((min_le_right _ _).trans (by norm_num))⟩
        ⟨hφ.1, hφ.2.trans_le ((min_le_left _ _).trans (by linarith [hω.1]))⟩)
      (fun x ↦ ‖iteratedFDeriv ℝ (N + 2) u x‖ₑ ^ (2 : ℝ))
      (g := fun r ↦ ENNReal.ofReal (c₁ ^ 2) * ENNReal.ofReal (r ^ (2 * θ - 4)))
      (measurable_const.mul ((measurable_id.pow_const (2 * θ - 4)).ennreal_ofReal))
      fun r hr φ hφ ↦ by
        have hFr : |F 0| / 2 ≤ |F r| := (by ring : |F 0| / 2 = _).trans_le <|
          abs_ge_of_dist_lt hF_near hr.1 (by linarith [hr.2, min_le_left (δr / 2) (1 / 2)])
        have hνφ : ν * φ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (hφ.2.le.trans (min_le_right _ _))
          hν_pos.le).trans_eq (by field_simp [hν_pos.ne'])
        have hcos : 1 / 2 ≤ Real.cos (ν * φ) := by
          have hc := one_sub_abs_le_cos (ν * φ)
          rw [abs_of_pos (mul_pos hν_pos hφ.1)] at hc; linarith
        have hop := (iteratedFDeriv ℝ (N + 2) u (polarPoint r φ)).le_opNorm
          (fun _ : Fin (N + 2) ↦ polarPoint 1 φ)
        simp only [norm_polarPoint_of_nonneg zero_le_one, Finset.prod_const_one, mul_one,
          Real.norm_eq_abs] at hop; dsimp only [u] at hop
        rw [hF_eq r hr.1 φ ⟨hφ.1, (hφ.2.trans_le (min_le_left _ _)).trans_le
            (by linarith [hω.1, hω.2])⟩, show sectorOrder ω k - ((N + 2 : ℕ) : ℝ) = θ - 2 by
            dsimp [θ, ν]; push_cast; ring, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hr.1 _),
          abs_of_pos (by linarith : 0 < Real.cos (sectorOrder ω k * φ))] at hop
        have hlb : c₁ * r ^ (θ - 2) ≤ ‖iteratedFDeriv ℝ (N + 2) u (polarPoint r φ)‖ :=
          le_trans (mul_le_mul_of_nonneg_right ((by dsimp [c₁]; ring : c₁ = _).trans_le
            (mul_le_mul hFr hcos (by norm_num) (abs_nonneg _)))
            (Real.rpow_pos_of_pos hr.1 (θ - 2)).le) (hop.trans_eq' (by ring))
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two,
          ← ENNReal.ofReal_mul (sq_nonneg c₁)]
        refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (mul_nonneg hc₁_pos.le
          (Real.rpow_nonneg hr.1.le _)) hlb 2).trans_eq' ?_)
        rw [mul_pow, ← Real.rpow_natCast (r ^ (θ - 2)) 2, ← Real.rpow_mul hr.1.le]; ring_nf
    rw [polar_rpow_lintegral_eq_top hr₀_pos (pow_pos hc₁_pos 2) (by linarith) hη_pos,
      top_le_iff] at hpol
    have hsn := hlp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hlp.aestronglyMeasurable, ENNReal.toReal_ofNat, hpol,
      ENNReal.top_rpow_of_pos (by norm_num)] at hsn
    exact lt_irrefl ⊤ hsn
  · push Not at hsN2
    have hfl_ν1 : ⌊ν + 1⌋₊ = N + 1 := Nat.floor_add_one hν_pos.le
    have hfl_s : ⌊s⌋₊ = N + 1 := (Nat.floor_eq_iff (by linarith)).mpr
      ⟨by push_cast; linarith [show (N : ℝ) + θ = ν by dsimp [θ]; ring],
        by push_cast at hsN2 ⊢; linarith⟩
    obtain ⟨_, w, hw, hfrac⟩ := (MeasureTheory.memHs_def Ω (ν + 1) u).mp
      (hmem.of_le_same_floor (by linarith) hs (hfl_ν1.trans hfl_s.symm))
    revert w hw hfrac; rw [hfl_ν1]; intro w hw hfrac
    have hfin := hfrac (by push_cast; linarith [show ν - (N : ℝ) = θ from rfl])
    rw [show ν + 1 - ((N + 1 : ℕ) : ℝ) = θ by dsimp [θ]; push_cast; ring,
      MeasureTheory.hsTopSlobodeckijEnergy_succ,
      MeasureTheory.gagliardoVecEnergy_congr_ae (TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn N
        w ((contDiffOn_sectorEigenfunction_sectorDomain hω.1.le k m).of_le
          (WithTop.coe_le_coe.mpr le_top)) hw)] at hfin
    have heq_fd : MeasureTheory.gagliardoVecEnergy 2 θ (Ω : Set E2)
          (TauCeti.iteratedGradientChain u N) =
        MeasureTheory.gagliardoVecEnergy 2 θ (Ω : Set E2) (iteratedFDeriv ℝ (N + 1) u) := by
      simp_rw [MeasureTheory.gagliardoVecEnergy_def, ← ofReal_norm (_ - _),
        MeasureTheory.norm_iteratedGradientChain_sub_eq]
    rw [heq_fd] at hfin; exact hfin (gagliardo_sector_polar_top hω hm hnot hθ0 hθ1 rfl)
/-- **Lemma 2 (full equivalence)** (`\label{lemma: smooth eigenfunctions}`): for `ω ∈ (0, 2π]` and
`1 ≤ m`, `sectorEigenfunction ω k m ∈ H^s(Ω)` for all `s ≥ 0` if and only if `ν_k ∈ ℕ₀`. -/
theorem forall_memHs_sectorEigenfunction_iff {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) (k : ℕ)
    {m : ℕ} (hm : 1 ≤ m) :
    (∀ s : ℝ, 0 ≤ s → MeasureTheory.MemHs (sectorDomain ω) s (sectorEigenfunction ω k m)) ↔
      ∃ n : ℕ, sectorOrder ω k = (n : ℝ) := by
  refine ⟨fun hall ↦ ?_, fun ⟨n, hn⟩ _ hs ↦ memHs_sectorEigenfunction_of_nat ω k m hn hs⟩
  by_contra hnot; exact not_memHs_sectorEigenfunction_of_ge hω hm hnot le_rfl
    (hall _ (by linarith [sectorOrder_nonneg hω.1.le k]))
/-- **Remark 2(1)**: for `ω ∈ (0, 2π]` and all `k m : ℕ`, `sectorEigenfunction ω k m ∈ H^1(Ω)`. -/
theorem memHs_one_sectorEigenfunction {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi)) (k m : ℕ) :
    MeasureTheory.MemHs (sectorDomain ω) 1 (sectorEigenfunction ω k m) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact memHs_sectorEigenfunction_of_nat ω 0 m (n := 0) (by simp) zero_le_one
  · simpa using memHs_sectorEigenfunction_natCast hω k m 1
      (by rw [Nat.cast_one]; linarith [sectorOrder_pos hω.1 hk])
/-- **Remark 2(2)**: for all `ω : ℝ`, `m : ℕ`, and `s ≥ 0`, `sectorEigenfunction ω 0 m ∈ H^s(Ω)`. -/
theorem memHs_sectorEigenfunction_zero_order (ω : ℝ) (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    MeasureTheory.MemHs (sectorDomain ω) s (sectorEigenfunction ω 0 m) :=
  memHs_sectorEigenfunction_of_nat ω 0 m (n := 0) (by simp) hs
/-- **Remark 2(3)**: if `ω = π / N` (`N ≥ 1`), every `sectorEigenfunction ω k m ∈ H^s(Ω)` (`s ≥ 0`).
-/
theorem memHs_sectorEigenfunction_of_pi_div_nat {ω : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hω : ω = Real.pi / (N : ℝ)) (k m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    MeasureTheory.MemHs (sectorDomain ω) s (sectorEigenfunction ω k m) := by
  refine memHs_sectorEigenfunction_of_nat ω k m (n := k * N) ?_ hs
  rw [sectorOrder_apply, hω, Nat.cast_mul]
  field_simp [Real.pi_ne_zero, (Nat.cast_ne_zero.mpr (by omega) : (N : ℝ) ≠ 0)]
/-- **Remark 2(4)**: if `ω ∈ (0, 2π]` is not a rational multiple of `π`, no `k > 0, m ≥ 1` mode is
in `H^s(Ω)` for all `s ≥ 0`. -/
theorem not_forall_memHs_of_irrational_angle {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi))
    (hirr : ∀ q : ℚ, ω ≠ (q : ℝ) * Real.pi) {k m : ℕ} (hk : 0 < k) (hm : 1 ≤ m) :
    ¬ ∀ s : ℝ, 0 ≤ s → MeasureTheory.MemHs (sectorDomain ω) s (sectorEigenfunction ω k m) := by
  rw [forall_memHs_sectorEigenfunction_iff hω k hm]; rintro ⟨n, hn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := hn ▸ sectorOrder_pos hω.1 hk
  refine hirr ((k : ℚ) / (n : ℚ)) ?_
  rw [sectorOrder_apply] at hn; push_cast; field_simp [hω.1.ne', hn_pos.ne'] at hn ⊢; linarith
/-- **Remark 2(5) (exponent range)**: for `ω ∈ (π, 2π]`, `ν_1 = π / ω ∈ [1 / 2, 1)`. -/
theorem sectorOrder_one_mem_Ico {ω : ℝ} (hω : ω ∈ Ioc Real.pi (2 * Real.pi)) :
    sectorOrder ω 1 ∈ Ico (1 / 2 : ℝ) 1 := by
  have hω0 : 0 < ω := Real.pi_pos.trans hω.1
  rw [sectorOrder_apply, Nat.cast_one, one_mul, mem_Ico, div_lt_one hω0, le_div_iff₀ hω0]
  exact ⟨by linarith [hω.2], hω.1⟩
/-- **Remark 2(5) (non-`H^2` regularity)**: for `ω ∈ (π, 2π]` and `m ≥ 1`,
`sectorEigenfunction ω 1 m ∉ H^2(Ω)`. -/
theorem not_memHs_two_sectorEigenfunction_one {ω : ℝ} (hω : ω ∈ Ioc Real.pi (2 * Real.pi))
    {m : ℕ} (hm : 1 ≤ m) :
    ¬ MeasureTheory.MemHs (sectorDomain ω) 2 (sectorEigenfunction ω 1 m) := by
  have hmem_Ico := sectorOrder_one_mem_Ico hω
  refine not_memHs_sectorEigenfunction_of_ge ⟨Real.pi_pos.trans hω.1, hω.2⟩ hm ?_
    (by linarith [hmem_Ico.2])
  rintro ⟨n, hn⟩; rcases n with _ | n
  · linarith [hmem_Ico.1, show sectorOrder ω 1 = 0 by simpa using hn]
  · linarith [hmem_Ico.2, show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n]
/-- **Remark 2(5) (strongest singularity exponent)**: for `0 < ω` and `1 ≤ k`, `ν_1 ≤ ν_k`. -/
theorem sectorOrder_one_le_of_pos {ω : ℝ} (hω : 0 < ω) {k : ℕ} (hk : 1 ≤ k) :
    sectorOrder ω 1 ≤ sectorOrder ω k := by
  rw [sectorOrder_apply, sectorOrder_apply, Nat.cast_one, one_mul]
  exact div_le_div_of_nonneg_right
    (by simpa using mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hk) Real.pi_pos.le) hω.le
/-- **Remark 2(5) (`H^2` membership for `k ≠ 1`)**: for `ω ∈ (π, 2π]`, `k ≠ 1`, and any `m : ℕ`,
`sectorEigenfunction ω k m ∈ H^2(Ω)`. -/
theorem memHs_two_sectorEigenfunction_of_ne_one {ω : ℝ} (hω : ω ∈ Ioc Real.pi (2 * Real.pi))
    {k : ℕ} (hk : k ≠ 1) (m : ℕ) :
    MeasureTheory.MemHs (sectorDomain ω) 2 (sectorEigenfunction ω k m) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact memHs_sectorEigenfunction_zero_order ω m zero_le_two
  · have hk2 : 2 ≤ k := by omega
    by_cases h2pi : ω = 2 * Real.pi ∧ k = 2
    · refine memHs_sectorEigenfunction_of_nat ω k m (n := 1) ?_ zero_le_two
      rw [h2pi.1, h2pi.2, sectorOrder_two_pi]; norm_num
    · have hω0 : 0 < ω := Real.pi_pos.trans hω.1
      have h1lt : 1 < sectorOrder ω k := by
        rw [sectorOrder_apply, lt_div_iff₀ hω0, one_mul]
        rcases hω.2.lt_or_eq with hlt | rfl
        · have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          nlinarith [Real.pi_pos]
        · have hk3 : 3 ≤ k := by
            have hk_ne2 : k ≠ 2 := fun hk_eq ↦ h2pi ⟨rfl, hk_eq⟩
            omega
          have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
          nlinarith [Real.pi_pos]
      simpa using memHs_sectorEigenfunction_natCast ⟨hω0, hω.2⟩ k m 2 (by push_cast; linarith)
/-- **Remark 2(5) (`H^2` characterization)**: for `ω ∈ (π, 2π]` and `1 ≤ m`,
`sectorEigenfunction ω k m ∈ H^2(Ω) ↔ k ≠ 1`. -/
theorem memHs_two_sectorEigenfunction_iff_ne_one {ω : ℝ} (hω : ω ∈ Ioc Real.pi (2 * Real.pi))
    (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    MeasureTheory.MemHs (sectorDomain ω) 2 (sectorEigenfunction ω k m) ↔ k ≠ 1 :=
  ⟨fun hmem hk1 ↦ by subst hk1; exact not_memHs_two_sectorEigenfunction_one hω hm hmem,
    fun hk ↦ memHs_two_sectorEigenfunction_of_ne_one hω hk m⟩
end Lemma2AndRemark2
/-! ### Slit-Disk Fractional Counterexample and Section 2.4 (`ω = 2π` Type (A) / Type (B)) -/
section SlitDiskSection24
private lemma slitDisk_eigenmode_rad_lb {r : ℝ} (hr1 : 1 / 4 ≤ r) (hr2 : r ≤ 3 / 4) :
    (2 * Real.pi)⁻¹ ≤ radialEigenmode (2 * Real.pi) 1 1 r := by
  have hπr : 0 < Real.pi * r := mul_pos Real.pi_pos (by linarith)
  rw [radialEigenmode_apply, sectorEigenfreq_two_pi_one, Nat.cast_one, one_mul,
    besselJ_sectorOrder_two_pi_one hπr]
  have hsq : 1 / Real.pi ≤ Real.sqrt (2 / (Real.pi * (Real.pi * r))) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / Real.pi)]
    refine Real.sqrt_le_sqrt ?_; rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
    exact (by field_simp [Real.pi_ne_zero] : _ = r).trans_le (by linarith)
  have hsin : 1 / 2 ≤ Real.sin (Real.pi * r) := by
    rw [← Real.sin_pi_div_six]
    rcases le_total (Real.pi * r) (Real.pi / 2) with hle | hge
    · exact Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith, hle⟩ (by nlinarith [Real.pi_pos])
    · rw [← Real.sin_pi_sub (Real.pi * r)]
      exact Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos], by linarith⟩ (by nlinarith [Real.pi_pos])
  exact (by ring : (2 * Real.pi)⁻¹ = (1 / Real.pi) * (1 / 2)).trans_le
    (mul_le_mul hsq hsin (by norm_num) (Real.sqrt_nonneg _))
/-- **Slit-disk critical fractional counterexample (`s = 1 / 2`)**: at `ω = 2π`, the mode
`u_{1/2, 1} = sectorEigenfunction (2 * Real.pi) 1 1` does not belong to `H^{1/2}(Ω)`. -/
theorem not_memHs_half_slitDisk_eigenmode :
    ¬ MeasureTheory.MemHs (sectorDomain (2 * Real.pi)) (1 / 2)
        (sectorEigenfunction (2 * Real.pi) 1 1) := by
  let Ω := sectorDomain (2 * Real.pi); let u := sectorEigenfunction (2 * Real.pi) 1 1; intro hmem
  have hgag_ne : TauCeti.gagliardoEnergy 2 (1 / 2) (Ω : Set E2) u ≠ ⊤ :=
    ((MeasureTheory.memHs_iff_memWsp Ω (by norm_num) (by norm_num) u).mp
      hmem).gagliardoEnergy_ne_top
  let cπ : ℝ := (2 * Real.pi)⁻¹; have hcπ : 0 < cπ := inv_pos.mpr (by positivity)
  have hpt_pair (r₁ φ₁ r₂ φ₂ : ℝ) (hr₁ : r₁ ∈ Ioo (1 / 3) (1 / 2)) (hφ₁ : φ₁ ∈ Ioo 0 (1 / 6))
      (hr₂ : r₂ ∈ Ioo r₁ (r₁ + φ₁)) (hφ₂ : φ₂ ∈ Ioo (2 * Real.pi - φ₁) (2 * Real.pi)) :
      ENNReal.ofReal ((500 * Real.pi ^ 2)⁻¹ * φ₁ ^ (-3 : ℝ)) ≤
        ‖u (polarPoint r₁ φ₁) - u (polarPoint r₂ φ₂)‖ₑ ^ (2 : ℝ) /
          ‖polarPoint r₁ φ₁ - polarPoint r₂ φ₂‖ₑ ^ (3 : ℝ) := by
    have hux : cπ / 2 ≤ u (polarPoint r₁ φ₁) := by
      dsimp only [u]; rw [sectorEigenfunction_polarPoint (by linarith [hr₁.1])
        ⟨hφ₁.1, by linarith [hφ₁.2, Real.two_le_pi]⟩, sectorEigenfunctionPolar_apply,
        angularEigenmode_apply, sectorOrder_two_pi, Nat.cast_one]
      have hc := one_sub_abs_le_cos (1 / 2 * φ₁); rw [abs_of_pos (by linarith [hφ₁.1])] at hc
      have hr := slitDisk_eigenmode_rad_lb (r := r₁) (by linarith [hr₁.1]) (by linarith [hr₁.2])
      exact (by ring : cπ / 2 = cπ * (1 / 2)).trans_le
        (mul_le_mul hr (by linarith [hφ₁.2]) (by norm_num) (hcπ.le.trans hr))
    have huy : u (polarPoint r₂ φ₂) ≤ -(cπ / 2) := by
      dsimp only [u]; rw [sectorEigenfunction_polarPoint (by linarith [hr₁.1, hr₂.1])
        ⟨by linarith [hφ₂.1, hφ₁.2, Real.two_le_pi], hφ₂.2⟩, sectorEigenfunctionPolar_apply,
        angularEigenmode_apply, sectorOrder_two_pi, Nat.cast_one]
      have hc := one_sub_abs_le_cos (1 / 2 * φ₂ - Real.pi)
      rw [abs_of_neg (by linarith [hφ₂.2])] at hc
      have hcos : Real.cos (1 / 2 * φ₂) ≤ -(1 / 2) := by
        rw [show 1 / 2 * φ₂ = (1 / 2 * φ₂ - Real.pi) + Real.pi by ring, Real.cos_add_pi]
        linarith [hφ₂.1, hφ₁.2]
      have hr := slitDisk_eigenmode_rad_lb (r := r₂) (by linarith [hr₁.1, hr₂.1])
        (by linarith [hr₁.2, hφ₁.2, hr₂.2])
      nlinarith [mul_le_mul_of_nonpos_right hr (by linarith : Real.cos (1 / 2 * φ₂) ≤ 0),
        mul_le_mul_of_nonneg_left hcos hcπ.le]
    have hxy_ub : ‖polarPoint r₁ φ₁ - polarPoint r₂ φ₂‖ ≤ 5 * φ₁ := by
      let α₂ := φ₂ - 2 * Real.pi
      have hdecomp : polarPoint r₁ φ₁ - polarPoint r₂ φ₂ =
          r₁ • (polarPoint 1 φ₁ - polarPoint 1 α₂) + polarPoint (r₁ - r₂) α₂ := by
        ext i; fin_cases i <;> simp [α₂, polarPoint_def, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
          <;> ring
      rw [hdecomp]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hr₁.1]), norm_polarPoint,
        abs_of_neg (by linarith [hr₂.1])]
      have hu1 : ‖polarPoint 1 φ₁ - polarPoint 1 α₂‖ ≤ 4 * φ₁ :=
        (norm_polarPoint_unit_sub_le φ₁ α₂).trans (by
          rw [abs_of_pos (by dsimp [α₂]; linarith [hφ₁.1, hφ₂.2])]; dsimp [α₂]; linarith [hφ₂.1])
      nlinarith [hr₁.1, hr₁.2, hr₂.2, norm_nonneg (polarPoint 1 φ₁ - polarPoint 1 α₂)]
    have hdiff_u : cπ ≤ ‖u (polarPoint r₁ φ₁) - u (polarPoint r₂ φ₂)‖ := by
      rw [Real.norm_eq_abs]; exact (by linarith : cπ ≤ _).trans (le_abs_self _)
    refine (ofReal_sq_div_rpow_le hcπ.le hdiff_u (norm_polarPoint_sub_pos (by linarith [hr₁.1])
      hr₂.1) hxy_ub (by norm_num)).trans_eq' (congrArg ENNReal.ofReal ?_)
    dsimp [cπ]; rw [Real.mul_rpow (by norm_num) hφ₁.1.le, div_eq_mul_inv, mul_inv, mul_inv,
      ← Real.rpow_neg hφ₁.1.le]; norm_num; ring
  let c₀ : ℝ := (1500 * Real.pi ^ 2)⁻¹; have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  refine hgag_ne ?_; rw [TauCeti.gagliardoEnergy_def, ← top_le_iff]
  have hr₁_pos : 0 < ∫⁻ r₁ in Ioo (1 / 3 : ℝ) (1 / 2), ENNReal.ofReal r₁ * 1 ∂volume := by
    simp_rw [mul_one]; exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num))
      (ofReal_mul_le_setLIntegral_Ioo (c := 1 / 3) le_rfl (by norm_num))
  have hφ₁_top : ∫⁻ φ₁ in Ioo (0 : ℝ) (1 / 6),
      ENNReal.ofReal c₀ * ENNReal.ofReal (φ₁ ^ (-1 : ℝ)) ∂volume = ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_Ioo_rpow_eq_top (by norm_num) le_rfl,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₀_pos).ne']
  exact (by rw [hφ₁_top, ENNReal.mul_top hr₁_pos.ne'] : ⊤ ≤ _).trans <| le_setLIntegral_polarBox
    (1 / 3) (1 / 2) 0 (1 / 6) (by norm_num) le_rfl (by linarith [Real.two_le_pi])
    Ω.isOpen.measurableSet (fun r₁ hr₁ φ₁ hφ₁ ↦ polarPoint_mem_sectorDomain_of_lt le_rfl
      ⟨by linarith [hr₁.1], by linarith [hr₁.2]⟩ ⟨hφ₁.1, by linarith [hφ₁.2, Real.two_le_pi]⟩) _
    (g₁ := fun _ ↦ 1) (g₂ := fun φ₁ ↦ ENNReal.ofReal c₀ * ENNReal.ofReal (φ₁ ^ (-1 : ℝ)))
    measurable_const (measurable_const.mul ((measurable_id.pow_const (-1 : ℝ)).ennreal_ofReal))
    fun r₁ hr₁ φ₁ hφ₁ ↦ by
      rw [one_mul, finrank_e2, show (2 : ℝ) + 2 * (1 / 2) = 3 by norm_num]
      refine le_trans ?_ (le_setLIntegral_polarBox_const r₁ (r₁ + φ₁) (2 * Real.pi - φ₁)
        (2 * Real.pi) (by linarith [hr₁.1]) (by linarith [hφ₁.2, Real.two_le_pi]) le_rfl
        Ω.isOpen.measurableSet (fun r₂ hr₂ φ₂ hφ₂ ↦ polarPoint_mem_sectorDomain_of_lt le_rfl
          ⟨by linarith [hr₁.1, hr₂.1], by linarith [hr₁.2, hφ₁.2, hr₂.2]⟩
          ⟨by linarith [hφ₂.1, hφ₁.2, Real.two_le_pi], hφ₂.2⟩) _
        (g := fun _ ↦ ENNReal.ofReal ((500 * Real.pi ^ 2)⁻¹ * φ₁ ^ (-3 : ℝ))) measurable_const
        (fun r₂ hr₂ φ₂ hφ₂ ↦ hpt_pair r₁ φ₁ r₂ φ₂ hr₁ hφ₁ hr₂ hφ₂))
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        show 2 * Real.pi - (2 * Real.pi - φ₁) = φ₁ by ring]
      refine le_trans (ofReal_mul_le_mul_mul hc₀_pos.le (by linarith [hφ₁.1] : 0 ≤ φ₁ / 3)
        (mul_nonneg (inv_nonneg.mpr (by positivity)) (Real.rpow_nonneg hφ₁.1.le _))
        (le_of_eq ?_)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((ofReal_mul_le_setLIntegral_Ioo (c := 1 / 3) hr₁.1.le (by norm_num)).trans_eq'
            (congrArg ENNReal.ofReal (by ring))) zero_le) zero_le)
      have hφp : φ₁ ^ 2 * φ₁ ^ (-3 : ℝ) = φ₁ ^ (-1 : ℝ) := by
        rw [← Real.rpow_natCast φ₁ 2, ← Real.rpow_add hφ₁.1]; norm_num
      dsimp [c₀]; rw [← hφp]; ring
/-- **Slit-disk fractional counterexample (`s ∈ [1 / 2, 1)`)**: `u_{1/2, 1} ∉ H^s(Ω)`. -/
theorem not_memHs_slitDisk_eigenmode_of_mem_Ico {s : ℝ} (hs : s ∈ Ico (1 / 2 : ℝ) 1) :
    ¬ MeasureTheory.MemHs (sectorDomain (2 * Real.pi)) s (sectorEigenfunction (2 * Real.pi) 1 1) :=
  fun hmem ↦ not_memHs_half_slitDisk_eigenmode <| hmem.of_le_same_floor (by positivity) hs.1
    ((Nat.floor_eq_zero.mpr (by norm_num)).trans (Nat.floor_eq_zero.mpr hs.2).symm)
/-- **Section 2.4 Type (A) (angular order)**: for even `k = 2 * n` on `ω = 2π`, `ν_{2n} = n`. -/
theorem sectorOrder_two_pi_even (n : ℕ) : sectorOrder (2 * Real.pi) (2 * n) = (n : ℝ) := by
  rw [sectorOrder_two_pi, Nat.cast_mul, Nat.cast_ofNat]; ring
/-- **Section 2.4 Type (A) (`2π`-periodicity)**: `angularEigenmode (2 * Real.pi) (2 * n)` is
`2π`-periodic. -/
theorem periodic_angularEigenmode_two_pi_even (n : ℕ) :
    Function.Periodic (angularEigenmode (2 * Real.pi) (2 * n)) (2 * Real.pi) := fun φ ↦ by
  rw [angularEigenmode_apply, angularEigenmode_apply, sectorOrder_two_pi_even, mul_add,
    show (n : ℝ) * (2 * Real.pi) = (n : ℤ) * (2 * Real.pi) by push_cast; rfl]
  exact Real.cos_add_int_mul_two_pi _ n
/-- **Section 2.4 Type (A) (smoothness)**: `sectorEigenfunction (2 * Real.pi) (2 * n) m ∈ H^s(Ω)`
for every `s ≥ 0`. -/
theorem memHs_sectorEigenfunction_two_pi_even (n m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    MeasureTheory.MemHs (sectorDomain (2 * Real.pi)) s
      (sectorEigenfunction (2 * Real.pi) (2 * n) m) :=
  memHs_sectorEigenfunction_of_nat (2 * Real.pi) (2 * n) m (sectorOrder_two_pi_even n) hs
/-- **Section 2.4 Type (B) (angular order)**: `ν_{2n + 1} = n + 1 / 2` on `ω = 2π`. -/
theorem sectorOrder_two_pi_odd (n : ℕ) :
    sectorOrder (2 * Real.pi) (2 * n + 1) = (n : ℝ) + 1 / 2 := by
  rw [sectorOrder_two_pi]; push_cast; ring
/-- **Section 2.4 Type (B) (crack jump)**: `angularEigenmode (2 * Real.pi) (2 * n + 1)` takes `+1`
on `φ = 0` and `-1` on `φ = 2π`. -/
theorem angularEigenmode_two_pi_odd_crack_jump (n : ℕ) :
    angularEigenmode (2 * Real.pi) (2 * n + 1) 0 = 1 ∧
      angularEigenmode (2 * Real.pi) (2 * n + 1) (2 * Real.pi) = -1 := by
  refine ⟨by simp [angularEigenmode_apply], ?_⟩
  rw [angularEigenmode_apply, sectorOrder_two_pi_odd,
    show ((n : ℝ) + 1 / 2) * (2 * Real.pi) = Real.pi + (n : ℤ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi, Real.cos_pi]
/-- **Section 2.4 Type (B) (non-`2π`-periodicity)**: `angularEigenmode (2 * Real.pi) (2 * n + 1)`
is not `2π`-periodic. -/
theorem not_periodic_angularEigenmode_two_pi_odd (n : ℕ) :
    ¬ Function.Periodic (angularEigenmode (2 * Real.pi) (2 * n + 1)) (2 * Real.pi) := fun hp ↦ by
  have h0 := hp 0; rw [zero_add] at h0
  obtain ⟨h1, h2⟩ := angularEigenmode_two_pi_odd_crack_jump n; linarith
/-- **Section 2.4 Type (B) (integer Sobolev regularity)**: for `j ≤ n + 1`,
`sectorEigenfunction (2 * Real.pi) (2 * n + 1) m ∈ H^j(Ω)`. -/
theorem memHs_sectorEigenfunction_two_pi_odd_natCast (n m : ℕ) {j : ℕ} (hj : j ≤ n + 1) :
    MeasureTheory.MemHs (sectorDomain (2 * Real.pi)) (j : ℝ)
      (sectorEigenfunction (2 * Real.pi) (2 * n + 1) m) :=
  memHs_sectorEigenfunction_natCast ⟨by positivity, le_rfl⟩ (2 * n + 1) m j <| by
    rw [sectorOrder_two_pi_odd]
    have : (j : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hj; push_cast at this; linarith
/-- **Section 2.4 Type (B) (maximal integer order `H^{n + 1}`, Table 1)**:
`sectorEigenfunction (2 * Real.pi) (2 * n + 1) m ∈ H^{n + 1}(Ω)`. -/
theorem memHs_sectorEigenfunction_two_pi_odd_nat_add_one (n m : ℕ) :
    MeasureTheory.MemHs (sectorDomain (2 * Real.pi)) ((n + 1 : ℕ) : ℝ)
      (sectorEigenfunction (2 * Real.pi) (2 * n + 1) m) :=
  memHs_sectorEigenfunction_two_pi_odd_natCast n m le_rfl
/-- **Section 2.4 Type (B) (fractional Sobolev–Slobodeckij regularity)**: for `0 ≤ s < n + 3 / 2`
with `s - ⌊s⌋₊ < 1 / 2`, `sectorEigenfunction (2 * Real.pi) (2 * n + 1) m ∈ H^s(Ω)`. -/
theorem memHs_sectorEigenfunction_two_pi_odd_of_fract_lt_half (n m : ℕ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs_lt : s < (n : ℝ) + 3 / 2) (hfr : s - (⌊s⌋₊ : ℝ) < 1 / 2) :
    MeasureTheory.MemHs (sectorDomain (2 * Real.pi)) s
      (sectorEigenfunction (2 * Real.pi) (2 * n + 1) m) :=
  memHs_sectorEigenfunction_of_fract_lt_half ⟨by positivity, le_rfl⟩ (2 * n + 1) m hs0
    (by rw [sectorOrder_two_pi_odd]; linarith) hfr
/-- **Section 2.4 Type (B) (sharpness for `s ≥ n + 3 / 2`)**: for `m ≥ 1` and `s ≥ n + 3 / 2`,
`sectorEigenfunction (2 * Real.pi) (2 * n + 1) m ∉ H^s(Ω)`. -/
theorem not_memHs_sectorEigenfunction_two_pi_odd_of_ge (n : ℕ) {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs : (n : ℝ) + 3 / 2 ≤ s) :
    ¬ MeasureTheory.MemHs (sectorDomain (2 * Real.pi)) s
        (sectorEigenfunction (2 * Real.pi) (2 * n + 1) m) := by
  refine not_memHs_sectorEigenfunction_of_ge ⟨by positivity, le_rfl⟩ hm ?_
    (by rw [sectorOrder_two_pi_odd]; linarith)
  rintro ⟨q, hq⟩; rw [sectorOrder_two_pi_odd] at hq
  exact absurd (Nat.cast_injective
    (by push_cast; linarith : ((2 * n + 1 : ℕ) : ℝ) = ((2 * q : ℕ) : ℝ))) (by omega)
/-- **Section 2.4 Type (B) (non-`H^{n + 2}` sharpness, Table 1)**: for `m ≥ 1`,
`sectorEigenfunction (2 * Real.pi) (2 * n + 1) m ∉ H^{n + 2}(Ω)`. -/
theorem not_memHs_sectorEigenfunction_two_pi_odd_nat_add_two (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ¬ MeasureTheory.MemHs (sectorDomain (2 * Real.pi)) ((n + 2 : ℕ) : ℝ)
        (sectorEigenfunction (2 * Real.pi) (2 * n + 1) m) :=
  not_memHs_sectorEigenfunction_two_pi_odd_of_ge n hm (by push_cast; linarith)
end SlitDiskSection24
end Papers.arxiv_2402_16589
end
