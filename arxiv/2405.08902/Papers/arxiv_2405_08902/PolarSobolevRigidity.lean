module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Minimization of Dirichlet
   energy of j−degree mappings between annuli", arXiv:2405.08902,
   https://arxiv.org/abs/2405.08902v2, DOI: https://doi.org/10.1016/j.na.2024.113671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08902.ConformalSobolevRigidity

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Polar-PDE $W^{1,2}$ Regularity via Strip Mollification and 1D ODE Bootstrap

This helper module proves that any $W^{1,2}$ mapping
$h \in \mathcal{H}_j(\mathbb{A}(r_1, r_2), \mathbb{A}(1, R))$ satisfying the weak radial and
angular optimality equations almost everywhere on $\mathbb{A}(r_1, r_2)$ in David Kalaj,
*Minimization of Dirichlet energy of $j$-degree mappings between annuli* (`arXiv:2405.08902v2`,
Theorem 1.1 and Section 4.3) agrees almost everywhere with a classical representative continuous
on $\overline{\mathbb{A}(r_1, r_2)}$ and $C^1$ on $\mathbb{A}(r_1, r_2)$:

* On the logarithmic strip $(\log r_1, \log r_2) \times \mathbb{R}$, the reduced quotient
  $Q(w) = e^{-jw} h(e^w)$ has weak Fréchet derivative vanishing identically in the vertical
  direction $i$. Interior bump mollification shows that $Q(x + i\tau)$ agrees almost everywhere
  with its vertical average $q_{\mathrm{avg}}(x)$.
* Pairing against product test functions $\varphi(x)\eta(\tau)$ yields a one-dimensional weak
  ordinary differential equation for $q_{\mathrm{avg}}$ on $(\log r_1, \log r_2)$ with integrable
  right-hand side, producing a representative $q_{\mathrm{rep}}$ continuous on
  $[\log r_1, \log r_2]$ and $C^1$ on $(\log r_1, \log r_2)$, and hence
  $h_{\mathrm{rep}}(z) = q_{\mathrm{rep}}(\log |z|)\, z^j$.

## Main declarations

* `Papers.arxiv_2405_08902.exists_contDiffOn_rep_of_weak_polar_pde`: continuous-closure,
  $C^1$-interior representative of any $W^{1,2}$ solution to the polar optimality system.

## Source correspondence

Corresponds to `arXiv:2405.08902v2` (`DegreeJEnergy.tex`), Section 1.4 (`\label{theoj}`,
Theorem 1.1) and Section 4.3 (lines 455–460).

## Formalization Notes

None.
-/

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ComplexConjugate ContDiff Convolution Distributions ENNReal Topology

namespace Papers.arxiv_2405_08902

open Complex

section PolarPDESobolevRigidity

private lemma ae_openAnnulus_of_ae_strip_eq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {h₁ h₂ : ℂ → ℂ}
    (hm₁ : AEStronglyMeasurable h₁ ((volume : Measure ℂ).restrict (openAnnulus r₁ r₂)))
    (hm₂ : AEStronglyMeasurable h₂ ((volume : Measure ℂ).restrict (openAnnulus r₁ r₂)))
    (hae : ∀ᵐ p ∂((volume : Measure ℝ).restrict (Ioo (Real.log r₁) (Real.log r₂))).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))),
      h₁ (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
        h₂ (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))) :
    h₁ =ᵐ[(volume : Measure ℂ).restrict (openAnnulus r₁ r₂)] h₂ := by
  have hdiff_m : AEMeasurable (fun z ↦ ‖h₁ z - h₂ z‖ₑ)
      ((volume : Measure ℂ).restrict (openAnnulus r₁ r₂)) :=
    (hm₁.sub hm₂).eNorm
  have hlint : ∫⁻ z in openAnnulus r₁ r₂, ‖h₁ z - h₂ z‖ₑ = 0 := by
    rw [setLIntegral_openAnnulus_strip' hr₁ hr hdiff_m]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hae
    have hcongr : ∫⁻ p in Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi),
        ENNReal.ofReal (Real.exp (2 * p.1)) *
          ‖h₁ (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I)) -
            h₂ (Complex.exp ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ₑ =
        ∫⁻ _ in Ioo (Real.log r₁) (Real.log r₂) ×ˢ Ioo 0 (2 * Real.pi), 0 :=
      lintegral_congr_ae (hae.mono fun p hp ↦ by simp [hp])
    rw [hcongr, lintegral_zero]
  have hae0 := (lintegral_eq_zero_iff' hdiff_m).mp hlint
  filter_upwards [hae0] with z hz
  exact sub_eq_zero.mp (eNorm_eq_zero.mp hz)

private lemma ae_stripSet_of_periodic {a₁ a₂ : ℝ} {P : ℂ → Prop}
    (hper : ∀ w : ℂ, P (w + (2 * Real.pi : ℂ) * I) ↔ P w)
    (hP : ∀ᵐ p ∂((volume : Measure ℝ).restrict (Ioo a₁ a₂)).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))),
      P ((p.1 : ℂ) + (p.2 : ℂ) * I)) :
    ∀ᵐ w ∂(volume : Measure ℂ).restrict (stripSet a₁ a₂), P w := by
  let S₀ : Set ℂ := stripSet a₁ a₂ ∩ {w : ℂ | 0 < w.im ∧ w.im < 2 * Real.pi}
  have hP_S₀ : ∀ᵐ w ∂(volume : Measure ℂ).restrict S₀, P w := by
    have hpre : Complex.measurableEquivRealProd ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo 0 (2 * Real.pi)) = S₀ := by
      ext w; simp [S₀, mem_prod, mem_Ioo, mem_stripSet]
    have hmp : MeasurePreserving Complex.measurableEquivRealProd
        ((volume : Measure ℂ).restrict S₀)
        (((volume : Measure ℝ).restrict (Ioo a₁ a₂)).prod
          ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))) := by
      rw [← hpre, Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
        Complex.measurableEquivRealProd.measurableEmbedding (Ioo a₁ a₂ ×ˢ Ioo 0 (2 * Real.pi))
    filter_upwards [hmp.quasiMeasurePreserving.ae hP] with w hw
    simpa [Complex.measurableEquivRealProd_apply, re_add_im] using hw
  let perC : ℂ := ((2 * Real.pi : ℝ) : ℂ) * I
  have hper' : ∀ w : ℂ, P (w + perC) ↔ P w := fun w ↦ by simpa [perC] using hper w
  have hper_nat : ∀ (n : ℕ) (w : ℂ), P (w + (n : ℂ) * perC) ↔ P w := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ m ih =>
        intro w
        have h1 : w + ((m + 1 : ℕ) : ℂ) * perC = (w + (m : ℂ) * perC) + perC := by
          push_cast; ring
        rw [h1, hper', ih]
  have hper_int : ∀ (k : ℤ) (w : ℂ), P (w + (k : ℂ) * perC) ↔ P w := by
    intro k w
    cases k with
    | ofNat n => simpa using hper_nat n w
    | negSucc n =>
        have h1 : (w + (Int.negSucc n : ℂ) * perC) + ((n + 1 : ℕ) : ℂ) * perC = w := by
          push_cast; ring
        have h2 := hper_nat (n + 1) (w + (Int.negSucc n : ℂ) * perC)
        rw [h1] at h2
        exact h2.symm
  let B : ℤ ⊕ ℤ → Set ℂ := fun idx ↦
    match idx with
    | Sum.inl k => (fun w : ℂ ↦ w - (k : ℂ) * perC) ⁻¹' S₀
    | Sum.inr k => {w : ℂ | w.im = (k : ℝ) * (2 * Real.pi)}
  have hB_ae : ∀ idx : ℤ ⊕ ℤ, ∀ᵐ w ∂(volume : Measure ℂ).restrict (B idx), P w := by
    rintro (k | k)
    · let shift : ℂ → ℂ := fun w ↦ w - (k : ℂ) * perC
      have hmp : MeasurePreserving shift
          ((volume : Measure ℂ).restrict (shift ⁻¹' S₀)) ((volume : Measure ℂ).restrict S₀) :=
        (measurePreserving_sub_right (volume : Measure ℂ) ((k : ℂ) * perC)).restrict_preimage_emb
          (Homeomorph.subRight ((k : ℂ) * perC)).measurableEmbedding S₀
      filter_upwards [hmp.quasiMeasurePreserving.ae hP_S₀] with w hw
      have h1 := (hper_int k (shift w)).mpr hw
      rwa [sub_add_cancel] at h1
    · have hline : (volume : Measure ℂ) {w : ℂ | w.im = (k : ℝ) * (2 * Real.pi)} = 0 := by
        have hpre : Complex.measurableEquivRealProd ⁻¹'
            (univ ×ˢ ({(k : ℝ) * (2 * Real.pi)} : Set ℝ)) =
            {w : ℂ | w.im = (k : ℝ) * (2 * Real.pi)} := by ext w; simp
        rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
          (MeasurableSet.univ.prod (measurableSet_singleton _)).nullMeasurableSet,
          Measure.volume_eq_prod, Measure.prod_prod]
        simp
      simp [B, Measure.restrict_eq_zero.mpr hline]
  have hcover : stripSet a₁ a₂ ⊆ ⋃ idx : ℤ ⊕ ℤ, B idx := by
    intro w hw
    rw [mem_stripSet] at hw
    let k : ℤ := ⌊w.im / (2 * Real.pi)⌋
    by_cases heq : w.im = (k : ℝ) * (2 * Real.pi)
    · exact mem_iUnion.mpr ⟨Sum.inr k, heq⟩
    · refine mem_iUnion.mpr ⟨Sum.inl k, ?_⟩
      have hlo : (k : ℝ) * (2 * Real.pi) < w.im :=
        lt_of_le_of_ne ((le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le _)) (Ne.symm heq)
      have hhi : w.im < ((k : ℝ) + 1) * (2 * Real.pi) := by
        have hlt := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (w.im / (2 * Real.pi)))
          Real.two_pi_pos
        rwa [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hlt
      simp only [B, S₀, perC, mem_preimage, mem_inter_iff, mem_stripSet, sub_re, mul_re, intCast_re,
        ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, intCast_im, zero_mul, add_zero,
        sub_zero, sub_im, mul_im, Set.mem_ofPred_eq]
      exact ⟨hw, by linarith, by linarith⟩
  exact ae_restrict_of_ae_restrict_of_subset hcover ((ae_restrict_iUnion_iff B P).mpr hB_ae)

private lemma hasWeakFDerivOn_cexp_neg_mul {j : ℕ} {a₁ a₂ : ℝ} {u : ℂ → ℂ}
    {Du : ℂ → (ℂ →L[ℝ] ℂ)}
    (hDu : TauCeti.HasWeakFDerivOn volume (stripOpens a₁ a₂) u Du) :
    let ψ : ℂ → ℂ := fun w ↦ Complex.exp (-(j : ℂ) * w)
    TauCeti.HasWeakFDerivOn volume (stripOpens a₁ a₂) (fun w ↦ ψ w * u w)
      (fun w ↦ (((ContinuousLinearMap.mul ℂ ℂ (ψ w)).restrictScalars ℝ).comp (Du w)) +
        (((ContinuousLinearMap.id ℂ ℂ).smulRight
          ((-(j : ℂ)) * ψ w * u w)).restrictScalars ℝ)) := by
  intro ψ
  have hψ_deriv : ∀ w : ℂ, HasDerivAt ψ ((-(j : ℂ)) * ψ w) w := fun w ↦
    ((Complex.hasDerivAt_exp (-(j : ℂ) * w)).comp w
      ((hasDerivAt_id w).const_mul (-(j : ℂ)))).congr_deriv (by dsimp [ψ]; ring)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    (((contDiff_const (𝕜 := ℂ)).mul contDiff_id).cexp).restrict_scalars ℝ
  have hre_cd : ContDiff ℝ ∞ (fun w : ℂ ↦ (ψ w).re) := Complex.reCLM.contDiff.comp hψ_cd
  have him_cd : ContDiff ℝ ∞ (fun w : ℂ ↦ (ψ w).im) := Complex.imCLM.contDiff.comp hψ_cd
  let L_I : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℂ ℂ I).restrictScalars ℝ
  have h1 := hDu.contDiff_smul hre_cd
  have h2 := (hDu.clm_comp L_I).contDiff_smul him_cd
  refine (h1.add h2).congr_ae (Eventually.of_forall fun w ↦ ?_) |>.congr_ae_deriv
    (Eventually.of_forall fun w ↦ ?_)
  · dsimp only [Pi.add_apply, L_I]
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.mul_apply',
      Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im (ψ w)]
    ring
  · ext v
    have hfd_re : fderiv ℝ (fun z : ℂ ↦ (ψ z).re) w v = ((-(j : ℂ)) * ψ w * v).re := by
      have hd := Complex.reCLM.hasFDerivAt.comp w ((hψ_deriv w).hasFDerivAt.restrictScalars ℝ)
      change (fderiv ℝ (⇑Complex.reCLM ∘ ψ) w) v = _
      rw [hd.fderiv]
      simp [mul_comm v, mul_assoc]
    have hfd_im : fderiv ℝ (fun z : ℂ ↦ (ψ z).im) w v = ((-(j : ℂ)) * ψ w * v).im := by
      have hd := Complex.imCLM.hasFDerivAt.comp w ((hψ_deriv w).hasFDerivAt.restrictScalars ℝ)
      change (fderiv ℝ (⇑Complex.imCLM ∘ ψ) w) v = _
      rw [hd.fderiv]
      simp [mul_comm v, mul_assoc]
    simp only [Pi.add_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.id_apply, L_I, hfd_re, hfd_im, Complex.real_smul, smul_eq_mul]
    set A := (-(j : ℂ)) * ψ w * v
    have hA : (A.re : ℂ) + (A.im : ℂ) * I = A := Complex.re_add_im A
    have hψ_split : ((ψ w).re : ℂ) + ((ψ w).im : ℂ) * I = ψ w := Complex.re_add_im (ψ w)
    calc ((ψ w).re : ℂ) * Du w v + (A.re : ℂ) * u w +
            (((ψ w).im : ℂ) * (I * Du w v) + (A.im : ℂ) * (I * u w))
        = (((ψ w).re : ℂ) + ((ψ w).im : ℂ) * I) * Du w v +
            ((A.re : ℂ) + (A.im : ℂ) * I) * u w := by ring
      _ = ψ w * Du w v + v * ((-(j : ℂ)) * ψ w * u w) := by
          rw [hψ_split, hA]; dsimp [A]; ring

private lemma ae_eq_vertical_avg_of_weakDeriv_I_zero {a₁ a₂ M_Q : ℝ} (hab : a₁ < a₂)
    (hM_Q : 0 ≤ M_Q) {Q : ℂ → ℂ} {DQ₀ : ℂ → (ℂ →L[ℝ] ℂ)}
    (hDQ₀ : TauCeti.HasWeakFDerivOn volume (stripOpens a₁ a₂) Q DQ₀)
    (hI_zero : ∀ w : ℂ, DQ₀ w I = 0)
    (hbnd_Q : ∀ᵐ w ∂(volume : Measure ℂ).restrict (stripSet a₁ a₂), ‖Q w‖ ≤ M_Q) :
    let q_avg : ℝ → ℂ := fun x ↦
      (2 * Real.pi)⁻¹ • ∫ τ in Ioo 0 (2 * Real.pi), Q ((x : ℂ) + (τ : ℂ) * I)
    ∀ᵐ p ∂((volume : Measure ℝ).restrict (Ioo a₁ a₂)).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))),
      Q ((p.1 : ℂ) + (p.2 : ℂ) * I) = q_avg p.1 := by
  intro q_avg
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hsub_δ : ∀ {δ : ℝ}, 0 < δ → δ < 1 → a₁ + 2 * δ < a₂ - 2 * δ →
      ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict
          (Ioo (a₁ + 2 * δ) (a₂ - 2 * δ) ×ˢ Ioo 0 (2 * Real.pi)),
        Q ((p.1 : ℂ) + (p.2 : ℂ) * I) = q_avg p.1 := by
    intro δ hδ hδ1 hδ_gap
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (a₁ + 2 * δ) (a₂ - 2 * δ))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    let Ωδ : Opens ℂ := ⟨stripSet (a₁ + δ) (a₂ - δ) ∩
        {w : ℂ | -2 < w.im ∧ w.im < 2 * Real.pi + 2},
      (isOpen_stripSet _ _).inter
        ((isOpen_lt continuous_const continuous_im).inter
          (isOpen_lt continuous_im continuous_const))⟩
    let Kδ : Set ℂ := Complex.equivRealProdCLM ⁻¹'
      (Icc (a₁ + δ) (a₂ - δ) ×ˢ Icc (-2) (2 * Real.pi + 2))
    have hKδ_cpt : IsCompact Kδ :=
      Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
        (isCompact_Icc.prod isCompact_Icc)
    have hKδ_sub : Kδ ⊆ stripSet a₁ a₂ := fun w hw ↦ by
      simp only [Kδ, mem_preimage, Complex.equivRealProdCLM_apply, mem_prod, mem_Icc] at hw
      rw [mem_stripSet]; exact ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    have hΩδ_sub_Kδ : (Ωδ : Set ℂ) ⊆ Kδ := fun w ⟨⟨h1, h2⟩, h3, h4⟩ ↦
      ⟨⟨h1.le, h2.le⟩, h3.le, h4.le⟩
    have hΩδ_sub_strip : (Ωδ : Set ℂ) ⊆ (stripOpens a₁ a₂ : Set ℂ) := hΩδ_sub_Kδ.trans hKδ_sub
    have hQ_int : IntegrableOn Q (Ωδ : Set ℂ) volume :=
      (hDQ₀.locallyIntegrableOn.integrableOn_compact_subset hKδ_sub hKδ_cpt).mono_set hΩδ_sub_Kδ
    have hDQ_int : IntegrableOn DQ₀ (Ωδ : Set ℂ) volume :=
      (hDQ₀.locallyIntegrableOn_deriv.integrableOn_compact_subset hKδ_sub hKδ_cpt).mono_set
        hΩδ_sub_Kδ
    let Q_ext : ℂ → ℂ := (Ωδ : Set ℂ).indicator Q
    let DQ_ext : ℂ → (ℂ →L[ℝ] ℂ) := (Ωδ : Set ℂ).indicator DQ₀
    let φ : ℕ → ContDiffBump (0 : ℂ) := ContDiffBump.shrinking (half_pos hδ)
    have hφ_tend : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
      ContDiffBump.tendsto_rOut_shrinking (half_pos hδ)
    have hrOut_lt : ∀ n : ℕ, (φ n).rOut < δ := fun n ↦ by
      simp only [φ, ContDiffBump.rOut_shrinking]
      exact (div_le_self (half_pos hδ).le (by linarith [n.cast_nonneg' (α := ℝ)])).trans_lt
        (half_lt_self hδ)
    have hK_shr : ∀ n : ℕ, (φ n).rOut ≤ 2 * (φ n).rIn := fun n ↦
      (ContDiffBump.rOut_shrinking_eq_two_mul_rIn (half_pos hδ) n).le
    let Q_n : ℕ → ℂ → ℂ := fun n ↦
      (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q_ext
    let DQ_n : ℕ → ℂ → (ℂ →L[ℝ] ℂ) := fun n ↦
      (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] DQ_ext
    have hball_Ωδ : ∀ (n : ℕ) (w : ℂ),
        a₁ + 2 * δ ≤ w.re ∧ w.re ≤ a₂ - 2 * δ → -1 ≤ w.im ∧ w.im ≤ 2 * Real.pi + 1 →
        Metric.closedBall w (φ n).rOut ⊆ (Ωδ : Set ℂ) := by
      intro n w ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ z hz
      have hdist_δ : ‖z - w‖ < δ := by
        rw [← dist_eq_norm]; exact (mem_closedBall.mp hz).trans_lt (hrOut_lt n)
      have hdist_1 : ‖z - w‖ < 1 := lt_trans hdist_δ hδ1
      have hre := abs_lt.mp ((Complex.abs_re_le_norm (z - w)).trans_lt hdist_δ)
      have him := abs_lt.mp ((Complex.abs_im_le_norm (z - w)).trans_lt hdist_1)
      simp only [sub_re, sub_im] at hre him
      exact ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩,
        by linarith [him.1], by linarith [him.2]⟩
    have hQn_cd : ∀ n : ℕ, ContDiff ℝ ∞ (Q_n n) := fun n ↦
      (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
        (hQ_int.integrable_indicator Ωδ.isOpen.measurableSet).locallyIntegrable
    have hφn_cd : ∀ n : ℕ, ContDiff ℝ ∞ ((φ n).normed (volume : Measure ℂ)) :=
      fun n ↦ (φ n).contDiff_normed
    have hφn_cs : ∀ n : ℕ, HasCompactSupport ((φ n).normed (volume : Measure ℂ)) :=
      fun n ↦ (φ n).hasCompactSupport_normed
    have hDQ_ext_I : ∀ z : ℂ, DQ_ext z I = 0 := fun z ↦ by
      dsimp [DQ_ext]
      by_cases hz : z ∈ (Ωδ : Set ℂ)
      · rw [indicator_of_mem hz, hI_zero]
      · rw [indicator_of_notMem hz, zero_apply]
    have hQn_const : ∀ (n : ℕ) (x : ℝ), x ∈ Ioo (a₁ + 2 * δ) (a₂ - 2 * δ) →
        ∀ τ ∈ Ioo 0 (2 * Real.pi), Q_n n ((x : ℂ) + (τ : ℂ) * I) = Q_n n (x : ℂ) := by
      intro n x hx τ hτ
      have hderiv_τ : ∀ s ∈ Ioo (-1 : ℝ) (2 * Real.pi + 1),
          HasDerivAt (fun t : ℝ ↦ Q_n n ((x : ℂ) + (t : ℂ) * I)) 0 s := by
        intro s hs
        let w : ℂ := (x : ℂ) + (s : ℂ) * I
        have hconv := (hDQ₀.mono hΩδ_sub_strip).fderiv_indicator_convolution_normed
          (memLp_one_iff_integrable.mpr hQ_int) (memLp_one_iff_integrable.mpr hDQ_int)
          le_rfl le_rfl (φ n) w
          (hball_Ωδ n w ⟨by simpa [w] using hx.1.le, by simpa [w] using hx.2.le⟩
            ⟨by simpa [w] using hs.1.le, by simpa [w] using hs.2.le⟩)
        have hfd : fderiv ℝ (Q_n n) w = DQ_n n w := by
          simpa only [Q_n, DQ_n, Q_ext, DQ_ext, convolution_flip] using hconv
        have hDQI : DQ_n n w I = 0 := by
          have hint_conv : Integrable
              (fun t : ℂ ↦ (φ n).normed volume t • DQ_ext (w - t)) volume := by
            obtain ⟨Cφ, hCφ⟩ := (hφn_cd n).continuous.bounded_above_of_compact_support (hφn_cs n)
            have hDQ_g : Integrable (fun t : ℂ ↦ DQ_ext (w - t)) volume :=
              (hDQ_int.integrable_indicator Ωδ.isOpen.measurableSet).comp_sub_left w
            refine Integrable.mono' (hDQ_g.norm.const_mul Cφ)
              ((hφn_cd n).continuous.aestronglyMeasurable.smul hDQ_g.aestronglyMeasurable)
              (Eventually.of_forall fun t ↦ ?_)
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (hCφ t) (norm_nonneg _)
          calc DQ_n n w I
              = (ContinuousLinearMap.apply ℝ ℂ I : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ)
                  (∫ t : ℂ, (φ n).normed volume t • DQ_ext (w - t)) := by
                simp [DQ_n, convolution_def]
            _ = ∫ t : ℂ, (ContinuousLinearMap.apply ℝ ℂ I : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ)
                  ((φ n).normed volume t • DQ_ext (w - t)) :=
                ((ContinuousLinearMap.apply ℝ ℂ I).integral_comp_comm hint_conv).symm
            _ = 0 := by simp [hDQ_ext_I]
        have hc_s : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I s := by
          simpa using (Complex.ofRealCLM.hasDerivAt.mul_const I).const_add (x : ℂ)
        have hd_Q : HasFDerivAt (Q_n n) (fderiv ℝ (Q_n n) w) w :=
          ((hQn_cd n).differentiable (by simp) w).hasFDerivAt
        refine (hd_Q.comp_hasDerivAt s hc_s).congr_deriv ?_
        rw [hfd, hDQI]
      have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) (2 * Real.pi + 1) :=
        ⟨by linarith, by linarith [Real.pi_pos]⟩
      have hτ_mem : τ ∈ Ioo (-1 : ℝ) (2 * Real.pi + 1) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      apply Complex.ext
      · obtain ⟨_, _, hξ⟩ := domain_mvt
          (fun u hu ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
            (hderiv_τ u hu)).hasFDerivAt.hasFDerivWithinAt)
          (convex_Ioo (-1) (2 * Real.pi + 1)) h0_mem hτ_mem
        simpa [sub_eq_zero] using hξ
      · obtain ⟨_, _, hξ⟩ := domain_mvt
          (fun u hu ↦ (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u
            (hderiv_τ u hu)).hasFDerivAt.hasFDerivWithinAt)
          (convex_Ioo (-1) (2 * Real.pi + 1)) h0_mem hτ_mem
        simpa [sub_eq_zero] using hξ
    have hQ_ext_bnd : ∀ᵐ z : ℂ ∂volume, ‖Q_ext z‖ ≤ M_Q := by
      filter_upwards [ae_imp_of_ae_restrict hbnd_Q] with z hz
      dsimp [Q_ext]
      by_cases hm : z ∈ (Ωδ : Set ℂ)
      · rw [indicator_of_mem hm]; exact hz (hΩδ_sub_strip hm)
      · rw [indicator_of_notMem hm, norm_zero]; exact hM_Q
    have hQn_bnd : ∀ (n : ℕ) (w : ℂ), ‖Q_n n w‖ ≤ M_Q := by
      intro n w
      have hshift : ∀ᵐ t : ℂ ∂volume, ‖Q_ext (w - t)‖ ≤ M_Q :=
        ((volume : Measure ℂ).measurePreserving_sub_left w).quasiMeasurePreserving.ae hQ_ext_bnd
      have hφ_int : Integrable ((φ n).normed volume) volume :=
        (hφn_cd n).continuous.integrable_of_hasCompactSupport (hφn_cs n)
      calc ‖Q_n n w‖
          = ‖∫ t : ℂ, (φ n).normed volume t • Q_ext (w - t)‖ := by
            simp [Q_n, convolution_def]
        _ ≤ ∫ t : ℂ, ‖(φ n).normed volume t • Q_ext (w - t)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℂ, (φ n).normed volume t * M_Q := by
            refine integral_mono_ae ?_ (hφ_int.mul_const M_Q) ?_
            · obtain ⟨Cφ, hCφ⟩ := (hφn_cd n).continuous.bounded_above_of_compact_support (hφn_cs n)
              have hQg : Integrable (fun t : ℂ ↦ Q_ext (w - t)) volume :=
                (hQ_int.integrable_indicator Ωδ.isOpen.measurableSet).comp_sub_left w
              exact (Integrable.mono' (hQg.norm.const_mul Cφ)
                ((hφn_cd n).continuous.aestronglyMeasurable.smul hQg.aestronglyMeasurable)
                (Eventually.of_forall fun t ↦ by
                  change ‖(φ n).normed volume t • Q_ext (w - t)‖ ≤ Cφ * ‖Q_ext (w - t)‖
                  rw [norm_smul]
                  exact mul_le_mul_of_nonneg_right (hCφ t) (norm_nonneg _))).norm
            · filter_upwards [hshift] with t ht
              rw [norm_smul, Real.norm_of_nonneg ((φ n).nonneg_normed t)]
              exact mul_le_mul_of_nonneg_left ht ((φ n).nonneg_normed t)
        _ = M_Q := by rw [integral_mul_const, (φ n).integral_normed, one_mul]
    have hae_conv : ∀ᵐ w : ℂ ∂volume, Tendsto (fun n ↦ Q_n n w) atTop (𝓝 (Q_ext w)) := by
      have h1 := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ_tend
        (K := 2) (Eventually.of_forall hK_shr)
        (hQ_int.integrable_indicator Ωδ.isOpen.measurableSet).locallyIntegrable
      simpa only [Q_n, convolution_flip] using h1
    have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioo (a₁ + 2 * δ) (a₂ - 2 * δ))).prod
        (volume.restrict (Ioo 0 (2 * Real.pi))),
        Tendsto (fun n ↦ Q_n n ((p.1 : ℂ) + (p.2 : ℂ) * I)) atTop
          (𝓝 (Q ((p.1 : ℂ) + (p.2 : ℂ) * I))) := by
      have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm
          (volume : Measure (ℝ × ℝ)) (volume : Measure ℂ) :=
        Complex.volume_preserving_equiv_real_prod.symm
      have hae_R2 := hmp.quasiMeasurePreserving.ae hae_conv
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      filter_upwards [ae_restrict_of_ae hae_R2,
        ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ⟨x, τ⟩ hlim ⟨hx, hτ⟩
      have hw_Ωδ : ((x : ℂ) + (τ : ℂ) * I) ∈ (Ωδ : Set ℂ) := by
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [add_re, mul_re, ofReal_re, I_re, mul_zero,
          ofReal_im, I_im, mul_one, add_zero, add_im, mul_im, zero_add]
        · linarith [hx.1]
        · linarith [hx.2]
        · linarith [hτ.1]
        · linarith [hτ.2]
      have hsymm : Complex.measurableEquivRealProd.symm (x, τ) = (x : ℂ) + (τ : ℂ) * I := by
        apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]
      rw [hsymm, show Q_ext ((x : ℂ) + (τ : ℂ) * I) = Q ((x : ℂ) + (τ : ℂ) * I) from
        indicator_of_mem hw_Ωδ Q] at hlim
      exact hlim
    have hae_slice := Measure.ae_ae_of_ae_prod hae_prod
    have hae_x_avg : ∀ᵐ (x : ℝ) ∂(volume : Measure ℝ).restrict (Ioo (a₁ + 2 * δ) (a₂ - 2 * δ)),
        Tendsto (fun n ↦ Q_n n (x : ℂ)) atTop (𝓝 (q_avg x)) := by
      filter_upwards [hae_slice, ae_restrict_mem measurableSet_Ioo] with x hx_ae hx_mem
      have hdct : Tendsto
          (fun n ↦ ∫ τ in Ioo 0 (2 * Real.pi), Q_n n ((x : ℂ) + (τ : ℂ) * I)) atTop
          (𝓝 (∫ τ in Ioo 0 (2 * Real.pi), Q ((x : ℂ) + (τ : ℂ) * I))) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_Q)
          (fun n ↦ ((hQn_cd n).continuous.comp (by fun_prop)).aestronglyMeasurable)
          (integrable_const M_Q)
          (fun n ↦ Eventually.of_forall fun τ ↦ hQn_bnd n _) hx_ae
      have hconst_int : ∀ n : ℕ,
          (2 * Real.pi)⁻¹ • ∫ τ in Ioo 0 (2 * Real.pi), Q_n n ((x : ℂ) + (τ : ℂ) * I) =
            Q_n n (x : ℂ) := fun n ↦ by
        have hcongr : ∫ τ in Ioo 0 (2 * Real.pi), Q_n n ((x : ℂ) + (τ : ℂ) * I) =
            ∫ _ in Ioo 0 (2 * Real.pi), Q_n n (x : ℂ) :=
          setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ hQn_const n x hx_mem τ hτ
        rw [hcongr, setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_smul,
          inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
      simpa only [q_avg, hconst_int] using hdct.const_smul (2 * Real.pi)⁻¹
    have hae_avg_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioo (a₁ + 2 * δ) (a₂ - 2 * δ))).prod
        (volume.restrict (Ioo 0 (2 * Real.pi))),
        Tendsto (fun n ↦ Q_n n (p.1 : ℂ)) atTop (𝓝 (q_avg p.1)) :=
      QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst
        (μ := volume.restrict (Ioo (a₁ + 2 * δ) (a₂ - 2 * δ)))
        (ν := volume.restrict (Ioo 0 (2 * Real.pi)))) hae_x_avg
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hae_prod hae_avg_prod
    filter_upwards [hae_prod, hae_avg_prod,
      ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with ⟨x, τ⟩ h1 h2 ⟨hx, hτ⟩
    have h1' : Tendsto (fun n ↦ Q_n n (x : ℂ)) atTop (𝓝 (Q ((x : ℂ) + (τ : ℂ) * I))) :=
      h1.congr fun n ↦ hQn_const n x hx τ hτ
    exact tendsto_nhds_unique h1' h2
  let δ_seq : ℕ → ℝ := fun k ↦ min (1 / 2) ((a₂ - a₁) / (8 * ((k : ℝ) + 1)))
  let Rect_k : ℕ → Set (ℝ × ℝ) := fun k ↦
    Ioo (a₁ + 2 * δ_seq k) (a₂ - 2 * δ_seq k) ×ˢ Ioo 0 (2 * Real.pi)
  have hRect_ae : ∀ k : ℕ, ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict (Rect_k k),
      Q ((p.1 : ℂ) + (p.2 : ℂ) * I) = q_avg p.1 := by
    intro k
    have hpos : 0 < δ_seq k :=
      lt_min (by norm_num) (div_pos (sub_pos.mpr hab) (by positivity))
    have hlt1 : δ_seq k < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hle_gap : δ_seq k ≤ (a₂ - a₁) / (8 * ((k : ℝ) + 1)) := min_le_right _ _
    have hle_div8 : (a₂ - a₁) / (8 * ((k : ℝ) + 1)) ≤ (a₂ - a₁) / 8 :=
      div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hgap : a₁ + 2 * δ_seq k < a₂ - 2 * δ_seq k := by linarith [sub_pos.mpr hab]
    exact hsub_δ hpos hlt1 hgap
  have hcover : Ioo a₁ a₂ ×ˢ Ioo 0 (2 * Real.pi) ⊆ ⋃ k : ℕ, Rect_k k := by
    rintro ⟨x, τ⟩ ⟨hx, hτ⟩
    let ηx : ℝ := min (x - a₁) (a₂ - x)
    have hηx : 0 < ηx := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    obtain ⟨k, hk⟩ := exists_nat_gt ((a₂ - a₁) / (2 * ηx))
    refine mem_iUnion.mpr ⟨k, ?_⟩
    have hδ_lt : 2 * δ_seq k < ηx := by
      have h1 : δ_seq k ≤ (a₂ - a₁) / (8 * ((k : ℝ) + 1)) := min_le_right _ _
      have h2 : (a₂ - a₁) / (2 * ηx) < (k : ℝ) + 1 := by linarith
      have h3 : a₂ - a₁ < ((k : ℝ) + 1) * (2 * ηx) :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ηx)).mp h2
      have hk_pos : 0 < (k : ℝ) + 1 := by positivity
      have h4 : 2 * ((a₂ - a₁) / (8 * ((k : ℝ) + 1))) < ηx := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * ((k : ℝ) + 1))]
        nlinarith [mul_pos hηx hk_pos]
      linarith
    exact ⟨⟨by linarith [min_le_left (x - a₁) (a₂ - x)],
      by linarith [min_le_right (x - a₁) (a₂ - x)]⟩, hτ⟩
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact ae_restrict_of_ae_restrict_of_subset hcover
    ((ae_restrict_iUnion_iff Rect_k _).mpr hRect_ae)

/-- **Polar-PDE $W^{1,2}$ regularity upgrade**: any $h \in \mathcal{H}_j(\mathbb{A}(r_1, r_2),
\mathbb{A}(1, R))$ solving the weak radial and angular optimality equations almost everywhere on
`openAnnulus r₁ r₂` (`-j^2 ≤ c₁`) agrees almost everywhere on `openAnnulus r₁ r₂` with a mapping
`h_rep` that is continuous on `closedAnnulus r₁ r₂` and $C^1$ on `openAnnulus r₁ r₂`. -/
public theorem exists_contDiffOn_rep_of_weak_polar_pde {j : ℕ} {r₁ r₂ R c₁ : ℝ}
    (_hj : 0 < j) (hr₁ : 0 < r₁) (hr : r₁ < r₂) (_hR : 1 < R)
    (_hc₁ : -(j : ℝ) ^ 2 ≤ c₁)
    {h : ℂ → ℂ} (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) r₁ r₂ 1 R)
    (hrad : ∀ᵐ z ∂volume.restrict (openAnnulus r₁ r₂),
      weakRadialDeriv (annulusOpens r₁ r₂) h z =
        (√((j : ℝ) ^ 2 * ‖h z‖ ^ 2 + c₁) / (‖z‖ * ‖h z‖) : ℝ) • h z)
    (hang : ∀ᵐ z ∂volume.restrict (openAnnulus r₁ r₂),
      weakAngularDeriv (annulusOpens r₁ r₂) h z = ((j : ℝ) / ‖z‖ : ℝ) • (I * h z)) :
    ∃ h_rep : ℂ → ℂ,
      ContinuousOn h_rep (closedAnnulus r₁ r₂) ∧
      ContDiffOn ℝ 1 h_rep (openAnnulus r₁ r₂) ∧
      h =ᵐ[volume.restrict (openAnnulus r₁ r₂)] h_rep := by
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with ⟨_, hW12, hmaps, -, -⟩
  set a₁ := Real.log r₁
  set a₂ := Real.log r₂
  have hab : a₁ < a₂ := Real.log_lt_log hr₁ hr
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo a₁ a₂)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let u : ℂ → ℂ := h ∘ Complex.exp
  let Du : ℂ → (ℂ →L[ℝ] ℂ) := fun w ↦
    (weakFDerivPlanar (annulusOpens r₁ r₂) h (Complex.exp w)).comp (fderiv ℝ Complex.exp w)
  let ψ : ℂ → ℂ := fun w ↦ Complex.exp (-(j : ℂ) * w)
  let Q : ℂ → ℂ := fun w ↦ ψ w * u w
  let DQ₀ : ℂ → (ℂ →L[ℝ] ℂ) := fun w ↦
    Complex.reCLM.smulRight (((√((j : ℝ) ^ 2 * ‖u w‖ ^ 2 + c₁) / ‖u w‖ - (j : ℝ)) : ℝ) • Q w)
  have hDu := hasWeakFDerivOn_comp_exp hr₁ hr hW12
  have hDQ_raw := hasWeakFDerivOn_cexp_neg_mul (j := j) hDu
  have hae_ann := hmaps.and (hrad.and hang)
  have hae_strip : ∀ᵐ w ∂(volume : Measure ℂ).restrict (stripSet a₁ a₂),
      u w ∈ closedAnnulus 1 R ∧
      weakRadialDeriv (annulusOpens r₁ r₂) h (Complex.exp w) =
        (√((j : ℝ) ^ 2 * ‖u w‖ ^ 2 + c₁) / (‖Complex.exp w‖ * ‖u w‖) : ℝ) • u w ∧
      weakAngularDeriv (annulusOpens r₁ r₂) h (Complex.exp w) =
        ((j : ℝ) / ‖Complex.exp w‖ : ℝ) • (I * u w) := by
    refine ae_stripSet_of_periodic (fun w ↦ ?_) (ae_strip_of_ae_openAnnulus' hr₁ hr hae_ann)
    dsimp only [u, Function.comp_apply]
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hDQ₀ : TauCeti.HasWeakFDerivOn volume (stripOpens a₁ a₂) Q DQ₀ := by
    refine hDQ_raw.congr_ae_deriv ?_
    filter_upwards [hae_strip] with w ⟨_, hrad_w, hang_w⟩
    have hexp_pos : 0 < Real.exp w.re := Real.exp_pos w.re
    have hDu1 : Du w 1 = (√((j : ℝ) ^ 2 * ‖u w‖ ^ 2 + c₁) / ‖u w‖ : ℝ) • u w := by
      dsimp only [Du]
      rw [weakFDerivPlanar_comp_exp_apply_one, hrad_w, norm_exp, smul_smul]
      congr 1
      field_simp [hexp_pos.ne']
    have hDuI : Du w I = (j : ℝ) • (I * u w) := by
      dsimp only [Du]
      rw [weakFDerivPlanar_comp_exp_apply_I, hang_w, norm_exp, smul_smul,
        mul_div_cancel₀ _ hexp_pos.ne']
    have h1_eq : (((ContinuousLinearMap.mul ℂ ℂ (ψ w)).restrictScalars ℝ).comp (Du w) +
          ((ContinuousLinearMap.id ℂ ℂ).smulRight
            ((-(j : ℂ)) * ψ w * u w)).restrictScalars ℝ) 1 = DQ₀ w 1 := by
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.mul_apply',
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, DQ₀,
        Complex.reCLM_apply, one_re, one_smul, hDu1, Complex.real_smul]
      dsimp only [Q]
      push_cast; ring
    have hI_eq : (((ContinuousLinearMap.mul ℂ ℂ (ψ w)).restrictScalars ℝ).comp (Du w) +
          ((ContinuousLinearMap.id ℂ ℂ).smulRight
            ((-(j : ℂ)) * ψ w * u w)).restrictScalars ℝ) I = DQ₀ w I := by
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.mul_apply',
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, DQ₀,
        Complex.reCLM_apply, I_re, zero_smul, hDuI, Complex.real_smul]
      push_cast; ring
    ext v
    have hv : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
    rw [hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1_eq, hI_eq]
  let M_Q : ℝ := (r₁⁻¹) ^ j * R
  have hM_Q_nn : 0 ≤ M_Q := by dsimp [M_Q]; positivity
  have hbnd_Q : ∀ᵐ w ∂(volume : Measure ℂ).restrict (stripSet a₁ a₂), ‖Q w‖ ≤ M_Q := by
    filter_upwards [hae_strip, ae_restrict_mem (isOpen_stripSet a₁ a₂).measurableSet]
      with w ⟨hu_mem, _, _⟩ hw
    rw [mem_stripSet] at hw
    have hexp_le : Real.exp (-(j : ℝ) * w.re) ≤ (r₁⁻¹) ^ j := by
      have h1 : -(j : ℝ) * w.re ≤ (j : ℝ) * (-a₁) := by
        have : -w.re ≤ -a₁ := neg_le_neg hw.1.le
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      calc Real.exp (-(j : ℝ) * w.re) ≤ Real.exp ((j : ℝ) * (-a₁)) := Real.exp_le_exp.mpr h1
        _ = (Real.exp (-a₁)) ^ j := Real.exp_nat_mul (-a₁) j
        _ = (r₁⁻¹) ^ j := by rw [Real.exp_neg, Real.exp_log hr₁]
    have hψ_norm : ‖ψ w‖ = Real.exp (-(j : ℝ) * w.re) := by
      dsimp [ψ]; rw [norm_exp]; simp
    dsimp [Q, M_Q]
    rw [norm_mul, hψ_norm]
    exact mul_le_mul hexp_le (mem_closedAnnulus.mp hu_mem).2 (norm_nonneg _) (by positivity)
  let q_avg : ℝ → ℂ := fun x ↦
    (2 * Real.pi)⁻¹ • ∫ τ in Ioo 0 (2 * Real.pi), Q ((x : ℂ) + (τ : ℂ) * I)
  have hQ_eq_avg : ∀ᵐ p ∂((volume : Measure ℝ).restrict (Ioo a₁ a₂)).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))),
      Q ((p.1 : ℂ) + (p.2 : ℂ) * I) = q_avg p.1 :=
    ae_eq_vertical_avg_of_weakDeriv_I_zero hab hM_Q_nn hDQ₀
      (fun w ↦ by simp [DQ₀]) hbnd_Q
  have hQ_prod_int : Integrable (fun p : ℝ × ℝ ↦ Q ((p.1 : ℂ) + (p.2 : ℂ) * I))
      (((volume : Measure ℝ).restrict (Ioo a₁ a₂)).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))) := by
    have hu_Lp := memLp_comp_exp_strip' hr₁ hr hW12.1
    have hψ_cont : Continuous fun p : ℝ × ℝ ↦ ψ ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
      dsimp [ψ]; fun_prop
    have hQ_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Q ((p.1 : ℂ) + (p.2 : ℂ) * I))
        (((volume : Measure ℝ).restrict (Ioo a₁ a₂)).prod
          ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi)))) :=
      hψ_cont.aestronglyMeasurable.mul hu_Lp.aestronglyMeasurable
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hQ_meas ⊢
    have hc_int : IntegrableOn (fun _ : ℝ × ℝ ↦ M_Q)
        (Ioo a₁ a₂ ×ˢ Ioo 0 (2 * Real.pi)) volume := by
      refine integrableOn_const ?_
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    refine Integrable.mono' hc_int hQ_meas ?_
    have hu_m := ae_strip_of_ae_openAnnulus' hr₁ hr hmaps
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hu_m
    filter_upwards [hu_m, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
      with ⟨x, τ⟩ hu_mem ⟨hx, _⟩
    have hexp_le : Real.exp (-(j : ℝ) * x) ≤ (r₁⁻¹) ^ j := by
      have h1 : -(j : ℝ) * x ≤ (j : ℝ) * (-a₁) := by nlinarith [hx.1, Nat.cast_nonneg (α := ℝ) j]
      calc Real.exp (-(j : ℝ) * x) ≤ Real.exp ((j : ℝ) * (-a₁)) := Real.exp_le_exp.mpr h1
        _ = (r₁⁻¹) ^ j := by rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log hr₁]
    dsimp [Q, ψ, u, M_Q]
    have hre : (-(j : ℂ) * ((x : ℂ) + (τ : ℂ) * I)).re = -(j : ℝ) * x := by simp [mul_re]
    rw [norm_mul, norm_exp, hre]
    exact mul_le_mul hexp_le (mem_closedAnnulus.mp hu_mem).2 (norm_nonneg _) (by positivity)
  have hq_avg_int : IntegrableOn q_avg (Ioo a₁ a₂) volume :=
    (hQ_prod_int.integral_prod_left).smul (2 * Real.pi)⁻¹
  have hq_avg_norm : ∀ᵐ x ∂volume.restrict (Ioo a₁ a₂),
      1 ≤ Real.exp ((j : ℝ) * x) * ‖q_avg x‖ ∧ Real.exp ((j : ℝ) * x) * ‖q_avg x‖ ≤ R := by
    have hu_m := ae_strip_of_ae_openAnnulus' hr₁ hr hmaps
    have hboth := Measure.ae_ae_of_ae_prod (hQ_eq_avg.and hu_m)
    filter_upwards [hboth] with x hx_ae
    have hne_zero : volume.restrict (Ioo 0 (2 * Real.pi)) ≠ 0 := by
      simp [Measure.restrict_eq_zero, Real.volume_Ioo, Real.pi_pos]
    have : NeBot (ae (volume.restrict (Ioo 0 (2 * Real.pi)))) := ae_neBot.mpr hne_zero
    obtain ⟨τ, hQτ, huτ⟩ := hx_ae.exists
    have hnorm_u : ‖u ((x : ℂ) + (τ : ℂ) * I)‖ = Real.exp ((j : ℝ) * x) * ‖q_avg x‖ := by
      have h1 : u ((x : ℂ) + (τ : ℂ) * I) =
          Complex.exp ((j : ℂ) * ((x : ℂ) + (τ : ℂ) * I)) * Q ((x : ℂ) + (τ : ℂ) * I) := by
        dsimp [Q, ψ]; rw [← mul_assoc, ← Complex.exp_add]; simp
      rw [h1, hQτ, norm_mul, norm_exp]
      simp [mul_re]
    rw [← hnorm_u]
    exact mem_closedAnnulus.mp huτ
  let q_avg' : ℝ → ℂ := fun x ↦
    ((√((j : ℝ) ^ 2 * (Real.exp ((j : ℝ) * x) * ‖q_avg x‖) ^ 2 + c₁) /
      (Real.exp ((j : ℝ) * x) * ‖q_avg x‖) - (j : ℝ)) : ℝ) • q_avg x
  have hq_avg'_int : IntegrableOn q_avg' (Ioo a₁ a₂) volume := by
    let C_d : ℝ := √((j : ℝ) ^ 2 * R ^ 2 + |c₁|) + (j : ℝ)
    have hmeas : AEStronglyMeasurable q_avg' (volume.restrict (Ioo a₁ a₂)) := by
      have hm_rad : AEMeasurable (fun x : ℝ ↦ Real.exp ((j : ℝ) * x) * ‖q_avg x‖)
          (volume.restrict (Ioo a₁ a₂)) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aemeasurable).mul
          hq_avg_int.aestronglyMeasurable.norm.aemeasurable
      have hroot_cont : Continuous (fun s : ℝ ↦ √((j : ℝ) ^ 2 * s ^ 2 + c₁)) :=
        Real.continuous_sqrt.comp ((continuous_const.mul (continuous_pow 2)).add continuous_const)
      have hm_sc : AEMeasurable (fun x : ℝ ↦
          √((j : ℝ) ^ 2 * (Real.exp ((j : ℝ) * x) * ‖q_avg x‖) ^ 2 + c₁) /
            (Real.exp ((j : ℝ) * x) * ‖q_avg x‖) - (j : ℝ))
          (volume.restrict (Ioo a₁ a₂)) :=
        ((hroot_cont.measurable.comp_aemeasurable hm_rad).div hm_rad).sub aemeasurable_const
      exact hm_sc.aestronglyMeasurable.smul hq_avg_int.aestronglyMeasurable
    refine Integrable.mono' (hq_avg_int.norm.const_mul C_d) hmeas ?_
    filter_upwards [hq_avg_norm] with x ⟨hlo, hhi⟩
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hrad_le : √((j : ℝ) ^ 2 * (Real.exp ((j : ℝ) * x) * ‖q_avg x‖) ^ 2 + c₁) /
        (Real.exp ((j : ℝ) * x) * ‖q_avg x‖) ≤ √((j : ℝ) ^ 2 * R ^ 2 + |c₁|) := by
      rw [div_le_iff₀ (zero_lt_one.trans_le hlo)]
      calc √((j : ℝ) ^ 2 * (Real.exp ((j : ℝ) * x) * ‖q_avg x‖) ^ 2 + c₁)
          ≤ √((j : ℝ) ^ 2 * R ^ 2 + |c₁|) := by
            apply Real.sqrt_le_sqrt
            have hsq : (Real.exp ((j : ℝ) * x) * ‖q_avg x‖) ^ 2 ≤ R ^ 2 :=
              sq_le_sq' (by linarith) hhi
            nlinarith [le_abs_self c₁]
        _ = √((j : ℝ) ^ 2 * R ^ 2 + |c₁|) * 1 := (mul_one _).symm
        _ ≤ √((j : ℝ) ^ 2 * R ^ 2 + |c₁|) * (Real.exp ((j : ℝ) * x) * ‖q_avg x‖) :=
            mul_le_mul_of_nonneg_left hlo (Real.sqrt_nonneg _)
    rw [abs_le]
    dsimp [C_d]
    constructor
    · linarith [div_nonneg (Real.sqrt_nonneg ((j : ℝ) ^ 2 *
        (Real.exp ((j : ℝ) * x) * ‖q_avg x‖) ^ 2 + c₁)) (zero_lt_one.trans_le hlo).le,
        Real.sqrt_nonneg ((j : ℝ) ^ 2 * R ^ 2 + |c₁|)]
    · linarith [Nat.cast_nonneg (α := ℝ) j]
  have hDQ₀_eq_avg' : ∀ᵐ p ∂((volume : Measure ℝ).restrict (Ioo a₁ a₂)).prod
        ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))),
      DQ₀ ((p.1 : ℂ) + (p.2 : ℂ) * I) 1 = q_avg' p.1 := by
    filter_upwards [hQ_eq_avg] with ⟨x, τ⟩ hQ_eq
    have hnorm_u : ‖u ((x : ℂ) + (τ : ℂ) * I)‖ = Real.exp ((j : ℝ) * x) * ‖q_avg x‖ := by
      have h1 : u ((x : ℂ) + (τ : ℂ) * I) =
          Complex.exp ((j : ℂ) * ((x : ℂ) + (τ : ℂ) * I)) * Q ((x : ℂ) + (τ : ℂ) * I) := by
        dsimp [Q, ψ]; rw [← mul_assoc, ← Complex.exp_add]; simp
      rw [h1, hQ_eq, norm_mul, norm_exp]
      simp [mul_re]
    simp [DQ₀, q_avg', hQ_eq, hnorm_u]
  have hweak_1d : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a₁ a₂, isOpen_Ioo⟩ q_avg q_avg' 1 := by
    refine (TauCeti.hasWeakLineDerivOn_iff hq_avg_int.locallyIntegrableOn
      hq_avg'_int.locallyIntegrableOn).mpr fun φ hφ hφc hφs ↦ ?_
    let β₀ : ContDiffBump Real.pi :=
      ⟨Real.pi / 4, Real.pi / 2, by positivity, by linarith [Real.pi_pos]⟩
    let η : ℝ → ℝ := β₀.normed (volume : Measure ℝ)
    have hη_cd : ContDiff ℝ ∞ η := β₀.contDiff_normed
    have hη_cs : HasCompactSupport η := β₀.hasCompactSupport_normed
    have hη_supp : tsupport η ⊆ Ioo 0 (2 * Real.pi) := by
      rw [β₀.tsupport_normed_eq, Real.closedBall_eq_Icc]
      intro t ht
      dsimp [β₀] at ht
      exact ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
    have hη_int1 : ∫ τ in Ioo 0 (2 * Real.pi), η τ = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦
        image_eq_zero_of_notMem_tsupport (fun hm ↦ hτ (hη_supp hm)), β₀.integral_normed]
    let G : ℂ → ℝ := fun w ↦ φ w.re * η w.im
    have hG_cd : ContDiff ℝ ∞ G := (hφ.comp reCLM.contDiff).mul (hη_cd.comp imCLM.contDiff)
    let K : Set ℂ := Complex.equivRealProdCLM ⁻¹' (tsupport φ ×ˢ tsupport η)
    have hK_cpt : IsCompact K :=
      Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
        (hφc.isCompact.prod hη_cs.isCompact)
    have hG_supp : tsupport G ⊆ K := by
      refine closure_minimal (fun w hw ↦ ?_) hK_cpt.isClosed
      by_contra hnot
      simp only [K, mem_preimage, Complex.equivRealProdCLM_apply, mem_prod, not_and_or] at hnot
      rcases hnot with h1 | h2
      · exact hw (by simp [G, image_eq_zero_of_notMem_tsupport h1])
      · exact hw (by simp [G, image_eq_zero_of_notMem_tsupport h2])
    have hG_cs : HasCompactSupport G := hK_cpt.of_isClosed_subset (isClosed_tsupport G) hG_supp
    have hG_strip : tsupport G ⊆ stripSet a₁ a₂ :=
      hG_supp.trans fun w hw ↦ hφs (mem_prod.mp hw).1
    have hG_line1 : ∀ w : ℂ, lineDeriv ℝ G w 1 = deriv φ w.re * η w.im := fun w ↦ by
      have hre_d : HasDerivAt (fun t : ℝ ↦ w.re + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add w.re
      have hφd : HasDerivAt φ (deriv φ w.re) (w.re + 0) := by
        rw [add_zero]; exact ((hφ.of_le (by simp)).differentiable one_ne_zero w.re).hasDerivAt
      have hd : HasDerivAt (fun t : ℝ ↦ G (w + t • (1 : ℂ))) (deriv φ w.re * η w.im) 0 := by
        have heq : (fun t : ℝ ↦ G (w + t • (1 : ℂ))) = fun t : ℝ ↦ φ (w.re + t) * η w.im := by
          ext t; simp [G, real_smul]
        rw [heq]
        simpa using (hφd.comp 0 hre_d).mul_const (η w.im)
      exact hd.deriv
    have hpair := (hDQ₀.hasWeakLineDerivOn 1).integral_lineDeriv_smul_eq_neg_integral_smul
      ⟨G, hG_cd, hG_cs, hG_strip⟩
    let S₀ : Set ℂ := stripSet a₁ a₂ ∩ {w : ℂ | 0 < w.im ∧ w.im < 2 * Real.pi}
    have hrect_int : ∀ (f2 : ℂ → ℂ) (f1 : ℝ → ℂ) (ψx : ℝ → ℝ),
        tsupport ψx ⊆ Ioo a₁ a₂ →
        (∀ w ∉ S₀, ψx w.re * η w.im = 0) →
        (∀ᵐ p ∂((volume : Measure ℝ).restrict (Ioo a₁ a₂)).prod
            ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))),
          f2 ((p.1 : ℂ) + (p.2 : ℂ) * I) = f1 p.1) →
        (∫ w : ℂ, (ψx w.re * η w.im) • f2 w) = ∫ x : ℝ, ψx x • f1 x := by
      intro f2 f1 ψx hψxs hout hae_f
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S₀)
        fun w hw ↦ by rw [hout w hw, zero_smul]]
      have hpre : Complex.measurableEquivRealProd ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo 0 (2 * Real.pi)) = S₀ := by
        ext w; simp [S₀, mem_prod, mem_Ioo, mem_stripSet]
      let g_rect : ℝ × ℝ → ℂ := fun p ↦ (ψx p.1 * η p.2) • f2 ((p.1 : ℂ) + (p.2 : ℂ) * I)
      have hcongr_pre :
          ∫ w in Complex.measurableEquivRealProd ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo 0 (2 * Real.pi)),
            (ψx w.re * η w.im) • f2 w =
          ∫ w in Complex.measurableEquivRealProd ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo 0 (2 * Real.pi)),
            g_rect (Complex.measurableEquivRealProd w) :=
        setIntegral_congr_fun
          (Complex.measurableEquivRealProd.measurable (measurableSet_Ioo.prod measurableSet_Ioo))
          fun w _ ↦ by simp [g_rect, Complex.measurableEquivRealProd_apply, re_add_im]
      have hemb :
          ∫ w in Complex.measurableEquivRealProd ⁻¹' (Ioo a₁ a₂ ×ˢ Ioo 0 (2 * Real.pi)),
            g_rect (Complex.measurableEquivRealProd w) =
          ∫ p in Ioo a₁ a₂ ×ˢ Ioo 0 (2 * Real.pi), g_rect p :=
        Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
          Complex.measurableEquivRealProd.measurableEmbedding g_rect
          (Ioo a₁ a₂ ×ˢ Ioo 0 (2 * Real.pi))
      rw [← hpre, hcongr_pre, hemb]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hae_f
      have hae_rect : ∀ᵐ p ∂volume.restrict (Ioo a₁ a₂ ×ˢ Ioo 0 (2 * Real.pi)),
          g_rect p = ((ψx p.1 • f1 p.1) * (η p.2 : ℂ)) :=
        hae_f.mono fun p hp ↦ by
          simp only [g_rect, hp, Complex.real_smul, ofReal_mul]; ring
      have hη_c : ∫ y in Ioo 0 (2 * Real.pi), (η y : ℂ) = 1 := by
        have hη_i : IntegrableOn η (Ioo 0 (2 * Real.pi)) (volume : Measure ℝ) :=
          (hη_cd.continuous.integrable_of_hasCompactSupport hη_cs).integrableOn
        simpa [hη_int1] using (Complex.ofRealCLM.integral_comp_comm hη_i)
      rw [integral_congr_ae hae_rect,
        Measure.volume_eq_prod (α := ℝ) (β := ℝ), ← Measure.prod_restrict,
        integral_prod_mul (fun x : ℝ ↦ ψx x • f1 x) (fun τ : ℝ ↦ (η τ : ℂ)),
        hη_c, mul_one]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hψxs hm)), zero_smul]
    have hdφ_s : tsupport (deriv φ) ⊆ Ioo a₁ a₂ := tsupport_deriv_subset.trans hφs
    have hout1 : ∀ w ∉ S₀, deriv φ w.re * η w.im = 0 := fun w hw ↦ by
      by_contra hne
      rcases mul_ne_zero_iff.mp hne with ⟨h1, h2⟩
      exact hw ⟨hdφ_s (subset_tsupport _ h1), hη_supp (subset_tsupport _ h2)⟩
    have hout2 : ∀ w ∉ S₀, φ w.re * η w.im = 0 := fun w hw ↦ by
      by_contra hne
      rcases mul_ne_zero_iff.mp hne with ⟨h1, h2⟩
      exact hw ⟨hφs (subset_tsupport _ h1), hη_supp (subset_tsupport _ h2)⟩
    have hL_eq : (∫ w : ℂ, lineDeriv ℝ G w 1 • Q w) =
        ∫ x : ℝ, lineDeriv ℝ φ x 1 • q_avg x := by
      simp_rw [hG_line1]
      rw [hrect_int Q q_avg (deriv φ) hdφ_s hout1 hQ_eq_avg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hld : lineDeriv ℝ φ x 1 = deriv φ x := by
        have hφd : HasDerivAt φ (deriv φ x) (x + 0) := by
          rw [add_zero]; exact ((hφ.of_le (by simp)).differentiable one_ne_zero x).hasDerivAt
        have hd : HasDerivAt (fun t : ℝ ↦ φ (x + t • (1 : ℝ))) (deriv φ x) 0 := by
          simpa [Function.comp_def, smul_eq_mul, mul_one] using
            hφd.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add x)
        exact hd.deriv
      rw [hld]
    have hR_eq : (∫ w : ℂ, G w • DQ₀ w 1) = ∫ x : ℝ, φ x • q_avg' x :=
      hrect_int (fun w ↦ DQ₀ w 1) q_avg' φ hφs hout2 hDQ₀_eq_avg'
    rw [← hL_eq, ← hR_eq]
    exact hpair
  obtain ⟨q_rep, hq_rep_cont, hq_rep_ae⟩ := hweak_1d.exists_continuousOn_ae_eq hq_avg'_int
  have hq_rep_bnd : ∀ x ∈ Icc a₁ a₂,
      1 ≤ Real.exp ((j : ℝ) * x) * ‖q_rep x‖ ∧ Real.exp ((j : ℝ) * x) * ‖q_rep x‖ ≤ R := by
    let F_rad : ℝ → ℝ := fun x ↦ Real.exp ((j : ℝ) * x) * ‖q_rep x‖
    have hF_cont : ContinuousOn F_rad (Icc a₁ a₂) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        hq_rep_cont.norm
    have hF_open : MapsTo F_rad (Ioo a₁ a₂) (Icc 1 R) :=
      mapsTo_open_of_ae_of_continuousOn isOpen_Ioo isClosed_Icc
        (hF_cont.mono Ioo_subset_Icc_self)
        (by filter_upwards [hq_avg_norm, hq_rep_ae] with x hx heq
            dsimp [F_rad]; rwa [← heq])
    have hF_cl : MapsTo F_rad (Icc a₁ a₂) (Icc 1 R) := by
      rw [← closure_Ioo hab.ne] at hF_cont ⊢
      exact (hF_open.closure_of_continuousOn hF_cont).mono_right isClosed_Icc.closure_eq.subset
    intro x hx
    exact hF_cl hx
  let q_rep' : ℝ → ℂ := fun x ↦
    ((√((j : ℝ) ^ 2 * (Real.exp ((j : ℝ) * x) * ‖q_rep x‖) ^ 2 + c₁) /
      (Real.exp ((j : ℝ) * x) * ‖q_rep x‖) - (j : ℝ)) : ℝ) • q_rep x
  have hq_rep'_cont : ContinuousOn q_rep' (Ioo a₁ a₂) := by
    have hrad_c : ContinuousOn (fun x : ℝ ↦ Real.exp ((j : ℝ) * x) * ‖q_rep x‖) (Ioo a₁ a₂) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hq_rep_cont.mono Ioo_subset_Icc_self).norm
    have hsc_c : ContinuousOn (fun x : ℝ ↦
        √((j : ℝ) ^ 2 * (Real.exp ((j : ℝ) * x) * ‖q_rep x‖) ^ 2 + c₁) /
          (Real.exp ((j : ℝ) * x) * ‖q_rep x‖) - (j : ℝ)) (Ioo a₁ a₂) :=
      ((ContinuousOn.sqrt ((continuousOn_const.mul (hrad_c.pow 2)).add continuousOn_const)).div
        hrad_c fun x hx ↦ (zero_lt_one.trans_le (hq_rep_bnd x (Ioo_subset_Icc_self hx)).1).ne').sub
        continuousOn_const
    exact hsc_c.smul (hq_rep_cont.mono Ioo_subset_Icc_self)
  have hweak_rep_fderiv : TauCeti.HasWeakFDerivOn volume ⟨Ioo a₁ a₂, isOpen_Ioo⟩ q_rep
      (fun x ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (q_rep' x)) := by
    have hline : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a₁ a₂, isOpen_Ioo⟩ q_rep q_rep' 1 :=
      (hweak_1d.congr_ae hq_rep_ae).congr_ae_deriv
        (hq_rep_ae.mono fun x hx ↦ by dsimp [q_avg', q_rep']; rw [hx])
    refine TauCeti.hasWeakFDerivOn_iff.mpr fun v ↦ ?_
    have hv := hline.smul_direction (c := v)
    rw [smul_eq_mul, mul_one] at hv
    exact hv.congr_ae_deriv
      (Eventually.of_forall fun x ↦ by simp [Pi.smul_apply, Complex.real_smul])
  have hq_rep_cd : ContDiffOn ℝ 1 q_rep (Ioo a₁ a₂) := by
    have hU_cd : ContDiffOn ℝ (0 : ℕ∞)
        (fun x ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (q_rep' x))
        (⟨Ioo a₁ a₂, isOpen_Ioo⟩ : Opens ℝ) :=
      contDiffOn_zero.mpr ((ContinuousLinearMap.smulRightL ℝ ℝ ℂ
        (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn hq_rep'_cont)
    simpa using hweak_rep_fderiv.contDiffOn_succ (hq_rep_cont.mono Ioo_subset_Icc_self) hU_cd
  let h_rep : ℂ → ℂ := fun z ↦ q_rep (Real.log ‖z‖) * z ^ j
  have hlog_maps_cl : MapsTo (fun z : ℂ ↦ Real.log ‖z‖) (closedAnnulus r₁ r₂) (Icc a₁ a₂) := by
    intro z hz
    rcases mem_closedAnnulus.mp hz with ⟨hz1, hz2⟩
    exact ⟨Real.log_le_log hr₁ hz1, Real.log_le_log (lt_of_lt_of_le hr₁ hz1) hz2⟩
  have hlog_maps_op : MapsTo (fun z : ℂ ↦ Real.log ‖z‖) (openAnnulus r₁ r₂) (Ioo a₁ a₂) := by
    intro z hz
    rcases mem_openAnnulus.mp hz with ⟨hz1, hz2⟩
    exact ⟨Real.log_lt_log hr₁ hz1, Real.log_lt_log (lt_trans hr₁ hz1) hz2⟩
  have hh_rep_cont : ContinuousOn h_rep (closedAnnulus r₁ r₂) := by
    have hlog_c : ContinuousOn (fun z : ℂ ↦ Real.log ‖z‖) (closedAnnulus r₁ r₂) :=
      Real.continuousOn_log.comp continuous_norm.continuousOn fun z hz ↦
        (lt_of_lt_of_le hr₁ (mem_closedAnnulus.mp hz).1).ne'
    exact (hq_rep_cont.comp hlog_c hlog_maps_cl).mul (continuousOn_id.pow j)
  have hh_rep_cd : ContDiffOn ℝ 1 h_rep (openAnnulus r₁ r₂) := by
    have hlog_cd : ContDiffOn ℝ 1 (fun z : ℂ ↦ Real.log ‖z‖) (openAnnulus r₁ r₂) := fun z hz ↦ by
      have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus hr₁.le hz
      have h1 : ContDiffAt ℝ 1 (fun ζ : ℂ ↦ ‖ζ‖) z := (contDiffAt_norm ℝ hz_ne).of_le le_top
      exact ((Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hz_ne)).comp z h1).contDiffWithinAt
    exact (hq_rep_cd.comp hlog_cd hlog_maps_op).mul
      (((contDiff_id (𝕜 := ℂ)).pow j).restrict_scalars ℝ).contDiffOn
  have hh_ae_rep : h =ᵐ[volume.restrict (openAnnulus r₁ r₂)] h_rep := by
    refine ae_openAnnulus_of_ae_strip_eq hr₁ hr hW12.1.aestronglyMeasurable
      (hh_rep_cd.continuousOn.aestronglyMeasurable (isOpen_openAnnulus r₁ r₂).measurableSet) ?_
    have hq_prod_ae : ∀ᵐ p ∂((volume : Measure ℝ).restrict (Ioo a₁ a₂)).prod
          ((volume : Measure ℝ).restrict (Ioo 0 (2 * Real.pi))),
        q_avg p.1 = q_rep p.1 :=
      QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst
        (μ := volume.restrict (Ioo a₁ a₂))
        (ν := volume.restrict (Ioo 0 (2 * Real.pi)))) hq_rep_ae
    filter_upwards [hQ_eq_avg, hq_prod_ae] with ⟨x, τ⟩ hQ_eq hq_eq
    have hexp_pow : (Complex.exp ((x : ℂ) + (τ : ℂ) * I)) ^ j =
        Complex.exp ((j : ℂ) * ((x : ℂ) + (τ : ℂ) * I)) := by
      rw [← Complex.exp_nat_mul]
    have hu_eq : h (Complex.exp ((x : ℂ) + (τ : ℂ) * I)) =
        Q ((x : ℂ) + (τ : ℂ) * I) * (Complex.exp ((x : ℂ) + (τ : ℂ) * I)) ^ j := by
      dsimp [Q, ψ, u]
      rw [hexp_pow, mul_comm (Complex.exp _) (h _), mul_assoc, ← Complex.exp_add]
      simp
    rw [hu_eq, hQ_eq, hq_eq]
    dsimp [h_rep]
    rw [norm_exp_strip, Real.log_exp]
  exact ⟨h_rep, hh_rep_cont, hh_rep_cd, hh_ae_rep⟩

end PolarPDESobolevRigidity

end Papers.arxiv_2405_08902

end
