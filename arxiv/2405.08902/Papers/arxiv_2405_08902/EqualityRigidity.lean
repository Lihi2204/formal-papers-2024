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

public import Papers.arxiv_2405_08902.PolarSobolevRigidity

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Equality Rigidity Up to Rotation (`\subsection{The equality part}`)

This module formalizes Section 4.3 (`\subsection{The equality part}`) of David Kalaj,
*Minimization of Dirichlet energy of $j$-degree mappings between annuli*
(`arXiv:2405.08902v2`), establishing unconditional $W^{1,2}$ rotational uniqueness over
$\mathcal{H}_j(\mathbb{A}, \mathbb{B})$ without assuming classical continuity or $C^1$ regularity
on the minimizer $h$:

* Any Sobolev mapping $h \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$ attaining the
  minimum Dirichlet energy under the degree-$j$ Nitsche bound (`generalNitscheBound j r R`)
  agrees almost everywhere on $\mathbb{A}(1, r)$ with $e^{i\theta} g^\circ(z)$ for some
  $\theta \in \mathbb{R}$ across all three sub-regimes: conformal ($R = r^j$, $c_1 = 0$),
  elastic ($r^j < R$, $c_1 > 0$), and non-elastic ($R < r^j$, $-j^2 \le c_1 < 0$).
* Any Sobolev mapping $h \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$ attaining the
  minimum Dirichlet energy below the degree-$j$ Nitsche bound (`¬ generalNitscheBound j r R`)
  agrees almost everywhere on $\mathbb{A}(1, r)$ with $e^{i\theta} g^\diamond(r_\circ z / r)$
  for some $\theta \in \mathbb{R}$.
* When $h$ is additionally continuous on the closed annulus, almost-everywhere equality upgrades
  immediately to pointwise `EqOn` on `closedAnnulus` (with no $C^1$ hypothesis).

## Main declarations

* `Papers.arxiv_2405_08902.ae_eq_rotate_stationaryHarmonicMap_of_conformal`,
  `Papers.arxiv_2405_08902.eqOn_rotate_stationaryHarmonicMap_of_conformal`: conformal
  uniqueness up to rotation ($R = r^j$).
* `Papers.arxiv_2405_08902.ae_eq_rotate_stationaryHarmonicMap_of_generalNitscheBound`,
  `Papers.arxiv_2405_08902.eqOn_rotate_stationaryHarmonicMap_of_generalNitscheBound`:
  uniqueness up to rotation under `generalNitscheBound j r R`.
* `Papers.arxiv_2405_08902.ae_eq_rotate_squeezingHarmonicMap_of_not_generalNitscheBound`,
  `Papers.arxiv_2405_08902.eqOn_rotate_squeezingHarmonicMap_of_not_generalNitscheBound`,
  `Papers.arxiv_2405_08902.ae_eq_rotate_unitSqueezingHarmonicMap_of_not_generalNitscheBound`,
  `Papers.arxiv_2405_08902.eqOn_rotate_unitSqueezingHarmonicMap_of_not_generalNitscheBound`:
  uniqueness up to rotation below `generalNitscheBound j r R`.

## Source correspondence

Corresponds to `arXiv:2405.08902v2` (`DegreeJEnergy.tex`), Section 4.3 (lines 455–460) and the
uniqueness clauses of Theorem 1.1 (`\label{theoj}`, lines 196–202).

## Formalization Notes

* Section 4.3, `\label{beta1}` (`arXiv:2405.08902v2`, line 457): writes
  $\beta G(t) \phi'(\tau) / r = G'(t)$ with $r$ instead of the radial variable $t = |z|$, and
  writes $\sqrt{G(t)^2 + c_1} / (j G(t))$ omitting $j^2$ inside the radical (disproved in
  `Papers.arxiv_2405_08902.not_nonelasticBeta_eq_paper_beta1`). Both are corrected here using
  radial variable $t = \|z\|$ and $\sqrt{j^2 G(t)^2 + c_1} / (j G(t))$.
-/

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2405_08902

open Complex

section EqualityRigidity

private lemma eqOn_closedAnnulus_of_ae_eq {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂)
    {f g : ℂ → ℂ} (hf : ContinuousOn f (closedAnnulus r₁ r₂))
    (hg : ContinuousOn g (closedAnnulus r₁ r₂))
    (hae : f =ᵐ[volume.restrict (openAnnulus r₁ r₂)] g) :
    EqOn f g (closedAnnulus r₁ r₂) := by
  have hop_sub : openAnnulus r₁ r₂ ⊆ closedAnnulus r₁ r₂ := fun _ hz ↦
    mem_closedAnnulus.mpr ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩
  have hmaps0 : MapsTo (fun z ↦ f z - g z) (openAnnulus r₁ r₂) ({0} : Set ℂ) :=
    mapsTo_open_of_ae_of_continuousOn (isOpen_openAnnulus r₁ r₂) isClosed_singleton
      ((hf.sub hg).mono hop_sub)
      (hae.mono fun _ hz ↦ mem_singleton_iff.mpr (sub_eq_zero.mpr hz))
  have hop_eq : EqOn f g (openAnnulus r₁ r₂) := fun _ hz ↦
    sub_eq_zero.mp (mem_singleton_iff.mp (hmaps0 hz))
  rw [← closure_openAnnulus_eq_closedAnnulus hr₁ hr] at hf hg ⊢
  exact hop_eq.of_subset_closure hf hg subset_closure Subset.rfl

private lemma continuousOn_stationaryHarmonicMap_closedAnnulus (j : ℕ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (r R : ℝ) :
    ContinuousOn (stationaryHarmonicMap j r R) (closedAnnulus r₁ r₂) := by
  have hcd : ContDiffOn ℝ 1 (stationaryHarmonicMap j r R) ({0}ᶜ : Set ℂ) := fun z hz ↦
    ((harmonicOnNhd_stationaryHarmonicMap j r R z hz).1.of_le one_le_two).contDiffWithinAt
  refine hcd.continuousOn.mono fun z hz h0 ↦ ?_
  have h1 := (mem_closedAnnulus.mp hz).1
  rw [h0, norm_zero] at h1
  linarith

private lemma continuousOn_det_fderiv {h : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hcd : ContDiffOn ℝ 1 h s) :
    ContinuousOn (fun z ↦ (fderiv ℝ h z).det) s := by
  have hfd_cont := hcd.continuousOn_fderiv_of_isOpen hs le_rfl
  have h1re := Complex.continuous_re.comp_continuousOn
    (hfd_cont.clm_apply (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ (1 : ℂ)) _))
  have hIim := Complex.continuous_im.comp_continuousOn
    (hfd_cont.clm_apply (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ I) _))
  have hIre := Complex.continuous_re.comp_continuousOn
    (hfd_cont.clm_apply (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ I) _))
  have h1im := Complex.continuous_im.comp_continuousOn
    (hfd_cont.clm_apply (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ (1 : ℂ)) _))
  exact ((h1re.mul hIim).sub (hIre.mul h1im)).congr fun z _ ↦ by
    change LinearMap.det (fderiv ℝ h z : ℂ →ₗ[ℝ] ℂ) = _
    rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]

/-- **Section 4.3 (Conformal $W^{1,2}$ equality rigidity, $R = r^j$)**: any Sobolev mapping
$h \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$ with $R = r^j$ attaining the minimum
Dirichlet energy satisfies $h(z) = e^{i\theta} g^\circ(z)$ almost everywhere on `openAnnulus 1 r`
for some $\theta \in \mathbb{R}$, with no classical continuity or $C^1$ assumption on $h$. -/
public theorem ae_eq_rotate_stationaryHarmonicMap_of_conformal {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR_eq : R = r ^ j) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R)
    (hmin : planarDirichletEnergy (openAnnulus 1 r) h =
      planarDirichletEnergy (openAnnulus 1 r) (stationaryHarmonicMap j r R)) :
    ∃ θ : ℝ, h =ᵐ[volume.restrict (openAnnulus 1 r)]
      fun z ↦ Complex.exp ((θ : ℂ) * I) * stationaryHarmonicMap j r R z := by
  have hR : 1 < R := hR_eq ▸ one_lt_pow₀ hr hj.ne'
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with ⟨_, hW12, -, -, -⟩
  have hdet_int := integrableOn_det_weakFDerivPlanar zero_lt_one hr hW12
  have hhs_int := integrableOn_hilbertSchmidtNormSq_weakFDerivPlanar zero_lt_one hr hW12
  have hE_h : planarDirichletEnergy (openAnnulus 1 r) h =
      ∫ z in openAnnulus 1 r,
        hilbertSchmidtNormSq (weakFDerivPlanar (annulusOpens 1 r) h z) := by
    have hO : (⟨interior (openAnnulus 1 r), isOpen_interior⟩ : Opens ℂ) = annulusOpens 1 r :=
      Opens.ext (isOpen_openAnnulus 1 r).interior_eq
    rw [planarDirichletEnergy_def, hO]
    rfl
  have hint_eq : (∫ z in openAnnulus 1 r, 2 * (weakFDerivPlanar (annulusOpens 1 r) h z).det) =
      ∫ z in openAnnulus 1 r,
        hilbertSchmidtNormSq (weakFDerivPlanar (annulusOpens 1 r) h z) := by
    rw [← hE_h, hmin, integral_const_mul]
    have hjac :=
      integral_jacobian_pullback_openAnnulus hh (N := fun _ ↦ (1 : ℝ)) continuousOn_const
    simp only [one_mul, mul_one, Int.cast_natCast] at hjac
    have hid : (∫ s in (1 : ℝ)..R, s) = (R ^ 2 - 1) / 2 := by
      have hder1 : ∀ s ∈ uIcc (1 : ℝ) R, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := fun s _ ↦ by
        convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder1 continuousOn_id.intervalIntegrable]
      ring
    rw [hjac, hid]
    have hE_st := planarDirichletEnergy_stationaryHarmonicMap hj hr hR
    have hc1_zero : stationaryConst j r R = 0 :=
      (stationaryConst_eq_zero_iff hj hr).mpr (Or.inl hR_eq)
    have hnb : generalNitscheBound j r R := by
      rw [generalNitscheBound_iff, hR_eq, zpow_neg, zpow_natCast, mul_comm 2 j, pow_mul]
      have hrj_gt : 1 < r ^ j := one_lt_pow₀ hr hj.ne'
      have hrj_pos : 0 < r ^ j := zero_lt_one.trans hrj_gt
      have hinv : (r ^ j)⁻¹ * (r ^ j) ^ 2 = r ^ j := by
        rw [sq, ← mul_assoc, inv_mul_cancel₀ hrj_pos.ne', one_mul]
      have hinv_le : (r ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hrj_gt.le
      nlinarith
    have hG_int : (∫ t in (1 : ℝ)..r, stationaryRadialProfile j r R t ^ 2 / t) =
        (R ^ 2 - 1) / (2 * (j : ℝ)) := by
      have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
      have hder : ∀ t ∈ uIcc (1 : ℝ) r,
          HasDerivAt (fun s : ℝ ↦ s ^ (2 * j) / (2 * (j : ℝ))) (t ^ (2 * j) / t) t := by
        intro t ht
        rw [uIcc_of_le hr.le] at ht
        have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
        convert ((hasDerivAt_pow (2 * j) t).div_const (2 * (j : ℝ))) using 1
        cases j with
        | zero => omega
        | succ n =>
          have hpow : t ^ (2 * (n + 1)) = t ^ (2 * (n + 1) - 1) * t := by
            rw [← pow_succ]; congr 1
          push_cast; rw [hpow]; field_simp [ht0]
      have hcongr : ∫ t in (1 : ℝ)..r, stationaryRadialProfile j r R t ^ 2 / t =
          ∫ t in (1 : ℝ)..r, t ^ (2 * j) / t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hr.le] at ht
        have ht0 : 0 < t := zero_lt_one.trans_le ht.1
        have hst : stationaryHarmonicMap j r R (t : ℂ) = (t : ℂ) ^ j := by
          rw [hR_eq]; exact stationaryHarmonicMap_conformal hj hr (t : ℂ)
        have hpol :=
          stationaryHarmonicMap_eq_radialDegreeJMap j r R (ofReal_ne_zero.mpr ht0.ne')
        have hnorm_st : ‖stationaryHarmonicMap j r R (t : ℂ)‖ =
            stationaryRadialProfile j r R t := by
          have hG_nn : 0 ≤ stationaryRadialProfile j r R ‖(t : ℂ)‖ := by
            rw [norm_real, Real.norm_of_nonneg ht0.le]
            exact (zero_lt_one.trans_le
              ((stationaryRadialProfile_bijOn_Icc hj hr hR hnb).mapsTo ht).1).le
          rw [hpol, norm_radialDegreeJMap_of_nonneg j (ofReal_ne_zero.mpr ht0.ne') hG_nn,
            norm_real, Real.norm_of_nonneg ht0.le]
        rw [← hnorm_st, hst, norm_pow, norm_real, Real.norm_of_nonneg ht0.le, ← pow_mul,
          mul_comm j 2]
      have hint_cont : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * j) / t) volume 1 r := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hr.le]
        exact (continuousOn_pow (2 * j)).div continuousOn_id fun t ht ↦
          (zero_lt_one.trans_le ht.1).ne'
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_cont, one_pow, hR_eq,
        ← pow_mul, mul_comm j 2]
      ring
    rw [hE_st, hc1_zero, hG_int]
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    field_simp [hj_ne]; ring
  have hae_eq := (integral_eq_iff_of_ae_le (hdet_int.const_mul 2) hhs_int
    (Eventually.of_forall fun _ ↦ two_mul_det_le_hilbertSchmidtNormSq _)).mp hint_eq
  have hcr : ∀ᵐ z ∂volume.restrict (openAnnulus 1 r),
      weakFDerivPlanar (annulusOpens 1 r) h z I =
        I * weakFDerivPlanar (annulusOpens 1 r) h z 1 :=
    hae_eq.mono fun _ hz ↦ (hilbertSchmidtNormSq_eq_two_mul_det_iff _).mp hz.symm
  obtain ⟨θ, hrot⟩ := ae_eq_rotate_pow_of_weak_conformal hj hr hR_eq hh hcr
  refine ⟨θ, hrot.mono fun z hz ↦ ?_⟩
  dsimp only at hz ⊢
  rwa [hR_eq, stationaryHarmonicMap_conformal hj hr z]

/-- **Section 4.3 (Conformal equality rigidity on `closedAnnulus`, $R = r^j$)**: any continuous
mapping $h \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$ with $R = r^j$ attaining the
minimum Dirichlet energy satisfies $h(z) = e^{i\theta} g^\circ(z)$ for some $\theta \in \mathbb{R}$
on `closedAnnulus 1 r`. -/
public theorem eqOn_rotate_stationaryHarmonicMap_of_conformal {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR_eq : R = r ^ j) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R)
    (hcont : ContinuousOn h (closedAnnulus 1 r))
    (hmin : planarDirichletEnergy (openAnnulus 1 r) h =
      planarDirichletEnergy (openAnnulus 1 r) (stationaryHarmonicMap j r R)) :
    ∃ θ : ℝ, EqOn h
      (fun z ↦ Complex.exp ((θ : ℂ) * I) * stationaryHarmonicMap j r R z)
      (closedAnnulus 1 r) := by
  obtain ⟨θ, hae⟩ := ae_eq_rotate_stationaryHarmonicMap_of_conformal hj hr hR_eq hh hmin
  refine ⟨θ, eqOn_closedAnnulus_of_ae_eq zero_le_one hr hcont ?_ hae⟩
  exact continuousOn_const.mul (continuousOn_stationaryHarmonicMap_closedAnnulus j zero_lt_one r R)

private lemma weak_polar_pde_of_nonelastic_minimizer {j : ℕ} {r₁ r₂ r₀ R : ℝ}
    (hj : 0 < j) (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hr₀ : 1 < r₀) (hR : 1 < R)
    (hnb₀ : generalNitscheBound j r₀ R)
    (hc₁_lo : -(j : ℝ) ^ 2 ≤ stationaryConst j r₀ R)
    (hc₁_neg : stationaryConst j r₀ R < 0)
    {h : ℂ → ℂ} (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) r₁ r₂ 1 R)
    (hmin : planarDirichletEnergy (openAnnulus r₁ r₂) h =
      4 * Real.pi * (j : ℝ) ^ 2 *
          (∫ t in (1 : ℝ)..r₀, stationaryRadialProfile j r₀ R t ^ 2 / t) +
        4 * Real.pi * stationaryConst j r₀ R * Real.log r₀ -
        2 * Real.pi * stationaryConst j r₀ R * Real.log (r₂ / r₁)) :
    (∀ᵐ z ∂volume.restrict (openAnnulus r₁ r₂),
      weakRadialDeriv (annulusOpens r₁ r₂) h z =
        (√((j : ℝ) ^ 2 * ‖h z‖ ^ 2 + stationaryConst j r₀ R) / (‖z‖ * ‖h z‖) : ℝ) • h z) ∧
    (∀ᵐ z ∂volume.restrict (openAnnulus r₁ r₂),
      weakAngularDeriv (annulusOpens r₁ r₂) h z = ((j : ℝ) / ‖z‖ : ℝ) • (I * h z)) := by
  set c₁ := stationaryConst j r₀ R
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with ⟨_, hW12, hmaps, -, -⟩
  have hhs_int := integrableOn_hilbertSchmidtNormSq_weakFDerivPlanar hr₁ hr hW12
  obtain ⟨hweak_int, hweak_eq⟩ :=
    integrableOn_and_integral_nonelastic_subgradient hj hr₁ hr hr₀ hR hnb₀ hh
  have hE_h : planarDirichletEnergy (openAnnulus r₁ r₂) h =
      ∫ z in openAnnulus r₁ r₂,
        hilbertSchmidtNormSq (weakFDerivPlanar (annulusOpens r₁ r₂) h z) := by
    have hO : (⟨interior (openAnnulus r₁ r₂), isOpen_interior⟩ : Opens ℂ) =
        annulusOpens r₁ r₂ :=
      Opens.ext (isOpen_openAnnulus r₁ r₂).interior_eq
    rw [planarDirichletEnergy_def, hO]
    rfl
  have hae_le : (fun z ↦ nonelasticNu j c₁ ‖z‖ * (weakAngularDeriv (annulusOpens r₁ r₂) h z /
        h z).im + 2 * nonelasticBeta j c₁ ‖h z‖ * (weakFDerivPlanar (annulusOpens r₁ r₂) h z).det +
        nonelasticMu c₁ ‖z‖) ≤ᵐ[volume.restrict (openAnnulus r₁ r₂)]
      fun z ↦ hilbertSchmidtNormSq (weakFDerivPlanar (annulusOpens r₁ r₂) h z) := by
    filter_upwards [hmaps, ae_restrict_mem (isOpen_openAnnulus r₁ r₂).measurableSet] with z hzm hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (ne_zero_of_mem_openAnnulus hr₁.le hz)
    have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hzn.le, div_self hzn.ne']
    rw [weakAngularDeriv_def]
    exact nonelastic_subgradient_le_hilbertSchmidtNormSq hj hc₁_lo hc₁_neg hzn hu
      (mem_closedAnnulus.mp hzm).1 _
  have hae_eq := (integral_eq_iff_of_ae_le hweak_int hhs_int hae_le).mp
    (hweak_eq.trans (hmin.symm.trans hE_h))
  have hae_both : ∀ᵐ z ∂volume.restrict (openAnnulus r₁ r₂),
      weakRadialDeriv (annulusOpens r₁ r₂) h z =
        (√((j : ℝ) ^ 2 * ‖h z‖ ^ 2 + c₁) / (‖z‖ * ‖h z‖) : ℝ) • h z ∧
      weakAngularDeriv (annulusOpens r₁ r₂) h z = ((j : ℝ) / ‖z‖ : ℝ) • (I * h z) := by
    filter_upwards [hae_eq, hmaps, ae_restrict_mem (isOpen_openAnnulus r₁ r₂).measurableSet]
      with z heq hzm hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (ne_zero_of_mem_openAnnulus hr₁.le hz)
    have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hzn.le, div_self hzn.ne']
    rw [weakAngularDeriv_def] at heq
    rw [weakRadialDeriv_def, weakAngularDeriv_def]
    exact (nonelastic_subgradient_eq_hilbertSchmidtNormSq_iff hj hc₁_lo hc₁_neg hzn hu
      (mem_closedAnnulus.mp hzm).1).mp heq.symm
  exact ⟨hae_both.mono fun _ hz ↦ hz.1, hae_both.mono fun _ hz ↦ hz.2⟩

private lemma polar_pde_of_nonelastic_minimizer {j : ℕ} {r₁ r₂ r₀ R : ℝ}
    (hj : 0 < j) (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hr₀ : 1 < r₀) (hR : 1 < R)
    (hnb₀ : generalNitscheBound j r₀ R)
    (hc₁_lo : -(j : ℝ) ^ 2 ≤ stationaryConst j r₀ R)
    (hc₁_neg : stationaryConst j r₀ R < 0)
    {h : ℂ → ℂ} (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) r₁ r₂ 1 R)
    (hcont : ContinuousOn h (closedAnnulus r₁ r₂))
    (hcd : ContDiffOn ℝ 1 h (openAnnulus r₁ r₂))
    (hmin : planarDirichletEnergy (openAnnulus r₁ r₂) h =
      4 * Real.pi * (j : ℝ) ^ 2 *
          (∫ t in (1 : ℝ)..r₀, stationaryRadialProfile j r₀ R t ^ 2 / t) +
        4 * Real.pi * stationaryConst j r₀ R * Real.log r₀ -
        2 * Real.pi * stationaryConst j r₀ R * Real.log (r₂ / r₁)) :
    ∀ z ∈ openAnnulus r₁ r₂,
      fderiv ℝ h z (z / (‖z‖ : ℂ)) =
        (√((j : ℝ) ^ 2 * ‖h z‖ ^ 2 + stationaryConst j r₀ R) / (‖z‖ * ‖h z‖) : ℝ) • h z ∧
      fderiv ℝ h z (I * (z / (‖z‖ : ℂ))) = ((j : ℝ) / ‖z‖ : ℝ) • (I * h z) := by
  set c₁ := stationaryConst j r₀ R
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with ⟨_, hW12, hmaps, -, -⟩
  have hmaps_cl : MapsTo h (closedAnnulus r₁ r₂) (closedAnnulus 1 R) :=
    mapsTo_closure_openAnnulus_of_ae_of_continuousOn hr₁.le hr hcont hmaps
  have hfd_ae := weakFDerivPlanar_ae_eq_fderiv (Ω := annulusOpens r₁ r₂) hcd
  have hfd_cont := hcd.continuousOn_fderiv_of_isOpen (isOpen_openAnnulus r₁ r₂) le_rfl
  have hhs_cont : ContinuousOn (fun z ↦ hilbertSchmidtNormSq (fderiv ℝ h z))
      (openAnnulus r₁ r₂) :=
    ((hfd_cont.clm_apply continuousOn_const).norm.pow 2).add
      ((hfd_cont.clm_apply continuousOn_const).norm.pow 2)
  have hhs_int : IntegrableOn (fun z ↦ hilbertSchmidtNormSq (fderiv ℝ h z))
      (openAnnulus r₁ r₂) volume :=
    (integrableOn_hilbertSchmidtNormSq_weakFDerivPlanar hr₁ hr hW12).congr_fun_ae
      (hfd_ae.mono fun _ hz ↦ by dsimp only; rw [hz])
  let L_sub : ℂ → ℝ := fun z ↦
    nonelasticNu j c₁ ‖z‖ * (fderiv ℝ h z (I * (z / (‖z‖ : ℂ))) / h z).im +
      2 * nonelasticBeta j c₁ ‖h z‖ * (fderiv ℝ h z).det +
      nonelasticMu c₁ ‖z‖
  have hL_cont : ContinuousOn L_sub (openAnnulus r₁ r₂) := by
    have hu_cont : ContinuousOn (fun z : ℂ ↦ I * (z / (‖z‖ : ℂ))) (openAnnulus r₁ r₂) :=
      continuousOn_const.mul (continuousOn_id.div
        (Complex.continuous_ofReal.comp continuous_norm).continuousOn
        fun z hz ↦ ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
          (ne_zero_of_mem_openAnnulus hr₁.le hz)))
    have hh_ne : ∀ z ∈ openAnnulus r₁ r₂, h z ≠ 0 := fun z hz ↦
      norm_ne_zero_iff.mp (by
        linarith [(mem_closedAnnulus.mp (hmaps_cl (mem_closedAnnulus.mpr
          ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩))).1])
    have hν_c : ContinuousOn (fun z : ℂ ↦ nonelasticNu j c₁ ‖z‖) (openAnnulus r₁ r₂) :=
      continuousOn_const.div (continuousOn_const.mul continuous_norm.continuousOn)
        fun z hz ↦ mul_ne_zero (Nat.cast_pos.mpr hj).ne'
          (norm_ne_zero_iff.mpr (ne_zero_of_mem_openAnnulus hr₁.le hz))
    have hβ_c : ContinuousOn (fun z : ℂ ↦ 2 * nonelasticBeta j c₁ ‖h z‖)
        (openAnnulus r₁ r₂) :=
      continuousOn_const.mul ((ContinuousOn.sqrt
        ((continuousOn_const.mul (hcd.continuousOn.norm.pow 2)).add continuousOn_const)).div
        (continuousOn_const.mul hcd.continuousOn.norm)
        fun z hz ↦ mul_ne_zero (Nat.cast_pos.mpr hj).ne'
          (norm_ne_zero_iff.mpr (hh_ne z hz)))
    have hμ_c : ContinuousOn (fun z : ℂ ↦ nonelasticMu c₁ ‖z‖) (openAnnulus r₁ r₂) :=
      continuousOn_const.div (continuous_norm.continuousOn.pow 2)
        fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (ne_zero_of_mem_openAnnulus hr₁.le hz))
    have hdet_c : ContinuousOn (fun z ↦ (fderiv ℝ h z).det) (openAnnulus r₁ r₂) :=
      continuousOn_det_fderiv (isOpen_openAnnulus r₁ r₂) hcd
    have hang_im_c : ContinuousOn (fun z ↦ (fderiv ℝ h z (I * (z / (‖z‖ : ℂ))) / h z).im)
        (openAnnulus r₁ r₂) :=
      Complex.continuous_im.comp_continuousOn
        ((hfd_cont.clm_apply hu_cont).div hcd.continuousOn hh_ne)
    exact ((hν_c.mul hang_im_c).add (hβ_c.mul hdet_c)).add hμ_c
  have hL_le : ∀ z ∈ openAnnulus r₁ r₂, L_sub z ≤ hilbertSchmidtNormSq (fderiv ℝ h z) := by
    intro z hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (ne_zero_of_mem_openAnnulus hr₁.le hz)
    have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hzn.le, div_self hzn.ne']
    exact nonelastic_subgradient_le_hilbertSchmidtNormSq hj hc₁_lo hc₁_neg hzn hu
      (mem_closedAnnulus.mp (hmaps_cl (mem_closedAnnulus.mpr
        ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩))).1 _
  obtain ⟨hweak_int, hweak_eq⟩ :=
    integrableOn_and_integral_nonelastic_subgradient hj hr₁ hr hr₀ hR hnb₀ hh
  have hL_ae : L_sub =ᵐ[volume.restrict (openAnnulus r₁ r₂)]
      fun z ↦ nonelasticNu j c₁ ‖z‖ * (weakAngularDeriv (annulusOpens r₁ r₂) h z / h z).im +
        2 * nonelasticBeta j c₁ ‖h z‖ * (weakFDerivPlanar (annulusOpens r₁ r₂) h z).det +
        nonelasticMu c₁ ‖z‖ := by
    filter_upwards [hfd_ae] with z hz
    dsimp only [L_sub]
    rw [weakAngularDeriv_def, hz]
  have hL_int : IntegrableOn L_sub (openAnnulus r₁ r₂) volume :=
    hweak_int.congr_fun_ae hL_ae.symm
  have hint_le : (∫ z in openAnnulus r₁ r₂, hilbertSchmidtNormSq (fderiv ℝ h z)) ≤
      ∫ z in openAnnulus r₁ r₂, L_sub z := by
    have heq1 : (∫ z in openAnnulus r₁ r₂, hilbertSchmidtNormSq (fderiv ℝ h z)) =
        planarDirichletEnergy (openAnnulus r₁ r₂) h := by
      have hO : (⟨interior (openAnnulus r₁ r₂), isOpen_interior⟩ : Opens ℂ) =
          annulusOpens r₁ r₂ :=
        Opens.ext (isOpen_openAnnulus r₁ r₂).interior_eq
      rw [planarDirichletEnergy_def, hO]
      exact integral_congr_ae
        (hfd_ae.mono fun _ hz ↦ by dsimp only; rw [hz, hilbertSchmidtNormSq_def])
    rw [heq1, hmin, integral_congr_ae hL_ae, hweak_eq]
  have hpt_eq := eqOn_of_integral_le_ae_of_continuousOn (isOpen_openAnnulus r₁ r₂)
    hL_cont hhs_cont hL_int hhs_int
    ((ae_restrict_mem (isOpen_openAnnulus r₁ r₂).measurableSet).mono hL_le) hint_le
  intro z hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (ne_zero_of_mem_openAnnulus hr₁.le hz)
  have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hzn.le, div_self hzn.ne']
  have hhz1 : 1 ≤ ‖h z‖ :=
    (mem_closedAnnulus.mp (hmaps_cl (mem_closedAnnulus.mpr
      ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩))).1
  exact (nonelastic_subgradient_eq_hilbertSchmidtNormSq_iff hj hc₁_lo hc₁_neg hzn hu hhz1).mp
    (hpt_eq hz).symm

private lemma eqOn_rotate_stationaryHarmonicMap_of_contDiffOn {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R)
    (hconf : R ≠ r ^ j) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R)
    (hcont : ContinuousOn h (closedAnnulus 1 r))
    (hcd : ContDiffOn ℝ 1 h (openAnnulus 1 r))
    (hmin : planarDirichletEnergy (openAnnulus 1 r) h =
      planarDirichletEnergy (openAnnulus 1 r) (stationaryHarmonicMap j r R)) :
    ∃ θ : ℝ, EqOn h
      (fun z ↦ Complex.exp ((θ : ℂ) * I) * stationaryHarmonicMap j r R z)
      (closedAnnulus 1 r) := by
  set c₁ := stationaryConst j r R
  have hc₁_lo : -(j : ℝ) ^ 2 ≤ c₁ := neg_sq_le_stationaryConst hj hr
  have hc₁_ne : c₁ ≠ 0 := by
    intro h0
    rcases (stationaryConst_eq_zero_iff hj hr).mp h0 with h1 | h2
    · exact hconf h1
    · have hinv_lt : r ^ (-(j : ℤ)) < 1 := by
        rw [zpow_neg, zpow_natCast]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hr hj.ne')
      linarith
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with
    ⟨_, hW12, hmaps, ⟨w_b, hw0_b, hw_ae_b⟩, -⟩
  have hmaps_cl : MapsTo h (closedAnnulus 1 r) (closedAnnulus 1 R) :=
    mapsTo_closure_openAnnulus_of_ae_of_continuousOn zero_le_one hr hcont hmaps
  have hpde : ∀ z ∈ openAnnulus 1 r,
      fderiv ℝ h z (z / (‖z‖ : ℂ)) =
        (√((j : ℝ) ^ 2 * ‖h z‖ ^ 2 + c₁) / (‖z‖ * ‖h z‖) : ℝ) • h z ∧
      fderiv ℝ h z (I * (z / (‖z‖ : ℂ))) = ((j : ℝ) / ‖z‖ : ℝ) • (I * h z) := by
    rcases lt_or_gt_of_ne hc₁_ne with hc₁_neg | hc₁_pos
    · refine polar_pde_of_nonelastic_minimizer hj zero_lt_one hr hr hR hnb hc₁_lo hc₁_neg
        hh hcont hcd ?_
      rw [hmin, planarDirichletEnergy_stationaryHarmonicMap hj hr hR, div_one]
      ring
    · have hel : r ^ j < R := (stationaryConst_pos_iff hj hr hR).mp hc₁_pos
      have hfd_ae := weakFDerivPlanar_ae_eq_fderiv (Ω := annulusOpens 1 r) hcd
      have hfd_cont := hcd.continuousOn_fderiv_of_isOpen (isOpen_openAnnulus 1 r) le_rfl
      have hhs_cont : ContinuousOn (fun z ↦ hilbertSchmidtNormSq (fderiv ℝ h z))
          (openAnnulus 1 r) :=
        ((hfd_cont.clm_apply continuousOn_const).norm.pow 2).add
          ((hfd_cont.clm_apply continuousOn_const).norm.pow 2)
      have hhs_int : IntegrableOn (fun z ↦ hilbertSchmidtNormSq (fderiv ℝ h z))
          (openAnnulus 1 r) volume :=
        (integrableOn_hilbertSchmidtNormSq_weakFDerivPlanar zero_lt_one hr hW12).congr_fun_ae
          (hfd_ae.mono fun _ hz ↦ by dsimp only; rw [hz])
      let L_sub : ℂ → ℝ := fun z ↦
        elasticGamma j c₁ ‖h z‖ *
            ((starRingEnd ℂ (h z) * fderiv ℝ h z (z / (‖z‖ : ℂ))).re / ‖h z‖ / ‖z‖) +
          2 * elasticAlpha j c₁ ‖h z‖ * (fderiv ℝ h z).det +
          elasticDelta c₁ ‖z‖
      have hL_cont : ContinuousOn L_sub (openAnnulus 1 r) := by
        have hu_cont : ContinuousOn (fun z : ℂ ↦ z / (‖z‖ : ℂ)) (openAnnulus 1 r) :=
          continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
            fun z hz ↦ ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
              (ne_zero_of_mem_openAnnulus zero_le_one hz))
        have hh_ne : ∀ z ∈ openAnnulus 1 r, h z ≠ 0 := fun z hz ↦
          norm_ne_zero_iff.mp (by
            linarith [(mem_closedAnnulus.mp (hmaps_cl (mem_closedAnnulus.mpr
              ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩))).1])
        have hγ_c : ContinuousOn (fun z : ℂ ↦ elasticGamma j c₁ ‖h z‖) (openAnnulus 1 r) :=
          continuousOn_const.div (ContinuousOn.sqrt
            ((continuousOn_const.mul (hcd.continuousOn.norm.pow 2)).add continuousOn_const))
            fun _ _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
        have hα_c : ContinuousOn (fun z : ℂ ↦ 2 * elasticAlpha j c₁ ‖h z‖)
            (openAnnulus 1 r) :=
          continuousOn_const.mul ((continuousOn_const.mul hcd.continuousOn.norm).div
            (ContinuousOn.sqrt
              (continuousOn_const.add (continuousOn_const.mul (hcd.continuousOn.norm.pow 2))))
            fun _ _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
        have hδ_c : ContinuousOn (fun z : ℂ ↦ elasticDelta c₁ ‖z‖) (openAnnulus 1 r) :=
          continuousOn_const.div (continuous_norm.continuousOn.pow 2)
            fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr
              (ne_zero_of_mem_openAnnulus zero_le_one hz))
        have hdet_c : ContinuousOn (fun z ↦ (fderiv ℝ h z).det) (openAnnulus 1 r) :=
          continuousOn_det_fderiv (isOpen_openAnnulus 1 r) hcd
        have hrad_re_c : ContinuousOn
            (fun z ↦ (starRingEnd ℂ (h z) * fderiv ℝ h z (z / (‖z‖ : ℂ))).re)
            (openAnnulus 1 r) :=
          Complex.continuous_re.comp_continuousOn
            ((Complex.conjCLE.continuous.comp_continuousOn hcd.continuousOn).mul
              (hfd_cont.clm_apply hu_cont))
        have hrad_c : ContinuousOn
            (fun z ↦ (starRingEnd ℂ (h z) * fderiv ℝ h z (z / (‖z‖ : ℂ))).re / ‖h z‖ / ‖z‖)
            (openAnnulus 1 r) :=
          (hrad_re_c.div hcd.continuousOn.norm
            fun z hz ↦ norm_ne_zero_iff.mpr (hh_ne z hz)).div continuous_norm.continuousOn
            fun z hz ↦ norm_ne_zero_iff.mpr (ne_zero_of_mem_openAnnulus zero_le_one hz)
        exact ((hγ_c.mul hrad_c).add (hα_c.mul hdet_c)).add hδ_c
      have hL_le : ∀ z ∈ openAnnulus 1 r, L_sub z ≤ hilbertSchmidtNormSq (fderiv ℝ h z) := by
        intro z hz
        have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus zero_le_one hz
        have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
        have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
          rw [norm_div, norm_real, Real.norm_of_nonneg hzn.le, div_self hzn.ne']
        have hhz : h z ≠ 0 := norm_ne_zero_iff.mp (by
          linarith [(mem_closedAnnulus.mp (hmaps_cl (mem_closedAnnulus.mpr
            ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩))).1])
        exact elastic_subgradient_le_hilbertSchmidtNormSq hj hc₁_pos hzn hu hhz _
      obtain ⟨hweak_int, hweak_eq⟩ :=
        integrableOn_and_integral_elastic_subgradient hj hr hR hel hh
      have hL_ae : L_sub =ᵐ[volume.restrict (openAnnulus 1 r)]
          fun z ↦ elasticGamma j c₁ ‖h z‖ *
              (weakRadialModulusDeriv (annulusOpens 1 r) h z / ‖z‖) +
            2 * elasticAlpha j c₁ ‖h z‖ * (weakFDerivPlanar (annulusOpens 1 r) h z).det +
            elasticDelta c₁ ‖z‖ := by
        filter_upwards [hfd_ae] with z hz
        dsimp only [L_sub]
        rw [weakRadialModulusDeriv_def, weakRadialDeriv_def, hz]
      have hL_int : IntegrableOn L_sub (openAnnulus 1 r) volume :=
        hweak_int.congr_fun_ae hL_ae.symm
      have hint_le : (∫ z in openAnnulus 1 r, hilbertSchmidtNormSq (fderiv ℝ h z)) ≤
          ∫ z in openAnnulus 1 r, L_sub z := by
        have heq1 : (∫ z in openAnnulus 1 r, hilbertSchmidtNormSq (fderiv ℝ h z)) =
            planarDirichletEnergy (openAnnulus 1 r) h := by
          have hO : (⟨interior (openAnnulus 1 r), isOpen_interior⟩ : Opens ℂ) =
              annulusOpens 1 r :=
            Opens.ext (isOpen_openAnnulus 1 r).interior_eq
          rw [planarDirichletEnergy_def, hO]
          exact integral_congr_ae
            (hfd_ae.mono fun _ hz ↦ by dsimp only; rw [hz, hilbertSchmidtNormSq_def])
        rw [heq1, hmin, integral_congr_ae hL_ae, hweak_eq]
      have hpt_eq := eqOn_of_integral_le_ae_of_continuousOn (isOpen_openAnnulus 1 r)
        hL_cont hhs_cont hL_int hhs_int
        ((ae_restrict_mem (isOpen_openAnnulus 1 r).measurableSet).mono hL_le) hint_le
      intro z hz
      have hz_ne : z ≠ 0 := ne_zero_of_mem_openAnnulus zero_le_one hz
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
        rw [norm_div, norm_real, Real.norm_of_nonneg hzn.le, div_self hzn.ne']
      have hhz : h z ≠ 0 := norm_ne_zero_iff.mp (by
        linarith [(mem_closedAnnulus.mp (hmaps_cl (mem_closedAnnulus.mpr
          ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩))).1])
      exact (elastic_subgradient_eq_hilbertSchmidtNormSq_iff hj hc₁_pos hzn hu hhz).mp
        (hpt_eq hz).symm
  obtain ⟨c₀, hc₀_norm, hform, hG_ode⟩ :=
    exists_unit_const_and_radial_ode_of_polar_pde zero_lt_one hr hj hcont hcd
      (fun z hz ↦ (mem_closedAnnulus.mp (hmaps_cl hz)).1)
      (fun z hz ↦ (hpde z hz).1) (fun z hz ↦ (hpde z hz).2)
  have hG_cont : ContinuousOn (fun t : ℝ ↦ ‖h (t : ℂ)‖) (Icc 1 r) :=
    hcont.norm.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ by
      rw [mem_closedAnnulus, norm_real, Real.norm_of_nonneg (zero_lt_one.trans_le ht.1).le]
      exact ht
  obtain ⟨hbdry1, hbdry2⟩ :=
    norm_eq_on_spheres_of_continuousOn_of_w1p0 zero_lt_one hr hcont hw0_b hw_ae_b
  have hG1 : ‖h ((1 : ℝ) : ℂ)‖ = 1 := by
    rw [ofReal_one]; exact hbdry1 1 (by simp)
  have hGr : ‖h (r : ℂ)‖ = R :=
    hbdry2 (r : ℂ) (by rw [mem_sphere_zero_iff_norm, norm_real,
      Real.norm_of_nonneg (zero_lt_one.trans hr).le])
  have hG_ge : ∀ t ∈ Icc (1 : ℝ) r, 1 ≤ ‖h (t : ℂ)‖ := fun t ht ↦
    (mem_closedAnnulus.mp (hmaps_cl (by
      rw [mem_closedAnnulus, norm_real, Real.norm_of_nonneg (zero_lt_one.trans_le ht.1).le]
      exact ht))).1
  have hG_prof := eqOn_squeezing_profile_of_sqrt_ode hj zero_lt_one le_rfl hr hR hnb
    hG_cont hG1 hGr hG_ge hG_ode
  refine ⟨Complex.arg c₀, fun z hz ↦ ?_⟩
  have hzn_mem : ‖z‖ ∈ Icc (1 : ℝ) r := mem_closedAnnulus.mp hz
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hzn_mem.1).ne'
  have hG_eq_z : ‖h ((‖z‖ : ℝ) : ℂ)‖ = stationaryRadialProfile j r R ‖z‖ := by
    have := hG_prof hzn_mem
    dsimp only at this
    rwa [ite_eq_left hzn_mem.1] at this
  have hc₀_exp : Complex.exp ((Complex.arg c₀ : ℂ) * I) = c₀ := by
    have h1 := Complex.norm_mul_exp_arg_mul_I c₀
    have : ((‖c₀‖ : ℝ) : ℂ) = 1 := by rw [hc₀_norm, ofReal_one]
    rwa [this, one_mul] at h1
  dsimp only
  rw [hform hz, hc₀_exp, stationaryHarmonicMap_eq_radialDegreeJMap j r R hz_ne]
  dsimp only
  rw [radialDegreeJMap_of_ne_zero j _ hz_ne, radialDegreeJMap_of_ne_zero j _ hz_ne, hG_eq_z]

/-- **Section 4.3 (Unified $W^{1,2}$ equality rigidity under the degree-$j$ Nitsche bound)**:
for $0 < j$, $1 < r$, and $1 < R$ satisfying `generalNitscheBound j r R`, any Sobolev mapping
$h \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$ attaining the minimum Dirichlet energy
satisfies $h(z) = e^{i\theta} g^\circ(z)$ almost everywhere on `openAnnulus 1 r` for some
$\theta \in \mathbb{R}$, with no classical continuity or $C^1$ assumption on $h$. -/
public theorem ae_eq_rotate_stationaryHarmonicMap_of_generalNitscheBound {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R)
    (hmin : planarDirichletEnergy (openAnnulus 1 r) h =
      planarDirichletEnergy (openAnnulus 1 r) (stationaryHarmonicMap j r R)) :
    ∃ θ : ℝ, h =ᵐ[volume.restrict (openAnnulus 1 r)]
      fun z ↦ Complex.exp ((θ : ℂ) * I) * stationaryHarmonicMap j r R z := by
  by_cases hconf : R = r ^ j
  · exact ae_eq_rotate_stationaryHarmonicMap_of_conformal hj hr hconf hh hmin
  · set c₁ := stationaryConst j r R
    have hc₁_lo : -(j : ℝ) ^ 2 ≤ c₁ := neg_sq_le_stationaryConst hj hr
    have hc₁_ne : c₁ ≠ 0 := by
      intro h0
      rcases (stationaryConst_eq_zero_iff hj hr).mp h0 with h1 | h2
      · exact hconf h1
      · have hinv_lt : r ^ (-(j : ℤ)) < 1 := by
          rw [zpow_neg, zpow_natCast]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hr hj.ne')
        linarith
    have hweak_pde :
        (∀ᵐ z ∂volume.restrict (openAnnulus 1 r),
          weakRadialDeriv (annulusOpens 1 r) h z =
            (√((j : ℝ) ^ 2 * ‖h z‖ ^ 2 + c₁) / (‖z‖ * ‖h z‖) : ℝ) • h z) ∧
        (∀ᵐ z ∂volume.restrict (openAnnulus 1 r),
          weakAngularDeriv (annulusOpens 1 r) h z = ((j : ℝ) / ‖z‖ : ℝ) • (I * h z)) := by
      rcases lt_or_gt_of_ne hc₁_ne with hc₁_neg | hc₁_pos
      · refine weak_polar_pde_of_nonelastic_minimizer hj zero_lt_one hr hr hR hnb hc₁_lo hc₁_neg
          hh ?_
        rw [hmin, planarDirichletEnergy_stationaryHarmonicMap hj hr hR, div_one]
        ring
      · have hel : r ^ j < R := (stationaryConst_pos_iff hj hr hR).mp hc₁_pos
        rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with ⟨_, hW12, hmaps, -, -⟩
        have hhs_int := integrableOn_hilbertSchmidtNormSq_weakFDerivPlanar zero_lt_one hr hW12
        obtain ⟨hweak_int, hweak_eq⟩ :=
          integrableOn_and_integral_elastic_subgradient hj hr hR hel hh
        have hE_h : planarDirichletEnergy (openAnnulus 1 r) h =
            ∫ z in openAnnulus 1 r,
              hilbertSchmidtNormSq (weakFDerivPlanar (annulusOpens 1 r) h z) := by
          have hO : (⟨interior (openAnnulus 1 r), isOpen_interior⟩ : Opens ℂ) = annulusOpens 1 r :=
            Opens.ext (isOpen_openAnnulus 1 r).interior_eq
          rw [planarDirichletEnergy_def, hO]
          rfl
        have hae_le : (fun z ↦ elasticGamma j c₁ ‖h z‖ *
              (weakRadialModulusDeriv (annulusOpens 1 r) h z / ‖z‖) +
            2 * elasticAlpha j c₁ ‖h z‖ * (weakFDerivPlanar (annulusOpens 1 r) h z).det +
            elasticDelta c₁ ‖z‖) ≤ᵐ[volume.restrict (openAnnulus 1 r)]
            fun z ↦ hilbertSchmidtNormSq (weakFDerivPlanar (annulusOpens 1 r) h z) := by
          filter_upwards [hmaps, ae_restrict_mem (isOpen_openAnnulus 1 r).measurableSet]
            with z hzm hz
          have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (ne_zero_of_mem_openAnnulus zero_le_one hz)
          have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
            rw [norm_div, norm_real, Real.norm_of_nonneg hzn.le, div_self hzn.ne']
          have hhz : h z ≠ 0 := norm_ne_zero_iff.mp (by linarith [(mem_closedAnnulus.mp hzm).1])
          rw [weakRadialModulusDeriv_def, weakRadialDeriv_def]
          exact elastic_subgradient_le_hilbertSchmidtNormSq hj hc₁_pos hzn hu hhz _
        have hae_eq := (integral_eq_iff_of_ae_le hweak_int hhs_int hae_le).mp
          (hweak_eq.trans (hmin.symm.trans hE_h))
        have hae_both : ∀ᵐ z ∂volume.restrict (openAnnulus 1 r),
            weakRadialDeriv (annulusOpens 1 r) h z =
              (√((j : ℝ) ^ 2 * ‖h z‖ ^ 2 + c₁) / (‖z‖ * ‖h z‖) : ℝ) • h z ∧
            weakAngularDeriv (annulusOpens 1 r) h z = ((j : ℝ) / ‖z‖ : ℝ) • (I * h z) := by
          filter_upwards [hae_eq, hmaps, ae_restrict_mem (isOpen_openAnnulus 1 r).measurableSet]
            with z heq hzm hz
          have hzn : 0 < ‖z‖ := norm_pos_iff.mpr (ne_zero_of_mem_openAnnulus zero_le_one hz)
          have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
            rw [norm_div, norm_real, Real.norm_of_nonneg hzn.le, div_self hzn.ne']
          have hhz : h z ≠ 0 := norm_ne_zero_iff.mp (by linarith [(mem_closedAnnulus.mp hzm).1])
          rw [weakRadialModulusDeriv_def, weakRadialDeriv_def] at heq
          rw [weakRadialDeriv_def, weakAngularDeriv_def]
          exact (elastic_subgradient_eq_hilbertSchmidtNormSq_iff hj hc₁_pos hzn hu hhz).mp
            heq.symm
        exact ⟨hae_both.mono fun _ hz ↦ hz.1, hae_both.mono fun _ hz ↦ hz.2⟩
    obtain ⟨h_rep, hh_rep_cont, hh_rep_cd, hh_ae_rep⟩ :=
      exists_contDiffOn_rep_of_weak_polar_pde hj zero_lt_one hr hR hc₁_lo hh
        hweak_pde.1 hweak_pde.2
    have hh_rep : h_rep ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R :=
      degreeJSobolevAnnulusClass_congr_ae hh hh_ae_rep
    have hmin_rep : planarDirichletEnergy (openAnnulus 1 r) h_rep =
        planarDirichletEnergy (openAnnulus 1 r) (stationaryHarmonicMap j r R) :=
      (planarDirichletEnergy_openAnnulus_congr_ae_of_mem hh hh_ae_rep).symm.trans hmin
    obtain ⟨θ, hrot_rep⟩ := eqOn_rotate_stationaryHarmonicMap_of_contDiffOn
      hj hr hR hnb hconf hh_rep hh_rep_cont hh_rep_cd hmin_rep
    refine ⟨θ, hh_ae_rep.trans ?_⟩
    exact (ae_restrict_mem (isOpen_openAnnulus 1 r).measurableSet).mono fun z hz ↦
      hrot_rep (mem_closedAnnulus.mpr ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩)

/-- **Section 4.3 (Unified equality rigidity on `closedAnnulus` under the degree-$j$ Nitsche
bound)**: for $0 < j$, $1 < r$, and $1 < R$ satisfying `generalNitscheBound j r R`, any continuous
mapping $h \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$ attaining the minimum Dirichlet
energy equals $e^{i\theta} g^\circ(z)$ for some $\theta \in \mathbb{R}$ on `closedAnnulus 1 r`. -/
public theorem eqOn_rotate_stationaryHarmonicMap_of_generalNitscheBound {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : generalNitscheBound j r R) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R)
    (hcont : ContinuousOn h (closedAnnulus 1 r))
    (hmin : planarDirichletEnergy (openAnnulus 1 r) h =
      planarDirichletEnergy (openAnnulus 1 r) (stationaryHarmonicMap j r R)) :
    ∃ θ : ℝ, EqOn h
      (fun z ↦ Complex.exp ((θ : ℂ) * I) * stationaryHarmonicMap j r R z)
      (closedAnnulus 1 r) := by
  obtain ⟨θ, hae⟩ := ae_eq_rotate_stationaryHarmonicMap_of_generalNitscheBound hj hr hR hnb hh hmin
  refine ⟨θ, eqOn_closedAnnulus_of_ae_eq zero_le_one hr hcont ?_ hae⟩
  exact continuousOn_const.mul (continuousOn_stationaryHarmonicMap_closedAnnulus j zero_lt_one r R)

private lemma squeezing_annulus_params {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : ¬ generalNitscheBound j r R) :
    let r₀ := criticalNitscheRadius j R
    let ρ := r₀ / r
    1 < r₀ ∧ 0 < ρ ∧ ρ < 1 ∧ ρ < r₀ ∧ generalNitscheBound j r₀ R ∧
      stationaryConst j r₀ R = -(j : ℝ) ^ 2 ∧
      Real.log (ρ * r₀) = 2 * Real.log r₀ - Real.log (r₀ / ρ) := by
  intro r₀ ρ
  have hr₀ : 1 < r₀ := one_lt_criticalNitscheRadius hj hR
  have hr₀_lt_r : r₀ < r :=
    not_le.mp (mt (generalNitscheBound_iff_le_criticalNitscheRadius hj hr hR).mpr hnb)
  have hρ_pos : 0 < ρ := div_pos (zero_lt_one.trans hr₀) (zero_lt_one.trans hr)
  have hρ_lt_one : ρ < 1 := (div_lt_one (zero_lt_one.trans hr)).mpr hr₀_lt_r
  have hρ_lt_r₀ : ρ < r₀ := lt_trans hρ_lt_one hr₀
  have hnb₀ : generalNitscheBound j r₀ R :=
    (generalNitscheBound_iff_le_criticalNitscheRadius hj hr₀ hR).mpr le_rfl
  have hc₁_eq : stationaryConst j r₀ R = -(j : ℝ) ^ 2 :=
    (stationaryConst_eq_neg_sq_iff hj hr₀ hR).mpr rfl
  have hlog_eq : Real.log (ρ * r₀) = 2 * Real.log r₀ - Real.log (r₀ / ρ) := by
    rw [Real.log_mul hρ_pos.ne' (zero_lt_one.trans hr₀).ne',
      Real.log_div (zero_lt_one.trans hr₀).ne' hρ_pos.ne']
    ring
  exact ⟨hr₀, hρ_pos, hρ_lt_one, hρ_lt_r₀, hnb₀, hc₁_eq, hlog_eq⟩

private lemma eqOn_rotate_squeezingHarmonicMap_of_contDiffOn {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : ¬ generalNitscheBound j r R) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ)
      (criticalNitscheRadius j R / r) (criticalNitscheRadius j R) 1 R)
    (hcont : ContinuousOn h
      (closedAnnulus (criticalNitscheRadius j R / r) (criticalNitscheRadius j R)))
    (hcd : ContDiffOn ℝ 1 h
      (openAnnulus (criticalNitscheRadius j R / r) (criticalNitscheRadius j R)))
    (hmin : planarDirichletEnergy
        (openAnnulus (criticalNitscheRadius j R / r) (criticalNitscheRadius j R)) h =
      planarDirichletEnergy
        (openAnnulus (criticalNitscheRadius j R / r) (criticalNitscheRadius j R))
        (squeezingHarmonicMap j R)) :
    ∃ θ : ℝ, EqOn h
      (fun z ↦ Complex.exp ((θ : ℂ) * I) * squeezingHarmonicMap j R z)
      (closedAnnulus (criticalNitscheRadius j R / r) (criticalNitscheRadius j R)) := by
  set r₀ := criticalNitscheRadius j R
  set ρ := r₀ / r
  obtain ⟨hr₀, hρ_pos, hρ_lt_one, hρ_lt_r₀, hnb₀, hc₁_eq, hlog_eq⟩ :=
    squeezing_annulus_params hj hr hR hnb
  have hc₁_lo : -(j : ℝ) ^ 2 ≤ stationaryConst j r₀ R := hc₁_eq.ge
  have hc₁_neg : stationaryConst j r₀ R < 0 := by
    rw [hc₁_eq]; exact neg_lt_zero.mpr (sq_pos_of_pos (Nat.cast_pos.mpr hj))
  have hpde := polar_pde_of_nonelastic_minimizer hj hρ_pos hρ_lt_r₀ hr₀ hR hnb₀ hc₁_lo hc₁_neg
    hh hcont hcd (by
      rw [hmin, planarDirichletEnergy_squeezingHarmonicMap hj hr hR hnb, hc₁_eq, hlog_eq]
      ring)
  rcases (mem_degreeJSobolevAnnulusClass_iff.mp hh) with
    ⟨_, _, hmaps, ⟨w_b, hw0_b, hw_ae_b⟩, -⟩
  have hmaps_cl : MapsTo h (closedAnnulus ρ r₀) (closedAnnulus 1 R) :=
    mapsTo_closure_openAnnulus_of_ae_of_continuousOn hρ_pos.le hρ_lt_r₀ hcont hmaps
  obtain ⟨c₀, hc₀_norm, hform, hG_ode⟩ :=
    exists_unit_const_and_radial_ode_of_polar_pde hρ_pos hρ_lt_r₀ hj hcont hcd
      (fun z hz ↦ (mem_closedAnnulus.mp (hmaps_cl hz)).1)
      (fun z hz ↦ (hpde z hz).1) (fun z hz ↦ (hpde z hz).2)
  have hG_cont : ContinuousOn (fun t : ℝ ↦ ‖h (t : ℂ)‖) (Icc ρ r₀) :=
    hcont.norm.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ by
      rw [mem_closedAnnulus, norm_real, Real.norm_of_nonneg (lt_of_lt_of_le hρ_pos ht.1).le]
      exact ht
  obtain ⟨hbdry1, hbdry2⟩ :=
    norm_eq_on_spheres_of_continuousOn_of_w1p0 hρ_pos hρ_lt_r₀ hcont hw0_b hw_ae_b
  have hG_lo : ‖h (ρ : ℂ)‖ = 1 :=
    hbdry1 (ρ : ℂ) (by rw [mem_sphere_zero_iff_norm, norm_real, Real.norm_of_nonneg hρ_pos.le])
  have hG_hi : ‖h (r₀ : ℂ)‖ = R :=
    hbdry2 (r₀ : ℂ) (by rw [mem_sphere_zero_iff_norm, norm_real,
      Real.norm_of_nonneg (zero_lt_one.trans hr₀).le])
  have hG_ge : ∀ t ∈ Icc ρ r₀, 1 ≤ ‖h (t : ℂ)‖ := fun t ht ↦
    (mem_closedAnnulus.mp (hmaps_cl (by
      rw [mem_closedAnnulus, norm_real, Real.norm_of_nonneg (lt_of_lt_of_le hρ_pos ht.1).le]
      exact ht))).1
  have hG_prof := eqOn_squeezing_profile_of_sqrt_ode hj hρ_pos hρ_lt_one.le hr₀ hR hnb₀
    hG_cont hG_lo hG_hi hG_ge hG_ode
  refine ⟨Complex.arg c₀, fun z hz ↦ ?_⟩
  have hzn_mem : ‖z‖ ∈ Icc ρ r₀ := mem_closedAnnulus.mp hz
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hρ_pos hzn_mem.1).ne'
  have hc₀_exp : Complex.exp ((Complex.arg c₀ : ℂ) * I) = c₀ := by
    have h1 := Complex.norm_mul_exp_arg_mul_I c₀
    have : ((‖c₀‖ : ℝ) : ℂ) = 1 := by rw [hc₀_norm, ofReal_one]
    rwa [this, one_mul] at h1
  have hG_eq_z : ‖h ((‖z‖ : ℝ) : ℂ)‖ =
      if 1 ≤ ‖z‖ then stationaryRadialProfile j r₀ R ‖z‖ else 1 :=
    hG_prof hzn_mem
  dsimp only
  rw [hform hz, hc₀_exp]
  dsimp only
  congr 1
  rw [radialDegreeJMap_of_ne_zero j _ hz_ne, hG_eq_z, squeezingHarmonicMap_def]
  dsimp only
  by_cases hz1 : 1 ≤ ‖z‖
  · rw [ite_eq_left hz1, ite_eq_left hz1,
      stationaryHarmonicMap_eq_radialDegreeJMap j r₀ R hz_ne,
      radialDegreeJMap_of_ne_zero j _ hz_ne]
  · rw [ite_eq_right hz1, ite_eq_right hz1,
      ofReal_one, one_mul, zpow_natCast]

/-- **Section 4.3 ($W^{1,2}$ equality rigidity below the degree-$j$ Nitsche bound on
$\mathbb{A}(r_\circ / r, r_\circ)$)**: for $0 < j$, $1 < r$, and $1 < R$ with
`¬ generalNitscheBound j r R`, any Sobolev mapping
$h \in \mathcal{H}_j(\mathbb{A}(r_\circ / r, r_\circ), \mathbb{A}(1, R))$ attaining the minimum
Dirichlet energy agrees almost everywhere with $e^{i\theta} g^\diamond(z)$ for some
$\theta \in \mathbb{R}$, with no classical continuity or $C^1$ assumption on $h$. -/
public theorem ae_eq_rotate_squeezingHarmonicMap_of_not_generalNitscheBound {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : ¬ generalNitscheBound j r R) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ)
      (criticalNitscheRadius j R / r) (criticalNitscheRadius j R) 1 R)
    (hmin : planarDirichletEnergy
        (openAnnulus (criticalNitscheRadius j R / r) (criticalNitscheRadius j R)) h =
      planarDirichletEnergy
        (openAnnulus (criticalNitscheRadius j R / r) (criticalNitscheRadius j R))
        (squeezingHarmonicMap j R)) :
    ∃ θ : ℝ, h =ᵐ[volume.restrict
        (openAnnulus (criticalNitscheRadius j R / r) (criticalNitscheRadius j R))]
      fun z ↦ Complex.exp ((θ : ℂ) * I) * squeezingHarmonicMap j R z := by
  set r₀ := criticalNitscheRadius j R
  set ρ := r₀ / r
  obtain ⟨hr₀, hρ_pos, _, hρ_lt_r₀, hnb₀, hc₁_eq, hlog_eq⟩ :=
    squeezing_annulus_params hj hr hR hnb
  have hc₁_lo : -(j : ℝ) ^ 2 ≤ stationaryConst j r₀ R := hc₁_eq.ge
  have hc₁_neg : stationaryConst j r₀ R < 0 := by
    rw [hc₁_eq]; exact neg_lt_zero.mpr (sq_pos_of_pos (Nat.cast_pos.mpr hj))
  have hweak_pde := weak_polar_pde_of_nonelastic_minimizer hj hρ_pos hρ_lt_r₀ hr₀ hR hnb₀
    hc₁_lo hc₁_neg hh (by
      rw [hmin, planarDirichletEnergy_squeezingHarmonicMap hj hr hR hnb, hc₁_eq, hlog_eq]
      ring)
  obtain ⟨h_rep, hh_rep_cont, hh_rep_cd, hh_ae_rep⟩ :=
    exists_contDiffOn_rep_of_weak_polar_pde hj hρ_pos hρ_lt_r₀ hR hc₁_lo hh
      hweak_pde.1 hweak_pde.2
  have hh_rep : h_rep ∈ degreeJSobolevAnnulusClass (j : ℤ) ρ r₀ 1 R :=
    degreeJSobolevAnnulusClass_congr_ae hh hh_ae_rep
  have hmin_rep : planarDirichletEnergy (openAnnulus ρ r₀) h_rep =
      planarDirichletEnergy (openAnnulus ρ r₀) (squeezingHarmonicMap j R) :=
    (planarDirichletEnergy_openAnnulus_congr_ae_of_mem hh hh_ae_rep).symm.trans hmin
  obtain ⟨θ, hrot_rep⟩ := eqOn_rotate_squeezingHarmonicMap_of_contDiffOn
    hj hr hR hnb hh_rep hh_rep_cont hh_rep_cd hmin_rep
  refine ⟨θ, hh_ae_rep.trans ?_⟩
  exact (ae_restrict_mem (isOpen_openAnnulus ρ r₀).measurableSet).mono fun z hz ↦
    hrot_rep (mem_closedAnnulus.mpr ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩)

/-- **Section 4.3 (Equality rigidity on `closedAnnulus` below the degree-$j$ Nitsche bound on
$\mathbb{A}(r_\circ / r, r_\circ)$)**: for $0 < j$, $1 < r$, and $1 < R$ with
`¬ generalNitscheBound j r R`, any continuous mapping
$h \in \mathcal{H}_j(\mathbb{A}(r_\circ / r, r_\circ), \mathbb{A}(1, R))$ attaining the minimum
Dirichlet energy equals $e^{i\theta} g^\diamond(z)$ for some $\theta \in \mathbb{R}$. -/
public theorem eqOn_rotate_squeezingHarmonicMap_of_not_generalNitscheBound {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : ¬ generalNitscheBound j r R) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ)
      (criticalNitscheRadius j R / r) (criticalNitscheRadius j R) 1 R)
    (hcont : ContinuousOn h
      (closedAnnulus (criticalNitscheRadius j R / r) (criticalNitscheRadius j R)))
    (hmin : planarDirichletEnergy
        (openAnnulus (criticalNitscheRadius j R / r) (criticalNitscheRadius j R)) h =
      planarDirichletEnergy
        (openAnnulus (criticalNitscheRadius j R / r) (criticalNitscheRadius j R))
        (squeezingHarmonicMap j R)) :
    ∃ θ : ℝ, EqOn h
      (fun z ↦ Complex.exp ((θ : ℂ) * I) * squeezingHarmonicMap j R z)
      (closedAnnulus (criticalNitscheRadius j R / r) (criticalNitscheRadius j R)) := by
  obtain ⟨_, hρ_pos, _, hρ_lt_r₀, _, _, _⟩ := squeezing_annulus_params hj hr hR hnb
  obtain ⟨θ, hae⟩ := ae_eq_rotate_squeezingHarmonicMap_of_not_generalNitscheBound
    hj hr hR hnb hh hmin
  refine ⟨θ, eqOn_closedAnnulus_of_ae_eq hρ_pos.le hρ_lt_r₀ hcont ?_ hae⟩
  refine continuousOn_const.mul ((contDiffOn_squeezingHarmonicMap hj hR).continuousOn.mono ?_)
  intro z hz h0
  have h1 := (mem_closedAnnulus.mp hz).1
  rw [h0, norm_zero] at h1
  linarith

/-- **Section 4.3 ($W^{1,2}$ equality rigidity below the degree-$j$ Nitsche bound on
$\mathbb{A}(1, r)$)**: for $0 < j$, $1 < r$, and $1 < R$ with `¬ generalNitscheBound j r R`, any
Sobolev mapping $h \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$ attaining the minimum
Dirichlet energy satisfies $h(z) = e^{i\theta} g^\diamond(r_\circ z / r)$ almost everywhere on
`openAnnulus 1 r` for some $\theta \in \mathbb{R}$, with no classical continuity or $C^1$
assumption on $h$. -/
public theorem ae_eq_rotate_unitSqueezingHarmonicMap_of_not_generalNitscheBound {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : ¬ generalNitscheBound j r R) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R)
    (hmin : planarDirichletEnergy (openAnnulus 1 r) h =
      planarDirichletEnergy (openAnnulus 1 r) (unitSqueezingHarmonicMap j r R)) :
    ∃ θ : ℝ, h =ᵐ[volume.restrict (openAnnulus 1 r)]
      fun z ↦ Complex.exp ((θ : ℂ) * I) * unitSqueezingHarmonicMap j r R z := by
  set r₀ := criticalNitscheRadius j R
  set ρ := r₀ / r
  have hr₀ : 1 < r₀ := one_lt_criticalNitscheRadius hj hR
  have hρ_pos : 0 < ρ := div_pos (zero_lt_one.trans hr₀) (zero_lt_one.trans hr)
  have h1 : 1 / ρ⁻¹ = ρ := by rw [one_div, inv_inv]
  have hr_eq : r / ρ⁻¹ = r₀ := by
    dsimp [ρ]; field_simp [(zero_lt_one.trans hr₀).ne', (zero_lt_one.trans hr).ne']
  let h_sc : ℂ → ℂ := fun w ↦ (1 : ℂ) * h (((ρ⁻¹ : ℝ) : ℂ) * w)
  have hh_sc : h_sc ∈ degreeJSobolevAnnulusClass (j : ℤ) ρ r₀ 1 R := by
    have hs := mem_degreeJSobolevAnnulusClass_scale (α := 1) (β := ρ⁻¹)
      zero_lt_one (inv_pos.mpr hρ_pos) hh
    rwa [h1, hr_eq, one_mul, one_mul] at hs
  have hmin_sc : planarDirichletEnergy (openAnnulus ρ r₀) h_sc =
      planarDirichletEnergy (openAnnulus ρ r₀) (squeezingHarmonicMap j R) := by
    have hE_sc := planarDirichletEnergy_scale (r₁ := 1) (r₂ := r) (α := 1) (β := ρ⁻¹)
      zero_lt_one (inv_pos.mpr hρ_pos) h
    rw [h1, hr_eq, one_pow, one_mul, ofReal_one] at hE_sc
    rw [show planarDirichletEnergy (openAnnulus ρ r₀) h_sc =
        planarDirichletEnergy (openAnnulus 1 r) h from hE_sc,
      hmin, planarDirichletEnergy_unitSqueezingHarmonicMap hj hr hR hnb,
      planarDirichletEnergy_squeezingHarmonicMap hj hr hR hnb]
  obtain ⟨θ, hrot⟩ := ae_eq_rotate_squeezingHarmonicMap_of_not_generalNitscheBound
    hj hr hR hnb hh_sc hmin_sc
  let ΦL : ℂ →L[ℝ] ℂ := ρ • ContinuousLinearMap.id ℝ ℂ
  let Φ : ℂ → ℂ := fun z ↦ ((ρ : ℝ) : ℂ) * z
  have hΦ_eq : Φ = ⇑ΦL := by ext z; simp [Φ, ΦL, Complex.real_smul]
  have hΦ_diff : DifferentiableOn ℝ Φ (openAnnulus 1 r) := by
    rw [hΦ_eq]; exact ΦL.differentiable.differentiableOn
  have hΦ_inj : InjOn Φ (openAnnulus 1 r) :=
    (mul_right_injective₀ (ofReal_ne_zero.mpr hρ_pos.ne')).injOn
  have hΦ_maps : MapsTo Φ (openAnnulus 1 r) (openAnnulus ρ r₀) := by
    intro z hz
    rcases mem_openAnnulus.mp hz with ⟨hz1, hz2⟩
    rw [mem_openAnnulus, norm_mul, norm_real, Real.norm_of_nonneg hρ_pos.le]
    refine ⟨?_, ?_⟩
    · calc ρ = ρ * 1 := (mul_one ρ).symm
        _ < ρ * ‖z‖ := mul_lt_mul_of_pos_left hz1 hρ_pos
    · calc ρ * ‖z‖ < ρ * r := mul_lt_mul_of_pos_left hz2 hρ_pos
        _ = r₀ := div_mul_cancel₀ r₀ (zero_lt_one.trans hr).ne'
  have hΦ_det : ∀ z ∈ openAnnulus 1 r, ρ ^ 2 ≤ |(fderiv ℝ Φ z).det| := by
    intro z _
    rw [hΦ_eq, ΦL.fderiv]
    have hdet_val : ΦL.det = ρ ^ 2 := by
      change LinearMap.det (ΦL : ℂ →ₗ[ℝ] ℂ) = ρ ^ 2
      rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
      simp [ΦL, LinearMap.toMatrix_apply]
      ring
    rw [hdet_val, abs_of_pos (pow_pos hρ_pos 2)]
  have hac := Measure.absolutelyContinuous_of_le_smul
    (map_restrict_le_smul_restrict_of_differentiableOn (μ := volume) (isOpen_openAnnulus 1 r)
      hΦ_diff hΦ_inj hΦ_maps (pow_pos hρ_pos 2) hΦ_det)
  have hmΦ : AEMeasurable Φ (volume.restrict (openAnnulus 1 r)) :=
    hΦ_diff.continuousOn.aemeasurable (isOpen_openAnnulus 1 r).measurableSet
  refine ⟨θ, ?_⟩
  filter_upwards [ae_comp_of_map_absolutelyContinuous hmΦ hac hrot] with z h_eq
  dsimp only [h_sc, Φ] at h_eq
  rw [one_mul, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hρ_pos.ne',
    ofReal_one, one_mul] at h_eq
  simpa only [unitSqueezingHarmonicMap_def] using h_eq

/-- **Section 4.3 (Equality rigidity on `closedAnnulus` below the degree-$j$ Nitsche bound on
$\mathbb{A}(1, r)$)**: for $0 < j$, $1 < r$, and $1 < R$ with `¬ generalNitscheBound j r R`, any
continuous mapping $h \in \mathcal{H}_j(\mathbb{A}(1, r), \mathbb{A}(1, R))$ attaining the minimum
Dirichlet energy equals $e^{i\theta} g^\diamond(r_\circ z / r)$ for some $\theta \in \mathbb{R}$ on
`closedAnnulus 1 r`. -/
public theorem eqOn_rotate_unitSqueezingHarmonicMap_of_not_generalNitscheBound {j : ℕ} {r R : ℝ}
    (hj : 0 < j) (hr : 1 < r) (hR : 1 < R) (hnb : ¬ generalNitscheBound j r R) {h : ℂ → ℂ}
    (hh : h ∈ degreeJSobolevAnnulusClass (j : ℤ) 1 r 1 R)
    (hcont : ContinuousOn h (closedAnnulus 1 r))
    (hmin : planarDirichletEnergy (openAnnulus 1 r) h =
      planarDirichletEnergy (openAnnulus 1 r) (unitSqueezingHarmonicMap j r R)) :
    ∃ θ : ℝ, EqOn h
      (fun z ↦ Complex.exp ((θ : ℂ) * I) * unitSqueezingHarmonicMap j r R z)
      (closedAnnulus 1 r) := by
  set r₀ := criticalNitscheRadius j R
  set ρ := r₀ / r
  have hr₀ : 1 < r₀ := one_lt_criticalNitscheRadius hj hR
  have hρ_pos : 0 < ρ := div_pos (zero_lt_one.trans hr₀) (zero_lt_one.trans hr)
  obtain ⟨θ, hae⟩ := ae_eq_rotate_unitSqueezingHarmonicMap_of_not_generalNitscheBound
    hj hr hR hnb hh hmin
  refine ⟨θ, eqOn_closedAnnulus_of_ae_eq zero_le_one hr hcont ?_ hae⟩
  have hunit_cont : ContinuousOn (unitSqueezingHarmonicMap j r R) (closedAnnulus 1 r) := by
    have hcomp : ContinuousOn (fun z : ℂ ↦ squeezingHarmonicMap j R (((ρ : ℝ) : ℂ) * z))
        (closedAnnulus 1 r) := by
      refine (contDiffOn_squeezingHarmonicMap hj hR).continuousOn.comp
        (continuousOn_const.mul continuousOn_id) fun z hz h0 ↦ ?_
      have h1 : 0 < ‖((ρ : ℝ) : ℂ) * z‖ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hρ_pos.le]
        exact mul_pos hρ_pos (zero_lt_one.trans_le (mem_closedAnnulus.mp hz).1)
      rw [h0, norm_zero] at h1
      exact h1.false
    exact hcomp.congr fun z _ ↦ (congrFun (unitSqueezingHarmonicMap_def j r R) z).symm
  exact continuousOn_const.mul hunit_cont

end EqualityRigidity

end Papers.arxiv_2405_08902

end
