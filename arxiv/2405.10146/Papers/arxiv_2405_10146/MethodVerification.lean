module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Toon Ingelaere, Giovanni
   Samaey, "Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods",
   arXiv:2405.10146 (2024), https://arxiv.org/abs/2405.10146. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2405_10146/README.md.
-/

public import Papers.arxiv_2405_10146.EstimatorVerification
public import Papers.arxiv_2405_10146.SqrtPerturbation

import PaperLib.Analysis.Matrix.SqrtLipschitz

/-!
# Verification of Update Regularity for EnKF, DEnKF, EKI, and Matrix Square Roots

Formalization of the update-map regularity proofs and matrix square-root $L^p$ Lipschitz lemma in
Section 1.1 and Appendix A of Arne Bouillon, Toon Ingelaere, and Giovanni Samaey,
*Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods*
(`arXiv:2405.10146v1`, `ms.tex`), proved under standard Lean axioms:

1. **Ensemble Kalman filter (EnKF)**: `enkfGain`, `enkfFilterForm`, `enkfUpdate`, equivalence
   between the filtering form and update form, continuity and $L^{\ge 2}$ closure of `enkfGain`, and
   `isUpdateLipschitz_enkfUpdate`.
2. **Deterministic ensemble Kalman filter (DEnKF)**: `denkfFilterForm`, `denkfUpdate`, equivalence
   between `\label{ex:intro:ipm:denkf}` and `\label{lmm:apdx-proofs:denkf}`, and
   `isUpdateLipschitz_denkfUpdate`.
3. **Ensemble Kalman inversion (EKI) and enlarged-space identification**: `ekiGain`, `ekiUpdate`,
   continuity and $L^{\ge 2}$ closure of `ekiGain`, `isUpdateLipschitz_ekiUpdate`, `ekiEnlargedH`,
   and the enlarged-space EnKF identification `enkfUpdate_enlarged_fst_eq_ekiUpdate`.
4. **Matrix square-root regularity**:
   `l2_opNorm_cfcSqrt_sub_le_of_posSemidef`, `continuousOn_cfcSqrt_posSemidef`,
   `continuous_cfcSqrt_posSemidefPart`, `memLpGeTwo_cfcSqrt_posSemidef`, and
   `rvLpNorm_cfcSqrt_sub_le_sqrt_two_div`.

## Main declarations

* **EnKF**: `enkfGain`, `enkfGain_def`, `enkfGain_apply`, `enkfGain_eq_of_posSemidef`,
  `enkfFilterForm`, `enkfFilterForm_def`, `enkfFilterForm_apply`, `enkfUpdate`, `enkfUpdate_def`,
  `enkfUpdate_apply`, `enkfUpdate_eq_enkfFilterForm`, `enkfUpdate_eq_of_posSemidef`,
  `continuous_enkfGain`, `aestronglyMeasurable_enkfGain`, `memLpGeTwo_enkfGain`,
  `isUpdateLipschitz_enkfUpdate`.
* **DEnKF**: `denkfFilterForm`, `denkfFilterForm_def`, `denkfFilterForm_apply`, `denkfUpdate`,
  `denkfUpdate_def`, `denkfUpdate_apply`, `denkfUpdate_eq_denkfFilterForm`,
  `denkfUpdate_eq_of_posSemidef`, `isUpdateLipschitz_denkfUpdate`.
* **EKI**: `ekiGain`, `ekiGain_def`, `ekiGain_apply`, `ekiGain_eq_of_posSemidef`, `ekiUpdate`,
  `ekiUpdate_def`, `ekiUpdate_apply`, `ekiUpdate_eq_of_posSemidef`, `continuous_ekiGain`,
  `aestronglyMeasurable_ekiGain`, `memLpGeTwo_ekiGain`, `isUpdateLipschitz_ekiUpdate`,
  `ekiEnlargedH`, `ekiEnlargedH_def`, `ekiEnlargedH_apply`,
  `enkfUpdate_enlarged_fst_eq_ekiUpdate`.
* **Matrix square root**: `l2_opNorm_cfcSqrt_sub_le_of_posSemidef`,
  `continuousOn_cfcSqrt_posSemidef`, `continuous_cfcSqrt_posSemidefPart`,
  `aestronglyMeasurable_cfcSqrt_posSemidef`, `memLpGeTwo_cfcSqrt_posSemidef`,
  `rvLpNorm_cfcSqrt_sub_le_of_left_bound`, `rvLpNorm_cfcSqrt_sub_le_sqrt_two_div`,
  `rvLpNorm_cfcSqrt_sub_le_sqrt_two_div_of_one_le`.

## Source correspondence

Anchored to `ms.tex`, Section 1.1 and Appendix A:
* `\label{ex:intro:ipm:enkf}`, `\label{lmm:apdx-proofs:enkf}` (`ms.tex`, lines 83, 549–563):
  `enkfGain`, `enkfFilterForm`, `enkfUpdate`, `enkfUpdate_eq_enkfFilterForm`,
  `isUpdateLipschitz_enkfUpdate`.
* `\label{ex:intro:ipm:denkf}`, `\label{lmm:apdx-proofs:denkf}` (`ms.tex`, lines 90, 567–576):
  `denkfFilterForm`, `denkfUpdate`, `denkfUpdate_eq_denkfFilterForm`,
  `isUpdateLipschitz_denkfUpdate`.
* `\label{ex:intro:ipm:eki}`, `\label{lmm:apdx-proofs:enkf}` (`ms.tex`, lines 109, 563–564):
  `ekiGain`, `ekiUpdate`, `isUpdateLipschitz_ekiUpdate`, `ekiEnlargedH`,
  `enkfUpdate_enlarged_fst_eq_ekiUpdate`.
* `\label{lmm:apdx-proofs:ipm:sqrtm}` (`ms.tex`, lines 578–580):
  `continuousOn_cfcSqrt_posSemidef`, `continuous_cfcSqrt_posSemidefPart`,
  `memLpGeTwo_cfcSqrt_posSemidef`, `rvLpNorm_cfcSqrt_sub_le_sqrt_two_div`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2405_10146

open ProbabilityTheory

universe u

/-! ### 1. Shared Continuity, $L^p$, and Gaussian Helpers -/

section SharedHelpers

private lemma ofLp_add' {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    (x + y).ofLp = x.ofLp + y.ofLp := rfl

private lemma ofLp_sub' {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    (x - y).ofLp = x.ofLp - y.ofLp := rfl

private lemma norm_selfAdjoint_coe_sub {d : ℕ}
    (A B : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
    ‖(A : Matrix (Fin d) (Fin d) ℝ) - (B : Matrix (Fin d) (Fin d) ℝ)‖ = ‖A - B‖ := by
  rw [← AddSubgroup.coe_sub, AddSubgroup.coe_norm]

private lemma continuous_of_local_bound {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {f : X → Y}
    (h : ∀ x : X, ∃ C ≥ (0 : ℝ), ∀ y : X, ‖f x - f y‖ ≤ C * ‖x - y‖) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨C, hC, hx⟩ := h x
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / (C + 1), by positivity, fun {y} hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  rw [norm_sub_rev (f y) (f x)]
  have hxy : ‖x - y‖ ≤ ε / (C + 1) := by rw [norm_sub_rev]; exact hy.le
  calc ‖f x - f y‖
      ≤ C * ‖x - y‖ := hx y
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hxy hC
    _ < ε := by
        have hpos : 0 < C + 1 := by linarith
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith

private lemma rvLpNorm_hasLaw_stdGaussian {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {dξ : ℕ} {ξ : Ω' → EuclideanSpace ℝ (Fin dξ)}
    (hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P') (q : ℝ) :
    rvLpNorm P' q ξ = rvLpNorm (stdGaussian (EuclideanSpace ℝ (Fin dξ))) q id := by
  rw [rvLpNorm_def, rvLpNorm_def, ← hξ.map_eq, integral_map hξ.aemeasurable]
  · simp
  · exact (continuous_norm.aemeasurable.pow_const q).aestronglyMeasurable

private lemma rvLpNorm_le_const_mul {Ω' E F : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F] {q C : ℝ} (hq : 0 < q)
    (hC : 0 ≤ C) {f : Ω' → E} {g : Ω' → F} (hf_meas : AEStronglyMeasurable f P')
    (hg_mem : MemLp g (ENNReal.ofReal q) P') (hpt : ∀ ω', ‖f ω'‖ ≤ C * ‖g ω'‖) :
    rvLpNorm P' q f ≤ C * rvLpNorm P' q g := by
  have hle := rvLpNorm_le_of_norm_le hq hf_meas (hg_mem.const_smul C) fun ω' ↦ by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using hpt ω'
  have hsmul : (C • g) = fun ω' ↦ C • g ω' := rfl
  rw [hsmul, rvLpNorm_smul hq C g, Real.norm_eq_abs, abs_of_nonneg hC] at hle
  exact hle

private lemma rvLpNorm_const_matrixMulVec_le {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {m n : ℕ} {q : ℝ} (hq : 0 < q) (A : Matrix (Fin m) (Fin n) ℝ)
    {x : Ω' → EuclideanSpace ℝ (Fin n)} (hx : MemLp x (ENNReal.ofReal q) P') :
    rvLpNorm P' q (fun ω' ↦ WithLp.toLp 2 (A *ᵥ (x ω').ofLp)) ≤ ‖A‖ * rvLpNorm P' q x :=
  rvLpNorm_le_const_mul hq (norm_nonneg A)
    ((Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.comp_aestronglyMeasurable
      hx.aestronglyMeasurable)
    hx (fun ω' ↦ Matrix.l2_opNorm_mulVec A (x ω'))

private lemma rvLpNorm_constMat_mulVec_le_r {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {m n : ℕ} {p r MA : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r)
    (hMA : 0 ≤ MA) {A : Matrix (Fin m) (Fin n) ℝ} (hA : ‖A‖ ≤ MA)
    {x : Ω' → EuclideanSpace ℝ (Fin n)} (hx : MemLpGeTwo P' x) :
    rvLpNorm P' p (fun ω' ↦ WithLp.toLp 2 (A *ᵥ (x ω').ofLp)) ≤ MA * rvLpNorm P' r x :=
  (rvLpNorm_const_matrixMulVec_le (by linarith) A (hx.memLp p hp)).trans
    (mul_le_mul hA (rvLpNorm_le_of_le (by linarith) hpr (hx.memLp r (hp.trans hpr)))
      (rvLpNorm_nonneg _ _ _) hMA)

private lemma rvLpNorm_gainDiff_mulVec_le {Ω' Eθ : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [NormedAddCommGroup Eθ] [NormedSpace ℝ Eθ] {m n : ℕ}
    {p r MdK Mres : ℝ} (hp : 2 ≤ p) (h2pr : 2 * p ≤ r) (hMdK : 0 ≤ MdK)
    {K₁ : Matrix (Fin m) (Fin n) ℝ} {K₂ : Ω' → Matrix (Fin m) (Fin n) ℝ}
    (hK₂ : MemLpGeTwo P' K₂) {θ₁ : Eθ} {θ₂ : Ω' → Eθ} (hθ₂ : MemLpGeTwo P' θ₂)
    (hpt : ∀ ω', ‖K₁ - K₂ ω'‖ ≤ MdK * ‖θ₁ - θ₂ ω'‖) {res₂ : Ω' → EuclideanSpace ℝ (Fin n)}
    (hres₂ : MemLpGeTwo P' res₂) (hres₂_bd : rvLpNorm P' (2 * p) res₂ ≤ Mres) :
    rvLpNorm P' p (fun ω' ↦ WithLp.toLp 2 ((K₁ - K₂ ω') *ᵥ (res₂ ω').ofLp)) ≤
      MdK * Mres * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') := by
  have hp0 : 0 < p := by linarith
  have h2p : 2 ≤ 2 * p := by linarith
  have h2p0 : 0 < 2 * p := by linarith
  have hKdiff : MemLpGeTwo P' (fun ω' ↦ K₁ - K₂ ω') := (MemLpGeTwo.const K₁).sub hK₂
  have hθdiff : MemLpGeTwo P' (fun ω' ↦ θ₁ - θ₂ ω') := (MemLpGeTwo.const θ₁).sub hθ₂
  have hKdiff_bd : rvLpNorm P' (2 * p) (fun ω' ↦ K₁ - K₂ ω') ≤
      MdK * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') :=
    (rvLpNorm_le_const_mul h2p0 hMdK hKdiff.aestronglyMeasurable (hθdiff.memLp (2 * p) h2p)
      hpt).trans (mul_le_mul_of_nonneg_left
        (rvLpNorm_le_of_le h2p0 h2pr (hθdiff.memLp r (h2p.trans h2pr))) hMdK)
  have hholder := rvLpNorm_matrixMulVec_le_two_mul hp0 (hKdiff.memLp (2 * p) h2p)
    (hres₂.memLp (2 * p) h2p)
  calc rvLpNorm P' p (fun ω' ↦ WithLp.toLp 2 ((K₁ - K₂ ω') *ᵥ (res₂ ω').ofLp))
      ≤ rvLpNorm P' (2 * p) (fun ω' ↦ K₁ - K₂ ω') * rvLpNorm P' (2 * p) res₂ := hholder
    _ ≤ (MdK * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω')) * Mres :=
        mul_le_mul hKdiff_bd hres₂_bd (rvLpNorm_nonneg _ _ _)
          (mul_nonneg hMdK (rvLpNorm_nonneg _ _ _))
    _ = MdK * Mres * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') := by ring

private lemma norm_const_le_of_rvLpNorm_ball {Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {r d : ℝ} (hr : 2 ≤ r)
    {θ₀ : Ω → E} (hθ₀ : MemLpGeTwo P θ₀) {θ₁ : E}
    (hb : rvLpNorm P' r ((fun _ ↦ θ₁) - θ₀ ∘ π) ≤ d) :
    ‖θ₁‖ ≤ rvLpNorm P 2 θ₀ + d := by
  have hθ₀_mp : MemLpGeTwo P' (θ₀ ∘ π) := hθ₀.comp_measurePreserving hπ
  have hdiff_two : rvLpNorm P' 2 ((fun _ ↦ θ₁) - θ₀ ∘ π) ≤ d :=
    (rvLpNorm_le_of_le two_pos hr
      (((MemLpGeTwo.const θ₁).sub hθ₀_mp).memLp r hr)).trans hb
  have hsplit : (fun _ : Ω' ↦ θ₁) =
      fun ω' ↦ θ₀ (π ω') + ((fun _ : Ω' ↦ θ₁) - θ₀ ∘ π) ω' := by
    ext ω'; simp
  have htri : rvLpNorm P' 2 (fun _ : Ω' ↦ θ₁) ≤
      rvLpNorm P' 2 (θ₀ ∘ π) + rvLpNorm P' 2 ((fun _ ↦ θ₁) - θ₀ ∘ π) := by
    conv_lhs => rw [hsplit]
    exact rvLpNorm_add_le one_le_two (hθ₀_mp.memLp 2 le_rfl)
      (((MemLpGeTwo.const θ₁).sub hθ₀_mp).memLp 2 le_rfl)
  rw [rvLpNorm_const (P := P') two_pos,
    rvLpNorm_comp_measurePreserving hθ₀.aestronglyMeasurable hπ] at htri
  exact htri.trans (add_le_add le_rfl hdiff_two)

private lemma rvLpNorm_ball_add_const {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P'] [NormedAddCommGroup E]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {q r d : ℝ} (hq : 2 ≤ q) (hqr : q ≤ r)
    {θ₀ : Ω → E} (hθ₀ : MemLpGeTwo P θ₀) {θ₂ : Ω' → E} (hθ₂ : MemLpGeTwo P' θ₂)
    (hb : rvLpNorm P' r (θ₂ - θ₀ ∘ π) ≤ d) :
    rvLpNorm P' q θ₂ ≤ rvLpNorm P q θ₀ + d := by
  have hθ₀_mp : MemLpGeTwo P' (θ₀ ∘ π) := hθ₀.comp_measurePreserving hπ
  have hdiff : rvLpNorm P' q (θ₂ - θ₀ ∘ π) ≤ d :=
    (rvLpNorm_le_of_le (by linarith) hqr ((hθ₂.sub hθ₀_mp).memLp r (hq.trans hqr))).trans hb
  have hsplit : θ₂ = fun ω' ↦ θ₀ (π ω') + (θ₂ - θ₀ ∘ π) ω' := by ext ω'; simp
  have htri : rvLpNorm P' q θ₂ ≤ rvLpNorm P' q (θ₀ ∘ π) + rvLpNorm P' q (θ₂ - θ₀ ∘ π) := by
    conv_lhs => rw [hsplit]
    exact rvLpNorm_add_le (by linarith) (hθ₀_mp.memLp q hq) ((hθ₂.sub hθ₀_mp).memLp q hq)
  rw [rvLpNorm_comp_measurePreserving hθ₀.aestronglyMeasurable hπ] at htri
  exact htri.trans (add_le_add le_rfl hdiff)

private lemma rvLpNorm_sub_add_le {Ω' E : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [NormedAddCommGroup E] {p : ℝ} (hp : 2 ≤ p) {f t₁ t₂ t₃ : Ω' → E}
    (hf : f = fun ω' ↦ t₁ ω' - t₂ ω' + t₃ ω')
    (h1 : MemLpGeTwo P' t₁) (h2 : MemLpGeTwo P' t₂) (h3 : MemLpGeTwo P' t₃) :
    rvLpNorm P' p f ≤ rvLpNorm P' p t₁ + rvLpNorm P' p t₂ + rvLpNorm P' p t₃ := by
  have hp1 : 1 ≤ p := by linarith
  have m1 := h1.memLp p hp
  have m2 := h2.memLp p hp
  have m3 := h3.memLp p hp
  rw [hf]
  exact (rvLpNorm_add_le hp1 (m1.sub m2) m3).trans
    (add_le_add (rvLpNorm_sub_le hp1 m1 m2) le_rfl)

private lemma lip_three_terms_le {a du dθ dg Cu Cθ Cg cψ : ℝ}
    (hdu : 0 ≤ du) (hdθ : 0 ≤ dθ) (hdg : 0 ≤ dg)
    (hCu : Cu ≤ cψ) (hCθ : Cθ ≤ cψ) (hCg : Cg ≤ cψ)
    (hmain : a ≤ Cu * du + Cθ * dθ + Cg * dg) :
    a ≤ cψ * (du + dθ + dg) := by
  have h1 : Cu * du ≤ cψ * du := mul_le_mul_of_nonneg_right hCu hdu
  have h2 : Cθ * dθ ≤ cψ * dθ := mul_le_mul_of_nonneg_right hCθ hdθ
  have h3 : Cg * dg ≤ cψ * dg := mul_le_mul_of_nonneg_right hCg hdg
  linarith

private lemma exists_locallyBounded_ball_max {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {P : Measure Ω}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    (hAdm : IsLocallyBoundedFamily P IsAdmissible) {u₀ : Ω → EuclideanSpace ℝ (Fin du)}
    (hu₀ : MemLpGeTwo P u₀) {p : ℝ} (hp : 2 ≤ p) :
    ∃ rad > (0 : ℝ), ∃ Cg > (0 : ℝ), ∃ r ≥ (2 : ℝ),
      p ≤ r ∧ 2 * p ≤ r ∧
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (π : Ω' → Ω), MeasurePreserving π P' P →
        ∀ {g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}, IsAdmissible g →
          ∀ {u : Ω' → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P' u →
            rvLpNorm P' r (u - u₀ ∘ π) ≤ rad → rvLpNorm P' (2 * p) (evalModel g π u) ≤ Cg := by
  obtain ⟨rad, hrad, Cg, hCg, r₀, hr₀, hloc⟩ :=
    (isLocallyBoundedFamily_iff.mp hAdm) (2 * p) (by linarith) hu₀
  refine ⟨rad, hrad, Cg, hCg, max (2 * p) r₀, (by linarith : 2 ≤ 2 * p).trans (le_max_left _ _),
    (by linarith : p ≤ 2 * p).trans (le_max_left _ _), le_max_left _ _,
    fun Ω' _ P' _ π hπ g hg u hu hb ↦ ?_⟩
  exact hloc Ω' P' π hπ hg hu <|
    (rvLpNorm_le_of_le (by linarith) (le_max_right (2 * p) r₀)
      ((hu.sub (hu₀.comp_measurePreserving hπ)).memLp (max (2 * p) r₀)
        (hr₀.trans (le_max_right _ _)))).trans hb

end SharedHelpers

/-! ### 2. Ensemble Kalman Filter (EnKF) -/

section EnKF

/-- Regularized Kalman gain matrix $K(\theta) = \theta H^\top (H I^+(\theta) H^\top + \Gamma)^{-1}$
for the ensemble Kalman filter and DEnKF. -/
def enkfGain {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ) (Γ : Matrix (Fin dy) (Fin dy) ℝ)
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin dy) ℝ :=
  kalmanGainOp H Γ (θ : Matrix (Fin d) (Fin d) ℝ)
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.2)

/-- Definitional expansion of `enkfGain`. -/
theorem enkfGain_def {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ) (Γ : Matrix (Fin dy) (Fin dy) ℝ)
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
    enkfGain H Γ θ = kalmanGainOp H Γ (θ : Matrix (Fin d) (Fin d) ℝ)
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.2) := by
  unfold enkfGain; rfl

/-- Entrywise evaluation formula for `enkfGain`. -/
@[simp, grind =]
theorem enkfGain_apply {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ) (Γ : Matrix (Fin dy) (Fin dy) ℝ)
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) (i : Fin d) (j : Fin dy) :
    enkfGain H Γ θ i j =
      ((θ : Matrix (Fin d) (Fin d) ℝ) * Hᵀ *
        (H * (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.2).posSemidefPart * Hᵀ + Γ)⁻¹) i j := by
  unfold enkfGain; rfl

/-- When `θ` is positive semidefinite, `enkfGain H Γ θ` reduces to
`θ * Hᵀ * (H * θ * Hᵀ + Γ)⁻¹`. -/
theorem enkfGain_eq_of_posSemidef {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ)
    (Γ : Matrix (Fin dy) (Fin dy) ℝ) {θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)}
    (hθ : (θ : Matrix (Fin d) (Fin d) ℝ).PosSemidef) :
    enkfGain H Γ θ =
      (θ : Matrix (Fin d) (Fin d) ℝ) * Hᵀ *
        (H * (θ : Matrix (Fin d) (Fin d) ℝ) * Hᵀ + Γ)⁻¹ := by
  rw [enkfGain_def, kalmanGainOp_eq_of_posSemidef H Γ hθ]

/-- EnKF filtering form (`\label{ex:intro:ipm:enkf}`, `ms.tex:83`):
$(I - K H) g + K (y_{n+1} + \sqrt{\Gamma} \xi)$. -/
def enkfFilterForm {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ) (Γ : Matrix (Fin dy) (Fin dy) ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin dy)) (n : ℕ) (g : EuclideanSpace ℝ (Fin d))
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) (ξ : EuclideanSpace ℝ (Fin dy)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((1 - enkfGain H Γ θ * H) *ᵥ g.ofLp +
    enkfGain H Γ θ *ᵥ ((y (n + 1)).ofLp + CFC.sqrt Γ *ᵥ ξ.ofLp))

/-- Definitional expansion of `enkfFilterForm`. -/
theorem enkfFilterForm_def {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ)
    (Γ : Matrix (Fin dy) (Fin dy) ℝ) (y : ℕ → EuclideanSpace ℝ (Fin dy)) :
    enkfFilterForm (d := d) H Γ y = fun n g θ ξ ↦
      WithLp.toLp 2 ((1 - enkfGain H Γ θ * H) *ᵥ g.ofLp +
        enkfGain H Γ θ *ᵥ ((y (n + 1)).ofLp + CFC.sqrt Γ *ᵥ ξ.ofLp)) := by
  unfold enkfFilterForm; rfl

/-- Pointwise evaluation formula for `enkfFilterForm`. -/
@[simp, grind =]
theorem enkfFilterForm_apply {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ)
    (Γ : Matrix (Fin dy) (Fin dy) ℝ) (y : ℕ → EuclideanSpace ℝ (Fin dy)) (n : ℕ)
    (g : EuclideanSpace ℝ (Fin d)) (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ))
    (ξ : EuclideanSpace ℝ (Fin dy)) :
    enkfFilterForm H Γ y n g θ ξ =
      WithLp.toLp 2 ((1 - enkfGain H Γ θ * H) *ᵥ g.ofLp +
        enkfGain H Γ θ *ᵥ ((y (n + 1)).ofLp + CFC.sqrt Γ *ᵥ ξ.ofLp)) := by
  unfold enkfFilterForm; rfl

/-- EnKF particle update map $\Psi_n^g(u, \theta, \xi) = g + K(y_{n+1} - H g + \sqrt{\Gamma}\xi)$
(`\label{lmm:apdx-proofs:enkf}`, `ms.tex:552`). -/
def enkfUpdate {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ) (Γ : Matrix (Fin dy) (Fin dy) ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin dy)) (n : ℕ) (_u g : EuclideanSpace ℝ (Fin d))
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) (ξ : EuclideanSpace ℝ (Fin dy)) :
    EuclideanSpace ℝ (Fin d) :=
  g + WithLp.toLp 2
    (enkfGain H Γ θ *ᵥ ((y (n + 1)).ofLp - H *ᵥ g.ofLp + CFC.sqrt Γ *ᵥ ξ.ofLp))

/-- Definitional expansion of `enkfUpdate`. -/
theorem enkfUpdate_def {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ) (Γ : Matrix (Fin dy) (Fin dy) ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin dy)) :
    enkfUpdate (d := d) H Γ y = fun n _ g θ ξ ↦
      g + WithLp.toLp 2
        (enkfGain H Γ θ *ᵥ ((y (n + 1)).ofLp - H *ᵥ g.ofLp + CFC.sqrt Γ *ᵥ ξ.ofLp)) := by
  unfold enkfUpdate; rfl

/-- Pointwise evaluation formula for `enkfUpdate`. -/
@[simp, grind =]
theorem enkfUpdate_apply {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ) (Γ : Matrix (Fin dy) (Fin dy) ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin dy)) (n : ℕ) (u g : EuclideanSpace ℝ (Fin d))
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) (ξ : EuclideanSpace ℝ (Fin dy)) :
    enkfUpdate H Γ y n u g θ ξ =
      g + WithLp.toLp 2
        (enkfGain H Γ θ *ᵥ ((y (n + 1)).ofLp - H *ᵥ g.ofLp + CFC.sqrt Γ *ᵥ ξ.ofLp)) := by
  unfold enkfUpdate; rfl

/-- Equivalence of the innovation update `enkfUpdate` (`ms.tex:552`) and the filtering formula
`enkfFilterForm` (`\label{ex:intro:ipm:enkf}`, `ms.tex:83`). -/
theorem enkfUpdate_eq_enkfFilterForm {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ)
    (Γ : Matrix (Fin dy) (Fin dy) ℝ) (y : ℕ → EuclideanSpace ℝ (Fin dy)) (n : ℕ)
    (u g : EuclideanSpace ℝ (Fin d)) (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ))
    (ξ : EuclideanSpace ℝ (Fin dy)) :
    enkfUpdate H Γ y n u g θ ξ = enkfFilterForm H Γ y n g θ ξ := by
  ext i
  simp only [enkfUpdate_apply, enkfFilterForm_apply, PiLp.add_apply, WithLp.ofLp_toLp,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]
  ring

/-- When `θ` is positive semidefinite, `enkfUpdate` uses the unprojected Kalman gain
`θ * Hᵀ * (H * θ * Hᵀ + Γ)⁻¹`. -/
theorem enkfUpdate_eq_of_posSemidef {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ)
    (Γ : Matrix (Fin dy) (Fin dy) ℝ) (y : ℕ → EuclideanSpace ℝ (Fin dy)) (n : ℕ)
    (u g : EuclideanSpace ℝ (Fin d)) {θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)}
    (hθ : (θ : Matrix (Fin d) (Fin d) ℝ).PosSemidef) (ξ : EuclideanSpace ℝ (Fin dy)) :
    enkfUpdate H Γ y n u g θ ξ =
      g + WithLp.toLp 2
        (((θ : Matrix (Fin d) (Fin d) ℝ) * Hᵀ *
            (H * (θ : Matrix (Fin d) (Fin d) ℝ) * Hᵀ + Γ)⁻¹) *ᵥ
          ((y (n + 1)).ofLp - H *ᵥ g.ofLp + CFC.sqrt Γ *ᵥ ξ.ofLp)) := by
  rw [enkfUpdate_apply, enkfGain_eq_of_posSemidef H Γ hθ]

private lemma exists_enkfGain_norm_and_sub_bound {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ)
    {Γ : Matrix (Fin dy) (Fin dy) ℝ} (hΓ : Γ.PosDef) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      (∀ θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ), ‖enkfGain H Γ θ‖ ≤ C * ‖θ‖) ∧
      (∀ θ₁ θ₂ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ),
        ‖enkfGain H Γ θ₁ - enkfGain H Γ θ₂‖ ≤ (A + B * ‖θ₁‖) * ‖θ₁ - θ₂‖) := by
  rcases Nat.eq_zero_or_pos dy with rfl | hdy
  · refine ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
    · rw [Subsingleton.elim (enkfGain H Γ θ) 0, norm_zero, zero_mul]
    · simp [Subsingleton.elim (enkfGain H Γ θ₁) 0, Subsingleton.elim (enkfGain H Γ θ₂) 0]
  · obtain ⟨γmin, hγ, hΓ_sub⟩ :=
      @exists_pos_sub_smul_one_posSemidef_of_posDef (Fin dy) _ _ ⟨⟨0, hdy⟩⟩ Γ hΓ
    let C : ℝ := ‖H‖ / γmin
    let A : ℝ := ‖H‖ / γmin
    let B : ℝ := (‖H‖ / γmin) * (Real.sqrt (d : ℝ) * (‖H‖ / γmin) * ‖H‖)
    refine ⟨A, B, C, by positivity, by positivity, by positivity, fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
    · have hnorm : ‖enkfGain H Γ θ‖ ≤ ‖θ‖ * ‖H‖ / γmin := by
        rw [enkfGain_def]
        exact l2_opNorm_kalmanGainOp_le H hγ hΓ_sub
          (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.2)
      exact hnorm.trans_eq (by dsimp only [C]; ring)
    · have hK₁ : ‖enkfGain H Γ θ₁‖ ≤ C * ‖θ₁‖ := by
        have hnorm : ‖enkfGain H Γ θ₁‖ ≤ ‖θ₁‖ * ‖H‖ / γmin := by
          rw [enkfGain_def]
          exact l2_opNorm_kalmanGainOp_le H hγ hΓ_sub
            (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₁.2)
        exact hnorm.trans_eq (by dsimp only [C]; ring)
      have hsub := l2_opNorm_kalmanGainOp_sub_le H hγ hΓ_sub
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₁.2)
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₂.2)
      rw [← enkfGain_def, ← enkfGain_def, Fintype.card_fin, norm_selfAdjoint_coe_sub] at hsub
      refine hsub.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      calc (‖H‖ / γmin) * (1 + Real.sqrt (d : ℝ) * ‖enkfGain H Γ θ₁‖ * ‖H‖)
          ≤ (‖H‖ / γmin) * (1 + Real.sqrt (d : ℝ) * (C * ‖θ₁‖) * ‖H‖) := by gcongr
        _ = A + B * ‖θ₁‖ := by dsimp only [A, B, C]; ring

/-- Continuity of the EnKF Kalman gain `enkfGain H Γ` on `selfAdjoint (Matrix (Fin d) (Fin d) ℝ)`
whenever `Γ` is positive definite. -/
theorem continuous_enkfGain {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ)
    {Γ : Matrix (Fin dy) (Fin dy) ℝ} (hΓ : Γ.PosDef) :
    Continuous (enkfGain H Γ) := by
  obtain ⟨A, B, _, hA, hB, _, _, hsub⟩ := exists_enkfGain_norm_and_sub_bound H hΓ
  exact continuous_of_local_bound fun θ₁ ↦ ⟨A + B * ‖θ₁‖, by positivity, fun θ₂ ↦ hsub θ₁ θ₂⟩

/-- Measurability transfer for `enkfGain H Γ` when `Γ` is positive definite. -/
theorem aestronglyMeasurable_enkfGain {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ) {Γ : Matrix (Fin dy) (Fin dy) ℝ} (hΓ : Γ.PosDef)
    {θ : Ω' → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)} (hθ : AEStronglyMeasurable θ P') :
    AEStronglyMeasurable (fun ω' ↦ enkfGain H Γ (θ ω')) P' :=
  (continuous_enkfGain H hΓ).comp_aestronglyMeasurable hθ

/-- $L^{\ge 2}$ closure of `enkfGain H Γ` when `Γ` is positive definite. -/
theorem memLpGeTwo_enkfGain {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {d dy : ℕ}
    (H : Matrix (Fin dy) (Fin d) ℝ) {Γ : Matrix (Fin dy) (Fin dy) ℝ} (hΓ : Γ.PosDef)
    {θ : Ω' → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)} (hθ : MemLpGeTwo P' θ) :
    MemLpGeTwo P' (fun ω' ↦ enkfGain H Γ (θ ω')) := by
  obtain ⟨_, _, C, _, _, hC, hnorm, _⟩ := exists_enkfGain_norm_and_sub_bound H hΓ
  refine (hθ.smul C).of_norm_le (aestronglyMeasurable_enkfGain H hΓ hθ.aestronglyMeasurable)
    fun ω' ↦ ?_
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using hnorm (θ ω')

/-- **Lemma 8 (EnKF)**: for any locally $L^p$-bounded family
`IsAdmissible`, positive definite observation noise `Γ`, observation map `H`, observations `y`,
and finite horizon `N`, `enkfUpdate H Γ y` satisfies Assumption 2 (`IsUpdateLipschitz`). -/
theorem isUpdateLipschitz_enkfUpdate {Ω : Type u} [MeasurableSpace Ω] {d dy : ℕ}
    {P : Measure Ω}
    {IsAdmissible : (EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)) → Prop}
    (hAdm : IsLocallyBoundedFamily P IsAdmissible)
    (H : Matrix (Fin dy) (Fin d) ℝ) {Γ : Matrix (Fin dy) (Fin dy) ℝ} (hΓ : Γ.PosDef)
    (y : ℕ → EuclideanSpace ℝ (Fin dy)) (N : ℕ) :
    IsUpdateLipschitz P IsAdmissible (enkfUpdate H Γ y) N := by
  rw [isUpdateLipschitz_iff, isUpdateLipschitzOn_iff]
  refine ⟨?_, ?_⟩
  · intro n _ Ω' _ P' _ π _ g _ u _ hg θ hθ ξ hξ
    have hK := memLpGeTwo_enkfGain H hΓ hθ
    have hRes : MemLpGeTwo P' (fun ω' ↦
        y (n + 1) - WithLp.toLp 2 (H *ᵥ (evalModel g π u ω').ofLp) +
          WithLp.toLp 2 (CFC.sqrt Γ *ᵥ (ξ ω').ofLp)) :=
      ((MemLpGeTwo.const (y (n + 1))).sub ((MemLpGeTwo.const H).matrixMulVec hg)).add
        ((MemLpGeTwo.const (CFC.sqrt Γ)).matrixMulVec (memLpGeTwo_of_hasLaw_stdGaussian hξ))
    have hprod : MemLpGeTwo P' (fun ω' ↦ WithLp.toLp 2 (enkfGain H Γ (θ ω') *ᵥ
        ((y (n + 1)).ofLp - H *ᵥ (evalModel g π u ω').ofLp + CFC.sqrt Γ *ᵥ (ξ ω').ofLp))) := by
      simpa only [ofLp_add', ofLp_sub', WithLp.ofLp_toLp] using hK.matrixMulVec hRes
    simpa only [enkfUpdate_apply] using hg.add hprod
  · intro u₀ hu₀ θ₀ hθ₀ p hp
    have h2p : 2 ≤ 2 * p := by linarith
    have h2p0 : 0 < 2 * p := by linarith
    obtain ⟨rad, hrad, Cg, _, r, hr, hpr, h2pr, hloc⟩ :=
      exists_locallyBounded_ball_max hAdm hu₀ hp
    obtain ⟨A, B, C, hA, hB, hC, hnormK, hsubK⟩ := exists_enkfGain_norm_and_sub_bound H hΓ
    let Mθ : ℝ := rvLpNorm P 2 θ₀ + rad
    let MK : ℝ := C * Mθ
    let MdK : ℝ := A + B * Mθ
    let My : ℝ := ∑ k ∈ Finset.range N, ‖y (k + 1)‖
    let Mξ : ℝ := rvLpNorm (stdGaussian (EuclideanSpace ℝ (Fin dy))) (2 * p) id
    let Mres : ℝ := My + ‖H‖ * Cg + ‖CFC.sqrt Γ‖ * Mξ
    let Cg_lip : ℝ := 1 + MK * ‖H‖
    let Cθ_lip : ℝ := MdK * Mres
    let cψ : ℝ := 1 + Cg_lip + Cθ_lip
    have hMθ : 0 ≤ Mθ := add_nonneg (rvLpNorm_nonneg P 2 θ₀) hrad.le
    have hMK : 0 ≤ MK := mul_nonneg hC hMθ
    have hMdK : 0 ≤ MdK := add_nonneg hA (mul_nonneg hB hMθ)
    have hMy : 0 ≤ My := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hMξ : 0 ≤ Mξ := rvLpNorm_nonneg _ _ _
    have hMres : 0 ≤ Mres := by positivity
    have hCg_lip : 0 ≤ Cg_lip := by positivity
    have hCθ_lip : 0 ≤ Cθ_lip := mul_nonneg hMdK hMres
    have hcψ : 0 < cψ := by linarith
    refine ⟨rad, hrad, cψ, hcψ, r, hr, ?_⟩
    intro Ω' _ P' _ π hπ n hn g₁ g₂ _ hg₂ u₁ u₂ hu₁ hu₂ hg₁u₁ hg₂u₂ θ₁ θ₂ _ hθ₂ ξ hξ
      _ hbu₂ hbθ₁ _
    have hg₂_bd : rvLpNorm P' (2 * p) (evalModel g₂ π u₂) ≤ Cg := hloc Ω' P' π hπ hg₂ hu₂ hbu₂
    have hθ₁_bd : ‖θ₁‖ ≤ Mθ := norm_const_le_of_rvLpNorm_ball hπ hr hθ₀ hbθ₁
    have hK₁_bd : ‖enkfGain H Γ θ₁‖ ≤ MK :=
      (hnormK θ₁).trans (mul_le_mul_of_nonneg_left hθ₁_bd hC)
    have hKdiff_pt : ∀ ω' : Ω',
        ‖enkfGain H Γ θ₁ - enkfGain H Γ (θ₂ ω')‖ ≤ MdK * ‖θ₁ - θ₂ ω'‖ := fun ω' ↦
      (hsubK θ₁ (θ₂ ω')).trans (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hθ₁_bd hB)) (norm_nonneg _))
    let K₁ := enkfGain H Γ θ₁
    let K₂ : Ω' → Matrix (Fin d) (Fin dy) ℝ := fun ω' ↦ enkfGain H Γ (θ₂ ω')
    let res₂ : Ω' → EuclideanSpace ℝ (Fin dy) := fun ω' ↦
      y (n + 1) - WithLp.toLp 2 (H *ᵥ (evalModel g₂ π u₂ ω').ofLp) +
        WithLp.toLp 2 (CFC.sqrt Γ *ᵥ (ξ ω').ofLp)
    have hK₂_mem : MemLpGeTwo P' K₂ := memLpGeTwo_enkfGain H hΓ hθ₂
    have hres₂_mem : MemLpGeTwo P' res₂ :=
      ((MemLpGeTwo.const (y (n + 1))).sub ((MemLpGeTwo.const H).matrixMulVec hg₂u₂)).add
        ((MemLpGeTwo.const (CFC.sqrt Γ)).matrixMulVec (memLpGeTwo_of_hasLaw_stdGaussian hξ))
    have hsplit : (fun ω' ↦
        enkfUpdate H Γ y n (u₁ ω') (evalModel g₁ π u₁ ω') θ₁ (ξ ω') -
        enkfUpdate H Γ y n (u₂ ω') (evalModel g₂ π u₂ ω') (θ₂ ω') (ξ ω')) =
        fun ω' ↦
          (evalModel g₁ π u₁ ω' - evalModel g₂ π u₂ ω') -
            WithLp.toLp 2 ((K₁ * H) *ᵥ (evalModel g₁ π u₁ ω' - evalModel g₂ π u₂ ω').ofLp) +
            WithLp.toLp 2 ((K₁ - K₂ ω') *ᵥ (res₂ ω').ofLp) := by
      ext ω' i
      simp only [enkfUpdate_apply, PiLp.sub_apply, PiLp.add_apply, ofLp_add', ofLp_sub',
        res₂, K₁, K₂, Matrix.sub_mul, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add,
        Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply]
      ring
    have htri := rvLpNorm_sub_add_le hp hsplit (hg₁u₁.sub hg₂u₂)
      ((MemLpGeTwo.const (K₁ * H)).matrixMulVec (hg₁u₁.sub hg₂u₂))
      (((MemLpGeTwo.const K₁).sub hK₂_mem).matrixMulVec hres₂_mem)
    have h1_bd : rvLpNorm P' p (evalModel g₁ π u₁ - evalModel g₂ π u₂) ≤
        rvLpNorm P' r (evalModel g₁ π u₁ - evalModel g₂ π u₂) :=
      rvLpNorm_le_of_le (by linarith) hpr ((hg₁u₁.sub hg₂u₂).memLp r (hp.trans hpr))
    have h2_bd := rvLpNorm_constMat_mulVec_le_r hp hpr (by positivity)
      ((Matrix.l2_opNorm_mul K₁ H).trans (mul_le_mul_of_nonneg_right hK₁_bd (norm_nonneg H)))
      (hg₁u₁.sub hg₂u₂ : MemLpGeTwo P' (evalModel g₁ π u₁ - evalModel g₂ π u₂))
    have hres₂_bd : rvLpNorm P' (2 * p) res₂ ≤ Mres := by
      have hy_bd : ‖y (n + 1)‖ ≤ My :=
        Finset.single_le_sum (f := fun k ↦ ‖y (k + 1)‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr hn)
      have hH_bd : rvLpNorm P' (2 * p)
          (fun ω' ↦ WithLp.toLp 2 (H *ᵥ (evalModel g₂ π u₂ ω').ofLp)) ≤ ‖H‖ * Cg :=
        (rvLpNorm_const_matrixMulVec_le h2p0 H (hg₂u₂.memLp (2 * p) h2p)).trans
          (mul_le_mul_of_nonneg_left hg₂_bd (norm_nonneg H))
      have hΓ_bd : rvLpNorm P' (2 * p) (fun ω' ↦ WithLp.toLp 2 (CFC.sqrt Γ *ᵥ (ξ ω').ofLp)) ≤
          ‖CFC.sqrt Γ‖ * Mξ := by
        have h1 := rvLpNorm_const_matrixMulVec_le h2p0 (CFC.sqrt Γ)
          ((memLpGeTwo_of_hasLaw_stdGaussian hξ).memLp (2 * p) h2p)
        rwa [rvLpNorm_hasLaw_stdGaussian hξ (2 * p)] at h1
      have htri_r := rvLpNorm_sub_add_le h2p (f := res₂) rfl (MemLpGeTwo.const (y (n + 1)))
        ((MemLpGeTwo.const H).matrixMulVec hg₂u₂)
        ((MemLpGeTwo.const (CFC.sqrt Γ)).matrixMulVec (memLpGeTwo_of_hasLaw_stdGaussian hξ))
      rw [rvLpNorm_const (P := P') h2p0] at htri_r
      exact htri_r.trans (add_le_add (add_le_add hy_bd hH_bd) hΓ_bd)
    have h3_bd := rvLpNorm_gainDiff_mulVec_le hp h2pr hMdK hK₂_mem hθ₂ hKdiff_pt hres₂_mem
      hres₂_bd
    have hcomb : rvLpNorm P' p (fun ω' ↦
        enkfUpdate H Γ y n (u₁ ω') (evalModel g₁ π u₁ ω') θ₁ (ξ ω') -
        enkfUpdate H Γ y n (u₂ ω') (evalModel g₂ π u₂ ω') (θ₂ ω') (ξ ω')) ≤
        0 * rvLpNorm P' r (u₁ - u₂) + Cθ_lip * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') +
          Cg_lip * rvLpNorm P' r (evalModel g₁ π u₁ - evalModel g₂ π u₂) := by
      have heta : (fun ω ↦ evalModel g₁ π u₁ ω - evalModel g₂ π u₂ ω) =
          evalModel g₁ π u₁ - evalModel g₂ π u₂ := rfl
      rw [heta] at h2_bd
      have hle := htri.trans (add_le_add (add_le_add h1_bd h2_bd) h3_bd)
      refine hle.trans_eq ?_
      simp only [Cg_lip, Cθ_lip]; ring
    exact lip_three_terms_le (rvLpNorm_nonneg _ _ _) (rvLpNorm_nonneg _ _ _)
      (rvLpNorm_nonneg _ _ _) hcψ.le (by linarith) (by linarith) hcomb

end EnKF

/-! ### 3. Deterministic Ensemble Kalman Filter (DEnKF) -/

section DEnKF

/-- DEnKF filtering form (`\label{ex:intro:ipm:denkf}`, `ms.tex:90`):
$(I - K H) g + K (y_{n+1} + \tfrac{1}{2} H (g - \theta^{(1)}))$. -/
def denkfFilterForm {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ) (Γ : Matrix (Fin dy) (Fin dy) ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin dy)) (n : ℕ) (g : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d) × selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((1 - enkfGain H Γ θ.2 * H) *ᵥ g.ofLp +
    enkfGain H Γ θ.2 *ᵥ ((y (n + 1)).ofLp + ((1 / 2 : ℝ) • H) *ᵥ (g - θ.1).ofLp))

/-- Definitional expansion of `denkfFilterForm`. -/
theorem denkfFilterForm_def {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ)
    (Γ : Matrix (Fin dy) (Fin dy) ℝ) (y : ℕ → EuclideanSpace ℝ (Fin dy)) :
    denkfFilterForm (d := d) H Γ y = fun n g θ ↦
      WithLp.toLp 2 ((1 - enkfGain H Γ θ.2 * H) *ᵥ g.ofLp +
        enkfGain H Γ θ.2 *ᵥ ((y (n + 1)).ofLp + ((1 / 2 : ℝ) • H) *ᵥ (g - θ.1).ofLp)) := by
  unfold denkfFilterForm; rfl

/-- Pointwise evaluation formula for `denkfFilterForm`. -/
@[simp, grind =]
theorem denkfFilterForm_apply {d dy : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ)
    (Γ : Matrix (Fin dy) (Fin dy) ℝ) (y : ℕ → EuclideanSpace ℝ (Fin dy)) (n : ℕ)
    (g : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d) × selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
    denkfFilterForm H Γ y n g θ =
      WithLp.toLp 2 ((1 - enkfGain H Γ θ.2 * H) *ᵥ g.ofLp +
        enkfGain H Γ θ.2 *ᵥ ((y (n + 1)).ofLp + ((1 / 2 : ℝ) • H) *ᵥ (g - θ.1).ofLp)) := by
  unfold denkfFilterForm; rfl

/-- DEnKF particle update map
$\Psi_n^g(u, \theta, \xi) = g + K(y_{n+1} - \tfrac{1}{2} H(g + \theta^{(1)}))$
(`\label{lmm:apdx-proofs:denkf}`, `ms.tex:571`). -/
def denkfUpdate {d dy dξ : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ) (Γ : Matrix (Fin dy) (Fin dy) ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin dy)) (n : ℕ) (_u g : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d) × selfAdjoint (Matrix (Fin d) (Fin d) ℝ))
    (_ξ : EuclideanSpace ℝ (Fin dξ)) :
    EuclideanSpace ℝ (Fin d) :=
  g + WithLp.toLp 2 (enkfGain H Γ θ.2 *ᵥ
    ((y (n + 1)).ofLp - ((1 / 2 : ℝ) • H) *ᵥ (g + θ.1).ofLp))

/-- Definitional expansion of `denkfUpdate`. -/
theorem denkfUpdate_def {d dy dξ : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ)
    (Γ : Matrix (Fin dy) (Fin dy) ℝ) (y : ℕ → EuclideanSpace ℝ (Fin dy)) :
    denkfUpdate (d := d) (dξ := dξ) H Γ y = fun n _ g θ _ ↦
      g + WithLp.toLp 2 (enkfGain H Γ θ.2 *ᵥ
        ((y (n + 1)).ofLp - ((1 / 2 : ℝ) • H) *ᵥ (g + θ.1).ofLp)) := by
  unfold denkfUpdate; rfl

/-- Pointwise evaluation formula for `denkfUpdate`. -/
@[simp, grind =]
theorem denkfUpdate_apply {d dy dξ : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ)
    (Γ : Matrix (Fin dy) (Fin dy) ℝ) (y : ℕ → EuclideanSpace ℝ (Fin dy)) (n : ℕ)
    (u g : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d) × selfAdjoint (Matrix (Fin d) (Fin d) ℝ))
    (ξ : EuclideanSpace ℝ (Fin dξ)) :
    denkfUpdate H Γ y n u g θ ξ =
      g + WithLp.toLp 2 (enkfGain H Γ θ.2 *ᵥ
        ((y (n + 1)).ofLp - ((1 / 2 : ℝ) • H) *ᵥ (g + θ.1).ofLp)) := by
  unfold denkfUpdate; rfl

/-- Equivalence of `denkfUpdate` (`ms.tex:571`) and `denkfFilterForm`
(`\label{ex:intro:ipm:denkf}`, `ms.tex:90`). -/
theorem denkfUpdate_eq_denkfFilterForm {d dy dξ : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ)
    (Γ : Matrix (Fin dy) (Fin dy) ℝ) (y : ℕ → EuclideanSpace ℝ (Fin dy)) (n : ℕ)
    (u g : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d) × selfAdjoint (Matrix (Fin d) (Fin d) ℝ))
    (ξ : EuclideanSpace ℝ (Fin dξ)) :
    denkfUpdate H Γ y n u g θ ξ = denkfFilterForm H Γ y n g θ := by
  ext i
  simp only [denkfUpdate_apply, denkfFilterForm_apply, PiLp.add_apply, WithLp.ofLp_toLp,
    ofLp_add', ofLp_sub', Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- When `θ.2` is positive semidefinite, `denkfUpdate` uses the unprojected Kalman gain. -/
theorem denkfUpdate_eq_of_posSemidef {d dy dξ : ℕ} (H : Matrix (Fin dy) (Fin d) ℝ)
    (Γ : Matrix (Fin dy) (Fin dy) ℝ) (y : ℕ → EuclideanSpace ℝ (Fin dy)) (n : ℕ)
    (u g : EuclideanSpace ℝ (Fin d))
    {θ : EuclideanSpace ℝ (Fin d) × selfAdjoint (Matrix (Fin d) (Fin d) ℝ)}
    (hθ : (θ.2 : Matrix (Fin d) (Fin d) ℝ).PosSemidef) (ξ : EuclideanSpace ℝ (Fin dξ)) :
    denkfUpdate H Γ y n u g θ ξ =
      g + WithLp.toLp 2
        (((θ.2 : Matrix (Fin d) (Fin d) ℝ) * Hᵀ *
            (H * (θ.2 : Matrix (Fin d) (Fin d) ℝ) * Hᵀ + Γ)⁻¹) *ᵥ
          ((y (n + 1)).ofLp - ((1 / 2 : ℝ) • H) *ᵥ (g + θ.1).ofLp)) := by
  rw [denkfUpdate_apply, enkfGain_eq_of_posSemidef H Γ hθ]

/-- **Lemma 9 (DEnKF)**: for any locally $L^p$-bounded family
`IsAdmissible`, positive definite observation noise `Γ`, observation map `H`, observations `y`,
and finite horizon `N`, `denkfUpdate (dξ := dξ) H Γ y` satisfies Assumption 2
(`IsUpdateLipschitz`). (Note that `ms.tex:573` writes `g_2(u_2) - \theta_2^{(1)}` inside the
second norm; the exact difference from `ms.tex:571` has `+ \theta_2^{(1)}`.) -/
theorem isUpdateLipschitz_denkfUpdate {Ω : Type u} [MeasurableSpace Ω] {d dy dξ : ℕ}
    {P : Measure Ω}
    {IsAdmissible : (EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)) → Prop}
    (hAdm : IsLocallyBoundedFamily P IsAdmissible)
    (H : Matrix (Fin dy) (Fin d) ℝ) {Γ : Matrix (Fin dy) (Fin dy) ℝ} (hΓ : Γ.PosDef)
    (y : ℕ → EuclideanSpace ℝ (Fin dy)) (N : ℕ) :
    IsUpdateLipschitz P IsAdmissible (denkfUpdate (dξ := dξ) H Γ y) N := by
  rw [isUpdateLipschitz_iff, isUpdateLipschitzOn_iff]
  refine ⟨?_, ?_⟩
  · intro n _ Ω' _ P' _ π _ g _ u _ hg θ hθ _ _
    have hK := memLpGeTwo_enkfGain H hΓ hθ.snd
    have hRes : MemLpGeTwo P' (fun ω' ↦ y (n + 1) -
        WithLp.toLp 2 (((1 / 2 : ℝ) • H) *ᵥ (evalModel g π u ω' + (θ ω').1).ofLp)) :=
      (MemLpGeTwo.const (y (n + 1))).sub
        ((MemLpGeTwo.const ((1 / 2 : ℝ) • H)).matrixMulVec (hg.add hθ.fst))
    have hprod : MemLpGeTwo P' (fun ω' ↦ WithLp.toLp 2 (enkfGain H Γ (θ ω').2 *ᵥ
        ((y (n + 1)).ofLp - ((1 / 2 : ℝ) • H) *ᵥ (evalModel g π u ω' + (θ ω').1).ofLp))) := by
      simpa only [ofLp_sub', WithLp.ofLp_toLp] using hK.matrixMulVec hRes
    simpa only [denkfUpdate_apply] using hg.add hprod
  · intro u₀ hu₀ θ₀ hθ₀ p hp
    have h2p : 2 ≤ 2 * p := by linarith
    have h2p0 : 0 < 2 * p := by linarith
    obtain ⟨rad, hrad, Cg, _, r, hr, hpr, h2pr, hloc⟩ :=
      exists_locallyBounded_ball_max hAdm hu₀ hp
    obtain ⟨A, B, C, hA, hB, hC, hnormK, hsubK⟩ := exists_enkfGain_norm_and_sub_bound H hΓ
    let Mθ : ℝ := rvLpNorm P 2 θ₀ + rad
    let Mθ2p : ℝ := rvLpNorm P (2 * p) θ₀ + rad
    let MK : ℝ := C * Mθ
    let MdK : ℝ := A + B * Mθ
    let My : ℝ := ∑ k ∈ Finset.range N, ‖y (k + 1)‖
    let Hhalf : Matrix (Fin dy) (Fin d) ℝ := (1 / 2 : ℝ) • H
    let Mres : ℝ := My + ‖Hhalf‖ * (Cg + Mθ2p)
    let Cg_lip : ℝ := 1 + MK * ‖Hhalf‖
    let Cθ_lip : ℝ := MK * ‖Hhalf‖ + MdK * Mres
    let cψ : ℝ := 1 + Cg_lip + Cθ_lip
    have hMθ : 0 ≤ Mθ := add_nonneg (rvLpNorm_nonneg P 2 θ₀) hrad.le
    have hMθ2p : 0 ≤ Mθ2p := add_nonneg (rvLpNorm_nonneg P (2 * p) θ₀) hrad.le
    have hMK : 0 ≤ MK := mul_nonneg hC hMθ
    have hMdK : 0 ≤ MdK := add_nonneg hA (mul_nonneg hB hMθ)
    have hMy : 0 ≤ My := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hMres : 0 ≤ Mres := by positivity
    have hCg_lip : 0 ≤ Cg_lip := by positivity
    have hCθ_lip : 0 ≤ Cθ_lip := by positivity
    have hcψ : 0 < cψ := by linarith
    refine ⟨rad, hrad, cψ, hcψ, r, hr, ?_⟩
    intro Ω' _ P' _ π hπ n hn g₁ g₂ _ hg₂ u₁ u₂ hu₁ hu₂ hg₁u₁ hg₂u₂ θ₁ θ₂ _ hθ₂ ξ _
      _ hbu₂ hbθ₁ hbθ₂
    have hg₂_bd : rvLpNorm P' (2 * p) (evalModel g₂ π u₂) ≤ Cg := hloc Ω' P' π hπ hg₂ hu₂ hbu₂
    have hθ₁_bd : ‖θ₁‖ ≤ Mθ := norm_const_le_of_rvLpNorm_ball hπ hr hθ₀ hbθ₁
    have hθ₁_snd_bd : ‖θ₁.2‖ ≤ Mθ := (le_max_right ‖θ₁.1‖ ‖θ₁.2‖).trans hθ₁_bd
    have hθ₂_fst_bd : rvLpNorm P' (2 * p) (fun ω' ↦ (θ₂ ω').1) ≤ Mθ2p :=
      (rvLpNorm_fst_le_prod h2p0 (hθ₂.memLp (2 * p) h2p)).trans
        (rvLpNorm_ball_add_const hπ h2p h2pr hθ₀ hθ₂ hbθ₂)
    have hK₁_bd : ‖enkfGain H Γ θ₁.2‖ ≤ MK :=
      (hnormK θ₁.2).trans (mul_le_mul_of_nonneg_left hθ₁_snd_bd hC)
    have hKdiff_pt : ∀ ω' : Ω',
        ‖enkfGain H Γ θ₁.2 - enkfGain H Γ (θ₂ ω').2‖ ≤ MdK * ‖θ₁ - θ₂ ω'‖ := fun ω' ↦
      (hsubK θ₁.2 (θ₂ ω').2).trans (mul_le_mul
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hθ₁_snd_bd hB))
        (le_max_right _ _) (norm_nonneg _) hMdK)
    let K₁ := enkfGain H Γ θ₁.2
    let K₂ : Ω' → Matrix (Fin d) (Fin dy) ℝ := fun ω' ↦ enkfGain H Γ (θ₂ ω').2
    let res₂ : Ω' → EuclideanSpace ℝ (Fin dy) := fun ω' ↦
      y (n + 1) - WithLp.toLp 2 (Hhalf *ᵥ (evalModel g₂ π u₂ ω' + (θ₂ ω').1).ofLp)
    have hK₂_mem : MemLpGeTwo P' K₂ := memLpGeTwo_enkfGain H hΓ hθ₂.snd
    have hres₂_mem : MemLpGeTwo P' res₂ :=
      (MemLpGeTwo.const (y (n + 1))).sub ((MemLpGeTwo.const Hhalf).matrixMulVec (hg₂u₂.add hθ₂.fst))
    have hsplit : (fun ω' ↦
        denkfUpdate H Γ y n (u₁ ω') (evalModel g₁ π u₁ ω') θ₁ (ξ ω') -
        denkfUpdate H Γ y n (u₂ ω') (evalModel g₂ π u₂ ω') (θ₂ ω') (ξ ω')) =
        fun ω' ↦
          ((evalModel g₁ π u₁ ω' - evalModel g₂ π u₂ ω') -
            WithLp.toLp 2 ((K₁ * Hhalf) *ᵥ (evalModel g₁ π u₁ ω' - evalModel g₂ π u₂ ω').ofLp)) -
            WithLp.toLp 2 ((K₁ * Hhalf) *ᵥ (θ₁.1 - (θ₂ ω').1).ofLp) +
            WithLp.toLp 2 ((K₁ - K₂ ω') *ᵥ (res₂ ω').ofLp) := by
      ext ω' i
      simp only [denkfUpdate_apply, PiLp.sub_apply, PiLp.add_apply, ofLp_add', ofLp_sub',
        res₂, Hhalf, K₁, K₂, Matrix.sub_mul, Matrix.sub_mulVec, Matrix.mulVec_sub,
        Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply]
      ring
    have hm1 := (hg₁u₁.sub hg₂u₂).memLp p hp
    have hm2 := ((MemLpGeTwo.const (K₁ * Hhalf)).matrixMulVec (hg₁u₁.sub hg₂u₂)).memLp p hp
    have hm3 := ((MemLpGeTwo.const (K₁ * Hhalf)).matrixMulVec
      ((MemLpGeTwo.const θ₁.1).sub hθ₂.fst)).memLp p hp
    have hm4 := (((MemLpGeTwo.const K₁).sub hK₂_mem).matrixMulVec hres₂_mem).memLp p hp
    have htri : rvLpNorm P' p (fun ω' ↦
        denkfUpdate H Γ y n (u₁ ω') (evalModel g₁ π u₁ ω') θ₁ (ξ ω') -
        denkfUpdate H Γ y n (u₂ ω') (evalModel g₂ π u₂ ω') (θ₂ ω') (ξ ω')) ≤
        rvLpNorm P' p (evalModel g₁ π u₁ - evalModel g₂ π u₂) +
        rvLpNorm P' p (fun ω' ↦
          WithLp.toLp 2 ((K₁ * Hhalf) *ᵥ (evalModel g₁ π u₁ ω' - evalModel g₂ π u₂ ω').ofLp)) +
        rvLpNorm P' p (fun ω' ↦ WithLp.toLp 2 ((K₁ * Hhalf) *ᵥ (θ₁.1 - (θ₂ ω').1).ofLp)) +
        rvLpNorm P' p (fun ω' ↦ WithLp.toLp 2 ((K₁ - K₂ ω') *ᵥ (res₂ ω').ofLp)) := by
      have hp1 : 1 ≤ p := by linarith
      rw [hsplit]
      exact (rvLpNorm_add_le hp1 ((hm1.sub hm2).sub hm3) hm4).trans
        (add_le_add ((rvLpNorm_sub_le hp1 (hm1.sub hm2) hm3).trans
          (add_le_add (rvLpNorm_sub_le hp1 hm1 hm2) le_rfl)) le_rfl)
    have h1_bd : rvLpNorm P' p (evalModel g₁ π u₁ - evalModel g₂ π u₂) ≤
        rvLpNorm P' r (evalModel g₁ π u₁ - evalModel g₂ π u₂) :=
      rvLpNorm_le_of_le (by linarith) hpr ((hg₁u₁.sub hg₂u₂).memLp r (hp.trans hpr))
    have hKH : ‖K₁ * Hhalf‖ ≤ MK * ‖Hhalf‖ :=
      (Matrix.l2_opNorm_mul K₁ Hhalf).trans (mul_le_mul_of_nonneg_right hK₁_bd (norm_nonneg Hhalf))
    have h2_bd := rvLpNorm_constMat_mulVec_le_r hp hpr (by positivity) hKH
      (hg₁u₁.sub hg₂u₂ : MemLpGeTwo P' (evalModel g₁ π u₁ - evalModel g₂ π u₂))
    have h3_bd : rvLpNorm P' p (fun ω' ↦
          WithLp.toLp 2 ((K₁ * Hhalf) *ᵥ (θ₁.1 - (θ₂ ω').1).ofLp)) ≤
        MK * ‖Hhalf‖ * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') := by
      have hfst : rvLpNorm P' p (fun ω' ↦ θ₁.1 - (θ₂ ω').1) ≤
          rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') :=
        (rvLpNorm_fst_le_prod (by linarith) (((MemLpGeTwo.const θ₁).sub hθ₂).memLp p hp)).trans
          (rvLpNorm_le_of_le (by linarith) hpr
            (((MemLpGeTwo.const θ₁).sub hθ₂).memLp r (hp.trans hpr)))
      exact (rvLpNorm_const_matrixMulVec_le (by linarith) (K₁ * Hhalf)
        (((MemLpGeTwo.const θ₁.1).sub hθ₂.fst).memLp p hp)).trans
          (mul_le_mul hKH hfst (rvLpNorm_nonneg _ _ _) (by positivity))
    have hres₂_bd : rvLpNorm P' (2 * p) res₂ ≤ Mres := by
      have hy_bd : ‖y (n + 1)‖ ≤ My :=
        Finset.single_le_sum (f := fun k ↦ ‖y (k + 1)‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr hn)
      have hH_bd : rvLpNorm P' (2 * p)
          (fun ω' ↦ WithLp.toLp 2 (Hhalf *ᵥ (evalModel g₂ π u₂ ω' + (θ₂ ω').1).ofLp)) ≤
          ‖Hhalf‖ * (Cg + Mθ2p) :=
        (rvLpNorm_const_matrixMulVec_le h2p0 Hhalf ((hg₂u₂.add hθ₂.fst).memLp (2 * p) h2p)).trans
          (mul_le_mul_of_nonneg_left
            ((rvLpNorm_add_le (by linarith) (hg₂u₂.memLp (2 * p) h2p)
              (hθ₂.fst.memLp (2 * p) h2p)).trans (add_le_add hg₂_bd hθ₂_fst_bd))
            (norm_nonneg Hhalf))
      have hsub := rvLpNorm_sub_le (by linarith : 1 ≤ 2 * p)
        ((MemLpGeTwo.const (y (n + 1))).memLp (2 * p) h2p)
        (((MemLpGeTwo.const Hhalf).matrixMulVec (hg₂u₂.add hθ₂.fst)).memLp (2 * p) h2p)
      change rvLpNorm P' (2 * p) res₂ ≤ _ at hsub
      rw [rvLpNorm_const (P := P') h2p0] at hsub
      exact hsub.trans (add_le_add hy_bd hH_bd)
    have h4_bd := rvLpNorm_gainDiff_mulVec_le hp h2pr hMdK hK₂_mem hθ₂ hKdiff_pt hres₂_mem
      hres₂_bd
    have hcomb : rvLpNorm P' p (fun ω' ↦
        denkfUpdate H Γ y n (u₁ ω') (evalModel g₁ π u₁ ω') θ₁ (ξ ω') -
        denkfUpdate H Γ y n (u₂ ω') (evalModel g₂ π u₂ ω') (θ₂ ω') (ξ ω')) ≤
        0 * rvLpNorm P' r (u₁ - u₂) + Cθ_lip * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') +
          Cg_lip * rvLpNorm P' r (evalModel g₁ π u₁ - evalModel g₂ π u₂) := by
      have heta : (fun ω ↦ evalModel g₁ π u₁ ω - evalModel g₂ π u₂ ω) =
          evalModel g₁ π u₁ - evalModel g₂ π u₂ := rfl
      rw [heta] at h2_bd
      have hle := htri.trans (add_le_add (add_le_add (add_le_add h1_bd h2_bd) h3_bd) h4_bd)
      refine hle.trans_eq ?_
      simp only [Cg_lip, Cθ_lip]; ring
    exact lip_three_terms_le (rvLpNorm_nonneg _ _ _) (rvLpNorm_nonneg _ _ _)
      (rvLpNorm_nonneg _ _ _) hcψ.le (by linarith) (by linarith) hcomb

end DEnKF

/-! ### 4. Ensemble Kalman Inversion (EKI) and Enlarged-Space Identification -/

section EKI

/-- EKI gain matrix $\tau \theta^{(2)} (\tau I^+(\theta^{(1)}) + \Gamma)^{-1}$
(`\label{ex:intro:ipm:eki}`, `ms.tex:109`). -/
def ekiGain {du dg : ℕ} (τ : ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (θ : selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ) × Matrix (Fin du) (Fin dg) ℝ) :
    Matrix (Fin du) (Fin dg) ℝ :=
  τ • θ.2 * (τ • (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart + Γ)⁻¹

/-- Definitional expansion of `ekiGain`. -/
theorem ekiGain_def {du dg : ℕ} (τ : ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (θ : selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ) × Matrix (Fin du) (Fin dg) ℝ) :
    ekiGain τ Γ θ =
      τ • θ.2 * (τ • (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart + Γ)⁻¹ := by
  unfold ekiGain; rfl

/-- Entrywise evaluation formula for `ekiGain`. -/
@[simp, grind =]
theorem ekiGain_apply {du dg : ℕ} (τ : ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (θ : selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ) × Matrix (Fin du) (Fin dg) ℝ)
    (i : Fin du) (j : Fin dg) :
    ekiGain τ Γ θ i j =
      (τ • θ.2 *
        (τ • (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart + Γ)⁻¹) i j := by
  unfold ekiGain; rfl

/-- When `θ.1` is positive semidefinite, `ekiGain` simplifies to
`τ • θ.2 * (τ • θ.1 + Γ)⁻¹`. -/
theorem ekiGain_eq_of_posSemidef {du dg : ℕ} (τ : ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    {θ : selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ) × Matrix (Fin du) (Fin dg) ℝ}
    (hθ : (θ.1 : Matrix (Fin dg) (Fin dg) ℝ).PosSemidef) :
    ekiGain τ Γ θ = τ • θ.2 * (τ • (θ.1 : Matrix (Fin dg) (Fin dg) ℝ) + Γ)⁻¹ := by
  rw [ekiGain_def, Matrix.IsHermitian.posSemidefPart_eq_self_of_posSemidef hθ]

/-- Non-adaptive EKI particle update map (`\label{ex:intro:ipm:eki}`, `ms.tex:109`):
$u + \tau_n \theta^{(2)} (\tau_n I^+(\theta^{(1)}) + \Gamma)^{-1}
(y - g + \sqrt{\tau_n^{-1}\Gamma}\xi)$. -/
def ekiUpdate {du dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ) (u : EuclideanSpace ℝ (Fin du))
    (g : EuclideanSpace ℝ (Fin dg))
    (θ : selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ) × Matrix (Fin du) (Fin dg) ℝ)
    (ξ : EuclideanSpace ℝ (Fin dg)) : EuclideanSpace ℝ (Fin du) :=
  u + WithLp.toLp 2
    (ekiGain (τ n) Γ θ *ᵥ (y.ofLp - g.ofLp + CFC.sqrt ((τ n)⁻¹ • Γ) *ᵥ ξ.ofLp))

/-- Definitional expansion of `ekiUpdate`. -/
theorem ekiUpdate_def {du dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (y : EuclideanSpace ℝ (Fin dg)) :
    ekiUpdate (du := du) τ Γ y = fun n u g θ ξ ↦
      u + WithLp.toLp 2
        (ekiGain (τ n) Γ θ *ᵥ (y.ofLp - g.ofLp + CFC.sqrt ((τ n)⁻¹ • Γ) *ᵥ ξ.ofLp)) := by
  unfold ekiUpdate; rfl

/-- Pointwise evaluation formula for `ekiUpdate`. -/
@[simp, grind =]
theorem ekiUpdate_apply {du dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ) (u : EuclideanSpace ℝ (Fin du))
    (g : EuclideanSpace ℝ (Fin dg))
    (θ : selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ) × Matrix (Fin du) (Fin dg) ℝ)
    (ξ : EuclideanSpace ℝ (Fin dg)) :
    ekiUpdate τ Γ y n u g θ ξ =
      u + WithLp.toLp 2
        (ekiGain (τ n) Γ θ *ᵥ (y.ofLp - g.ofLp + CFC.sqrt ((τ n)⁻¹ • Γ) *ᵥ ξ.ofLp)) := by
  unfold ekiUpdate; rfl

/-- When `θ.1` is positive semidefinite, `ekiUpdate` uses `(τ n • θ.1 + Γ)⁻¹`. -/
theorem ekiUpdate_eq_of_posSemidef {du dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ) (u : EuclideanSpace ℝ (Fin du))
    (g : EuclideanSpace ℝ (Fin dg))
    {θ : selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ) × Matrix (Fin du) (Fin dg) ℝ}
    (hθ : (θ.1 : Matrix (Fin dg) (Fin dg) ℝ).PosSemidef) (ξ : EuclideanSpace ℝ (Fin dg)) :
    ekiUpdate τ Γ y n u g θ ξ =
      u + WithLp.toLp 2
        ((τ n • θ.2 * (τ n • (θ.1 : Matrix (Fin dg) (Fin dg) ℝ) + Γ)⁻¹) *ᵥ
          (y.ofLp - g.ofLp + CFC.sqrt ((τ n)⁻¹ • Γ) *ᵥ ξ.ofLp)) := by
  rw [ekiUpdate_apply, ekiGain_eq_of_posSemidef (τ n) Γ hθ]

private lemma ekiGain_norm_and_sub_of_smul_one_le {du dg : ℕ} (hdg : 0 < dg) {τ : ℝ}
    (hτ : 0 ≤ τ) {Γ : Matrix (Fin dg) (Fin dg) ℝ} {γmin : ℝ} (hγ : 0 < γmin)
    (hΓ_sub : (Γ - γmin • (1 : Matrix (Fin dg) (Fin dg) ℝ)).PosSemidef)
    (θ₁ θ₂ : selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ) × Matrix (Fin du) (Fin dg) ℝ) :
    ‖ekiGain τ Γ θ₁‖ ≤ (τ / γmin) * ‖θ₁‖ ∧
      ‖ekiGain τ Γ θ₁ - ekiGain τ Γ θ₂‖ ≤
        (τ / γmin + (τ / γmin) ^ 2 * Real.sqrt (dg : ℝ) * ‖θ₁‖) * ‖θ₁ - θ₂‖ := by
  have _ : Nonempty (Fin dg) := ⟨⟨0, hdg⟩⟩
  have hS_ge (P : selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ)) :
      γmin • (1 : Matrix (Fin dg) (Fin dg) ℝ) ≤
        τ • (Matrix.isHermitian_iff_isSelfAdjoint.mpr P.2).posSemidefPart + Γ := by
    rw [Matrix.le_iff, add_sub_assoc]
    exact ((Matrix.isHermitian_iff_isSelfAdjoint.mpr
      P.2).posSemidef_posSemidefPart.smul hτ).add hΓ_sub
  let P₁ := (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₁.1.2).posSemidefPart
  let P₂ := (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₂.1.2).posSemidefPart
  let S₁ := τ • P₁ + Γ
  let S₂ := τ • P₂ + Γ
  let K₁ := ekiGain τ Γ θ₁
  let K₂ := ekiGain τ Γ θ₂
  have hS₁ : IsUnit S₁ := (posDef_of_smul_one_le hγ (hS_ge θ₁.1)).isUnit
  have hS₂ : IsUnit S₂ := (posDef_of_smul_one_le hγ (hS_ge θ₂.1)).isUnit
  have hS₂_inv : ‖S₂⁻¹‖ ≤ γmin⁻¹ := l2_opNorm_inv_le_of_smul_one_le hγ (hS_ge θ₂.1)
  have hK₁_bd : ‖K₁‖ ≤ (τ / γmin) * ‖θ₁‖ := by
    have hθ12 : ‖θ₁.2‖ ≤ ‖θ₁‖ := le_max_right _ _
    have hS₁_inv : ‖S₁⁻¹‖ ≤ γmin⁻¹ := l2_opNorm_inv_le_of_smul_one_le hγ (hS_ge θ₁.1)
    calc ‖K₁‖
        = ‖τ • θ₁.2 * S₁⁻¹‖ := by dsimp only [K₁, S₁, P₁]; rw [ekiGain_def]
      _ ≤ ‖τ • θ₁.2‖ * ‖S₁⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (τ * ‖θ₁‖) * γmin⁻¹ := by
          rw [norm_smul, Real.norm_of_nonneg hτ]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hθ12 hτ) hS₁_inv (norm_nonneg _)
            (by positivity)
      _ = (τ / γmin) * ‖θ₁‖ := by rw [div_eq_mul_inv]; ring
  have hK₁S₁ : K₁ * S₁ = τ • θ₁.2 := by
    calc K₁ * S₁ = τ • θ₁.2 * (S₁⁻¹ * S₁) := by
          dsimp only [K₁, S₁, P₁]; rw [ekiGain_def, Matrix.mul_assoc]
      _ = τ • θ₁.2 := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det S₁).mp hS₁), Matrix.mul_one]
  have hK₁S₂ : K₁ * S₂ = τ • θ₁.2 + τ • (K₁ * (P₂ - P₁)) := by
    have hS_diff : S₂ - S₁ = τ • (P₂ - P₁) := by
      simp only [S₁, S₂, add_sub_add_right_eq_sub, smul_sub]
    calc K₁ * S₂ = K₁ * (S₁ + (S₂ - S₁)) := by rw [add_sub_cancel]
      _ = K₁ * S₁ + K₁ * (S₂ - S₁) := Matrix.mul_add _ _ _
      _ = τ • θ₁.2 + τ • (K₁ * (P₂ - P₁)) := by rw [hK₁S₁, hS_diff, Matrix.mul_smul]
  have hdiff : K₁ - K₂ = (τ • (θ₁.2 - θ₂.2) + τ • (K₁ * (P₂ - P₁))) * S₂⁻¹ := by
    calc K₁ - K₂ = K₁ * (S₂ * S₂⁻¹) - τ • θ₂.2 * S₂⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S₂).mp hS₂), Matrix.mul_one]
          rfl
      _ = (K₁ * S₂ - τ • θ₂.2) * S₂⁻¹ := by rw [← Matrix.mul_assoc, ← Matrix.sub_mul]
      _ = (τ • (θ₁.2 - θ₂.2) + τ • (K₁ * (P₂ - P₁))) * S₂⁻¹ := by
          rw [hK₁S₂, add_sub_right_comm, ← smul_sub]
  have hP_bd : ‖P₂ - P₁‖ ≤ Real.sqrt (dg : ℝ) * ‖θ₁ - θ₂‖ := by
    have h1 := l2_opNorm_posSemidefPart_sub_le_sqrt_card
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₂.1.2)
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₁.1.2)
    rw [Fintype.card_fin, norm_sub_rev (θ₂.1 : Matrix (Fin dg) (Fin dg) ℝ),
      norm_selfAdjoint_coe_sub] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _))
  have hterm1 : ‖τ • (θ₁.2 - θ₂.2)‖ ≤ τ * ‖θ₁ - θ₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg hτ]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hτ
  have hterm2 : ‖τ • (K₁ * (P₂ - P₁))‖ ≤
      τ * ((τ / γmin) * ‖θ₁‖) * Real.sqrt (dg : ℝ) * ‖θ₁ - θ₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg hτ]
    have hmul : ‖K₁ * (P₂ - P₁)‖ ≤ ((τ / γmin) * ‖θ₁‖) * (Real.sqrt (dg : ℝ) * ‖θ₁ - θ₂‖) :=
      (Matrix.l2_opNorm_mul K₁ (P₂ - P₁)).trans
        (mul_le_mul hK₁_bd hP_bd (norm_nonneg _) (by positivity))
    calc τ * ‖K₁ * (P₂ - P₁)‖
        ≤ τ * (((τ / γmin) * ‖θ₁‖) * (Real.sqrt (dg : ℝ) * ‖θ₁ - θ₂‖)) :=
          mul_le_mul_of_nonneg_left hmul hτ
      _ = τ * ((τ / γmin) * ‖θ₁‖) * Real.sqrt (dg : ℝ) * ‖θ₁ - θ₂‖ := by ring
  refine ⟨hK₁_bd, ?_⟩
  calc ‖K₁ - K₂‖
      ≤ ‖τ • (θ₁.2 - θ₂.2) + τ • (K₁ * (P₂ - P₁))‖ * ‖S₂⁻¹‖ := by
        rw [hdiff]; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (‖τ • (θ₁.2 - θ₂.2)‖ + ‖τ • (K₁ * (P₂ - P₁))‖) * γmin⁻¹ :=
        mul_le_mul (norm_add_le _ _) hS₂_inv (norm_nonneg _) (by positivity)
    _ ≤ (τ * ‖θ₁ - θ₂‖ + τ * ((τ / γmin) * ‖θ₁‖) * Real.sqrt (dg : ℝ) * ‖θ₁ - θ₂‖) * γmin⁻¹ :=
        mul_le_mul_of_nonneg_right (add_le_add hterm1 hterm2) (by positivity)
    _ = (τ / γmin + (τ / γmin) ^ 2 * Real.sqrt (dg : ℝ) * ‖θ₁‖) * ‖θ₁ - θ₂‖ := by
        rw [div_eq_mul_inv]; ring

private lemma exists_ekiGain_norm_and_sub_bound {du dg : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {Γ : Matrix (Fin dg) (Fin dg) ℝ} (hΓ : Γ.PosDef) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      (∀ θ : selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ) × Matrix (Fin du) (Fin dg) ℝ,
        ‖ekiGain τ Γ θ‖ ≤ C * ‖θ‖) ∧
      (∀ θ₁ θ₂ : selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ) × Matrix (Fin du) (Fin dg) ℝ,
        ‖ekiGain τ Γ θ₁ - ekiGain τ Γ θ₂‖ ≤ (A + B * ‖θ₁‖) * ‖θ₁ - θ₂‖) := by
  rcases Nat.eq_zero_or_pos dg with rfl | hdg
  · refine ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
    · rw [Subsingleton.elim (ekiGain τ Γ θ) 0, norm_zero, zero_mul]
    · simp [Subsingleton.elim (ekiGain τ Γ θ₁) 0, Subsingleton.elim (ekiGain τ Γ θ₂) 0]
  · obtain ⟨γmin, hγ, hΓ_sub⟩ :=
      @exists_pos_sub_smul_one_posSemidef_of_posDef (Fin dg) _ _ ⟨⟨0, hdg⟩⟩ Γ hΓ
    exact ⟨τ / γmin, (τ / γmin) ^ 2 * Real.sqrt (dg : ℝ), τ / γmin,
      by positivity, by positivity, by positivity,
      fun θ ↦ (ekiGain_norm_and_sub_of_smul_one_le hdg hτ hγ hΓ_sub θ θ).1,
      fun θ₁ θ₂ ↦ (ekiGain_norm_and_sub_of_smul_one_le hdg hτ hγ hΓ_sub θ₁ θ₂).2⟩

private lemma exists_ekiGain_range_bound {du dg : ℕ} {τ : ℕ → ℝ} {N : ℕ}
    (hτ : ∀ n < N, 0 < τ n) {Γ : Matrix (Fin dg) (Fin dg) ℝ} (hΓ : Γ.PosDef) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ n < N,
        (∀ θ : selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ) × Matrix (Fin du) (Fin dg) ℝ,
          ‖ekiGain (τ n) Γ θ‖ ≤ C * ‖θ‖) ∧
        (∀ θ₁ θ₂ : selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ) × Matrix (Fin du) (Fin dg) ℝ,
          ‖ekiGain (τ n) Γ θ₁ - ekiGain (τ n) Γ θ₂‖ ≤ (A + B * ‖θ₁‖) * ‖θ₁ - θ₂‖) := by
  rcases Nat.eq_zero_or_pos dg with rfl | hdg
  · refine ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, fun n _ ↦ ⟨fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩⟩
    · rw [Subsingleton.elim (ekiGain (τ n) Γ θ) 0, norm_zero, zero_mul]
    · simp [Subsingleton.elim (ekiGain (τ n) Γ θ₁) 0, Subsingleton.elim (ekiGain (τ n) Γ θ₂) 0]
  · obtain ⟨γmin, hγ, hΓ_sub⟩ :=
      @exists_pos_sub_smul_one_posSemidef_of_posDef (Fin dg) _ _ ⟨⟨0, hdg⟩⟩ Γ hΓ
    let Mτ : ℝ := ∑ k ∈ Finset.range N, τ k
    have hMτ : 0 ≤ Mτ := Finset.sum_nonneg fun k hk ↦ (hτ k (Finset.mem_range.mp hk)).le
    let B : ℝ := (Mτ / γmin) ^ 2 * Real.sqrt (dg : ℝ)
    refine ⟨Mτ / γmin, B, Mτ / γmin, by positivity, by positivity, by positivity, fun n hn ↦ ?_⟩
    have hτn : 0 < τ n := hτ n hn
    have hτn_le : τ n ≤ Mτ :=
      Finset.single_le_sum (fun k hk ↦ (hτ k (Finset.mem_range.mp hk)).le)
        (Finset.mem_range.mpr hn)
    have hdiv_le : τ n / γmin ≤ Mτ / γmin := div_le_div_of_nonneg_right hτn_le hγ.le
    refine ⟨fun θ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
    · exact (ekiGain_norm_and_sub_of_smul_one_le hdg hτn.le hγ hΓ_sub θ θ).1.trans
        (mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _))
    · refine (ekiGain_norm_and_sub_of_smul_one_le hdg hτn.le hγ hΓ_sub θ₁ θ₂).2.trans
        (mul_le_mul_of_nonneg_right (add_le_add hdiv_le ?_) (norm_nonneg _))
      have hsq : (τ n / γmin) ^ 2 ≤ (Mτ / γmin) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiv_le 2
      dsimp only [B]; gcongr

/-- Continuity of the EKI gain `ekiGain τ Γ` for `0 ≤ τ` and positive definite `Γ`. -/
theorem continuous_ekiGain {du dg : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {Γ : Matrix (Fin dg) (Fin dg) ℝ} (hΓ : Γ.PosDef) :
    Continuous (ekiGain (du := du) τ Γ) := by
  obtain ⟨A, B, _, hA, hB, _, _, hsub⟩ := exists_ekiGain_norm_and_sub_bound (du := du) hτ hΓ
  exact continuous_of_local_bound fun θ₁ ↦ ⟨A + B * ‖θ₁‖, by positivity, fun θ₂ ↦ hsub θ₁ θ₂⟩

/-- Measurability transfer for `ekiGain τ Γ` when `0 ≤ τ` and `Γ` is positive definite. -/
theorem aestronglyMeasurable_ekiGain {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {du dg : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {Γ : Matrix (Fin dg) (Fin dg) ℝ} (hΓ : Γ.PosDef)
    {θ : Ω' → selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ) × Matrix (Fin du) (Fin dg) ℝ}
    (hθ : AEStronglyMeasurable θ P') :
    AEStronglyMeasurable (fun ω' ↦ ekiGain τ Γ (θ ω')) P' :=
  (continuous_ekiGain hτ hΓ).comp_aestronglyMeasurable hθ

/-- $L^{\ge 2}$ closure of `ekiGain τ Γ` when `0 ≤ τ` and `Γ` is positive definite. -/
theorem memLpGeTwo_ekiGain {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {du dg : ℕ}
    {τ : ℝ} (hτ : 0 ≤ τ) {Γ : Matrix (Fin dg) (Fin dg) ℝ} (hΓ : Γ.PosDef)
    {θ : Ω' → selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ) × Matrix (Fin du) (Fin dg) ℝ}
    (hθ : MemLpGeTwo P' θ) :
    MemLpGeTwo P' (fun ω' ↦ ekiGain τ Γ (θ ω')) := by
  obtain ⟨_, _, C, _, _, hC, hnorm, _⟩ := exists_ekiGain_norm_and_sub_bound (du := du) hτ hΓ
  refine (hθ.smul C).of_norm_le (aestronglyMeasurable_ekiGain hτ hΓ hθ.aestronglyMeasurable)
    fun ω' ↦ ?_
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using hnorm (θ ω')

/-- **Lemma 8 (non-adaptive EKI)**: for any locally
$L^p$-bounded family `IsAdmissible`, positive time steps `τ n > 0` (`n < N`), positive definite
`Γ`, observation `y`, and finite horizon `N`, `ekiUpdate τ Γ y` satisfies Assumption 2
(`IsUpdateLipschitz`). -/
theorem isUpdateLipschitz_ekiUpdate {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {P : Measure Ω}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    (hAdm : IsLocallyBoundedFamily P IsAdmissible)
    {τ : ℕ → ℝ} {N : ℕ} (hτ : ∀ n < N, 0 < τ n)
    {Γ : Matrix (Fin dg) (Fin dg) ℝ} (hΓ : Γ.PosDef)
    (y : EuclideanSpace ℝ (Fin dg)) :
    IsUpdateLipschitz P IsAdmissible (ekiUpdate τ Γ y) N := by
  rw [isUpdateLipschitz_iff, isUpdateLipschitzOn_iff]
  refine ⟨?_, ?_⟩
  · intro n hn Ω' _ P' _ π _ g _ u hu hg θ hθ ξ hξ
    have hK := memLpGeTwo_ekiGain (hτ n hn).le hΓ hθ
    have hRes : MemLpGeTwo P' (fun ω' ↦
        y - evalModel g π u ω' + WithLp.toLp 2 (CFC.sqrt ((τ n)⁻¹ • Γ) *ᵥ (ξ ω').ofLp)) :=
      ((MemLpGeTwo.const y).sub hg).add
        ((MemLpGeTwo.const (CFC.sqrt ((τ n)⁻¹ • Γ))).matrixMulVec
          (memLpGeTwo_of_hasLaw_stdGaussian hξ))
    have hprod : MemLpGeTwo P' (fun ω' ↦ WithLp.toLp 2 (ekiGain (τ n) Γ (θ ω') *ᵥ
        (y.ofLp - (evalModel g π u ω').ofLp + CFC.sqrt ((τ n)⁻¹ • Γ) *ᵥ (ξ ω').ofLp))) := by
      simpa only [ofLp_add', ofLp_sub', WithLp.ofLp_toLp] using hK.matrixMulVec hRes
    simpa only [ekiUpdate_apply] using hu.add hprod
  · intro u₀ hu₀ θ₀ hθ₀ p hp
    have h2p : 2 ≤ 2 * p := by linarith
    have h2p0 : 0 < 2 * p := by linarith
    obtain ⟨rad, hrad, Cg, _, r, hr, hpr, h2pr, hloc⟩ :=
      exists_locallyBounded_ball_max hAdm hu₀ hp
    obtain ⟨A, B, C, hA, hB, hC, hrange⟩ := exists_ekiGain_range_bound (du := du) hτ hΓ
    let Mθ : ℝ := rvLpNorm P 2 θ₀ + rad
    let MK : ℝ := C * Mθ
    let MdK : ℝ := A + B * Mθ
    let Msqrt : ℝ := ∑ k ∈ Finset.range N, ‖CFC.sqrt ((τ k)⁻¹ • Γ)‖
    let Mξ : ℝ := rvLpNorm (stdGaussian (EuclideanSpace ℝ (Fin dg))) (2 * p) id
    let Mres : ℝ := ‖y‖ + Cg + Msqrt * Mξ
    let Cθ_lip : ℝ := MdK * Mres
    let cψ : ℝ := 1 + MK + Cθ_lip
    have hMθ : 0 ≤ Mθ := add_nonneg (rvLpNorm_nonneg P 2 θ₀) hrad.le
    have hMK : 0 ≤ MK := mul_nonneg hC hMθ
    have hMdK : 0 ≤ MdK := add_nonneg hA (mul_nonneg hB hMθ)
    have hMsqrt : 0 ≤ Msqrt := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hMξ : 0 ≤ Mξ := rvLpNorm_nonneg _ _ _
    have hMres : 0 ≤ Mres := by positivity
    have hCθ_lip : 0 ≤ Cθ_lip := mul_nonneg hMdK hMres
    have hcψ : 0 < cψ := by linarith
    refine ⟨rad, hrad, cψ, hcψ, r, hr, ?_⟩
    intro Ω' _ P' _ π hπ n hn g₁ g₂ _ hg₂ u₁ u₂ hu₁ hu₂ hg₁u₁ hg₂u₂ θ₁ θ₂ _ hθ₂ ξ hξ
      _ hbu₂ hbθ₁ _
    have hg₂_bd : rvLpNorm P' (2 * p) (evalModel g₂ π u₂) ≤ Cg := hloc Ω' P' π hπ hg₂ hu₂ hbu₂
    have hθ₁_bd : ‖θ₁‖ ≤ Mθ := norm_const_le_of_rvLpNorm_ball hπ hr hθ₀ hbθ₁
    have hK₁_bd : ‖ekiGain (τ n) Γ θ₁‖ ≤ MK :=
      ((hrange n hn).1 θ₁).trans (mul_le_mul_of_nonneg_left hθ₁_bd hC)
    have hKdiff_pt : ∀ ω' : Ω',
        ‖ekiGain (τ n) Γ θ₁ - ekiGain (τ n) Γ (θ₂ ω')‖ ≤ MdK * ‖θ₁ - θ₂ ω'‖ := fun ω' ↦
      ((hrange n hn).2 θ₁ (θ₂ ω')).trans (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hθ₁_bd hB)) (norm_nonneg _))
    let K₁ := ekiGain (τ n) Γ θ₁
    let K₂ : Ω' → Matrix (Fin du) (Fin dg) ℝ := fun ω' ↦ ekiGain (τ n) Γ (θ₂ ω')
    let res₂ : Ω' → EuclideanSpace ℝ (Fin dg) := fun ω' ↦
      y - evalModel g₂ π u₂ ω' + WithLp.toLp 2 (CFC.sqrt ((τ n)⁻¹ • Γ) *ᵥ (ξ ω').ofLp)
    have hK₂_mem : MemLpGeTwo P' K₂ := memLpGeTwo_ekiGain (hτ n hn).le hΓ hθ₂
    have hres₂_mem : MemLpGeTwo P' res₂ :=
      ((MemLpGeTwo.const y).sub hg₂u₂).add
        ((MemLpGeTwo.const (CFC.sqrt ((τ n)⁻¹ • Γ))).matrixMulVec
          (memLpGeTwo_of_hasLaw_stdGaussian hξ))
    have hsplit : (fun ω' ↦
        ekiUpdate τ Γ y n (u₁ ω') (evalModel g₁ π u₁ ω') θ₁ (ξ ω') -
        ekiUpdate τ Γ y n (u₂ ω') (evalModel g₂ π u₂ ω') (θ₂ ω') (ξ ω')) =
        fun ω' ↦
          (u₁ ω' - u₂ ω') -
            WithLp.toLp 2 (K₁ *ᵥ (evalModel g₁ π u₁ ω' - evalModel g₂ π u₂ ω').ofLp) +
            WithLp.toLp 2 ((K₁ - K₂ ω') *ᵥ (res₂ ω').ofLp) := by
      ext ω' i
      simp only [ekiUpdate_apply, PiLp.sub_apply, PiLp.add_apply, ofLp_add', ofLp_sub',
        res₂, K₁, K₂, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add,
        Pi.add_apply, Pi.sub_apply]
      ring
    have htri := rvLpNorm_sub_add_le hp hsplit (hu₁.sub hu₂)
      ((MemLpGeTwo.const K₁).matrixMulVec (hg₁u₁.sub hg₂u₂))
      (((MemLpGeTwo.const K₁).sub hK₂_mem).matrixMulVec hres₂_mem)
    have hu_bd : rvLpNorm P' p (u₁ - u₂) ≤ rvLpNorm P' r (u₁ - u₂) :=
      rvLpNorm_le_of_le (by linarith) hpr ((hu₁.sub hu₂).memLp r (hp.trans hpr))
    have h2_bd := rvLpNorm_constMat_mulVec_le_r hp hpr hMK hK₁_bd
      (hg₁u₁.sub hg₂u₂ : MemLpGeTwo P' (evalModel g₁ π u₁ - evalModel g₂ π u₂))
    have hres₂_bd : rvLpNorm P' (2 * p) res₂ ≤ Mres := by
      have hsqrt_bd : ‖CFC.sqrt ((τ n)⁻¹ • Γ)‖ ≤ Msqrt :=
        Finset.single_le_sum (f := fun k ↦ ‖CFC.sqrt ((τ k)⁻¹ • Γ)‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hn)
      have hΓ_bd : rvLpNorm P' (2 * p)
          (fun ω' ↦ WithLp.toLp 2 (CFC.sqrt ((τ n)⁻¹ • Γ) *ᵥ (ξ ω').ofLp)) ≤ Msqrt * Mξ := by
        have h1 := rvLpNorm_const_matrixMulVec_le h2p0 (CFC.sqrt ((τ n)⁻¹ • Γ))
          ((memLpGeTwo_of_hasLaw_stdGaussian hξ).memLp (2 * p) h2p)
        rw [rvLpNorm_hasLaw_stdGaussian hξ (2 * p)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hsqrt_bd hMξ)
      have htri_r := rvLpNorm_sub_add_le h2p (f := res₂) rfl (MemLpGeTwo.const y) hg₂u₂
        ((MemLpGeTwo.const (CFC.sqrt ((τ n)⁻¹ • Γ))).matrixMulVec
          (memLpGeTwo_of_hasLaw_stdGaussian hξ))
      rw [rvLpNorm_const (P := P') h2p0] at htri_r
      exact htri_r.trans (add_le_add (add_le_add le_rfl hg₂_bd) hΓ_bd)
    have h3_bd := rvLpNorm_gainDiff_mulVec_le hp h2pr hMdK hK₂_mem hθ₂ hKdiff_pt hres₂_mem
      hres₂_bd
    have hcomb : rvLpNorm P' p (fun ω' ↦
        ekiUpdate τ Γ y n (u₁ ω') (evalModel g₁ π u₁ ω') θ₁ (ξ ω') -
        ekiUpdate τ Γ y n (u₂ ω') (evalModel g₂ π u₂ ω') (θ₂ ω') (ξ ω')) ≤
        1 * rvLpNorm P' r (u₁ - u₂) + Cθ_lip * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') +
          MK * rvLpNorm P' r (evalModel g₁ π u₁ - evalModel g₂ π u₂) := by
      have heta : (fun ω ↦ evalModel g₁ π u₁ ω - evalModel g₂ π u₂ ω) =
          evalModel g₁ π u₁ - evalModel g₂ π u₂ := rfl
      rw [heta] at h2_bd
      have hle := htri.trans (add_le_add (add_le_add hu_bd h2_bd) h3_bd)
      refine hle.trans_eq ?_
      simp only [Cθ_lip]; ring
    exact lip_three_terms_le (rvLpNorm_nonneg _ _ _) (rvLpNorm_nonneg _ _ _)
      (rvLpNorm_nonneg _ _ _) (by linarith) (by linarith) (by linarith) hcomb

/-- Enlarged-space observation matrix $H_{\mathrm{enl}} = [0, I_{d_g}]$ mapping
`Fin (du + dg) → ℝ` to `Fin dg → ℝ` (`ms.tex:563`). -/
def ekiEnlargedH (du dg : ℕ) : Matrix (Fin dg) (Fin (du + dg)) ℝ :=
  Matrix.of fun i j ↦
    Fin.addCases (fun _ ↦ (0 : ℝ)) (fun k ↦ (1 : Matrix (Fin dg) (Fin dg) ℝ) i k) j

/-- Definitional expansion of `ekiEnlargedH`. -/
theorem ekiEnlargedH_def (du dg : ℕ) :
    ekiEnlargedH du dg = Matrix.of fun i j ↦
      Fin.addCases (fun _ ↦ (0 : ℝ)) (fun k ↦ (1 : Matrix (Fin dg) (Fin dg) ℝ) i k) j := by
  unfold ekiEnlargedH; rfl

/-- Entrywise evaluation formula for `ekiEnlargedH`. -/
@[simp, grind =]
theorem ekiEnlargedH_apply (du dg : ℕ) (i : Fin dg) (j : Fin (du + dg)) :
    ekiEnlargedH du dg i j =
      Fin.addCases (fun _ ↦ (0 : ℝ)) (fun k ↦ (1 : Matrix (Fin dg) (Fin dg) ℝ) i k) j := by
  unfold ekiEnlargedH; rfl

private lemma matrix_inv_smul_of_ne_zero {m : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · let : Invertible c := invertibleOfNonzero hc
    simpa only [invOf_eq_inv] using Matrix.inv_smul A c hA
  · have hA0 : A.det = 0 := by by_contra hne; exact hA (Ne.isUnit hne)
    have hcA : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul, hA0, mul_zero]; exact not_isUnit_zero
    rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_non_unit _ hA, Ring.inverse_non_unit _ hcA,
      zero_smul, zero_smul, smul_zero]

private lemma posSemidef_lowerRight_of_enlarged {du dg : ℕ}
    {θ_enl : selfAdjoint (Matrix (Fin (du + dg)) (Fin (du + dg)) ℝ)}
    (hθ_psd : (θ_enl : Matrix (Fin (du + dg)) (Fin (du + dg)) ℝ).PosSemidef)
    {θ_gg : selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ)}
    (hθ_gg : ∀ (i j : Fin dg),
      (θ_enl : Matrix (Fin (du + dg)) (Fin (du + dg)) ℝ)
        (Fin.natAdd du i) (Fin.natAdd du j) = (θ_gg : Matrix (Fin dg) (Fin dg) ℝ) i j) :
    (θ_gg : Matrix (Fin dg) (Fin dg) ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ_gg.2) fun x ↦ ?_
  let z : Fin (du + dg) → ℝ := Fin.append (fun _ ↦ 0) x
  have hnonneg := hθ_psd.dotProduct_mulVec_nonneg z
  have heq : star x ⬝ᵥ ((θ_gg : Matrix (Fin dg) (Fin dg) ℝ) *ᵥ x) =
      star z ⬝ᵥ ((θ_enl : Matrix (Fin (du + dg)) (Fin (du + dg)) ℝ) *ᵥ z) := by
    simp only [dotProduct, star_trivial, Matrix.mulVec, Fin.sum_univ_add, z, Fin.append_left,
      Fin.append_right, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hθ_gg i j]
  rwa [heq]

/-- **Enlarged-space identification of non-adaptive EKI with EnKF (`\label{lmm:apdx-proofs:enkf}`,
`ms.tex:563`)**: for positive semidefinite block covariance `θ_enl` with upper-right block `θ_ug`
and lower-right block `θ_gg`, and `τ n > 0`, the first `du` coordinates of the enlarged-space
EnKF update with observation matrix `ekiEnlargedH du dg = [0, I_{dg}]` and scaled noise covariance
`(τ n)⁻¹ • Γ` agree identically with `ekiUpdate τ Γ y n u g (θ_gg, θ_ug) ξ`. -/
theorem enkfUpdate_enlarged_fst_eq_ekiUpdate {du dg : ℕ} (τ : ℕ → ℝ)
    (Γ : Matrix (Fin dg) (Fin dg) ℝ) (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ)
    (u_enl : EuclideanSpace ℝ (Fin (du + dg))) (u : EuclideanSpace ℝ (Fin du))
    (g : EuclideanSpace ℝ (Fin dg))
    {θ_enl : selfAdjoint (Matrix (Fin (du + dg)) (Fin (du + dg)) ℝ)}
    (hθ_psd : (θ_enl : Matrix (Fin (du + dg)) (Fin (du + dg)) ℝ).PosSemidef)
    (θ_gg : selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ)) (θ_ug : Matrix (Fin du) (Fin dg) ℝ)
    (hθ_ug : ∀ (i : Fin du) (j : Fin dg),
      (θ_enl : Matrix (Fin (du + dg)) (Fin (du + dg)) ℝ)
        (Fin.castAdd dg i) (Fin.natAdd du j) = θ_ug i j)
    (hθ_gg : ∀ (i j : Fin dg),
      (θ_enl : Matrix (Fin (du + dg)) (Fin (du + dg)) ℝ)
        (Fin.natAdd du i) (Fin.natAdd du j) = (θ_gg : Matrix (Fin dg) (Fin dg) ℝ) i j)
    (hτ : 0 < τ n) (ξ : EuclideanSpace ℝ (Fin dg)) :
    WithLp.toLp 2 (fun i : Fin du ↦
      enkfUpdate (ekiEnlargedH du dg) ((τ n)⁻¹ • Γ) (fun _ ↦ y) n u_enl
        (WithLp.toLp 2 (Fin.append u.ofLp g.ofLp)) θ_enl ξ (Fin.castAdd dg i)) =
      ekiUpdate τ Γ y n u g (θ_gg, θ_ug) ξ := by
  have hθ_gg_psd : (θ_gg : Matrix (Fin dg) (Fin dg) ℝ).PosSemidef :=
    posSemidef_lowerRight_of_enlarged hθ_psd hθ_gg
  let H := ekiEnlargedH du dg
  let θm : Matrix (Fin (du + dg)) (Fin (du + dg)) ℝ := θ_enl
  let θggm : Matrix (Fin dg) (Fin dg) ℝ := θ_gg
  have hθH (r : Fin (du + dg)) (j : Fin dg) : (θm * Hᵀ) r j = θm r (Fin.natAdd du j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, H, ekiEnlargedH_apply, Fin.sum_univ_add,
      Fin.addCases_left, Fin.addCases_right, mul_zero, Finset.sum_const_zero, zero_add]
    simp [Matrix.one_apply]
  have hHθH : H * θm * Hᵀ = θggm := by
    ext i j
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, H, ekiEnlargedH_apply, Fin.sum_univ_add, Fin.addCases_left,
      Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add, hθH]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    exact hθ_gg i j
  have hInv : (H * θm * Hᵀ + (τ n)⁻¹ • Γ)⁻¹ = τ n • (τ n • θggm + Γ)⁻¹ := by
    have hsmul : θggm + (τ n)⁻¹ • Γ = (τ n)⁻¹ • (τ n • θggm + Γ) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
    rw [hHθH, hsmul, matrix_inv_smul_of_ne_zero (inv_ne_zero hτ.ne'), inv_inv]
  have hK (i : Fin du) (j : Fin dg) :
      enkfGain H ((τ n)⁻¹ • Γ) θ_enl (Fin.castAdd dg i) j =
        ekiGain (τ n) Γ (θ_gg, θ_ug) i j := by
    rw [enkfGain_eq_of_posSemidef H ((τ n)⁻¹ • Γ) hθ_psd,
      ekiGain_eq_of_posSemidef (τ n) Γ hθ_gg_psd]
    change ((θm * Hᵀ) * (H * θm * Hᵀ + (τ n)⁻¹ • Γ)⁻¹) (Fin.castAdd dg i) j =
      (τ n • θ_ug * (τ n • θggm + Γ)⁻¹) i j
    rw [hInv, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hθH]
    dsimp only [θm, θggm]
    rw [hθ_ug i k, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hH_vec : ekiEnlargedH du dg *ᵥ Fin.append u.ofLp g.ofLp = g.ofLp := by
    ext i
    simp only [Matrix.mulVec, dotProduct, ekiEnlargedH_apply, Fin.sum_univ_add,
      Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right, zero_mul,
      Finset.sum_const_zero, zero_add]
    simp [Matrix.one_apply]
  ext i
  simp only [enkfUpdate_apply, ekiUpdate_apply, PiLp.add_apply, Fin.append_left]
  rw [hH_vec]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hK i j]

end EKI

/-! ### 5. Matrix Square-Root Continuity, $L^{\ge 2}$ Closure, and Lemma 10 -/

section MatrixSqrtLp

private lemma toEuclideanCLM_nonneg_of_psd {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) :
    (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ≤
      Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨(Matrix.isHermitian_iff_isSelfAdjoint.mp hA.isHermitian).map
      (Matrix.toEuclideanCLM (𝕜 := ℝ)), fun v ↦ ?_⟩
  simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
  exact hA.dotProduct_mulVec_nonneg v.ofLp

/-- **Uniform $1/2$-Hölder bound for `CFC.sqrt` on positive semidefinite matrices** under
`Matrix.Norms.L2Operator`: `‖CFC.sqrt A - CFC.sqrt B‖ ≤ 2 * √‖A - B‖`. -/
theorem l2_opNorm_cfcSqrt_sub_le_of_posSemidef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ‖CFC.sqrt A - CFC.sqrt B‖ ≤ 2 * Real.sqrt ‖A - B‖ := by
  have hbound := ContinuousLinearMap.norm_cfcSqrt_sub_le_of_nonneg
    (toEuclideanCLM_nonneg_of_psd hA) (toEuclideanCLM_nonneg_of_psd hB)
  have hlhs : ‖CFC.sqrt (Matrix.toEuclideanCLM (𝕜 := ℝ) A) -
      CFC.sqrt (Matrix.toEuclideanCLM (𝕜 := ℝ) B)‖ = ‖CFC.sqrt A - CFC.sqrt B‖ := by
    rw [← Matrix.toEuclideanCLM_cfcSqrt hA, ← Matrix.toEuclideanCLM_cfcSqrt hB, ← map_sub,
      Matrix.l2_opNorm_toEuclideanCLM]
  have hrhs : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A - Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ =
      ‖A - B‖ := by
    rw [← map_sub, Matrix.l2_opNorm_toEuclideanCLM]
  rwa [hlhs, hrhs] at hbound

/-- Continuity of `CFC.sqrt` on the cone of positive semidefinite real matrices. -/
theorem continuousOn_cfcSqrt_posSemidef {d : ℕ} :
    ContinuousOn (CFC.sqrt : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
      {A | A.PosSemidef} := by
  rw [Metric.continuousOn_iff]
  intro A _ ε hε
  refine ⟨(ε / 2) ^ 2, by positivity, fun B hB hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  rw [norm_sub_rev B A] at hdist
  have hsqrt : Real.sqrt ‖A - B‖ < ε / 2 := (Real.sqrt_lt' (by positivity)).mpr hdist
  have hle := l2_opNorm_cfcSqrt_sub_le_of_posSemidef hB ‹A.PosSemidef›
  rw [norm_sub_rev B A] at hle
  linarith

/-- Continuity of `A ↦ CFC.sqrt A₊` on `selfAdjoint (Matrix (Fin d) (Fin d) ℝ)`. -/
theorem continuous_cfcSqrt_posSemidefPart {d : ℕ} :
    Continuous fun A : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) ↦
      CFC.sqrt (Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2).posSemidefPart :=
  continuousOn_cfcSqrt_posSemidef.comp_continuous continuous_posSemidefPart_selfAdjoint
    fun A ↦ (Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2).posSemidef_posSemidefPart

private def symmProjMat (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    selfAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
  ⟨(2⁻¹ : ℝ) • (M + Mᵀ), Matrix.isHermitian_iff_isSelfAdjoint.mp <| by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j; simp [add_comm]⟩

private lemma cfcSqrt_symmProj_posSemidefPart_eq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) :
    CFC.sqrt (Matrix.isHermitian_iff_isSelfAdjoint.mpr (symmProjMat d M).2).posSemidefPart =
      CFC.sqrt M := by
  have hsymm : (symmProjMat d M : Matrix (Fin d) (Fin d) ℝ) = M := by
    have htr : Mᵀ = M := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
    ext i j
    change (2⁻¹ : ℝ) * (M i j + Mᵀ i j) = M i j
    rw [htr]; ring
  congr 1
  calc (Matrix.isHermitian_iff_isSelfAdjoint.mpr (symmProjMat d M).2).posSemidefPart
      = (symmProjMat d M : Matrix (Fin d) (Fin d) ℝ) :=
        Matrix.IsHermitian.posSemidefPart_eq_self_of_posSemidef (hsymm.symm ▸ hM)
    _ = M := hsymm

/-- Measurability transfer for `CFC.sqrt` on positive-semidefinite-valued random matrices. -/
theorem aestronglyMeasurable_cfcSqrt_posSemidef {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {d : ℕ} {M : Ω' → Matrix (Fin d) (Fin d) ℝ}
    (hM_meas : AEStronglyMeasurable M P') (hM_psd : ∀ ω', (M ω').PosSemidef) :
    AEStronglyMeasurable (fun ω' ↦ CFC.sqrt (M ω')) P' := by
  have hsymm_cont : Continuous (symmProjMat d) :=
    Continuous.subtype_mk ((continuous_id.add
      (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℝ
        ℝ).toLinearMap.continuous_of_finiteDimensional).const_smul (2⁻¹ : ℝ)) _
  have heq : (fun ω' ↦ CFC.sqrt (M ω')) = fun ω' ↦ CFC.sqrt
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr (symmProjMat d (M ω')).2).posSemidefPart :=
    funext fun ω' ↦ (cfcSqrt_symmProj_posSemidefPart_eq (hM_psd ω')).symm
  rw [heq]
  exact (continuous_cfcSqrt_posSemidefPart.comp hsymm_cont).comp_aestronglyMeasurable hM_meas

/-- $L^{\ge 2}$ closure of `CFC.sqrt` on positive-semidefinite-valued random matrices over a finite
measure space (`‖CFC.sqrt A‖ ≤ 2 * √‖A‖ ≤ 1 + ‖A‖`). -/
theorem memLpGeTwo_cfcSqrt_posSemidef {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsFiniteMeasure P'] {d : ℕ} {M : Ω' → Matrix (Fin d) (Fin d) ℝ}
    (hM : MemLpGeTwo P' M) (hM_psd : ∀ ω', (M ω').PosSemidef) :
    MemLpGeTwo P' (fun ω' ↦ CFC.sqrt (M ω')) := by
  refine ((MemLpGeTwo.const (1 : ℝ)).add hM.norm).of_norm_le
    (aestronglyMeasurable_cfcSqrt_posSemidef hM.aestronglyMeasurable hM_psd) fun ω' ↦ ?_
  have hsqrt_le : ‖CFC.sqrt (M ω')‖ ≤ 2 * Real.sqrt ‖M ω'‖ := by
    simpa only [CFC.sqrt_zero, sub_zero] using
      l2_opNorm_cfcSqrt_sub_le_of_posSemidef (hM_psd ω') Matrix.PosSemidef.zero
  have hquad : 2 * Real.sqrt ‖M ω'‖ ≤ 1 + ‖M ω'‖ := by
    have hsq : Real.sqrt ‖M ω'‖ ^ 2 = ‖M ω'‖ := Real.sq_sqrt (norm_nonneg _)
    nlinarith [sq_nonneg (1 - Real.sqrt ‖M ω'‖)]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1 : ℝ) + ‖M ω'‖)]
  exact hsqrt_le.trans hquad

/-- **Sharp van Hemmen--Ando $L^p$ square-root bound**: for positive `p > 0`, `μ > 0`,
`(M₁ ω' - μ • 1).PosSemidef`, and `(M₂ ω').PosSemidef`,
`rvLpNorm P' p (fun ω' ↦ CFC.sqrt (M₁ ω') - CFC.sqrt (M₂ ω')) ≤ (√μ)⁻¹ * rvLpNorm P' p (M₁ - M₂)`.
-/
theorem rvLpNorm_cfcSqrt_sub_le_of_left_bound {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {d : ℕ} {M₁ M₂ : Ω' → Matrix (Fin d) (Fin d) ℝ} {μ p : ℝ}
    (hμ : 0 < μ) (hp : 0 < p) (hM₁_meas : AEStronglyMeasurable M₁ P')
    (hM₂_meas : AEStronglyMeasurable M₂ P')
    (hdiff_Lp : MemLp (fun ω' ↦ M₁ ω' - M₂ ω') (ENNReal.ofReal p) P')
    (hM₁ : ∀ ω', (M₁ ω' - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hM₂ : ∀ ω', (M₂ ω').PosSemidef) :
    rvLpNorm P' p (fun ω' ↦ CFC.sqrt (M₁ ω') - CFC.sqrt (M₂ ω')) ≤
      (Real.sqrt μ)⁻¹ * rvLpNorm P' p (fun ω' ↦ M₁ ω' - M₂ ω') := by
  have hM₁_psd : ∀ ω', (M₁ ω').PosSemidef := fun ω' ↦ by
    simpa only [add_sub_cancel] using (Matrix.PosSemidef.one.smul hμ.le).add (hM₁ ω')
  exact rvLpNorm_le_const_mul hp (inv_nonneg.mpr (Real.sqrt_nonneg μ))
    ((aestronglyMeasurable_cfcSqrt_posSemidef hM₁_meas hM₁_psd).sub
      (aestronglyMeasurable_cfcSqrt_posSemidef hM₂_meas hM₂))
    hdiff_Lp (fun ω' ↦ l2_opNorm_cfcSqrt_sub_le_of_left_bound hμ (hM₁ ω') (hM₂ ω'))

private lemma inv_sqrt_le_sqrt_two_div {μ : ℝ} :
    (Real.sqrt μ)⁻¹ ≤ Real.sqrt (2 / μ) := by
  calc (Real.sqrt μ)⁻¹ = 1 * (Real.sqrt μ)⁻¹ := (one_mul _).symm
    _ ≤ Real.sqrt 2 * (Real.sqrt μ)⁻¹ := by
        gcongr; exact Real.one_le_sqrt.mpr (by norm_num)
    _ = Real.sqrt (2 / μ) := by rw [Real.sqrt_div (by positivity), div_eq_mul_inv]

/-- **Lemma 10 (`\label{lmm:apdx-proofs:ipm:sqrtm}`, `ms.tex:578–580`)**: for
`M₁, M₂ ∈ L^{\ge 2}(P')` with `μ > 0`, `∀ ω', (M₁ ω' - μ • 1).PosSemidef`, and
`∀ ω', (M₂ ω').PosSemidef`, `‖√M₁ - √M₂‖_p ≤ √(2 / μ) * ‖M₁ - M₂‖_p` for all `p ≥ 2`. -/
theorem rvLpNorm_cfcSqrt_sub_le_sqrt_two_div {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {d : ℕ} {M₁ M₂ : Ω' → Matrix (Fin d) (Fin d) ℝ} {μ p : ℝ}
    (hμ : 0 < μ) (hp : 2 ≤ p) (hM₁_Lp : MemLpGeTwo P' M₁) (hM₂_Lp : MemLpGeTwo P' M₂)
    (hM₁ : ∀ ω', (M₁ ω' - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hM₂ : ∀ ω', (M₂ ω').PosSemidef) :
    rvLpNorm P' p (fun ω' ↦ CFC.sqrt (M₁ ω') - CFC.sqrt (M₂ ω')) ≤
      Real.sqrt (2 / μ) * rvLpNorm P' p (fun ω' ↦ M₁ ω' - M₂ ω') :=
  (rvLpNorm_cfcSqrt_sub_le_of_left_bound hμ (by linarith) hM₁_Lp.aestronglyMeasurable
    hM₂_Lp.aestronglyMeasurable ((hM₁_Lp.sub hM₂_Lp).memLp p hp) hM₁ hM₂).trans
      (mul_le_mul_of_nonneg_right inv_sqrt_le_sqrt_two_div (rvLpNorm_nonneg _ _ _))

/-- Finite-measure `1 ≤ p` variant of `rvLpNorm_cfcSqrt_sub_le_sqrt_two_div`. -/
theorem rvLpNorm_cfcSqrt_sub_le_sqrt_two_div_of_one_le {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsFiniteMeasure P'] {d : ℕ} {M₁ M₂ : Ω' → Matrix (Fin d) (Fin d) ℝ}
    {μ p : ℝ} (hμ : 0 < μ) (hp : 1 ≤ p) (hM₁_Lp : MemLpGeTwo P' M₁)
    (hM₂_Lp : MemLpGeTwo P' M₂)
    (hM₁ : ∀ ω', (M₁ ω' - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hM₂ : ∀ ω', (M₂ ω').PosSemidef) :
    rvLpNorm P' p (fun ω' ↦ CFC.sqrt (M₁ ω') - CFC.sqrt (M₂ ω')) ≤
      Real.sqrt (2 / μ) * rvLpNorm P' p (fun ω' ↦ M₁ ω' - M₂ ω') :=
  (rvLpNorm_cfcSqrt_sub_le_of_left_bound hμ (by linarith) hM₁_Lp.aestronglyMeasurable
    hM₂_Lp.aestronglyMeasurable ((hM₁_Lp.sub hM₂_Lp).memLp_of_one_le p hp) hM₁ hM₂).trans
      (mul_le_mul_of_nonneg_right inv_sqrt_le_sqrt_two_div (rvLpNorm_nonneg _ _ _))

end MatrixSqrtLp

end Papers.arxiv_2405_10146
