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

public import Papers.arxiv_2405_10146.MethodVerification

import PaperLib.Analysis.Matrix.SqrtLipschitz
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Ensemble Kalman Sampling (EKS) Regularity, Kernel Propagation, and Counterexamples

Formalization of non-adaptive ensemble Kalman sampling (EKS) in `ms.tex` (`\label{ex:intro:ipm:eks}`
and Appendix A `\label{lmm:apdx-proofs:eks}`) under standard Lean axioms.

## Main declarations
* `eksRegularizer`, `eksUpdate`, `eksImplicitEq`, `eksImplicitUpdate`, `eksImplicitEq_iff`,
  `eksPosDefPred`, `isUpdateLipschitzOn_eksUpdate`, `isUpdateLipschitzOn_eksImplicitUpdate`.
* `crossCovMatrix_eksUpdate_posDef_imp`, `eks_meanField_forall_sub_smul_posSemidef`,
  `crossCovMatrix_eksImplicitUpdate_posDef_imp`,
  `eksImplicitUpdate_meanField_forall_sub_smul_posSemidef`.
* `eksUnprojUpdate`, `exists_unprojected_eks_not_isUpdateLipschitzOn`,
  `eksRegularizer_non_contraction_fin_two`, `eksUpdate_ne_eksImplicitUpdate`.

## Source correspondence
* `\label{ex:intro:ipm:eks}` (`ms.tex:116`): `eksImplicitEq`, `eksImplicitUpdate`.
* `\label{lmm:apdx-proofs:eks}` (`ms.tex:583–601`): `isUpdateLipschitzOn_eksUpdate`,
  `isUpdateLipschitzOn_eksImplicitUpdate`, `eks*_meanField_forall_sub_smul_posSemidef`.

## Formalization Notes
* `ms.tex:589` omits `I⁺` in `(I + τ_n θ₁ Γ₀⁻¹)⁻¹`
  (`exists_unprojected_eks_not_isUpdateLipschitzOn`) and `(I + τ_n θ₁ Γ₀⁻¹)⁻¹` on noise vs
  `ms.tex:116` (`eksUpdate_ne_eksImplicitUpdate`); `ms.tex:598–601` claims
  `‖(I + τ_n θ₂¹ Γ₀⁻¹)⁻¹‖ ≤ 1` (`eksRegularizer_non_contraction_fin_two`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2405_10146

open ProbabilityTheory

universe u

/-! ### 1. Shared Local Helpers -/

section SharedHelpers

private lemma norm_sa_coe_sub {d : ℕ} (A B : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
    ‖(A : Matrix (Fin d) (Fin d) ℝ) - (B : Matrix (Fin d) (Fin d) ℝ)‖ = ‖A - B‖ := by
  rw [← AddSubgroup.coe_sub, AddSubgroup.coe_norm]

private lemma posSemidef_of_sub_smul_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ}
    (hμ : 0 ≤ μ) (hM : (M - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) : M.PosSemidef := by
  simpa only [add_sub_cancel] using (Matrix.PosSemidef.one.smul hμ).add hM

private lemma posDef_of_sub_smul_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hM : (M - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) : M.PosDef := by
  simpa only [add_sub_cancel] using (Matrix.PosDef.one.smul hμ).add_posSemidef hM

private lemma rvLpNorm_hasLaw_stdGaussian' {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {dξ : ℕ} {ξ : Ω' → EuclideanSpace ℝ (Fin dξ)}
    (hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ (Fin dξ))) P') (q : ℝ) :
    rvLpNorm P' q ξ = rvLpNorm (stdGaussian (EuclideanSpace ℝ (Fin dξ))) q id := by
  rw [rvLpNorm_def, rvLpNorm_def, ← hξ.map_eq, integral_map hξ.aemeasurable]
  · simp
  · exact (continuous_norm.aemeasurable.pow_const q).aestronglyMeasurable

private lemma rvLpNorm_le_const_mul' {Ω' E F : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F] {q C : ℝ} (hq : 0 < q)
    (hC : 0 ≤ C) {f : Ω' → E} {g : Ω' → F} (hf_meas : AEStronglyMeasurable f P')
    (hg_mem : MemLp g (ENNReal.ofReal q) P') (hpt : ∀ ω', ‖f ω'‖ ≤ C * ‖g ω'‖) :
    rvLpNorm P' q f ≤ C * rvLpNorm P' q g := by
  have hle := rvLpNorm_le_of_norm_le hq hf_meas (hg_mem.const_smul C) fun ω' ↦ by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using hpt ω'
  rwa [show (C • g) = fun ω' ↦ C • g ω' from rfl, rvLpNorm_smul hq C g, Real.norm_eq_abs,
    abs_of_nonneg hC] at hle

private lemma rvLpNorm_const_matrixMulVec_le' {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {m n : ℕ} {q : ℝ} (hq : 0 < q) (A : Matrix (Fin m) (Fin n) ℝ)
    {x : Ω' → EuclideanSpace ℝ (Fin n)} (hx : MemLp x (ENNReal.ofReal q) P') :
    rvLpNorm P' q (fun ω' ↦ WithLp.toLp 2 (A *ᵥ (x ω').ofLp)) ≤ ‖A‖ * rvLpNorm P' q x :=
  rvLpNorm_le_const_mul' hq (norm_nonneg A)
    ((Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.comp_aestronglyMeasurable
      hx.aestronglyMeasurable) hx (fun ω' ↦ Matrix.l2_opNorm_mulVec A (x ω'))

private lemma rvLpNorm_constMat_mulVec_le_r' {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {m n : ℕ} {p r MA : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r)
    (hMA : 0 ≤ MA) {A : Matrix (Fin m) (Fin n) ℝ} (hA : ‖A‖ ≤ MA)
    {x : Ω' → EuclideanSpace ℝ (Fin n)} (hx : MemLpGeTwo P' x) :
    rvLpNorm P' p (fun ω' ↦ WithLp.toLp 2 (A *ᵥ (x ω').ofLp)) ≤ MA * rvLpNorm P' r x :=
  (rvLpNorm_const_matrixMulVec_le' (by linarith) A (hx.memLp p hp)).trans
    (mul_le_mul hA (rvLpNorm_le_of_le (by linarith) hpr (hx.memLp r (hp.trans hpr)))
      (rvLpNorm_nonneg _ _ _) hMA)

private lemma rvLpNorm_gainDiff_mulVec_le' {Ω' Eθ : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [NormedAddCommGroup Eθ] [NormedSpace ℝ Eθ] {m n : ℕ}
    {p r MdK Mres : ℝ} (hp : 2 ≤ p) (h2pr : 2 * p ≤ r) (hMdK : 0 ≤ MdK)
    {K₁ : Matrix (Fin m) (Fin n) ℝ} {K₂ : Ω' → Matrix (Fin m) (Fin n) ℝ}
    (hK₂ : MemLpGeTwo P' K₂) {θ₁ : Eθ} {θ₂ : Ω' → Eθ} (hθ₂ : MemLpGeTwo P' θ₂)
    (hpt : ∀ ω', ‖K₁ - K₂ ω'‖ ≤ MdK * ‖θ₁ - θ₂ ω'‖) {res₂ : Ω' → EuclideanSpace ℝ (Fin n)}
    (hres₂ : MemLpGeTwo P' res₂) (hres₂_bd : rvLpNorm P' (2 * p) res₂ ≤ Mres) :
    rvLpNorm P' p (fun ω' ↦ WithLp.toLp 2 ((K₁ - K₂ ω') *ᵥ (res₂ ω').ofLp)) ≤
      MdK * Mres * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') := by
  have h2p : 2 ≤ 2 * p := by linarith
  have h2p0 : 0 < 2 * p := by linarith
  have hKdiff : MemLpGeTwo P' (fun ω' ↦ K₁ - K₂ ω') := (MemLpGeTwo.const K₁).sub hK₂
  have hθdiff : MemLpGeTwo P' (fun ω' ↦ θ₁ - θ₂ ω') := (MemLpGeTwo.const θ₁).sub hθ₂
  have hKdiff_bd : rvLpNorm P' (2 * p) (fun ω' ↦ K₁ - K₂ ω') ≤
      MdK * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') :=
    (rvLpNorm_le_const_mul' h2p0 hMdK hKdiff.aestronglyMeasurable (hθdiff.memLp (2 * p) h2p)
      hpt).trans (mul_le_mul_of_nonneg_left
        (rvLpNorm_le_of_le h2p0 h2pr (hθdiff.memLp r (h2p.trans h2pr))) hMdK)
  exact (rvLpNorm_matrixMulVec_le_two_mul (by linarith) (hKdiff.memLp (2 * p) h2p)
    (hres₂.memLp (2 * p) h2p)).trans ((mul_le_mul hKdiff_bd hres₂_bd (rvLpNorm_nonneg _ _ _)
      (mul_nonneg hMdK (rvLpNorm_nonneg _ _ _))).trans_eq (by ring))

private lemma rvLpNorm_ball_add_const' {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P'] [NormedAddCommGroup E]
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {q r d : ℝ} (hq : 2 ≤ q) (hqr : q ≤ r)
    {θ₀ : Ω → E} (hθ₀ : MemLpGeTwo P θ₀) {θ₂ : Ω' → E} (hθ₂ : MemLpGeTwo P' θ₂)
    (hb : rvLpNorm P' r (θ₂ - θ₀ ∘ π) ≤ d) : rvLpNorm P' q θ₂ ≤ rvLpNorm P q θ₀ + d := by
  have hθ₀_mp : MemLpGeTwo P' (θ₀ ∘ π) := hθ₀.comp_measurePreserving hπ
  have htri : rvLpNorm P' q θ₂ ≤ rvLpNorm P' q (θ₀ ∘ π) + rvLpNorm P' q (θ₂ - θ₀ ∘ π) := by
    conv_lhs => rw [show θ₂ = fun ω' ↦ θ₀ (π ω') + (θ₂ - θ₀ ∘ π) ω' from by ext ω'; simp]
    exact rvLpNorm_add_le (by linarith) (hθ₀_mp.memLp q hq) ((hθ₂.sub hθ₀_mp).memLp q hq)
  rw [rvLpNorm_comp_measurePreserving hθ₀.aestronglyMeasurable hπ] at htri
  exact htri.trans (add_le_add le_rfl ((rvLpNorm_le_of_le (by linarith) hqr
    ((hθ₂.sub hθ₀_mp).memLp r (hq.trans hqr))).trans hb))

private lemma norm_const_le_of_rvLpNorm_ball' {Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) {r d : ℝ} (hr : 2 ≤ r)
    {θ₀ : Ω → E} (hθ₀ : MemLpGeTwo P θ₀) {θ₁ : E}
    (hb : rvLpNorm P' r ((fun _ ↦ θ₁) - θ₀ ∘ π) ≤ d) : ‖θ₁‖ ≤ rvLpNorm P 2 θ₀ + d := by
  simpa only [rvLpNorm_const (P := P') two_pos] using
    rvLpNorm_ball_add_const' hπ le_rfl hr hθ₀ (MemLpGeTwo.const θ₁) hb

private lemma exists_locallyBounded_ball_max' {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {P : Measure Ω}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    (hAdm : IsLocallyBoundedFamily P IsAdmissible) {u₀ : Ω → EuclideanSpace ℝ (Fin du)}
    (hu₀ : MemLpGeTwo P u₀) {p : ℝ} (hp : 2 ≤ p) :
    ∃ rad > (0 : ℝ), ∃ Cg > (0 : ℝ), ∃ r ≥ (2 : ℝ), p ≤ r ∧ 2 * p ≤ r ∧
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (π : Ω' → Ω), MeasurePreserving π P' P →
        ∀ {g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}, IsAdmissible g →
          ∀ {u : Ω' → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P' u →
            rvLpNorm P' r (u - u₀ ∘ π) ≤ rad → rvLpNorm P' (2 * p) (evalModel g π u) ≤ Cg := by
  obtain ⟨rad, hrad, Cg, hCg, r₀, hr₀, hloc⟩ :=
    (isLocallyBoundedFamily_iff.mp hAdm) (2 * p) (by linarith) hu₀
  refine ⟨rad, hrad, Cg, hCg, max (2 * p) r₀, (by linarith : 2 ≤ 2 * p).trans (le_max_left _ _),
    (by linarith : p ≤ 2 * p).trans (le_max_left _ _), le_max_left _ _,
    fun Ω' _ P' _ π hπ g hg u hu hb ↦ hloc Ω' P' π hπ hg hu <|
      (rvLpNorm_le_of_le (by linarith) (le_max_right (2 * p) r₀)
        ((hu.sub (hu₀.comp_measurePreserving hπ)).memLp (max (2 * p) r₀)
          (hr₀.trans (le_max_right _ _)))).trans hb⟩

end SharedHelpers

/-! ### 2. EKS Definitions and Implicit Form -/

section EksDefinitions

/-- Spectral-projected EKS regularizer $(I + \tau I^+(\theta_1) \Gamma_0^{-1})^{-1}$
(`\label{lmm:apdx-proofs:eks}`, `ms.tex:589`). -/
def eksRegularizer {d : ℕ} (τ : ℝ) (Γ₀ : Matrix (Fin d) (Fin d) ℝ)
    (θ₁ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ :=
  (1 + τ • (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₁.2).posSemidefPart * Γ₀⁻¹)⁻¹

/-- Definitional expansion of `eksRegularizer`. -/
theorem eksRegularizer_def {d : ℕ} (τ : ℝ) (Γ₀ : Matrix (Fin d) (Fin d) ℝ)
    (θ₁ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
    eksRegularizer τ Γ₀ θ₁ =
      (1 + τ • (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₁.2).posSemidefPart * Γ₀⁻¹)⁻¹ := by
  unfold eksRegularizer; rfl

/-- Entrywise evaluation formula for `eksRegularizer`. -/
@[simp, grind =]
theorem eksRegularizer_apply {d : ℕ} (τ : ℝ) (Γ₀ : Matrix (Fin d) (Fin d) ℝ)
    (θ₁ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) (i j : Fin d) :
    eksRegularizer τ Γ₀ θ₁ i j =
      ((1 + τ • (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₁.2).posSemidefPart * Γ₀⁻¹)⁻¹) i j := by
  unfold eksRegularizer; rfl

/-- Reduction of `eksRegularizer` when `θ₁` is positive semidefinite. -/
theorem eksRegularizer_eq_of_posSemidef {d : ℕ} (τ : ℝ) (Γ₀ : Matrix (Fin d) (Fin d) ℝ)
    {θ₁ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)}
    (hθ₁ : (θ₁ : Matrix (Fin d) (Fin d) ℝ).PosSemidef) :
    eksRegularizer τ Γ₀ θ₁ = (1 + τ • (θ₁ : Matrix (Fin d) (Fin d) ℝ) * Γ₀⁻¹)⁻¹ := by
  rw [eksRegularizer_def, Matrix.IsHermitian.posSemidefPart_eq_self_of_posSemidef hθ₁]

/-- Stabilized explicit EKS update map (`\label{lmm:apdx-proofs:eks}`, `ms.tex:589`) with `I⁺`
applied inside both `eksRegularizer` and `CFC.sqrt`. -/
def eksUpdate {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (Γ₀ : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin dg))
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (eksRegularizer (τ n) Γ₀ θ.1 *ᵥ
    (u.ofLp + (τ n • θ.2 * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp)) +
    CFC.sqrt ((2 * τ n) •
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart) *ᵥ ξ.ofLp)

/-- Definitional expansion of `eksUpdate`. -/
theorem eksUpdate_def {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (Γ₀ : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin dg)) :
    eksUpdate (d := d) (dg := dg) τ Γ Γ₀ y = fun n u g θ ξ ↦
      WithLp.toLp 2 (eksRegularizer (τ n) Γ₀ θ.1 *ᵥ
        (u.ofLp + (τ n • θ.2 * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp)) +
        CFC.sqrt ((2 * τ n) •
          (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart) *ᵥ ξ.ofLp) := by
  unfold eksUpdate; rfl

/-- Pointwise evaluation formula for `eksUpdate`. -/
@[simp, grind =]
theorem eksUpdate_apply {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (Γ₀ : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin dg))
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    eksUpdate τ Γ Γ₀ y n u g θ ξ =
      WithLp.toLp 2 (eksRegularizer (τ n) Γ₀ θ.1 *ᵥ
        (u.ofLp + (τ n • θ.2 * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp)) +
        CFC.sqrt ((2 * τ n) •
          (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart) *ᵥ ξ.ofLp) := by
  unfold eksUpdate; rfl

/-- Reduction of `eksUpdate` when `θ.1` is positive semidefinite. -/
theorem eksUpdate_eq_of_posSemidef {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (Γ₀ : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin dg))
    {θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ}
    (hθ : (θ.1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef) (ξ : EuclideanSpace ℝ (Fin d)) :
    eksUpdate τ Γ Γ₀ y n u g θ ξ =
      WithLp.toLp 2 ((1 + τ n • (θ.1 : Matrix (Fin d) (Fin d) ℝ) * Γ₀⁻¹)⁻¹ *ᵥ
        (u.ofLp + (τ n • θ.2 * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp)) +
        CFC.sqrt ((2 * τ n) • (θ.1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ.ofLp) := by
  rw [eksUpdate_apply, eksRegularizer_eq_of_posSemidef _ _ hθ,
    Matrix.IsHermitian.posSemidefPart_eq_self_of_posSemidef hθ]

/-- Exact implicit-equation solution of `\label{ex:intro:ipm:eks}` (`ms.tex:116`) with `I⁺`. -/
def eksImplicitUpdate {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (Γ₀ : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin dg))
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (eksRegularizer (τ n) Γ₀ θ.1 *ᵥ
    (u.ofLp + (τ n • θ.2 * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp) +
      CFC.sqrt ((2 * τ n) •
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart) *ᵥ ξ.ofLp))

/-- Definitional expansion of `eksImplicitUpdate`. -/
theorem eksImplicitUpdate_def {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (Γ₀ : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin dg)) :
    eksImplicitUpdate (d := d) (dg := dg) τ Γ Γ₀ y = fun n u g θ ξ ↦
      WithLp.toLp 2 (eksRegularizer (τ n) Γ₀ θ.1 *ᵥ
        (u.ofLp + (τ n • θ.2 * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp) +
          CFC.sqrt ((2 * τ n) •
            (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart) *ᵥ ξ.ofLp)) := by
  unfold eksImplicitUpdate; rfl

/-- Pointwise evaluation formula for `eksImplicitUpdate`. -/
@[simp, grind =]
theorem eksImplicitUpdate_apply {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (Γ₀ : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin dg))
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    eksImplicitUpdate τ Γ Γ₀ y n u g θ ξ =
      WithLp.toLp 2 (eksRegularizer (τ n) Γ₀ θ.1 *ᵥ
        (u.ofLp + (τ n • θ.2 * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp) +
          CFC.sqrt ((2 * τ n) •
            (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart) *ᵥ ξ.ofLp)) := by
  unfold eksImplicitUpdate; rfl

/-- Reduction of `eksImplicitUpdate` when `θ.1` is positive semidefinite. -/
theorem eksImplicitUpdate_eq_of_posSemidef {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (Γ₀ : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin dg))
    {θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ}
    (hθ : (θ.1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef) (ξ : EuclideanSpace ℝ (Fin d)) :
    eksImplicitUpdate τ Γ Γ₀ y n u g θ ξ =
      WithLp.toLp 2 ((1 + τ n • (θ.1 : Matrix (Fin d) (Fin d) ℝ) * Γ₀⁻¹)⁻¹ *ᵥ
        (u.ofLp + (τ n • θ.2 * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp) +
          CFC.sqrt ((2 * τ n) • (θ.1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ.ofLp)) := by
  rw [eksImplicitUpdate_apply, eksRegularizer_eq_of_posSemidef _ _ hθ,
    Matrix.IsHermitian.posSemidefPart_eq_self_of_posSemidef hθ]

/-- Implicit EKS step equation (`\label{ex:intro:ipm:eks}`, `ms.tex:116`) with `I⁺` on `θ.1`. -/
def eksImplicitEq {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (Γ₀ : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin dg))
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ)
    (ξ uNext : EuclideanSpace ℝ (Fin d)) : Prop :=
  uNext = u + WithLp.toLp 2 ((τ n • θ.2 * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp) -
    (τ n • (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart * Γ₀⁻¹) *ᵥ uNext.ofLp +
    CFC.sqrt ((2 * τ n) •
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart) *ᵥ ξ.ofLp)

/-- Definitional expansion of `eksImplicitEq`. -/
theorem eksImplicitEq_def {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (Γ₀ : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin dg))
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ)
    (ξ uNext : EuclideanSpace ℝ (Fin d)) :
    eksImplicitEq τ Γ Γ₀ y n u g θ ξ uNext =
      (uNext = u + WithLp.toLp 2 ((τ n • θ.2 * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp) -
        (τ n • (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart * Γ₀⁻¹) *ᵥ
          uNext.ofLp +
        CFC.sqrt ((2 * τ n) •
          (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart) *ᵥ ξ.ofLp)) := by
  unfold eksImplicitEq; rfl

/-- For `0 ≤ τ n` and `Γ₀.PosDef`, `eksImplicitEq` holds iff `uNext = eksImplicitUpdate ...`. -/
theorem eksImplicitEq_iff {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg))
    {n : ℕ} (hτ : 0 ≤ τ n) (u : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin dg))
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ)
    (ξ uNext : EuclideanSpace ℝ (Fin d)) :
    eksImplicitEq τ Γ Γ₀ y n u g θ ξ uNext ↔
      uNext = eksImplicitUpdate τ Γ Γ₀ y n u g θ ξ := by
  let P := (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart
  let A : Matrix (Fin d) (Fin d) ℝ := 1 + τ n • P * Γ₀⁻¹
  let rhs : Fin d → ℝ := u.ofLp + (τ n • θ.2 * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp) +
    CFC.sqrt ((2 * τ n) • P) *ᵥ ξ.ofLp
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (isUnit_one_add_smul_mul_inv_of_posSemidef hΓ₀
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidef_posSemidefPart hτ)
  have hEq : eksImplicitEq τ Γ Γ₀ y n u g θ ξ uNext ↔ A *ᵥ uNext.ofLp = rhs := by
    rw [eksImplicitEq_def, show A *ᵥ uNext.ofLp = uNext.ofLp + (τ n • P * Γ₀⁻¹) *ᵥ uNext.ofLp
      from by dsimp only [A]; rw [Matrix.add_mulVec, Matrix.one_mulVec]]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hv := congrArg WithLp.ofLp h; rw [WithLp.ofLp_add, WithLp.ofLp_toLp] at hv
      ext i; have hi := congrFun hv i; dsimp only [rhs, Pi.add_apply, Pi.sub_apply] at hi ⊢
      linarith
    · apply WithLp.ofLp_injective; rw [WithLp.ofLp_add, WithLp.ofLp_toLp]
      ext i; have hi := congrFun h i; dsimp only [rhs, Pi.add_apply, Pi.sub_apply] at hi ⊢
      linarith
  rw [hEq, eksImplicitUpdate_apply, eksRegularizer_def]
  change A *ᵥ uNext.ofLp = rhs ↔ uNext = WithLp.toLp 2 (A⁻¹ *ᵥ rhs)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply WithLp.ofLp_injective
    rw [WithLp.ofLp_toLp, ← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet,
      Matrix.one_mulVec]
  · have h' : uNext.ofLp = A⁻¹ *ᵥ rhs := by
      simpa only [WithLp.ofLp_toLp] using congrArg WithLp.ofLp h
    rw [h', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec]

/-- On positive semidefinite `θ.1`, `eksImplicitEq` reduces to the unprojected implicit equation
of `\label{ex:intro:ipm:eks}` (`ms.tex:116`). -/
theorem eksImplicitEq_posSemidef_iff {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (Γ₀ : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin dg))
    {θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ}
    (hθ : (θ.1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef)
    (ξ uNext : EuclideanSpace ℝ (Fin d)) :
    eksImplicitEq τ Γ Γ₀ y n u g θ ξ uNext ↔
      uNext = u + WithLp.toLp 2 ((τ n • θ.2 * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp) -
        (τ n • (θ.1 : Matrix (Fin d) (Fin d) ℝ) * Γ₀⁻¹) *ᵥ uNext.ofLp +
        CFC.sqrt ((2 * τ n) • (θ.1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ.ofLp) := by
  rw [eksImplicitEq_def, Matrix.IsHermitian.posSemidefPart_eq_self_of_posSemidef hθ]

/-- Concrete 1D witness separating `eksUpdate` (`ms.tex:589`) from `eksImplicitUpdate`
(`ms.tex:116`). -/
theorem eksUpdate_ne_eksImplicitUpdate :
    let τ : ℕ → ℝ := fun _ ↦ 1
    let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Γ₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let u : EuclideanSpace ℝ (Fin 1) := 0
    let g : EuclideanSpace ℝ (Fin 1) := 0
    let θ : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) × Matrix (Fin 1) (Fin 1) ℝ := (1, 0)
    let ξ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    eksUpdate τ Γ Γ₀ y 0 u g θ ξ ≠ eksImplicitUpdate τ Γ Γ₀ y 0 u g θ ξ := by
  intro τ Γ Γ₀ y u g θ ξ h
  have hθ_psd : (θ.1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by simp [θ, Matrix.PosSemidef.one]
  rw [eksUpdate_eq_of_posSemidef _ _ _ _ _ _ _ hθ_psd,
    eksImplicitUpdate_eq_of_posSemidef _ _ _ _ _ _ _ hθ_psd] at h
  have hinv : (1 + (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)⁻¹ =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    Matrix.inv_eq_right_inv (by ext a b; fin_cases a; fin_cases b; simp; norm_num)
  have hsqrt : CFC.sqrt ((2 * (1 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      Real.sqrt 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [mul_one]; exact Matrix.cfcSqrt_smul_one (by norm_num)
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
  dsimp only [τ, Γ, Γ₀, y, u, g, ξ] at h0
  rw [show (θ.1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 from rfl, show θ.2 = 0 from rfl, hinv, hsqrt] at h0
  simp only [smul_zero, Matrix.zero_mul, Matrix.zero_mulVec, add_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at h0
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

end EksDefinitions

/-! ### 3. Matrix Square-Root Scaling, Regularizer Closure, and Lemma 11 -/

section EksRegularity

/-- Positive homogeneity of the matrix square root: for `c ≥ 0` and positive semidefinite `A`,
`CFC.sqrt (c • A) = √c • CFC.sqrt A`. -/
theorem cfcSqrt_smul_of_nonneg {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) :
    CFC.sqrt (c • A) = Real.sqrt c • CFC.sqrt A := by
  classical
  exact CFC.sqrt_unique (by rw [smul_mul_smul_comm, Real.mul_self_sqrt hc,
    CFC.sqrt_mul_sqrt_self A hA.nonneg])
    ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).smul (Real.sqrt_nonneg c)).nonneg

private lemma eksRegularizer_bounds {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef) :
    let κ : ℝ := ‖CFC.sqrt Γ₀‖ * ‖(CFC.sqrt Γ₀)⁻¹‖
    (∀ θ₁ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ), ‖eksRegularizer τ Γ₀ θ₁‖ ≤ κ) ∧
    (∀ θ₁ θ₂ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ),
      ‖eksRegularizer τ Γ₀ θ₁ - eksRegularizer τ Γ₀ θ₂‖ ≤
        κ ^ 2 * τ * ‖Γ₀⁻¹‖ * Real.sqrt (d : ℝ) * ‖θ₁ - θ₂‖) := by
  intro κ
  refine ⟨fun θ₁ ↦ ?_, fun θ₁ θ₂ ↦ ?_⟩
  · rw [eksRegularizer_def]
    exact l2_opNorm_inv_one_add_smul_mul_inv_le hΓ₀
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₁.2).posSemidef_posSemidefPart hτ
  · have hpart := l2_opNorm_posSemidefPart_sub_le_sqrt_card
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₁.2)
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₂.2)
    rw [Fintype.card_fin, norm_sa_coe_sub] at hpart
    rw [eksRegularizer_def, eksRegularizer_def]
    exact ((l2_opNorm_inv_one_add_smul_mul_inv_sub_le hΓ₀
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₁.2).posSemidef_posSemidefPart
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₂.2).posSemidef_posSemidefPart hτ).trans
      (mul_le_mul_of_nonneg_left hpart (by positivity))).trans_eq (by ring)

/-- Continuity of `eksRegularizer τ Γ₀` on `selfAdjoint (Matrix (Fin d) (Fin d) ℝ)` when `0 ≤ τ`
and `Γ₀` is positive definite. -/
theorem continuous_eksRegularizer {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef) :
    Continuous (eksRegularizer τ Γ₀) := by
  obtain ⟨_, hsub⟩ := eksRegularizer_bounds hτ hΓ₀
  let L : ℝ := (‖CFC.sqrt Γ₀‖ * ‖(CFC.sqrt Γ₀)⁻¹‖) ^ 2 * τ * ‖Γ₀⁻¹‖ * Real.sqrt (d : ℝ)
  have hL : 0 ≤ L := by positivity
  rw [Metric.continuous_iff]
  refine fun θ₁ ε hε ↦ ⟨ε / (L + 1), by positivity, fun θ₂ hdist ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev (eksRegularizer τ Γ₀ θ₂)]
  rw [dist_eq_norm, norm_sub_rev θ₂ θ₁] at hdist
  calc ‖eksRegularizer τ Γ₀ θ₁ - eksRegularizer τ Γ₀ θ₂‖
      ≤ L * ‖θ₁ - θ₂‖ := hsub θ₁ θ₂
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hdist.le hL
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < L + 1)]; nlinarith

/-- Measurability transfer for `eksRegularizer τ Γ₀` when `0 ≤ τ` and `Γ₀` is positive definite. -/
theorem aestronglyMeasurable_eksRegularizer {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {Γ₀ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ₀ : Γ₀.PosDef) {θ₁ : Ω' → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)}
    (hθ₁ : AEStronglyMeasurable θ₁ P') :
    AEStronglyMeasurable (fun ω' ↦ eksRegularizer τ Γ₀ (θ₁ ω')) P' :=
  (continuous_eksRegularizer hτ hΓ₀).comp_aestronglyMeasurable hθ₁

/-- $L^{\ge 2}$ closure of `eksRegularizer τ Γ₀` over finite measure spaces when `0 ≤ τ` and
`Γ₀` is positive definite. -/
theorem memLpGeTwo_eksRegularizer {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsFiniteMeasure P'] {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {Γ₀ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ₀ : Γ₀.PosDef) {θ₁ : Ω' → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)}
    (hθ₁ : MemLpGeTwo P' θ₁) :
    MemLpGeTwo P' (fun ω' ↦ eksRegularizer τ Γ₀ (θ₁ ω')) := by
  let κ : ℝ := ‖CFC.sqrt Γ₀‖ * ‖(CFC.sqrt Γ₀)⁻¹‖
  refine (MemLpGeTwo.const κ).of_norm_le
    (aestronglyMeasurable_eksRegularizer hτ hΓ₀ hθ₁.aestronglyMeasurable) fun ω' ↦ ?_
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ κ)]
  exact (eksRegularizer_bounds hτ hΓ₀).1 (θ₁ ω')

/-- Uniform lower Loewner predicate `(θ.1 : Matrix (Fin d) (Fin d) ℝ) ⪰ μ • 1` on EKS
parameters for Assumption 2 (`IsUpdateLipschitzOn`). -/
def eksPosDefPred {d dg : ℕ} (μ : ℝ) (_n : ℕ)
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ) : Prop :=
  ((θ.1 : Matrix (Fin d) (Fin d) ℝ) - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef

/-- Definitional expansion of `eksPosDefPred`. -/
theorem eksPosDefPred_def {d dg : ℕ} (μ : ℝ) (n : ℕ)
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ) :
    eksPosDefPred μ n θ =
      ((θ.1 : Matrix (Fin d) (Fin d) ℝ) - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  unfold eksPosDefPred; rfl

/-- Equivalence characterization of `eksPosDefPred`. -/
@[simp, grind =]
theorem eksPosDefPred_iff {d dg : ℕ} {μ : ℝ} {n : ℕ}
    {θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ} :
    eksPosDefPred μ n θ ↔
      ((θ.1 : Matrix (Fin d) (Fin d) ℝ) - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  unfold eksPosDefPred; rfl

private lemma memLpGeTwo_posSemidefPart_selfAdjoint {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {d : ℕ} {θ₁ : Ω' → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)}
    (hθ₁ : MemLpGeTwo P' θ₁) :
    MemLpGeTwo P' (fun ω' ↦ (Matrix.isHermitian_iff_isSelfAdjoint.mpr (θ₁ ω').2).posSemidefPart) :=
  hθ₁.of_norm_le (continuous_posSemidefPart_selfAdjoint.comp_aestronglyMeasurable
    hθ₁.aestronglyMeasurable) fun ω' ↦ by
      simpa only [AddSubgroup.coe_norm] using
        l2_opNorm_posSemidefPart_le (Matrix.isHermitian_iff_isSelfAdjoint.mpr (θ₁ ω').2)

private lemma memLpGeTwo_eksSqrt {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsFiniteMeasure P'] {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {θ₁ : Ω' → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)} (hθ₁ : MemLpGeTwo P' θ₁) :
    MemLpGeTwo P' (fun ω' ↦
      CFC.sqrt ((2 * τ) • (Matrix.isHermitian_iff_isSelfAdjoint.mpr (θ₁ ω').2).posSemidefPart)) :=
  memLpGeTwo_cfcSqrt_posSemidef
    ((memLpGeTwo_posSemidefPart_selfAdjoint hθ₁).smul (2 * τ)) fun ω' ↦
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr
        (θ₁ ω').2).posSemidef_posSemidefPart.smul (by linarith)

private lemma rvLpNorm_eksSqrt_sub_le {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {d dg : ℕ} {τ μ p r : ℝ} (hτ : 0 ≤ τ) (hμ : 0 < μ) (hp : 2 ≤ p)
    (h2pr : 2 * p ≤ r)
    {θ₁ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ}
    (hθ₁ : ((θ₁.1 : Matrix (Fin d) (Fin d) ℝ) - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    {θ₂ : Ω' → selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ}
    (hθ₂ : MemLpGeTwo P' θ₂) :
    rvLpNorm P' (2 * p) (fun ω' ↦
      CFC.sqrt ((2 * τ) • (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₁.1.2).posSemidefPart) -
      CFC.sqrt ((2 * τ) • (Matrix.isHermitian_iff_isSelfAdjoint.mpr (θ₂ ω').1.2).posSemidefPart)) ≤
      2 * Real.sqrt (2 * τ) * Real.sqrt (2 / μ) * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') := by
  have h2p : 2 ≤ 2 * p := by linarith
  have h2p0 : 0 < 2 * p := by linarith
  have h2τ : 0 ≤ 2 * τ := by linarith
  have hP₁_psd := posSemidef_of_sub_smul_one hμ.le hθ₁
  let P₂ : Ω' → Matrix (Fin d) (Fin d) ℝ := fun ω' ↦
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (θ₂ ω').1.2).posSemidefPart
  have hP₂_mem : MemLpGeTwo P' P₂ := memLpGeTwo_posSemidefPart_selfAdjoint hθ₂.fst
  have hP₂_psd : ∀ ω', (P₂ ω').PosSemidef := fun ω' ↦
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (θ₂ ω').1.2).posSemidef_posSemidefPart
  have hsmul : (fun ω' ↦
      CFC.sqrt ((2 * τ) • (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₁.1.2).posSemidefPart) -
      CFC.sqrt ((2 * τ) • P₂ ω')) =
      fun ω' ↦ Real.sqrt (2 * τ) • (CFC.sqrt (θ₁.1 : Matrix (Fin d) (Fin d) ℝ) -
        CFC.sqrt (P₂ ω')) := by
    ext ω' i j
    rw [Matrix.IsHermitian.posSemidefPart_eq_self_of_posSemidef hP₁_psd,
      cfcSqrt_smul_of_nonneg h2τ hP₁_psd, cfcSqrt_smul_of_nonneg h2τ (hP₂_psd ω'), ← smul_sub]
  rw [hsmul, rvLpNorm_smul h2p0, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsqrt_lp := rvLpNorm_cfcSqrt_sub_le_sqrt_two_div hμ h2p
    (MemLpGeTwo.const (θ₁.1 : Matrix (Fin d) (Fin d) ℝ)) hP₂_mem (fun _ ↦ hθ₁) hP₂_psd
  have hθ_mem : MemLpGeTwo P' (fun ω' ↦ θ₁ - θ₂ ω') := (MemLpGeTwo.const θ₁).sub hθ₂
  have hpart_lp : rvLpNorm P' (2 * p) (fun ω' ↦ (θ₁.1 : Matrix (Fin d) (Fin d) ℝ) - P₂ ω') ≤
      2 * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') :=
    (rvLpNorm_le_const_mul' h2p0 zero_le_two ((MemLpGeTwo.const _).sub hP₂_mem).aestronglyMeasurable
      (hθ_mem.memLp (2 * p) h2p) fun ω' ↦ by
        have h2 := l2_opNorm_posSemidefPart_sub_le_two_mul_of_posSemidef
          (Matrix.isHermitian_iff_isSelfAdjoint.mpr (θ₂ ω').1.2) hP₁_psd
        rw [norm_sub_rev (P₂ ω') _, norm_sa_coe_sub, norm_sub_rev (θ₂ ω').1 θ₁.1] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)).trans
      (mul_le_mul_of_nonneg_left (rvLpNorm_le_of_le h2p0 h2pr (hθ_mem.memLp r (h2p.trans h2pr)))
        zero_le_two)
  exact (mul_le_mul_of_nonneg_left (hsqrt_lp.trans (mul_le_mul_of_nonneg_left hpart_lp
    (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)).trans_eq (by ring)

private lemma eksRegularizer_diff_pt {d dg : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef)
    {θ₁ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ}
    (hθ₁_psd : (θ₁.1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef)
    (θ₂ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ) :
    ‖eksRegularizer τ Γ₀ θ₁.1 - eksRegularizer τ Γ₀ θ₂.1‖ ≤
      2 * (‖CFC.sqrt Γ₀‖ * ‖(CFC.sqrt Γ₀)⁻¹‖) ^ 2 * τ * ‖Γ₀⁻¹‖ * ‖θ₁ - θ₂‖ := by
  have hP₁_eq := Matrix.IsHermitian.posSemidefPart_eq_self_of_posSemidef hθ₁_psd
  have hP₂ := (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₂.1.2).posSemidef_posSemidefPart
  have hpart := l2_opNorm_posSemidefPart_sub_le_two_mul_of_posSemidef
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₂.1.2) hθ₁_psd
  rw [norm_sub_rev _ (θ₁.1 : Matrix (Fin d) (Fin d) ℝ), norm_sa_coe_sub,
    norm_sub_rev θ₂.1 θ₁.1] at hpart
  rw [eksRegularizer_def, eksRegularizer_def, hP₁_eq]
  have hbd : ‖(θ₁.1 : Matrix (Fin d) (Fin d) ℝ) -
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₂.1.2).posSemidefPart‖ ≤ 2 * ‖θ₁ - θ₂‖ :=
    hpart.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
  exact ((l2_opNorm_inv_one_add_smul_mul_inv_sub_le hΓ₀ hθ₁_psd hP₂ hτ).trans
    (mul_le_mul_of_nonneg_left hbd (by positivity))).trans_eq (by ring)

private def eksParamUpdate (impl : Bool) {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (Γ₀ : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin dg))
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (eksRegularizer (τ n) Γ₀ θ.1 *ᵥ
    (u.ofLp + (τ n • θ.2 * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp)) +
    (if impl then eksRegularizer (τ n) Γ₀ θ.1 else 1) *ᵥ
      (CFC.sqrt ((2 * τ n) •
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart) *ᵥ ξ.ofLp))

private lemma eksParamUpdate_false {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (Γ₀ : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin dg)) :
    eksParamUpdate false τ Γ Γ₀ y = eksUpdate τ Γ Γ₀ y := by
  ext n u g θ ξ i; simp [eksParamUpdate, eksUpdate_apply]

private lemma eksParamUpdate_true {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (Γ₀ : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin dg)) :
    eksParamUpdate true τ Γ Γ₀ y = eksImplicitUpdate τ Γ Γ₀ y := by
  ext n u g θ ξ i; simp [eksParamUpdate, eksImplicitUpdate_apply, Matrix.mulVec_add]

private lemma memLpGeTwo_eksParamUpdate (impl : Bool) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {d dg : ℕ} {τ : ℕ → ℝ}
    (Γ : Matrix (Fin dg) (Fin dg) ℝ) {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef)
    (y : EuclideanSpace ℝ (Fin dg)) {n : ℕ} (hτn : 0 ≤ τ n)
    {u : Ω' → EuclideanSpace ℝ (Fin d)} (hu : MemLpGeTwo P' u)
    {g : Ω' → EuclideanSpace ℝ (Fin dg)} (hg : MemLpGeTwo P' g)
    {θ : Ω' → selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ}
    (hθ : MemLpGeTwo P' θ) {ξ : Ω' → EuclideanSpace ℝ (Fin d)}
    (hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ (Fin d))) P') :
    MemLpGeTwo P' (fun ω' ↦ eksParamUpdate impl τ Γ Γ₀ y n (u ω') (g ω') (θ ω') (ξ ω')) := by
  have hR := memLpGeTwo_eksRegularizer hτn hΓ₀ hθ.fst
  have hT : MemLpGeTwo P' (fun ω' ↦ if impl then eksRegularizer (τ n) Γ₀ (θ ω').1 else 1) := by
    cases impl <;> [exact MemLpGeTwo.const 1; exact hR]
  have hK : MemLpGeTwo P' (fun ω' ↦ τ n • (θ ω').2 * Γ⁻¹) :=
    (hθ.snd.smul (τ n)).matrixMul (MemLpGeTwo.const Γ⁻¹)
  have heq : (fun ω' ↦ eksParamUpdate impl τ Γ Γ₀ y n (u ω') (g ω') (θ ω') (ξ ω')) =
      fun ω' ↦ WithLp.toLp 2 (eksRegularizer (τ n) Γ₀ (θ ω').1 *ᵥ
        (u ω' + WithLp.toLp 2 ((τ n • (θ ω').2 * Γ⁻¹) *ᵥ (y - g ω').ofLp)).ofLp) +
        WithLp.toLp 2 ((if impl then eksRegularizer (τ n) Γ₀ (θ ω').1 else 1) *ᵥ
          (WithLp.toLp 2 (CFC.sqrt ((2 * τ n) • (Matrix.isHermitian_iff_isSelfAdjoint.mpr
            (θ ω').1.2).posSemidefPart) *ᵥ (ξ ω').ofLp)).ofLp) := by
    ext ω' i; simp [eksParamUpdate, WithLp.ofLp_add, WithLp.ofLp_sub]
  rw [heq]
  exact (hR.matrixMulVec (hu.add (hK.matrixMulVec ((MemLpGeTwo.const y).sub hg)))).add
    (hT.matrixMulVec ((memLpGeTwo_eksSqrt hτn hθ.fst).matrixMulVec
      (memLpGeTwo_of_hasLaw_stdGaussian hξ)))

private lemma eks_step_diff_algebra {d dg : ℕ}
    (R₁ R₂ T₁ T₂ S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (K₁ K₂ : Matrix (Fin d) (Fin dg) ℝ)
    (y g₁ g₂ : EuclideanSpace ℝ (Fin dg)) (u₁ u₂ ξ : EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 (R₁ *ᵥ (u₁.ofLp + K₁ *ᵥ (y.ofLp - g₁.ofLp)) + T₁ *ᵥ (S₁ *ᵥ ξ.ofLp)) -
    WithLp.toLp 2 (R₂ *ᵥ (u₂.ofLp + K₂ *ᵥ (y.ofLp - g₂.ofLp)) + T₂ *ᵥ (S₂ *ᵥ ξ.ofLp)) =
    WithLp.toLp 2 (R₂ *ᵥ ((u₁ - u₂) - WithLp.toLp 2 (K₁ *ᵥ (g₁ - g₂).ofLp) +
        WithLp.toLp 2 ((K₁ - K₂) *ᵥ (y - g₂).ofLp)).ofLp) +
    WithLp.toLp 2 ((R₁ - R₂) *ᵥ (u₁ + WithLp.toLp 2 (K₁ *ᵥ (y - g₁).ofLp)).ofLp) +
    (WithLp.toLp 2 (T₂ *ᵥ (WithLp.toLp 2 ((S₁ - S₂) *ᵥ ξ.ofLp)).ofLp) +
    WithLp.toLp 2 ((T₁ - T₂) *ᵥ (WithLp.toLp 2 (S₁ *ᵥ ξ.ofLp)).ofLp)) := by
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
    Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply]
  ring

private lemma isUpdateLipschitzOn_eksParam (impl : Bool) {Ω : Type u} [MeasurableSpace Ω]
    {d dg : ℕ} {P : Measure Ω}
    {IsAdmissible : (EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    (hAdm : IsLocallyBoundedFamily P IsAdmissible)
    {τ : ℕ → ℝ} {N : ℕ} (hτ : ∀ n < N, 0 ≤ τ n) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg))
    {μ : ℝ} (hμ : 0 < μ) :
    IsUpdateLipschitzOn P IsAdmissible (eksPosDefPred μ) (eksParamUpdate impl τ Γ Γ₀ y) N := by
  rw [isUpdateLipschitzOn_iff]
  refine ⟨fun {n} hn _ _ P' _ _ _ _ _ u hu hg θ hθ ξ hξ ↦
    memLpGeTwo_eksParamUpdate impl Γ hΓ₀ y (hτ n hn) hu hg hθ hξ, ?_⟩
  intro u₀ hu₀ θ₀ hθ₀ p hp
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have h2p : 2 ≤ 2 * p := by linarith
  have h2p0 : 0 < 2 * p := by linarith
  obtain ⟨rad, hrad, Cg, _, r, hr, hpr, h2pr, hloc⟩ := exists_locallyBounded_ball_max' hAdm hu₀ hp
  let κ : ℝ := ‖CFC.sqrt Γ₀‖ * ‖(CFC.sqrt Γ₀)⁻¹‖
  let κT : ℝ := max κ 1
  let Mτ : ℝ := ∑ k ∈ Finset.range N, τ k
  let Msqrtτ : ℝ := ∑ k ∈ Finset.range N, Real.sqrt (2 * τ k)
  let Mθ : ℝ := rvLpNorm P 2 θ₀ + rad
  let Mu : ℝ := rvLpNorm P (2 * p) u₀ + rad
  let MK : ℝ := Mτ * Mθ * ‖Γ⁻¹‖
  let MdK : ℝ := Mτ * ‖Γ⁻¹‖
  let MdR : ℝ := 2 * κ ^ 2 * Mτ * ‖Γ₀⁻¹‖
  let MS₁ : ℝ := Msqrtτ * (1 + Mθ)
  let Mξ : ℝ := rvLpNorm (stdGaussian (EuclideanSpace ℝ (Fin d))) (2 * p) id
  let Mrhs₁ : ℝ := Mu + MK * (‖y‖ + Cg)
  let Cθ_lip : ℝ := κ * MdK * (‖y‖ + Cg) + MdR * Mrhs₁ +
    κT * (2 * Msqrtτ * Real.sqrt (2 / μ) * Mξ) + MdR * (MS₁ * Mξ)
  let cψ : ℝ := 1 + κ + κ * MK + Cθ_lip
  have hMτ : 0 ≤ Mτ := Finset.sum_nonneg fun k hk ↦ hτ k (Finset.mem_range.mp hk)
  have hMsqrtτ : 0 ≤ Msqrtτ := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hMθ : 0 ≤ Mθ := add_nonneg (rvLpNorm_nonneg P 2 θ₀) hrad.le
  have hMu : 0 ≤ Mu := add_nonneg (rvLpNorm_nonneg P (2 * p) u₀) hrad.le
  have hMξ : 0 ≤ Mξ := rvLpNorm_nonneg _ _ _
  have hMK : 0 ≤ MK := by dsimp only [MK]; positivity
  have hCθ_lip : 0 ≤ Cθ_lip := by dsimp only [Cθ_lip, Mrhs₁, MdK, MdR, MS₁, κT]; positivity
  have hcψ : 0 < cψ := by dsimp only [cψ]; positivity
  refine ⟨rad, hrad, cψ, hcψ, r, hr, ?_⟩
  intro Ω' _ P' _ π hπ n hn g₁ g₂ hg₁ hg₂ u₁ u₂ hu₁ hu₂ hg₁u₁ hg₂u₂ θ₁ θ₂ hSθ₁ hθ₂ ξ hξ
    hbu₁ _ hbθ₁ _
  have hτn : 0 ≤ τ n := hτ n hn
  have hτn_le : τ n ≤ Mτ :=
    Finset.single_le_sum (fun k hk ↦ hτ k (Finset.mem_range.mp hk)) (Finset.mem_range.mpr hn)
  have hsqrtτn_le : Real.sqrt (2 * τ n) ≤ Msqrtτ :=
    Finset.single_le_sum (f := fun k ↦ Real.sqrt (2 * τ k))
      (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_range.mpr hn)
  have hP₁_psd := posSemidef_of_sub_smul_one hμ.le hSθ₁
  have hg₁_bd := hloc Ω' P' π hπ hg₁ hu₁ hbu₁
  have hu₁_bd : rvLpNorm P' (2 * p) u₁ ≤ Mu := rvLpNorm_ball_add_const' hπ h2p h2pr hu₀ hu₁ hbu₁
  have hθ₁_bd : ‖θ₁‖ ≤ Mθ := norm_const_le_of_rvLpNorm_ball' hπ hr hθ₀ hbθ₁
  let R₁ := eksRegularizer (τ n) Γ₀ θ₁.1
  let R₂ : Ω' → Matrix (Fin d) (Fin d) ℝ := fun ω' ↦ eksRegularizer (τ n) Γ₀ (θ₂ ω').1
  let T₁ : Matrix (Fin d) (Fin d) ℝ := if impl then R₁ else 1
  let T₂ : Ω' → Matrix (Fin d) (Fin d) ℝ := fun ω' ↦ if impl then R₂ ω' else 1
  let K₁ := τ n • θ₁.2 * Γ⁻¹
  let K₂ : Ω' → Matrix (Fin d) (Fin dg) ℝ := fun ω' ↦ τ n • (θ₂ ω').2 * Γ⁻¹
  let S₁ := CFC.sqrt ((2 * τ n) • (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₁.1.2).posSemidefPart)
  let S₂ : Ω' → Matrix (Fin d) (Fin d) ℝ := fun ω' ↦
    CFC.sqrt ((2 * τ n) • (Matrix.isHermitian_iff_isSelfAdjoint.mpr (θ₂ ω').1.2).posSemidefPart)
  let rhs₁ : Ω' → EuclideanSpace ℝ (Fin d) :=
    fun ω' ↦ u₁ ω' + WithLp.toLp 2 (K₁ *ᵥ (y - evalModel g₁ π u₁ ω').ofLp)
  let res₂ : Ω' → EuclideanSpace ℝ (Fin dg) := fun ω' ↦ y - evalModel g₂ π u₂ ω'
  let Z : Ω' → EuclideanSpace ℝ (Fin d) := fun ω' ↦
    (u₁ ω' - u₂ ω') - WithLp.toLp 2 (K₁ *ᵥ (evalModel g₁ π u₁ ω' - evalModel g₂ π u₂ ω').ofLp) +
      WithLp.toLp 2 ((K₁ - K₂ ω') *ᵥ (res₂ ω').ofLp)
  let dSξ : Ω' → EuclideanSpace ℝ (Fin d) := fun ω' ↦ WithLp.toLp 2 ((S₁ - S₂ ω') *ᵥ (ξ ω').ofLp)
  let Sξ : Ω' → EuclideanSpace ℝ (Fin d) := fun ω' ↦ WithLp.toLp 2 (S₁ *ᵥ (ξ ω').ofLp)
  let t1 : Ω' → EuclideanSpace ℝ (Fin d) := fun ω' ↦ WithLp.toLp 2 (R₂ ω' *ᵥ (Z ω').ofLp)
  let t2 : Ω' → EuclideanSpace ℝ (Fin d) := fun ω' ↦ WithLp.toLp 2 ((R₁ - R₂ ω') *ᵥ (rhs₁ ω').ofLp)
  let t3 : Ω' → EuclideanSpace ℝ (Fin d) := fun ω' ↦ WithLp.toLp 2 (T₂ ω' *ᵥ (dSξ ω').ofLp)
  let t4 : Ω' → EuclideanSpace ℝ (Fin d) := fun ω' ↦ WithLp.toLp 2 ((T₁ - T₂ ω') *ᵥ (Sξ ω').ofLp)
  have hR₂_mem : MemLpGeTwo P' R₂ := memLpGeTwo_eksRegularizer hτn hΓ₀ hθ₂.fst
  have hT₂_mem : MemLpGeTwo P' T₂ := by cases impl <;> [exact MemLpGeTwo.const 1; exact hR₂_mem]
  have hK₂_mem : MemLpGeTwo P' K₂ := (hθ₂.snd.smul (τ n)).matrixMul (MemLpGeTwo.const Γ⁻¹)
  have hS₂_mem : MemLpGeTwo P' S₂ := memLpGeTwo_eksSqrt hτn hθ₂.fst
  have hrhs₁_mem : MemLpGeTwo P' rhs₁ :=
    hu₁.add ((MemLpGeTwo.const K₁).matrixMulVec ((MemLpGeTwo.const y).sub hg₁u₁))
  have hres₂_mem : MemLpGeTwo P' res₂ := (MemLpGeTwo.const y).sub hg₂u₂
  have hmZ₁ : MemLpGeTwo P' (u₁ - u₂) := hu₁.sub hu₂
  have hmZ₂ : MemLpGeTwo P' (fun ω' ↦
      WithLp.toLp 2 (K₁ *ᵥ (evalModel g₁ π u₁ ω' - evalModel g₂ π u₂ ω').ofLp)) :=
    (MemLpGeTwo.const K₁).matrixMulVec (hg₁u₁.sub hg₂u₂)
  have hmZ₃ : MemLpGeTwo P' (fun ω' ↦ WithLp.toLp 2 ((K₁ - K₂ ω') *ᵥ (res₂ ω').ofLp)) :=
    ((MemLpGeTwo.const K₁).sub hK₂_mem).matrixMulVec hres₂_mem
  have hZ_mem : MemLpGeTwo P' Z := (hmZ₁.sub hmZ₂).add hmZ₃
  have hSξ_mem : MemLpGeTwo P' Sξ :=
    (MemLpGeTwo.const S₁).matrixMulVec (memLpGeTwo_of_hasLaw_stdGaussian hξ)
  have hdSξ_mem : MemLpGeTwo P' dSξ :=
    ((MemLpGeTwo.const S₁).sub hS₂_mem).matrixMulVec (memLpGeTwo_of_hasLaw_stdGaussian hξ)
  have hm1 : MemLpGeTwo P' t1 := hR₂_mem.matrixMulVec hZ_mem
  have hm2 : MemLpGeTwo P' t2 := ((MemLpGeTwo.const R₁).sub hR₂_mem).matrixMulVec hrhs₁_mem
  have hm3 : MemLpGeTwo P' t3 := hT₂_mem.matrixMulVec hdSξ_mem
  have hm4 : MemLpGeTwo P' t4 := ((MemLpGeTwo.const T₁).sub hT₂_mem).matrixMulVec hSξ_mem
  have hR₂_bd : ∀ ω', ‖R₂ ω'‖ ≤ κ := fun ω' ↦ (eksRegularizer_bounds hτn hΓ₀).1 (θ₂ ω').1
  have hT₂_bd : ∀ ω', ‖T₂ ω'‖ ≤ κT := fun ω' ↦ by
    cases impl <;> [exact Matrix.l2_opNorm_one_le.trans (le_max_right κ 1);
      exact (hR₂_bd ω').trans (le_max_left κ 1)]
  have hK₁_bd : ‖K₁‖ ≤ MK := by
    have hθ₁_2_bd : ‖θ₁.2‖ ≤ Mθ := (le_max_right _ _).trans hθ₁_bd
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hτn]; dsimp only [MK]; gcongr
  have hS₁_bd : ‖S₁‖ ≤ MS₁ := by
    have hθ₁_1_bd : ‖(θ₁.1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ Mθ := by
      simpa only [AddSubgroup.coe_norm] using (le_max_left _ _).trans hθ₁_bd
    have h1 := l2_opNorm_cfcSqrt_sub_le_of_posSemidef hP₁_psd Matrix.PosSemidef.zero
    simp only [CFC.sqrt_zero, sub_zero] at h1
    have hsqrt_le : ‖CFC.sqrt (θ₁.1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 + Mθ := by
      nlinarith [Real.sq_sqrt (norm_nonneg (θ₁.1 : Matrix (Fin d) (Fin d) ℝ)),
        sq_nonneg (1 - Real.sqrt ‖(θ₁.1 : Matrix (Fin d) (Fin d) ℝ)‖)]
    dsimp only [S₁]
    rw [Matrix.IsHermitian.posSemidefPart_eq_self_of_posSemidef hP₁_psd,
      cfcSqrt_smul_of_nonneg (by linarith) hP₁_psd, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hsqrtτn_le hsqrt_le (norm_nonneg _) hMsqrtτ
  have hKdiff_pt : ∀ ω', ‖K₁ - K₂ ω'‖ ≤ MdK * ‖θ₁ - θ₂ ω'‖ := fun ω' ↦ by
    rw [show K₁ - K₂ ω' = (τ n • (θ₁.2 - (θ₂ ω').2)) * Γ⁻¹ from by
      simp only [K₁, K₂, smul_sub, Matrix.sub_mul]]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hτn]
    have h2 : ‖θ₁.2 - (θ₂ ω').2‖ ≤ ‖θ₁ - θ₂ ω'‖ := le_max_right _ _
    calc τ n * ‖θ₁.2 - (θ₂ ω').2‖ * ‖Γ⁻¹‖ ≤ Mτ * ‖θ₁ - θ₂ ω'‖ * ‖Γ⁻¹‖ := by gcongr
      _ = MdK * ‖θ₁ - θ₂ ω'‖ := by dsimp only [MdK]; ring
  have hRdiff_pt : ∀ ω', ‖R₁ - R₂ ω'‖ ≤ MdR * ‖θ₁ - θ₂ ω'‖ := fun ω' ↦
    (eksRegularizer_diff_pt hτn hΓ₀ hP₁_psd (θ₂ ω')).trans (by dsimp only [MdR]; gcongr)
  have hTdiff_pt : ∀ ω', ‖T₁ - T₂ ω'‖ ≤ MdR * ‖θ₁ - θ₂ ω'‖ := fun ω' ↦ by
    cases impl
    · simp only [T₁, T₂, Bool.false_eq_true, ↓reduceIte, sub_self, norm_zero]; positivity
    · exact hRdiff_pt ω'
  have hsplit : (fun ω' ↦
      eksParamUpdate impl τ Γ Γ₀ y n (u₁ ω') (evalModel g₁ π u₁ ω') θ₁ (ξ ω') -
      eksParamUpdate impl τ Γ Γ₀ y n (u₂ ω') (evalModel g₂ π u₂ ω') (θ₂ ω') (ξ ω')) =
      fun ω' ↦ t1 ω' + t2 ω' + (t3 ω' + t4 ω') := funext fun ω' ↦
    eks_step_diff_algebra R₁ (R₂ ω') T₁ (T₂ ω') S₁ (S₂ ω') K₁ (K₂ ω') y
      (evalModel g₁ π u₁ ω') (evalModel g₂ π u₂ ω') (u₁ ω') (u₂ ω') (ξ ω')
  have htri : rvLpNorm P' p (fun ω' ↦
      eksParamUpdate impl τ Γ Γ₀ y n (u₁ ω') (evalModel g₁ π u₁ ω') θ₁ (ξ ω') -
      eksParamUpdate impl τ Γ Γ₀ y n (u₂ ω') (evalModel g₂ π u₂ ω') (θ₂ ω') (ξ ω')) ≤
      rvLpNorm P' p t1 + rvLpNorm P' p t2 + (rvLpNorm P' p t3 + rvLpNorm P' p t4) := by
    rw [hsplit]
    exact (rvLpNorm_add_le hp1 ((hm1.add hm2).memLp p hp) ((hm3.add hm4).memLp p hp)).trans
      (add_le_add (rvLpNorm_add_le hp1 (hm1.memLp p hp) (hm2.memLp p hp))
        (rvLpNorm_add_le hp1 (hm3.memLp p hp) (hm4.memLp p hp)))
  have hy_sub_le : ∀ {g : Ω' → EuclideanSpace ℝ (Fin dg)}, MemLpGeTwo P' g →
      rvLpNorm P' (2 * p) g ≤ Cg → rvLpNorm P' (2 * p) (fun ω' ↦ y - g ω') ≤ ‖y‖ + Cg := by
    intro g hg hg_bd
    have hsub := rvLpNorm_sub_le (by linarith : 1 ≤ 2 * p)
      ((MemLpGeTwo.const y).memLp (2 * p) h2p) (hg.memLp (2 * p) h2p)
    rw [rvLpNorm_const (P := P') h2p0] at hsub; exact hsub.trans (add_le_add le_rfl hg_bd)
  have hres₂_bd : rvLpNorm P' (2 * p) res₂ ≤ ‖y‖ + Cg :=
    hy_sub_le hg₂u₂ (hloc Ω' P' π hπ hg₂ hu₂ ‹_›)
  have hZ_bd : rvLpNorm P' p Z ≤ rvLpNorm P' r (u₁ - u₂) +
      MK * rvLpNorm P' r (evalModel g₁ π u₁ - evalModel g₂ π u₂) +
      MdK * (‖y‖ + Cg) * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') :=
    ((rvLpNorm_add_le hp1 ((hmZ₁.sub hmZ₂).memLp p hp) (hmZ₃.memLp p hp)).trans
      (add_le_add (rvLpNorm_sub_le hp1 (hmZ₁.memLp p hp) (hmZ₂.memLp p hp)) le_rfl)).trans
      (add_le_add (add_le_add
        (rvLpNorm_le_of_le hp0 hpr (hmZ₁.memLp r (hp.trans hpr)))
        (rvLpNorm_constMat_mulVec_le_r' hp hpr (by positivity) hK₁_bd (hg₁u₁.sub hg₂u₂)))
        (rvLpNorm_gainDiff_mulVec_le' hp h2pr (by positivity) hK₂_mem hθ₂ hKdiff_pt hres₂_mem
          hres₂_bd))
  have h1_bd : rvLpNorm P' p t1 ≤ κ * rvLpNorm P' p Z :=
    rvLpNorm_le_const_mul' hp0 (by positivity) hm1.aestronglyMeasurable (hZ_mem.memLp p hp)
      fun ω' ↦ (Matrix.l2_opNorm_mulVec (R₂ ω') (Z ω')).trans
        (mul_le_mul_of_nonneg_right (hR₂_bd ω') (norm_nonneg _))
  have hrhs₁_bd : rvLpNorm P' (2 * p) rhs₁ ≤ Mrhs₁ := by
    have hK_g₁ : rvLpNorm P' (2 * p)
        (fun ω' ↦ WithLp.toLp 2 (K₁ *ᵥ (y - evalModel g₁ π u₁ ω').ofLp)) ≤ MK * (‖y‖ + Cg) :=
      (rvLpNorm_const_matrixMulVec_le' h2p0 K₁
        (((MemLpGeTwo.const y).sub hg₁u₁).memLp (2 * p) h2p)).trans
        (mul_le_mul hK₁_bd (hy_sub_le hg₁u₁ hg₁_bd) (rvLpNorm_nonneg _ _ _) (by positivity))
    exact (rvLpNorm_add_le (by linarith : 1 ≤ 2 * p) (hu₁.memLp (2 * p) h2p)
      (((MemLpGeTwo.const K₁).matrixMulVec ((MemLpGeTwo.const y).sub hg₁u₁)).memLp
        (2 * p) h2p)).trans (add_le_add hu₁_bd hK_g₁)
  have h2_bd := rvLpNorm_gainDiff_mulVec_le' hp h2pr (by positivity) hR₂_mem hθ₂ hRdiff_pt
    hrhs₁_mem hrhs₁_bd
  have hdSξ_bd : rvLpNorm P' p dSξ ≤
      2 * Msqrtτ * Real.sqrt (2 / μ) * Mξ * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') := by
    have hholder := rvLpNorm_matrixMulVec_le_two_mul hp0
      (((MemLpGeTwo.const S₁).sub hS₂_mem).memLp (2 * p) h2p)
      ((memLpGeTwo_of_hasLaw_stdGaussian hξ).memLp (2 * p) h2p)
    have hS_bd := (rvLpNorm_eksSqrt_sub_le hτn hμ hp h2pr hSθ₁ hθ₂).trans <| by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrtτn_le zero_le_two)
        (mul_nonneg (Real.sqrt_nonneg _) (rvLpNorm_nonneg _ _ _))
    rw [rvLpNorm_hasLaw_stdGaussian' hξ (2 * p)] at hholder
    exact hholder.trans ((mul_le_mul_of_nonneg_right hS_bd hMξ).trans_eq (by ring))
  have h3_bd : rvLpNorm P' p t3 ≤
      κT * (2 * Msqrtτ * Real.sqrt (2 / μ) * Mξ) * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') :=
    (rvLpNorm_le_const_mul' hp0 (by positivity : 0 ≤ κT) hm3.aestronglyMeasurable
      (hdSξ_mem.memLp p hp) fun ω' ↦ (Matrix.l2_opNorm_mulVec (T₂ ω') (dSξ ω')).trans
        (mul_le_mul_of_nonneg_right (hT₂_bd ω') (norm_nonneg _))).trans
      ((mul_le_mul_of_nonneg_left hdSξ_bd (by positivity)).trans_eq (by ring))
  have hSξ_bd : rvLpNorm P' (2 * p) Sξ ≤ MS₁ * Mξ := by
    have h1 := rvLpNorm_const_matrixMulVec_le' h2p0 S₁
      ((memLpGeTwo_of_hasLaw_stdGaussian hξ).memLp (2 * p) h2p)
    rw [rvLpNorm_hasLaw_stdGaussian' hξ (2 * p)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hS₁_bd hMξ)
  have h4_bd : rvLpNorm P' p t4 ≤ MdR * (MS₁ * Mξ) * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') :=
    rvLpNorm_gainDiff_mulVec_le' hp h2pr (by positivity) hT₂_mem hθ₂ hTdiff_pt hSξ_mem hSξ_bd
  have hκ : 0 ≤ κ := by positivity
  have hCu : κ ≤ cψ := by dsimp only [cψ]; linarith [mul_nonneg hκ hMK]
  have hCθ : Cθ_lip ≤ cψ := by dsimp only [cψ]; linarith [hκ, mul_nonneg hκ hMK]
  have hCg : κ * MK ≤ cψ := by dsimp only [cψ]; linarith [hκ, hCθ_lip]
  calc rvLpNorm P' p (fun ω' ↦
        eksParamUpdate impl τ Γ Γ₀ y n (u₁ ω') (evalModel g₁ π u₁ ω') θ₁ (ξ ω') -
        eksParamUpdate impl τ Γ Γ₀ y n (u₂ ω') (evalModel g₂ π u₂ ω') (θ₂ ω') (ξ ω'))
      ≤ κ * rvLpNorm P' r (u₁ - u₂) + Cθ_lip * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') +
          (κ * MK) * rvLpNorm P' r (evalModel g₁ π u₁ - evalModel g₂ π u₂) :=
        (htri.trans (add_le_add (add_le_add (h1_bd.trans (mul_le_mul_of_nonneg_left hZ_bd
          hκ)) h2_bd) (add_le_add h3_bd h4_bd))).trans_eq (by dsimp only [Cθ_lip]; ring)
    _ ≤ cψ * rvLpNorm P' r (u₁ - u₂) + cψ * rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') +
          cψ * rvLpNorm P' r (evalModel g₁ π u₁ - evalModel g₂ π u₂) := by
        gcongr <;> exact rvLpNorm_nonneg _ _ _
    _ = cψ * (rvLpNorm P' r (u₁ - u₂) + rvLpNorm P' r (fun ω' ↦ θ₁ - θ₂ ω') +
          rvLpNorm P' r (evalModel g₁ π u₁ - evalModel g₂ π u₂)) := by ring

/-- **Lemma 11 (stabilized explicit EKS)**: for any locally
$L^p$-bounded family `IsAdmissible`, non-negative time steps `0 ≤ τ n` (`n < N`), positive
definite `Γ₀`, and any `μ > 0`, `eksUpdate τ Γ Γ₀ y` satisfies Assumption 2
(`IsUpdateLipschitzOn`) on `eksPosDefPred μ`. -/
theorem isUpdateLipschitzOn_eksUpdate {Ω : Type u} [MeasurableSpace Ω] {d dg : ℕ}
    {P : Measure Ω}
    {IsAdmissible : (EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    (hAdm : IsLocallyBoundedFamily P IsAdmissible)
    {τ : ℕ → ℝ} {N : ℕ} (hτ : ∀ n < N, 0 ≤ τ n) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg))
    {μ : ℝ} (hμ : 0 < μ) :
    IsUpdateLipschitzOn P IsAdmissible (eksPosDefPred μ) (eksUpdate τ Γ Γ₀ y) N := by
  simpa only [eksParamUpdate_false] using
    isUpdateLipschitzOn_eksParam false hAdm hτ Γ hΓ₀ y hμ

/-- **Lemma 11 (exact implicit EKS)**: for any locally
$L^p$-bounded family `IsAdmissible`, non-negative time steps `0 ≤ τ n` (`n < N`), positive
definite `Γ₀`, and any `μ > 0`, `eksImplicitUpdate τ Γ Γ₀ y` satisfies Assumption 2
(`IsUpdateLipschitzOn`) on `eksPosDefPred μ`. -/
theorem isUpdateLipschitzOn_eksImplicitUpdate {Ω : Type u} [MeasurableSpace Ω] {d dg : ℕ}
    {P : Measure Ω}
    {IsAdmissible : (EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    (hAdm : IsLocallyBoundedFamily P IsAdmissible)
    {τ : ℕ → ℝ} {N : ℕ} (hτ : ∀ n < N, 0 ≤ τ n) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg))
    {μ : ℝ} (hμ : 0 < μ) :
    IsUpdateLipschitzOn P IsAdmissible (eksPosDefPred μ) (eksImplicitUpdate τ Γ Γ₀ y) N := by
  simpa only [eksParamUpdate_true] using
    isUpdateLipschitzOn_eksParam true hAdm hτ Γ hΓ₀ y hμ

end EksRegularity

/-! ### 4. Kernel Propagation and Uniform Trajectory Coercivity -/

section KernelPropagation

private lemma memLpGeTwo_outer' {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {m n : ℕ}
    {u : Ω' → EuclideanSpace ℝ (Fin m)} {v : Ω' → EuclideanSpace ℝ (Fin n)}
    (hu : MemLpGeTwo P' u) (hv : MemLpGeTwo P' v) :
    MemLpGeTwo P' (fun ω ↦ Matrix.of fun a b ↦ u ω a * v ω b) := by
  let B : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ LinearMap.toContinuousLinearMap
          { toFun := fun y ↦ Matrix.of fun a b ↦ x a * y b
            map_add' := fun _ _ ↦ by ext a b; simp [mul_add]
            map_smul' := fun _ _ ↦ by ext a b; simp [mul_left_comm] }
        map_add' := fun _ _ ↦ by ext y a b; simp [add_mul]
        map_smul' := fun _ _ ↦ by ext y a b; simp [mul_assoc] }
  exact hu.bilin B hv

private def quadFormCLM {d : ℕ} (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ x ⬝ᵥ (M *ᵥ x)
      map_add' := fun _ _ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }

private lemma quadFormCLM_outer {d : ℕ} (x : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    quadFormCLM x (Matrix.of fun a b ↦ v a * v b) = (x ⬝ᵥ v.ofLp) ^ 2 := by
  change x ⬝ᵥ ((Matrix.of fun a b ↦ v a * v b) *ᵥ x) = (x ⬝ᵥ v.ofLp) ^ 2
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq]
  rw [Finset.sum_mul_sum]; simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  change x a * (v.ofLp a * v.ofLp b * x b) = x a * v.ofLp a * (x b * v.ofLp b); ring

private lemma quadForm_crossCovMatrix_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : MemLpGeTwo P u)
    (x : Fin d → ℝ) :
    x ⬝ᵥ (crossCovMatrix P u u *ᵥ x) = ∫ ω, (x ⬝ᵥ (u ω - meanVec P u).ofLp) ^ 2 ∂P := by
  let δu : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ u ω - meanVec P u
  have hδu : MemLpGeTwo P δu := hu.sub (MemLpGeTwo.const _)
  have hu2 : MemLp u 2 P := by simpa only [ENNReal.ofReal_ofNat] using hu.memLp 2 le_rfl
  rw [crossCovMatrix_eq_integral_outer hu2 hu2]
  change quadFormCLM x (∫ ω, Matrix.of fun a b ↦ δu ω a * δu ω b ∂P) = _
  rw [← (quadFormCLM x).integral_comp_comm (memLpGeTwo_outer' hδu hδu).integrable]
  exact integral_congr_ae (.of_forall fun ω ↦ quadFormCLM_outer x (δu ω))

private lemma cfcSqrt_mulVec_eq_zero_of_dotProduct_mulVec_eq_zero {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) {x : Fin d → ℝ}
    (hx : x ⬝ᵥ (M *ᵥ x) = 0) : CFC.sqrt M *ᵥ x = 0 := by
  let S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt M
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hnorm_sq : ‖WithLp.toLp 2 (S *ᵥ x)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      WithLp.ofLp_toLp, star_trivial]
    calc (S *ᵥ x) ⬝ᵥ (S *ᵥ x)
        = ((S *ᵥ x) ᵥ* S) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
      _ = (S *ᵥ (S *ᵥ x)) ⬝ᵥ x := by
          rw [← Matrix.mulVec_transpose, Matrix.isHermitian_iff_isSymm.mp hS_psd.isHermitian]
      _ = x ⬝ᵥ (M *ᵥ x) := by
          rw [Matrix.mulVec_mulVec, CFC.sqrt_mul_sqrt_self M hM.nonneg, dotProduct_comm]
      _ = 0 := hx
  exact congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))

private lemma crossCovMatrix_vecMul_eq_zero_of_dotProduct_mulVec_eq_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d dg : ℕ}
    {u₀ : Ω → EuclideanSpace ℝ (Fin d)} (hu₀ : MemLpGeTwo P u₀)
    {g₀ : Ω → EuclideanSpace ℝ (Fin dg)} (hg₀ : MemLpGeTwo P g₀) {x : Fin d → ℝ}
    (hx : x ⬝ᵥ (crossCovMatrix P u₀ u₀ *ᵥ x) = 0) :
    x ᵥ* crossCovMatrix P u₀ g₀ = 0 := by
  let δu : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ u₀ ω - meanVec P u₀
  let δg : Ω → EuclideanSpace ℝ (Fin dg) := fun ω ↦ g₀ ω - meanVec P g₀
  let ψ : Matrix (Fin d) (Fin dg) ℝ →L[ℝ] (Fin dg → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ x ᵥ* M
        map_add' := fun _ _ ↦ by
          ext j; simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          ext j; simp [Matrix.vecMul, dotProduct, mul_left_comm, Finset.mul_sum] }
  have hδu : MemLpGeTwo P δu := hu₀.sub (MemLpGeTwo.const _)
  have hδg : MemLpGeTwo P δg := hg₀.sub (MemLpGeTwo.const _)
  have hsq_int : Integrable (fun ω ↦ (x ⬝ᵥ (δu ω).ofLp) ^ 2) P := by
    rw [show (fun ω ↦ (x ⬝ᵥ (δu ω).ofLp) ^ 2) =
        fun ω ↦ quadFormCLM x (Matrix.of fun a b ↦ δu ω a * δu ω b) from
      funext fun ω ↦ (quadFormCLM_outer x (δu ω)).symm]
    exact (quadFormCLM x).integrable_comp (memLpGeTwo_outer' hδu hδu).integrable
  have hae : ∀ᵐ ω ∂P, x ⬝ᵥ (δu ω).ofLp = 0 :=
    ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp
      ((quadForm_crossCovMatrix_eq hu₀ x).symm.trans hx)).mono fun _ hω ↦ sq_eq_zero_iff.mp hω
  have hu2 : MemLp u₀ 2 P := by simpa only [ENNReal.ofReal_ofNat] using hu₀.memLp 2 le_rfl
  have hg2 : MemLp g₀ 2 P := by simpa only [ENNReal.ofReal_ofNat] using hg₀.memLp 2 le_rfl
  rw [crossCovMatrix_eq_integral_outer hu2 hg2]
  change ψ (∫ ω, Matrix.of fun a b ↦ δu ω a * δg ω b ∂P) = 0
  rw [← ψ.integral_comp_comm (memLpGeTwo_outer' hδu hδg).integrable]
  refine integral_eq_zero_of_ae (hae.mono fun ω hω ↦ ?_)
  ext b; change (x ᵥ* Matrix.of fun a b' ↦ δu ω a * δg ω b') b = 0
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  have hmul : (∑ a : Fin d, x a * (δu ω a * δg ω b)) = (x ⬝ᵥ (δu ω).ofLp) * δg ω b := by
    rw [dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    change x a * ((δu ω).ofLp a * (δg ω).ofLp b) = x a * (δu ω).ofLp a * (δg ω).ofLp b; ring
  rw [hmul, hω, zero_mul]

private lemma vecMul_eksRegularizer_eq_of_mulVec_eq_zero {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef)
    {C₀ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)}
    (hC₀ : (C₀ : Matrix (Fin d) (Fin d) ℝ).PosSemidef)
    {x : Fin d → ℝ} (hx : (C₀ : Matrix (Fin d) (Fin d) ℝ) *ᵥ x = 0) :
    x ᵥ* eksRegularizer τ Γ₀ C₀ = x := by
  let A : Matrix (Fin d) (Fin d) ℝ := 1 + τ • (C₀ : Matrix (Fin d) (Fin d) ℝ) * Γ₀⁻¹
  have hAdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_one_add_smul_mul_inv_of_posSemidef hΓ₀ hC₀ hτ)
  have hATx : Aᵀ *ᵥ x = x := by
    dsimp only [A]
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.isHermitian_iff_isSymm.mp hC₀.isHermitian, Matrix.add_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hx, smul_zero, Matrix.mulVec_zero, add_zero]
  rw [eksRegularizer_eq_of_posSemidef τ Γ₀ hC₀]
  change x ᵥ* A⁻¹ = x
  rw [← Matrix.mulVec_transpose]
  calc A⁻¹ᵀ *ᵥ x = A⁻¹ᵀ *ᵥ (Aᵀ *ᵥ x) := by rw [hATx]
    _ = (A⁻¹ᵀ * Aᵀ) *ᵥ x := by rw [Matrix.mulVec_mulVec]
    _ = x := by rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv A hAdet, Matrix.transpose_one,
        Matrix.one_mulVec]

private lemma crossCovMatrix_posDef_of_dot_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {u₀ u₁ : Ω → EuclideanSpace ℝ (Fin d)}
    (hu₀ : MemLpGeTwo P u₀) (hu₁ : MemLpGeTwo P u₁)
    (hdot : ∀ x : Fin d → ℝ, x ⬝ᵥ (crossCovMatrix P u₀ u₀ *ᵥ x) = 0 →
      ∀ ω, x ⬝ᵥ (u₁ ω).ofLp = x ⬝ᵥ (u₀ ω).ofLp)
    (hpos : (crossCovMatrix P u₁ u₁).PosDef) : (crossCovMatrix P u₀ u₀).PosDef := by
  have hC₀_psd : (crossCovMatrix P u₀ u₀).PosSemidef := posSemidef_crossCovMatrix_self P hu₀
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hC₀_psd.isHermitian fun x hx ↦
    lt_of_le_of_ne (hC₀_psd.dotProduct_mulVec_nonneg x) fun h0 ↦ ?_
  rw [star_trivial] at h0
  have hω_eq := hdot x h0.symm
  have hmean_eq : x ⬝ᵥ (meanVec P u₁).ofLp = x ⬝ᵥ (meanVec P u₀).ofLp := by
    let φ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ x ⬝ᵥ v.ofLp, map_add' := fun v₁ v₂ ↦ dotProduct_add x v₁.ofLp v₂.ofLp,
        map_smul' := fun _ v ↦ by simp [dotProduct_smul] }
    change φ (meanVec P u₁) = φ (meanVec P u₀)
    rw [meanVec_def, meanVec_def, ← φ.integral_comp_comm hu₁.integrable,
      ← φ.integral_comp_comm hu₀.integrable]
    exact integral_congr_ae (.of_forall hω_eq)
  have hcov_eq : x ⬝ᵥ (crossCovMatrix P u₁ u₁ *ᵥ x) = x ⬝ᵥ (crossCovMatrix P u₀ u₀ *ᵥ x) := by
    rw [quadForm_crossCovMatrix_eq hu₁ x, quadForm_crossCovMatrix_eq hu₀ x]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      simp only [WithLp.ofLp_sub, dotProduct_sub, hω_eq ω, hmean_eq])
  have hpos1 : 0 < star x ⬝ᵥ (crossCovMatrix P u₁ u₁ *ᵥ x) := hpos.dotProduct_mulVec_pos hx
  rw [star_trivial, hcov_eq, ← h0] at hpos1
  exact lt_irrefl 0 hpos1

private lemma crossCovMatrix_eksParam_posDef_imp (impl : Bool) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg))
    (n : ℕ) (hτ : 0 ≤ τ n) {u₀ : Ω → EuclideanSpace ℝ (Fin d)} (hu₀ : MemLpGeTwo P u₀)
    {g₀ : Ω → EuclideanSpace ℝ (Fin dg)} (hg₀ : MemLpGeTwo P g₀)
    {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hpos : (crossCovMatrix P
      (fun ω ↦ eksParamUpdate impl τ Γ Γ₀ y n (u₀ ω) (g₀ ω)
        (selfAdjointCov P u₀, crossCovMatrix P u₀ g₀) (ξ ω))
      (fun ω ↦ eksParamUpdate impl τ Γ Γ₀ y n (u₀ ω) (g₀ ω)
        (selfAdjointCov P u₀, crossCovMatrix P u₀ g₀) (ξ ω))).PosDef) :
    (crossCovMatrix P u₀ u₀).PosDef := by
  let θ₀ := (selfAdjointCov P u₀, crossCovMatrix P u₀ g₀)
  have hθ₀_coe : (θ₀.1 : Matrix (Fin d) (Fin d) ℝ) = crossCovMatrix P u₀ u₀ :=
    selfAdjointCov_coe P u₀
  refine crossCovMatrix_posDef_of_dot_eq hu₀
    (memLpGeTwo_eksParamUpdate impl Γ hΓ₀ y hτ hu₀ hg₀ (MemLpGeTwo.const θ₀) hξ)
    (fun x hx ω ↦ ?_) hpos
  have hC₀_psd : (crossCovMatrix P u₀ u₀).PosSemidef := posSemidef_crossCovMatrix_self P hu₀
  have hθ₀_psd : (θ₀.1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef := hθ₀_coe ▸ hC₀_psd
  have hC₀x : (θ₀.1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x = 0 := by
    rw [hθ₀_coe, ← CFC.sqrt_mul_sqrt_self _ hC₀_psd.nonneg, ← Matrix.mulVec_mulVec,
      cfcSqrt_mulVec_eq_zero_of_dotProduct_mulVec_eq_zero hC₀_psd hx, Matrix.mulVec_zero]
  have hC₀gx : x ᵥ* crossCovMatrix P u₀ g₀ = 0 :=
    crossCovMatrix_vecMul_eq_zero_of_dotProduct_mulVec_eq_zero hu₀ hg₀ hx
  have hR_vm : x ᵥ* eksRegularizer (τ n) Γ₀ θ₀.1 = x :=
    vecMul_eksRegularizer_eq_of_mulVec_eq_zero hτ hΓ₀ hθ₀_psd hC₀x
  have hT_vm : x ᵥ* (if impl then eksRegularizer (τ n) Γ₀ θ₀.1 else 1) = x := by
    cases impl <;> simp [hR_vm]
  have hP_eq : (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ₀.1.2).posSemidefPart =
      crossCovMatrix P u₀ u₀ := by
    rw [Matrix.IsHermitian.posSemidefPart_eq_self_of_posSemidef hθ₀_psd, hθ₀_coe]
  have hS_mv : CFC.sqrt ((2 * τ n) • crossCovMatrix P u₀ u₀) *ᵥ x = 0 :=
    cfcSqrt_mulVec_eq_zero_of_dotProduct_mulVec_eq_zero (hC₀_psd.smul (by linarith)) <| by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hx, mul_zero]
  have hS_psd : (CFC.sqrt ((2 * τ n) • crossCovMatrix P u₀ u₀)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hS_vm : x ᵥ* CFC.sqrt ((2 * τ n) • crossCovMatrix P u₀ u₀) = 0 := by
    rw [← Matrix.mulVec_transpose, Matrix.isHermitian_iff_isSymm.mp hS_psd.isHermitian, hS_mv]
  have hK_zero : x ⬝ᵥ ((τ n • θ₀.2 * Γ⁻¹) *ᵥ (y.ofLp - (g₀ ω).ofLp)) = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, dotProduct_smul, Matrix.dotProduct_mulVec,
      hC₀gx, zero_dotProduct, smul_zero]
  simp only [eksParamUpdate, WithLp.ofLp_toLp, dotProduct_add, Matrix.dotProduct_mulVec,
    hR_vm, hT_vm, hP_eq, hS_vm, zero_dotProduct, add_zero]
  rw [← Matrix.dotProduct_mulVec, hK_zero, add_zero]

/-- Backward kernel-inclusion step for `eksUpdate`: if `crossCovMatrix P u₁ u₁` is positive
definite, then `crossCovMatrix P u₀ u₀` is positive definite. -/
theorem crossCovMatrix_eksUpdate_posDef_imp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg))
    (n : ℕ) (hτ : 0 ≤ τ n) {u₀ : Ω → EuclideanSpace ℝ (Fin d)} (hu₀ : MemLpGeTwo P u₀)
    {g₀ : Ω → EuclideanSpace ℝ (Fin dg)} (hg₀ : MemLpGeTwo P g₀)
    {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hpos : (crossCovMatrix P
      (fun ω ↦ eksUpdate τ Γ Γ₀ y n (u₀ ω) (g₀ ω)
        (selfAdjointCov P u₀, crossCovMatrix P u₀ g₀) (ξ ω))
      (fun ω ↦ eksUpdate τ Γ Γ₀ y n (u₀ ω) (g₀ ω)
        (selfAdjointCov P u₀, crossCovMatrix P u₀ g₀) (ξ ω))).PosDef) :
    (crossCovMatrix P u₀ u₀).PosDef :=
  crossCovMatrix_eksParam_posDef_imp false τ Γ hΓ₀ y n hτ hu₀ hg₀ hξ
    (by simpa only [eksParamUpdate_false] using hpos)

/-- Backward kernel-inclusion step for `eksImplicitUpdate`: if `crossCovMatrix P u₁ u₁` is
positive definite, then `crossCovMatrix P u₀ u₀` is positive definite. -/
theorem crossCovMatrix_eksImplicitUpdate_posDef_imp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    {Γ₀ : Matrix (Fin d) (Fin d) ℝ} (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg))
    (n : ℕ) (hτ : 0 ≤ τ n) {u₀ : Ω → EuclideanSpace ℝ (Fin d)} (hu₀ : MemLpGeTwo P u₀)
    {g₀ : Ω → EuclideanSpace ℝ (Fin dg)} (hg₀ : MemLpGeTwo P g₀)
    {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hpos : (crossCovMatrix P
      (fun ω ↦ eksImplicitUpdate τ Γ Γ₀ y n (u₀ ω) (g₀ ω)
        (selfAdjointCov P u₀, crossCovMatrix P u₀ g₀) (ξ ω))
      (fun ω ↦ eksImplicitUpdate τ Γ Γ₀ y n (u₀ ω) (g₀ ω)
        (selfAdjointCov P u₀, crossCovMatrix P u₀ g₀) (ξ ω))).PosDef) :
    (crossCovMatrix P u₀ u₀).PosDef :=
  crossCovMatrix_eksParam_posDef_imp true τ Γ hΓ₀ y n hτ hu₀ hg₀ hξ
    (by simpa only [eksParamUpdate_true] using hpos)

private lemma exists_uniform_posDefPred_of_initial_posDef {d : ℕ}
    {C : ℕ → Matrix (Fin d) (Fin d) ℝ} {N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    (hC₀ : (C 0).PosDef)
    (hpos : ∀ n, 0 < n → n < N → (C n - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    ∃ μ' > (0 : ℝ), ∀ n < N, (C n - μ' • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨μ, hμ, fun n _ ↦ ?_⟩
    rw [Subsingleton.elim (C n - μ • (1 : Matrix (Fin 0) (Fin 0) ℝ)) 0]
    exact Matrix.PosSemidef.zero
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨μ₀, hμ₀, hC₀_sub⟩ := exists_pos_sub_smul_one_posSemidef_of_posDef hC₀
    refine ⟨min μ₀ μ, lt_min hμ₀ hμ, fun n hn ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [show C 0 - min μ₀ μ • (1 : Matrix (Fin d) (Fin d) ℝ) =
        (C 0 - μ₀ • 1) + (μ₀ - min μ₀ μ) • 1 from by rw [sub_smul]; abel]
      exact hC₀_sub.add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr (min_le_left _ _)))
    · rw [show C n - min μ₀ μ • (1 : Matrix (Fin d) (Fin d) ℝ) =
        (C n - μ • 1) + (μ - min μ₀ μ) • 1 from by rw [sub_smul]; abel]
      exact (hpos n hn_pos hn).add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr (min_le_right _ _)))

private lemma eksParam_meanField_forall_sub_smul_posSemidef (impl : Bool) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d dg : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin dg))
    (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ) {Γ₀ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg))
    {u₀ : Ω → EuclideanSpace ℝ (Fin d)} (hu₀ : MemLpGeTwo P u₀)
    (hg₀ : MemLpGeTwo P (evalModel G id u₀))
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ₀ : HasLaw (ξ 0) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hτ₀ : 0 ≤ τ 0) {N : ℕ} (hN : 1 < N) {μ : ℝ} (hμ : 0 < μ)
    (hpos : ∀ n, 0 < n → n < N →
      ((selfAdjointCov P (meanFieldParticle G
        (fun u gu ↦ (selfAdjointCov P u, crossCovMatrix P u gu))
        (eksParamUpdate impl τ Γ Γ₀ y) u₀ ξ n) : Matrix (Fin d) (Fin d) ℝ) -
        μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    ∃ μ' > (0 : ℝ), ∀ n < N, eksPosDefPred μ' n
      (let uBar := meanFieldParticle G
        (fun u gu ↦ (selfAdjointCov P u, crossCovMatrix P u gu))
        (eksParamUpdate impl τ Γ Γ₀ y) u₀ ξ n
       (selfAdjointCov P uBar, crossCovMatrix P uBar (evalModel G id uBar))) := by
  let Θ := fun (u : Ω → EuclideanSpace ℝ (Fin d)) (gu : Ω → EuclideanSpace ℝ (Fin dg)) ↦
    (selfAdjointCov P u, crossCovMatrix P u gu)
  let uBar := meanFieldParticle G Θ (eksParamUpdate impl τ Γ Γ₀ y) u₀ ξ
  have h1_pd : (crossCovMatrix P (uBar 1) (uBar 1)).PosDef :=
    posDef_of_sub_smul_one hμ (by simpa only [selfAdjointCov_coe] using hpos 1 one_pos hN)
  rw [show uBar 1 = fun ω ↦ eksParamUpdate impl τ Γ Γ₀ y 0 (u₀ ω) (evalModel G id u₀ ω)
      (selfAdjointCov P u₀, crossCovMatrix P u₀ (evalModel G id u₀)) (ξ 0 ω) from funext fun ω ↦
      by dsimp only [uBar]; rw [meanFieldParticle_succ, meanFieldParticle_zero]] at h1_pd
  exact exists_uniform_posDefPred_of_initial_posDef hμ
    (by simpa only [uBar, meanFieldParticle_zero, selfAdjointCov_coe] using
      crossCovMatrix_eksParam_posDef_imp impl τ Γ hΓ₀ y 0 hτ₀ hu₀ hg₀ hξ₀ h1_pd)
    fun n hn0 hnN ↦ by simpa only [selfAdjointCov_coe] using hpos n hn0 hnN

/-- Uniform trajectory lower-bound specialization for `eksUpdate`:
if `1 < N` and `C[ūₙ] ⪰ μ I` (`μ > 0`) for `0 < n < N`, then `eksPosDefPred μ' n` holds for all
`n < N` (including `n = 0`). -/
theorem eks_meanField_forall_sub_smul_posSemidef {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d dg : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin dg))
    (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ) {Γ₀ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg))
    {u₀ : Ω → EuclideanSpace ℝ (Fin d)} (hu₀ : MemLpGeTwo P u₀)
    (hg₀ : MemLpGeTwo P (evalModel G id u₀))
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ₀ : HasLaw (ξ 0) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hτ₀ : 0 ≤ τ 0) {N : ℕ} (hN : 1 < N) {μ : ℝ} (hμ : 0 < μ)
    (hpos : ∀ n, 0 < n → n < N →
      ((selfAdjointCov P (meanFieldParticle G
        (fun u gu ↦ (selfAdjointCov P u, crossCovMatrix P u gu))
        (eksUpdate τ Γ Γ₀ y) u₀ ξ n) : Matrix (Fin d) (Fin d) ℝ) -
        μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    ∃ μ' > (0 : ℝ), ∀ n < N, eksPosDefPred μ' n
      (let uBar := meanFieldParticle G
        (fun u gu ↦ (selfAdjointCov P u, crossCovMatrix P u gu))
        (eksUpdate τ Γ Γ₀ y) u₀ ξ n
       (selfAdjointCov P uBar, crossCovMatrix P uBar (evalModel G id uBar))) := by
  simpa only [eksParamUpdate_false] using
    eksParam_meanField_forall_sub_smul_posSemidef false G τ Γ hΓ₀ y hu₀ hg₀ hξ₀ hτ₀ hN hμ
      (by simpa only [eksParamUpdate_false] using hpos)

/-- Uniform trajectory lower-bound specialization for
`eksImplicitUpdate`: if `1 < N` and `C[ūₙ] ⪰ μ I` (`μ > 0`) for `0 < n < N`, then
`eksPosDefPred μ' n` holds for all `n < N`. -/
theorem eksImplicitUpdate_meanField_forall_sub_smul_posSemidef {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d dg : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin dg))
    (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ) {Γ₀ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ₀ : Γ₀.PosDef) (y : EuclideanSpace ℝ (Fin dg))
    {u₀ : Ω → EuclideanSpace ℝ (Fin d)} (hu₀ : MemLpGeTwo P u₀)
    (hg₀ : MemLpGeTwo P (evalModel G id u₀))
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ₀ : HasLaw (ξ 0) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hτ₀ : 0 ≤ τ 0) {N : ℕ} (hN : 1 < N) {μ : ℝ} (hμ : 0 < μ)
    (hpos : ∀ n, 0 < n → n < N →
      ((selfAdjointCov P (meanFieldParticle G
        (fun u gu ↦ (selfAdjointCov P u, crossCovMatrix P u gu))
        (eksImplicitUpdate τ Γ Γ₀ y) u₀ ξ n) : Matrix (Fin d) (Fin d) ℝ) -
        μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    ∃ μ' > (0 : ℝ), ∀ n < N, eksPosDefPred μ' n
      (let uBar := meanFieldParticle G
        (fun u gu ↦ (selfAdjointCov P u, crossCovMatrix P u gu))
        (eksImplicitUpdate τ Γ Γ₀ y) u₀ ξ n
       (selfAdjointCov P uBar, crossCovMatrix P uBar (evalModel G id uBar))) := by
  simpa only [eksParamUpdate_true] using
    eksParam_meanField_forall_sub_smul_posSemidef true G τ Γ hΓ₀ y hu₀ hg₀ hξ₀ hτ₀ hN hμ
      (by simpa only [eksParamUpdate_true] using hpos)

end KernelPropagation

/-! ### 5. Source Discrepancy Counterexamples -/

section Counterexamples

/-- Unprojected EKS update map written literally in `ms.tex:589`, omitting `I⁺` inside
`(I + \tau_n \theta^{(1)} \Gamma_0^{-1})^{-1}`. -/
def eksUnprojUpdate {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (Γ₀ : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin dg))
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((1 + τ n • (θ.1 : Matrix (Fin d) (Fin d) ℝ) * Γ₀⁻¹)⁻¹ *ᵥ
    (u.ofLp + (τ n • θ.2 * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp)) +
    CFC.sqrt ((2 * τ n) •
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart) *ᵥ ξ.ofLp)

/-- Definitional expansion of `eksUnprojUpdate`. -/
theorem eksUnprojUpdate_def {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (Γ₀ : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin dg)) :
    eksUnprojUpdate (d := d) (dg := dg) τ Γ Γ₀ y = fun n u g θ ξ ↦
      WithLp.toLp 2 ((1 + τ n • (θ.1 : Matrix (Fin d) (Fin d) ℝ) * Γ₀⁻¹)⁻¹ *ᵥ
        (u.ofLp + (τ n • θ.2 * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp)) +
        CFC.sqrt ((2 * τ n) •
          (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart) *ᵥ ξ.ofLp) := by
  unfold eksUnprojUpdate; rfl

/-- Pointwise evaluation formula for `eksUnprojUpdate`. -/
@[simp, grind =]
theorem eksUnprojUpdate_apply {d dg : ℕ} (τ : ℕ → ℝ) (Γ : Matrix (Fin dg) (Fin dg) ℝ)
    (Γ₀ : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin dg)) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin dg))
    (θ : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin d) (Fin dg) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    eksUnprojUpdate τ Γ Γ₀ y n u g θ ξ =
      WithLp.toLp 2 ((1 + τ n • (θ.1 : Matrix (Fin d) (Fin d) ℝ) * Γ₀⁻¹)⁻¹ *ᵥ
        (u.ofLp + (τ n • θ.2 * Γ⁻¹) *ᵥ (y.ofLp - g.ofLp)) +
        CFC.sqrt ((2 * τ n) •
          (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ.1.2).posSemidefPart) *ᵥ ξ.ofLp) := by
  unfold eksUnprojUpdate; rfl

/-- **Erratum 2a (necessity of `I⁺` in the EKS regularizer)**: without projecting `θ.1` via
`posSemidefPart` inside `(I + τ_n θ.1 Γ₀⁻¹)⁻¹`, the unprojected map `eksUnprojUpdate` fails
`IsUpdateLipschitzOn` over `eksPosDefPred 1` even in 1D with `N = 1`, `τ _ = 1`, `Γ = Γ₀ = 1`,
and the identically zero forward model. -/
theorem exists_unprojected_eks_not_isUpdateLipschitzOn :
    ∃ (P : Measure (ℝ × EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure P)
      (IsAdmissible :
        (EuclideanSpace ℝ (Fin 1) → (ℝ × EuclideanSpace ℝ (Fin 1)) →
          EuclideanSpace ℝ (Fin 1)) → Prop)
      (τ : ℕ → ℝ) (Γ Γ₀ : Matrix (Fin 1) (Fin 1) ℝ) (y : EuclideanSpace ℝ (Fin 1)),
      IsLocallyBoundedFamily P IsAdmissible ∧
      (∀ n < 1, 0 < τ n) ∧ Γ.PosDef ∧ Γ₀.PosDef ∧
      ¬ IsUpdateLipschitzOn P IsAdmissible (eksPosDefPred 1)
        (eksUnprojUpdate τ Γ Γ₀ y) 1 := by
  let Ω := ℝ × EuclideanSpace ℝ (Fin 1)
  let μIcc : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμIcc : IsProbabilityMeasure μIcc :=
    ⟨by dsimp only [μIcc]; rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let P : Measure Ω := μIcc.prod (stdGaussian (EuclideanSpace ℝ (Fin 1)))
  let IsAdmissible : (EuclideanSpace ℝ (Fin 1) → Ω → EuclideanSpace ℝ (Fin 1)) → Prop :=
    fun g ↦ g = fun _ _ ↦ 0
  let τ : ℕ → ℝ := fun _ ↦ 1
  let Γ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Γ₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let y : EuclideanSpace ℝ (Fin 1) := 0
  refine ⟨P, inferInstance, IsAdmissible, τ, Γ, Γ₀, y, ?_, fun _ _ ↦ zero_lt_one,
    Matrix.PosDef.one, Matrix.PosDef.one, ?_⟩
  · rw [isLocallyBoundedFamily_iff]
    refine fun p hp _ _ ↦ ⟨1, zero_lt_one, 1, zero_lt_one, 2, le_rfl,
      fun Ω' _ P' _ π _ g hg u _ _ ↦ ?_⟩
    have heval : evalModel g π u = 0 := by ext ω' i; rw [evalModel_apply, hg]; simp
    rw [heval, rvLpNorm_zero (by linarith)]; exact zero_le_one
  · intro hLip
    let u₀ : Ω → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    let θ₁ : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) × Matrix (Fin 1) (Fin 1) ℝ := (1, 0)
    let θ₀ : Ω → selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) × Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ θ₁
    have hu₀ : MemLpGeTwo P u₀ := MemLpGeTwo.const _
    obtain ⟨rad, hrad, cψ, hcψ, r, hr, hbound⟩ :=
      (isUpdateLipschitzOn_iff.mp hLip).2 hu₀ (MemLpGeTwo.const θ₁) 2 le_rfl
    have hr0 : 0 < r := by linarith
    let t : ℝ := min 1 (rad / 2)
    have ht0 : 0 < t := lt_min zero_lt_one (by linarith)
    let δ : ℝ := t ^ r
    have hδ0 : 0 < δ := Real.rpow_pos_of_pos ht0 r
    have hδ1 : δ ≤ 1 := Real.rpow_le_one ht0.le (min_le_left _ _) hr0.le
    let E : Set Ω := Set.Iio δ ×ˢ Set.univ
    have hE_meas : MeasurableSet E := measurableSet_Iio.prod MeasurableSet.univ
    have hPE : P E = ENNReal.ofReal δ := by
      have hinter : Set.Iio δ ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 δ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hδ1⟩⟩
      change (μIcc.prod (stdGaussian (EuclideanSpace ℝ (Fin 1)))) (Set.Iio δ ×ˢ Set.univ) = _
      rw [Measure.prod_prod, measure_univ, mul_one, Measure.restrict_apply measurableSet_Iio,
        hinter, Real.volume_Ico, sub_zero]
    let ξ : Ω → EuclideanSpace ℝ (Fin 1) := Prod.snd
    have hξ : HasLaw ξ (stdGaussian (EuclideanSpace ℝ (Fin 1))) P := measurePreserving_snd.hasLaw
    let g0 : EuclideanSpace ℝ (Fin 1) → Ω → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    have hg0_mem : MemLpGeTwo P (evalModel g0 id u₀) := by
      have heq : evalModel g0 id u₀ = 0 := by ext ω i; simp [evalModel_apply, g0]
      rw [heq]; exact MemLpGeTwo.zero
    let Ψ₁ : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦
      eksUnprojUpdate τ Γ Γ₀ y 0 (u₀ ω) (evalModel g0 id u₀ ω) θ₁ (ξ ω)
    have hΨ₁_mem : MemLpGeTwo P Ψ₁ := by
      have heq : Ψ₁ = fun ω ↦
          eksUnprojUpdate τ Γ Γ₀ y 0 (WithLp.toLp 2 (fun _ ↦ 1)) 0 θ₁ 0 +
          WithLp.toLp 2 (CFC.sqrt ((2 * τ 0) • (Matrix.isHermitian_iff_isSelfAdjoint.mpr
            θ₁.1.2).posSemidefPart) *ᵥ (ξ ω).ofLp) := by
        ext ω i
        simp [Ψ₁, eksUnprojUpdate_apply, evalModel_apply, u₀, g0, Matrix.mulVec_zero, add_zero]
      rw [heq]
      exact (MemLpGeTwo.const _).add
        ((MemLpGeTwo.const _).matrixMulVec (memLpGeTwo_of_hasLaw_stdGaussian hξ))
    let C₁ : ℝ := rvLpNorm P 2 Ψ₁
    have hC₁ : 0 ≤ C₁ := rvLpNorm_nonneg P 2 Ψ₁
    let ε : ℝ := min (1 / 2) (Real.sqrt δ / (2 * (C₁ + cψ * rad + 1)))
    have hε0 : 0 < ε := lt_min (by norm_num) (by have := Real.sqrt_pos.mpr hδ0; positivity)
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_bound : ε ≤ Real.sqrt δ / (2 * (C₁ + cψ * rad + 1)) := min_le_right _ _
    let θ_sing : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) × Matrix (Fin 1) (Fin 1) ℝ :=
      ((-1 + ε) • (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)), 0)
    let θ₂ : Ω → selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) × Matrix (Fin 1) (Fin 1) ℝ :=
      fun ω ↦ if ω ∈ E then θ_sing else θ₁
    have hsub_le : ‖θ₁ - θ_sing‖ ≤ 2 := by
      have hsub : θ₁ - θ_sing = ((2 - ε) • (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)), 0) :=
        Prod.ext (Subtype.ext <| by ext a b; simp [θ₁, θ_sing]; ring) (by simp [θ₁, θ_sing])
      rw [hsub, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      have h1norm : ‖(2 - ε) • (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))‖ =
          ‖(2 - ε) • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ := rfl
      change ‖(2 - ε) • (1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ))‖ ≤ 2
      rw [h1norm, norm_smul, Real.norm_of_nonneg (by linarith)]
      have h1le : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
      nlinarith
    have hθ₂_mem : MemLpGeTwo P θ₂ := fun _ _ ↦
      MemLp.of_bound (Measurable.ite hE_meas measurable_const measurable_const).aestronglyMeasurable
        (max ‖θ_sing‖ ‖θ₁‖) (Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ E <;> simp [θ₂, hω])
    have hSθ₁ : eksPosDefPred 1 0 θ₁ := by rw [eksPosDefPred_iff]; simp [θ₁, Matrix.PosSemidef.zero]
    have hθ_ball : rvLpNorm P r (fun ω ↦ θ₁ - θ₂ ω) ≤ rad := by
      have hpt : (fun ω ↦ ‖θ₁ - θ₂ ω‖ ^ r) = E.indicator (fun _ ↦ ‖θ₁ - θ_sing‖ ^ r) := by
        ext ω; by_cases hω : ω ∈ E <;> simp [θ₂, hω, Real.zero_rpow hr0.ne']
      have hint_le : ∫ ω, ‖θ₁ - θ₂ ω‖ ^ r ∂P ≤ (2 : ℝ) ^ r * δ := by
        rw [hpt, integral_indicator hE_meas, setIntegral_const, smul_eq_mul, Measure.real, hPE,
          ENNReal.toReal_ofReal hδ0.le, mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hsub_le hr0.le) hδ0.le
      have hrhs_val : ((2 : ℝ) ^ r * δ) ^ (1 / r) ≤ rad := by
        rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two r) hδ0.le, ← Real.rpow_mul zero_le_two,
          mul_one_div_cancel hr0.ne', Real.rpow_one,
          show δ ^ (1 / r) = (t ^ r) ^ (1 / r) from rfl, ← Real.rpow_mul ht0.le,
          mul_one_div_cancel hr0.ne', Real.rpow_one]
        have : t ≤ rad / 2 := min_le_right _ _; linarith
      rw [rvLpNorm_def]
      exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hint_le (by positivity)).trans hrhs_val
    have hball_u : rvLpNorm P r (u₀ - u₀ ∘ id) ≤ rad := by
      rw [show u₀ - u₀ ∘ id = 0 from by ext ω i; simp, rvLpNorm_zero hr0]; exact hrad.le
    have hball_θ₁ : rvLpNorm P r ((fun _ ↦ θ₁) - θ₀ ∘ id) ≤ rad := by
      rw [show (fun _ ↦ θ₁) - θ₀ ∘ id = 0 from by ext ω <;> simp [θ₀], rvLpNorm_zero hr0]
      exact hrad.le
    have hball_θ₂ : rvLpNorm P r (θ₂ - θ₀ ∘ id) ≤ rad := by
      rw [show θ₂ - θ₀ ∘ id = -(fun ω ↦ θ₁ - θ₂ ω) from by ext ω <;> simp [θ₀], rvLpNorm_neg]
      exact hθ_ball
    have hLip_step := hbound Ω P id (MeasurePreserving.id P) (n := 0) Nat.zero_lt_one
      (g₁ := g0) (g₂ := g0) rfl rfl hu₀ hu₀ hg0_mem hg0_mem hSθ₁ hθ₂_mem hξ
      hball_u hball_u hball_θ₁ hball_θ₂
    have hRHS : cψ * (rvLpNorm P r (u₀ - u₀) + rvLpNorm P r (fun ω ↦ θ₁ - θ₂ ω) +
        rvLpNorm P r (evalModel g0 id u₀ - evalModel g0 id u₀)) ≤ cψ * rad := by
      rw [sub_self, sub_self, rvLpNorm_zero hr0, zero_add, add_zero]
      exact mul_le_mul_of_nonneg_left hθ_ball hcψ.le
    let Ψ₂ : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦
      eksUnprojUpdate τ Γ Γ₀ y 0 (u₀ ω) (evalModel g0 id u₀ ω) (θ₂ ω) (ξ ω)
    have hΨ₂_sing : ∀ ω ∈ E, Ψ₂ ω = WithLp.toLp 2 (fun _ ↦ ε⁻¹) := by
      intro ω hω
      have hreg : (1 + (1 : ℝ) • (θ_sing.1 : Matrix (Fin 1) (Fin 1) ℝ) *
          (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹)⁻¹ = ε⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
        Matrix.inv_eq_right_inv (by
          ext a b; fin_cases a; fin_cases b; simp [θ_sing]; field_simp [hε0.ne'])
      have hpospart : (Matrix.isHermitian_iff_isSelfAdjoint.mpr θ_sing.1.2).posSemidefPart = 0 :=
        (Matrix.IsHermitian.posSemidefPart_eq_zero_iff _).mpr <| by
          rw [show -(θ_sing.1 : Matrix (Fin 1) (Fin 1) ℝ) =
            (1 - ε) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from by
              ext a b; fin_cases a; fin_cases b; simp [θ_sing]; ring]
          exact Matrix.PosSemidef.one.smul (by linarith)
      dsimp only [Ψ₂, θ₂]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hω h, eksUnprojUpdate_apply, hreg, hpospart,
        evalModel_apply]
      simp only [smul_zero, CFC.sqrt_zero]
      dsimp only [τ, Γ, Γ₀, y, u₀, g0]
      ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
    have hΨ₂_out : ∀ ω ∉ E, Ψ₂ ω = Ψ₁ ω := fun ω hω ↦ by
      dsimp only [Ψ₂, Ψ₁, θ₂]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω]
    let a : Ω → EuclideanSpace ℝ (Fin 1) := E.indicator (fun _ ↦ WithLp.toLp 2 (fun _ ↦ ε⁻¹))
    let b : Ω → EuclideanSpace ℝ (Fin 1) := E.indicator Ψ₁
    have hb_mem : MemLp b (ENNReal.ofReal 2) P :=
      (hΨ₁_mem.memLp 2 le_rfl).indicator hE_meas.nullMeasurableSet
    have hdiff_mem : MemLp (fun ω ↦ Ψ₁ ω - Ψ₂ ω) (ENNReal.ofReal 2) P := by
      have hdiff_eq : (fun ω ↦ Ψ₁ ω - Ψ₂ ω) =
          E.indicator (fun ω ↦ Ψ₁ ω - WithLp.toLp 2 (fun _ ↦ ε⁻¹)) := by
        ext ω i; by_cases hω : ω ∈ E <;> [simp [hω, hΨ₂_sing ω hω]; simp [hω, hΨ₂_out ω hω]]
      rw [hdiff_eq]
      exact ((hΨ₁_mem.sub (MemLpGeTwo.const _)).memLp 2 le_rfl).indicator hE_meas.nullMeasurableSet
    have ha_split : a = fun ω ↦ b ω - (Ψ₁ ω - Ψ₂ ω) := by
      ext ω i
      by_cases hω : ω ∈ E <;> [simp [a, b, hω, hΨ₂_sing ω hω]; simp [a, b, hω, hΨ₂_out ω hω]]
    have ha_norm : rvLpNorm P 2 a = Real.sqrt δ * ε⁻¹ := by
      have hint : ∫ ω, ‖a ω‖ ^ (2 : ℝ) ∂P = δ * (ε⁻¹) ^ 2 := by
        have hpt : (fun ω ↦ ‖a ω‖ ^ (2 : ℝ)) = E.indicator (fun _ ↦ (ε⁻¹) ^ 2) := by
          ext ω; by_cases hω : ω ∈ E
          · simp [a, hω, EuclideanSpace.norm_eq, Real.sq_sqrt (sq_nonneg _)]
          · simp [a, hω]
        rw [hpt, integral_indicator hE_meas, setIntegral_const, smul_eq_mul, Measure.real, hPE,
          ENNReal.toReal_ofReal hδ0.le]
      rw [rvLpNorm_def, hint, ← Real.sqrt_eq_rpow,
        Real.sqrt_mul hδ0.le, Real.sqrt_sq (inv_pos.mpr hε0).le]
    have htri_a : rvLpNorm P 2 a ≤ rvLpNorm P 2 b + rvLpNorm P 2 (fun ω ↦ Ψ₁ ω - Ψ₂ ω) := by
      rw [ha_split]; exact rvLpNorm_sub_le one_le_two hb_mem hdiff_mem
    have hb_le : rvLpNorm P 2 b ≤ C₁ :=
      rvLpNorm_le_of_norm_le two_pos hb_mem.aestronglyMeasurable (hΨ₁_mem.memLp 2 le_rfl)
        fun ω ↦ norm_indicator_le_norm_self Ψ₁ ω
    have hcomb : Real.sqrt δ * ε⁻¹ - C₁ ≤ cψ * rad :=
      (by linarith [htri_a, ha_norm, hb_le] : Real.sqrt δ * ε⁻¹ - C₁ ≤ _).trans
        (hLip_step.trans hRHS)
    have hden : 0 < 2 * (C₁ + cψ * rad + 1) := by positivity
    have hmul : ε * (2 * (C₁ + cψ * rad + 1)) ≤ Real.sqrt δ :=
      (mul_le_mul_of_nonneg_right hε_bound hden.le).trans_eq (div_mul_cancel₀ _ hden.ne')
    have hdiv : 2 * (C₁ + cψ * rad + 1) ≤ Real.sqrt δ * ε⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hε0]; linarith
    linarith

/-- **Erratum 2b (non-contraction of the EKS regularizer)**: for non-commuting positive
semidefinite `θ.1` and positive definite `Γ₀` in dimension `2`, the operator norm of
`eksRegularizer 1 Γ₀ θ.1` can strictly exceed `1`, refuting the bound
`‖(I + \tau_n \theta^{(1)} \Gamma_0^{-1})^{-1}‖ ≤ 1` used in `ms.tex:598–601`. -/
theorem eksRegularizer_non_contraction_fin_two :
    ∃ (θ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) × Matrix (Fin 2) (Fin 2) ℝ)
      (Γ₀ : Matrix (Fin 2) (Fin 2) ℝ),
      (θ.1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧ Γ₀.PosDef ∧
      1 < ‖eksRegularizer 1 Γ₀ θ.1‖ := by
  obtain ⟨P, Γ₀, hP, hΓ₀, hgt⟩ := exists_posSemidef_posDef_one_add_mul_inv_norm_gt_one_fin_two
  refine ⟨(⟨P, Matrix.isHermitian_iff_isSelfAdjoint.mp hP.isHermitian⟩, 0), Γ₀, hP, hΓ₀, ?_⟩
  rw [eksRegularizer_eq_of_posSemidef 1 Γ₀ hP, one_smul]
  exact hgt

end Counterexamples

end Papers.arxiv_2405_10146
