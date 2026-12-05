module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, "Optimal Transport for
   $ε$-Contaminated Credal Sets: To the Memory of Sayan Mukherjee", arXiv:2410.03267 (v1),
   https://arxiv.org/abs/2410.03267. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03267.Monge
public import Papers.arxiv_2410_03267.Kantorovich
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Equivalence of LPM and RLPK, Multivariate Normal Optimal Transport, and Separation

Formalizes Section 3.4 of Michele Caprio, *Optimal Transport for
$\epsilon$-Contaminated Credal Sets: To the Memory of Sayan Mukherjee* (`arXiv:2410.03267v1`):

1. **Coincidence of RLPK and LPM** (Theorem 17):
   `epsContamScaledLowerProb_eq_graphPlan_iff` and
   `isLPMOptimalMap_and_equiv_of_isRLPKOptimalPlan_graphPlan` show that whenever an optimal
   RLPK plan has the deterministic graph form `(1 - \epsilon) (id, T)_# P`, `T` solves LPM and
   the optimal RLPK and LPM costs coincide.
2. **Multivariate normal case** (Corollary 18, `\eqref{opt-map-last-ex}`):
   `multivariateNormalOptimalMap`, `isLPMOptimalMap_and_isRLPKOptimalPlan_multivariateNormal`, and
   `isLPMOptimalMap_multivariateNormal_anisotropic` establish optimality of
   `T(x) = (A^\top)^{-1} \Sigma_P^{-1/2} (\Sigma_P^{1/2} A^\top \Sigma_Q A \Sigma_P^{1/2})^{1/2}
   \Sigma_P^{-1/2} x` and its graph plan for `c(x, y) = \|y - A x\|^2 / 2`.
3. **Separation between LPM, RLPK, and unrestricted LPK** (Remark 19):
   `exists_lpkECost_lt_lpmECost`, `exists_jointLowerProbCoupling_not_restrictedEpsCoupling`, and
   `exists_isLPKOptimalPlan_lt_rlpkECost_eq_lpmECost`.
-/

namespace Papers.arxiv_2410_03267

open Matrix MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal InnerProductSpace MatrixOrder

public section

/-! ### 1. Coincidence of RLPK and LPM (Theorem 17) -/

section Coincide

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Cancellation equivalence `(1 - \epsilon) \alpha = (1 - \epsilon) \mathrm{graphPlan}(T, P) \iff
\alpha = \mathrm{graphPlan}(T, P)` for `\epsilon < 1` (Theorem 17 proof, lines 539–541). -/
theorem epsContamScaledLowerProb_eq_graphPlan_iff
    (α : Measure (X × Y)) [IsFiniteMeasure α] (P : Measure X) [IsFiniteMeasure P]
    (T : X → Y) {ε : ℝ} (hε₁ : ε < 1) :
    epsContamScaledLowerProb α ε = epsContamScaledLowerProb (TauCeti.graphPlan T P) ε ↔
      α = TauCeti.graphPlan T P := by
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.2 hε₁.ne'
  have : IsFiniteMeasure (TauCeti.graphPlan T P) := by
    rw [TauCeti.graphPlan_def]
    infer_instance
  constructor
  · intro heq
    ext E _
    have hE := congrFun heq E
    simp only [epsContamScaledLowerProb_def] at hE
    have hreal : α.real E = (TauCeti.graphPlan T P).real E := mul_left_cancel₀ h1ε hE
    rw [← ENNReal.ofReal_toReal (measure_ne_top α E),
      ← ENNReal.ofReal_toReal (measure_ne_top (TauCeti.graphPlan T P) E)]
    exact congrArg ENNReal.ofReal hreal
  · rintro rfl
    rfl

/-- **RLPK is Equivalent to LPM, Part 1** (Theorem 17): if `T : X → Y` is a
measurable transport map from `P` to `Q` and `(1 - \epsilon) \mathrm{graphPlan}(T, P)` solves
RLPK for a nonnegative measurable cost `c`, then `T` is an LPM optimal transport map. -/
theorem isLPMOptimalMap_of_isRLPKOptimalPlan_graphPlan
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε₁ : ε < 1) {c : X × Y → ℝ} (hc_nonneg : ∀ z, 0 ≤ c z) (hc_meas : Measurable c)
    {T : X → Y} (hT_meas : Measurable T) (hT_map : Measure.map T P = Q)
    (hopt : IsRLPKOptimalPlan c P Q ε
      (epsContamScaledLowerProb (TauCeti.graphPlan T P) ε)) :
    IsLPMOptimalMap c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) T := by
  have hc_enn : Measurable (fun z : X × Y ↦ ENNReal.ofReal (c z)) :=
    ENNReal.measurable_ofReal.comp hc_meas
  have hgraph_opt :
      TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z)) (TauCeti.graphPlan T P) P Q :=
    (isRLPKOptimalPlan_epsContam_iff_isOptimalCoupling P Q hε₁ hc_nonneg hc_meas
      (TauCeti.graphPlan T P)).1 hopt
  have hkant_map :
      TauCeti.IsKantorovichOptimalTransportMap (fun z ↦ ENNReal.ofReal (c z)) P Q T :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      ⟨hT_meas.aemeasurable, hT_map⟩ hc_enn.aemeasurable).2 hgraph_opt
  exact (isLPMOptimalMap_epsContam_iff_isMongeMinimizer P Q hε₁ hc_meas hc_nonneg hT_meas).2
    hkant_map.isMongeMinimizer

/-- **RLPK is Equivalent to LPM, Part 2** (Theorem 17): under the hypotheses
of Theorem 17, the optimal RLPK and LPM costs coincide. -/
theorem rlpkECost_eq_lpmECost_of_isRLPKOptimalPlan_graphPlan
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε₁ : ε < 1)
    {c : X × Y → ℝ} (hc_nonneg : ∀ z, 0 ≤ c z) (hc_meas : Measurable c)
    {T : X → Y} (hT_meas : Measurable T) (hT_map : Measure.map T P = Q)
    (hopt : IsRLPKOptimalPlan c P Q ε
      (epsContamScaledLowerProb (TauCeti.graphPlan T P) ε)) :
    rlpkECost c P Q ε =
      lpmECost c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) := by
  have hc_enn : Measurable (fun z : X × Y ↦ ENNReal.ofReal (c z)) :=
    ENNReal.measurable_ofReal.comp hc_meas
  have hgraph_opt :
      TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z)) (TauCeti.graphPlan T P) P Q :=
    (isRLPKOptimalPlan_epsContam_iff_isOptimalCoupling P Q hε₁ hc_nonneg hc_meas
      (TauCeti.graphPlan T P)).1 hopt
  have hkant_map :
      TauCeti.IsKantorovichOptimalTransportMap (fun z ↦ ENNReal.ofReal (c z)) P Q T :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      ⟨hT_meas.aemeasurable, hT_map⟩ hc_enn.aemeasurable).2 hgraph_opt
  rw [rlpkECost_eq_mul_transportCost P Q hε₁ hc_nonneg hc_meas,
    lpmECost_epsContam_eq P Q hε₁ hc_meas hc_nonneg,
    hkant_map.mongeCost_eq_transportCost]

/-- **RLPK is Equivalent to LPM** (Theorem 17): combined statement giving
both optimality of `T` for LPM and equality of optimal values. -/
theorem isLPMOptimalMap_and_equiv_of_isRLPKOptimalPlan_graphPlan
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    {ε : ℝ} (hε₁ : ε < 1)
    {c : X × Y → ℝ} (hc_nonneg : ∀ z, 0 ≤ c z) (hc_meas : Measurable c)
    {T : X → Y} (hT_meas : Measurable T) (hT_map : Measure.map T P = Q)
    (hopt : IsRLPKOptimalPlan c P Q ε
      (epsContamScaledLowerProb (TauCeti.graphPlan T P) ε)) :
    IsLPMOptimalMap c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) T ∧
      rlpkECost c P Q ε =
        lpmECost c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) :=
  ⟨isLPMOptimalMap_of_isRLPKOptimalPlan_graphPlan P Q hε₁ hc_nonneg hc_meas hT_meas hT_map hopt,
    rlpkECost_eq_lpmECost_of_isRLPKOptimalPlan_graphPlan P Q hε₁ hc_nonneg hc_meas hT_meas
      hT_map hopt⟩

end Coincide

/-! ### 2. Multivariate Normal Case (Corollary 18) -/

section MultivariateNormal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix defining the multivariate normal optimal transport map `\eqref{opt-map-last-ex}`:
`B = (A^\top)^{-1} \Sigma_P^{-1/2} (\Sigma_P^{1/2} A^\top \Sigma_Q A \Sigma_P^{1/2})^{1/2}
\Sigma_P^{-1/2}`. -/
noncomputable def multivariateNormalOptimalMatrix (SigmaP SigmaQ A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  (Aᵀ)⁻¹ * (CFC.sqrt SigmaP)⁻¹ *
    CFC.sqrt (CFC.sqrt SigmaP * Aᵀ * SigmaQ * A * CFC.sqrt SigmaP) * (CFC.sqrt SigmaP)⁻¹

/-- Optimal transport map `T(x)` for centered multivariate normals with quadratic linear cost
`c(x, y) = \|y - A x\|^2 / 2` (Corollary 18, `\eqref{opt-map-last-ex}`). -/
noncomputable def multivariateNormalOptimalMap (SigmaP SigmaQ A : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (multivariateNormalOptimalMatrix SigmaP SigmaQ A).toEuclideanLin x

/-- Quadratic linear-mismatch cost `c(x, y) = \|y - A x\|^2 / 2` (Corollary 18). -/
noncomputable def quadraticLinearCost (A : Matrix ι ι ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : ℝ :=
  ‖z.2 - A.toEuclideanLin z.1‖ ^ 2 / 2

private lemma isUnit_cfc_sqrt_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    IsUnit (CFC.sqrt S) := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hdet : (CFC.sqrt S).det * (CFC.sqrt S).det = S.det := by
    rw [← Matrix.det_mul, hsq]
  have hdet_ne : (CFC.sqrt S).det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet
    exact hS.det_pos.ne' hdet.symm
  exact (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hdet_ne)

private lemma posDef_conjTranspose_mul_mul {S A : Matrix ι ι ℝ}
    (hS : S.PosDef) (hA : IsUnit A) : (Aᵀ * S * A).PosDef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hA)

private lemma multivariateNormalOptimalMatrix_mul_sqrt {SigmaP SigmaQ A : Matrix ι ι ℝ}
    (hP : SigmaP.PosDef) :
    multivariateNormalOptimalMatrix SigmaP SigmaQ A * CFC.sqrt SigmaP =
      (Aᵀ)⁻¹ * (CFC.sqrt SigmaP)⁻¹ *
        CFC.sqrt (CFC.sqrt SigmaP * Aᵀ * SigmaQ * A * CFC.sqrt SigmaP) := by
  have hu_P : IsUnit (CFC.sqrt SigmaP) := isUnit_cfc_sqrt_of_posDef hP
  unfold multivariateNormalOptimalMatrix
  rw [Matrix.mul_assoc ((Aᵀ)⁻¹ * (CFC.sqrt SigmaP)⁻¹ * _),
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu_P), Matrix.mul_one]

private lemma isUnit_transpose_of_isUnit {A : Matrix ι ι ℝ} (hA : IsUnit A) : IsUnit Aᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det] at hA ⊢
  rwa [Matrix.det_transpose]

private lemma multivariateNormalOptimalMatrix_gram {SigmaP SigmaQ A : Matrix ι ι ℝ}
    (hP : SigmaP.PosDef) (hQ : SigmaQ.PosDef) (hA : IsUnit A) :
    (multivariateNormalOptimalMatrix SigmaP SigmaQ A * CFC.sqrt SigmaP) *
      (multivariateNormalOptimalMatrix SigmaP SigmaQ A * CFC.sqrt SigmaP)ᵀ = SigmaQ := by
  have cfc_sqrt_t : ∀ M : Matrix ι ι ℝ, (CFC.sqrt M)ᵀ = CFC.sqrt M := fun M ↦ by
    classical
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian.eq
  let S_P := CFC.sqrt SigmaP
  let X := S_P * Aᵀ * SigmaQ * A * S_P
  let W := CFC.sqrt X
  have hu_P : IsUnit S_P := isUnit_cfc_sqrt_of_posDef hP
  have hu_A : IsUnit A := hA
  have hu_At : IsUnit Aᵀ := isUnit_transpose_of_isUnit hA
  have hX_psd : X.PosSemidef := by
    have h1 : (Aᵀ * SigmaQ * A).PosDef := posDef_conjTranspose_mul_mul hQ hA
    have h2 : (S_Pᵀ * (Aᵀ * SigmaQ * A) * S_P).PosDef := posDef_conjTranspose_mul_mul h1 hu_P
    have hS_t : S_Pᵀ = S_P := cfc_sqrt_t SigmaP
    have hX_eq : X = S_Pᵀ * (Aᵀ * SigmaQ * A) * S_P := by
      simp [X, hS_t, Matrix.mul_assoc]
    rw [hX_eq]
    exact h2.posSemidef
  have hW_sq : W * W = X := CFC.sqrt_mul_sqrt_self X hX_psd.nonneg
  have hW_t : Wᵀ = W := cfc_sqrt_t X
  have hS_t : S_Pᵀ = S_P := cfc_sqrt_t SigmaP
  have hS_inv_t : (S_P⁻¹)ᵀ = S_P⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS_t]
  have hAt_inv_t : ((Aᵀ)⁻¹)ᵀ = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  rw [multivariateNormalOptimalMatrix_mul_sqrt hP]
  change ((Aᵀ)⁻¹ * S_P⁻¹ * W) * ((Aᵀ)⁻¹ * S_P⁻¹ * W)ᵀ = SigmaQ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hW_t, hS_inv_t, hAt_inv_t]
  calc
    (Aᵀ)⁻¹ * S_P⁻¹ * W * (W * (S_P⁻¹ * A⁻¹))
        = (Aᵀ)⁻¹ * S_P⁻¹ * (W * W) * S_P⁻¹ * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (Aᵀ)⁻¹ * S_P⁻¹ * (S_P * Aᵀ * SigmaQ * A * S_P) * S_P⁻¹ * A⁻¹ := by rw [hW_sq]
    _ = (Aᵀ)⁻¹ * (S_P⁻¹ * S_P) * Aᵀ * SigmaQ * A * (S_P * S_P⁻¹) * A⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (Aᵀ)⁻¹ * 1 * Aᵀ * SigmaQ * A * 1 * A⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu_P),
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu_P)]
    _ = ((Aᵀ)⁻¹ * Aᵀ) * SigmaQ * (A * A⁻¹) := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = 1 * SigmaQ * 1 := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu_At),
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu_A)]
    _ = SigmaQ := by simp

/-- The pushforward of `\mathcal{N}(0, \Sigma_P)` under `multivariateNormalOptimalMap`
is `\mathcal{N}(0, \Sigma_Q)`. -/
theorem hasLaw_multivariateNormalOptimalMap
    {SigmaP SigmaQ A : Matrix ι ι ℝ} (hP : SigmaP.PosDef) (hQ : SigmaQ.PosDef) (hA : IsUnit A) :
    HasLaw (multivariateNormalOptimalMap SigmaP SigmaQ A)
      (multivariateGaussian 0 SigmaQ) (multivariateGaussian 0 SigmaP) := by
  let B := multivariateNormalOptimalMatrix SigmaP SigmaQ A
  let S_P := CFC.sqrt SigmaP
  have hP_eq : multivariateGaussian 0 SigmaP =
      (stdGaussian (EuclideanSpace ℝ ι)).map (Matrix.toEuclideanCLM (𝕜 := ℝ) S_P) :=
    TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt SigmaP
  have hQ_eq : multivariateGaussian 0 SigmaQ =
      (stdGaussian (EuclideanSpace ℝ ι)).map (Matrix.toEuclideanCLM (𝕜 := ℝ) (B * S_P)) := by
    have h1 := isCoupling_gaussianOrthogonalCoupling (0 : EuclideanSpace ℝ ι) 0
      (B * S_P) (B * S_P) (Q := 1) (by simp)
    have hfst := h1.fst_eq
    change Measure.map Prod.fst (gaussianOrthogonalCoupling 0 0 (B * S_P) (B * S_P) 1) = _ at hfst
    rw [gaussianOrthogonalCoupling_def, Measure.map_map (by fun_prop) (by fun_prop)] at hfst
    have hgram := multivariateNormalOptimalMatrix_gram hP hQ hA
    rw [hgram] at hfst
    rw [← hfst]
    congr 1
    ext z
    simp [Matrix.toEuclideanCLM_apply]
  have hT_meas : Measurable (multivariateNormalOptimalMap SigmaP SigmaQ A) := by
    unfold multivariateNormalOptimalMap
    fun_prop
  refine ⟨hT_meas.aemeasurable, ?_⟩
  rw [hP_eq, Measure.map_map hT_meas (by fun_prop), hQ_eq]
  congr 1
  ext z i
  simp only [Function.comp_apply, multivariateNormalOptimalMap, B, S_P,
    ← Matrix.toEuclideanCLM_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]

/-- The graph plan of `multivariateNormalOptimalMap` is an optimal classical Kantorovich
coupling between `\mathcal{N}(0, \Sigma_P)` and `\mathcal{N}(0, \Sigma_Q)` for the quadratic
cost `c(x, y) = \|y - A x\|^2 / 2`. -/
theorem isOptimalCoupling_graphPlan_multivariateNormalOptimalMap
    {SigmaP SigmaQ A : Matrix ι ι ℝ} (hP : SigmaP.PosDef) (hQ : SigmaQ.PosDef) (hA : IsUnit A) :
    TauCeti.IsOptimalCoupling
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ENNReal.ofReal (quadraticLinearCost A z))
      (TauCeti.graphPlan (multivariateNormalOptimalMap SigmaP SigmaQ A)
        (multivariateGaussian 0 SigmaP))
      (multivariateGaussian 0 SigmaP) (multivariateGaussian 0 SigmaQ) := by
  have cfc_sqrt_t : ∀ M : Matrix ι ι ℝ, (CFC.sqrt M)ᵀ = CFC.sqrt M := fun M ↦ by
    classical
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian.eq
  let P := multivariateGaussian (0 : EuclideanSpace ℝ ι) SigmaP
  let Q := multivariateGaussian (0 : EuclideanSpace ℝ ι) SigmaQ
  let T := multivariateNormalOptimalMap SigmaP SigmaQ A
  let S_P := CFC.sqrt SigmaP
  let SigmaY := Aᵀ * SigmaQ * A
  have hSigmaY_pd : SigmaY.PosDef := posDef_conjTranspose_mul_mul hQ hA
  let M_Y := CFC.sqrt SigmaY
  let X_mat := S_P * SigmaY * S_P
  let W := CFC.sqrt X_mat
  have hu_P : IsUnit S_P := isUnit_cfc_sqrt_of_posDef hP
  have hu_MY : IsUnit M_Y := isUnit_cfc_sqrt_of_posDef hSigmaY_pd
  have hS_t : S_Pᵀ = S_P := cfc_sqrt_t SigmaP
  have hMY_t : M_Yᵀ = M_Y := cfc_sqrt_t SigmaY
  have hW_t : Wᵀ = W := cfc_sqrt_t X_mat
  have hX_psd : X_mat.PosSemidef := by
    have h2 : (S_Pᵀ * SigmaY * S_P).PosDef := posDef_conjTranspose_mul_mul hSigmaY_pd hu_P
    rw [hS_t] at h2
    exact h2.posSemidef
  have hW_sq : W * W = X_mat := CFC.sqrt_mul_sqrt_self X_mat hX_psd.nonneg
  have hMY_sq : M_Y * M_Y = SigmaY := CFC.sqrt_mul_sqrt_self SigmaY hSigmaY_pd.posSemidef.nonneg
  have hS_sq : S_P * S_P = SigmaP := CFC.sqrt_mul_sqrt_self SigmaP hP.posSemidef.nonneg
  let Q_orth : Matrix ι ι ℝ := M_Y⁻¹ * S_P⁻¹ * W
  have hQ_orth : Q_orthᵀ * Q_orth = 1 := by
    have hS_inv_t : (S_P⁻¹)ᵀ = S_P⁻¹ := by rw [Matrix.transpose_nonsing_inv, hS_t]
    have hMY_inv_t : (M_Y⁻¹)ᵀ = M_Y⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMY_t]
    simp only [Q_orth, Matrix.transpose_mul, hW_t, hS_inv_t, hMY_inv_t]
    calc
      W * (S_P⁻¹ * M_Y⁻¹) * (M_Y⁻¹ * S_P⁻¹ * W)
          = W * S_P⁻¹ * (M_Y⁻¹ * M_Y⁻¹) * S_P⁻¹ * W := by simp only [Matrix.mul_assoc]
      _ = W * S_P⁻¹ * (M_Y * M_Y)⁻¹ * S_P⁻¹ * W := by rw [Matrix.mul_inv_rev]
      _ = W * S_P⁻¹ * SigmaY⁻¹ * S_P⁻¹ * W := by rw [hMY_sq]
      _ = W * (S_P * SigmaY * S_P)⁻¹ * W := by
            simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
      _ = W * X_mat⁻¹ * W := rfl
      _ = W * (W * W)⁻¹ * W := by rw [← hW_sq]
      _ = W * (W⁻¹ * W⁻¹) * W := by rw [Matrix.mul_inv_rev]
      _ = (W * W⁻¹) * (W⁻¹ * W) := by simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by
            have hu_W : IsUnit W := by
              have hW_pd : X_mat.PosDef := by
                have h2 := posDef_conjTranspose_mul_mul hSigmaY_pd hu_P
                rwa [hS_t] at h2
              have hdet : W.det * W.det = X_mat.det := by rw [← Matrix.det_mul, hW_sq]
              refine (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit fun h0 ↦ ?_)
              rw [h0, zero_mul] at hdet
              exact hW_pd.det_pos.ne' hdet.symm
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu_W),
              Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu_W)]
      _ = 1 := mul_one 1
  have hQ_max : Q_orth ∈ Matrix.traceMaximizerSet (S_Pᵀ * M_Y) := by
    rw [Matrix.mem_traceMaximizerSet_iff]
    refine ⟨?_, ?_⟩
    · open scoped Matrix.Norms.L2Operator in
      have h1 : @Norm.norm (Matrix ι ι ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm Q_orth ≤ 1 := by
        rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
          Matrix.conjTranspose_eq_transpose_of_trivial, hQ_orth, sub_self]
        exact Matrix.PosSemidef.zero
      exact h1
    · have hprod : S_Pᵀ * M_Y * Q_orth = W := by
        rw [hS_t]
        simp only [Q_orth]
        calc
          S_P * M_Y * (M_Y⁻¹ * S_P⁻¹ * W)
              = S_P * (M_Y * M_Y⁻¹) * S_P⁻¹ * W := by simp only [Matrix.mul_assoc]
          _ = S_P * 1 * S_P⁻¹ * W := by
                rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu_MY)]
          _ = (S_P * S_P⁻¹) * W := by simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = 1 * W := by
                rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu_P)]
          _ = W := one_mul W
      rw [hprod]
      have hnucl := Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm S_P M_Y
      rw [hS_t, hMY_t, hS_sq, hMY_sq] at hnucl
      rw [hS_t]
      have hW_unfold : W = CFC.sqrt (CFC.sqrt SigmaP * SigmaY * CFC.sqrt SigmaP) := rfl
      rw [hW_unfold]
      exact hnucl
  have horth_opt :
      TauCeti.IsOptimalCoupling
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ edist z.1 z.2 ^ (2 : ℝ))
        (gaussianOrthogonalCoupling 0 0 S_P M_Y Q_orth)
        (multivariateGaussian 0 (S_P * S_Pᵀ)) (multivariateGaussian 0 (M_Y * M_Yᵀ)) :=
    (isOptimalCoupling_gaussianOrthogonalCoupling_iff 0 0 S_P M_Y hQ_orth).2 hQ_max
  have hS_gram : S_P * S_Pᵀ = SigmaP := by rw [hS_t, hS_sq]
  have hMY_gram : M_Y * M_Yᵀ = SigmaY := by rw [hMY_t, hMY_sq]
  rw [hS_gram, hMY_gram] at horth_opt
  have hAt_det : Aᵀ.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det Aᵀ).1 (isUnit_transpose_of_isUnit hA)).ne_zero
  let e_At : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι :=
    (Aᵀ.toEuclideanCLE hAt_det).toHomeomorph.toMeasurableEquiv
  have heAt_apply : ∀ y : EuclideanSpace ℝ ι, e_At y = Aᵀ.toEuclideanLin y := fun y ↦
    Matrix.toEuclideanCLE_apply Aᵀ hAt_det y
  have hQ_map_eAt : Q.map e_At = multivariateGaussian 0 SigmaY := by
    have h1 := isCoupling_gaussianOrthogonalCoupling (0 : EuclideanSpace ℝ ι) 0
      (Aᵀ * CFC.sqrt SigmaQ) (Aᵀ * CFC.sqrt SigmaQ) (Q := 1) (by simp)
    have hfst := h1.fst_eq
    change Measure.map Prod.fst
      (gaussianOrthogonalCoupling 0 0 (Aᵀ * CFC.sqrt SigmaQ) (Aᵀ * CFC.sqrt SigmaQ) 1) = _ at hfst
    rw [gaussianOrthogonalCoupling_def, Measure.map_map (by fun_prop) (by fun_prop)] at hfst
    have hgram_Y : (Aᵀ * CFC.sqrt SigmaQ) * (Aᵀ * CFC.sqrt SigmaQ)ᵀ = SigmaY := by
      have hSQ_t : (CFC.sqrt SigmaQ)ᵀ = CFC.sqrt SigmaQ := cfc_sqrt_t SigmaQ
      have hSQ_sq : CFC.sqrt SigmaQ * CFC.sqrt SigmaQ = SigmaQ :=
        CFC.sqrt_mul_sqrt_self SigmaQ hQ.posSemidef.nonneg
      rw [Matrix.transpose_mul, hSQ_t, Matrix.transpose_transpose]
      calc
        Aᵀ * CFC.sqrt SigmaQ * (CFC.sqrt SigmaQ * A)
            = Aᵀ * (CFC.sqrt SigmaQ * CFC.sqrt SigmaQ) * A := by simp only [Matrix.mul_assoc]
        _ = Aᵀ * SigmaQ * A := by rw [hSQ_sq]
    rw [hgram_Y] at hfst
    have hQ_std := TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt SigmaQ
    change Q = _ at hQ_std
    rw [hQ_std, Measure.map_map (by fun_prop) (by fun_prop)]
    convert hfst using 2
    ext z i
    simp only [Function.comp_apply, zero_add, heAt_apply, ← Matrix.toEuclideanCLM_apply,
      Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
  have hgraph_map :
      (TauCeti.graphPlan T P).map (Prod.map id e_At) =
        gaussianOrthogonalCoupling 0 0 S_P M_Y Q_orth := by
    have hT_meas : Measurable T := by unfold T multivariateNormalOptimalMap; fun_prop
    rw [TauCeti.map_prodMap_id_graphPlan e_At.measurable.aemeasurable hT_meas.aemeasurable]
    have hP_std := TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt SigmaP
    change P = _ at hP_std
    rw [TauCeti.graphPlan_def, hP_std, Measure.map_map (by fun_prop) (by fun_prop),
      gaussianOrthogonalCoupling_def]
    congr 1
    have hAt_B : Aᵀ * multivariateNormalOptimalMatrix SigmaP SigmaQ A * S_P = M_Y * Q_orth := by
      rw [Matrix.mul_assoc, multivariateNormalOptimalMatrix_mul_sqrt hP]
      have hW_eq : CFC.sqrt (CFC.sqrt SigmaP * Aᵀ * SigmaQ * A * CFC.sqrt SigmaP) = W := by
        simp only [W, X_mat, S_P, SigmaY, Matrix.mul_assoc]
      rw [hW_eq]
      change Aᵀ * ((Aᵀ)⁻¹ * S_P⁻¹ * W) = M_Y * Q_orth
      calc
        Aᵀ * ((Aᵀ)⁻¹ * S_P⁻¹ * W)
            = (Aᵀ * (Aᵀ)⁻¹) * S_P⁻¹ * W := by simp only [Matrix.mul_assoc]
        _ = 1 * S_P⁻¹ * W := by
              rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1
                (isUnit_transpose_of_isUnit hA))]
        _ = S_P⁻¹ * W := by rw [one_mul]
        _ = (M_Y * M_Y⁻¹) * S_P⁻¹ * W := by
              rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu_MY), one_mul]
        _ = M_Y * Q_orth := by simp [Q_orth, Matrix.mul_assoc]
    ext z i
    · simp [S_P, Matrix.toEuclideanCLM_apply]
    · simp only [Function.comp_apply, zero_add, heAt_apply, T, multivariateNormalOptimalMap,
        ← Matrix.toEuclideanCLM_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
      rw [← Matrix.mul_assoc, hAt_B]
  have hT_law := hasLaw_multivariateNormalOptimalMap hP hQ hA
  have hgraph_cpl : TauCeti.IsCoupling (TauCeti.graphPlan T P) P Q :=
    TauCeti.isCoupling_graphPlan hT_law
  have hmemP : MemLp id 2 P := IsGaussian.memLp_two_id
  have hmemQ : MemLp id 2 Q := IsGaussian.memLp_two_id
  have hmemAY : MemLp (fun y : EuclideanSpace ℝ ι ↦ Aᵀ.toEuclideanLin y) 2 Q := by
    have hclm := (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ).comp_memLp' hmemQ
    exact hclm.ae_eq (Eventually.of_forall fun y ↦ Matrix.toEuclideanCLM_apply Aᵀ y)
  have hmemAx : MemLp (fun x : EuclideanSpace ℝ ι ↦ A.toEuclideanLin x) 2 P := by
    have hclm := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp_memLp' hmemP
    exact hclm.ae_eq (Eventually.of_forall fun x ↦ Matrix.toEuclideanCLM_apply A x)
  have hid_cpl : ∀ π : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
      TauCeti.IsCoupling π P Q →
        (∫ z, ‖z.2 - A.toEuclideanLin z.1‖ ^ 2 ∂π) + (∫ x, ‖x‖ ^ 2 ∂P) +
          (∫ y, ‖Aᵀ.toEuclideanLin y‖ ^ 2 ∂Q) =
        (∫ z, ‖z.1 - Aᵀ.toEuclideanLin z.2‖ ^ 2 ∂π) + (∫ x, ‖A.toEuclideanLin x‖ ^ 2 ∂P) +
          (∫ y, ‖y‖ ^ 2 ∂Q) := by
    intro π hπ
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hfst_id : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1) 2 π :=
      hmemP.comp_measurePreserving hπ.measurePreserving_fst
    have hsnd_id : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.2) 2 π :=
      hmemQ.comp_measurePreserving hπ.measurePreserving_snd
    have hfst_Ax :
        MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ A.toEuclideanLin z.1) 2 π :=
      hmemAx.comp_measurePreserving hπ.measurePreserving_fst
    have hsnd_AY :
        MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ Aᵀ.toEuclideanLin z.2) 2 π :=
      hmemAY.comp_measurePreserving hπ.measurePreserving_snd
    have h_inner : Integrable
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ⟪z.2, A.toEuclideanLin z.1⟫_ℝ) π :=
      hsnd_id.integrable_inner hfst_Ax
    have h_inner' : Integrable
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ⟪z.1, Aᵀ.toEuclideanLin z.2⟫_ℝ) π :=
      hfst_id.integrable_inner hsnd_AY
    have h_eq_inner :
        (∫ z, ⟪z.2, A.toEuclideanLin z.1⟫_ℝ ∂π) = ∫ z, ⟪z.1, Aᵀ.toEuclideanLin z.2⟫_ℝ ∂π := by
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
        Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM,
        Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose,
        dotProduct_comm]
    have hsq_snd : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.2‖ ^ 2) π := by
      simpa using hsnd_id.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hsq_fst_Ax : Integrable
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖A.toEuclideanLin z.1‖ ^ 2) π := by
      simpa using hfst_Ax.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hsq_fst : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1‖ ^ 2) π := by
      simpa using hfst_id.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hsq_snd_AY : Integrable
        (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖Aᵀ.toEuclideanLin z.2‖ ^ 2) π := by
      simpa using hsnd_AY.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hsq1 :
        (∫ z, ‖z.2 - A.toEuclideanLin z.1‖ ^ 2 ∂π) =
          (∫ y, ‖y‖ ^ 2 ∂Q) + (∫ x, ‖A.toEuclideanLin x‖ ^ 2 ∂P) -
            2 * ∫ z, ⟪z.2, A.toEuclideanLin z.1⟫_ℝ ∂π := by
      have hexp : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          ‖z.2 - A.toEuclideanLin z.1‖ ^ 2) =
          fun z ↦ ‖z.2‖ ^ 2 + ‖A.toEuclideanLin z.1‖ ^ 2 - 2 * ⟪z.2, A.toEuclideanLin z.1⟫_ℝ := by
        ext z; rw [norm_sub_sq_real]; ring
      have hsum1 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          ‖z.2‖ ^ 2 + ‖A.toEuclideanLin z.1‖ ^ 2) π := hsq_snd.add hsq_fst_Ax
      rw [hexp, integral_sub hsum1 (h_inner.const_mul 2),
        integral_add hsq_snd hsq_fst_Ax,
        integral_const_mul,
        ← hπ.measurePreserving_snd.map_eq, ← hπ.measurePreserving_fst.map_eq,
        integral_map measurable_snd.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
        integral_map measurable_fst.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    have hsq2 :
        (∫ z, ‖z.1 - Aᵀ.toEuclideanLin z.2‖ ^ 2 ∂π) =
          (∫ x, ‖x‖ ^ 2 ∂P) + (∫ y, ‖Aᵀ.toEuclideanLin y‖ ^ 2 ∂Q) -
            2 * ∫ z, ⟪z.1, Aᵀ.toEuclideanLin z.2⟫_ℝ ∂π := by
      have hexp : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          ‖z.1 - Aᵀ.toEuclideanLin z.2‖ ^ 2) =
          fun z ↦ ‖z.1‖ ^ 2 + ‖Aᵀ.toEuclideanLin z.2‖ ^ 2 - 2 * ⟪z.1, Aᵀ.toEuclideanLin z.2⟫_ℝ := by
        ext z; rw [norm_sub_sq_real]; ring
      have hsum2 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
          ‖z.1‖ ^ 2 + ‖Aᵀ.toEuclideanLin z.2‖ ^ 2) π := hsq_fst.add hsq_snd_AY
      rw [hexp, integral_sub hsum2 (h_inner'.const_mul 2),
        integral_add hsq_fst hsq_snd_AY,
        integral_const_mul,
        ← hπ.measurePreserving_fst.map_eq, ← hπ.measurePreserving_snd.map_eq,
        integral_map measurable_fst.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
        integral_map measurable_snd.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    rw [hsq1, hsq2, h_eq_inner]
    ring
  rw [TauCeti.isOptimalCoupling_iff]
  refine ⟨hgraph_cpl, fun σ hσ ↦ ?_⟩
  have : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  have hσ_map :
      TauCeti.IsCoupling (σ.map (Prod.map id e_At)) P (multivariateGaussian 0 SigmaY) := by
    have h1 := hσ.map measurable_id e_At.measurable
    rw [Measure.map_id, hQ_map_eAt] at h1
    exact h1
  have hle_edist := horth_opt.lintegral_le hσ_map
  have hconv_lint : ∀ π : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
      TauCeti.IsCoupling π P Q →
        (∫⁻ z, ENNReal.ofReal (quadraticLinearCost A z) ∂π) =
          ENNReal.ofReal ((∫ z, ‖z.2 - A.toEuclideanLin z.1‖ ^ 2 ∂π) / 2) := by
    intro π hπ
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hfst_Ax :
        MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ A.toEuclideanLin z.1) 2 π :=
      hmemAx.comp_measurePreserving hπ.measurePreserving_fst
    have hsnd_id : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.2) 2 π :=
      hmemQ.comp_measurePreserving hπ.measurePreserving_snd
    have hint : Integrable (quadraticLinearCost A) π := by
      unfold quadraticLinearCost
      have hsub := hsnd_id.sub hfst_Ax
      have hsq := hsub.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      simpa [div_eq_mul_inv] using hsq.mul_const (2 : ℝ)⁻¹
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _) zero_le_two)]
    congr 1
    simp [quadraticLinearCost, integral_div]
  have hconv_mapped : ∀ π : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι),
      TauCeti.IsCoupling π P Q →
        (∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂(π.map (Prod.map id e_At))) =
          ENNReal.ofReal (∫ z, ‖z.1 - Aᵀ.toEuclideanLin z.2‖ ^ 2 ∂π) := by
    intro π hπ
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hfst_id : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1) 2 π :=
      hmemP.comp_measurePreserving hπ.measurePreserving_fst
    have hsnd_AY :
        MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ Aᵀ.toEuclideanLin z.2) 2 π :=
      hmemAY.comp_measurePreserving hπ.measurePreserving_snd
    have hint : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ‖z.1 - Aᵀ.toEuclideanLin z.2‖ ^ 2) π := by
      simpa using (hfst_id.sub hsnd_AY).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    rw [lintegral_map (by fun_prop) (by fun_prop)]
    have hcongr : (∫⁻ a, edist (Prod.map id (⇑e_At) a).1 (Prod.map id (⇑e_At) a).2 ^ (2 : ℝ) ∂π) =
        ∫⁻ z, ENNReal.ofReal (‖z.1 - Aᵀ.toEuclideanLin z.2‖ ^ 2) ∂π := by
      refine lintegral_congr fun z ↦ ?_
      simp only [Prod.map, id_eq, heAt_apply, edist_dist, dist_eq_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
      norm_cast
    rw [hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  rw [hconv_lint _ hgraph_cpl, hconv_lint _ hσ]
  apply ENNReal.ofReal_le_ofReal
  have hmap_le_real :
      (∫ z, ‖z.1 - Aᵀ.toEuclideanLin z.2‖ ^ 2 ∂TauCeti.graphPlan T P) ≤
        ∫ z, ‖z.1 - Aᵀ.toEuclideanLin z.2‖ ^ 2 ∂σ := by
    rw [← hgraph_map, hconv_mapped _ hgraph_cpl, hconv_mapped _ hσ] at hle_edist
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).1 hle_edist
  have hid1 := hid_cpl _ hgraph_cpl
  have hid2 := hid_cpl _ hσ
  linarith

/-- **Multivariate Normal Case** (Corollary 18, `\eqref{opt-map-last-ex}`):
for centered multivariate normal distributions `P = \mathcal{N}_d(0, \Sigma_P)` and
`Q = \mathcal{N}_d(0, \Sigma_Q)` with positive definite covariances, invertible `A`, and quadratic
mismatch cost `c(x, y) = \|y - A x\|^2 / 2`, `multivariateNormalOptimalMap` solves LPM and
`(1 - \epsilon) \mathrm{graphPlan}(T, P)` solves RLPK. -/
theorem isLPMOptimalMap_and_isRLPKOptimalPlan_multivariateNormal
    {SigmaP SigmaQ A : Matrix ι ι ℝ} (hP : SigmaP.PosDef) (hQ : SigmaQ.PosDef) (hA : IsUnit A)
    {ε : ℝ} (hε₁ : ε < 1) :
    IsLPMOptimalMap (quadraticLinearCost A)
      (epsContamScaledLowerProb (multivariateGaussian 0 SigmaP) ε)
      (epsContamScaledLowerProb (multivariateGaussian 0 SigmaQ) ε)
      (multivariateNormalOptimalMap SigmaP SigmaQ A) ∧
    IsRLPKOptimalPlan (quadraticLinearCost A)
      (multivariateGaussian 0 SigmaP) (multivariateGaussian 0 SigmaQ) ε
      (epsContamScaledLowerProb
        (TauCeti.graphPlan (multivariateNormalOptimalMap SigmaP SigmaQ A)
          (multivariateGaussian 0 SigmaP))
        ε) := by
  have hc_meas : Measurable (quadraticLinearCost A) := by
    unfold quadraticLinearCost
    fun_prop
  have hc_nonneg : ∀ z, 0 ≤ quadraticLinearCost A z := fun _ ↦ div_nonneg (sq_nonneg _) zero_le_two
  have hT_law := hasLaw_multivariateNormalOptimalMap hP hQ hA
  have hT_meas : Measurable (multivariateNormalOptimalMap SigmaP SigmaQ A) := by
    unfold multivariateNormalOptimalMap
    fun_prop
  have hopt_cpl := isOptimalCoupling_graphPlan_multivariateNormalOptimalMap hP hQ hA
  have hrlpk :
      IsRLPKOptimalPlan (quadraticLinearCost A)
        (multivariateGaussian 0 SigmaP) (multivariateGaussian 0 SigmaQ) ε
        (epsContamScaledLowerProb
          (TauCeti.graphPlan (multivariateNormalOptimalMap SigmaP SigmaQ A)
            (multivariateGaussian 0 SigmaP)) ε) :=
    (isRLPKOptimalPlan_epsContam_iff_isOptimalCoupling _ _ hε₁ hc_nonneg hc_meas _).2 hopt_cpl
  exact ⟨isLPMOptimalMap_of_isRLPKOptimalPlan_graphPlan _ _ hε₁ hc_nonneg hc_meas
    hT_meas hT_law.map_eq hrlpk, hrlpk⟩

/-- Concrete anisotropic 2D joint-hypothesis instantiation of Corollary 18
with `\Sigma_P = \mathrm{diag}(1, 4)`, `\Sigma_Q = \mathrm{diag}(9, 16)`, `A = \mathrm{diag}(2, 3)`,
and `\epsilon = 1/2`. -/
theorem isLPMOptimalMap_multivariateNormal_anisotropic :
    let SigmaP : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 4]
    let SigmaQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(9 : ℝ), 16]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 3]
    IsLPMOptimalMap (quadraticLinearCost A)
      (epsContamScaledLowerProb (multivariateGaussian 0 SigmaP) (1 / 2))
      (epsContamScaledLowerProb (multivariateGaussian 0 SigmaQ) (1 / 2))
      (multivariateNormalOptimalMap SigmaP SigmaQ A) ∧
    IsRLPKOptimalPlan (quadraticLinearCost A)
      (multivariateGaussian 0 SigmaP) (multivariateGaussian 0 SigmaQ) (1 / 2)
      (epsContamScaledLowerProb
        (TauCeti.graphPlan (multivariateNormalOptimalMap SigmaP SigmaQ A)
          (multivariateGaussian 0 SigmaP))
        (1 / 2)) := by
  intro SigmaP SigmaQ A
  have hP : SigmaP.PosDef :=
    Matrix.PosDef.diagonal (Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩)
  have hQ : SigmaQ.PosDef :=
    Matrix.PosDef.diagonal (Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩)
  have hA : IsUnit A :=
    (Matrix.isUnit_iff_isUnit_det A).2 (Ne.isUnit (by
      simp [A, Matrix.det_diagonal, Fin.prod_univ_two]))
  exact isLPMOptimalMap_and_isRLPKOptimalPlan_multivariateNormal hP hQ hA (by norm_num)

end MultivariateNormal

/-! ### 3. Separation Between LPM and Unrestricted LPK (Remark 19) -/

section SeparationLPKandLPM

/-- **Strict gap between unrestricted LPK and LPM** (Remark 19): when
`P = \delta_0` and `Q = \mathrm{Uniform}([0, 1])` on `ℝ` with `c(x, y) = (x - y)^2` and
`\epsilon = 1/2`, unrestricted LPK has strictly smaller optimal cost (`\le 1/6`) than LPM (`\top`,
as no measurable map pushes a Dirac mass to an atomless measure). -/
theorem exists_lpkECost_lt_lpmECost :
    ∃ (P Q : Measure ℝ) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (ε : ℝ) (_ : 0 ≤ ε) (_ : ε < 1) (c : ℝ × ℝ → ℝ),
      Continuous c ∧ (∀ z, 0 ≤ c z) ∧
        lpkECost c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) <
          lpmECost c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) := by
  let P : Measure ℝ := Measure.dirac 0
  let Q : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hQ_prob : IsProbabilityMeasure Q := ⟨by simp [Q]⟩
  have hQ_noAtom : NullSingletonClass Q := ⟨fun x ↦ by
    simp only [Q, Measure.restrict_apply (MeasurableSet.singleton x)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton x)⟩
  let c : ℝ × ℝ → ℝ := fun z ↦ (z.1 - z.2) ^ 2
  have hc_cont : Continuous c := (continuous_fst.sub continuous_snd).pow 2
  have hc_nonneg : ∀ z, 0 ≤ c z := fun z ↦ sq_nonneg _
  refine ⟨P, Q, inferInstance, hQ_prob, 1 / 2, by norm_num, by norm_num, c, hc_cont, hc_nonneg, ?_⟩
  have hlpm_top :
      lpmECost c (epsContamScaledLowerProb P (1 / 2)) (epsContamScaledLowerProb Q (1 / 2)) = ⊤ := by
    rw [lpmECost_epsContam_eq P Q (by norm_num) hc_cont.measurable hc_nonneg,
      TauCeti.mongeCost_eq_top_of_measure_singleton_ne_zero (x := 0) (by simp [P]),
      ENNReal.mul_top (by norm_num)]
  have hlpk_lt_top :
      lpkECost c (epsContamScaledLowerProb P (1 / 2)) (epsContamScaledLowerProb Q (1 / 2)) < ⊤ := by
    have hprod_cpl : TauCeti.IsCoupling (P.prod Q) P Q := TauCeti.isCoupling_prod P Q
    have hprod_restr :
        IsRestrictedEpsCoupling P Q (1 / 2) (epsContamScaledLowerProb (P.prod Q) (1 / 2)) :=
      (isRestrictedEpsCoupling_iff_exists_isCoupling P Q (by norm_num) _).2
        ⟨P.prod Q, hprod_cpl, rfl⟩
    have hle1 :
        lpkECost c (epsContamScaledLowerProb P (1 / 2)) (epsContamScaledLowerProb Q (1 / 2)) ≤
          lpkPlanECost c (epsContamScaledLowerProb (P.prod Q) (1 / 2)) :=
      lpkECost_le_lpkPlanECost
        (isRestrictedEpsCoupling_imp_isJointLowerProbCoupling P Q
          (by norm_num) (by norm_num) hprod_restr)
    rw [lpkPlanECost_epsContam_eq (P.prod Q) (by norm_num) hc_nonneg hc_cont.measurable] at hle1
    have hlint_fin : (∫⁻ z, ENNReal.ofReal (c z) ∂P.prod Q) < ⊤ := by
      have hle_one : ∀ z ∈ ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1), ENNReal.ofReal (c z) ≤ 1 := by
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        rw [mem_singleton_iff] at hx
        subst hx
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        simp only [c, zero_sub, neg_sq]
        nlinarith [hy.1, hy.2]
      have hae : ∀ᵐ z ∂P.prod Q, ENNReal.ofReal (c z) ≤ 1 := by
        rw [ae_iff]
        have hsub : {z : ℝ × ℝ | ¬ ENNReal.ofReal (c z) ≤ 1} ⊆ ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1)ᶜ :=
          fun z hz hmem ↦ hz (hle_one z hmem)
        refine measure_mono_null hsub ?_
        have hcomp_eq : ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1)ᶜ =
            ({(0 : ℝ)}ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Icc (0 : ℝ) 1)ᶜ) := by
          ext ⟨x, y⟩; simp; tauto
        rw [hcomp_eq]
        refine measure_union_null ?_ ?_
        · rw [Measure.prod_prod]
          simp [P]
        · rw [Measure.prod_prod]
          simp [Q, Measure.restrict_apply measurableSet_Icc.compl]
      exact (lintegral_mono_ae hae).trans_lt (by simp)
    exact hle1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlint_fin)
  rwa [hlpm_top]

/-- **Proper inclusion `\Gamma_R(\underline{P}, \underline{Q}) \subsetneq \Gamma(\underline{P},
\underline{Q})`** (Remark 19): for every `\epsilon \in (0, 1)`, the lower
envelope of two distinct classical couplings scaled by `(1 - \epsilon)` belongs to the
unrestricted joint lower probability coupling class `\Gamma(\underline{P}, \underline{Q})`, yet
is not an `\epsilon`-contamination of any single probability measure on `\mathbb{R} \times
\mathbb{R}`. -/
theorem exists_jointLowerProbCoupling_not_restrictedEpsCoupling
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ (P Q : Measure ℝ) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (α_low : Set (ℝ × ℝ) → ℝ),
      IsJointLowerProbCoupling (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb Q ε) α_low ∧
        ¬ IsRestrictedEpsCoupling P Q ε α_low := by
  let P : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one, one_div, ENNReal.inv_two_add_inv_two]⟩
  let G₁ : Measure (ℝ × ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (0, 0) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1, 1)
  let G₂ : Measure (ℝ × ℝ) := P.prod P
  have hG₁_prob : IsProbabilityMeasure G₁ := ⟨by
    simp only [G₁, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one, one_div, ENNReal.inv_two_add_inv_two]⟩
  have hG₁_cpl : TauCeti.IsCoupling G₁ P P := by
    refine ⟨?_, ?_⟩
    · ext s hs
      simp [G₁, P, Measure.fst_apply hs, Measure.dirac_apply]
      rfl
    · ext s hs
      simp [G₁, P, Measure.snd_apply hs, Measure.dirac_apply]
      rfl
  have hG₂_cpl : TauCeti.IsCoupling G₂ P P := TauCeti.isCoupling_prod P P
  let α_low : Set (ℝ × ℝ) → ℝ := fun E ↦ (1 - ε) * min (G₁.real E) (G₂.real E)
  refine ⟨P, P, hP_prob, hP_prob, α_low, ?_, ?_⟩
  · rw [isJointLowerProbCoupling_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro E₁ E₂ _ _ hE
      exact mul_le_mul_of_nonneg_left
        (min_le_min (measureReal_mono hE) (measureReal_mono hE)) (sub_nonneg.2 hε₁.le)
    · simp [α_low]
    · refine ⟨(1 - ε) * 1, ?_⟩
      rintro _ ⟨E, _, rfl⟩
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hε₁.le)
      exact (min_le_left _ _).trans ((measureReal_mono (subset_univ E)).trans_eq probReal_univ)
    · refine ⟨BoundedCharge.ofMeasure G₁, ?_⟩
      rw [mem_core_iff]
      refine ⟨isFinitelyAdditiveProbCharge_ofMeasure G₁, fun E hE ↦ ?_⟩
      rw [BoundedCharge.ofMeasure_apply G₁ hE]
      simp only [α_low]
      have hle1 : min (G₁.real E) (G₂.real E) ≤ G₁.real E := min_le_left _ _
      have hnn : 0 ≤ G₁.real E := measureReal_nonneg
      nlinarith
    · intro A hA
      simp only [fstLowerProb_apply, α_low, epsContamScaledLowerProb_def]
      have hpreA : (Prod.fst ⁻¹' A : Set (ℝ × ℝ)) = A ×ˢ Set.univ := by ext p; simp
      have h1 : G₁.real (A ×ˢ Set.univ) = P.real A := by
        rw [Measure.real, ← hpreA, ← Measure.fst_apply hA, hG₁_cpl.fst_eq]; rfl
      have h2 : G₂.real (A ×ˢ Set.univ) = P.real A := by
        rw [Measure.real, ← hpreA, ← Measure.fst_apply hA, hG₂_cpl.fst_eq]; rfl
      rw [h1, h2, min_self]
    · intro B hB
      simp only [sndLowerProb_apply, α_low, epsContamScaledLowerProb_def]
      have hpreB : (Prod.snd ⁻¹' B : Set (ℝ × ℝ)) = Set.univ ×ˢ B := by ext p; simp
      have h1 : G₁.real (Set.univ ×ˢ B) = P.real B := by
        rw [Measure.real, ← hpreB, ← Measure.snd_apply hB, hG₁_cpl.snd_eq]; rfl
      have h2 : G₂.real (Set.univ ×ˢ B) = P.real B := by
        rw [Measure.real, ← hpreB, ← Measure.snd_apply hB, hG₂_cpl.snd_eq]; rfl
      rw [h1, h2, min_self]
  · intro hrestr
    rw [isRestrictedEpsCoupling_def] at hrestr
    rcases hrestr with ⟨G, hG_prob, heq, _, _⟩
    have hdisj : Disjoint ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) {((0 : ℝ), (1 : ℝ))} :=
      disjoint_singleton.2 (by simp)
    have hadd : α_low ({((0 : ℝ), (0 : ℝ))} ∪ {((0 : ℝ), (1 : ℝ))}) =
        α_low {((0 : ℝ), (0 : ℝ))} + α_low {((0 : ℝ), (1 : ℝ))} := by
      rw [heq]
      simp only [epsContamScaledLowerProb_def,
        measureReal_union (h₁ := measure_ne_top G _) (h₂ := measure_ne_top G _) hdisj
          (MeasurableSet.singleton _)]
      ring
    have hG₁_00 : G₁.real {((0 : ℝ), (0 : ℝ))} = 1 / 2 := by
      simp [G₁, Measure.real]
    have hG₁_01 : G₁.real {((0 : ℝ), (1 : ℝ))} = 0 := by
      simp [G₁, Measure.real]
    have hG₂_00 : G₂.real {((0 : ℝ), (0 : ℝ))} = 1 / 4 := by
      rw [Measure.real, ← singleton_prod_singleton, Measure.prod_prod]
      simp [P]
      norm_num
    have hG₂_01 : G₂.real {((0 : ℝ), (1 : ℝ))} = 1 / 4 := by
      rw [Measure.real, ← singleton_prod_singleton, Measure.prod_prod]
      simp [P]
      norm_num
    have hG₁_u : G₁.real ({((0 : ℝ), (0 : ℝ))} ∪ {((0 : ℝ), (1 : ℝ))}) = 1 / 2 := by
      rw [measureReal_union (h₁ := measure_ne_top G₁ _) (h₂ := measure_ne_top G₁ _) hdisj
        (MeasurableSet.singleton _), hG₁_00, hG₁_01, add_zero]
    have hG₂_u : G₂.real ({((0 : ℝ), (0 : ℝ))} ∪ {((0 : ℝ), (1 : ℝ))}) = 1 / 2 := by
      rw [measureReal_union (h₁ := measure_ne_top G₂ _) (h₂ := measure_ne_top G₂ _) hdisj
        (MeasurableSet.singleton _), hG₂_00, hG₂_01]
      norm_num
    simp only [α_low, hG₁_u, hG₂_u, hG₁_00, hG₂_00, hG₁_01, hG₂_01, min_self] at hadd
    have hmin1 : min (1 / 2 : ℝ) (1 / 4) = 1 / 4 := by norm_num
    have hmin2 : min (0 : ℝ) (1 / 4) = 0 := by norm_num
    rw [hmin1, hmin2] at hadd
    nlinarith

/-- **Strict separation of unrestricted LPK from both RLPK and LPM even when classical Monge and
Kantorovich coincide** (Remark 19, lines 608–612): on `Bool` with
`P = Q = \frac{1}{2}\delta_{\mathrm{false}} + \frac{1}{2}\delta_{\mathrm{true}}`, additive cost
`c(x, y) = \mathbf{1}_{x = \mathrm{true}} + \mathbf{1}_{y = \mathrm{false}}`, and `\epsilon \in
(0, 1)`, `id` solves LPM and `(1 - \epsilon) \mathrm{graphPlan}(\mathrm{id}, P)` solves RLPK with
finite coinciding optimal value `1 - \epsilon`, whereas the non-restricted lower coupling
`\underline{\alpha}^*(E) = (1 - \epsilon) \min(G_{\mathrm{id}}(E), G_{\mathrm{not}}(E))` solves
the unrestricted LPK problem (`IsLPKOptimalPlan`) with strictly smaller optimal value
`(1 - \epsilon) / 2 < 1 - \epsilon`. -/
theorem exists_isLPKOptimalPlan_lt_rlpkECost_eq_lpmECost
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (c : Bool × Bool → ℝ)
      (α_low : Set (Bool × Bool) → ℝ),
      (∀ z, 0 ≤ c z) ∧
      IsLPKOptimalPlan c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb P ε) α_low ∧
      ¬ IsRestrictedEpsCoupling P P ε α_low ∧
      IsLPMOptimalMap c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb P ε) id ∧
      IsRLPKOptimalPlan c P P ε (epsContamScaledLowerProb (TauCeti.graphPlan id P) ε) ∧
      lpkECost c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb P ε) =
        ENNReal.ofReal ((1 - ε) / 2) ∧
      rlpkECost c P P ε = ENNReal.ofReal (1 - ε) ∧
      rlpkECost c P P ε =
        lpmECost c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb P ε) ∧
      lpkECost c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb P ε) <
        rlpkECost c P P ε := by
  let P : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one, one_div, ENNReal.inv_two_add_inv_two]⟩
  let fx : Bool → ℝ := fun b ↦ if b then 1 else 0
  let fy : Bool → ℝ := fun b ↦ if b then 0 else 1
  let c : Bool × Bool → ℝ := fun z ↦ fx z.1 + fy z.2
  have hc_nn : ∀ z, 0 ≤ c z := by
    rintro ⟨x, y⟩
    cases x <;> cases y <;> simp [c, fx, fy]
  have hc_meas : Measurable c := measurable_of_finite c
  let G₁ : Measure (Bool × Bool) := TauCeti.graphPlan id P
  let G₂ : Measure (Bool × Bool) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (false, true) + (1 / 2 : ℝ≥0∞) • Measure.dirac (true, false)
  have hG₁_cpl : TauCeti.IsCoupling G₁ P P :=
    TauCeti.isCoupling_graphPlan ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hG₁_prob : IsProbabilityMeasure G₁ := hG₁_cpl.isProbabilityMeasure
  have hG₂_prob : IsProbabilityMeasure G₂ := ⟨by
    simp only [G₂, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one, one_div, ENNReal.inv_two_add_inv_two]⟩
  have hG₂_cpl : TauCeti.IsCoupling G₂ P P := by
    refine ⟨?_, ?_⟩
    · ext s hs
      simp only [G₂, P, Measure.fst_apply hs, add_apply, smul_apply,
        Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ hs, smul_eq_mul]
      by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;> simp [hf, ht]
    · ext s hs
      simp only [G₂, P, Measure.snd_apply hs, add_apply, smul_apply,
        Measure.dirac_apply' _ (measurable_snd hs), Measure.dirac_apply' _ hs, smul_eq_mul]
      by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;> simp [hf, ht, add_comm]
  have hG₁_eq :
      G₁ = (1 / 2 : ℝ≥0∞) • Measure.dirac (false, false) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (true, true) := by
    ext s hs
    rw [show G₁ = TauCeti.graphPlan id P from rfl, TauCeti.graphPlan_def,
      Measure.map_apply (measurable_of_finite _) hs]
    simp only [P, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
    by_cases hff : (false, false) ∈ s <;> by_cases htt : (true, true) ∈ s <;> simp [hff, htt]
  have hcpl_lint : ∀ G : Measure (Bool × Bool), TauCeti.IsCoupling G P P →
      (∫⁻ z, ENNReal.ofReal (c z) ∂G) = 1 := by
    intro G hG
    have : IsProbabilityMeasure G := hG.isProbabilityMeasure
    have hsplit : (fun z : Bool × Bool ↦ ENNReal.ofReal (c z)) =
        fun z ↦ ENNReal.ofReal (fx z.1) + ENNReal.ofReal (fy z.2) := by
      ext ⟨x, y⟩
      exact ENNReal.ofReal_add (by cases x <;> simp [fx]) (by cases y <;> simp [fy])
    rw [hsplit, lintegral_add_left (measurable_of_finite _)]
    have h1 : (∫⁻ z : Bool × Bool, ENNReal.ofReal (fx z.1) ∂G) = 1 / 2 := by
      have hm := hG.fst_eq
      rw [← lintegral_map (f := fun x : Bool ↦ ENNReal.ofReal (fx x))
        (measurable_of_finite _) measurable_fst]
      change (∫⁻ x, ENNReal.ofReal (fx x) ∂G.fst) = 1 / 2
      rw [hm]
      simp [P, fx, lintegral_dirac' _ (measurable_of_finite _)]
    have h2 : (∫⁻ z : Bool × Bool, ENNReal.ofReal (fy z.2) ∂G) = 1 / 2 := by
      have hm := hG.snd_eq
      rw [← lintegral_map (f := fun y : Bool ↦ ENNReal.ofReal (fy y))
        (measurable_of_finite _) measurable_snd]
      change (∫⁻ y, ENNReal.ofReal (fy y) ∂G.snd) = 1 / 2
      rw [hm]
      simp [P, fy, lintegral_dirac' _ (measurable_of_finite _)]
    rw [h1, h2, one_div, ENNReal.inv_two_add_inv_two]
  have htc_eq : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) P P = 1 := by
    rw [TauCeti.transportCost_def]
    refine le_antisymm ?_ ?_
    · exact (iInf₂_le G₁ hG₁_cpl).trans_eq (hcpl_lint G₁ hG₁_cpl)
    · exact le_iInf₂ fun G hG ↦ (hcpl_lint G hG).ge
  have hG₁_opt : TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z)) G₁ P P :=
    ⟨hG₁_cpl, (hcpl_lint G₁ hG₁_cpl).trans htc_eq.symm⟩
  have hrlpk_opt :
      IsRLPKOptimalPlan c P P ε (epsContamScaledLowerProb G₁ ε) :=
    (isRLPKOptimalPlan_epsContam_iff_isOptimalCoupling P P hε₁ hc_nn hc_meas G₁).2 hG₁_opt
  have hlpm_opt :
      IsLPMOptimalMap c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb P ε) id :=
    isLPMOptimalMap_of_isRLPKOptimalPlan_graphPlan P P hε₁ hc_nn hc_meas
      measurable_id Measure.map_id hrlpk_opt
  have hrlpk_eq_lpm :
      rlpkECost c P P ε =
        lpmECost c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb P ε) :=
    rlpkECost_eq_lpmECost_of_isRLPKOptimalPlan_graphPlan P P hε₁ hc_nn hc_meas
      measurable_id Measure.map_id hrlpk_opt
  have hrlpk_val : rlpkECost c P P ε = ENNReal.ofReal (1 - ε) := by
    rw [rlpkECost_eq_mul_transportCost P P hε₁ hc_nn hc_meas, htc_eq, mul_one]
  let α_low : Set (Bool × Bool) → ℝ := fun E ↦ (1 - ε) * min (G₁.real E) (G₂.real E)
  have hα_cpl :
      IsJointLowerProbCoupling (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb P ε)
        α_low := by
    rw [isJointLowerProbCoupling_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro E₁ E₂ _ _ hE
      exact mul_le_mul_of_nonneg_left
        (min_le_min (measureReal_mono hE) (measureReal_mono hE)) (sub_nonneg.2 hε₁.le)
    · simp [α_low]
    · refine ⟨(1 - ε) * 1, ?_⟩
      rintro _ ⟨E, _, rfl⟩
      exact mul_le_mul_of_nonneg_left
        ((min_le_left _ _).trans ((measureReal_mono (subset_univ E)).trans_eq probReal_univ))
        (sub_nonneg.2 hε₁.le)
    · refine ⟨BoundedCharge.ofMeasure G₁, mem_core_iff.2 ⟨isFinitelyAdditiveProbCharge_ofMeasure G₁,
        fun E hE ↦ ?_⟩⟩
      rw [BoundedCharge.ofMeasure_apply G₁ hE]
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.2 hε₁.le)).trans
        (mul_le_of_le_one_left measureReal_nonneg (by linarith))
    · intro A hA
      simp only [fstLowerProb_apply, α_low, epsContamScaledLowerProb_def]
      have hpreA : (Prod.fst ⁻¹' A : Set (Bool × Bool)) = A ×ˢ Set.univ := by ext p; simp
      have h1 : G₁.real (A ×ˢ Set.univ) = P.real A := by
        rw [Measure.real, ← hpreA, ← Measure.fst_apply hA, hG₁_cpl.fst_eq]; rfl
      have h2 : G₂.real (A ×ˢ Set.univ) = P.real A := by
        rw [Measure.real, ← hpreA, ← Measure.fst_apply hA, hG₂_cpl.fst_eq]; rfl
      rw [h1, h2, min_self]
    · intro B hB
      simp only [sndLowerProb_apply, α_low, epsContamScaledLowerProb_def]
      have hpreB : (Prod.snd ⁻¹' B : Set (Bool × Bool)) = Set.univ ×ˢ B := by ext p; simp
      have h1 : G₁.real (Set.univ ×ˢ B) = P.real B := by
        rw [Measure.real, ← hpreB, ← Measure.snd_apply hB, hG₁_cpl.snd_eq]; rfl
      have h2 : G₂.real (Set.univ ×ˢ B) = P.real B := by
        rw [Measure.real, ← hpreB, ← Measure.snd_apply hB, hG₂_cpl.snd_eq]; rfl
      rw [h1, h2, min_self]
  have hα_not_restr : ¬ IsRestrictedEpsCoupling P P ε α_low := by
    intro hrestr
    rcases isRestrictedEpsCoupling_def P P ε α_low ▸ hrestr with ⟨G, hG_prob, heq, _, _⟩
    have hdisj : Disjoint ({(false, false)} : Set (Bool × Bool)) {(false, true)} :=
      disjoint_singleton.2 (by decide)
    have hadd : α_low ({(false, false)} ∪ {(false, true)}) =
        α_low {(false, false)} + α_low {(false, true)} := by
      rw [heq]
      simp only [epsContamScaledLowerProb_def,
        measureReal_union (h₁ := measure_ne_top G _) (h₂ := measure_ne_top G _) hdisj
          (MeasurableSet.singleton _)]
      ring
    have hG₁_ff : G₁.real {(false, false)} = 1 / 2 := by simp [hG₁_eq, Measure.real]
    have hG₁_ft : G₁.real {(false, true)} = 0 := by simp [hG₁_eq, Measure.real]
    have hG₂_ff : G₂.real {(false, false)} = 0 := by simp [G₂, Measure.real]
    have hG₂_ft : G₂.real {(false, true)} = 1 / 2 := by simp [G₂, Measure.real]
    have hG₁_u : G₁.real ({(false, false)} ∪ {(false, true)}) = 1 / 2 := by
      rw [measureReal_union (h₁ := measure_ne_top G₁ _) (h₂ := measure_ne_top G₁ _) hdisj
        (MeasurableSet.singleton _), hG₁_ff, hG₁_ft, add_zero]
    have hG₂_u : G₂.real ({(false, false)} ∪ {(false, true)}) = 1 / 2 := by
      rw [measureReal_union (h₁ := measure_ne_top G₂ _) (h₂ := measure_ne_top G₂ _) hdisj
        (MeasurableSet.singleton _), hG₂_ff, hG₂_ft, zero_add]
    simp only [α_low, hG₁_u, hG₂_u, hG₁_ff, hG₂_ff, hG₁_ft, hG₂_ft, min_self] at hadd
    have hm1 : min (1 / 2 : ℝ) 0 = 0 := by norm_num
    have hm2 : min (0 : ℝ) (1 / 2) = 0 := by norm_num
    rw [hm1, hm2] at hadd
    nlinarith
  have hα_cost : lpkPlanECost c α_low = ENNReal.ofReal ((1 - ε) / 2) := by
    rw [lpkPlanECost_def]
    have hmono_α : ∀ E₁ E₂, MeasurableSet E₁ → MeasurableSet E₂ → E₁ ⊆ E₂ →
        α_low E₁ ≤ α_low E₂ := (isJointLowerProbCoupling_iff.1 hα_cpl).1
    have hcongr :
        EqOn (fun t : ℝ ↦ ENNReal.ofReal (innerLowerProb α_low {z | t ≤ c z}))
          ((Ioc (0 : ℝ) 1).indicator fun _ ↦ ENNReal.ofReal ((1 - ε) / 2)) (Ioi (0 : ℝ)) := by
      intro t (ht0 : 0 < t)
      dsimp only
      rw [innerLowerProb_eq_of_measurable hmono_α (MeasurableSet.of_discrete)]
      by_cases ht1 : t ≤ 1
      · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht0, ht1⟩)]
        have hset : {z : Bool × Bool | t ≤ c z} = {(false, true)}ᶜ := by
          ext ⟨x, y⟩
          cases x <;> cases y <;> simp [c, fx, fy] <;> linarith
        rw [hset]
        have hG₁_c : G₁.real ({(false, true)}ᶜ) = 1 := by
          rw [measureReal_compl (MeasurableSet.singleton _), probReal_univ]
          simp [hG₁_eq, Measure.real]
        have hG₂_c : G₂.real ({(false, true)}ᶜ) = 1 / 2 := by
          rw [measureReal_compl (MeasurableSet.singleton _), probReal_univ]
          simp [G₂, Measure.real]
          norm_num
        simp only [α_low, hG₁_c, hG₂_c]
        have hm : min (1 : ℝ) (1 / 2) = 1 / 2 := by norm_num
        rw [hm]
        ring_nf
      · rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h ↦ ht1 h.2)]
        have hsub : {z : Bool × Bool | t ≤ c z} ⊆ {(true, false)} := by
          rintro ⟨x, y⟩ hz
          simp only [mem_ofPred_eq, mem_singleton_iff] at hz ⊢
          cases x <;> cases y <;> simp [c, fx, fy] at hz ⊢ <;> linarith
        have hle0 : α_low {z : Bool × Bool | t ≤ c z} ≤ 0 := by
          calc α_low {z : Bool × Bool | t ≤ c z}
              ≤ α_low {(true, false)} :=
                hmono_α _ _ MeasurableSet.of_discrete MeasurableSet.of_discrete hsub
            _ = 0 := by
                have hG₁_tf : G₁.real {(true, false)} = 0 := by simp [hG₁_eq, Measure.real]
                have hG₂_nn : 0 ≤ G₂.real {(true, false)} := measureReal_nonneg
                simp only [α_low, hG₁_tf, min_eq_left hG₂_nn, mul_zero]
        exact ENNReal.ofReal_eq_zero.2 hle0
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      setLIntegral_indicator measurableSet_Ioc, lintegral_const,
      Measure.restrict_apply_univ, Ioc_inter_Ioi, max_self,
      Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
  have hlb_all : ∀ β_low,
      IsJointLowerProbCoupling (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb P ε)
        β_low →
      ENNReal.ofReal ((1 - ε) / 2) ≤ lpkPlanECost c β_low := by
    intro β_low hβ
    obtain ⟨hβ_mono, _, _, _, hβ_fst, _⟩ := isJointLowerProbCoupling_iff.1 hβ
    rw [lpkPlanECost_def]
    have hdom :
        ((Ioc (0 : ℝ) 1).indicator fun _ ↦ ENNReal.ofReal ((1 - ε) / 2)) ≤ᶠ[ae
          (volume.restrict (Ioi (0 : ℝ)))]
        fun t ↦ ENNReal.ofReal (innerLowerProb β_low {z | t ≤ c z}) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t)
      rw [innerLowerProb_eq_of_measurable hβ_mono MeasurableSet.of_discrete]
      by_cases ht1 : t ≤ 1
      · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht0, ht1⟩)]
        apply ENNReal.ofReal_le_ofReal
        have hsub : ({true} ×ˢ Set.univ : Set (Bool × Bool)) ⊆ {z | t ≤ c z} := by
          rintro ⟨x, y⟩ ⟨hx, _⟩
          rw [mem_singleton_iff] at hx
          subst hx
          cases y <;> simp [c, fx, fy] <;> linarith
        have hmarg := hβ_fst {true} MeasurableSet.of_discrete
        have hP_true : P.real {true} = 1 / 2 := by simp [P, Measure.real]
        rw [fstLowerProb_apply, epsContamScaledLowerProb_def, hP_true] at hmarg
        calc (1 - ε) / 2 = (1 - ε) * (1 / 2) := by ring
          _ = β_low ({true} ×ˢ Set.univ) := hmarg.symm
          _ ≤ β_low {z | t ≤ c z} :=
              hβ_mono _ _ MeasurableSet.of_discrete MeasurableSet.of_discrete hsub
      · rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h ↦ ht1 h.2)]
        exact zero_le
    calc ENNReal.ofReal ((1 - ε) / 2)
        = ∫⁻ t in Ioi (0 : ℝ),
            ((Ioc (0 : ℝ) 1).indicator fun _ ↦ ENNReal.ofReal ((1 - ε) / 2)) t := by
            rw [setLIntegral_indicator measurableSet_Ioc, lintegral_const,
              Measure.restrict_apply_univ, Ioc_inter_Ioi, max_self,
              Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (innerLowerProb β_low {z | t ≤ c z}) :=
            lintegral_mono_ae hdom
  have hα_lpk_opt :
      IsLPKOptimalPlan c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb P ε) α_low :=
    isLPKOptimalPlan_iff.2 ⟨hα_cpl, fun β_low hβ ↦ hα_cost.trans_le (hlb_all β_low hβ)⟩
  have hlpk_val :
      lpkECost c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb P ε) =
        ENNReal.ofReal ((1 - ε) / 2) := by
    refine le_antisymm ((lpkECost_le_lpkPlanECost hα_cpl).trans_eq hα_cost) ?_
    rw [lpkECost_def]
    exact le_iInf₂ hlb_all
  have hlpk_lt :
      lpkECost c (epsContamScaledLowerProb P ε) (epsContamScaledLowerProb P ε) <
        rlpkECost c P P ε := by
    rw [hlpk_val, hrlpk_val]
    exact ENNReal.ofReal_lt_ofReal_iff (sub_pos.2 hε₁) |>.2 (by linarith)
  exact ⟨P, hP_prob, c, α_low, hc_nn, hα_lpk_opt, hα_not_restr, hlpm_opt, hrlpk_opt,
    hlpk_val, hrlpk_val, hrlpk_eq_lpm, hlpk_lt⟩

end SeparationLPKandLPM

end

end Papers.arxiv_2410_03267
