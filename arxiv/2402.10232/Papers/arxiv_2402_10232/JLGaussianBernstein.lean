module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Simple, unified analysis of
   Johnson-Lindenstrauss with applications", arXiv:2402.10232 (v1),
   https://arxiv.org/abs/2402.10232. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10232.Defs
public import Papers.arxiv_2402_10232.BetaSphere
public import Papers.arxiv_2402_10232.HansonWright

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Gaussian and Bernstein Sub-Gaussian JL Constructions for `arXiv:2402.10232v1`

Formalizes the Gaussian Johnson–Lindenstrauss construction, Bernstein and sub-exponential
sub-Gaussian JL conditions and theorem, and Gaussian/non-tautology witnesses in Yingru Li,
*"Simple, unified analysis of Johnson-Lindenstrauss with applications"* (`arXiv:2402.10232v1`):

1. **Gaussian JL (`prop:djl-gaussian`)**: `gaussianJLMatrixMeasure_diag_tail_le` and
   `gaussianJLMatrixMeasure_isGeometryPreserving` with literal `m ≥ 8 (1 + 2 √2)² ε⁻² log(2 / δ)`.
2. **Bernstein and sub-exponential sub-Gaussian JL (`def:bernstein`, `sections/jl.tex:231-236`)**:
   `IsRepairedBernsteinJL` and `IsSubExponentialJL` instances (`gaussianJL_*`,
   `unitNormSubgaussian_*`, `binaryJL_*`, `sphericalJL_*`), literal `gaussianJL_isBernsteinJL`
   (for `5 ≤ m`), `IsRepairedBernsteinJL.isSubExponentialJL`,
   `subExponentialJL_isGeometryPreserving`, `repairedBernsteinJL_isGeometryPreserving`, and
   `gaussianJL_isGeometryPreserving_via_subExponentialJL`.
3. **Witnesses**: `gaussianJLMatrixMeasure_witness_1536_4` at `ε = 1 / 2`, `δ = 1 / 4`, `n = 4`,
   and `not_isGeometryPreserving_dirac_zero`.

## Source correspondence
* `sections/jl.tex`: `\label{prop:djl-gaussian}`,
  `\label{def:bernstein}`, lines 231–236.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Finset
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2402_10232

/-! ### 1. Common Measurability, Pushforward, and Scalar Helpers -/

section Helpers

private lemma aemeasurable_of_isSubgaussianVecK {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin m)} {σ : ℝ≥0}
    (hX : IsSubgaussianVecK X σ P) : AEMeasurable X P :=
  (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp_aemeasurable <|
    aemeasurable_pi_iff.mpr fun j ↦ (hX.hasSubgaussianMGF_coord_euclideanSpace j).aemeasurable

private lemma isSubgaussianVecK_comp_measurePreserving {Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω}
    {ν : Measure Ω'} {f : Ω → Ω'} (hf : MeasurePreserving f P ν) {g : Ω' → E} {K : ℝ≥0}
    (hg : IsSubgaussianVecK g K ν) : IsSubgaussianVecK (fun ω ↦ g (f ω)) K P := by
  change ProbabilityTheory.IsSubgaussianVec (fun ω ↦ g (f ω)) (K ^ 2) P
  rw [isSubgaussianVec_iff]
  exact fun u ↦ (hf.map_eq ▸ hg.hasSubgaussianMGF_inner u).of_map (Y := f)
    hf.measurable.aemeasurable

private lemma continuous_jlProjApply_norm_sq {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Continuous fun M : Matrix (Fin m) (Fin n) ℝ ↦ ‖jlProjApply M x‖ ^ 2 := by
  rw [show (fun M : Matrix (Fin m) (Fin n) ℝ ↦ ‖jlProjApply M x‖ ^ 2) =
      fun M ↦ ∑ k : Fin m, (∑ i : Fin n, M k i * x i) ^ 2 by
    funext M; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]
  fun_prop

private lemma measurableSet_abs_jlProjApply_sub_ge {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    MeasurableSet {M : Matrix (Fin m) (Fin n) ℝ | c ≤ |‖jlProjApply M x‖ ^ 2 - ‖x‖ ^ 2|} :=
  (isClosed_le continuous_const
    (continuous_abs.comp ((continuous_jlProjApply_norm_sq x).sub continuous_const))).measurableSet

private lemma isGeometryPreserving_of_forall_nonzero_abs_ge_le {m n : ℕ}
    {D : Measure (Matrix (Fin m) (Fin n) ℝ)} [IsProbabilityMeasure D] {ε δ : ℝ}
    (hδ : 0 ≤ δ) (hbad : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      D.real {M | ε * ‖x‖ ^ 2 ≤ |‖jlProjApply M x‖ ^ 2 - ‖x‖ ^ 2|} ≤ δ) :
    IsGeometryPreserving D ε δ := by
  rw [isGeometryPreserving_iff_bad_le]
  refine ⟨inferInstance, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    rw [show {M : Matrix (Fin m) (Fin n) ℝ | ‖jlProjApply M 0‖ ^ 2 < (1 - ε) * ‖(0 :
        EuclideanSpace ℝ (Fin n))‖ ^ 2 ∨ (1 + ε) * ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 <
        ‖jlProjApply M 0‖ ^ 2} = ∅ by ext M; simp, measureReal_empty]
    exact hδ
  · refine (measureReal_mono (fun M hM ↦ ?_) (measure_ne_top D _)).trans (hbad x hx)
    simp only [Set.mem_ofPred_eq] at hM ⊢
    rcases hM with h | h <;> [exact le_abs.mpr (Or.inr (by linarith));
      exact le_abs.mpr (Or.inl (by linarith))]

private lemma log_two_div_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 0 < Real.log (2 / δ) :=
  Real.log_pos ((one_lt_div hδ0).mpr (by linarith))

private lemma two_exp_neg_log_le {δ : ℝ} (hδ0 : 0 < δ) (t : ℝ)
    (ht : Real.log (2 / δ) ≤ t) : 2 * Real.exp (-t) ≤ δ := by
  calc 2 * Real.exp (-t) ≤ 2 * Real.exp (-Real.log (2 / δ)) := by gcongr
    _ = 2 * (2 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    _ = δ := by field_simp

private lemma four_exp_neg_two_log_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (t : ℝ)
    (ht : 2 * Real.log (2 / δ) ≤ t) : 4 * Real.exp (-t) ≤ δ := by
  calc 4 * Real.exp (-t) ≤ 4 * Real.exp (-(2 * Real.log (2 / δ))) := by gcongr
    _ = 4 * ((2 / δ) ^ 2)⁻¹ := by
        rw [Real.exp_neg, show (2 : ℝ) * Real.log (2 / δ) = ((2 : ℕ) : ℝ) * Real.log (2 / δ) by
          norm_num, Real.exp_nat_mul, Real.exp_log (by positivity)]
    _ = δ ^ 2 := by field_simp; ring
    _ ≤ δ := by nlinarith

private lemma rankOne_hdhw_tail_le {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} (hm : 1 ≤ m)
    {P : Measure Ω} {z : Fin n → Ω → EuclideanSpace ℝ (Fin m)} (hindep : iIndepFun z P)
    (hsub : ∀ i : Fin n, IsSubgaussianVecK (z i) ⟨1 / Real.sqrt m, by positivity⟩ P)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε * ‖x‖ ^ 2 ≤
        |vecQuadFormOffDiag (Matrix.vecMulVec x.ofLp x.ofLp) (fun i ↦ z i ω)|} ≤
      2 * Real.exp (-(m : ℝ) * min (ε ^ 2 / 16) (ε / 4)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let K : ℝ≥0 := ⟨1 / Real.sqrt m, by positivity⟩
  have hK2 : (K : ℝ) ^ 2 = (m : ℝ)⁻¹ := by
    change (1 / Real.sqrt m) ^ 2 = (m : ℝ)⁻¹; rw [div_pow, one_pow, Real.sq_sqrt hm0.le, one_div]
  have hK4 : (K : ℝ) ^ 4 = ((m : ℝ) ^ 2)⁻¹ := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hK2, inv_pow]
  have h16 := measureReal_abs_vecQuadFormOffDiag_vecMulVec_ge_le hindep hsub
    (Kmax := K) (fun _ ↦ le_rfl) x (t := ε * ‖x‖ ^ 2) (by positivity)
  rwa [show (ε * ‖x‖ ^ 2) ^ 2 / (16 * (m : ℝ) * (K : ℝ) ^ 4 * ‖x‖ ^ 4) = (m : ℝ) * (ε ^ 2 / 16) by
      rw [hK4]; field_simp [hm0.ne', hx0.ne'],
    show (ε * ‖x‖ ^ 2) / (4 * (K : ℝ) ^ 2 * ‖x‖ ^ 2) = (m : ℝ) * (ε / 4) by
      rw [hK2]; field_simp [hm0.ne', hx0.ne'],
    ← mul_min_of_nonneg _ _ hm0.le, ← neg_mul] at h16

private lemma sum_sq_sq_le_norm_pow_four {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ‖x i ^ 2‖ ^ 2) ≤ ‖x‖ ^ 4 := by
  have hsq : ‖x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
  simp only [Real.norm_eq_abs, abs_pow, sq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)

private lemma norm_sq_coord_le_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ‖x i ^ 2‖ ≤ ‖x‖ ^ 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
  simpa [Real.norm_eq_abs, sq_abs] using
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)

private lemma isGeometryPreserving_of_split_tails {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (hm : 1 ≤ m) {P : Measure Ω} {z : Fin n → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun z P)
    (hsub : ∀ i : Fin n, IsSubgaussianVecK (z i) ⟨1 / Real.sqrt m, by positivity⟩ P)
    {ε δ ε₁ ε₂ B : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε12 : ε₁ + ε₂ = ε)
    (hε1_nn : 0 ≤ ε₁) (hmin : ε₁ ^ 2 / 16 ≤ ε₁ / 4) (hB_off : B ≤ (m : ℝ) * (ε₁ ^ 2 / 16))
    (hB_log : 2 * Real.log (2 / δ) ≤ B)
    (hdiag : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      P.real {ω | ε₂ * ‖x‖ ^ 2 ≤ |∑ i : Fin n, x i ^ 2 * (‖z i ω‖ ^ 2 - 1)|} ≤
        2 * Real.exp (-B)) :
    IsGeometryPreserving (P.map (fun ω ↦ matrixOfColumns (fun i ↦ z i ω))) ε δ := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hae : AEMeasurable (fun ω ↦ matrixOfColumns (fun i ↦ z i ω)) P :=
    (measurable_matrixOfColumns m n).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_of_isSubgaussianVecK (hsub i))
  have : IsProbabilityMeasure (P.map (fun ω ↦ matrixOfColumns (fun i ↦ z i ω))) :=
    (Measure.isProbabilityMeasure_map_iff hae).2 inferInstance
  refine isGeometryPreserving_of_forall_nonzero_abs_ge_le hδ0.le fun x hx ↦ ?_
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hae
    (measurableSet_abs_jlProjApply_sub_ge x (ε * ‖x‖ ^ 2)), ← measureReal_def]
  have hsub_union : ((fun ω ↦ matrixOfColumns (fun i ↦ z i ω)) ⁻¹'
      {M | ε * ‖x‖ ^ 2 ≤ |‖jlProjApply M x‖ ^ 2 - ‖x‖ ^ 2|}) ⊆
      {ω | ε₁ * ‖x‖ ^ 2 ≤ |vecQuadFormOffDiag (Matrix.vecMulVec x.ofLp x.ofLp) (fun i ↦ z i ω)|} ∪
        {ω | ε₂ * ‖x‖ ^ 2 ≤ |∑ i : Fin n, x i ^ 2 * (‖z i ω‖ ^ 2 - 1)|} := by
    intro ω hω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hcon; push Not at hcon
    rw [norm_sq_jlProjApply_sub_norm_sq (fun i ↦ z i ω) x, ← hε12, add_mul] at hω
    linarith [abs_add_le (vecQuadFormOffDiag (Matrix.vecMulVec x.ofLp x.ofLp) (fun i ↦ z i ω))
      (∑ i : Fin n, x i ^ 2 * (‖z i ω‖ ^ 2 - 1))]
  have hoff := rankOne_hdhw_tail_le hm hindep hsub hx hε1_nn
  rw [min_eq_left hmin] at hoff
  have hoff_B : P.real {ω | ε₁ * ‖x‖ ^ 2 ≤
      |vecQuadFormOffDiag (Matrix.vecMulVec x.ofLp x.ofLp) (fun i ↦ z i ω)|} ≤
      2 * Real.exp (-B) :=
    hoff.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two)
  calc P.real ((fun ω ↦ matrixOfColumns (fun i ↦ z i ω)) ⁻¹'
        {M | ε * ‖x‖ ^ 2 ≤ |‖jlProjApply M x‖ ^ 2 - ‖x‖ ^ 2|})
      ≤ P.real ({ω | ε₁ * ‖x‖ ^ 2 ≤
            |vecQuadFormOffDiag (Matrix.vecMulVec x.ofLp x.ofLp) (fun i ↦ z i ω)|} ∪
          {ω | ε₂ * ‖x‖ ^ 2 ≤ |∑ i : Fin n, x i ^ 2 * (‖z i ω‖ ^ 2 - 1)|}) :=
        measureReal_mono hsub_union (measure_ne_top _ _)
    _ ≤ _ + _ := measureReal_union_le _ _
    _ ≤ 4 * Real.exp (-B) := by linarith [hdiag x hx]
    _ ≤ δ := four_exp_neg_two_log_le hδ0 hδ1 _ hB_log

end Helpers

/-! ### 4. Gaussian JL (`prop:djl-gaussian`) -/

section GaussianJL

private noncomputable def gaussianColSpaceMeasure (m n : ℕ) : Measure (Fin n → Fin m → ℝ) :=
  Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 1

private lemma measurePreserving_transpose_jlGaussianMatrixMeasure (m n : ℕ) :
    MeasurePreserving (fun (G : Fin m → Fin n → ℝ) i k ↦ G k i)
      (jlGaussianMatrixMeasure m n) (gaussianColSpaceMeasure m n) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let sw : ((i : Fin n) × Fin m) ≃ ((k : Fin m) × Fin n) :=
    (Equiv.sigmaEquivProd (Fin n) (Fin m)).trans
      ((Equiv.prodComm (Fin n) (Fin m)).trans (Equiv.sigmaEquivProd (Fin m) (Fin n)).symm)
  have h1 : MeasurePreserving (MeasurableEquiv.piCurry (fun (_ : Fin m) (_ : Fin n) ↦ ℝ)).symm
      (jlGaussianMatrixMeasure m n) (Measure.pi fun _ : (k : Fin m) × Fin n ↦ γ) := by
    rw [jlGaussianMatrixMeasure_def]
    exact (TauCeti.measurePreserving_piCurry (fun (_ : Fin m) (_ : Fin n) ↦ γ)).symm
  have h2 := (measurePreserving_piCongrLeft (fun _ : (k : Fin m) × Fin n ↦ γ) sw).symm
    (MeasurableEquiv.piCongrLeft (fun _ : (k : Fin m) × Fin n ↦ ℝ) sw)
  have h3 := TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin m) ↦ γ)
  convert (h3.comp h2).comp h1 using 1
  · ext G i k
    have hpi (f : ∀ p : (k : Fin m) × Fin n, ℝ) (q : (i : Fin n) × Fin m) :
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) sw).symm f q = f (sw q) :=
      Equiv.piCongrLeft_symm_apply (fun _ ↦ ℝ) sw f q
    change G k i = ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) sw).symm
      ((MeasurableEquiv.piCurry fun _ _ ↦ ℝ).symm G)) ⟨i, k⟩
    rw [MeasurableEquiv.coe_piCurry_symm, hpi]; simp [sw]; rfl
  · rfl

private lemma gaussianJL_col_iIndepFun_subgaussian (m n : ℕ) :
    let P := jlGaussianMatrixMeasure m n
    let z : Fin n → (Fin m → Fin n → ℝ) → EuclideanSpace ℝ (Fin m) :=
      fun i G ↦ WithLp.toLp 2 (fun k ↦ (1 / Real.sqrt m) * G k i)
    IsProbabilityMeasure P ∧ iIndepFun z P ∧
      ∀ i : Fin n, IsSubgaussianVecK (z i) ⟨1 / Real.sqrt m, by positivity⟩ P := by
  dsimp only
  let rowLaw : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  have : IsProbabilityMeasure (gaussianColSpaceMeasure m n) := by
    dsimp [gaussianColSpaceMeasure]; infer_instance
  have hmp := measurePreserving_transpose_jlGaussianMatrixMeasure m n
  let X : Fin n → (Fin n → Fin m → ℝ) → EuclideanSpace ℝ (Fin m) :=
    fun i H ↦ WithLp.toLp 2 fun k ↦ (1 / Real.sqrt m) * H i k
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun k ↦ measurable_const.mul ((measurable_pi_apply k).comp
        (measurable_pi_apply i)))
  have hX_ind : iIndepFun X (gaussianColSpaceMeasure m n) :=
    iIndepFun_pi (X := fun (_ : Fin n) (v : Fin m → ℝ) ↦
        WithLp.toLp 2 (fun k : Fin m ↦ (1 / Real.sqrt m) * v k))
      fun _ ↦ ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun k ↦ measurable_const.mul (measurable_pi_apply k))).aemeasurable
  have hindep : iIndepFun (fun i (G : Fin m → Fin n → ℝ) ↦ X i (fun j k ↦ G k j))
      (jlGaussianMatrixMeasure m n) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map
      (f := fun i (G : Fin m → Fin n → ℝ) ↦ X i (fun j k ↦ G k j))
      fun i ↦ ((hX_meas i).comp hmp.measurable).aemeasurable]
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable] at hX_ind
    have hmap_all : (jlGaussianMatrixMeasure m n).map (fun G i ↦ X i (fun j k ↦ G k j)) =
        (gaussianColSpaceMeasure m n).map (fun H i ↦ X i H) := by
      rw [← hmp.map_eq, Measure.map_map (measurable_pi_iff.mpr hX_meas) hmp.measurable]; rfl
    have hmap_i (i : Fin n) : (jlGaussianMatrixMeasure m n).map (fun G ↦ X i (fun j k ↦ G k j)) =
        (gaussianColSpaceMeasure m n).map (X i) := by
      rw [← hmp.map_eq, Measure.map_map (hX_meas i) hmp.measurable]; rfl
    simpa only [hmap_all, hmap_i] using hX_ind
  have hvec1 : IsSubgaussianVecK (fun v : Fin m → ℝ ↦ WithLp.toLp 2 v) 1 rowLaw := by
    change ProbabilityTheory.IsSubgaussianVec _ ((1 : ℝ≥0) ^ 2) rowLaw; rw [one_pow]
    exact isSubgaussianVec_euclideanSpace_of_iIndepFun
      (iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id)
      fun k ↦ hasSubgaussianMGF_of_hasLaw_gaussianReal ⟨(measurable_pi_apply k).aemeasurable,
        (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) k).map_eq⟩
  have hvec : IsSubgaussianVecK (fun v : Fin m → ℝ ↦
      WithLp.toLp 2 (fun k ↦ (1 / Real.sqrt m) * v k)) ⟨1 / Real.sqrt m, by positivity⟩ rowLaw := by
    let K : ℝ≥0 := ⟨1 / Real.sqrt m, by positivity⟩
    have hc : (‖1 / Real.sqrt m‖₊ ^ 2 * (1 : ℝ≥0) ^ 2 : ℝ≥0) = K ^ 2 := by
      apply Subtype.ext; change ‖1 / Real.sqrt m‖ ^ 2 * (1 : ℝ) ^ 2 = (1 / Real.sqrt m) ^ 2
      rw [Real.norm_of_nonneg (by positivity), one_pow, mul_one]
    change ProbabilityTheory.IsSubgaussianVec _ (K ^ 2) rowLaw; rw [← hc]
    exact (hvec1.const_smul (1 / Real.sqrt m)).congr (.of_forall fun v ↦ by ext k; simp)
  exact ⟨inferInstance, hindep, fun i ↦ isSubgaussianVecK_comp_measurePreserving hmp
    (isSubgaussianVecK_comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ rowLaw) i)
      hvec)⟩

private lemma hasTwoSidedSubGammaMGF_gaussianJL_sq_sub_one (m n : ℕ) (hm : 1 ≤ m) (i : Fin n) :
    HasTwoSidedSubGammaMGF (fun G : Fin m → Fin n → ℝ ↦
      ‖WithLp.toLp 2 (fun k : Fin m ↦ (1 / Real.sqrt m) * G k i)‖ ^ 2 - 1)
      ⟨2 / (m : ℝ), by positivity⟩ ⟨2 / (m : ℝ), by positivity⟩
      (jlGaussianMatrixMeasure m n) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let rowLaw : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  have hrow := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian
    (iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id)
    (fun k : Fin m ↦ ⟨(measurable_pi_apply k).aemeasurable,
      (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) k).map_eq⟩)
  have hmp : MeasurePreserving (fun (G : Fin m → Fin n → ℝ) j k ↦ G k j)
      (jlGaussianMatrixMeasure m n) (Measure.pi fun _ : Fin n ↦ rowLaw) :=
    measurePreserving_transpose_jlGaussianMatrixMeasure m n
  have hchi : HasLaw (fun G : Fin m → Fin n → ℝ ↦ ∑ k : Fin m, G k i ^ 2)
      (TauCeti.Probability.chiSquaredMeasure m) (jlGaussianMatrixMeasure m n) := by
    rw [show (m : ℝ) = ((Fintype.card (Fin m) : ℕ) : ℝ) by simp]
    exact hrow.comp ((measurePreserving_eval (fun _ : Fin n ↦ rowLaw) i).hasLaw.comp hmp.hasLaw)
  have hsg : HasTwoSidedSubGammaMGF (fun G : Fin m → Fin n → ℝ ↦
      (∑ k : Fin m, G k i ^ 2) - (m : ℝ)) (2 * (m : ℝ≥0)) 2 (jlGaussianMatrixMeasure m n) := by
    have h1 := hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure (m : ℝ≥0)
    simp only [NNReal.coe_natCast] at h1; rw [← hchi.map_eq] at h1
    exact h1.of_map hchi.aemeasurable
  let c0 : ℝ≥0 := ⟨2 / (m : ℝ), by positivity⟩
  have hv : ‖1 / (m : ℝ)‖₊ ^ 2 * (2 * (m : ℝ≥0)) = c0 := by
    apply Subtype.ext; change ‖1 / (m : ℝ)‖ ^ 2 * (2 * (m : ℝ)) = 2 / (m : ℝ)
    rw [Real.norm_of_nonneg (by positivity)]; field_simp [hm0.ne']
  have hc : ‖1 / (m : ℝ)‖₊ * 2 = c0 := by
    apply Subtype.ext; change ‖1 / (m : ℝ)‖ * 2 = 2 / (m : ℝ)
    rw [Real.norm_of_nonneg (by positivity)]; ring
  have hsg' := hsg.const_mul (1 / (m : ℝ))
  rw [hv, hc] at hsg'
  refine hsg'.congr (.of_forall fun G ↦ ?_)
  dsimp only; rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, one_div, inv_pow, Real.sq_sqrt hm0.le]
  rw [← Finset.mul_sum]; field_simp [hm0.ne']

private lemma measurable_gaussianScale (m n : ℕ) :
    Measurable (fun (G : Fin m → Fin n → ℝ) ↦
      Matrix.of fun (k : Fin m) (i : Fin n) ↦ (1 / Real.sqrt m) * G k i) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun i ↦
    measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply k))

private lemma measurableSet_diag_tail {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    MeasurableSet {M : Matrix (Fin m) (Fin n) ℝ |
      c ≤ |∑ i : Fin n, x i ^ 2 * (‖WithLp.toLp 2 (fun k : Fin m ↦ M k i)‖ ^ 2 - 1)|} := by
  have hcont : Continuous fun M : Matrix (Fin m) (Fin n) ℝ ↦
      ∑ i : Fin n, x i ^ 2 * (‖WithLp.toLp 2 (fun k : Fin m ↦ M k i)‖ ^ 2 - 1) := by
    rw [show (fun M : Matrix (Fin m) (Fin n) ℝ ↦
        ∑ i : Fin n, x i ^ 2 * (‖WithLp.toLp 2 (fun k : Fin m ↦ M k i)‖ ^ 2 - 1)) =
        fun M ↦ ∑ i : Fin n, x i ^ 2 * ((∑ k : Fin m, M k i ^ 2) - 1) by
      funext M; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]
    fun_prop
  exact (isClosed_le continuous_const (continuous_abs.comp hcont)).measurableSet

/-- **Gaussian JL diagonal tail bound (`prop:djl-gaussian`)**: for any nonzero `x` and `ε ≥ 0`,
the diagonal deviation `|∑ i, x_i^2 (‖z_i‖^2 - 1)| ≥ ε ‖x‖^2` has probability at most
`2 * exp (-m * min (ε^2 / 8) (ε / 8))` under `gaussianJLMatrixMeasure m n`. -/
theorem gaussianJLMatrixMeasure_diag_tail_le {m n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (gaussianJLMatrixMeasure m n).real
        {M | ε * ‖x‖ ^ 2 ≤ |∑ i : Fin n, x i ^ 2 *
          (‖WithLp.toLp 2 (fun k : Fin m ↦ M k i)‖ ^ 2 - 1)|} ≤
      2 * Real.exp (-(m : ℝ) * min (ε ^ 2 / 8) (ε / 8)) := by
  rw [show gaussianJLMatrixMeasure m n = (jlGaussianMatrixMeasure m n).map (fun G ↦
      Matrix.of fun k i ↦ (1 / Real.sqrt m) * G k i) by rw [gaussianJLMatrixMeasure_def]; rfl,
    measureReal_def, Measure.map_apply_of_aemeasurable
      (measurable_gaussianScale m n).aemeasurable (measurableSet_diag_tail x (ε * ‖x‖ ^ 2)),
    ← measureReal_def]
  simp only [Set.preimage_ofPred_eq]
  rcases eq_or_ne m 0 with rfl | hm0_nat
  · simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0_nat
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨_, hindep, _⟩ := gaussianJL_col_iIndepFun_subgaussian m n
  let Y : Fin n → (Fin m → Fin n → ℝ) → ℝ := fun i G ↦
    x i ^ 2 * (‖WithLp.toLp 2 (fun k : Fin m ↦ (1 / Real.sqrt m) * G k i)‖ ^ 2 - 1)
  have hsg := HasTwoSidedSubGammaMGF.sum_of_iIndepFun (s := Finset.univ)
    (hindep.comp (fun i v ↦ x i ^ 2 * (‖v‖ ^ 2 - 1)) fun _ ↦ by fun_prop)
    fun i _ ↦ (hasTwoSidedSubGammaMGF_gaussianJL_sq_sub_one m n hm i).const_mul (x i ^ 2)
  let V : ℝ≥0 := ⟨2 * ‖x‖ ^ 4 / (m : ℝ), by positivity⟩
  let C : ℝ≥0 := ⟨2 * ‖x‖ ^ 2 / (m : ℝ), by positivity⟩
  have hV : ∑ i : Fin n, ‖x i ^ 2‖₊ ^ 2 * ⟨2 / (m : ℝ), by positivity⟩ ≤ V := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    change (∑ i : Fin n, ‖x i ^ 2‖ ^ 2 * (2 / (m : ℝ))) ≤ 2 * ‖x‖ ^ 4 / (m : ℝ)
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (sum_sq_sq_le_norm_pow_four x)
      (by positivity : 0 ≤ 2 / (m : ℝ))).trans_eq (by ring)
  have hC : Finset.univ.sup (fun i ↦ ‖x i ^ 2‖₊ * ⟨2 / (m : ℝ), by positivity⟩) ≤ C :=
    Finset.sup_le fun i _ ↦ by
      rw [← NNReal.coe_le_coe]; change ‖x i ^ 2‖ * (2 / (m : ℝ)) ≤ 2 * ‖x‖ ^ 2 / (m : ℝ)
      exact (mul_le_mul_of_nonneg_right (norm_sq_coord_le_norm_sq x i)
        (by positivity : 0 ≤ 2 / (m : ℝ))).trans_eq (by ring)
  have htail := (hsg.mono hV hC).measureReal_abs_ge_le (t := ε * ‖x‖ ^ 2) (by positivity)
  change (jlGaussianMatrixMeasure m n).real {G | ε * ‖x‖ ^ 2 ≤ |∑ i : Fin n, Y i G|} ≤ _
  refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hsimp : -(ε * ‖x‖ ^ 2) ^ 2 / (2 * ((V : ℝ) + (C : ℝ) * (ε * ‖x‖ ^ 2))) =
      -((m : ℝ) * (ε ^ 2 / (4 * (1 + ε)))) := by
    change -(ε * ‖x‖ ^ 2) ^ 2 / (2 * (2 * ‖x‖ ^ 4 / (m : ℝ) +
      2 * ‖x‖ ^ 2 / (m : ℝ) * (ε * ‖x‖ ^ 2))) = _
    field_simp [hm0.ne', hx0.ne']; ring
  rw [hsimp, neg_mul, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ hm0.le
  rcases le_or_gt ε 1 with hε1 | hε1
  · exact (min_le_left _ _).trans (div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity)
      (by linarith))
  · exact (min_le_right _ _).trans
      (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith)

/-- **Gaussian JL geometry preservation (`prop:djl-gaussian`)**:
`gaussianJLMatrixMeasure m n` is `(ε, δ)`-geometry preserving whenever `0 < ε ≤ 1`, `0 < δ ≤ 1`,
and `8 * (1 + 2 * √2) ^ 2 * ε⁻¹ ^ 2 * log (2 / δ) ≤ m` (combining rank-1 HDHW and weighted
chi-squared diagonal concentration to prove the literal `log (2 / δ)` bound). -/
theorem gaussianJLMatrixMeasure_isGeometryPreserving {m n : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : 8 * (1 + 2 * Real.sqrt 2) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 / δ) ≤ (m : ℝ)) :
    IsGeometryPreserving (gaussianJLMatrixMeasure m n) ε δ := by
  have hlog : 0 < Real.log (2 / δ) := log_two_div_pos hδ0 hδ1
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm))
  obtain ⟨_, hindep, hsub⟩ := gaussianJL_col_iIndepFun_subgaussian m n
  let ε₁ : ℝ := (Real.sqrt 2 / (1 + Real.sqrt 2)) * ε
  let ε₂ : ℝ := (1 / (1 + Real.sqrt 2)) * ε
  have hs1_ne : 1 + Real.sqrt 2 ≠ 0 := by positivity
  have hε12 : ε₁ + ε₂ = ε := by dsimp [ε₁, ε₂]; field_simp [hs1_ne]; ring
  have hε1_nn : 0 ≤ ε₁ := by positivity
  have hε2_nn : 0 ≤ ε₂ := by positivity
  have hε1_le : ε₁ ≤ 1 :=
    (mul_le_of_le_one_left hε0.le ((div_le_one (by positivity)).mpr (by linarith))).trans hε1
  have hε2_le : ε₂ ≤ 1 := (mul_le_of_le_one_left hε0.le
    ((div_le_one (by positivity)).mpr (by linarith [Real.sqrt_nonneg 2]))).trans hε1
  let B : ℝ := (m : ℝ) * ε ^ 2 / (8 * (1 + Real.sqrt 2) ^ 2)
  have hB1 : (m : ℝ) * (ε₁ ^ 2 / 16) = B := by
    dsimp [ε₁, B]; rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two]; field_simp [hs1_ne]; ring
  have hB2 : (m : ℝ) * (ε₂ ^ 2 / 8) = B := by
    dsimp [ε₂, B]; rw [mul_pow, div_pow, one_pow]; field_simp [hs1_ne]
  have hB_log : 2 * Real.log (2 / δ) ≤ B := by
    have h3 : 16 * (1 + Real.sqrt 2) ^ 2 ≤ 8 * (1 + 2 * Real.sqrt 2) ^ 2 := by
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    calc 2 * Real.log (2 / δ)
        = (16 * (1 + Real.sqrt 2) ^ 2) * (ε⁻¹ ^ 2 * Real.log (2 / δ)) * ε ^ 2 /
            (8 * (1 + Real.sqrt 2) ^ 2) := by field_simp [hε0.ne', hs1_ne]; ring
      _ ≤ (8 * (1 + 2 * Real.sqrt 2) ^ 2) * (ε⁻¹ ^ 2 * Real.log (2 / δ)) * ε ^ 2 /
            (8 * (1 + Real.sqrt 2) ^ 2) := by gcongr
      _ ≤ B := by
          dsimp [B]
          have hm_bd : 8 * (1 + 2 * Real.sqrt 2) ^ 2 * (ε⁻¹ ^ 2 * Real.log (2 / δ)) ≤ (m : ℝ) := by
            linarith
          gcongr
  rw [show gaussianJLMatrixMeasure m n = (jlGaussianMatrixMeasure m n).map (fun G ↦
      matrixOfColumns fun i ↦ WithLp.toLp 2 fun k ↦ (1 / Real.sqrt m) * G k i) by
    rw [gaussianJLMatrixMeasure_def]; rfl]
  refine isGeometryPreserving_of_split_tails hm1 hindep hsub hδ0 hδ1 hε12 hε1_nn
    (by nlinarith) hB1.ge hB_log fun x hx ↦ ?_
  have hdt := gaussianJLMatrixMeasure_diag_tail_le (m := m) (n := n) hx hε2_nn
  rw [show gaussianJLMatrixMeasure m n = (jlGaussianMatrixMeasure m n).map (fun G ↦
      Matrix.of fun k i ↦ (1 / Real.sqrt m) * G k i) by rw [gaussianJLMatrixMeasure_def]; rfl,
    measureReal_def, Measure.map_apply_of_aemeasurable
      (measurable_gaussianScale m n).aemeasurable (measurableSet_diag_tail x (ε₂ * ‖x‖ ^ 2)),
    ← measureReal_def, min_eq_left (by nlinarith : ε₂ ^ 2 / 8 ≤ ε₂ / 8), neg_mul, hB2] at hdt
  exact hdt

end GaussianJL

/-! ### 5. Bernstein Sub-Gaussian JL (`def:bernstein` remarks and repaired theorem) -/

section BernsteinJL

private lemma lintegral_abs_pow_le_of_twoSidedSubGammaMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {v c : ℝ≥0}
    (hsg : HasTwoSidedSubGammaMGF Y v c P) {t : ℝ} (ht : 0 < t) (hct : (c : ℝ) * t < 1)
    (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (|Y ω| ^ k) ∂P ≤
      ENNReal.ofReal ((k.factorial : ℝ) *
        (2 * Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t)))) / t ^ k) := by
  have hpt (ω : Ω) :
      (t * |Y ω|) ^ k / (k.factorial : ℝ) ≤ Real.exp (t * Y ω) + Real.exp (-t * Y ω) := by
    have hsingle : (t * |Y ω|) ^ k / (k.factorial : ℝ) ≤ Real.exp (t * |Y ω|) :=
      (Finset.single_le_sum (fun j _ ↦ div_nonneg (pow_nonneg (by positivity) j)
        (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
        (Real.sum_le_exp_of_nonneg (show 0 ≤ t * |Y ω| by positivity) (k + 1))
    rcases le_total 0 (Y ω) with hy | hy
    · rw [abs_of_nonneg hy] at hsingle ⊢; linarith [Real.exp_pos (-t * Y ω)]
    · rw [abs_of_nonpos hy, show t * (-Y ω) = -t * Y ω by ring] at hsingle ⊢
      linarith [Real.exp_pos (t * Y ω)]
  have hct_neg : (c : ℝ) * |-t| < 1 := by simpa [abs_neg, abs_of_pos ht] using hct
  have hint_pos := hsg.integrable_exp_mul (t := t) (by rwa [abs_of_pos ht])
  have hint_neg := hsg.integrable_exp_mul (t := -t) hct_neg
  have hmgf_pos : ∫ ω, Real.exp (t * Y ω) ∂P ≤
      Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) := by
    simpa only [mgf, abs_of_pos ht] using hsg.mgf_le (t := t) (by rwa [abs_of_pos ht])
  have hmgf_neg : ∫ ω, Real.exp (-t * Y ω) ∂P ≤
      Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t))) := by
    simpa only [mgf, neg_sq, abs_neg, abs_of_pos ht] using hsg.mgf_le (t := -t) hct_neg
  have hlin_bound : ∫⁻ ω, ENNReal.ofReal ((t * |Y ω|) ^ k / (k.factorial : ℝ)) ∂P ≤
      ENNReal.ofReal (2 * Real.exp ((v : ℝ) * t ^ 2 / (2 * (1 - (c : ℝ) * t)))) := by
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hpt ω)).trans ?_
    have hint_sum : Integrable (fun ω ↦ Real.exp (t * Y ω) + Real.exp (-t * Y ω)) P :=
      hint_pos.add hint_neg
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sum
      (ae_of_all _ fun _ ↦ add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      integral_add hint_pos hint_neg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hscale : (fun ω ↦ ENNReal.ofReal (|Y ω| ^ k)) =
      fun ω ↦ ENNReal.ofReal ((k.factorial : ℝ) / t ^ k) *
        ENNReal.ofReal ((t * |Y ω|) ^ k / (k.factorial : ℝ)) := funext fun ω ↦ by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [mul_pow]
    field_simp [ht.ne', hfac_pos.ne']
  rw [hscale, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right hlin_bound _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- **Repaired Bernstein JL for Gaussian columns (`def:bernstein` remark)**:
for `1 ≤ m`, Gaussian columns satisfy `IsRepairedBernsteinJL` with `v₀ = 96` and `b₀ = 4 * √m`. -/
theorem gaussianJL_isRepairedBernsteinJL {m n : ℕ} (hm : 1 ≤ m) :
    IsRepairedBernsteinJL
      (fun (i : Fin n) (G : Fin m → Fin n → ℝ) ↦
        WithLp.toLp 2 (fun k : Fin m ↦ (1 / Real.sqrt m) * G k i))
      96 ⟨4 * Real.sqrt m, by positivity⟩ (jlGaussianMatrixMeasure m n) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨hprob, hindep, hsub⟩ := gaussianJL_col_iIndepFun_subgaussian m n
  refine (isRepairedBernsteinJL_iff _ _ _ _).mpr ⟨hprob, hindep, hsub, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hsg := hasTwoSidedSubGammaMGF_gaussianJL_sq_sub_one m n hm i
    have h0 := hsg.integral_eq_zero
    have hint_sq : Integrable (fun G : Fin m → Fin n → ℝ ↦
        ‖WithLp.toLp 2 (fun k : Fin m ↦ (1 / Real.sqrt m) * G k i)‖ ^ 2)
        (jlGaussianMatrixMeasure m n) :=
      (hsg.integrable.add (integrable_const (1 : ℝ))).congr (.of_forall fun _ ↦ by dsimp; ring)
    have hsub_int := integral_sub hint_sq (integrable_const (1 : ℝ))
    simp only [integral_const, probReal_univ, one_smul] at hsub_int
    change ∫ G, ‖WithLp.toLp 2 (fun k ↦ (1 / Real.sqrt m) * G k i)‖ ^ 2 - 1
      ∂jlGaussianMatrixMeasure m n = 0 at h0
    linarith
  · rw [hasBernsteinMomentBound_iff]; intro k hk
    have hsg := hasTwoSidedSubGammaMGF_gaussianJL_sq_sub_one m n hm i
    let t : ℝ := Real.sqrt m / 4
    have ht : 0 < t := by positivity
    have hsqrt1 : 1 ≤ Real.sqrt m := (Real.le_sqrt zero_le_one hm0.le).mpr (by exact_mod_cast hm)
    have hdiv_t : (2 / (m : ℝ)) * t = 1 / (2 * Real.sqrt m) := by
      dsimp [t]; symm
      calc 1 / (2 * Real.sqrt m) = (2 / (Real.sqrt m * Real.sqrt m)) * (Real.sqrt m / 4) := by
            field_simp [(by positivity : Real.sqrt m ≠ 0)]; ring
        _ = (2 / (m : ℝ)) * (Real.sqrt m / 4) := by rw [Real.mul_self_sqrt hm0.le]
    have hct : (2 / (m : ℝ)) * t < 1 := by rw [hdiv_t, div_lt_one (by positivity)]; linarith
    have hexp_bd : 2 * Real.exp ((2 / (m : ℝ)) * t ^ 2 / (2 * (1 - (2 / (m : ℝ)) * t))) ≤ 3 := by
      have hexp18 : Real.exp (1 / 8 : ℝ) ≤ 3 / 2 := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) ?_
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_three]
      have harg : (2 / (m : ℝ)) * t ^ 2 / (2 * (1 - (2 / (m : ℝ)) * t)) ≤ 1 / 8 := by
        have hnum : (2 / (m : ℝ)) * t ^ 2 = 1 / 8 := by
          dsimp [t]; rw [div_pow, Real.sq_sqrt hm0.le]; field_simp [hm0.ne']; ring
        have hden : 1 ≤ 2 * (1 - (2 / (m : ℝ)) * t) := by
          rw [hdiv_t]; have : 1 / (2 * Real.sqrt m) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
          linarith
        rw [hnum]; exact div_le_self (by norm_num) hden
      linarith [Real.exp_le_exp.mpr harg]
    refine (lintegral_abs_pow_le_of_twoSidedSubGammaMGF hsg ht hct k).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hbound : (k.factorial : ℝ) * (2 * Real.exp ((2 / (m : ℝ)) * t ^ 2 /
        (2 * (1 - (2 / (m : ℝ)) * t)))) / t ^ k ≤ (k.factorial : ℝ) * 3 / t ^ k := by gcongr
    refine hbound.trans (le_of_eq ?_)
    have hpow_eq : t ^ k = ((m : ℝ) / 4 ^ 2) * (Real.sqrt m / 4) ^ (k - 2) :=
      calc t ^ k = t ^ (2 + (k - 2)) := by rw [Nat.add_sub_cancel' hk]
        _ = t ^ 2 * t ^ (k - 2) := pow_add t 2 _
        _ = ((m : ℝ) / 4 ^ 2) * (Real.sqrt m / 4) ^ (k - 2) := by
          dsimp [t]; rw [div_pow, Real.sq_sqrt hm0.le]
    let b₀ : ℝ≥0 := ⟨4 * Real.sqrt m, by positivity⟩
    have hm_eq : (m : ℝ) = Real.sqrt m ^ 2 := (Real.sq_sqrt hm0.le).symm
    have hpow_cast : ((b₀ / (m : ℝ≥0) : ℝ≥0) : ℝ) ^ (k - 2) = (4 / Real.sqrt m) ^ (k - 2) := by
      push_cast
      rw [show (b₀ : ℝ) / (m : ℝ) = 4 * Real.sqrt m / Real.sqrt m ^ 2 by rw [← hm_eq]; rfl,
        show 4 * Real.sqrt m / Real.sqrt m ^ 2 = 4 / Real.sqrt m by
          field_simp [(by positivity : Real.sqrt m ≠ 0)]]
    rw [hpow_eq, hpow_cast]; push_cast
    rw [show (Real.sqrt m / 4) ^ (k - 2) = ((4 / Real.sqrt m) ^ (k - 2))⁻¹ by
      rw [← inv_pow, inv_div]]
    field_simp [hm0.ne']; norm_num

/-- **Literal Bernstein sub-Gaussian JL for Gaussian columns (`def:bernstein` remark)**:
for `5 ≤ m`, Gaussian columns satisfy `IsBernsteinJL` with universal constant `C = 2 * exp 11`. -/
theorem gaussianJL_isBernsteinJL {m n : ℕ} (hm : 5 ≤ m) :
    IsBernsteinJL
      (fun (i : Fin n) (G : Fin m → Fin n → ℝ) ↦
        WithLp.toLp 2 (fun k : Fin m ↦ (1 / Real.sqrt m) * G k i))
      (jlGaussianMatrixMeasure m n) := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  obtain ⟨hprob, hindep, hsub⟩ := gaussianJL_col_iIndepFun_subgaussian m n
  have hmean : ∀ i : Fin n, ∫ G, WithLp.toLp 2 (fun k : Fin m ↦ (1 / Real.sqrt m) * G k i)
      ∂jlGaussianMatrixMeasure m n = 0 := fun i ↦ by
    have hint : Integrable (fun G : Fin m → Fin n → ℝ ↦
        WithLp.toLp 2 (fun k : Fin m ↦ (1 / Real.sqrt m) * G k i))
        (jlGaussianMatrixMeasure m n) :=
      ⟨(aemeasurable_of_isSubgaussianVecK (hsub i)).aestronglyMeasurable, by
        simpa [HasFiniteIntegral] using (hsub i).integrable_norm_euclideanSpace.2⟩
    ext k
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) k).integral_comp_comm hint
    change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) k) _ = 0; rw [← hproj]
    have hlaw_ki : HasLaw (fun G : Fin m → Fin n → ℝ ↦ G k i) (gaussianReal 0 1)
        (jlGaussianMatrixMeasure m n) := by
      rw [jlGaussianMatrixMeasure_def]
      exact ⟨((measurable_pi_apply i).comp (measurable_pi_apply k)).aemeasurable, by
        change Measure.map ((fun r : Fin n → ℝ ↦ r i) ∘ (fun G : Fin m → Fin n → ℝ ↦ G k))
            (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = _
        rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply k),
          (measurePreserving_eval (fun _ : Fin m ↦
            Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) k).map_eq,
          (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq]⟩
    change ∫ G : Fin m → Fin n → ℝ, (1 / Real.sqrt m) * G k i ∂jlGaussianMatrixMeasure m n = 0
    rw [integral_const_mul, hlaw_ki.integral_eq, integral_id_gaussianReal, mul_zero]
  obtain ⟨_, _, _, hrep_mean, hrep_mom⟩ :=
    (isRepairedBernsteinJL_iff _ _ _ _).mp (gaussianJL_isRepairedBernsteinJL (n := n) hm1)
  refine (isBernsteinJL_iff _ _).mpr
    ⟨hprob, hindep, hsub, hmean, 2 * Real.exp 11, by positivity, fun i k hk ↦ ?_⟩
  rw [hrep_mean i]
  have hsg := hasTwoSidedSubGammaMGF_gaussianJL_sq_sub_one m n hm1 i
  let t : ℝ := Real.sqrt m
  have ht : 0 < t := Real.sqrt_pos.mpr hm0
  have hsqrt5 : 11 / 5 < Real.sqrt m := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (5 : ℝ) ≤ m := by exact_mod_cast hm
    norm_num; linarith
  have hdiv_t : (2 / (m : ℝ)) * t = 2 / Real.sqrt m := by
    dsimp [t]; symm
    calc 2 / Real.sqrt m = (2 / (Real.sqrt m * Real.sqrt m)) * Real.sqrt m := by
          field_simp [ht.ne']
      _ = (2 / (m : ℝ)) * Real.sqrt m := by rw [Real.mul_self_sqrt hm0.le]
  have hct : (2 / (m : ℝ)) * t < 1 := by rw [hdiv_t, div_lt_one ht]; linarith
  have harg : (2 / (m : ℝ)) * t ^ 2 / (2 * (1 - (2 / (m : ℝ)) * t)) ≤ 11 := by
    have hnum : (2 / (m : ℝ)) * t ^ 2 = 2 := by
      dsimp [t]; rw [Real.sq_sqrt hm0.le]; field_simp [hm0.ne']
    have hden : 2 / 11 ≤ 2 * (1 - (2 / (m : ℝ)) * t) := by
      rw [hdiv_t]; have : 2 / Real.sqrt m < 10 / 11 := by
        rw [div_lt_div_iff₀ ht (by norm_num)]; linarith
      linarith
    rw [hnum, div_le_iff₀ (by linarith)]; linarith
  have hlin := lintegral_abs_pow_le_of_twoSidedSubGammaMGF hsg ht hct k
  have hmom_int : Integrable (fun G : Fin m → Fin n → ℝ ↦
      |‖WithLp.toLp 2 (fun j : Fin m ↦ (1 / Real.sqrt m) * G j i)‖ ^ 2 - 1| ^ k)
      (jlGaussianMatrixMeasure m n) :=
    (hrep_mom i).integrable_abs_pow
      (((aemeasurable_of_isSubgaussianVecK (hsub i)).norm.pow_const 2).sub aemeasurable_const) k
  rw [← ofReal_integral_eq_lintegral_ofReal hmom_int
      (ae_of_all _ fun _ ↦ pow_nonneg (abs_nonneg _) k),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlin
  refine hlin.trans ?_
  have hexp11 : (k.factorial : ℝ) * (2 * Real.exp ((2 / (m : ℝ)) * t ^ 2 /
      (2 * (1 - (2 / (m : ℝ)) * t)))) / t ^ k ≤ (2 * Real.exp 11) * (k.factorial : ℝ) / t ^ k := by
    have := Real.exp_le_exp.mpr harg; rw [mul_comm (2 * Real.exp 11)]; gcongr
  refine hexp11.trans ?_
  have hpow : t ^ k = (m : ℝ) * Real.sqrt m ^ (k - 2) :=
    calc t ^ k = Real.sqrt m ^ (2 + (k - 2)) := by rw [show 2 + (k - 2) = k by omega]
      _ = Real.sqrt m ^ 2 * Real.sqrt m ^ (k - 2) := pow_add _ 2 _
      _ = (m : ℝ) * Real.sqrt m ^ (k - 2) := by rw [Real.sq_sqrt hm0.le]
  have hrpow : (1 / (m : ℝ)) ^ (((k : ℝ) - 2) / 2) = (Real.sqrt m ^ (k - 2))⁻¹ := by
    rw [one_div, Real.inv_rpow hm0.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hm0.le, Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
    congr 2; ring
  rw [hpow, hrpow, div_eq_mul_inv, mul_inv, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hm1))) (by positivity)

/-- **Unit-norm sub-Gaussian columns satisfy repaired Bernstein JL (`sections/jl.tex:231-233`)**:
any independent `(1 / √m)`-sub-Gaussian columns with deterministic unit norm `‖z i ω‖ = 1`
satisfy `IsRepairedBernsteinJL z 0 0 P` with zero variance and scale parameters. -/
theorem unitNormSubgaussian_isRepairedBernsteinJL {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Fin n → Ω → EuclideanSpace ℝ (Fin m)} (hindep : iIndepFun z P)
    (hsub : ∀ i : Fin n, IsSubgaussianVecK (z i) ⟨1 / Real.sqrt m, by positivity⟩ P)
    (hunit : ∀ i ω, ‖z i ω‖ = 1) :
    IsRepairedBernsteinJL z 0 0 P := by
  refine (isRepairedBernsteinJL_iff _ _ _ _).mpr ⟨inferInstance, hindep, hsub, fun i ↦ ?_,
    fun i ↦ ?_⟩
  · simp [hunit]
  · rw [hasBernsteinMomentBound_iff]; intro k hk
    have hk0 : k ≠ 0 := by omega
    simp [hunit, zero_pow hk0]

/-- **Binary-coin JL satisfies repaired Bernstein JL (`sections/jl.tex:231-233`)**:
for `1 ≤ m`, scaled Rademacher columns `binaryJLVec m` satisfy `IsRepairedBernsteinJL` with
`v₀ = 0` and `b₀ = 0`. -/
theorem binaryJL_isRepairedBernsteinJL {m n : ℕ} (hm : 1 ≤ m) :
    IsRepairedBernsteinJL
      (fun (i : Fin n) (ω : Fin n → Fin m → Bool) ↦ binaryJLVec m (ω i))
      0 0 (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.rademacherProductMeasure (Fin m)) := by
  let ν := ProbabilityTheory.rademacherProductMeasure (Fin m)
  exact unitNormSubgaussian_isRepairedBernsteinJL
    (iIndepFun_pi (X := fun _ ↦ binaryJLVec m) fun _ ↦ (measurable_binaryJLVec m).aemeasurable)
    (fun i ↦ isSubgaussianVecK_comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i) (isSubgaussianVecK_binaryJLVec m))
    (fun i ω ↦ norm_binaryJLVec hm (ω i))

/-- **Spherical JL satisfies repaired Bernstein JL (`sections/jl.tex:231-233`)**:
for `1 ≤ m`, uniform unit-sphere columns satisfy `IsRepairedBernsteinJL` with `v₀ = 0` and
`b₀ = 0`. -/
theorem sphericalJL_isRepairedBernsteinJL {m n : ℕ} (hm : 1 ≤ m) :
    IsRepairedBernsteinJL
      (fun (i : Fin n) (ω : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ↦
        (ω i : EuclideanSpace ℝ (Fin m)))
      0 0
      (Measure.pi fun _ : Fin n ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))) := by
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let ν := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
  have _ : Nontrivial (EuclideanSpace ℝ (Fin m)) := Module.nontrivial_of_finrank_pos
    (by rw [finrank_euclideanSpace_fin (𝕜 := ℝ)]; omega)
  exact unitNormSubgaussian_isRepairedBernsteinJL
    (iIndepFun_pi (X := fun _ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ↦
      (u : EuclideanSpace ℝ (Fin m))) fun _ ↦ measurable_subtype_coe.aemeasurable)
    (fun i ↦ isSubgaussianVecK_comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i) (isSubgaussianVecK_uniformSphere m))
    (fun i ω ↦ norm_coe_uniformSphere m (ω i))

/-- **Sub-exponential JL for Gaussian columns (`def:bernstein`, `sections/jl.tex:234-236`)**:
for `1 ≤ m`, Gaussian columns satisfy `IsSubExponentialJL` with `v₀ = 2` and `c₀ = 2`. -/
theorem gaussianJL_isSubExponentialJL {m n : ℕ} (hm : 1 ≤ m) :
    IsSubExponentialJL
      (fun (i : Fin n) (G : Fin m → Fin n → ℝ) ↦
        WithLp.toLp 2 (fun k : Fin m ↦ (1 / Real.sqrt m) * G k i))
      2 2 (jlGaussianMatrixMeasure m n) := by
  obtain ⟨hprob, hindep, hsub, hmean, _⟩ :=
    (isRepairedBernsteinJL_iff _ _ _ _).mp (gaussianJL_isRepairedBernsteinJL (n := n) hm)
  refine (isSubExponentialJL_iff _ _ _ _).mpr ⟨hprob, hindep, hsub, hmean, fun i ↦ ?_⟩
  have hsg := hasTwoSidedSubGammaMGF_gaussianJL_sq_sub_one m n hm i
  rwa [show (⟨2 / (m : ℝ), by positivity⟩ : ℝ≥0) = (2 : ℝ≥0) / (m : ℝ≥0) by
    apply Subtype.ext; push_cast; rfl] at hsg

/-- **Unit-norm sub-Gaussian columns satisfy `IsSubExponentialJL` (`sections/jl.tex:231-236`)**:
any independent `(1 / √m)`-sub-Gaussian columns with deterministic unit norm `‖z i ω‖ = 1`
satisfy `IsSubExponentialJL z 0 0 P`. -/
theorem unitNormSubgaussian_isSubExponentialJL {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Fin n → Ω → EuclideanSpace ℝ (Fin m)} (hindep : iIndepFun z P)
    (hsub : ∀ i : Fin n, IsSubgaussianVecK (z i) ⟨1 / Real.sqrt m, by positivity⟩ P)
    (hunit : ∀ i ω, ‖z i ω‖ = 1) :
    IsSubExponentialJL z 0 0 P := by
  refine (isSubExponentialJL_iff _ _ _ _).mpr ⟨inferInstance, hindep, hsub, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp [hunit]
  · rw [zero_div]
    exact (HasTwoSidedSubGammaMGF.fun_zero (Ω := Ω) (μ := P)).congr
      (.of_forall fun ω ↦ by simp [hunit])

/-- **Binary-coin JL satisfies `IsSubExponentialJL` (`sections/jl.tex:231-236`)**:
for `1 ≤ m`, scaled Rademacher columns `binaryJLVec m` satisfy `IsSubExponentialJL` with
`v₀ = 0` and `c₀ = 0`. -/
theorem binaryJL_isSubExponentialJL {m n : ℕ} (hm : 1 ≤ m) :
    IsSubExponentialJL
      (fun (i : Fin n) (ω : Fin n → Fin m → Bool) ↦ binaryJLVec m (ω i))
      0 0 (Measure.pi fun _ : Fin n ↦ ProbabilityTheory.rademacherProductMeasure (Fin m)) := by
  let ν := ProbabilityTheory.rademacherProductMeasure (Fin m)
  exact unitNormSubgaussian_isSubExponentialJL
    (iIndepFun_pi (X := fun _ ↦ binaryJLVec m) fun _ ↦ (measurable_binaryJLVec m).aemeasurable)
    (fun i ↦ isSubgaussianVecK_comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i) (isSubgaussianVecK_binaryJLVec m))
    (fun i ω ↦ norm_binaryJLVec hm (ω i))

/-- **Spherical JL satisfies `IsSubExponentialJL` (`sections/jl.tex:231-236`)**:
for `1 ≤ m`, uniform unit-sphere columns satisfy `IsSubExponentialJL` with `v₀ = 0` and `c₀ = 0`. -/
theorem sphericalJL_isSubExponentialJL {m n : ℕ} (hm : 1 ≤ m) :
    IsSubExponentialJL
      (fun (i : Fin n) (ω : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ↦
        (ω i : EuclideanSpace ℝ (Fin m)))
      0 0
      (Measure.pi fun _ : Fin n ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))) := by
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let ν := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
  have _ : Nontrivial (EuclideanSpace ℝ (Fin m)) := Module.nontrivial_of_finrank_pos
    (by rw [finrank_euclideanSpace_fin (𝕜 := ℝ)]; omega)
  exact unitNormSubgaussian_isSubExponentialJL
    (iIndepFun_pi (X := fun _ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ↦
      (u : EuclideanSpace ℝ (Fin m))) fun _ ↦ measurable_subtype_coe.aemeasurable)
    (fun i ↦ isSubgaussianVecK_comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i) (isSubgaussianVecK_uniformSphere m))
    (fun i ω ↦ norm_coe_uniformSphere m (ω i))

/-- **Repaired Bernstein JL implies sub-exponential JL (`sections/jl.tex:234-236`)**:
`IsRepairedBernsteinJL z v₀ b₀ P` implies `IsSubExponentialJL z v₀ b₀ P` via
`HasBernsteinMomentBound.hasTwoSidedSubGammaMGF`. -/
theorem IsRepairedBernsteinJL.isSubExponentialJL {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {z : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {v₀ b₀ : ℝ≥0}
    (hz : IsRepairedBernsteinJL z v₀ b₀ P) :
    IsSubExponentialJL z v₀ b₀ P := by
  obtain ⟨hprob, hindep, hsub, hnorm_mean, hmom⟩ := (isRepairedBernsteinJL_iff _ _ _ _).mp hz
  refine (isSubExponentialJL_iff _ _ _ _).mpr ⟨hprob, hindep, hsub, hnorm_mean, fun i ↦ ?_⟩
  have hae : AEMeasurable (fun ω ↦ ‖z i ω‖ ^ 2 - 1) P :=
    ((aemeasurable_of_isSubgaussianVecK (hsub i)).norm.pow_const 2).sub aemeasurable_const
  have h1 := (hmom i).integrable_abs_pow hae 1
  have hint_sub : Integrable (fun ω ↦ ‖z i ω‖ ^ 2 - 1) P :=
    ⟨hae.aestronglyMeasurable, by simpa [HasFiniteIntegral, pow_one] using h1.2⟩
  have hint_sq : Integrable (fun ω ↦ ‖z i ω‖ ^ 2) P :=
    (hint_sub.add (integrable_const (1 : ℝ))).congr (.of_forall fun _ ↦ by dsimp; ring)
  have hmean0 : P[fun ω ↦ ‖z i ω‖ ^ 2 - 1] = 0 := by
    have hsub_int := integral_sub hint_sq (integrable_const (1 : ℝ))
    simp only [integral_const, probReal_univ, one_smul, hnorm_mean i, sub_self] at hsub_int
    exact hsub_int
  exact (hmom i).hasTwoSidedSubGammaMGF hae hmean0

/-- **Sub-exponential JL geometry preservation (`def:bernstein`, `sections/jl.tex:234-236`)**:
if `z` satisfies `IsSubExponentialJL z v₀ c₀ P`, `0 < ε ≤ 1`, `0 < δ ≤ 1`, and
`max 128 (16 * max 1 v₀ + 8 * c₀) * ε⁻¹ ^ 2 * log (2 / δ) ≤ m`, then the pushforward law on
`Matrix (Fin m) (Fin n) ℝ` is `(ε, δ)`-geometry preserving. -/
theorem subExponentialJL_isGeometryPreserving {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {z : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {v₀ c₀ : ℝ≥0}
    (hz : IsSubExponentialJL z v₀ c₀ P) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : max 128 (16 * max 1 (v₀ : ℝ) + 8 * (c₀ : ℝ)) * ε⁻¹ ^ 2 * Real.log (2 / δ) ≤ (m : ℝ)) :
    IsGeometryPreserving (P.map (fun ω ↦ matrixOfColumns (fun i ↦ z i ω))) ε δ := by
  obtain ⟨hprob, hindep, hsub, _, hsg_z⟩ := (isSubExponentialJL_iff _ _ _ _).mp hz
  have hlog : 0 < Real.log (2 / δ) := log_two_div_pos hδ0 hδ1
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos)
  let ε₁ : ℝ := ε / 2
  let C_const : ℝ := max 64 (8 * max 1 (v₀ : ℝ) + 4 * (c₀ : ℝ))
  have hC_pos : 0 < C_const := by positivity
  let B : ℝ := (m : ℝ) * ε ^ 2 / C_const
  have hB_off : B ≤ (m : ℝ) * (ε₁ ^ 2 / 16) := by
    have hε_eq : ε₁ ^ 2 / 16 = ε ^ 2 / 64 := by dsimp [ε₁]; ring
    rw [hε_eq]
    dsimp [B]
    rw [← mul_div_assoc']
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg ε) (by norm_num)
      (le_max_left 64 _)) hm_pos.le
  have hB_log : 2 * Real.log (2 / δ) ≤ B := by
    have h2C : 2 * C_const = max 128 (16 * max 1 (v₀ : ℝ) + 8 * (c₀ : ℝ)) := by
      dsimp [C_const]; rw [mul_max_of_nonneg _ _ zero_le_two]
      rw [show 2 * (8 * max 1 (v₀ : ℝ) + 4 * (c₀ : ℝ)) = 16 * max 1 (v₀ : ℝ) + 8 * (c₀ : ℝ) by ring]
      norm_num
    have h1 := mul_le_mul_of_nonneg_right hm (div_nonneg (sq_nonneg ε) hC_pos.le)
    rw [← h2C, show 2 * C_const * ε⁻¹ ^ 2 * Real.log (2 / δ) * (ε ^ 2 / C_const) =
        2 * Real.log (2 / δ) by field_simp [hε0.ne', hC_pos.ne']] at h1
    exact h1.trans_eq (by dsimp [B]; ring)
  refine isGeometryPreserving_of_split_tails hm1 hindep hsub hδ0 hδ1 (ε₁ := ε₁) (ε₂ := ε₁)
    (by dsimp [ε₁]; ring) (by positivity) (by dsimp [ε₁]; nlinarith) hB_off hB_log fun x hx ↦ ?_
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let Y : Fin n → Ω → ℝ := fun i ω ↦ x i ^ 2 * (‖z i ω‖ ^ 2 - 1)
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun i v ↦ x i ^ 2 * (‖v‖ ^ 2 - 1)) fun _ ↦ by fun_prop
  have hsg := HasTwoSidedSubGammaMGF.sum_of_iIndepFun (s := Finset.univ) hY_indep
    fun i _ ↦ (hsg_z i).const_mul (x i ^ 2)
  let v₁ : ℝ≥0 := max 1 v₀
  let V : ℝ≥0 := ⟨‖x‖ ^ 4 * (v₁ : ℝ) / (m : ℝ), by positivity⟩
  let C : ℝ≥0 := ⟨‖x‖ ^ 2 * (c₀ : ℝ) / (m : ℝ), by positivity⟩
  have hV : ∑ i ∈ Finset.univ, ‖x i ^ 2‖₊ ^ 2 * (v₀ / (m : ℝ≥0)) ≤ V := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    have hsum : ∑ i ∈ Finset.univ, ‖x i ^ 2‖ ^ 2 * ((v₀ : ℝ) / (m : ℝ)) ≤
        ∑ i ∈ Finset.univ, ‖x i ^ 2‖ ^ 2 * ((v₁ : ℝ) / (m : ℝ)) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right 1 v₀) (by positivity)
    refine (le_of_eq (by push_cast; rfl)).trans (hsum.trans ?_)
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (sum_sq_sq_le_norm_pow_four x)
      (by positivity : 0 ≤ (v₁ : ℝ) / (m : ℝ))).trans_eq
      (by change _ = ‖x‖ ^ 4 * (v₁ : ℝ) / (m : ℝ); ring)
  have hC : Finset.univ.sup (fun i ↦ ‖x i ^ 2‖₊ * (c₀ / (m : ℝ≥0))) ≤ C :=
    Finset.sup_le fun i _ ↦ by
      rw [← NNReal.coe_le_coe]
      change ‖x i ^ 2‖ * ((c₀ : ℝ) / (m : ℝ)) ≤ ‖x‖ ^ 2 * (c₀ : ℝ) / (m : ℝ)
      exact (mul_le_mul_of_nonneg_right (norm_sq_coord_le_norm_sq x i)
        (by positivity : 0 ≤ (c₀ : ℝ) / (m : ℝ))).trans_eq (by ring)
  have htail := (hsg.mono hV hC).measureReal_abs_ge_le (t := ε₁ * ‖x‖ ^ 2) (by positivity)
  refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hv1_pos : (1 : ℝ) ≤ (v₁ : ℝ) := by exact_mod_cast le_max_left 1 v₀
  have hden_pos : 0 < 8 * (v₁ : ℝ) + 4 * (c₀ : ℝ) * ε := by positivity
  rw [show -(ε₁ * ‖x‖ ^ 2) ^ 2 / (2 * ((V : ℝ) + (C : ℝ) * (ε₁ * ‖x‖ ^ 2))) =
      -((m : ℝ) * ε ^ 2 / (8 * (v₁ : ℝ) + 4 * (c₀ : ℝ) * ε)) by
    change -(ε₁ * ‖x‖ ^ 2) ^ 2 / (2 * (‖x‖ ^ 4 * (v₁ : ℝ) / (m : ℝ) +
        (‖x‖ ^ 2 * (c₀ : ℝ) / (m : ℝ)) * (ε₁ * ‖x‖ ^ 2))) = _
    dsimp [ε₁]; field_simp [hm_pos.ne', hx0.ne', hden_pos.ne']; ring, neg_le_neg_iff]
  have hden_le : 8 * (v₁ : ℝ) + 4 * (c₀ : ℝ) * ε ≤ C_const := by
    have hv1_eq : (v₁ : ℝ) = max 1 (v₀ : ℝ) := by push_cast [v₁]; rfl
    exact (by rw [hv1_eq]; nlinarith [c₀.coe_nonneg] :
      8 * (v₁ : ℝ) + 4 * (c₀ : ℝ) * ε ≤ 8 * max 1 (v₀ : ℝ) + 4 * (c₀ : ℝ)).trans (le_max_right 64 _)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le

/-- **Repaired Bernstein-JL geometry preservation (`def:bernstein` remark)**:
if `z` satisfies `IsRepairedBernsteinJL z v₀ b₀ P`, `0 < ε ≤ 1`, `0 < δ ≤ 1`, and
`max 128 (16 * max 1 v₀ + 8 * b₀) * ε⁻¹ ^ 2 * log (2 / δ) ≤ m`, then the pushforward law on
`Matrix (Fin m) (Fin n) ℝ` is `(ε, δ)`-geometry preserving. -/
theorem repairedBernsteinJL_isGeometryPreserving {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {z : Fin n → Ω → EuclideanSpace ℝ (Fin m)} {v₀ b₀ : ℝ≥0}
    (hz : IsRepairedBernsteinJL z v₀ b₀ P) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : max 128 (16 * max 1 (v₀ : ℝ) + 8 * (b₀ : ℝ)) * ε⁻¹ ^ 2 * Real.log (2 / δ) ≤ (m : ℝ)) :
    IsGeometryPreserving (P.map (fun ω ↦ matrixOfColumns (fun i ↦ z i ω))) ε δ :=
  subExponentialJL_isGeometryPreserving hz.isSubExponentialJL hε0 hε1 hδ0 hδ1 hm

/-- **Gaussian JL via sub-exponential JL (`prop:djl-gaussian`, `sections/jl.tex:234-236`)**:
applying `subExponentialJL_isGeometryPreserving` directly to `gaussianJL_isSubExponentialJL`
recovers `(ε, δ)`-geometry preservation for `gaussianJLMatrixMeasure m n` when
`128 * ε⁻¹ ^ 2 * log (2 / δ) ≤ m`. -/
theorem gaussianJL_isGeometryPreserving_via_subExponentialJL {m n : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : 128 * ε⁻¹ ^ 2 * Real.log (2 / δ) ≤ (m : ℝ)) :
    IsGeometryPreserving (gaussianJLMatrixMeasure m n) ε δ := by
  have hlog : 0 < Real.log (2 / δ) := log_two_div_pos hδ0 hδ1
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm))
  have hm' : max 128 (16 * max 1 ((2 : ℝ≥0) : ℝ) + 8 * ((2 : ℝ≥0) : ℝ)) *
      ε⁻¹ ^ 2 * Real.log (2 / δ) ≤ (m : ℝ) := by
    rw [show max 128 (16 * max 1 ((2 : ℝ≥0) : ℝ) + 8 * ((2 : ℝ≥0) : ℝ)) = 128 by norm_num]
    exact hm
  rw [show gaussianJLMatrixMeasure m n = (jlGaussianMatrixMeasure m n).map (fun G ↦
      matrixOfColumns fun i ↦ WithLp.toLp 2 fun k ↦ (1 / Real.sqrt m) * G k i) by
    rw [gaussianJLMatrixMeasure_def]; rfl]
  exact subExponentialJL_isGeometryPreserving (gaussianJL_isSubExponentialJL hm1)
    hε0 hε1 hδ0 hδ1 hm'

end BernsteinJL

/-! ### 6. Gaussian and Non-Tautology Witnesses -/

section JLLemmaAndWitnesses

private lemma log_eight_lt_three : Real.log (2 / (1 / 4 : ℝ)) < 3 := by
  rw [show (2 / (1 / 4 : ℝ)) = 8 by norm_num, Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  calc (8 : ℝ) = 2 ^ 3 := by norm_num
    _ < (Real.exp 1) ^ 3 := by gcongr
    _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num

/-- **Concrete Gaussian JL witness** at `ε = 1 / 2`, `δ = 1 / 4`, `n = 4`, `m = 1536`. -/
theorem gaussianJLMatrixMeasure_witness_1536_4 :
    IsGeometryPreserving (gaussianJLMatrixMeasure 1536 4) (1 / 2) (1 / 4) := by
  refine gaussianJLMatrixMeasure_isGeometryPreserving (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  have hlog8 := log_eight_lt_three
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hconst : (1 + 2 * Real.sqrt 2) ^ 2 < 16 := by nlinarith [Real.sqrt_nonneg 2]
  have hlog_nn : 0 ≤ Real.log (2 / (1 / 4 : ℝ)) := Real.log_nonneg (by norm_num)
  calc 8 * (1 + 2 * Real.sqrt 2) ^ 2 * (1 / 2 : ℝ)⁻¹ ^ 2 * Real.log (2 / (1 / 4 : ℝ))
      ≤ 8 * 16 * 4 * 3 := by rw [show (1 / 2 : ℝ)⁻¹ ^ 2 = 4 by norm_num]; gcongr
    _ = ((1536 : ℕ) : ℝ) := by norm_num

/-- **Non-tautology witness**: the zero matrix point mass `Measure.dirac 0` fails
`IsGeometryPreserving` at `ε = 1 / 2`, `δ = 1 / 4`, `n = 4` for every target dimension `m`. -/
theorem not_isGeometryPreserving_dirac_zero (m : ℕ) :
    ¬ IsGeometryPreserving (Measure.dirac (0 : Matrix (Fin m) (Fin 4) ℝ)) (1 / 2) (1 / 4) := by
  rintro ⟨_, h⟩
  let x : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (1 : ℝ)
  have hx : ‖x‖ = 1 := by simp [x]
  have h1 := h x
  have hmem : (0 : Matrix (Fin m) (Fin 4) ℝ) ∉
      {M | (1 - 1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ ‖jlProjApply M x‖ ^ 2 ∧
        ‖jlProjApply M x‖ ^ 2 ≤ (1 + 1 / 2) * ‖x‖ ^ 2} := by
    simp only [Set.mem_ofPred_eq, hx, one_pow, mul_one, not_and]
    rw [show jlProjApply (0 : Matrix (Fin m) (Fin 4) ℝ) x = 0 by ext k; simp [jlProjApply_apply],
      norm_zero, sq]
    intro hle; linarith
  have hfun := continuous_jlProjApply_norm_sq (m := m) x
  have hmeas : MeasurableSet {M : Matrix (Fin m) (Fin 4) ℝ |
      (1 - 1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ ‖jlProjApply M x‖ ^ 2 ∧
        ‖jlProjApply M x‖ ^ 2 ≤ (1 + 1 / 2) * ‖x‖ ^ 2} :=
    (isClosed_le continuous_const hfun).measurableSet.inter
      (isClosed_le hfun continuous_const).measurableSet
  rw [measureReal_def, Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem hmem,
    ENNReal.toReal_zero] at h1
  linarith

end JLLemmaAndWitnesses

end Papers.arxiv_2402_10232
