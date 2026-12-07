module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, "Simple, unified analysis of
   Johnson-Lindenstrauss with applications", arXiv:2402.10232 (v4),
   https://arxiv.org/abs/2402.10232. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10232.Defs
public import Papers.arxiv_2402_10232.BetaSphere
public import Papers.arxiv_2402_10232.HansonWright
public import Papers.arxiv_2402_10232.TailMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Unified Unit-Norm and Sparse Johnson–Lindenstrauss Constructions for `arXiv:2402.10232v4`

Formalizes the unified unit-norm Johnson–Lindenstrauss proposition (`prop:djl-unit-norm`) and the
sparse Johnson–Lindenstrauss proposition (`prop:djl-sparse-jl`) under standard Lean axioms in
Yingru Li, *"Simple, unified analysis of Johnson-Lindenstrauss with applications"*
(`arXiv:2402.10232v4`):

1. **Unified unit-norm JL (`prop:djl-unit-norm`)**: `measureReal_abs_jlProjApply_sub_ge_le_of_unit`,
   `isGeometryPreserving_of_unit_subgaussian`, `binaryJLMatrixMeasure_isGeometryPreserving`, and
   `sphericalJLMatrixMeasure_isGeometryPreserving`.
2. **Sparse JL (`prop:djl-sparse-jl`)**: `sparseJLSpaceMeasure_moment_le`,
   `sparseJLMatrixMeasure_isGeometryPreserving`,
   `sparseJLMatrixMeasure_exists_isGeometryPreserving`, and two-sided Θ(·) bounds
   `sparseJLMatrixMeasure_exists_isGeometryPreserving_theta`.

## Source correspondence
* `sections/jl.tex`: `\label{prop:djl-unit-norm}`,
  `\label{prop:djl-sparse-jl}`.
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

end Helpers

/-! ### 2. Unified Unit-Norm JL (`prop:djl-unit-norm`) -/

section UnitNormJL

/-- **Unified unit-norm JL deviation tail bound (`prop:djl-unit-norm`)**: for mutually independent
`(1 / √m)`-sub-Gaussian columns `z i` (`1 ≤ m`) with `‖z i ω‖ = 1`, any nonzero `x` and `ε ≥ 0`
satisfy both the sharpened rank-1 HDHW bound `2 * exp (-m * min (ε^2 / 16) (ε / 4))` and the
`64`/`8` bound `2 * exp (-m * min (ε^2 / 64) (ε / 8))`. -/
theorem measureReal_abs_jlProjApply_sub_ge_le_of_unit {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} (hm : 1 ≤ m) {P : Measure Ω} {z : Fin n → Ω → EuclideanSpace ℝ (Fin m)}
    (hindep : iIndepFun z P)
    (hsub : ∀ i : Fin n, IsSubgaussianVecK (z i) ⟨1 / Real.sqrt m, by positivity⟩ P)
    (hunit : ∀ i ω, ‖z i ω‖ = 1) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε * ‖x‖ ^ 2 ≤ |‖jlProjApply (matrixOfColumns (fun i ↦ z i ω)) x‖ ^ 2 -
        ‖x‖ ^ 2|} ≤
      2 * Real.exp (-(m : ℝ) * min (ε ^ 2 / 16) (ε / 4)) ∧
      P.real {ω | ε * ‖x‖ ^ 2 ≤ |‖jlProjApply (matrixOfColumns (fun i ↦ z i ω)) x‖ ^ 2 -
          ‖x‖ ^ 2|} ≤
        2 * Real.exp (-(m : ℝ) * min (ε ^ 2 / 64) (ε / 8)) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hset : {ω | ε * ‖x‖ ^ 2 ≤ |‖jlProjApply (matrixOfColumns (fun i ↦ z i ω)) x‖ ^ 2 -
      ‖x‖ ^ 2|} =
      {ω | ε * ‖x‖ ^ 2 ≤ |vecQuadFormOffDiag (Matrix.vecMulVec x.ofLp x.ofLp)
        (fun i ↦ z i ω)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, norm_sq_jlProjApply_sub_norm_sq_of_unit (fun i ↦ hunit i ω)]
  have h16 := hset ▸ rankOne_hdhw_tail_le hm hindep hsub hx hε
  refine ⟨h16, h16.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)⟩
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (min_le_min (by linarith [sq_nonneg ε]) (by linarith)) hm0.le

/-- **Unified unit-norm JL preservation (`prop:djl-unit-norm`)**: if columns `z i` are independent,
`(1 / √m)`-sub-Gaussian, and unit-norm, and `64 * ε⁻¹ ^ 2 * log (2 / δ) ≤ m` with `0 < ε ≤ 1`
and `0 < δ ≤ 1`, then `1 ≤ m` and the pushforward law is `(ε, δ)`-geometry preserving. -/
theorem isGeometryPreserving_of_unit_subgaussian {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {P : Measure Ω} {z : Fin n → Ω → EuclideanSpace ℝ (Fin m)} (hindep : iIndepFun z P)
    (hsub : ∀ i : Fin n, IsSubgaussianVecK (z i) ⟨1 / Real.sqrt m, by positivity⟩ P)
    (hunit : ∀ i ω, ‖z i ω‖ = 1) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hm : 64 * ε⁻¹ ^ 2 * Real.log (2 / δ) ≤ (m : ℝ)) :
    1 ≤ m ∧
      IsGeometryPreserving (P.map (fun ω ↦ matrixOfColumns (fun i ↦ z i ω))) ε δ := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hlog : 0 < Real.log (2 / δ) := log_two_div_pos hδ0 hδ1
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm))
  have hae : AEMeasurable (fun ω ↦ matrixOfColumns (fun i ↦ z i ω)) P :=
    (measurable_matrixOfColumns m n).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_of_isSubgaussianVecK (hsub i))
  have : IsProbabilityMeasure (P.map (fun ω ↦ matrixOfColumns (fun i ↦ z i ω))) :=
    (Measure.isProbabilityMeasure_map_iff hae).2 inferInstance
  refine ⟨hm1, isGeometryPreserving_of_forall_nonzero_abs_ge_le hδ0.le fun x hx ↦ ?_⟩
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hae
    (measurableSet_abs_jlProjApply_sub_ge x (ε * ‖x‖ ^ 2)), ← measureReal_def]
  have htail := (measureReal_abs_jlProjApply_sub_ge_le_of_unit hm1 hindep hsub hunit hx hε0.le).2
  rw [min_eq_left (by nlinarith : ε ^ 2 / 64 ≤ ε / 8)] at htail
  have hexp : Real.log (2 / δ) ≤ (m : ℝ) * (ε ^ 2 / 64) := by
    have h1 := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ ε ^ 2 / 64)
    rwa [show 64 * ε⁻¹ ^ 2 * Real.log (2 / δ) * (ε ^ 2 / 64) = Real.log (2 / δ) by
      field_simp [hε0.ne']] at h1
  exact htail.trans ((neg_mul (m : ℝ) (ε ^ 2 / 64)) ▸ two_exp_neg_log_le hδ0 _ hexp)

/-- **Binary-coin JL geometry preservation (`prop:djl-unit-norm`, `def:binary-jl`)**:
`binaryJLMatrixMeasure m n` is `(ε, δ)`-geometry preserving whenever `0 < ε ≤ 1`, `0 < δ ≤ 1`,
and `64 * ε⁻¹ ^ 2 * log (2 / δ) ≤ m`. -/
theorem binaryJLMatrixMeasure_isGeometryPreserving {m n : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : 64 * ε⁻¹ ^ 2 * Real.log (2 / δ) ≤ (m : ℝ)) :
    IsGeometryPreserving (binaryJLMatrixMeasure m n) ε δ := by
  let ν := ProbabilityTheory.rademacherProductMeasure (Fin m)
  have hlog : 0 < Real.log (2 / δ) := log_two_div_pos hδ0 hδ1
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm))
  rw [binaryJLMatrixMeasure_def]
  exact (isGeometryPreserving_of_unit_subgaussian
    (iIndepFun_pi (X := fun _ ↦ binaryJLVec m) fun _ ↦ (measurable_binaryJLVec m).aemeasurable)
    (fun i ↦ isSubgaussianVecK_comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i) (isSubgaussianVecK_binaryJLVec m))
    (fun i ω ↦ norm_binaryJLVec hm1 (ω i)) hε0 hε1 hδ0 hδ1 hm).2

/-- **Spherical JL geometry preservation (`prop:djl-unit-norm`, `def:sphere-jl`)**:
`sphericalJLMatrixMeasure m n` is `(ε, δ)`-geometry preserving whenever `0 < ε ≤ 1`, `0 < δ ≤ 1`,
and `64 * ε⁻¹ ^ 2 * log (2 / δ) ≤ m` (`NeZero m` is derived from the dimension bound). -/
theorem sphericalJLMatrixMeasure_isGeometryPreserving {m n : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : 64 * ε⁻¹ ^ 2 * Real.log (2 / δ) ≤ (m : ℝ)) :
    IsGeometryPreserving (sphericalJLMatrixMeasure m n) ε δ := by
  have hlog : 0 < Real.log (2 / δ) := log_two_div_pos hδ0 hδ1
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm))
  let _ : NeZero m := ⟨Nat.ne_of_gt hm1⟩
  let ν := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
  have _ : Nontrivial (EuclideanSpace ℝ (Fin m)) := Module.nontrivial_of_finrank_pos
    (by rw [finrank_euclideanSpace_fin (𝕜 := ℝ)]; omega)
  rw [sphericalJLMatrixMeasure_def]
  exact (isGeometryPreserving_of_unit_subgaussian
    (iIndepFun_pi (X := fun _ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ↦
      (u : EuclideanSpace ℝ (Fin m))) fun _ ↦ measurable_subtype_coe.aemeasurable)
    (fun i ↦ isSubgaussianVecK_comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i) (isSubgaussianVecK_uniformSphere m))
    (fun i ω ↦ norm_coe_uniformSphere m (ω i)) hε0 hε1 hδ0 hδ1 hm).2

end UnitNormJL

/-! ### 3. Sparse JL (`prop:djl-sparse-jl`) -/

section SparseJL

private lemma sparseMaskVec_mul_nonneg {m : ℕ} (S₁ S₂ : Finset (Fin m)) (k : Fin m) :
    0 ≤ sparseMaskVec m S₁ k * sparseMaskVec m S₂ k := by
  by_cases h1 : k ∈ S₁ <;> by_cases h2 : k ∈ S₂ <;> simp [h1, h2]

private lemma rankOne_scaled_opNorm_le {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.of (fun i j : Fin n ↦ c * u i * u j)‖ ≤ c * ‖u‖ ^ 2 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    le_of_sq_le_sq ?_ (by positivity)
  have hmul : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.of fun i j : Fin n ↦ c * u i * u j)) v‖ ^ 2 = c ^ 2 * ‖u‖ ^ 2 * ⟪u, v⟫_ℝ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.toEuclideanCLM_apply_apply, Matrix.of_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    rw [show ∑ j : Fin n, c * u i * u j * v j = c * u i * ∑ j : Fin n, v j * u j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, mul_pow]
    ring
  have hcs : ⟪u, v⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
  rw [hmul, mul_pow, mul_pow]
  exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)

private lemma integral_pow_rpow_eq_toReal_eLpNorm {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsFiniteMeasure ν] (g : α → ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    (∫ x, |g x| ^ k ∂ν) ^ (1 / (k : ℝ)) = (eLpNorm g (k : ℝ≥0∞) ν).toReal := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hk0 (ENNReal.natCast_ne_top k)
      Measurable.of_discrete.aestronglyMeasurable, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast,
    show ∫⁻ x, ‖g x‖ₑ ^ (k : ℝ) ∂ν = ENNReal.ofReal (∫ x, |g x| ^ k ∂ν) by
      rw [ofReal_integral_eq_lintegral_ofReal ((MemLp.of_discrete (p := 1) (μ := ν)).integrable
        le_rfl) (ae_of_all _ fun _ ↦ pow_nonneg (abs_nonneg _) k)]
      exact lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hk_pos.le,
          Real.rpow_natCast],
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) k)]

private lemma lp_norm_add_const_le {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsProbabilityMeasure ν] (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    (∫ x, (f x + c) ^ k ∂ν) ^ (1 / (k : ℝ)) ≤ (∫ x, f x ^ k ∂ν) ^ (1 / (k : ℝ)) + c := by
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hfin (g : α → ℝ) : eLpNorm g (k : ℝ≥0∞) ν ≠ ⊤ :=
    (MemLp.of_discrete (p := (k : ℝ≥0∞)) (μ := ν)).eLpNorm_lt_top.ne
  let g : α → ℝ := fun _ ↦ c
  have htri := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin f, hfin g⟩)
    (eLpNorm_add_le (f := f) (g := g) (μ := ν) (by exact_mod_cast hk))
  rw [ENNReal.toReal_add (hfin f) (hfin g), eLpNorm_const c hk0 (IsProbabilityMeasure.ne_zero ν),
    measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal hc, ENNReal.toReal_ofReal hc,
    ← integral_pow_rpow_eq_toReal_eLpNorm ν f hk,
    ← integral_pow_rpow_eq_toReal_eLpNorm ν (f + g) hk] at htri
  have h1 : ∀ x, |f x| ^ k = f x ^ k := fun x ↦ by rw [abs_of_nonneg (hf x)]
  have h2 : ∀ x, |(f + g) x| ^ k = (f x + c) ^ k := fun x ↦ by
    change |f x + c| ^ k = _; rw [abs_of_nonneg (add_nonneg (hf x) hc)]
  simpa only [h1, h2] using htri

private lemma vecQuadFormOffDiag_eq_zero_of_hadamard_sq_eq_zero {m n : ℕ}
    (b : Fin n → EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin m))
    (h0 : ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n, (hadamardMat b A k).offDiagPart i j ^ 2 = 0) :
    vecQuadFormOffDiag A (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * x i k)) = 0 := by
  have hterm : ∀ k i j, (hadamardMat b A k).offDiagPart i j = 0 := by
    intro k i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
      Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg _).mp
      h0 k (Finset.mem_univ k)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ sq_nonneg _).mp h1 i (Finset.mem_univ i)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg _).mp h2 j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp h3
  rw [vecQuadFormOffDiag_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hij
  · rfl
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hz := hterm k i j; rw [Matrix.offDiagPart_apply_of_ne _ hij, hadamardMat_apply] at hz
    calc A i j * (b j k * x j k * (b i k * x i k))
        = (A i j * b i k * b j k) * (x i k * x j k) := by ring
      _ = 0 := by rw [hz, zero_mul]

private lemma sparseJLSpaceMeasure_cond_moment_le {m s n q : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m)
    (hq : 1 ≤ q) {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = 1)
    {S : Fin n → Finset (Fin m)} (hS : ∀ i : Fin n, #(S i) = s) :
    ∫ ω : Fin n → Fin m → Bool,
        |‖jlProjApply (matrixOfColumns (fun i ↦ sparseJLColVec m s (S i) (ω i))) y‖ ^ 2 - 1| ^
          (2 * q) ∂(Measure.pi fun _ : Fin n ↦ rademacherProductMeasure (Fin m)) ≤
      ((128 / (s : ℝ)) * (Real.sqrt ((q : ℝ) *
        (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else y i ^ 2 * y j ^ 2 *
          ∑ k : Fin m, sparseMaskVec m (S i) k * sparseMaskVec m (S j) k)) + (q : ℝ))) ^
        (2 * q) := by
  have hm : 1 ≤ m := hs.trans hsm
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let μ_Z : Measure (Fin n → Fin m → Bool) :=
    Measure.pi fun _ : Fin n ↦ rademacherProductMeasure (Fin m)
  let X : Fin n → (Fin n → Fin m → Bool) → EuclideanSpace ℝ (Fin m) := fun i ω ↦ binaryJLVec m (ω i)
  have hindep : iIndepFun X μ_Z :=
    iIndepFun_pi (X := fun _ ↦ binaryJLVec m) fun _ ↦ (measurable_binaryJLVec m).aemeasurable
  have hsub : ∀ i : Fin n, IsSubgaussianVecK (X i) ⟨1 / Real.sqrt m, by positivity⟩ μ_Z :=
    fun i ↦ isSubgaussianVecK_comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ rademacherProductMeasure (Fin m)) i)
      (isSubgaussianVecK_binaryJLVec m)
  let b : Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦
    WithLp.toLp 2 fun k ↦ Real.sqrt ((m : ℝ) / (s : ℝ)) * sparseMaskVec m (S i) k
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec y.ofLp y.ofLp
  have hquad_eq (ω : Fin n → Fin m → Bool) :
      ‖jlProjApply (matrixOfColumns (fun i ↦ sparseJLColVec m s (S i) (ω i))) y‖ ^ 2 - 1 =
        vecQuadFormOffDiag A (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k)) := by
    rw [show (1 : ℝ) = ‖y‖ ^ 2 by rw [hy, one_pow],
      norm_sq_jlProjApply_sub_norm_sq_of_unit (fun i ↦ norm_sparseJLColVec hs hsm (hS i) (ω i)) y]
    congr 1; funext i; ext k; simp [b, X, sparseJLColVec_apply]
  simp_rw [hquad_eq]
  let W : ℝ := ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else y i ^ 2 * y j ^ 2 *
    ∑ k : Fin m, sparseMaskVec m (S i) k * sparseMaskVec m (S j) k
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ sparseMaskVec_mul_nonneg _ _ _)]
  have hfrob : ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n, (hadamardMat b A k).offDiagPart i j ^ 2 =
      ((m : ℝ) / (s : ℝ)) ^ 2 * W := by
    have hterm (k : Fin m) (i j : Fin n) : (hadamardMat b A k).offDiagPart i j ^ 2 =
        if i = j then 0 else ((m : ℝ) / (s : ℝ)) ^ 2 * (y i ^ 2 * y j ^ 2 *
          (sparseMaskVec m (S i) k * sparseMaskVec m (S j) k)) := by
      by_cases hij : i = j
      · simp [hij]
      · simp only [Matrix.offDiagPart_apply_of_ne _ hij, hadamardMat_apply, hij, ↓reduceIte,
          A, b, Matrix.vecMulVec_apply]
        have hsq_mask : (sparseMaskVec m (S i) k * sparseMaskVec m (S j) k) ^ 2 =
            sparseMaskVec m (S i) k * sparseMaskVec m (S j) k := by
          by_cases h1 : k ∈ S i <;> by_cases h2 : k ∈ S j <;> simp [h1, h2]
        rw [show (y i * y j * (Real.sqrt ((m : ℝ) / (s : ℝ)) * sparseMaskVec m (S i) k) *
              (Real.sqrt ((m : ℝ) / (s : ℝ)) * sparseMaskVec m (S j) k)) ^ 2 =
            (Real.sqrt ((m : ℝ) / (s : ℝ)) ^ 2) ^ 2 * (y i ^ 2 * y j ^ 2 *
              (sparseMaskVec m (S i) k * sparseMaskVec m (S j) k) ^ 2) by ring,
          Real.sq_sqrt (by positivity), hsq_mask]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]; ring
  rcases hW_nn.eq_or_lt with hW0 | hWpos
  · have hval (ω : Fin n → Fin m → Bool) :
        vecQuadFormOffDiag A (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k)) = 0 :=
      vecQuadFormOffDiag_eq_zero_of_hadamard_sq_eq_zero b A _ (by rw [hfrob, ← hW0, mul_zero])
    simp only [hval, abs_zero, zero_pow (by omega : 2 * q ≠ 0), integral_zero]; positivity
  · let Kmax : ℝ≥0 := ⟨1 / Real.sqrt m, by positivity⟩
    let L_op : ℝ≥0 := ⟨(m : ℝ) / (s : ℝ), by positivity⟩
    have hL : ∀ k : Fin m, min ‖hadamardMat b A k‖₊ ‖(hadamardMat b A k).offDiagPart‖₊ ≤ L_op :=
      fun k ↦ (min_le_left _ _).trans <| by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ y i * sparseMaskVec m (S i) k
        have hmat : hadamardMat b A k = Matrix.of fun i j ↦ ((m : ℝ) / (s : ℝ)) * u i * u j := by
          ext i j; simp only [hadamardMat_apply, A, b, Matrix.vecMulVec_apply, Matrix.of_apply, u]
          rw [show y i * y j * (Real.sqrt ((m : ℝ) / (s : ℝ)) * sparseMaskVec m (S i) k) *
              (Real.sqrt ((m : ℝ) / (s : ℝ)) * sparseMaskVec m (S j) k) =
              (Real.sqrt ((m : ℝ) / (s : ℝ)) * Real.sqrt ((m : ℝ) / (s : ℝ))) *
                (y i * sparseMaskVec m (S i) k) * (y j * sparseMaskVec m (S j) k) by ring,
            Real.mul_self_sqrt (by positivity)]
        have hu_le : ‖u‖ ^ 2 ≤ 1 := by
          rw [EuclideanSpace.norm_sq_eq, show (1 : ℝ) = ‖y‖ ^ 2 by rw [hy, one_pow],
            EuclideanSpace.norm_sq_eq]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hk : k ∈ S i
          · simp [u, sparseMaskVec_apply, hk]
          · rw [show u i = 0 by simp [u, sparseMaskVec_apply, hk], norm_zero, zero_pow two_ne_zero]
            exact sq_nonneg _
        rw [hmat]
        exact (rankOne_scaled_opNorm_le (by positivity) u).trans
          (mul_le_of_le_one_right (by positivity) hu_le)
    let σ : ℝ := Real.sqrt 32 / (s : ℝ) * Real.sqrt W
    let K : ℝ := 4 / (s : ℝ)
    have htail : ∀ t : ℝ, 0 ≤ t →
        μ_Z.real {ω | t ≤ |vecQuadFormOffDiag A (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))|}
          ≤ 2 * Real.exp (-min (t ^ 2 / (2 * σ ^ 2)) (t / (2 * K))) := fun t ht ↦ by
      have hhdhw := measureReal_abs_vecQuadFormOffDiag_hadamard_ge_le_of_le hindep hsub
        (Kmax := Kmax) (fun _ ↦ le_rfl) b A hL ht
      have hK2 : (Kmax : ℝ) ^ 2 = (m : ℝ)⁻¹ := by
        change (1 / Real.sqrt m) ^ 2 = (m : ℝ)⁻¹
        rw [div_pow, one_pow, Real.sq_sqrt hm0.le, one_div]
      have hK4 : (Kmax : ℝ) ^ 4 = ((m : ℝ) ^ 2)⁻¹ := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hK2, inv_pow]
      rwa [show 64 * ((Kmax : ℝ) ^ 4 * ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n,
              (hadamardMat b A k).offDiagPart i j ^ 2) = 2 * σ ^ 2 by
            rw [hfrob, hK4, show σ ^ 2 = 32 / (s : ℝ) ^ 2 * W by
              dsimp [σ]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hW_nn]]
            field_simp [hm0.ne', hs0.ne']; ring,
        show 8 * ((Kmax : ℝ) ^ 2 * (L_op : ℝ)) = 2 * K by
          rw [hK2, show (L_op : ℝ) = (m : ℝ) / (s : ℝ) from rfl]; dsimp [K]
          field_simp [hm0.ne', hs0.ne']; ring] at hhdhw
    have hmom := (pow_moment_le_of_min_tail Measurable.of_discrete.aemeasurable
      (by positivity : 0 < σ) (by positivity : 0 < K) htail (by omega : 1 ≤ 2 * q)).2
    have hsq : Real.sqrt 32 * Real.sqrt (2 * (q : ℝ)) = 8 * Real.sqrt (q : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num), show (32 : ℝ) * (2 * (q : ℝ)) = 8 ^ 2 * (q : ℝ) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [show 16 * (σ * Real.sqrt (2 * q : ℕ) + K * (2 * q : ℕ)) =
        (128 / (s : ℝ)) * (Real.sqrt ((q : ℝ) * W) + (q : ℝ)) by
      dsimp [σ, K]; push_cast
      rw [show 16 * (Real.sqrt 32 / (s : ℝ) * Real.sqrt W * Real.sqrt (2 * (q : ℝ)) +
          4 / (s : ℝ) * (2 * (q : ℝ))) = 16 / (s : ℝ) * (Real.sqrt W *
          (Real.sqrt 32 * Real.sqrt (2 * (q : ℝ))) + 8 * (q : ℝ)) by ring, hsq,
        mul_left_comm (Real.sqrt W) 8, ← Real.sqrt_mul hW_nn, mul_comm W (q : ℝ)]; ring] at hmom
    have hint_nn : 0 ≤ ∫ ω, |vecQuadFormOffDiag A
        (fun i ↦ WithLp.toLp 2 (fun k ↦ b i k * X i ω k))| ^ (2 * q) ∂μ_Z :=
      integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _
    have h2q : (0 : ℝ) < (2 * q : ℕ) := Nat.cast_pos.mpr (by omega)
    exact (pow_le_pow_left₀ (Real.rpow_nonneg hint_nn _) hmom (2 * q)).trans_eq' (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hint_nn, one_div_mul_cancel h2q.ne', Real.rpow_one])

/-- **Sparse JL moment bound (`prop:djl-sparse-jl`)**: for `‖y‖ = 1`, `1 ≤ q`, `1 ≤ s ≤ m`, and
`(s : ℝ)^2 ≤ m * q`, the `(2q)`-th norm of `|‖Π y‖² - 1|` under `sparseJLSpaceMeasure m s n`
is at most `1040 * q / s`. -/
theorem sparseJLSpaceMeasure_moment_le {m s n q : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m) (hq : 1 ≤ q)
    (hsq : (s : ℝ) ^ 2 ≤ (m : ℝ) * (q : ℝ)) {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = 1) :
    (∫ p : (Fin n → Finset (Fin m)) × (Fin n → Fin m → Bool),
      |‖jlProjApply (matrixOfColumns (fun i ↦ sparseJLColVec m s (p.1 i) (p.2 i))) y‖ ^ 2 - 1| ^
        (2 * q) ∂sparseJLSpaceMeasure m s n) ^ (1 / (2 * q : ℝ)) ≤
      1040 * (q : ℝ) / (s : ℝ) := by
  have hm : 1 ≤ m := hs.trans hsm
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let ν := sparseSubsetLaw m s
  have : IsProbabilityMeasure ν := isProbabilityMeasure_sparseSubsetLaw hsm
  let μ_S : Measure (Fin n → Finset (Fin m)) := Measure.pi fun _ : Fin n ↦ ν
  let μ_Z : Measure (Fin n → Fin m → Bool) :=
    Measure.pi fun _ : Fin n ↦ rademacherProductMeasure (Fin m)
  let W : (Fin n → Finset (Fin m)) → ℝ := fun S ↦
    ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else y i ^ 2 * y j ^ 2 *
      ∑ k : Fin m, sparseMaskVec m (S i) k * sparseMaskVec m (S j) k
  have hW_nn : ∀ S, 0 ≤ W S := fun S ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ ↦ sparseMaskVec_mul_nonneg _ _ _)]
  have hae_card : ∀ᵐ S ∂μ_S, ∀ i : Fin n, #(S i) = s := ae_all_iff.mpr fun i ↦ by
    have hU1 : ν ((Finset.univ : Finset (Fin m)).powersetCard s : Set (Finset (Fin m))) = 1 := by
      dsimp only [ν]
      rw [sparseSubsetLaw_def]
      exact ProbabilityTheory.uniformOn_self (Finset.finite_toSet _)
        (Finset.powersetCard_nonempty.mpr (by simpa using hsm))
    have hU : ∀ᵐ S' ∂ν, #S' = s := (ae_iff.mpr (by
      rw [show {a : Finset (Fin m) | ¬#a = s} =
          ((Finset.univ : Finset (Fin m)).powersetCard s : Set (Finset (Fin m)))ᶜ by
        ext S'; simp [Finset.mem_powersetCard],
        measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ, hU1,
        tsub_self])).mono fun _ h ↦ h
    exact (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving.ae hU
  let F : (Fin n → Finset (Fin m)) × (Fin n → Fin m → Bool) → ℝ := fun p ↦
    |‖jlProjApply (matrixOfColumns (fun i ↦ sparseJLColVec m s (p.1 i) (p.2 i))) y‖ ^ 2 - 1| ^
      (2 * q)
  have h_outer : ∫ p, F p ∂sparseJLSpaceMeasure m s n ≤
      (128 / (s : ℝ)) ^ (2 * q) *
        ∫ S, (Real.sqrt ((q : ℝ) * W S) + (q : ℝ)) ^ (2 * q) ∂μ_S := by
    rw [show sparseJLSpaceMeasure m s n = μ_S.prod μ_Z from rfl, integral_prod F
      ((MemLp.of_discrete (p := 1) (μ := μ_S.prod μ_Z)).integrable le_rfl)]
    refine (integral_mono_ae ((MemLp.of_discrete (p := 1) (μ := μ_S)).integrable le_rfl)
      ((MemLp.of_discrete (p := 1) (μ := μ_S)).integrable le_rfl)
      (hae_card.mono fun S hS ↦ sparseJLSpaceMeasure_cond_moment_le hs hsm hq hy hS)).trans_eq ?_
    simp_rw [W, mul_pow, integral_const_mul]
  have hW_moment : (∫ S, W S ^ q ∂μ_S) ^ (1 / (q : ℝ)) ≤ 50 * (q : ℝ) := by
    let term : Fin n × Fin n → (Fin n → Finset (Fin m)) → ℝ := fun p S ↦
      if p.1 = p.2 then 0 else y p.1 ^ 2 * y p.2 ^ 2 *
        ∑ k : Fin m, sparseMaskVec m (S p.1) k * sparseMaskVec m (S p.2) k
    have hW_eq : W = ∑ p : Fin n × Fin n, term p := by
      funext S; simp only [W, term, Finset.sum_apply, Fintype.sum_prod_type]
    have hfin (p : Fin n × Fin n) : eLpNorm (term p) (q : ℝ≥0∞) μ_S ≠ ⊤ :=
      (MemLp.of_discrete (p := (q : ℝ≥0∞)) (μ := μ_S)).eLpNorm_lt_top.ne
    have htri : (eLpNorm W (q : ℝ≥0∞) μ_S).toReal ≤
        ∑ p : Fin n × Fin n, (eLpNorm (term p) (q : ℝ≥0∞) μ_S).toReal := by
      rw [← ENNReal.toReal_sum fun p _ ↦ hfin p]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun p _ ↦ hfin p)
        (hW_eq ▸ eLpNorm_sum_le (by exact_mod_cast hq))
    have hterm_le (p : Fin n × Fin n) : (eLpNorm (term p) (q : ℝ≥0∞) μ_S).toReal ≤
        (if p.1 = p.2 then 0 else y p.1 ^ 2 * y p.2 ^ 2) * (50 * (q : ℝ)) := by
      by_cases hp : p.1 = p.2
      · simp [term, hp]
      · have hnn : ∀ S, 0 ≤ term p S := fun S ↦ by
          simp only [term, hp, ↓reduceIte]
          exact mul_nonneg (by positivity)
            (Finset.sum_nonneg fun k _ ↦ sparseMaskVec_mul_nonneg _ _ _)
        rw [← integral_pow_rpow_eq_toReal_eLpNorm μ_S (term p) hq]
        have habs : (fun S ↦ |term p S| ^ q) = fun S ↦ (y p.1 ^ 2 * y p.2 ^ 2) ^ q *
            (∑ k : Fin m, sparseMaskVec m (S p.1) k * sparseMaskVec m (S p.2) k) ^ q := by
          funext S; rw [abs_of_nonneg (hnn S)]; simp [term, hp, mul_pow]
        rw [habs, integral_const_mul, Real.mul_rpow (by positivity)
          (integral_nonneg fun _ ↦ pow_nonneg (Finset.sum_nonneg fun _ _ ↦
            sparseMaskVec_mul_nonneg _ _ _) _),
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hq0.ne', Real.rpow_one, ite_eq_right_iff.mpr fun h ↦ absurd h hp]
        have hsp : (s : ℝ) ^ 2 / (m : ℝ) ≤ (q : ℝ) :=
          (div_le_iff₀ hm0).mpr (hsq.trans_eq (mul_comm _ _))
        have hinner := sparseMaskVec_inner_moment_le_of_le (n := n) hs hsm hp hq hsp
        have hsq_le : Real.sqrt ((s : ℝ) ^ 2 / (m : ℝ) * (q : ℝ)) ≤ (q : ℝ) :=
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hsp hq0.le)).trans_eq
            (by rw [← sq, Real.sqrt_sq hq0.le])
        exact mul_le_mul_of_nonneg_left (hinner.trans (by linarith)) (by positivity)
    have hsum_w : ∑ p : Fin n × Fin n, (if p.1 = p.2 then 0 else y p.1 ^ 2 * y p.2 ^ 2) ≤ 1 :=
      calc ∑ p : Fin n × Fin n, (if p.1 = p.2 then 0 else y p.1 ^ 2 * y p.2 ^ 2)
          ≤ ∑ p : Fin n × Fin n, y p.1 ^ 2 * y p.2 ^ 2 := Finset.sum_le_sum fun p _ ↦ by
            split_ifs <;> [positivity; exact le_rfl]
        _ = (∑ i : Fin n, y i ^ 2) * (∑ j : Fin n, y j ^ 2) := by
            simp only [Fintype.sum_prod_type]; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ‖y‖ ^ 2 * ‖y‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        _ = 1 := by rw [hy]; norm_num
    calc (∫ S, W S ^ q ∂μ_S) ^ (1 / (q : ℝ))
        = (eLpNorm W (q : ℝ≥0∞) μ_S).toReal := by
          rw [← integral_pow_rpow_eq_toReal_eLpNorm μ_S W hq]
          congr 2; ext S; rw [abs_of_nonneg (hW_nn S)]
      _ ≤ ∑ p : Fin n × Fin n, (eLpNorm (term p) (q : ℝ≥0∞) μ_S).toReal := htri
      _ ≤ (∑ p : Fin n × Fin n, if p.1 = p.2 then 0 else y p.1 ^ 2 * y p.2 ^ 2) * (50 * q) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun p _ ↦ hterm_le p
      _ ≤ 50 * (q : ℝ) := by nlinarith
  let g₁ : (Fin n → Finset (Fin m)) → ℝ := fun S ↦ Real.sqrt ((q : ℝ) * W S)
  have h_add_lp : (∫ S, (g₁ S + (q : ℝ)) ^ (2 * q) ∂μ_S) ^ (1 / (2 * q : ℝ)) ≤
      (∫ S, g₁ S ^ (2 * q) ∂μ_S) ^ (1 / (2 * q : ℝ)) + (q : ℝ) := by
    rw [show (2 * q : ℝ) = ((2 * q : ℕ) : ℝ) by push_cast; rfl]
    exact lp_norm_add_const_le μ_S g₁ (fun S ↦ Real.sqrt_nonneg _) q.cast_nonneg (by omega)
  have hg1_eq : (∫ S, g₁ S ^ (2 * q) ∂μ_S) ^ (1 / (2 * q : ℝ)) =
      Real.sqrt ((q : ℝ) * (∫ S, W S ^ q ∂μ_S) ^ (1 / (q : ℝ))) := by
    have hpow : (fun S ↦ g₁ S ^ (2 * q)) = fun S ↦ (q : ℝ) ^ q * W S ^ q := funext fun S ↦ by
      simp only [g₁]; rw [pow_mul, Real.sq_sqrt (mul_nonneg hq0.le (hW_nn S)), mul_pow]
    rw [hpow, integral_const_mul, Real.mul_rpow (by positivity)
        (integral_nonneg fun S ↦ pow_nonneg (hW_nn S) q), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), show (q : ℝ) * (1 / (2 * q : ℝ)) = 1 / 2 by
        field_simp [hq0.ne'], show 1 / (2 * q : ℝ) = (1 / (q : ℝ)) * (1 / 2) by ring,
      Real.rpow_mul (integral_nonneg fun S ↦ pow_nonneg (hW_nn S) q), ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
  have h_sum_le : (∫ S, (g₁ S + (q : ℝ)) ^ (2 * q) ∂μ_S) ^ (1 / (2 * q : ℝ)) ≤
      (65 / 8 : ℝ) * q := by
    have hsqrt50 : Real.sqrt 50 ≤ 57 / 8 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have hg1_le : (∫ S, g₁ S ^ (2 * q) ∂μ_S) ^ (1 / (2 * q : ℝ)) ≤ (57 / 8 : ℝ) * (q : ℝ) := by
      rw [hg1_eq]
      calc Real.sqrt ((q : ℝ) * (∫ S, W S ^ q ∂μ_S) ^ (1 / (q : ℝ)))
          ≤ Real.sqrt (50 * (q : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hW_moment hq0.le])
        _ = Real.sqrt 50 * (q : ℝ) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hq0.le]
        _ ≤ (57 / 8 : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_right hsqrt50 hq0.le
    linarith
  have hF_nn : 0 ≤ ∫ p, F p ∂sparseJLSpaceMeasure m s n :=
    integral_nonneg fun p ↦ pow_nonneg (abs_nonneg _) _
  calc (∫ p, F p ∂sparseJLSpaceMeasure m s n) ^ (1 / (2 * q : ℝ))
      ≤ ((128 / (s : ℝ)) ^ (2 * q) * ∫ S, (g₁ S + (q : ℝ)) ^ (2 * q) ∂μ_S) ^
          (1 / (2 * q : ℝ)) := Real.rpow_le_rpow hF_nn h_outer (by positivity)
    _ = (128 / (s : ℝ)) * (∫ S, (g₁ S + (q : ℝ)) ^ (2 * q) ∂μ_S) ^ (1 / (2 * q : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ pow_nonneg (by
            dsimp [g₁]; positivity) _), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((2 * q : ℕ) : ℝ) * (1 / (2 * q : ℝ)) = 1 by push_cast; field_simp [hq0.ne'],
          Real.rpow_one]
    _ ≤ (128 / (s : ℝ)) * ((65 / 8 : ℝ) * (q : ℝ)) :=
        mul_le_mul_of_nonneg_left h_sum_le (by positivity)
    _ = 1040 * (q : ℝ) / (s : ℝ) := by ring

/-- **Explicit constructive Sparse JL theorem (`prop:djl-sparse-jl`)**:
`sparseJLMatrixMeasure m s n` is `(ε, δ)`-geometry preserving whenever `0 < ε`, `0 < δ`,
`1 ≤ s ≤ m`, `(s : ℝ)^2 ≤ m * q`, and `2080 * q ≤ s * ε` with `q = max 1 ⌈log (1 / δ)⌉₊`. -/
theorem sparseJLMatrixMeasure_isGeometryPreserving {m s n : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hs : 1 ≤ s) (hsm : s ≤ m)
    (hsq : (s : ℝ) ^ 2 ≤ (m : ℝ) * (max 1 ⌈Real.log (1 / δ)⌉₊ : ℕ))
    (hsε : 2080 * (max 1 ⌈Real.log (1 / δ)⌉₊ : ℕ) ≤ (s : ℝ) * ε) :
    IsGeometryPreserving (sparseJLMatrixMeasure m s n) ε δ := by
  have := isProbabilityMeasure_sparseJLMatrixMeasure n hsm
  have := isProbabilityMeasure_sparseJLSpaceMeasure n hsm
  set q : ℕ := max 1 ⌈Real.log (1 / δ)⌉₊
  have hq : 1 ≤ q := le_max_left 1 _
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  refine isGeometryPreserving_of_forall_nonzero_abs_ge_le hδ0.le fun x hx ↦ ?_
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let y : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by simp [y, norm_smul, inv_mul_cancel₀ hx0.ne']
  have hscale (M : Matrix (Fin m) (Fin n) ℝ) :
      ‖jlProjApply M x‖ ^ 2 - ‖x‖ ^ 2 = ‖x‖ ^ 2 * (‖jlProjApply M y‖ ^ 2 - 1) := by
    have hlin : jlProjApply M x = ‖x‖ • jlProjApply M y := by
      ext k; simp only [jlProjApply_apply, PiLp.smul_apply, smul_eq_mul, y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show M k i * x i = ‖x‖ * (M k i * (‖x‖⁻¹ * x i)) by
        calc M k i * x i = (‖x‖ * ‖x‖⁻¹) * (M k i * x i) := by
              rw [mul_inv_cancel₀ hx0.ne', one_mul]
          _ = _ := by ring]
    rw [hlin, norm_smul, Real.norm_of_nonneg hx0.le, mul_pow]; ring
  rw [sparseJLMatrixMeasure_def, measureReal_def, Measure.map_apply_of_aemeasurable
    Measurable.of_discrete.aemeasurable (measurableSet_abs_jlProjApply_sub_ge x (ε * ‖x‖ ^ 2)),
    ← measureReal_def]
  let Z : (Fin n → Finset (Fin m)) × (Fin n → Fin m → Bool) → ℝ := fun p ↦
    |‖jlProjApply (matrixOfColumns (fun i ↦ sparseJLColVec m s (p.1 i) (p.2 i))) y‖ ^ 2 - 1|
  have hpre : ((fun p : (Fin n → Finset (Fin m)) × (Fin n → Fin m → Bool) ↦
      matrixOfColumns (fun i ↦ sparseJLColVec m s (p.1 i) (p.2 i))) ⁻¹'
        {M | ε * ‖x‖ ^ 2 ≤ |‖jlProjApply M x‖ ^ 2 - ‖x‖ ^ 2|}) = {p | ε ≤ Z p} := by
    ext p; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Z, hscale, abs_mul,
      abs_of_pos (sq_pos_of_pos hx0)]
    rw [mul_comm ε, mul_le_mul_iff_right₀ (sq_pos_of_pos hx0)]
  rw [hpre]
  have hmarkov : (sparseJLSpaceMeasure m s n).real {p | ε ≤ Z p} ≤
      (∫ p, Z p ^ (2 * q) ∂sparseJLSpaceMeasure m s n) / ε ^ (2 * q) :=
    (measureReal_mono (fun _ hp ↦ pow_le_pow_left₀ hε0.le hp (2 * q)) (measure_ne_top _ _)).trans
      ((le_div_iff₀' (pow_pos hε0 _)).mpr (mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun _ ↦ pow_nonneg (abs_nonneg _) _)
        ((MemLp.of_discrete (p := 1) (μ := sparseJLSpaceMeasure m s n)).integrable le_rfl) _))
  have hint_nn : 0 ≤ ∫ p, Z p ^ (2 * q) ∂sparseJLSpaceMeasure m s n :=
    integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _
  have hint_le : ∫ p, Z p ^ (2 * q) ∂sparseJLSpaceMeasure m s n ≤
      (1040 * (q : ℝ) / (s : ℝ)) ^ (2 * q) :=
    (pow_le_pow_left₀ (Real.rpow_nonneg hint_nn _)
      (sparseJLSpaceMeasure_moment_le (n := n) hs hsm hq hsq hy) (2 * q)).trans_eq' (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hint_nn,
        show (1 / (2 * q : ℝ)) * ((2 * q : ℕ) : ℝ) = 1 by push_cast; field_simp [hq0.ne'],
        Real.rpow_one])
  have hpow_le : (1040 * (q : ℝ) / (s : ℝ) / ε) ^ (2 * q) ≤ (1 / 2 : ℝ) ^ (2 * q) :=
    pow_le_pow_left₀ (by positivity)
      (by rw [div_div, div_le_div_iff₀ (by positivity) zero_lt_two]; linarith) _
  have h4 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_three]
  calc (sparseJLSpaceMeasure m s n).real {p | ε ≤ Z p}
      ≤ (∫ p, Z p ^ (2 * q) ∂sparseJLSpaceMeasure m s n) / ε ^ (2 * q) := hmarkov
    _ ≤ (1040 * (q : ℝ) / (s : ℝ) / ε) ^ (2 * q) := by
        rw [div_pow]; exact div_le_div_of_nonneg_right hint_le (pow_nonneg hε0.le _)
    _ ≤ (1 / 2 : ℝ) ^ (2 * q) := hpow_le
    _ = (1 / 4 : ℝ) ^ q := by rw [pow_mul]; norm_num
    _ ≤ (Real.exp (-1)) ^ q := pow_le_pow_left₀ (by positivity) h4 q
    _ = Real.exp (-(q : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (neg_le_neg
          ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈Real.log (1 / δ)⌉₊)))
    _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

/-- **Sparse JL existence theorem (`prop:djl-sparse-jl`)**: there exist universal constants
`C_s, C_m > 0` such that for all `n` and `0 < ε, δ < 1 / 2`, the `s`-sparse JL distribution with
`s ≤ C_s * ε⁻¹ * log (1 / δ)` and `m ≤ C_m * ε⁻² * log (1 / δ)` is `(ε, δ)`-geometry
preserving. -/
theorem sparseJLMatrixMeasure_exists_isGeometryPreserving :
    ∃ (C_s C_m : ℝ), 0 < C_s ∧ 0 < C_m ∧
      ∀ (n : ℕ) {ε δ : ℝ}, 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
        ∃ (m s : ℕ), 1 ≤ s ∧ s ≤ m ∧
          (s : ℝ) ≤ C_s * ε⁻¹ * Real.log (1 / δ) ∧
          (m : ℝ) ≤ C_m * ε⁻¹ ^ 2 * Real.log (1 / δ) ∧
          IsGeometryPreserving (sparseJLMatrixMeasure m s n) ε δ := by
  refine ⟨6243, 13000000, by norm_num, by norm_num, fun n {ε δ} hε0 hε1 hδ0 hδ1 ↦ ?_⟩
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := lt_of_pow_lt_pow_left₀ 2 zero_le_two
      (by rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_three])
    linarith [Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.log_lt_log (Real.exp_pos (1 / 2)) hexp, Real.log_exp (1 / 2 : ℝ)]
  have hlog_ge : (1 / 2 : ℝ) < Real.log (1 / δ) :=
    hlog2.trans (Real.log_lt_log zero_lt_two ((lt_div_iff₀ hδ0).mpr (by linarith)))
  let q : ℕ := max 1 ⌈Real.log (1 / δ)⌉₊
  have hq1 : 1 ≤ q := le_max_left 1 _
  have hq_le : (q : ℝ) ≤ 3 * Real.log (1 / δ) := by
    have hceil : (⌈Real.log (1 / δ)⌉₊ : ℝ) ≤ 3 * Real.log (1 / δ) :=
      (Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log (1 / δ))).le.trans (by linarith)
    push_cast [q]; exact max_le (by linarith) hceil
  let s : ℕ := ⌈2080 * (q : ℝ) * ε⁻¹⌉₊
  have hs1 : 1 ≤ s := Nat.ceil_pos.mpr (by positivity)
  have hsε : 2080 * (q : ℝ) ≤ (s : ℝ) * ε :=
    (div_le_iff₀ hε0).mp (by simpa [div_eq_mul_inv] using Nat.le_ceil (2080 * (q : ℝ) * ε⁻¹))
  have hε_inv : 2 < ε⁻¹ := by rw [← one_div]; exact (lt_div_iff₀ hε0).mpr (by linarith)
  have hs_le : (s : ℝ) ≤ 2081 * (q : ℝ) * ε⁻¹ := by
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have h1 : (1 : ℝ) ≤ (q : ℝ) * ε⁻¹ := by nlinarith
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  let m : ℕ := max s ⌈(s : ℝ) ^ 2 / (q : ℝ)⌉₊
  have hsm : s ≤ m := le_max_left _ _
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hsq : (s : ℝ) ^ 2 ≤ (m : ℝ) * (q : ℝ) :=
    (div_le_iff₀ hq0).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right s _)))
  have hm_le : (m : ℝ) ≤ 13000000 * ε⁻¹ ^ 2 * Real.log (1 / δ) := by
    have hsq_q : (s : ℝ) ^ 2 / (q : ℝ) ≤ 2081 ^ 2 * (q : ℝ) * ε⁻¹ ^ 2 := by
      rw [div_le_iff₀ hq0]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le 2).trans_eq (by ring)
    have hq_eps : (q : ℝ) * ε⁻¹ ^ 2 ≤ 3 * Real.log (1 / δ) * ε⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_right hq_le (sq_nonneg _)
    have hm1 : (⌈(s : ℝ) ^ 2 / (q : ℝ)⌉₊ : ℝ) ≤ 13000000 * ε⁻¹ ^ 2 * Real.log (1 / δ) := by
      have hceil_m := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (s : ℝ) ^ 2 / (q : ℝ))).le
      have h1_le : (1 : ℝ) ≤ 2 * ε⁻¹ ^ 2 * Real.log (1 / δ) := by nlinarith
      nlinarith
    have hm2 : (s : ℝ) ≤ 13000000 * ε⁻¹ ^ 2 * Real.log (1 / δ) := by
      have hs_m : (s : ℝ) ≤ 2081 * (q : ℝ) * ε⁻¹ ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ (q : ℝ) by positivity]
      nlinarith
    dsimp [m]; push_cast; exact max_le hm2 hm1
  refine ⟨m, s, hs1, hsm, ?_, hm_le,
    sparseJLMatrixMeasure_isGeometryPreserving hε0 hδ0 hs1 hsm hsq hsε⟩
  have h1 : (q : ℝ) * ε⁻¹ ≤ 3 * Real.log (1 / δ) * ε⁻¹ :=
    mul_le_mul_of_nonneg_right hq_le (by positivity)
  nlinarith [show 0 ≤ ε⁻¹ * Real.log (1 / δ) by positivity]

/-- **Two-sided Θ(·) sparse JL existence theorem (`prop:djl-sparse-jl`)**: there exist universal
constants `c_s, C_s, c_m, C_m > 0` such that for all `n` and `0 < ε, δ < 1 / 2`, the `s`-sparse
JL distribution with `c_s * ε⁻¹ * log (1 / δ) ≤ s ≤ C_s * ε⁻¹ * log (1 / δ)` and
`c_m * ε⁻¹ ^ 2 * log (1 / δ) ≤ m ≤ C_m * ε⁻¹ ^ 2 * log (1 / δ)` is `(ε, δ)`-geometry preserving. -/
theorem sparseJLMatrixMeasure_exists_isGeometryPreserving_theta :
    ∃ (c_s C_s c_m C_m : ℝ), 0 < c_s ∧ 0 < C_s ∧ 0 < c_m ∧ 0 < C_m ∧
      ∀ (n : ℕ) {ε δ : ℝ}, 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
        ∃ (m s : ℕ), 1 ≤ s ∧ s ≤ m ∧
          (c_s * ε⁻¹ * Real.log (1 / δ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ C_s * ε⁻¹ * Real.log (1 / δ)) ∧
          (c_m * ε⁻¹ ^ 2 * Real.log (1 / δ) ≤ (m : ℝ) ∧
            (m : ℝ) ≤ C_m * ε⁻¹ ^ 2 * Real.log (1 / δ)) ∧
          IsGeometryPreserving (sparseJLMatrixMeasure m s n) ε δ := by
  refine ⟨2080, 6243, 2080 ^ 2, 13000000, by norm_num, by norm_num, by norm_num, by norm_num,
    fun n {ε δ} hε0 hε1 hδ0 hδ1 ↦ ?_⟩
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := lt_of_pow_lt_pow_left₀ 2 zero_le_two
      (by rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_three])
    linarith [Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.log_lt_log (Real.exp_pos (1 / 2)) hexp, Real.log_exp (1 / 2 : ℝ)]
  have hlog_ge : (1 / 2 : ℝ) < Real.log (1 / δ) :=
    hlog2.trans (Real.log_lt_log zero_lt_two ((lt_div_iff₀ hδ0).mpr (by linarith)))
  let q : ℕ := max 1 ⌈Real.log (1 / δ)⌉₊
  have hq1 : 1 ≤ q := le_max_left 1 _
  have hlog_le_q : Real.log (1 / δ) ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈Real.log (1 / δ)⌉₊)
  have hq_le : (q : ℝ) ≤ 3 * Real.log (1 / δ) := by
    have hceil : (⌈Real.log (1 / δ)⌉₊ : ℝ) ≤ 3 * Real.log (1 / δ) :=
      (Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log (1 / δ))).le.trans (by linarith)
    push_cast [q]; exact max_le (by linarith) hceil
  let s : ℕ := ⌈2080 * (q : ℝ) * ε⁻¹⌉₊
  have hs1 : 1 ≤ s := Nat.ceil_pos.mpr (by positivity)
  have hs_ge_q : 2080 * (q : ℝ) * ε⁻¹ ≤ (s : ℝ) := Nat.le_ceil _
  have hsε : 2080 * (q : ℝ) ≤ (s : ℝ) * ε :=
    (div_le_iff₀ hε0).mp (by simpa [div_eq_mul_inv] using hs_ge_q)
  have hε_inv : 2 < ε⁻¹ := by rw [← one_div]; exact (lt_div_iff₀ hε0).mpr (by linarith)
  have hs_le : (s : ℝ) ≤ 2081 * (q : ℝ) * ε⁻¹ := by
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have h1 : (1 : ℝ) ≤ (q : ℝ) * ε⁻¹ := by nlinarith
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  let m : ℕ := max s ⌈(s : ℝ) ^ 2 / (q : ℝ)⌉₊
  have hsm : s ≤ m := le_max_left _ _
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hsq : (s : ℝ) ^ 2 ≤ (m : ℝ) * (q : ℝ) :=
    (div_le_iff₀ hq0).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right s _)))
  have hs_lo : 2080 * ε⁻¹ * Real.log (1 / δ) ≤ (s : ℝ) := by
    nlinarith [show 0 ≤ ε⁻¹ by positivity]
  have hs_hi : (s : ℝ) ≤ 6243 * ε⁻¹ * Real.log (1 / δ) := by
    have h1 : (q : ℝ) * ε⁻¹ ≤ 3 * Real.log (1 / δ) * ε⁻¹ :=
      mul_le_mul_of_nonneg_right hq_le (by positivity)
    nlinarith [show 0 ≤ ε⁻¹ * Real.log (1 / δ) by positivity]
  have hm_lo : 2080 ^ 2 * ε⁻¹ ^ 2 * Real.log (1 / δ) ≤ (m : ℝ) := by
    have hsq_lo : (2080 * (q : ℝ) * ε⁻¹) ^ 2 ≤ (m : ℝ) * (q : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hs_ge_q 2).trans hsq
    have hm_q : 2080 ^ 2 * ε⁻¹ ^ 2 * (q : ℝ) ≤ (m : ℝ) :=
      le_of_mul_le_mul_right (by linarith [show (2080 * (q : ℝ) * ε⁻¹) ^ 2 =
        (2080 ^ 2 * ε⁻¹ ^ 2 * (q : ℝ)) * (q : ℝ) by ring]) hq0
    nlinarith [show 0 ≤ ε⁻¹ ^ 2 by positivity]
  have hm_hi : (m : ℝ) ≤ 13000000 * ε⁻¹ ^ 2 * Real.log (1 / δ) := by
    have hsq_q : (s : ℝ) ^ 2 / (q : ℝ) ≤ 2081 ^ 2 * (q : ℝ) * ε⁻¹ ^ 2 := by
      rw [div_le_iff₀ hq0]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le 2).trans_eq (by ring)
    have hq_eps : (q : ℝ) * ε⁻¹ ^ 2 ≤ 3 * Real.log (1 / δ) * ε⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_right hq_le (sq_nonneg _)
    have hm1 : (⌈(s : ℝ) ^ 2 / (q : ℝ)⌉₊ : ℝ) ≤ 13000000 * ε⁻¹ ^ 2 * Real.log (1 / δ) := by
      have hceil_m := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (s : ℝ) ^ 2 / (q : ℝ))).le
      have h1_le : (1 : ℝ) ≤ 2 * ε⁻¹ ^ 2 * Real.log (1 / δ) := by nlinarith
      nlinarith
    have hm2 : (s : ℝ) ≤ 13000000 * ε⁻¹ ^ 2 * Real.log (1 / δ) := by
      have hs_m : (s : ℝ) ≤ 2081 * (q : ℝ) * ε⁻¹ ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ (q : ℝ) by positivity]
      nlinarith
    dsimp [m]; push_cast; exact max_le hm2 hm1
  exact ⟨m, s, hs1, hsm, ⟨hs_lo, hs_hi⟩, ⟨hm_lo, hm_hi⟩,
    sparseJLMatrixMeasure_isGeometryPreserving hε0 hδ0 hs1 hsm hsq hsε⟩

end SparseJL

end Papers.arxiv_2402_10232
