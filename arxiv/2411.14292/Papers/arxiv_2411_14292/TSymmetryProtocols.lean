module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Chenghong Zhu, Keming He,
   Yingjian Liu, Xin Wang, "Hypothesis testing of symmetry in quantum dynamics",
   arXiv:2411.14292 (v1), https://arxiv.org/abs/2411.14292. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.LinkProduct
public import Papers.arxiv_2411_14292.BoundsAndOptimality
public import Papers.arxiv_2411_14292.SU2Integration
public import Papers.arxiv_2411_14292.Setup

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit T-Symmetry Testing Protocols and Naive Repetitions

Formalizes the qubit T-symmetry (real orthogonal group $O(2) \subset U(2)$) parallel testing
protocols and naive repetition protocols from `arXiv:2411.14292v1`:

1. **Transpose trick and Bell-pair matching states**: the maximally entangled state
   `bellPhiPlus`, the transpose identity `transpose_trick`, general `k`-pair Bell matching states
   `bellMatchingState`, exact $O(2)$-invariance for all `k` and permutations, trace formulas for
   $M = U U^T$ on $SU(2)$, and cycle-based overlap formulas for 2-, 4-, and 6-cycles.
2. **Optimal T-symmetry testing states (2, 4, and 6 slots)**: `tSymState2`, `tSymState4`, and
   the repaired 6-slot state `tSymState6`, each with unit norm, exact $O(2)$-invariance,
   common-eigenstate certification, exact $SU(2)$ transition amplitude, and exact Haar
   performance-operator trace ($1/3$, $1/6$, $1/10$).
3. **Naive repetition protocols**: general $2k$-slot repeated Bell protocol `tSymRepState`
   achieving exact Type-II error $1/(2k + 1)$ (specializing to $1/5$ for $2+2$ and $1/7$ for
   $2+2+2$), and the 6-slot $4+2$ repetition state `tSymRep42State` achieving $5/42$.

## Main declarations

* **Bell states and transpose trick**: `bellPhiPlus`, `bellPhiPlus_def`, `bellPhiPlus_apply`,
  `norm_bellPhiPlus`, `transpose_trick`, `bellPhiPlus_orthogonal_fixed`,
  `isCommonEigenstate_bellPhiPlus`, `bellMatchingState`, `bellMatchingState_def`,
  `bellMatchingState_apply`, `norm_bellMatchingState`, `bellMatchingState_orthogonal_fixed`,
  `isCommonEigenstate_bellMatchingState`, `su2_mul_transpose_trace`, `su2_mul_transpose_det`,
  `su2_mul_transpose_sq_trace`, `su2_mul_transpose_cube_trace`,
  `inner_bellMatchingState_unitaryTensorPow_self`, `inner_bellPhiPlus_su2`,
  `inner_bellMatchingState_su2_self`, `inner_bellMatchingState4_cross_su2`,
  `tSym6Perm051423`, `inner_bellMatchingState6_cross_su2`.
* **Performance-operator & parallel-comb bridges**: `trace_performanceOp_haar_pure_eq_integral`,
  `isCommonEigenstate_haarOrthogonal_of_fixed`,
  `typeIError_parallelProtocolComb_of_orthogonal_fixed`,
  `typeIIError_parallelProtocolComb_eq_re_trace`.
* **Optimal T-symmetry protocols**: `tSymState2`, `tSymState2_def`, `norm_tSymState2`,
  `tSymState2_orthogonal_fixed`, `isCommonEigenstate_tSymState2`, `tSymState2_amplitude`,
  `tSymState2_typeIIError`, `tSymState2_typeIIError_re`, `tSymState4`, `tSymState4_def`,
  `norm_tSymState4`, `tSymState4_orthogonal_fixed`, `isCommonEigenstate_tSymState4`,
  `tSymState4_amplitude`, `tSymState4_typeIIError`, `tSymState4_typeIIError_re`,
  `tSymState6`, `tSymState6_def`, `norm_tSymState6`, `tSymState6_orthogonal_fixed`,
  `isCommonEigenstate_tSymState6`, `tSymState6_amplitude`, `tSymState6_typeIIError`,
  `tSymState6_typeIIError_re`.
* **Naive repetition protocols**: `tSymRepState`, `tSymRepState_def`, `norm_tSymRepState`,
  `tSymRepState_orthogonal_fixed`, `isCommonEigenstate_tSymRepState`, `tSymRepState_amplitude`,
  `tSymRepState_typeIIError`, `tSymRepState_typeIIError_re`, `tSymRep22_typeIIError`,
  `tSymRep222_typeIIError`, `tSymRep42State`, `tSymRep42State_def`, `tSymRep42State_apply`,
  `norm_tSymRep42State`, `tSymRep42State_orthogonal_fixed`, `isCommonEigenstate_tSymRep42State`,
  `tSymRep42State_amplitude`, `tSymRep42State_typeIIError`, `tSymRep42State_typeIIError_re`.

## Source correspondence

From `arXiv:2411.14292v1` (`PRA_v2.tex`):
* Main text (§Explicit Protocols, T-symmetry & Table 1 `\label{table:t_symmetry_input}`):
  `bellPhiPlus`, `transpose_trick`, `tSymState2`, `tSymState4`, `tSymState6`, `tSymRepState`.
* Appendix `\label{exmp:Tsym}` & Proof for Example `\label{exmp:Tsym}` (Eq. (S31)):
  `tSymState2_typeIIError`, `tSymState4_typeIIError`, `tSymState6_amplitude`,
  `tSymState6_typeIIError`.
* Appendix naive repetition examples and $2k$-slot proposition:
  `tSymRepState_typeIIError`, `tSymRep22_typeIIError`, `tSymRep222_typeIIError`,
  `tSymRep42State`, `tSymRep42State_typeIIError`.

## Formalization Notes

In `arXiv:2411.14292v1` (`PRA_v2.tex`, Table 1 and Example `\label{exmp:Tsym}`), the first
matching term of the 6-slot T-symmetry input state is printed as
$|\Phi^+\rangle_{05}|\Phi^+\rangle_{13}|\Phi^+\rangle_{24}$. This module formalizes the
repaired matching $|\Phi^+\rangle_{05}|\Phi^+\rangle_{14}|\Phi^+\rangle_{23}$ (`tSym6Perm051423`),
which restores unit norm, pairwise 6-cycle overlaps among all three terms, the exact Eq. (S31)
amplitude $x^3 - 6x^2y + 6xy^2 - y^3$, and exact Type-II error $1/10$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_14292

open MeasureTheory Metric Real
open scoped InnerProductSpace Kronecker Matrix

/-! ### 1. Performance-operator bridge and sphere-unit helpers -/

section PerformanceBridge

private def sphereUnitPoint : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨WithLp.toLp 2 ![1, 0, 0, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_four]⟩

private lemma coe_su2OfSphere_sphereUnitPoint :
    (su2OfSphere sphereUnitPoint : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sphereUnitPoint]

private lemma norm_eq_one_of_su2_amplitude {m : ℕ} {ψ : EuclideanSpace ℂ (Fin m → Fin 2)}
    (h : ⟪ψ, WithLp.toLp 2 (unitaryTensorPow m
      (su2OfSphere sphereUnitPoint : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ψ.ofLp)⟫_ℂ = 1) :
    ‖ψ‖ = 1 := by
  rw [coe_su2OfSphere_sphereUnitPoint, unitaryTensorPow_one, Matrix.one_mulVec,
    WithLp.toLp_ofLp, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖ψ‖ ^ 2 = 1 := Complex.ofReal_injective <| by
    rw [Complex.ofReal_pow, Complex.ofReal_one]
    exact h
  nlinarith [norm_nonneg ψ]

/-- Exact reduction of the Haar-unitary performance-operator trace against a pure projector
`(|ψ⟩⟨ψ|)^* ⊗ |ψ⟩⟨ψ|` to the uniform `S³` expectation of `‖⟪ψ, U^⊗m ψ⟫‖²`. -/
theorem trace_performanceOp_haar_pure_eq_integral (m : ℕ)
    (ψ : EuclideanSpace ℂ (Fin m → Fin 2)) :
    (performanceOp (haarUnitaryMeasure (Fin 2)) m *
        ((Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)).map star ⊗ₖ
          Matrix.vecMulVec ψ.ofLp (star ψ.ofLp))).trace =
      ((∫ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          ‖⟪ψ, WithLp.toLp 2 (unitaryTensorPow m
            (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ψ.ofLp)⟫_ℂ‖ ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4)) : ℝ) : ℂ) := by
  rw [← stateProj_def, ← stateChoiTest_def,
    ← expectation_abs_sq_eq_trace_performanceOp (haarUnitaryMeasure (Fin 2)) ψ]
  congr 1
  simpa [haarUnitaryMeasure_def, unitaryTensorPow_def] using
    integral_haarProb_u2_abs_sq_pow_eq_uniformSphere m 1 ψ

private lemma trace_performanceOp_of_real_amplitude (m : ℕ)
    (ψ : EuclideanSpace ℂ (Fin m → Fin 2)) (f : ℝ → ℝ → ℝ)
    (hf : Continuous fun x : ℝ ↦ (f x (1 - x)) ^ 2)
    (hamp : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ⟪ψ, WithLp.toLp 2 (unitaryTensorPow m
        (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ψ.ofLp)⟫_ℂ =
        ((f (p.1 0 ^ 2 + p.1 2 ^ 2) (p.1 1 ^ 2 + p.1 3 ^ 2) : ℝ) : ℂ)) :
    (performanceOp (haarUnitaryMeasure (Fin 2)) m *
        ((Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)).map star ⊗ₖ
          Matrix.vecMulVec ψ.ofLp (star ψ.ofLp))).trace =
      ((∫ x in (0 : ℝ)..1, (f x (1 - x)) ^ 2 : ℝ) : ℂ) := by
  rw [trace_performanceOp_haar_pure_eq_integral]
  congr 1
  simp_rw [hamp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact integral_uniformSphere4_pair_02_eq_intervalIntegral (fun x y ↦ (f x y) ^ 2) hf

/-- Any state `ψ` fixed by `O^⊗m` for all `O ∈ O(2)` is a common eigenstate of
`haarOrthogonalMeasure (Fin 2)`. -/
theorem isCommonEigenstate_haarOrthogonal_of_fixed {m : ℕ}
    {ψ : EuclideanSpace ℂ (Fin m → Fin 2)}
    (hfix : ∀ O : Matrix.orthogonalGroup (Fin 2) ℝ,
      unitaryTensorPow m
        ((orthogonalToUnitaryHom (Fin 2) O : Matrix.unitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ψ.ofLp = ψ.ofLp) :
    IsCommonEigenstate (haarOrthogonalMeasure (Fin 2)) m ψ := by
  rw [isCommonEigenstate_iff]
  filter_upwards [ae_isTSymmetric_haarOrthogonalMeasure (Fin 2)] with U hU
  obtain ⟨O, rfl⟩ := (isTSymmetric_iff_exists_orthogonalGroup U).mp hU
  exact ⟨1, by rw [hfix O, one_smul]⟩

/-- Any unit vector `ψ` fixed by `O^⊗m` for all `O ∈ O(2)` defines a zero Type-I error
parallel T-symmetry testing protocol. -/
theorem typeIError_parallelProtocolComb_of_orthogonal_fixed {m : ℕ}
    {ψ : EuclideanSpace ℂ (Fin m → Fin 2)} (hψ : ‖ψ‖ = 1)
    (hfix : ∀ O : Matrix.orthogonalGroup (Fin 2) ℝ,
      unitaryTensorPow m
        ((orthogonalToUnitaryHom (Fin 2) O : Matrix.unitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ψ.ofLp = ψ.ofLp) :
    typeIError (haarOrthogonalMeasure (Fin 2)) m (parallelProtocolComb ψ) = 0 :=
  typeIError_parallelProtocolComb (haarOrthogonalMeasure (Fin 2)) hψ
    (isCommonEigenstate_haarOrthogonal_of_fixed hfix)

/-- The Type-II error of `parallelProtocolComb ψ` equals the real part of the performance-operator
trace against `(|ψ⟩⟨ψ|)^* ⊗ |ψ⟩⟨ψ|`. -/
theorem typeIIError_parallelProtocolComb_eq_re_trace (m : ℕ)
    (ψ : EuclideanSpace ℂ (Fin m → Fin 2)) :
    typeIIError (haarUnitaryMeasure (Fin 2)) m (parallelProtocolComb ψ) =
      (performanceOp (haarUnitaryMeasure (Fin 2)) m *
        ((Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)).map star ⊗ₖ
          Matrix.vecMulVec ψ.ofLp (star ψ.ofLp))).trace.re := by
  rw [typeIIError_parallelProtocolComb, stateChoiTest_def, stateProj_def]

end PerformanceBridge

/-! ### 2. Bell state, transpose trick, and `k`-pair Bell matching states -/

section BellMatching

/-- The two-qubit maximally entangled Bell state
$|\Phi^+\rangle = (|00\rangle + |11\rangle)/\sqrt{2}$ in `EuclideanSpace ℂ (Fin 2 → Fin 2)`. -/
def bellPhiPlus : EuclideanSpace ℂ (Fin 2 → Fin 2) :=
  WithLp.toLp 2 (fun b : Fin 2 → Fin 2 ↦
    if b 0 = b 1 then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0)

/-- Definitional unfolding of `bellPhiPlus`. -/
theorem bellPhiPlus_def :
    bellPhiPlus = WithLp.toLp 2 (fun b : Fin 2 → Fin 2 ↦
      if b 0 = b 1 then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0) :=
  rfl

/-- Coordinate evaluation of `bellPhiPlus`. -/
@[simp, grind =]
theorem bellPhiPlus_apply (b : Fin 2 → Fin 2) :
    bellPhiPlus b = if b 0 = b 1 then (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) else 0 :=
  rfl

/-- `bellPhiPlus` has unit Euclidean norm. -/
theorem norm_bellPhiPlus : ‖bellPhiPlus‖ = 1 := by
  have hsq : ‖bellPhiPlus‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ b : Fin 2 → Fin 2, ‖bellPhiPlus b‖ ^ 2) =
        ∑ a : Fin 2, ∑ c : Fin 2, ‖bellPhiPlus ![a, c]‖ ^ 2 := by
      let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
        ⟨fun p ↦ ![p.1, p.2], fun b ↦ (b 0, b 1),
          fun _ ↦ by ext <;> simp, fun b ↦ by ext i; fin_cases i <;> rfl⟩
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      rfl
    rw [hsum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [bellPhiPlus_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, zero_ne_one, one_ne_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, zero_add, Complex.norm_real, Real.norm_eq_abs,
      abs_inv, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg bellPhiPlus]

private lemma unitaryTensorPow_two_mulVec_bellPhiPlus (U : Matrix (Fin 2) (Fin 2) ℂ)
    (b : Fin 2 → Fin 2) :
    (unitaryTensorPow 2 U *ᵥ bellPhiPlus.ofLp) b =
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (U * Uᵀ) (b 0) (b 1) := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    ⟨fun p ↦ ![p.1, p.2], fun c ↦ (c 0, c 1),
      fun _ ↦ by ext <;> simp, fun c ↦ by ext i; fin_cases i <;> rfl⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [e, Equiv.coe_fn_mk, unitaryTensorPow_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, bellPhiPlus_apply, ↓reduceIte, zero_ne_one, one_ne_zero,
    mul_zero, add_zero, zero_add, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  ring

/-- **Transpose trick:**
$(U \otimes U)|\Phi^+\rangle = (U U^T \otimes I)|\Phi^+\rangle$ for every $2 \times 2$ complex
matrix $U$. -/
theorem transpose_trick (U : Matrix (Fin 2) (Fin 2) ℂ) :
    unitaryTensorPow 2 U *ᵥ bellPhiPlus.ofLp =
      Matrix.piKronecker (![U * Uᵀ, (1 : Matrix (Fin 2) (Fin 2) ℂ)]) *ᵥ bellPhiPlus.ofLp := by
  ext b
  rw [unitaryTensorPow_two_mulVec_bellPhiPlus]
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    ⟨fun p ↦ ![p.1, p.2], fun c ↦ (c 0, c 1),
      fun _ ↦ by ext <;> simp, fun c ↦ by ext i; fin_cases i <;> rfl⟩
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [e, Equiv.coe_fn_mk, Matrix.piKronecker_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, bellPhiPlus_apply, ↓reduceIte, zero_ne_one,
    one_ne_zero, mul_zero, add_zero, zero_add]
  by_cases hb1 : b 1 = 0
  · simp [Matrix.one_apply, hb1, mul_comm]
  · have hb1' : b 1 = 1 := Fin.ext (by have := (b 1).isLt; have := Fin.val_ne_of_ne hb1; omega)
    simp [Matrix.one_apply, hb1', mul_comm]

private lemma orthogonalToUnitaryHom_mul_transpose (O : Matrix.orthogonalGroup (Fin 2) ℝ) :
    ((orthogonalToUnitaryHom (Fin 2) O : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) *
      ((orthogonalToUnitaryHom (Fin 2) O : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ)ᵀ = 1 := by
  ext i j
  have hO := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j)
    (Unitary.mul_star_self_of_mem O.2)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, orthogonalToUnitaryHom_apply,
    Matrix.one_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    star_trivial] at hO ⊢
  rw [show (∑ k : Fin 2, ((O : Matrix (Fin 2) (Fin 2) ℝ) i k : ℂ) *
      ((O : Matrix (Fin 2) (Fin 2) ℝ) j k : ℂ)) =
      ((∑ k : Fin 2, (O : Matrix (Fin 2) (Fin 2) ℝ) i k *
        (O : Matrix (Fin 2) (Fin 2) ℝ) j k : ℝ) : ℂ) by
    simp [Complex.ofReal_mul], hO]
  by_cases h : i = j <;> simp [h]

/-- Every orthogonal matrix $O \in O(2)$ fixes $|\Phi^+\rangle$ under $O^{\otimes 2}$. -/
theorem bellPhiPlus_orthogonal_fixed (O : Matrix.orthogonalGroup (Fin 2) ℝ) :
    unitaryTensorPow 2
      ((orthogonalToUnitaryHom (Fin 2) O : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) *ᵥ bellPhiPlus.ofLp = bellPhiPlus.ofLp := by
  rw [transpose_trick, orthogonalToUnitaryHom_mul_transpose O]
  have h1 : (![(1 : Matrix (Fin 2) (Fin 2) ℂ), (1 : Matrix (Fin 2) (Fin 2) ℂ)]) =
      fun _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    funext i; fin_cases i <;> rfl
  rw [h1, Matrix.piKronecker_one, Matrix.one_mulVec]

/-- `bellPhiPlus` is a common eigenstate of `haarOrthogonalMeasure (Fin 2)` on 2 slots. -/
theorem isCommonEigenstate_bellPhiPlus :
    IsCommonEigenstate (haarOrthogonalMeasure (Fin 2)) 2 bellPhiPlus :=
  isCommonEigenstate_haarOrthogonal_of_fixed bellPhiPlus_orthogonal_fixed

private def finTwoMulEquiv (k : ℕ) : Fin (2 * k) ≃ Fin k × Fin 2 where
  toFun i := (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
  invFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  left_inv i := Fin.ext (by dsimp only; omega)
  right_inv p := Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

/-- The `k`-pair Bell matching state associated to a slot permutation
`σ : Equiv.Perm (Fin (2 * k))`, placing $|\Phi^+\rangle$ on `(σ (2*j), σ (2*j + 1))`. -/
def bellMatchingState {k : ℕ} (σ : Equiv.Perm (Fin (2 * k))) :
    EuclideanSpace ℂ (Fin (2 * k) → Fin 2) :=
  WithLp.toLp 2 (fun b : Fin (2 * k) → Fin 2 ↦
    ∏ j : Fin k, bellPhiPlus (fun t : Fin 2 ↦ b (σ ⟨2 * j.1 + t.1, by omega⟩)))

/-- Definitional unfolding of `bellMatchingState`. -/
theorem bellMatchingState_def {k : ℕ} (σ : Equiv.Perm (Fin (2 * k))) :
    bellMatchingState σ = WithLp.toLp 2 (fun b : Fin (2 * k) → Fin 2 ↦
      ∏ j : Fin k, bellPhiPlus (fun t : Fin 2 ↦ b (σ ⟨2 * j.1 + t.1, by omega⟩))) :=
  rfl

/-- Coordinate evaluation of `bellMatchingState`. -/
@[simp, grind =]
theorem bellMatchingState_apply {k : ℕ} (σ : Equiv.Perm (Fin (2 * k))) (b : Fin (2 * k) → Fin 2) :
    bellMatchingState σ b =
      ∏ j : Fin k, bellPhiPlus (fun t : Fin 2 ↦ b (σ ⟨2 * j.1 + t.1, by omega⟩)) :=
  rfl

private lemma unitaryTensorPow_mulVec_bellMatchingState {k : ℕ} (σ : Equiv.Perm (Fin (2 * k)))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin (2 * k) → Fin 2) :
    (unitaryTensorPow (2 * k) U *ᵥ (bellMatchingState σ).ofLp) b =
      ∏ j : Fin k, (unitaryTensorPow 2 U *ᵥ bellPhiPlus.ofLp)
        (fun t : Fin 2 ↦ b (σ ⟨2 * j.1 + t.1, by omega⟩)) := by
  let eIdx : Fin k × Fin 2 ≃ Fin (2 * k) := (finTwoMulEquiv k).symm.trans σ
  let eFun : (Fin k → Fin 2 → Fin 2) ≃ (Fin (2 * k) → Fin 2) :=
    (Equiv.curry (Fin k) (Fin 2) (Fin 2)).symm.trans (Equiv.arrowCongr eIdx (Equiv.refl (Fin 2)))
  have heFun (g : Fin k → Fin 2 → Fin 2) (j : Fin k) (t : Fin 2) :
      eFun g (σ ⟨2 * j.1 + t.1, by omega⟩) = g j t := by
    change eFun g (eIdx (j, t)) = g j t
    simp [eFun, Equiv.arrowCongr_apply]
  let F : Fin k → (Fin 2 → Fin 2) → ℂ := fun j v ↦
    unitaryTensorPow 2 U (fun t : Fin 2 ↦ b (σ ⟨2 * j.1 + t.1, by omega⟩)) v * bellPhiPlus.ofLp v
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp eFun]
  have hterm (g : Fin k → Fin 2 → Fin 2) :
      unitaryTensorPow (2 * k) U b (eFun g) * (bellMatchingState σ).ofLp (eFun g) =
        ∏ j : Fin k, F j (g j) := by
    rw [unitaryTensorPow_apply, ← Equiv.prod_comp eIdx, Fintype.prod_prod_type]
    change (∏ j : Fin k, ∏ t : Fin 2, U (b (eIdx (j, t))) (eFun g (eIdx (j, t)))) *
        (∏ j : Fin k, bellPhiPlus (fun t : Fin 2 ↦ eFun g (σ ⟨2 * j.1 + t.1, by omega⟩))) = _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [F]
    congr 1
    · rw [unitaryTensorPow_apply]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      change U (b (σ ⟨2 * j.1 + t.1, by omega⟩)) (eFun g (σ ⟨2 * j.1 + t.1, by omega⟩)) = _
      rw [heFun]
    · exact congrArg (fun fn ↦ bellPhiPlus.ofLp fn) (funext fun t ↦ heFun g j t)
  simp_rw [hterm]
  exact (Fintype.prod_sum F).symm

/-- Every `k`-pair Bell matching state is fixed by `O^⊗(2k)` for every orthogonal `O ∈ O(2)`. -/
theorem bellMatchingState_orthogonal_fixed {k : ℕ} (σ : Equiv.Perm (Fin (2 * k)))
    (O : Matrix.orthogonalGroup (Fin 2) ℝ) :
    unitaryTensorPow (2 * k)
      ((orthogonalToUnitaryHom (Fin 2) O : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (bellMatchingState σ).ofLp = (bellMatchingState σ).ofLp := by
  ext b
  rw [unitaryTensorPow_mulVec_bellMatchingState, bellPhiPlus_orthogonal_fixed O]
  rfl

/-- Every `k`-pair Bell matching state is a common eigenstate of
`haarOrthogonalMeasure (Fin 2)`. -/
theorem isCommonEigenstate_bellMatchingState {k : ℕ} (σ : Equiv.Perm (Fin (2 * k))) :
    IsCommonEigenstate (haarOrthogonalMeasure (Fin 2)) (2 * k) (bellMatchingState σ) :=
  isCommonEigenstate_haarOrthogonal_of_fixed (bellMatchingState_orthogonal_fixed σ)

/-- General pair-matching overlap formula: for any two matchings `τ, σ` on `2k` qubits and any
`U : Matrix (Fin 2) (Fin 2) ℂ`, `⟪bellMatchingState τ, U^⊗(2k) bellMatchingState σ⟫` reduces to
a `2^k`-term sum of `k`-fold products of entries of `U * Uᵀ`. -/
theorem inner_bellMatchingState_unitaryTensorPow_eq_sum {k : ℕ}
    (τ σ : Equiv.Perm (Fin (2 * k))) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ⟪bellMatchingState τ,
        WithLp.toLp 2 (unitaryTensorPow (2 * k) U *ᵥ (bellMatchingState σ).ofLp)⟫_ℂ =
      ((2 : ℂ)⁻¹) ^ k * ∑ a : Fin k → Fin 2, ∏ j : Fin k,
        (U * Uᵀ) (a ⟨(τ.symm (σ ⟨2 * j.1, by omega⟩)).1 / 2, by omega⟩)
          (a ⟨(τ.symm (σ ⟨2 * j.1 + 1, by omega⟩)).1 / 2, by omega⟩) := by
  let eIdx : Fin k × Fin 2 ≃ Fin (2 * k) := (finTwoMulEquiv k).symm.trans τ
  let eFun : (Fin k → Fin 2 → Fin 2) ≃ (Fin (2 * k) → Fin 2) :=
    (Equiv.curry (Fin k) (Fin 2) (Fin 2)).symm.trans (Equiv.arrowCongr eIdx (Equiv.refl (Fin 2)))
  have heFun_pair (g : Fin k → Fin 2 → Fin 2) (j : Fin k) (t : Fin 2) :
      eFun g (τ ⟨2 * j.1 + t.1, by omega⟩) = g j t := by
    change eFun g (eIdx (j, t)) = g j t
    simp [eFun, Equiv.arrowCongr_apply]
  have hinner :
      ⟪bellMatchingState τ,
          WithLp.toLp 2 (unitaryTensorPow (2 * k) U *ᵥ (bellMatchingState σ).ofLp)⟫_ℂ =
        ∑ g : Fin k → Fin 2 → Fin 2,
          (∏ j : Fin k, (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
              (U * Uᵀ) (eFun g (σ ⟨2 * j.1, by omega⟩)) (eFun g (σ ⟨2 * j.1 + 1, by omega⟩))) *
            (∏ j : Fin k, star (bellPhiPlus (g j))) := by
    rw [PiLp.inner_apply, ← Equiv.sum_comp eFun]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp only [RCLike.inner_apply, Complex.star_def, unitaryTensorPow_mulVec_bellMatchingState,
      unitaryTensorPow_two_mulVec_bellPhiPlus, bellMatchingState_apply]
    change (∏ j : Fin k, (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
        (U * Uᵀ) (eFun g (σ ⟨2 * j.1, by omega⟩)) (eFun g (σ ⟨2 * j.1 + 1, by omega⟩))) *
      (starRingEnd ℂ) (∏ j : Fin k,
        bellPhiPlus (fun t : Fin 2 ↦ eFun g (τ ⟨2 * j.1 + t.1, by omega⟩))) = _
    congr 1
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact congrArg (fun fn ↦ star (bellPhiPlus.ofLp fn)) (funext fun t ↦ heFun_pair g j t)
  rw [hinner]
  let constMap : (Fin k → Fin 2) → (Fin k → Fin 2 → Fin 2) := fun a j _ ↦ a j
  have hconst_inj : Function.Injective constMap := fun a₁ a₂ h ↦
    funext fun j ↦ congrFun (congrFun h j) 0
  have hsupp (g : Fin k → Fin 2 → Fin 2) (hg : g ∉ Finset.univ.image constMap) :
      (∏ j : Fin k, (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
          (U * Uᵀ) (eFun g (σ ⟨2 * j.1, by omega⟩)) (eFun g (σ ⟨2 * j.1 + 1, by omega⟩))) *
        (∏ j : Fin k, star (bellPhiPlus (g j))) = 0 := by
    have hneq : ∃ j : Fin k, g j 0 ≠ g j 1 := by
      by_contra hall
      push Not at hall
      refine hg (Finset.mem_image.mpr ⟨fun j ↦ g j 0, Finset.mem_univ _, funext fun j ↦
        funext fun t ↦ ?_⟩)
      fin_cases t
      · rfl
      · exact hall j
    rcases hneq with ⟨j, hj⟩
    have hprod0 : (∏ i : Fin k, star (bellPhiPlus (g i))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [bellPhiPlus_apply, hj])
    rw [hprod0, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image constMap))
    (fun g _ hg ↦ hsupp g hg), Finset.sum_image (fun _ _ _ _ h ↦ hconst_inj h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hstar_prod :
      (∏ j : Fin k, star (bellPhiPlus (constMap a j))) =
        (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ k := by
    simp [constMap, bellPhiPlus_apply]
  have hleft_prod :
      (∏ j : Fin k, (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) *
          (U * Uᵀ) (eFun (constMap a) (σ ⟨2 * j.1, by omega⟩))
            (eFun (constMap a) (σ ⟨2 * j.1 + 1, by omega⟩))) =
        (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ k *
          ∏ j : Fin k, (U * Uᵀ) (a ⟨(τ.symm (σ ⟨2 * j.1, by omega⟩)).1 / 2, by omega⟩)
            (a ⟨(τ.symm (σ ⟨2 * j.1 + 1, by omega⟩)).1 / 2, by omega⟩) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
  rw [hleft_prod, hstar_prod]
  have hsq2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ k * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ k =
      ((2 : ℂ)⁻¹) ^ k := by
    rw [← mul_pow, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    simp
  calc
    (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ k *
        (∏ j : Fin k, (U * Uᵀ) (a ⟨(τ.symm (σ ⟨2 * j.1, by omega⟩)).1 / 2, by omega⟩)
          (a ⟨(τ.symm (σ ⟨2 * j.1 + 1, by omega⟩)).1 / 2, by omega⟩)) *
        (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ k =
      ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ k * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ k) *
        ∏ j : Fin k, (U * Uᵀ) (a ⟨(τ.symm (σ ⟨2 * j.1, by omega⟩)).1 / 2, by omega⟩)
          (a ⟨(τ.symm (σ ⟨2 * j.1 + 1, by omega⟩)).1 / 2, by omega⟩) := by ring
    _ = _ := by rw [hsq2]

/-- Self-overlap of any `k`-pair Bell matching state under `U^⊗(2k)` equals
`((U * Uᵀ).trace / 2) ^ k`. -/
theorem inner_bellMatchingState_unitaryTensorPow_self {k : ℕ}
    (σ : Equiv.Perm (Fin (2 * k))) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ⟪bellMatchingState σ,
        WithLp.toLp 2 (unitaryTensorPow (2 * k) U *ᵥ (bellMatchingState σ).ofLp)⟫_ℂ =
      ((U * Uᵀ).trace / 2) ^ k := by
  rw [inner_bellMatchingState_unitaryTensorPow_eq_sum]
  have hterm (a : Fin k → Fin 2) :
      (∏ j : Fin k, (U * Uᵀ) (a ⟨(σ.symm (σ ⟨2 * j.1, by omega⟩)).1 / 2, by omega⟩)
          (a ⟨(σ.symm (σ ⟨2 * j.1 + 1, by omega⟩)).1 / 2, by omega⟩)) =
        ∏ j : Fin k, (U * Uᵀ) (a j) (a j) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h0 : (⟨(σ.symm (σ ⟨2 * j.1, by omega⟩)).1 / 2, by omega⟩ : Fin k) = j := by
      refine Fin.ext ?_
      simp only [Equiv.symm_apply_apply]
      omega
    have h1 : (⟨(σ.symm (σ ⟨2 * j.1 + 1, by omega⟩)).1 / 2, by omega⟩ : Fin k) = j := by
      refine Fin.ext ?_
      simp only [Equiv.symm_apply_apply]
      omega
    rw [h0, h1]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (c : Fin 2) ↦ (U * Uᵀ) c c),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow, div_eq_inv_mul]
  rfl

/-- Every `k`-pair Bell matching state has unit Euclidean norm. -/
theorem norm_bellMatchingState {k : ℕ} (σ : Equiv.Perm (Fin (2 * k))) :
    ‖bellMatchingState σ‖ = 1 := by
  have h1 := inner_bellMatchingState_unitaryTensorPow_self σ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  rw [unitaryTensorPow_one, Matrix.one_mulVec, WithLp.toLp_ofLp, inner_self_eq_norm_sq_to_K,
    Matrix.transpose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin] at h1
  have hsq : ‖bellMatchingState σ‖ ^ 2 = 1 := Complex.ofReal_injective <| by
    rw [Nat.cast_ofNat, div_self (by norm_num : (2 : ℂ) ≠ 0), one_pow] at h1
    rw [Complex.ofReal_pow, Complex.ofReal_one]
    exact h1
  nlinarith [norm_nonneg (bellMatchingState σ)]

end BellMatching

/-! ### 3. `SU(2)` matrix `M = U Uᵀ` trace identities and cycle overlaps -/

section SU2Overlaps

private lemma su2_mul_transpose_entries (p : EuclideanSpace ℝ (Fin 4)) :
    let U := pauliExpansionMat p
    let M := U * Uᵀ
    M 0 0 = (((p 0 ^ 2 + p 2 ^ 2) - (p 1 ^ 2 + p 3 ^ 2) : ℝ) : ℂ) +
        2 * Complex.I * ((p 0 * p 3 + p 1 * p 2 : ℝ) : ℂ) ∧
    M 1 1 = (((p 0 ^ 2 + p 2 ^ 2) - (p 1 ^ 2 + p 3 ^ 2) : ℝ) : ℂ) -
        2 * Complex.I * ((p 0 * p 3 + p 1 * p 2 : ℝ) : ℂ) ∧
    M 0 1 = 2 * Complex.I * ((p 0 * p 1 - p 2 * p 3 : ℝ) : ℂ) ∧
    M 1 0 = 2 * Complex.I * ((p 0 * p 1 - p 2 * p 3 : ℝ) : ℂ) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      pauliExpansionMat_apply_zero_zero, pauliExpansionMat_apply_zero_one]
    push_cast
    linear_combination ((p 3 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2) * Complex.I_sq
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      pauliExpansionMat_apply_one_zero, pauliExpansionMat_apply_one_one]
    push_cast
    linear_combination ((p 1 : ℂ) ^ 2 + (p 3 : ℂ) ^ 2) * Complex.I_sq
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      pauliExpansionMat_apply_zero_zero, pauliExpansionMat_apply_zero_one,
      pauliExpansionMat_apply_one_zero, pauliExpansionMat_apply_one_one]
    push_cast
    ring
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      pauliExpansionMat_apply_zero_zero, pauliExpansionMat_apply_zero_one,
      pauliExpansionMat_apply_one_zero, pauliExpansionMat_apply_one_one]
    push_cast
    ring

/-- Trace of `U * Uᵀ` for `U = su2OfSphere p`: `2 * ((p₀² + p₂²) - (p₁² + p₃²))`. -/
theorem su2_mul_transpose_trace (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ((su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *
        (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)ᵀ).trace =
      2 * ((((p.1 0 ^ 2 + p.1 2 ^ 2) - (p.1 1 ^ 2 + p.1 3 ^ 2) : ℝ) : ℂ)) := by
  obtain ⟨h00, h11, _, _⟩ := su2_mul_transpose_entries p.1
  simp only [coe_su2OfSphere_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, h00, h11]
  ring

/-- Determinant of `U * Uᵀ` for `U = su2OfSphere p` equals `1`. -/
theorem su2_mul_transpose_det (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ((su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *
        (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)ᵀ).det = 1 := by
  have hdet : (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (su2OfSphere p).2).2
  rw [Matrix.det_mul, Matrix.det_transpose, hdet, mul_one]

/-- Trace of `(U * Uᵀ)²` for `U = su2OfSphere p`: `2 * (x² - 6xy + y²)` where
`x = p₀² + p₂²` and `y = p₁² + p₃²`. -/
theorem su2_mul_transpose_sq_trace (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let M := (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)ᵀ
    let x : ℝ := p.1 0 ^ 2 + p.1 2 ^ 2
    let y : ℝ := p.1 1 ^ 2 + p.1 3 ^ 2
    (M * M).trace = 2 * ((x ^ 2 - 6 * x * y + y ^ 2 : ℝ) : ℂ) := by
  dsimp only
  obtain ⟨h00, h11, h01, h10⟩ := su2_mul_transpose_entries p.1
  simp only [coe_su2OfSphere_apply]
  set M := pauliExpansionMat p.1 * (pauliExpansionMat p.1)ᵀ
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h00, h01, h10, h11]
  push_cast
  linear_combination
    (8 * ((p.1 0 : ℂ) * (p.1 3 : ℂ) + (p.1 1 : ℂ) * (p.1 2 : ℂ)) ^ 2 +
      8 * ((p.1 0 : ℂ) * (p.1 1 : ℂ) - (p.1 2 : ℂ) * (p.1 3 : ℂ)) ^ 2) * Complex.I_sq

/-- Trace of `(U * Uᵀ)³` for `U = su2OfSphere p`: `2 * (x³ - 15x²y + 15xy² - y³)` where
`x = p₀² + p₂²` and `y = p₁² + p₃²`. -/
theorem su2_mul_transpose_cube_trace (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let M := (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)ᵀ
    let x : ℝ := p.1 0 ^ 2 + p.1 2 ^ 2
    let y : ℝ := p.1 1 ^ 2 + p.1 3 ^ 2
    (M * M * M).trace = 2 * ((x ^ 3 - 15 * x ^ 2 * y + 15 * x * y ^ 2 - y ^ 3 : ℝ) : ℂ) := by
  dsimp only
  set M := (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *
    (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)ᵀ
  have hch : M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring
  have htr3 : (M * M * M).trace = M.trace * (M * M).trace - M.det * M.trace := by
    have h1 : M * M * M = M.trace • (M * M) - M.det • M := by
      calc M * M * M
          = (M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * M := by rw [hch]
        _ = M.trace • (M * M) - M.det • M := by
            rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [h1, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have hsum : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + p.1 3 ^ 2 = 1 := by
    have hnorm : ‖p.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.2, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] at hnorm
  have htr2 := su2_mul_transpose_sq_trace p
  dsimp only at htr2
  rw [htr3]
  dsimp only [M]
  rw [su2_mul_transpose_trace p, htr2, su2_mul_transpose_det p]
  set x : ℝ := p.1 0 ^ 2 + p.1 2 ^ 2
  set y : ℝ := p.1 1 ^ 2 + p.1 3 ^ 2
  have hxy : (x : ℂ) + (y : ℂ) = 1 := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_one]
    exact congrArg Complex.ofReal (by linarith)
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  linear_combination 2 * ((x : ℂ) - (y : ℂ)) * ((x : ℂ) + (y : ℂ) + 1) * hxy

/-- Transition amplitude of `bellPhiPlus` under `su2OfSphere p`: `x - y`. -/
theorem inner_bellPhiPlus_su2 (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ⟪bellPhiPlus, WithLp.toLp 2 (unitaryTensorPow 2
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ bellPhiPlus.ofLp)⟫_ℂ =
      (((p.1 0 ^ 2 + p.1 2 ^ 2) - (p.1 1 ^ 2 + p.1 3 ^ 2) : ℝ) : ℂ) := by
  have heq : bellPhiPlus = bellMatchingState (k := 1) (Equiv.refl (Fin (2 * 1))) := by
    ext b
    simp [bellMatchingState_apply]
  rw [heq, inner_bellMatchingState_unitaryTensorPow_self (k := 1), su2_mul_transpose_trace p]
  ring

/-- Self-overlap of any `k`-pair Bell matching state under `su2OfSphere p`: `(x - y)^k`. -/
theorem inner_bellMatchingState_su2_self {k : ℕ} (σ : Equiv.Perm (Fin (2 * k)))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ⟪bellMatchingState σ, WithLp.toLp 2 (unitaryTensorPow (2 * k)
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (bellMatchingState σ).ofLp)⟫_ℂ =
      (((p.1 0 ^ 2 + p.1 2 ^ 2) - (p.1 1 ^ 2 + p.1 3 ^ 2) : ℝ) : ℂ) ^ k := by
  rw [inner_bellMatchingState_unitaryTensorPow_self, su2_mul_transpose_trace p]
  congr 1
  ring

private lemma sum_fin2_fun_eq {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Fin 2) → α) :
    ∑ a : Fin 2 → Fin 2, f a = ∑ i : Fin 2, ∑ j : Fin 2, f ![i, j] := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    ⟨fun p ↦ ![p.1, p.2], fun a ↦ (a 0, a 1),
      fun _ ↦ by ext <;> simp, fun a ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

private lemma sum_fin3_fun_eq' {α : Type*} [AddCommMonoid α] (f : (Fin 3 → Fin 2) → α) :
    ∑ a : Fin 3 → Fin 2, f a = ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, f ![i, j, l] := by
  let e : (Fin 2 × Fin 2) × Fin 2 ≃ (Fin 3 → Fin 2) :=
    ⟨fun p ↦ ![p.1.1, p.1.2, p.2], fun a ↦ ((a 0, a 1), a 2),
      fun _ ↦ by ext <;> simp, fun a ↦ by ext i; fin_cases i <;> rfl⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

private lemma sum_symm_mul_self_eq_trace_sq (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : Mᵀ = M) :
    ∑ i : Fin 2, ∑ j : Fin 2, M i j * M i j = (M * M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : M j i = M i j := congrFun (congrFun hM i) j
  rw [hij]

private lemma sum_symm_cycle3_eq_trace_cube (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, M i j * M j l * M l i = (M * M * M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

/-- 4-cycle cross-overlap for the two 4-qubit Bell matchings `(01)(23)` and `(02)(13)`:
`(1/2) * (x² - 6xy + y²)`. -/
theorem inner_bellMatchingState4_cross_su2 (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let x : ℝ := p.1 0 ^ 2 + p.1 2 ^ 2
    let y : ℝ := p.1 1 ^ 2 + p.1 3 ^ 2
    let U := (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)
    ⟪bellMatchingState (k := 2) (Equiv.refl (Fin 4)),
        WithLp.toLp 2 (unitaryTensorPow (2 * 2) U *ᵥ
          (bellMatchingState (k := 2) (Equiv.swap (1 : Fin 4) 2)).ofLp)⟫_ℂ =
      (1 / 2 : ℂ) * ((x ^ 2 - 6 * x * y + y ^ 2 : ℝ) : ℂ) ∧
    ⟪bellMatchingState (k := 2) (Equiv.swap (1 : Fin 4) 2),
        WithLp.toLp 2 (unitaryTensorPow (2 * 2) U *ᵥ
          (bellMatchingState (k := 2) (Equiv.refl (Fin 4))).ofLp)⟫_ℂ =
      (1 / 2 : ℂ) * ((x ^ 2 - 6 * x * y + y ^ 2 : ℝ) : ℂ) := by
  dsimp only
  set U := (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)
  set M := U * Uᵀ
  have hMsym : Mᵀ = M := by simp [M, Matrix.transpose_mul]
  have htr2 := su2_mul_transpose_sq_trace p
  dsimp only at htr2
  constructor <;>
  · rw [inner_bellMatchingState_unitaryTensorPow_eq_sum (k := 2), sum_fin2_fun_eq]
    simp only [Fin.prod_univ_two, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_swap,
      Equiv.swap_apply_def, Fin.isValue]
    change ((2 : ℂ)⁻¹) ^ 2 * ∑ i : Fin 2, ∑ j : Fin 2, M i j * M i j = _
    rw [sum_symm_mul_self_eq_trace_sq M hMsym, htr2]
    ring

/-- The 6-qubit slot permutation encoding the repaired Bell matching
`|\Phi^+\rangle_{05}|\Phi^+\rangle_{14}|\Phi^+\rangle_{23}` (`0 ↦ 0, 1 ↦ 5, 2 ↦ 1, 3 ↦ 4,
4 ↦ 2, 5 ↦ 3`). -/
def tSym6Perm051423 : Equiv.Perm (Fin 6) where
  toFun := ![0, 5, 1, 4, 2, 3]
  invFun := ![0, 2, 4, 5, 3, 1]
  left_inv := by decide
  right_inv := by decide

private lemma inner_bellMatchingState6_6cycle (τ σ : Equiv.Perm (Fin (2 * 3)))
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (e : Fin 3 ≃ Fin 3)
    (h0 : (⟨(τ.symm (σ ⟨0, by omega⟩)).1 / 2, by omega⟩ : Fin 3) = e 0 ∧
      (⟨(τ.symm (σ ⟨1, by omega⟩)).1 / 2, by omega⟩ : Fin 3) = e 1 ∨
      (⟨(τ.symm (σ ⟨0, by omega⟩)).1 / 2, by omega⟩ : Fin 3) = e 1 ∧
      (⟨(τ.symm (σ ⟨1, by omega⟩)).1 / 2, by omega⟩ : Fin 3) = e 0)
    (h1 : (⟨(τ.symm (σ ⟨2, by omega⟩)).1 / 2, by omega⟩ : Fin 3) = e 1 ∧
      (⟨(τ.symm (σ ⟨3, by omega⟩)).1 / 2, by omega⟩ : Fin 3) = e 2 ∨
      (⟨(τ.symm (σ ⟨2, by omega⟩)).1 / 2, by omega⟩ : Fin 3) = e 2 ∧
      (⟨(τ.symm (σ ⟨3, by omega⟩)).1 / 2, by omega⟩ : Fin 3) = e 1)
    (h2 : (⟨(τ.symm (σ ⟨4, by omega⟩)).1 / 2, by omega⟩ : Fin 3) = e 2 ∧
      (⟨(τ.symm (σ ⟨5, by omega⟩)).1 / 2, by omega⟩ : Fin 3) = e 0 ∨
      (⟨(τ.symm (σ ⟨4, by omega⟩)).1 / 2, by omega⟩ : Fin 3) = e 0 ∧
      (⟨(τ.symm (σ ⟨5, by omega⟩)).1 / 2, by omega⟩ : Fin 3) = e 2) :
    ⟪bellMatchingState (k := 3) τ,
        WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ (bellMatchingState (k := 3) σ).ofLp)⟫_ℂ =
      ((2 : ℂ)⁻¹) ^ 3 * ((U * Uᵀ) * (U * Uᵀ) * (U * Uᵀ)).trace := by
  rw [inner_bellMatchingState_unitaryTensorPow_eq_sum (k := 3)]
  congr 1
  set M := U * Uᵀ
  have hMsym (x y : Fin 2) : M x y = M y x := by
    have h : Mᵀ = M := by simp [M, Matrix.transpose_mul]
    exact (congrFun (congrFun h x) y).symm
  let eFun : (Fin 3 → Fin 2) ≃ (Fin 3 → Fin 2) :=
    { toFun := fun a r ↦ a (e.symm r)
      invFun := fun a r ↦ a (e r)
      left_inv := fun a ↦ funext fun r ↦ by simp
      right_inv := fun a ↦ funext fun r ↦ by simp }
  rw [← Equiv.sum_comp eFun, sum_fin3_fun_eq']
  have hpair (a : Fin 3 → Fin 2) (p q u v : Fin 3)
      (hpq : p = u ∧ q = v ∨ p = v ∧ q = u) :
      M (a (e.symm p)) (a (e.symm q)) = M (a (e.symm u)) (a (e.symm v)) := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hMsym _ _
  have hsimp (i j l : Fin 2) :
      (∏ r : Fin 3, M (eFun ![i, j, l] ⟨(τ.symm (σ ⟨2 * r.1, by omega⟩)).1 / 2, by omega⟩)
        (eFun ![i, j, l] ⟨(τ.symm (σ ⟨2 * r.1 + 1, by omega⟩)).1 / 2, by omega⟩)) =
        M i j * M j l * M l i := by
    rw [Fin.prod_univ_three]
    change M (![i, j, l] (e.symm ⟨(τ.symm (σ ⟨0, by omega⟩)).1 / 2, by omega⟩))
        (![i, j, l] (e.symm ⟨(τ.symm (σ ⟨1, by omega⟩)).1 / 2, by omega⟩)) *
      M (![i, j, l] (e.symm ⟨(τ.symm (σ ⟨2, by omega⟩)).1 / 2, by omega⟩))
        (![i, j, l] (e.symm ⟨(τ.symm (σ ⟨3, by omega⟩)).1 / 2, by omega⟩)) *
      M (![i, j, l] (e.symm ⟨(τ.symm (σ ⟨4, by omega⟩)).1 / 2, by omega⟩))
        (![i, j, l] (e.symm ⟨(τ.symm (σ ⟨5, by omega⟩)).1 / 2, by omega⟩)) = _
    rw [hpair ![i, j, l] _ _ (e 0) (e 1) h0,
      hpair ![i, j, l] _ _ (e 1) (e 2) h1,
      hpair ![i, j, l] _ _ (e 2) (e 0) h2]
    simp
  simp_rw [hsimp]
  exact sum_symm_cycle3_eq_trace_cube M

/-- All six ordered cross-overlaps among the three 6-qubit Bell matchings `(05)(14)(23)`,
`(01)(24)(35)`, and `(02)(13)(45)` form a single 6-cycle and evaluate to
`(1/4) * (x³ - 15x²y + 15xy² - y³)`. -/
theorem inner_bellMatchingState6_cross_su2 (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let x : ℝ := p.1 0 ^ 2 + p.1 2 ^ 2
    let y : ℝ := p.1 1 ^ 2 + p.1 3 ^ 2
    let U := (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)
    let v₁ := bellMatchingState (k := 3) tSym6Perm051423
    let v₂ := bellMatchingState (k := 3) (Equiv.swap (3 : Fin 6) 4)
    let v₃ := bellMatchingState (k := 3) (Equiv.swap (1 : Fin 6) 2)
    let val : ℂ := (1 / 4 : ℂ) * ((x ^ 3 - 15 * x ^ 2 * y + 15 * x * y ^ 2 - y ^ 3 : ℝ) : ℂ)
    ⟪v₁, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₂.ofLp)⟫_ℂ = val ∧
    ⟪v₂, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₁.ofLp)⟫_ℂ = val ∧
    ⟪v₁, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₃.ofLp)⟫_ℂ = val ∧
    ⟪v₃, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₁.ofLp)⟫_ℂ = val ∧
    ⟪v₂, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₃.ofLp)⟫_ℂ = val ∧
    ⟪v₃, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₂.ofLp)⟫_ℂ = val := by
  dsimp only
  set U := (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)
  have htr3 := su2_mul_transpose_cube_trace p
  dsimp only at htr3
  let cyc3 : Fin 3 ≃ Fin 3 := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_bellMatchingState6_6cycle tSym6Perm051423 (Equiv.swap 3 4) U (Equiv.refl (Fin 3))
      (by decide) (by decide) (by decide), htr3]; ring
  · rw [inner_bellMatchingState6_6cycle (Equiv.swap 3 4) tSym6Perm051423 U cyc3
      (by decide) (by decide) (by decide), htr3]; ring
  · rw [inner_bellMatchingState6_6cycle tSym6Perm051423 (Equiv.swap 1 2) U (Equiv.swap 1 2)
      (by decide) (by decide) (by decide), htr3]; ring
  · rw [inner_bellMatchingState6_6cycle (Equiv.swap 1 2) tSym6Perm051423 U (Equiv.swap 1 2)
      (by decide) (by decide) (by decide), htr3]; ring
  · rw [inner_bellMatchingState6_6cycle (Equiv.swap 3 4) (Equiv.swap 1 2) U (Equiv.swap 0 1)
      (by decide) (by decide) (by decide), htr3]; ring
  · rw [inner_bellMatchingState6_6cycle (Equiv.swap 1 2) (Equiv.swap 3 4) U (Equiv.swap 0 1)
      (by decide) (by decide) (by decide), htr3]; ring

end SU2Overlaps

/-! ### 4. Optimal T-symmetry testing protocols (`m = 2, 4, 6`) -/

section OptimalTSymmetryProtocols

/-- Optimal 2-slot T-symmetry testing input state $|\Phi^+\rangle$ (Table 1 & Example
`\label{exmp:Tsym}`). -/
def tSymState2 : EuclideanSpace ℂ (Fin 2 → Fin 2) := bellPhiPlus

/-- Definitional unfolding of `tSymState2`. -/
theorem tSymState2_def : tSymState2 = bellPhiPlus := rfl

/-- `tSymState2` has unit norm. -/
theorem norm_tSymState2 : ‖tSymState2‖ = 1 := norm_bellPhiPlus

/-- Every orthogonal matrix $O \in O(2)$ fixes `tSymState2` under $O^{\otimes 2}$. -/
theorem tSymState2_orthogonal_fixed (O : Matrix.orthogonalGroup (Fin 2) ℝ) :
    unitaryTensorPow 2
      ((orthogonalToUnitaryHom (Fin 2) O : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) *ᵥ tSymState2.ofLp = tSymState2.ofLp :=
  bellPhiPlus_orthogonal_fixed O

/-- `tSymState2` is a common eigenstate of `haarOrthogonalMeasure (Fin 2)` on 2 slots. -/
theorem isCommonEigenstate_tSymState2 :
    IsCommonEigenstate (haarOrthogonalMeasure (Fin 2)) 2 tSymState2 :=
  isCommonEigenstate_haarOrthogonal_of_fixed tSymState2_orthogonal_fixed

/-- Exact $SU(2)$ transition amplitude of `tSymState2`: $x - y$. -/
theorem tSymState2_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ⟪tSymState2, WithLp.toLp 2 (unitaryTensorPow 2
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ tSymState2.ofLp)⟫_ℂ =
      (((p.1 0 ^ 2 + p.1 2 ^ 2) - (p.1 1 ^ 2 + p.1 3 ^ 2) : ℝ) : ℂ) :=
  inner_bellPhiPlus_su2 p

/-- Exact 2-slot Haar performance-operator trace for `tSymState2`: `1 / 3`. -/
theorem tSymState2_typeIIError :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 2 *
        ((Matrix.vecMulVec tSymState2.ofLp (star tSymState2.ofLp)).map star ⊗ₖ
          Matrix.vecMulVec tSymState2.ofLp (star tSymState2.ofLp))).trace =
      (1 / 3 : ℂ) := by
  rw [trace_performanceOp_of_real_amplitude 2 tSymState2 (fun x y ↦ x - y) (by fun_prop)
    tSymState2_amplitude]
  have hint : ∫ x in (0 : ℝ)..1, (x - (1 - x)) ^ 2 = (1 / 3 : ℝ) := by
    have hderiv (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun t : ℝ ↦ (2 * t - 1) ^ 3 / 6) ((x - (1 - x)) ^ 2) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (1 : ℝ)
      convert (h1.pow 3).div_const (6 : ℝ) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - (1 - x)) ^ 2).intervalIntegrable 0 1)]
    norm_num
  rw [hint]
  norm_num

/-- Real Type-II error of the 2-slot T-symmetry parallel protocol: `1 / 3`. -/
theorem tSymState2_typeIIError_re :
    typeIIError (haarUnitaryMeasure (Fin 2)) 2 (parallelProtocolComb tSymState2) = 1 / 3 := by
  rw [typeIIError_parallelProtocolComb_eq_re_trace, tSymState2_typeIIError]
  norm_num

/-- Optimal 4-slot T-symmetry testing input state
$\frac{\sqrt{5}+1}{4}|\Phi^+\rangle_{01}|\Phi^+\rangle_{23} +
\frac{\sqrt{5}-1}{4}|\Phi^+\rangle_{02}|\Phi^+\rangle_{13}$
(Table 1 & Example `\label{exmp:Tsym}`). -/
def tSymState4 : EuclideanSpace ℂ (Fin 4 → Fin 2) :=
  (((Real.sqrt 5 + 1) / 4 : ℝ) : ℂ) • bellMatchingState (k := 2) (Equiv.refl (Fin 4)) +
    (((Real.sqrt 5 - 1) / 4 : ℝ) : ℂ) • bellMatchingState (k := 2) (Equiv.swap (1 : Fin 4) 2)

/-- Definitional unfolding of `tSymState4`. -/
theorem tSymState4_def :
    tSymState4 =
      (((Real.sqrt 5 + 1) / 4 : ℝ) : ℂ) • bellMatchingState (k := 2) (Equiv.refl (Fin 4)) +
        (((Real.sqrt 5 - 1) / 4 : ℝ) : ℂ) •
          bellMatchingState (k := 2) (Equiv.swap (1 : Fin 4) 2) :=
  rfl

/-- Every orthogonal matrix $O \in O(2)$ fixes `tSymState4` under $O^{\otimes 4}$. -/
theorem tSymState4_orthogonal_fixed (O : Matrix.orthogonalGroup (Fin 2) ℝ) :
    unitaryTensorPow 4
      ((orthogonalToUnitaryHom (Fin 2) O : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) *ᵥ tSymState4.ofLp = tSymState4.ofLp := by
  rw [tSymState4_def]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [bellMatchingState_orthogonal_fixed (k := 2) (Equiv.refl (Fin 4)) O,
    bellMatchingState_orthogonal_fixed (k := 2) (Equiv.swap (1 : Fin 4) 2) O]

/-- `tSymState4` is a common eigenstate of `haarOrthogonalMeasure (Fin 2)` on 4 slots. -/
theorem isCommonEigenstate_tSymState4 :
    IsCommonEigenstate (haarOrthogonalMeasure (Fin 2)) 4 tSymState4 :=
  isCommonEigenstate_haarOrthogonal_of_fixed tSymState4_orthogonal_fixed

/-- Exact $SU(2)$ transition amplitude of `tSymState4`: $x^2 - 3xy + y^2$. -/
theorem tSymState4_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let x : ℝ := p.1 0 ^ 2 + p.1 2 ^ 2
    let y : ℝ := p.1 1 ^ 2 + p.1 3 ^ 2
    ⟪tSymState4, WithLp.toLp 2 (unitaryTensorPow 4
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ tSymState4.ofLp)⟫_ℂ =
      ((x ^ 2 - 3 * x * y + y ^ 2 : ℝ) : ℂ) := by
  dsimp only
  set U := (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)
  set a : ℝ := (Real.sqrt 5 + 1) / 4
  set b : ℝ := (Real.sqrt 5 - 1) / 4
  set v₁ := bellMatchingState (k := 2) (Equiv.refl (Fin 4))
  set v₂ := bellMatchingState (k := 2) (Equiv.swap (1 : Fin 4) 2)
  have hd1 := inner_bellMatchingState_su2_self (k := 2) (Equiv.refl (Fin 4)) p
  have hd2 := inner_bellMatchingState_su2_self (k := 2) (Equiv.swap (1 : Fin 4) 2) p
  obtain ⟨hc12, hc21⟩ := inner_bellMatchingState4_cross_su2 p
  dsimp only at hc12 hc21
  set x : ℝ := p.1 0 ^ 2 + p.1 2 ^ 2
  set y : ℝ := p.1 1 ^ 2 + p.1 3 ^ 2
  have hsq5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hexp :
      ⟪tSymState4, WithLp.toLp 2 (unitaryTensorPow 4 U *ᵥ tSymState4.ofLp)⟫_ℂ =
        ((a : ℂ) * (a : ℂ)) * ⟪v₁, WithLp.toLp 2 (unitaryTensorPow (2 * 2) U *ᵥ v₁.ofLp)⟫_ℂ +
        ((a : ℂ) * (b : ℂ)) * ⟪v₁, WithLp.toLp 2 (unitaryTensorPow (2 * 2) U *ᵥ v₂.ofLp)⟫_ℂ +
        ((b : ℂ) * (a : ℂ)) * ⟪v₂, WithLp.toLp 2 (unitaryTensorPow (2 * 2) U *ᵥ v₁.ofLp)⟫_ℂ +
        ((b : ℂ) * (b : ℂ)) * ⟪v₂, WithLp.toLp 2 (unitaryTensorPow (2 * 2) U *ᵥ v₂.ofLp)⟫_ℂ := by
    rw [tSymState4_def]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      WithLp.toLp_add, WithLp.toLp_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
    ring
  rw [hexp, hd1, hd2, hc12, hc21]
  simp only [a, b, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_mul]
  linear_combination
    (1 / 16 : ℂ) * (3 * (x : ℂ) ^ 2 - 10 * (x : ℂ) * (y : ℂ) + 3 * (y : ℂ) ^ 2) * hsq5

/-- `tSymState4` has unit norm. -/
theorem norm_tSymState4 : ‖tSymState4‖ = 1 :=
  norm_eq_one_of_su2_amplitude (by
    rw [tSymState4_amplitude]
    simp [sphereUnitPoint])

/-- Exact 4-slot Haar performance-operator trace for `tSymState4`: `1 / 6`. -/
theorem tSymState4_typeIIError :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 4 *
        ((Matrix.vecMulVec tSymState4.ofLp (star tSymState4.ofLp)).map star ⊗ₖ
          Matrix.vecMulVec tSymState4.ofLp (star tSymState4.ofLp))).trace =
      (1 / 6 : ℂ) := by
  rw [trace_performanceOp_of_real_amplitude 4 tSymState4 (fun x y ↦ x ^ 2 - 3 * x * y + y ^ 2)
    (by fun_prop) tSymState4_amplitude]
  have hint : ∫ x in (0 : ℝ)..1, (x ^ 2 - 3 * x * (1 - x) + (1 - x) ^ 2) ^ 2 = (1 / 6 : ℝ) := by
    let F : ℝ → ℝ := fun t ↦
      5 * t ^ 5 - 25 / 2 * t ^ 4 + 35 / 3 * t ^ 3 - 5 * t ^ 2 + t
    have hderiv (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt F ((x ^ 2 - 3 * x * (1 - x) + (1 - x) ^ 2) ^ 2) x := by
      have h5 := (hasDerivAt_pow 5 x).const_mul (5 : ℝ)
      have h4 := (hasDerivAt_pow 4 x).const_mul (25 / 2 : ℝ)
      have h3 := (hasDerivAt_pow 3 x).const_mul (35 / 3 : ℝ)
      have h2 := (hasDerivAt_pow 2 x).const_mul (5 : ℝ)
      have h1 := hasDerivAt_id x
      have hd : HasDerivAt F
          (5 * (↑5 * x ^ (5 - 1)) - 25 / 2 * (↑4 * x ^ (4 - 1)) +
            35 / 3 * (↑3 * x ^ (3 - 1)) - 5 * (↑2 * x ^ (2 - 1)) + 1) x :=
        (((h5.sub h4).add h3).sub h2).add h1
      convert hd using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦
        (x ^ 2 - 3 * x * (1 - x) + (1 - x) ^ 2) ^ 2).intervalIntegrable 0 1)]
    norm_num [F]
  rw [hint]
  norm_num

/-- Real Type-II error of the 4-slot T-symmetry parallel protocol: `1 / 6`. -/
theorem tSymState4_typeIIError_re :
    typeIIError (haarUnitaryMeasure (Fin 2)) 4 (parallelProtocolComb tSymState4) = 1 / 6 := by
  rw [typeIIError_parallelProtocolComb_eq_re_trace, tSymState4_typeIIError]
  norm_num

/-- Optimal 6-slot T-symmetry testing input state
$\frac{\sqrt{7}-2}{6}|\Phi^+\rangle_{05}|\Phi^+\rangle_{14}|\Phi^+\rangle_{23} +
\frac{\sqrt{7}+1}{6}|\Phi^+\rangle_{01}|\Phi^+\rangle_{24}|\Phi^+\rangle_{35} +
\frac{\sqrt{7}+1}{6}|\Phi^+\rangle_{02}|\Phi^+\rangle_{13}|\Phi^+\rangle_{45}$.
The first matching `(05)(14)(23)` repairs the single-transposition typo `(05)(13)(24)` in
`arXiv:2411.14292v1` (Table 1 and Example `\label{exmp:Tsym}`). -/
def tSymState6 : EuclideanSpace ℂ (Fin 6 → Fin 2) :=
  (((Real.sqrt 7 - 2) / 6 : ℝ) : ℂ) • bellMatchingState (k := 3) tSym6Perm051423 +
    (((Real.sqrt 7 + 1) / 6 : ℝ) : ℂ) • bellMatchingState (k := 3) (Equiv.swap (3 : Fin 6) 4) +
    (((Real.sqrt 7 + 1) / 6 : ℝ) : ℂ) • bellMatchingState (k := 3) (Equiv.swap (1 : Fin 6) 2)

/-- Definitional unfolding of `tSymState6`. -/
theorem tSymState6_def :
    tSymState6 =
      (((Real.sqrt 7 - 2) / 6 : ℝ) : ℂ) • bellMatchingState (k := 3) tSym6Perm051423 +
        (((Real.sqrt 7 + 1) / 6 : ℝ) : ℂ) •
          bellMatchingState (k := 3) (Equiv.swap (3 : Fin 6) 4) +
        (((Real.sqrt 7 + 1) / 6 : ℝ) : ℂ) •
          bellMatchingState (k := 3) (Equiv.swap (1 : Fin 6) 2) :=
  rfl

/-- Every orthogonal matrix $O \in O(2)$ fixes `tSymState6` under $O^{\otimes 6}$. -/
theorem tSymState6_orthogonal_fixed (O : Matrix.orthogonalGroup (Fin 2) ℝ) :
    unitaryTensorPow 6
      ((orthogonalToUnitaryHom (Fin 2) O : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) *ᵥ tSymState6.ofLp = tSymState6.ofLp := by
  rw [tSymState6_def]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [bellMatchingState_orthogonal_fixed (k := 3) tSym6Perm051423 O,
    bellMatchingState_orthogonal_fixed (k := 3) (Equiv.swap (3 : Fin 6) 4) O,
    bellMatchingState_orthogonal_fixed (k := 3) (Equiv.swap (1 : Fin 6) 2) O]

/-- `tSymState6` is a common eigenstate of `haarOrthogonalMeasure (Fin 2)` on 6 slots. -/
theorem isCommonEigenstate_tSymState6 :
    IsCommonEigenstate (haarOrthogonalMeasure (Fin 2)) 6 tSymState6 :=
  isCommonEigenstate_haarOrthogonal_of_fixed tSymState6_orthogonal_fixed

/-- Exact $SU(2)$ transition amplitude of `tSymState6` (Eq. (S31)):
$x^3 - 6x^2y + 6xy^2 - y^3$. -/
theorem tSymState6_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let x : ℝ := p.1 0 ^ 2 + p.1 2 ^ 2
    let y : ℝ := p.1 1 ^ 2 + p.1 3 ^ 2
    ⟪tSymState6, WithLp.toLp 2 (unitaryTensorPow 6
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ tSymState6.ofLp)⟫_ℂ =
      ((x ^ 3 - 6 * x ^ 2 * y + 6 * x * y ^ 2 - y ^ 3 : ℝ) : ℂ) := by
  dsimp only
  set U := (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)
  set c₁ : ℝ := (Real.sqrt 7 - 2) / 6
  set c₂ : ℝ := (Real.sqrt 7 + 1) / 6
  set v₁ := bellMatchingState (k := 3) tSym6Perm051423
  set v₂ := bellMatchingState (k := 3) (Equiv.swap (3 : Fin 6) 4)
  set v₃ := bellMatchingState (k := 3) (Equiv.swap (1 : Fin 6) 2)
  have hd1 := inner_bellMatchingState_su2_self (k := 3) tSym6Perm051423 p
  have hd2 := inner_bellMatchingState_su2_self (k := 3) (Equiv.swap (3 : Fin 6) 4) p
  have hd3 := inner_bellMatchingState_su2_self (k := 3) (Equiv.swap (1 : Fin 6) 2) p
  obtain ⟨h12, h21, h13, h31, h23, h32⟩ := inner_bellMatchingState6_cross_su2 p
  dsimp only at h12 h21 h13 h31 h23 h32
  set x : ℝ := p.1 0 ^ 2 + p.1 2 ^ 2
  set y : ℝ := p.1 1 ^ 2 + p.1 3 ^ 2
  have hsq7 : (Real.sqrt 7 : ℂ) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
    norm_num
  have hexp :
      ⟪tSymState6, WithLp.toLp 2 (unitaryTensorPow 6 U *ᵥ tSymState6.ofLp)⟫_ℂ =
        ((c₁ : ℂ) ^ 2) * ⟪v₁, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₁.ofLp)⟫_ℂ +
        ((c₂ : ℂ) ^ 2) * ⟪v₂, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₂.ofLp)⟫_ℂ +
        ((c₂ : ℂ) ^ 2) * ⟪v₃, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₃.ofLp)⟫_ℂ +
        ((c₁ : ℂ) * (c₂ : ℂ)) *
          (⟪v₁, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₂.ofLp)⟫_ℂ +
            ⟪v₂, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₁.ofLp)⟫_ℂ +
            ⟪v₁, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₃.ofLp)⟫_ℂ +
            ⟪v₃, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₁.ofLp)⟫_ℂ) +
        ((c₂ : ℂ) ^ 2) * (⟪v₂, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₃.ofLp)⟫_ℂ +
          ⟪v₃, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₂.ofLp)⟫_ℂ) := by
    rw [tSymState6_def]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      WithLp.toLp_add, WithLp.toLp_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
    ring
  rw [hexp, hd1, hd2, hd3, h12, h21, h13, h31, h23, h32]
  simp only [c₁, c₂, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_mul]
  linear_combination
    (1 / 24 : ℂ) * (3 * (x : ℂ) ^ 3 - 21 * (x : ℂ) ^ 2 * (y : ℂ) +
      21 * (x : ℂ) * (y : ℂ) ^ 2 - 3 * (y : ℂ) ^ 3) * hsq7

/-- `tSymState6` has unit norm. -/
theorem norm_tSymState6 : ‖tSymState6‖ = 1 :=
  norm_eq_one_of_su2_amplitude (by
    rw [tSymState6_amplitude]
    simp [sphereUnitPoint])

/-- Exact 6-slot Haar performance-operator trace for `tSymState6`: `1 / 10`. -/
theorem tSymState6_typeIIError :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 6 *
        ((Matrix.vecMulVec tSymState6.ofLp (star tSymState6.ofLp)).map star ⊗ₖ
          Matrix.vecMulVec tSymState6.ofLp (star tSymState6.ofLp))).trace =
      (1 / 10 : ℂ) := by
  rw [trace_performanceOp_of_real_amplitude 6 tSymState6
    (fun x y ↦ x ^ 3 - 6 * x ^ 2 * y + 6 * x * y ^ 2 - y ^ 3) (by fun_prop) tSymState6_amplitude]
  have hint :
      ∫ x in (0 : ℝ)..1, (x ^ 3 - 6 * x ^ 2 * (1 - x) + 6 * x * (1 - x) ^ 2 - (1 - x) ^ 3) ^ 2 =
        (1 / 10 : ℝ) := by
    let F : ℝ → ℝ := fun t ↦
      28 * t ^ 7 - 98 * t ^ 6 + 693 / 5 * t ^ 5 - 203 / 2 * t ^ 4 + 41 * t ^ 3 - 9 * t ^ 2 + t
    have hderiv (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt F
          ((x ^ 3 - 6 * x ^ 2 * (1 - x) + 6 * x * (1 - x) ^ 2 - (1 - x) ^ 3) ^ 2) x := by
      have h7 := (hasDerivAt_pow 7 x).const_mul (28 : ℝ)
      have h6 := (hasDerivAt_pow 6 x).const_mul (98 : ℝ)
      have h5 := (hasDerivAt_pow 5 x).const_mul (693 / 5 : ℝ)
      have h4 := (hasDerivAt_pow 4 x).const_mul (203 / 2 : ℝ)
      have h3 := (hasDerivAt_pow 3 x).const_mul (41 : ℝ)
      have h2 := (hasDerivAt_pow 2 x).const_mul (9 : ℝ)
      have h1 := hasDerivAt_id x
      have hd : HasDerivAt F
          (28 * (↑7 * x ^ (7 - 1)) - 98 * (↑6 * x ^ (6 - 1)) + 693 / 5 * (↑5 * x ^ (5 - 1)) -
            203 / 2 * (↑4 * x ^ (4 - 1)) + 41 * (↑3 * x ^ (3 - 1)) - 9 * (↑2 * x ^ (2 - 1)) + 1)
          x := (((((h7.sub h6).add h5).sub h4).add h3).sub h2).add h1
      convert hd using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦
        (x ^ 3 - 6 * x ^ 2 * (1 - x) + 6 * x * (1 - x) ^ 2 - (1 - x) ^ 3) ^ 2).intervalIntegrable
        0 1)]
    norm_num [F]
  rw [hint]
  norm_num

/-- Real Type-II error of the 6-slot T-symmetry parallel protocol: `1 / 10`. -/
theorem tSymState6_typeIIError_re :
    typeIIError (haarUnitaryMeasure (Fin 2)) 6 (parallelProtocolComb tSymState6) = 1 / 10 := by
  rw [typeIIError_parallelProtocolComb_eq_re_trace, tSymState6_typeIIError]
  norm_num

end OptimalTSymmetryProtocols

/-! ### 5. Naive repetition T-symmetry testing protocols (`2k`, `2+2`, `2+2+2`, `4+2`) -/

section NaiveRepetitionProtocols

/-- The $2k$-slot naive repetition state $|\Phi^+\rangle^{\otimes k}$ repeating the 2-slot
Bell-state T-symmetry protocol $k$ times in parallel. -/
def tSymRepState (k : ℕ) : EuclideanSpace ℂ (Fin (2 * k) → Fin 2) :=
  bellMatchingState (Equiv.refl (Fin (2 * k)))

/-- Definitional unfolding of `tSymRepState`. -/
theorem tSymRepState_def (k : ℕ) :
    tSymRepState k = bellMatchingState (Equiv.refl (Fin (2 * k))) :=
  rfl

/-- `tSymRepState k` has unit norm for every `k : ℕ`. -/
theorem norm_tSymRepState (k : ℕ) : ‖tSymRepState k‖ = 1 :=
  norm_bellMatchingState (Equiv.refl (Fin (2 * k)))

/-- Every orthogonal matrix $O \in O(2)$ fixes `tSymRepState k` under $O^{\otimes 2k}$. -/
theorem tSymRepState_orthogonal_fixed (k : ℕ) (O : Matrix.orthogonalGroup (Fin 2) ℝ) :
    unitaryTensorPow (2 * k)
      ((orthogonalToUnitaryHom (Fin 2) O : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (tSymRepState k).ofLp = (tSymRepState k).ofLp :=
  bellMatchingState_orthogonal_fixed (Equiv.refl (Fin (2 * k))) O

/-- `tSymRepState k` is a common eigenstate of `haarOrthogonalMeasure (Fin 2)` on `2 * k`
slots. -/
theorem isCommonEigenstate_tSymRepState (k : ℕ) :
    IsCommonEigenstate (haarOrthogonalMeasure (Fin 2)) (2 * k) (tSymRepState k) :=
  isCommonEigenstate_haarOrthogonal_of_fixed (tSymRepState_orthogonal_fixed k)

/-- Exact $SU(2)$ transition amplitude of `tSymRepState k`: $(x - y)^k$. -/
theorem tSymRepState_amplitude (k : ℕ) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ⟪tSymRepState k, WithLp.toLp 2 (unitaryTensorPow (2 * k)
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (tSymRepState k).ofLp)⟫_ℂ =
      (((p.1 0 ^ 2 + p.1 2 ^ 2) - (p.1 1 ^ 2 + p.1 3 ^ 2) : ℝ) : ℂ) ^ k :=
  inner_bellMatchingState_su2_self (Equiv.refl (Fin (2 * k))) p

/-- **General $2k$-slot naive repetition proposition:**
repeating the 2-slot Bell protocol $k$ times achieves exact Haar performance-operator trace
$1 / (2k + 1)$. -/
theorem tSymRepState_typeIIError (k : ℕ) :
    (performanceOp (haarUnitaryMeasure (Fin 2)) (2 * k) *
        ((Matrix.vecMulVec (tSymRepState k).ofLp (star (tSymRepState k).ofLp)).map star ⊗ₖ
          Matrix.vecMulVec (tSymRepState k).ofLp (star (tSymRepState k).ofLp))).trace =
      (1 / ((2 * k + 1 : ℕ) : ℂ)) := by
  have hamp (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      ⟪tSymRepState k, WithLp.toLp 2 (unitaryTensorPow (2 * k)
        (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (tSymRepState k).ofLp)⟫_ℂ =
        ((((p.1 0 ^ 2 + p.1 2 ^ 2) - (p.1 1 ^ 2 + p.1 3 ^ 2)) ^ k : ℝ) : ℂ) := by
    rw [tSymRepState_amplitude k p, Complex.ofReal_pow]
  rw [trace_performanceOp_of_real_amplitude (2 * k) (tSymRepState k) (fun x y ↦ (x - y) ^ k)
    (by fun_prop) hamp]
  have hint : ∫ x in (0 : ℝ)..1, ((x - (1 - x)) ^ k) ^ 2 = (1 / ((2 * k + 1 : ℕ) : ℝ)) := by
    have hpos : (2 * k + 1 : ℝ) ≠ 0 := by positivity
    have hderiv (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun t : ℝ ↦ (2 * t - 1) ^ (2 * k + 1) / (2 * (2 * k + 1 : ℝ)))
          (((x - (1 - x)) ^ k) ^ 2) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (1 : ℝ)
      convert (hlin.pow (2 * k + 1)).div_const (2 * (2 * k + 1 : ℝ)) using 1
      rw [show x - (1 - x) = 2 * x - 1 by ring, ← pow_mul, mul_comm k 2]
      push_cast
      field_simp [hpos]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦ ((x - (1 - x)) ^ k) ^ 2).intervalIntegrable 0 1)]
    have hneg : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    norm_num [hneg]
    field_simp [hpos]
    ring
  rw [hint]
  push_cast
  rfl

/-- Real Type-II error of the $2k$-slot naive repetition protocol: $1 / (2k + 1)$. -/
theorem tSymRepState_typeIIError_re (k : ℕ) :
    typeIIError (haarUnitaryMeasure (Fin 2)) (2 * k) (parallelProtocolComb (tSymRepState k)) =
      1 / ((2 * k + 1 : ℕ) : ℝ) := by
  rw [typeIIError_parallelProtocolComb_eq_re_trace, tSymRepState_typeIIError,
    ← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Naive `2 + 2` 4-slot repetition (`tSymRepState 2`) achieves Type-II error `1 / 5`. -/
theorem tSymRep22_typeIIError :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 4 *
        ((Matrix.vecMulVec (tSymRepState 2).ofLp (star (tSymRepState 2).ofLp)).map star ⊗ₖ
          Matrix.vecMulVec (tSymRepState 2).ofLp (star (tSymRepState 2).ofLp))).trace =
      (1 / 5 : ℂ) := by
  simpa using tSymRepState_typeIIError 2

/-- Naive `2 + 2 + 2` 6-slot repetition (`tSymRepState 3`) achieves Type-II error `1 / 7`. -/
theorem tSymRep222_typeIIError :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 6 *
        ((Matrix.vecMulVec (tSymRepState 3).ofLp (star (tSymRepState 3).ofLp)).map star ⊗ₖ
          Matrix.vecMulVec (tSymRepState 3).ofLp (star (tSymRepState 3).ofLp))).trace =
      (1 / 7 : ℂ) := by
  simpa using tSymRepState_typeIIError 3

/-- The 6-slot `4 + 2` naive repetition state `tSymState4 ⊗ bellPhiPlus`, combining the optimal
4-slot state on qubits `{0, 1, 2, 3}` with `|Φ⁺⟩` on qubits `{4, 5}`. -/
def tSymRep42State : EuclideanSpace ℂ (Fin 6 → Fin 2) :=
  (((Real.sqrt 5 + 1) / 4 : ℝ) : ℂ) • bellMatchingState (k := 3) (Equiv.refl (Fin 6)) +
    (((Real.sqrt 5 - 1) / 4 : ℝ) : ℂ) • bellMatchingState (k := 3) (Equiv.swap (1 : Fin 6) 2)

/-- Definitional unfolding of `tSymRep42State`. -/
theorem tSymRep42State_def :
    tSymRep42State =
      (((Real.sqrt 5 + 1) / 4 : ℝ) : ℂ) • bellMatchingState (k := 3) (Equiv.refl (Fin 6)) +
        (((Real.sqrt 5 - 1) / 4 : ℝ) : ℂ) •
          bellMatchingState (k := 3) (Equiv.swap (1 : Fin 6) 2) :=
  rfl

/-- `tSymRep42State` factors pointwise as `tSymState4 ⊗ bellPhiPlus`. -/
theorem tSymRep42State_apply (b : Fin 6 → Fin 2) :
    tSymRep42State b =
      tSymState4 (fun i : Fin 4 ↦ b ⟨i.1, by omega⟩) *
        bellPhiPlus (fun t : Fin 2 ↦ b ⟨4 + t.1, by omega⟩) := by
  have hrefl : bellMatchingState (k := 3) (Equiv.refl (Fin 6)) b =
      bellMatchingState (k := 2) (Equiv.refl (Fin 4)) (fun i : Fin 4 ↦ b ⟨i.1, by omega⟩) *
        bellPhiPlus (fun t : Fin 2 ↦ b ⟨4 + t.1, by omega⟩) := by
    simp only [bellMatchingState_apply, Fin.prod_univ_three, Fin.prod_univ_two, Equiv.refl_apply]
    congr 1
  have hswap : bellMatchingState (k := 3) (Equiv.swap (1 : Fin 6) 2) b =
      bellMatchingState (k := 2) (Equiv.swap (1 : Fin 4) 2) (fun i : Fin 4 ↦ b ⟨i.1, by omega⟩) *
        bellPhiPlus (fun t : Fin 2 ↦ b ⟨4 + t.1, by omega⟩) := by
    simp only [bellMatchingState_apply, Fin.prod_univ_three, Fin.prod_univ_two]
    congr 1
  rw [tSymRep42State_def, tSymState4_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hrefl, hswap]
  ring

/-- Every orthogonal matrix $O \in O(2)$ fixes `tSymRep42State` under $O^{\otimes 6}$. -/
theorem tSymRep42State_orthogonal_fixed (O : Matrix.orthogonalGroup (Fin 2) ℝ) :
    unitaryTensorPow 6
      ((orthogonalToUnitaryHom (Fin 2) O : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) *ᵥ tSymRep42State.ofLp = tSymRep42State.ofLp := by
  rw [tSymRep42State_def]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [bellMatchingState_orthogonal_fixed (k := 3) (Equiv.refl (Fin 6)) O,
    bellMatchingState_orthogonal_fixed (k := 3) (Equiv.swap (1 : Fin 6) 2) O]

/-- `tSymRep42State` is a common eigenstate of `haarOrthogonalMeasure (Fin 2)` on 6 slots. -/
theorem isCommonEigenstate_tSymRep42State :
    IsCommonEigenstate (haarOrthogonalMeasure (Fin 2)) 6 tSymRep42State :=
  isCommonEigenstate_haarOrthogonal_of_fixed tSymRep42State_orthogonal_fixed

private lemma inner_bellMatchingState6_42_cross
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let x : ℝ := p.1 0 ^ 2 + p.1 2 ^ 2
    let y : ℝ := p.1 1 ^ 2 + p.1 3 ^ 2
    let U := (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)
    ⟪bellMatchingState (k := 3) (Equiv.refl (Fin 6)),
        WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ
          (bellMatchingState (k := 3) (Equiv.swap (1 : Fin 6) 2)).ofLp)⟫_ℂ =
      (1 / 2 : ℂ) * ((x ^ 2 - 6 * x * y + y ^ 2 : ℝ) : ℂ) * ((x - y : ℝ) : ℂ) ∧
    ⟪bellMatchingState (k := 3) (Equiv.swap (1 : Fin 6) 2),
        WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ
          (bellMatchingState (k := 3) (Equiv.refl (Fin 6))).ofLp)⟫_ℂ =
      (1 / 2 : ℂ) * ((x ^ 2 - 6 * x * y + y ^ 2 : ℝ) : ℂ) * ((x - y : ℝ) : ℂ) := by
  dsimp only
  set U := (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)
  set M := U * Uᵀ
  have hMsym : Mᵀ = M := by simp [M, Matrix.transpose_mul]
  have htr1 := su2_mul_transpose_trace p
  have htr2 := su2_mul_transpose_sq_trace p
  dsimp only at htr2
  constructor <;>
  · rw [inner_bellMatchingState_unitaryTensorPow_eq_sum (k := 3), sum_fin3_fun_eq']
    simp only [Fin.prod_univ_three, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_swap,
      Equiv.swap_apply_def, Fin.isValue]
    have hfac :
        (∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, M i j * M i j * M l l) =
          (∑ i : Fin 2, ∑ j : Fin 2, M i j * M i j) * M.trace := by
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
    change ((2 : ℂ)⁻¹) ^ 3 * (∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, M i j * M i j * M l l) = _
    rw [hfac, sum_symm_mul_self_eq_trace_sq M hMsym, htr2, htr1]
    ring

/-- Exact $SU(2)$ transition amplitude of `tSymRep42State`:
$(x^2 - 3xy + y^2)(x - y)$. -/
theorem tSymRep42State_amplitude (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    let x : ℝ := p.1 0 ^ 2 + p.1 2 ^ 2
    let y : ℝ := p.1 1 ^ 2 + p.1 3 ^ 2
    ⟪tSymRep42State, WithLp.toLp 2 (unitaryTensorPow 6
      (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ tSymRep42State.ofLp)⟫_ℂ =
      (((x ^ 2 - 3 * x * y + y ^ 2) * (x - y) : ℝ) : ℂ) := by
  dsimp only
  set U := (su2OfSphere p : Matrix (Fin 2) (Fin 2) ℂ)
  set a : ℝ := (Real.sqrt 5 + 1) / 4
  set b : ℝ := (Real.sqrt 5 - 1) / 4
  set v₁ := bellMatchingState (k := 3) (Equiv.refl (Fin 6))
  set v₂ := bellMatchingState (k := 3) (Equiv.swap (1 : Fin 6) 2)
  have hd1 := inner_bellMatchingState_su2_self (k := 3) (Equiv.refl (Fin 6)) p
  have hd2 := inner_bellMatchingState_su2_self (k := 3) (Equiv.swap (1 : Fin 6) 2) p
  obtain ⟨hc12, hc21⟩ := inner_bellMatchingState6_42_cross p
  dsimp only at hc12 hc21
  set x : ℝ := p.1 0 ^ 2 + p.1 2 ^ 2
  set y : ℝ := p.1 1 ^ 2 + p.1 3 ^ 2
  have hsq5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have hexp :
      ⟪tSymRep42State, WithLp.toLp 2 (unitaryTensorPow 6 U *ᵥ tSymRep42State.ofLp)⟫_ℂ =
        ((a : ℂ) * (a : ℂ)) * ⟪v₁, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₁.ofLp)⟫_ℂ +
        ((a : ℂ) * (b : ℂ)) * ⟪v₁, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₂.ofLp)⟫_ℂ +
        ((b : ℂ) * (a : ℂ)) * ⟪v₂, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₁.ofLp)⟫_ℂ +
        ((b : ℂ) * (b : ℂ)) * ⟪v₂, WithLp.toLp 2 (unitaryTensorPow (2 * 3) U *ᵥ v₂.ofLp)⟫_ℂ := by
    rw [tSymRep42State_def]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      WithLp.toLp_add, WithLp.toLp_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
    ring
  rw [hexp, hd1, hd2, hc12, hc21]
  simp only [a, b, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_mul]
  linear_combination
    (1 / 16 : ℂ) * ((x : ℂ) - (y : ℂ)) *
      (3 * (x : ℂ) ^ 2 - 10 * (x : ℂ) * (y : ℂ) + 3 * (y : ℂ) ^ 2) * hsq5

/-- `tSymRep42State` has unit norm. -/
theorem norm_tSymRep42State : ‖tSymRep42State‖ = 1 :=
  norm_eq_one_of_su2_amplitude (by
    rw [tSymRep42State_amplitude]
    simp [sphereUnitPoint])

/-- Exact 6-slot Haar performance-operator trace for the `4 + 2` naive repetition state
`tSymRep42State`: `5 / 42`. -/
theorem tSymRep42State_typeIIError :
    (performanceOp (haarUnitaryMeasure (Fin 2)) 6 *
        ((Matrix.vecMulVec tSymRep42State.ofLp (star tSymRep42State.ofLp)).map star ⊗ₖ
          Matrix.vecMulVec tSymRep42State.ofLp (star tSymRep42State.ofLp))).trace =
      (5 / 42 : ℂ) := by
  rw [trace_performanceOp_of_real_amplitude 6 tSymRep42State
    (fun x y ↦ (x ^ 2 - 3 * x * y + y ^ 2) * (x - y)) (by fun_prop) tSymRep42State_amplitude]
  have hint :
      ∫ x in (0 : ℝ)..1, ((x ^ 2 - 3 * x * (1 - x) + (1 - x) ^ 2) * (x - (1 - x))) ^ 2 =
        (5 / 42 : ℝ) := by
    let F : ℝ → ℝ := fun t ↦
      100 / 7 * t ^ 7 - 50 * t ^ 6 + 73 * t ^ 5 - 115 / 2 * t ^ 4 + 79 / 3 * t ^ 3 - 7 * t ^ 2 + t
    have hderiv (x : ℝ) (_ : x ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt F
          (((x ^ 2 - 3 * x * (1 - x) + (1 - x) ^ 2) * (x - (1 - x))) ^ 2) x := by
      have h7 := (hasDerivAt_pow 7 x).const_mul (100 / 7 : ℝ)
      have h6 := (hasDerivAt_pow 6 x).const_mul (50 : ℝ)
      have h5 := (hasDerivAt_pow 5 x).const_mul (73 : ℝ)
      have h4 := (hasDerivAt_pow 4 x).const_mul (115 / 2 : ℝ)
      have h3 := (hasDerivAt_pow 3 x).const_mul (79 / 3 : ℝ)
      have h2 := (hasDerivAt_pow 2 x).const_mul (7 : ℝ)
      have h1 := hasDerivAt_id x
      have hd : HasDerivAt F
          (100 / 7 * (↑7 * x ^ (7 - 1)) - 50 * (↑6 * x ^ (6 - 1)) + 73 * (↑5 * x ^ (5 - 1)) -
            115 / 2 * (↑4 * x ^ (4 - 1)) + 79 / 3 * (↑3 * x ^ (3 - 1)) -
            7 * (↑2 * x ^ (2 - 1)) + 1)
          x := (((((h7.sub h6).add h5).sub h4).add h3).sub h2).add h1
      convert hd using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦
        ((x ^ 2 - 3 * x * (1 - x) + (1 - x) ^ 2) * (x - (1 - x))) ^ 2).intervalIntegrable 0 1)]
    norm_num [F]
  rw [hint]
  norm_num

/-- Real Type-II error of the `4 + 2` naive repetition parallel protocol: `5 / 42`. -/
theorem tSymRep42State_typeIIError_re :
    typeIIError (haarUnitaryMeasure (Fin 2)) 6 (parallelProtocolComb tSymRep42State) =
      5 / 42 := by
  rw [typeIIError_parallelProtocolComb_eq_re_trace, tSymRep42State_typeIIError]
  norm_num

end NaiveRepetitionProtocols

end Papers.arxiv_2411_14292
