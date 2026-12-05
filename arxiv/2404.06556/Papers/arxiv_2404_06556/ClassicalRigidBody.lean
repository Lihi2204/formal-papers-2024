module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony M. Bloch, Peter E. Crouch, Tudor S.
   Ratiu, "Symmetric Discrete Optimal Control and Deep Learning", arXiv:2404.06556,
   https://arxiv.org/abs/2404.06556v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2404_06556.Defs
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical `n`-Dimensional Rigid Body, Manakov Lax Pair, and McLachlan–Scovel (§3.1–3.2)

Formalization of Section 3.1 and the classical/Hamiltonian/McLachlan–Scovel parts of Section 3.2
of Anthony M. Bloch, Peter E. Crouch, and Tudor S. Ratiu, *Symmetric Discrete Optimal Control and
Deep Learning* (`arXiv:2404.06556`, `OptDeep_2024m2.tex`,
lines 749–933).

## Main declarations

- **Killing pairing on `so(n)`, 3D hat map, and inertia operator `J` (L759–L806)**:
  `soInner_symm`, `soInner_self_eq_half_sum_sq`, `soInner_self_nonneg`,
  `soInner_self_pos_of_ne_zero`, `soInner_ad_invariant`, `hatMap`, `isSkewMatrix_hatMap`,
  `hatMap_mulVec_eq_cross`, `soInner_hatMap`, `inertiaOp_symm_soInner`,
  `inertiaOp_posDef_soInner`, `inertiaOp_hatMap_fin3`.
- **Manakov Lax pair with parameter (eq. `lambda_eqn`, L823–L842)**:
  `manakov_lax_commutator_identity`, `manakov_lax_iff_rigid_body`, `trace_pow_manakov_const`.
- **Pontryagin Hamiltonian on `so(n)` (Remark L884–L894)**:
  `smoothRigidBodyHam`, `smooth_rigid_body_hamiltonian_max`,
  `smoothRigidBodyHam_plus_unbounded_above`.
- **Recovery of classical rigid body equations (Proposition `SRBtoRB.prop`, L899–L908)**:
  `classical_rigid_body_of_sym_rigid_body`.
- **McLachlan–Scovel equations (eq. `rbnlms`, L917–L929)**:
  `mclachlan_scovel_invariance`, `mclachlan_scovel_of_sym_rigid_body`,
  `mclachlan_scovel_witness_fin_two`.
- **Shared matrix-calculus and skew-symmetry helpers**:
  `eq_of_hasDerivAt_zero_on`, `isSkewMatrix_sub`, `isSkewMatrix_smul`, `isSkewMatrix_comm`,
  `isSkewMatrix_sub_transpose_mul`, `glInner_mul_eq_half_soInner_skew`, `soInner_sub_left`,
  `soInner_sub_right`, `inertiaOp_sub`, `hasDerivAt_matrix_transpose`, `hasDerivAt_inertiaOp`,
  `hasDerivAt_soInner`, `continuousOn_soInner`, `hasDerivAt_const_mul_matrix`,
  `hasDerivAt_const_smul_matrix`, `inertiaOpCLM`.

## Source notes

Remark L888 writes `H = ⟪P, Q U⟫ + (1 / 4) ⟪U, J(U)⟫` while maximizing over `U`; under
`inertiaOp_posDef_soInner`, the `+` sign is strictly convex and unbounded above on `so(n)`
(witnessed by `smoothRigidBodyHam_plus_unbounded_above`), whereas minimizing `(1 / 4) ∫ ⟪U, J(U)⟫`
yields `smoothRigidBodyHam` with `-(1 / 4) ⟪U, J(U)⟫` for maximization.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2404_06556

/-! ### 1. Killing Pairing on `so(n)`, 3D Hat Map, and Inertia Operator `J` (L759–L806) -/

section KillingAndInertia

/-- Symmetry of the Killing pairing `soInner` on `gl(n)`. -/
theorem soInner_symm {n : ℕ} (ξ η : Matrix (Fin n) (Fin n) ℝ) : soInner ξ η = soInner η ξ := by
  simp only [soInner_apply, Matrix.trace_mul_comm ξ η]

/-- On skew-symmetric matrices, `soInner ξ ξ = (1 / 2) ∑ i j, (ξ i j)^2`. -/
theorem soInner_self_eq_half_sum_sq {n : ℕ} {ξ : Matrix (Fin n) (Fin n) ℝ}
    (hξ : IsSkewMatrix ξ) :
    soInner ξ ξ = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (ξ i j) ^ 2 := by
  have hξ' : ξᵀ = -ξ := (isSkewMatrix_iff ξ).mp hξ
  rw [soInner_apply, Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply]
  have hterm : ∀ i j : Fin n, ξ i j * ξ j i = -((ξ i j) ^ 2) := fun i j ↦ by
    have hji : ξ j i = -ξ i j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hξ' i) j
    rw [hji]; ring
  simp_rw [hterm, Finset.sum_neg_distrib]; ring

/-- Nonnegativity of `soInner ξ ξ` for skew-symmetric `ξ`. -/
theorem soInner_self_nonneg {n : ℕ} {ξ : Matrix (Fin n) (Fin n) ℝ} (hξ : IsSkewMatrix ξ) :
    0 ≤ soInner ξ ξ := by rw [soInner_self_eq_half_sum_sq hξ]; positivity

/-- Strict positivity of `soInner ξ ξ` for nonzero skew-symmetric `ξ`. -/
theorem soInner_self_pos_of_ne_zero {n : ℕ} {ξ : Matrix (Fin n) (Fin n) ℝ}
    (hξ : IsSkewMatrix ξ) (hne : ξ ≠ 0) : 0 < soInner ξ ξ := by
  rw [soInner_self_eq_half_sum_sq hξ]
  have ⟨i, j, hij⟩ : ∃ i j : Fin n, ξ i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (by ext i j; exact hall i j)
  have hsum_pos : 0 < ∑ a : Fin n, ∑ b : Fin n, (ξ a b) ^ 2 :=
    Finset.sum_pos' (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun b _ ↦ sq_nonneg _)
        ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hij⟩⟩
  linarith

/-- `ad`-invariance of `soInner`: `⟪[ξ, η], ζ⟫ = ⟪ξ, [η, ζ]⟫`. -/
theorem soInner_ad_invariant {n : ℕ} (ξ η ζ : Matrix (Fin n) (Fin n) ℝ) :
    soInner (ξ * η - η * ξ) ζ = soInner ξ (η * ζ - ζ * η) := by
  simp only [soInner_apply, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  have htr : (η * (ξ * ζ)).trace = (ξ * (ζ * η)).trace := by
    rw [Matrix.trace_mul_comm η (ξ * ζ), Matrix.mul_assoc]
  rw [htr]

/-- The 3D hat map `u ↦ û` sending `u ∈ ℝ³` to the `3 × 3` skew-symmetric cross-product matrix
`TauCeti.crossProductMatrix ℝ u` (L768–L773). -/
def hatMap (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ u

/-- Definitional unfolding of `hatMap`. -/
lemma hatMap_def : hatMap = fun u ↦ TauCeti.crossProductMatrix ℝ u := by rfl

/-- Explicit `3 × 3` entry formula for `hatMap u`. -/
@[simp]
lemma hatMap_apply (u : Fin 3 → ℝ) : hatMap u = !![0, -u 2, u 1; u 2, 0, -u 0; -u 1, u 0, 0] :=
  TauCeti.crossProductMatrix_apply u

/-- Every `hatMap u` is skew-symmetric. -/
theorem isSkewMatrix_hatMap (u : Fin 3 → ℝ) : IsSkewMatrix (hatMap u) := by
  rw [isSkewMatrix_iff, hatMap_def]; exact TauCeti.transpose_crossProductMatrix u

/-- Action of `hatMap u` on vectors agrees with the 3D cross product `u × v` (L772). -/
theorem hatMap_mulVec_eq_cross (u v : Fin 3 → ℝ) : hatMap u *ᵥ v = u ⨯₃ v :=
  TauCeti.crossProductMatrix_mulVec u v

/-- Under `hatMap`, the Killing pairing `soInner` matches the standard dot product on `ℝ³`
(L768–L773). -/
theorem soInner_hatMap (u v : Fin 3 → ℝ) :
    soInner (hatMap u) (hatMap v) = ∑ i : Fin 3, u i * v i := by
  rw [soInner_apply, hatMap_apply, hatMap_apply, Matrix.trace_fin_three, Fin.sum_univ_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
  ring

/-- Symmetry of the inertia operator `J(Ω) = ΛΩ + ΩΛ` with respect to `soInner` (L795–L796). -/
theorem inertiaOp_symm_soInner {n : ℕ} (lam : Fin n → ℝ) (ξ η : Matrix (Fin n) (Fin n) ℝ) :
    soInner (inertiaOp lam ξ) η = soInner ξ (inertiaOp lam η) := by
  simp only [soInner_apply, inertiaOp_apply, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
    Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (Matrix.diagonal lam) (ξ * η), Matrix.mul_assoc, add_comm]

/-- Positive definiteness of `J` on `so(n)` under `IsValidInertiaDiag lam` (L796–L803). -/
theorem inertiaOp_posDef_soInner {n : ℕ} {lam : Fin n → ℝ} (hlam : IsValidInertiaDiag lam)
    {ξ : Matrix (Fin n) (Fin n) ℝ} (hξ : IsSkewMatrix ξ) (hne : ξ ≠ 0) :
    0 < soInner ξ (inertiaOp lam ξ) := by
  have hlam' := (isValidInertiaDiag_iff lam).mp hlam
  have hξ' : ξᵀ = -ξ := (isSkewMatrix_iff ξ).mp hξ
  have hexpr : soInner ξ (inertiaOp lam ξ) =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (lam i + lam j) * (ξ i j) ^ 2 := by
    rw [soInner_apply, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, inertiaOp_entry]
    have hterm : ∀ i j : Fin n, ξ i j * ((lam j + lam i) * ξ j i) =
        -((lam i + lam j) * (ξ i j) ^ 2) := fun i j ↦ by
      have hji : ξ j i = -ξ i j := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hξ' i) j
      rw [hji]; ring
    simp_rw [hterm, Finset.sum_neg_distrib]; ring
  rw [hexpr]
  have hdiag : ∀ i : Fin n, ξ i i = 0 := fun i ↦ by
    have := congr_fun (congr_fun hξ' i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this; linarith
  have hnn : ∀ i j : Fin n, 0 ≤ (lam i + lam j) * (ξ i j) ^ 2 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [hdiag i]
    · exact mul_nonneg (hlam' i j hij).le (sq_nonneg _)
  have ⟨i, j, hij_ne, hne_ij⟩ : ∃ i j : Fin n, i ≠ j ∧ ξ i j ≠ 0 := by
    by_contra hall; push Not at hall; apply hne; ext a b
    by_cases hab : a = b
    · subst hab; exact hdiag a
    · exact hall a b hab
  have hsum_pos : 0 < ∑ a : Fin n, ∑ b : Fin n, (lam a + lam b) * (ξ a b) ^ 2 :=
    Finset.sum_pos' (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnn a b)
      ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun b _ ↦ hnn i b)
        ⟨j, Finset.mem_univ j, mul_pos (hlam' i j hij_ne) (sq_pos_of_ne_zero hne_ij)⟩⟩
  linarith

/-- In dimension `n = 3`, `J(û)` corresponds under `hatMap` to the diagonal moment of inertia
tensor `I = diag(Λ₁ + Λ₂, Λ₂ + Λ₀, Λ₀ + Λ₁)` (in 1-based indexing `I₁ = Λ₂ + Λ₃`,
`I₂ = Λ₃ + Λ₁`, `I₃ = Λ₁ + Λ₂`, L803–L806). -/
theorem inertiaOp_hatMap_fin3 (lam : Fin 3 → ℝ) (u : Fin 3 → ℝ) :
    inertiaOp lam (hatMap u) =
      hatMap ![(lam 1 + lam 2) * u 0, (lam 2 + lam 0) * u 1, (lam 0 + lam 1) * u 2] := by
  ext i j; rw [inertiaOp_entry, hatMap_apply, hatMap_apply]
  fin_cases i <;> fin_cases j <;>
    simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff] <;> ring

end KillingAndInertia

/-! ### 2. Shared Skew-Matrix and Calculus Helpers -/

section SharedMatrixCalculus

open scoped Matrix.Norms.Frobenius

/-- A function with zero derivative on a preconnected set `s` is constant on `s`. -/
lemma eq_of_hasDerivAt_zero_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : IsPreconnected s) {f : ℝ → E}
    (hf : ∀ t ∈ s, HasDerivAt f 0 t) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    f t = f t₀ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun _ ↦ 0)
    (C := 0) (fun x hx ↦ (hf x hx).hasDerivWithinAt) (fun _ _ ↦ by simp)
    (isPreconnected_iff_ordConnected.1 hs).convex ht₀ ht
  simpa [sub_eq_zero] using h

/-- Difference of skew-symmetric matrices is skew-symmetric. -/
lemma isSkewMatrix_sub {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSkewMatrix A) (hB : IsSkewMatrix B) : IsSkewMatrix (A - B) := by
  rw [isSkewMatrix_iff] at hA hB ⊢
  rw [Matrix.transpose_sub, hA, hB, neg_sub, sub_neg_eq_add, add_comm, sub_eq_add_neg]

/-- Scalar multiple of a skew-symmetric matrix is skew-symmetric. -/
lemma isSkewMatrix_smul {n : ℕ} (c : ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSkewMatrix A) : IsSkewMatrix (c • A) := by
  rw [isSkewMatrix_iff] at hA ⊢; rw [Matrix.transpose_smul, hA, smul_neg]

/-- Matrix commutator `[A, B]` of skew-symmetric matrices is skew-symmetric. -/
lemma isSkewMatrix_comm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsSkewMatrix A) (hB : IsSkewMatrix B) : IsSkewMatrix (A * B - B * A) := by
  rw [isSkewMatrix_iff] at hA hB ⊢
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hA, hB]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_sub]

/-- `Qᵀ P - Pᵀ Q` is always skew-symmetric. -/
lemma isSkewMatrix_sub_transpose_mul {n : ℕ} (Q P : Matrix (Fin n) (Fin n) ℝ) :
    IsSkewMatrix (Qᵀ * P - Pᵀ * Q) := by
  simp only [isSkewMatrix_iff, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, neg_sub]

/-- For skew-symmetric `U`, `glInner P (Q * U) = (1 / 2) soInner (Qᵀ * P - Pᵀ * Q) U`. -/
lemma glInner_mul_eq_half_soInner_skew {n : ℕ} (Q P : Matrix (Fin n) (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : IsSkewMatrix U) :
    glInner P (Q * U) = (1 / 2 : ℝ) * soInner (Qᵀ * P - Pᵀ * Q) U := by
  have hU' : Uᵀ = -U := (isSkewMatrix_iff U).mp hU
  have htr1 : (Qᵀ * (P * U)).trace = -(Pᵀ * (Q * U)).trace := by
    calc (Qᵀ * (P * U)).trace = (Qᵀ * (P * U))ᵀ.trace := (Matrix.trace_transpose _).symm
      _ = (Uᵀ * (Pᵀ * Q)).trace := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (-U * (Pᵀ * Q)).trace := by rw [hU']
      _ = -((Pᵀ * Q) * U).trace := by rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
      _ = -(Pᵀ * (Q * U)).trace := by rw [Matrix.mul_assoc]
  simp only [glInner_apply, soInner_apply, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
  rw [htr1]; ring

/-- Left additivity/subtraction for `soInner`. -/
lemma soInner_sub_left {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    soInner (A - B) C = soInner A C - soInner B C := by
  simp only [soInner_apply, Matrix.sub_mul, Matrix.trace_sub]; ring

/-- Right additivity/subtraction for `soInner`. -/
lemma soInner_sub_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    soInner A (B - C) = soInner A B - soInner A C := by
  simp only [soInner_apply, Matrix.mul_sub, Matrix.trace_sub]; ring

/-- Linearity of `inertiaOp` with respect to subtraction. -/
lemma inertiaOp_sub {n : ℕ} (lam : Fin n → ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    inertiaOp lam (A - B) = inertiaOp lam A - inertiaOp lam B := by
  simp only [inertiaOp_apply, Matrix.mul_sub, Matrix.sub_mul]; abel

private def traceCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap

private def transposeCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add
      map_smul' := fun c A ↦ Matrix.transpose_smul c A }

private def mulLeftCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ A * X, map_add' := Matrix.mul_add A
      map_smul' := fun c X ↦ Matrix.mul_smul A c X }

/-- Continuous linear map wrapper for the classical inertia operator `inertiaOp lam`. -/
def inertiaOpCLM {n : ℕ} (lam : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := inertiaOp lam
      map_add' := fun A B ↦ by simp only [inertiaOp_apply, Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c A ↦ by
        simp only [inertiaOp_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply] }

/-- Pointwise evaluation of `inertiaOpCLM`. -/
@[simp]
lemma inertiaOpCLM_apply {n : ℕ} (lam : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    inertiaOpCLM lam A = inertiaOp lam A := by rfl

/-- Derivative of matrix transpose `s ↦ (X s)ᵀ`. -/
lemma hasDerivAt_matrix_transpose {n : ℕ} {X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {X' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ (X s)ᵀ) X'ᵀ t :=
  (transposeCLM n).hasFDerivAt.comp_hasDerivAt t hX

/-- Derivative of `s ↦ inertiaOp lam (X s)`. -/
lemma hasDerivAt_inertiaOp {n : ℕ} (lam : Fin n → ℝ)
    {X : ℝ → Matrix (Fin n) (Fin n) ℝ} {X' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ inertiaOp lam (X s)) (inertiaOp lam X') t :=
  (inertiaOpCLM lam).hasFDerivAt.comp_hasDerivAt t hX

/-- Product rule for `soInner (X s) (Y s)`. -/
lemma hasDerivAt_soInner {n : ℕ} {X Y : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {X' Y' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hX : HasDerivAt X X' t) (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s ↦ soInner (X s) (Y s)) (soInner X' (Y t) + soInner (X t) Y') t := by
  have heq : (fun s ↦ soInner (X s) (Y s)) = fun s ↦ -(1 / 2 : ℝ) * traceCLM n (X s * Y s) :=
    funext fun s ↦ by rw [soInner_apply]; rfl
  rw [heq]
  refine (((traceCLM n).hasFDerivAt.comp_hasDerivAt t (hX.fun_mul hY)).const_mul
    (-(1 / 2 : ℝ))).congr_deriv ?_
  change -(1 / 2 : ℝ) * (X' * Y t + X t * Y').trace = _
  simp only [soInner_apply, Matrix.trace_add]; ring

/-- Continuity of `t ↦ soInner (X t) (Y t)` on `s`. -/
lemma continuousOn_soInner {n : ℕ} {s : Set ℝ} {X Y : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hX : ContinuousOn X s) (hY : ContinuousOn Y s) :
    ContinuousOn (fun t ↦ soInner (X t) (Y t)) s := by
  have heq : (fun t ↦ soInner (X t) (Y t)) = fun t ↦ -(1 / 2 : ℝ) * traceCLM n (X t * Y t) :=
    funext fun t ↦ by rw [soInner_apply]; rfl
  rw [heq]
  exact continuousOn_const.mul ((traceCLM n).continuous.comp_continuousOn (hX.mul hY))

/-- Derivative of left multiplication by a constant matrix `C * X τ`. -/
lemma hasDerivAt_const_mul_matrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {X : ℝ → Matrix (Fin n) (Fin n) ℝ} {X' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hX : HasDerivAt X X' t) : HasDerivAt (fun τ ↦ C * X τ) (C * X') t :=
  (mulLeftCLM C).hasFDerivAt.comp_hasDerivAt t hX

/-- Derivative of scalar multiplication `c • X τ`. -/
lemma hasDerivAt_const_smul_matrix {n : ℕ} (c : ℝ)
    {X : ℝ → Matrix (Fin n) (Fin n) ℝ} {X' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hX : HasDerivAt X X' t) : HasDerivAt (fun τ ↦ c • X τ) (c • X') t :=
  (c • ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)).hasFDerivAt.comp_hasDerivAt t hX

end SharedMatrixCalculus

/-! ### 3. Manakov Lax Pair with Parameter (eq. `lambda_eqn`, L823–L842) -/

section ManakovLaxPair

open scoped Matrix.Norms.Frobenius

/-- Algebraic commutator identity for Manakov's Lax pair with parameter `μ` (eq. `lambda_eqn`,
L828–L832): when `M = J(Ω) = ΛΩ + ΩΛ`, `[M + μ Λ², Ω + μ Λ] = [M, Ω]`. -/
theorem manakov_lax_commutator_identity {n : ℕ} (lam : Fin n → ℝ)
    (Ω : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    let Λ := Matrix.diagonal lam
    let M := inertiaOp lam Ω
    (M + μ • (Λ ^ 2)) * (Ω + μ • Λ) - (Ω + μ • Λ) * (M + μ • (Λ ^ 2)) = M * Ω - Ω * M := by
  dsimp only
  simp only [inertiaOp_apply, sq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, smul_add]
  abel

/-- Equivalence between the classical rigid body equations (`IsClassicalRigidBodySol`) and
Manakov's Lax equations with parameter `μ` (eq. `lambda_eqn`, L828–L832). -/
theorem manakov_lax_iff_rigid_body {n : ℕ} (lam : Fin n → ℝ) (s : Set ℝ)
    (Q M Ω : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsClassicalRigidBodySol lam s Q M Ω ↔
      ∀ t ∈ s,
        IsSkewMatrix (Ω t) ∧
        M t = inertiaOp lam (Ω t) ∧
        HasDerivAt Q (Q t * Ω t) t ∧
        ∀ μ : ℝ,
          HasDerivAt (fun τ ↦ M τ + μ • (Matrix.diagonal lam) ^ 2)
            ((M t + μ • (Matrix.diagonal lam) ^ 2) * (Ω t + μ • Matrix.diagonal lam) -
              (Ω t + μ • Matrix.diagonal lam) * (M t + μ • (Matrix.diagonal lam) ^ 2)) t := by
  rw [isClassicalRigidBodySol_iff]
  constructor
  · intro h t ht; obtain ⟨hΩ, hM, hQd, hMd⟩ := h t ht
    refine ⟨hΩ, hM, hQd, fun μ ↦ ?_⟩
    have hcomm := manakov_lax_commutator_identity lam (Ω t) μ
    rw [← hM] at hcomm; rw [hcomm]
    exact hMd.add_const (μ • (Matrix.diagonal lam) ^ 2)
  · intro h t ht; obtain ⟨hΩ, hM, hQd, hlax⟩ := h t ht
    refine ⟨hΩ, hM, hQd, ?_⟩; simpa using hlax 0

private lemma hasDerivAt_pow_lax {n : ℕ} {L A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hL : HasDerivAt L (L t * A t - A t * L t) t) :
    ∀ k : ℕ, HasDerivAt (fun τ ↦ L τ ^ k) (L t ^ k * A t - A t * L t ^ k) t
  | 0 => by
    have h0 : L t ^ 0 * A t - A t * L t ^ 0 = 0 := by simp
    rw [show (fun τ : ℝ ↦ L τ ^ 0) = fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) by funext; simp, h0]
    exact hasDerivAt_const t (1 : Matrix (Fin n) (Fin n) ℝ)
  | k + 1 => by
    have hpow : (fun τ ↦ L τ ^ (k + 1)) = fun τ ↦ L τ ^ k * L τ := funext fun τ ↦ pow_succ (L τ) k
    rw [hpow]; refine ((hasDerivAt_pow_lax hL k).fun_mul hL).congr_deriv ?_
    simp only [pow_succ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel

/-- **Manakov first integrals (L833–L839)**: Along any classical rigid body solution on a
preconnected set `s`, for every power `k : ℕ` and parameter `μ : ℝ`, the trace
`t ↦ trace((M(t) + μ Λ²)^k)` is constant on `s`. -/
theorem trace_pow_manakov_const {n : ℕ} {lam : Fin n → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) {Q M Ω : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsClassicalRigidBodySol lam s Q M Ω) (k : ℕ) (μ : ℝ)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    ((M t + μ • (Matrix.diagonal lam) ^ 2) ^ k).trace =
      ((M t₀ + μ • (Matrix.diagonal lam) ^ 2) ^ k).trace := by
  have hlax := (manakov_lax_iff_rigid_body lam s Q M Ω).mp hsol
  let L : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ M τ + μ • (Matrix.diagonal lam) ^ 2
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ Ω τ + μ • Matrix.diagonal lam
  have htr_deriv : ∀ τ ∈ s, HasDerivAt (fun r ↦ (L r ^ k).trace) 0 τ := fun τ hτ ↦ by
    have hpow := hasDerivAt_pow_lax (L := L) (A := A) ((hlax τ hτ).2.2.2 μ) k
    refine ((traceCLM n).hasFDerivAt.comp_hasDerivAt τ hpow).congr_deriv ?_
    change (L τ ^ k * A τ - A τ * L τ ^ k).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm (L τ ^ k) (A τ), sub_self]
  exact eq_of_hasDerivAt_zero_on hs htr_deriv ht₀ ht

end ManakovLaxPair

/-! ### 4. Pontryagin Hamiltonian on `so(n)` (Remark L884–L894) -/

section SmoothRigidBodyHamiltonian

/-- Pontryagin Hamiltonian `H(Q, P, U) = glInner P (Q * U) - (1 / 4) soInner U (J(U))` for the
smooth rigid body optimal control problem (Remark L884–L894; minimization form). -/
def smoothRigidBodyHam {n : ℕ} (lam : Fin n → ℝ) (Q P U : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  glInner P (Q * U) - (1 / 4 : ℝ) * soInner U (inertiaOp lam U)

/-- Definitional unfolding of `smoothRigidBodyHam`. -/
lemma smoothRigidBodyHam_def {n : ℕ} (lam : Fin n → ℝ) :
    smoothRigidBodyHam lam =
      fun Q P U ↦ glInner P (Q * U) - (1 / 4 : ℝ) * soInner U (inertiaOp lam U) := by rfl

/-- Pointwise evaluation of `smoothRigidBodyHam`. -/
@[simp]
lemma smoothRigidBodyHam_apply {n : ℕ} (lam : Fin n → ℝ) (Q P U : Matrix (Fin n) (Fin n) ℝ) :
    smoothRigidBodyHam lam Q P U =
      glInner P (Q * U) - (1 / 4 : ℝ) * soInner U (inertiaOp lam U) := by rfl

/-- **Pontryagin Hamiltonian maximization (Remark L884–L894)**: Under `IsValidInertiaDiag lam`,
`U ↦ smoothRigidBodyHam lam Q P U` on `so(n)` is uniquely maximized at
`U* = J⁻¹(Qᵀ P - Pᵀ Q)`. -/
theorem smooth_rigid_body_hamiltonian_max {n : ℕ} {lam : Fin n → ℝ}
    (hlam : IsValidInertiaDiag lam) (Q P : Matrix (Fin n) (Fin n) ℝ) :
    let UStar := inertiaOpInv lam (Qᵀ * P - Pᵀ * Q)
    IsSkewMatrix UStar ∧
    (∀ U : Matrix (Fin n) (Fin n) ℝ, IsSkewMatrix U →
      smoothRigidBodyHam lam Q P U ≤ smoothRigidBodyHam lam Q P UStar) ∧
    (∀ U : Matrix (Fin n) (Fin n) ℝ, IsSkewMatrix U →
      (smoothRigidBodyHam lam Q P U = smoothRigidBodyHam lam Q P UStar ↔ U = UStar)) := by
  intro UStar
  have hM_skew : IsSkewMatrix (Qᵀ * P - Pᵀ * Q) := isSkewMatrix_sub_transpose_mul Q P
  have hUStar_skew : IsSkewMatrix UStar := isSkewMatrix_inertiaOpInv lam hM_skew
  have hJUStar : inertiaOp lam UStar = Qᵀ * P - Pᵀ * Q := inertiaOp_inertiaOpInv hlam hM_skew
  have hsq : ∀ U : Matrix (Fin n) (Fin n) ℝ, IsSkewMatrix U →
      smoothRigidBodyHam lam Q P UStar - smoothRigidBodyHam lam Q P U =
        (1 / 4 : ℝ) * soInner (U - UStar) (inertiaOp lam (U - UStar)) := fun U hU ↦ by
    rw [smoothRigidBodyHam_apply, smoothRigidBodyHam_apply,
      glInner_mul_eq_half_soInner_skew Q P hU, glInner_mul_eq_half_soInner_skew Q P hUStar_skew,
      ← hJUStar, inertiaOp_sub, soInner_sub_left, soInner_sub_right, soInner_sub_right,
      ← inertiaOp_symm_soInner lam UStar U, soInner_symm (inertiaOp lam UStar) U,
      soInner_symm (inertiaOp lam UStar) UStar]
    ring
  refine ⟨hUStar_skew, fun U hU ↦ ?_, fun U hU ↦ ?_⟩
  · have hdiff := hsq U hU
    by_cases heq : U - UStar = 0
    · rw [heq] at hdiff
      simp only [soInner_apply, Matrix.zero_mul, Matrix.trace_zero, mul_zero] at hdiff; linarith
    · linarith [inertiaOp_posDef_soInner hlam (isSkewMatrix_sub hU hUStar_skew) heq]
  · refine ⟨fun heq_H ↦ ?_, by rintro rfl; rfl⟩
    have hdiff := hsq U hU; rw [heq_H, sub_self] at hdiff
    by_contra hne
    linarith [inertiaOp_posDef_soInner hlam (isSkewMatrix_sub hU hUStar_skew) (sub_ne_zero.mpr hne)]

/-- **Statement discrepancy witness for Remark L888 (`smoothRigidBodyHam_plus_unbounded_above`)**:
Using the `+ (1 / 4) ⟪U, J(U)⟫` sign printed in Remark L888 while maximizing over `U ∈ so(n)`
yields a functional that is strictly convex and unbounded above on `so(2)`. -/
theorem smoothRigidBodyHam_plus_unbounded_above :
    let lam : Fin 2 → ℝ := fun _ ↦ 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := 0
    IsValidInertiaDiag lam ∧
    ∀ B : ℝ, ∃ U : Matrix (Fin 2) (Fin 2) ℝ, IsSkewMatrix U ∧
      B < glInner P (Q * U) + (1 / 4 : ℝ) * soInner U (inertiaOp lam U) := by
  intro lam Q P
  refine ⟨(isValidInertiaDiag_iff lam).mpr fun i j _ ↦ by norm_num [lam], fun B ↦ ?_⟩
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -1; 1, 0]
  have hC_skew : IsSkewMatrix C := by
    rw [isSkewMatrix_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  let c : ℝ := |B| + 2
  refine ⟨c • C, isSkewMatrix_smul c hC_skew, ?_⟩
  have hval : glInner P (Q * (c • C)) + (1 / 4 : ℝ) * soInner (c • C) (inertiaOp lam (c • C)) =
      (1 / 2 : ℝ) * c ^ 2 := by
    simp only [glInner_apply, soInner_apply, P, Matrix.transpose_zero, Matrix.zero_mul,
      Matrix.trace_zero, mul_zero, zero_add, inertiaOp_apply, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, lam, C, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hval]
  have hc_sq : c ^ 2 = B ^ 2 + 4 * |B| + 4 := by
    dsimp only [c]; rw [add_sq, sq_abs]; ring
  nlinarith [sq_nonneg B, le_abs_self B]

end SmoothRigidBodyHamiltonian

/-! ### 5. Recovery of Classical Rigid Body Equations (Proposition `SRBtoRB.prop`, L899–L908) -/

section ClassicalFromSymmetric

open scoped Matrix.Norms.Frobenius

/-- **Proposition (`SRBtoRB.prop`, L899–L908)**: Every solution `(Q, P)` of the symmetric rigid body
equations `IsSymRigidBodySol lam s Q P` induces a solution `(Q, M, U)` of the classical rigid body
equations `IsClassicalRigidBodySol lam s Q M U` with `U = J⁻¹(Qᵀ P - Pᵀ Q)` and
`M = J(U) = Qᵀ P - Pᵀ Q`. -/
theorem classical_rigid_body_of_sym_rigid_body {n : ℕ} {lam : Fin n → ℝ}
    (hlam : IsValidInertiaDiag lam) {s : Set ℝ} {Q P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSymRigidBodySol lam s Q P) :
    let U := fun t ↦ inertiaOpInv lam ((Q t)ᵀ * P t - (P t)ᵀ * Q t)
    let M := fun t ↦ inertiaOp lam (U t)
    (∀ t ∈ s, M t = (Q t)ᵀ * P t - (P t)ᵀ * Q t) ∧
      IsClassicalRigidBodySol lam s Q M U := by
  intro U M
  have hsol' := (isSymRigidBodySol_iff lam s Q P).mp hsol
  have hM_eq : ∀ t, M t = (Q t)ᵀ * P t - (P t)ᵀ * Q t := fun t ↦
    inertiaOp_inertiaOpInv hlam (isSkewMatrix_sub_transpose_mul (Q t) (P t))
  refine ⟨fun t _ ↦ hM_eq t, (isClassicalRigidBodySol_iff lam s Q M U).mpr fun t ht ↦ ?_⟩
  obtain ⟨hQd, hPd⟩ := hsol' t ht
  have hU_skew : IsSkewMatrix (U t) :=
    isSkewMatrix_inertiaOpInv lam (isSkewMatrix_sub_transpose_mul (Q t) (P t))
  have hUt : (U t)ᵀ = -U t := (isSkewMatrix_iff _).mp hU_skew
  have hMd : HasDerivAt M (M t * U t - U t * M t) t := by
    have hM_fun : M = fun τ ↦ (Q τ)ᵀ * P τ - (P τ)ᵀ * Q τ := funext hM_eq
    rw [hM_fun]
    refine (((hasDerivAt_matrix_transpose hQd).fun_mul hPd).fun_sub
      ((hasDerivAt_matrix_transpose hPd).fun_mul hQd)).congr_deriv ?_
    change (Q t * U t)ᵀ * P t + (Q t)ᵀ * (P t * U t) -
        ((P t * U t)ᵀ * Q t + (P t)ᵀ * (Q t * U t)) =
      ((Q t)ᵀ * P t - (P t)ᵀ * Q t) * U t - U t * ((Q t)ᵀ * P t - (P t)ᵀ * Q t)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hUt]
    simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  exact ⟨hU_skew, rfl, hQd, hMd⟩

end ClassicalFromSymmetric

/-! ### 6. McLachlan–Scovel Equations (eq. `rbnlms`, L917–L929) -/

section McLachlanScovel

open scoped Matrix.Norms.Frobenius

/-- Direct invariance of skew-symmetry of `Qᵀ B` for the McLachlan–Scovel equations
`Q̇ = Q U`, `Ḃ = B U` with skew-symmetric `U(t)` and `Q(t) ∈ SO(n)` (eq. `rbnlms`, L917–L929). -/
theorem mclachlan_scovel_invariance {n : ℕ} {s : Set ℝ} (hs : IsPreconnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) {Q B U : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hQ_SO : ∀ t ∈ s, Q t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hU_skew : ∀ t ∈ s, IsSkewMatrix (U t))
    (hQd : ∀ t ∈ s, HasDerivAt Q (Q t * U t) t)
    (hBd : ∀ t ∈ s, HasDerivAt B (B t * U t) t)
    (hskew₀ : IsSkewMatrix ((Q t₀)ᵀ * B t₀)) :
    ∀ t ∈ s, IsSkewMatrix ((Q t)ᵀ * B t) := by
  have hsym_d : ∀ t ∈ s, HasDerivAt (fun τ ↦ Q τ * (B τ)ᵀ + B τ * (Q τ)ᵀ) 0 t := fun t ht ↦ by
    have hUt : (U t)ᵀ = -U t := (isSkewMatrix_iff _).mp (hU_skew t ht)
    refine (((hQd t ht).fun_mul (hasDerivAt_matrix_transpose (hBd t ht))).fun_add
      ((hBd t ht).fun_mul (hasDerivAt_matrix_transpose (hQd t ht)))).congr_deriv ?_
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hUt]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel
  have hsym_zero : ∀ t ∈ s, Q t * (B t)ᵀ + B t * (Q t)ᵀ = 0 := fun t ht ↦ by
    rw [eq_of_hasDerivAt_zero_on hs hsym_d ht₀ ht]
    have hQ₀QT : Q t₀ * (Q t₀)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp (hQ_SO t₀ ht₀).1
    have hBQ₀ : (B t₀)ᵀ * Q t₀ = -((Q t₀)ᵀ * B t₀) := by
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using (isSkewMatrix_iff _).mp hskew₀
    calc Q t₀ * (B t₀)ᵀ + B t₀ * (Q t₀)ᵀ
        = Q t₀ * ((B t₀)ᵀ * Q t₀ + (Q t₀)ᵀ * B t₀) * (Q t₀)ᵀ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hQ₀QT, Matrix.mul_one]
            rw [← Matrix.mul_assoc (Q t₀) (Q t₀)ᵀ, hQ₀QT, Matrix.one_mul]
      _ = 0 := by rw [hBQ₀, neg_add_cancel, Matrix.mul_zero, Matrix.zero_mul]
  intro t ht
  have hQtQ : (Q t)ᵀ * Q t = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (hQ_SO t ht).1
  have hsum : (B t)ᵀ * Q t + (Q t)ᵀ * B t = 0 := by
    have h := congrArg (fun X ↦ (Q t)ᵀ * X * Q t) (hsym_zero t ht)
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at h
    calc (B t)ᵀ * Q t + (Q t)ᵀ * B t
        = ((Q t)ᵀ * Q t) * (B t)ᵀ * Q t + (Q t)ᵀ * B t * ((Q t)ᵀ * Q t) := by
            rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
      _ = (Q t)ᵀ * (Q t * (B t)ᵀ) * Q t + (Q t)ᵀ * (B t * (Q t)ᵀ) * Q t := by
            simp only [Matrix.mul_assoc]
      _ = 0 := h
  rw [isSkewMatrix_iff, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact eq_neg_of_add_eq_zero_left hsum

/-- **McLachlan–Scovel reduction from symmetric rigid body equations (eq. `rbnlms`, L917–L929)**:
Along any solution `(Q, P)` of `IsSymRigidBodySol lam s Q P` on a preconnected set `s` starting
with `Q(t₀) ∈ SO(n)` and `IsSkewMatrix ((Q t₀)ᵀ * P t₀)`, the submanifold
`{ (Q, P) | Q ∈ SO(n) ∧ IsSkewMatrix (Qᵀ P) }` is invariant, and `B := 2 • P` satisfies the
McLachlan–Scovel equations `Q̇ = Q J⁻¹(Qᵀ B)` and `Ḃ = B J⁻¹(Qᵀ B)`. -/
theorem mclachlan_scovel_of_sym_rigid_body {n : ℕ} {lam : Fin n → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {Q P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSymRigidBodySol lam s Q P)
    (hQ₀ : Q t₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hskew₀ : IsSkewMatrix ((Q t₀)ᵀ * P t₀)) :
    let B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ (2 : ℝ) • P t
    (∀ t ∈ s, Q t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      IsSkewMatrix ((Q t)ᵀ * P t) ∧ IsSkewMatrix ((Q t)ᵀ * B t)) ∧
    (∀ t ∈ s,
      HasDerivAt Q (Q t * inertiaOpInv lam ((Q t)ᵀ * B t)) t ∧
      HasDerivAt B (B t * inertiaOpInv lam ((Q t)ᵀ * B t)) t) := by
  intro B
  have hsol' := (isSymRigidBodySol_iff lam s Q P).mp hsol
  let U : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
    inertiaOpInv lam ((Q t)ᵀ * P t - (P t)ᵀ * Q t)
  have hU_skew : ∀ t ∈ s, IsSkewMatrix (U t) := fun t _ ↦
    isSkewMatrix_inertiaOpInv lam (isSkewMatrix_sub_transpose_mul (Q t) (P t))
  have hQ_SO : ∀ t ∈ s, Q t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
    have hQQT_d : ∀ t ∈ s, HasDerivAt (fun τ ↦ Q τ * (Q τ)ᵀ) 0 t := fun t ht ↦ by
      have hQd := (hsol' t ht).1
      refine (hQd.fun_mul (hasDerivAt_matrix_transpose hQd)).congr_deriv ?_
      rw [Matrix.transpose_mul, (isSkewMatrix_iff _).mp (hU_skew t ht),
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]
    have horth : ∀ t ∈ s, Q t ∈ Matrix.orthogonalGroup (Fin n) ℝ := fun t ht ↦ by
      rw [Matrix.mem_orthogonalGroup_iff, eq_of_hasDerivAt_zero_on hs hQQT_d ht₀ ht]
      exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ₀.1
    have hdet_sq : ∀ t ∈ s, (Q t).det ^ 2 = 1 := fun t ht ↦ by
      have hm := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp (horth t ht))
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hm; linarith [sq (Q t).det]
    have hcont_det : ContinuousOn (fun t ↦ (Q t).det) s :=
      continuous_id.matrix_det.comp_continuousOn fun t ht ↦
        (hsol' t ht).1.continuousAt.continuousWithinAt
    have hdet_pos : ∀ t ∈ s, 0 < (Q t).det := by
      have hsub : (fun t ↦ (Q t).det) '' s ⊆ Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) := by
        rintro y ⟨t, ht, rfl⟩
        have hsq := hdet_sq t ht
        have hne : (Q t).det ≠ 0 := fun h0 ↦ by rw [h0] at hsq; norm_num at hsq
        exact (lt_or_gt_of_ne hne).symm
      have hdet0 : (Q t₀).det = 1 := hQ₀.2
      have hne : (((fun t ↦ (Q t).det) '' s) ∩ Set.Ioi (0 : ℝ)).Nonempty :=
        ⟨(Q t₀).det, ⟨t₀, ht₀, rfl⟩, by simp [hdet0]⟩
      have hleft := (hs.image _ hcont_det).subset_left_of_subset_union isOpen_Ioi isOpen_Iio
        (Set.disjoint_left.mpr fun x h1 h2 ↦ lt_asymm h1 h2) hsub hne
      exact fun t ht ↦ hleft ⟨t, ht, rfl⟩
    intro t ht; rw [Matrix.mem_specialOrthogonalGroup_iff]
    exact ⟨horth t ht, by nlinarith [hdet_sq t ht, hdet_pos t ht]⟩
  have hskew : ∀ t ∈ s, IsSkewMatrix ((Q t)ᵀ * P t) :=
    mclachlan_scovel_invariance hs ht₀ hQ_SO hU_skew (fun t ht ↦ (hsol' t ht).1)
      (fun t ht ↦ (hsol' t ht).2) hskew₀
  have hQB_eq : ∀ t ∈ s, (Q t)ᵀ * B t = (Q t)ᵀ * P t - (P t)ᵀ * Q t := fun t ht ↦ by
    have hPQ : (P t)ᵀ * Q t = -((Q t)ᵀ * P t) := by
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using
        (isSkewMatrix_iff _).mp (hskew t ht)
    dsimp only [B]; rw [hPQ, sub_neg_eq_add, Matrix.mul_smul, two_smul ℝ]
  refine ⟨fun t ht ↦ ⟨hQ_SO t ht, hskew t ht, by
    simpa [B, Matrix.mul_smul] using isSkewMatrix_smul (2 : ℝ) (hskew t ht)⟩, fun t ht ↦ ?_⟩
  rw [hQB_eq t ht]; obtain ⟨hQd, hPd⟩ := hsol' t ht
  exact ⟨hQd, by simpa [B, Matrix.smul_mul] using hasDerivAt_const_smul_matrix (2 : ℝ) hPd⟩

/-- Concrete non-degenerate joint-hypothesis witness on `SO(2)` for both
`mclachlan_scovel_of_sym_rigid_body` and `mclachlan_scovel_invariance`: with `lam = ![1, 2]`,
`U₀ = !![0, -(2 / 3); 2 / 3, 0] ≠ 0`, `Q(t) = exp (t • U₀)`, `P(t) = Q(t) * rot90`, and
`B(t) = 2 • P(t)`, `(Q, P)` solves `IsSymRigidBodySol` on `Set.univ` with `Q(0) ∈ SO(2)` and
`IsSkewMatrix ((Q 0)ᵀ * P 0)`, and `(Q, B)` satisfies the McLachlan–Scovel invariance and ODE
conclusions on `Set.univ`. -/
theorem mclachlan_scovel_witness_fin_two :
    let lam : Fin 2 → ℝ := ![1, 2]
    let rot90 : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -1; 1, 0]
    let U₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -(2 / 3); 2 / 3, 0]
    let Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ NormedSpace.exp (t • U₀)
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Q t * rot90
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (2 : ℝ) • P t
    IsValidInertiaDiag lam ∧ U₀ ≠ 0 ∧ B 0 ≠ 0 ∧
      Q 0 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
      IsSkewMatrix ((Q 0)ᵀ * P 0) ∧
      IsSymRigidBodySol lam Set.univ Q P ∧
      (∀ t : ℝ, Q t ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
        IsSkewMatrix ((Q t)ᵀ * P t) ∧ IsSkewMatrix ((Q t)ᵀ * B t)) ∧
      (∀ t : ℝ,
        HasDerivAt Q (Q t * inertiaOpInv lam ((Q t)ᵀ * B t)) t ∧
        HasDerivAt B (B t * inertiaOpInv lam ((Q t)ᵀ * B t)) t) ∧
      IsSkewMatrix U₀ ∧
      (∀ t : ℝ, HasDerivAt Q (Q t * U₀) t ∧ HasDerivAt B (B t * U₀) t) := by
  intro lam rot90 U₀ Q P B
  have hlam : IsValidInertiaDiag lam := by
    rw [isValidInertiaDiag_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢ <;> norm_num
  have hU₀_ne : U₀ ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun (congr_fun h0 1) 0; simp [U₀] at h1
  have hU₀_skew : IsSkewMatrix U₀ := by
    rw [isSkewMatrix_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [U₀]
  have hrot_skew : IsSkewMatrix rot90 := by
    rw [isSkewMatrix_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [rot90]
  have hQ0_eq : Q 0 = 1 := by simp [Q]
  have hB₀_ne : B 0 ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun (congr_fun h0 1) 0; simp [B, P, hQ0_eq, rot90] at h1
  have hQ₀ : Q 0 ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [hQ0_eq]; exact one_mem _
  have hskew₀ : IsSkewMatrix ((Q 0)ᵀ * P 0) := by
    simpa [P, hQ0_eq] using hrot_skew
  have hQd : ∀ t : ℝ, HasDerivAt Q (Q t * U₀) t := fun t ↦ hasDerivAt_exp_smul_const U₀ t
  have hQQT_d : ∀ t : ℝ, HasDerivAt (fun τ ↦ Q τ * (Q τ)ᵀ) 0 t := fun t ↦ by
    refine ((hQd t).fun_mul (hasDerivAt_matrix_transpose (hQd t))).congr_deriv ?_
    rw [Matrix.transpose_mul, (isSkewMatrix_iff _).mp hU₀_skew,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]
  have hQQT : ∀ t : ℝ, Q t * (Q t)ᵀ = 1 := fun t ↦ by
    rw [eq_of_hasDerivAt_zero_on isPreconnected_univ (fun τ _ ↦ hQQT_d τ)
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ t), hQ0_eq, Matrix.transpose_one, Matrix.mul_one]
  have hQTQ : ∀ t : ℝ, (Q t)ᵀ * Q t = 1 := fun t ↦
    (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp
      ((Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mpr (hQQT t))
  have hQP_eq : ∀ t : ℝ, (Q t)ᵀ * P t = rot90 := fun t ↦ by
    simp only [P, ← Matrix.mul_assoc, hQTQ t, Matrix.one_mul]
  have hcomm_U₀_rot : U₀ * rot90 = rot90 * U₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, rot90]
  have hPd : ∀ t : ℝ, HasDerivAt P (P t * U₀) t := fun t ↦ by
    have hP' : HasDerivAt P (Q t * U₀ * rot90) t := (hQd t).mul_const rot90
    rwa [Matrix.mul_assoc, hcomm_U₀_rot, ← Matrix.mul_assoc] at hP'
  have hJinv : inertiaOpInv lam (rot90 - rot90ᵀ) = U₀ := by
    ext i j; rw [inertiaOpInv_apply]
    fin_cases i <;> fin_cases j <;> simp [rot90, lam, U₀] <;> norm_num
  have hU_eq : ∀ t : ℝ, inertiaOpInv lam ((Q t)ᵀ * P t - (P t)ᵀ * Q t) = U₀ := fun t ↦ by
    have hPQ : (P t)ᵀ * Q t = rot90ᵀ := by
      rw [← Matrix.transpose_transpose (Q t), ← Matrix.transpose_mul, hQP_eq t]
    rw [hQP_eq t, hPQ, hJinv]
  have hsol : IsSymRigidBodySol lam Set.univ Q P := by
    rw [isSymRigidBodySol_iff]; intro t _
    rw [hU_eq t]; exact ⟨hQd t, hPd t⟩
  obtain ⟨hMS_mem, hMS_deriv⟩ :=
    mclachlan_scovel_of_sym_rigid_body isPreconnected_univ (Set.mem_univ (0 : ℝ)) hsol hQ₀ hskew₀
  have hBd : ∀ t : ℝ, HasDerivAt B (B t * U₀) t := fun t ↦ by
    simpa [B, Matrix.smul_mul] using hasDerivAt_const_smul_matrix (2 : ℝ) (hPd t)
  have hQB₀_skew : IsSkewMatrix ((Q 0)ᵀ * B 0) :=
    (hMS_mem 0 (Set.mem_univ (0 : ℝ))).2.2
  have hinv : ∀ t ∈ Set.univ, IsSkewMatrix ((Q t)ᵀ * B t) :=
    mclachlan_scovel_invariance isPreconnected_univ (Set.mem_univ (0 : ℝ))
      (fun t ht ↦ (hMS_mem t ht).1) (fun _ _ ↦ hU₀_skew)
      (fun t _ ↦ hQd t) (fun t _ ↦ hBd t) hQB₀_skew
  refine ⟨hlam, hU₀_ne, hB₀_ne, hQ₀, hskew₀, hsol,
    fun t ↦ ⟨(hMS_mem t (Set.mem_univ t)).1, (hMS_mem t (Set.mem_univ t)).2.1,
      hinv t (Set.mem_univ t)⟩,
    fun t ↦ hMS_deriv t (Set.mem_univ t), hU₀_skew, fun t ↦ ⟨hQd t, hBd t⟩⟩

end McLachlanScovel

end Papers.arxiv_2404_06556
