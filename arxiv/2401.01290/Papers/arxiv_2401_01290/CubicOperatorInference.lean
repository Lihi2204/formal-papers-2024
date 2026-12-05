module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Padovan, Blaine Vollmer, Daniel J.
   Bodony, "Data-driven model reduction via non-intrusive optimization of projection operators
   and reduced-order dynamics", arXiv:2401.01290 (v1), https://arxiv.org/abs/2401.01290, DOI:
   https://doi.org/10.1137/24m1628414. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01290.OperatorInference

/-!
# Cubic-Linear Operator Inference for Discretized Complex Ginzburg–Landau Systems

This module formalizes single-trajectory and weighted multi-trajectory Tikhonov-regularized
cubic-linear Operator Inference least-squares objectives penalizing fourth-order tensor
matricizations, normal-equation global optimality, unique invertible closed-form solutions, and
the unconditional Moore–Penrose (`Matrix.pinv`) global least-squares minimizer from Section 4 of
`manuscript.tex` (`arXiv:2401.01290v1`, Padovan, Vollmer, and Bodony)
under standard Lean axioms.

## Main declarations

- **Cubic-linear Operator Inference**:
  `cubicOpInfCost`, `cubicOpInfRegCost`, `cubicOpInfOperatorMatrix`, `cubicOpInfOperatorEquiv`,
  `cubicOpInfFeatureVec`, `cubicOpInfFeatureMatrix`, `cubicOpInfWeightedFeatureMatrix`,
  `cubicOpInfPenaltyDiag`, `cubicOpInfPenaltyMatrix`, `posSemidef_cubicOpInfPenaltyMatrix`,
  `cubicOpInfCost_eq_trace`, `cubicOpInfRegCost_eq_trace_add_penalty`,
  `forall_le_cubicOpInfCost_iff`, `forall_le_cubicOpInfRegCost_iff`,
  `forall_le_cubicOpInfRegCost_iff_eq_inv`, `cubicOpInfPinvOperatorMatrix`,
  `cubicOpInfPinvParams`, `cubicOpInfCost_cubicOpInfPinvParams_le`.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.01290v1`):
  - `\label{sec:cgl}` cubic Operator Inference with fourth-order tensor Frobenius regularization
    (lines 545–553, 593–595): `cubicOpInfCost`, `cubicOpInfRegCost`, `cubicOpInfOperatorMatrix`,
    `cubicOpInfOperatorEquiv`, `cubicOpInfCost_eq_trace`, `cubicOpInfRegCost_eq_trace_add_penalty`,
    `forall_le_cubicOpInfCost_iff`, `forall_le_cubicOpInfRegCost_iff`,
    `forall_le_cubicOpInfRegCost_iff_eq_inv`, `cubicOpInfPinvParams`,
    `cubicOpInfCost_cubicOpInfPinvParams_le`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2401_01290

section CubicOperatorInference

/-- Unregularized single-trajectory cubic-linear Operator Inference least-squares cost. -/
def cubicOpInfCost {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ)
    (Ar : Matrix r r ℝ) (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) : ℝ :=
  ∑ i : Fin N, dotProduct (zDot i - cubicReducedDrift Ar Kr Br (zSnap i) (uSnap i))
    (zDot i - cubicReducedDrift Ar Kr Br (zSnap i) (uSnap i))

/-- Definitional expansion of `cubicOpInfCost`. -/
theorem cubicOpInfCost_def {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ)
    (Ar : Matrix r r ℝ) (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) :
    cubicOpInfCost zSnap zDot uSnap Ar Kr Br = ∑ i : Fin N,
      dotProduct (zDot i - cubicReducedDrift Ar Kr Br (zSnap i) (uSnap i))
        (zDot i - cubicReducedDrift Ar Kr Br (zSnap i) (uSnap i)) := by rfl

/-- Nonnegativity of `cubicOpInfCost`. -/
theorem cubicOpInfCost_nonneg {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ)
    (Ar : Matrix r r ℝ) (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) :
    0 ≤ cubicOpInfCost zSnap zDot uSnap Ar Kr Br := by
  rw [cubicOpInfCost_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Weighted multi-trajectory Tikhonov-regularized cubic-linear Operator Inference cost penalizing
the fourth-order tensor matricization Frobenius norm $\lambda_K \|\mathrm{Mat}(K_r)\|_F^2$. -/
noncomputable def cubicOpInfRegCost {r m : Type*} [Fintype r] [Fintype m] {M N : ℕ}
    (α : Fin M → ℝ) (zSnap zDot : Fin M → Fin N → r → ℝ) (uSnap : Fin M → Fin N → m → ℝ)
    (lamA lamK lamB : ℝ) (Ar : Matrix r r ℝ) (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) : ℝ :=
  (∑ j : Fin M, (1 / α j) * cubicOpInfCost (zSnap j) (zDot j) (uSnap j) Ar Kr Br) +
    lamA * (Arᵀ * Ar).trace + lamK * ((tensor4Matricize Kr)ᵀ * tensor4Matricize Kr).trace +
    lamB * (Brᵀ * Br).trace

/-- Definitional expansion of `cubicOpInfRegCost`. -/
theorem cubicOpInfRegCost_def {r m : Type*} [Fintype r] [Fintype m] {M N : ℕ}
    (α : Fin M → ℝ) (zSnap zDot : Fin M → Fin N → r → ℝ) (uSnap : Fin M → Fin N → m → ℝ)
    (lamA lamK lamB : ℝ) (Ar : Matrix r r ℝ) (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) :
    cubicOpInfRegCost α zSnap zDot uSnap lamA lamK lamB Ar Kr Br =
      (∑ j : Fin M, (1 / α j) * cubicOpInfCost (zSnap j) (zDot j) (uSnap j) Ar Kr Br) +
        lamA * (Arᵀ * Ar).trace + lamK * ((tensor4Matricize Kr)ᵀ * tensor4Matricize Kr).trace +
        lamB * (Brᵀ * Br).trace := by rfl

/-- Assembled cubic-linear Operator Inference row-block matrix
$[A_r \;\; \mathrm{Mat}(K_r) \;\; B_r]$. -/
def cubicOpInfOperatorMatrix {r m : Type*} (Ar : Matrix r r ℝ) (Kr : r → r → r → r → ℝ)
    (Br : Matrix r m ℝ) : Matrix r ((r ⊕ (r × r × r)) ⊕ m) ℝ :=
  Matrix.of fun a col ↦ match col with
    | Sum.inl (Sum.inl b) => Ar a b
    | Sum.inl (Sum.inr bcd) => Kr a bcd.1 bcd.2.1 bcd.2.2
    | Sum.inr c => Br a c

/-- Definitional expansion of `cubicOpInfOperatorMatrix`. -/
theorem cubicOpInfOperatorMatrix_def {r m : Type*} (Ar : Matrix r r ℝ) (Kr : r → r → r → r → ℝ)
    (Br : Matrix r m ℝ) : cubicOpInfOperatorMatrix Ar Kr Br = Matrix.of fun a col ↦ match col with
      | Sum.inl (Sum.inl b) => Ar a b
      | Sum.inl (Sum.inr bcd) => Kr a bcd.1 bcd.2.1 bcd.2.2
      | Sum.inr c => Br a c := by rfl

@[simp, grind =] theorem cubicOpInfOperatorMatrix_inl_inl {r m : Type*} (Ar : Matrix r r ℝ)
    (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) (a b : r) :
    cubicOpInfOperatorMatrix Ar Kr Br a (Sum.inl (Sum.inl b)) = Ar a b := by rfl

@[simp, grind =] theorem cubicOpInfOperatorMatrix_inl_inr {r m : Type*} (Ar : Matrix r r ℝ)
    (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) (a : r) (bcd : r × r × r) :
    cubicOpInfOperatorMatrix Ar Kr Br a (Sum.inl (Sum.inr bcd)) = Kr a bcd.1 bcd.2.1 bcd.2.2 := by
  rfl

@[simp, grind =] theorem cubicOpInfOperatorMatrix_inr {r m : Type*} (Ar : Matrix r r ℝ)
    (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) (a : r) (c : m) :
    cubicOpInfOperatorMatrix Ar Kr Br a (Sum.inr c) = Br a c := by rfl

/-- Linear isomorphism packaging `(Ar, Kr, Br)` as `Matrix r ((r ⊕ (r × r × r)) ⊕ m) ℝ`. -/
def cubicOpInfOperatorEquiv (r m : Type*) :
    (Matrix r r ℝ × (r → r → r → r → ℝ) × Matrix r m ℝ) ≃ₗ[ℝ]
      Matrix r ((r ⊕ (r × r × r)) ⊕ m) ℝ where
  toFun p := cubicOpInfOperatorMatrix p.1 p.2.1 p.2.2
  map_add' p q := by
    rcases p with ⟨A₁, K₁, B₁⟩; rcases q with ⟨A₂, K₂, B₂⟩
    ext a col; rcases col with ((b | bcd) | c) <;> rfl
  map_smul' α p := by rcases p with ⟨A, K, B⟩; ext a col; rcases col with ((b | bcd) | c) <;> rfl
  invFun O := (Matrix.of fun a b ↦ O a (Sum.inl (Sum.inl b)),
    fun a b c d ↦ O a (Sum.inl (Sum.inr (b, c, d))), Matrix.of fun a c ↦ O a (Sum.inr c))
  left_inv p := by rcases p with ⟨A, K, B⟩; rfl
  right_inv O := by ext a col; rcases col with ((b | ⟨b, c, d⟩) | c) <;> rfl

@[simp, grind =] theorem cubicOpInfOperatorEquiv_apply {r m : Type*}
    (Ar : Matrix r r ℝ) (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) :
    cubicOpInfOperatorEquiv r m (Ar, Kr, Br) = cubicOpInfOperatorMatrix Ar Kr Br := by rfl

/-- Cubic-linear Operator Inference feature vector $[z;\; z^{\otimes 3};\; u]$. -/
def cubicOpInfFeatureVec {r m : Type*} (z : r → ℝ) (u : m → ℝ) : ((r ⊕ (r × r × r)) ⊕ m) → ℝ
  | Sum.inl (Sum.inl b) => z b
  | Sum.inl (Sum.inr bcd) => z bcd.1 * z bcd.2.1 * z bcd.2.2
  | Sum.inr c => u c

@[simp, grind =] theorem cubicOpInfFeatureVec_inl_inl {r m : Type*} (z : r → ℝ) (u : m → ℝ)
    (b : r) : cubicOpInfFeatureVec z u (Sum.inl (Sum.inl b)) = z b := by rfl

@[simp, grind =] theorem cubicOpInfFeatureVec_inl_inr {r m : Type*} (z : r → ℝ) (u : m → ℝ)
    (bcd : r × r × r) :
    cubicOpInfFeatureVec z u (Sum.inl (Sum.inr bcd)) = z bcd.1 * z bcd.2.1 * z bcd.2.2 := by rfl

@[simp, grind =] theorem cubicOpInfFeatureVec_inr {r m : Type*} (z : r → ℝ) (u : m → ℝ) (c : m) :
    cubicOpInfFeatureVec z u (Sum.inr c) = u c := by rfl

/-- Multiplying `cubicOpInfOperatorMatrix Ar Kr Br` by `cubicOpInfFeatureVec z u` evaluates
`cubicReducedDrift Ar Kr Br z u`. -/
theorem cubicOpInfOperatorMatrix_mulVec_cubicOpInfFeatureVec {r m : Type*} [Fintype r] [Fintype m]
    (Ar : Matrix r r ℝ) (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) (z : r → ℝ) (u : m → ℝ) :
    cubicOpInfOperatorMatrix Ar Kr Br *ᵥ cubicOpInfFeatureVec z u =
      cubicReducedDrift Ar Kr Br z u := by
  ext a; simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    cubicOpInfOperatorMatrix_inl_inl, cubicOpInfOperatorMatrix_inl_inr,
    cubicOpInfOperatorMatrix_inr, cubicOpInfFeatureVec_inl_inl, cubicOpInfFeatureVec_inl_inr,
    cubicOpInfFeatureVec_inr, cubicReducedDrift_apply, cubicTensorContract_apply]
  have hc : ∑ b : r, ∑ c : r, ∑ d : r, Kr a b c d * (z b * z c * z d) =
      ∑ b : r, ∑ c : r, ∑ d : r, Kr a b c d * z b * z c * z d :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hc]

/-- Single-trajectory cubic-linear Operator Inference feature snapshot matrix. -/
def cubicOpInfFeatureMatrix {r m : Type*} {N : ℕ} (zSnap : Fin N → r → ℝ)
    (uSnap : Fin N → m → ℝ) : Matrix ((r ⊕ (r × r × r)) ⊕ m) (Fin N) ℝ :=
  Matrix.of fun col i ↦ cubicOpInfFeatureVec (zSnap i) (uSnap i) col

@[simp, grind =] theorem cubicOpInfFeatureMatrix_apply {r m : Type*} {N : ℕ}
    (zSnap : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ) (col : (r ⊕ (r × r × r)) ⊕ m) (i : Fin N) :
    cubicOpInfFeatureMatrix zSnap uSnap col i = cubicOpInfFeatureVec (zSnap i) (uSnap i) col := by
  rfl

/-- Exact matrix-trace representation of unregularized `cubicOpInfCost`. -/
theorem cubicOpInfCost_eq_trace {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ)
    (Ar : Matrix r r ℝ) (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) :
    cubicOpInfCost zSnap zDot uSnap Ar Kr Br =
      (((opInfTargetMatrix zDot -
          cubicOpInfOperatorMatrix Ar Kr Br * cubicOpInfFeatureMatrix zSnap uSnap)ᵀ *
        (opInfTargetMatrix zDot -
          cubicOpInfOperatorMatrix Ar Kr Br * cubicOpInfFeatureMatrix zSnap uSnap))).trace := by
  rw [cubicOpInfCost_def]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.sub_apply, opInfTargetMatrix_apply, dotProduct, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hcol : ∑ col, cubicOpInfOperatorMatrix Ar Kr Br a col *
      cubicOpInfFeatureMatrix zSnap uSnap col i =
      cubicReducedDrift Ar Kr Br (zSnap i) (uSnap i) a := by
    simpa only [cubicOpInfFeatureMatrix_apply, Matrix.mulVec, dotProduct] using
      congr_fun (cubicOpInfOperatorMatrix_mulVec_cubicOpInfFeatureVec
        Ar Kr Br (zSnap i) (uSnap i)) a
  rw [hcol]

/-- Weighted multi-trajectory cubic-linear feature matrix with column scaling $1 / \sqrt{\alpha_j}$.
-/
noncomputable def cubicOpInfWeightedFeatureMatrix {r m : Type*} {M N : ℕ} (α : Fin M → ℝ)
    (zSnap : Fin M → Fin N → r → ℝ) (uSnap : Fin M → Fin N → m → ℝ) :
    Matrix ((r ⊕ (r × r × r)) ⊕ m) (Fin M × Fin N) ℝ :=
  Matrix.of fun col ji ↦
    (1 / Real.sqrt (α ji.1)) * cubicOpInfFeatureVec (zSnap ji.1 ji.2) (uSnap ji.1 ji.2) col

@[simp, grind =] theorem cubicOpInfWeightedFeatureMatrix_apply {r m : Type*} {M N : ℕ}
    (α : Fin M → ℝ) (zSnap : Fin M → Fin N → r → ℝ) (uSnap : Fin M → Fin N → m → ℝ)
    (col : (r ⊕ (r × r × r)) ⊕ m) (ji : Fin M × Fin N) :
    cubicOpInfWeightedFeatureMatrix α zSnap uSnap col ji =
      (1 / Real.sqrt (α ji.1)) * cubicOpInfFeatureVec (zSnap ji.1 ji.2) (uSnap ji.1 ji.2) col := by
  rfl

/-- Diagonal Tikhonov penalty vector assigning `(lamA, lamK, lamB)` across cubic block columns. -/
def cubicOpInfPenaltyDiag {r m : Type*} (lamA lamK lamB : ℝ) : ((r ⊕ (r × r × r)) ⊕ m) → ℝ
  | Sum.inl (Sum.inl _) => lamA
  | Sum.inl (Sum.inr _) => lamK
  | Sum.inr _ => lamB

@[simp, grind =] theorem cubicOpInfPenaltyDiag_inl_inl {r m : Type*} (lamA lamK lamB : ℝ) (b : r) :
    cubicOpInfPenaltyDiag (r := r) (m := m) lamA lamK lamB (Sum.inl (Sum.inl b)) = lamA := by rfl

@[simp, grind =] theorem cubicOpInfPenaltyDiag_inl_inr {r m : Type*} (lamA lamK lamB : ℝ)
    (bcd : r × r × r) :
    cubicOpInfPenaltyDiag (r := r) (m := m) lamA lamK lamB (Sum.inl (Sum.inr bcd)) = lamK := by rfl

@[simp, grind =] theorem cubicOpInfPenaltyDiag_inr {r m : Type*} (lamA lamK lamB : ℝ) (c : m) :
    cubicOpInfPenaltyDiag (r := r) (m := m) lamA lamK lamB (Sum.inr c) = lamB := by rfl

/-- Diagonal Tikhonov regularization matrix
$\Gamma_{\mathrm{cub}} = \mathrm{diag}(\lambda_A I_r, \lambda_K I_{r^3}, \lambda_B I_m)$. -/
def cubicOpInfPenaltyMatrix {r m : Type*} [DecidableEq r] [DecidableEq m] (lamA lamK lamB : ℝ) :
    Matrix ((r ⊕ (r × r × r)) ⊕ m) ((r ⊕ (r × r × r)) ⊕ m) ℝ :=
  Matrix.diagonal (cubicOpInfPenaltyDiag lamA lamK lamB)

/-- Definitional expansion of `cubicOpInfPenaltyMatrix`. -/
theorem cubicOpInfPenaltyMatrix_def {r m : Type*} [DecidableEq r] [DecidableEq m]
    (lamA lamK lamB : ℝ) :
    cubicOpInfPenaltyMatrix (r := r) (m := m) lamA lamK lamB =
      Matrix.diagonal (cubicOpInfPenaltyDiag lamA lamK lamB) := by rfl

/-- When `0 ≤ lamA`, `0 ≤ lamK`, and `0 ≤ lamB`, `cubicOpInfPenaltyMatrix` is positive semidefinite.
-/
theorem posSemidef_cubicOpInfPenaltyMatrix {r m : Type*} [DecidableEq r] [DecidableEq m]
    {lamA lamK lamB : ℝ} (hA : 0 ≤ lamA) (hK : 0 ≤ lamK) (hB : 0 ≤ lamB) :
    (cubicOpInfPenaltyMatrix (r := r) (m := m) lamA lamK lamB).PosSemidef := by
  rw [cubicOpInfPenaltyMatrix_def, Matrix.posSemidef_diagonal_iff]
  rintro ((_ | _) | _) <;> assumption

/-- Exact matrix-trace representation of weighted Tikhonov-regularized multi-trajectory
`cubicOpInfRegCost` for positive trajectory weights `α j > 0`. -/
theorem cubicOpInfRegCost_eq_trace_add_penalty {r m : Type*} [Fintype r] [Fintype m]
    [DecidableEq r] [DecidableEq m] {M N : ℕ} {α : Fin M → ℝ} (hα : ∀ j, 0 < α j)
    (zSnap zDot : Fin M → Fin N → r → ℝ) (uSnap : Fin M → Fin N → m → ℝ) (lamA lamK lamB : ℝ)
    (Ar : Matrix r r ℝ) (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) :
    cubicOpInfRegCost α zSnap zDot uSnap lamA lamK lamB Ar Kr Br =
      (((opInfWeightedTargetMatrix α zDot -
          cubicOpInfOperatorMatrix Ar Kr Br *
            cubicOpInfWeightedFeatureMatrix α zSnap uSnap)ᵀ *
        (opInfWeightedTargetMatrix α zDot -
          cubicOpInfOperatorMatrix Ar Kr Br *
            cubicOpInfWeightedFeatureMatrix α zSnap uSnap))).trace +
      (cubicOpInfOperatorMatrix Ar Kr Br *
        cubicOpInfPenaltyMatrix (r := r) (m := m) lamA lamK lamB *
        (cubicOpInfOperatorMatrix Ar Kr Br)ᵀ).trace := by
  let O := cubicOpInfOperatorMatrix Ar Kr Br
  let Zdot := opInfWeightedTargetMatrix α zDot
  let D := cubicOpInfWeightedFeatureMatrix α zSnap uSnap
  let Γ := cubicOpInfPenaltyMatrix (r := r) (m := m) lamA lamK lamB
  have hdata : (∑ j : Fin M, (1 / α j) * cubicOpInfCost (zSnap j) (zDot j) (uSnap j) Ar Kr Br) =
      ((Zdot - O * D)ᵀ * (Zdot - O * D)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cubicOpInfCost_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hOD : ∀ a : r, ∑ col, O a col * D col (j, i) =
        (1 / Real.sqrt (α j)) * cubicReducedDrift Ar Kr Br (zSnap j i) (uSnap j i) a := fun a ↦ by
      have h1 := congr_fun (cubicOpInfOperatorMatrix_mulVec_cubicOpInfFeatureVec
        Ar Kr Br (zSnap j i) (uSnap j i)) a
      simp only [Matrix.mulVec, dotProduct] at h1
      let w := 1 / Real.sqrt (α j)
      calc ∑ col, O a col * (w * cubicOpInfFeatureVec (zSnap j i) (uSnap j i) col)
          = w * ∑ col, O a col * cubicOpInfFeatureVec (zSnap j i) (uSnap j i) col := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = w * cubicReducedDrift Ar Kr Br (zSnap j i) (uSnap j i) a := by rw [h1]
    have hsq : (1 / Real.sqrt (α j)) ^ 2 = 1 / α j := by
      rw [div_pow, one_pow, Real.sq_sqrt (hα j).le]
    simp only [dotProduct, Pi.sub_apply, Zdot, opInfWeightedTargetMatrix_apply, hOD,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc (1 / α j) * ((zDot j i a - cubicReducedDrift Ar Kr Br (zSnap j i) (uSnap j i) a) *
          (zDot j i a - cubicReducedDrift Ar Kr Br (zSnap j i) (uSnap j i) a))
        = (1 / Real.sqrt (α j)) ^ 2 *
            (zDot j i a - cubicReducedDrift Ar Kr Br (zSnap j i) (uSnap j i) a) ^ 2 := by
            rw [hsq]; ring
      _ = ((1 / Real.sqrt (α j)) * zDot j i a -
            (1 / Real.sqrt (α j)) * cubicReducedDrift Ar Kr Br (zSnap j i) (uSnap j i) a) *
          ((1 / Real.sqrt (α j)) * zDot j i a -
            (1 / Real.sqrt (α j)) * cubicReducedDrift Ar Kr Br (zSnap j i) (uSnap j i) a) := by
            ring
  have hpen : lamA * (Arᵀ * Ar).trace +
      lamK * ((tensor4Matricize Kr)ᵀ * tensor4Matricize Kr).trace +
      lamB * (Brᵀ * Br).trace = (O * Γ * Oᵀ).trace := by
    have hdiag : (O * Γ * Oᵀ).trace =
        ∑ a : r, ∑ col : (r ⊕ (r × r × r)) ⊕ m,
          cubicOpInfPenaltyDiag lamA lamK lamB col * (O a col) ^ 2 := by
      simp only [Γ, cubicOpInfPenaltyMatrix_def, Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiag, trace_transpose_mul_self_eq_sum_sq Ar,
      trace_transpose_mul_self_eq_sum_sq (tensor4Matricize Kr),
      trace_transpose_mul_self_eq_sum_sq Br]
    simp only [Fintype.sum_sum_type, O, cubicOpInfOperatorMatrix_inl_inl,
      cubicOpInfOperatorMatrix_inl_inr, cubicOpInfOperatorMatrix_inr,
      cubicOpInfPenaltyDiag_inl_inl, cubicOpInfPenaltyDiag_inl_inr, cubicOpInfPenaltyDiag_inr,
      tensor4Matricize_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [cubicOpInfRegCost_def, hdata, add_assoc, add_assoc, ← add_assoc (lamA * _), hpen]

/-- Global optimality characterization for unregularized `cubicOpInfCost` via normal equations. -/
theorem forall_le_cubicOpInfCost_iff {r m : Type*} [Fintype r] [Fintype m]
    {N : ℕ} (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ)
    (Ar : Matrix r r ℝ) (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) :
    (∀ (Ar' : Matrix r r ℝ) (Kr' : r → r → r → r → ℝ) (Br' : Matrix r m ℝ),
      cubicOpInfCost zSnap zDot uSnap Ar Kr Br ≤ cubicOpInfCost zSnap zDot uSnap Ar' Kr' Br') ↔
      cubicOpInfOperatorMatrix Ar Kr Br *
        (cubicOpInfFeatureMatrix zSnap uSnap * (cubicOpInfFeatureMatrix zSnap uSnap)ᵀ) =
        opInfTargetMatrix zDot * (cubicOpInfFeatureMatrix zSnap uSnap)ᵀ := by
  have h0 := forall_le_trace_sub_mul_add_penalty_iff (opInfTargetMatrix zDot)
    (cubicOpInfFeatureMatrix zSnap uSnap)
    (Matrix.PosSemidef.zero (n := (r ⊕ (r × r × r)) ⊕ m) (R := ℝ))
    (cubicOpInfOperatorMatrix Ar Kr Br)
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, add_zero] at h0
  rw [← h0]
  refine ⟨fun h O' ↦ ?_, fun h Ar' Kr' Br' ↦ ?_⟩
  · obtain ⟨⟨Ar', Kr', Br'⟩, rfl⟩ := (cubicOpInfOperatorEquiv r m).surjective O'
    simpa only [cubicOpInfOperatorEquiv_apply, cubicOpInfCost_eq_trace] using h Ar' Kr' Br'
  · simpa only [cubicOpInfCost_eq_trace] using h (cubicOpInfOperatorMatrix Ar' Kr' Br')

/-- Global optimality characterization for weighted Tikhonov-regularized `cubicOpInfRegCost`. -/
theorem forall_le_cubicOpInfRegCost_iff {r m : Type*} [Fintype r] [Fintype m]
    [DecidableEq r] [DecidableEq m] {M N : ℕ} {α : Fin M → ℝ} (hα : ∀ j, 0 < α j)
    (zSnap zDot : Fin M → Fin N → r → ℝ) (uSnap : Fin M → Fin N → m → ℝ)
    {lamA lamK lamB : ℝ} (hA : 0 ≤ lamA) (hK : 0 ≤ lamK) (hB : 0 ≤ lamB)
    (Ar : Matrix r r ℝ) (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) :
    (∀ (Ar' : Matrix r r ℝ) (Kr' : r → r → r → r → ℝ) (Br' : Matrix r m ℝ),
      cubicOpInfRegCost α zSnap zDot uSnap lamA lamK lamB Ar Kr Br ≤
        cubicOpInfRegCost α zSnap zDot uSnap lamA lamK lamB Ar' Kr' Br') ↔
      cubicOpInfOperatorMatrix Ar Kr Br *
        (cubicOpInfWeightedFeatureMatrix α zSnap uSnap *
          (cubicOpInfWeightedFeatureMatrix α zSnap uSnap)ᵀ +
          cubicOpInfPenaltyMatrix (r := r) (m := m) lamA lamK lamB) =
        opInfWeightedTargetMatrix α zDot *
          (cubicOpInfWeightedFeatureMatrix α zSnap uSnap)ᵀ := by
  have hΓ := posSemidef_cubicOpInfPenaltyMatrix (r := r) (m := m) hA hK hB
  rw [← forall_le_trace_sub_mul_add_penalty_iff (opInfWeightedTargetMatrix α zDot)
    (cubicOpInfWeightedFeatureMatrix α zSnap uSnap) hΓ (cubicOpInfOperatorMatrix Ar Kr Br)]
  refine ⟨fun h O' ↦ ?_, fun h Ar' Kr' Br' ↦ ?_⟩
  · obtain ⟨⟨Ar', Kr', Br'⟩, rfl⟩ := (cubicOpInfOperatorEquiv r m).surjective O'
    simpa only [cubicOpInfOperatorEquiv_apply, cubicOpInfRegCost_eq_trace_add_penalty hα] using
      h Ar' Kr' Br'
  · simpa only [cubicOpInfRegCost_eq_trace_add_penalty hα] using
      h (cubicOpInfOperatorMatrix Ar' Kr' Br')

/-- Unique closed-form global minimizer of `cubicOpInfRegCost` when `D * Dᵀ + Γ` is invertible. -/
theorem forall_le_cubicOpInfRegCost_iff_eq_inv {r m : Type*} [Fintype r] [Fintype m]
    [DecidableEq r] [DecidableEq m] {M N : ℕ} {α : Fin M → ℝ} (hα : ∀ j, 0 < α j)
    (zSnap zDot : Fin M → Fin N → r → ℝ) (uSnap : Fin M → Fin N → m → ℝ)
    {lamA lamK lamB : ℝ} (hA : 0 ≤ lamA) (hK : 0 ≤ lamK) (hB : 0 ≤ lamB)
    (hUnit : IsUnit (cubicOpInfWeightedFeatureMatrix α zSnap uSnap *
      (cubicOpInfWeightedFeatureMatrix α zSnap uSnap)ᵀ +
      cubicOpInfPenaltyMatrix (r := r) (m := m) lamA lamK lamB))
    (Ar : Matrix r r ℝ) (Kr : r → r → r → r → ℝ) (Br : Matrix r m ℝ) :
    (∀ (Ar' : Matrix r r ℝ) (Kr' : r → r → r → r → ℝ) (Br' : Matrix r m ℝ),
      cubicOpInfRegCost α zSnap zDot uSnap lamA lamK lamB Ar Kr Br ≤
        cubicOpInfRegCost α zSnap zDot uSnap lamA lamK lamB Ar' Kr' Br') ↔
      cubicOpInfOperatorMatrix Ar Kr Br =
        opInfWeightedTargetMatrix α zDot * (cubicOpInfWeightedFeatureMatrix α zSnap uSnap)ᵀ *
          (cubicOpInfWeightedFeatureMatrix α zSnap uSnap *
            (cubicOpInfWeightedFeatureMatrix α zSnap uSnap)ᵀ +
            cubicOpInfPenaltyMatrix (r := r) (m := m) lamA lamK lamB)⁻¹ := by
  have hΓ := posSemidef_cubicOpInfPenaltyMatrix (r := r) (m := m) hA hK hB
  rw [forall_le_cubicOpInfRegCost_iff hα zSnap zDot uSnap hA hK hB Ar Kr Br,
    ← forall_le_trace_sub_mul_add_penalty_iff (opInfWeightedTargetMatrix α zDot)
      (cubicOpInfWeightedFeatureMatrix α zSnap uSnap) hΓ (cubicOpInfOperatorMatrix Ar Kr Br),
    forall_le_trace_sub_mul_add_penalty_iff_eq_inv (opInfWeightedTargetMatrix α zDot)
      (cubicOpInfWeightedFeatureMatrix α zSnap uSnap) hΓ hUnit (cubicOpInfOperatorMatrix Ar Kr Br)]

/-- Closed-form Moore–Penrose cubic Operator Inference matrix $\hat{O}_{\mathrm{cub}} =
\dot{Z} D_{\mathrm{cub}}^+$. -/
noncomputable def cubicOpInfPinvOperatorMatrix {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ) :
    Matrix r ((r ⊕ (r × r × r)) ⊕ m) ℝ :=
  opInfTargetMatrix zDot * (cubicOpInfFeatureMatrix zSnap uSnap).pinv

/-- Closed-form Moore–Penrose cubic Operator Inference parameter tuple
$(\hat{A}_r, \hat{K}_r, \hat{B}_r)$ extracted via `(cubicOpInfOperatorEquiv r m).symm`. -/
noncomputable def cubicOpInfPinvParams {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ) :
    Matrix r r ℝ × (r → r → r → r → ℝ) × Matrix r m ℝ :=
  (cubicOpInfOperatorEquiv r m).symm (cubicOpInfPinvOperatorMatrix zSnap zDot uSnap)

/-- Unconditional global optimality of the Moore–Penrose cubic Operator Inference estimator
`cubicOpInfPinvParams zSnap zDot uSnap` for all snapshot datasets without rank assumptions. -/
theorem cubicOpInfCost_cubicOpInfPinvParams_le {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ) :
    let p := cubicOpInfPinvParams zSnap zDot uSnap
    ∀ (Ar' : Matrix r r ℝ) (Kr' : r → r → r → r → ℝ) (Br' : Matrix r m ℝ),
      cubicOpInfCost zSnap zDot uSnap p.1 p.2.1 p.2.2 ≤
        cubicOpInfCost zSnap zDot uSnap Ar' Kr' Br' := by
  intro p Ar' Kr' Br'
  have heq : cubicOpInfOperatorMatrix p.1 p.2.1 p.2.2 =
      opInfTargetMatrix zDot * (cubicOpInfFeatureMatrix zSnap uSnap).pinv :=
    (cubicOpInfOperatorEquiv r m).apply_symm_apply _
  rw [cubicOpInfCost_eq_trace, cubicOpInfCost_eq_trace, heq]
  exact trace_sub_mul_pinv_le (opInfTargetMatrix zDot)
    (cubicOpInfFeatureMatrix zSnap uSnap) (cubicOpInfOperatorMatrix Ar' Kr' Br')

end CubicOperatorInference

end Papers.arxiv_2401_01290
