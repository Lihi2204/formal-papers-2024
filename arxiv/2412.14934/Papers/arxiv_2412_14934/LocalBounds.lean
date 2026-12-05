module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yurii Nesterov, "Local and Global Convergence of Greedy Parabolic Target-Following Methods for
Linear Programming", arXiv:2412.14934 (v1), https://arxiv.org/abs/2412.14934. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import PaperLib.Optimization.InteriorPoint.StandardFormQP

/-!
# Local Size Bounds for the Universal Tangent Direction

Formalizes the local analysis of the Universal Tangent Direction (UTD) for standard-form LP under
primal–dual non-degeneracy: matrix norms, optimal partitions, duality-gap and coordinate proximity
bounds, spectral UTD norm bounds with an entrywise-norm counterexample, local neighborhood and
Hadamard-product bounds, and a joint `Fin 2 ⊕ Fin 2` non-vacuity witness.

## Main declarations

- Matrix norms & optimal partition: `matInfNorm`, `basisMatrix`, `nonBasisMatrix`, `basisRatio`,
  `basisKappaInf`, `basisKappaOp`, `IsNonDegenerateOpt`, `xStarMin`, `sStarMin`, `piStar`.
- Proximity bounds: `duality_gap_partition`, `abs_xB_sub_le`, `abs_sN_sub_le`, `abs_xB_sub_le_op`,
  `abs_sN_sub_le_op`, `weighted_l1_le_gap`, `xB_ge_of_gap`, `sN_ge_of_gap`, `xB_ge_of_gap_op`,
  `sN_ge_of_gap_op`.
- UTD local bounds & counterexample: `deltaX`, `deltaS`, `rhoX`, `rhoS`, `utd_local_bounds`,
  `utd_local_bounds_of_lt_inv_sq`, `theorem1_entrywise_counterexample`.
- Neighborhood & Hadamard bounds: `rhoX_le_of_gap`, `rhoS_le_of_gap`, `deltaX_le_of_gap`,
  `deltaS_le_of_gap` (and `_lt_div` variants), `utd_prod_bound_B`, `utd_prod_bound_N`,
  `utd_norm_x_le`, `utd_norm_s_le`, `utd_hadamard_sq_le`, `utd_hadamard_le`,
  `exists_nonDegenerateOpt_local_nbhd_fin_two`.

## Source correspondence

Section 3 and matrix-norm notation of `arXiv:2412.14934v1`:
- `\label{ass-ND}`: `IsNonDegenerateOpt` (`isPrimalOptimal`, `isDualOptimal`,
  `unique_primalOptimal`, `xStarB_eq`, `yStar_eq`, `sStarN_eq`), `xStarMin`, `sStarMin`, `piStar`,
  `basisKappaInf`, `basisKappaOp`.
- `\label{lm-Use}`: `duality_gap_partition`, `abs_xB_sub_le`,
  `abs_sN_sub_le`, `abs_xB_sub_le_op`, `abs_sN_sub_le_op`.
- `\label{cor-Use}`: `weighted_l1_le_gap`, `xB_ge_of_gap`,
  `sN_ge_of_gap`, `xB_ge_of_gap_op`, `sN_ge_of_gap_op`.
- `\label{def-Norms}`, `\label{eq-DBound}`: `deltaX`, `deltaS`, `rhoX`,
  `rhoS`, `utd_local_bounds`, `utd_local_bounds_of_lt_inv_sq`, `theorem1_entrywise_counterexample`.
- `\label{lm-Suff}`:
  `rhoX_le_of_gap`, `rhoS_le_of_gap`, `deltaX_le_of_gap`, `deltaS_le_of_gap` (`_lt_div` variants).
- `\label{lm-DBound2}`,
  `\label{eq-SumBND}`: `utd_prod_bound_B`, `utd_prod_bound_N`, `utd_norm_x_le`, `utd_norm_s_le`,
  `utd_hadamard_sq_le`, `utd_hadamard_le`.

## Formalization Notes

In `arXiv:2412.14934v1`, Section 3 defines $\kappa = \|A_B^{-1} A_N\|_\infty$ as the entrywise
max-abs norm (`basisKappaInf`), for which `\label{lm-Use}` and `\label{cor-Use}` hold. However,
`\label{eq-DBound}` relies on the $\ell_2$-operator bounds $\|(A_B^{-1} A_N) u\| \le \kappa \|u\|$
and $\|(A_N^\top A_B^{-\top}) v\| \le \kappa \|v\|$, which fail for `basisKappaInf`
(`theorem1_entrywise_counterexample`). Replacing $\kappa$ by `basisKappaOp` restores
`\label{eq-DBound}`, and `\label{eq-SumBND}` while
satisfying `basisKappaInf A ≤ basisKappaOp A`.
-/

@[expose] public section

namespace Papers.arxiv_2412_14934

open scoped Matrix
open Optimization.InteriorPoint LinearProgramming

section PrivateHelpers

private lemma vecNorm_eq_euclidean_norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecNorm v = ‖WithLp.toLp 2 v‖ := by
  rw [vecNorm_def, EuclideanSpace.norm_eq]; congr 1; simp [dotProduct, sq]

private lemma abs_apply_le_vecNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ vecNorm v := by
  refine le_of_sq_le_sq ?_ (vecNorm_nonneg v)
  rw [sq_abs, vecNorm_sq, dotProduct]
  simpa [sq] using Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)

private lemma vecNorm_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    vecNorm (u - v) ≤ vecNorm u + vecNorm v := by
  rw [sub_eq_add_neg]; simpa only [vecNorm_neg] using vecNorm_add_le u (-v)

private lemma vecNorm_diag_mul_le {ι : Type*} [Fintype ι] {w v : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hw0 : ∀ i, 0 ≤ w i) (hwM : ∀ i, w i ≤ M) :
    vecNorm (fun i ↦ w i * v i) ≤ M * vecNorm v := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hM (vecNorm_nonneg v))
  rw [vecNorm_sq, mul_pow, vecNorm_sq, dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hwi : w i ^ 2 ≤ M ^ 2 := by nlinarith [hw0 i, hwM i]
  rw [show (w i * v i) * (w i * v i) = w i ^ 2 * (v i * v i) by ring]
  exact mul_le_mul_of_nonneg_right hwi (mul_self_nonneg (v i))

private lemma vecNorm_sum_sq {m k : Type*} [Fintype m] [Fintype k] (v : m ⊕ k → ℝ) :
    vecNorm v ^ 2 = vecNorm (v ∘ Sum.inl) ^ 2 + vecNorm (v ∘ Sum.inr) ^ 2 := by
  rw [vecNorm_sq, vecNorm_sq, vecNorm_sq, dotProduct, dotProduct, dotProduct, Fintype.sum_sum_type]
  rfl

private lemma vecNorm_hadamard_sq_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    vecNorm (u * v) ^ 2 ≤ vecNorm u ^ 2 * vecNorm v ^ 2 := by
  rw [vecNorm_sq, vecNorm_sq, vecNorm_sq, dotProduct, dotProduct, dotProduct, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, show (u * v) i * (u * v) i = (u i * u i) * (v i * v i) by
    simp only [Pi.mul_apply]; ring]
  exact Finset.single_le_sum
    (fun j _ ↦ mul_nonneg (mul_self_nonneg (u i)) (mul_self_nonneg (v j))) (Finset.mem_univ i)

private lemma sum_mul_single {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (j : ι) :
    ∑ l : ι, f l * Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) l = f j := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl; simp [Pi.single_eq_of_ne hl]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma toEuclideanLin_adjoint_apply_ofLp {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] (C : Matrix m k ℝ) (v : m → ℝ) (j : k) :
    (C.toEuclideanLin.toContinuousLinearMap.adjoint (WithLp.toLp 2 v)).ofLp j = (Cᵀ *ᵥ v) j := by
  let L := C.toEuclideanLin.toContinuousLinearMap
  have h1 : inner ℝ (EuclideanSpace.single j (1 : ℝ)) (L.adjoint (WithLp.toLp 2 v)) =
      (L.adjoint (WithLp.toLp 2 v)).ofLp j := by simp [PiLp.inner_apply]
  rw [← h1, L.adjoint_inner_right]
  simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, PiLp.inner_apply,
    RCLike.inner_apply, RCLike.conj_to_real, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show ∑ l, C i l * (EuclideanSpace.single j (1 : ℝ)).ofLp l = C i j from
    sum_mul_single (C i) j, mul_comm]

private lemma scaled_vecNorm_le {ι : Type*} [Fintype ι] {u d : ι → ℝ} {c denom : ℝ}
    (hc : 0 < c) (hden : 0 < denom) (hunn : ∀ i, 0 ≤ u i) (hulow : ∀ i, denom / c ≤ u i) :
    vecNorm (fun i ↦ d i / u i) ≤ c * vecNorm d / denom := by
  have hinv : ∀ i, (u i)⁻¹ ≤ c / denom := fun i ↦ by
    simpa only [one_div, inv_div] using one_div_le_one_div_of_le (div_pos hden hc) (hulow i)
  rw [show (fun i ↦ d i / u i) = fun i ↦ (u i)⁻¹ * d i from funext fun _ ↦ div_eq_inv_mul _ _]
  exact (vecNorm_diag_mul_le (div_nonneg hc.le hden.le)
    (fun i ↦ inv_nonneg.mpr (hunn i)) hinv).trans_eq (by ring)

end PrivateHelpers

/-! ### 1. Matrix Norms, Optimal Partition, and Non-Degeneracy -/

section MatrixNorms
variable {p q : Type*} [Fintype p] [Fintype q]

/-- Entrywise max-abs norm $\max_{i,j} |C_{i,j}|$ of a real matrix `C`. -/
noncomputable def matInfNorm (C : Matrix p q ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun ij : p × q ↦ |C ij.1 ij.2|)
theorem matInfNorm_def (C : Matrix p q ℝ) :
    matInfNorm C = Finset.univ.fold max 0 (fun ij : p × q ↦ |C ij.1 ij.2|) := rfl
@[simp, grind =] theorem matInfNorm_le_iff {C : Matrix p q ℝ} {r : ℝ} :
    matInfNorm C ≤ r ↔ 0 ≤ r ∧ ∀ i j, |C i j| ≤ r := by
  rw [matInfNorm_def, Finset.fold_max_le]; simp [Prod.forall]
/-- The entrywise max-abs norm is nonnegative. -/
theorem matInfNorm_nonneg (C : Matrix p q ℝ) : 0 ≤ matInfNorm C := (matInfNorm_le_iff.mp le_rfl).1
/-- Every entry magnitude of `C` is bounded above by `matInfNorm C`. -/
theorem abs_apply_le_matInfNorm (C : Matrix p q ℝ) (i : p) (j : q) :
    |C i j| ≤ matInfNorm C := (matInfNorm_le_iff.mp le_rfl).2 i j
@[simp, grind =] theorem matInfNorm_zero : matInfNorm (0 : Matrix p q ℝ) = 0 :=
  le_antisymm (matInfNorm_le_iff.mpr ⟨le_rfl, fun _ _ ↦ by simp⟩) (matInfNorm_nonneg 0)
/-- The entrywise max-abs norm is invariant under matrix transposition. -/
@[simp, grind =] theorem matInfNorm_transpose (C : Matrix p q ℝ) :
    matInfNorm Cᵀ = matInfNorm C :=
  le_antisymm
    (matInfNorm_le_iff.mpr ⟨matInfNorm_nonneg C, fun j i ↦ abs_apply_le_matInfNorm C i j⟩)
    (matInfNorm_le_iff.mpr ⟨matInfNorm_nonneg Cᵀ, fun i j ↦ by
      simpa only [Matrix.transpose_apply] using abs_apply_le_matInfNorm Cᵀ j i⟩)
/-- Coordinatewise bound `|(C *ᵥ x) i| ≤ matInfNorm C * ∑ j, |x j|`. -/
theorem abs_mulVec_le_matInfNorm_mul_l1 (C : Matrix p q ℝ) (x : q → ℝ) (i : p) :
    |(C *ᵥ x) i| ≤ matInfNorm C * ∑ j, |x j| := by
  calc
    |(C *ᵥ x) i| = |∑ j, C i j * x j| := rfl
    _ ≤ ∑ j, |C i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |C i j| * |x j| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ j, matInfNorm C * |x j| := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (abs_apply_le_matInfNorm C i j) (abs_nonneg _)
    _ = matInfNorm C * ∑ j, |x j| := (Finset.mul_sum _ _ _).symm

end MatrixNorms

section PartitionDefs
variable {m k : Type*}

/-- Basic submatrix $A_B \in \mathbb{R}^{m \times m}$ extracted from `A : Matrix m (m ⊕ k) ℝ`. -/
def basisMatrix (A : Matrix m (m ⊕ k) ℝ) : Matrix m m ℝ := A.submatrix id Sum.inl
theorem basisMatrix_def (A : Matrix m (m ⊕ k) ℝ) : basisMatrix A = A.submatrix id Sum.inl := rfl
@[simp, grind =] theorem basisMatrix_apply (A : Matrix m (m ⊕ k) ℝ) (i j : m) :
    basisMatrix A i j = A i (Sum.inl j) := rfl

/-- Non-basic submatrix $A_N \in \mathbb{R}^{m \times k}$ extracted from `A`. -/
def nonBasisMatrix (A : Matrix m (m ⊕ k) ℝ) : Matrix m k ℝ := A.submatrix id Sum.inr
theorem nonBasisMatrix_def (A : Matrix m (m ⊕ k) ℝ) :
    nonBasisMatrix A = A.submatrix id Sum.inr := rfl
@[simp, grind =] theorem nonBasisMatrix_apply (A : Matrix m (m ⊕ k) ℝ) (i : m) (j : k) :
    nonBasisMatrix A i j = A i (Sum.inr j) := rfl

private lemma mulVec_partition [Fintype m] [Fintype k] (A : Matrix m (m ⊕ k) ℝ) (x : m ⊕ k → ℝ) :
    A *ᵥ x = basisMatrix A *ᵥ (x ∘ Sum.inl) + nonBasisMatrix A *ᵥ (x ∘ Sum.inr) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Fintype.sum_sum_type,
    basisMatrix_apply, nonBasisMatrix_apply, Function.comp_apply]

/-- Basis ratio matrix $A_B^{-1} A_N \in \mathbb{R}^{m \times k}$. -/
noncomputable def basisRatio [Fintype m] [DecidableEq m] (A : Matrix m (m ⊕ k) ℝ) :
    Matrix m k ℝ := (basisMatrix A)⁻¹ * nonBasisMatrix A
theorem basisRatio_def [Fintype m] [DecidableEq m] (A : Matrix m (m ⊕ k) ℝ) :
    basisRatio A = (basisMatrix A)⁻¹ * nonBasisMatrix A := rfl

/-- Entrywise max-abs condition constant $\kappa_\infty = \|A_B^{-1} A_N\|_\infty$. -/
noncomputable def basisKappaInf [Fintype m] [Fintype k] [DecidableEq m]
    (A : Matrix m (m ⊕ k) ℝ) : ℝ := matInfNorm (basisRatio A)
theorem basisKappaInf_def [Fintype m] [Fintype k] [DecidableEq m] (A : Matrix m (m ⊕ k) ℝ) :
    basisKappaInf A = matInfNorm (basisRatio A) := rfl
/-- `basisKappaInf A` is nonnegative. -/
theorem basisKappaInf_nonneg [Fintype m] [Fintype k] [DecidableEq m] (A : Matrix m (m ⊕ k) ℝ) :
    0 ≤ basisKappaInf A := matInfNorm_nonneg _

section OpNorm
variable [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- Euclidean operator (spectral) condition constant $\kappa = \|A_B^{-1} A_N\|_2$. -/
noncomputable def basisKappaOp (A : Matrix m (m ⊕ k) ℝ) : ℝ :=
  ‖(basisRatio A).toEuclideanLin.toContinuousLinearMap‖
theorem basisKappaOp_def (A : Matrix m (m ⊕ k) ℝ) :
    basisKappaOp A = ‖(basisRatio A).toEuclideanLin.toContinuousLinearMap‖ := rfl
/-- `basisKappaOp A` is nonnegative. -/
theorem basisKappaOp_nonneg (A : Matrix m (m ⊕ k) ℝ) : 0 ≤ basisKappaOp A := norm_nonneg _

/-- Euclidean operator-norm bound for multiplication by `basisRatio A`. -/
theorem vecNorm_basisRatio_mulVec_le (A : Matrix m (m ⊕ k) ℝ) (u : k → ℝ) :
    vecNorm (basisRatio A *ᵥ u) ≤ basisKappaOp A * vecNorm u := by
  rw [vecNorm_eq_euclidean_norm, vecNorm_eq_euclidean_norm, basisKappaOp_def]
  exact ContinuousLinearMap.le_opNorm
    (basisRatio A).toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 u)

/-- Euclidean operator-norm bound for multiplication by `(basisRatio A)ᵀ`. -/
theorem vecNorm_basisRatio_transpose_mulVec_le (A : Matrix m (m ⊕ k) ℝ) (v : m → ℝ) :
    vecNorm ((basisRatio A)ᵀ *ᵥ v) ≤ basisKappaOp A * vecNorm v := by
  let L := (basisRatio A).toEuclideanLin.toContinuousLinearMap
  have hadj : L.adjoint (WithLp.toLp 2 v) = WithLp.toLp 2 ((basisRatio A)ᵀ *ᵥ v) := by
    ext j; exact toEuclideanLin_adjoint_apply_ofLp (basisRatio A) v j
  rw [vecNorm_eq_euclidean_norm, vecNorm_eq_euclidean_norm, basisKappaOp_def, ← hadj]
  exact (ContinuousLinearMap.le_opNorm L.adjoint _).trans_eq <| by
    rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint L]

/-- The entrywise max-abs norm of `basisRatio A` is bounded above by its Euclidean operator norm. -/
theorem basisKappaInf_le_basisKappaOp (A : Matrix m (m ⊕ k) ℝ) :
    basisKappaInf A ≤ basisKappaOp A := by
  rw [basisKappaInf_def, matInfNorm_le_iff]
  refine ⟨basisKappaOp_nonneg A, fun i j ↦ ?_⟩
  let e : k → ℝ := Pi.single j (1 : ℝ)
  have hmul : (basisRatio A *ᵥ e) i = basisRatio A i j := sum_mul_single (basisRatio A i) j
  have hdot : e ⬝ᵥ e = 1 := by
    change ∑ l, e l * Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) l = 1
    rw [sum_mul_single e j]; simp [e]
  have hnorm_e : vecNorm e = 1 := by rw [vecNorm_def, hdot, Real.sqrt_one]
  exact hmul ▸ (abs_apply_le_vecNorm _ i).trans
    ((vecNorm_basisRatio_mulVec_le A e).trans_eq (by rw [hnorm_e, mul_one]))

end OpNorm
end PartitionDefs

section NonDegenerateOpt
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]

/-- Non-degenerate optimal primal–dual partition for standard-form LP: `basisMatrix A` is
invertible, `xStar` satisfies `A *ᵥ xStar = b` with positive basic and zero non-basic coordinates,
and `(yStar, sStar)` satisfies `sStar + Aᵀ *ᵥ yStar = c` with zero basic and positive non-basic
slacks. -/
def IsNonDegenerateOpt (A : Matrix m (m ⊕ k) ℝ) (b : m → ℝ) (c : m ⊕ k → ℝ)
    (xStar sStar : m ⊕ k → ℝ) (yStar : m → ℝ) : Prop :=
  IsUnit (basisMatrix A) ∧ A *ᵥ xStar = b ∧ (∀ i, 0 < xStar (Sum.inl i)) ∧
    (∀ j, xStar (Sum.inr j) = 0) ∧ sStar + Aᵀ *ᵥ yStar = c ∧
    (∀ i, sStar (Sum.inl i) = 0) ∧ (∀ j, 0 < sStar (Sum.inr j))

theorem isNonDegenerateOpt_def (A : Matrix m (m ⊕ k) ℝ) (b : m → ℝ) (c : m ⊕ k → ℝ)
    (xStar sStar : m ⊕ k → ℝ) (yStar : m → ℝ) :
    IsNonDegenerateOpt A b c xStar sStar yStar =
      (IsUnit (basisMatrix A) ∧ A *ᵥ xStar = b ∧ (∀ i, 0 < xStar (Sum.inl i)) ∧
        (∀ j, xStar (Sum.inr j) = 0) ∧ sStar + Aᵀ *ᵥ yStar = c ∧
        (∀ i, sStar (Sum.inl i) = 0) ∧ (∀ j, 0 < sStar (Sum.inr j))) := rfl

variable {A : Matrix m (m ⊕ k) ℝ} {b : m → ℝ} {c xStar sStar : m ⊕ k → ℝ} {yStar : m → ℝ}

@[simp, grind =] theorem isNonDegenerateOpt_iff :
    IsNonDegenerateOpt A b c xStar sStar yStar ↔
      IsUnit (basisMatrix A) ∧ A *ᵥ xStar = b ∧ (∀ i, 0 < xStar (Sum.inl i)) ∧
        (∀ j, xStar (Sum.inr j) = 0) ∧ sStar + Aᵀ *ᵥ yStar = c ∧
        (∀ i, sStar (Sum.inl i) = 0) ∧ (∀ j, 0 < sStar (Sum.inr j)) := Iff.rfl

/-- Invertibility of `basisMatrix A` from `IsNonDegenerateOpt`. -/
theorem IsNonDegenerateOpt.isUnit_basisMatrix (h : IsNonDegenerateOpt A b c xStar sStar yStar) :
    IsUnit (basisMatrix A) := h.1
/-- Primal equality `A *ᵥ xStar = b` from `IsNonDegenerateOpt`. -/
theorem IsNonDegenerateOpt.primal_eq (h : IsNonDegenerateOpt A b c xStar sStar yStar) :
    A *ᵥ xStar = b := h.2.1
/-- Positivity of basic primal optimal coordinates. -/
theorem IsNonDegenerateOpt.xStarB_pos (h : IsNonDegenerateOpt A b c xStar sStar yStar) (i : m) :
    0 < xStar (Sum.inl i) := h.2.2.1 i
/-- Vanishing of non-basic primal optimal coordinates. -/
theorem IsNonDegenerateOpt.xStarN_eq_zero (h : IsNonDegenerateOpt A b c xStar sStar yStar)
    (j : k) : xStar (Sum.inr j) = 0 := h.2.2.2.1 j
/-- Dual equality `sStar + Aᵀ *ᵥ yStar = c` from `IsNonDegenerateOpt`. -/
theorem IsNonDegenerateOpt.dual_eq (h : IsNonDegenerateOpt A b c xStar sStar yStar) :
    sStar + Aᵀ *ᵥ yStar = c := h.2.2.2.2.1
/-- Vanishing of basic optimal dual slacks. -/
theorem IsNonDegenerateOpt.sStarB_eq_zero (h : IsNonDegenerateOpt A b c xStar sStar yStar)
    (i : m) : sStar (Sum.inl i) = 0 := h.2.2.2.2.2.1 i
/-- Positivity of non-basic optimal dual slacks. -/
theorem IsNonDegenerateOpt.sStarN_pos (h : IsNonDegenerateOpt A b c xStar sStar yStar) (j : k) :
    0 < sStar (Sum.inr j) := h.2.2.2.2.2.2 j

/-- Explicit formula `xStar ∘ Sum.inl = (basisMatrix A)⁻¹ *ᵥ b`. -/
theorem IsNonDegenerateOpt.xStarB_eq (h : IsNonDegenerateOpt A b c xStar sStar yStar) :
    xStar ∘ Sum.inl = (basisMatrix A)⁻¹ *ᵥ b := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit_basisMatrix
  have hAB : basisMatrix A *ᵥ (xStar ∘ Sum.inl) = b := by
    have hp := h.primal_eq
    rw [mulVec_partition, show xStar ∘ Sum.inr = 0 from funext h.xStarN_eq_zero,
      Matrix.mulVec_zero, add_zero] at hp; exact hp
  rw [← hAB, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Explicit formula `yStar = (basisMatrix A)ᵀ⁻¹ *ᵥ (c ∘ Sum.inl)`. -/
theorem IsNonDegenerateOpt.yStar_eq (h : IsNonDegenerateOpt A b c xStar sStar yStar) :
    yStar = (basisMatrix A)ᵀ⁻¹ *ᵥ (c ∘ Sum.inl) := by
  have hdetT := Matrix.isUnit_det_transpose _
    ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit_basisMatrix)
  have hABT : (basisMatrix A)ᵀ *ᵥ yStar = c ∘ Sum.inl := by
    ext i; have hi := congrFun h.dual_eq (Sum.inl i)
    simp only [Pi.add_apply, h.sStarB_eq_zero i, zero_add] at hi; exact hi
  rw [← hABT, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec]

/-- Explicit formula `sStar ∘ Sum.inr = c ∘ Sum.inr - (nonBasisMatrix A)ᵀ *ᵥ yStar`. -/
theorem IsNonDegenerateOpt.sStarN_eq (h : IsNonDegenerateOpt A b c xStar sStar yStar) :
    sStar ∘ Sum.inr = c ∘ Sum.inr - (nonBasisMatrix A)ᵀ *ᵥ yStar := by
  ext j; have hj := congrFun h.dual_eq (Sum.inr j)
  simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply] at hj ⊢
  change sStar (Sum.inr j) = c (Sum.inr j) - (Aᵀ *ᵥ yStar) (Sum.inr j); linarith

private lemma IsNonDegenerateOpt.dualSlack_eq (h : IsNonDegenerateOpt A b c xStar sStar yStar) :
    dualSlack A c yStar = sStar := by rw [dualSlack_def, ← h.dual_eq, add_sub_cancel_right]

private lemma IsNonDegenerateOpt.isPrimalFeasible
    (h : IsNonDegenerateOpt A b c xStar sStar yStar) : IsPrimalFeasible A b xStar :=
  ⟨h.primal_eq, fun j ↦ match j with
    | Sum.inl i => (h.xStarB_pos i).le | Sum.inr j => (h.xStarN_eq_zero j).ge⟩

private lemma IsNonDegenerateOpt.isDualFeasible
    (h : IsNonDegenerateOpt A b c xStar sStar yStar) : IsDualFeasible A c yStar := by
  rw [isDualFeasible_iff_dualSlack_nonneg, h.dualSlack_eq]
  rintro (i | j); · exact (h.sStarB_eq_zero i).ge
  · exact (h.sStarN_pos j).le

private lemma IsNonDegenerateOpt.compSlack
    (h : IsNonDegenerateOpt A b c xStar sStar yStar) (j : m ⊕ k) :
    dualSlack A c yStar j * xStar j = 0 := by
  rw [h.dualSlack_eq]
  cases j with
  | inl i => rw [h.sStarB_eq_zero i, zero_mul]
  | inr j => rw [h.xStarN_eq_zero j, mul_zero]

/-- Under `IsNonDegenerateOpt`, `xStar` is primal optimal for the standard-form LP. -/
theorem IsNonDegenerateOpt.isPrimalOptimal (h : IsNonDegenerateOpt A b c xStar sStar yStar) :
    IsPrimalOptimal A b c xStar :=
  isPrimalOptimal_of_complementary_slackness h.isPrimalFeasible h.isDualFeasible h.compSlack

/-- Under `IsNonDegenerateOpt`, `yStar` is dual optimal for the standard-form LP. -/
theorem IsNonDegenerateOpt.isDualOptimal (h : IsNonDegenerateOpt A b c xStar sStar yStar) :
    IsDualOptimal A b c yStar :=
  isDualOptimal_of_complementary_slackness h.isPrimalFeasible h.isDualFeasible h.compSlack

/-- Under `IsNonDegenerateOpt`, `xStar` is the unique primal optimal solution. -/
theorem IsNonDegenerateOpt.unique_primalOptimal
    (h : IsNonDegenerateOpt A b c xStar sStar yStar) {x : m ⊕ k → ℝ}
    (hx : IsPrimalOptimal A b c x) : x = xStar := by
  have hopt_eq : c ⬝ᵥ x = b ⬝ᵥ yStar := by
    rw [le_antisymm (hx.le_dotProduct h.isPrimalFeasible)
      (h.isPrimalOptimal.le_dotProduct hx.isPrimalFeasible)]
    exact (complementary_slackness_iff h.isPrimalFeasible h.isDualFeasible).mpr h.compSlack
  have hcs := (complementary_slackness_iff hx.isPrimalFeasible h.isDualFeasible).mp hopt_eq
  have hxN : x ∘ Sum.inr = 0 := by
    ext j; have hj := hcs (Sum.inr j); rw [h.dualSlack_eq] at hj
    exact (mul_eq_zero.mp hj).resolve_left (h.sStarN_pos j).ne'
  have hxB : x ∘ Sum.inl = xStar ∘ Sum.inl := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit_basisMatrix
    have hAB : basisMatrix A *ᵥ (x ∘ Sum.inl) = b := by
      have hp := hx.isPrimalFeasible.mulVec_eq
      rw [mulVec_partition, hxN, Matrix.mulVec_zero, add_zero] at hp; exact hp
    rw [h.xStarB_eq, ← hAB, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  ext (i | j); · exact congrFun hxB i
  · exact (congrFun hxN j).trans (h.xStarN_eq_zero j).symm

end NonDegenerateOpt

section OptimalMinima
variable {m k : Type*}

/-- Minimum basic optimal primal coordinate $x^*_{\min} = \min_{i \in m} x^*_i$. -/
noncomputable def xStarMin [Fintype m] [Nonempty m] (xStar : m ⊕ k → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : m ↦ xStar (Sum.inl i))
theorem xStarMin_def [Fintype m] [Nonempty m] (xStar : m ⊕ k → ℝ) :
    xStarMin xStar = Finset.univ.inf' Finset.univ_nonempty (fun i : m ↦ xStar (Sum.inl i)) := rfl
/-- `xStarMin xStar` bounds every basic optimal primal coordinate from below. -/
theorem xStarMin_le [Fintype m] [Nonempty m] (xStar : m ⊕ k → ℝ) (i : m) :
    xStarMin xStar ≤ xStar (Sum.inl i) := Finset.inf'_le _ (Finset.mem_univ i)
@[simp, grind =] theorem le_xStarMin_iff [Fintype m] [Nonempty m] {xStar : m ⊕ k → ℝ} {r : ℝ} :
    r ≤ xStarMin xStar ↔ ∀ i, r ≤ xStar (Sum.inl i) := by simp [xStarMin_def]
/-- Positivity of `xStarMin xStar` under `IsNonDegenerateOpt`. -/
theorem IsNonDegenerateOpt.xStarMin_pos [Fintype m] [Fintype k] [DecidableEq m] [Nonempty m]
    {A : Matrix m (m ⊕ k) ℝ} {b : m → ℝ} {c xStar sStar : m ⊕ k → ℝ} {yStar : m → ℝ}
    (h : IsNonDegenerateOpt A b c xStar sStar yStar) : 0 < xStarMin xStar :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ h.xStarB_pos i

/-- Minimum non-basic optimal dual slack coordinate $s^*_{\min} = \min_{j \in k} s^*_j$. -/
noncomputable def sStarMin [Fintype k] [Nonempty k] (sStar : m ⊕ k → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : k ↦ sStar (Sum.inr j))
theorem sStarMin_def [Fintype k] [Nonempty k] (sStar : m ⊕ k → ℝ) :
    sStarMin sStar = Finset.univ.inf' Finset.univ_nonempty (fun j : k ↦ sStar (Sum.inr j)) := rfl
/-- `sStarMin sStar` bounds every non-basic optimal dual slack coordinate from below. -/
theorem sStarMin_le [Fintype k] [Nonempty k] (sStar : m ⊕ k → ℝ) (j : k) :
    sStarMin sStar ≤ sStar (Sum.inr j) := Finset.inf'_le _ (Finset.mem_univ j)
@[simp, grind =] theorem le_sStarMin_iff [Fintype k] [Nonempty k] {sStar : m ⊕ k → ℝ} {r : ℝ} :
    r ≤ sStarMin sStar ↔ ∀ j, r ≤ sStar (Sum.inr j) := by simp [sStarMin_def]
/-- Positivity of `sStarMin sStar` under `IsNonDegenerateOpt`. -/
theorem IsNonDegenerateOpt.sStarMin_pos [Fintype m] [Fintype k] [DecidableEq m] [Nonempty k]
    {A : Matrix m (m ⊕ k) ℝ} {b : m → ℝ} {c xStar sStar : m ⊕ k → ℝ} {yStar : m → ℝ}
    (h : IsNonDegenerateOpt A b c xStar sStar yStar) : 0 < sStarMin sStar :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ h.sStarN_pos j

/-- Product $\pi_* = x^*_{\min} s^*_{\min}$ of optimal minimum basic primal and non-basic slacks. -/
noncomputable def piStar [Fintype m] [Fintype k] [Nonempty m] [Nonempty k]
    (xStar sStar : m ⊕ k → ℝ) : ℝ := xStarMin xStar * sStarMin sStar
theorem piStar_def [Fintype m] [Fintype k] [Nonempty m] [Nonempty k] (xStar sStar : m ⊕ k → ℝ) :
    piStar xStar sStar = xStarMin xStar * sStarMin sStar := rfl
/-- Positivity of `piStar xStar sStar` under `IsNonDegenerateOpt`. -/
theorem IsNonDegenerateOpt.piStar_pos [Fintype m] [Fintype k] [DecidableEq m] [Nonempty m]
    [Nonempty k] {A : Matrix m (m ⊕ k) ℝ} {b : m → ℝ} {c xStar sStar : m ⊕ k → ℝ} {yStar : m → ℝ}
    (h : IsNonDegenerateOpt A b c xStar sStar yStar) : 0 < piStar xStar sStar :=
  mul_pos h.xStarMin_pos h.sStarMin_pos

end OptimalMinima

/-! ### 2. Duality-Gap Partition and Proximity Bounds -/

section ProximityBounds
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
variable {A : Matrix m (m ⊕ k) ℝ} {b : m → ℝ} {c xStar sStar x s : m ⊕ k → ℝ} {yStar y : m → ℝ}

/-- Exact duality-gap partition across the optimal basis and non-basis: for any affine-feasible
`(x, s, y)`, `(sStar_N ⬝ᵥ x_N) + (s_B ⬝ᵥ xStar_B) = s ⬝ᵥ x = c ⬝ᵥ x - b ⬝ᵥ y`. -/
theorem duality_gap_partition (hopt : IsNonDegenerateOpt A b c xStar sStar yStar)
    (hx : A *ᵥ x = b) (hs : s + Aᵀ *ᵥ y = c) :
    (sStar ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr) + (s ∘ Sum.inl) ⬝ᵥ (xStar ∘ Sum.inl) = s ⬝ᵥ x ∧
      s ⬝ᵥ x = c ⬝ᵥ x - b ⬝ᵥ y := by
  have hgap : s ⬝ᵥ x = c ⬝ᵥ x - b ⬝ᵥ y := by
    have hAy : (Aᵀ *ᵥ y) ⬝ᵥ x = b ⬝ᵥ y := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hx, dotProduct_comm]
    rw [eq_sub_of_add_eq hs, sub_dotProduct, hAy]
  have horth : (s - sStar) ⬝ᵥ (x - xStar) = 0 := by
    have hss : s - sStar = -(Aᵀ *ᵥ (y - yStar)) := by
      rw [Matrix.mulVec_sub]; ext j
      have h1 := congrFun hs j; have h2 := congrFun hopt.dual_eq j
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at h1 h2 ⊢; linarith
    have hxx : A *ᵥ (x - xStar) = 0 := by rw [Matrix.mulVec_sub, hx, hopt.primal_eq, sub_self]
    rw [hss, neg_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hxx,
      dotProduct_zero, neg_zero]
  have hss_xx : sStar ⬝ᵥ xStar = 0 := by
    rw [dotProduct, Fintype.sum_sum_type,
      Finset.sum_eq_zero fun i _ ↦ by rw [hopt.sStarB_eq_zero i, zero_mul],
      Finset.sum_eq_zero fun j _ ↦ by rw [hopt.xStarN_eq_zero j, mul_zero], add_zero]
  have hsx_part : sStar ⬝ᵥ x = (sStar ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr) := by
    rw [dotProduct, Fintype.sum_sum_type,
      Finset.sum_eq_zero fun i _ ↦ by rw [hopt.sStarB_eq_zero i, zero_mul], zero_add]; rfl
  have hxs_part : s ⬝ᵥ xStar = (s ∘ Sum.inl) ⬝ᵥ (xStar ∘ Sum.inl) := by
    rw [dotProduct, Fintype.sum_sum_type]
    rw [show ∑ j : k, s (Sum.inr j) * xStar (Sum.inr j) = 0 from
      Finset.sum_eq_zero fun j _ ↦ by rw [hopt.xStarN_eq_zero j, mul_zero], add_zero]; rfl
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hss_xx, hsx_part, hxs_part] at horth
  exact ⟨by linarith, hgap⟩

private lemma xB_sub_eq (hopt : IsNonDegenerateOpt A b c xStar sStar yStar) (hx : A *ᵥ x = b) :
    x ∘ Sum.inl - xStar ∘ Sum.inl = -(basisRatio A *ᵥ (x ∘ Sum.inr)) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hopt.isUnit_basisMatrix
  have heq : basisMatrix A *ᵥ (x ∘ Sum.inl - xStar ∘ Sum.inl) =
      -(nonBasisMatrix A *ᵥ (x ∘ Sum.inr)) := by
    have h1 : basisMatrix A *ᵥ (x ∘ Sum.inl) + nonBasisMatrix A *ᵥ (x ∘ Sum.inr) =
        basisMatrix A *ᵥ (xStar ∘ Sum.inl) := by
      have hp := hopt.primal_eq
      rw [mulVec_partition, show xStar ∘ Sum.inr = 0 from funext hopt.xStarN_eq_zero,
        Matrix.mulVec_zero, add_zero] at hp; rw [← mulVec_partition, hx, hp]
    rw [Matrix.mulVec_sub]; ext i; have hi := congrFun h1 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢; linarith
  rw [← Matrix.one_mulVec (x ∘ Sum.inl - xStar ∘ Sum.inl), ← Matrix.nonsing_inv_mul _ hdet,
    ← Matrix.mulVec_mulVec, heq, Matrix.mulVec_neg, Matrix.mulVec_mulVec, basisRatio_def]

private lemma sN_sub_eq (hopt : IsNonDegenerateOpt A b c xStar sStar yStar)
    (hs : s + Aᵀ *ᵥ y = c) :
    s ∘ Sum.inr - sStar ∘ Sum.inr = (basisRatio A)ᵀ *ᵥ (s ∘ Sum.inl) := by
  have hdetT := Matrix.isUnit_det_transpose _
    ((Matrix.isUnit_iff_isUnit_det _).mp hopt.isUnit_basisMatrix)
  have hsB : s ∘ Sum.inl = (basisMatrix A)ᵀ *ᵥ (yStar - y) := by
    rw [Matrix.mulVec_sub]; ext i
    have h1 := congrFun hs (Sum.inl i); have h2 := congrFun hopt.dual_eq (Sum.inl i)
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply,
      hopt.sStarB_eq_zero i, zero_add] at h1 h2 ⊢
    change s (Sum.inl i) = (Aᵀ *ᵥ yStar) (Sum.inl i) - (Aᵀ *ᵥ y) (Sum.inl i); linarith
  have hy_sub : yStar - y = (basisMatrix A)ᵀ⁻¹ *ᵥ (s ∘ Sum.inl) := by
    rw [hsB, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec]
  have hsN : s ∘ Sum.inr - sStar ∘ Sum.inr = (nonBasisMatrix A)ᵀ *ᵥ (yStar - y) := by
    rw [Matrix.mulVec_sub]; ext j
    have h1 := congrFun hs (Sum.inr j); have h2 := congrFun hopt.dual_eq (Sum.inr j)
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply] at h1 h2 ⊢
    change s (Sum.inr j) - sStar (Sum.inr j) =
      (Aᵀ *ᵥ yStar) (Sum.inr j) - (Aᵀ *ᵥ y) (Sum.inr j); linarith
  rw [hsN, hy_sub, Matrix.mulVec_mulVec, basisRatio_def, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv]

/-- Entrywise deviation bound for basic primal variables using `basisKappaInf`. -/
theorem abs_xB_sub_le (hopt : IsNonDegenerateOpt A b c xStar sStar yStar) (hx : A *ᵥ x = b)
    (i : m) : |x (Sum.inl i) - xStar (Sum.inl i)| ≤ basisKappaInf A * ∑ j, |x (Sum.inr j)| := by
  have hi := congrFun (xB_sub_eq hopt hx) i
  simp only [Pi.sub_apply, Pi.neg_apply, Function.comp_apply] at hi
  rw [hi, abs_neg, basisKappaInf_def]
  exact abs_mulVec_le_matInfNorm_mul_l1 (basisRatio A) (x ∘ Sum.inr) i

/-- Entrywise deviation bound for basic primal variables using `basisKappaOp`. -/
theorem abs_xB_sub_le_op [DecidableEq k] (hopt : IsNonDegenerateOpt A b c xStar sStar yStar)
    (hx : A *ᵥ x = b) (i : m) :
    |x (Sum.inl i) - xStar (Sum.inl i)| ≤ basisKappaOp A * ∑ j, |x (Sum.inr j)| :=
  (abs_xB_sub_le hopt hx i).trans <| mul_le_mul_of_nonneg_right (basisKappaInf_le_basisKappaOp A)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Entrywise deviation bound for non-basic dual slacks using `basisKappaInf`. -/
theorem abs_sN_sub_le (hopt : IsNonDegenerateOpt A b c xStar sStar yStar)
    (hs : s + Aᵀ *ᵥ y = c) (j : k) :
    |s (Sum.inr j) - sStar (Sum.inr j)| ≤ basisKappaInf A * ∑ i, |s (Sum.inl i)| := by
  have hj := congrFun (sN_sub_eq hopt hs) j
  simp only [Pi.sub_apply, Function.comp_apply] at hj
  rw [hj, basisKappaInf_def, ← matInfNorm_transpose]
  exact abs_mulVec_le_matInfNorm_mul_l1 (basisRatio A)ᵀ (s ∘ Sum.inl) j

/-- Entrywise deviation bound for non-basic dual slacks using `basisKappaOp`. -/
theorem abs_sN_sub_le_op [DecidableEq k] (hopt : IsNonDegenerateOpt A b c xStar sStar yStar)
    (hs : s + Aᵀ *ᵥ y = c) (j : k) :
    |s (Sum.inr j) - sStar (Sum.inr j)| ≤ basisKappaOp A * ∑ i, |s (Sum.inl i)| :=
  (abs_sN_sub_le hopt hs j).trans <| mul_le_mul_of_nonneg_right (basisKappaInf_le_basisKappaOp A)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma coord_ge_of_dev {u uStar uM vM κ l1 gap : ℝ}
    (hvM : 0 < vM) (hκ : 0 ≤ κ) (huM : uM ≤ uStar) (hdev : |u - uStar| ≤ κ * l1)
    (hl1 : vM * l1 ≤ gap) : (uM * vM - κ * gap) / vM ≤ u := by
  have hl1' : l1 ≤ gap / vM := (le_div_iff₀ hvM).mpr (by linarith)
  have h1 := neg_abs_le (u - uStar); have h2 := mul_le_mul_of_nonneg_left hl1' hκ
  have heq : (uM * vM - κ * gap) / vM = uM - κ * (gap / vM) := by field_simp [hvM.ne']
  linarith

section GapLowerBounds
variable [Nonempty m] [Nonempty k] (hopt : IsNonDegenerateOpt A b c xStar sStar yStar)
variable (hx : A *ᵥ x = b) (hxnn : ∀ j, 0 ≤ x j) (hs : s + Aᵀ *ᵥ y = c) (hsnn : ∀ j, 0 ≤ s j)
include hopt hx hxnn hs hsnn

/-- Weighted $\ell_1$ bound on non-basic primal and basic dual coordinates by `s ⬝ᵥ x`. -/
theorem weighted_l1_le_gap :
    sStarMin sStar * (∑ j, |x (Sum.inr j)|) + xStarMin xStar * (∑ i, |s (Sum.inl i)|) ≤
      s ⬝ᵥ x := by
  rw [← (duality_gap_partition hopt hx hs).1]
  refine add_le_add ?_ ?_
  · rw [Finset.mul_sum, dotProduct]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_of_nonneg (hxnn (Sum.inr j))]
    exact mul_le_mul_of_nonneg_right (sStarMin_le sStar j) (hxnn (Sum.inr j))
  · rw [Finset.mul_sum, dotProduct]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_of_nonneg (hsnn (Sum.inl i)), mul_comm (xStarMin xStar)]
    exact mul_le_mul_of_nonneg_left (xStarMin_le xStar i) (hsnn (Sum.inl i))

/-- Lower bound on each basic primal coordinate using `basisKappaInf`. -/
theorem xB_ge_of_gap (i : m) :
    (piStar xStar sStar - basisKappaInf A * (s ⬝ᵥ x)) / sStarMin sStar ≤ x (Sum.inl i) := by
  have hw := weighted_l1_le_gap hopt hx hxnn hs hsnn
  have h2 : 0 ≤ xStarMin xStar * ∑ i', |s (Sum.inl i')| :=
    mul_nonneg hopt.xStarMin_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  exact coord_ge_of_dev hopt.sStarMin_pos (basisKappaInf_nonneg A) (xStarMin_le xStar i)
    (abs_xB_sub_le hopt hx i) (by linarith)

/-- Lower bound on each basic primal coordinate using `basisKappaOp`. -/
theorem xB_ge_of_gap_op [DecidableEq k] (i : m) :
    (piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x)) / sStarMin sStar ≤ x (Sum.inl i) :=
  (div_le_div_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (basisKappaInf_le_basisKappaOp A)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hsnn j) (hxnn j))) _)
    hopt.sStarMin_pos.le).trans (xB_ge_of_gap hopt hx hxnn hs hsnn i)

/-- Lower bound on each non-basic dual slack coordinate using `basisKappaInf`. -/
theorem sN_ge_of_gap (j : k) :
    (piStar xStar sStar - basisKappaInf A * (s ⬝ᵥ x)) / xStarMin xStar ≤ s (Sum.inr j) := by
  have hw := weighted_l1_le_gap hopt hx hxnn hs hsnn
  have h1 : 0 ≤ sStarMin sStar * ∑ j', |x (Sum.inr j')| :=
    mul_nonneg hopt.sStarMin_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rw [piStar_def, mul_comm (xStarMin xStar)]
  exact coord_ge_of_dev hopt.xStarMin_pos (basisKappaInf_nonneg A) (sStarMin_le sStar j)
    (abs_sN_sub_le hopt hs j) (by linarith)

/-- Lower bound on each non-basic dual slack coordinate using `basisKappaOp`. -/
theorem sN_ge_of_gap_op [DecidableEq k] (j : k) :
    (piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x)) / xStarMin xStar ≤ s (Sum.inr j) :=
  (div_le_div_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (basisKappaInf_le_basisKappaOp A)
      (Finset.sum_nonneg fun j' _ ↦ mul_nonneg (hsnn j') (hxnn j'))) _)
    hopt.xStarMin_pos.le).trans (sN_ge_of_gap hopt hx hxnn hs hsnn j)

end GapLowerBounds
end ProximityBounds

/-! ### 3. Local UTD Quantities, Spectral Bounds, and Neighborhood Estimates -/

section LocalUTDQuantities
variable {m k : Type*}

/-- Scaled basic right-hand-side norm $\delta_x = \|X_B^{-1} d_B\|_2$. -/
noncomputable def deltaX [Fintype m] (x d : m ⊕ k → ℝ) : ℝ :=
  vecNorm (fun i : m ↦ d (Sum.inl i) / x (Sum.inl i))
theorem deltaX_def [Fintype m] (x d : m ⊕ k → ℝ) :
    deltaX x d = vecNorm (fun i : m ↦ d (Sum.inl i) / x (Sum.inl i)) := rfl
/-- `deltaX x d` is nonnegative. -/
theorem deltaX_nonneg [Fintype m] (x d : m ⊕ k → ℝ) : 0 ≤ deltaX x d := vecNorm_nonneg _
@[simp, grind =] theorem deltaX_zero [Fintype m] (x : m ⊕ k → ℝ) : deltaX x 0 = 0 := by
  rw [deltaX_def, vecNorm_eq_zero_iff]; ext i; simp

/-- Scaled non-basic right-hand-side norm $\delta_s = \|S_N^{-1} d_N\|_2$. -/
noncomputable def deltaS [Fintype k] (s d : m ⊕ k → ℝ) : ℝ :=
  vecNorm (fun j : k ↦ d (Sum.inr j) / s (Sum.inr j))
theorem deltaS_def [Fintype k] (s d : m ⊕ k → ℝ) :
    deltaS s d = vecNorm (fun j : k ↦ d (Sum.inr j) / s (Sum.inr j)) := rfl
/-- `deltaS s d` is nonnegative. -/
theorem deltaS_nonneg [Fintype k] (s d : m ⊕ k → ℝ) : 0 ≤ deltaS s d := vecNorm_nonneg _
@[simp, grind =] theorem deltaS_zero [Fintype k] (s : m ⊕ k → ℝ) : deltaS s 0 = 0 := by
  rw [deltaS_def, vecNorm_eq_zero_iff]; ext j; simp

/-- Basic complementarity ratio $\rho_x = \max_{i \in m} s_i / x_i$ (floored at `0`). -/
noncomputable def rhoX [Fintype m] (x s : m ⊕ k → ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun i : m ↦ s (Sum.inl i) / x (Sum.inl i))
theorem rhoX_def [Fintype m] (x s : m ⊕ k → ℝ) :
    rhoX x s = Finset.univ.fold max 0 (fun i : m ↦ s (Sum.inl i) / x (Sum.inl i)) := rfl
@[simp, grind =] theorem rhoX_le_iff [Fintype m] {x s : m ⊕ k → ℝ} {r : ℝ} :
    rhoX x s ≤ r ↔ 0 ≤ r ∧ ∀ i, s (Sum.inl i) / x (Sum.inl i) ≤ r := by
  rw [rhoX_def, Finset.fold_max_le]; simp
/-- `rhoX x s` is nonnegative. -/
theorem rhoX_nonneg [Fintype m] (x s : m ⊕ k → ℝ) : 0 ≤ rhoX x s := (rhoX_le_iff.mp le_rfl).1
/-- Every basic ratio `s (Sum.inl i) / x (Sum.inl i)` is bounded above by `rhoX x s`. -/
theorem div_le_rhoX [Fintype m] (x s : m ⊕ k → ℝ) (i : m) :
    s (Sum.inl i) / x (Sum.inl i) ≤ rhoX x s := (rhoX_le_iff.mp le_rfl).2 i

/-- Non-basic complementarity ratio $\rho_s = \max_{j \in k} x_j / s_j$ (floored at `0`). -/
noncomputable def rhoS [Fintype k] (x s : m ⊕ k → ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun j : k ↦ x (Sum.inr j) / s (Sum.inr j))
theorem rhoS_def [Fintype k] (x s : m ⊕ k → ℝ) :
    rhoS x s = Finset.univ.fold max 0 (fun j : k ↦ x (Sum.inr j) / s (Sum.inr j)) := rfl
@[simp, grind =] theorem rhoS_le_iff [Fintype k] {x s : m ⊕ k → ℝ} {r : ℝ} :
    rhoS x s ≤ r ↔ 0 ≤ r ∧ ∀ j, x (Sum.inr j) / s (Sum.inr j) ≤ r := by
  rw [rhoS_def, Finset.fold_max_le]; simp
/-- `rhoS x s` is nonnegative. -/
theorem rhoS_nonneg [Fintype k] (x s : m ⊕ k → ℝ) : 0 ≤ rhoS x s := (rhoS_le_iff.mp le_rfl).1
/-- Every non-basic ratio `x (Sum.inr j) / s (Sum.inr j)` is bounded above by `rhoS x s`. -/
theorem div_le_rhoS [Fintype k] (x s : m ⊕ k → ℝ) (j : k) :
    x (Sum.inr j) / s (Sum.inr j) ≤ rhoS x s := (rhoS_le_iff.mp le_rfl).2 j

end LocalUTDQuantities

section UTDBounds
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

private lemma utd_step_bound {ι : Type*} [Fintype ι] {u v d du dv : ι → ℝ} {ρ κ nOther : ℝ}
    (hρ : 0 ≤ ρ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 ≤ v i) (hdiv : ∀ i, v i / u i ≤ ρ)
    (heq : ∀ i, v i * dv i + u i * du i = d i) (hndv : vecNorm dv ≤ κ * nOther) :
    vecNorm du ≤ vecNorm (fun i ↦ d i / u i) + κ * ρ * nOther := by
  have hrepr : du = (fun i ↦ d i / u i) - (fun i ↦ (v i / u i) * dv i) := by
    ext i; have hi := heq i; have hui := (hu i).ne'
    simp only [Pi.sub_apply]; field_simp [hui]; linarith
  have h1 := (hrepr ▸ vecNorm_sub_le _ _).trans (add_le_add_right
    (vecNorm_diag_mul_le hρ (fun i ↦ div_nonneg (hv i) (hu i).le) hdiv) _)
  have h2 := mul_le_mul_of_nonneg_left hndv hρ; linarith

private lemma utd_local_bounds_aux {A : Matrix m (m ⊕ k) ℝ} {x s d dx ds : m ⊕ k → ℝ}
    {dy : m → ℝ} (hAB : IsUnit (basisMatrix A))
    (hxB : ∀ i, 0 < x (Sum.inl i)) (hxN : ∀ j, 0 ≤ x (Sum.inr j))
    (hsB : ∀ i, 0 ≤ s (Sum.inl i)) (hsN : ∀ j, 0 < s (Sum.inr j))
    (hcomp : ∀ j, s j * dx j + x j * ds j = d j)
    (hprimal : A *ᵥ dx = 0) (hdual : ds + Aᵀ *ᵥ dy = 0)
    (hcond : basisKappaOp A ^ 2 * rhoX x s * rhoS x s < 1) :
    vecNorm (dx ∘ Sum.inl) ≤ (basisKappaOp A / (1 - basisKappaOp A ^ 2 * rhoX x s * rhoS x s)) *
        (deltaS s d + basisKappaOp A * rhoS x s * deltaX x d) ∧
      vecNorm (dx ∘ Sum.inr) ≤ (1 / (1 - basisKappaOp A ^ 2 * rhoX x s * rhoS x s)) *
        (deltaS s d + basisKappaOp A * rhoS x s * deltaX x d) ∧
      vecNorm (ds ∘ Sum.inl) ≤ (1 / (1 - basisKappaOp A ^ 2 * rhoX x s * rhoS x s)) *
        (deltaX x d + basisKappaOp A * rhoX x s * deltaS s d) ∧
      vecNorm (ds ∘ Sum.inr) ≤ (basisKappaOp A / (1 - basisKappaOp A ^ 2 * rhoX x s * rhoS x s)) *
        (deltaX x d + basisKappaOp A * rhoX x s * deltaS s d) := by
  set κ := basisKappaOp A; have hκ := basisKappaOp_nonneg A
  have hρx := rhoX_nonneg x s; have hρs := rhoS_nonneg x s; have hden := sub_pos.mpr hcond
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hAB
  have hdetT := Matrix.isUnit_det_transpose _ hdet
  have hdxB_eq : dx ∘ Sum.inl = -(basisRatio A *ᵥ (dx ∘ Sum.inr)) := by
    have h1 : basisMatrix A *ᵥ (dx ∘ Sum.inl) = -(nonBasisMatrix A *ᵥ (dx ∘ Sum.inr)) := by
      rw [mulVec_partition] at hprimal; exact eq_neg_of_add_eq_zero_left hprimal
    rw [← Matrix.one_mulVec (dx ∘ Sum.inl), ← Matrix.nonsing_inv_mul _ hdet,
      ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_neg, Matrix.mulVec_mulVec, basisRatio_def]
  have hdsN_eq : ds ∘ Sum.inr = (basisRatio A)ᵀ *ᵥ (ds ∘ Sum.inl) := by
    have hdy_eq : (basisMatrix A)ᵀ *ᵥ dy = -(ds ∘ Sum.inl) := by
      ext i; have hi := congrFun hdual (Sum.inl i)
      simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply, Function.comp_apply] at hi ⊢
      change (Aᵀ *ᵥ dy) (Sum.inl i) = -ds (Sum.inl i); linarith
    have hdy : dy = -((basisMatrix A)ᵀ⁻¹ *ᵥ (ds ∘ Sum.inl)) := by
      rw [← Matrix.one_mulVec dy, ← Matrix.nonsing_inv_mul _ hdetT, ← Matrix.mulVec_mulVec,
        hdy_eq, Matrix.mulVec_neg]
    have hdsN : ds ∘ Sum.inr = -((nonBasisMatrix A)ᵀ *ᵥ dy) := by
      ext j; have hj := congrFun hdual (Sum.inr j)
      simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply, Function.comp_apply] at hj ⊢
      change ds (Sum.inr j) = -(Aᵀ *ᵥ dy) (Sum.inr j); linarith
    rw [hdsN, hdy, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, basisRatio_def,
      Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  have hdxB_le : vecNorm (dx ∘ Sum.inl) ≤ κ * vecNorm (dx ∘ Sum.inr) := by
    rw [hdxB_eq, vecNorm_neg]; exact vecNorm_basisRatio_mulVec_le A (dx ∘ Sum.inr)
  have hdsN_le : vecNorm (ds ∘ Sum.inr) ≤ κ * vecNorm (ds ∘ Sum.inl) := by
    rw [hdsN_eq]; exact vecNorm_basisRatio_transpose_mulVec_le A (ds ∘ Sum.inl)
  have hdsB_step := utd_step_bound (d := d ∘ Sum.inl) (du := ds ∘ Sum.inl)
    hρx hxB hsB (div_le_rhoX x s) (fun i ↦ hcomp (Sum.inl i)) hdxB_le
  have hdxN_step := utd_step_bound (d := d ∘ Sum.inr) (du := dx ∘ Sum.inr)
    hρs hsN hxN (div_le_rhoS x s) (fun j ↦ by
      change x (Sum.inr j) * ds (Sum.inr j) + s (Sum.inr j) * dx (Sum.inr j) = d (Sum.inr j)
      linarith [hcomp (Sum.inr j)]) hdsN_le
  change vecNorm (ds ∘ Sum.inl) ≤ deltaX x d + κ * rhoX x s * vecNorm (dx ∘ Sum.inr) at hdsB_step
  change vecNorm (dx ∘ Sum.inr) ≤ deltaS s d + κ * rhoS x s * vecNorm (ds ∘ Sum.inl) at hdxN_step
  have hdsB_bound : vecNorm (ds ∘ Sum.inl) ≤
      (1 / (1 - κ ^ 2 * rhoX x s * rhoS x s)) * (deltaX x d + κ * rhoX x s * deltaS s d) := by
    have hsub := mul_le_mul_of_nonneg_left hdxN_step (mul_nonneg hκ hρx)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hden, mul_comm]; nlinarith
  have hdxN_bound : vecNorm (dx ∘ Sum.inr) ≤
      (1 / (1 - κ ^ 2 * rhoX x s * rhoS x s)) * (deltaS s d + κ * rhoS x s * deltaX x d) := by
    have hsub := mul_le_mul_of_nonneg_left hdsB_step (mul_nonneg hκ hρs)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hden, mul_comm]; nlinarith
  exact ⟨(hdxB_le.trans (mul_le_mul_of_nonneg_left hdxN_bound hκ)).trans_eq (by ring),
    hdxN_bound, hdsB_bound,
    (hdsN_le.trans (mul_le_mul_of_nonneg_left hdsB_bound hκ)).trans_eq (by ring)⟩

variable {A : Matrix m (m ⊕ k) ℝ} {x s d dx ds : m ⊕ k → ℝ} {dy : m → ℝ}
variable (hAB : IsUnit (basisMatrix A)) (hxpos : ∀ j, 0 < x j) (hspos : ∀ j, 0 < s j)
variable (hcomp : ∀ j, s j * dx j + x j * ds j = d j)
variable (hprimal : A *ᵥ dx = 0) (hdual : ds + Aᵀ *ᵥ dy = 0)
include hAB hxpos hspos hcomp hprimal hdual

/-- Euclidean norm bounds on the basic and non-basic components of a UTD `(dx, ds, dy)` using
`basisKappaOp A` under `basisKappaOp A ^ 2 * rhoX x s * rhoS x s < 1`. -/
theorem utd_local_bounds (hcond : basisKappaOp A ^ 2 * rhoX x s * rhoS x s < 1) :
    vecNorm (dx ∘ Sum.inl) ≤ (basisKappaOp A / (1 - basisKappaOp A ^ 2 * rhoX x s * rhoS x s)) *
        (deltaS s d + basisKappaOp A * rhoS x s * deltaX x d) ∧
      vecNorm (dx ∘ Sum.inr) ≤ (1 / (1 - basisKappaOp A ^ 2 * rhoX x s * rhoS x s)) *
        (deltaS s d + basisKappaOp A * rhoS x s * deltaX x d) ∧
      vecNorm (ds ∘ Sum.inl) ≤ (1 / (1 - basisKappaOp A ^ 2 * rhoX x s * rhoS x s)) *
        (deltaX x d + basisKappaOp A * rhoX x s * deltaS s d) ∧
      vecNorm (ds ∘ Sum.inr) ≤ (basisKappaOp A / (1 - basisKappaOp A ^ 2 * rhoX x s * rhoS x s)) *
        (deltaX x d + basisKappaOp A * rhoX x s * deltaS s d) :=
  utd_local_bounds_aux hAB (fun i ↦ hxpos (Sum.inl i)) (fun j ↦ (hxpos (Sum.inr j)).le)
    (fun i ↦ (hspos (Sum.inl i)).le) (fun j ↦ hspos (Sum.inr j)) hcomp hprimal hdual hcond

/-- Equivalent formulation of `utd_local_bounds` under `0 < basisKappaOp A` and
`rhoX x s * rhoS x s < (basisKappaOp A)⁻¹ ^ 2`. -/
theorem utd_local_bounds_of_lt_inv_sq (hκ : 0 < basisKappaOp A)
    (hcond : rhoX x s * rhoS x s < (basisKappaOp A)⁻¹ ^ 2) :
    vecNorm (dx ∘ Sum.inl) ≤ (basisKappaOp A / (1 - basisKappaOp A ^ 2 * rhoX x s * rhoS x s)) *
        (deltaS s d + basisKappaOp A * rhoS x s * deltaX x d) ∧
      vecNorm (dx ∘ Sum.inr) ≤ (1 / (1 - basisKappaOp A ^ 2 * rhoX x s * rhoS x s)) *
        (deltaS s d + basisKappaOp A * rhoS x s * deltaX x d) ∧
      vecNorm (ds ∘ Sum.inl) ≤ (1 / (1 - basisKappaOp A ^ 2 * rhoX x s * rhoS x s)) *
        (deltaX x d + basisKappaOp A * rhoX x s * deltaS s d) ∧
      vecNorm (ds ∘ Sum.inr) ≤ (basisKappaOp A / (1 - basisKappaOp A ^ 2 * rhoX x s * rhoS x s)) *
        (deltaX x d + basisKappaOp A * rhoX x s * deltaS s d) := by
  have hmul := mul_lt_mul_of_pos_left hcond (sq_pos_of_pos hκ)
  have hinv : basisKappaOp A ^ 2 * (basisKappaOp A)⁻¹ ^ 2 = 1 := by field_simp [hκ.ne']
  exact utd_local_bounds hAB hxpos hspos hcomp hprimal hdual (by linarith)

end UTDBounds

private lemma coord_ratio_le {a b uM vM denom eps : ℝ}
    (huM : 0 < uM) (hvM : 0 < vM) (hden : 0 < denom) (heps : 0 ≤ eps)
    (ha : a ≤ eps / uM) (hb : denom / vM ≤ b) : a / b ≤ vM * eps / (uM * denom) :=
  (div_le_div₀ (div_nonneg heps huM.le) ha (div_pos hden hvM) hb).trans_eq <| by
    field_simp [huM.ne', hvM.ne', hden.ne']

private lemma comb_bound {κ ε uM vM denom ρ δ₁ δ₂ n₁ n₂ : ℝ}
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (huM : 0 < uM) (hvM : 0 < vM) (hden : 0 < denom)
    (hδ₂_nn : 0 ≤ δ₂) (hn₂ : 0 ≤ n₂) (hratio : κ * ε / denom ≤ 1 / 3)
    (hρ : ρ ≤ uM * ε / (vM * denom)) (hδ₁ : δ₁ ≤ uM * n₁ / denom) (hδ₂ : δ₂ ≤ vM * n₂ / denom) :
    δ₁ + κ * ρ * δ₂ ≤ (uM / denom) * (n₁ + (1 / 3 : ℝ) * n₂) := by
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hρ hκ) hδ₂ hδ₂_nn (by positivity)
  have h2eq : κ * (uM * ε / (vM * denom)) * (vM * n₂ / denom) =
      (uM / denom) * ((κ * ε / denom) * n₂) := by field_simp [hvM.ne', hden.ne']
  have h2' := (h2eq ▸ h2).trans <| mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hratio hn₂) (div_nonneg huM.le hden.le)
  linarith [show uM * n₁ / denom = (uM / denom) * n₁ by ring]

private lemma prod_bound_from_core {κ xM sM denom a b : ℝ}
    (hκ : 0 ≤ κ) (hxM : 0 < xM) (hsM : 0 < sM) (hden : (3 / 4 : ℝ) * (xM * sM) ≤ denom) :
    ((9 / 8 : ℝ) * κ * (xM / denom) * (b + (1 / 3 : ℝ) * a)) *
        ((9 / 8 : ℝ) * (sM / denom) * (a + (1 / 3 : ℝ) * b)) ≤
      (2 * κ / (xM * sM)) * (a ^ 2 + b ^ 2) := by
  have hπ := mul_pos hxM hsM; have hden_pos : 0 < denom := by linarith
  have hab : (b + (1 / 3 : ℝ) * a) * (a + (1 / 3 : ℝ) * b) ≤ (8 / 9 : ℝ) * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b)]
  have hinv_sq : (xM * sM) / denom ^ 2 ≤ (16 / 9 : ℝ) / (xM * sM) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hden_pos) hπ]; nlinarith
  have h1 := mul_le_mul_of_nonneg_left hab
    (by positivity : 0 ≤ (81 / 64 : ℝ) * κ * ((xM * sM) / denom ^ 2))
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hinv_sq (by positivity : 0 ≤ (9 / 8 : ℝ) * κ))
    (add_nonneg (sq_nonneg a) (sq_nonneg b))
  linarith [show ((9 / 8 : ℝ) * κ * (xM / denom) * (b + (1 / 3 : ℝ) * a)) *
      ((9 / 8 : ℝ) * (sM / denom) * (a + (1 / 3 : ℝ) * b)) =
      (81 / 64 : ℝ) * κ * ((xM * sM) / denom ^ 2) *
        ((b + (1 / 3 : ℝ) * a) * (a + (1 / 3 : ℝ) * b)) by ring,
    show (81 / 64 : ℝ) * κ * ((xM * sM) / denom ^ 2) * ((8 / 9 : ℝ) * (a ^ 2 + b ^ 2)) =
      (9 / 8 : ℝ) * κ * ((xM * sM) / denom ^ 2) * (a ^ 2 + b ^ 2) by ring,
    show (9 / 8 : ℝ) * κ * ((16 / 9 : ℝ) / (xM * sM)) * (a ^ 2 + b ^ 2) =
      (2 * κ / (xM * sM)) * (a ^ 2 + b ^ 2) by ring]

private lemma full_norm_from_core {κ xM sM denom a b u1 u2 : ℝ}
    (hxM : 0 < xM) (hsM : 0 < sM) (hden : (3 / 4 : ℝ) * (xM * sM) ≤ denom)
    (hu1_nn : 0 ≤ u1) (hu2_nn : 0 ≤ u2)
    (hu1 : u1 ≤ (9 / 8 : ℝ) * κ * (xM / denom) * (a + (1 / 3 : ℝ) * b))
    (hu2 : u2 ≤ (9 / 8 : ℝ) * (xM / denom) * (a + (1 / 3 : ℝ) * b)) :
    u1 ^ 2 + u2 ^ 2 ≤ (5 / 2 : ℝ) * (1 + κ ^ 2) * ((a ^ 2 + b ^ 2) / sM ^ 2) := by
  have hπ := mul_pos hxM hsM; have hden_pos : 0 < denom := by linarith
  have hfrac : xM / denom ≤ 4 / (3 * sM) := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]; nlinarith
  have hab : (a + (1 / 3 : ℝ) * b) ^ 2 ≤ (10 / 9 : ℝ) * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a / 3 - b)]
  have h0 : 0 ≤ xM / denom := div_nonneg hxM.le hden_pos.le
  have hfrac_sq : (xM / denom) ^ 2 ≤ (4 / (3 * sM)) ^ 2 := by nlinarith
  have hprod : (xM / denom) ^ 2 * (a + (1 / 3 : ℝ) * b) ^ 2 ≤
      (16 / (9 * sM ^ 2)) * ((10 / 9 : ℝ) * (a ^ 2 + b ^ 2)) :=
    (mul_le_mul hfrac_sq hab (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hsq1 : u1 ^ 2 ≤ ((9 / 8 : ℝ) * κ * (xM / denom) * (a + (1 / 3 : ℝ) * b)) ^ 2 := by nlinarith
  have hsq2 : u2 ^ 2 ≤ ((9 / 8 : ℝ) * (xM / denom) * (a + (1 / 3 : ℝ) * b)) ^ 2 := by nlinarith
  have hstep2 := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (81 / 64 : ℝ) * (1 + κ ^ 2))
  have hcoeff :
      (81 / 64 : ℝ) * (1 + κ ^ 2) * ((16 / (9 * sM ^ 2)) * ((10 / 9 : ℝ) * (a ^ 2 + b ^ 2))) =
      (5 / 2 : ℝ) * (1 + κ ^ 2) * ((a ^ 2 + b ^ 2) / sM ^ 2) := by field_simp [hsM.ne']; ring
  linarith [show ((9 / 8 : ℝ) * κ * (xM / denom) * (a + (1 / 3 : ℝ) * b)) ^ 2 +
      ((9 / 8 : ℝ) * (xM / denom) * (a + (1 / 3 : ℝ) * b)) ^ 2 =
      (81 / 64 : ℝ) * (1 + κ ^ 2) * ((xM / denom) ^ 2 * (a + (1 / 3 : ℝ) * b) ^ 2) by ring]

section NeighborhoodBounds
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
variable [Nonempty m] [Nonempty k]
variable {A : Matrix m (m ⊕ k) ℝ} {b : m → ℝ} {c xStar sStar x s d : m ⊕ k → ℝ} {yStar y : m → ℝ}
variable (hopt : IsNonDegenerateOpt A b c xStar sStar yStar)
variable (hx : A *ᵥ x = b) (hxnn : ∀ j, 0 ≤ x j) (hs : s + Aᵀ *ᵥ y = c) (hsnn : ∀ j, 0 ≤ s j)
include hopt hx hxnn hs hsnn

/-- Upper bound on `rhoX x s` under `basisKappaOp A * (s ⬝ᵥ x) < piStar xStar sStar`. -/
theorem rhoX_le_of_gap (hgap : basisKappaOp A * (s ⬝ᵥ x) < piStar xStar sStar) :
    rhoX x s ≤ sStarMin sStar * (s ⬝ᵥ x) /
      (xStarMin xStar * (piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x))) := by
  have hxmin := hopt.xStarMin_pos; have hsmin := hopt.sStarMin_pos; have hden := sub_pos.mpr hgap
  have hε : 0 ≤ s ⬝ᵥ x := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hsnn j) (hxnn j)
  rw [rhoX_le_iff]
  refine ⟨by positivity, fun i ↦ coord_ratio_le hxmin hsmin hden hε ?_
    (xB_ge_of_gap_op hopt hx hxnn hs hsnn i)⟩
  have hw := weighted_l1_le_gap hopt hx hxnn hs hsnn
  have h1 : 0 ≤ sStarMin sStar * ∑ j, |x (Sum.inr j)| :=
    mul_nonneg hsmin.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have h2 : s (Sum.inl i) ≤ ∑ i', |s (Sum.inl i')| := by
    simpa only [abs_of_nonneg (hsnn (Sum.inl i))] using
      Finset.single_le_sum (fun i' _ ↦ abs_nonneg (s (Sum.inl i'))) (Finset.mem_univ i)
  rw [le_div_iff₀ hxmin]; nlinarith

/-- Upper bound on `rhoS x s` under `basisKappaOp A * (s ⬝ᵥ x) < piStar xStar sStar`. -/
theorem rhoS_le_of_gap (hgap : basisKappaOp A * (s ⬝ᵥ x) < piStar xStar sStar) :
    rhoS x s ≤ xStarMin xStar * (s ⬝ᵥ x) /
      (sStarMin sStar * (piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x))) := by
  have hxmin := hopt.xStarMin_pos; have hsmin := hopt.sStarMin_pos; have hden := sub_pos.mpr hgap
  have hε : 0 ≤ s ⬝ᵥ x := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hsnn j) (hxnn j)
  rw [rhoS_le_iff]
  refine ⟨by positivity, fun j ↦ coord_ratio_le hsmin hxmin hden hε ?_
    (sN_ge_of_gap_op hopt hx hxnn hs hsnn j)⟩
  have hw := weighted_l1_le_gap hopt hx hxnn hs hsnn
  have h1 : 0 ≤ xStarMin xStar * ∑ i, |s (Sum.inl i)| :=
    mul_nonneg hxmin.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have h2 : x (Sum.inr j) ≤ ∑ j', |x (Sum.inr j')| := by
    simpa only [abs_of_nonneg (hxnn (Sum.inr j))] using
      Finset.single_le_sum (fun j' _ ↦ abs_nonneg (x (Sum.inr j'))) (Finset.mem_univ j)
  rw [le_div_iff₀ hsmin]; nlinarith

/-- Upper bound on `deltaX x d` under `basisKappaOp A * (s ⬝ᵥ x) < piStar xStar sStar`. -/
theorem deltaX_le_of_gap (hgap : basisKappaOp A * (s ⬝ᵥ x) < piStar xStar sStar) :
    deltaX x d ≤ sStarMin sStar * vecNorm (d ∘ Sum.inl) /
      (piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x)) :=
  scaled_vecNorm_le hopt.sStarMin_pos (sub_pos.mpr hgap)
    (fun i ↦ hxnn (Sum.inl i)) (xB_ge_of_gap_op hopt hx hxnn hs hsnn)

/-- Upper bound on `deltaS s d` under `basisKappaOp A * (s ⬝ᵥ x) < piStar xStar sStar`. -/
theorem deltaS_le_of_gap (hgap : basisKappaOp A * (s ⬝ᵥ x) < piStar xStar sStar) :
    deltaS s d ≤ xStarMin xStar * vecNorm (d ∘ Sum.inr) /
      (piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x)) :=
  scaled_vecNorm_le hopt.xStarMin_pos (sub_pos.mpr hgap)
    (fun j ↦ hsnn (Sum.inr j)) (sN_ge_of_gap_op hopt hx hxnn hs hsnn)

/-- Corollary of `rhoX_le_of_gap` with `s ⬝ᵥ x < piStar xStar sStar / basisKappaOp A`. -/
theorem rhoX_le_of_gap_lt_div (hκ : 0 < basisKappaOp A)
    (hgap : s ⬝ᵥ x < piStar xStar sStar / basisKappaOp A) :
    rhoX x s ≤ sStarMin sStar * (s ⬝ᵥ x) /
      (xStarMin xStar * (piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x))) :=
  rhoX_le_of_gap hopt hx hxnn hs hsnn (by rwa [lt_div_iff₀' hκ] at hgap)

/-- Corollary of `rhoS_le_of_gap` with `s ⬝ᵥ x < piStar xStar sStar / basisKappaOp A`. -/
theorem rhoS_le_of_gap_lt_div (hκ : 0 < basisKappaOp A)
    (hgap : s ⬝ᵥ x < piStar xStar sStar / basisKappaOp A) :
    rhoS x s ≤ xStarMin xStar * (s ⬝ᵥ x) /
      (sStarMin sStar * (piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x))) :=
  rhoS_le_of_gap hopt hx hxnn hs hsnn (by rwa [lt_div_iff₀' hκ] at hgap)

/-- Corollary of `deltaX_le_of_gap` with `s ⬝ᵥ x < piStar xStar sStar / basisKappaOp A`. -/
theorem deltaX_le_of_gap_lt_div (hκ : 0 < basisKappaOp A)
    (hgap : s ⬝ᵥ x < piStar xStar sStar / basisKappaOp A) :
    deltaX x d ≤ sStarMin sStar * vecNorm (d ∘ Sum.inl) /
      (piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x)) :=
  deltaX_le_of_gap hopt hx hxnn hs hsnn (by rwa [lt_div_iff₀' hκ] at hgap)

/-- Corollary of `deltaS_le_of_gap` with `s ⬝ᵥ x < piStar xStar sStar / basisKappaOp A`. -/
theorem deltaS_le_of_gap_lt_div (hκ : 0 < basisKappaOp A)
    (hgap : s ⬝ᵥ x < piStar xStar sStar / basisKappaOp A) :
    deltaS s d ≤ xStarMin xStar * vecNorm (d ∘ Sum.inr) /
      (piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x)) :=
  deltaS_le_of_gap hopt hx hxnn hs hsnn (by rwa [lt_div_iff₀' hκ] at hgap)

section Lemma3Bounds
variable {dx ds : m ⊕ k → ℝ} {dy : m → ℝ}
variable (hcomp : ∀ j, s j * dx j + x j * ds j = d j)
variable (hprimal : A *ᵥ dx = 0) (hdual : ds + Aᵀ *ᵥ dy = 0)
variable (hnbhd : 4 * basisKappaOp A * (s ⬝ᵥ x) ≤ piStar xStar sStar)
include hcomp hprimal hdual hnbhd

private lemma local_nbhd_core :
    vecNorm (dx ∘ Sum.inl) ≤ (9 / 8 : ℝ) * basisKappaOp A *
        (xStarMin xStar / (piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x))) *
        (vecNorm (d ∘ Sum.inr) + (1 / 3 : ℝ) * vecNorm (d ∘ Sum.inl)) ∧
      vecNorm (dx ∘ Sum.inr) ≤ (9 / 8 : ℝ) *
        (xStarMin xStar / (piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x))) *
        (vecNorm (d ∘ Sum.inr) + (1 / 3 : ℝ) * vecNorm (d ∘ Sum.inl)) ∧
      vecNorm (ds ∘ Sum.inl) ≤ (9 / 8 : ℝ) *
        (sStarMin sStar / (piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x))) *
        (vecNorm (d ∘ Sum.inl) + (1 / 3 : ℝ) * vecNorm (d ∘ Sum.inr)) ∧
      vecNorm (ds ∘ Sum.inr) ≤ (9 / 8 : ℝ) * basisKappaOp A *
        (sStarMin sStar / (piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x))) *
        (vecNorm (d ∘ Sum.inl) + (1 / 3 : ℝ) * vecNorm (d ∘ Sum.inr)) := by
  set κ := basisKappaOp A; set ε := s ⬝ᵥ x; set π := piStar xStar sStar; set denom := π - κ * ε
  have hκ := basisKappaOp_nonneg A
  have hε : 0 ≤ ε := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hsnn j) (hxnn j)
  have hxmin := hopt.xStarMin_pos; have hsmin := hopt.sStarMin_pos; have hπ := hopt.piStar_pos
  have hgap : κ * ε < π := by nlinarith [mul_nonneg hκ hε]
  have hden := sub_pos.mpr hgap
  have hratio : κ * ε / denom ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]; linarith
  have hρx := rhoX_le_of_gap hopt hx hxnn hs hsnn hgap
  have hρs := rhoS_le_of_gap hopt hx hxnn hs hsnn hgap
  have hδx := deltaX_le_of_gap (d := d) hopt hx hxnn hs hsnn hgap
  have hδs := deltaS_le_of_gap (d := d) hopt hx hxnn hs hsnn hgap
  have hprod : κ ^ 2 * rhoX x s * rhoS x s ≤ 1 / 9 := by
    have hmul := mul_le_mul hρx hρs (rhoS_nonneg x s) (by positivity)
    have hsimp : (sStarMin sStar * ε / (xStarMin xStar * denom)) *
        (xStarMin xStar * ε / (sStarMin sStar * denom)) = (ε / denom) ^ 2 := by
      field_simp [hxmin.ne', hsmin.ne', hden.ne']
    have h0 : 0 ≤ κ * ε / denom := by positivity
    have h1 := mul_le_mul_of_nonneg_left (hsimp ▸ hmul) (sq_nonneg κ)
    nlinarith [show κ ^ 2 * (ε / denom) ^ 2 = (κ * ε / denom) ^ 2 by ring]
  have hcond : κ ^ 2 * rhoX x s * rhoS x s < 1 := lt_of_le_of_lt hprod (by norm_num)
  have hinv_le : 1 / (1 - κ ^ 2 * rhoX x s * rhoS x s) ≤ 9 / 8 := by
    rw [div_le_div_iff₀ (sub_pos.mpr hcond) (by norm_num : (0 : ℝ) < 8)]; linarith
  have hκinv : κ / (1 - κ ^ 2 * rhoX x s * rhoS x s) ≤ (9 / 8 : ℝ) * κ := by
    have := mul_le_mul_of_nonneg_left hinv_le hκ
    linarith [show κ * (1 / (1 - κ ^ 2 * rhoX x s * rhoS x s)) =
      κ / (1 - κ ^ 2 * rhoX x s * rhoS x s) by ring]
  obtain ⟨hdxB, hdxN, hdsB, hdsN⟩ := utd_local_bounds_aux hopt.isUnit_basisMatrix
    (fun i ↦ lt_of_lt_of_le (div_pos hden hsmin) (xB_ge_of_gap_op hopt hx hxnn hs hsnn i))
    (fun j ↦ hxnn (Sum.inr j)) (fun i ↦ hsnn (Sum.inl i))
    (fun j ↦ lt_of_lt_of_le (div_pos hden hxmin) (sN_ge_of_gap_op hopt hx hxnn hs hsnn j))
    hcomp hprimal hdual hcond
  have hcomb_s := comb_bound hκ hε hxmin hsmin hden (deltaX_nonneg x d) (vecNorm_nonneg _)
    hratio hρs hδs hδx
  have hcomb_x := comb_bound hκ hε hsmin hxmin hden (deltaS_nonneg s d) (vecNorm_nonneg _)
    hratio hρx hδx hδs
  have hcs_nn : 0 ≤ deltaS s d + κ * rhoS x s * deltaX x d :=
    add_nonneg (deltaS_nonneg s d)
      (mul_nonneg (mul_nonneg hκ (rhoS_nonneg x s)) (deltaX_nonneg x d))
  have hcx_nn : 0 ≤ deltaX x d + κ * rhoX x s * deltaS s d :=
    add_nonneg (deltaX_nonneg x d)
      (mul_nonneg (mul_nonneg hκ (rhoX_nonneg x s)) (deltaS_nonneg s d))
  exact ⟨(hdxB.trans (mul_le_mul hκinv hcomb_s hcs_nn (by positivity))).trans_eq (by ring),
    (hdxN.trans (mul_le_mul hinv_le hcomb_s hcs_nn (by norm_num))).trans_eq (by ring),
    (hdsB.trans (mul_le_mul hinv_le hcomb_x hcx_nn (by norm_num))).trans_eq (by ring),
    (hdsN.trans (mul_le_mul hκinv hcomb_x hcx_nn (by positivity))).trans_eq (by ring)⟩

/-- Local product bound on the basic components of a UTD under
`4 * basisKappaOp A * (s ⬝ᵥ x) ≤ piStar xStar sStar`. -/
theorem utd_prod_bound_B :
    vecNorm (dx ∘ Sum.inl) * vecNorm (ds ∘ Sum.inl) ≤
      (2 * basisKappaOp A / piStar xStar sStar) * vecNorm d ^ 2 := by
  obtain ⟨hdxB, _, hdsB, _⟩ := local_nbhd_core hopt hx hxnn hs hsnn hcomp hprimal hdual hnbhd
  have hden : (3 / 4 : ℝ) * (xStarMin xStar * sStarMin sStar) ≤
      piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x) := by rw [piStar_def] at hnbhd ⊢; linarith
  have hden_pos : 0 < piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x) := by
    linarith [hopt.piStar_pos, piStar_def xStar sStar]
  have hκ := basisKappaOp_nonneg A; have hxmin := hopt.xStarMin_pos
  have hndB := vecNorm_nonneg (d ∘ Sum.inl); have hndN := vecNorm_nonneg (d ∘ Sum.inr)
  exact ((mul_le_mul hdxB hdsB (vecNorm_nonneg _) (by positivity)).trans
    (prod_bound_from_core hκ hxmin hopt.sStarMin_pos hden)).trans_eq <| by
      rw [← piStar_def, ← vecNorm_sum_sq]

/-- Local product bound on the non-basic components of a UTD under
`4 * basisKappaOp A * (s ⬝ᵥ x) ≤ piStar xStar sStar`. -/
theorem utd_prod_bound_N :
    vecNorm (dx ∘ Sum.inr) * vecNorm (ds ∘ Sum.inr) ≤
      (2 * basisKappaOp A / piStar xStar sStar) * vecNorm d ^ 2 := by
  obtain ⟨_, hdxN, _, hdsN⟩ := local_nbhd_core hopt hx hxnn hs hsnn hcomp hprimal hdual hnbhd
  have hden : (3 / 4 : ℝ) * (xStarMin xStar * sStarMin sStar) ≤
      piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x) := by rw [piStar_def] at hnbhd ⊢; linarith
  have hden_pos : 0 < piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x) := by
    linarith [hopt.piStar_pos, piStar_def xStar sStar]
  have hxmin := hopt.xStarMin_pos
  have hndB := vecNorm_nonneg (d ∘ Sum.inl); have hndN := vecNorm_nonneg (d ∘ Sum.inr)
  have hmul := mul_le_mul hdxN hdsN (vecNorm_nonneg _) (by positivity)
  have hstep := prod_bound_from_core (basisKappaOp_nonneg A) hxmin hopt.sStarMin_pos hden
    (a := vecNorm (d ∘ Sum.inl)) (b := vecNorm (d ∘ Sum.inr))
  rw [← piStar_def, ← vecNorm_sum_sq] at hstep
  linarith [show ((9 / 8 : ℝ) * (xStarMin xStar / (piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x)))
      * (vecNorm (d ∘ Sum.inr) + (1 / 3 : ℝ) * vecNorm (d ∘ Sum.inl))) *
    ((9 / 8 : ℝ) * basisKappaOp A * (sStarMin sStar / (piStar xStar sStar - basisKappaOp A *
      (s ⬝ᵥ x))) * (vecNorm (d ∘ Sum.inl) + (1 / 3 : ℝ) * vecNorm (d ∘ Sum.inr))) =
    ((9 / 8 : ℝ) * basisKappaOp A * (xStarMin xStar / (piStar xStar sStar - basisKappaOp A *
      (s ⬝ᵥ x))) * (vecNorm (d ∘ Sum.inr) + (1 / 3 : ℝ) * vecNorm (d ∘ Sum.inl))) *
    ((9 / 8 : ℝ) * (sStarMin sStar / (piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x))) *
      (vecNorm (d ∘ Sum.inl) + (1 / 3 : ℝ) * vecNorm (d ∘ Sum.inr))) by ring]

/-- Full Euclidean norm bound on `dx` under `4 * basisKappaOp A * (s ⬝ᵥ x) ≤ piStar xStar sStar`. -/
theorem utd_norm_x_le :
    vecNorm dx ≤
      Real.sqrt ((5 / 2 : ℝ) * (1 + basisKappaOp A ^ 2)) * (vecNorm d / sStarMin sStar) := by
  obtain ⟨hdxB, hdxN, _, _⟩ := local_nbhd_core hopt hx hxnn hs hsnn hcomp hprimal hdual hnbhd
  have hden : (3 / 4 : ℝ) * (xStarMin xStar * sStarMin sStar) ≤
      piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x) := by rw [piStar_def] at hnbhd ⊢; linarith
  refine le_of_sq_le_sq ?_
    (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (vecNorm_nonneg d) hopt.sStarMin_pos.le))
  rw [vecNorm_sum_sq dx, mul_pow, Real.sq_sqrt (by positivity), div_pow, vecNorm_sum_sq d,
    add_comm (vecNorm (d ∘ Sum.inl) ^ 2)]
  exact full_norm_from_core hopt.xStarMin_pos hopt.sStarMin_pos hden (vecNorm_nonneg _)
    (vecNorm_nonneg _) hdxB hdxN

/-- Full Euclidean norm bound on `ds` under `4 * basisKappaOp A * (s ⬝ᵥ x) ≤ piStar xStar sStar`. -/
theorem utd_norm_s_le :
    vecNorm ds ≤
      Real.sqrt ((5 / 2 : ℝ) * (1 + basisKappaOp A ^ 2)) * (vecNorm d / xStarMin xStar) := by
  obtain ⟨_, _, hdsB, hdsN⟩ := local_nbhd_core hopt hx hxnn hs hsnn hcomp hprimal hdual hnbhd
  have hden : (3 / 4 : ℝ) * (sStarMin sStar * xStarMin xStar) ≤
      piStar xStar sStar - basisKappaOp A * (s ⬝ᵥ x) := by rw [piStar_def] at hnbhd ⊢; linarith
  refine le_of_sq_le_sq ?_
    (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (vecNorm_nonneg d) hopt.xStarMin_pos.le))
  rw [vecNorm_sum_sq ds, mul_pow, Real.sq_sqrt (by positivity), div_pow, vecNorm_sum_sq d,
    add_comm (vecNorm (ds ∘ Sum.inl) ^ 2)]
  exact full_norm_from_core hopt.sStarMin_pos hopt.xStarMin_pos hden (vecNorm_nonneg _)
    (vecNorm_nonneg _) hdsN hdsB

/-- Squared Euclidean norm bound on the Hadamard product `dx * ds` under
`4 * basisKappaOp A * (s ⬝ᵥ x) ≤ piStar xStar sStar`. -/
theorem utd_hadamard_sq_le :
    vecNorm (dx * ds) ^ 2 ≤
      (8 * basisKappaOp A ^ 2 / piStar xStar sStar ^ 2) * vecNorm d ^ 4 := by
  have hB_sq : vecNorm (dx ∘ Sum.inl) ^ 2 * vecNorm (ds ∘ Sum.inl) ^ 2 ≤
      ((2 * basisKappaOp A / piStar xStar sStar) * vecNorm d ^ 2) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
      (utd_prod_bound_B hopt hx hxnn hs hsnn hcomp hprimal hdual hnbhd) 2
  have hN_sq : vecNorm (dx ∘ Sum.inr) ^ 2 * vecNorm (ds ∘ Sum.inr) ^ 2 ≤
      ((2 * basisKappaOp A / piStar xStar sStar) * vecNorm d ^ 2) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
      (utd_prod_bound_N hopt hx hxnn hs hsnn hcomp hprimal hdual hnbhd) 2
  have hsplit : vecNorm (dx * ds) ^ 2 =
      vecNorm ((dx ∘ Sum.inl) * (ds ∘ Sum.inl)) ^ 2 +
        vecNorm ((dx ∘ Sum.inr) * (ds ∘ Sum.inr)) ^ 2 := vecNorm_sum_sq (dx * ds)
  rw [hsplit]
  have h1 := vecNorm_hadamard_sq_le (dx ∘ Sum.inl) (ds ∘ Sum.inl)
  have h2 := vecNorm_hadamard_sq_le (dx ∘ Sum.inr) (ds ∘ Sum.inr)
  linarith [show ((2 * basisKappaOp A / piStar xStar sStar) * vecNorm d ^ 2) ^ 2 +
      ((2 * basisKappaOp A / piStar xStar sStar) * vecNorm d ^ 2) ^ 2 =
      (8 * basisKappaOp A ^ 2 / piStar xStar sStar ^ 2) * vecNorm d ^ 4 by ring]

/-- Euclidean norm bound on the Hadamard product `dx * ds` under
`4 * basisKappaOp A * (s ⬝ᵥ x) ≤ piStar xStar sStar`. -/
theorem utd_hadamard_le :
    vecNorm (dx * ds) ≤
      2 * Real.sqrt 2 * (basisKappaOp A / piStar xStar sStar) * vecNorm d ^ 2 := by
  have hsq := utd_hadamard_sq_le hopt hx hxnn hs hsnn hcomp hprimal hdual hnbhd
  have hκ := basisKappaOp_nonneg A; have hπ := hopt.piStar_pos
  refine le_of_sq_le_sq ?_ (by positivity)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrhs_sq : (2 * Real.sqrt 2 * (basisKappaOp A / piStar xStar sStar) * vecNorm d ^ 2) ^ 2 =
      (8 * basisKappaOp A ^ 2 / piStar xStar sStar ^ 2) * vecNorm d ^ 4 := by
    nlinarith [show (2 * Real.sqrt 2 * (basisKappaOp A / piStar xStar sStar) * vecNorm d ^ 2) ^ 2 =
      4 * Real.sqrt 2 ^ 2 * (basisKappaOp A ^ 2 / piStar xStar sStar ^ 2) * vecNorm d ^ 4 by ring,
      show 4 * (2 : ℝ) * (basisKappaOp A ^ 2 / piStar xStar sStar ^ 2) * vecNorm d ^ 4 =
      (8 * basisKappaOp A ^ 2 / piStar xStar sStar ^ 2) * vecNorm d ^ 4 by ring]
  exact hrhs_sq.symm ▸ hsq

end Lemma3Bounds
end NeighborhoodBounds

/-! ### 4. Entrywise-Norm Counterexample and Joint Non-Vacuity Witness -/

section ConcreteWitnesses

private def witnessA : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.of fun i j ↦ match j with | Sum.inl l => if i = l then 1 else 0 | Sum.inr _ => 1
private noncomputable def witnessB : Fin 2 → ℝ := fun _ ↦ 51 / 50
private noncomputable def witnessC : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 1 / 100) (fun _ ↦ 1)
private noncomputable def witnessXStar : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 51 / 50) (fun _ ↦ 0)
private noncomputable def witnessSStar : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 49 / 50)
private noncomputable def witnessYStar : Fin 2 → ℝ := fun _ ↦ 1 / 100
private noncomputable def witnessX : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 1 / 100)
private noncomputable def witnessS : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 1 / 100) (fun _ ↦ 1)
private def witnessY : Fin 2 → ℝ := 0

private lemma witness_basisMatrix : basisMatrix witnessA = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; simp [basisMatrix_apply, witnessA, Matrix.one_apply]

private lemma witness_basisRatio : basisRatio witnessA = Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  rw [basisRatio_def, witness_basisMatrix, inv_one, one_mul]
  ext i j; simp [nonBasisMatrix_apply, witnessA]

private lemma witness_basisKappaInf : basisKappaInf witnessA = 1 :=
  le_antisymm
    (by rw [basisKappaInf_def, witness_basisRatio, matInfNorm_le_iff]
        exact ⟨by norm_num, fun _ _ ↦ by norm_num⟩)
    (by simpa only [basisKappaInf_def, witness_basisRatio, Matrix.of_apply, abs_one] using
        abs_apply_le_matInfNorm (Matrix.of (fun (_ _ : Fin 2) ↦ (1 : ℝ))) 0 0)

private lemma witness_basisKappaOp_le : basisKappaOp witnessA ≤ 2 := by
  rw [basisKappaOp_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
  have h1 : ‖(basisRatio witnessA).toEuclideanLin.toContinuousLinearMap u‖ =
      vecNorm (basisRatio witnessA *ᵥ u.ofLp) := (vecNorm_eq_euclidean_norm _).symm
  rw [h1, ← vecNorm_eq_euclidean_norm]
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (vecNorm_nonneg _))
  rw [vecNorm_sq, mul_pow, vecNorm_sq, witness_basisRatio]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two, one_mul]
  nlinarith [sq_nonneg (u.ofLp 0 - u.ofLp 1)]

private lemma witness_isNonDegenerateOpt :
    IsNonDegenerateOpt witnessA witnessB witnessC witnessXStar witnessSStar witnessYStar := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [witness_basisMatrix]; exact isUnit_one
  · ext i; fin_cases i <;>
      simp [witnessA, witnessB, witnessXStar, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  · intro i; simp only [witnessXStar, Sum.elim_inl]; norm_num
  · intro j; simp [witnessXStar]
  · ext (i | j)
    · fin_cases i <;> simp [witnessA, witnessC, witnessSStar, witnessYStar, Matrix.mulVec,
        dotProduct]
    · fin_cases j <;>
        (simp only [witnessA, witnessC, witnessSStar, witnessYStar, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Matrix.of_apply, Pi.add_apply, Sum.elim_inr, Fin.sum_univ_two];
          norm_num)
  · intro i; simp [witnessSStar]
  · intro j; simp only [witnessSStar, Sum.elim_inr]; norm_num

private lemma witness_strictFeas :
    witnessA *ᵥ witnessX = witnessB ∧ (∀ j, 0 < witnessX j) ∧
      witnessS + witnessAᵀ *ᵥ witnessY = witnessC ∧ (∀ j, 0 < witnessS j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      (simp only [witnessA, witnessB, witnessX, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two]; norm_num)
  · rintro (i | j) <;> simp only [witnessX, Sum.elim_inl, Sum.elim_inr] <;> norm_num
  · ext (i | j) <;> simp [witnessS, witnessY, witnessC]
  · rintro (i | j) <;> simp only [witnessS, Sum.elim_inl, Sum.elim_inr] <;> norm_num

/-- Counterexample showing that the Euclidean UTD bound fails if `basisKappaOp A` is replaced by
`basisKappaInf A`: on `Fin 2 ⊕ Fin 2`, there exist a non-degenerate LP instance, a strictly
feasible point with `rhoX x s * rhoS x s < (basisKappaInf A)⁻¹ ^ 2`, and a UTD solution
`(dx, ds, dy)` violating the `basisKappaInf` bound on `vecNorm (dx ∘ Sum.inl)`. -/
theorem theorem1_entrywise_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (b : Fin 2 → ℝ)
      (c xStar sStar x s d dx ds : Fin 2 ⊕ Fin 2 → ℝ) (yStar y dy : Fin 2 → ℝ),
      IsNonDegenerateOpt A b c xStar sStar yStar ∧
      A *ᵥ x = b ∧ (∀ j, 0 < x j) ∧ s + Aᵀ *ᵥ y = c ∧ (∀ j, 0 < s j) ∧
      0 < basisKappaInf A ∧
      rhoX x s * rhoS x s < (basisKappaInf A)⁻¹ ^ 2 ∧
      (∀ j, s j * dx j + x j * ds j = d j) ∧
      A *ᵥ dx = 0 ∧ ds + Aᵀ *ᵥ dy = 0 ∧
      (basisKappaInf A / (1 - basisKappaInf A ^ 2 * rhoX x s * rhoS x s)) *
          (deltaS s d + basisKappaInf A * rhoS x s * deltaX x d) <
        vecNorm (dx ∘ Sum.inl) := by
  let d : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let dx : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ -(5000 / 2501 : ℝ)) (fun _ ↦ 2500 / 2501)
  let ds : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 50 / 2501) (fun _ ↦ 100 / 2501)
  let dy : Fin 2 → ℝ := fun _ ↦ -(50 / 2501 : ℝ)
  have hρx : rhoX witnessX witnessS = 1 / 100 :=
    le_antisymm
      (rhoX_le_iff.mpr ⟨by norm_num, fun _ ↦ by
        simp only [witnessX, witnessS, Sum.elim_inl]; norm_num⟩)
      (by simpa only [witnessX, witnessS, Sum.elim_inl, div_one] using
        div_le_rhoX witnessX witnessS 0)
  have hρs : rhoS witnessX witnessS = 1 / 100 :=
    le_antisymm
      (rhoS_le_iff.mpr ⟨by norm_num, fun _ ↦ by
        simp only [witnessX, witnessS, Sum.elim_inr]; norm_num⟩)
      (by simpa only [witnessX, witnessS, Sum.elim_inr, div_one] using
        div_le_rhoS witnessX witnessS 0)
  have hδx : deltaX witnessX d = 0 := by rw [deltaX_def, vecNorm_eq_zero_iff]; ext i; simp [d]
  have hδs : deltaS witnessS d = Real.sqrt 2 := by
    rw [deltaS_def, vecNorm_def]; congr 1
    simp only [d, witnessS, Sum.elim_inr, div_one, dotProduct, Fin.sum_univ_two]; norm_num
  have hdxB : vecNorm (dx ∘ Sum.inl) = (5000 / 2501 : ℝ) * Real.sqrt 2 := by
    rw [vecNorm_def]
    have hdot : (dx ∘ Sum.inl) ⬝ᵥ (dx ∘ Sum.inl) = (5000 / 2501 : ℝ) ^ 2 * 2 := by
      simp only [dx, dotProduct, Function.comp_apply, Sum.elim_inl, Fin.sum_univ_two]; ring
    rw [hdot, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  obtain ⟨hAx, hxpos, hsA, hspos⟩ := witness_strictFeas
  refine ⟨witnessA, witnessB, witnessC, witnessXStar, witnessSStar, witnessX, witnessS,
    d, dx, ds, witnessYStar, witnessY, dy, witness_isNonDegenerateOpt, hAx, hxpos, hsA, hspos,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [witness_basisKappaInf]; norm_num
  · rw [witness_basisKappaInf, hρx, hρs]; norm_num
  · rintro (i | j)
    · simp only [witnessX, witnessS, d, dx, ds, Sum.elim_inl]; norm_num
    · simp only [witnessX, witnessS, d, dx, ds, Sum.elim_inr]; norm_num
  · ext i; fin_cases i <;>
      (simp only [witnessA, dx, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, Pi.zero_apply]; norm_num)
  · ext (i | j)
    · fin_cases i <;> simp [witnessA, ds, dy, Matrix.mulVec, dotProduct]
    · fin_cases j <;>
        (simp only [witnessA, ds, dy, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.of_apply, Pi.add_apply, Pi.zero_apply, Sum.elim_inr, Fin.sum_univ_two]; norm_num)
  · rw [witness_basisKappaInf, hρx, hρs, hδx, hδs, hdxB]
    have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith

/-- Joint non-vacuity witness on `Fin 2 ⊕ Fin 2` satisfying `IsNonDegenerateOpt`, strict
primal–dual feasibility, and `4 * basisKappaOp A * (s ⬝ᵥ x) ≤ piStar xStar sStar`. -/
theorem exists_nonDegenerateOpt_local_nbhd_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (b : Fin 2 → ℝ)
      (c xStar sStar x s : Fin 2 ⊕ Fin 2 → ℝ) (yStar y : Fin 2 → ℝ),
      IsNonDegenerateOpt A b c xStar sStar yStar ∧
      A *ᵥ x = b ∧ (∀ j, 0 < x j) ∧ s + Aᵀ *ᵥ y = c ∧ (∀ j, 0 < s j) ∧
      4 * basisKappaOp A * (s ⬝ᵥ x) ≤ piStar xStar sStar := by
  obtain ⟨hAx, hxpos, hsA, hspos⟩ := witness_strictFeas
  refine ⟨witnessA, witnessB, witnessC, witnessXStar, witnessSStar, witnessX, witnessS,
    witnessYStar, witnessY, witness_isNonDegenerateOpt, hAx, hxpos, hsA, hspos, ?_⟩
  have hgap : witnessS ⬝ᵥ witnessX = 1 / 25 := by
    simp only [witnessS, witnessX, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fin.sum_univ_two]; norm_num
  have hxmin : (51 / 50 : ℝ) ≤ xStarMin witnessXStar :=
    le_xStarMin_iff.mpr fun _ ↦ by simp [witnessXStar]
  have hsmin : (49 / 50 : ℝ) ≤ sStarMin witnessSStar :=
    le_sStarMin_iff.mpr fun _ ↦ by simp [witnessSStar]
  have hπ : (51 / 50 : ℝ) * (49 / 50) ≤ piStar witnessXStar witnessSStar := by
    rw [piStar_def]; exact mul_le_mul hxmin hsmin (by norm_num) (by linarith)
  have hκ := witness_basisKappaOp_le
  rw [hgap]; linarith

end ConcreteWitnesses

end Papers.arxiv_2412_14934
