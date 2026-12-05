module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikita Puchkin, Maxim Rakhuba, "Dimension-free Structured Covariance Estimation",
arXiv:2402.10032, https://arxiv.org/abs/2402.10032.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.Matrix.EffectiveRank
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Kronecker Rearrangement Operator, Spectral/Frobenius Inequalities, and Lemma 4.1

This module formalizes the Kronecker rearrangement operator, its linear and Frobenius isometric
properties, the rank bound for rearranged sums of Kronecker products, auxiliary Kronecker
operator-norm and square-root Frobenius identities, the paper's operator effective rank, and the
variational operator-norm representation of the rearranged covariance error from Nikita Puchkin
and Maxim Rakhuba, *Dimension-free Structured Covariance Estimation* (`arXiv:2402.10032v1`).

## Main declarations

- **Rearrangement operator and isometry**: `Matrix.rearrangement`, `Matrix.rearrangement_def`,
  `Matrix.rearrangement_apply`, `Matrix.rearrangement_zero`, `Matrix.rearrangement_add`,
  `Matrix.rearrangement_sub`, `Matrix.rearrangement_smul`, `Matrix.rearrangement_neg`,
  `Matrix.rearrangement_sum`, `Matrix.rearrangementInv`, `Matrix.rearrangementInv_def`,
  `Matrix.rearrangementInv_apply`, `Matrix.rearrangement_rearrangementInv`,
  `Matrix.rearrangementInv_rearrangement`, `Matrix.rearrangementLinearEquiv`,
  `Matrix.rearrangementLinearEquiv_apply`, `Matrix.rearrangementLinearEquiv_symm_apply`,
  `Matrix.frobenius_norm_rearrangement`, `Matrix.frobenius_norm_rearrangementInv`,
  `Matrix.rearrangementLinearIsometryEquiv`.
- **Rearranged Kronecker sums and rank bound**: `Matrix.rearrangement_kronecker`,
  `Matrix.rearrangement_sum_kronecker`, `Matrix.rank_rearrangement_sum_kronecker_le`.
- **Kronecker and square-root norm identities**: `Matrix.l2_opNorm_kronecker`,
  `Matrix.vec_dotProduct_rearrangement_vecMulVec_mulVec_vec`,
  `Matrix.frobenius_norm_sq_sqrt_mul_mul_sqrt`,
  `Matrix.frobenius_norm_mul_le_l2_opNorm_mul_frobenius`,
  `Matrix.frobenius_norm_mul_le_frobenius_mul_l2_opNorm`,
  `Matrix.l2_opNorm_sqrt_sq`, `Matrix.frobenius_norm_sqrt_mul_mul_sqrt_le`.
- **Operator effective rank**: `Matrix.opEffectiveRank`, `Matrix.opEffectiveRank_def`,
  `Matrix.opEffectiveRank_zero`, `Matrix.opEffectiveRank_nonneg`, `Matrix.one_le_opEffectiveRank`,
  `Matrix.opEffectiveRank_mul_l2_opNorm`, `Matrix.opEffectiveRank_kronecker`.
- **Sample covariance and variational representation**: `Matrix.sampleCov`, `Matrix.sampleCov_def`,
  `Matrix.sampleCov_apply`, `Matrix.l2_opNorm_eq_sSup_vec_dotProduct`,
  `ProbabilityTheory.vec_dotProduct_rearrangement_sampleCov_sub_mulVec_vec`,
  `ProbabilityTheory.l2_opNorm_rearrangement_sampleCov_sub_eq_sSup`.

## Source correspondence

Corresponds to `main_colt.tex` (`arXiv:2402.10032v1`):
- Definition 2.1 (lines 211–224): `Matrix.rearrangement`, `Matrix.rearrangementInv`.
- Proposition 2.2 (`\label{prop:ro_properties}`, lines 226–234) and `\eqref{eq:ro_sigma_rank}`
  (lines 382–390): `Matrix.rearrangementLinearEquiv`, `Matrix.rearrangementLinearIsometryEquiv`,
  `Matrix.rearrangement_kronecker`, `Matrix.rearrangement_sum_kronecker`,
  `Matrix.rank_rearrangement_sum_kronecker_le`.
- Operator effective rank `\ttr(M) = \Tr(M) / \|M\|` (lines 111, 155, 193):
  `Matrix.opEffectiveRank` and its API.
- Appendix A (`\label{sec:kronecker}`, `\eqref{eq:mixed_product}`–`\eqref{eq:kronecker_trace}`,
  lines 664–699, and Frobenius sandwich bounds in Appendix G, lines 1219–1249):
  `Matrix.l2_opNorm_kronecker`, `Matrix.frobenius_norm_sq_sqrt_mul_mul_sqrt`,
  `Matrix.frobenius_norm_mul_le_l2_opNorm_mul_frobenius`,
  `Matrix.frobenius_norm_mul_le_frobenius_mul_l2_opNorm`,
  `Matrix.l2_opNorm_sqrt_sq`, `Matrix.frobenius_norm_sqrt_mul_mul_sqrt_le`.
- Lemma 4.1 (`\label{lem:ro_representation}`, `\eqref{eq:ro_representation}`, lines 445–453) and
  Appendix D (`\label{sec:lem_ro_representation_proof}`, lines 967–1043):
  `Matrix.sampleCov`, `Matrix.l2_opNorm_eq_sSup_vec_dotProduct`,
  `Matrix.vec_dotProduct_rearrangement_vecMulVec_mulVec_vec`,
  `ProbabilityTheory.vec_dotProduct_rearrangement_sampleCov_sub_mulVec_vec`,
  `ProbabilityTheory.l2_opNorm_rearrangement_sampleCov_sub_eq_sSup`.

## Formalization Notes

In `\eqref{eq:ro_sigma_rank}` (line 389), an arbitrary $K$-term sum $\sum_{j=1}^K \Phi_j \otimes
\Psi_j$ yields algebraic rank at most $K$ (`Matrix.rank_rearrangement_sum_kronecker_le`), with
equality requiring minimality/linear independence. In Appendix A (lines 673–689), the proof of
`\|A \otimes B\| = \|A\| \|B\|` uses symmetric eigendecomposition, whereas the identity holds for
all real matrices (`Matrix.l2_opNorm_kronecker`). In Appendix D (lines 1006–1013), the block
submatrix display contains minor index-notation typos (`p - 1` for `q` and
`(\mathbf{X}\mathbf{X})^\top` for `\mathbf{X}\mathbf{X}^\top`), while `\eqref{eq:ro_x_reshaping}`
and Lemma 4.1 hold verbatim.
-/

@[expose] public section

namespace Papers.arxiv_2402_10032

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker Matrix MatrixOrder InnerProductSpace

/-! ### 1. The Kronecker Rearrangement Operator and Frobenius Isometry -/

section Rearrangement

variable {p q R : Type*}

/-- The Kronecker rearrangement operator `Matrix.rearrangement` sending
`M : Matrix (p × q) (p × q) R` to `Matrix (p × p) (q × q) R` via
`rearrangement M (j, i) (l, k) = M (i, k) (j, l)`. -/
def rearrangement (M : Matrix (p × q) (p × q) R) : Matrix (p × p) (q × q) R :=
  Matrix.of fun ji lk ↦ M (ji.2, lk.2) (ji.1, lk.1)

/-- Definitional expansion of `Matrix.rearrangement`. -/
theorem rearrangement_def (M : Matrix (p × q) (p × q) R) :
    rearrangement M = Matrix.of fun ji lk ↦ M (ji.2, lk.2) (ji.1, lk.1) :=
  rfl

/-- Entrywise evaluation of `Matrix.rearrangement`. -/
@[simp, grind =]
theorem rearrangement_apply (M : Matrix (p × q) (p × q) R) (i j : p) (k l : q) :
    rearrangement M (j, i) (l, k) = M (i, k) (j, l) :=
  rfl

/-- `Matrix.rearrangement` maps the zero matrix to the zero matrix. -/
@[simp, grind =]
theorem rearrangement_zero [Zero R] :
    rearrangement (0 : Matrix (p × q) (p × q) R) = 0 :=
  rfl

/-- `Matrix.rearrangement` preserves matrix addition. -/
@[simp, grind =]
theorem rearrangement_add [Add R] (M₁ M₂ : Matrix (p × q) (p × q) R) :
    rearrangement (M₁ + M₂) = rearrangement M₁ + rearrangement M₂ :=
  rfl

/-- `Matrix.rearrangement` preserves matrix subtraction. -/
@[simp, grind =]
theorem rearrangement_sub [Sub R] (M₁ M₂ : Matrix (p × q) (p × q) R) :
    rearrangement (M₁ - M₂) = rearrangement M₁ - rearrangement M₂ :=
  rfl

/-- `Matrix.rearrangement` preserves scalar multiplication. -/
@[simp, grind =]
theorem rearrangement_smul {S : Type*} [SMul S R] (c : S) (M : Matrix (p × q) (p × q) R) :
    rearrangement (c • M) = c • rearrangement M :=
  rfl

/-- `Matrix.rearrangement` preserves matrix negation. -/
@[simp, grind =]
theorem rearrangement_neg [Neg R] (M : Matrix (p × q) (p × q) R) :
    rearrangement (-M) = -rearrangement M :=
  rfl

/-- `Matrix.rearrangement` commutes with finite sums. -/
@[simp, grind =]
theorem rearrangement_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Matrix (p × q) (p × q) R) :
    rearrangement (∑ j ∈ s, f j) = ∑ j ∈ s, rearrangement (f j) := by
  ext ⟨j, i⟩ ⟨l, k⟩
  simp [Matrix.sum_apply]

/-- The inverse Kronecker rearrangement operator sending `N : Matrix (p × p) (q × q) R` to
`Matrix (p × q) (p × q) R` via `rearrangementInv N (i, k) (j, l) = N (j, i) (l, k)`. -/
def rearrangementInv (N : Matrix (p × p) (q × q) R) : Matrix (p × q) (p × q) R :=
  Matrix.of fun ik jl ↦ N (jl.1, ik.1) (jl.2, ik.2)

/-- Definitional expansion of `Matrix.rearrangementInv`. -/
theorem rearrangementInv_def (N : Matrix (p × p) (q × q) R) :
    rearrangementInv N = Matrix.of fun ik jl ↦ N (jl.1, ik.1) (jl.2, ik.2) :=
  rfl

/-- Entrywise evaluation of `Matrix.rearrangementInv`. -/
@[simp, grind =]
theorem rearrangementInv_apply (N : Matrix (p × p) (q × q) R) (i j : p) (k l : q) :
    rearrangementInv N (i, k) (j, l) = N (j, i) (l, k) :=
  rfl

/-- `Matrix.rearrangementInv` is a right inverse to `Matrix.rearrangement`. -/
@[simp, grind =]
theorem rearrangement_rearrangementInv (N : Matrix (p × p) (q × q) R) :
    rearrangement (rearrangementInv N) = N :=
  rfl

/-- `Matrix.rearrangementInv` is a left inverse to `Matrix.rearrangement`. -/
@[simp, grind =]
theorem rearrangementInv_rearrangement (M : Matrix (p × q) (p × q) R) :
    rearrangementInv (rearrangement M) = M :=
  rfl

/-- The Kronecker rearrangement operator as an `R`-linear equivalence. -/
def rearrangementLinearEquiv [Semiring R] :
    Matrix (p × q) (p × q) R ≃ₗ[R] Matrix (p × p) (q × q) R where
  toFun := rearrangement
  invFun := rearrangementInv
  left_inv := rearrangementInv_rearrangement
  right_inv := rearrangement_rearrangementInv
  map_add' := rearrangement_add
  map_smul' := rearrangement_smul

@[simp]
theorem rearrangementLinearEquiv_apply [Semiring R] (M : Matrix (p × q) (p × q) R) :
    rearrangementLinearEquiv M = rearrangement M :=
  rfl

@[simp]
theorem rearrangementLinearEquiv_symm_apply [Semiring R] (N : Matrix (p × p) (q × q) R) :
    (rearrangementLinearEquiv (p := p) (q := q) (R := R)).symm N = rearrangementInv N :=
  rfl

section FrobeniusIsometry

open scoped Matrix.Norms.Frobenius

variable [Fintype p] [Fintype q]

/-- `Matrix.rearrangement` preserves the Frobenius norm over `ℝ`. -/
@[simp]
theorem frobenius_norm_rearrangement (M : Matrix (p × q) (p × q) ℝ) :
    ‖rearrangement M‖ = ‖M‖ := by
  rw [frobenius_norm_def, frobenius_norm_def]
  congr 1
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : (p × p) × (q × q) ≃ (p × q) × (p × q) :=
    { toFun := fun x ↦ ((x.1.2, x.2.2), (x.1.1, x.2.1))
      invFun := fun y ↦ ((y.2.1, y.1.1), (y.2.2, y.1.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- `Matrix.rearrangementInv` preserves the Frobenius norm over `ℝ`. -/
@[simp]
theorem frobenius_norm_rearrangementInv (N : Matrix (p × p) (q × q) ℝ) :
    ‖rearrangementInv N‖ = ‖N‖ := by
  simpa only [rearrangement_rearrangementInv] using
    (frobenius_norm_rearrangement (rearrangementInv N)).symm

/-- The Kronecker rearrangement operator over `ℝ` as a Frobenius linear isometry equivalence. -/
noncomputable def rearrangementLinearIsometryEquiv :
    Matrix (p × q) (p × q) ℝ ≃ₗᵢ[ℝ] Matrix (p × p) (q × q) ℝ where
  __ := rearrangementLinearEquiv
  norm_map' := frobenius_norm_rearrangement

@[simp]
theorem rearrangementLinearIsometryEquiv_apply (M : Matrix (p × q) (p × q) ℝ) :
    rearrangementLinearIsometryEquiv M = rearrangement M :=
  rfl

@[simp]
theorem rearrangementLinearIsometryEquiv_symm_apply (N : Matrix (p × p) (q × q) ℝ) :
    (rearrangementLinearIsometryEquiv (p := p) (q := q)).symm N = rearrangementInv N :=
  rfl

end FrobeniusIsometry

end Rearrangement

/-! ### 2. Rearranged Kronecker Sums and Rank Bound -/

section KroneckerRearrangementRank

/-- Rearranging a Kronecker product `A ⊗ₖ B` produces the rank-one outer product
`vecMulVec A.vec B.vec`. -/
theorem rearrangement_kronecker {p q R : Type*} [Mul R]
    (A : Matrix p p R) (B : Matrix q q R) :
    rearrangement (A ⊗ₖ B) = vecMulVec A.vec B.vec := by
  ext ⟨j, i⟩ ⟨l, k⟩
  rfl

/-- Rearranging a finite sum of Kronecker products yields the sum of rank-one outer products of
their vectorizations. -/
theorem rearrangement_sum_kronecker {ι p q R : Type*} [AddCommMonoid R] [Mul R]
    (s : Finset ι) (Φ : ι → Matrix p p R) (Ψ : ι → Matrix q q R) :
    rearrangement (∑ j ∈ s, Φ j ⊗ₖ Ψ j) = ∑ j ∈ s, vecMulVec (Φ j).vec (Ψ j).vec := by
  rw [rearrangement_sum]
  refine Finset.sum_congr rfl fun j _ ↦ rearrangement_kronecker (Φ j) (Ψ j)

private lemma rank_sum_le {ι m n : Type*} [Fintype n] (s : Finset ι)
    (f : ι → Matrix m n ℝ) :
    (∑ j ∈ s, f j).rank ≤ ∑ j ∈ s, (f j).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- The algebraic rank of the rearrangement of a sum of `s.card` Kronecker products over `ℝ` is
at most `s.card`. -/
theorem rank_rearrangement_sum_kronecker_le {ι p q : Type*} [Fintype q]
    (s : Finset ι) (Φ : ι → Matrix p p ℝ) (Ψ : ι → Matrix q q ℝ) :
    (rearrangement (∑ j ∈ s, Φ j ⊗ₖ Ψ j)).rank ≤ s.card := by
  rw [rearrangement_sum_kronecker]
  calc (∑ j ∈ s, vecMulVec (Φ j).vec (Ψ j).vec).rank
      ≤ ∑ j ∈ s, (vecMulVec (Φ j).vec (Ψ j).vec).rank := rank_sum_le s _
    _ ≤ ∑ _j ∈ s, 1 := Finset.sum_le_sum fun j _ ↦ Matrix.rank_vecMulVec_le _ _
    _ = s.card := by simp

end KroneckerRearrangementRank

/-! ### 3. Kronecker Operator Norm, Trace Identity, and Square-Root Frobenius Bounds -/

section KroneckerAndSqrtNorms

private lemma pi_norm_prod_mul {p q : Type*} [Fintype p] [Fintype q]
    (u : p → ℝ) (v : q → ℝ) :
    ‖fun ij : p × q ↦ u ij.1 * v ij.2‖ = ‖u‖ * ‖v‖ := by
  rcases isEmpty_or_nonempty p with hp | hp
  · have : IsEmpty (p × q) := inferInstance
    rw [Subsingleton.elim (fun ij : p × q ↦ u ij.1 * v ij.2) 0,
      Subsingleton.elim u 0, norm_zero, norm_zero, zero_mul]
  rcases isEmpty_or_nonempty q with hq | hq
  · have : IsEmpty (p × q) := inferInstance
    rw [Subsingleton.elim (fun ij : p × q ↦ u ij.1 * v ij.2) 0,
      Subsingleton.elim v 0, norm_zero, norm_zero, mul_zero]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mpr ?_
    rintro ⟨i, j⟩
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset p)
      (fun i ↦ ‖u i‖) Finset.univ_nonempty
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image (Finset.univ : Finset q)
      (fun j ↦ ‖v j‖) Finset.univ_nonempty
    have hu_le : ‖u‖ ≤ ‖u i₀‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
      hi₀ i (Finset.mem_univ i)
    have hv_le : ‖v‖ ≤ ‖v j₀‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦
      hj₀ j (Finset.mem_univ j)
    calc ‖u‖ * ‖v‖
        ≤ ‖u i₀‖ * ‖v j₀‖ := mul_le_mul hu_le hv_le (norm_nonneg _) (norm_nonneg _)
      _ = ‖u i₀ * v j₀‖ := (norm_mul _ _).symm
      _ ≤ ‖fun ij : p × q ↦ u ij.1 * v ij.2‖ :=
          norm_le_pi_norm (fun ij : p × q ↦ u ij.1 * v ij.2) (i₀, j₀)

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_kronecker_isHermitian {p q : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {P : Matrix p p ℝ} {Q : Matrix q q ℝ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    ‖P ⊗ₖ Q‖ = ‖P‖ * ‖Q‖ := by
  let U : Matrix p p ℝ := (hP.eigenvectorUnitary : Matrix p p ℝ)
  let V : Matrix q q ℝ := (hQ.eigenvectorUnitary : Matrix q q ℝ)
  have hPspec : P = U * diagonal hP.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hP.spectral_theorem
  have hQspec : Q = V * diagonal hQ.eigenvalues * Vᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hQ.spectral_theorem
  have hW_mem : U ⊗ₖ V ∈ unitaryGroup (p × q) ℝ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul]
    have hU : U * Uᴴ = 1 := by
      simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hP.eigenvectorUnitary
    have hV : V * Vᴴ = 1 := by
      simpa [V, star_eq_conjTranspose] using Unitary.coe_mul_star_self hQ.eigenvectorUnitary
    rw [hU, hV, one_kronecker_one]
  let W : unitaryGroup (p × q) ℝ := ⟨U ⊗ₖ V, hW_mem⟩
  have hPQ : P ⊗ₖ Q =
      (W : Matrix (p × q) (p × q) ℝ) *
        (diagonal hP.eigenvalues ⊗ₖ diagonal hQ.eigenvalues) *
        (star W : unitaryGroup (p × q) ℝ) := by
    conv_lhs => rw [hPspec, hQspec]
    rw [mul_kronecker_mul, mul_kronecker_mul, ← conjTranspose_kronecker]
    rfl
  rw [hPQ, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    diagonal_kronecker_diagonal, l2_opNorm_diagonal, pi_norm_prod_mul,
    hP.l2_opNorm_eq_norm_eigenvalues, hQ.l2_opNorm_eq_norm_eigenvalues]

open scoped Matrix.Norms.L2Operator in
/-- Multiplicativity of the Euclidean `ℓ²` operator norm under Kronecker products for arbitrary
real matrices. -/
theorem l2_opNorm_kronecker {p₁ p₂ q₁ q₂ : Type*}
    [Fintype p₁] [Fintype p₂] [DecidableEq p₂]
    [Fintype q₁] [Fintype q₂] [DecidableEq q₂]
    (A : Matrix p₁ p₂ ℝ) (B : Matrix q₁ q₂ ℝ) :
    ‖A ⊗ₖ B‖ = ‖A‖ * ‖B‖ := by
  refine (sq_eq_sq₀ (norm_nonneg (A ⊗ₖ B))
    (mul_nonneg (norm_nonneg A) (norm_nonneg B))).mp ?_
  rw [sq, sq, mul_mul_mul_comm, ← l2_opNorm_conjTranspose_mul_self (A ⊗ₖ B),
    ← l2_opNorm_conjTranspose_mul_self A, ← l2_opNorm_conjTranspose_mul_self B,
    conjTranspose_kronecker, ← mul_kronecker_mul]
  exact l2_opNorm_kronecker_isHermitian
    (isHermitian_conjTranspose_mul_self A) (isHermitian_conjTranspose_mul_self B)

/-- Bilinear trace representation for the rearrangement of `X.vec ⬝ᵥᵀ X.vec`:
`U.vec ⬝ᵥ (rearrangement (vecMulVec X.vec X.vec)) *ᵥ V.vec = (Xᵀ * Vᵀ * X * U).trace`. -/
theorem vec_dotProduct_rearrangement_vecMulVec_mulVec_vec {p q R : Type*}
    [Fintype p] [Fintype q] [NonUnitalCommSemiring R]
    (X : Matrix q p R) (U : Matrix p p R) (V : Matrix q q R) :
    U.vec ⬝ᵥ (rearrangement (vecMulVec X.vec X.vec)) *ᵥ V.vec =
      (Xᵀ * Vᵀ * X * U).trace := by
  simp only [dotProduct, mulVec, rearrangement_apply, vecMulVec_apply, vec,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ac_rfl

open scoped Matrix.Norms.Frobenius in
/-- Squared Frobenius norm of a symmetric square-root sandwich: for positive-semidefinite `S`,
`‖CFC.sqrt S * M * CFC.sqrt S‖_F ^ 2 = (S * Mᵀ * S * M).trace`. -/
theorem frobenius_norm_sq_sqrt_mul_mul_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (M : Matrix n n ℝ) :
    ‖CFC.sqrt S * M * CFC.sqrt S‖ ^ 2 = (S * Mᵀ * S * M).trace := by
  have hsqrt_tr : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, hsqrt_tr]
  calc _
      = (CFC.sqrt S * (Mᵀ * (CFC.sqrt S * CFC.sqrt S) * M * CFC.sqrt S)).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((Mᵀ * S * M * CFC.sqrt S) * CFC.sqrt S).trace := by
        rw [hsq, trace_mul_comm]
    _ = (Mᵀ * S * M * S).trace := by
        rw [Matrix.mul_assoc _ (CFC.sqrt S), hsq]
    _ = (S * Mᵀ * S * M).trace := by
        rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_col {r s : Type*} [Fintype r] [Fintype s]
    (M : Matrix r s ℝ) :
    ‖M‖ ^ 2 = ∑ j : s, ‖WithLp.toLp 2 (M.col j)‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, EuclideanSpace.norm_sq_eq, Matrix.col_apply]
  exact Finset.sum_comm

/-- Left operator-Frobenius submultiplicativity: `‖A * B‖_F ≤ ‖A‖_op * ‖B‖_F`. -/
theorem frobenius_norm_mul_le_l2_opNorm_mul_frobenius {m k n : Type*}
    [Fintype m] [Fintype k] [DecidableEq k] [Fintype n]
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖A * B‖) ≤
      (open scoped Matrix.Norms.L2Operator in ‖A‖) *
        (open scoped Matrix.Norms.Frobenius in ‖B‖) := by
  have hA_nn : 0 ≤ (open scoped Matrix.Norms.L2Operator in ‖A‖) := by
    open scoped Matrix.Norms.L2Operator in exact norm_nonneg A
  have hB_nn : 0 ≤ (open scoped Matrix.Norms.Frobenius in ‖B‖) := by
    open scoped Matrix.Norms.Frobenius in exact norm_nonneg B
  have hAB_nn : 0 ≤ (open scoped Matrix.Norms.Frobenius in ‖A * B‖) := by
    open scoped Matrix.Norms.Frobenius in exact norm_nonneg (A * B)
  refine (sq_le_sq₀ hAB_nn (mul_nonneg hA_nn hB_nn)).mp ?_
  rw [frobenius_norm_sq_eq_sum_col (A * B), mul_pow, frobenius_norm_sq_eq_sum_col B, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcol : (WithLp.toLp 2 ((A * B).col j) : EuclideanSpace ℝ m) =
      (EuclideanSpace.equiv m ℝ).symm (A *ᵥ WithLp.toLp 2 (B.col j)) := by
    ext i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, ← mul_pow]
  open scoped Matrix.Norms.L2Operator in
  exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (WithLp.toLp 2 (B.col j))) 2

/-- Right operator-Frobenius submultiplicativity: `‖A * B‖_F ≤ ‖A‖_F * ‖B‖_op`. -/
theorem frobenius_norm_mul_le_frobenius_mul_l2_opNorm {m k n : Type*}
    [Fintype m] [Fintype k] [Fintype n] [DecidableEq n]
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖A * B‖) ≤
      (open scoped Matrix.Norms.Frobenius in ‖A‖) *
        (open scoped Matrix.Norms.L2Operator in ‖B‖) := by
  classical
  have htr_op : (open scoped Matrix.Norms.L2Operator in ‖Bᵀ‖) =
      (open scoped Matrix.Norms.L2Operator in ‖B‖) := by
    open scoped Matrix.Norms.L2Operator in
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose B
  have h := frobenius_norm_mul_le_l2_opNorm_mul_frobenius Bᵀ Aᵀ
  rw [← transpose_mul, htr_op] at h
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobenius_norm_transpose, mul_comm] using h

open scoped Matrix.Norms.L2Operator in
/-- For a real positive-semidefinite matrix `S`, `‖CFC.sqrt S‖_op ^ 2 = ‖S‖_op`. -/
theorem l2_opNorm_sqrt_sq {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    ‖CFC.sqrt S‖ ^ 2 = ‖S‖ := by
  have hsqrt_herm : (CFC.sqrt S).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  rw [sq, ← l2_opNorm_conjTranspose_mul_self (CFC.sqrt S), hsqrt_herm.eq,
    CFC.sqrt_mul_sqrt_self S hS.nonneg]

/-- Frobenius bound for two-sided PSD square-root sandwiches:
`‖CFC.sqrt S * M * CFC.sqrt T‖_F ^ 2 ≤ ‖S‖_op * ‖M‖_F ^ 2 * ‖T‖_op`. -/
theorem frobenius_norm_sqrt_mul_mul_sqrt_le {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {S : Matrix m m ℝ} {T : Matrix n n ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef)
    (M : Matrix m n ℝ) :
    (open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt S * M * CFC.sqrt T‖ ^ 2) ≤
      (open scoped Matrix.Norms.L2Operator in ‖S‖) *
        (open scoped Matrix.Norms.Frobenius in ‖M‖ ^ 2) *
        (open scoped Matrix.Norms.L2Operator in ‖T‖) := by
  have h1 : (open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt S * M * CFC.sqrt T‖) ≤
      (open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt S * M‖) *
        (open scoped Matrix.Norms.L2Operator in ‖CFC.sqrt T‖) :=
    frobenius_norm_mul_le_frobenius_mul_l2_opNorm (CFC.sqrt S * M) (CFC.sqrt T)
  have h2 : (open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt S * M‖) ≤
      (open scoped Matrix.Norms.L2Operator in ‖CFC.sqrt S‖) *
        (open scoped Matrix.Norms.Frobenius in ‖M‖) :=
    frobenius_norm_mul_le_l2_opNorm_mul_frobenius (CFC.sqrt S) M
  have hT_nn : 0 ≤ (open scoped Matrix.Norms.L2Operator in ‖CFC.sqrt T‖) := by
    open scoped Matrix.Norms.L2Operator in exact norm_nonneg (CFC.sqrt T)
  have h_lin : (open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt S * M * CFC.sqrt T‖) ≤
      (open scoped Matrix.Norms.L2Operator in ‖CFC.sqrt S‖) *
        (open scoped Matrix.Norms.Frobenius in ‖M‖) *
        (open scoped Matrix.Norms.L2Operator in ‖CFC.sqrt T‖) :=
    h1.trans (mul_le_mul_of_nonneg_right h2 hT_nn)
  have h_lhs_nn : 0 ≤ (open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt S * M * CFC.sqrt T‖) := by
    open scoped Matrix.Norms.Frobenius in exact norm_nonneg _
  have h_sq := pow_le_pow_left₀ h_lhs_nn h_lin 2
  rw [mul_pow, mul_pow, l2_opNorm_sqrt_sq hS, l2_opNorm_sqrt_sq hT] at h_sq
  exact h_sq

end KroneckerAndSqrtNorms

/-! ### 4. Operator Effective Rank -/

section OpEffectiveRank

open scoped Matrix.Norms.L2Operator

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The operator effective rank `r(M) = Tr(M) / ‖M‖_op` of a square real matrix `M`
(evaluating to `0` when `M = 0` by real division convention). -/
noncomputable def opEffectiveRank (M : Matrix m m ℝ) : ℝ :=
  M.trace / ‖M‖

/-- Definitional formula for `opEffectiveRank`. -/
theorem opEffectiveRank_def (M : Matrix m m ℝ) :
    opEffectiveRank M = M.trace / ‖M‖ :=
  rfl

/-- The operator effective rank of the zero matrix is `0`. -/
@[simp, grind =]
theorem opEffectiveRank_zero : opEffectiveRank (0 : Matrix m m ℝ) = 0 := by
  simp [opEffectiveRank_def]

/-- The operator effective rank of a real positive-semidefinite matrix is nonnegative. -/
theorem opEffectiveRank_nonneg {M : Matrix m m ℝ} (hM : M.PosSemidef) :
    0 ≤ opEffectiveRank M :=
  div_nonneg hM.trace_nonneg (norm_nonneg M)

/-- Every nonzero real positive-semidefinite matrix has operator effective rank at least `1`. -/
theorem one_le_opEffectiveRank {M : Matrix m m ℝ} (hM : M.PosSemidef) (hM0 : M ≠ 0) :
    1 ≤ opEffectiveRank M := by
  rw [opEffectiveRank_def, one_le_div (norm_pos_iff.mpr hM0)]
  exact hM.l2_opNorm_le_trace

/-- Multiplying `opEffectiveRank M` by `‖M‖_op` recovers `M.trace` whenever `M ≠ 0`. -/
theorem opEffectiveRank_mul_l2_opNorm {M : Matrix m m ℝ} (hM0 : M ≠ 0) :
    opEffectiveRank M * ‖M‖ = M.trace :=
  div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hM0)

/-- The operator effective rank is multiplicative under Kronecker products. -/
theorem opEffectiveRank_kronecker {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (A : Matrix p p ℝ) (B : Matrix q q ℝ) :
    opEffectiveRank (A ⊗ₖ B) = opEffectiveRank A * opEffectiveRank B := by
  rw [opEffectiveRank_def, opEffectiveRank_def, opEffectiveRank_def,
    trace_kronecker, l2_opNorm_kronecker, div_mul_div_comm]

end OpEffectiveRank

/-! ### 5. Sample Covariance and Variational Supremum for Operator Norm -/

section SampleCovAndSup

open scoped Matrix.Norms.Frobenius

/-- The uncentered empirical sample covariance matrix `n⁻¹ • ∑ i : Fin n, X i ⬝ᵥᵀ X i` of a
finite sample `X : Fin n → d → ℝ`. -/
noncomputable def sampleCov {d : Type*} {n : ℕ} (X : Fin n → d → ℝ) : Matrix d d ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i) (X i)

/-- Definitional formula for `sampleCov`. -/
theorem sampleCov_def {d : Type*} {n : ℕ} (X : Fin n → d → ℝ) :
    sampleCov X = (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.vecMulVec (X i) (X i) :=
  rfl

/-- Entrywise evaluation of `sampleCov`. -/
@[simp]
theorem sampleCov_apply {d : Type*} {n : ℕ} (X : Fin n → d → ℝ) (k l : d) :
    sampleCov X k l = (n : ℝ)⁻¹ * ∑ i : Fin n, X i k * X i l := by
  simp [sampleCov_def, Matrix.sum_apply, vecMulVec_apply]

private lemma frobenius_norm_eq_norm_toLp_vec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ = ‖WithLp.toLp 2 A.vec‖ := by
  rw [frobenius_norm_def, PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [Matrix.vec]

private lemma vec_dotProduct_mulVec_eq_inner_toEuclideanLin {p q : Type*}
    [Fintype p] [Fintype q] [DecidableEq q]
    (M : Matrix (p × p) (q × q) ℝ) (u : EuclideanSpace ℝ (p × p))
    (v : EuclideanSpace ℝ (q × q)) :
    u.ofLp ⬝ᵥ M *ᵥ v.ofLp = ⟪u, M.toEuclideanLin v⟫_ℝ := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [inner, mul_comm]

/-- Variational characterization of the `ℓ²` operator norm of `M : Matrix (p × p) (q × q) ℝ` as
the supremum of `U.vec ⬝ᵥ M *ᵥ V.vec` over unit-Frobenius matrices `U : Matrix p p ℝ` and
`V : Matrix q q ℝ`. -/
theorem l2_opNorm_eq_sSup_vec_dotProduct {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq q] [Nonempty p] [Nonempty q] (M : Matrix (p × p) (q × q) ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖M‖) = sSup { r : ℝ | ∃ (U : Matrix p p ℝ)
      (V : Matrix q q ℝ), ‖U‖ = 1 ∧ ‖V‖ = 1 ∧ r = U.vec ⬝ᵥ M *ᵥ V.vec } := by
  classical
  let S : Set ℝ := { r : ℝ | ∃ (U : Matrix p p ℝ) (V : Matrix q q ℝ),
    ‖U‖ = 1 ∧ ‖V‖ = 1 ∧ r = U.vec ⬝ᵥ M *ᵥ V.vec }
  have hupper : ∀ r ∈ S, r ≤ (open scoped Matrix.Norms.L2Operator in ‖M‖) := by
    rintro r ⟨U, V, hU, hV, rfl⟩
    let u : EuclideanSpace ℝ (p × p) := WithLp.toLp 2 U.vec
    let v : EuclideanSpace ℝ (q × q) := WithLp.toLp 2 V.vec
    let Mv : EuclideanSpace ℝ (p × p) := (EuclideanSpace.equiv (p × p) ℝ).symm (M *ᵥ v)
    have hu : ‖u‖ = 1 := by rw [← frobenius_norm_eq_norm_toLp_vec U, hU]
    have hv : ‖v‖ = 1 := by rw [← frobenius_norm_eq_norm_toLp_vec V, hV]
    have hinner : U.vec ⬝ᵥ M *ᵥ V.vec = ⟪u, Mv⟫_ℝ := by
      rw [PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [inner, mul_comm]
      rfl
    have hop : ‖Mv‖ ≤ (open scoped Matrix.Norms.L2Operator in ‖M‖) * ‖v‖ := by
      open scoped Matrix.Norms.L2Operator in exact M.l2_opNorm_mulVec v
    calc U.vec ⬝ᵥ M *ᵥ V.vec
        = ⟪u, Mv⟫_ℝ := hinner
      _ ≤ ‖u‖ * ‖Mv‖ := real_inner_le_norm u Mv
      _ ≤ ‖u‖ * ((open scoped Matrix.Norms.L2Operator in ‖M‖) * ‖v‖) :=
          mul_le_mul_of_nonneg_left hop (norm_nonneg u)
      _ = (open scoped Matrix.Norms.L2Operator in ‖M‖) := by rw [hu, hv, one_mul, mul_one]
  have hmem : (open scoped Matrix.Norms.L2Operator in ‖M‖) ∈ S := by
    obtain ⟨v, hv, -, hMv⟩ := M.exists_unit_eigenvector_conjTranspose_mul_self
    let V : Matrix q q ℝ := Matrix.of fun k l ↦ v.ofLp (l, k)
    have hV_vec : V.vec = v.ofLp := rfl
    have hV : ‖V‖ = 1 := by
      rw [frobenius_norm_eq_norm_toLp_vec, hV_vec, WithLp.toLp_ofLp, hv]
    by_cases hM0 : (open scoped Matrix.Norms.L2Operator in ‖M‖) = 0
    · obtain ⟨i₀⟩ := ‹Nonempty p›
      let U : Matrix p p ℝ := Matrix.single i₀ i₀ 1
      have hU : ‖U‖ = 1 := by
        rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
        have hsum : ∑ i : p, ∑ j : p, ‖U i j‖ ^ (2 : ℝ) = 1 := by
          rw [Finset.sum_eq_single i₀]
          · simp [U, Matrix.single_apply]
          · intro b _ hb
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp [U, hb.symm]
          · intro hi₀
            exact absurd (Finset.mem_univ i₀) hi₀
        rw [hsum, Real.sqrt_one]
      have hMv0 : M.toEuclideanLin v = 0 := norm_eq_zero.mp (hMv.trans hM0)
      have hmul0 : M *ᵥ V.vec = 0 := by
        rw [hV_vec]
        exact congrArg WithLp.ofLp hMv0
      refine ⟨U, V, hU, hV, ?_⟩
      rw [hM0, hmul0, dotProduct_zero]
    · have hop_nn : 0 ≤ (open scoped Matrix.Norms.L2Operator in ‖M‖) := by
        have h1 : ‖M.toEuclideanLin v‖ ≤ (open scoped Matrix.Norms.L2Operator in ‖M‖) * ‖v‖ := by
          open scoped Matrix.Norms.L2Operator in exact M.l2_opNorm_mulVec v
        rw [hv, mul_one] at h1
        exact (norm_nonneg _).trans h1
      have hMpos : 0 < (open scoped Matrix.Norms.L2Operator in ‖M‖) :=
        lt_of_le_of_ne hop_nn (Ne.symm hM0)
      let w : EuclideanSpace ℝ (p × p) :=
        (open scoped Matrix.Norms.L2Operator in ‖M‖)⁻¹ • M.toEuclideanLin v
      have hw : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hMpos, hMv, inv_mul_cancel₀ hM0]
      let U : Matrix p p ℝ := Matrix.of fun i j ↦ w.ofLp (j, i)
      have hU_vec : U.vec = w.ofLp := rfl
      have hU : ‖U‖ = 1 := by
        rw [frobenius_norm_eq_norm_toLp_vec, hU_vec, WithLp.toLp_ofLp, hw]
      refine ⟨U, V, hU, hV, ?_⟩
      rw [hU_vec, hV_vec, vec_dotProduct_mulVec_eq_inner_toEuclideanLin]
      rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hMv, sq, ← mul_assoc,
        inv_mul_cancel₀ hM0, one_mul]
  exact (IsGreatest.csSup_eq ⟨hmem, hupper⟩).symm

end SampleCovAndSup

section RearrangementRepresentation

open scoped Matrix.Norms.Frobenius

private noncomputable def rearrangementQuadCLM {p q : Type*} [Fintype p] [Fintype q]
    (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    Matrix (p × q) (p × q) ℝ →L[ℝ] ℝ :=
  let L : Matrix (p × q) (p × q) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ U.vec ⬝ᵥ (rearrangement M) *ᵥ V.vec
      map_add' := fun M₁ M₂ ↦ by
        rw [rearrangement_add, Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by
        simp only [rearrangement_smul, dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }
  { toLinearMap := L
    cont := LinearMap.continuous_of_finiteDimensional L }

/-- Pointwise bilinear trace identity for the rearranged centered sample covariance matrix
`sampleCov (fun i ↦ (X i).vec) - Sigma`. -/
theorem vec_dotProduct_rearrangement_sampleCov_sub_mulVec_vec
    {Ω p q : Type*} [MeasurableSpace Ω] [Fintype p] [Fintype q]
    {P : Measure Ω} {X₀ : Ω → Matrix q p ℝ}
    (hX₀ : ∀ a b : p × q, Integrable (fun ω ↦ (X₀ ω).vec a * (X₀ ω).vec b) P)
    {Sigma : Matrix (p × q) (p × q) ℝ}
    (hSigma : ∀ a b : p × q, Sigma a b = ∫ ω, (X₀ ω).vec a * (X₀ ω).vec b ∂P)
    {n : ℕ} (X : Fin n → Matrix q p ℝ)
    (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    U.vec ⬝ᵥ (rearrangement (sampleCov (fun i ↦ (X i).vec) - Sigma)) *ᵥ V.vec =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, ((X i)ᵀ * Vᵀ * X i * U).trace) -
        ∫ ω, ((X₀ ω)ᵀ * Vᵀ * X₀ ω * U).trace ∂P := by
  let L := rearrangementQuadCLM U V
  have hL : ∀ M : Matrix (p × q) (p × q) ℝ,
      L M = U.vec ⬝ᵥ (rearrangement M) *ᵥ V.vec := fun _ ↦ rfl
  rw [← hL, map_sub]
  have hsample :
      L (sampleCov (fun i ↦ (X i).vec)) =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((X i)ᵀ * Vᵀ * X i * U).trace := by
    rw [sampleCov_def, map_smul, smul_eq_mul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hL]
    exact vec_dotProduct_rearrangement_vecMulVec_mulVec_vec (X i) U V
  have hpop : L Sigma = ∫ ω, ((X₀ ω)ᵀ * Vᵀ * X₀ ω * U).trace ∂P := by
    have hcoeff : ∀ (a : p × p) (b : q × q),
        U.vec a * rearrangement Sigma a b * V.vec b =
          ∫ ω, U.vec a * rearrangement (Matrix.vecMulVec (X₀ ω).vec (X₀ ω).vec) a b *
            V.vec b ∂P := fun a b ↦ by
      rw [rearrangement_apply Sigma a.2 a.1 b.2 b.1, hSigma]
      simp_rw [rearrangement_apply _ a.2 a.1 b.2 b.1, vecMulVec_apply]
      rw [← integral_const_mul, ← integral_mul_const]
    have hint_ab : ∀ (a : p × p) (b : q × q),
        Integrable (fun ω ↦ U.vec a * rearrangement (Matrix.vecMulVec (X₀ ω).vec (X₀ ω).vec) a b *
          V.vec b) P := fun a b ↦ by
      simp_rw [rearrangement_apply _ a.2 a.1 b.2 b.1, vecMulVec_apply]
      exact ((hX₀ _ _).const_mul _).mul_const _
    have htrace_eq : ∀ ω, ((X₀ ω)ᵀ * Vᵀ * X₀ ω * U).trace =
        ∑ a : p × p, ∑ b : q × q,
          U.vec a * rearrangement (Matrix.vecMulVec (X₀ ω).vec (X₀ ω).vec) a b *
            V.vec b := fun ω ↦ by
      rw [← vec_dotProduct_rearrangement_vecMulVec_mulVec_vec (X₀ ω) U V]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    calc L Sigma
        = ∑ a : p × p, ∑ b : q × q, U.vec a * rearrangement Sigma a b * V.vec b := by
            simp only [hL, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      _ = ∑ a : p × p, ∑ b : q × q,
            ∫ ω, U.vec a * rearrangement (Matrix.vecMulVec (X₀ ω).vec (X₀ ω).vec) a b *
              V.vec b ∂P := by
            simp_rw [hcoeff]
      _ = ∑ a : p × p, ∫ ω, ∑ b : q × q,
            U.vec a * rearrangement (Matrix.vecMulVec (X₀ ω).vec (X₀ ω).vec) a b *
              V.vec b ∂P := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← integral_finsetSum Finset.univ fun b _ ↦ hint_ab a b]
      _ = ∫ ω, ∑ a : p × p, ∑ b : q × q,
            U.vec a * rearrangement (Matrix.vecMulVec (X₀ ω).vec (X₀ ω).vec) a b *
              V.vec b ∂P := by
            rw [← integral_finsetSum Finset.univ fun a _ ↦
              integrable_finsetSum Finset.univ fun b _ ↦ hint_ab a b]
      _ = ∫ ω, ((X₀ ω)ᵀ * Vᵀ * X₀ ω * U).trace ∂P := by
            simp_rw [htrace_eq]
  rw [hsample, hpop]

/-- **Lemma 4.1:** Variational representation of the `ℓ²`
operator norm `‖rearrangement (sampleCov (fun i ↦ (X i).vec) - Sigma)‖` as the
supremum over unit-Frobenius matrices `U : Matrix p p ℝ` and `V : Matrix q q ℝ`. -/
theorem l2_opNorm_rearrangement_sampleCov_sub_eq_sSup
    {Ω p q : Type*} [MeasurableSpace Ω] [Fintype p] [Fintype q] [DecidableEq q]
    [Nonempty p] [Nonempty q]
    {P : Measure Ω} {X₀ : Ω → Matrix q p ℝ}
    (hX₀ : ∀ a b : p × q, Integrable (fun ω ↦ (X₀ ω).vec a * (X₀ ω).vec b) P)
    {Sigma : Matrix (p × q) (p × q) ℝ}
    (hSigma : ∀ a b : p × q, Sigma a b = ∫ ω, (X₀ ω).vec a * (X₀ ω).vec b ∂P)
    {n : ℕ} (X : Fin n → Matrix q p ℝ) :
    (open scoped Matrix.Norms.L2Operator in
      ‖rearrangement (sampleCov (fun i ↦ (X i).vec) - Sigma)‖) =
      sSup { r : ℝ | ∃ (U : Matrix p p ℝ) (V : Matrix q q ℝ),
        ‖U‖ = 1 ∧ ‖V‖ = 1 ∧
        r = ((n : ℝ)⁻¹ * ∑ i : Fin n, ((X i)ᵀ * Vᵀ * X i * U).trace) -
            ∫ ω, ((X₀ ω)ᵀ * Vᵀ * X₀ ω * U).trace ∂P } := by
  rw [l2_opNorm_eq_sSup_vec_dotProduct]
  congr 1
  ext r
  simp_rw [vec_dotProduct_rearrangement_sampleCov_sub_mulVec_vec hX₀ hSigma X]

end RearrangementRepresentation

end Papers.arxiv_2402_10032
