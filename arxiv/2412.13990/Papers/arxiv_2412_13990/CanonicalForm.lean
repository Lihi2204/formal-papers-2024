module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Alimisis, Bart Vandereycken, "A
   geodesic convexity-like structure for the polar decomposition of a square matrix",
   arXiv:2412.13990, https://arxiv.org/abs/2412.13990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13990.OrthogonalGeometry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Real Orthogonal Canonical Form Blocks

This module defines the $2 \times 2$ planar rotation and skew-symmetric generator blocks
$R(\theta)$ and $J(\theta)$ and the block-diagonal canonical data `OrthBlockData n` for an
orthogonal matrix $Q = P D P^T \in \mathbb{O}(n)$ from Section 3 of Alimisis and Vandereycken
(`arXiv:2412.13990`).

## Main declarations

* `Papers.arxiv_2412_13990.rot2Block`, `Papers.arxiv_2412_13990.skew2Block`: $2 \times 2$
  planar rotation and skew-symmetric generator blocks.
* `Papers.arxiv_2412_13990.BlockIdx`, `Papers.arxiv_2412_13990.OrthBlockData`: block-diagonal
  canonical data `(n₀, n_pi, m, e, r)` for an orthogonal matrix with $n_0$ blocks $[1]$, $n_\pi$
  blocks $[-1]$, and $m$ $2 \times 2$ rotation blocks $R(r_k)$ ($0 < r_k < \pi$).
* `Papers.arxiv_2412_13990.OrthBlockData.exp_logBlockDiag_of_n_pi_eq_zero`: exponential of the
  canonical skew-symmetric block-diagonal logarithm recovers $D$ when $n_\pi = 0$.
* `Papers.arxiv_2412_13990.OrthBlockData.frobenius_norm_sq_logBlockDiag`: Frobenius norm squared
  of the canonical block-diagonal logarithm equals $2 \sum_k r_k^2$.

## Source correspondence

* `main.tex` Section 3: canonical block form $Q = P D P^T$
  at lines 206–234.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_13990

/-! ### 1. Planar $2 \times 2$ Rotation and Skew-Symmetric Generator Blocks -/

section PlanarBlocks

/-- Planar $2 \times 2$ rotation matrix
$\begin{bmatrix} \cos r & -\sin r \\ \sin r & \cos r \end{bmatrix}$. -/
noncomputable def rot2Block (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos r, -Real.sin r], ![Real.sin r, Real.cos r]]

/-- Planar $2 \times 2$ skew-symmetric generator
$\begin{bmatrix} 0 & -r \\ r & 0 \end{bmatrix}$. -/
def skew2Block (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -r], ![r, 0]]

/-- Entrywise evaluation of `rot2Block r`. -/
@[simp]
theorem rot2Block_apply (r : ℝ) (i j : Fin 2) :
    rot2Block r i j = ![![Real.cos r, -Real.sin r], ![Real.sin r, Real.cos r]] i j :=
  rfl

/-- Entrywise evaluation of `skew2Block r`. -/
@[simp]
theorem skew2Block_apply (r : ℝ) (i j : Fin 2) :
    skew2Block r i j = ![![0, -r], ![r, 0]] i j :=
  rfl

/-- `rot2Block 0 = 1`. -/
@[simp]
theorem rot2Block_zero : rot2Block 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `rot2Block π = -1`. -/
@[simp]
theorem rot2Block_pi : rot2Block Real.pi = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Transpose of `rot2Block r` is `rot2Block (-r)`. -/
@[simp]
theorem transpose_rot2Block (r : ℝ) : (rot2Block r)ᵀ = rot2Block (-r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `rot2Block` is a group homomorphism from `(ℝ, +)` to $2 \times 2$ matrices. -/
theorem rot2Block_add (r s : ℝ) : rot2Block (r + s) = rot2Block r * rot2Block s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- `rot2Block r` is orthogonal for every `r : ℝ`. -/
theorem rot2Block_mem_orthogonalGroup (r : ℝ) :
    rot2Block r ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, transpose_rot2Block, ← rot2Block_add, add_neg_cancel,
    rot2Block_zero]

/-- Determinant of `rot2Block r` is `1`. -/
@[simp]
theorem det_rot2Block (r : ℝ) : (rot2Block r).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rot2Block_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [Real.sin_sq_add_cos_sq r]

/-- `skew2Block r` is skew-symmetric. -/
@[simp]
theorem transpose_skew2Block (r : ℝ) : (skew2Block r)ᵀ = -skew2Block r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Decomposition `rot2Block r = Real.cos r • 1 + Real.sin r • skew2Block 1`. -/
theorem rot2Block_eq_cos_smul_one_add_sin_smul (r : ℝ) :
    rot2Block r = Real.cos r • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin r • skew2Block 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Product `rot2Block r * skew2Block 1`. -/
theorem rot2Block_mul_skew2Block_one (r : ℝ) :
    rot2Block r * skew2Block 1 =
      (-Real.sin r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.cos r • skew2Block 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Scalar linearity of `skew2Block`. -/
theorem skew2Block_eq_smul_one (r : ℝ) : skew2Block r = r • skew2Block 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Matrix exponential of `skew2Block r` is `rot2Block r`. -/
@[simp]
theorem exp_skew2Block (r : ℝ) : NormedSpace.exp (skew2Block r) = rot2Block r := by
  let f : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ NormedSpace.exp (t • (-skew2Block r)) * rot2Block (t * r)
  have hrot_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ rot2Block (s * r))
      (rot2Block (t * r) * skew2Block r) t := by
    intro t
    have hmul : HasDerivAt (fun s : ℝ ↦ s * r) r t := by
      simpa using (hasDerivAt_id t).mul_const r
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s * r)) (-Real.sin (t * r) * r) t :=
      hmul.cos
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s * r)) (Real.cos (t * r) * r) t :=
      hmul.sin
    have hsum : HasDerivAt
        (fun s : ℝ ↦ Real.cos (s * r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          Real.sin (s * r) • skew2Block 1)
        ((-Real.sin (t * r) * r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (Real.cos (t * r) * r) • skew2Block 1) t :=
      (hcos.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add (hsin.smul_const (skew2Block 1))
    have heq_fn : (fun s : ℝ ↦ rot2Block (s * r)) =
        (fun s : ℝ ↦ Real.cos (s * r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          Real.sin (s * r) • skew2Block 1) :=
      funext fun s ↦ rot2Block_eq_cos_smul_one_add_sin_smul (s * r)
    rw [heq_fn]
    convert hsum using 1
    rw [skew2Block_eq_smul_one r, Matrix.mul_smul, rot2Block_mul_skew2Block_one, smul_add,
      smul_smul, smul_smul, mul_comm r (-Real.sin (t * r)), mul_comm r (Real.cos (t * r))]
  have hentry : ∀ (i j : Fin 2) (g : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (g' : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ),
      HasDerivAt g g' t → HasDerivAt (fun s : ℝ ↦ g s i j) (g' i j) t := by
    intro i j g g' t hg
    let evalIJ : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
      ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) i)).toContinuousLinearMap
    exact evalIJ.hasFDerivAt.comp_hasDerivAt t hg
  have hf_const : f 1 = f 0 := by
    ext i j
    have hij : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f s i j) 0 t := by
      intro t
      have hsum : HasDerivAt
          (fun s : ℝ ↦ ∑ k : Fin 2,
            NormedSpace.exp (s • (-skew2Block r)) i k * rot2Block (s * r) k j)
          (∑ k : Fin 2,
            ((NormedSpace.exp (t • (-skew2Block r)) * (-skew2Block r)) i k *
              rot2Block (t * r) k j +
              NormedSpace.exp (t • (-skew2Block r)) i k *
                (rot2Block (t * r) * skew2Block r) k j)) t := by
        simp_rw [Fin.sum_univ_two]
        exact ((hentry i 0 _ _ t (hasDerivAt_exp_smul_const (-skew2Block r) t)).mul
            (hentry 0 j _ _ t (hrot_deriv t))).add
          ((hentry i 1 _ _ t (hasDerivAt_exp_smul_const (-skew2Block r) t)).mul
            (hentry 1 j _ _ t (hrot_deriv t)))
      have hcomm_rot : rot2Block (t * r) * skew2Block r = skew2Block r * rot2Block (t * r) := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      have hzero :
          (∑ k : Fin 2,
            ((NormedSpace.exp (t • (-skew2Block r)) * (-skew2Block r)) i k *
              rot2Block (t * r) k j +
              NormedSpace.exp (t • (-skew2Block r)) i k *
                (rot2Block (t * r) * skew2Block r) k j)) = 0 := by
        rw [Finset.sum_add_distrib]
        change (NormedSpace.exp (t • (-skew2Block r)) * (-skew2Block r) * rot2Block (t * r)) i j +
          (NormedSpace.exp (t • (-skew2Block r)) * (rot2Block (t * r) * skew2Block r)) i j = 0
        rw [hcomm_rot, ← Matrix.add_apply, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc,
          neg_add_cancel, Matrix.zero_apply]
      rw [hzero] at hsum
      exact hsum
    have hdiff : Differentiable ℝ (fun s : ℝ ↦ f s i j) := fun t ↦ (hij t).differentiableAt
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope (fun s : ℝ ↦ f s i j) zero_lt_one
      hdiff.continuous.continuousOn hdiff.differentiableOn
    rw [(hij c).deriv, sub_zero, div_one] at hc
    exact sub_eq_zero.mp hc.symm
  simp only [f, zero_smul, NormedSpace.exp_zero, zero_mul, rot2Block_zero,
    one_smul, one_mul] at hf_const
  calc
    NormedSpace.exp (skew2Block r)
      = NormedSpace.exp (skew2Block r) *
          (NormedSpace.exp (-skew2Block r) * rot2Block r) := by rw [hf_const, Matrix.mul_one]
    _ = (NormedSpace.exp (skew2Block r) * NormedSpace.exp (-skew2Block r)) * rot2Block r := by
        rw [Matrix.mul_assoc]
    _ = rot2Block r := by
        have hcomm : Commute (skew2Block r) (-skew2Block r) := Commute.neg_right rfl
        rw [← Matrix.exp_add_of_commute (skew2Block r) (-skew2Block r) hcomm,
          add_neg_cancel, NormedSpace.exp_zero, Matrix.one_mul]

/-- Skew-symmetric part of `rot2Block r` is `skew2Block (Real.sin r)`. -/
@[simp]
theorem skewPart_rot2Block (r : ℝ) : skewPart (rot2Block r) = skew2Block (Real.sin r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewPart_def] <;> ring

/-- Squared Frobenius norm of `skew2Block r` is `2 * r ^ 2`. -/
@[simp]
theorem frobenius_norm_sq_skew2Block (r : ℝ) : ‖skew2Block r‖ ^ 2 = 2 * r ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp
  ring

/-- Euclidean spectral norm of `skew2Block r` is `|r|`. -/
@[simp]
theorem l2_opNorm_skew2Block (r : ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖skew2Block r‖) = |r| := by
  let L := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2)).trans
    LinearMap.toContinuousLinearMap
  have h1_mul : (skew2Block 1)ᴴ * skew2Block 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Fin.sum_univ_two]
  have h1_norm : ‖L (skew2Block 1)‖ = 1 := by
    have hsq : ‖L (skew2Block 1)‖ ^ 2 = 1 ^ 2 := by
      open scoped Matrix.Norms.L2Operator in
      have h2 := Matrix.l2_opNorm_conjTranspose_mul_self (skew2Block 1)
      rw [h1_mul, norm_one, Matrix.l2_opNorm_def] at h2
      rw [sq, ← h2, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  rw [Matrix.l2_opNorm_def]
  change ‖L (skew2Block r)‖ = |r|
  rw [skew2Block_eq_smul_one r, map_smul, norm_smul, h1_norm, mul_one, Real.norm_eq_abs]

end PlanarBlocks

/-! ### 2. Block-Diagonal Canonical Form of Orthogonal Matrices -/

section CanonicalForm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real block-diagonal canonical form parameters `(n₀, n_pi, m, equiv, angles)` for an
orthogonal matrix in $\mathbb{O}(n)$, with $n_0$ blocks $[1]$, $n_\pi$ blocks $[-1]$, and $m$
planar $2 \times 2$ rotation blocks $R(r_k)$ with $r_k \in (0, \pi)$. -/
structure OrthBlockData (n : Type*) where
  /-- Multiplicity $n_0$ of the eigenvalue $+1$. -/
  n₀ : ℕ
  /-- Multiplicity $n_\pi$ of the eigenvalue $-1$. -/
  n_pi : ℕ
  /-- Number $m$ of conjugate planar rotation pairs $R(r_k)$ with $r_k \in (0, \pi)$. -/
  m : ℕ
  /-- Orthogonal block basis index equivalence into `n`. -/
  equiv : (Fin n₀ ⊕ Fin n_pi) ⊕ ((_ : Fin m) × Fin 2) ≃ n
  /-- Principal rotation angles $r_k \in (0, \pi)$ for each $2 \times 2$ block. -/
  angles : Fin m → ℝ
  angles_pos : ∀ k, 0 < angles k
  angles_lt_pi : ∀ k, angles k < Real.pi

/-- The block-diagonal orthogonal matrix $D$ associated with `D : OrthBlockData n`. -/
noncomputable def OrthBlockData.blockDiag (D : OrthBlockData n) : Matrix n n ℝ :=
  Matrix.reindex D.equiv D.equiv
    (Matrix.fromBlocks
      (Matrix.fromBlocks (1 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0
        (-1 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ))
      0 0
      (Matrix.blockDiagonal' fun k : Fin D.m ↦ rot2Block (D.angles k)))

/-- The block-diagonal skew-symmetric logarithm $\log_m(D)$ when `D.n_pi = 0`. -/
noncomputable def OrthBlockData.logBlockDiag (D : OrthBlockData n) : Matrix n n ℝ :=
  Matrix.reindex D.equiv D.equiv
    (Matrix.fromBlocks
      (Matrix.fromBlocks (0 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0
        (0 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ))
      0 0
      (Matrix.blockDiagonal' fun k : Fin D.m ↦ skew2Block (D.angles k)))

omit [Fintype n] [DecidableEq n] in
/-- Definitional expansion of `OrthBlockData.blockDiag`. -/
theorem OrthBlockData.blockDiag_def (D : OrthBlockData n) :
    D.blockDiag =
      Matrix.reindex D.equiv D.equiv
        (Matrix.fromBlocks
          (Matrix.fromBlocks (1 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0
            (-1 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ))
          0 0
          (Matrix.blockDiagonal' fun k : Fin D.m ↦ rot2Block (D.angles k))) :=
  rfl

omit [Fintype n] [DecidableEq n] in
/-- Definitional expansion of `OrthBlockData.logBlockDiag`. -/
theorem OrthBlockData.logBlockDiag_def (D : OrthBlockData n) :
    D.logBlockDiag =
      Matrix.reindex D.equiv D.equiv
        (Matrix.fromBlocks
          (Matrix.fromBlocks (0 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0
            (0 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ))
          0 0
          (Matrix.blockDiagonal' fun k : Fin D.m ↦ skew2Block (D.angles k))) :=
  rfl

/-- Signed rotation angle tuple $\phi = (r_1, \dots, r_n)$ in $(-\pi, \pi]^n$: `0` on `Fin n₀`,
`π` on `Fin n_pi`, and `(r_k, -r_k)` on each $2 \times 2$ rotation block. -/
noncomputable def OrthBlockData.signedAngles (D : OrthBlockData n) :
    (Fin D.n₀ ⊕ Fin D.n_pi) ⊕ ((_ : Fin D.m) × Fin 2) → ℝ
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr _) => Real.pi
  | Sum.inr ⟨k, ⟨0, _⟩⟩ => D.angles k
  | Sum.inr ⟨k, ⟨1, _⟩⟩ => -D.angles k

omit [Fintype n] [DecidableEq n] in
/-- Evaluation of `OrthBlockData.signedAngles` on `Sum.inl (Sum.inl i₀)`. -/
@[simp]
theorem OrthBlockData.signedAngles_inl_inl (D : OrthBlockData n) (i₀ : Fin D.n₀) :
    D.signedAngles (Sum.inl (Sum.inl i₀)) = 0 :=
  rfl

omit [Fintype n] [DecidableEq n] in
/-- Evaluation of `OrthBlockData.signedAngles` on `Sum.inl (Sum.inr ipi)`. -/
@[simp]
theorem OrthBlockData.signedAngles_inl_inr (D : OrthBlockData n) (ipi : Fin D.n_pi) :
    D.signedAngles (Sum.inl (Sum.inr ipi)) = Real.pi :=
  rfl

omit [Fintype n] [DecidableEq n] in
/-- Evaluation of `OrthBlockData.signedAngles` on `Sum.inr ⟨k, 0⟩`. -/
@[simp]
theorem OrthBlockData.signedAngles_inr_zero (D : OrthBlockData n) (k : Fin D.m) :
    D.signedAngles (Sum.inr ⟨k, 0⟩) = D.angles k :=
  rfl

omit [Fintype n] [DecidableEq n] in
/-- Evaluation of `OrthBlockData.signedAngles` on `Sum.inr ⟨k, 1⟩`. -/
@[simp]
theorem OrthBlockData.signedAngles_inr_one (D : OrthBlockData n) (k : Fin D.m) :
    D.signedAngles (Sum.inr ⟨k, 1⟩) = -D.angles k :=
  rfl

/-- Maximum absolute rotation angle $|r|_{\max}$ of `D : OrthBlockData n` (`0` when `n` is
empty). -/
noncomputable def OrthBlockData.maxAngle (D : OrthBlockData n) : ℝ :=
  (Finset.univ.sup fun i ↦ Real.toNNReal |D.signedAngles i| : NNReal)

/-- Canonical block index type `(Fin n₀ ⊕ Fin n_pi) ⊕ ((_ : Fin m) × Fin 2)`. -/
abbrev BlockIdx (n₀ n_pi m : ℕ) := (Fin n₀ ⊕ Fin n_pi) ⊕ ((_ : Fin m) × Fin 2)

/-- Raw block-diagonal orthogonal matrix on `BlockIdx D.n₀ D.n_pi D.m`. -/
noncomputable def OrthBlockData.rawBlockDiag (D : OrthBlockData n) :
    Matrix (BlockIdx D.n₀ D.n_pi D.m) (BlockIdx D.n₀ D.n_pi D.m) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (1 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0
      (-1 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ))
    0 0
    (Matrix.blockDiagonal' fun k : Fin D.m ↦ rot2Block (D.angles k))

omit [Fintype n] [DecidableEq n] in
/-- Definitional expansion of `OrthBlockData.rawBlockDiag`. -/
theorem OrthBlockData.rawBlockDiag_def (D : OrthBlockData n) :
    D.rawBlockDiag =
      Matrix.fromBlocks
        (Matrix.fromBlocks (1 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0
          (-1 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ))
        0 0
        (Matrix.blockDiagonal' fun k : Fin D.m ↦ rot2Block (D.angles k)) :=
  rfl

/-- Raw skew-symmetric block-diagonal logarithm on `BlockIdx D.n₀ D.n_pi D.m`. -/
noncomputable def OrthBlockData.rawLogBlockDiag (D : OrthBlockData n) :
    Matrix (BlockIdx D.n₀ D.n_pi D.m) (BlockIdx D.n₀ D.n_pi D.m) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (0 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0
      (0 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ))
    0 0
    (Matrix.blockDiagonal' fun k : Fin D.m ↦ skew2Block (D.angles k))

omit [Fintype n] [DecidableEq n] in
/-- Definitional expansion of `OrthBlockData.rawLogBlockDiag`. -/
theorem OrthBlockData.rawLogBlockDiag_def (D : OrthBlockData n) :
    D.rawLogBlockDiag =
      Matrix.fromBlocks
        (Matrix.fromBlocks (0 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0
          (0 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ))
        0 0
        (Matrix.blockDiagonal' fun k : Fin D.m ↦ skew2Block (D.angles k)) :=
  rfl

omit [Fintype n] [DecidableEq n] in
private lemma OrthBlockData.rawBlockDiag_mul_transpose (D : OrthBlockData n) :
    D.rawBlockDiag * D.rawBlockDiagᵀ = 1 := by
  simp only [OrthBlockData.rawBlockDiag, Matrix.fromBlocks_transpose, Matrix.transpose_one,
    Matrix.transpose_neg, Matrix.transpose_zero, Matrix.blockDiagonal'_transpose,
    Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_neg, neg_neg, neg_zero, add_zero, zero_add,
    ← Matrix.fromBlocks_one, ← Matrix.blockDiagonal'_one]
  congr 1
  ext ⟨k₁, i⟩ ⟨k₂, j⟩
  simp only [Matrix.mul_apply, Matrix.blockDiagonal'_apply]
  by_cases hk : k₁ = k₂
  · subst hk
    simp_rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single k₁]
    · fin_cases i <;> fin_cases j <;> simp [rot2Block, Fin.sum_univ_two, Matrix.one_apply] <;>
        linarith [Real.sin_sq_add_cos_sq (D.angles k₁)]
    · intro b _ hb
      simp [hb]
    · intro hmem
      exact absurd (Finset.mem_univ k₁) hmem
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : k₁ = x.1
    · subst hx
      simp [hk]
    · simp [hx]

private lemma reindex_self_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) :
    Matrix.reindex e e (1 : Matrix α α ℝ) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

private lemma reindex_self_mul {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α ℝ) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact e.symm.sum_comp fun x ↦ A (e.symm i) x * B x (e.symm j)

/-- `D.blockDiag` is an orthogonal matrix in $\mathbb{O}(n)$. -/
theorem OrthBlockData.blockDiag_mem_orthogonalGroup (D : OrthBlockData n) :
    D.blockDiag ∈ Matrix.orthogonalGroup n ℝ := by
  have hmul : D.blockDiag * D.blockDiagᵀ = 1 := by
    change (Matrix.reindex D.equiv D.equiv D.rawBlockDiag) *
      (Matrix.reindex D.equiv D.equiv D.rawBlockDiag)ᵀ = 1
    have htr : ((Matrix.reindex D.equiv D.equiv D.rawBlockDiag)ᵀ) =
        Matrix.reindex D.equiv D.equiv D.rawBlockDiagᵀ := rfl
    rw [htr, reindex_self_mul, D.rawBlockDiag_mul_transpose, reindex_self_one]
  exact Unitary.mem_iff.mpr
    ⟨by simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using (mul_eq_one_comm.mp hmul),
     by simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hmul⟩

/-- Determinant of `Matrix.blockDiagonal' v` for `2 × 2` blocks equals the product of block
determinants. -/
theorem det_blockDiagonal'_fin_two {m : ℕ} (v : Fin m → Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.blockDiagonal' v).det = ∏ k, (v k).det := by
  induction m with
  | zero =>
    have hempty : IsEmpty ((_ : Fin 0) × Fin 2) := ⟨fun p ↦ Fin.elim0 p.1⟩
    simp
  | succ m ih =>
    let e : ((_ : Fin (m + 1)) × Fin 2) ≃ Fin 2 ⊕ ((_ : Fin m) × Fin 2) :=
      { toFun := fun p ↦ Fin.cases (Sum.inl p.2) (fun k ↦ Sum.inr ⟨k, p.2⟩) p.1
        invFun := fun s ↦ match s with
          | Sum.inl j => ⟨0, j⟩
          | Sum.inr ⟨k, j⟩ => ⟨k.succ, j⟩
        left_inv := fun ⟨p1, p2⟩ ↦ by refine Fin.cases ?_ ?_ p1 <;> simp
        right_inv := fun s ↦ by rcases s with j | ⟨k, j⟩ <;> simp }
    have hreindex : Matrix.blockDiagonal' v =
        Matrix.reindex e.symm e.symm
          (Matrix.fromBlocks (v 0) 0 0 (Matrix.blockDiagonal' fun k ↦ v k.succ)) := by
      ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
      refine Fin.cases ?_ ?_ k₁ <;> refine Fin.cases ?_ ?_ k₂ <;>
        simp [e, Matrix.reindex_apply, Matrix.blockDiagonal'_apply, Fin.succ_ne_zero,
          (Fin.succ_ne_zero _).symm]
    rw [hreindex, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, ih, Fin.prod_univ_succ]

/-- Determinant of `D.blockDiag` is `(-1) ^ D.n_pi`. -/
theorem OrthBlockData.det_blockDiag (D : OrthBlockData n) :
    D.blockDiag.det = (-1 : ℝ) ^ D.n_pi := by
  change (Matrix.reindex D.equiv D.equiv D.rawBlockDiag).det = (-1 : ℝ) ^ D.n_pi
  rw [Matrix.det_reindex_self]
  simp only [OrthBlockData.rawBlockDiag, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    Matrix.det_neg, Fintype.card_fin, one_mul, det_blockDiagonal'_fin_two, det_rot2Block,
    Finset.prod_const_one, mul_one]

omit [Fintype n] [DecidableEq n] in
/-- `D.logBlockDiag` is skew-symmetric. -/
@[simp]
theorem OrthBlockData.transpose_logBlockDiag (D : OrthBlockData n) :
    D.logBlockDiagᵀ = -D.logBlockDiag := by
  ext i j
  simp only [OrthBlockData.logBlockDiag, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.neg_apply]
  rcases D.equiv.symm i with (i₀ | ipi) | ⟨k₁, j₁⟩ <;>
    rcases D.equiv.symm j with (j₀ | jpi) | ⟨k₂, j₂⟩ <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, neg_zero, Matrix.blockDiagonal'_apply]
  by_cases h1 : k₂ = k₁
  · subst h1
    have hsk := congrFun (congrFun (transpose_skew2Block (D.angles k₂)) j₁) j₂
    simpa using hsk
  · have h2 : k₁ ≠ k₂ := Ne.symm h1
    simp [h1, h2]

omit [Fintype n] [DecidableEq n] in
/-- When `D.n_pi = 0`, the maximum absolute rotation angle satisfies `D.maxAngle < π`. -/
theorem OrthBlockData.maxAngle_lt_pi_of_n_pi_eq_zero (D : OrthBlockData n) (hpi : D.n_pi = 0) :
    D.maxAngle < Real.pi := by
  by_cases hnonempty : Nonempty (BlockIdx D.n₀ D.n_pi D.m)
  · have hlt_nn : (Finset.univ.sup fun i ↦ Real.toNNReal |D.signedAngles i|) <
        Real.toNNReal Real.pi := by
      rw [Finset.sup_lt_iff (Real.toNNReal_pos.mpr Real.pi_pos)]
      intro i _
      rw [Real.toNNReal_lt_toNNReal_iff Real.pi_pos]
      rcases i with (i₀ | ipi) | ⟨k, j2⟩
      · simp [Real.pi_pos]
      · exact False.elim (Nat.not_lt_zero ipi.1 (hpi ▸ ipi.2))
      · fin_cases j2 <;> simp [abs_of_pos (D.angles_pos k), D.angles_lt_pi k]
    have hcoe : ((Finset.univ.sup fun i ↦ Real.toNNReal |D.signedAngles i| : NNReal) : ℝ) <
        (Real.toNNReal Real.pi : ℝ) := hlt_nn
    rwa [Real.coe_toNNReal _ Real.pi_pos.le] at hcoe
  · rw [not_nonempty_iff] at hnonempty
    have h0 : D.maxAngle = 0 := by
      change ((Finset.univ.sup fun i ↦ Real.toNNReal |D.signedAngles i| : NNReal) : ℝ) = 0
      simp
    rw [h0]
    exact Real.pi_pos

/-- Summability of the real matrix exponential Taylor series `((k ! : ℝ)⁻¹ • A ^ k)`. -/
theorem summable_expSeries_real {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) :
    Summable fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • A ^ k) := by
  open scoped Matrix.Norms.Operator in
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial ‖A‖).comp_injective (add_left_injective 1)) fun k ↦ ?_
  rw [Function.comp_apply, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_pow_le' A (Nat.succ_pos k)) (Nat.cast_nonneg _)

/-- Conjugation by a permutation equivalence commutes with `NormedSpace.exp`. -/
theorem exp_reindex_self {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℝ) :
    NormedSpace.exp (Matrix.reindex e e A) = Matrix.reindex e e (NormedSpace.exp A) := by
  have hpow : ∀ k : ℕ, (Matrix.reindex e e A) ^ k = Matrix.reindex e e (A ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, reindex_self_mul]
  let φ : Matrix α α ℝ →L[ℝ] Matrix β β ℝ :=
    (Matrix.reindexLinearEquiv ℝ ℝ e e).toLinearMap.toContinuousLinearMap
  have hφ : ∀ M : Matrix α α ℝ, φ M = Matrix.reindex e e M := fun _ ↦ rfl
  change NormedSpace.exp (φ A) = φ (NormedSpace.exp A)
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  rw [φ.map_tsum (summable_expSeries_real A)]
  congr 1
  funext k
  rw [map_smul, hφ, hφ, hpow]

private lemma exp_entry_eq_tsum {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (i j : α) :
    (NormedSpace.exp M) i j = ∑' k : ℕ, (((k.factorial : ℝ)⁻¹ • M ^ k) i j) := by
  let ev : Matrix α α ℝ →L[ℝ] ℝ :=
    ((LinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) j).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : α ↦ α → ℝ) i)).toContinuousLinearMap
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  exact ev.map_tsum (summable_expSeries_real M)

/-- Matrix exponential of a `2 × 2` block-diagonal matrix `fromBlocks A 0 0 B`. -/
theorem exp_fromBlocks_diag {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    NormedSpace.exp (Matrix.fromBlocks A 0 0 B) =
      Matrix.fromBlocks (NormedSpace.exp A) 0 0 (NormedSpace.exp B) := by
  let M0 : Matrix (α ⊕ β) (α ⊕ β) ℝ := Matrix.fromBlocks A 0 0 B
  have hpow : ∀ k : ℕ, M0 ^ k = Matrix.fromBlocks (A ^ k) 0 0 (B ^ k) := by
    intro k
    induction k with
    | zero => simp [M0, Matrix.fromBlocks_one]
    | succ k ih =>
      rw [pow_succ, ih]
      dsimp only [M0]
      rw [Matrix.fromBlocks_multiply]
      simp [pow_succ]
  ext i j
  change (NormedSpace.exp M0) i j =
    Matrix.fromBlocks (NormedSpace.exp A) 0 0 (NormedSpace.exp B) i j
  rw [exp_entry_eq_tsum M0 i j]
  rcases i with i | i <;> rcases j with j | j
  · rw [Matrix.fromBlocks_apply₁₁, exp_entry_eq_tsum A i j]
    simp_rw [hpow, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁]
  · simp_rw [hpow]
    simp
  · simp_rw [hpow]
    simp
  · rw [Matrix.fromBlocks_apply₂₂, exp_entry_eq_tsum B i j]
    simp_rw [hpow, Matrix.smul_apply, Matrix.fromBlocks_apply₂₂]

/-- Matrix exponential commutes with `Matrix.blockDiagonal'` on `Fin 2 × Fin 2` blocks. -/
theorem exp_blockDiagonal'_two {m : ℕ} (v : Fin m → Matrix (Fin 2) (Fin 2) ℝ) :
    NormedSpace.exp (Matrix.blockDiagonal' v) =
      Matrix.blockDiagonal' fun k ↦ NormedSpace.exp (v k) := by
  rw [Matrix.exp_blockDiagonal']
  congr 1
  funext k
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  have hsum :
      Summable fun j : ℕ ↦ ((j.factorial : ℝ)⁻¹ • (fun idx ↦ v idx) ^ j) := by
    rw [Pi.summable]
    intro idx
    exact summable_expSeries_real (v idx)
  exact (LinearMap.proj (R := ℝ)
    (φ := fun _ : Fin m ↦ Matrix (Fin 2) (Fin 2) ℝ) k).toContinuousLinearMap.map_tsum hsum

/-- When `D.n_pi = 0`, `NormedSpace.exp D.logBlockDiag = D.blockDiag`. -/
theorem OrthBlockData.exp_logBlockDiag_of_n_pi_eq_zero (D : OrthBlockData n)
    (hpi : D.n_pi = 0) :
    NormedSpace.exp D.logBlockDiag = D.blockDiag := by
  change NormedSpace.exp (Matrix.reindex D.equiv D.equiv D.rawLogBlockDiag) =
    Matrix.reindex D.equiv D.equiv D.rawBlockDiag
  rw [exp_reindex_self]
  congr 1
  simp only [OrthBlockData.rawLogBlockDiag, OrthBlockData.rawBlockDiag]
  have h1 : Matrix.fromBlocks
      (Matrix.fromBlocks (0 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0
        (0 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ))
      0 0
      (Matrix.blockDiagonal' fun k : Fin D.m ↦ skew2Block (D.angles k)) =
      Matrix.fromBlocks (0 : Matrix (Fin D.n₀ ⊕ Fin D.n_pi) (Fin D.n₀ ⊕ Fin D.n_pi) ℝ) 0 0
        (Matrix.blockDiagonal' fun k : Fin D.m ↦ skew2Block (D.angles k)) := by
    rw [Matrix.fromBlocks_zero]
  rw [h1, exp_fromBlocks_diag, NormedSpace.exp_zero, exp_blockDiagonal'_two]
  congr 1
  · ext (i₀ | ipi) (j₀ | jpi)
    · simp [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    · exact absurd jpi.isLt (by omega)
    · exact absurd ipi.isLt (by omega)
    · exact absurd ipi.isLt (by omega)
  · congr 1
    funext k
    exact exp_skew2Block (D.angles k)

/-- When `D.n_pi = 0`, `‖D.logBlockDiag‖ ^ 2 = ∑ i, (D.signedAngles i) ^ 2`. -/
theorem OrthBlockData.frobenius_norm_sq_logBlockDiag (D : OrthBlockData n)
    (hpi : D.n_pi = 0) :
    ‖D.logBlockDiag‖ ^ 2 = ∑ i, (D.signedAngles i) ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq]
  have hreindex :
      (∑ i : n, ∑ j : n, D.logBlockDiag i j ^ 2) =
        ∑ i, ∑ j, D.rawLogBlockDiag i j ^ 2 := by
    rw [← D.equiv.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← D.equiv.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change D.rawLogBlockDiag (D.equiv.symm (D.equiv i)) (D.equiv.symm (D.equiv j)) ^ 2 =
      D.rawLogBlockDiag i j ^ 2
    simp only [Equiv.symm_apply_apply]
  rw [hreindex]
  unfold OrthBlockData.rawLogBlockDiag OrthBlockData.signedAngles
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, zero_add]
  have hpi_sum : (∑ x : Fin D.n_pi, Real.pi ^ 2) = 0 := by
    have hempty : IsEmpty (Fin D.n_pi) := ⟨fun x ↦ absurd x.isLt (by omega)⟩
    exact Finset.sum_eq_zero fun x _ ↦ IsEmpty.elim hempty x
  rw [hpi_sum, zero_add]
  simp_rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp_rw [Fin.sum_univ_two]
  simp [Matrix.blockDiagonal'_apply, skew2Block_apply]

end CanonicalForm

end Papers.arxiv_2412_13990
