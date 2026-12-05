module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiliang Wu, Deren Han, Cuixia Li, "A class
   of maximum-based iteration methods for the generalized absolute value equation",
   arXiv:2404.11822, https://arxiv.org/abs/2404.11822v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Basic
public import Papers.arxiv_2404_11822.Convergence

/-!
# Linear Complementarity Problem Reformulations and Block-Tridiagonal Examples

Relative residual error $\mathrm{RES} = \|Ax - B|x| - b\|_2 / \|b\|_2$, the linear complementarity
problem (LCP) to GAVE reformulation with $A = R + I$, $B = R - I$, $w = |x| + x$, $z = |x| - x$,
and $x = \frac{1}{2}((R - I)z + q)$ on the canonical `Complementarity.IsLCPSolution` carrier,
refutation of the literal strict-inequality typo in Equation (3.2), $P$-matrix uniqueness of LCP
and GAVE solutions, and the symmetric and nonsymmetric block-tridiagonal matrix families
$R = \hat{R} + \mu I$ with unique planted solutions $z^*$ and $x^* = -\frac{1}{2}z^*$ of Section 3.

## Main declarations

* `Papers.arxiv_2404_11822.gaveResidualVec`, `Papers.arxiv_2404_11822.gaveRelResidual`,
  `Papers.arxiv_2404_11822.gaveRelResidual_eq_zero_iff_isGAVESolution`: residual vector
  $Ax - B|x| - b$ and relative Euclidean residual error $\|Ax - B|x| - b\|_2 / \|b\|_2$.
* `Papers.arxiv_2404_11822.not_exists_strict_eq_32`,
  `Papers.arxiv_2404_11822.not_strict_pos_lcpVecZ_and_lcpVecW`: disproof of the literal
  strict-inequality formulation $z > 0, w = Rz + q > 0, z^T w = 0$ in Equation (3.2).
* `Papers.arxiv_2404_11822.lcpMatrixA`, `Papers.arxiv_2404_11822.lcpMatrixB`,
  `Papers.arxiv_2404_11822.lcpVecW`, `Papers.arxiv_2404_11822.lcpVecZ`,
  `Papers.arxiv_2404_11822.lcpToGaveVec`,
  `Papers.arxiv_2404_11822.isGAVESolution_lcpMatrix_iff`,
  `Papers.arxiv_2404_11822.isLCPSolution_lcpVecZ_of_isGAVESolution`,
  `Papers.arxiv_2404_11822.isGAVESolution_lcpToGaveVec_of_isLCPSolution`,
  `Papers.arxiv_2404_11822.isGAVESolution_lcpMatrix_iff_isLCPSolution`,
  `Papers.arxiv_2404_11822.eq_of_isGAVESolution_lcpMatrix_of_isPMatrix`,
  `Papers.arxiv_2404_11822.isGAVESolution_planted_neg_half`: full bidirectional LCP-to-GAVE
  equivalence on `Complementarity.IsLCPSolution`, $P$-matrix uniqueness, and planted nonpositive
  solution $x^* = -\frac{1}{2}z^*$ for $q = -Rz^*$ with $z^* \geq 0$.
* `Papers.arxiv_2404_11822.tridiagMatrix`, `Papers.arxiv_2404_11822.blockTridiagMatrix`,
  `Papers.arxiv_2404_11822.example31MatrixS`, `Papers.arxiv_2404_11822.example31MatrixR`,
  `Papers.arxiv_2404_11822.example32MatrixS`, `Papers.arxiv_2404_11822.example32MatrixR`,
  `Papers.arxiv_2404_11822.exampleZStar`, `Papers.arxiv_2404_11822.exampleXStar`:
  block-tridiagonal benchmark families and alternating vectors $z^* = (1, 2, 1, 2, \dots)^T$ and
  $x^* = (-0.5, -1, -0.5, -1, \dots)^T$.
* `Papers.arxiv_2404_11822.example31MatrixR_isHPlusMatrix`,
  `Papers.arxiv_2404_11822.example32MatrixR_isHPlusMatrix`,
  `Papers.arxiv_2404_11822.example31_reducedMethod3_converges`,
  `Papers.arxiv_2404_11822.example32_reducedMethod3_converges`: strict row diagonal dominance,
  nonsingular $M$-matrix and $H_+$-matrix structure of $R$ and $A + B = 2R$ for $\mu > 0$,
  uniqueness of $z^*$ for $\mathrm{LCP}(q, R)$ and $x^*$ for GAVE (3.1), and convergence of the
  reduced iteration with $\Omega = \mathrm{diag}(A)$ to $x^*$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.11822v1`):
* Section 3, relative residual error `RES` (`main.tex:347-350`): `gaveResidualVec`,
  `gaveRelResidual`, `gaveRelResidual_eq_zero_iff_isGAVESolution`.
* Section 3, Example 3.1, Equations `\label{eq:31}` and `\label{eq:32}` (`main.tex:358-379`):
  `not_exists_strict_eq_32`, `not_strict_pos_lcpVecZ_and_lcpVecW`, `lcpMatrixA`, `lcpMatrixB`,
  `lcpVecW`, `lcpVecZ`, `lcpToGaveVec`, `isGAVESolution_lcpMatrix_iff`,
  `isLCPSolution_lcpVecZ_of_isGAVESolution`, `isGAVESolution_lcpToGaveVec_of_isLCPSolution`,
  `isGAVESolution_lcpMatrix_iff_isLCPSolution`, `eq_of_isGAVESolution_lcpMatrix_of_isPMatrix`,
  `lcpToGaveVec_eq_self_of_isGAVESolution`, `isGAVESolution_planted_neg_half`, `example31MatrixS`,
  `example31MatrixR`, `example31MatrixR_isHPlusMatrix`, `example31_reducedMethod3_converges`.
* Section 3, Example 3.2 (`main.tex:382-414, 444-499`): `example32MatrixS`, `example32MatrixR`,
  `example32MatrixR_isHPlusMatrix`, `example32MatrixR_not_isSymm`,
  `example32_reducedMethod3_converges`.

## Formalization Notes

* Equation (3.2) (`main.tex:364-366`) prints strict inequalities $z > 0, w = Rz + q > 0, z^T w = 0$,
  which has no solution for any nonempty $n$ (`not_exists_strict_eq_32`,
  `not_strict_pos_lcpVecZ_and_lcpVecW`); repaired to standard non-strict inequalities
  `Complementarity.IsLCPSolution R q z`.
* Example 3.2 (`main.tex:389, 409`) prints a typographical `$q = -Mz^*$` for `$q = -Rz^*$` (with
  `$M$` undefined); repaired to `-(R *ᵥ exampleZStar m)`. See `README.md#formalization-notes`.
-/

public section

open scoped Matrix Topology
open Filter Matrix

namespace Papers.arxiv_2404_11822

/-! ### 1. Relative Residual Error -/

section Residual

variable {n : Type*} [Fintype n]

/-- Residual vector $Ax - B|x| - b$ of the generalized absolute value equation. -/
def gaveResidualVec (A B : Matrix n n ℝ) (b x : n → ℝ) : n → ℝ :=
  A *ᵥ x - B *ᵥ |x| - b

theorem gaveResidualVec_def (A B : Matrix n n ℝ) (b x : n → ℝ) :
    gaveResidualVec A B b x = A *ᵥ x - B *ᵥ |x| - b := by rfl

@[simp, grind =]
theorem gaveResidualVec_apply (A B : Matrix n n ℝ) (b x : n → ℝ) (i : n) :
    gaveResidualVec A B b x i = (A *ᵥ x) i - (B *ᵥ |x|) i - b i := by rfl

theorem gaveResidualVec_eq_zero_iff_isGAVESolution {A B : Matrix n n ℝ} {b x : n → ℝ} :
    gaveResidualVec A B b x = 0 ↔ IsGAVESolution A B b x := by
  rw [gaveResidualVec_def, isGAVESolution_iff, sub_eq_zero]

/-- Relative Euclidean residual error $\mathrm{RES} = \|Ax - B|x| - b\|_2 / \|b\|_2$. -/
noncomputable def gaveRelResidual (A B : Matrix n n ℝ) (b x : n → ℝ) : ℝ :=
  ‖(EuclideanSpace.equiv n ℝ).symm (gaveResidualVec A B b x)‖ /
    ‖(EuclideanSpace.equiv n ℝ).symm b‖

theorem gaveRelResidual_def (A B : Matrix n n ℝ) (b x : n → ℝ) :
    gaveRelResidual A B b x =
      ‖(EuclideanSpace.equiv n ℝ).symm (gaveResidualVec A B b x)‖ /
        ‖(EuclideanSpace.equiv n ℝ).symm b‖ := by rfl

theorem gaveRelResidual_nonneg (A B : Matrix n n ℝ) (b x : n → ℝ) :
    0 ≤ gaveRelResidual A B b x :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem gaveRelResidual_eq_zero_of_isGAVESolution {A B : Matrix n n ℝ} {b x : n → ℝ}
    (hx : IsGAVESolution A B b x) : gaveRelResidual A B b x = 0 := by
  rw [gaveRelResidual_def, gaveResidualVec_eq_zero_iff_isGAVESolution.mpr hx, map_zero, norm_zero,
    zero_div]

/-- When $b \neq 0$, the relative Euclidean residual error vanishes if and only if $x$ is a
solution of the GAVE $Ax - B|x| = b$. -/
theorem gaveRelResidual_eq_zero_iff_isGAVESolution {A B : Matrix n n ℝ} {b x : n → ℝ}
    (hb : b ≠ 0) : gaveRelResidual A B b x = 0 ↔ IsGAVESolution A B b x := by
  have hbE : ‖(EuclideanSpace.equiv n ℝ).symm b‖ ≠ 0 := by
    rw [norm_ne_zero_iff, map_ne_zero_iff _ (EuclideanSpace.equiv n ℝ).symm.injective]
    exact hb
  rw [gaveRelResidual_def, div_eq_zero_iff, norm_eq_zero,
    map_eq_zero_iff _ (EuclideanSpace.equiv n ℝ).symm.injective,
    gaveResidualVec_eq_zero_iff_isGAVESolution]
  exact or_iff_left hbE

end Residual

/-! ### 2. Linear Complementarity Problem (LCP) to GAVE Equivalence -/

section LCPToGAVE

variable {n : Type*}

/-- Nonnegative vector $w = |x| + x$ in the modulus substitution from the linear complementarity
problem to the GAVE. -/
def lcpVecW (x : n → ℝ) : n → ℝ :=
  |x| + x

theorem lcpVecW_def (x : n → ℝ) : lcpVecW x = |x| + x := by rfl

@[simp, grind =]
theorem lcpVecW_apply (x : n → ℝ) (i : n) : lcpVecW x i = |x i| + x i := by rfl

/-- Nonnegative vector $z = |x| - x$ in the modulus substitution from the linear complementarity
problem to the GAVE. -/
def lcpVecZ (x : n → ℝ) : n → ℝ :=
  |x| - x

theorem lcpVecZ_def (x : n → ℝ) : lcpVecZ x = |x| - x := by rfl

@[simp, grind =]
theorem lcpVecZ_apply (x : n → ℝ) (i : n) : lcpVecZ x i = |x i| - x i := by rfl

theorem lcpVecW_nonneg (x : n → ℝ) (i : n) : 0 ≤ lcpVecW x i := by
  simp only [lcpVecW_apply]
  linarith [neg_le_abs (x i)]

theorem lcpVecZ_nonneg (x : n → ℝ) (i : n) : 0 ≤ lcpVecZ x i := by
  simp only [lcpVecZ_apply]
  linarith [le_abs_self (x i)]

theorem lcpVecZ_mul_lcpVecW (x : n → ℝ) (i : n) : lcpVecZ x i * lcpVecW x i = 0 := by
  simp only [lcpVecZ_apply, lcpVecW_apply]
  calc
    (|x i| - x i) * (|x i| + x i) = |x i| ^ 2 - x i ^ 2 := by ring
    _ = 0 := by rw [sq_abs, sub_self]

theorem dotProduct_lcpVecZ_lcpVecW [Fintype n] (x : n → ℝ) :
    lcpVecZ x ⬝ᵥ lcpVecW x = 0 := by
  simp only [dotProduct, lcpVecZ_mul_lcpVecW, Finset.sum_const_zero]

theorem lcpVecW_sub_lcpVecZ (x : n → ℝ) : lcpVecW x - lcpVecZ x = (2 : ℝ) • x := by
  ext i
  simp only [Pi.sub_apply, lcpVecW_apply, lcpVecZ_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem lcpVecW_add_lcpVecZ (x : n → ℝ) : lcpVecW x + lcpVecZ x = (2 : ℝ) • |x| := by
  ext i
  simp only [Pi.add_apply, lcpVecW_apply, lcpVecZ_apply, Pi.smul_apply, Pi.abs_apply, smul_eq_mul]
  ring

variable [DecidableEq n]

/-- First GAVE coefficient matrix $A = R + I$ associated with an LCP matrix $R$. -/
def lcpMatrixA (R : Matrix n n ℝ) : Matrix n n ℝ :=
  R + 1

theorem lcpMatrixA_def (R : Matrix n n ℝ) : lcpMatrixA R = R + 1 := by rfl

@[simp, grind =]
theorem lcpMatrixA_apply (R : Matrix n n ℝ) (i j : n) :
    lcpMatrixA R i j = R i j + (1 : Matrix n n ℝ) i j := by rfl

/-- Second GAVE coefficient matrix $B = R - I$ associated with an LCP matrix $R$. -/
def lcpMatrixB (R : Matrix n n ℝ) : Matrix n n ℝ :=
  R - 1

theorem lcpMatrixB_def (R : Matrix n n ℝ) : lcpMatrixB R = R - 1 := by rfl

@[simp, grind =]
theorem lcpMatrixB_apply (R : Matrix n n ℝ) (i j : n) :
    lcpMatrixB R i j = R i j - (1 : Matrix n n ℝ) i j := by rfl

@[simp]
theorem lcpMatrixA_add_lcpMatrixB (R : Matrix n n ℝ) :
    lcpMatrixA R + lcpMatrixB R = (2 : ℝ) • R := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, lcpMatrixA_apply, lcpMatrixB_apply, smul_eq_mul]
  ring

@[simp]
theorem lcpMatrixA_sub_lcpMatrixB (R : Matrix n n ℝ) :
    lcpMatrixA R - lcpMatrixB R = (2 : ℝ) • (1 : Matrix n n ℝ) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, lcpMatrixA_apply, lcpMatrixB_apply, smul_eq_mul]
  ring

variable [Fintype n]

/-- Reconstruction map $x = \frac{1}{2}((R - I)z + q)$ from an LCP vector $z$ to a GAVE vector
$x$. -/
noncomputable def lcpToGaveVec (R : Matrix n n ℝ) (q z : n → ℝ) : n → ℝ :=
  (2⁻¹ : ℝ) • ((R - 1) *ᵥ z + q)

theorem lcpToGaveVec_def (R : Matrix n n ℝ) (q z : n → ℝ) :
    lcpToGaveVec R q z = (2⁻¹ : ℝ) • ((R - 1) *ᵥ z + q) := by rfl

/-- **Equivalence between the modulus LCP relation and the GAVE**: with $A = R + I$, $B = R - I$,
$w = |x| + x$, and $z = |x| - x$, the GAVE $Ax - B|x| = q$ holds if and only if $w = Rz + q$. -/
theorem isGAVESolution_lcpMatrix_iff (R : Matrix n n ℝ) (q x : n → ℝ) :
    IsGAVESolution (lcpMatrixA R) (lcpMatrixB R) q x ↔
      lcpVecW x = R *ᵥ lcpVecZ x + q := by
  rw [isGAVESolution_iff, lcpMatrixA_def, lcpMatrixB_def, lcpVecW_def, lcpVecZ_def]
  constructor <;> intro h <;> ext i <;>
    have hi := congrFun h i <;>
    simp only [add_mulVec, sub_mulVec, mulVec_sub, one_mulVec, Pi.add_apply,
      Pi.sub_apply] at hi ⊢ <;>
    linarith

omit [DecidableEq n] in
/-- Disproof of the literal strict-inequality formulation of Equation (3.2)
($z > 0$, $w = Rz + q > 0$, $z^T w = 0$): for any nonempty finite index type $n$, any
$R \in \mathbb{R}^{n \times n}$, and any $q \in \mathbb{R}^n$, no vector $z$ satisfies strict
positivity of both $z$ and $Rz + q$ together with $z^T (Rz + q) = 0$. -/
theorem not_exists_strict_eq_32 [Nonempty n] (R : Matrix n n ℝ) (q : n → ℝ) :
    ¬ ∃ z : n → ℝ, (∀ i, 0 < z i) ∧ (∀ i, 0 < (R *ᵥ z + q) i) ∧
      z ⬝ᵥ (R *ᵥ z + q) = 0 := by
  rintro ⟨z, hz, hw, hdot⟩
  have hpos : 0 < z ⬝ᵥ (R *ᵥ z + q) :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hz i) (hw i)) Finset.univ_nonempty
  exact hpos.ne' hdot

omit [DecidableEq n] [Fintype n] in
/-- Likewise, the modulus-substitution vectors $z = |x| - x$ and $w = |x| + x$ cannot both be
entrywise strictly positive on any nonempty index type $n$. -/
theorem not_strict_pos_lcpVecZ_and_lcpVecW [Nonempty n] (x : n → ℝ) :
    ¬ ((∀ i, 0 < lcpVecZ x i) ∧ (∀ i, 0 < lcpVecW x i)) := by
  rintro ⟨hz, hw⟩
  obtain ⟨i⟩ := ‹Nonempty n›
  exact (mul_pos (hz i) (hw i)).ne' (lcpVecZ_mul_lcpVecW x i)

/-- Whenever $x$ solves the GAVE $(R + I)x - (R - I)|x| = q$, $x$ satisfies the reconstruction
formula $x = \frac{1}{2}((R - I)z + q)$ with $z = |x| - x$. -/
theorem lcpToGaveVec_eq_self_of_isGAVESolution {R : Matrix n n ℝ} {q x : n → ℝ}
    (hx : IsGAVESolution (lcpMatrixA R) (lcpMatrixB R) q x) :
    lcpToGaveVec R q (lcpVecZ x) = x := by
  have hw := (isGAVESolution_lcpMatrix_iff R q x).mp hx
  rw [lcpToGaveVec_def, sub_mulVec, one_mulVec]
  ext i
  have hwi := congrFun hw i
  simp only [lcpVecW_apply, lcpVecZ_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] at hwi ⊢
  linarith

/-- Forward LCP-to-GAVE implication: every GAVE solution $x$ of $(R + I)x - (R - I)|x| = q$ maps
via $z = |x| - x$ to a solution of the repaired linear complementarity problem
`Complementarity.IsLCPSolution R q z`. -/
theorem isLCPSolution_lcpVecZ_of_isGAVESolution {R : Matrix n n ℝ} {q x : n → ℝ}
    (hx : IsGAVESolution (lcpMatrixA R) (lcpMatrixB R) q x) :
    Complementarity.IsLCPSolution R q (lcpVecZ x) := by
  rw [Complementarity.isLCPSolution_iff_dotProduct_eq_zero]
  have hw : lcpVecW x = R *ᵥ lcpVecZ x + q := (isGAVESolution_lcpMatrix_iff R q x).mp hx
  refine ⟨lcpVecZ_nonneg x, fun i ↦ ?_, ?_⟩
  · rw [← hw]; exact lcpVecW_nonneg x i
  · rw [← hw]; exact dotProduct_lcpVecZ_lcpVecW x

/-- Converse LCP-to-GAVE implication: every solution $z$ of `Complementarity.IsLCPSolution R q z`
maps via $x = \frac{1}{2}((R - I)z + q)$ to a solution of the GAVE $(R + I)x - (R - I)|x| = q$
recovering $|x| - x = z$ and $|x| + x = Rz + q$. -/
theorem isGAVESolution_lcpToGaveVec_of_isLCPSolution {R : Matrix n n ℝ} {q z : n → ℝ}
    (hz : Complementarity.IsLCPSolution R q z) :
    lcpVecZ (lcpToGaveVec R q z) = z ∧
      lcpVecW (lcpToGaveVec R q z) = R *ᵥ z + q ∧
      IsGAVESolution (lcpMatrixA R) (lcpMatrixB R) q (lcpToGaveVec R q z) := by
  rw [Complementarity.isLCPSolution_iff] at hz
  obtain ⟨hz_nn, hw_nn, hmul⟩ := hz
  set x := lcpToGaveVec R q z
  have hx_apply : ∀ i : n, x i = 2⁻¹ * ((R *ᵥ z + q) i - z i) := fun i ↦ by
    simp only [x, lcpToGaveVec_def, sub_mulVec, one_mulVec, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  have hZ : lcpVecZ x = z := by
    ext i
    rw [lcpVecZ_apply, hx_apply i]
    rcases mul_eq_zero.mp (hmul i) with hzi | hwi
    · rw [hzi, sub_zero, abs_of_nonneg (mul_nonneg (by norm_num) (hw_nn i))]; ring
    · rw [hwi, zero_sub, abs_of_nonpos (by linarith [hz_nn i])]; ring
  have hW : lcpVecW x = R *ᵥ z + q := by
    ext i
    rw [lcpVecW_apply, hx_apply i]
    rcases mul_eq_zero.mp (hmul i) with hzi | hwi
    · rw [hzi, sub_zero, abs_of_nonneg (mul_nonneg (by norm_num) (hw_nn i))]; ring
    · rw [hwi, zero_sub, abs_of_nonpos (by linarith [hz_nn i])]; ring
  have hsol : IsGAVESolution (lcpMatrixA R) (lcpMatrixB R) q x := by
    rw [isGAVESolution_lcpMatrix_iff, hW, hZ]
  exact ⟨hZ, hW, hsol⟩

/-- **Full bidirectional equivalence between GAVE (3.1) and the repaired LCP**: a vector $x$ solves
$(R + I)x - (R - I)|x| = q$ if and only if $z = |x| - x$ solves `Complementarity.IsLCPSolution R q`
and $x = \frac{1}{2}((R - I)z + q)$. -/
theorem isGAVESolution_lcpMatrix_iff_isLCPSolution (R : Matrix n n ℝ) (q x : n → ℝ) :
    IsGAVESolution (lcpMatrixA R) (lcpMatrixB R) q x ↔
      Complementarity.IsLCPSolution R q (lcpVecZ x) ∧ lcpToGaveVec R q (lcpVecZ x) = x := by
  constructor
  · intro hx
    exact ⟨isLCPSolution_lcpVecZ_of_isGAVESolution hx, lcpToGaveVec_eq_self_of_isGAVESolution hx⟩
  · rintro ⟨hz, hx⟩
    have hsol := (isGAVESolution_lcpToGaveVec_of_isLCPSolution hz).2.2
    rwa [hx] at hsol

/-- **Uniqueness of GAVE (3.1) solutions for $P$-matrices**: if $R \in \mathbb{R}^{n \times n}$ is
a $P$-matrix, then the GAVE $(R + I)x - (R - I)|x| = q$ has at most one solution. -/
theorem eq_of_isGAVESolution_lcpMatrix_of_isPMatrix {R : Matrix n n ℝ} (hR : R.IsPMatrix)
    {q x₁ x₂ : n → ℝ}
    (h₁ : IsGAVESolution (lcpMatrixA R) (lcpMatrixB R) q x₁)
    (h₂ : IsGAVESolution (lcpMatrixA R) (lcpMatrixB R) q x₂) :
    x₁ = x₂ := by
  have hz : lcpVecZ x₁ = lcpVecZ x₂ :=
    Complementarity.eq_of_isLCPSolution_of_isPMatrix hR
      (isLCPSolution_lcpVecZ_of_isGAVESolution h₁)
      (isLCPSolution_lcpVecZ_of_isGAVESolution h₂)
  rw [← lcpToGaveVec_eq_self_of_isGAVESolution h₁,
    ← lcpToGaveVec_eq_self_of_isGAVESolution h₂, hz]

/-- **Planted nonpositive GAVE solution from an LCP vector**: for any $z^* \geq 0$ and
$q = -Rz^*$, the vector $z^*$ solves `Complementarity.IsLCPSolution R q` and
$x^* = -\frac{1}{2}z^* \leq 0$ satisfies $x^* = \frac{1}{2}((R - I)z^* + q)$,
$|x^*| - x^* = z^*$, $|x^*| + x^* = 0$, and solves the GAVE $(R + I)x^* - (R - I)|x^*| = q$. -/
theorem isGAVESolution_planted_neg_half (R : Matrix n n ℝ) {zStar : n → ℝ} (hzStar : 0 ≤ zStar) :
    let q := -(R *ᵥ zStar)
    let xStar := -(2⁻¹ : ℝ) • zStar
    Complementarity.IsLCPSolution R q zStar ∧
      xStar ≤ 0 ∧ lcpToGaveVec R q zStar = xStar ∧ lcpVecZ xStar = zStar ∧ lcpVecW xStar = 0 ∧
      IsGAVESolution (lcpMatrixA R) (lcpMatrixB R) q xStar := by
  intro q xStar
  have hx_nonpos : xStar ≤ 0 := fun i ↦ by
    have hzi : 0 ≤ zStar i := hzStar i
    simp only [xStar, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    linarith
  have htoGave : lcpToGaveVec R q zStar = xStar := by
    ext i
    simp only [lcpToGaveVec_def, q, xStar, sub_mulVec, one_mulVec, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hZ : lcpVecZ xStar = zStar := by
    ext i
    rw [lcpVecZ_apply, abs_of_nonpos (hx_nonpos i)]
    simp only [xStar, Pi.smul_apply, smul_eq_mul]
    ring
  have hW : lcpVecW xStar = 0 := by
    ext i
    rw [lcpVecW_apply, abs_of_nonpos (hx_nonpos i), Pi.zero_apply]
    ring
  have hsol : IsGAVESolution (lcpMatrixA R) (lcpMatrixB R) q xStar := by
    rw [isGAVESolution_lcpMatrix_iff, hW, hZ]
    ext i
    simp [q]
  have hlcp : Complementarity.IsLCPSolution R q zStar := by
    simpa [hZ] using isLCPSolution_lcpVecZ_of_isGAVESolution hsol
  exact ⟨hlcp, hx_nonpos, htoGave, hZ, hW, hsol⟩

/-- If $R$ is an $H_+$-matrix, then $A + B = 2R$ is an $H_+$-matrix, its inverse applied to
$q = -Rz^*$ is $x^* = -\frac{1}{2}z^*$, $z^*$ is the unique solution of $\mathrm{LCP}(q, R)$,
$x^*$ is the unique solution of the GAVE $Ax - B|x| = q$, and for any positive diagonal matrix
$\Omega$, the reduced Method 3 iteration converges from every initial guess $y^0$ to $x^*$. -/
theorem lcp_reducedMethod3_converges_of_isHPlusMatrix {R Ω : Matrix n n ℝ}
    (hR : R.IsHPlusMatrix) {d : n → ℝ} (hΩ : Ω = diagonal d) (hd : ∀ i : n, 0 < d i)
    {zStar : n → ℝ} (hzStar : 0 ≤ zStar) :
    let A := lcpMatrixA R
    let B := lcpMatrixB R
    let q := -(R *ᵥ zStar)
    let xStar := -(2⁻¹ : ℝ) • zStar
    (A + B).IsHPlusMatrix ∧ (A + B)⁻¹ *ᵥ q = xStar ∧
      (Complementarity.IsLCPSolution R q zStar ∧
        ∀ z : n → ℝ, Complementarity.IsLCPSolution R q z → z = zStar) ∧
      (IsGAVESolution A B q xStar ∧
        ∀ x : n → ℝ, IsGAVESolution A B q x → x = xStar) ∧
      ∀ y₀ : n → ℝ, Tendsto (reducedMethod3Seq A B Ω q y₀) atTop (𝓝 xStar) := by
  intro A B q xStar
  have hAB_eq : A + B = (2 : ℝ) • R := lcpMatrixA_add_lcpMatrixB R
  have h2R_H : ((2 : ℝ) • R).IsHMatrix :=
    (isHMatrix_smul_iff (two_ne_zero : (2 : ℝ) ≠ 0)).mpr hR.isHMatrix
  have hAB_HPlus : (A + B).IsHPlusMatrix := by
    rw [hAB_eq, isHPlusMatrix_iff]
    exact ⟨h2R_H, fun i ↦ mul_pos zero_lt_two (hR.diag_pos i)⟩
  have hdetAB : IsUnit (A + B).det := (A + B).isUnit_iff_isUnit_det.mp hAB_HPlus.isHMatrix.isUnit
  have hAB_xStar : (A + B) *ᵥ xStar = q := by
    rw [hAB_eq]
    ext i
    simp only [xStar, q, smul_mulVec, mulVec_smul, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hinv_q : (A + B)⁻¹ *ᵥ q = xStar := by
    rw [← hAB_xStar, mulVec_mulVec, nonsing_inv_mul (A + B) hdetAB, one_mulVec]
  obtain ⟨hlcp, -, -, -, -, hsol⟩ := isGAVESolution_planted_neg_half R hzStar
  have hR_P : R.IsPMatrix := hR.isPMatrix
  have hlcp_uniq : ∀ z : n → ℝ, Complementarity.IsLCPSolution R q z → z = zStar := fun z hz ↦
    Complementarity.eq_of_isLCPSolution_of_isPMatrix hR_P hz hlcp
  have hsol_uniq : ∀ x : n → ℝ, IsGAVESolution A B q x → x = xStar := fun x hx ↦
    eq_of_isGAVESolution_lcpMatrix_of_isPMatrix hR_P hx hsol
  obtain ⟨hconv, -⟩ := tendsto_reducedMethod3Seq_of_isHPlusMatrix hAB_HPlus hΩ hd q
  rw [hinv_q] at hconv
  exact ⟨hAB_HPlus, hinv_q, ⟨hlcp, hlcp_uniq⟩, ⟨hsol, hsol_uniq⟩, hconv⟩

end LCPToGAVE

/-! ### 3. Block-Tridiagonal Matrix Families for Examples 3.1 and 3.2 -/

section BlockTridiagonalExamples

/-- One-dimensional tridiagonal matrix $\mathrm{tridiag}(a, b, c) \in \mathbb{R}^{m\times m}$ with
subdiagonal $a$, main diagonal $b$, and superdiagonal $c$. -/
def tridiagMatrix (m : ℕ) (sub diag sup : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then diag
    else if j.1 + 1 = i.1 then sub
    else if i.1 + 1 = j.1 then sup
    else 0

@[simp, grind =]
theorem tridiagMatrix_apply (m : ℕ) (sub diag sup : ℝ) (i j : Fin m) :
    tridiagMatrix m sub diag sup i j =
      if i.1 = j.1 then diag
      else if j.1 + 1 = i.1 then sub
      else if i.1 + 1 = j.1 then sup
      else 0 := by rfl

theorem tridiagMatrix_apply_self (m : ℕ) (sub diag sup : ℝ) (i : Fin m) :
    tridiagMatrix m sub diag sup i i = diag := by
  simp

/-- Two-dimensional block-tridiagonal matrix $R = \hat{R} + \mu I$ on $\mathrm{Fin}\,m \times
\mathrm{Fin}\,m$, where $\hat{R} = \mathrm{tridiag}(aI, S, cI)$ and
$S = \mathrm{tridiag}(a, d, c)$. -/
def blockTridiagMatrix (m : ℕ) (sub diag sup μ : ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun p q ↦
    if p = q then diag + μ
    else if p.1 = q.1 ∧ q.2.1 + 1 = p.2.1 then sub
    else if p.1 = q.1 ∧ p.2.1 + 1 = q.2.1 then sup
    else if q.1.1 + 1 = p.1.1 ∧ p.2 = q.2 then sub
    else if p.1.1 + 1 = q.1.1 ∧ p.2 = q.2 then sup
    else 0

@[simp, grind =]
theorem blockTridiagMatrix_apply (m : ℕ) (sub diag sup μ : ℝ) (p q : Fin m × Fin m) :
    blockTridiagMatrix m sub diag sup μ p q =
      if p = q then diag + μ
      else if p.1 = q.1 ∧ q.2.1 + 1 = p.2.1 then sub
      else if p.1 = q.1 ∧ p.2.1 + 1 = q.2.1 then sup
      else if q.1.1 + 1 = p.1.1 ∧ p.2 = q.2 then sub
      else if p.1.1 + 1 = q.1.1 ∧ p.2 = q.2 then sup
      else 0 := by rfl

theorem blockTridiagMatrix_apply_self (m : ℕ) (sub diag sup μ : ℝ) (p : Fin m × Fin m) :
    blockTridiagMatrix m sub diag sup μ p p = diag + μ := by
  simp

/-- Whenever `sub ≤ 0` and `sup ≤ 0`, `blockTridiagMatrix m sub diag sup μ` is a $Z$-matrix. -/
theorem blockTridiagMatrix_isZMatrix (m : ℕ) {sub sup : ℝ} (hsub : sub ≤ 0) (hsup : sup ≤ 0)
    (diag μ : ℝ) : (blockTridiagMatrix m sub diag sup μ).IsZMatrix := by
  rw [isZMatrix_iff]
  intro p q hpq
  simp only [blockTridiagMatrix_apply, hpq, ↓reduceIte]
  split_ifs <;> linarith

private lemma blockTridiagMatrix_offDiagRowSum_le (m : ℕ) (sub diag sup μ : ℝ)
    (p : Fin m × Fin m) :
    (blockTridiagMatrix m sub diag sup μ).offDiagRowSum p ≤ 2 * |sub| + 2 * |sup| := by
  rw [offDiagRowSum_def]
  let s1 : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun q ↦ p.1 = q.1 ∧ q.2.1 + 1 = p.2.1
  let s2 : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun q ↦ p.1 = q.1 ∧ p.2.1 + 1 = q.2.1
  let s3 : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun q ↦ q.1.1 + 1 = p.1.1 ∧ p.2 = q.2
  let s4 : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun q ↦ p.1.1 + 1 = q.1.1 ∧ p.2 = q.2
  have hs1_card : s1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    ext
    · rw [← ha.1, ← hb.1]
    · omega
  have hs2_card : s2.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    ext
    · rw [← ha.1, ← hb.1]
    · omega
  have hs3_card : s3.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [s3, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    ext
    · omega
    · rw [← ha.2, ← hb.2]
  have hs4_card : s4.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    simp only [s4, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    ext
    · omega
    · rw [← ha.2, ← hb.2]
  have hpoint : ∀ q ∈ Finset.univ.erase p,
      ‖blockTridiagMatrix m sub diag sup μ p q‖ ≤
        (if q ∈ s1 then |sub| else 0) + (if q ∈ s2 then |sup| else 0) +
          (if q ∈ s3 then |sub| else 0) + (if q ∈ s4 then |sup| else 0) := fun q hq ↦ by
    have hpq : p ≠ q := (Finset.ne_of_mem_erase hq).symm
    simp only [Real.norm_eq_abs, blockTridiagMatrix_apply, hpq, ↓reduceIte, s1, s2, s3, s4,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : |sub| ≥ 0 := abs_nonneg sub
    have h2 : |sup| ≥ 0 := abs_nonneg sup
    split_ifs <;> first | linarith | (rw [abs_zero]; linarith)
  refine (Finset.sum_le_sum hpoint).trans ?_
  have hsub_erase : ∀ (s : Finset (Fin m × Fin m)) (c : ℝ), 0 ≤ c →
      (∑ q ∈ Finset.univ.erase p, if q ∈ s then c else 0) ≤ (s.card : ℝ) * c := fun s c hc ↦ by
    calc
      (∑ q ∈ Finset.univ.erase p, if q ∈ s then c else 0) ≤
          ∑ q : Fin m × Fin m, if q ∈ s then c else 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun q ↦ by split_ifs <;> positivity
      _ = (s.card : ℝ) * c := by simp
  simp only [Finset.sum_add_distrib]
  have hle1 := hsub_erase s1 |sub| (abs_nonneg sub)
  have hle2 := hsub_erase s2 |sup| (abs_nonneg sup)
  have hle3 := hsub_erase s3 |sub| (abs_nonneg sub)
  have hle4 := hsub_erase s4 |sup| (abs_nonneg sup)
  have hc1 : (s1.card : ℝ) ≤ 1 := by exact_mod_cast hs1_card
  have hc2 : (s2.card : ℝ) ≤ 1 := by exact_mod_cast hs2_card
  have hc3 : (s3.card : ℝ) ≤ 1 := by exact_mod_cast hs3_card
  have hc4 : (s4.card : ℝ) ≤ 1 := by exact_mod_cast hs4_card
  nlinarith [abs_nonneg sub, abs_nonneg sup]

/-- When `sub ≤ 0`, `sup ≤ 0`, and `2 * |sub| + 2 * |sup| < diag + μ`, the block-tridiagonal
matrix `blockTridiagMatrix m sub diag sup μ` is strictly row diagonally dominant, a nonsingular
$M$-matrix, and an $H_+$-matrix. -/
theorem blockTridiagMatrix_isNonsingularMMatrix_and_isHPlusMatrix (m : ℕ) {sub diag sup μ : ℝ}
    (hsub : sub ≤ 0) (hsup : sup ≤ 0) (hdom : 2 * |sub| + 2 * |sup| < diag + μ) :
    (blockTridiagMatrix m sub diag sup μ).IsZMatrix ∧
      (blockTridiagMatrix m sub diag sup μ).IsStrictlyRowDiagDominant ∧
      (blockTridiagMatrix m sub diag sup μ).IsNonsingularMMatrix ∧
      (blockTridiagMatrix m sub diag sup μ).IsHPlusMatrix := by
  set R := blockTridiagMatrix m sub diag sup μ
  have hZ : R.IsZMatrix := blockTridiagMatrix_isZMatrix m hsub hsup diag μ
  have hdiag_pos : 0 < diag + μ :=
    lt_of_le_of_lt (by positivity) hdom
  have hSDD : R.IsStrictlyRowDiagDominant := by
    rw [isStrictlyRowDiagDominant_iff]
    intro p
    refine (blockTridiagMatrix_offDiagRowSum_le m sub diag sup μ p).trans_lt ?_
    simpa [R, Real.norm_eq_abs, abs_of_pos hdiag_pos] using hdom
  have hP : R.IsPMatrix :=
    isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hSDD fun p ↦ by simpa [R] using hdiag_pos
  have hM : R.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, hP⟩
  exact ⟨hZ, hSDD, hM, hM.isHPlusMatrix⟩

/-- Symmetric tridiagonal block $S = \mathrm{tridiag}(-1, 4, -1) \in \mathbb{R}^{m\times m}$. -/
def example31MatrixS (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  tridiagMatrix m (-1) 4 (-1)

/-- Symmetric block-tridiagonal system matrix $R = \hat{R} + \mu I$ with
$\hat{R} = \mathrm{tridiag}(-I, S, -I)$ and $S = \mathrm{tridiag}(-1, 4, -1)$. -/
def example31MatrixR (m : ℕ) (μ : ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  blockTridiagMatrix m (-1) 4 (-1) μ

theorem example31MatrixR_isSymm (m : ℕ) (μ : ℝ) : (example31MatrixR m μ).IsSymm := by
  ext p q
  simp only [transpose_apply, example31MatrixR, blockTridiagMatrix_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hqp : q ≠ p := Ne.symm hpq
    simp only [hpq, hqp, ↓reduceIte, eq_comm (a := q.1) (b := p.1),
      eq_comm (a := q.2) (b := p.2)]
    split_ifs <;> rfl

/-- For every $\mu > 0$ (in particular $\mu = 4$), `example31MatrixR m μ` is symmetric, a
$Z$-matrix, strictly row diagonally dominant, a nonsingular $M$-matrix, and an $H_+$-matrix. -/
theorem example31MatrixR_isHPlusMatrix (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (example31MatrixR m μ).IsSymm ∧
      (example31MatrixR m μ).IsZMatrix ∧
      (example31MatrixR m μ).IsStrictlyRowDiagDominant ∧
      (example31MatrixR m μ).IsNonsingularMMatrix ∧
      (example31MatrixR m μ).IsHPlusMatrix := by
  have hdom : 2 * |(-1 : ℝ)| + 2 * |(-1 : ℝ)| < 4 + μ := by norm_num; linarith
  obtain ⟨hZ, hSDD, hM, hHPlus⟩ :=
    blockTridiagMatrix_isNonsingularMMatrix_and_isHPlusMatrix m (by norm_num) (by norm_num) hdom
  exact ⟨example31MatrixR_isSymm m μ, hZ, hSDD, hM, hHPlus⟩

/-- Nonsymmetric tridiagonal block $S = \mathrm{tridiag}(-1.5, 4, -0.5) \in
\mathbb{R}^{m\times m}$. -/
noncomputable def example32MatrixS (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  tridiagMatrix m (-3 / 2) 4 (-1 / 2)

/-- Nonsymmetric block-tridiagonal system matrix $R = \hat{R} + \mu I$ with
$\hat{R} = \mathrm{tridiag}(-1.5I, S, -0.5I)$ and $S = \mathrm{tridiag}(-1.5, 4, -0.5)$. -/
noncomputable def example32MatrixR (m : ℕ) (μ : ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  blockTridiagMatrix m (-3 / 2) 4 (-1 / 2) μ

/-- For $m \geq 2$, `example32MatrixR m μ` is nonsymmetric. -/
theorem example32MatrixR_not_isSymm {m : ℕ} (hm : 2 ≤ m) (μ : ℝ) :
    ¬ (example32MatrixR m μ).IsSymm := by
  intro hsymm
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h := congr_fun₂ hsymm (i0, i0) (i0, i1)
  simp only [transpose_apply, example32MatrixR, blockTridiagMatrix_apply, i0, i1, Prod.mk.injEq,
    Fin.ext_iff] at h
  norm_num at h

/-- For every $\mu > 0$ (in particular $\mu = 4$), `example32MatrixR m μ` is a $Z$-matrix,
strictly row diagonally dominant, a nonsingular $M$-matrix, and an $H_+$-matrix. -/
theorem example32MatrixR_isHPlusMatrix (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (example32MatrixR m μ).IsZMatrix ∧
      (example32MatrixR m μ).IsStrictlyRowDiagDominant ∧
      (example32MatrixR m μ).IsNonsingularMMatrix ∧
      (example32MatrixR m μ).IsHPlusMatrix := by
  have hdom : 2 * |(-3 / 2 : ℝ)| + 2 * |(-1 / 2 : ℝ)| < 4 + μ := by norm_num; linarith
  exact blockTridiagMatrix_isNonsingularMMatrix_and_isHPlusMatrix m (by norm_num) (by norm_num) hdom

/-- Planted alternating LCP solution vector $z^* = (1, 2, 1, 2, \dots)^T$ on
$\mathrm{Fin}\,m \times \mathrm{Fin}\,m$ (ordered lexicographically by $p_1 m + p_2$). -/
def exampleZStar (m : ℕ) : Fin m × Fin m → ℝ :=
  fun p ↦ if (p.1.1 * m + p.2.1) % 2 = 0 then 1 else 2

/-- Planted alternating nonpositive GAVE solution vector $x^* = (-0.5, -1, -0.5, -1, \dots)^T$ on
$\mathrm{Fin}\,m \times \mathrm{Fin}\,m$. -/
noncomputable def exampleXStar (m : ℕ) : Fin m × Fin m → ℝ :=
  fun p ↦ if (p.1.1 * m + p.2.1) % 2 = 0 then -(2⁻¹ : ℝ) else -1

theorem exampleZStar_pos (m : ℕ) (p : Fin m × Fin m) : 0 < exampleZStar m p := by
  simp only [exampleZStar]
  split_ifs <;> norm_num

theorem exampleZStar_nonneg (m : ℕ) : 0 ≤ exampleZStar m := fun p ↦ (exampleZStar_pos m p).le

theorem exampleXStar_eq_neg_half_exampleZStar (m : ℕ) :
    exampleXStar m = -(2⁻¹ : ℝ) • exampleZStar m := by
  ext p
  simp only [exampleXStar, exampleZStar, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem exampleXStar_nonpos (m : ℕ) : exampleXStar m ≤ 0 := by
  rw [exampleXStar_eq_neg_half_exampleZStar]
  intro p
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  linarith [exampleZStar_pos m p]

/-- For the symmetric block-tridiagonal family $R = \hat{R} + \mu I$ ($\mu > 0$) with
$\Omega = \mathrm{diag}(A)$ ($A = R + I$, $B = R - I$, $q = -Rz^*$), $z^* = (1, 2, \dots)^T$ is
the unique solution of $\mathrm{LCP}(q, R)$, $x^* = (-0.5, -1, \dots)^T$ is the unique solution of
the GAVE $Ax - B|x| = q$, and the reduced Method 3 iteration converges from every initial vector
$y^0$ to $x^*$. -/
theorem example31_reducedMethod3_converges (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    let R := example31MatrixR m μ
    let A := lcpMatrixA R
    let B := lcpMatrixB R
    let Ω := A.diagPart
    let q := -(R *ᵥ exampleZStar m)
    (A + B).IsHPlusMatrix ∧
      (Complementarity.IsLCPSolution R q (exampleZStar m) ∧
        ∀ z : Fin m × Fin m → ℝ, Complementarity.IsLCPSolution R q z → z = exampleZStar m) ∧
      (IsGAVESolution A B q (exampleXStar m) ∧
        ∀ x : Fin m × Fin m → ℝ, IsGAVESolution A B q x → x = exampleXStar m) ∧
      ∀ y₀ : Fin m × Fin m → ℝ,
        Tendsto (reducedMethod3Seq A B Ω q y₀) atTop (𝓝 (exampleXStar m)) := by
  intro R A B Ω q
  have hR : R.IsHPlusMatrix := (example31MatrixR_isHPlusMatrix m hμ).2.2.2.2
  have hd_pos : ∀ p : Fin m × Fin m, 0 < A.diag p := fun p ↦ by
    change 0 < R p p + (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) p p
    rw [one_apply_eq]
    linarith [hR.diag_pos p]
  obtain ⟨hAB, _, hlcp, hsol, hconv⟩ :=
    lcp_reducedMethod3_converges_of_isHPlusMatrix hR (diagPart_def A) hd_pos (exampleZStar_nonneg m)
  rw [← exampleXStar_eq_neg_half_exampleZStar] at hsol hconv
  exact ⟨hAB, hlcp, hsol, hconv⟩

/-- For the nonsymmetric block-tridiagonal family $R = \hat{R} + \mu I$ ($\mu > 0$) with
$\Omega = \mathrm{diag}(A)$ ($A = R + I$, $B = R - I$, $q = -Rz^*$), $z^* = (1, 2, \dots)^T$ is
the unique solution of $\mathrm{LCP}(q, R)$, $x^* = (-0.5, -1, \dots)^T$ is the unique solution of
the GAVE $Ax - B|x| = q$, and the reduced Method 3 iteration converges from every initial vector
$y^0$ to $x^*$. -/
theorem example32_reducedMethod3_converges (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    let R := example32MatrixR m μ
    let A := lcpMatrixA R
    let B := lcpMatrixB R
    let Ω := A.diagPart
    let q := -(R *ᵥ exampleZStar m)
    (A + B).IsHPlusMatrix ∧
      (Complementarity.IsLCPSolution R q (exampleZStar m) ∧
        ∀ z : Fin m × Fin m → ℝ, Complementarity.IsLCPSolution R q z → z = exampleZStar m) ∧
      (IsGAVESolution A B q (exampleXStar m) ∧
        ∀ x : Fin m × Fin m → ℝ, IsGAVESolution A B q x → x = exampleXStar m) ∧
      ∀ y₀ : Fin m × Fin m → ℝ,
        Tendsto (reducedMethod3Seq A B Ω q y₀) atTop (𝓝 (exampleXStar m)) := by
  intro R A B Ω q
  have hR : R.IsHPlusMatrix := (example32MatrixR_isHPlusMatrix m hμ).2.2.2
  have hd_pos : ∀ p : Fin m × Fin m, 0 < A.diag p := fun p ↦ by
    change 0 < R p p + (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) p p
    rw [one_apply_eq]
    linarith [hR.diag_pos p]
  obtain ⟨hAB, _, hlcp, hsol, hconv⟩ :=
    lcp_reducedMethod3_converges_of_isHPlusMatrix hR (diagPart_def A) hd_pos (exampleZStar_nonneg m)
  rw [← exampleXStar_eq_neg_half_exampleZStar] at hsol hconv
  exact ⟨hAB, hlcp, hsol, hconv⟩

end BlockTridiagonalExamples

end Papers.arxiv_2404_11822
