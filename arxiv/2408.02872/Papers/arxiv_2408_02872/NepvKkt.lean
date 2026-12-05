module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Dong-Hyun Jung,
   Jeonghun Park, Wonjae Shin, "Rate-Splitting for Joint Unicast and Multicast Transmission in
   LEO Satellite Networks with Non-Uniform Traffic Demand", arXiv:2408.02872 (v1),
   https://arxiv.org/abs/2408.02872v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02872.KktPrecoder
public import Papers.arxiv_2408_02872.KktPortion
public import Papers.arxiv_2408_02872.PowerIteration

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Combined NEPv Formulation, Block-Diagonal Inversions, and Joint KKT Stationarity

Formalization of Section III-B Step III (combined nonlinear eigenvalue problem for Problem
$\mathscr{P}_5$, equations (49)–(50)) and Remark 3 (concrete diagonal and $(K + 1)$-block-diagonal
inversions of $\mathbf{E}(\bar{\mathbf{f}}, \mathbf{v})$,
$\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})$, and $\mathbf{U}(\bar{\mathbf{f}}, \mathbf{v})$) of
Jaehyup Seong, Juha Park, Dong-Hyun Jung, Jeonghun Park, and Wonjae Shin, *Rate-Splitting for
Joint Unicast and Multicast Transmission in LEO Satellite Networks with Non-Uniform Traffic Demand*
(`arXiv:2408.02872v1`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* **Joint state indexing, stacking, and ambient dimension analysis**:
  * `Papers.arxiv_2408_02872.noumJointIdx`,
    `Papers.arxiv_2408_02872.card_noumJointIdx`,
    `Papers.arxiv_2408_02872.card_noumJointIdx_factored`,
    `Papers.arxiv_2408_02872.card_noumJointIdx_eq_paperDim_iff`,
    `Papers.arxiv_2408_02872.card_noumJointIdx_ne_paperDim_examples`.
  * `Papers.arxiv_2408_02872.noumStackJoint`,
    `Papers.arxiv_2408_02872.noumUnstackJointPrecoder`,
    `Papers.arxiv_2408_02872.noumUnstackJointPortion`.
* **Block-diagonal NEPv matrices, concrete block inversions, and joint KKT stationarity**:
  * `Papers.arxiv_2408_02872.noumMatrixUKkt`,
    `Papers.arxiv_2408_02872.noumMatrixWKkt`,
    `Papers.arxiv_2408_02872.posDef_noumMatrixUKkt`,
    `Papers.arxiv_2408_02872.posDef_noumMatrixWKkt`,
    `Papers.arxiv_2408_02872.noumMatrixUKkt_inv_eq_fromBlocks`,
    `Papers.arxiv_2408_02872.noumMatrixEKkt_inv_eq_diagonal`,
    `Papers.arxiv_2408_02872.noumMatrixBKkt_block`,
    `Papers.arxiv_2408_02872.posDef_noumMatrixBKkt_block`,
    `Papers.arxiv_2408_02872.noumMatrixBKkt_inv_eq_blockDiag`.
  * `Papers.arxiv_2408_02872.noumCombinedNepv_iff`,
    `Papers.arxiv_2408_02872.hasFDerivAt_noumP5Objective_joint`,
    `Papers.arxiv_2408_02872.noumJointKkt_of_combinedNepv`,
    `Papers.arxiv_2408_02872.noumJointKkt_iff_combinedNepv`.

## Source correspondence

In `arXiv.tex` (Section III-B Step III and Remark 3,
lines 1400–1456 and 1562–1569):
* ,  (Eqs. (49)–(50), lines 1400–1456): `noumJointIdx`–
  `noumJointKkt_iff_combinedNepv`.
* Remark 3 (lines 1562–1569): `noumMatrixUKkt_inv_eq_fromBlocks`, `noumMatrixEKkt_inv_eq_diagonal`,
  `noumMatrixBKkt_block`, `posDef_noumMatrixBKkt_block`, `isUnit_noumMatrixBKkt_block`,
  `noumMatrixBKkt_inv_eq_blockDiag`.

## Formalization Notes

In `arXiv:2408.02872v1` equation (50) (, lines 1447 and 1453), the ambient size
of the block-diagonal matrices
$\mathbf{U}(\bar{\mathbf{f}}, \mathbf{v}) =
\mathrm{blkdiag}(\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v}),
\mathbf{E}(\bar{\mathbf{f}}, \mathbf{v}))$ and
$\mathbf{W}(\bar{\mathbf{f}}, \mathbf{v}) =
\mathrm{blkdiag}(\mathbf{A}(\bar{\mathbf{f}}, \mathbf{v}),
\mathbf{D}(\bar{\mathbf{f}}, \mathbf{v}))$ is written as
$\mathbb{C}^{N_{\sf t}(K+2) \times N_{\sf t}(K+2)}$. Since
$\mathbf{A}, \mathbf{B} \in \mathbb{C}^{N_{\sf t}(K+1) \times N_{\sf t}(K+1)}$ and
$\mathbf{D}, \mathbf{E} \in \mathbb{R}^{(K+1) \times (K+1)}$, the stacked joint dimension is
$(K + 1) N_{\sf t} + (K + 1) = (K + 1)(N_{\sf t} + 1)$, which equals $N_{\sf t}(K + 2)$ if and
only if $K + 1 = N_{\sf t}$ (and differs in general, including the paper's benchmark configuration
$(K, N_{\sf t}) = (8, 36)$). See `card_noumJointIdx_eq_paperDim_iff`,
`card_noumJointIdx_ne_paperDim_examples`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_02872

open scoped BigOperators ComplexOrder

/-! ### Joint State Indexing, Stacking, and Dimension Analysis -/

section JointState

variable {K Nt : ℕ}

/-- Disjoint-union index type `(Fin (K + 1) × Fin Nt) ⊕ Fin (K + 1)` indexing the stacked precoding
vector $\bar{\mathbf{f}} \in \mathbb{C}^{(K+1) N_{\sf t}}$ on `Sum.inl` and the common-rate portion
vector $\mathbf{v} \in \mathbb{R}^{K+1}$ on `Sum.inr`. -/
abbrev noumJointIdx (K Nt : ℕ) : Type :=
  (Fin (K + 1) × Fin Nt) ⊕ Fin (K + 1)

/-- Exact cardinality $(K + 1) N_{\sf t} + (K + 1)$ of the joint state index type. -/
theorem card_noumJointIdx (K Nt : ℕ) :
    Fintype.card (noumJointIdx K Nt) = (K + 1) * Nt + (K + 1) := by
  simp only [noumJointIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- Factored cardinality $(K + 1)(N_{\sf t} + 1)$ of the joint state index type. -/
theorem card_noumJointIdx_factored (K Nt : ℕ) :
    Fintype.card (noumJointIdx K Nt) = (K + 1) * (Nt + 1) := by
  rw [card_noumJointIdx]
  ring

/-- The true joint dimension $(K + 1) N_{\sf t} + (K + 1)$ coincides with the expression
$N_{\sf t}(K + 2)$ if and only if $K + 1 = N_{\sf t}$. -/
theorem card_noumJointIdx_eq_paperDim_iff (K Nt : ℕ) :
    Fintype.card (noumJointIdx K Nt) = Nt * (K + 2) ↔ K + 1 = Nt := by
  rw [card_noumJointIdx]
  have h1 : (K + 1) * Nt + (K + 1) = K * Nt + Nt + (K + 1) := by ring
  have h2 : Nt * (K + 2) = K * Nt + Nt + Nt := by ring
  omega

/-- Concrete counterexamples $(K, N_{\sf t}) = (2, 4)$ and $(K, N_{\sf t}) = (8, 36)$ witnessing
that the joint state dimension $(K + 1)(N_{\sf t} + 1)$ differs from $N_{\sf t}(K + 2)$ whenever
$K + 1 \neq N_{\sf t}$. -/
theorem card_noumJointIdx_ne_paperDim_examples :
    Fintype.card (noumJointIdx 2 4) ≠ 4 * (2 + 2) ∧
      Fintype.card (noumJointIdx 8 36) ≠ 36 * (8 + 2) := by
  simp

/-- Stacks a complex precoding vector $\bar{\mathbf{f}} \in \mathbb{C}^{(K+1) N_{\sf t}}$ and a real
common-rate portion vector $\mathbf{v} \in \mathbb{R}^{K+1}$ into the joint complex vector
$[\bar{\mathbf{f}}^{\sf T}, \mathbf{v}^{\sf T}]^{\sf T}$. -/
def noumStackJoint (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumJointIdx K Nt → ℂ :=
  Sum.elim fBar (fun m ↦ (v m : ℂ))

theorem noumStackJoint_def (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumStackJoint fBar v = Sum.elim fBar (fun m ↦ (v m : ℂ)) := by rfl

@[simp, grind =]
theorem noumStackJoint_inl (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ)
    (p : Fin (K + 1) × Fin Nt) :
    noumStackJoint fBar v (Sum.inl p) = fBar p := by rfl

@[simp, grind =]
theorem noumStackJoint_inr (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ)
    (m : Fin (K + 1)) :
    noumStackJoint fBar v (Sum.inr m) = (v m : ℂ) := by rfl

theorem noumStackJoint_inr_re (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ)
    (m : Fin (K + 1)) :
    (noumStackJoint fBar v (Sum.inr m)).re = v m := by simp

theorem noumStackJoint_inr_im (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ)
    (m : Fin (K + 1)) :
    (noumStackJoint fBar v (Sum.inr m)).im = 0 := by simp

/-- Extracts the stacked complex precoding block $\bar{\mathbf{f}}$ from a joint state vector. -/
def noumUnstackJointPrecoder (z : noumJointIdx K Nt → ℂ) : Fin (K + 1) × Fin Nt → ℂ :=
  fun p ↦ z (Sum.inl p)

theorem noumUnstackJointPrecoder_def (z : noumJointIdx K Nt → ℂ) :
    noumUnstackJointPrecoder z = fun p ↦ z (Sum.inl p) := by rfl

@[simp, grind =]
theorem noumUnstackJointPrecoder_apply (z : noumJointIdx K Nt → ℂ) (p : Fin (K + 1) × Fin Nt) :
    noumUnstackJointPrecoder z p = z (Sum.inl p) := by rfl

/-- Extracts the real common-rate portion vector $\mathbf{v}$ from the real parts of the `Sum.inr`
coordinates of a joint state vector. -/
def noumUnstackJointPortion (z : noumJointIdx K Nt → ℂ) : Fin (K + 1) → ℝ :=
  fun m ↦ (z (Sum.inr m)).re

theorem noumUnstackJointPortion_def (z : noumJointIdx K Nt → ℂ) :
    noumUnstackJointPortion z = fun m ↦ (z (Sum.inr m)).re := by rfl

@[simp, grind =]
theorem noumUnstackJointPortion_apply (z : noumJointIdx K Nt → ℂ) (m : Fin (K + 1)) :
    noumUnstackJointPortion z m = (z (Sum.inr m)).re := by rfl

@[simp]
theorem noumUnstackJointPrecoder_noumStackJoint (fBar : Fin (K + 1) × Fin Nt → ℂ)
    (v : Fin (K + 1) → ℝ) :
    noumUnstackJointPrecoder (noumStackJoint fBar v) = fBar := by ext p; simp

@[simp]
theorem noumUnstackJointPortion_noumStackJoint (fBar : Fin (K + 1) × Fin Nt → ℂ)
    (v : Fin (K + 1) → ℝ) :
    noumUnstackJointPortion (noumStackJoint fBar v) = v := by ext m; simp

/-- Round-trip reconstruction of any joint state vector whose `Sum.inr` coordinates have zero
imaginary part. -/
theorem noumStackJoint_unstack_of_inr_im_eq_zero {z : noumJointIdx K Nt → ℂ}
    (him : ∀ m : Fin (K + 1), (z (Sum.inr m)).im = 0) :
    noumStackJoint (noumUnstackJointPrecoder z) (noumUnstackJointPortion z) = z := by
  ext (p | m)
  · simp
  · apply Complex.ext <;> simp [him m]

@[simp]
theorem noumStackJoint_zero :
    noumStackJoint (0 : Fin (K + 1) × Fin Nt → ℂ) (0 : Fin (K + 1) → ℝ) = 0 := by
  ext (p | m) <;> simp

/-- A stacked joint vector vanishes if and only if both its precoder block and portion block
vanish. -/
@[simp]
theorem noumStackJoint_eq_zero_iff {fBar : Fin (K + 1) × Fin Nt → ℂ} {v : Fin (K + 1) → ℝ} :
    noumStackJoint fBar v = 0 ↔ fBar = 0 ∧ v = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hf, hv⟩ ↦ by simp [hf, hv]⟩
  · rw [← noumUnstackJointPrecoder_noumStackJoint fBar v, h]; rfl
  · rw [← noumUnstackJointPortion_noumStackJoint fBar v, h]; ext m; simp

/-- Real scalar multiplication commutes with joint vector stacking. -/
theorem noumStackJoint_smul (c : ℝ) (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumStackJoint (c • fBar) (c • v) = c • noumStackJoint fBar v := by
  ext (p | m) <;> simp [Complex.real_smul]

end JointState

/-! ### Block-Diagonal NEPv Matrices, Remark 3 Inversions, and Joint KKT Stationarity -/

section CombinedNepvAndKkt

variable {K Nt : ℕ}

/-- Block-diagonal denominator NEPv matrix
$\mathbf{U}(\bar{\mathbf{f}}, \mathbf{v}) =
\mathrm{blkdiag}(\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v}),
\mathbf{E}(\bar{\mathbf{f}}, \mathbf{v}))$. -/
noncomputable def noumMatrixUKkt (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    Matrix (noumJointIdx K Nt) (noumJointIdx K Nt) ℂ :=
  Matrix.fromBlocks
    (noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) 0 0
    ((noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).map Complex.ofReal)

theorem noumMatrixUKkt_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumMatrixUKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v =
      Matrix.fromBlocks
        (noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) 0 0
        ((noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).map Complex.ofReal) := by rfl

/-- Block-diagonal numerator NEPv matrix
$\mathbf{W}(\bar{\mathbf{f}}, \mathbf{v}) =
\mathrm{blkdiag}(\mathbf{A}(\bar{\mathbf{f}}, \mathbf{v}),
\mathbf{D}(\bar{\mathbf{f}}, \mathbf{v}))$. -/
noncomputable def noumMatrixWKkt (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    Matrix (noumJointIdx K Nt) (noumJointIdx K Nt) ℂ :=
  Matrix.fromBlocks
    (noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) 0 0
    ((noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).map Complex.ofReal)

theorem noumMatrixWKkt_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumMatrixWKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v =
      Matrix.fromBlocks
        (noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) 0 0
        ((noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).map Complex.ofReal) := by rfl

private theorem map_ofReal_diagonal {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal d).map Complex.ofReal = Matrix.diagonal (fun m ↦ (d m : ℂ)) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

private theorem isHermitian_diagonal_ofReal {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal (fun m : ι ↦ (d m : ℂ))).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

private theorem posDef_diagonal_ofReal {ι : Type*} [Finite ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ m : ι, 0 < d m) :
    (Matrix.diagonal (fun m : ι ↦ (d m : ℂ))).PosDef := by
  cases nonempty_fintype ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_diagonal_ofReal d) fun x hx ↦ ?_
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hx
  have hsum :
      star x ⬝ᵥ (Matrix.diagonal (fun m : ι ↦ (d m : ℂ))).mulVec x =
        ((∑ m : ι, d m * Complex.normSq (x m) : ℝ) : ℂ) := by
    simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.ofReal_sum,
      Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.star_def, mul_left_comm, ← Complex.normSq_eq_conj_mul_self]
  rw [hsum, Complex.zero_lt_real]
  exact Finset.sum_pos' (fun m _ ↦ mul_nonneg (hd m).le (Complex.normSq_nonneg (x m)))
    ⟨m₀, Finset.mem_univ m₀, mul_pos (hd m₀) (Complex.normSq_pos.mpr hm₀)⟩

private theorem isHermitian_fromBlocks_zero {ι₁ ι₂ : Type*} {B : Matrix ι₁ ι₁ ℂ}
    {E : Matrix ι₂ ι₂ ℂ} (hB : B.IsHermitian) (hE : E.IsHermitian) :
    (Matrix.fromBlocks B 0 0 E).IsHermitian := by
  ext (i₁ | i₂) (j₁ | j₂)
  · simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hB.eq i₁) j₁
  · simp
  · simp
  · simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hE.eq i₂) j₂

private theorem posDef_fromBlocks_zero {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    {B : Matrix ι₁ ι₁ ℂ} {E : Matrix ι₂ ι₂ ℂ} (hB : B.PosDef) (hE : E.PosDef) :
    (Matrix.fromBlocks B 0 0 E).PosDef := by
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_fromBlocks_zero hB.isHermitian hE.isHermitian) fun x hx ↦ ?_
  let x₁ : ι₁ → ℂ := fun i ↦ x (Sum.inl i)
  let x₂ : ι₂ → ℂ := fun j ↦ x (Sum.inr j)
  have hx_eq : x = Sum.elim x₁ x₂ := by
    ext (i | j) <;> rfl
  have hquad :
      star x ⬝ᵥ (Matrix.fromBlocks B 0 0 E).mulVec x =
        star x₁ ⬝ᵥ B.mulVec x₁ + star x₂ ⬝ᵥ E.mulVec x₂ := by
    rw [hx_eq, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
      Pi.star_apply, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [hquad]
  by_cases hx₁ : x₁ = 0
  · have hx₂ : x₂ ≠ 0 := by
      intro hx₂
      apply hx
      rw [hx_eq, hx₁, hx₂]
      ext (i | j) <;> rfl
    exact add_pos_of_nonneg_of_pos (hB.posSemidef.dotProduct_mulVec_nonneg x₁)
      (hE.dotProduct_mulVec_pos hx₂)
  · exact add_pos_of_pos_of_nonneg (hB.dotProduct_mulVec_pos hx₁)
      (hE.posSemidef.dotProduct_mulVec_nonneg x₂)

/-- The block-diagonal denominator matrix $\mathbf{U}(\bar{\mathbf{f}}, \mathbf{v})$ is
Hermitian. -/
theorem isHermitian_noumMatrixUKkt (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    (noumMatrixUKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).IsHermitian := by
  rw [noumMatrixUKkt_def, noumMatrixEKkt_eq_diagonal, map_ofReal_diagonal]
  exact isHermitian_fromBlocks_zero
    (isHermitian_noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)
    (isHermitian_diagonal_ofReal _)

/-- The block-diagonal numerator matrix $\mathbf{W}(\bar{\mathbf{f}}, \mathbf{v})$ is Hermitian. -/
theorem isHermitian_noumMatrixWKkt (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    (noumMatrixWKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).IsHermitian := by
  rw [noumMatrixWKkt_def, noumMatrixDKkt_eq_diagonal, map_ofReal_diagonal]
  exact isHermitian_fromBlocks_zero
    (isHermitian_noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)
    (isHermitian_diagonal_ofReal _)

/-- Positive-definiteness of the block-diagonal denominator matrix
$\mathbf{U}(\bar{\mathbf{f}}, \mathbf{v})$. -/
theorem posDef_noumMatrixUKkt [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    (noumMatrixUKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).PosDef := by
  rw [noumMatrixUKkt_def, noumMatrixEKkt_eq_diagonal, map_ofReal_diagonal]
  exact posDef_fromBlocks_zero
    (posDef_noumMatrixBKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc.le hηMc.le hf v)
    (posDef_diagonal_ofReal
      (noumDiagEKkt_pos a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc fBar hv))

/-- Positive-definiteness of the block-diagonal numerator matrix
$\mathbf{W}(\bar{\mathbf{f}}, \mathbf{v})$. -/
theorem posDef_noumMatrixWKkt [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    (noumMatrixWKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).PosDef := by
  rw [noumMatrixWKkt_def, noumMatrixDKkt_eq_diagonal, map_ofReal_diagonal]
  exact posDef_fromBlocks_zero
    (posDef_noumMatrixAKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc.le hηMc.le hf v)
    (posDef_diagonal_ofReal
      (noumDiagDKkt_pos a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc fBar hv))

/-- Nonsingularity of $\mathbf{U}(\bar{\mathbf{f}}, \mathbf{v})$. -/
theorem isUnit_noumMatrixUKkt [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    IsUnit (noumMatrixUKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) :=
  (posDef_noumMatrixUKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf hv).isUnit

/-- Nonsingularity of $\mathbf{W}(\bar{\mathbf{f}}, \mathbf{v})$. -/
theorem isUnit_noumMatrixWKkt [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    IsUnit (noumMatrixWKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) :=
  (posDef_noumMatrixWKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf hv).isUnit

/-- Exact entrywise reciprocal diagonal inversion of $\mathbf{E}(\bar{\mathbf{f}}, \mathbf{v})$
in $\mathcal{O}(K + 1)$ scalar divisions. -/
theorem noumMatrixEKkt_inv_eq_diagonal [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ =
      Matrix.diagonal
        (fun m ↦ (noumDiagEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v m)⁻¹) := by
  rw [noumMatrixEKkt_eq_diagonal]
  exact gpiDiagonal_inv _ fun m ↦
    (noumDiagEKkt_pos a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc fBar hv m).ne'

/-- Block-diagonal inversion of $\mathbf{U}(\bar{\mathbf{f}}, \mathbf{v})$ into
$\mathrm{blkdiag}(\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})^{-1},
\mathbf{E}(\bar{\mathbf{f}}, \mathbf{v})^{-1})$. -/
theorem noumMatrixUKkt_inv_eq_fromBlocks [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    (noumMatrixUKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ =
      Matrix.fromBlocks
        (noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ 0 0
        (((noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹).map Complex.ofReal) := by
  have hB : IsUnit (noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) :=
    isUnit_noumMatrixBKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc.le hηMc.le hf v
  have hd_pos := noumDiagEKkt_pos a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc fBar hv
  have hE_map :
      (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).map Complex.ofReal =
        Matrix.diagonal
          (fun m ↦ (noumDiagEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v m : ℂ)) := by
    rw [noumMatrixEKkt_eq_diagonal, map_ofReal_diagonal]
  have hE_unit :
      IsUnit ((noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).map Complex.ofReal) := by
    rw [hE_map]
    exact (posDef_diagonal_ofReal hd_pos).isUnit
  rw [noumMatrixUKkt_def, gpiFromBlocks_inv _ _ hB hE_unit, hE_map,
    noumMatrixEKkt_inv_eq_diagonal a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc fBar hv,
    map_ofReal_diagonal,
    gpiDiagonal_inv _ fun m ↦ Complex.ofReal_ne_zero.mpr (hd_pos m).ne']
  simp [Complex.ofReal_inv]

/-- The $m$-th $N_{\sf t} \times N_{\sf t}$ diagonal submatrix block of
$\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})$ for stream index $m \in \mathrm{Fin}(K + 1)$. -/
noncomputable def noumMatrixBKkt_block (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ)
    (m : Fin (K + 1)) : Matrix (Fin Nt) (Fin Nt) ℂ :=
  Matrix.of fun i j : Fin Nt ↦
    noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v (m, i) (m, j)

theorem noumMatrixBKkt_block_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) (m : Fin (K + 1)) :
    noumMatrixBKkt_block a γ σnSq P α rTarget rTargetMc ηMc fBar v m =
      Matrix.of fun i j : Fin Nt ↦
        noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v (m, i) (m, j) := by rfl

@[simp, grind =]
theorem noumMatrixBKkt_block_apply (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ)
    (m : Fin (K + 1)) (i j : Fin Nt) :
    noumMatrixBKkt_block a γ σnSq P α rTarget rTargetMc ηMc fBar v m i j =
      noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v (m, i) (m, j) := by rfl

/-- Exact $(K + 1)$-block-diagonal decomposition of $\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})$ into
its $N_{\sf t} \times N_{\sf t}$ constituent blocks `noumMatrixBKkt_block`. -/
theorem noumMatrixBKkt_eq_blockDiag (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v =
      Matrix.of fun p q : Fin (K + 1) × Fin Nt ↦
        if p.1 = q.1 then
          noumMatrixBKkt_block a γ σnSq P α rTarget rTargetMc ηMc fBar v p.1 p.2 q.2
        else 0 := by
  ext ⟨m₁, i₁⟩ ⟨m₂, i₂⟩
  by_cases hm : m₁ = m₂
  · subst hm; simp
  · simp [hm, noumMatrixBKkt_offBlock_eq_zero a γ σnSq P α rTarget rTargetMc ηMc fBar v
      (p := (m₁, i₁)) (q := (m₂, i₂)) hm]

/-- Each $N_{\sf t} \times N_{\sf t}$ diagonal block `noumMatrixBKkt_block` is Hermitian. -/
theorem isHermitian_noumMatrixBKkt_block (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) (m : Fin (K + 1)) :
    (noumMatrixBKkt_block a γ σnSq P α rTarget rTargetMc ηMc fBar v m).IsHermitian := by
  have hB := isHermitian_noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v
  ext i j
  simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hB.eq (m, i)) (m, j)

/-- Every $N_{\sf t} \times N_{\sf t}$ diagonal block `noumMatrixBKkt_block` of
$\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})$ is Hermitian positive definite. -/
theorem posDef_noumMatrixBKkt_block [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 ≤ rTargetMc) (hηMc : 0 ≤ ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) (v : Fin (K + 1) → ℝ)
    (m : Fin (K + 1)) :
    (noumMatrixBKkt_block a γ σnSq P α rTarget rTargetMc ηMc fBar v m).PosDef := by
  have hB := posDef_noumMatrixBKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf v
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_noumMatrixBKkt_block a γ σnSq P α rTarget rTargetMc ηMc fBar v m) fun w hw ↦ ?_
  let wExt : Fin (K + 1) × Fin Nt → ℂ := fun p ↦ if p.1 = m then w p.2 else 0
  have hwExt_ne : wExt ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
    intro hzero
    exact hi₀ (by simpa [wExt] using congr_fun hzero (m, i₀))
  have hquad :
      star wExt ⬝ᵥ
          (noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec wExt =
        star w ⬝ᵥ
          (noumMatrixBKkt_block a γ σnSq P α rTarget rTargetMc ηMc fBar v m).mulVec w := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, wExt]
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte, noumMatrixBKkt_block_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hm'
        simp [hm']
      · intro hm_mem
        exact (hm_mem (Finset.mem_univ m)).elim
    · intro m' _ hm'
      simp [hm']
    · intro hm_mem
      exact (hm_mem (Finset.mem_univ m)).elim
  rw [← hquad]
  exact hB.dotProduct_mulVec_pos hwExt_ne

/-- Every $N_{\sf t} \times N_{\sf t}$ diagonal block `noumMatrixBKkt_block` of
$\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})$ is invertible (`IsUnit`). -/
theorem isUnit_noumMatrixBKkt_block [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 ≤ rTargetMc) (hηMc : 0 ≤ ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) (v : Fin (K + 1) → ℝ)
    (m : Fin (K + 1)) :
    IsUnit (noumMatrixBKkt_block a γ σnSq P α rTarget rTargetMc ηMc fBar v m) :=
  (posDef_noumMatrixBKkt_block a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf v m).isUnit

/-- Concrete blockwise inversion of $\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})$ via the inverses of
its $K + 1$ constituent $N_{\sf t} \times N_{\sf t}$ blocks `noumMatrixBKkt_block`. -/
theorem noumMatrixBKkt_inv_eq_blockDiag [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 ≤ rTargetMc) (hηMc : 0 ≤ ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) (v : Fin (K + 1) → ℝ) :
    (noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ =
      Matrix.of fun p q : Fin (K + 1) × Fin Nt ↦
        if p.1 = q.1 then
          (noumMatrixBKkt_block a γ σnSq P α rTarget rTargetMc ηMc fBar v p.1)⁻¹ p.2 q.2
        else 0 := by
  have hInv := (gpiBlockDiagProd_inv
    (noumMatrixBKkt_block a γ σnSq P α rTarget rTargetMc ηMc fBar v)
    (isUnit_noumMatrixBKkt_block a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf v)).2
  rwa [← noumMatrixBKkt_eq_blockDiag] at hInv

/-- Block-diagonal product decomposition of
$\mathbf{U}(\bar{\mathbf{f}}, \mathbf{v})^{-1} \mathbf{W}(\bar{\mathbf{f}}, \mathbf{v})$ into
$\mathrm{blkdiag}(\mathbf{B}^{-1}\mathbf{A}, \mathbf{E}^{-1}\mathbf{D})$. -/
theorem noumMatrixUKkt_inv_mul_noumMatrixWKkt [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    (noumMatrixUKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
        noumMatrixWKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v =
      Matrix.fromBlocks
        ((noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
          noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)
        0 0
        (((noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
          noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).map Complex.ofReal) := by
  rw [noumMatrixUKkt_inv_eq_fromBlocks a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf hv,
    noumMatrixWKkt_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  ext i j
  simp [Matrix.mul_apply]

/-- Action of the combined NEPv matrix
$\mathbf{U}(\bar{\mathbf{f}}, \mathbf{v})^{-1} \mathbf{W}(\bar{\mathbf{f}}, \mathbf{v})$ on a
stacked joint vector $[\bar{\mathbf{f}}^{\sf T}, \mathbf{v}^{\sf T}]^{\sf T}$. -/
theorem noumMatrixUKkt_inv_mul_noumMatrixWKkt_mulVec [NeZero K] (a : Fin K → Fin Nt → ℂ)
    (γ : Fin K → ℝ) (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k)
    (hσ : 0 < σnSq) (hP : 0 < P) {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    ((noumMatrixUKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
        noumMatrixWKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec
        (noumStackJoint fBar v) =
      noumStackJoint
        (((noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
          noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec fBar)
        (((noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
          noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v) := by
  rw [noumMatrixUKkt_inv_mul_noumMatrixWKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf hv,
    noumStackJoint_def, noumStackJoint_def, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add]
  congr 1
  ext m
  simp [Matrix.mulVec, dotProduct]

/-- Combined nonlinear eigenvalue problem equivalence: the stacked joint equation
$\mathbf{U}(\bar{\mathbf{f}}, \mathbf{v})^{-1} \mathbf{W}(\bar{\mathbf{f}}, \mathbf{v})
[\bar{\mathbf{f}}^{\sf T}, \mathbf{v}^{\sf T}]^{\sf T} =
\lambda(\bar{\mathbf{f}}, \mathbf{v}) [\bar{\mathbf{f}}^{\sf T}, \mathbf{v}^{\sf T}]^{\sf T}$
holds if and only if both the precoder NEPv
$\mathbf{B}^{-1}\mathbf{A}\bar{\mathbf{f}} = \lambda \bar{\mathbf{f}}$ and the portion NEPv
$\mathbf{E}^{-1}\mathbf{D}\mathbf{v} = \lambda \mathbf{v}$ hold simultaneously. -/
theorem noumCombinedNepv_iff [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    ((noumMatrixUKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
        noumMatrixWKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec
        (noumStackJoint fBar v) =
      (noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v : ℂ) • noumStackJoint fBar v ↔
      ((noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
          noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec fBar =
        (noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v : ℂ) • fBar ∧
      ((noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
          noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v =
        noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v • v := by
  rw [noumMatrixUKkt_inv_mul_noumMatrixWKkt_mulVec a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc
    hηMc hf hv]
  set lam := noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v
  have hrhs :
      (lam : ℂ) • noumStackJoint fBar v = noumStackJoint ((lam : ℂ) • fBar) (lam • v) := by
    ext (p | m) <;> simp
  rw [hrhs]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using congrArg noumUnstackJointPrecoder h
    · simpa using congrArg noumUnstackJointPortion h
  · rintro ⟨hf_eq, hv_eq⟩
    rw [hf_eq, hv_eq]

private theorem clm_prod_eq_zero_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (df : E₁ →L[ℝ] ℝ) (dv : E₂ →L[ℝ] ℝ) :
    df.comp (ContinuousLinearMap.fst ℝ E₁ E₂) + dv.comp (ContinuousLinearMap.snd ℝ E₁ E₂) = 0 ↔
      df = 0 ∧ dv = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext h₁
      simpa using ContinuousLinearMap.ext_iff.mp h (h₁, 0)
    · ext h₂
      simpa using ContinuousLinearMap.ext_iff.mp h (0, h₂)
  · rintro ⟨rfl, rfl⟩
    simp

/-- Joint real Fréchet derivative of the unconstrained Problem $\mathscr{P}_5$ objective
$(\bar{\mathbf{f}}, \mathbf{v}) \mapsto f(\bar{\mathbf{f}}, \mathbf{v})$ on the product space
`((Fin (K + 1) × Fin Nt → ℂ) × (Fin (K + 1) → ℝ))`. -/
theorem hasFDerivAt_noumP5Objective_joint [NeZero K]
    (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) {α : ℝ} (hα : α ≠ 0)
    (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0)
    {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    HasFDerivAt
      (fun p : (Fin (K + 1) × Fin Nt → ℂ) × (Fin (K + 1) → ℝ) ↦
        noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc p.1 p.2)
      ((noumComplexInnerCLM
          (-(4 / (Real.log 2 * noumLambdaNum a γ σnSq P α rTarget fBar v)) •
            ((noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec fBar -
              (noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v) •
                (noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec fBar))).comp
          (ContinuousLinearMap.fst ℝ (Fin (K + 1) × Fin Nt → ℂ) (Fin (K + 1) → ℝ)) +
        (noumRealInnerCLM
          (-(4 * noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) /
              noumLambdaNum a γ σnSq P α rTarget fBar v) •
            ((noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v -
              noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v •
                (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v))).comp
          (ContinuousLinearMap.snd ℝ (Fin (K + 1) × Fin Nt → ℂ) (Fin (K + 1) → ℝ)))
      (fBar, v) := by
  let E₁ := Fin (K + 1) × Fin Nt → ℂ
  let E₂ := Fin (K + 1) → ℝ
  let F : E₁ × E₂ → ℝ := fun p ↦ noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc p.1 p.2
  have hdL : DifferentiableAt ℝ
      (fun p : E₁ × E₂ ↦ noumLogSumExp α (noumRayleighCommonRate a γ σnSq P p.1)) (fBar, v) :=
    DifferentiableAt.comp (g := fun x ↦ noumLogSumExp α (noumRayleighCommonRate a γ σnSq P x))
      (fBar, v)
      (hasFDerivAt_noumLogSumExp_commonRate a γ σnSq P hα hγ hσ hP hf).differentiableAt
      differentiableAt_fst
  have hdRatio : ∀ m : Fin (K + 1),
      DifferentiableAt ℝ (fun p : E₁ × E₂ ↦ noumPortionRatio p.2 m) (fBar, v) := fun m ↦
    DifferentiableAt.comp (g := fun y ↦ noumPortionRatio y m) (fBar, v)
      (hasFDerivAt_noumPortionRatio_portionRatio hv m).differentiableAt differentiableAt_snd
  have hdPriv : ∀ j : Fin K,
      DifferentiableAt ℝ (fun p : E₁ × E₂ ↦ noumRayleighPrivateRate a γ σnSq P p.1 j) (fBar, v) :=
    fun j ↦ DifferentiableAt.comp (g := fun x ↦ noumRayleighPrivateRate a γ σnSq P x j) (fBar, v)
      (hasFDerivAt_noumRayleighPrivateRate a γ σnSq P j (hγ j) hσ hP hf).differentiableAt
      differentiableAt_fst
  have hdUni : ∀ j : Fin K,
      DifferentiableAt ℝ
        (fun p : E₁ × E₂ ↦
          (rTarget j - (noumRayleighPrivateRate a γ σnSq P p.1 j +
            noumCommonPortionUnicast a γ σnSq P α p.1 p.2 j)) ^ 2)
        (fBar, v) := by
    intro j
    simp_rw [noumCommonPortionUnicast_def]
    exact ((differentiableAt_const (rTarget j)).sub
      ((hdPriv j).add ((hdRatio (Fin.castSucc j)).mul hdL))).pow 2
  have hdMc : DifferentiableAt ℝ
      (fun p : E₁ × E₂ ↦
        ηMc * (rTargetMc - noumCommonPortionMulticast a γ σnSq P α p.1 p.2) ^ 2)
      (fBar, v) := by
    simp_rw [noumCommonPortionMulticast_def]
    exact (((differentiableAt_const rTargetMc).sub
      ((hdRatio (Fin.last K)).mul hdL)).pow 2).const_mul ηMc
  have hDiff : DifferentiableAt ℝ F (fBar, v) := by
    have hfun : F = fun p : E₁ × E₂ ↦
        (∑ j : Fin K,
          (rTarget j - (noumRayleighPrivateRate a γ σnSq P p.1 j +
            noumCommonPortionUnicast a γ σnSq P α p.1 p.2 j)) ^ 2) +
          ηMc * (rTargetMc - noumCommonPortionMulticast a γ σnSq P α p.1 p.2) ^ 2 := by
      ext p
      exact noumP5Objective_def a γ σnSq P α rTarget rTargetMc ηMc p.1 p.2
    rw [hfun]
    exact (DifferentiableAt.fun_sum fun j _ ↦ hdUni j).add hdMc
  have hJoint := hDiff.hasFDerivAt
  have hdf := hasFDerivAt_noumP5Objective_precoder a γ σnSq P hα hγ hσ hP rTarget rTargetMc ηMc hf v
  have hdv := hasFDerivAt_noumP5Objective_portion a γ σnSq P α rTarget rTargetMc ηMc fBar hv
  have hCompF :=
    HasFDerivAt.comp (g := F) fBar hJoint (hasFDerivAt_prodMk_left (𝕜 := ℝ) fBar v)
  have hCompV :=
    HasFDerivAt.comp (g := F) v hJoint (hasFDerivAt_prodMk_right (𝕜 := ℝ) fBar v)
  have hInl := hCompF.unique hdf
  have hInr := hCompV.unique hdv
  refine hJoint.congr_fderiv ?_
  rw [← hInl, ← hInr]
  ext h <;> simp [Prod.mk_zero_zero]

/-- Unconditional sufficiency of the combined NEPv for joint first-order KKT stationarity of
Problem $\mathscr{P}_5$ on the product space: any solution of the combined NEPv satisfies
$\mathrm{fderiv}\ \mathbb{R}\ f\ (\bar{\mathbf{f}}, \mathbf{v}) = 0$. -/
theorem noumJointKkt_of_combinedNepv [NeZero K]
    (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) {α : ℝ} (hα : 0 < α)
    (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0)
    {v : Fin (K + 1) → ℝ} (hv : v ≠ 0)
    (hNepv :
      ((noumMatrixUKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
          noumMatrixWKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec
          (noumStackJoint fBar v) =
        (noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v : ℂ) • noumStackJoint fBar v) :
    fderiv ℝ
      (fun p : (Fin (K + 1) × Fin Nt → ℂ) × (Fin (K + 1) → ℝ) ↦
        noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc p.1 p.2)
      (fBar, v) = 0 := by
  obtain ⟨hfNepv, hvNepv⟩ :=
    (noumCombinedNepv_iff a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf hv).mp hNepv
  have hdf0 :
      fderiv ℝ (fun x ↦ noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc x v) fBar = 0 :=
    (noumKktPrecoder_iff a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc.le hηMc.le hf v).mpr hfNepv
  have hdv0 :
      fderiv ℝ (fun y ↦ noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar y) v = 0 :=
    noumKktPortion_of_eigenvector a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc fBar hv hvNepv
  rw [(hasFDerivAt_noumP5Objective_precoder a γ σnSq P hα.ne' hγ hσ hP rTarget rTargetMc ηMc hf
    v).fderiv] at hdf0
  rw [fderiv_noumP5Objective_portion a γ σnSq P α rTarget rTargetMc ηMc fBar hv] at hdv0
  rw [(hasFDerivAt_noumP5Objective_joint a γ σnSq P hα.ne' hγ hσ hP rTarget rTargetMc ηMc hf
    hv).fderiv, clm_prod_eq_zero_iff]
  exact ⟨hdf0, hdv0⟩

/-- Full joint first-order KKT equivalence for Problem $\mathscr{P}_5$: when the LogSumExp common
rate is nonzero, joint Fréchet stationarity
$\mathrm{fderiv}\ \mathbb{R}\ f\ (\bar{\mathbf{f}}, \mathbf{v}) = 0$ holds if and only if
$(\bar{\mathbf{f}}, \mathbf{v})$ satisfies the combined NEPv. -/
theorem noumJointKkt_iff_combinedNepv [NeZero K]
    (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ) {α : ℝ} (hα : 0 < α)
    (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0)
    {v : Fin (K + 1) → ℝ} (hv : v ≠ 0)
    (hLSE : noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) ≠ 0) :
    fderiv ℝ
      (fun p : (Fin (K + 1) × Fin Nt → ℂ) × (Fin (K + 1) → ℝ) ↦
        noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc p.1 p.2)
      (fBar, v) = 0 ↔
      ((noumMatrixUKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
          noumMatrixWKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec
          (noumStackJoint fBar v) =
        (noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v : ℂ) • noumStackJoint fBar v := by
  rw [(hasFDerivAt_noumP5Objective_joint a γ σnSq P hα.ne' hγ hσ hP rTarget rTargetMc ηMc hf
    hv).fderiv, clm_prod_eq_zero_iff,
    ← (hasFDerivAt_noumP5Objective_precoder a γ σnSq P hα.ne' hγ hσ hP rTarget rTargetMc ηMc hf
      v).fderiv,
    ← fderiv_noumP5Objective_portion a γ σnSq P α rTarget rTargetMc ηMc fBar hv,
    noumKktPrecoder_iff a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc.le hηMc.le hf v,
    noumKktPortion_iff a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc fBar hv hLSE,
    noumCombinedNepv_iff a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf hv]

end CombinedNepvAndKkt

end Papers.arxiv_2408_02872

end
