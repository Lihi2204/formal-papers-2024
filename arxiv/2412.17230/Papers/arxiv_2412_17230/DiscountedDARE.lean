module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Guo, Xiushan Jiang, Weihai Zhang,
   "Model-free stochastic linear quadratic design by semidefinite programming",
   arXiv:2412.17230, https://arxiv.org/abs/2412.17230. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Discounted Discrete-Time Algebraic Riccati Equation and SLQ Foundations

Foundational discounted DARE theory for discrete-time stochastic linear quadratic (SLQ) control
with additive noise and discount factor $r \in (0, 1]$ on canonical `Matrix` carriers over
$\mathbb{R}$, under standard Lean axioms:

1. **Admissible and discount-admissible feedback gains**: `IsAdmissibleGain` (Schur stability of
   $A + B L$) and `IsDiscountAdmissibleGain` (Schur stability of $\sqrt{r} (A + B L)$), together
   with contraction scaling (`isSchurStable_smul_of_isSchurStable`) and inclusion for
   $r \in [0, 1]$.
2. **Discounted Riccati operator, gain, and DARE**: `discountedRiccatiStep`, `discountedGain`,
   `IsStabilizingDiscountedDARE`, and exact scaling equivalences reducing discounted DARE objects
   at $r \ge 0$ to undiscounted `Matrix.riccatiStep`, `Matrix.lqrGain`, and
   `Matrix.IsStabilizingDARE` at $(\sqrt{r} A, \sqrt{r} B)$.
3. **Existence, uniqueness, optimal Q-function matrix $H^*$, and Bellman identity**: scaling
   invariance of stabilizability and detectability for contractions, `CFC.sqrt` detectability for
   positive definite state weights, unique stabilizing discounted DARE solution `discountedPStar`,
   optimal gain `discountedLStar`, Q-function block matrix `discountedHStar`, its symmetry,
   positive semidefiniteness, Schur complement identity, and Bellman identity.
4. **Stein SLQ cost and completion of squares**: `slqCostStein`, global completion-of-squares
   decomposition `slqCostStein_eq_completion_of_squares`, global optimality lower bound, and
   uniqueness of the optimal gain `discountedLStar` when $M_0 \succ 0$.
5. **Monotonicity in the discount factor and left-limit stability**: Loewner monotonicity of
   `discountedPStar` in $r \in (0, 1]$, left-limit convergence of `discountedPStar` and
   `discountedLStar` as $r \to 1^-$, and eventual admissibility of `discountedLStar` near $r = 1$.

## Main declarations

- `IsDiscountAdmissibleGain`, `IsAdmissibleGain`, `isSchurStable_smul_of_isSchurStable`,
  `IsAdmissibleGain.isDiscountAdmissibleGain`.
- `discountedRiccatiStep`, `discountedGain`, `IsStabilizingDiscountedDARE`,
  `discountedRiccatiStep_eq_riccatiStep_sqrt`, `riccatiStep_sqrt_eq_riccatiStep_smul`,
  `discountedGain_eq_neg_lqrGain_sqrt`, `isStabilizingDiscountedDARE_iff_sqrt`.
- `isStabilizable_smul`, `isDetectable_smul`, `isDetectable_cfc_sqrt_of_posDef`,
  `discountedPStar`, `discountedLStar`, `discountedHStar`,
  `isStabilizingDiscountedDARE_discountedPStar`, `existsUnique_isStabilizingDiscountedDARE`,
  `discountedLStar_eq_neg_inv_mul_transpose`, `discountedHStar_schur_eq_discountedPStar`,
  `discountedHStar_bellman_eq_zero`, `discountedHStar_posSemidef`.
- `slqCostStein`, `slqCostStein_eq_completion_of_squares`,
  `discountedPStar_trace_le_slqCostStein`, `slqCostStein_eq_iff`.
- `posSemidef_discountedPStar_sub_of_le`, `tendsto_discountedPStar_one`,
  `tendsto_discountedLStar_one`, `eventually_isAdmissibleGain_discountedLStar`.

## Source correspondence

Formalizes the discounted infinite-horizon DARE, Q-function block matrix $H^*$, and near-unit
discount stability foundations from Section 2 of Guo–Jiang–Zhang (`arXiv:2412.17230`). Note that
`isStabilizable_smul` requires contraction scaling $|c| \le 1$ (not merely $c \ne 0$).

-/

public section

open Filter
open scoped Topology Matrix MatrixOrder

namespace Papers.arxiv_2412_17230

/-! ### Private matrix positivity, trace, and continuity helpers -/

section PrivateHelpers

private lemma tendsto_matrix_iff {ι m n R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hS.eq, Matrix.mul_assoc]

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), Matrix.vecMul_transpose]

private lemma smul_transpose_mul_smul {n m : Type*} [Fintype n] (c : ℝ)
    (X : Matrix n m ℝ) (P : Matrix n n ℝ) {k : Type*} (Y : Matrix n k ℝ) :
    (c • X)ᵀ * P * (c • Y) = (c * c) • (Xᵀ * P * Y) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma abs_apply_le_trace_of_posSemidef {n : Type*} [Fintype n]
    {D : Matrix n n ℝ} (hD : D.PosSemidef) (i j : n) : |D i j| ≤ D.trace := by
  classical
  have hsymm : D.IsSymm := hD.isHermitian.isSymm
  have hquad (s : ℝ) : 0 ≤ D i i + 2 * s * D i j + s ^ 2 * D j j := by
    have hv := hD.dotProduct_mulVec_nonneg (Pi.single i 1 + s • Pi.single j 1)
    have hmul : D *ᵥ (Pi.single i 1 + s • Pi.single j 1) = fun k ↦ D k i + s * D k j := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      ext k
      simp
    have hji : D j i = D i j := by simpa using (hsymm.apply j i).symm
    rw [star_trivial, hmul, add_dotProduct, smul_dotProduct] at hv
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_eq_mul] at hv
    rw [hji] at hv
    linarith
  have hpos := hquad 1
  have hneg := hquad (-1)
  have hsum_abs : 2 * |D i j| ≤ D i i + D j j := by
    rcases abs_cases (D i j) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> linarith
  have hdi : D i i ≤ D.trace := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply]
    exact Finset.single_le_sum (f := fun k ↦ D k k) (fun k _ ↦ hD.diag_nonneg) (Finset.mem_univ i)
  have hdj : D j j ≤ D.trace := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply]
    exact Finset.single_le_sum (f := fun k ↦ D k k) (fun k _ ↦ hD.diag_nonneg) (Finset.mem_univ j)
  linarith

private lemma continuous_riccatiIter_sqrt {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (k : ℕ) :
    Continuous (fun r : ℝ ↦ Matrix.riccatiIter (√r • A) (√r • B) Q R 0 k) := by
  induction k with
  | zero =>
    simpa only [Matrix.riccatiIter_zero] using continuous_const
  | succ k ih =>
    simp_rw [Matrix.riccatiIter_succ, Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
    have hA : Continuous (fun r : ℝ ↦ √r • A) := Real.continuous_sqrt.smul continuous_const
    have hB : Continuous (fun r : ℝ ↦ √r • B) := Real.continuous_sqrt.smul continuous_const
    have hS : Continuous (fun r : ℝ ↦
        R + (√r • B)ᵀ * Matrix.riccatiIter (√r • A) (√r • B) Q R 0 k * (√r • B)) :=
      continuous_const.add ((hB.matrix_transpose.matrix_mul ih).matrix_mul hB)
    have hSinv : Continuous (fun r : ℝ ↦
        (R + (√r • B)ᵀ * Matrix.riccatiIter (√r • A) (√r • B) Q R 0 k * (√r • B))⁻¹) := by
      rw [continuous_iff_continuousAt]
      intro r
      have hP_psd := Matrix.posSemidef_riccatiIter (√r • A) (√r • B) hQ hR
        Matrix.PosSemidef.zero k
      have hSr_pos :
          (R + (√r • B)ᵀ * Matrix.riccatiIter (√r • A) (√r • B) Q R 0 k * (√r • B)).PosDef :=
        Matrix.posDef_lqrControlHessian (√r • B) hR hP_psd
      exact hS.continuousAt.matrix_inv hSr_pos.det_pos.ne'
    have h1 : Continuous (fun r : ℝ ↦
        Q + (√r • A)ᵀ * Matrix.riccatiIter (√r • A) (√r • B) Q R 0 k * (√r • A)) :=
      continuous_const.add ((hA.matrix_transpose.matrix_mul ih).matrix_mul hA)
    have h2 : Continuous (fun r : ℝ ↦
        (√r • A)ᵀ * Matrix.riccatiIter (√r • A) (√r • B) Q R 0 k * (√r • B) *
          (R + (√r • B)ᵀ * Matrix.riccatiIter (√r • A) (√r • B) Q R 0 k * (√r • B))⁻¹ *
          ((√r • B)ᵀ * Matrix.riccatiIter (√r • A) (√r • B) Q R 0 k * (√r • A))) :=
      ((((hA.matrix_transpose.matrix_mul ih).matrix_mul hB).matrix_mul hSinv).matrix_mul
        ((hB.matrix_transpose.matrix_mul ih).matrix_mul hA))
    exact h1.sub h2

end PrivateHelpers

/-! ### Admissible and discount-admissible feedback gains -/

section AdmissibleGains

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- A feedback gain matrix `L : Matrix m n ℝ` is **discount-admissible** for `(A, B)` and
discount factor `r : ℝ` if the discounted closed-loop transition matrix `√r • (A + B * L)` is
Schur stable. -/
@[expose] def IsDiscountAdmissibleGain [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (r : ℝ)
    (L : Matrix m n ℝ) : Prop :=
  (√r • (A + B * L)).IsSchurStable

/-- Definitional unfolding of `IsDiscountAdmissibleGain`. -/
theorem isDiscountAdmissibleGain_def [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (r : ℝ)
    (L : Matrix m n ℝ) :
    IsDiscountAdmissibleGain A B r L = (√r • (A + B * L)).IsSchurStable := rfl

/-- Characterization of `IsDiscountAdmissibleGain`: `(√r • (A + B * L)).IsSchurStable`. -/
@[simp, grind =]
lemma isDiscountAdmissibleGain_iff [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {r : ℝ}
    {L : Matrix m n ℝ} :
    IsDiscountAdmissibleGain A B r L ↔ (√r • (A + B * L)).IsSchurStable :=
  Iff.rfl

/-- A feedback gain matrix `L : Matrix m n ℝ` is **admissible** (mean-square stabilizing) for
`(A, B)` if `A + B * L` is Schur stable. -/
@[expose] def IsAdmissibleGain [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (L : Matrix m n ℝ) : Prop :=
  (A + B * L).IsSchurStable

/-- Definitional unfolding of `IsAdmissibleGain`. -/
theorem isAdmissibleGain_def [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (L : Matrix m n ℝ) :
    IsAdmissibleGain A B L = (A + B * L).IsSchurStable := rfl

/-- Characterization of `IsAdmissibleGain`: `(A + B * L).IsSchurStable`. -/
@[simp, grind =]
lemma isAdmissibleGain_iff [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {L : Matrix m n ℝ} :
    IsAdmissibleGain A B L ↔ (A + B * L).IsSchurStable :=
  Iff.rfl

/-- Scaling a Schur-stable matrix `A` by any scalar `c` with `|c| ≤ 1` preserves Schur
stability. -/
theorem isSchurStable_smul_of_isSchurStable {A : Matrix n n ℝ} (hA : A.IsSchurStable) {c : ℝ}
    (hc : |c| ≤ 1) : (c • A).IsSchurStable := by
  rw [Matrix.isSchurStable_iff] at hA ⊢
  rw [tendsto_matrix_iff] at hA ⊢
  intro i j
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖(A ^ k) i j‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (hA i j)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hnorm_lim
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_pow,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg c) hc)

/-- Every admissible gain `L` for `(A, B)` is also discount-admissible for every discount factor
`r ∈ [0, 1]`. -/
theorem IsAdmissibleGain.isDiscountAdmissibleGain [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) {L : Matrix m n ℝ}
    (hL : IsAdmissibleGain A B L) : IsDiscountAdmissibleGain A B r L := by
  rw [isDiscountAdmissibleGain_iff]
  have hsqrt_abs : |√r| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg r)]
    exact (Real.sqrt_le_one).mpr hr.2
  exact isSchurStable_smul_of_isSchurStable (isAdmissibleGain_iff.mp hL) hsqrt_abs

end AdmissibleGains

/-! ### Discounted Riccati operator, gain, DARE, and scaling bridge -/

section DiscountedDARE

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- The **discounted discrete-time Riccati operator**
$\mathcal{T}_{A, B, Q, R, r}(P) = Q + r A^\top P A -
r^2 A^\top P B (R + r B^\top P B)^{-1} B^\top P A$. -/
@[expose] noncomputable def discountedRiccatiStep (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  Q + r • (Aᵀ * P * A) - r ^ 2 • (Aᵀ * P * B * (R + r • (Bᵀ * P * B))⁻¹ * (Bᵀ * P * A))

/-- Definitional formula for `discountedRiccatiStep`. -/
theorem discountedRiccatiStep_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (P : Matrix n n ℝ) :
    discountedRiccatiStep A B Q R r P =
      Q + r • (Aᵀ * P * A) -
        r ^ 2 • (Aᵀ * P * B * (R + r • (Bᵀ * P * B))⁻¹ * (Bᵀ * P * A)) :=
  rfl

/-- Entrywise evaluation of `discountedRiccatiStep`. -/
@[simp, grind =]
lemma discountedRiccatiStep_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (P : Matrix n n ℝ) (i j : n) :
    discountedRiccatiStep A B Q R r P i j =
      (Q + r • (Aᵀ * P * A) -
        r ^ 2 • (Aᵀ * P * B * (R + r • (Bᵀ * P * B))⁻¹ * (Bᵀ * P * A))) i j :=
  rfl

/-- The **discounted optimal feedback gain**
$L(A, B, R, r, P) = -r (R + r B^\top P B)^{-1} B^\top P A$ associated with `P`. -/
@[expose] noncomputable def discountedGain (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (r : ℝ) (P : Matrix n n ℝ) : Matrix m n ℝ :=
  -(r • ((R + r • (Bᵀ * P * B))⁻¹ * (Bᵀ * P * A)))

/-- Definitional formula for `discountedGain`. -/
theorem discountedGain_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (r : ℝ) (P : Matrix n n ℝ) :
    discountedGain A B R r P = -(r • ((R + r • (Bᵀ * P * B))⁻¹ * (Bᵀ * P * A))) :=
  rfl

/-- Entrywise evaluation of `discountedGain`. -/
@[simp, grind =]
lemma discountedGain_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (r : ℝ) (P : Matrix n n ℝ) (i : m) (j : n) :
    discountedGain A B R r P i j =
      (-(r • ((R + r • (Bᵀ * P * B))⁻¹ * (Bᵀ * P * A)))) i j :=
  rfl

/-- A matrix `P : Matrix n n ℝ` is a **stabilizing discounted DARE solution** for
`(A, B, Q, R, r)` if `P.PosSemidef`, `discountedRiccatiStep A B Q R r P = P`, and
`discountedGain A B R r P` is discount-admissible. -/
@[expose] def IsStabilizingDiscountedDARE [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (P : Matrix n n ℝ) : Prop :=
  P.PosSemidef ∧
    discountedRiccatiStep A B Q R r P = P ∧
    IsDiscountAdmissibleGain A B r (discountedGain A B R r P)

/-- Definitional unfolding of `IsStabilizingDiscountedDARE`. -/
theorem isStabilizingDiscountedDARE_def [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (P : Matrix n n ℝ) :
    IsStabilizingDiscountedDARE A B Q R r P =
      (P.PosSemidef ∧
        discountedRiccatiStep A B Q R r P = P ∧
        IsDiscountAdmissibleGain A B r (discountedGain A B R r P)) :=
  rfl

/-- Characterization of `IsStabilizingDiscountedDARE`. -/
@[simp, grind =]
lemma isStabilizingDiscountedDARE_iff [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} {P : Matrix n n ℝ} :
    IsStabilizingDiscountedDARE A B Q R r P ↔
      P.PosSemidef ∧
        discountedRiccatiStep A B Q R r P = P ∧
        IsDiscountAdmissibleGain A B r (discountedGain A B R r P) :=
  Iff.rfl

/-- For `0 ≤ r`, `discountedRiccatiStep A B Q R r P` equals the undiscounted Riccati operator
`Matrix.riccatiStep (√r • A) (√r • B) Q R P`. -/
theorem discountedRiccatiStep_eq_riccatiStep_sqrt (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) {r : ℝ} (hr : 0 ≤ r) (P : Matrix n n ℝ) :
    discountedRiccatiStep A B Q R r P = Matrix.riccatiStep (√r • A) (√r • B) Q R P := by
  rw [discountedRiccatiStep_def, Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
  rw [smul_transpose_mul_smul (√r) A P A, smul_transpose_mul_smul (√r) A P B,
    smul_transpose_mul_smul (√r) B P B, smul_transpose_mul_smul (√r) B P A,
    Real.mul_self_sqrt hr]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq]

/-- For `0 ≤ r`, `Matrix.riccatiStep (√r • A) (√r • B) Q R P` equals
`Matrix.riccatiStep A B Q R (r • P)`. -/
theorem riccatiStep_sqrt_eq_riccatiStep_smul (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) {r : ℝ} (hr : 0 ≤ r) (P : Matrix n n ℝ) :
    Matrix.riccatiStep (√r • A) (√r • B) Q R P = Matrix.riccatiStep A B Q R (r • P) := by
  rw [← discountedRiccatiStep_eq_riccatiStep_sqrt A B Q R hr P, discountedRiccatiStep_def,
    Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq]

/-- For `0 ≤ r`, `discountedGain A B R r P` equals `-Matrix.lqrGain (√r • A) (√r • B) R P`. -/
theorem discountedGain_eq_neg_lqrGain_sqrt (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) {r : ℝ} (hr : 0 ≤ r) (P : Matrix n n ℝ) :
    discountedGain A B R r P = -Matrix.lqrGain (√r • A) (√r • B) R P := by
  rw [discountedGain_def, Matrix.lqrGain_def, Matrix.lqrControlHessian_def]
  rw [smul_transpose_mul_smul (√r) B P B, smul_transpose_mul_smul (√r) B P A,
    Real.mul_self_sqrt hr, Matrix.mul_smul]

/-- For `0 ≤ r`, `P` is a stabilizing discounted DARE solution for `(A, B, Q, R, r)` if and only
if `P` is a stabilizing DARE solution for `(√r • A, √r • B, Q, R)`. -/
theorem isStabilizingDiscountedDARE_iff_sqrt [DecidableEq n] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ} (hr : 0 ≤ r)
    {P : Matrix n n ℝ} :
    IsStabilizingDiscountedDARE A B Q R r P ↔ Matrix.IsStabilizingDARE (√r • A) (√r • B) Q R P := by
  rw [isStabilizingDiscountedDARE_iff, Matrix.isStabilizingDARE_iff,
    discountedRiccatiStep_eq_riccatiStep_sqrt A B Q R hr P,
    discountedGain_eq_neg_lqrGain_sqrt A B R hr P, isDiscountAdmissibleGain_iff]
  have hcl : √r • (A + B * -Matrix.lqrGain (√r • A) (√r • B) R P) =
      √r • A - (√r • B) * Matrix.lqrGain (√r • A) (√r • B) R P := by
    rw [Matrix.mul_neg, smul_add, smul_neg, Matrix.smul_mul, sub_eq_add_neg]
  rw [hcl]

end DiscountedDARE

/-! ### Existence, uniqueness, optimal Q-function matrix `H*`, and Bellman identity -/

section ExistenceAndHStar

/-- Scaling a stabilizable pair `(A, B)` by `c` with `|c| ≤ 1` preserves stabilizability. -/
theorem isStabilizable_smul {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hstab : Matrix.IsStabilizable A B) {c : ℝ}
    (hc : |c| ≤ 1) : Matrix.IsStabilizable (c • A) (c • B) := by
  obtain ⟨K, hK⟩ := Matrix.isStabilizable_iff.mp hstab
  refine Matrix.isStabilizable_iff.mpr ⟨K, ?_⟩
  rw [Matrix.smul_mul, ← smul_sub]
  exact isSchurStable_smul_of_isSchurStable hK hc

/-- Scaling the state matrix of a detectable pair `(A, C)` by `c` with `|c| ≤ 1` preserves
detectability. -/
theorem isDetectable_smul {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} (hdet : Matrix.IsDetectable A C) {c : ℝ}
    (hc : |c| ≤ 1) : Matrix.IsDetectable (c • A) C := by
  obtain ⟨L, hL⟩ := Matrix.isDetectable_iff.mp hdet
  refine Matrix.isDetectable_iff.mpr ⟨c • L, ?_⟩
  rw [Matrix.smul_mul, ← smul_sub]
  exact isSchurStable_smul_of_isSchurStable hL hc

/-- For any positive semidefinite real matrix `Q`, `(CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q`. -/
private lemma cfc_sqrt_mul_self_of_posSemidef {n : Type*} [Fintype n]
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
  have hsqrt_herm : (CFC.sqrt Q).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)).isHermitian
  have hsqrt_symm : (CFC.sqrt Q)ᵀ = CFC.sqrt Q :=
    Matrix.isHermitian_iff_isSymm.mp hsqrt_herm
  rw [hsqrt_symm, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]

/-- Any positive definite state weight `Q` yields a detectable pair `(A, CFC.sqrt Q)`. -/
theorem isDetectable_cfc_sqrt_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    Matrix.IsDetectable A (CFC.sqrt Q) := by
  rw [Matrix.isDetectable_iff]
  have hsq : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hdet_sq : (CFC.sqrt Q).det * (CFC.sqrt Q).det = Q.det := by
    rw [← Matrix.det_mul, hsq]
  have hdet_ne : (CFC.sqrt Q).det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet_sq
    exact hQ.det_pos.ne' hdet_sq.symm
  have hunit : IsUnit (CFC.sqrt Q) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet_ne.isUnit
  refine ⟨A * (CFC.sqrt Q)⁻¹, ?_⟩
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
    Matrix.mul_one, sub_self]
  exact Matrix.isSchurStable_zero

section HStarDefs

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- The canonical discounted DARE matrix `P*`, defined as the Loewner limit of zero-initialized
value iteration for `(√r • A, √r • B, Q, R)`. -/
@[expose] noncomputable def discountedPStar (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) : Matrix n n ℝ :=
  Matrix.loewnerLim (Matrix.riccatiIter (√r • A) (√r • B) Q R 0)

/-- Definitional formula for `discountedPStar`. -/
theorem discountedPStar_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) :
    discountedPStar A B Q R r =
      Matrix.loewnerLim (Matrix.riccatiIter (√r • A) (√r • B) Q R 0) :=
  rfl

/-- Entrywise evaluation of `discountedPStar`. -/
@[simp, grind =]
lemma discountedPStar_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (i j : n) :
    discountedPStar A B Q R r i j =
      Matrix.loewnerLim (Matrix.riccatiIter (√r • A) (√r • B) Q R 0) i j :=
  rfl

/-- The discounted optimal feedback gain
`L* = discountedGain A B R r (discountedPStar A B Q R r)`. -/
@[expose] noncomputable def discountedLStar (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) : Matrix m n ℝ :=
  discountedGain A B R r (discountedPStar A B Q R r)

/-- Definitional formula for `discountedLStar`. -/
theorem discountedLStar_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) :
    discountedLStar A B Q R r = discountedGain A B R r (discountedPStar A B Q R r) := rfl

/-- Entrywise evaluation of `discountedLStar`. -/
@[simp, grind =]
lemma discountedLStar_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (i : m) (j : n) :
    discountedLStar A B Q R r i j =
      discountedGain A B R r (discountedPStar A B Q R r) i j :=
  rfl

/-- The quadratic parameter matrix `H*` of the optimal Q-function in block form
`[Q + r Aᵀ P* A, r Aᵀ P* B; r Bᵀ P* A, R + r Bᵀ P* B]`. -/
@[expose] noncomputable def discountedHStar (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  let Pstar := discountedPStar A B Q R r
  Matrix.fromBlocks (Q + r • (Aᵀ * Pstar * A)) (r • (Aᵀ * Pstar * B))
    (r • (Bᵀ * Pstar * A)) (R + r • (Bᵀ * Pstar * B))

/-- Definitional block-matrix formula for `discountedHStar`. -/
theorem discountedHStar_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) :
    discountedHStar A B Q R r =
      Matrix.fromBlocks
        (Q + r • (Aᵀ * discountedPStar A B Q R r * A))
        (r • (Aᵀ * discountedPStar A B Q R r * B))
        (r • (Bᵀ * discountedPStar A B Q R r * A))
        (R + r • (Bᵀ * discountedPStar A B Q R r * B)) :=
  rfl

/-- Entrywise evaluation of `discountedHStar`. -/
@[simp, grind =]
lemma discountedHStar_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) (i j : n ⊕ m) :
    discountedHStar A B Q R r i j =
      Matrix.fromBlocks
        (Q + r • (Aᵀ * discountedPStar A B Q R r * A))
        (r • (Aᵀ * discountedPStar A B Q R r * B))
        (r • (Bᵀ * discountedPStar A B Q R r * A))
        (R + r • (Bᵀ * discountedPStar A B Q R r * B)) i j :=
  rfl

/-- Top-left block `(1, 1)` of `discountedHStar`. -/
@[simp, grind =]
lemma discountedHStar₁₁ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) :
    (discountedHStar A B Q R r).toBlocks₁₁ = Q + r • (Aᵀ * discountedPStar A B Q R r * A) :=
  rfl

/-- Top-right block `(1, 2)` of `discountedHStar`. -/
@[simp, grind =]
lemma discountedHStar₁₂ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) :
    (discountedHStar A B Q R r).toBlocks₁₂ = r • (Aᵀ * discountedPStar A B Q R r * B) :=
  rfl

/-- Bottom-left block `(2, 1)` of `discountedHStar`. -/
@[simp, grind =]
lemma discountedHStar₂₁ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) :
    (discountedHStar A B Q R r).toBlocks₂₁ = r • (Bᵀ * discountedPStar A B Q R r * A) :=
  rfl

/-- Bottom-right block `(2, 2)` of `discountedHStar`. -/
@[simp, grind =]
lemma discountedHStar₂₂ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) :
    (discountedHStar A B Q R r).toBlocks₂₂ = R + r • (Bᵀ * discountedPStar A B Q R r * B) :=
  rfl

/-- Symmetry of `discountedHStar A B Q R r` when `Q`, `R`, and `discountedPStar A B Q R r` are
symmetric. -/
theorem discountedHStar_isSymm (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (r : ℝ)
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hP : (discountedPStar A B Q R r).IsSymm) :
    (discountedHStar A B Q R r).IsSymm := by
  rw [Matrix.IsSymm, discountedHStar_def, Matrix.fromBlocks_transpose]
  have h12 : (r • (Bᵀ * discountedPStar A B Q R r * A))ᵀ =
      r • (Aᵀ * discountedPStar A B Q R r * B) := by
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP.eq, Matrix.mul_assoc]
  have h21 : (r • (Aᵀ * discountedPStar A B Q R r * B))ᵀ =
      r • (Bᵀ * discountedPStar A B Q R r * A) := by
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP.eq, Matrix.mul_assoc]
  rw [(hQ.add ((isSymm_transpose_mul_mul A hP).smul r)).eq, h12, h21,
    (hR.add ((isSymm_transpose_mul_mul B hP).smul r)).eq]

/-- Positive definiteness of the `(2, 2)` block of `discountedHStar` when `R.PosDef`, `0 ≤ r`,
and `(discountedPStar A B Q R r).PosSemidef`. -/
theorem discountedHStar₂₂_posDef (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) {R : Matrix m m ℝ} {r : ℝ}
    (hR : R.PosDef) (hr : 0 ≤ r) (hP : (discountedPStar A B Q R r).PosSemidef) :
    (discountedHStar A B Q R r).toBlocks₂₂.PosDef := by
  rw [discountedHStar₂₂]
  exact hR.add_posSemidef ((posSemidef_transpose_mul_mul B hP).smul hr)

/-- Expression of `discountedLStar` in terms of the blocks of `discountedHStar`, namely
`L* = -(H*₂₂)⁻¹ * (H*₁₂)ᵀ`. -/
theorem discountedLStar_eq_neg_inv_mul_transpose (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ)
    (hP : (discountedPStar A B Q R r).IsSymm) :
    discountedLStar A B Q R r =
      -(discountedHStar A B Q R r).toBlocks₂₂⁻¹ * (discountedHStar A B Q R r).toBlocks₁₂ᵀ := by
  rw [discountedLStar_def, discountedGain_def, discountedHStar₂₂, discountedHStar₁₂]
  have h12t : (r • (Aᵀ * discountedPStar A B Q R r * B))ᵀ =
      r • (Bᵀ * discountedPStar A B Q R r * A) := by
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP.eq, Matrix.mul_assoc]
  rw [h12t, Matrix.neg_mul, Matrix.mul_smul]

/-- The algebraic Bellman identity linking `discountedHStar A B Q R r` and
`discountedPStar A B Q R r`. -/
theorem discountedHStar_bellman_eq_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (r : ℝ) :
    let Pstar := discountedPStar A B Q R r
    r • ((Matrix.fromCols A B)ᵀ * Pstar * Matrix.fromCols A B) -
        discountedHStar A B Q R r + Matrix.fromBlocks Q 0 0 R = 0 := by
  intro Pstar
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols,
    Matrix.fromBlocks_smul, discountedHStar_def, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add, Matrix.fromBlocks_add]
  ext (_ | _) (_ | _) <;> simp [Pstar, Matrix.mul_assoc]

/-- Positive semidefiniteness of `discountedHStar A B Q R r` whenever `Q.PosSemidef`,
`R.PosDef`, `0 ≤ r`, and `(discountedPStar A B Q R r).PosSemidef`. -/
theorem discountedHStar_posSemidef (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hr : 0 ≤ r)
    (hP : (discountedPStar A B Q R r).PosSemidef) :
    (discountedHStar A B Q R r).PosSemidef := by
  have hbell := discountedHStar_bellman_eq_zero A B Q R r
  have hH_eq : discountedHStar A B Q R r =
      Matrix.fromBlocks Q 0 0 R +
        r • ((Matrix.fromCols A B)ᵀ * discountedPStar A B Q R r * Matrix.fromCols A B) := by
    have h0 : r • ((Matrix.fromCols A B)ᵀ * discountedPStar A B Q R r * Matrix.fromCols A B) +
        Matrix.fromBlocks Q 0 0 R = discountedHStar A B Q R r :=
      sub_eq_zero.mp (by rw [← hbell]; abel)
    rw [← h0, add_comm]
  rw [hH_eq]
  have hQR : (Matrix.fromBlocks Q (0 : Matrix n m ℝ) 0 R).PosSemidef := by
    have hQR_herm : (Matrix.fromBlocks Q (0 : Matrix n m ℝ) 0 R).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose]
      simp only [Matrix.transpose_zero, hQ.isHermitian.isSymm.eq, hR.isHermitian.isSymm.eq]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hQR_herm fun x ↦ ?_
    simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
      Matrix.dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr, star_trivial]
    have h1 := hQ.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have h2 := hR.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    simp only [star_trivial] at h1 h2
    exact add_nonneg h1 h2
  exact hQR.add ((posSemidef_transpose_mul_mul (Matrix.fromCols A B) hP).smul hr)

end HStarDefs

end ExistenceAndHStar

section ExistenceUniqueness

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Under stabilizability of `(A, B)`, `Q.PosSemidef`, `R.PosDef`, and `r ∈ [0, 1]`,
`discountedPStar A B Q R r` is positive semidefinite and solves the discounted DARE. -/
theorem posSemidef_discountedPStar {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hstab : Matrix.IsStabilizable A B)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (discountedPStar A B Q R r).PosSemidef ∧
      discountedRiccatiStep A B Q R r (discountedPStar A B Q R r) =
        discountedPStar A B Q R r := by
  have hsqrt_abs : |√r| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg r)]
    exact Real.sqrt_le_one.mpr hr.2
  obtain ⟨hP_psd, hdare⟩ := Matrix.riccatiStep_loewnerLim_riccatiIter hQ hR
    (isStabilizable_smul hstab hsqrt_abs)
  refine ⟨hP_psd, ?_⟩
  rw [discountedRiccatiStep_eq_riccatiStep_sqrt A B Q R hr.1, discountedPStar_def]
  exact hdare

/-- Under stabilizability of `(A, B)`, detectability of `(A, CFC.sqrt Q)`, `Q.PosSemidef`,
`R.PosDef`, and `r ∈ (0, 1]`, `discountedPStar A B Q R r` is a stabilizing discounted DARE
solution. -/
theorem isStabilizingDiscountedDARE_discountedPStar {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hstab : Matrix.IsStabilizable A B)
    (hdet : Matrix.IsDetectable A (CFC.sqrt Q)) (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    IsStabilizingDiscountedDARE A B Q R r (discountedPStar A B Q R r) := by
  have hsqrt_abs : |√r| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg r)]
    exact Real.sqrt_le_one.mpr hr.2
  have hstab_r := isStabilizable_smul hstab hsqrt_abs
  have hdet_r := isDetectable_smul hdet hsqrt_abs
  have hsqrt_sq : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := cfc_sqrt_mul_self_of_posSemidef hQ
  have hst := Matrix.isStabilizingDARE_loewnerLim_riccatiIter (A := √r • A) (B := √r • B)
    (C := CFC.sqrt Q) hR hstab_r hdet_r
  rw [hsqrt_sq] at hst
  exact (isStabilizingDiscountedDARE_iff_sqrt hr.1.le).mpr hst

/-- **Existence and uniqueness of the stabilizing discounted DARE solution** under
`Q.PosSemidef`, `R.PosDef`, `IsStabilizable A B`, `IsDetectable A (CFC.sqrt Q)`, and
`r ∈ (0, 1]`. -/
theorem existsUnique_isStabilizingDiscountedDARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hstab : Matrix.IsStabilizable A B)
    (hdet : Matrix.IsDetectable A (CFC.sqrt Q)) (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    ∃! P : Matrix n n ℝ, IsStabilizingDiscountedDARE A B Q R r P := by
  refine ⟨discountedPStar A B Q R r,
    isStabilizingDiscountedDARE_discountedPStar hQ hR hstab hdet hr, fun P hP ↦ ?_⟩
  have h1 := (isStabilizingDiscountedDARE_iff_sqrt hr.1.le).mp hP
  have h2 := (isStabilizingDiscountedDARE_iff_sqrt hr.1.le).mp
    (isStabilizingDiscountedDARE_discountedPStar hQ hR hstab hdet hr)
  exact Matrix.eq_of_isStabilizingDARE hQ hR h1 h2

/-- The Schur complement of `discountedHStar A B Q R r` with respect to its `(2, 2)` block equals
`discountedPStar A B Q R r`. -/
theorem discountedHStar_schur_eq_discountedPStar {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r : ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hstab : Matrix.IsStabilizable A B)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    let H := discountedHStar A B Q R r
    H.toBlocks₁₁ - H.toBlocks₁₂ * H.toBlocks₂₂⁻¹ * H.toBlocks₁₂ᵀ =
      discountedPStar A B Q R r := by
  intro H
  obtain ⟨hP_psd, hdare⟩ := posSemidef_discountedPStar hQ hR hstab hr
  have hP_symm : (discountedPStar A B Q R r).IsSymm := hP_psd.isHermitian.isSymm
  have h12t : H.toBlocks₁₂ᵀ = r • (Bᵀ * discountedPStar A B Q R r * A) := by
    dsimp only [H]
    rw [discountedHStar₁₂, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hP_symm.eq, Matrix.mul_assoc]
  dsimp only [H]
  rw [h12t, discountedHStar₁₁, discountedHStar₁₂, discountedHStar₂₂]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq]
  simpa only [discountedRiccatiStep_def] using hdare

end ExistenceUniqueness

/-! ### Stein SLQ cost and global completion of squares -/

section SteinSLQCost

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The infinite-horizon discounted SLQ cost functional evaluated via the closed-loop Stein
series: `J(L, M₀) = tr((Q + Lᵀ R L) S_x)` where `S_x = steinSeries (√r (A + B L))ᵀ M₀`. -/
@[expose] noncomputable def slqCostStein (A : Matrix n n ℝ) (B : Matrix n m ℝ) (r : ℝ)
    (M₀ Q : Matrix n n ℝ) (R : Matrix m m ℝ) (L : Matrix m n ℝ) : ℝ :=
  ((Q + Lᵀ * R * L) * Matrix.steinSeries (√r • (A + B * L))ᵀ M₀).trace

/-- Definitional formula for `slqCostStein`. -/
theorem slqCostStein_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (r : ℝ)
    (M₀ Q : Matrix n n ℝ) (R : Matrix m m ℝ) (L : Matrix m n ℝ) :
    slqCostStein A B r M₀ Q R L =
      ((Q + Lᵀ * R * L) * Matrix.steinSeries (√r • (A + B * L))ᵀ M₀).trace :=
  rfl

variable [DecidableEq m]

/-- **Completion-of-squares identity for the Stein SLQ cost**: for any discount-admissible gain
`L`, `slqCostStein A B r M₀ Q R L` decomposes as `(P* * M₀).trace` plus the nonnegative excess
trace `((L - L*)ᵀ * H*₂₂ * (L - L*) * S_x).trace`. -/
theorem slqCostStein_eq_completion_of_squares {A : Matrix n n ℝ} {B : Matrix n m ℝ} {r : ℝ}
    {M₀ Q : Matrix n n ℝ} {R : Matrix m m ℝ} {L : Matrix m n ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hL : IsDiscountAdmissibleGain A B r L) :
    let Pstar := discountedPStar A B Q R r
    let Lstar := discountedLStar A B Q R r
    let H22 := (discountedHStar A B Q R r).toBlocks₂₂
    slqCostStein A B r M₀ Q R L =
      (Pstar * M₀).trace +
        ((L - Lstar)ᵀ * H22 * (L - Lstar) *
          Matrix.steinSeries (√r • (A + B * L))ᵀ M₀).trace := by
  intro Pstar Lstar H22
  obtain ⟨hP_psd, hdare, _⟩ := isStabilizingDiscountedDARE_iff.mp
    (isStabilizingDiscountedDARE_discountedPStar hQ hR hstab hdet hr)
  have hdare_sqrt : Matrix.riccatiStep (√r • A) (√r • B) Q R Pstar = Pstar := by
    rwa [← discountedRiccatiStep_eq_riccatiStep_sqrt A B Q R hr.1.le Pstar]
  let Acl : Matrix n n ℝ := √r • (A + B * L)
  let Sx : Matrix n n ℝ := Matrix.steinSeries Aclᵀ M₀
  have hAcl_stab : Acl.IsSchurStable := isDiscountAdmissibleGain_iff.mp hL
  have hSx_stein : Sx - Acl * Sx * Aclᵀ = M₀ := by
    have hs := hAcl_stab.transpose.steinLinearMap_steinSeries M₀
    rwa [Matrix.steinLinearMap_apply, Matrix.transpose_transpose] at hs
  have hjoseph := Matrix.lqr_matrix_joseph_completion_of_squares
    (√r • A) (√r • B) hQ hR hP_psd (-L)
  have hL_quad : (-L)ᵀ * R * (-L) = Lᵀ * R * L := by
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hAcl_eq : √r • A - (√r • B) * (-L) = Acl := by
    rw [Matrix.mul_neg, sub_neg_eq_add, Matrix.smul_mul, ← smul_add]
  have hdiff_gain : -L - Matrix.lqrGain (√r • A) (√r • B) R Pstar = -(L - Lstar) := by
    have hLstar : Lstar = -Matrix.lqrGain (√r • A) (√r • B) R Pstar :=
      discountedGain_eq_neg_lqrGain_sqrt A B R hr.1.le Pstar
    rw [hLstar, sub_neg_eq_add]
    abel
  have hH22_eq : Matrix.lqrControlHessian (√r • B) R Pstar = H22 := by
    dsimp only [H22]
    rw [discountedHStar₂₂, Matrix.lqrControlHessian_def,
      smul_transpose_mul_smul (√r) B Pstar B, Real.mul_self_sqrt hr.1.le]
  have hdiff_quad :
      (-(L - Lstar))ᵀ * H22 * (-(L - Lstar)) = (L - Lstar)ᵀ * H22 * (L - Lstar) := by
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [hL_quad, hAcl_eq, hdare_sqrt, hdiff_gain, hH22_eq, hdiff_quad] at hjoseph
  have hQRL_eq : Q + Lᵀ * R * L =
      Matrix.steinLinearMap Acl Pstar + (L - Lstar)ᵀ * H22 * (L - Lstar) := by
    rw [Matrix.steinLinearMap_apply]
    ext i j
    have hij := congrFun (congrFun hjoseph i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢
    linarith
  have hPM₀_tr : (Pstar * M₀).trace = (Matrix.steinLinearMap Acl Pstar * Sx).trace := by
    rw [← hSx_stein, Matrix.mul_sub, Matrix.trace_sub, Matrix.steinLinearMap_apply,
      Matrix.sub_mul, Matrix.trace_sub]
    congr 1
    calc (Pstar * (Acl * Sx * Aclᵀ)).trace
      _ = ((Pstar * Acl * Sx) * Aclᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Aclᵀ * (Pstar * Acl * Sx)).trace := Matrix.trace_mul_comm _ _
      _ = (Aclᵀ * Pstar * Acl * Sx).trace := by simp only [Matrix.mul_assoc]
  rw [slqCostStein_def, show Matrix.steinSeries (√r • (A + B * L))ᵀ M₀ = Sx from rfl,
    hQRL_eq, Matrix.add_mul, Matrix.trace_add, hPM₀_tr]

/-- Global optimality lower bound: for any discount-admissible gain `L`,
`(discountedPStar A B Q R r * M₀).trace ≤ slqCostStein A B r M₀ Q R L`. -/
theorem discountedPStar_trace_le_slqCostStein {A : Matrix n n ℝ} {B : Matrix n m ℝ} {r : ℝ}
    {M₀ Q : Matrix n n ℝ} {R : Matrix m m ℝ} {L : Matrix m n ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hM₀ : M₀.PosSemidef) (hL : IsDiscountAdmissibleGain A B r L) :
    (discountedPStar A B Q R r * M₀).trace ≤ slqCostStein A B r M₀ Q R L := by
  rw [slqCostStein_eq_completion_of_squares hr hQ hR hstab hdet hL]
  obtain ⟨hP_psd, _⟩ := posSemidef_discountedPStar hQ hR hstab (Set.Ioc_subset_Icc_self hr)
  have hH22_pos : (discountedHStar A B Q R r).toBlocks₂₂.PosDef :=
    discountedHStar₂₂_posDef A B Q hR hr.1.le hP_psd
  have hD_psd : ((L - discountedLStar A B Q R r)ᵀ * (discountedHStar A B Q R r).toBlocks₂₂ *
      (L - discountedLStar A B Q R r)).PosSemidef :=
    posSemidef_transpose_mul_mul _ hH22_pos.posSemidef
  have hSx_psd : (Matrix.steinSeries (√r • (A + B * L))ᵀ M₀).PosSemidef :=
    (isDiscountAdmissibleGain_iff.mp hL).transpose.posSemidef_steinSeries hM₀
  exact le_add_of_nonneg_right (hD_psd.trace_mul_nonneg hSx_psd)

/-- Uniqueness of the optimal SLQ feedback gain via the Stein cost: when `M₀.PosDef` and
`IsDiscountAdmissibleGain A B r L`, `slqCostStein A B r M₀ Q R L = (P* * M₀).trace` if and only if
`L = L*`. -/
theorem slqCostStein_eq_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {r : ℝ}
    {M₀ Q : Matrix n n ℝ} {R : Matrix m m ℝ} {L : Matrix m n ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A (CFC.sqrt Q))
    (hM₀ : M₀.PosDef) (hL : IsDiscountAdmissibleGain A B r L) :
    slqCostStein A B r M₀ Q R L = (discountedPStar A B Q R r * M₀).trace ↔
      L = discountedLStar A B Q R r := by
  rw [slqCostStein_eq_completion_of_squares hr hQ hR hstab hdet hL, add_eq_left]
  let Lstar := discountedLStar A B Q R r
  let H22 := (discountedHStar A B Q R r).toBlocks₂₂
  let Sx := Matrix.steinSeries (√r • (A + B * L))ᵀ M₀
  obtain ⟨hP_psd, _⟩ := posSemidef_discountedPStar hQ hR hstab (Set.Ioc_subset_Icc_self hr)
  have hH22_pos : H22.PosDef := discountedHStar₂₂_posDef A B Q hR hr.1.le hP_psd
  have hD_psd : ((L - Lstar)ᵀ * H22 * (L - Lstar)).PosSemidef :=
    posSemidef_transpose_mul_mul _ hH22_pos.posSemidef
  have hSx_pos : Sx.PosDef := (isDiscountAdmissibleGain_iff.mp hL).transpose.posDef_steinSeries hM₀
  refine ⟨fun htr ↦ ?_, fun hEq ↦ by simp [hEq]⟩
  have hmul0 : ((L - Lstar)ᵀ * H22 * (L - Lstar)) * Sx = 0 :=
    (hD_psd.trace_mul_eq_zero_iff hSx_pos.posSemidef).mp htr
  have hD0 : (L - Lstar)ᵀ * H22 * (L - Lstar) = 0 := by
    have hinv := congrArg (· * Sx⁻¹) hmul0
    rwa [Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hSx_pos.isUnit),
      Matrix.mul_one, Matrix.zero_mul] at hinv
  have hmulVec0 : ∀ x : n → ℝ, (L - Lstar) *ᵥ x = 0 := fun x ↦ by
    have hx : ((L - Lstar) *ᵥ x) ⬝ᵥ (H22 *ᵥ ((L - Lstar) *ᵥ x)) = 0 := by
      rw [← dotProduct_transpose_mul_mul_mulVec, hD0, Matrix.zero_mulVec, dotProduct_zero]
    exact (posDef_quad_eq_zero_iff hH22_pos _).mp hx
  have hsub0 : L - Lstar = 0 := by
    ext i j
    simpa [Matrix.mulVec_single] using congrFun (hmulVec0 (Pi.single j 1)) i
  exact sub_eq_zero.mp hsub0

end SteinSLQCost

/-! ### Loewner monotonicity in `r` and left-limit stability as `r → 1⁻` -/

section MonotonicityAndLimit

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Loewner monotonicity in the discount factor**: for `0 < r₁ ≤ r₂ ≤ 1`,
`discountedPStar A B Q R r₁ ≤ discountedPStar A B Q R r₂` in the Loewner order. -/
theorem posSemidef_discountedPStar_sub_of_le {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ 1)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hstab : Matrix.IsStabilizable A B) :
    (discountedPStar A B Q R r₂ - discountedPStar A B Q R r₁).PosSemidef := by
  let P₁ : ℕ → Matrix n n ℝ := Matrix.riccatiIter (√r₁ • A) (√r₁ • B) Q R 0
  let P₂ : ℕ → Matrix n n ℝ := Matrix.riccatiIter (√r₂ • A) (√r₂ • B) Q R 0
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  have hstep_le : ∀ k : ℕ, (P₂ k - P₁ k).PosSemidef := fun k ↦ by
    induction k with
    | zero => simp [P₁, P₂, Matrix.PosSemidef.zero]
    | succ k ih =>
      have hP₁k : (P₁ k).PosSemidef :=
        Matrix.posSemidef_riccatiIter (√r₁ • A) (√r₁ • B) hQ hR Matrix.PosSemidef.zero k
      have hP₂k : (P₂ k).PosSemidef :=
        Matrix.posSemidef_riccatiIter (√r₂ • A) (√r₂ • B) hQ hR Matrix.PosSemidef.zero k
      have hsmul_sub : (r₂ • P₂ k - r₁ • P₁ k).PosSemidef := by
        have hdecomp : r₂ • P₂ k - r₁ • P₁ k = (r₂ - r₁) • P₂ k + r₁ • (P₂ k - P₁ k) := by
          rw [sub_smul, smul_sub]
          abel
        rw [hdecomp]
        exact (hP₂k.smul (sub_nonneg.mpr h12)).add (ih.smul hr₁.le)
      rw [show P₁ (k + 1) = Matrix.riccatiStep A B Q R (r₁ • P₁ k) from
          riccatiStep_sqrt_eq_riccatiStep_smul A B Q R hr₁.le (P₁ k),
        show P₂ (k + 1) = Matrix.riccatiStep A B Q R (r₂ • P₂ k) from
          riccatiStep_sqrt_eq_riccatiStep_smul A B Q R hr₂_pos.le (P₂ k)]
      exact Matrix.posSemidef_riccatiStep_sub_riccatiStep A B hQ hR (hP₁k.smul hr₁.le) hsmul_sub
  have hstab₁ : Matrix.IsStabilizable (√r₁ • A) (√r₁ • B) :=
    isStabilizable_smul hstab (by
      rw [abs_of_nonneg (Real.sqrt_nonneg r₁)]
      exact Real.sqrt_le_one.mpr (h12.trans hr₂))
  have hstab₂ : Matrix.IsStabilizable (√r₂ • A) (√r₂ • B) :=
    isStabilizable_smul hstab (by
      rw [abs_of_nonneg (Real.sqrt_nonneg r₂)]
      exact Real.sqrt_le_one.mpr hr₂)
  have hlim₁ : Tendsto P₁ atTop (𝓝 (discountedPStar A B Q R r₁)) :=
    Matrix.tendsto_riccatiIter_zero hQ hR hstab₁
  have hlim₂ : Tendsto P₂ atTop (𝓝 (discountedPStar A B Q R r₂)) :=
    Matrix.tendsto_riccatiIter_zero hQ hR hstab₂
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto (hlim₂.sub hlim₁)
    (Eventually.of_forall hstep_le)

/-- **Left-limit convergence of `discountedPStar` at `r = 1`**:
`Tendsto (fun r ↦ discountedPStar A B Q R r) (𝓝[<] 1) (𝓝 (discountedPStar A B Q R 1))`. -/
theorem tendsto_discountedPStar_one {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hstab : Matrix.IsStabilizable A B) :
    Tendsto (fun r ↦ discountedPStar A B Q R r) (𝓝[<] 1) (𝓝 (discountedPStar A B Q R 1)) := by
  let P1 : Matrix n n ℝ := discountedPStar A B Q R 1
  have hlim_iter : Tendsto (Matrix.riccatiIter A B Q R 0) atTop (𝓝 P1) := by
    simpa [P1, discountedPStar_def] using Matrix.tendsto_riccatiIter_zero hQ hR hstab
  have htr_iter : Tendsto (fun k ↦ (P1 - Matrix.riccatiIter A B Q R 0 k).trace) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ P1 - Matrix.riccatiIter A B Q R 0 k) atTop (𝓝 (P1 - P1)) :=
      tendsto_const_nhds.sub hlim_iter
    rw [sub_self] at hsub
    have hcont : Continuous (fun M : Matrix n n ℝ ↦ M.trace) := by
      simp only [Matrix.trace, Matrix.diag_apply]
      fun_prop
    simpa only [Function.comp_def, Matrix.trace_zero] using (hcont.tendsto 0).comp hsub
  have htr_tendsto : Tendsto (fun r ↦ (P1 - discountedPStar A B Q R r).trace) (𝓝[<] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp htr_iter (ε / 2) (half_pos hε)).exists
    let fk : ℝ → ℝ := fun r ↦ (Matrix.riccatiIter (√r • A) (√r • B) Q R 0 k).trace
    have hfk_cont : Continuous fk := by
      have hcont_tr : Continuous (fun M : Matrix n n ℝ ↦ M.trace) := by
        simp only [Matrix.trace, Matrix.diag_apply]
        fun_prop
      exact hcont_tr.comp (continuous_riccatiIter_sqrt A B Q hQ hR k)
    have hfk_lim : Tendsto fk (𝓝[<] 1) (𝓝 (fk 1)) :=
      (hfk_cont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hfk_at_one : fk 1 = (Matrix.riccatiIter A B Q R 0 k).trace := by
      simp [fk]
    have hfk_ev : ∀ᶠ r in 𝓝[<] 1, dist (fk r) (fk 1) < ε / 2 :=
      Metric.tendsto_nhds.mp hfk_lim (ε / 2) (half_pos hε)
    have hIoo_ev : ∀ᶠ r in 𝓝[<] 1, r ∈ Set.Ioo (0 : ℝ) 1 :=
      (Ioo_mem_nhdsLT (zero_lt_one' ℝ))
    filter_upwards [hfk_ev, hIoo_ev] with r hfk_r hr
    have hsub_le : (P1 - discountedPStar A B Q R r).PosSemidef :=
      posSemidef_discountedPStar_sub_of_le hr.1 hr.2.le le_rfl hQ hR hstab
    have hstab_r : Matrix.IsStabilizable (√r • A) (√r • B) :=
      isStabilizable_smul hstab (by
        rw [abs_of_nonneg (Real.sqrt_nonneg r)]
        exact Real.sqrt_le_one.mpr hr.2.le)
    obtain ⟨K, hK⟩ := Matrix.isStabilizable_iff.mp hstab_r
    have hlo_le : (discountedPStar A B Q R r -
        Matrix.riccatiIter (√r • A) (√r • B) Q R 0 k).PosSemidef :=
      Matrix.posSemidef_loewnerLim_sub
        (Matrix.posSemidef_riccatiIter_succ_sub (√r • A) (√r • B) hQ hR)
        (Matrix.posSemidef_sub_riccatiIter_zero_of_isSchurStable hQ hR hK) k
    have htr_nonneg : 0 ≤ (P1 - discountedPStar A B Q R r).trace := hsub_le.trace_nonneg
    have htr_upper : (P1 - discountedPStar A B Q R r).trace ≤
        (P1 - Matrix.riccatiIter (√r • A) (√r • B) Q R 0 k).trace := by
      have hdiff_psd :
          ((P1 - Matrix.riccatiIter (√r • A) (√r • B) Q R 0 k) -
            (P1 - discountedPStar A B Q R r)).PosSemidef := by
        simpa [sub_sub_sub_cancel_left] using hlo_le
      have htr_diff := hdiff_psd.trace_nonneg
      rw [Matrix.trace_sub] at htr_diff
      linarith
    have hk_bound : |(P1 - Matrix.riccatiIter A B Q R 0 k).trace| < ε / 2 := by
      simpa [Real.dist_eq] using hk
    have hfk_bound : |fk r - fk 1| < ε / 2 := by
      simpa [Real.dist_eq] using hfk_r
    have hP1k_eq : (P1 - Matrix.riccatiIter (√r • A) (√r • B) Q R 0 k).trace =
        (P1 - Matrix.riccatiIter A B Q R 0 k).trace + (fk 1 - fk r) := by
      simp only [Matrix.trace_sub, fk, hfk_at_one]
      ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg htr_nonneg]
    have hle1 : (P1 - Matrix.riccatiIter A B Q R 0 k).trace ≤
        |(P1 - Matrix.riccatiIter A B Q R 0 k).trace| := le_abs_self _
    have hle2 : fk 1 - fk r ≤ |fk r - fk 1| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  rw [tendsto_matrix_iff]
  intro i j
  have hdiff_zero : Tendsto (fun r ↦ (P1 - discountedPStar A B Q R r) i j) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
    have htr_ev := Metric.tendsto_nhds.mp htr_tendsto ε hε
    have hIoo_ev : ∀ᶠ r in 𝓝[<] 1, r ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (zero_lt_one' ℝ)
    filter_upwards [htr_ev, hIoo_ev] with r htr_r hr
    have hsub_le : (P1 - discountedPStar A B Q R r).PosSemidef :=
      posSemidef_discountedPStar_sub_of_le hr.1 hr.2.le le_rfl hQ hR hstab
    have hle_tr := abs_apply_le_trace_of_posSemidef hsub_le i j
    have htr_lt : |(P1 - discountedPStar A B Q R r).trace| < ε := by
      simpa [Real.dist_eq] using htr_r
    rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs]
    exact hle_tr.trans_lt ((abs_of_nonneg hsub_le.trace_nonneg).symm ▸ htr_lt)
  have hid : Tendsto (fun r ↦ P1 i j - (P1 - discountedPStar A B Q R r) i j)
      (𝓝[<] 1) (𝓝 (P1 i j - 0)) := tendsto_const_nhds.sub hdiff_zero
  simpa [Matrix.sub_apply, P1, discountedPStar_def] using hid

/-- **Left-limit convergence of `discountedLStar` at `r = 1`**:
`Tendsto (fun r ↦ discountedLStar A B Q R r) (𝓝[<] 1) (𝓝 (discountedLStar A B Q R 1))`. -/
theorem tendsto_discountedLStar_one {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hstab : Matrix.IsStabilizable A B) :
    Tendsto (fun r ↦ discountedLStar A B Q R r) (𝓝[<] 1) (𝓝 (discountedLStar A B Q R 1)) := by
  let P1 : Matrix n n ℝ := discountedPStar A B Q R 1
  obtain ⟨hP1_psd, _⟩ := posSemidef_discountedPStar hQ hR hstab ⟨zero_le_one, le_rfl⟩
  have hS1_pos : (R + (1 : ℝ) • (Bᵀ * P1 * B)).PosDef :=
    hR.add_posSemidef ((posSemidef_transpose_mul_mul B hP1_psd).smul zero_le_one)
  let g : ℝ × Matrix n n ℝ → Matrix m n ℝ :=
    fun p ↦ -(p.1 • ((R + p.1 • (Bᵀ * p.2 * B))⁻¹ * (Bᵀ * p.2 * A)))
  have hinv_cont : ContinuousAt (fun p : ℝ × Matrix n n ℝ ↦ (R + p.1 • (Bᵀ * p.2 * B))⁻¹)
      (1, P1) := by
    have hS_cont : Continuous (fun p : ℝ × Matrix n n ℝ ↦ R + p.1 • (Bᵀ * p.2 * B)) :=
      continuous_const.add
        (continuous_fst.smul ((continuous_const.matrix_mul continuous_snd).matrix_mul
          continuous_const))
    exact hS_cont.continuousAt.matrix_inv hS1_pos.det_pos.ne'
  have hg_cont : ContinuousAt g (1, P1) := by
    have h1 : ContinuousAt (fun p : ℝ × Matrix n n ℝ ↦ p.1) (1, P1) := continuous_fst.continuousAt
    have h2 : ContinuousAt (fun p : ℝ × Matrix n n ℝ ↦ Bᵀ * p.2 * A) (1, P1) :=
      ((continuous_const.matrix_mul continuous_snd).matrix_mul continuous_const).continuousAt
    have hmul : ContinuousAt
        (fun p : ℝ × Matrix n n ℝ ↦ (R + p.1 • (Bᵀ * p.2 * B))⁻¹ * (Bᵀ * p.2 * A)) (1, P1) :=
      (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hinv_cont.prodMk h2)
    exact (h1.smul hmul).neg
  have hr_lim : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) :=
    continuous_id.continuousWithinAt
  have hP_lim : Tendsto (fun r ↦ discountedPStar A B Q R r) (𝓝[<] 1) (𝓝 P1) :=
    tendsto_discountedPStar_one hQ hR hstab
  have hcomp := hg_cont.tendsto.comp (hr_lim.prodMk_nhds hP_lim)
  simpa only [Function.comp_def, g, discountedLStar_def, discountedGain_def, P1] using hcomp

/-- **Eventual admissibility of `discountedLStar` near `r = 1`**: under stabilizability of `(A, B)`,
detectability of `(A, CFC.sqrt Q)`, `Q.PosSemidef`, and `R.PosDef`, there exists `r₀ < 1` such
that `discountedLStar A B Q R r` is an admissible (mean-square stabilizing) feedback gain for
every `r ∈ (r₀, 1)`. -/
theorem eventually_isAdmissibleGain_discountedLStar {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hstab : Matrix.IsStabilizable A B)
    (hdet : Matrix.IsDetectable A (CFC.sqrt Q)) :
    ∃ r₀ < (1 : ℝ), ∀ r ∈ Set.Ioo r₀ 1, IsAdmissibleGain A B (discountedLStar A B Q R r) := by
  have hL1_stab : IsAdmissibleGain A B (discountedLStar A B Q R 1) := by
    have hst := (isStabilizingDiscountedDARE_iff.mp
      (isStabilizingDiscountedDARE_discountedPStar hQ hR hstab hdet
        ⟨zero_lt_one, le_rfl⟩)).2.2
    rw [isDiscountAdmissibleGain_iff, Real.sqrt_one, one_smul] at hst
    exact isAdmissibleGain_iff.mpr hst
  obtain ⟨P₀, Q₀, hP₀_pos, hQ₀_pos, hstein₁⟩ :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mp
      (isAdmissibleGain_iff.mp hL1_stab)
  let Qmap : ℝ → Matrix n n ℝ :=
    fun r ↦ Matrix.steinLinearMap (A + B * discountedLStar A B Q R r) P₀
  have hQmap_symm : ∀ r : ℝ, (Qmap r).IsSymm := fun r ↦
    Matrix.isSymm_steinLinearMap _ hP₀_pos.isHermitian.isSymm
  have hQmap_lim : Tendsto Qmap (𝓝[<] 1) (𝓝 Q₀) := by
    have hcont : Continuous (fun L : Matrix m n ℝ ↦ Matrix.steinLinearMap (A + B * L) P₀) := by
      simp_rw [Matrix.steinLinearMap_apply]
      have hAcl : Continuous (fun L : Matrix m n ℝ ↦ A + B * L) :=
        continuous_const.add (continuous_const.matrix_mul continuous_id)
      exact continuous_const.sub ((hAcl.matrix_transpose.matrix_mul continuous_const).matrix_mul
        hAcl)
    have hcomp := (hcont.tendsto (discountedLStar A B Q R 1)).comp
      (tendsto_discountedLStar_one hQ hR hstab)
    simpa only [Function.comp_def, Qmap, hstein₁] using hcomp
  let U : Set (Matrix n n ℝ) :=
    {M : Matrix n n ℝ | ∀ x : n → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)}
  have hU_open : IsOpen U := TauCeti.isOpen_setOfPred_re_dotProduct_pos
  have hQ₀_mem : Q₀ ∈ U := fun x hx ↦ hQ₀_pos.re_dotProduct_pos hx
  have hev : ∀ᶠ r in 𝓝[<] 1, Qmap r ∈ U := hQmap_lim.eventually (hU_open.mem_nhds hQ₀_mem)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hball⟩ := hev
  refine ⟨1 - δ, sub_lt_self 1 hδ_pos, fun r hr ↦ ?_⟩
  have hdist : dist r 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
    linarith [hr.1]
  have hQr_mem : Qmap r ∈ U := hball hdist hr.2
  have hQr_pos : (Qmap r).PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (hQmap_symm r)) fun x hx ↦ by
      simpa using hQr_mem x hx
  exact isAdmissibleGain_iff.mpr
    (Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨P₀, Qmap r, hP₀_pos, hQr_pos, rfl⟩)

end MonotonicityAndLimit

end Papers.arxiv_2412_17230
