module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Druskin, S. Moskow, and M. Zaslavsky,
   "ROM inversion of monostatic data lifted to full MIMO", arXiv:2407.00822,
   https://arxiv.org/abs/2407.00822v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00822.DataCompletion
public import Papers.arxiv_2407_00822.SisoInversion

/-!
# Step 3 & Step 4: MIMO LSL Inversion for Completed Data, Gauge Structure, and Iterative Loop

This module formalizes Section 5 ("Step 3: The MIMO LSL algorithm for completed data"), Section 6
("Step 4: loop for iterations"), and Algorithm 1 (`alg:romcompute`) of V. Druskin, S. Moskow, and
M. Zaslavsky, *ROM inversion of monostatic data lifted to full MIMO* (`arXiv:2407.00822v1`),
together with a concrete 2D non-vacuity witness on $\Omega = (0, 1)^2 \subset \mathbb{R}^2$, in
standard Lean axioms.

## Main declarations

- **Horizon halving across lifting iterations**:
  - `halvedHorizon`, `halvedHorizon_def`, `halvedHorizon_two_mul_sub_one`,
    `halvedHorizon_succ_eq`, `iteratedHorizon`, `iteratedHorizon_zero`, `iteratedHorizon_succ`,
    `iteratedHorizon_eq_div_two_pow`, `iteratedHorizon_add_le`, `iteratedHorizon_mono`.
- **Block upper-triangular Cholesky decomposition and orthogonal gauge structure**:
  - `timeBlockIndex`, `IsBlockUpperTriangular`, `IsBlockDiagonal`,
    `isBlockUpperTriangular_of_isUpperTriangular`, `isBlockUpperTriangular_choleskyUpper`,
    `isBlockUpperTriangular_mul`, `isBlockUpperTriangular_inv`,
    `isBlockDiagonal_of_isBlockUpperTriangular_orthogonal`,
    `block_cholesky_gauge_characterization`, `sisoDataSnapshots_orthogonal_gauge_invariant`,
    `orthonormal_mimo_orthSnapshots`, `mimoBlockSpan`, `mimoBlockSpan_orthSnapshots_eq`.
- **Step 3: MIMO LSL internal fields, multi-source subspace preservation, and SISO-only update**:
  - `mimoLslSnapshotsFromMass`, `mimoLslSnapshotsFromMass_def`, `mimoLslSnapshots`,
    `mimoLslSnapshots_def`, `mimoLslSourceSnapshots`, `mimoLslSourceSnapshots_def`,
    `mimoLslSourceSnapshots_apply`, `mimoLslField`, `mimoLslField_def`,
    `continuous_mimoLslField`, `mimoLslField_neg`, `mimoLslField_node`.
  - `quasimatrixInner_mimoLslSnapshotsFromMass`, `quasimatrixInner_mimoLslSnapshots`,
    `sisoSpan_le_mimoBlockSpan`, `mimoBlockSpan_mimoLslSnapshots_eq`,
    `mimoLslSnapshots_eq_born`.
  - `IsMimoLslExactSolution`, `isMimoLslExactSolution_def`, `isMimoLslExactSolution_iff`,
    `isMimoLslExactSolution_iff_of_diag_eq`, `mimoLslTikhonovPotential`,
    `mimoLslTikhonovPotential_def`, `mimoLslTikhonovPotential_eq_of_diag_eq`,
    `norm_isMimoLslExactSolution_residual_le`.
- **Step 4 & Algorithm 1: Iterative data-completion loop**:
  - `DataCompletionState`, `sisoInitialStep`, `dataCompletionStep`, `runDataCompletionLoop`,
    `runDataCompletionLoop_zero`, `runDataCompletionLoop_succ`, `horizon_runDataCompletionLoop`,
    `continuous_uField_runDataCompletionLoop`, `memLp_qEst_runDataCompletionLoop`,
    `runDataCompletionLoop_zero_potential`.
- **Concrete 2D PDE non-vacuity witness**:
  - `unitSquareOpen2D`, `unitSquare_twoSource_rom_dataCompletion_witness`.

## Source correspondence

- Algorithm 1: `DataCompletionState`,
  `sisoInitialStep`, `dataCompletionStep`, `runDataCompletionLoop`.
- Section 5, item 1 (block Cholesky $\mathbf{M} = U^\top U$ and block-orthogonal gauge):
  `IsBlockUpperTriangular`, `IsBlockDiagonal`, `isBlockUpperTriangular_choleskyUpper`,
  `isBlockDiagonal_of_isBlockUpperTriangular_orthogonal`,
  `block_cholesky_gauge_characterization`, `sisoDataSnapshots_orthogonal_gauge_invariant`.
- Section 5, items 2–3 (background MIMO Cholesky and $\vec{\mathbf{u}} = \vec{u}^0 (U^0)^{-1} U$):
  `mimoLslSnapshotsFromMass`, `mimoLslSnapshots`, `mimoLslSourceSnapshots`, `mimoLslField`,
  `quasimatrixInner_mimoLslSnapshots`, `sisoSpan_le_mimoBlockSpan`,
  `mimoBlockSpan_mimoLslSnapshots_eq`, `mimoLslSnapshots_eq_born`.
- Section 5, item 4 and equation `\eqref{LipschLjcompleted}` (SISO-only Lippmann-Schwinger
  inversion): `IsMimoLslExactSolution`, `isMimoLslExactSolution_iff_of_diag_eq`,
  `mimoLslTikhonovPotential`, `mimoLslTikhonovPotential_eq_of_diag_eq`,
  `norm_isMimoLslExactSolution_residual_le`.
- Section 6 ("Step 4: loop for iterations"): `iteratedHorizon`,
  `iteratedHorizon_eq_div_two_pow`, `horizon_runDataCompletionLoop`,
  `runDataCompletionLoop_zero_potential`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_00822

open Filter MeasureTheory PaperLib Set TopologicalSpace Topology
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Horizon Halving Across Lifting Iterations -/

section HorizonHalving

/-- Maximum mass-matrix time index $\lfloor (m - 1) / 2 \rfloor$ obtained from `m` discrete
time samples $k = 0, \dots, m - 1$. -/
def halvedHorizon (m : ℕ) : ℕ := (m - 1) / 2

/-- Definitional unfolding of `halvedHorizon`. -/
theorem halvedHorizon_def (m : ℕ) : halvedHorizon m = (m - 1) / 2 := rfl

/-- From `2 * n - 1` original monostatic samples (`1 ≤ n`), `halvedHorizon` equals `n - 1`. -/
@[simp]
theorem halvedHorizon_two_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    halvedHorizon (2 * n - 1) = n - 1 := by
  rw [halvedHorizon_def]; omega

/-- From `N + 1` snapshots ($k = 0, \dots, N$), the next lifting mass-matrix horizon is
$\lfloor N / 2 \rfloor$. -/
@[simp]
theorem halvedHorizon_succ_eq (N : ℕ) : halvedHorizon (N + 1) = N / 2 := by
  rw [halvedHorizon_def]; omega

/-- Iterated maximum time index $N_r$ after `r` lifting steps starting from horizon `N`. -/
def iteratedHorizon (N : ℕ) : ℕ → ℕ
  | 0 => N
  | r + 1 => halvedHorizon (iteratedHorizon N r + 1)

/-- At `r = 0`, `iteratedHorizon N 0 = N`. -/
@[simp]
theorem iteratedHorizon_zero (N : ℕ) : iteratedHorizon N 0 = N := rfl

/-- One-step recurrence `iteratedHorizon N (r + 1) = (iteratedHorizon N r) / 2`. -/
@[simp]
theorem iteratedHorizon_succ (N r : ℕ) :
    iteratedHorizon N (r + 1) = iteratedHorizon N r / 2 := by
  rw [iteratedHorizon, halvedHorizon_succ_eq]

/-- Closed-form expression `iteratedHorizon N r = N / 2 ^ r`. -/
theorem iteratedHorizon_eq_div_two_pow (N r : ℕ) :
    iteratedHorizon N r = N / 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedHorizon_succ, ih, Nat.div_div_eq_div_mul, ← pow_succ]

/-- Every sum `k + l` of time indices at iteration `r + 1` lies within the available horizon
`iteratedHorizon N r` of iteration `r`. -/
theorem iteratedHorizon_add_le (N r : ℕ)
    (k l : Fin (iteratedHorizon N (r + 1) + 1)) :
    k.1 + l.1 ≤ iteratedHorizon N r := by
  have hk : k.1 < iteratedHorizon N r / 2 + 1 := by
    simpa only [iteratedHorizon_succ] using k.isLt
  have hl : l.1 < iteratedHorizon N r / 2 + 1 := by
    simpa only [iteratedHorizon_succ] using l.isLt
  omega

/-- Monotonicity of `iteratedHorizon` in the iteration count `r`. -/
theorem iteratedHorizon_mono (N : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    iteratedHorizon N r₂ ≤ iteratedHorizon N r₁ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [iteratedHorizon_succ]
    exact (Nat.div_le_self _ 2).trans ih

end HorizonHalving

/-! ### 2. Block Upper-Triangular Cholesky Decomposition and Orthogonal Gauge Structure -/

section BlockCholeskyGauge

/-- Time-step block index `k : Fin (N + 1)` of a lexicographic MIMO index `p`. -/
def timeBlockIndex {N K : ℕ} (p : Lex (Fin (N + 1) × Fin K)) : Fin (N + 1) :=
  (ofLex p).1

/-- Definitional unfolding of `timeBlockIndex`. -/
theorem timeBlockIndex_def {N K : ℕ} (p : Lex (Fin (N + 1) × Fin K)) :
    timeBlockIndex p = (ofLex p).1 := rfl

/-- Evaluation of `timeBlockIndex` on `toLex (k, i)`. -/
@[simp]
theorem timeBlockIndex_toLex {N K : ℕ} (k : Fin (N + 1)) (i : Fin K) :
    timeBlockIndex (toLex (k, i)) = k := rfl

/-- A matrix on `Lex (Fin (N + 1) × Fin K)` is **block upper triangular** (with $K \times K$
blocks indexed by time steps `Fin (N + 1)`) if every strictly lower block `l > k` is zero. -/
def IsBlockUpperTriangular {N K : ℕ}
    (U : Matrix (Lex (Fin (N + 1) × Fin K)) (Lex (Fin (N + 1) × Fin K)) ℝ) : Prop :=
  U.BlockTriangular timeBlockIndex

/-- Definitional unfolding of `IsBlockUpperTriangular`. -/
theorem isBlockUpperTriangular_def {N K : ℕ}
    (U : Matrix (Lex (Fin (N + 1) × Fin K)) (Lex (Fin (N + 1) × Fin K)) ℝ) :
    IsBlockUpperTriangular U ↔ U.BlockTriangular timeBlockIndex := Iff.rfl

/-- Block-entry characterization of `IsBlockUpperTriangular`. -/
theorem isBlockUpperTriangular_iff {N K : ℕ}
    {U : Matrix (Lex (Fin (N + 1) × Fin K)) (Lex (Fin (N + 1) × Fin K)) ℝ} :
    IsBlockUpperTriangular U ↔
      ∀ ⦃k l : Fin (N + 1)⦄, k < l → ∀ i j : Fin K, U (toLex (l, j)) (toLex (k, i)) = 0 := by
  constructor
  · intro hU k l hkl i j
    exact hU hkl
  · intro h p q hpq
    exact h hpq (ofLex q).2 (ofLex p).2

/-- A matrix on `Lex (Fin (N + 1) × Fin K)` is **block diagonal** if every off-diagonal
$K \times K$ block `k ≠ l` vanishes. -/
def IsBlockDiagonal {N K : ℕ}
    (Q : Matrix (Lex (Fin (N + 1) × Fin K)) (Lex (Fin (N + 1) × Fin K)) ℝ) : Prop :=
  ∀ ⦃k l : Fin (N + 1)⦄, k ≠ l → ∀ i j : Fin K, Q (toLex (k, i)) (toLex (l, j)) = 0

/-- Every scalar upper-triangular matrix on `Lex (Fin (N + 1) × Fin K)` is block upper
triangular. -/
theorem isBlockUpperTriangular_of_isUpperTriangular {N K : ℕ}
    {U : Matrix (Lex (Fin (N + 1) × Fin K)) (Lex (Fin (N + 1) × Fin K)) ℝ}
    (hU : U.IsUpperTriangular) : IsBlockUpperTriangular U := by
  rw [isBlockUpperTriangular_iff]
  intro k l hkl i j
  have hlt : toLex (k, i) < toLex (l, j) := Prod.Lex.lt_iff.mpr (Or.inl hkl)
  exact hU hlt

/-- The canonical upper-triangular Cholesky factor `choleskyUpper M` on
`Lex (Fin (N + 1) × Fin K)` is automatically block upper triangular. -/
theorem isBlockUpperTriangular_choleskyUpper {N K : ℕ}
    (M : Matrix (Lex (Fin (N + 1) × Fin K)) (Lex (Fin (N + 1) × Fin K)) ℝ) :
    IsBlockUpperTriangular (choleskyUpper M) :=
  isBlockUpperTriangular_of_isUpperTriangular (isUpperTriangular_choleskyUpper M)

/-- Product of two block upper-triangular matrices is block upper triangular. -/
theorem isBlockUpperTriangular_mul {N K : ℕ}
    {A B : Matrix (Lex (Fin (N + 1) × Fin K)) (Lex (Fin (N + 1) × Fin K)) ℝ}
    (hA : IsBlockUpperTriangular A) (hB : IsBlockUpperTriangular B) :
    IsBlockUpperTriangular (A * B) :=
  hA.mul hB

/-- The inverse of a block upper-triangular matrix is block upper triangular. -/
theorem isBlockUpperTriangular_inv {N K : ℕ}
    {U : Matrix (Lex (Fin (N + 1) × Fin K)) (Lex (Fin (N + 1) × Fin K)) ℝ}
    (hU : IsBlockUpperTriangular U) : IsBlockUpperTriangular U⁻¹ := by
  by_cases hdet : IsUnit U.det
  · have : Invertible U := Matrix.invertibleOfIsUnitDet U hdet
    exact Matrix.blockTriangular_inv_of_blockTriangular hU
  · rw [Matrix.nonsing_inv_apply_not_isUnit U hdet]
    intro p q _; rfl

/-- Any orthogonal matrix ($Q^\top Q = 1$) that is block upper triangular is **block diagonal**,
and each $K \times K$ diagonal block is orthogonal. -/
theorem isBlockDiagonal_of_isBlockUpperTriangular_orthogonal {N K : ℕ}
    {Q : Matrix (Lex (Fin (N + 1) × Fin K)) (Lex (Fin (N + 1) × Fin K)) ℝ}
    (hQ_tri : IsBlockUpperTriangular Q) (hQ_orth : Qᵀ * Q = 1) :
    IsBlockDiagonal Q ∧
      ∀ k : Fin (N + 1),
        let Qk : Matrix (Fin K) (Fin K) ℝ :=
          Matrix.of fun i j ↦ Q (toLex (k, i)) (toLex (k, j))
        Qkᵀ * Qk = 1 := by
  have hQ_blk := isBlockUpperTriangular_iff.mp hQ_tri
  have hQQ_t : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ_orth
  have hdown : ∀ (d : ℕ) (k : Fin (N + 1)), N - k.val ≤ d →
      (∀ l : Fin (N + 1), l < k → ∀ i j : Fin K, Q (toLex (l, j)) (toLex (k, i)) = 0) ∧
      (let Qk : Matrix (Fin K) (Fin K) ℝ :=
        Matrix.of fun i j ↦ Q (toLex (k, i)) (toLex (k, j))
       Qkᵀ * Qk = 1) := by
    intro d
    induction d with
    | zero =>
      intro k hkN
      have hno_gt : ∀ r : Fin (N + 1), ¬ k < r := fun r hkr ↦ by
        have := r.isLt; have := hkr; omega
      let Qk : Matrix (Fin K) (Fin K) ℝ :=
        Matrix.of fun i j ↦ Q (toLex (k, i)) (toLex (k, j))
      have hQk_mul : Qk * Qkᵀ = 1 := by
        ext i j
        have hentry := congrFun (congrFun hQQ_t (toLex (k, i))) (toLex (k, j))
        rw [Matrix.mul_apply] at hentry
        have hsum :
            (∑ p : Lex (Fin (N + 1) × Fin K),
              Q (toLex (k, i)) p * Qᵀ p (toLex (k, j))) =
            ∑ r : Fin (N + 1), ∑ m : Fin K,
              Q (toLex (k, i)) (toLex (r, m)) * Q (toLex (k, j)) (toLex (r, m)) :=
          Fintype.sum_prod_type (fun p : Fin (N + 1) × Fin K ↦
            Q (toLex (k, i)) (toLex p) * Q (toLex (k, j)) (toLex p))
        rw [hsum, Finset.sum_eq_single k] at hentry
        · by_cases hij : i = j
          · subst hij
            rw [Matrix.one_apply_eq] at hentry
            simpa [Qk, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply] using hentry
          · have hne : (toLex (k, i) : Lex (Fin (N + 1) × Fin K)) ≠ toLex (k, j) :=
              fun h ↦ hij (congrArg Prod.snd (congrArg ofLex h))
            rw [Matrix.one_apply_ne hne] at hentry
            simpa [Qk, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
              Matrix.one_apply_ne hij] using hentry
        · intro r _ hrk
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rcases lt_or_gt_of_ne hrk with hrk | hkr
          · rw [hQ_blk hrk m i, zero_mul]
          · exact absurd hkr (hno_gt r)
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hQk_orth : Qkᵀ * Qk = 1 := mul_eq_one_comm.mp hQk_mul
      refine ⟨fun l hlk i j ↦ ?_, hQk_orth⟩
      have hrow : ∀ m' : Fin K,
          (∑ m : Fin K,
            Q (toLex (l, j)) (toLex (k, m)) * Q (toLex (k, m')) (toLex (k, m))) = 0 := by
        intro m'
        have hentry := congrFun (congrFun hQQ_t (toLex (l, j))) (toLex (k, m'))
        rw [Matrix.one_apply_ne (fun h ↦
            hlk.ne (by simpa using congrArg (fun p : Lex (Fin (N + 1) × Fin K) ↦ (ofLex p).1) h)),
          Matrix.mul_apply] at hentry
        have hsum :
            (∑ p : Lex (Fin (N + 1) × Fin K),
              Q (toLex (l, j)) p * Qᵀ p (toLex (k, m'))) =
            ∑ r : Fin (N + 1), ∑ m : Fin K,
              Q (toLex (l, j)) (toLex (r, m)) * Q (toLex (k, m')) (toLex (r, m)) :=
          Fintype.sum_prod_type (fun p : Fin (N + 1) × Fin K ↦
            Q (toLex (l, j)) (toLex p) * Q (toLex (k, m')) (toLex p))
        rw [hsum, Finset.sum_eq_single k] at hentry
        · exact hentry
        · intro r _ hrk
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rcases lt_or_gt_of_ne hrk with hrk | hkr
          · rw [hQ_blk hrk m m', mul_zero]
          · exact absurd hkr (hno_gt r)
        · intro hk; exact absurd (Finset.mem_univ k) hk
      calc Q (toLex (l, j)) (toLex (k, i))
          = ∑ m : Fin K,
              Q (toLex (l, j)) (toLex (k, m)) * (1 : Matrix (Fin K) (Fin K) ℝ) m i := by
            simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
        _ = ∑ m : Fin K, Q (toLex (l, j)) (toLex (k, m)) * (Qkᵀ * Qk) m i := by rw [hQk_orth]
        _ = ∑ m' : Fin K,
              (∑ m : Fin K,
                Q (toLex (l, j)) (toLex (k, m)) * Q (toLex (k, m')) (toLex (k, m))) *
              Q (toLex (k, m')) (toLex (k, i)) := by
            simp only [Qk, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m' _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = 0 := Finset.sum_eq_zero fun m' _ ↦ by rw [hrow m', zero_mul]
    | succ d ih =>
      intro k hkd
      let Qk : Matrix (Fin K) (Fin K) ℝ :=
        Matrix.of fun i j ↦ Q (toLex (k, i)) (toLex (k, j))
      have hQk_mul : Qk * Qkᵀ = 1 := by
        ext i j
        have hentry := congrFun (congrFun hQQ_t (toLex (k, i))) (toLex (k, j))
        rw [Matrix.mul_apply] at hentry
        have hsum :
            (∑ p : Lex (Fin (N + 1) × Fin K),
              Q (toLex (k, i)) p * Qᵀ p (toLex (k, j))) =
            ∑ r : Fin (N + 1), ∑ m : Fin K,
              Q (toLex (k, i)) (toLex (r, m)) * Q (toLex (k, j)) (toLex (r, m)) :=
          Fintype.sum_prod_type (fun p : Fin (N + 1) × Fin K ↦
            Q (toLex (k, i)) (toLex p) * Q (toLex (k, j)) (toLex p))
        rw [hsum, Finset.sum_eq_single k] at hentry
        · by_cases hij : i = j
          · subst hij
            rw [Matrix.one_apply_eq] at hentry
            simpa [Qk, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply] using hentry
          · have hne : (toLex (k, i) : Lex (Fin (N + 1) × Fin K)) ≠ toLex (k, j) :=
              fun h ↦ hij (congrArg Prod.snd (congrArg ofLex h))
            rw [Matrix.one_apply_ne hne] at hentry
            simpa [Qk, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
              Matrix.one_apply_ne hij] using hentry
        · intro r _ hrk
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rcases lt_or_gt_of_ne hrk with hrk | hkr
          · rw [hQ_blk hrk m i, zero_mul]
          · have hrd : N - r.val ≤ d := by
              have := r.isLt; have := hkr; omega
            rw [(ih r hrd).1 k hkr m i, zero_mul]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hQk_orth : Qkᵀ * Qk = 1 := mul_eq_one_comm.mp hQk_mul
      refine ⟨fun l hlk i j ↦ ?_, hQk_orth⟩
      have hrow : ∀ m' : Fin K,
          (∑ m : Fin K,
            Q (toLex (l, j)) (toLex (k, m)) * Q (toLex (k, m')) (toLex (k, m))) = 0 := by
        intro m'
        have hentry := congrFun (congrFun hQQ_t (toLex (l, j))) (toLex (k, m'))
        rw [Matrix.one_apply_ne (fun h ↦
            hlk.ne (by simpa using congrArg (fun p : Lex (Fin (N + 1) × Fin K) ↦ (ofLex p).1) h)),
          Matrix.mul_apply] at hentry
        have hsum :
            (∑ p : Lex (Fin (N + 1) × Fin K),
              Q (toLex (l, j)) p * Qᵀ p (toLex (k, m'))) =
            ∑ r : Fin (N + 1), ∑ m : Fin K,
              Q (toLex (l, j)) (toLex (r, m)) * Q (toLex (k, m')) (toLex (r, m)) :=
          Fintype.sum_prod_type (fun p : Fin (N + 1) × Fin K ↦
            Q (toLex (l, j)) (toLex p) * Q (toLex (k, m')) (toLex p))
        rw [hsum, Finset.sum_eq_single k] at hentry
        · exact hentry
        · intro r _ hrk
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rcases lt_or_gt_of_ne hrk with hrk | hkr
          · rw [hQ_blk hrk m m', mul_zero]
          · have hrd : N - r.val ≤ d := by
              have := r.isLt; have := hkr; omega
            rw [(ih r hrd).1 k hkr m m', mul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      calc Q (toLex (l, j)) (toLex (k, i))
          = ∑ m : Fin K,
              Q (toLex (l, j)) (toLex (k, m)) * (1 : Matrix (Fin K) (Fin K) ℝ) m i := by
            simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
        _ = ∑ m : Fin K, Q (toLex (l, j)) (toLex (k, m)) * (Qkᵀ * Qk) m i := by rw [hQk_orth]
        _ = ∑ m' : Fin K,
              (∑ m : Fin K,
                Q (toLex (l, j)) (toLex (k, m)) * Q (toLex (k, m')) (toLex (k, m))) *
              Q (toLex (k, m')) (toLex (k, i)) := by
            simp only [Qk, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m' _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = 0 := Finset.sum_eq_zero fun m' _ ↦ by rw [hrow m', zero_mul]
  refine ⟨fun k l hkl i j ↦ ?_, fun k ↦ (hdown N k (Nat.sub_le N k.val)).2⟩
  rcases lt_or_gt_of_ne hkl with hkl | hlk
  · exact (hdown N l (Nat.sub_le N l.val)).1 k hkl j i
  · exact hQ_blk hlk j i

/-- **Block Cholesky orthogonal gauge characterization**: if $U_1, U_2$ are block upper-triangular
matrices on `Lex (Fin (N + 1) × Fin K)` with $U_1^\top U_1 = M = U_2^\top U_2$ and `M.PosDef`,
then $U_1 = Q U_2$ for a block-diagonal orthogonal matrix $Q = U_1 U_2^{-1}$. -/
theorem block_cholesky_gauge_characterization {N K : ℕ}
    {M U₁ U₂ : Matrix (Lex (Fin (N + 1) × Fin K)) (Lex (Fin (N + 1) × Fin K)) ℝ}
    (hM : M.PosDef) (hU₁ : IsBlockUpperTriangular U₁) (hU₂ : IsBlockUpperTriangular U₂)
    (hgram₁ : U₁ᵀ * U₁ = M) (hgram₂ : U₂ᵀ * U₂ = M) :
    let Q := U₁ * U₂⁻¹
    IsBlockDiagonal Q ∧ Qᵀ * Q = 1 ∧ U₁ = Q * U₂ := by
  dsimp only
  have hdet₂ : IsUnit U₂.det := by
    have hdet_sq : U₂.det * U₂.det = M.det := by
      nth_rw 1 [← Matrix.det_transpose]
      rw [← Matrix.det_mul, hgram₂]
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [h0, zero_mul] at hdet_sq
    exact hM.det_pos.ne' hdet_sq.symm
  have hQ_tri : IsBlockUpperTriangular (U₁ * U₂⁻¹) :=
    isBlockUpperTriangular_mul hU₁ (isBlockUpperTriangular_inv hU₂)
  have hQ_orth : (U₁ * U₂⁻¹)ᵀ * (U₁ * U₂⁻¹) = 1 := by
    calc (U₁ * U₂⁻¹)ᵀ * (U₁ * U₂⁻¹)
        = U₂⁻¹ᵀ * (U₁ᵀ * U₁) * U₂⁻¹ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U₂⁻¹ᵀ * (U₂ᵀ * U₂) * U₂⁻¹ := by rw [hgram₁, hgram₂]
      _ = (U₂ * U₂⁻¹)ᵀ * (U₂ * U₂⁻¹) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv U₂ hdet₂, Matrix.transpose_one, Matrix.one_mul]
  have hU₁_eq : U₁ = (U₁ * U₂⁻¹) * U₂ := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul U₂ hdet₂, Matrix.mul_one]
  exact ⟨(isBlockDiagonal_of_isBlockUpperTriangular_orthogonal hQ_tri hQ_orth).1, hQ_orth, hU₁_eq⟩

/-- **Orthogonal gauge invariance** of the data-generated transformation $(U^0)^{-1} U$:
rotating $(U^0, U)$ on the left by a common orthogonal matrix $Q$ ($Q^\top Q = 1$) leaves
$(Q U^0)^{-1} (Q U) = (U^0)^{-1} U$ strictly unchanged. -/
theorem sisoDataSnapshots_orthogonal_gauge_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q U₀ U : Matrix ι ι ℝ} (hQ : Qᵀ * Q = 1) (hU₀ : IsUnit U₀) :
    (Q * U₀)⁻¹ * (Q * U) = U₀⁻¹ * U := by
  have hQ_unit : IsUnit Q := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : Q.det * Q.det = 1 := by
      nth_rw 1 [← Matrix.det_transpose]
      rw [← Matrix.det_mul, hQ, Matrix.det_one]
    exact ⟨⟨Q.det, Q.det, hdet, hdet⟩, rfl⟩
  have hQU₀ : IsUnit (Q * U₀) := hQ_unit.mul hU₀
  have hdetQU₀ : IsUnit (Q * U₀).det := (Matrix.isUnit_iff_isUnit_det _).mp hQU₀
  have hdetU₀ : IsUnit U₀.det := (Matrix.isUnit_iff_isUnit_det _).mp hU₀
  have hmul : (Q * U₀) * (U₀⁻¹ * U) = Q * U := by
    calc (Q * U₀) * (U₀⁻¹ * U) = Q * ((U₀ * U₀⁻¹) * U) := by simp only [Matrix.mul_assoc]
      _ = Q * U := by rw [Matrix.mul_nonsing_inv U₀ hdetU₀, Matrix.one_mul]
  calc (Q * U₀)⁻¹ * (Q * U)
      = (Q * U₀)⁻¹ * ((Q * U₀) * (U₀⁻¹ * U)) := by rw [hmul]
    _ = ((Q * U₀)⁻¹ * (Q * U₀)) * (U₀⁻¹ * U) := by simp only [Matrix.mul_assoc]
    _ = U₀⁻¹ * U := by rw [Matrix.nonsing_inv_mul _ hdetQU₀, Matrix.one_mul]

/-- With the canonical Cholesky factor `choleskyUpper M`, all `(N + 1) * K` orthogonalized MIMO
functions `orthSnapshots u (choleskyUpper M)` are mutually orthonormal. -/
theorem orthonormal_mimo_orthSnapshots {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N K : ℕ}
    {u : Lex (Fin (N + 1) × Fin K) → H}
    (hgram : (ReducedOrder.quasimatrixInner u u).PosDef) :
    Orthonormal ℝ (orthSnapshots u (choleskyUpper (ReducedOrder.quasimatrixInner u u))) :=
  orthonormal_orthSnapshots_choleskyUpper hgram

/-- Multi-source causal subspace spanned by all MIMO snapshots up to time step `k : Fin (N + 1)`
across all `K` sources. -/
def mimoBlockSpan {H : Type*} [AddCommMonoid H] [Module ℝ H] {N K : ℕ}
    (u : Lex (Fin (N + 1) × Fin K) → H) (k : Fin (N + 1)) : Submodule ℝ H :=
  Submodule.span ℝ (u '' {p : Lex (Fin (N + 1) × Fin K) | (ofLex p).1 ≤ k})

/-- Definitional unfolding of `mimoBlockSpan`. -/
theorem mimoBlockSpan_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {N K : ℕ}
    (u : Lex (Fin (N + 1) × Fin K) → H) (k : Fin (N + 1)) :
    mimoBlockSpan u k =
      Submodule.span ℝ (u '' {p : Lex (Fin (N + 1) × Fin K) | (ofLex p).1 ≤ k}) := rfl

private lemma iic_toLex_last_eq {N K : ℕ} (hK : 0 < K) (k : Fin (N + 1)) :
    Set.Iic (toLex (k, ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩)) =
      {p : Lex (Fin (N + 1) × Fin K) | (ofLex p).1 ≤ k} := by
  ext p
  simp only [Set.mem_Iic, Prod.Lex.le_iff]
  constructor
  · rintro (hlt | ⟨heq, _⟩)
    · exact le_of_lt hlt
    · exact le_of_eq heq
  · intro hle
    have hle' : (ofLex p).1 ≤ k := hle
    rcases lt_or_eq_of_le hle' with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have hltK : (ofLex p).2.1 < K := (ofLex p).2.isLt
      exact Nat.le_sub_one_of_lt hltK

/-- Causal multi-source subspace preservation for `orthSnapshots` on `Lex (Fin (N + 1) × Fin K)`. -/
theorem mimoBlockSpan_orthSnapshots_eq {H : Type*} [AddCommMonoid H] [Module ℝ H] {N K : ℕ}
    {u : Lex (Fin (N + 1) × Fin K) → H}
    {U : Matrix (Lex (Fin (N + 1) × Fin K)) (Lex (Fin (N + 1) × Fin K)) ℝ}
    (hU_tri : U.IsUpperTriangular) (hU : IsUnit U) (k : Fin (N + 1)) :
    mimoBlockSpan (orthSnapshots u U) k = mimoBlockSpan u k := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hemp : {p : Lex (Fin (N + 1) × Fin 0) | (ofLex p).1 ≤ k} = ∅ := by
      ext p; exact Fin.elim0 (ofLex p).2
    simp [mimoBlockSpan_def, hemp]
  · rw [mimoBlockSpan_def, mimoBlockSpan_def, ← iic_toLex_last_eq hK k]
    exact causalSpan_orthSnapshots hU_tri hU _

end BlockCholeskyGauge

/-! ### 3. Step 3: MIMO LSL Internal Fields, Subspace Improvement, and SISO-Only Update -/

section MimoLslStep

/-- MIMO data-generated internal snapshots $\vec{\mathbf{u}} = \vec{u}^0 (U^0)^{-1} U$
computed from a regularized MIMO mass matrix `M_reg`. -/
def mimoLslSnapshotsFromMass {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (N : ℕ)
    (M_reg : Matrix (Lex (Fin (N + 1) × Fin K)) (Lex (Fin (N + 1) × Fin K)) ℝ) :
    Lex (Fin (N + 1) × Fin K) → L2Omega Ω :=
  sisoDataSnapshots (mimoSnapshots (neumannLaplacianNeg Ω) τ N g)
    (mimoMassMatrixFromTransfer (mimoTransfer (neumannLaplacianNeg Ω) g) τ N) M_reg

/-- Definitional unfolding of `mimoLslSnapshotsFromMass`. -/
theorem mimoLslSnapshotsFromMass_def {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (N : ℕ)
    (M_reg : Matrix (Lex (Fin (N + 1) × Fin K)) (Lex (Fin (N + 1) × Fin K)) ℝ) :
    mimoLslSnapshotsFromMass Ω g τ N M_reg =
      sisoDataSnapshots (mimoSnapshots (neumannLaplacianNeg Ω) τ N g)
        (mimoMassMatrixFromTransfer (mimoTransfer (neumannLaplacianNeg Ω) g) τ N) M_reg := rfl

/-- MIMO data-generated internal snapshots computed from a full $K \times K$ transfer function
`F_mimo` with eigenvalue regularization threshold `ε₀`. -/
def mimoLslSnapshots {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (N : ℕ)
    (F_mimo : ℝ → Matrix (Fin K) (Fin K) ℝ) (ε₀ : ℝ) :
    Lex (Fin (N + 1) × Fin K) → L2Omega Ω :=
  mimoLslSnapshotsFromMass Ω g τ N
    (regularizeMassMatrix (mimoMassMatrixFromTransfer F_mimo τ N) ε₀)

/-- Definitional unfolding of `mimoLslSnapshots`. -/
theorem mimoLslSnapshots_def {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (N : ℕ)
    (F_mimo : ℝ → Matrix (Fin K) (Fin K) ℝ) (ε₀ : ℝ) :
    mimoLslSnapshots Ω g τ N F_mimo ε₀ =
      mimoLslSnapshotsFromMass Ω g τ N
        (regularizeMassMatrix (mimoMassMatrixFromTransfer F_mimo τ N) ε₀) := rfl

/-- Extract the `N + 1` time snapshots corresponding to source `j : Fin K` from a MIMO snapshot
family indexed by `Lex (Fin (N + 1) × Fin K)`. -/
def mimoLslSourceSnapshots {H : Type*} {N K : ℕ}
    (u_mimo : Lex (Fin (N + 1) × Fin K) → H) (j : Fin K) : Fin (N + 1) → H :=
  fun k : Fin (N + 1) ↦ u_mimo (toLex (k, j))

/-- Definitional unfolding of `mimoLslSourceSnapshots`. -/
theorem mimoLslSourceSnapshots_def {H : Type*} {N K : ℕ}
    (u_mimo : Lex (Fin (N + 1) × Fin K) → H) (j : Fin K) :
    mimoLslSourceSnapshots u_mimo j = fun k : Fin (N + 1) ↦ u_mimo (toLex (k, j)) := rfl

/-- Entrywise evaluation of `mimoLslSourceSnapshots`. -/
@[simp, grind =]
theorem mimoLslSourceSnapshots_apply {H : Type*} {N K : ℕ}
    (u_mimo : Lex (Fin (N + 1) × Fin K) → H) (j : Fin K) (k : Fin (N + 1)) :
    mimoLslSourceSnapshots u_mimo j k = u_mimo (toLex (k, j)) := rfl

/-- Time-interpolated MIMO LSL internal field trajectory $\mathbf{u}^{(j)}(x, t)$ for source
`j : Fin K` from a MIMO snapshot family `u_mimo`. -/
def mimoLslField {H : Type*} [AddCommGroup H] [Module ℝ H] {N K : ℕ} (τ : ℝ)
    (u_mimo : Lex (Fin (N + 1) × Fin K) → H) (j : Fin K) (t : ℝ) : H :=
  snapshotTimeInterp τ (mimoLslSourceSnapshots u_mimo j) t

/-- Definitional unfolding of `mimoLslField`. -/
theorem mimoLslField_def {H : Type*} [AddCommGroup H] [Module ℝ H] {N K : ℕ} (τ : ℝ)
    (u_mimo : Lex (Fin (N + 1) × Fin K) → H) (j : Fin K) (t : ℝ) :
    mimoLslField τ u_mimo j t = snapshotTimeInterp τ (mimoLslSourceSnapshots u_mimo j) t := rfl

/-- Continuity of the time-interpolated MIMO LSL internal field `mimoLslField τ u_mimo j`. -/
@[fun_prop]
theorem continuous_mimoLslField {H : Type*} [AddCommGroup H] [Module ℝ H]
    [TopologicalSpace H] [ContinuousAdd H] [ContinuousSMul ℝ H] {N K : ℕ} (τ : ℝ)
    (u_mimo : Lex (Fin (N + 1) × Fin K) → H) (j : Fin K) :
    Continuous (mimoLslField τ u_mimo j) :=
  continuous_snapshotTimeInterp τ (mimoLslSourceSnapshots u_mimo j)

/-- Evenness in time of `mimoLslField`. -/
@[simp]
theorem mimoLslField_neg {H : Type*} [AddCommGroup H] [Module ℝ H] {N K : ℕ} (τ : ℝ)
    (u_mimo : Lex (Fin (N + 1) × Fin K) → H) (j : Fin K) (t : ℝ) :
    mimoLslField τ u_mimo j (-t) = mimoLslField τ u_mimo j t :=
  snapshotTimeInterp_neg τ _ t

/-- Exact nodal agreement `mimoLslField τ u_mimo j (k * τ) = u_mimo (toLex (k, j))` when `0 < τ`. -/
@[simp]
theorem mimoLslField_node {H : Type*} [AddCommGroup H] [Module ℝ H] {N K : ℕ} {τ : ℝ}
    (hτ : 0 < τ) (u_mimo : Lex (Fin (N + 1) × Fin K) → H) (j : Fin K) (k : Fin (N + 1)) :
    mimoLslField τ u_mimo j (((k : ℕ) : ℝ) * τ) = u_mimo (toLex (k, j)) :=
  snapshotTimeInterp_node hτ _ k

/-- **Exact MIMO Gram reproduction**: whenever the background MIMO mass matrix $M^0$ is positive
definite and `M_reg` is positive semidefinite, `mimoLslSnapshotsFromMass Ω g τ N M_reg` has Gram
matrix equal to `M_reg` (matching both diagonal and cross-source inner products). -/
theorem quasimatrixInner_mimoLslSnapshotsFromMass {d K : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : Fin K → L2Omega Ω) (τ : ℝ) (N : ℕ)
    (hM₀ : (mimoMassMatrixFromTransfer (mimoTransfer (neumannLaplacianNeg Ω) g) τ N).PosDef)
    {M_reg : Matrix (Lex (Fin (N + 1) × Fin K)) (Lex (Fin (N + 1) × Fin K)) ℝ}
    (hM_psd : M_reg.PosSemidef) :
    ReducedOrder.quasimatrixInner (mimoLslSnapshotsFromMass Ω g τ N M_reg)
        (mimoLslSnapshotsFromMass Ω g τ N M_reg) = M_reg :=
  quasimatrixInner_sisoDataSnapshots
    (quasimatrixInner_mimoSnapshots_eq_mimoMassMatrixFromTransfer
      (isSelfAdjoint_neumannLaplacianNeg Ω) τ N g)
    hM₀ hM_psd

/-- **Unconditional MIMO Gram reproduction under positive regularization**: for any `0 < ε₀` and
positive-definite background MIMO mass matrix $M^0$, `mimoLslSnapshots Ω g τ N F_mimo ε₀` has
Gram matrix equal to `regularizeMassMatrix (mimoMassMatrixFromTransfer F_mimo τ N) ε₀`. -/
theorem quasimatrixInner_mimoLslSnapshots {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (N : ℕ)
    (hM₀ : (mimoMassMatrixFromTransfer (mimoTransfer (neumannLaplacianNeg Ω) g) τ N).PosDef)
    (F_mimo : ℝ → Matrix (Fin K) (Fin K) ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ReducedOrder.quasimatrixInner (mimoLslSnapshots Ω g τ N F_mimo ε₀)
        (mimoLslSnapshots Ω g τ N F_mimo ε₀) =
      regularizeMassMatrix (mimoMassMatrixFromTransfer F_mimo τ N) ε₀ :=
  quasimatrixInner_mimoLslSnapshotsFromMass Ω g τ N hM₀
    (posDef_regularizeMassMatrix _ hε₀).posSemidef

/-- **Single-source vs. multi-source subspace inclusion**: for any source `j : Fin K` and time step
`k : Fin (N + 1)`, the SISO causal snapshot span for source `j` is contained in the full MIMO
multi-source block span `mimoBlockSpan`. -/
theorem sisoSpan_le_mimoBlockSpan {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : H →ₗ.[ℝ] H) (τ : ℝ) (N : ℕ) {K : ℕ} (g : Fin K → H)
    (j : Fin K) (k : Fin (N + 1)) :
    Submodule.span ℝ (sisoSnapshots A τ (N + 1) (g j) '' Set.Iic k) ≤
      mimoBlockSpan (mimoSnapshots A τ N g) k := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, hm, rfl⟩
  exact Submodule.subset_span ⟨toLex (m, j), hm, rfl⟩

/-- **Multi-source causal subspace preservation for MIMO LSL**: when $M^0$ and `M_reg` are
positive definite, the MIMO data-generated internal snapshots up to time `k` span the full
multi-source background causal subspace `mimoBlockSpan (mimoSnapshots ...) k`. -/
theorem mimoBlockSpan_mimoLslSnapshotsFromMass_eq {d K : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : Fin K → L2Omega Ω) (τ : ℝ) (N : ℕ)
    (hM₀ : (mimoMassMatrixFromTransfer (mimoTransfer (neumannLaplacianNeg Ω) g) τ N).PosDef)
    {M_reg : Matrix (Lex (Fin (N + 1) × Fin K)) (Lex (Fin (N + 1) × Fin K)) ℝ}
    (hM_pd : M_reg.PosDef) (k : Fin (N + 1)) :
    mimoBlockSpan (mimoLslSnapshotsFromMass Ω g τ N M_reg) k =
      mimoBlockSpan (mimoSnapshots (neumannLaplacianNeg Ω) τ N g) k := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hemp : {p : Lex (Fin (N + 1) × Fin 0) | (ofLex p).1 ≤ k} = ∅ := by
      ext p; exact Fin.elim0 (ofLex p).2
    simp [mimoBlockSpan_def, hemp]
  · rw [mimoBlockSpan_def, mimoBlockSpan_def, ← iic_toLex_last_eq hK k]
    exact causalSpan_sisoDataSnapshots hM₀ hM_pd _

/-- **MIMO Born limit**: when `F_mimo` equals the background transfer function `mimoTransfer
(neumannLaplacianNeg Ω) g`, $M^0$ is positive definite, and $10^{-12} \lambda^+_{\max}(M^0) \le
\lambda^+_{\min}(M^0)$, `mimoLslSnapshots` with `doublePrecisionThreshold M⁰` recovers the exact
background MIMO snapshots `mimoSnapshots (neumannLaplacianNeg Ω) τ N g`. -/
theorem mimoLslSnapshots_eq_born {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (N : ℕ)
    (hM₀ : (mimoMassMatrixFromTransfer (mimoTransfer (neumannLaplacianNeg Ω) g) τ N).PosDef)
    (hcond :
      (10 : ℝ) ^ (-12 : ℤ) *
          maxPosEigenvalue
            (mimoMassMatrixFromTransfer (mimoTransfer (neumannLaplacianNeg Ω) g) τ N) ≤
        minPosEigenvalue
          (mimoMassMatrixFromTransfer (mimoTransfer (neumannLaplacianNeg Ω) g) τ N)) :
    let M₀ := mimoMassMatrixFromTransfer (mimoTransfer (neumannLaplacianNeg Ω) g) τ N
    mimoLslSnapshots Ω g τ N (mimoTransfer (neumannLaplacianNeg Ω) g)
        (doublePrecisionThreshold M₀) =
      mimoSnapshots (neumannLaplacianNeg Ω) τ N g := by
  dsimp only
  rw [mimoLslSnapshots_def, mimoLslSnapshotsFromMass_def,
    regularizeMassMatrix_doublePrecisionThreshold_eq_self hM₀ hcond,
    sisoDataSnapshots_self hM₀]

/-- Predicate asserting that `q_rec` solves the $K (N + 1)$ SISO-only Lippmann–Schwinger
equations `\eqref{LipschLjcompleted}` at time steps $k = 0, \dots, N$ using the MIMO internal
snapshot family `u_mimo` and **only the true diagonal monostatic data** `F_siso`. -/
def IsMimoLslExactSolution {d K N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (F_siso : Fin K → ℝ → ℝ)
    (u_mimo : Lex (Fin (N + 1) × Fin K) → L2Omega Ω)
    (q_rec : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (j : Fin K) (k : Fin (N + 1)),
    sisoTransfer (neumannLaplacianNeg Ω) g j (((k : ℕ) : ℝ) * τ) -
        F_siso j (((k : ℕ) : ℝ) * τ) =
      sisoLippmannSchwingerRhs Ω g (mimoLslField τ u_mimo) q_rec j (((k : ℕ) : ℝ) * τ)

/-- Definitional unfolding of `IsMimoLslExactSolution`. -/
theorem isMimoLslExactSolution_def {d K N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (F_siso : Fin K → ℝ → ℝ)
    (u_mimo : Lex (Fin (N + 1) × Fin K) → L2Omega Ω)
    (q_rec : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMimoLslExactSolution Ω g τ F_siso u_mimo q_rec ↔
      ∀ (j : Fin K) (k : Fin (N + 1)),
        sisoTransfer (neumannLaplacianNeg Ω) g j (((k : ℕ) : ℝ) * τ) -
            F_siso j (((k : ℕ) : ℝ) * τ) =
          sisoLippmannSchwingerRhs Ω g (mimoLslField τ u_mimo) q_rec j (((k : ℕ) : ℝ) * τ) :=
  Iff.rfl

/-- **SISO-only Lippmann–Schwinger obliviousness to off-diagonal data**: given internal snapshots
`u_mimo`, the Lippmann–Schwinger inversion equation `\eqref{LipschLjcompleted}` depends **solely**
on the diagonal entries `F_data t j j` and is completely invariant under arbitrary changes to the
off-diagonal entries `F_data t i j` (`i ≠ j`). -/
theorem isMimoLslExactSolution_iff_of_diag_eq {d K N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : Fin K → L2Omega Ω) (τ : ℝ)
    (F₁ F₂ : ℝ → Matrix (Fin K) (Fin K) ℝ)
    (hdiag : ∀ t (j : Fin K), F₁ t j j = F₂ t j j)
    (u_mimo : Lex (Fin (N + 1) × Fin K) → L2Omega Ω)
    (q_rec : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMimoLslExactSolution Ω g τ (fun j t ↦ F₁ t j j) u_mimo q_rec ↔
      IsMimoLslExactSolution Ω g τ (fun j t ↦ F₂ t j j) u_mimo q_rec := by
  simp only [isMimoLslExactSolution_def, hdiag]

/-- Tikhonov-regularized potential reconstructed in Step 3 (`\eqref{LipschLjcompleted}`) using
the MIMO internal field family `mimoLslField τ u_mimo` and only the diagonal monostatic data
`F_siso`. -/
def mimoLslTikhonovPotential {d K N P : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (F_siso : Fin K → ℝ → ℝ)
    (u_mimo : Lex (Fin (N + 1) × Fin K) → L2Omega Ω)
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sisoTikhonovPotential
    (sisoGalerkinMatrix Ω g (mimoLslField τ u_mimo) τ φ)
    (sisoDataMismatchVector Ω g τ (N + 1) F_siso) lam φ z

/-- Definitional unfolding of `mimoLslTikhonovPotential`. -/
theorem mimoLslTikhonovPotential_def {d K N P : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (F_siso : Fin K → ℝ → ℝ)
    (u_mimo : Lex (Fin (N + 1) × Fin K) → L2Omega Ω)
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    mimoLslTikhonovPotential Ω g τ F_siso u_mimo φ lam z =
      sisoTikhonovPotential
        (sisoGalerkinMatrix Ω g (mimoLslField τ u_mimo) τ φ)
        (sisoDataMismatchVector Ω g τ (N + 1) F_siso) lam φ z := rfl

/-- Unapplied definitional unfolding of `mimoLslTikhonovPotential`. -/
theorem mimoLslTikhonovPotential_fun_def {d K N P : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (F_siso : Fin K → ℝ → ℝ)
    (u_mimo : Lex (Fin (N + 1) × Fin K) → L2Omega Ω)
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) :
    mimoLslTikhonovPotential Ω g τ F_siso u_mimo φ lam =
      sisoTikhonovPotential
        (sisoGalerkinMatrix Ω g (mimoLslField τ u_mimo) τ φ)
        (sisoDataMismatchVector Ω g τ (N + 1) F_siso) lam φ := rfl

/-- **Obliviousness of the Tikhonov MIMO LSL reconstruction to off-diagonal data**: for fixed
internal snapshots `u_mimo`, `mimoLslTikhonovPotential` depends only on the diagonal entries
`F_data t j j` and is unchanged by arbitrary off-diagonal perturbations. -/
theorem mimoLslTikhonovPotential_eq_of_diag_eq {d K N P : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : Fin K → L2Omega Ω) (τ : ℝ)
    (F₁ F₂ : ℝ → Matrix (Fin K) (Fin K) ℝ)
    (hdiag : ∀ t (j : Fin K), F₁ t j j = F₂ t j j)
    (u_mimo : Lex (Fin (N + 1) × Fin K) → L2Omega Ω)
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    mimoLslTikhonovPotential Ω g τ (fun j t ↦ F₁ t j j) u_mimo φ lam z =
      mimoLslTikhonovPotential Ω g τ (fun j t ↦ F₂ t j j) u_mimo φ lam z := by
  have hfun : (fun j t ↦ F₁ t j j) = (fun j t ↦ F₂ t j j) := funext fun j ↦ funext fun t ↦ hdiag t j
  rw [hfun]

/-- **Quantitative residual-defect bound for the Step 3 MIMO LSL reconstruction**: if `q_rec`
solves `IsMimoLslExactSolution` with the true monostatic data and the MIMO internal field
`mimoLslField τ u_mimo j` approximates the true wave solution within `δ` on `[0, k * τ]`, then
the linearized residual defect on `q_rec - q` is bounded by
$\frac{1}{2}(k\tau)^2 \|g_j\| \|q\|_{L^\infty(\Omega)} \delta$. -/
theorem norm_isMimoLslExactSolution_residual_le {d K N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {q q_rec : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ q x)
    (hq_rec : MemLp q_rec ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Fin K → L2Omega Ω) {τ : ℝ} (hτ : 0 ≤ τ)
    (u_mimo : Lex (Fin (N + 1) × Fin K) → L2Omega Ω)
    (hsol : IsMimoLslExactSolution Ω g τ (sisoTransfer (neumannScatteringOp Ω q) g) u_mimo q_rec)
    (j : Fin K) (k : Fin (N + 1)) {δ : ℝ}
    (hδ : ∀ t ∈ Set.Icc 0 (((k : ℕ) : ℝ) * τ),
      ‖waveSol (neumannScatteringOp Ω q) (g j) t - mimoLslField τ u_mimo j t‖ ≤ δ) :
    |sisoLippmannSchwingerRhs Ω g (mimoLslField τ u_mimo) (q_rec - q) j (((k : ℕ) : ℝ) * τ)| ≤
      (1 / 2 : ℝ) * (((k : ℕ) : ℝ) * τ) ^ 2 * ‖g j‖ * ‖potentialMulOp Ω q‖ * δ := by
  have hu : ∀ i, Continuous (mimoLslField τ u_mimo i) := fun i ↦ continuous_mimoLslField τ u_mimo i
  have hid :
      sisoLippmannSchwingerRhs Ω g (mimoLslField τ u_mimo) (q_rec - q) j (((k : ℕ) : ℝ) * τ) =
        (sisoTransfer (neumannLaplacianNeg Ω) g j (((k : ℕ) : ℝ) * τ) -
          sisoTransfer (neumannScatteringOp Ω q) g j (((k : ℕ) : ℝ) * τ)) -
        sisoLippmannSchwingerRhs Ω g (mimoLslField τ u_mimo) q j (((k : ℕ) : ℝ) * τ) := by
    rw [sisoLippmannSchwingerRhs_sub Ω g hu hq_rec hq j (((k : ℕ) : ℝ) * τ), ← hsol j k]
  rw [hid]
  exact siso_lippmann_schwinger_defect_bound Ω hq hq_nn g τ
    (fun i ↦ mimoLslSourceSnapshots u_mimo i) j
    (mul_nonneg (Nat.cast_nonneg _) hτ) hδ

end MimoLslStep

/-! ### 4. Step 4 & Algorithm 1: Iterative Data-Completion Loop -/

section IterativeLoop

/-- State of the iterative ROM data-completion loop (Algorithm 1, `alg:romcompute`), recording
the current maximum discrete time index `horizon`, the current approximate internal field
trajectories `uField`, and the current potential reconstruction `qEst`. -/
structure DataCompletionState (d K : ℕ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) where
  /-- Current maximum time-step index `N_r` (`N_r + 1` snapshots $k = 0, \dots, N_r$). -/
  horizon : ℕ
  /-- Current internal wave-field approximations $\mathbf{u}^{(j)}(x, t)$ for $j = 1, \dots, K$. -/
  uField : Fin K → ℝ → L2Omega Ω
  /-- Current reconstructed scattering potential $\mathbf{q}(x)$. -/
  qEst : EuclideanSpace ℝ (Fin d) → ℝ

/-- **Step 1 of Algorithm 1**: initialize `DataCompletionState` at horizon `n - 1` from SISO LSL
internal fields and Tikhonov-regularized SISO Lippmann–Schwinger inversion. -/
def sisoInitialStep {d K P : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (n : ℕ) (F_siso : Fin K → ℝ → ℝ)
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ) (lam_tikh : ℝ) :
    DataCompletionState d K Ω where
  horizon := n - 1
  uField := fun j ↦ sisoLslField (neumannLaplacianNeg Ω) τ n (g j) (F_siso j)
  qEst := sisoTikhonovPotential
    (sisoGalerkinMatrix Ω g
      (fun j ↦ sisoLslField (neumannLaplacianNeg Ω) τ n (g j) (F_siso j)) τ φ)
    (sisoDataMismatchVector Ω g τ n F_siso) lam_tikh φ

/-- **One lifting + regularization + MIMO LSL + SISO-update iteration** (Steps 2–4 of
Algorithm 1): halves `horizon` from `N` to `N / 2`, lifts off-diagonal data via
`liftedMimoTransfer`, forms `mimoMassMatrixFromTransfer`, regularizes with
`doublePrecisionThreshold`, computes `mimoLslField`, and solves the SISO-only Tikhonov
Lippmann–Schwinger system for the updated potential. -/
def dataCompletionStep {d K P : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (F_siso : Fin K → ℝ → ℝ)
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ) (lam_tikh : ℝ)
    (st : DataCompletionState d K Ω) : DataCompletionState d K Ω :=
  let N_next := halvedHorizon (st.horizon + 1)
  let F_lifted := liftedMimoTransfer Ω g F_siso st.uField st.qEst
  let M_raw := mimoMassMatrixFromTransfer F_lifted τ N_next
  let ε₀ := doublePrecisionThreshold M_raw
  let u_mimo := mimoLslSnapshots Ω g τ N_next F_lifted ε₀
  { horizon := N_next
    uField := mimoLslField τ u_mimo
    qEst := mimoLslTikhonovPotential Ω g τ F_siso u_mimo φ lam_tikh }

/-- Execute `R` iterations of `dataCompletionStep` starting from `st₀` (Algorithm 1, Step 4). -/
def runDataCompletionLoop {d K P : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (F_siso : Fin K → ℝ → ℝ)
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ) (lam_tikh : ℝ) :
    ℕ → DataCompletionState d K Ω → DataCompletionState d K Ω
  | 0, st₀ => st₀
  | R + 1, st₀ =>
      dataCompletionStep Ω g τ F_siso φ lam_tikh
        (runDataCompletionLoop Ω g τ F_siso φ lam_tikh R st₀)

/-- Zero iterations leaves `st₀` unchanged. -/
@[simp]
theorem runDataCompletionLoop_zero {d K P : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (F_siso : Fin K → ℝ → ℝ)
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ) (lam_tikh : ℝ)
    (st₀ : DataCompletionState d K Ω) :
    runDataCompletionLoop Ω g τ F_siso φ lam_tikh 0 st₀ = st₀ := rfl

/-- One-step unfolding of `runDataCompletionLoop`. -/
@[simp]
theorem runDataCompletionLoop_succ {d K P : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (F_siso : Fin K → ℝ → ℝ)
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ) (lam_tikh : ℝ)
    (R : ℕ) (st₀ : DataCompletionState d K Ω) :
    runDataCompletionLoop Ω g τ F_siso φ lam_tikh (R + 1) st₀ =
      dataCompletionStep Ω g τ F_siso φ lam_tikh
        (runDataCompletionLoop Ω g τ F_siso φ lam_tikh R st₀) := rfl

/-- **Exact horizon evolution across `R` data-completion iterations**: after `R` iterations,
`horizon` equals `iteratedHorizon st₀.horizon R = st₀.horizon / 2 ^ R`. -/
theorem horizon_runDataCompletionLoop {d K P : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (F_siso : Fin K → ℝ → ℝ)
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ) (lam_tikh : ℝ)
    (R : ℕ) (st₀ : DataCompletionState d K Ω) :
    (runDataCompletionLoop Ω g τ F_siso φ lam_tikh R st₀).horizon =
      st₀.horizon / 2 ^ R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [runDataCompletionLoop_succ]
    change halvedHorizon ((runDataCompletionLoop Ω g τ F_siso φ lam_tikh R st₀).horizon + 1) = _
    rw [halvedHorizon_succ_eq, ih, Nat.div_div_eq_div_mul, ← pow_succ]

/-- Continuity of every internal field trajectory `uField j` at every iteration `R` whenever the
initial field trajectories are continuous. -/
theorem continuous_uField_runDataCompletionLoop {d K P : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (F_siso : Fin K → ℝ → ℝ)
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ) (lam_tikh : ℝ)
    (R : ℕ) {st₀ : DataCompletionState d K Ω} (hu₀ : ∀ j, Continuous (st₀.uField j))
    (j : Fin K) :
    Continuous ((runDataCompletionLoop Ω g τ F_siso φ lam_tikh R st₀).uField j) := by
  cases R with
  | zero => exact hu₀ j
  | succ R =>
    rw [runDataCompletionLoop_succ]
    exact continuous_mimoLslField τ _ j

/-- Essential boundedness (`MemLp qEst ⊤`) of the reconstructed potential at every iteration `R`
whenever `st₀.qEst ∈ L^\infty(\Omega)` and each basis function `φ p ∈ L^\infty(\Omega)`. -/
theorem memLp_qEst_runDataCompletionLoop {d K P : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) (F_siso : Fin K → ℝ → ℝ)
    {φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ p : Fin P, MemLp (φ p) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (lam_tikh : ℝ) (R : ℕ) {st₀ : DataCompletionState d K Ω}
    (hq₀ : MemLp st₀.qEst ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (runDataCompletionLoop Ω g τ F_siso φ lam_tikh R st₀).qEst ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  cases R with
  | zero => exact hq₀
  | succ R =>
    rw [runDataCompletionLoop_succ, dataCompletionStep]
    dsimp only
    rw [mimoLslTikhonovPotential_fun_def]
    set c : EuclideanSpace ℝ (Fin P) :=
      sisoTikhonovCoeffs (sisoGalerkinMatrix Ω g _ τ φ)
        (sisoDataMismatchVector Ω g τ _ F_siso) lam_tikh
    change MemLp (fun z ↦ ∑ p : Fin P, c p * φ p z) ⊤ _
    have heq : (fun z ↦ ∑ p : Fin P, c p * φ p z) = ∑ p : Fin P, c p • φ p := by
      ext z; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact Finset.induction_on Finset.univ (by simp only [Finset.sum_empty]; exact MemLp.zero)
      fun p S hp ih ↦ by
        rw [Finset.sum_insert hp]
        exact ((hφ p).const_smul (c p)).add ih

/-- **Zero-potential fixed-point theorem for the iterative data-completion loop**: when the
measured SISO data equals the background SISO data `sisoTransfer (neumannLaplacianNeg Ω) g`,
`1 ≤ n`, and all background SISO and MIMO mass matrices are positive definite and satisfy
the double-precision conditioning bound, `sisoInitialStep` and every iterate
`runDataCompletionLoop ... R` reconstruct `qEst = 0` and preserve the exact background trajectories
`uField j = snapshotTimeInterp τ (mimoSnapshots ...)`. -/
theorem runDataCompletionLoop_zero_potential {d K P : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (τ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (φ : Fin P → EuclideanSpace ℝ (Fin d) → ℝ) (lam_tikh : ℝ)
    (hM₀_siso : ∀ j : Fin K, (sisoMassMatrix (neumannLaplacianNeg Ω) τ n (g j)).PosDef)
    (hM₀_mimo : ∀ N : ℕ,
      (mimoMassMatrixFromTransfer (mimoTransfer (neumannLaplacianNeg Ω) g) τ N).PosDef)
    (hcond : ∀ N : ℕ,
      let M₀ := mimoMassMatrixFromTransfer (mimoTransfer (neumannLaplacianNeg Ω) g) τ N
      (10 : ℝ) ^ (-12 : ℤ) * maxPosEigenvalue M₀ ≤ minPosEigenvalue M₀)
    (R : ℕ) :
    let F_bg := sisoTransfer (neumannLaplacianNeg Ω) g
    let st₀ := sisoInitialStep Ω g τ n F_bg φ lam_tikh
    let stR := runDataCompletionLoop Ω g τ F_bg φ lam_tikh R st₀
    stR.qEst = 0 ∧
      ∀ j : Fin K,
        stR.uField j =
          snapshotTimeInterp τ
            (mimoLslSourceSnapshots (mimoSnapshots (neumannLaplacianNeg Ω) τ stR.horizon g) j) := by
  dsimp only
  set F_bg := sisoTransfer (neumannLaplacianNeg Ω) g
  set st₀ := sisoInitialStep Ω g τ n F_bg φ lam_tikh
  have hst₀_q : st₀.qEst = 0 := by
    have hb0 : sisoDataMismatchVector Ω g τ n F_bg = 0 := by
      apply WithLp.ofLp_injective 2
      ext ⟨j, k⟩
      change sisoDataMismatchVector Ω g τ n F_bg (j, k) = 0
      simp [sisoDataMismatchVector_apply, F_bg]
    ext z
    simp [st₀, sisoInitialStep, sisoTikhonovPotential_def, sisoTikhonovCoeffs_def, hb0]
  have hst₀_u : ∀ j : Fin K,
      st₀.uField j =
        snapshotTimeInterp τ
          (mimoLslSourceSnapshots (mimoSnapshots (neumannLaplacianNeg Ω) τ st₀.horizon g) j) := by
    intro j
    have hsnap : sisoLslSnapshots (neumannLaplacianNeg Ω) τ n (g j) (F_bg j) =
        sisoSnapshots (neumannLaplacianNeg Ω) τ n (g j) := by
      apply sisoLslSnapshots_eq_born _ _ _ _ _ _ (hM₀_siso j)
      exact (sisoMassMatrix_eq_sisoMassFromResponse
        (isSelfAdjoint_neumannLaplacianNeg Ω) g j τ n).symm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    ext t
    dsimp only [st₀, sisoInitialStep]
    rw [sisoLslField_def, hsnap]
    rfl
  induction R with
  | zero => exact ⟨hst₀_q, hst₀_u⟩
  | succ R ih =>
    rcases ih with ⟨hqR, huR⟩
    rw [runDataCompletionLoop_succ]
    set stR := runDataCompletionLoop Ω g τ F_bg φ lam_tikh R st₀
    set N_next := halvedHorizon (stR.horizon + 1)
    have hFlift : liftedMimoTransfer Ω g F_bg stR.uField stR.qEst =
        mimoTransfer (neumannLaplacianNeg Ω) g := by
      ext s i j
      rw [liftedMimoTransfer_apply]
      split_ifs with hij
      · subst hij; simp [F_bg, sisoTransfer_apply]
      · rw [hqR, mimoLippmannSchwingerIntegral_zero_potential, sub_zero]
    have hsnap_mimo :
        mimoLslSnapshots Ω g τ N_next (liftedMimoTransfer Ω g F_bg stR.uField stR.qEst)
            (doublePrecisionThreshold
              (mimoMassMatrixFromTransfer
                (liftedMimoTransfer Ω g F_bg stR.uField stR.qEst) τ N_next)) =
          mimoSnapshots (neumannLaplacianNeg Ω) τ N_next g := by
      rw [hFlift]
      exact mimoLslSnapshots_eq_born Ω g τ N_next (hM₀_mimo N_next) (hcond N_next)
    have hq_succ : (dataCompletionStep Ω g τ F_bg φ lam_tikh stR).qEst = 0 := by
      have hbR : sisoDataMismatchVector Ω g τ (halvedHorizon (stR.horizon + 1) + 1) F_bg = 0 := by
        apply WithLp.ofLp_injective 2
        ext ⟨j, k⟩
        change sisoDataMismatchVector Ω g τ (halvedHorizon (stR.horizon + 1) + 1) F_bg (j, k) = 0
        simp [sisoDataMismatchVector_apply, F_bg]
      rw [dataCompletionStep]
      dsimp only
      rw [mimoLslTikhonovPotential_fun_def]
      ext z
      simp [sisoTikhonovPotential_def, sisoTikhonovCoeffs_def, hbR]
    refine ⟨hq_succ, fun j ↦ ?_⟩
    dsimp only [dataCompletionStep]
    rw [hsnap_mimo]
    rfl

end IterativeLoop

/-! ### 5. Concrete 2D PDE Non-Vacuity Witness on $\Omega = (0, 1)^2 \subset \mathbb{R}^2$ -/

section ConcreteWitness2D

/-- The open unit square $\Omega = (0, 1)^2 \subset \mathbb{R}^2$. -/
def unitSquareOpen2D : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}
  is_open' :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

private def leftHalfSquareSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}

private def rightHalfSquareSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1}

private lemma measurableSet_leftHalfSquareSet : MeasurableSet leftHalfSquareSet :=
  (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
    (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)

private lemma measurableSet_rightHalfSquareSet : MeasurableSet rightHalfSquareSet :=
  (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable).inter
    (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)

private lemma leftHalfSquareSet_subset_unitSquare :
    leftHalfSquareSet ⊆ (unitSquareOpen2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  exact ⟨⟨hx.1.1, lt_trans hx.1.2 (by norm_num)⟩, hx.2⟩

private lemma rightHalfSquareSet_subset_unitSquare :
    rightHalfSquareSet ⊆ (unitSquareOpen2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx
  exact ⟨⟨lt_trans (by norm_num) hx.1.1, hx.1.2⟩, hx.2⟩

private lemma disjoint_left_right_halfSquare : Disjoint leftHalfSquareSet rightHalfSquareSet := by
  rw [Set.disjoint_left]
  intro x hx0 hx1
  linarith [hx0.1.2, hx1.1.1]

private lemma volume_restrict_leftHalfSquareSet :
    volume.restrict (unitSquareOpen2D : Set (EuclideanSpace ℝ (Fin 2))) leftHalfSquareSet =
      ENNReal.ofReal (1 / 2) := by
  rw [Measure.restrict_apply measurableSet_leftHalfSquareSet,
    Set.inter_eq_left.mpr leftHalfSquareSet_subset_unitSquare]
  have heq : leftHalfSquareSet =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
        (Set.pi Set.univ (fun i : Fin 2 ↦
          Set.Ioo (if i = 0 then (0 : ℝ) else 0) (if i = 0 then (1 / 2 : ℝ) else 1))) := by
    ext x
    simp [leftHalfSquareSet, Fin.forall_fin_two]
  have hmeas : MeasurableSet
      (Set.pi Set.univ (fun i : Fin 2 ↦
        Set.Ioo (if i = 0 then (0 : ℝ) else 0) (if i = 0 then (1 / 2 : ℝ) else 1))) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hpre := (PiLp.volume_preserving_ofLp (ι := Fin 2)).measure_preimage hmeas.nullMeasurableSet
  rw [heq, hpre, Real.volume_pi_Ioo, Fin.prod_univ_two]
  simp only [↓reduceIte, one_ne_zero, sub_zero]
  rw [← ENNReal.ofReal_mul (by norm_num), mul_one]

private lemma volume_restrict_rightHalfSquareSet :
    volume.restrict (unitSquareOpen2D : Set (EuclideanSpace ℝ (Fin 2))) rightHalfSquareSet =
      ENNReal.ofReal (1 / 2) := by
  rw [Measure.restrict_apply measurableSet_rightHalfSquareSet,
    Set.inter_eq_left.mpr rightHalfSquareSet_subset_unitSquare]
  have heq : rightHalfSquareSet =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
        (Set.pi Set.univ (fun i : Fin 2 ↦
          Set.Ioo (if i = 0 then (1 / 2 : ℝ) else 0) (if i = 0 then (1 : ℝ) else 1))) := by
    ext x
    simp [rightHalfSquareSet, Fin.forall_fin_two]
  have hmeas : MeasurableSet
      (Set.pi Set.univ (fun i : Fin 2 ↦
        Set.Ioo (if i = 0 then (1 / 2 : ℝ) else 0) (if i = 0 then (1 : ℝ) else 1))) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hpre := (PiLp.volume_preserving_ofLp (ι := Fin 2)).measure_preimage hmeas.nullMeasurableSet
  rw [heq, hpre, Real.volume_pi_Ioo, Fin.prod_univ_two]
  simp only [one_ne_zero, ↓reduceIte, sub_zero]
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub, ENNReal.ofReal_one, mul_one]

private def witnessPotential2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max 0 (1 - ‖x - WithLp.toLp 2 ![1 / 2, 1 / 2]‖ ^ 2)

private lemma continuous_witnessPotential2D : Continuous witnessPotential2D :=
  continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).norm.pow 2))

private lemma hasCompactSupport_witnessPotential2D : HasCompactSupport witnessPotential2D := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (WithLp.toLp 2 ![1 / 2, 1 / 2]) 1) ?_
  intro x hx
  rw [Function.mem_support, witnessPotential2D] at hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra hgt
  push Not at hgt
  have hsq : (1 : ℝ) < ‖x - WithLp.toLp 2 ![1 / 2, 1 / 2]‖ ^ 2 := by nlinarith
  have hmax : max (0 : ℝ) (1 - ‖x - WithLp.toLp 2 ![1 / 2, 1 / 2]‖ ^ 2) = 0 :=
    max_eq_left (by linarith)
  exact hx hmax

/-- **Concrete 2D PDE non-vacuity witness** on $\Omega = (0, 1)^2 \subset \mathbb{R}^2$:
constructs two nonzero orthogonal localized sources $g_0, g_1 \in L^2(\Omega)$ (`K = 2`) and a
nontrivial continuous compactly supported nonnegative scattering potential $q \ge 0$
(`q(1/2, 1/2) = 1`), proving joint satisfiability of:
1. Self-adjointness and nonnegativity of $-\Delta_N$ and $-\Delta_N + q$ on $L^2((0, 1)^2)$;
2. The exact time-domain Lippmann–Schwinger equation
   `lippmann_schwinger_time_domain_of_hasCompactSupport`;
3. Strict positive definiteness (`PosDef`) of the background MIMO mass matrix $M^0$ at `N = 0`;
4. Execution of `sisoInitialStep` and `dataCompletionStep` with positive regularization threshold
   and positive-definite regularized MIMO mass matrix. -/
theorem unitSquare_twoSource_rom_dataCompletion_witness (τ : ℝ) :
    ∃ (g : Fin 2 → L2Omega unitSquareOpen2D)
      (q : EuclideanSpace ℝ (Fin 2) → ℝ),
      g 0 ≠ 0 ∧ g 1 ≠ 0 ∧ ⟪g 0, g 1⟫_ℝ = 0 ∧
      Continuous q ∧ HasCompactSupport q ∧ (∀ x, 0 ≤ q x) ∧
      q (WithLp.toLp 2 ![1 / 2, 1 / 2]) = 1 ∧
      IsSelfAdjoint (neumannLaplacianNeg unitSquareOpen2D) ∧
      (neumannLaplacianNeg unitSquareOpen2D).IsNonnegative ∧
      IsSelfAdjoint (neumannScatteringOp unitSquareOpen2D q) ∧
      (neumannScatteringOp unitSquareOpen2D q).IsNonnegative ∧
      (mimoMassMatrixFromTransfer
        (mimoTransfer (neumannLaplacianNeg unitSquareOpen2D) g) τ 0).PosDef ∧
      let F_true := sisoTransfer (neumannScatteringOp unitSquareOpen2D q) g
      let st₀ := sisoInitialStep unitSquareOpen2D g τ 1 F_true (fun _ : Fin 1 ↦ q) 1
      let st₁ := dataCompletionStep unitSquareOpen2D g τ F_true (fun _ : Fin 1 ↦ q) 1 st₀
      (regularizeMassMatrix
        (mimoMassMatrixFromTransfer
          (liftedMimoTransfer unitSquareOpen2D g F_true st₀.uField st₀.qEst) τ 0) 1).PosDef ∧
      st₁.horizon = 0 ∧ ∀ j : Fin 2, Continuous (st₁.uField j) := by
  let g₀ : L2Omega unitSquareOpen2D :=
    indicatorConstLp 2 measurableSet_leftHalfSquareSet
      (by rw [volume_restrict_leftHalfSquareSet]; exact ENNReal.ofReal_ne_top) (1 : ℝ)
  let g₁ : L2Omega unitSquareOpen2D :=
    indicatorConstLp 2 measurableSet_rightHalfSquareSet
      (by rw [volume_restrict_rightHalfSquareSet]; exact ENNReal.ofReal_ne_top) (1 : ℝ)
  let g : Fin 2 → L2Omega unitSquareOpen2D := ![g₀, g₁]
  have hg₀_norm : ‖g₀‖ = Real.sqrt (1 / 2) := by
    rw [norm_indicatorConstLp (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤),
      Measure.real, volume_restrict_leftHalfSquareSet, ENNReal.toReal_ofReal (by norm_num),
      Real.norm_of_nonneg zero_le_one, one_mul, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
  have hg₁_norm : ‖g₁‖ = Real.sqrt (1 / 2) := by
    rw [norm_indicatorConstLp (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤),
      Measure.real, volume_restrict_rightHalfSquareSet, ENNReal.toReal_ofReal (by norm_num),
      Real.norm_of_nonneg zero_le_one, one_mul, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
  have hg₀_ne : g 0 ≠ 0 := by
    intro h0
    have hn : ‖g₀‖ = 0 := by simpa [g] using congrArg norm h0
    rw [hg₀_norm] at hn
    exact (Real.sqrt_pos.2 (by norm_num)).ne' hn
  have hg₁_ne : g 1 ≠ 0 := by
    intro h0
    have hn : ‖g₁‖ = 0 := by simpa [g] using congrArg norm h0
    rw [hg₁_norm] at hn
    exact (Real.sqrt_pos.2 (by norm_num)).ne' hn
  have horth : ⟪g 0, g 1⟫_ℝ = 0 := by
    change ⟪g₀, g₁⟫_ℝ = 0
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := (2 : ENNReal))
        (hs := measurableSet_leftHalfSquareSet)
        (hμs := by rw [volume_restrict_leftHalfSquareSet]; exact ENNReal.ofReal_ne_top)
        (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := (2 : ENNReal))
        (hs := measurableSet_rightHalfSquareSet)
        (hμs := by rw [volume_restrict_rightHalfSquareSet]; exact ENNReal.ofReal_ne_top)
        (c := (1 : ℝ))] with x hx₀ hx₁
    change ⟪g₀ x, g₁ x⟫_ℝ = 0
    rw [hx₀, hx₁]
    by_cases hx : x ∈ leftHalfSquareSet
    · have hnot : x ∉ rightHalfSquareSet :=
        Set.disjoint_left.mp disjoint_left_right_halfSquare hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_notMem hnot]
    · simp [Set.indicator_of_notMem hx]
  have hM₀_pd :
      (mimoMassMatrixFromTransfer
        (mimoTransfer (neumannLaplacianNeg unitSquareOpen2D) g) τ 0).PosDef := by
    rw [← quasimatrixInner_mimoSnapshots_eq_mimoMassMatrixFromTransfer
      (isSelfAdjoint_neumannLaplacianNeg unitSquareOpen2D) τ 0 g]
    have hdiag :
        ReducedOrder.quasimatrixInner
          (mimoSnapshots (neumannLaplacianNeg unitSquareOpen2D) τ 0 g)
          (mimoSnapshots (neumannLaplacianNeg unitSquareOpen2D) τ 0 g) =
        Matrix.diagonal fun p : Lex (Fin 1 × Fin 2) ↦ (1 / 2 : ℝ) := by
      ext p q
      rcases p with ⟨k, i⟩
      rcases q with ⟨l, j⟩
      change ReducedOrder.quasimatrixInner
          (mimoSnapshots (neumannLaplacianNeg unitSquareOpen2D) τ 0 g)
          (mimoSnapshots (neumannLaplacianNeg unitSquareOpen2D) τ 0 g)
          (toLex (k, i)) (toLex (l, j)) =
        Matrix.diagonal (fun _ : Lex (Fin 1 × Fin 2) ↦ (1 / 2 : ℝ))
          (toLex (k, i)) (toLex (l, j))
      fin_cases k; fin_cases l
      rw [ReducedOrder.quasimatrixInner_apply, mimoSnapshots_apply, mimoSnapshots_apply]
      simp only [ofLex_toLex, Nat.cast_zero, zero_mul,
        waveSol_zero (isSelfAdjoint_neumannLaplacianNeg unitSquareOpen2D)]
      fin_cases i <;> fin_cases j
      · rw [Matrix.diagonal_apply_eq]
        change ⟪g₀, g₀⟫_ℝ = 1 / 2
        rw [real_inner_self_eq_norm_sq, hg₀_norm, Real.sq_sqrt (by norm_num)]
      · dsimp only
        rw [Matrix.diagonal_apply]
        split_ifs with h
        · exact absurd h (by decide)
        · exact horth
      · dsimp only
        rw [Matrix.diagonal_apply]
        split_ifs with h
        · exact absurd h (by decide)
        · rw [real_inner_comm]
          exact horth
      · rw [Matrix.diagonal_apply_eq]
        change ⟪g₁, g₁⟫_ℝ = 1 / 2
        rw [real_inner_self_eq_norm_sq, hg₁_norm, Real.sq_sqrt (by norm_num)]
    rw [hdiag]
    exact Matrix.posDef_diagonal_iff.mpr fun _ ↦ by norm_num
  have hq_nn : ∀ x, 0 ≤ witnessPotential2D x := fun x ↦ le_max_left _ _
  have hq_val : witnessPotential2D (WithLp.toLp 2 ![1 / 2, 1 / 2]) = 1 := by
    simp [witnessPotential2D]
  refine ⟨g, witnessPotential2D, hg₀_ne, hg₁_ne, horth,
    continuous_witnessPotential2D, hasCompactSupport_witnessPotential2D, hq_nn, hq_val,
    isSelfAdjoint_neumannLaplacianNeg unitSquareOpen2D,
    isNonnegative_neumannLaplacianNeg unitSquareOpen2D,
    isSelfAdjoint_neumannScatteringOp unitSquareOpen2D witnessPotential2D,
    isNonnegative_neumannScatteringOp_of_hasCompactSupport unitSquareOpen2D
      continuous_witnessPotential2D hasCompactSupport_witnessPotential2D hq_nn,
    hM₀_pd, ?_⟩
  dsimp only
  rw [dataCompletionStep]
  exact ⟨posDef_regularizeMassMatrix _ zero_lt_one, by simp [sisoInitialStep],
    fun j ↦ continuous_mimoLslField τ _ j⟩

end ConcreteWitness2D

end Papers.arxiv_2407_00822
