module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Schröder, Yair Censor, Philipp Süss,
   Karl-Heinz Küfer, "Immunity to Increasing Condition Numbers of Linear Superiorization versus
   Linear Programming", arXiv:2407.18709v3, https://arxiv.org/abs/2407.18709v3. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18709.Conditioning
public import Papers.arxiv_2407_18709.LinearSuperiorization

/-!
# Condition-Number Immunity of Linear Superiorization

This module synthesizes the conditioning analysis, problem setup, and linear superiorization
(LinSup) convergence theory of Jan Schröder, Yair Censor, Philipp Süss, and Karl-Heinz Küfer,
*"Immunity to Increasing Condition Numbers of Linear Superiorization versus Linear Programming"*
(`arXiv:2407.18709v3`), establishing condition-number-independent boundedness, finite-time sweep
termination, strong convergence, stopping guarantees, and per-iteration scalar operation counts
across ill-conditioned matrix families.

## Main declarations

1. **Row norm bounds and $r$-interiority**:
   * `row_norm_le_l2_opNorm`: Euclidean norm of every matrix row is bounded by the spectral
     operator norm `‖A‖`.
   * `boxLinearProgram_row_norm_le`: row-norm bound `‖P.row i‖ ≤ ‖P.A‖` for box linear programs.
   * `onesVec_rInterior_canonicalLinearProgram`: $r$-interiority of `onesVec n` whenever
     `r * ‖A‖ ≤ 1`.
   * `onesVec_rInterior_paperLinearProgram`: $r$-interiority of `onesVec n` for `paperMatrix U V κ`
     whenever `r * κ ≤ 10`.
2. **Row geometry of `paperMatrix`**:
   * `paperMatrix_one_row_inner`: exact inner product `(1 / 100)` on the diagonal and `0` off the
     diagonal for rows of `paperMatrix U V 1` when `m ≤ n`.
   * `linearIndependent_rows_paperMatrix`: linear independence of the `m` constraint rows of
     `paperMatrix U V κ` for all `2 ≤ m ≤ n` and `1 ≤ κ`.
   * `row_ne_zero_paperMatrix`: nonvanishing of every constraint row of `paperMatrix U V κ` for
     `2 ≤ m ≤ n` and `1 ≤ κ`.
3. **Condition-number-independent convergence and stopping**:
   * `canonicalSuperiorizationSeq_paperMatrix_convergent`: box invariance, uniform iterate bound
     `‖x k - onesVec n‖ ≤ S.η₀ * S.τReset / (1 - S.α)`, finite-time AMS sweep termination, strong
     convergence to a feasible point, and finite-time `ε`-stopping for general schedules satisfying
     `S.r * κ ≤ 10`.
   * `conditionImmunity_paperMatrix`: specialization to `paperSchedule` across all `1 ≤ κ ≤ 10 ^ 4`,
     uniting `matrixCondNumber A = κ`, LP optimality attainment, uniform `20000`-ball iterate
     boundedness, finite-time AMS sweep termination, strong convergence, and absolute/relative
     stopping criteria.
4. **Per-iteration operation count independence**:
   * `sweepScalarOps`, `sweepScalarOps_def`, `sweepScalarOps_eq`: exact per-iteration scalar
     arithmetic count `2 * n + m * (4 * n + 3) + 2 * n = (4 * m + 4) * n + 3 * m`, independent of
     `κ`.
5. **Concrete `Fin 2 × Fin 3` end-to-end synthesis witness**:
   * `conditionImmunity_fin_two_three_witness`: explicit $2 \times 3$ instance at `κ = 1000`
     uniting rank `2`, `matrixCondNumber A = 1000`, pointwise relative condition-number
     amplification outside $(\ker A)^\perp$ and boundedness on $(\ker A)^\perp$, row linear
     independence, LP optimality, uniform `20000`-ball iterate boundedness, finite-time sweep
     termination, strong convergence, and finite-time stopping.

## Source correspondence

* Section 2.2 (*Condition numbers*):
  * Pointwise relative condition number and $(\ker A)^\perp$ dichotomy in the end-to-end witness:
    `conditionImmunity_fin_two_three_witness`.
* Section 3.1 (*The problem formulation*):
  * Canonical problem $b = A\mathbb{1} + \mathbb{1}$, $u = -\ell = 100 \cdot \mathbb{1}$, and
    reverse-SVD matrix family $A_\kappa = U \Sigma_\kappa V$: `row_norm_le_l2_opNorm`,
    `boxLinearProgram_row_norm_le`, `onesVec_rInterior_canonicalLinearProgram`,
    `onesVec_rInterior_paperLinearProgram`.
* Section 3.2 (*The superiorization algorithm*):
  * Algorithm 1 (boundedness, finite-time AMS sweep termination, strong convergence, and stopping
    criteria independent of $\kappa$): `canonicalSuperiorizationSeq_paperMatrix_convergent`,
    `conditionImmunity_paperMatrix`.
* Section 4 (*Experimental Results of the Comparative Investigation*):
  * Semi-orthogonality of rows at $\kappa = 1$ and full row rank across $\kappa \ge 1$:
    `paperMatrix_one_row_inner`, `linearIndependent_rows_paperMatrix`, `row_ne_zero_paperMatrix`.
  * Per-iteration computational complexity independent of $\kappa$:
    `sweepScalarOps`, `sweepScalarOps_def`, `sweepScalarOps_eq`.
  * End-to-end $2 \times 3$ synthesis at $\kappa = 1000$: `conditionImmunity_fin_two_three_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2407_18709

open Filter
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Row Norm Bounds and r-Interiority -/

section RowNormAndInteriority

/-- The Euclidean norm of the `i`-th row of `A : Matrix (Fin m) (Fin n) ℝ` is bounded above by
the Euclidean spectral operator norm `‖A‖`. -/
theorem row_norm_le_l2_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ‖WithLp.toLp 2 (A i)‖ ≤ ‖A‖ := by
  set u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A i)
  rcases eq_or_ne u 0 with hu | hu
  · rw [hu, norm_zero]
    exact norm_nonneg A
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hcoord : (A.toEuclideanLin u) i = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change (A *ᵥ u.ofLp) i = ∑ j : Fin n, (u j) ^ 2
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change A i j * A i j = (A i j) ^ 2
      ring
    have hle1 : ‖u‖ ^ 2 ≤ ‖A.toEuclideanLin u‖ := by
      have h := PiLp.norm_apply_le (A.toEuclideanLin u) i
      rw [hcoord, Real.norm_of_nonneg (sq_nonneg ‖u‖)] at h
      exact h
    have hle2 : ‖A.toEuclideanLin u‖ ≤ ‖A‖ * ‖u‖ := by
      have h := ContinuousLinearMap.le_opNorm
        ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).trans
          LinearMap.toContinuousLinearMap A) u
      exact h
    have hmul : ‖u‖ * ‖u‖ ≤ ‖A‖ * ‖u‖ := by
      calc ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := (sq ‖u‖).symm
        _ ≤ ‖A.toEuclideanLin u‖ := hle1
        _ ≤ ‖A‖ * ‖u‖ := hle2
    exact le_of_mul_le_mul_right hmul hu_pos

/-- For any box-constrained linear program `P : BoxLinearProgram m n` and row index `i : Fin m`,
`‖P.row i‖ ≤ ‖P.A‖`. -/
theorem boxLinearProgram_row_norm_le {m n : ℕ} (P : BoxLinearProgram m n) (i : Fin m) :
    ‖P.row i‖ ≤ ‖P.A‖ := by
  rw [BoxLinearProgram.row_def]
  exact row_norm_le_l2_opNorm P.A i

/-- Whenever `0 ≤ r` and `r * ‖A‖ ≤ 1`, the all-ones vector `onesVec n` lies in
`(canonicalLinearProgram A c).boxSet` and satisfies the `r`-interiority inequality
`⟪(canonicalLinearProgram A c).row i, onesVec n⟫_ℝ + r * ‖(canonicalLinearProgram A c).row i‖ ≤
(canonicalLinearProgram A c).b i` for every `i : Fin m`. -/
theorem onesVec_rInterior_canonicalLinearProgram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) (hA : r * ‖A‖ ≤ 1) :
    onesVec n ∈ (canonicalLinearProgram A c).boxSet ∧
      ∀ i, ⟪(canonicalLinearProgram A c).row i, onesVec n⟫_ℝ +
        r * ‖(canonicalLinearProgram A c).row i‖ ≤ (canonicalLinearProgram A c).b i := by
  refine ⟨(BoxLinearProgram.mem_feasibleSet_iff.mp
    (onesVec_mem_canonicalLinearProgram_feasibleSet A c)).2, fun i ↦ ?_⟩
  have hrow_norm : ‖(canonicalLinearProgram A c).row i‖ ≤ ‖A‖ := by
    have h := boxLinearProgram_row_norm_le (canonicalLinearProgram A c) i
    rw [canonicalLinearProgram_def] at h
    exact h
  have hr_row : r * ‖(canonicalLinearProgram A c).row i‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hrow_norm hr).trans hA
  have hlhs : ⟪(canonicalLinearProgram A c).row i, onesVec n⟫_ℝ =
      (A.toEuclideanLin (onesVec n)) i := by
    rw [BoxLinearProgram.inner_row_eq, canonicalLinearProgram_def]
    rfl
  have hrhs : (canonicalLinearProgram A c).b i = (A.toEuclideanLin (onesVec n)) i + 1 := by
    rw [canonicalLinearProgram_def]
    dsimp only
    rw [PiLp.add_apply, onesVec_apply]
  rw [hlhs, hrhs]
  linarith

/-- For `2 ≤ m`, `2 ≤ n`, `1 ≤ κ`, semi-orthogonal factors `U` and `V`, and any `0 ≤ r` with
`r * κ ≤ 10`, `onesVec n` is `r`-interior for `canonicalLinearProgram (paperMatrix U V κ) c`. -/
theorem onesVec_rInterior_paperLinearProgram {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {κ : ℝ} (hκ : 1 ≤ κ)
    {U : Matrix (Fin m) (Fin (min m n)) ℝ} {V : Matrix (Fin (min m n)) (Fin n) ℝ}
    (hU : U.IsOrthonormalCols) (hV : Vᵀ.IsOrthonormalCols)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) (hrκ : r * κ ≤ 10) :
    onesVec n ∈ (canonicalLinearProgram (paperMatrix U V κ) c).boxSet ∧
      ∀ i, ⟪(canonicalLinearProgram (paperMatrix U V κ) c).row i, onesVec n⟫_ℝ +
        r * ‖(canonicalLinearProgram (paperMatrix U V κ) c).row i‖ ≤
          (canonicalLinearProgram (paperMatrix U V κ) c).b i := by
  obtain ⟨_, hnorm, _, _⟩ := paperMatrix_spec hm hn hκ hU hV
  have hA : r * ‖paperMatrix U V κ‖ ≤ 1 := by
    rw [hnorm]
    linarith
  exact onesVec_rInterior_canonicalLinearProgram (paperMatrix U V κ) c hr hA

end RowNormAndInteriority

/-! ### 2. Row Geometry of `paperMatrix` -/

section RowGeometry

/-- At `κ = 1` with `m ≤ n`, `U.IsOrthonormalCols`, and `Vᵀ.IsOrthonormalCols`, the rows of
`paperMatrix U V 1` are pairwise orthogonal with squared Euclidean norm `1 / 100`. -/
theorem paperMatrix_one_row_inner {m n : ℕ} (hmn : m ≤ n)
    {U : Matrix (Fin m) (Fin (min m n)) ℝ} {V : Matrix (Fin (min m n)) (Fin n) ℝ}
    (hU : U.IsOrthonormalCols) (hV : Vᵀ.IsOrthonormalCols)
    (c : EuclideanSpace ℝ (Fin n)) (i j : Fin m) :
    ⟪(canonicalLinearProgram (paperMatrix U V 1) c).row i,
      (canonicalLinearProgram (paperMatrix U V 1) c).row j⟫_ℝ =
      if i = j then 1 / 100 else 0 := by
  obtain ⟨hAAt, _⟩ := paperMatrix_one_mul_transpose hmn hU hV
  have hij := congrFun (congrFun hAAt i) j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij
  rw [BoxLinearProgram.inner_row_eq, Matrix.mulVec, dotProduct]
  have hsum : (∑ k : Fin n,
      (canonicalLinearProgram (paperMatrix U V 1) c).A i k *
        ((canonicalLinearProgram (paperMatrix U V 1) c).row j).ofLp k) =
      ∑ k : Fin n, paperMatrix U V 1 i k * (paperMatrix U V 1)ᵀ k j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (canonicalLinearProgram (paperMatrix U V 1) c).A i k *
        (canonicalLinearProgram (paperMatrix U V 1) c).row j k =
      paperMatrix U V 1 i k * paperMatrix U V 1 j k
    rw [BoxLinearProgram.row_apply, canonicalLinearProgram_def]
  rw [hsum, hij]
  split_ifs <;> ring

/-- For `2 ≤ m`, `m ≤ n`, `1 ≤ κ`, `U.IsOrthonormalCols`, and `Vᵀ.IsOrthonormalCols`, the `m`
constraint rows of `canonicalLinearProgram (paperMatrix U V κ) c` are linearly independent over
`ℝ`. -/
theorem linearIndependent_rows_paperMatrix {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {κ : ℝ} (hκ : 1 ≤ κ)
    {U : Matrix (Fin m) (Fin (min m n)) ℝ} {V : Matrix (Fin (min m n)) (Fin n) ℝ}
    (hU : U.IsOrthonormalCols) (hV : Vᵀ.IsOrthonormalCols)
    (c : EuclideanSpace ℝ (Fin n)) :
    LinearIndependent ℝ (fun i : Fin m ↦ (canonicalLinearProgram (paperMatrix U V κ) c).row i) := by
  have hq1 : 1 ≤ min m n := by omega
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  let A := paperMatrix U V κ
  have hAtf : Aᵀ *ᵥ f = 0 := by
    ext j
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hf
    rw [PiLp.zero_apply] at hj
    have hsum : (∑ a : Fin m, f a • (canonicalLinearProgram A c).row a) j = (Aᵀ *ᵥ f) j := by
      rw [WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      change f a * (canonicalLinearProgram A c).row a j = Aᵀ j a * f a
      rw [BoxLinearProgram.row_apply, canonicalLinearProgram_def, Matrix.transpose_apply]
      ring
    exact hsum.symm.trans hj
  let σ := paperSingularValues (min m n) κ
  have hA_eq : A = U * Matrix.diagonal σ * V := by
    dsimp only [A, σ]
    rw [paperMatrix_def, reverseSVDMatrix_def]
  have hVVt : V * Vᵀ = 1 := by
    have h := Matrix.isOrthonormalCols_iff.mp hV
    rwa [Matrix.transpose_transpose] at h
  have hdiag_mul : (Matrix.diagonal σ * Uᵀ) *ᵥ f = 0 := by
    have h1 : V *ᵥ (Aᵀ *ᵥ f) = 0 := by rw [hAtf, Matrix.mulVec_zero]
    rw [hA_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose] at h1
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc V Vᵀ _, hVVt, Matrix.one_mul] at h1
    exact h1
  have hUtf : Uᵀ *ᵥ f = 0 := by
    ext k
    have hk := congrFun hdiag_mul k
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.zero_apply] at hk
    have hσ_pos : 0 < σ k := by
      dsimp only [σ]
      rw [paperSingularValues_def]
      exact invHarmonicSingularValue_pos hq1 hκ (by norm_num) k
    exact mul_eq_zero.mp hk |>.resolve_left hσ_pos.ne'
  have hq : min m n = m := min_eq_left hmn
  let U₀ : Matrix (Fin m) (Fin m) ℝ := U.submatrix id (Fin.cast hq.symm)
  have hU₀tU₀ : U₀ᵀ * U₀ = 1 := by
    ext a b
    have hab := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hU) (Fin.cast hq.symm a))
      (Fin.cast hq.symm b)
    simpa only [U₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, (Fin.cast_injective hq.symm).eq_iff] using hab
  have hU₀U₀t : U₀ * U₀ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp
      ((Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mpr hU₀tU₀)
  have hUUt : U * Uᵀ = 1 := by
    ext a b
    have hab := congrFun (congrFun hU₀U₀t a) b
    simp only [U₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at hab ⊢
    exact (Fintype.sum_equiv (finCongr hq) _ _ fun _ ↦ rfl).trans hab
  have hf0 : f = 0 := by
    calc f = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ f := (Matrix.one_mulVec f).symm
      _ = (U * Uᵀ) *ᵥ f := by rw [hUUt]
      _ = U *ᵥ (Uᵀ *ᵥ f) := (Matrix.mulVec_mulVec f U Uᵀ).symm
      _ = 0 := by rw [hUtf, Matrix.mulVec_zero]
  exact congrFun hf0 i

/-- Every constraint row `(canonicalLinearProgram (paperMatrix U V κ) c).row i` is nonzero when
`2 ≤ m`, `m ≤ n`, `1 ≤ κ`, `U.IsOrthonormalCols`, and `Vᵀ.IsOrthonormalCols`. -/
theorem row_ne_zero_paperMatrix {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {κ : ℝ} (hκ : 1 ≤ κ)
    {U : Matrix (Fin m) (Fin (min m n)) ℝ} {V : Matrix (Fin (min m n)) (Fin n) ℝ}
    (hU : U.IsOrthonormalCols) (hV : Vᵀ.IsOrthonormalCols)
    (c : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (canonicalLinearProgram (paperMatrix U V κ) c).row i ≠ 0 :=
  (linearIndependent_rows_paperMatrix hm hmn hκ hU hV c).ne_zero i

end RowGeometry

/-! ### 3. Condition-Number-Independent Convergence and Stopping -/

section ConditionImmunity

/-- Condition-number-independent convergence and stopping theorem for general schedules `S` on
`canonicalLinearProgram (paperMatrix U V κ) c`: whenever `0 < S.r` and `S.r * κ ≤ 10`, all
iterates remain in `P.boxSet` within distance `S.η₀ * S.τReset / (1 - S.α)` of `onesVec n`,
AMS sweeps terminate in finite time, the sequence converges strongly to a feasible point, and the
absolute `ε`-stopping criterion is satisfied in finite time for every `ε > 0`. -/
theorem canonicalSuperiorizationSeq_paperMatrix_convergent {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {κ : ℝ} (hκ : 1 ≤ κ)
    {U : Matrix (Fin m) (Fin (min m n)) ℝ} {V : Matrix (Fin (min m n)) (Fin n) ℝ}
    (hU : U.IsOrthonormalCols) (hV : Vᵀ.IsOrthonormalCols)
    (c : EuclideanSpace ℝ (Fin n)) (S : SuperiorizationSchedule)
    (hr : 0 < S.r) (hrκ : S.r * κ ≤ 10)
    (hη₀ : 0 ≤ S.η₀) (hα : 0 ≤ S.α) (hα1 : S.α < 1) (hτ : 0 < S.τReset) :
    let P := canonicalLinearProgram (paperMatrix U V κ) c
    let x := canonicalSuperiorizationSeq (paperMatrix U V κ) c S
    (∀ k, x k ∈ P.boxSet) ∧
      (∀ k, ‖x k - onesVec n‖ ≤ S.η₀ * S.τReset / (1 - S.α)) ∧
      (∃ K₀ : ℕ, ∀ k ≥ K₀,
        amsSweep P S.r (x k + stepSize S k • negGradDir c) =
          x k + stepSize S k • negGradDir c) ∧
      (∃ xStar ∈ P.feasibleSet, Tendsto x atTop (𝓝 xStar)) ∧
      (∀ ε > 0, ∃ K ≥ 1, ∀ k ≥ K,
        (∀ i, ⟪P.row i, x k⟫_ℝ - P.b i < ε) ∧ ‖x k - x (k - 1)‖ < ε) := by
  dsimp only
  let A := paperMatrix U V κ
  let P := canonicalLinearProgram A c
  let x := canonicalSuperiorizationSeq A c S
  have hPc : P.c = c := by
    dsimp only [P]
    rw [canonicalLinearProgram_def]
  have hPA : P.A = A := by
    dsimp only [P]
    rw [canonicalLinearProgram_def]
  obtain ⟨_, hnormA, _, _⟩ := paperMatrix_spec hm hn hκ hU hV
  have hrow : ∀ i, S.r * ‖P.row i‖ ≤ 1 := by
    intro i
    have h1 : ‖P.row i‖ ≤ ‖A‖ := hPA ▸ boxLinearProgram_row_norm_le P i
    have h2 : S.r * ‖P.row i‖ ≤ S.r * ‖A‖ := mul_le_mul_of_nonneg_left h1 hr.le
    rw [hnormA] at h2
    linarith
  have hfeas : ∃ y ∈ P.boxSet, ∀ i, ⟪P.row i, y⟫_ℝ + S.r * ‖P.row i‖ ≤ P.b i :=
    ⟨onesVec n, onesVec_rInterior_paperLinearProgram hm hn hκ hU hV c hr.le hrκ⟩
  refine ⟨fun k ↦ canonicalSuperiorizationSeq_mem_boxSet A c S k, fun k ↦ ?_, ?_, ?_, ?_⟩
  · exact (norm_canonicalSuperiorizationSeq_sub_le A c S hr.le hη₀ hα hα1 hτ hrow k).trans
      (tsum_stepSize_le hη₀ hα hα1 hτ)
  · obtain ⟨K₀, hK₀⟩ := eventually_amsSweep_eq_self P S (onesVec n) hr hη₀ hα hα1 hτ hfeas
    refine ⟨K₀, fun k hk ↦ ?_⟩
    have hk' := hK₀ k hk
    rwa [hPc, ← canonicalSuperiorizationSeq_def A c S] at hk'
  · obtain ⟨xStar, hxStar_feas, hxStar_lim⟩ :=
      exists_tendsto_linearSuperiorizationSeq P S (onesVec n) hr hη₀ hα hα1 hτ hfeas
    rw [← canonicalSuperiorizationSeq_def A c S] at hxStar_lim
    exact ⟨xStar, hxStar_feas, hxStar_lim⟩
  · have hstop :=
      eventually_linearSuperiorizationSeq_step_stopping P S (onesVec n)
        hr.le hη₀ hα hα1 hτ hfeas
    rwa [← canonicalSuperiorizationSeq_def A c S] at hstop

/-- Condition-number immunity synthesis for `paperSchedule`: across all condition numbers
`1 ≤ κ ≤ 10 ^ 4`, all dimensions `2 ≤ m` and `2 ≤ n`, arbitrary semi-orthogonal factors `U` and
`V`, and arbitrary objective `c`, `paperMatrix U V κ` has exact spectral condition number `κ` and
attains an optimal LP solution, while `canonicalSuperiorizationSeq (paperMatrix U V κ) c
paperSchedule` stays in `P.boxSet` within the `κ`-independent ball of radius `20000` around
`onesVec n`, terminates AMS half-space sweeps in finite time, converges strongly to a feasible
point `xStar ∈ P.feasibleSet`, and satisfies both the absolute `ε`-stopping criterion for all
`ε > 0` and (when `xStar ≠ 0`) the relative stopping criterion for `paperSchedule.ε`. -/
theorem conditionImmunity_paperMatrix {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {κ : ℝ} (hκ : 1 ≤ κ) (hκ_le : κ ≤ 10 ^ 4)
    {U : Matrix (Fin m) (Fin (min m n)) ℝ} {V : Matrix (Fin (min m n)) (Fin n) ℝ}
    (hU : U.IsOrthonormalCols) (hV : Vᵀ.IsOrthonormalCols)
    (c : EuclideanSpace ℝ (Fin n)) :
    let A := paperMatrix U V κ
    let P := canonicalLinearProgram A c
    let x := canonicalSuperiorizationSeq A c paperSchedule
    matrixCondNumber A = κ ∧
      (∃ xOpt, P.IsOptimal xOpt) ∧
      (∀ k, x k ∈ P.boxSet) ∧
      (∀ k, ‖x k - onesVec n‖ ≤ 20000) ∧
      (∃ K₀ : ℕ, ∀ k ≥ K₀,
        amsSweep P paperSchedule.r (x k + stepSize paperSchedule k • negGradDir c) =
          x k + stepSize paperSchedule k • negGradDir c) ∧
      (∃ xStar ∈ P.feasibleSet,
        Tendsto x atTop (𝓝 xStar) ∧
        (∀ ε > 0, ∃ K ≥ 1, ∀ k ≥ K,
          (∀ i, ⟪P.row i, x k⟫_ℝ - P.b i < ε) ∧ ‖x k - x (k - 1)‖ < ε) ∧
        (xStar ≠ 0 → ∃ K ≥ 1, ∀ k ≥ K,
          (∀ i, ⟪P.row i, x k⟫_ℝ - P.b i < paperSchedule.ε) ∧
          ‖x k - x (k - 1)‖ / ‖x (k - 1)‖ < paperSchedule.ε)) := by
  dsimp only
  let A := paperMatrix U V κ
  let P := canonicalLinearProgram A c
  let x := canonicalSuperiorizationSeq A c paperSchedule
  obtain ⟨hε, hα, hη₀, hr, hτ⟩ := paperSchedule_params
  have hε_pos : 0 < paperSchedule.ε := by linarith
  have hr_pos : 0 < paperSchedule.r := by linarith
  have hrκ : paperSchedule.r * κ ≤ 10 := by
    rw [hr]
    linarith
  have hη₀_nonneg : 0 ≤ paperSchedule.η₀ := by linarith
  have hα_nonneg : 0 ≤ paperSchedule.α := by linarith
  have hα_lt : paperSchedule.α < 1 := by linarith
  have hτ_pos : 0 < paperSchedule.τReset := by omega
  have hcond : matrixCondNumber A = κ := by
    rw [matrixCondNumber_def]
    exact (paperMatrix_spec hm hn hκ hU hV).2.2.2
  have hopt : ∃ xOpt, P.IsOptimal xOpt := exists_isOptimal_canonicalLinearProgram A c
  obtain ⟨hbox, hbound, hsweep, ⟨xStar, hxStar_feas, hxStar_lim⟩, hstop⟩ :=
    canonicalSuperiorizationSeq_paperMatrix_convergent hm hn hκ hU hV c paperSchedule
      hr_pos hrκ hη₀_nonneg hα_nonneg hα_lt hτ_pos
  have hbound_20000 : ∀ k, ‖x k - onesVec n‖ ≤ 20000 := by
    intro k
    have hk := hbound k
    rw [hη₀, hα, hτ] at hk
    norm_num at hk
    exact hk
  have hrel : xStar ≠ 0 → ∃ K ≥ 1, ∀ k ≥ K,
      (∀ i, ⟪P.row i, x k⟫_ℝ - P.b i < paperSchedule.ε) ∧
      ‖x k - x (k - 1)‖ / ‖x (k - 1)‖ < paperSchedule.ε := by
    intro hxStar_ne
    have hfeas : ∃ y ∈ P.boxSet,
        ∀ i, ⟪P.row i, y⟫_ℝ + paperSchedule.r * ‖P.row i‖ ≤ P.b i :=
      ⟨onesVec n, onesVec_rInterior_paperLinearProgram hm hn hκ hU hV c hr_pos.le hrκ⟩
    have hxStar_lim' :
        Tendsto (linearSuperiorizationSeq P paperSchedule (onesVec n)) atTop (𝓝 xStar) := by
      rwa [← canonicalSuperiorizationSeq_def A c paperSchedule]
    have hres := eventually_linearSuperiorizationSeq_rel_stopping P paperSchedule (onesVec n)
      hε_pos hr_pos.le hη₀_nonneg hα_nonneg hα_lt hτ_pos hfeas hxStar_lim' hxStar_ne
    rwa [← canonicalSuperiorizationSeq_def A c paperSchedule] at hres
  exact ⟨hcond, hopt, hbox, hbound_20000, hsweep,
    ⟨xStar, hxStar_feas, hxStar_lim, hstop, hrel⟩⟩

end ConditionImmunity

/-! ### 4. Per-Iteration Operation Count Independence -/

section OperationCount

/-- Per-iteration scalar arithmetic operation count of linear superiorization on an `m × n`
problem: `2 * n` operations for the negative-gradient step, `m * (4 * n + 3)` operations for the
cyclic AMS sweep across `m` rows (with precomputed row norms), and `2 * n` coordinate clamping
operations, independent of the condition number `κ`. -/
def sweepScalarOps (m n : ℕ) : ℕ :=
  2 * n + m * (4 * n + 3) + 2 * n

/-- Definitional expansion of `sweepScalarOps`. -/
theorem sweepScalarOps_def (m n : ℕ) :
    sweepScalarOps m n = 2 * n + m * (4 * n + 3) + 2 * n :=
  rfl

/-- Simplified bilinear form `sweepScalarOps m n = (4 * m + 4) * n + 3 * m`. -/
theorem sweepScalarOps_eq (m n : ℕ) :
    sweepScalarOps m n = (4 * m + 4) * n + 3 * m := by
  rw [sweepScalarOps_def]
  ring

end OperationCount

/-! ### 5. Concrete Fin 2 × Fin 3 End-to-End Synthesis Witness -/

section SynthesisWitness

/-- End-to-end concrete $2 \times 3$ synthesis witness at `κ = 1000` with cost `c = !₂[1, -2, 3]`,
uniting full row rank `2`, spectral condition number `matrixCondNumber A = 1000`, pointwise
relative condition-number amplification outside `(LinearMap.ker A.toEuclideanLin)ᗮ` versus sharp
boundedness on `(LinearMap.ker A.toEuclideanLin)ᗮ`, linear independence of constraint rows, LP
optimality attainment, uniform `20000`-ball iterate boundedness, finite-time AMS sweep termination,
strong convergence to `P.feasibleSet`, and finite-time `ε`-stopping. -/
theorem conditionImmunity_fin_two_three_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ := canonicalPaperMatrix 2 3 1000
    let c : EuclideanSpace ℝ (Fin 3) := !₂[1, -2, 3]
    let P : BoxLinearProgram 2 3 := canonicalLinearProgram A c
    let x : ℕ → EuclideanSpace ℝ (Fin 3) := canonicalSuperiorizationSeq A c paperSchedule
    A.rank = 2 ∧
      matrixCondNumber A = 1000 ∧
      (∃ v : EuclideanSpace ℝ (Fin 3),
        v ∉ (LinearMap.ker A.toEuclideanLin)ᗮ ∧
        A.toEuclideanLin v ≠ 0 ∧
        ENNReal.ofReal (matrixCondNumber A) < matrixRelCondNumber A v) ∧
      (∀ v ∈ (LinearMap.ker A.toEuclideanLin)ᗮ,
        A.toEuclideanLin v ≠ 0 →
        matrixRelCondNumber A v ≤ ENNReal.ofReal (matrixCondNumber A)) ∧
      LinearIndependent ℝ P.row ∧
      (∃ xOpt, P.IsOptimal xOpt) ∧
      (∀ k, x k ∈ P.boxSet) ∧
      (∀ k, ‖x k - onesVec 3‖ ≤ 20000) ∧
      (∃ K₀ : ℕ, ∀ k ≥ K₀,
        amsSweep P paperSchedule.r (x k + stepSize paperSchedule k • negGradDir c) =
          x k + stepSize paperSchedule k • negGradDir c) ∧
      (∃ xStar ∈ P.feasibleSet,
        Tendsto x atTop (𝓝 xStar) ∧
        (∀ ε > 0, ∃ K ≥ 1, ∀ k ≥ K,
          (∀ i, ⟪P.row i, x k⟫_ℝ - P.b i < ε) ∧ ‖x k - x (k - 1)‖ < ε) ∧
        (xStar ≠ 0 → ∃ K ≥ 1, ∀ k ≥ K,
          (∀ i, ⟪P.row i, x k⟫_ℝ - P.b i < paperSchedule.ε) ∧
          ‖x k - x (k - 1)‖ / ‖x (k - 1)‖ < paperSchedule.ε)) := by
  dsimp only
  let U := canonicalLeftFactor 2 (min 2 3)
  let V := canonicalRightFactor (min 2 3) 3
  have hU : U.IsOrthonormalCols := isOrthonormalCols_canonicalLeftFactor (min_le_left 2 3)
  have hV : Vᵀ.IsOrthonormalCols :=
    isOrthonormalCols_transpose_canonicalRightFactor (min_le_right 2 3)
  rw [canonicalPaperMatrix_def]
  let A := paperMatrix U V 1000
  let c : EuclideanSpace ℝ (Fin 3) := !₂[1, -2, 3]
  let P : BoxLinearProgram 2 3 := canonicalLinearProgram A c
  obtain ⟨hrank, _, _, _⟩ :=
    paperMatrix_spec (m := 2) (n := 3) (by decide) (by decide) (κ := 1000) (by norm_num) hU hV
  have hrank2 : A.rank = 2 := hrank.trans (by decide)
  obtain ⟨hcond, hopt, hbox, hball, hsweep, hconv⟩ :=
    conditionImmunity_paperMatrix (m := 2) (n := 3) (by decide) (by decide)
      (κ := 1000) (by norm_num) (by norm_num) hU hV c
  have hA_ne : A ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at hrank2
    exact absurd hrank2 (by decide)
  have hamp : ∃ v : EuclideanSpace ℝ (Fin 3),
      v ∉ (LinearMap.ker A.toEuclideanLin)ᗮ ∧
      A.toEuclideanLin v ≠ 0 ∧
      ENNReal.ofReal (matrixCondNumber A) < matrixRelCondNumber A v := by
    obtain ⟨v, hv_ne, hv_gt⟩ := exists_matrixRelCondNumber_gt_of_lt (by decide) (by decide) A hA_ne
    refine ⟨v, ?_, hv_ne, hv_gt⟩
    intro hv_orth
    exact not_le_of_gt hv_gt (matrixRelCondNumber_le_of_mem_orthogonal_ker A hv_orth hv_ne)
  have horth : ∀ v ∈ (LinearMap.ker A.toEuclideanLin)ᗮ,
      A.toEuclideanLin v ≠ 0 →
      matrixRelCondNumber A v ≤ ENNReal.ofReal (matrixCondNumber A) :=
    fun v hv hne ↦ matrixRelCondNumber_le_of_mem_orthogonal_ker A hv hne
  have hrows : LinearIndependent ℝ P.row :=
    linearIndependent_rows_paperMatrix (by decide) (by decide) (by norm_num) hU hV c
  exact ⟨hrank2, hcond, hamp, horth, hrows, hopt, hbox, hball, hsweep, hconv⟩

end SynthesisWitness

end Papers.arxiv_2407_18709

end
