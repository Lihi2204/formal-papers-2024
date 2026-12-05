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

public import PaperLib.NumericalAnalysis.PseudoinverseConditioning

/-!
# Pointwise Relative Condition Numbers and Sharp Pseudoinverse Conditioning Bounds

This module formalizes Section 2.2 ("Condition numbers") of Jan Schröder, Yair Censor,
Philipp Süss, and Karl-Heinz Küfer, *"Immunity to Increasing Condition Numbers of Linear
Superiorization versus Linear Programming"* (`arXiv:2407.18709v3`), together with the sharp
orthogonal-kernel and full-column-rank conditioning bounds and kernel-amplification
counterexamples for rectangular matrices.

## Main declarations

- `Papers.arxiv_2407_18709.relCondNumber`, `Papers.arxiv_2407_18709.relCondNumber_def`,
  `Papers.arxiv_2407_18709.relCondNumber_zero_eq_top`,
  `Papers.arxiv_2407_18709.relCondNumber_of_hasFDerivAt`: pointwise relative condition number
  of a map between seminormed spaces, its `⊤` value at zeros, and its Fr\'echet-derivative
  evaluation.
- `Papers.arxiv_2407_18709.matrixRelCondNumber`,
  `Papers.arxiv_2407_18709.matrixRelCondNumber_def`,
  `Papers.arxiv_2407_18709.matrixRelCondNumber_zero_eq_top`,
  `Papers.arxiv_2407_18709.matrixRelCondNumber_eq_of_ne_zero`: pointwise relative condition
  number of real matrix-vector multiplication $x \mapsto A x$ under the Euclidean norm.
- `Papers.arxiv_2407_18709.matrixCondNumber`,
  `Papers.arxiv_2407_18709.matrixCondNumber_def`,
  `Papers.arxiv_2407_18709.matrixCondNumber_nonneg`,
  `Papers.arxiv_2407_18709.matrixCondNumber_eq_l2CondNumber_of_isUnit`,
  `Papers.arxiv_2407_18709.matrixCondNumber_eq_singularValues_of_rank_eq`: rectangular Euclidean
  spectral condition number $\kappa_2^+(A) = \|A\|_2 \|A^+\|_2$ via the Moore--Penrose
  pseudoinverse, coinciding with $\kappa_2(A)$ for nonsingular square matrices and with
  $\sigma_{\max}(A) / \sigma_{\min}(A)$ for nonzero matrices.
- `Papers.arxiv_2407_18709.realMatrixRelCondNumber_le_of_mem_orthogonal_ker`,
  `Papers.arxiv_2407_18709.matrixRelCondNumber_le_of_mem_orthogonal_ker`,
  `Papers.arxiv_2407_18709.matrixRelCondNumber_le_of_injective`,
  `Papers.arxiv_2407_18709.matrixRelCondNumber_le_of_isUnit`,
  `Papers.arxiv_2407_18709.matrixRelCondNumber_ker_orthogonal_ratio_bound`: sharp conditioning
  upper bounds on $(\ker A)^\perp$, global bounds for injective and nonsingular matrices, and the
  general orthogonal-projection amplification bound.
- `Papers.arxiv_2407_18709.exists_matrixRelCondNumber_gt_of_ker_ne_bot`,
  `Papers.arxiv_2407_18709.exists_matrixRelCondNumber_gt_of_lt`,
  `Papers.arxiv_2407_18709.counterexample_eq3_fin_one_two`,
  `Papers.arxiv_2407_18709.counterexample_eq3_fin_two_three`: unbounded kernel amplification
  whenever $A \ne 0$ and $\ker A \ne \{0\}$ (in particular for $0 < m < n$), plus concrete
  $1 \times 2$ and full-row-rank $2 \times 3$ counterexamples.

## Source correspondence

- Source `.tex` file, Section 2.2 (*Condition numbers*):
  - Equation (1): `relCondNumber`, `relCondNumber_def`, `relCondNumber_zero_eq_top`,
    `relCondNumber_of_hasFDerivAt`.
  - Equations (2)--(3) (definition and Fr\'echet-derivative evaluation): `matrixRelCondNumber`,
    `matrixRelCondNumber_def`, `matrixRelCondNumber_zero_eq_top`,
    `matrixRelCondNumber_eq_of_ne_zero`.
  - Equation (4) (matrix pseudoinverse condition number): `matrixCondNumber`,
    `matrixCondNumber_def`, `matrixCondNumber_nonneg`,
    `matrixCondNumber_eq_l2CondNumber_of_isUnit`,
    `matrixCondNumber_eq_singularValues_of_rank_eq`.
  - Sharp repaired bounds for Equation (3): `realMatrixRelCondNumber_le_of_mem_orthogonal_ker`,
    `matrixRelCondNumber_le_of_mem_orthogonal_ker`, `matrixRelCondNumber_le_of_injective`,
    `matrixRelCondNumber_le_of_isUnit`, `matrixRelCondNumber_ker_orthogonal_ratio_bound`.
  - Counterexamples to unqualified rectangular Equation (3):
    `exists_matrixRelCondNumber_gt_of_ker_ne_bot`, `exists_matrixRelCondNumber_gt_of_lt`,
    `counterexample_eq3_fin_one_two`, `counterexample_eq3_fin_two_three`.

## Formalization notes

- **Statement discrepancy in Section 2.2, Equation (3) (`arXiv:2407.18709v3`)**:
  In Section 2.2 (*Condition numbers*), Equation (3) states
  $\kappa_{\mathrm{rel}} = \|A\| \frac{\|x\|}{\|Ax\|} \le \|A\|\|A^{-1}\|$ for a general matrix
  $A \in \mathbb{R}^{m \times n}$, where $A^{-1}$ denotes the Moore--Penrose pseudoinverse $A^+$
  when $A$ is non-square (Equation (4)). Whenever $A \ne 0$ and $\ker A \ne \{0\}$ (in
  particular whenever $0 < m < n$), adding a nonzero kernel component $v \in \ker A \setminus \{0\}$
  keeps $A(x + t v) = A x$ fixed while making $\|x + t v\|_2$ arbitrarily large, so
  $\kappa_{\mathrm{rel}}(A, x)$ is unbounded above and exceeds $\kappa_2^+(A)$
  (`exists_matrixRelCondNumber_gt_of_ker_ne_bot`, `exists_matrixRelCondNumber_gt_of_lt`).
  Concretely, $A = \begin{pmatrix} 1 & 0 \end{pmatrix} \in \mathbb{R}^{1 \times 2}$
  (`counterexample_eq3_fin_one_two`) and
  $A = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix} \in \mathbb{R}^{2 \times 3}$
  (`counterexample_eq3_fin_two_three`) both satisfy $\kappa_2^+(A) = 1$, while at
  $x = (1, 2)^\top$ and $x = (1, 0, 2)^\top$ respectively they have
  $\kappa_{\mathrm{rel}}(A, x) = \sqrt{5} > 1$. The bound $\kappa_{\mathrm{rel}}(A, x) \le
  \kappa_2^+(A)$ holds when $x \in (\ker A)^\perp$ (`matrixRelCondNumber_le_of_mem_orthogonal_ker`,
  `realMatrixRelCondNumber_le_of_mem_orthogonal_ker`), for all $x \ne 0$ when $A$ is injective
  (`matrixRelCondNumber_le_of_injective`) or nonsingular square
  (`matrixRelCondNumber_le_of_isUnit`), and in general with the orthogonal-projection factor
  $\|x\|_2 / \|x - P_{\ker A} x\|_2$ (`matrixRelCondNumber_ker_orthogonal_ratio_bound`).
-/

@[expose] public section

namespace Papers.arxiv_2407_18709

open Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator InnerProductSpace

/-! ### Pointwise relative condition number -/

section PointwiseRelCond

/-- Pointwise relative condition number of a map `f : E → F` at `x : E`, defined as `⊤` when
`f x = 0` and otherwise as the upper limit along `𝓝[≠] x` of
`ENNReal.ofReal ((‖f y - f x‖ / ‖y - x‖) * (‖x‖ / ‖f x‖))`. -/
noncomputable abbrev relCondNumber {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) (x : E) : ℝ≥0∞ :=
  NumericalAnalysis.relCondNumber f x

/-- Definitional expansion of `relCondNumber`. -/
theorem relCondNumber_def {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (f : E → F) (x : E) :
    relCondNumber f x = by
      classical
      exact if f x = 0 then ⊤
        else Filter.limsup
          (fun y ↦ ENNReal.ofReal ((‖f y - f x‖ / ‖y - x‖) * (‖x‖ / ‖f x‖))) (𝓝[≠] x) :=
  NumericalAnalysis.relCondNumber_def f x

/-- When `f x = 0`, the pointwise relative condition number `relCondNumber f x` is `⊤`. -/
theorem relCondNumber_zero_eq_top {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {f : E → F} {x : E} (hfx : f x = 0) :
    relCondNumber f x = ⊤ :=
  NumericalAnalysis.relCondNumber_eq_top_of_eq_zero hfx

/-- If `f : E → F` has Fr\'echet derivative `f'` at `x` and `f x ≠ 0`, then `relCondNumber f x`
equals `ENNReal.ofReal (‖f'‖ * ‖x‖ / ‖f x‖)`. -/
theorem relCondNumber_of_hasFDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hfx : f x ≠ 0) (hf : HasFDerivAt f f' x) :
    relCondNumber f x = ENNReal.ofReal (‖f'‖ * ‖x‖ / ‖f x‖) :=
  NumericalAnalysis.relCondNumber_eq_of_hasFDerivAt hfx hf

end PointwiseRelCond

/-! ### Matrix multiplication relative condition number and pseudoinverse condition number -/

section MatrixConditioning

/-- Pointwise relative condition number of real matrix-vector multiplication `x ↦ A x` at
`x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matrixRelCondNumber {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  NumericalAnalysis.relCondNumber A.toEuclideanLin x

/-- Definitional expansion of `matrixRelCondNumber`. -/
theorem matrixRelCondNumber_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matrixRelCondNumber A x = NumericalAnalysis.relCondNumber A.toEuclideanLin x :=
  rfl

/-- When `A.toEuclideanLin x = 0`, `matrixRelCondNumber A x` evaluates to `⊤`. -/
@[simp, grind =]
theorem matrixRelCondNumber_zero_eq_top {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x = 0) :
    matrixRelCondNumber A x = ⊤ := by
  rw [matrixRelCondNumber_def, NumericalAnalysis.relCondNumber_eq_top_of_eq_zero hx]

/-- When `A.toEuclideanLin x ≠ 0`, `matrixRelCondNumber A x` equals
`ENNReal.ofReal (‖A‖ * ‖x‖ / ‖A.toEuclideanLin x‖)`. -/
theorem matrixRelCondNumber_eq_of_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : A.toEuclideanLin x ≠ 0) :
    matrixRelCondNumber A x = ENNReal.ofReal (‖A‖ * ‖x‖ / ‖A.toEuclideanLin x‖) := by
  rw [matrixRelCondNumber_def, NumericalAnalysis.relCondNumber_toEuclideanLin_eq A hx]

/-- Euclidean spectral condition number $\kappa_2^+(A) = \|A\|_2 \|A^+\|_2$ of a real rectangular
matrix `A : Matrix (Fin m) (Fin n) ℝ` via its Moore--Penrose pseudoinverse `A.pinv`. -/
noncomputable def matrixCondNumber {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Matrix.pinvL2CondNumber A

/-- Definitional expansion of `matrixCondNumber`. -/
theorem matrixCondNumber_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixCondNumber A = Matrix.pinvL2CondNumber A :=
  rfl

/-- The pseudoinverse condition number `matrixCondNumber A` is unconditionally nonnegative. -/
theorem matrixCondNumber_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixCondNumber A := by
  rw [matrixCondNumber_def]
  exact Matrix.pinvL2CondNumber_nonneg A

/-- For a nonsingular square matrix `A : Matrix (Fin n) (Fin n) ℝ`, `matrixCondNumber A`
coincides with the standard Euclidean condition number `A.l2CondNumber`. -/
theorem matrixCondNumber_eq_l2CondNumber_of_isUnit {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    matrixCondNumber A = A.l2CondNumber := by
  rw [matrixCondNumber_def, Matrix.pinvL2CondNumber_eq_l2CondNumber_of_isUnit hA]

/-- For a nonzero matrix `A : Matrix (Fin m) (Fin n) ℝ` of positive rank `A.rank = q`,
`matrixCondNumber A` equals the ratio $\sigma_{\max}(A) / \sigma_{\min}(A)$ of its largest
and smallest positive singular values. -/
theorem matrixCondNumber_eq_singularValues_of_rank_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {q : ℕ} (hr : 0 < A.rank) (hq : A.rank = q) :
    matrixCondNumber A =
      A.toEuclideanLin.singularValues 0 / A.toEuclideanLin.singularValues (q - 1) := by
  rw [matrixCondNumber_def]
  exact Matrix.pinvL2CondNumber_eq_div_singularValues_of_rank_eq A hr hq

end MatrixConditioning

/-! ### Sharp conditioning bounds for matrix multiplication -/

section SharpBounds

/-- Real-valued orthogonal-kernel conditioning bound: if `x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ`
and `A.toEuclideanLin x ≠ 0`, then `‖A‖ * ‖x‖ / ‖A.toEuclideanLin x‖ ≤ matrixCondNumber A`. -/
theorem realMatrixRelCondNumber_le_of_mem_orthogonal_ker {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx_orth : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) (hx : A.toEuclideanLin x ≠ 0) :
    ‖A‖ * ‖x‖ / ‖A.toEuclideanLin x‖ ≤ matrixCondNumber A := by
  rw [matrixCondNumber_def]
  exact NumericalAnalysis.l2_opNorm_mul_norm_div_le_pinvL2CondNumber_of_mem_orthogonal_ker
    A hx_orth hx

/-- Sharp orthogonal-kernel conditioning bound: if `x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ` and
`A.toEuclideanLin x ≠ 0`, then `matrixRelCondNumber A x ≤ ENNReal.ofReal (matrixCondNumber A)`. -/
theorem matrixRelCondNumber_le_of_mem_orthogonal_ker {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx_orth : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) (hx : A.toEuclideanLin x ≠ 0) :
    matrixRelCondNumber A x ≤ ENNReal.ofReal (matrixCondNumber A) := by
  rw [matrixRelCondNumber_def, matrixCondNumber_def]
  exact NumericalAnalysis.relCondNumber_toEuclideanLin_le_pinvL2CondNumber_of_mem_orthogonal_ker
    A hx_orth hx

/-- Full-column-rank conditioning bound: if `Function.Injective A.toEuclideanLin` and `x ≠ 0`,
then `matrixRelCondNumber A x ≤ ENNReal.ofReal (matrixCondNumber A)`. -/
theorem matrixRelCondNumber_le_of_injective {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hinj : Function.Injective A.toEuclideanLin)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    matrixRelCondNumber A x ≤ ENNReal.ofReal (matrixCondNumber A) := by
  rw [matrixRelCondNumber_def, matrixCondNumber_def]
  exact NumericalAnalysis.relCondNumber_toEuclideanLin_le_pinvL2CondNumber_of_injective
    A hinj hx

/-- Nonsingular square conditioning bound: if `A : Matrix (Fin n) (Fin n) ℝ` satisfies `IsUnit A`
and `x ≠ 0`, then `matrixRelCondNumber A x ≤ ENNReal.ofReal A.l2CondNumber`. -/
theorem matrixRelCondNumber_le_of_isUnit {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    matrixRelCondNumber A x ≤ ENNReal.ofReal A.l2CondNumber := by
  rw [matrixRelCondNumber_def]
  exact NumericalAnalysis.relCondNumber_toEuclideanLin_le_l2CondNumber_of_isUnit A hA hx

/-- General orthogonal-projection ratio bound: for any `x` with `A.toEuclideanLin x ≠ 0`,
letting `xOrth := x - (LinearMap.ker A.toEuclideanLin).starProjection x`, one has `xOrth ≠ 0` and
`‖A‖ * ‖x‖ / ‖A.toEuclideanLin x‖ ≤ matrixCondNumber A * (‖x‖ / ‖xOrth‖)`. -/
theorem matrixRelCondNumber_ker_orthogonal_ratio_bound {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : A.toEuclideanLin x ≠ 0) :
    let xOrth : EuclideanSpace ℝ (Fin n) :=
      x - (LinearMap.ker A.toEuclideanLin).starProjection x
    xOrth ≠ 0 ∧
      ‖A‖ * ‖x‖ / ‖A.toEuclideanLin x‖ ≤ matrixCondNumber A * (‖x‖ / ‖xOrth‖) := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker A.toEuclideanLin
  let xOrth : EuclideanSpace ℝ (Fin n) := x - K.starProjection x
  have hproj_ker : A.toEuclideanLin (K.starProjection x) = 0 :=
    LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem K x)
  have hAxOrth : A.toEuclideanLin xOrth = A.toEuclideanLin x := by
    dsimp [xOrth]
    rw [map_sub, hproj_ker, sub_zero]
  have hAxOrth_ne : A.toEuclideanLin xOrth ≠ 0 := by
    rw [hAxOrth]
    exact hx
  have hxOrth_ne : xOrth ≠ 0 := by
    intro h0
    apply hAxOrth_ne
    rw [h0, map_zero]
  have hxOrth_mem : xOrth ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hbound : ‖A‖ * ‖xOrth‖ / ‖A.toEuclideanLin xOrth‖ ≤ matrixCondNumber A :=
    realMatrixRelCondNumber_le_of_mem_orthogonal_ker A hxOrth_mem hAxOrth_ne
  have hxOrth_norm_ne : ‖xOrth‖ ≠ 0 := norm_ne_zero_iff.mpr hxOrth_ne
  have hAx_norm_ne : ‖A.toEuclideanLin x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hratio_nonneg : 0 ≤ ‖x‖ / ‖xOrth‖ := div_nonneg (norm_nonneg x) (norm_nonneg xOrth)
  refine ⟨hxOrth_ne, ?_⟩
  calc ‖A‖ * ‖x‖ / ‖A.toEuclideanLin x‖
      = (‖A‖ * ‖xOrth‖ / ‖A.toEuclideanLin xOrth‖) * (‖x‖ / ‖xOrth‖) := by
          rw [hAxOrth]
          field_simp [hxOrth_norm_ne, hAx_norm_ne]
    _ ≤ matrixCondNumber A * (‖x‖ / ‖xOrth‖) :=
        mul_le_mul_of_nonneg_right hbound hratio_nonneg

end SharpBounds

/-! ### Kernel amplification and concrete rectangular counterexamples -/

section Counterexamples

/-- Whenever `A ≠ 0` and `LinearMap.ker A.toEuclideanLin ≠ ⊥`, there exists `x` with
`A.toEuclideanLin x ≠ 0` such that
`ENNReal.ofReal (matrixCondNumber A) < matrixRelCondNumber A x`. -/
theorem exists_matrixRelCondNumber_gt_of_ker_ne_bot {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0)
    (hker : LinearMap.ker A.toEuclideanLin ≠ ⊥) :
    ∃ x : EuclideanSpace ℝ (Fin n), A.toEuclideanLin x ≠ 0 ∧
      ENNReal.ofReal (matrixCondNumber A) < matrixRelCondNumber A x := by
  simp_rw [matrixCondNumber_def, matrixRelCondNumber_def]
  exact NumericalAnalysis.exists_relCondNumber_toEuclideanLin_gt_pinvL2CondNumber_of_ker_ne_bot
    A hA hker

/-- Whenever `0 < m`, `m < n`, and `A : Matrix (Fin m) (Fin n) ℝ` satisfies `A ≠ 0`, there exists
`x` with `A.toEuclideanLin x ≠ 0` such that
`ENNReal.ofReal (matrixCondNumber A) < matrixRelCondNumber A x`. -/
theorem exists_matrixRelCondNumber_gt_of_lt {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : A ≠ 0) :
    ∃ x : EuclideanSpace ℝ (Fin n), A.toEuclideanLin x ≠ 0 ∧
      ENNReal.ofReal (matrixCondNumber A) < matrixRelCondNumber A x := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hrn := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
  rw [finrank_euclideanSpace_fin] at hrn
  have hrange : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) ≤ m' + 1 := by
    simpa [finrank_euclideanSpace_fin] using
      Submodule.finrank_le (LinearMap.range A.toEuclideanLin)
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker A.toEuclideanLin) := by omega
  have hker : LinearMap.ker A.toEuclideanLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  exact exists_matrixRelCondNumber_gt_of_ker_ne_bot A hA hker

private lemma norm_toLp_finTwo (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_toLp_finThree (a b c : ℝ) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ =
      Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

private lemma l2_opNorm_eq_one_of_bound_of_unit {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n), ‖M.toEuclideanLin v‖ ≤ ‖v‖)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hMu : ‖M.toEuclideanLin u‖ = 1) :
    ‖M‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    change ‖M.toEuclideanLin v‖ ≤ 1 * ‖v‖
    rw [one_mul]
    exact hbound v
  · have hle := ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).trans
        LinearMap.toContinuousLinearMap M) u
    change ‖M.toEuclideanLin u‖ ≤ ‖M‖ * ‖u‖ at hle
    rwa [hMu, hu, mul_one] at hle

/-- Concrete $1 \times 2$ counterexample to unqualified rectangular conditioning: for
$A = \begin{pmatrix} 1 & 0 \end{pmatrix}$ and $x = (1, 2)^\top$, one has `matrixCondNumber A = 1`,
`A.toEuclideanLin x ≠ 0`, and `matrixRelCondNumber A x = ENNReal.ofReal (Real.sqrt 5)` strictly
exceeding `ENNReal.ofReal (matrixCondNumber A)`. -/
theorem counterexample_eq3_fin_one_two :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    matrixCondNumber A = 1 ∧
      A.toEuclideanLin x ≠ 0 ∧
      matrixRelCondNumber A x = ENNReal.ofReal (Real.sqrt 5) ∧
      ENNReal.ofReal (matrixCondNumber A) < matrixRelCondNumber A x := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  obtain ⟨hcond, hrel, hgt⟩ := NumericalAnalysis.pinvL2CondNumber_fin_one_two_witness
  have hcond' : matrixCondNumber A = 1 := by
    rw [matrixCondNumber_def]
    exact hcond
  have hrel' : matrixRelCondNumber A x = ENNReal.ofReal (Real.sqrt 5) := by
    rw [matrixRelCondNumber_def]
    exact hrel
  have hAx_ne : A.toEuclideanLin x ≠ 0 := by
    intro h0
    have htop := matrixRelCondNumber_zero_eq_top A h0
    rw [hrel'] at htop
    exact ENNReal.ofReal_ne_top htop
  refine ⟨hcond', hAx_ne, hrel', ?_⟩
  rw [hcond', ENNReal.ofReal_one]
  exact hgt

/-- Concrete full-row-rank $2 \times 3$ counterexample to unqualified rectangular conditioning:
for $A = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix}$ and $x = (1, 0, 2)^\top$, one
has `A.rank = 2`, `matrixCondNumber A = 1`, `A.toEuclideanLin x ≠ 0`, and
`matrixRelCondNumber A x = ENNReal.ofReal (Real.sqrt 5)` strictly exceeding
`ENNReal.ofReal (matrixCondNumber A)`. -/
theorem counterexample_eq3_fin_two_three :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0]]
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 2]
    A.rank = 2 ∧
      matrixCondNumber A = 1 ∧
      A.toEuclideanLin x ≠ 0 ∧
      matrixRelCondNumber A x = ENNReal.ofReal (Real.sqrt 5) ∧
      ENNReal.ofReal (matrixCondNumber A) < matrixRelCondNumber A x := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0]]
  let G : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]]
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 2]
  have hAG : A * G = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply, Fin.sum_univ_three]
  have hGA : G * A = Matrix.of ![![(1 : ℝ), 0, 0], ![0, 1, 0], ![0, 0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply]
  have hrank : A.rank = 2 := by
    refine le_antisymm (by simpa using Matrix.rank_le_height A) ?_
    calc (2 : ℕ) = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp
      _ = (A * G).rank := by rw [hAG]
      _ ≤ A.rank := Matrix.rank_mul_le_left A G
  have hpinv : A.pinv = G := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hAG, Matrix.one_mul]
    · rw [Matrix.mul_assoc, hAG, Matrix.mul_one]
    · rw [hAG]
      exact Matrix.isHermitian_one
    · rw [hGA]
      refine Matrix.IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp
  have hA_act (v : EuclideanSpace ℝ (Fin 3)) :
      A.toEuclideanLin v = WithLp.toLp 2 ![v 0, v 1] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [A, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  have hG_act (w : EuclideanSpace ℝ (Fin 2)) :
      G.toEuclideanLin w = WithLp.toLp 2 ![w 0, w 1, 0] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [G, Matrix.toLpLin_apply, dotProduct]
  have hnormA : ‖A‖ = 1 := by
    refine l2_opNorm_eq_one_of_bound_of_unit A (fun v ↦ ?_) (WithLp.toLp 2 ![1, 0, 0]) ?_ ?_
    · rw [hA_act v, norm_toLp_finTwo, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have hle : (v 0) ^ 2 + (v 1) ^ 2 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := by
        simp only [Real.norm_eq_abs, sq_abs]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact Real.sqrt_le_sqrt hle
    · rw [norm_toLp_finThree]
      norm_num
    · rw [hA_act, norm_toLp_finTwo]
      norm_num
  have hnormG : ‖G‖ = 1 := by
    refine l2_opNorm_eq_one_of_bound_of_unit G (fun w ↦ ?_) (WithLp.toLp 2 ![1, 0]) ?_ ?_
    · rw [hG_act w, norm_toLp_finThree, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    · rw [norm_toLp_finTwo]
      norm_num
    · rw [hG_act, norm_toLp_finThree]
      norm_num
  have hcond : matrixCondNumber A = 1 := by
    rw [matrixCondNumber_def, Matrix.pinvL2CondNumber_def, hpinv, hnormA, hnormG, mul_one]
  have hx_norm : ‖x‖ = Real.sqrt 5 := by
    rw [norm_toLp_finThree]
    norm_num
  have hAx_norm : ‖A.toEuclideanLin x‖ = 1 := by
    rw [hA_act x, norm_toLp_finTwo]
    simp [x]
  have hAx_ne : A.toEuclideanLin x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hAx_norm]; exact one_ne_zero)
  have hrel : matrixRelCondNumber A x = ENNReal.ofReal (Real.sqrt 5) := by
    rw [matrixRelCondNumber_eq_of_ne_zero A hAx_ne, hnormA, hx_norm, hAx_norm, one_mul, div_one]
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  refine ⟨hrank, hcond, hAx_ne, hrel, ?_⟩
  rw [hcond, hrel, ENNReal.ofReal_one, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hsqrt_gt

end Counterexamples

end Papers.arxiv_2407_18709
