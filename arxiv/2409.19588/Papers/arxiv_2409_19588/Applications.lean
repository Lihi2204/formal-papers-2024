module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Xu, Bo Jiang, Ya-Feng Liu, Anthony
   Man-Cho So, "A Riemannian Alternating Descent Ascent Algorithmic Framework for
   Nonconvex-Linear Minimax Problems on Riemannian Manifolds", arXiv:2409.19588,
   https://arxiv.org/abs/2409.19588, DOI: https://doi.org/10.1287/moor.2025.1055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2409_19588.RadaPGD
public import Papers.arxiv_2409_19588.RadaRGD

/-!
# Motivating Applications and Curved-Manifold Non-Vacuity Witness

This module formalizes the three motivating Riemannian minimax applications (Sparse PCA, Fair PCA,
and Sparse Spectral Clustering), their exact Fenchel-duality reformulations and dual domain radii,
and a curved-manifold joint non-vacuity witness on the round unit 2-sphere
$\mathbb{S}^2 \subset \mathbb{R}^3$ invoking both the RADA-PGD and RADA-RGD complexity theorems,
all under standard Lean axioms.

## Main declarations

* **Box constraint, standard simplex, and Fenchel conjugates**: `boxSet`, `boxSet_def`,
  `mem_boxSet_iff`, `boxSet_nonempty`, `convex_boxSet`, `isCompact_boxSet`, `sSup_norm_boxSet`,
  `fenchelConjugate_charIndicator_boxSet`, `sSup_norm_stdSimplex`, and
  `fenchelConjugate_charIndicator_stdSimplex` (built on canonical
  `VariationalAnalysis.charIndicator` and `Optimization.stdSimplex`).
* **Sparse PCA (SPCA)**: `stiefelSet` (built on `Matrix.stiefelMatrixSet`), `spcaObjective`,
  `spcaObjective_eq_neg_sum_sq`, `spcaProblem`, `spcaProblem_Phi_eq`, and `spcaProblem_domRadius`
  ($R = \mu \sqrt{dr}$).
* **Fair PCA (FPCA)**: `fpcaCoupling`, `contDiff_fpcaCoupling`, `fpcaProblem`,
  `fpcaProblem_Phi_eq`, and `fpcaProblem_domRadius` ($R = 1$).
* **Sparse Spectral Clustering (SSC)**: `grassmannSet`, `sscProblem`, `sscProblem_Phi_eq`, and
  `sscProblem_domRadius` ($R = \mu N$).
* **Curved-manifold joint non-vacuity witness on $\mathbb{S}^2 \subset \mathbb{R}^3$**:
  `sphereSPCAProblem`, `sphereSPCASmoothness`, `sphereSPCAInit`, `sphereSPCAPGDSequence`,
  `sphereSPCARGDSequence`, and `sphereSPCAWitness`.

## Source correspondence

Anchored to `RADA-arxiv-2026-version.tex` (`arXiv:2409.19588`,
*Mathematics of Operations Research*, 2026):

* **Section 1.1**:
  * Sparse PCA: eqs. `(2)`–`(3)` —
    `stiefelSet`, `spcaObjective`, `spcaProblem`, `spcaProblem_Phi_eq`.
  * Fair PCA: eq. `(4)` — `fpcaCoupling`, `fpcaProblem`,
    `fpcaProblem_Phi_eq`.
  * Sparse Spectral Clustering: eqs. `(5)`–`(6)` — `grassmannSet`, `sscProblem`,
    `sscProblem_Phi_eq`.
* **Section 6** (`\section{Numerical Results}`, line 1359): exact dual domain radii
  $R = \mu \sqrt{dr}$ (`spcaProblem_domRadius`), $R = 1$ (`fpcaProblem_domRadius`), and
  $R = \mu N$ (`sscProblem_domRadius`).
* **Joint non-vacuity witness**: `sphereSPCAWitness` verifies all standing hypotheses (Assumptions
  1–4) on the round unit 2-sphere $\mathbb{S}^2 \subset \mathbb{R}^3$ and instantiates both
  `theorem_complexity_rada_pgd` and `theorem_complexity_rada_rgd`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix NNReal RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_19588

/-! ### 1. $\ell_\infty$ Box, Standard Simplex, and Fenchel Conjugates -/

section IndicatorInfrastructure

/-- The $\ell_\infty$ ball (box constraint set) $\{y \in \mathbb{R}^\iota \mid \forall i,\,
|y_i| \le \mu\}$ in `EuclideanSpace ℝ ι`. -/
def boxSet {ι : Type*} (μ : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {y | ∀ i, |y i| ≤ μ}

/-- Definitional unfolding of `boxSet`. -/
theorem boxSet_def {ι : Type*} (μ : ℝ) :
    boxSet (ι := ι) μ = {y | ∀ i, |y i| ≤ μ} := rfl

/-- Pointwise membership characterization for `boxSet`. -/
@[simp, grind =]
theorem mem_boxSet_iff {ι : Type*} {μ : ℝ} {y : EuclideanSpace ℝ ι} :
    y ∈ boxSet μ ↔ ∀ i, |y i| ≤ μ := Iff.rfl

private theorem fenchelConjugate_charIndicator_eq_coe {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E} {z : E} {M : ℝ}
    (hle : ∀ y ∈ S, ⟪y, z⟫_ℝ ≤ M) (hatt : ∃ y₀ ∈ S, ⟪y₀, z⟫_ℝ = M) :
    TauCeti.fenchelConjugate (innerₗ E) (VariationalAnalysis.charIndicator S) z = (M : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ E) fun y ↦ ?_) ?_
  · rw [innerₗ_apply_apply]
    by_cases hy : y ∈ S
    · rw [VariationalAnalysis.charIndicator_of_mem hy, sub_zero, EReal.coe_le_coe_iff]
      exact hle y hy
    · rw [VariationalAnalysis.charIndicator_of_notMem hy, sub_eq_add_neg, EReal.neg_top,
        EReal.add_bot]
      exact bot_le
  · obtain ⟨y₀, hy₀, hM⟩ := hatt
    have h := TauCeti.sub_le_fenchelConjugate (innerₗ E) (VariationalAnalysis.charIndicator S) y₀ z
    rwa [innerₗ_apply_apply, VariationalAnalysis.charIndicator_of_mem hy₀, sub_zero, hM] at h

/-- `boxSet μ` is nonempty whenever `0 ≤ μ`. -/
theorem boxSet_nonempty {ι : Type*} {μ : ℝ} (hμ : 0 ≤ μ) :
    (boxSet (ι := ι) μ).Nonempty := ⟨0, fun _ ↦ by simpa using hμ⟩

/-- `boxSet μ` is convex. -/
theorem convex_boxSet {ι : Type*} (μ : ℝ) : Convex ℝ (boxSet (ι := ι) μ) :=
  fun y₁ hy₁ y₂ hy₂ a b ha hb hab i ↦ by
    calc |(a • y₁ + b • y₂) i| = |a * y₁ i + b * y₂ i| := rfl
      _ ≤ |a * y₁ i| + |b * y₂ i| := abs_add_le _ _
      _ = a * |y₁ i| + b * |y₂ i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * μ + b * μ := add_le_add (mul_le_mul_of_nonneg_left (hy₁ i) ha)
          (mul_le_mul_of_nonneg_left (hy₂ i) hb)
      _ = μ := by rw [← add_mul, hab, one_mul]

private theorem norm_le_of_mem_boxSet {ι : Type*} [Fintype ι] {μ : ℝ}
    {y : EuclideanSpace ℝ ι} (hy : y ∈ boxSet μ) :
    ‖y‖ ≤ |μ| * Real.sqrt (Fintype.card ι : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : ι, ‖y i‖ ^ 2 ≤ (|μ| * Real.sqrt (Fintype.card ι : ℝ)) ^ 2 := by
    calc ∑ i : ι, ‖y i‖ ^ 2 = ∑ i : ι, |y i| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ _i : ι, μ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
      _ = (|μ| * Real.sqrt (Fintype.card ι : ℝ)) ^ 2 := by
          simp [mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- `boxSet μ` is compact in `EuclideanSpace ℝ ι`. -/
theorem isCompact_boxSet {ι : Type*} [Finite ι] (μ : ℝ) : IsCompact (boxSet (ι := ι) μ) := by
  cases nonempty_fintype ι
  have hclosed : IsClosed (boxSet (ι := ι) μ) := by
    rw [show boxSet (ι := ι) μ = ⋂ i : ι, {y : EuclideanSpace ℝ ι | |y i| ≤ μ} by
      ext y; simp [boxSet_def]]
    exact isClosed_iInter fun i ↦
      isClosed_le (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous) continuous_const
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ ι)
    (|μ| * Real.sqrt (Fintype.card ι : ℝ))).of_isClosed_subset hclosed fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_of_mem_boxSet hy

/-- Exact Euclidean radius of `boxSet μ`: $\max_{y \in [-\mu, \mu]^\iota} \|y\|_2 =
\mu \sqrt{|\iota|}$ for `0 ≤ μ`. -/
theorem sSup_norm_boxSet {ι : Type*} [Fintype ι] {μ : ℝ} (hμ : 0 ≤ μ) :
    sSup (norm '' boxSet (ι := ι) μ) = μ * Real.sqrt (Fintype.card ι : ℝ) := by
  let y₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ : ι ↦ μ)
  have hy₀_mem : y₀ ∈ boxSet (ι := ι) μ := fun _ ↦ by change |μ| ≤ μ; rw [abs_of_nonneg hμ]
  have hy₀_norm : ‖y₀‖ = μ * Real.sqrt (Fintype.card ι : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : ι, ‖y₀ i‖ ^ 2 = (μ * Real.sqrt (Fintype.card ι : ℝ)) ^ 2 := by
      calc ∑ i : ι, ‖y₀ i‖ ^ 2 = ∑ _i : ι, μ ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by
              change ‖μ‖ ^ 2 = μ ^ 2; rw [Real.norm_eq_abs, sq_abs]
        _ = (μ * Real.sqrt (Fintype.card ι : ℝ)) ^ 2 := by
              simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
    rw [hsum, Real.sqrt_sq (by positivity)]
  refine le_antisymm (csSup_le ((boxSet_nonempty hμ).image norm) ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    simpa only [abs_of_nonneg hμ] using norm_le_of_mem_boxSet hy
  · rw [← hy₀_norm]
    exact le_csSup ((isCompact_boxSet μ).image continuous_norm).bddAbove
      (mem_image_of_mem norm hy₀_mem)

/-- Fenchel conjugate of `VariationalAnalysis.charIndicator (boxSet μ)`:
$(\delta_{[-\mu,\mu]^\iota})^*(z) = \mu \|z\|_1$ for `0 ≤ μ`. -/
theorem fenchelConjugate_charIndicator_boxSet {ι : Type*} [Fintype ι] {μ : ℝ} (hμ : 0 ≤ μ)
    (z : EuclideanSpace ℝ ι) :
    (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
      (VariationalAnalysis.charIndicator (boxSet μ)) z).toReal = μ * ∑ i, |z i| := by
  have heq : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ ι))
      (VariationalAnalysis.charIndicator (boxSet μ)) z = ((μ * ∑ i, |z i| : ℝ) : EReal) := by
    refine fenchelConjugate_charIndicator_eq_coe (fun y hy ↦ ?_) ?_
    · rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      calc z i * y i ≤ |z i * y i| := le_abs_self _
        _ = |z i| * |y i| := abs_mul _ _
        _ ≤ |z i| * μ := mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)
        _ = μ * |z i| := mul_comm _ _
    · refine ⟨WithLp.toLp 2 (fun i ↦ if 0 ≤ z i then μ else -μ),
        fun i ↦ by change |if 0 ≤ z i then μ else -μ| ≤ μ; split_ifs <;> simp [abs_of_nonneg hμ],
        ?_⟩
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      change z i * (if 0 ≤ z i then μ else -μ) = μ * |z i|
      split_ifs with hz
      · rw [abs_of_nonneg hz, mul_comm]
      · push Not at hz; rw [abs_of_neg hz]; ring
  rw [heq, EReal.toReal_coe]

private theorem single_mem_stdSimplex {m : ℕ} (i₀ : Fin m) :
    EuclideanSpace.single i₀ (1 : ℝ) ∈ Optimization.stdSimplex (Fin m) :=
  ⟨fun i ↦ by simp only [PiLp.single_apply]; split_ifs <;> norm_num, by simp [PiLp.single_apply]⟩

private theorem norm_le_one_of_mem_stdSimplex {m : ℕ} {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ Optimization.stdSimplex (Fin m)) : ‖y‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin m, ‖y i‖ ^ 2 ≤ 1 := by
    calc ∑ i : Fin m, ‖y i‖ ^ 2 = ∑ i : Fin m, (y i) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ i : Fin m, y i := Finset.sum_le_sum fun i _ ↦ by
            have h0 : 0 ≤ y i := hy.1 i
            have h1 : y i ≤ 1 :=
              hy.2 ▸ Finset.single_le_sum (fun j _ ↦ hy.1 j) (Finset.mem_univ i)
            nlinarith
      _ = 1 := hy.2
  exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one

/-- Exact Euclidean radius of `Optimization.stdSimplex (Fin m)`:
$\max_{y \in \Delta_m} \|y\|_2 = 1$ for `1 ≤ m`. -/
theorem sSup_norm_stdSimplex {m : ℕ} (hm : 1 ≤ m) :
    sSup (norm '' Optimization.stdSimplex (Fin m)) = 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine le_antisymm (csSup_le (Optimization.stdSimplex_nonempty.image norm) ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩; exact norm_le_one_of_mem_stdSimplex hy
  · have hnorm : ‖(EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ))‖ = 1 := by simp
    rw [← hnorm]
    exact le_csSup (Optimization.isCompact_stdSimplex.image continuous_norm).bddAbove
      (mem_image_of_mem norm (single_mem_stdSimplex ⟨0, hm⟩))

/-- Fenchel conjugate of `VariationalAnalysis.charIndicator (Optimization.stdSimplex (Fin m))`:
$(\delta_{\Delta_m})^*(z) = \max_{1 \le i \le m} z_i$. -/
theorem fenchelConjugate_charIndicator_stdSimplex {m : ℕ} [NeZero m]
    (z : EuclideanSpace ℝ (Fin m)) :
    (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (VariationalAnalysis.charIndicator (Optimization.stdSimplex (Fin m))) z).toReal =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ z i) := by
  set M : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ z i)
  have heq : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (VariationalAnalysis.charIndicator (Optimization.stdSimplex (Fin m))) z = (M : EReal) := by
    refine fenchelConjugate_charIndicator_eq_coe (fun y hy ↦ ?_) ?_
    · rw [PiLp.inner_apply]
      calc ∑ i : Fin m, ⟪y i, z i⟫_ℝ = ∑ i : Fin m, z i * y i := by
              simp [RCLike.inner_apply, conj_trivial]
        _ ≤ ∑ i : Fin m, M * y i := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j ↦ z j) (Finset.mem_univ i)) (hy.1 i)
        _ = M * ∑ i : Fin m, y i := (Finset.mul_sum _ _ _).symm
        _ = M := by rw [hy.2, mul_one]
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin m ↦ z i)
      exact ⟨EuclideanSpace.single i₀ 1, single_mem_stdSimplex i₀, by
        simp only [EuclideanSpace.inner_single_left, map_one, one_mul, hi₀.symm, M]⟩
  rw [heq, EReal.toReal_coe]

end IndicatorInfrastructure

/-! ### 2. Sparse Principal Component Analysis (SPCA) -/

section ApplicationSPCA

/-- The Stiefel manifold $\mathcal{S}(d, r) = \{X \in \mathbb{R}^{d \times r} \mid X^\top X = I_r\}$
embedded in `EuclideanSpace ℝ (Fin d × Fin r)`, realized via `Matrix.stiefelMatrixSet`. -/
def stiefelSet (d r : ℕ) : Set (EuclideanSpace ℝ (Fin d × Fin r)) :=
  {X | Matrix.of (fun i j ↦ X (i, j)) ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)}

/-- Definitional unfolding of `stiefelSet`. -/
theorem stiefelSet_def (d r : ℕ) :
    stiefelSet d r =
      {X | Matrix.of (fun i j ↦ X (i, j)) ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r)} := rfl

/-- Pointwise membership characterization for `stiefelSet`. -/
@[simp, grind =]
theorem mem_stiefelSet_iff {d r : ℕ} {X : EuclideanSpace ℝ (Fin d × Fin r)} :
    X ∈ stiefelSet d r ↔
      ∀ j₁ j₂ : Fin r, ∑ i : Fin d, X (i, j₁) * X (i, j₂) = if j₁ = j₂ then 1 else 0 := by
  change Matrix.of (fun i j ↦ X (i, j)) ∈ Matrix.stiefelMatrixSet (Fin d) (Fin r) ↔ _
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, ← Matrix.ext_iff]
  refine forall_congr' fun j₁ ↦ forall_congr' fun j₂ ↦ ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply]

/-- Smooth quadratic SPCA objective $f(X) = -\langle A A^\top, X X^\top \rangle$. -/
def spcaObjective {d r N : ℕ} (A : Matrix (Fin d) (Fin N) ℝ)
    (X : EuclideanSpace ℝ (Fin d × Fin r)) : ℝ :=
  -(∑ i₁ : Fin d, ∑ i₂ : Fin d, (A * Aᵀ) i₁ i₂ * ∑ j : Fin r, X (i₁, j) * X (i₂, j))

/-- Definitional unfolding of `spcaObjective`. -/
theorem spcaObjective_def {d r N : ℕ} (A : Matrix (Fin d) (Fin N) ℝ)
    (X : EuclideanSpace ℝ (Fin d × Fin r)) :
    spcaObjective A X =
      -(∑ i₁ : Fin d, ∑ i₂ : Fin d, (A * Aᵀ) i₁ i₂ * ∑ j : Fin r, X (i₁, j) * X (i₂, j)) := rfl

/-- Frobenius-norm form $-\langle A A^\top, X X^\top \rangle = -\|A^\top X\|_F^2$ of
`spcaObjective`. -/
theorem spcaObjective_eq_neg_sum_sq {d r N : ℕ} (A : Matrix (Fin d) (Fin N) ℝ)
    (X : EuclideanSpace ℝ (Fin d × Fin r)) :
    spcaObjective A X = -(∑ k : Fin N, ∑ j : Fin r, (∑ i : Fin d, A i k * X (i, j)) ^ 2) := by
  rw [spcaObjective_def]; congr 1
  simp_rw [sq, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  calc ∑ i₁ : Fin d, ∑ i₂ : Fin d, ∑ k : Fin N, ∑ j : Fin r,
          A i₁ k * A i₂ k * (X (i₁, j) * X (i₂, j))
      = ∑ i₁ : Fin d, ∑ k : Fin N, ∑ i₂ : Fin d, ∑ j : Fin r,
          A i₁ k * A i₂ k * (X (i₁, j) * X (i₂, j)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin N, ∑ i₁ : Fin d, ∑ i₂ : Fin d, ∑ j : Fin r,
          A i₁ k * A i₂ k * (X (i₁, j) * X (i₂, j)) := Finset.sum_comm
    _ = ∑ k : Fin N, ∑ i₁ : Fin d, ∑ j : Fin r, ∑ i₂ : Fin d,
          A i₁ k * A i₂ k * (X (i₁, j) * X (i₂, j)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin N, ∑ j : Fin r, ∑ i₁ : Fin d, ∑ i₂ : Fin d,
          A i₁ k * X (i₁, j) * (A i₂ k * X (i₂, j)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Smoothness (`ContDiff ℝ ⊤`) of quadratic forms `X ↦ -(∑ i₁ i₂, G i₁ i₂ * ∑ j, X (i₁, j) *
X (i₂, j))` on `EuclideanSpace ℝ (Fin d × Fin r)`. -/
theorem contDiff_neg_quadForm {d r : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ ⊤ (fun X : EuclideanSpace ℝ (Fin d × Fin r) ↦
      -(∑ i₁ : Fin d, ∑ i₂ : Fin d, G i₁ i₂ * ∑ j : Fin r, X (i₁, j) * X (i₂, j))) := by
  have hproj : ∀ p : Fin d × Fin r,
      ContDiff ℝ ⊤ (fun X : EuclideanSpace ℝ (Fin d × Fin r) ↦ X p) :=
    fun p ↦ (EuclideanSpace.proj (𝕜 := ℝ) p).contDiff
  exact ContDiff.neg (ContDiff.sum fun i₁ _ ↦ ContDiff.sum fun i₂ _ ↦
    contDiff_const.mul (ContDiff.sum fun j _ ↦ (hproj (i₁, j)).mul (hproj (i₂, j))))

/-- Minimax formulation of Sparse PCA (SPCA) over $\mathcal{S}(d, r)$ with $\mathcal{A} =
\mathrm{id}$ and $h = \delta_{[-\mu, \mu]^{d \times r}}$. -/
def spcaProblem {d r N : ℕ} (A : Matrix (Fin d) (Fin N) ℝ) {μ : ℝ} (hμ : 0 < μ) :
    MinimaxProblem (EuclideanSpace ℝ (Fin d × Fin r)) (EuclideanSpace ℝ (Fin d × Fin r)) where
  M := stiefelSet d r; f := spcaObjective A; A := id
  h := VariationalAnalysis.charIndicator (boxSet μ)
  contDiff_f := (contDiff_neg_quadForm (A * Aᵀ)).of_le le_top; contDiff_A := contDiff_id
  proper_h := TauCeti.isProper_iff.mpr
    ⟨fun y ↦ VariationalAnalysis.charIndicator_ne_bot (boxSet μ) y,
      (boxSet_nonempty hμ.le).imp fun y hy ↦ by
        rw [VariationalAnalysis.charIndicator_of_mem hy]; exact EReal.zero_ne_top⟩
  convex_h := VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_boxSet μ)
  lsc_h := VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr
    (isCompact_boxSet μ).isClosed
  compact_dom_h := by rw [VariationalAnalysis.setOf_charIndicator_ne_top]; exact isCompact_boxSet μ

/-- Data fields of `spcaProblem`. -/
theorem spcaProblem_def {d r N : ℕ} (A : Matrix (Fin d) (Fin N) ℝ) {μ : ℝ} (hμ : 0 < μ) :
    (spcaProblem (r := r) A hμ).M = stiefelSet d r ∧
      (spcaProblem (r := r) A hμ).f = spcaObjective A ∧
      (spcaProblem (r := r) A hμ).A = id ∧
      (spcaProblem (r := r) A hμ).h = VariationalAnalysis.charIndicator (boxSet μ) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Fenchel-duality equivalence for Sparse PCA:
$\Phi(X) = -\langle A A^\top, X X^\top \rangle + \mu \|X\|_1$. -/
theorem spcaProblem_Phi_eq {d r N : ℕ} (A : Matrix (Fin d) (Fin N) ℝ) {μ : ℝ} (hμ : 0 < μ)
    (X : EuclideanSpace ℝ (Fin d × Fin r)) :
    (spcaProblem A hμ).Phi X = spcaObjective A X + μ * ∑ p : Fin d × Fin r, |X p| := by
  rw [MinimaxProblem.Phi_eq_f_add_hConj]
  exact congrArg (spcaObjective A X + ·) (fenchelConjugate_charIndicator_boxSet hμ.le X)

/-- Exact dual domain radius of Sparse PCA: $R = \mu \sqrt{dr}$. -/
theorem spcaProblem_domRadius {d r N : ℕ} (A : Matrix (Fin d) (Fin N) ℝ) {μ : ℝ} (hμ : 0 < μ) :
    (spcaProblem (r := r) A hμ).domRadius = μ * Real.sqrt ((d * r : ℕ) : ℝ) := by
  rw [MinimaxProblem.domRadius_def, MinimaxProblem.domH_def]
  change sSup (norm '' {y : EuclideanSpace ℝ (Fin d × Fin r) |
    VariationalAnalysis.charIndicator (boxSet μ) y ≠ ⊤}) = _
  rw [VariationalAnalysis.setOf_charIndicator_ne_top, sSup_norm_boxSet hμ.le]; simp

end ApplicationSPCA

/-! ### 3. Fair Principal Component Analysis (FPCA) -/

section ApplicationFPCA

/-- Smooth coupling map $\mathcal{A}(X)_i = -\langle G_i, X X^\top \rangle$ for Fair PCA, where
$G_i = A_i A_i^\top$ is the $i$-th group covariance matrix. -/
def fpcaCoupling {d r m : ℕ} (G : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (X : EuclideanSpace ℝ (Fin d × Fin r)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun k : Fin m ↦
    -(∑ i₁ : Fin d, ∑ i₂ : Fin d, G k i₁ i₂ * ∑ j : Fin r, X (i₁, j) * X (i₂, j)))

/-- Definitional unfolding of `fpcaCoupling`. -/
theorem fpcaCoupling_def {d r m : ℕ} (G : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (X : EuclideanSpace ℝ (Fin d × Fin r)) :
    fpcaCoupling G X = WithLp.toLp 2 (fun k : Fin m ↦
      -(∑ i₁ : Fin d, ∑ i₂ : Fin d, G k i₁ i₂ * ∑ j : Fin r, X (i₁, j) * X (i₂, j))) := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `fpcaCoupling G`. -/
theorem contDiff_fpcaCoupling {d r m : ℕ} (G : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ ⊤ (fpcaCoupling (r := r) G) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun k ↦ contDiff_neg_quadForm (G k))

/-- Minimax formulation of Fair PCA (FPCA) over $\mathcal{S}(d, r)$ with $f = 0$,
$\mathcal{A}(X)_i = -\langle G_i, X X^\top \rangle$, and $h = \delta_{\Delta_m}$. -/
def fpcaProblem {d r m : ℕ} (hm : 0 < m) (G : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    MinimaxProblem (EuclideanSpace ℝ (Fin d × Fin r)) (EuclideanSpace ℝ (Fin m)) where
  M := stiefelSet d r; f := fun _ ↦ 0; A := fpcaCoupling G
  h := VariationalAnalysis.charIndicator (Optimization.stdSimplex (Fin m))
  contDiff_f := contDiff_const; contDiff_A := (contDiff_fpcaCoupling G).of_le le_top
  proper_h := have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    TauCeti.isProper_iff.mpr
      ⟨fun y ↦ VariationalAnalysis.charIndicator_ne_bot (Optimization.stdSimplex (Fin m)) y,
        Optimization.stdSimplex_nonempty.imp fun y hy ↦ by
          rw [VariationalAnalysis.charIndicator_of_mem hy]; exact EReal.zero_ne_top⟩
  convex_h := VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr
    Optimization.convex_stdSimplex
  lsc_h := VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr
    Optimization.isClosed_stdSimplex
  compact_dom_h := by
    rw [VariationalAnalysis.setOf_charIndicator_ne_top]; exact Optimization.isCompact_stdSimplex

/-- Data fields of `fpcaProblem`. -/
theorem fpcaProblem_def {d r m : ℕ} (hm : 0 < m) (G : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    (fpcaProblem (r := r) hm G).M = stiefelSet d r ∧
      (fpcaProblem (r := r) hm G).f = (fun _ ↦ 0) ∧
      (fpcaProblem (r := r) hm G).A = fpcaCoupling G ∧
      (fpcaProblem (r := r) hm G).h =
        VariationalAnalysis.charIndicator (Optimization.stdSimplex (Fin m)) := ⟨rfl, rfl, rfl, rfl⟩

/-- Minimax equivalence for Fair PCA:
$\Phi(X) = \max_{1 \le i \le m} \mathcal{A}(X)_i$. -/
theorem fpcaProblem_Phi_eq {d r m : ℕ} (hm : 0 < m) (G : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (X : EuclideanSpace ℝ (Fin d × Fin r)) :
    (fpcaProblem hm G).Phi X =
      Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun i ↦ (fpcaProblem hm G).A X i) := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [MinimaxProblem.Phi_eq_f_add_hConj]
  change 0 + (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
    (VariationalAnalysis.charIndicator (Optimization.stdSimplex (Fin m)))
    (fpcaCoupling G X)).toReal = _
  rw [zero_add, fenchelConjugate_charIndicator_stdSimplex]; rfl

/-- Exact dual domain radius of Fair PCA: $R = 1$. -/
theorem fpcaProblem_domRadius {d r m : ℕ} (hm : 0 < m) (G : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    (fpcaProblem (r := r) hm G).domRadius = 1 := by
  rw [MinimaxProblem.domRadius_def, MinimaxProblem.domH_def]
  change sSup (norm '' {y : EuclideanSpace ℝ (Fin m) |
    VariationalAnalysis.charIndicator (Optimization.stdSimplex (Fin m)) y ≠ ⊤}) = 1
  rw [VariationalAnalysis.setOf_charIndicator_ne_top]; exact sSup_norm_stdSimplex hm

end ApplicationFPCA

/-! ### 4. Sparse Spectral Clustering (SSC) -/

section ApplicationSSC

/-- The Grassmann manifold in projection-matrix representation
$\mathcal{G}(N, m) = \{X X^\top \in \mathbb{R}^{N \times N} \mid X \in \mathcal{S}(N, m)\}$. -/
def grassmannSet (N m : ℕ) : Set (EuclideanSpace ℝ (Fin N × Fin N)) :=
  {Q | ∃ X ∈ stiefelSet N m, ∀ i j : Fin N, Q (i, j) = ∑ k : Fin m, X (i, k) * X (j, k)}

/-- Definitional unfolding of `grassmannSet`. -/
theorem grassmannSet_def (N m : ℕ) :
    grassmannSet N m =
      {Q | ∃ X ∈ stiefelSet N m, ∀ i j : Fin N, Q (i, j) = ∑ k : Fin m, X (i, k) * X (j, k)} :=
  rfl

/-- Pointwise membership characterization for `grassmannSet`. -/
@[simp, grind =]
theorem mem_grassmannSet_iff {N m : ℕ} {Q : EuclideanSpace ℝ (Fin N × Fin N)} :
    Q ∈ grassmannSet N m ↔
      ∃ X ∈ stiefelSet N m, ∀ i j : Fin N, Q (i, j) = ∑ k : Fin m, X (i, k) * X (j, k) :=
  Iff.rfl

/-- Minimax formulation of Sparse Spectral Clustering (SSC) over $\mathcal{G}(N, m)$ with
$f(Q) = \langle L, Q \rangle$, $\mathcal{A} = \mathrm{id}$, and
$h = \delta_{[-\mu, \mu]^{N \times N}}$. -/
def sscProblem {N : ℕ} (L : EuclideanSpace ℝ (Fin N × Fin N)) {μ : ℝ} (hμ : 0 < μ) (m : ℕ) :
    MinimaxProblem (EuclideanSpace ℝ (Fin N × Fin N)) (EuclideanSpace ℝ (Fin N × Fin N)) where
  M := grassmannSet N m; f := fun Q ↦ ⟪L, Q⟫_ℝ; A := id
  h := VariationalAnalysis.charIndicator (boxSet μ)
  contDiff_f := (innerSL ℝ L).contDiff.of_le le_top; contDiff_A := contDiff_id
  proper_h := TauCeti.isProper_iff.mpr
    ⟨fun y ↦ VariationalAnalysis.charIndicator_ne_bot (boxSet μ) y,
      (boxSet_nonempty hμ.le).imp fun y hy ↦ by
        rw [VariationalAnalysis.charIndicator_of_mem hy]; exact EReal.zero_ne_top⟩
  convex_h := VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_boxSet μ)
  lsc_h := VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr
    (isCompact_boxSet μ).isClosed
  compact_dom_h := by rw [VariationalAnalysis.setOf_charIndicator_ne_top]; exact isCompact_boxSet μ

/-- Data fields of `sscProblem`. -/
theorem sscProblem_def {N : ℕ} (L : EuclideanSpace ℝ (Fin N × Fin N)) {μ : ℝ} (hμ : 0 < μ)
    (m : ℕ) :
    (sscProblem L hμ m).M = grassmannSet N m ∧ (sscProblem L hμ m).f = (fun Q ↦ ⟪L, Q⟫_ℝ) ∧
      (sscProblem L hμ m).A = id ∧
      (sscProblem L hμ m).h = VariationalAnalysis.charIndicator (boxSet μ) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Fenchel-duality equivalence for Sparse Spectral Clustering:
$\Phi(Q) = \langle L, Q \rangle + \mu \|Q\|_1$. -/
theorem sscProblem_Phi_eq {N : ℕ} (L : EuclideanSpace ℝ (Fin N × Fin N)) {μ : ℝ} (hμ : 0 < μ)
    (m : ℕ) (Q : EuclideanSpace ℝ (Fin N × Fin N)) :
    (sscProblem L hμ m).Phi Q = ⟪L, Q⟫_ℝ + μ * ∑ p : Fin N × Fin N, |Q p| := by
  rw [MinimaxProblem.Phi_eq_f_add_hConj]
  exact congrArg (⟪L, Q⟫_ℝ + ·) (fenchelConjugate_charIndicator_boxSet hμ.le Q)

/-- Exact dual domain radius of Sparse Spectral Clustering: $R = \mu N$. -/
theorem sscProblem_domRadius {N : ℕ} (L : EuclideanSpace ℝ (Fin N × Fin N)) {μ : ℝ} (hμ : 0 < μ)
    (m : ℕ) : (sscProblem L hμ m).domRadius = μ * (N : ℝ) := by
  rw [MinimaxProblem.domRadius_def, MinimaxProblem.domH_def]
  change sSup (norm '' {y : EuclideanSpace ℝ (Fin N × Fin N) |
    VariationalAnalysis.charIndicator (boxSet μ) y ≠ ⊤}) = _
  rw [VariationalAnalysis.setOf_charIndicator_ne_top, sSup_norm_boxSet hμ.le]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Real.sqrt_mul_self (Nat.cast_nonneg N)]

end ApplicationSSC

/-! ### 5. Curved-Manifold Joint Non-Vacuity Witness on $\mathbb{S}^2 \subset \mathbb{R}^3$ -/

section SphereSPCAWitness

/-- Anisotropic rank-1 SPCA instance on the curved unit 2-sphere
$\mathbb{S}^2 = \mathcal{S}(3, 1) \subset \mathbb{R}^3$ with $f(x) = -x_0^2$, $\mathcal{A} =
\mathrm{id}$, and $h = \delta_{[-1, 1]^3}$. -/
def sphereSPCAProblem :
    MinimaxProblem (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) where
  M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  f := fun x ↦ -(x 0) ^ 2; A := id; h := VariationalAnalysis.charIndicator (boxSet (1 : ℝ))
  contDiff_f := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).neg).of_le le_top
  contDiff_A := contDiff_id
  proper_h := TauCeti.isProper_iff.mpr
    ⟨fun y ↦ VariationalAnalysis.charIndicator_ne_bot (boxSet (1 : ℝ)) y,
      (boxSet_nonempty zero_le_one).imp fun y hy ↦ by
        rw [VariationalAnalysis.charIndicator_of_mem hy]; exact EReal.zero_ne_top⟩
  convex_h := VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_boxSet (1 : ℝ))
  lsc_h := VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr
    (isCompact_boxSet (1 : ℝ)).isClosed
  compact_dom_h := by
    rw [VariationalAnalysis.setOf_charIndicator_ne_top]; exact isCompact_boxSet (1 : ℝ)

/-- Data fields of `sphereSPCAProblem`. -/
theorem sphereSPCAProblem_def :
    sphereSPCAProblem.M = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      sphereSPCAProblem.f = (fun x ↦ -(x 0) ^ 2) ∧ sphereSPCAProblem.A = id ∧
      sphereSPCAProblem.h = VariationalAnalysis.charIndicator (boxSet (1 : ℝ)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact domain radius $R = \sqrt{3}$ of `sphereSPCAProblem`. -/
theorem sphereSPCAProblem_domRadius : sphereSPCAProblem.domRadius = Real.sqrt 3 := by
  rw [MinimaxProblem.domRadius_def, MinimaxProblem.domH_def]
  change sSup (norm '' {y : EuclideanSpace ℝ (Fin 3) |
    VariationalAnalysis.charIndicator (boxSet (1 : ℝ)) y ≠ ⊤}) = Real.sqrt 3
  rw [VariationalAnalysis.setOf_charIndicator_ne_top, sSup_norm_boxSet zero_le_one]; simp

/-- Positivity of `sphereSPCAProblem.domRadius`. -/
theorem sphereSPCAProblem_domRadius_pos : 0 < sphereSPCAProblem.domRadius := by
  rw [sphereSPCAProblem_domRadius]; exact Real.sqrt_pos.mpr (by norm_num)

/-- The origin lies in the dual effective domain `sphereSPCAProblem.domH`. -/
theorem zero_mem_sphereSPCA_domH :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ sphereSPCAProblem.domH := by
  rw [MinimaxProblem.mem_domH_iff]
  change VariationalAnalysis.charIndicator (boxSet (1 : ℝ)) 0 ≠ ⊤
  rw [VariationalAnalysis.charIndicator_of_mem (fun _ ↦ by simp)]; exact EReal.zero_ne_top

private theorem hasGradientAt_sphereSPCA_f (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt sphereSPCAProblem.f
      ((-2 * x 0) • EuclideanSpace.single (0 : Fin 3) 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ -(y 0) ^ 2)
      (-(x 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        x 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) x := by
    simpa only [sq] using (hproj.fun_mul hproj).fun_neg
  rw [show InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
      ((-2 * x 0) • EuclideanSpace.single (0 : Fin 3) 1) =
      -(x 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
        x 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) by
    ext v; simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      EuclideanSpace.inner_single_left, map_one, one_mul, neg_apply, add_apply, smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul]; ring]
  exact hsq

/-- Smoothness assumptions for `sphereSPCAProblem` with $L_f = 2$, $L_{\mathcal{A}}^0 = 1$,
$L_{\mathcal{A}}^1 = 0$, and $\rho_{\mathcal{A}} = 1$. -/
def sphereSPCASmoothness : SmoothnessAssumptions sphereSPCAProblem where
  Lf := 2; Lf_nonneg := by norm_num
  f_descent := fun x _ x' _ ↦ by
    rw [(hasGradientAt_sphereSPCA_f x).gradient, real_inner_smul_left,
      EuclideanSpace.inner_single_left, map_one, one_mul]
    change -(x' 0) ^ 2 ≤ -(x 0) ^ 2 + (-2 * x 0) * (x' 0 - x 0) + (2 / 2) * ‖x' - x‖ ^ 2
    nlinarith [sq_nonneg (x' 0 - x 0), sq_nonneg ‖x' - x‖]
  LA0 := 1; LA0_nonneg := by norm_num
  A_lipschitz := fun x _ x' _ ↦ by simp [sphereSPCAProblem]
  LA1 := 0; LA1_nonneg := le_rfl
  fderiv_A_lipschitz := fun x _ x' _ ↦ by
    change ‖fderiv ℝ (id : EuclideanSpace ℝ (Fin 3) → _) x -
      fderiv ℝ (id : EuclideanSpace ℝ (Fin 3) → _) x'‖ ≤ 0 * ‖x - x'‖; simp
  bddAbove_norm_fderiv_A := ⟨1, by
    rintro _ ⟨x, -, rfl⟩; change ‖fderiv ℝ (id : EuclideanSpace ℝ (Fin 3) → _) x‖ ≤ 1; simp⟩

/-- Smoothness constants of `sphereSPCASmoothness`. -/
theorem sphereSPCASmoothness_def :
    sphereSPCASmoothness.Lf = 2 ∧ sphereSPCASmoothness.LA0 = 1 ∧
      sphereSPCASmoothness.LA1 = 0 := ⟨rfl, rfl, rfl⟩

/-- Exact Jacobian norm supremum $\rho_{\mathcal{A}} = 1$ for `sphereSPCASmoothness`. -/
theorem sphereSPCASmoothness_rhoA : sphereSPCASmoothness.rhoA = 1 := by
  rw [SmoothnessAssumptions.rhoA_def]
  have he0 : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ sphereSPCAProblem.M := by
    simp [sphereSPCAProblem]
  have himg : ((fun x ↦ ‖fderiv ℝ sphereSPCAProblem.A x‖) '' convexHull ℝ sphereSPCAProblem.M) =
      {1} := by
    ext r; simp only [mem_image, mem_singleton_iff]
    refine ⟨by rintro ⟨x, -, rfl⟩; change ‖fderiv ℝ (id : EuclideanSpace ℝ (Fin 3) → _) x‖ = 1
               simp,
      by rintro rfl; exact ⟨EuclideanSpace.single 0 1, subset_convexHull ℝ _ he0, by
        change ‖fderiv ℝ (id : EuclideanSpace ℝ (Fin 3) → _) _‖ = 1; simp⟩⟩
  rw [himg, csSup_singleton]

/-- Non-stationary initial point $x_1 = \frac{1}{\sqrt{2}}(e_0 + e_1) \in \mathbb{S}^2$. -/
def sphereSPCAInit : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt 2)⁻¹ • EuclideanSpace.single 0 1 + (Real.sqrt 2)⁻¹ • EuclideanSpace.single 1 1

/-- Definitional unfolding of `sphereSPCAInit`. -/
theorem sphereSPCAInit_def :
    sphereSPCAInit =
      (Real.sqrt 2)⁻¹ • EuclideanSpace.single 0 1 + (Real.sqrt 2)⁻¹ • EuclideanSpace.single 1 1 :=
  rfl

/-- Feasibility of `sphereSPCAInit ∈ sphereSPCAProblem.M`. -/
theorem sphereSPCAInit_mem : sphereSPCAInit ∈ sphereSPCAProblem.M := by
  change sphereSPCAInit ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 3, ‖sphereSPCAInit i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_three]
    simp only [sphereSPCAInit_def, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
    norm_num
  rw [hsum, Real.sqrt_one]

/-- Non-stationarity of `sphereSPCAInit`: $\mathrm{grad}\,f(x_1) \ne 0$ on $\mathbb{S}^2$. -/
theorem sphereSPCAInit_rgrad_ne_zero :
    Optimization.embeddedRGrad sphereSPCAProblem.M sphereSPCAProblem.f sphereSPCAInit ≠ 0 := by
  intro h0
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1
  have hv_tan : v ∈ Optimization.embeddedTangentSubspace sphereSPCAProblem.M sphereSPCAInit := by
    rw [show sphereSPCAProblem.M = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 from rfl,
      Optimization.embeddedTangentSubspace_unitSphere sphereSPCAInit_mem]
    simp only [v, sphereSPCAInit_def, inner_sub_right, inner_add_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul]
    norm_num
  have hinner := Optimization.inner_embeddedRGrad (f := sphereSPCAProblem.f) hv_tan
  rw [h0, inner_zero_left, (hasGradientAt_sphereSPCA_f sphereSPCAInit).gradient] at hinner
  simp only [v, sphereSPCAInit_def, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul, real_inner_smul_left, inner_sub_right, EuclideanSpace.inner_single_left,
    map_one, one_mul] at hinner
  norm_num at hinner

/-- `sphereSPCAProblem.M` ($\mathbb{S}^2$) is a smooth 2-dimensional embedded submanifold of
$\mathbb{R}^3$. -/
theorem sphereSPCAProblem_isEmbeddedSubmanifold :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ⊤ 2 sphereSPCAProblem.M :=
  Optimization.exists_nontrivial_embeddedRetraction_witness.1

/-- Lower boundedness of $\Phi$ on $\mathbb{S}^2$ for `sphereSPCAProblem`. -/
theorem sphereSPCAProblem_bddBelow :
    BddBelow (sphereSPCAProblem.Phi '' sphereSPCAProblem.M) :=
  ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).image
    sphereSPCAProblem.continuous_Phi).bddBelow

/-- Compactness of every primal sublevel set on $\mathbb{S}^2$ for `sphereSPCAProblem`. -/
theorem sphereSPCAProblem_isCompact_levelSet (x1 : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    IsCompact (sphereSPCAProblem.levelSet x1 u) :=
  (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).inter_right
    (isClosed_le sphereSPCAProblem.continuous_Phi continuous_const)

/-- `Optimization.sphereNormalizeRetraction` is a $C^2$ embedded retraction on every level set of
$\mathbb{S}^2$ with radius $\varrho = 1$ for `sphereSPCAProblem`. -/
theorem sphereSPCAProblem_isEmbeddedRetractionOn (x1 : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    Optimization.IsEmbeddedRetractionOn sphereSPCAProblem.M (sphereSPCAProblem.levelSet x1 u) 1
      Optimization.sphereNormalizeRetraction := by
  have hR := Optimization.isEmbeddedRetractionOn_sphereNormalizeRetraction
    (E := EuclideanSpace ℝ (Fin 3)) 1
  have hsub := sphereSPCAProblem.levelSet_subset_M x1 u
  obtain ⟨W, hW_open, hW_sub, hW_cd⟩ := hR.exists_open_contDiff
  exact ⟨fun _ _ hp ↦ hR.mem_manifold ⟨hsub hp.1, hp.2.1, hp.2.2⟩,
    fun _ hx ↦ hR.retr_zero (hsub hx), fun _ _ hx hv ↦ hR.hasDerivAt_zero (hsub hx) hv,
    ⟨W, hW_open, fun _ hp ↦ hW_sub ⟨hsub hp.1, hp.2.1, hp.2.2⟩, hW_cd⟩⟩

/-- Chosen Euclidean metric projection onto $\mathbb{S}^2$. -/
def sphereProj (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).isProximinal
    ⟨sphereSPCAInit, sphereSPCAInit_mem⟩ z).choose

/-- Definitional unfolding of `sphereProj`. -/
theorem sphereProj_def (z : EuclideanSpace ℝ (Fin 3)) :
    sphereProj z = ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).isProximinal
      ⟨sphereSPCAInit, sphereSPCAInit_mem⟩ z).choose := rfl

/-- `sphereProj z` belongs to `NormedSpace.metricProjSet sphereSPCAProblem.M z`. -/
theorem sphereProj_mem_metricProjSet (z : EuclideanSpace ℝ (Fin 3)) :
    sphereProj z ∈ NormedSpace.metricProjSet sphereSPCAProblem.M z :=
  ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).isProximinal
    ⟨sphereSPCAInit, sphereSPCAInit_mem⟩ z).choose_spec

/-- Recursive primal–dual trajectory of RADA-PGD ($T_k = 1$, $\beta_k = k^{-2}$) on
`sphereSPCAProblem`. -/
def spherePGDState (lam : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  | 0 => (sphereSPCAInit, 0)
  | 1 => (sphereSPCAInit, 0)
  | k + 2 =>
    let p := spherePGDState lam (k + 1)
    let bk : ℝ := 1 / (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))
    let ell : ℝ := sphereSPCAProblem.ellK sphereSPCASmoothness lam bk
    let xNext := sphereProj (p.1 - ell⁻¹ • gradient (sphereSPCAProblem.PhiK lam bk p.2) p.1)
    (xNext, sphereSPCAProblem.yUpdate lam bk p.2 xNext)

/-- Definitional step identity of `spherePGDState`. -/
theorem spherePGDState_def (lam : ℝ) (k : ℕ) :
    spherePGDState lam (k + 2) =
      let p := spherePGDState lam (k + 1)
      let bk : ℝ := 1 / (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))
      let ell : ℝ := sphereSPCAProblem.ellK sphereSPCASmoothness lam bk
      let xNext := sphereProj (p.1 - ell⁻¹ • gradient (sphereSPCAProblem.PhiK lam bk p.2) p.1)
      (xNext, sphereSPCAProblem.yUpdate lam bk p.2 xNext) := rfl

/-- Concrete RADA-PGD sequence on `sphereSPCAProblem` starting at `sphereSPCAInit` with
$\lambda = \varepsilon / (2 \sqrt{3})$, $\beta_1 = 1$, $\rho = 2$, and $T_k \equiv 1$. -/
def sphereSPCAPGDSequence {ε : ℝ} (hε : 0 < ε) :
    RADAPGDSequence sphereSPCAProblem sphereSPCASmoothness where
  lam := ε / (2 * Real.sqrt 3); beta1 := 1; rho := 2; TBar := 1; T := fun _ ↦ 1
  x := fun k ↦ (spherePGDState (ε / (2 * Real.sqrt 3)) k).1
  xInner := fun k t ↦
    if t ≤ 1 then (spherePGDState (ε / (2 * Real.sqrt 3)) k).1
    else (spherePGDState (ε / (2 * Real.sqrt 3)) (k + 1)).1
  y := fun k ↦ (spherePGDState (ε / (2 * Real.sqrt 3)) k).2
  beta := fun k ↦ 1 / ((k : ℝ) ^ (2 : ℝ))
  lam_pos := div_pos hε (by positivity); beta1_nonneg := zero_le_one; one_lt_rho := by norm_num
  T_bounds := fun _ _ ↦ ⟨le_rfl, le_rfl⟩; x1_mem := sphereSPCAInit_mem
  y1_mem := zero_mem_sphereSPCA_domH; beta_one := by simp
  ellK_one_pos := by
    rw [MinimaxProblem.ellK_def, sphereSPCASmoothness_rhoA]
    have hlam : 0 < ε / (2 * Real.sqrt 3) := div_pos hε (by positivity)
    have hdiv : 0 < 1 * 1 / (ε / (2 * Real.sqrt 3) + 1) := by positivity
    change 0 < 2 + sphereSPCAProblem.domRadius * 0 + 1 * 1 / (ε / (2 * Real.sqrt 3) + 1)
    linarith
  xInner_one := fun _ _ ↦ by simp
  xInner_step := fun k hk t ht1 ht2 ↦ by
    obtain rfl : t = 1 := le_antisymm ht2 ht1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.reduceLeDiff, ↓reduceIte, le_refl, spherePGDState]
    exact sphereProj_mem_metricProjSet _
  x_succ := fun _ _ ↦ by simp
  y_step := fun k hk ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl
  beta_step_nonneg := fun _ _ ↦ (by positivity); beta_step_le := fun _ _ ↦ by simp

/-- Parameter summary for `sphereSPCAPGDSequence`. -/
theorem sphereSPCAPGDSequence_def {ε : ℝ} (hε : 0 < ε) :
    (sphereSPCAPGDSequence hε).lam = ε / (2 * sphereSPCAProblem.domRadius) ∧
      (sphereSPCAPGDSequence hε).x 1 = sphereSPCAInit ∧
      (sphereSPCAPGDSequence hε).beta1 = 1 :=
  ⟨by rw [sphereSPCAProblem_domRadius]; rfl, rfl, rfl⟩

/-- Minimal Armijo backtracking step existence on $\mathbb{S}^2$ for `sphereSPCAProblem`. -/
theorem sphereSPCA_exists_min_armijo {lam : ℝ} (hlam : 0 < lam) {k : ℕ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ sphereSPCAProblem.M)
    (y : EuclideanSpace ℝ (Fin 3)) :
    let bk : ℝ := 1 / ((k : ℝ) ^ (2 : ℝ))
    let g := Optimization.embeddedRGrad sphereSPCAProblem.M (sphereSPCAProblem.PhiK lam bk y) x
    let ζ := clampedStepsize (1 / 2) 1 1 ‖g‖
    ∃ jHat : ℕ,
      (sphereSPCAProblem.PhiK lam bk y
          (Optimization.sphereNormalizeRetraction x (-(ζ * (1 / 2 : ℝ) ^ jHat) • g)) -
        sphereSPCAProblem.PhiK lam bk y x ≤
        -(1 / 2 : ℝ) * (ζ * (1 / 2 : ℝ) ^ jHat) * ‖g‖ ^ 2 + 0) ∧
      ∀ j : ℕ, j < jHat → ¬ (sphereSPCAProblem.PhiK lam bk y
          (Optimization.sphereNormalizeRetraction x (-(ζ * (1 / 2 : ℝ) ^ j) • g)) -
        sphereSPCAProblem.PhiK lam bk y x ≤
        -(1 / 2 : ℝ) * (ζ * (1 / 2 : ℝ) ^ j) * ‖g‖ ^ 2 + 0) := by
  intro bk g ζ
  have hR := Optimization.isEmbeddedRetractionOn_sphereNormalizeRetraction
    (E := EuclideanSpace ℝ (Fin 3)) 1
  obtain ⟨α₁, α₂, -, -, hR_bds⟩ := hR.exists_retraction_bounds le_top
    sphereSPCAProblem_isEmbeddedSubmanifold Subset.rfl (isCompact_sphere 0 1)
  have hbk : 0 ≤ bk := by positivity
  have hcl := clampedStepsize_bounds (ζMin := 1 / 2) (ζMax := 1) (ζBB := 1)
    (by norm_num) one_pos (norm_nonneg g)
  exact exists_min_armijo_step sphereSPCASmoothness (by linarith) Subset.rfl
    hR.mem_manifold hR_bds y hx (by norm_num) (by norm_num) (by norm_num) le_rfl hcl.2.2 hcl.1

/-- Minimal Armijo exponent chosen at `(lam, k, x, y)` along the RADA-RGD run on $\mathbb{S}^2$. -/
def sphereRGDJ (lam : ℝ) (k : ℕ) (x y : EuclideanSpace ℝ (Fin 3)) : ℕ := by
  classical
  exact if h : 0 < lam ∧ x ∈ sphereSPCAProblem.M then
    (sphereSPCA_exists_min_armijo (k := k) h.1 h.2 y).choose
  else 0

/-- Definitional unfolding of `sphereRGDJ`. -/
theorem sphereRGDJ_def (lam : ℝ) (k : ℕ) (x y : EuclideanSpace ℝ (Fin 3)) :
    sphereRGDJ lam k x y = by
      classical
      exact if h : 0 < lam ∧ x ∈ sphereSPCAProblem.M then
        (sphereSPCA_exists_min_armijo (k := k) h.1 h.2 y).choose
      else 0 := rfl

private theorem sphereRGDJ_eq_choose {lam : ℝ} (hlam : 0 < lam) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ sphereSPCAProblem.M) (y : EuclideanSpace ℝ (Fin 3)) :
    sphereRGDJ lam k x y = (sphereSPCA_exists_min_armijo (k := k) hlam hx y).choose := by
  classical
  rw [sphereRGDJ_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hlam, hx⟩ h

/-- Recursive primal–dual trajectory of RADA-RGD ($T_k = 1$, $\beta_k = k^{-2}$, $\nu_k = 0$)
on `sphereSPCAProblem`. -/
def sphereRGDState (lam : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  | 0 => (sphereSPCAInit, 0)
  | 1 => (sphereSPCAInit, 0)
  | k + 2 =>
    let p := sphereRGDState lam (k + 1)
    let bk : ℝ := 1 / (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))
    let g := Optimization.embeddedRGrad sphereSPCAProblem.M (sphereSPCAProblem.PhiK lam bk p.2) p.1
    let ζ := clampedStepsize (1 / 2) 1 1 ‖g‖
    let j := sphereRGDJ lam (k + 1) p.1 p.2
    let xNext := Optimization.sphereNormalizeRetraction p.1 (-(ζ * (1 / 2 : ℝ) ^ j) • g)
    (xNext, sphereSPCAProblem.yUpdate lam bk p.2 xNext)

/-- Definitional step identity of `sphereRGDState`. -/
theorem sphereRGDState_def (lam : ℝ) (k : ℕ) :
    sphereRGDState lam (k + 2) =
      let p := sphereRGDState lam (k + 1)
      let bk : ℝ := 1 / (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))
      let g := Optimization.embeddedRGrad sphereSPCAProblem.M
        (sphereSPCAProblem.PhiK lam bk p.2) p.1
      let ζ := clampedStepsize (1 / 2) 1 1 ‖g‖
      let j := sphereRGDJ lam (k + 1) p.1 p.2
      let xNext := Optimization.sphereNormalizeRetraction p.1 (-(ζ * (1 / 2 : ℝ) ^ j) • g)
      (xNext, sphereSPCAProblem.yUpdate lam bk p.2 xNext) := rfl

private theorem sphereRGDState_mem (lam : ℝ) :
    ∀ k : ℕ, 1 ≤ k → (sphereRGDState lam k).1 ∈ sphereSPCAProblem.M := by
  intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => exact sphereSPCAInit_mem
  | succ m ih =>
    have hR := Optimization.isEmbeddedRetractionOn_sphereNormalizeRetraction
      (E := EuclideanSpace ℝ (Fin 3)) 1
    set p := sphereRGDState lam (m + 1)
    set g := Optimization.embeddedRGrad sphereSPCAProblem.M
      (sphereSPCAProblem.PhiK lam (1 / (((m + 1 : ℕ) : ℝ) ^ (2 : ℝ))) p.2) p.1
    set ζ := clampedStepsize (1 / 2) 1 1 ‖g‖
    set j := sphereRGDJ lam (m + 1) p.1 p.2
    have hcl := clampedStepsize_bounds (ζMin := 1 / 2) (ζMax := 1) (ζBB := 1)
      (by norm_num) one_pos (norm_nonneg g)
    have hstep_nn : 0 ≤ ζ * (1 / 2 : ℝ) ^ j := mul_nonneg hcl.2.2.le (pow_nonneg (by norm_num) j)
    refine hR.mem_manifold
      ⟨ih (by omega), Submodule.smul_mem _ _ (Optimization.embeddedRGrad_mem _ _ _), ?_⟩
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hstep_nn]
    calc ζ * (1 / 2 : ℝ) ^ j * ‖g‖ = (1 / 2 : ℝ) ^ j * (ζ * ‖g‖) := by ring
      _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) hcl.1
          (mul_nonneg hcl.2.2.le (norm_nonneg g)) zero_le_one
      _ = 1 := one_mul 1

/-- Concrete RADA-RGD sequence on `sphereSPCAProblem` using
`Optimization.sphereNormalizeRetraction`, starting at `sphereSPCAInit` with
$\lambda = \varepsilon / (2 \sqrt{3})$, $\beta_1 = 1$, $\rho = 2$, $\zeta_{\min} = 1/2$,
$\zeta_{\max} = 1$, $\eta = 1/2$, $c_1 = 1/2$, $T_k \equiv 1$, and $\nu_k \equiv 0$. -/
def sphereSPCARGDSequence {ε : ℝ} (hε : 0 < ε) :
    RADARGDSequence sphereSPCAProblem sphereSPCASmoothness
      Optimization.sphereNormalizeRetraction where
  lam := ε / (2 * Real.sqrt 3); beta1 := 1; rho := 2
  ζMin := 1 / 2; ζMax := 1; η := 1 / 2; c1 := 1 / 2; TBar := 1; T := fun _ ↦ 1
  x := fun k ↦ (sphereRGDState (ε / (2 * Real.sqrt 3)) k).1
  y := fun k ↦ (sphereRGDState (ε / (2 * Real.sqrt 3)) k).2
  beta := fun k ↦ 1 / ((k : ℝ) ^ (2 : ℝ)); nu := fun _ ↦ 0
  xInner := fun k t ↦
    if t ≤ 1 then (sphereRGDState (ε / (2 * Real.sqrt 3)) k).1
    else (sphereRGDState (ε / (2 * Real.sqrt 3)) (k + 1)).1
  ζ := fun k _ ↦
    clampedStepsize (1 / 2) 1 1 ‖Optimization.embeddedRGrad sphereSPCAProblem.M
      (sphereSPCAProblem.PhiK (ε / (2 * Real.sqrt 3)) (1 / ((k : ℝ) ^ (2 : ℝ)))
        (sphereRGDState (ε / (2 * Real.sqrt 3)) k).2)
      (sphereRGDState (ε / (2 * Real.sqrt 3)) k).1‖
  jStep := fun k _ ↦
    sphereRGDJ (ε / (2 * Real.sqrt 3)) k
      (sphereRGDState (ε / (2 * Real.sqrt 3)) k).1 (sphereRGDState (ε / (2 * Real.sqrt 3)) k).2
  lam_pos := div_pos hε (by positivity); beta1_nonneg := zero_le_one; one_lt_rho := by norm_num
  ζMin_pos := (by norm_num); ζMax_pos := one_pos; η_pos := (by norm_num); η_lt_one := by norm_num
  c1_pos := (by norm_num); c1_lt_one := (by norm_num); TBar_pos := le_rfl
  T_ge_one := fun _ _ ↦ le_rfl; T_le_TBar := fun _ _ ↦ le_rfl
  nu_nonneg := fun _ _ ↦ le_rfl; summable_nu := summable_zero
  x1_mem := sphereSPCAInit_mem; y1_mem := zero_mem_sphereSPCA_domH; beta_one := by simp
  y_step := fun k hk ↦ by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl
  beta_step_nonneg := fun _ _ ↦ (by positivity); beta_step_le := fun _ _ ↦ by simp
  xInner_one := fun _ _ ↦ (by simp); x_succ_eq := fun _ _ ↦ by simp
  ζ_pos := fun _ _ _ _ _ ↦ (clampedStepsize_bounds (by norm_num) one_pos (norm_nonneg _)).2.2
  ζ_mul_rgrad_le := fun _ t _ ht1 ht2 ↦ by
    obtain rfl : t = 1 := le_antisymm ht2 ht1
    simpa only [le_refl, ↓reduceIte] using
      (clampedStepsize_bounds (ζMin := 1 / 2) (ζMax := 1) (ζBB := 1)
        (by norm_num) one_pos (norm_nonneg _)).1
  ζ_ge_min := fun _ t _ ht1 ht2 hg ↦ by
    obtain rfl : t = 1 := le_antisymm ht2 ht1
    simp only [le_refl, ↓reduceIte] at hg ⊢
    exact (clampedStepsize_bounds (by norm_num) one_pos (norm_nonneg _)).2.1 hg
  armijo_holds := fun k t hk ht1 ht2 ↦ by
    obtain rfl : t = 1 := le_antisymm ht2 ht1
    have hlam : 0 < ε / (2 * Real.sqrt 3) := div_pos hε (by positivity)
    have hxk := sphereRGDState_mem (ε / (2 * Real.sqrt 3)) k hk
    have hspec := (sphereSPCA_exists_min_armijo (k := k) hlam hxk
      (sphereRGDState (ε / (2 * Real.sqrt 3)) k).2).choose_spec
    have hj := sphereRGDJ_eq_choose hlam k hxk (sphereRGDState (ε / (2 * Real.sqrt 3)) k).2
    simpa only [le_refl, ↓reduceIte, zero_div, hj] using hspec.1
  armijo_min := fun k t j hk ht1 ht2 hjlt ↦ by
    obtain rfl : t = 1 := le_antisymm ht2 ht1
    have hlam : 0 < ε / (2 * Real.sqrt 3) := div_pos hε (by positivity)
    have hxk := sphereRGDState_mem (ε / (2 * Real.sqrt 3)) k hk
    have hspec := (sphereSPCA_exists_min_armijo (k := k) hlam hxk
      (sphereRGDState (ε / (2 * Real.sqrt 3)) k).2).choose_spec
    have hj := sphereRGDJ_eq_choose hlam k hxk (sphereRGDState (ε / (2 * Real.sqrt 3)) k).2
    rw [hj] at hjlt; simpa only [le_refl, ↓reduceIte, zero_div] using hspec.2 j hjlt
  xInner_step := fun k t hk ht1 ht2 ↦ by
    obtain rfl : t = 1 := le_antisymm ht2 ht1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp [sphereRGDState]

/-- Parameter summary for `sphereSPCARGDSequence`. -/
theorem sphereSPCARGDSequence_def {ε : ℝ} (hε : 0 < ε) :
    (sphereSPCARGDSequence hε).lam = ε / (2 * sphereSPCAProblem.domRadius) ∧
      (sphereSPCARGDSequence hε).x 1 = sphereSPCAInit ∧
      (sphereSPCARGDSequence hε).beta1 = 1 ∧ (sphereSPCARGDSequence hε).ζMax = 1 :=
  ⟨by rw [sphereSPCAProblem_domRadius]; rfl, rfl, rfl, rfl⟩

/-- Curved-manifold joint non-vacuity witness on $\mathbb{S}^2 \subset \mathbb{R}^3$:
`sphereSPCAProblem` jointly satisfies all standing hypotheses (smooth 2-manifold $\mathbb{S}^2$,
lower boundedness, compact sublevel sets, smoothness, embedded retraction, positive domain radius
$R = \sqrt{3}$, and non-stationary starting point `sphereSPCAInit`), and both
`theorem_complexity_rada_pgd` and `theorem_complexity_rada_rgd` produce genuine $\varepsilon$-RGS
and $\varepsilon$-ROS iterates on $\mathbb{S}^2$ for every $\varepsilon > 0$. -/
theorem sphereSPCAWitness :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ⊤ 2 sphereSPCAProblem.M ∧
      BddBelow (sphereSPCAProblem.Phi '' sphereSPCAProblem.M) ∧
      (∀ x1 u, IsCompact (sphereSPCAProblem.levelSet x1 u)) ∧
      (∀ x1 u, Optimization.IsEmbeddedRetractionOn sphereSPCAProblem.M
        (sphereSPCAProblem.levelSet x1 u) 1 Optimization.sphereNormalizeRetraction) ∧
      sphereSPCAProblem.domRadius = Real.sqrt 3 ∧
      sphereSPCAInit ∈ sphereSPCAProblem.M ∧
      Optimization.embeddedRGrad sphereSPCAProblem.M sphereSPCAProblem.f sphereSPCAInit ≠ 0 ∧
      (∀ {ε : ℝ} (hε : 0 < ε), ∃ kHat : ℕ, 1 ≤ kHat ∧
        sphereSPCAProblem.IsEpsRGS ε
          ((sphereSPCAPGDSequence hε).x kHat) ((sphereSPCAPGDSequence hε).yHalf kHat) ∧
        sphereSPCAProblem.IsEpsROS ε ((sphereSPCAPGDSequence hε).x kHat)) ∧
      (∀ {ε : ℝ} (hε : 0 < ε), ∃ kHat : ℕ, 1 ≤ kHat ∧
        sphereSPCAProblem.IsEpsRGS ε
          ((sphereSPCARGDSequence hε).x kHat) ((sphereSPCARGDSequence hε).yHalf kHat) ∧
        sphereSPCAProblem.IsEpsROS ε ((sphereSPCARGDSequence hε).x kHat)) := by
  refine ⟨sphereSPCAProblem_isEmbeddedSubmanifold, sphereSPCAProblem_bddBelow,
    sphereSPCAProblem_isCompact_levelSet, sphereSPCAProblem_isEmbeddedRetractionOn,
    sphereSPCAProblem_domRadius, sphereSPCAInit_mem, sphereSPCAInit_rgrad_ne_zero, ?_, ?_⟩
  · intro ε hε
    let S := sphereSPCAPGDSequence hε
    obtain ⟨kHat, hk_lo, -, hrgs, hros⟩ := theorem_complexity_rada_pgd S le_top
      sphereSPCAProblem_isEmbeddedSubmanifold sphereSPCAProblem_bddBelow
      (sphereSPCAProblem_isCompact_levelSet _ _) one_pos
      (sphereSPCAProblem_isEmbeddedRetractionOn (S.x 1) S.upsilonPGD) hε
      sphereSPCAProblem_domRadius_pos (sphereSPCAPGDSequence_def hε).1
    exact ⟨kHat, (le_max_right _ _).trans hk_lo, hrgs, hros⟩
  · intro ε hε
    let S := sphereSPCARGDSequence hε
    have hΩ : IsCompact S.omega := sphereSPCAProblem_isCompact_levelSet _ _
    have hrhoR : 0 < sphereSPCASmoothness.rhoA * sphereSPCAProblem.domRadius := by
      rw [sphereSPCASmoothness_rhoA, one_mul]; exact sphereSPCAProblem_domRadius_pos
    have hrhoPhi : 0 < sphereSPCAProblem.rhoPhi sphereSPCASmoothness S.omega :=
      rhoPhi_pos_of_rhoA_pos_or_exists_gradient_ne_zero sphereSPCASmoothness
        (sphereSPCAProblem.levelSet_subset_M _ _) hΩ (Or.inl hrhoR)
    obtain ⟨-, -, -, -, -, kHat, hk_lo, -, hrgs, hros⟩ := theorem_complexity_rada_rgd S le_top
      sphereSPCAProblem_isEmbeddedSubmanifold sphereSPCAProblem_bddBelow hΩ
      (sphereSPCAProblem_isEmbeddedRetractionOn (S.x 1) S.upsilonRGD)
      (sphereSPCARGDSequence_def hε).2.2.2.le (Or.inr hrhoR) hrhoPhi hε
      sphereSPCAProblem_domRadius_pos (sphereSPCARGDSequence_def hε).1
    exact ⟨kHat, (le_max_right _ _).trans hk_lo, hrgs, hros⟩

/-- Negative dual-stationarity check on $\mathbb{S}^2 \subset \mathbb{R}^3$: at `x = e₂` and
`y = -e₂`, primal feasibility, dual feasibility, and zero primal Riemannian gradient all hold,
`y` is a global dual minimizer of `y' ↦ F(e₂, y')` on `dom h`, and `IsEpsRGS ε e₂ (-e₂)` fails
for every `ε < 1`. -/
theorem not_isEpsRGS_sphereSPCA_dualMin :
    let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    e2 ∈ sphereSPCAProblem.M ∧ -e2 ∈ sphereSPCAProblem.domH ∧
      sphereSPCAProblem.rgradXF e2 (-e2) = 0 ∧
      (∀ y ∈ sphereSPCAProblem.domH,
        sphereSPCAProblem.F e2 (-e2) ≤ sphereSPCAProblem.F e2 y) ∧
      sphereSPCAProblem.F e2 (-e2) < sphereSPCAProblem.F e2 e2 ∧
      ∀ {ε : ℝ}, ε < 1 → ¬ sphereSPCAProblem.IsEpsRGS ε e2 (-e2) := by
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have he2_mem : e2 ∈ sphereSPCAProblem.M := by
    change e2 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    simp [e2]
  have hdom_iff : ∀ y : EuclideanSpace ℝ (Fin 3),
      y ∈ sphereSPCAProblem.domH ↔ y ∈ boxSet (1 : ℝ) := fun y ↦ by
    rw [MinimaxProblem.mem_domH_iff]
    change VariationalAnalysis.charIndicator (boxSet (1 : ℝ)) y ≠ ⊤ ↔ y ∈ boxSet (1 : ℝ)
    exact (Set.ext_iff.mp (VariationalAnalysis.setOf_charIndicator_ne_top (boxSet (1 : ℝ))) y)
  have he2_dom : e2 ∈ sphereSPCAProblem.domH :=
    (hdom_iff e2).mpr fun i ↦ by
      simp only [e2, PiLp.single_apply]; split_ifs <;> norm_num
  have hneg_dom : -e2 ∈ sphereSPCAProblem.domH :=
    (hdom_iff (-e2)).mpr fun i ↦ by
      simp only [e2, PiLp.neg_apply, abs_neg, PiLp.single_apply]; split_ifs <;> norm_num
  have hrgrad : sphereSPCAProblem.rgradXF e2 (-e2) = 0 := by
    rw [MinimaxProblem.rgradXF_eq]
    have hgrad_f : gradient sphereSPCAProblem.f e2 = 0 := by
      rw [(hasGradientAt_sphereSPCA_f e2).gradient]
      have h0 : e2 0 = 0 := by simp [e2]
      simp [h0]
    have hrg_f : Optimization.embeddedRGrad sphereSPCAProblem.M sphereSPCAProblem.f e2 = 0 := by
      rw [Optimization.embeddedRGrad_def, hgrad_f, map_zero]
    have hadj : (fderiv ℝ sphereSPCAProblem.A e2).adjoint (-e2) = -e2 := by
      change (fderiv ℝ (id : EuclideanSpace ℝ (Fin 3) → _) e2).adjoint (-e2) = -e2
      rw [fderiv_id, ContinuousLinearMap.adjoint_id]; rfl
    have hproj : (Optimization.embeddedTangentSubspace sphereSPCAProblem.M e2).starProjection
        (-e2) = 0 := by
      set p := (Optimization.embeddedTangentSubspace sphereSPCAProblem.M e2).starProjection (-e2)
      have hp_mem : p ∈ Optimization.embeddedTangentSubspace sphereSPCAProblem.M e2 :=
        Submodule.starProjection_apply_mem _ _
      have hsq : ‖p‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, show ⟪p, p⟫_ℝ = ⟪-e2, p⟫_ℝ by
          dsimp only [p]
          rw [Submodule.inner_starProjection_left_eq_right,
            Submodule.starProjection_eq_self_iff.mpr hp_mem],
          inner_neg_left, (Optimization.embeddedTangentSubspace_unitSphere he2_mem p).mp hp_mem,
          neg_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [hrg_f, hadj, hproj, add_zero]
  have hF_eval : ∀ y ∈ sphereSPCAProblem.domH, sphereSPCAProblem.F e2 y = y 2 := fun y hy ↦ by
    rw [MinimaxProblem.F_def]
    have hf0 : sphereSPCAProblem.f e2 = 0 := by
      change -(e2 0) ^ 2 = 0; simp [e2]
    have hh0 : (sphereSPCAProblem.h y).toReal = 0 := by
      change (VariationalAnalysis.charIndicator (boxSet (1 : ℝ)) y).toReal = 0
      rw [VariationalAnalysis.charIndicator_of_mem ((hdom_iff y).mp hy)]; rfl
    have hinn : ⟪sphereSPCAProblem.A e2, y⟫_ℝ = y 2 := by
      change ⟪e2, y⟫_ℝ = y 2
      simp [e2, EuclideanSpace.inner_single_left]
    rw [hf0, hinn, hh0, zero_add, sub_zero]
  have hdual_min : ∀ y ∈ sphereSPCAProblem.domH,
      sphereSPCAProblem.F e2 (-e2) ≤ sphereSPCAProblem.F e2 y := fun y hy ↦ by
    rw [hF_eval (-e2) hneg_dom, hF_eval y hy]
    have hy2 : |y 2| ≤ 1 := (hdom_iff y).mp hy 2
    have hneg2 : (-e2) 2 = -1 := by simp [e2]
    rw [hneg2]; linarith [(abs_le.mp hy2).1]
  have hstrict : sphereSPCAProblem.F e2 (-e2) < sphereSPCAProblem.F e2 e2 := by
    rw [hF_eval (-e2) hneg_dom, hF_eval e2 he2_dom]
    simp [e2]
  have hprox0 : sphereSPCAProblem.proxH 1 0 = 0 := by
    have hsm := sphereSPCAProblem.strong_maximality_proxH_step one_pos
      (0 : EuclideanSpace ℝ (Fin 3)) zero_mem_sphereSPCA_domH
    have hA0 : (0 : EuclideanSpace ℝ (Fin 3)) + (1 : ℝ) • sphereSPCAProblem.A 0 = 0 := by
      change (0 : EuclideanSpace ℝ (Fin 3)) + (1 : ℝ) • (0 : EuclideanSpace ℝ (Fin 3)) = 0
      simp
    rw [hA0] at hsm
    have hF0 : ∀ y ∈ sphereSPCAProblem.domH, sphereSPCAProblem.F 0 y = 0 := fun y hy ↦ by
      rw [MinimaxProblem.F_def]
      have hf0 : sphereSPCAProblem.f 0 = 0 := by
        change -((0 : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 = 0; simp
      have hh0 : (sphereSPCAProblem.h y).toReal = 0 := by
        change (VariationalAnalysis.charIndicator (boxSet (1 : ℝ)) y).toReal = 0
        rw [VariationalAnalysis.charIndicator_of_mem ((hdom_iff y).mp hy)]; rfl
      have hAz : sphereSPCAProblem.A 0 = 0 := rfl
      rw [hf0, hAz, inner_zero_left, hh0]; ring
    rw [hF0 _ (sphereSPCAProblem.proxH_mem_domH one_pos 0),
      hF0 0 zero_mem_sphereSPCA_domH, zero_sub, sub_zero, zero_sub, norm_neg] at hsm
    have hsq : ‖sphereSPCAProblem.proxH 1 0‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (sphereSPCAProblem.proxH 1 0)])
      (norm_nonneg _))
  refine ⟨he2_mem, hneg_dom, hrgrad, hdual_min, hstrict, fun {ε} hε hRGS ↦ ?_⟩
  have h1 := (le_max_right _ _).trans (hRGS.2.2 1 one_pos)
  have harg : -e2 + (1 : ℝ) • sphereSPCAProblem.A e2 = 0 := by
    change -e2 + (1 : ℝ) • e2 = 0; simp
  rw [harg, hprox0, sub_zero, inv_one, one_mul, norm_neg] at h1
  have hnorm : ‖e2‖ = 1 := by simp [e2]
  linarith

end SphereSPCAWitness

end Papers.arxiv_2409_19588

end
