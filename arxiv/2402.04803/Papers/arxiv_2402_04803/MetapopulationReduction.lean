module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Sanz, Rafael Bravo de la Parra, Marcos
   Marvá, Eva Sánchez, "Non-linear population discrete models with two time scales: re-scaling
   of part of the slow process", arXiv:2402.04803, https://arxiv.org/abs/2402.04803, DOI:
   https://doi.org/10.1186/s13662-019-2303-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04803.MatrixPowerLimit
public import Papers.arxiv_2402_04803.PerronMatrixSmoothness
public import Papers.arxiv_2402_04803.SlowFastReduction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Metapopulation Two-Time-Scale Reduction (`\eqref{mod1}` and `\eqref{mod2}`)

Formalization of Section 3 (`\label{sec3}`, lines 607–747) and Section 3.1 (`\label{sec31}`,
lines 748–837) from Sanz, Bravo de la Parra, Marvá, and Sánchez, *Non-linear population discrete
models with two time scales: re-scaling of part of the slow process* (`arXiv:2402.04803v1`, DOI
`10.1186/s13662-019-2303-1`).

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_04803.aggMatrix`, `Papers.arxiv_2402_04803.blockDiagMatrix`,
  `Papers.arxiv_2402_04803.rankOneColBlockMatrix`,
  `Papers.arxiv_2402_04803.demogMatrix`, `Papers.arxiv_2402_04803.rescaledDemogMatrix`,
  `Papers.arxiv_2402_04803.blockSurvivalMatrix`,
  `Papers.arxiv_2402_04803.blockRescaledSurvivalMatrix`,
  `Papers.arxiv_2402_04803.fastDispersalMap`: block-matrix structure of `q`-stage `r`-patch
  metapopulations (`F^{(k)}(X) = \mathbf{M}(\mathbf{U} X)^k X`, `\mathbf{D} = \tilde{\mathbf{D}}
  \mathbf{S}`, `\mathbf{S}_k^k = \mathbf{S}`, and `\mathbf{V} \mathbf{U}`).
- `Papers.arxiv_2402_04803.MetapopulationModel`,
  `Papers.arxiv_2402_04803.mod1Map`, `Papers.arxiv_2402_04803.mod1ReducedMap`,
  `Papers.arxiv_2402_04803.mod2Map`, `Papers.arxiv_2402_04803.mod2ReducedMap`: general
  slow-survival (`\eqref{mod1}`) and fast-survival (`\eqref{mod2}`) metapopulation models,
  verification of `SatisfiesH1`, `SatisfiesH2`, `SatisfiesH3` reducing to `\eqref{mod1a}` and
  `\eqref{mod2a}`, and Theorem 1 stability/instability/orbit-capture transfer.

## Source correspondence

Corresponds to `ADE2019.tex`, Section 3 (`\label{sec3}`,
lines 607–747) and Section 3.1 (`\label{sec31}`, lines 748–837).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_04803

open Filter Matrix
open scoped Topology

/-! ### 1. Block-matrix structure for `q`-stage, `r`-patch metapopulations -/

section BlockMatrices

/-- Aggregation matrix `\mathbf{U} = \mathrm{diag}(\mathbf{1}, \dots, \mathbf{1}) \in
\mathbb{R}^{q \times qr}` summing patch densities within each stage (`ADE2019.tex:638-643`). -/
@[expose] def aggMatrix (q r : ℕ) : Matrix (Fin q) (Fin (q * r)) ℝ :=
  Matrix.of fun i k ↦ if (finProdFinEquiv.symm k).1 = i then 1 else 0

theorem aggMatrix_def (q r : ℕ) :
    aggMatrix q r = Matrix.of fun i k ↦ if (finProdFinEquiv.symm k).1 = i then 1 else 0 := rfl

@[simp]
theorem aggMatrix_apply (q r : ℕ) (i : Fin q) (k : Fin (q * r)) :
    aggMatrix q r i k = if (finProdFinEquiv.symm k).1 = i then 1 else 0 := rfl

/-- Coordinate formula `(aggMatrix q r *ᵥ x) i = ∑ α, x (finProdFinEquiv (i, α))`. -/
theorem aggMatrix_mulVec (q r : ℕ) (x : Fin (q * r) → ℝ) (i : Fin q) :
    (aggMatrix q r *ᵥ x) i = ∑ α : Fin r, x (finProdFinEquiv (i, α)) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [aggMatrix_apply, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    simp [hi']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Block-diagonal matrix `\mathrm{diag}(B_1, \dots, B_q) \in \mathbb{R}^{qr \times qr}` built
from stage-wise `r × r` blocks `B : Fin q → Matrix (Fin r) (Fin r) ℝ`. -/
@[expose] def blockDiagMatrix {q r : ℕ} (B : Fin q → Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin (q * r)) (Fin (q * r)) ℝ :=
  Matrix.of fun a b ↦
    let pa := finProdFinEquiv.symm a
    let pb := finProdFinEquiv.symm b
    if pa.1 = pb.1 then B pa.1 pa.2 pb.2 else 0

theorem blockDiagMatrix_def {q r : ℕ} (B : Fin q → Matrix (Fin r) (Fin r) ℝ) :
    blockDiagMatrix B = Matrix.of fun a b ↦
      if (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 then
        B (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2
      else 0 := rfl

@[simp]
theorem blockDiagMatrix_apply {q r : ℕ} (B : Fin q → Matrix (Fin r) (Fin r) ℝ)
    (a b : Fin (q * r)) :
    blockDiagMatrix B a b =
      if (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 then
        B (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2
      else 0 := rfl

@[simp]
theorem blockDiagMatrix_one (q r : ℕ) :
    blockDiagMatrix (fun _ : Fin q ↦ (1 : Matrix (Fin r) (Fin r) ℝ)) = 1 := by
  ext a b
  rw [blockDiagMatrix_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hab]
    split_ifs with h1
    · have h2 : (finProdFinEquiv.symm a).2 ≠ (finProdFinEquiv.symm b).2 := fun h2 ↦
        hab (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
      exact Matrix.one_apply_ne h2
    · rfl

/-- Product of block-diagonal matrices is blockwise multiplication. -/
theorem blockDiagMatrix_mul {q r : ℕ} (B₁ B₂ : Fin q → Matrix (Fin r) (Fin r) ℝ) :
    blockDiagMatrix B₁ * blockDiagMatrix B₂ = blockDiagMatrix (fun i ↦ B₁ i * B₂ i) := by
  ext a b
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [blockDiagMatrix_apply, Equiv.symm_apply_apply]
  set pa := finProdFinEquiv.symm a
  set pb := finProdFinEquiv.symm b
  by_cases hp : pa.1 = pb.1
  · simp only [hp, ↓reduceIte]
    rw [Finset.sum_eq_single pa.1]
    · simp [hp, Matrix.mul_apply]
    · intro i _ hi
      refine Finset.sum_eq_zero fun γ _ ↦ ?_
      rw [← hp]
      simp [hi.symm]
    · intro hmem
      exact absurd (Finset.mem_univ pa.1) hmem
  · simp only [hp, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun γ _ ↦ ?_
    by_cases h1 : pa.1 = i
    · have h2 : i ≠ pb.1 := by rw [← h1]; exact hp
      simp [h1, h2]
    · simp [h1]

/-- Power of a block-diagonal matrix is blockwise matrix power. -/
theorem blockDiagMatrix_pow {q r : ℕ} (B : Fin q → Matrix (Fin r) (Fin r) ℝ) (k : ℕ) :
    blockDiagMatrix B ^ k = blockDiagMatrix (fun i ↦ B i ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, blockDiagMatrix_mul]; simp_rw [← pow_succ]

/-- Action of a block-diagonal matrix on `(i, α)` acts strictly within stage block `i`. -/
theorem blockDiagMatrix_mulVec_equiv {q r : ℕ} (B : Fin q → Matrix (Fin r) (Fin r) ℝ)
    (x : Fin (q * r) → ℝ) (i : Fin q) (α : Fin r) :
    (blockDiagMatrix B *ᵥ x) (finProdFinEquiv (i, α)) =
      ∑ β : Fin r, B i α β * x (finProdFinEquiv (i, β)) := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [blockDiagMatrix_apply, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    simp [Ne.symm hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- When every block `B i` is column-stochastic (`1 ᵥ* B i = 1`), `\mathbf{U} \mathrm{diag}(B_i)
= \mathbf{U}` (`ADE2019.tex:651-652`). -/
theorem aggMatrix_mul_blockDiagMatrix_eq {q r : ℕ} (B : Fin q → Matrix (Fin r) (Fin r) ℝ)
    (hB : ∀ i, (1 : Fin r → ℝ) ᵥ* B i = 1) :
    aggMatrix q r * blockDiagMatrix B = aggMatrix q r := by
  ext i b
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [aggMatrix_apply, blockDiagMatrix_apply, Equiv.symm_apply_apply]
  set pb := finProdFinEquiv.symm b
  rw [Finset.sum_eq_single i]
  · by_cases hip : i = pb.1
    · simp only [hip, ↓reduceIte]
      have hcol : ∑ α : Fin r, B i α pb.2 = 1 := by
        simpa [vecMul, dotProduct] using congrFun (hB i) pb.2
      rw [← hip]
      simpa using hcol
    · have hne : pb.1 ≠ i := Ne.symm hip
      simp only [hip, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      symm
      rw [ite_eq_right_iff]
      intro hp
      exact absurd hp hne
  · intro j _ hj
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    simp [hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Conservation of stage totals under column-stochastic dispersal: `\mathbf{U} (\mathbf{M} X)
= \mathbf{U} X` (`ADE2019.tex:652`). -/
theorem aggMatrix_mulVec_blockDiagMatrix_eq {q r : ℕ} (B : Fin q → Matrix (Fin r) (Fin r) ℝ)
    (hB : ∀ i, (1 : Fin r → ℝ) ᵥ* B i = 1) (x : Fin (q * r) → ℝ) :
    aggMatrix q r *ᵥ (blockDiagMatrix B *ᵥ x) = aggMatrix q r *ᵥ x := by
  rw [Matrix.mulVec_mulVec, aggMatrix_mul_blockDiagMatrix_eq B hB]

/-- Fast dispersal map `F(X) := \mathbf{M}(\mathbf{U} X) X` (`ADE2019.tex:648`). -/
@[expose] def fastDispersalMap {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (X : Fin (q * r) → ℝ) : Fin (q * r) → ℝ :=
  blockDiagMatrix (M (aggMatrix q r *ᵥ X)) *ᵥ X

theorem fastDispersalMap_def {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (X : Fin (q * r) → ℝ) :
    fastDispersalMap M X = blockDiagMatrix (M (aggMatrix q r *ᵥ X)) *ᵥ X := rfl

/-- `k`-th iterate identity `F^{(k)}(X) = \mathbf{M}(\mathbf{U} X)^k X`
(`ADE2019.tex:652-655`). -/
theorem fastDispersalMap_iterate {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (hM_stoch : ∀ Y i, (1 : Fin r → ℝ) ᵥ* M Y i = 1) (X : Fin (q * r) → ℝ) (k : ℕ) :
    aggMatrix q r *ᵥ (fastDispersalMap M)^[k] X = aggMatrix q r *ᵥ X ∧
      (fastDispersalMap M)^[k] X = blockDiagMatrix (M (aggMatrix q r *ᵥ X)) ^ k *ᵥ X := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨ihU, ihF⟩
    rw [Function.iterate_succ_apply', fastDispersalMap_def, ihU]
    refine ⟨?_, ?_⟩
    · rw [aggMatrix_mulVec_blockDiagMatrix_eq _ (hM_stoch (aggMatrix q r *ᵥ X)), ihU]
    · rw [ihF, Matrix.mulVec_mulVec, ← pow_succ']

/-- Rank-one column block matrix `\mathbf{V} = \mathrm{diag}(V_1, \dots, V_q) \in
\mathbb{R}^{qr \times q}` (`ADE2019.tex:770-771, 814`). -/
@[expose] def rankOneColBlockMatrix {q r : ℕ} (v : Fin q → Fin r → ℝ) :
    Matrix (Fin (q * r)) (Fin q) ℝ :=
  Matrix.of fun a j ↦
    let pa := finProdFinEquiv.symm a
    if pa.1 = j then v j pa.2 else 0

theorem rankOneColBlockMatrix_def {q r : ℕ} (v : Fin q → Fin r → ℝ) :
    rankOneColBlockMatrix v = Matrix.of fun a j ↦
      if (finProdFinEquiv.symm a).1 = j then v j (finProdFinEquiv.symm a).2 else 0 := rfl

@[simp]
theorem rankOneColBlockMatrix_apply {q r : ℕ} (v : Fin q → Fin r → ℝ)
    (a : Fin (q * r)) (j : Fin q) :
    rankOneColBlockMatrix v a j =
      if (finProdFinEquiv.symm a).1 = j then v j (finProdFinEquiv.symm a).2 else 0 := rfl

theorem rankOneColBlockMatrix_mulVec_equiv {q r : ℕ} (v : Fin q → Fin r → ℝ)
    (Y : Fin q → ℝ) (i : Fin q) (α : Fin r) :
    (rankOneColBlockMatrix v *ᵥ Y) (finProdFinEquiv (i, α)) = v i α * Y i := by
  rw [Matrix.mulVec, dotProduct]
  simp only [rankOneColBlockMatrix_apply, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Block rank-one identity `\mathbf{V} \mathbf{U} = \mathrm{diag}(V_i \mathbf{1})`
(`ADE2019.tex:773-774, 819-820`). -/
theorem rankOneColBlockMatrix_mul_aggMatrix {q r : ℕ} (v : Fin q → Fin r → ℝ) :
    rankOneColBlockMatrix v * aggMatrix q r =
      blockDiagMatrix (fun i ↦ Matrix.vecMulVec (v i) 1) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [rankOneColBlockMatrix_apply, aggMatrix_apply, blockDiagMatrix_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, mul_one]
  set pa := finProdFinEquiv.symm a
  set pb := finProdFinEquiv.symm b
  rw [Finset.sum_eq_single pa.1]
  · by_cases h : pa.1 = pb.1
    · simp [h]
    · simp only [h, ↓reduceIte, mul_ite, mul_one, mul_zero]
      rw [ite_eq_right_iff]
      intro hp
      exact absurd hp.symm h
  · intro j _ hj
    simp [Ne.symm hj]
  · intro ha
    exact absurd (Finset.mem_univ pa.1) ha

/-- Corollary `\mathrm{diag}(V_i \mathbf{1}) X = \mathbf{V} (\mathbf{U} X)`. -/
theorem blockDiagMatrix_vecMulVec_mulVec {q r : ℕ} (v : Fin q → Fin r → ℝ)
    (x : Fin (q * r) → ℝ) :
    blockDiagMatrix (fun i ↦ Matrix.vecMulVec (v i) 1) *ᵥ x =
      rankOneColBlockMatrix v *ᵥ (aggMatrix q r *ᵥ x) := by
  rw [← rankOneColBlockMatrix_mul_aggMatrix, Matrix.mulVec_mulVec]

/-- Demographic projection matrix `\mathbf{D}(X) = [D_{ij}(X)]_{1 \le i,j \le q}` with diagonal
patch blocks `D_{ij}(X) = \mathrm{diag}(d_{ij}^\alpha(X))` (`ADE2019.tex:665-674`). -/
@[expose] def demogMatrix {q r : ℕ} (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (X : Fin (q * r) → ℝ) : Matrix (Fin (q * r)) (Fin (q * r)) ℝ :=
  Matrix.of fun a b ↦
    let pa := finProdFinEquiv.symm a
    let pb := finProdFinEquiv.symm b
    if pa.2 = pb.2 then d X pa.1 pb.1 pa.2 else 0

theorem demogMatrix_def {q r : ℕ} (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (X : Fin (q * r) → ℝ) :
    demogMatrix d X = Matrix.of fun a b ↦
      if (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 then
        d X (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm a).2
      else 0 := rfl

@[simp]
theorem demogMatrix_apply {q r : ℕ} (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (X : Fin (q * r) → ℝ) (a b : Fin (q * r)) :
    demogMatrix d X a b =
      if (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 then
        d X (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm a).2
      else 0 := rfl

/-- Rescaled demographic rates `\tilde{d}_{ij}^\alpha(X) := d_{ij}^\alpha(X) / s_j^\alpha(\mathbf{U}
X)` (`ADE2019.tex:706`). -/
@[expose] def rescaledDemogRates {q r : ℕ} (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (s : (Fin q → ℝ) → Fin q → Fin r → ℝ) (X : Fin (q * r) → ℝ)
    (i j : Fin q) (α : Fin r) : ℝ :=
  d X i j α / s (aggMatrix q r *ᵥ X) j α

theorem rescaledDemogRates_def {q r : ℕ} (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (s : (Fin q → ℝ) → Fin q → Fin r → ℝ) (X : Fin (q * r) → ℝ)
    (i j : Fin q) (α : Fin r) :
    rescaledDemogRates d s X i j α = d X i j α / s (aggMatrix q r *ᵥ X) j α := rfl

/-- Rescaled demographic matrix `\tilde{\mathbf{D}}(X)` (`ADE2019.tex:711-713`). -/
@[expose] def rescaledDemogMatrix {q r : ℕ} (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (s : (Fin q → ℝ) → Fin q → Fin r → ℝ) (X : Fin (q * r) → ℝ) :
    Matrix (Fin (q * r)) (Fin (q * r)) ℝ :=
  demogMatrix (rescaledDemogRates d s) X

theorem rescaledDemogMatrix_def {q r : ℕ} (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (s : (Fin q → ℝ) → Fin q → Fin r → ℝ) (X : Fin (q * r) → ℝ) :
    rescaledDemogMatrix d s X = demogMatrix (rescaledDemogRates d s) X := rfl

/-- Block-diagonal survival matrix `\mathbf{S}(Y) = \mathrm{diag}(S_1(Y), \dots, S_q(Y))`
(`ADE2019.tex:716-719`). -/
@[expose] def blockSurvivalMatrix {q r : ℕ} (s : (Fin q → ℝ) → Fin q → Fin r → ℝ)
    (Y : Fin q → ℝ) : Matrix (Fin (q * r)) (Fin (q * r)) ℝ :=
  blockDiagMatrix (fun i ↦ Matrix.diagonal (fun α ↦ s Y i α))

theorem blockSurvivalMatrix_def {q r : ℕ} (s : (Fin q → ℝ) → Fin q → Fin r → ℝ) (Y : Fin q → ℝ) :
    blockSurvivalMatrix s Y = blockDiagMatrix (fun i ↦ Matrix.diagonal (fun α ↦ s Y i α)) := rfl

/-- Fast-scale rescaled survival matrix `\mathbf{S}_k(Y)` with diagonal entries
`s_j^\alpha(Y)^{1/k}` (`ADE2019.tex:729-731`). -/
@[expose] def blockRescaledSurvivalMatrix {q r : ℕ} (s : (Fin q → ℝ) → Fin q → Fin r → ℝ) (k : ℕ)
    (Y : Fin q → ℝ) : Matrix (Fin (q * r)) (Fin (q * r)) ℝ :=
  blockDiagMatrix (fun i ↦ Matrix.diagonal (fun α ↦ (s Y i α) ^ ((1 : ℝ) / (k : ℝ))))

theorem blockRescaledSurvivalMatrix_def {q r : ℕ} (s : (Fin q → ℝ) → Fin q → Fin r → ℝ) (k : ℕ)
    (Y : Fin q → ℝ) :
    blockRescaledSurvivalMatrix s k Y =
      blockDiagMatrix (fun i ↦ Matrix.diagonal (fun α ↦ (s Y i α) ^ ((1 : ℝ) / (k : ℝ)))) :=
  rfl

/-- Fast-scale survival power identity `\mathbf{S}_k(Y)^k = \mathbf{S}(Y)` (`ADE2019.tex:726`).
-/
theorem blockRescaledSurvivalMatrix_pow {q r : ℕ} (s : (Fin q → ℝ) → Fin q → Fin r → ℝ)
    (Y : Fin q → ℝ) (hs_nonneg : ∀ i α, 0 ≤ s Y i α) {k : ℕ} (hk : 0 < k) :
    blockRescaledSurvivalMatrix s k Y ^ k = blockSurvivalMatrix s Y := by
  rw [blockRescaledSurvivalMatrix_def, blockDiagMatrix_pow, blockSurvivalMatrix_def]
  congr 1
  ext i α β
  rw [Matrix.diagonal_pow, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs with hαβ
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    simp only [Pi.pow_apply]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hs_nonneg i α), one_div_mul_cancel hk0,
      Real.rpow_one]
  · rfl

/-- Matrix-exponential representation of `\mathbf{S}_k(Y)` via `\exp((1/k) \mathrm{diag}(\log
s_i^\alpha(Y)))`, valid for all `k : ℕ` including `k = 0`. -/
theorem blockRescaledSurvivalMatrix_eq_blockDiagMatrix_exp {q r : ℕ}
    (s : (Fin q → ℝ) → Fin q → Fin r → ℝ) (Y : Fin q → ℝ)
    (hs_pos : ∀ i α, 0 < s Y i α) (k : ℕ) :
    blockRescaledSurvivalMatrix s k Y =
      blockDiagMatrix (fun i ↦
        NormedSpace.exp (((k : ℝ)⁻¹) • Matrix.diagonal (fun α ↦ Real.log (s Y i α)))) := by
  rw [blockRescaledSurvivalMatrix_def]
  congr 1
  ext i α β
  have hsmul :
      ((k : ℝ)⁻¹) • Matrix.diagonal (fun α ↦ Real.log (s Y i α)) =
        Matrix.diagonal (fun α ↦ (k : ℝ)⁻¹ * Real.log (s Y i α)) := by
    ext a b
    by_cases hab : a = b <;> simp [hab, smul_eq_mul]
  rw [hsmul, Matrix.exp_diagonal, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs with hαβ
  · rw [Pi.exp_def]
    dsimp only
    rw [← Real.exp_eq_exp_ℝ, Real.rpow_def_of_pos (hs_pos i α), mul_comm, one_div]
  · rfl

/-- Survival factorization `\mathbf{D}(X) = \tilde{\mathbf{D}}(X) \mathbf{S}(\mathbf{U} X)`
(`ADE2019.tex:722`). -/
theorem demogMatrix_eq_rescaledDemogMatrix_mul_survival {q r : ℕ}
    (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (s : (Fin q → ℝ) → Fin q → Fin r → ℝ) (X : Fin (q * r) → ℝ)
    (hs_ne : ∀ j α, s (aggMatrix q r *ᵥ X) j α ≠ 0) :
    demogMatrix d X =
      rescaledDemogMatrix d s X * blockSurvivalMatrix s (aggMatrix q r *ᵥ X) := by
  ext a b
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [rescaledDemogMatrix_def, demogMatrix_apply, blockSurvivalMatrix_def,
    blockDiagMatrix_apply, Matrix.diagonal_apply, Equiv.symm_apply_apply]
  set pa := finProdFinEquiv.symm a
  set pb := finProdFinEquiv.symm b
  rw [Finset.sum_eq_single pb.1]
  · rw [Finset.sum_eq_single pb.2]
    · by_cases hp2 : pa.2 = pb.2
      · simp only [hp2, ↓reduceIte, rescaledDemogRates]
        rw [div_mul_cancel₀ _ (hs_ne pb.1 pb.2)]
      · simp [hp2]
    · intro γ _ hγ
      simp [hγ]
    · intro hb2
      exact absurd (Finset.mem_univ pb.2) hb2
  · intro j _ hj
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    simp [hj]
  · intro hb1
    exact absurd (Finset.mem_univ pb.1) hb1

end BlockMatrices

/-! ### 2. General `q`-stage, `r`-patch models `\eqref{mod1}` and `\eqref{mod2}` and reduction -/

section GeneralReduction

/-- Linear aggregation map `G(X) = \mathbf{U} X` on Euclidean space (`ADE2019.tex:642`). -/
@[expose] def aggMap (q r : ℕ) (X : EuclideanSpace ℝ (Fin (q * r))) :
    EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (aggMatrix q r *ᵥ ⇑X)

theorem aggMap_def (q r : ℕ) (X : EuclideanSpace ℝ (Fin (q * r))) :
    aggMap q r X = WithLp.toLp 2 (aggMatrix q r *ᵥ ⇑X) := rfl

@[simp]
theorem aggMap_apply (q r : ℕ) (X : EuclideanSpace ℝ (Fin (q * r))) (i : Fin q) :
    aggMap q r X i = ∑ α : Fin r, X (finProdFinEquiv (i, α)) := by
  change (aggMatrix q r *ᵥ ⇑X) i = _
  exact aggMatrix_mulVec q r ⇑X i

private def aggCLM (q r : ℕ) : EuclideanSpace ℝ (Fin (q * r)) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  LinearMap.toContinuousLinearMap
    { toFun := aggMap q r
      map_add' := fun X Y ↦ by
        ext i; simp only [aggMap_apply, PiLp.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        ext i; simp only [aggMap_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]; rfl }

private lemma contDiff_aggMap (q r : ℕ) : ContDiff ℝ 1 (aggMap q r) := by
  change ContDiff ℝ 1 (⇑(aggCLM q r))
  exact (aggCLM q r).contDiff

/-- First two-time-scale metapopulation model `\eqref{mod1}` (`ADE2019.tex:680-684`): slow
demography applied after `k` fast dispersal steps. -/
@[expose] def mod1Map {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ) (k : ℕ)
    (X : EuclideanSpace ℝ (Fin (q * r))) : EuclideanSpace ℝ (Fin (q * r)) :=
  let Z := blockDiagMatrix (M (aggMatrix q r *ᵥ ⇑X)) ^ k *ᵥ ⇑X
  WithLp.toLp 2 (demogMatrix d Z *ᵥ Z)

theorem mod1Map_def {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ) (k : ℕ)
    (X : EuclideanSpace ℝ (Fin (q * r))) :
    mod1Map M d k X =
      let Z := blockDiagMatrix (M (aggMatrix q r *ᵥ ⇑X)) ^ k *ᵥ ⇑X
      WithLp.toLp 2 (demogMatrix d Z *ᵥ Z) := rfl

/-- Disaggregation map `T(Y) := \mathbf{D}(\mathbf{V}(Y) Y) \mathbf{V}(Y) Y` for
`\eqref{mod1}` (`ADE2019.tex:783`). -/
@[expose] def mod1DisaggMap {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (Y : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin (q * r)) :=
  let Z := rankOneColBlockMatrix (fun i ↦ perronProbVec (M ⇑Y i)) *ᵥ ⇑Y
  WithLp.toLp 2 (demogMatrix d Z *ᵥ Z)

theorem mod1DisaggMap_def {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (Y : EuclideanSpace ℝ (Fin q)) :
    mod1DisaggMap M d Y =
      let Z := rankOneColBlockMatrix (fun i ↦ perronProbVec (M ⇑Y i)) *ᵥ ⇑Y
      WithLp.toLp 2 (demogMatrix d Z *ᵥ Z) := rfl

/-- Limit map `H = T \circ G` of `\eqref{mod1}` as `k → ∞` (`ADE2019.tex:778-779`). -/
@[expose] def mod1LimitMap {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ) :
    EuclideanSpace ℝ (Fin (q * r)) → EuclideanSpace ℝ (Fin (q * r)) :=
  mod1DisaggMap M d ∘ aggMap q r

/-- Reduced system `\bar{H} = G \circ T` (`\eqref{mod1a}`, `ADE2019.tex:788-791`). -/
@[expose] def mod1ReducedMap {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ) :
    EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) :=
  aggMap q r ∘ mod1DisaggMap M d

theorem mod1ReducedMap_def {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (Y : EuclideanSpace ℝ (Fin q)) :
    mod1ReducedMap M d Y = aggMap q r (mod1DisaggMap M d Y) := rfl

/-- Exponential scaling factor `\gamma_i(Y) := \exp(\sum_\alpha \log(s_i^\alpha(Y))
v_i^\alpha(Y))` (`ADE2019.tex:811-812`). -/
@[expose] def mod2Gamma {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (s : (Fin q → ℝ) → Fin q → Fin r → ℝ) (Y : Fin q → ℝ) (i : Fin q) : ℝ :=
  Real.exp (∑ α : Fin r, Real.log (s Y i α) * perronProbVec (M Y i) α)

theorem mod2Gamma_def {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (s : (Fin q → ℝ) → Fin q → Fin r → ℝ) (Y : Fin q → ℝ) (i : Fin q) :
    mod2Gamma M s Y i =
      Real.exp (∑ α : Fin r, Real.log (s Y i α) * perronProbVec (M Y i) α) := rfl

/-- Second two-time-scale metapopulation model `\eqref{mod2}` with fast-rescaled survival
(`ADE2019.tex:736-741`). -/
@[expose] def mod2Map {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (s : (Fin q → ℝ) → Fin q → Fin r → ℝ) (k : ℕ)
    (X : EuclideanSpace ℝ (Fin (q * r))) : EuclideanSpace ℝ (Fin (q * r)) :=
  let Y := aggMatrix q r *ᵥ ⇑X
  let Z := (blockRescaledSurvivalMatrix s k Y * blockDiagMatrix (M Y)) ^ k *ᵥ ⇑X
  WithLp.toLp 2 (rescaledDemogMatrix d s Z *ᵥ Z)

theorem mod2Map_def {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (s : (Fin q → ℝ) → Fin q → Fin r → ℝ) (k : ℕ)
    (X : EuclideanSpace ℝ (Fin (q * r))) :
    mod2Map M d s k X =
      let Y := aggMatrix q r *ᵥ ⇑X
      let Z := (blockRescaledSurvivalMatrix s k Y * blockDiagMatrix (M Y)) ^ k *ᵥ ⇑X
      WithLp.toLp 2 (rescaledDemogMatrix d s Z *ᵥ Z) := rfl

/-- Disaggregation map `\tilde{T}(Y) := \tilde{\mathbf{D}}(\tilde{\mathbf{V}}(Y) Y)
\tilde{\mathbf{V}}(Y) Y` for `\eqref{mod2}` (`ADE2019.tex:828-829`). -/
@[expose] def mod2DisaggMap {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (s : (Fin q → ℝ) → Fin q → Fin r → ℝ)
    (Y : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin (q * r)) :=
  let Z := rankOneColBlockMatrix (fun i ↦ mod2Gamma M s ⇑Y i • perronProbVec (M ⇑Y i)) *ᵥ ⇑Y
  WithLp.toLp 2 (rescaledDemogMatrix d s Z *ᵥ Z)

theorem mod2DisaggMap_def {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (s : (Fin q → ℝ) → Fin q → Fin r → ℝ)
    (Y : EuclideanSpace ℝ (Fin q)) :
    mod2DisaggMap M d s Y =
      let Z :=
        rankOneColBlockMatrix (fun i ↦ mod2Gamma M s ⇑Y i • perronProbVec (M ⇑Y i)) *ᵥ ⇑Y
      WithLp.toLp 2 (rescaledDemogMatrix d s Z *ᵥ Z) := rfl

/-- Limit map `\tilde{H}_{lim} = \tilde{T} \circ G` of `\eqref{mod2}` as `k → ∞`
(`ADE2019.tex:824-826`). -/
@[expose] def mod2LimitMap {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (s : (Fin q → ℝ) → Fin q → Fin r → ℝ) :
    EuclideanSpace ℝ (Fin (q * r)) → EuclideanSpace ℝ (Fin (q * r)) :=
  mod2DisaggMap M d s ∘ aggMap q r

/-- Reduced system `\tilde{H} = G \circ \tilde{T}` (`\eqref{mod2a}`, `ADE2019.tex:832-836`). -/
@[expose] def mod2ReducedMap {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (s : (Fin q → ℝ) → Fin q → Fin r → ℝ) :
    EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) :=
  aggMap q r ∘ mod2DisaggMap M d s

theorem mod2ReducedMap_def {q r : ℕ} (M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ)
    (d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ)
    (s : (Fin q → ℝ) → Fin q → Fin r → ℝ) (Y : EuclideanSpace ℝ (Fin q)) :
    mod2ReducedMap M d s Y = aggMap q r (mod2DisaggMap M d s Y) := rfl

/-- General `q`-stage, `r`-patch two-time-scale structured metapopulation model (`ADE2019.tex`,
Section 3), carrying open domains `ΩN ⊆ ℝ^{qr}` and `Ωq ⊆ ℝ^q`, `C^1` vital rates `M, d, s`,
primitivity of dispersal matrices, positivity of survival rates, and domain invariance. -/
structure MetapopulationModel (q r : ℕ) where
  /-- Positive number of population stages `q > 0`. -/
  hq_pos : 0 < q
  /-- At least two spatial patches `r > 1` so `q < q * r`. -/
  hr_gt_one : 1 < r
  /-- Open domain `ΩN ⊆ ℝ^{qr}`. -/
  ΩN : Set (EuclideanSpace ℝ (Fin (q * r)))
  /-- Open domain `Ωq ⊆ ℝ^q`. -/
  Ωq : Set (EuclideanSpace ℝ (Fin q))
  /-- Openness of `ΩN`. -/
  hΩN_open : IsOpen ΩN
  /-- Nonemptiness of `ΩN`. -/
  hΩN_nonempty : ΩN.Nonempty
  /-- Openness of `Ωq`. -/
  hΩq_open : IsOpen Ωq
  /-- Stage-wise `r × r` dispersal matrices `M_i(Y)`. -/
  M : (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ
  /-- `C^1` smoothness of `M` on `Ωq`. -/
  hM_contDiff : ∀ i a b, ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin q) ↦ M ⇑y i a b) Ωq
  /-- Primitivity and column-stochasticity of each dispersal matrix `M_i(Y)` on `Ωq`. -/
  hM_prim : ∀ y ∈ Ωq, ∀ i, IsPrimitiveProbMatrix (M ⇑y i)
  /-- Demographic transition rates `d_{ij}^\alpha(X)`. -/
  d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ
  /-- `C^1` smoothness of `d` on `ΩN`. -/
  hd_contDiff :
    ∀ i j α, ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin (q * r)) ↦ d ⇑x i j α) ΩN
  /-- Stage- and patch-specific survival probabilities `s_i^\alpha(Y) > 0`. -/
  s : (Fin q → ℝ) → Fin q → Fin r → ℝ
  /-- Strict positivity of survival probabilities on `Ωq`. -/
  hs_pos : ∀ y ∈ Ωq, ∀ i α, 0 < s ⇑y i α
  /-- `C^1` smoothness of survival probabilities on `Ωq`. -/
  hs_contDiff : ∀ i α, ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin q) ↦ s ⇑y i α) Ωq
  /-- Aggregation `G` maps `ΩN` into `Ωq`. -/
  hG_maps : ∀ X ∈ ΩN, aggMap q r X ∈ Ωq
  /-- Fast-dispersal iterates `M(U X)^k X` stay in `ΩN`. -/
  hM_pow_maps :
    ∀ k : ℕ, ∀ X ∈ ΩN,
      WithLp.toLp 2 (blockDiagMatrix (M (aggMatrix q r *ᵥ ⇑X)) ^ k *ᵥ ⇑X) ∈ ΩN
  /-- Fast-rescaled iterates `(S_k(U X) M(U X))^k X` stay in `ΩN`. -/
  hSM_pow_maps :
    ∀ k : ℕ, ∀ X ∈ ΩN,
      WithLp.toLp 2
        ((blockRescaledSurvivalMatrix s k (aggMatrix q r *ᵥ ⇑X) *
          blockDiagMatrix (M (aggMatrix q r *ᵥ ⇑X))) ^ k *ᵥ ⇑X) ∈ ΩN
  /-- Equilibrium dispersal state `V(Y) Y` lies in `ΩN`. -/
  hV_maps :
    ∀ Y ∈ Ωq, WithLp.toLp 2 (rankOneColBlockMatrix (fun i ↦ perronProbVec (M ⇑Y i)) *ᵥ ⇑Y) ∈ ΩN
  /-- Rescaled dispersal state `\tilde{V}(Y) Y` lies in `ΩN`. -/
  hVTilde_maps :
    ∀ Y ∈ Ωq,
      WithLp.toLp 2
        (rankOneColBlockMatrix
          (fun i ↦ mod2Gamma M s ⇑Y i • perronProbVec (M ⇑Y i)) *ᵥ ⇑Y) ∈ ΩN
  /-- Model `\eqref{mod1}` maps `ΩN` into `ΩN`. -/
  hmod1_maps : ∀ k : ℕ, ∀ X ∈ ΩN, mod1Map M d k X ∈ ΩN
  /-- Limit disaggregation `T` for `\eqref{mod1}` maps `Ωq` into `ΩN`. -/
  hT1_maps : ∀ Y ∈ Ωq, mod1DisaggMap M d Y ∈ ΩN
  /-- Model `\eqref{mod2}` maps `ΩN` into `ΩN`. -/
  hmod2_maps : ∀ k : ℕ, ∀ X ∈ ΩN, mod2Map M d s k X ∈ ΩN
  /-- Limit disaggregation `\tilde{T}` for `\eqref{mod2}` maps `Ωq` into `ΩN`. -/
  hT2_maps : ∀ Y ∈ Ωq, mod2DisaggMap M d s Y ∈ ΩN

/-! #### 2a. Smoothness and uniform-convergence lemmas for general block reductions -/

section UnifiedReductionHelpers

private lemma contDiffOn_toLp_of_coord {m n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → Fin n → ℝ}
    (hf : ∀ i, ContDiffOn ℝ 1 (fun x ↦ f x i) Ω) :
    ContDiffOn ℝ 1 (fun x ↦ WithLp.toLp 2 (f x)) Ω := by
  have hpi : ContDiffOn ℝ 1 f Ω := contDiffOn_pi.mpr hf
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hpi

private lemma contDiffOn_coord {n : ℕ} (a : Fin n) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x a) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).contDiff

private lemma contDiffOn_matrix_mul_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] {A B : E → Matrix n n ℝ} {s : Set E}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun y ↦ A y i j) s)
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun y ↦ B y i j) s) (i j : n) :
    ContDiffOn ℝ 1 (fun y ↦ (A y * B y) i j) s := by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ ↦ (hA i k).mul (hB k j)

private lemma contDiffOn_matrix_pow_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : Type*} [Fintype n] [DecidableEq n] {A : E → Matrix n n ℝ} {s : Set E}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun y ↦ A y i j) s) (k : ℕ) :
    ∀ i j, ContDiffOn ℝ 1 (fun y ↦ (A y ^ k) i j) s := by
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero]
    exact contDiffOn_const
  | succ k ih =>
    intro i j
    simp only [pow_succ']
    exact contDiffOn_matrix_mul_entry hA ih i j

section MatrixNormedElementwise

open scoped Matrix.Norms.Elementwise

private lemma contDiffOn_perronProbVec_entries {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℕ} [NeZero r] {M : E → Matrix (Fin r) (Fin r) ℝ} {s : Set E}
    (hM_cd : ∀ a b, ContDiffOn ℝ 1 (fun y ↦ M y a b) s)
    (hM_prim : ∀ y ∈ s, IsPrimitiveProbMatrix (M y)) :
    ∀ a : Fin r, ContDiffOn ℝ 1 (fun y ↦ perronProbVec (M y) a) s := by
  have hne : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (NeZero.pos r)
  have hsum : M = fun y ↦ ∑ i : Fin r, ∑ j : Fin r, (M y i j) • Matrix.single i j (1 : ℝ) := by
    ext y a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [hj]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hi]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hM : ContDiffOn ℝ 1 M s := by
    rw [hsum]
    exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hM_cd i j).smul contDiffOn_const
  have hv := contDiffOn_perronProbVec hM hM_prim
  intro a
  exact (contDiffOn_pi.mp hv) a

end MatrixNormedElementwise

private lemma contDiffOn_demogMap {q r : ℕ}
    {ΩN : Set (EuclideanSpace ℝ (Fin (q * r)))}
    {d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ}
    (hd : ∀ i j α, ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin (q * r)) ↦ d ⇑x i j α) ΩN) :
    ContDiffOn ℝ 1 (fun Z : EuclideanSpace ℝ (Fin (q * r)) ↦
      WithLp.toLp 2 (demogMatrix d ⇑Z *ᵥ ⇑Z)) ΩN := by
  refine contDiffOn_toLp_of_coord fun a ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  refine ContDiffOn.sum fun b _ ↦ ?_
  have hZ : ContDiffOn ℝ 1 (fun Z : EuclideanSpace ℝ (Fin (q * r)) ↦ Z b) ΩN :=
    (contDiffOn_coord b).contDiffOn
  by_cases hp : (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2
  · simp only [demogMatrix_apply, hp, ↓reduceIte]
    exact (hd _ _ _).mul hZ
  · simp only [demogMatrix_apply, hp, ↓reduceIte, zero_mul]
    exact contDiffOn_const

private lemma contDiffOn_rescaledDemogMap {q r : ℕ}
    {ΩN : Set (EuclideanSpace ℝ (Fin (q * r)))}
    {Ωq : Set (EuclideanSpace ℝ (Fin q))}
    {d : (Fin (q * r) → ℝ) → Fin q → Fin q → Fin r → ℝ}
    {s : (Fin q → ℝ) → Fin q → Fin r → ℝ}
    (hd : ∀ i j α, ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin (q * r)) ↦ d ⇑x i j α) ΩN)
    (hs_pos : ∀ y ∈ Ωq, ∀ j α, 0 < s ⇑y j α)
    (hs_cd : ∀ j α, ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin q) ↦ s ⇑y j α) Ωq)
    (hG : ∀ X ∈ ΩN, aggMap q r X ∈ Ωq) :
    ContDiffOn ℝ 1 (fun Z : EuclideanSpace ℝ (Fin (q * r)) ↦
      WithLp.toLp 2 (rescaledDemogMatrix d s ⇑Z *ᵥ ⇑Z)) ΩN := by
  refine contDiffOn_toLp_of_coord fun a ↦ ?_
  simp only [rescaledDemogMatrix_def, Matrix.mulVec, dotProduct]
  refine ContDiffOn.sum fun b _ ↦ ?_
  have hZ : ContDiffOn ℝ 1 (fun Z : EuclideanSpace ℝ (Fin (q * r)) ↦ Z b) ΩN :=
    (contDiffOn_coord b).contDiffOn
  by_cases hp : (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2
  · simp only [demogMatrix_apply, hp, ↓reduceIte, rescaledDemogRates]
    have hs_comp : ContDiffOn ℝ 1 (fun Z : EuclideanSpace ℝ (Fin (q * r)) ↦
        s (aggMatrix q r *ᵥ ⇑Z) (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm a).2) ΩN :=
      (hs_cd _ _).comp (contDiff_aggMap q r).contDiffOn hG
    have hd_s : ContDiffOn ℝ 1 (fun Z : EuclideanSpace ℝ (Fin (q * r)) ↦
        d ⇑Z (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm a).2 /
          s (aggMatrix q r *ᵥ ⇑Z) (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm a).2) ΩN :=
      (hd _ _ _).div hs_comp fun Z hZ_mem ↦
        (hs_pos (aggMap q r Z) (hG Z hZ_mem) _ _).ne'
    simpa only [hp] using hd_s.mul hZ
  · simp only [demogMatrix_apply, hp, ↓reduceIte, zero_mul]
    exact contDiffOn_const

private lemma norm_toLp_le_sum_abs {n : ℕ} (u : Fin n → ℝ) :
    ‖WithLp.toLp 2 u‖ ≤ ∑ a : Fin n, |u a| := by
  have hnonneg : 0 ≤ ∑ a : Fin n, |u a| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ (∑ a : Fin n, |u a|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ a : Fin n, u a ^ 2
        = ∑ a : Fin n, |u a| ^ 2 := by simp only [sq_abs]
      _ ≤ (∑ a : Fin n, |u a|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun a _ ↦ abs_nonneg _
  nlinarith [norm_nonneg (WithLp.toLp 2 u)]

private lemma tendstoUniformlyOn_toLp_mulVec_of_entries {q r : ℕ}
    {E : Type*} [SeminormedAddCommGroup E]
    {K : Set E} (hK : IsCompact K) (hcoord : Fin (q * r) → E → ℝ)
    (hcoord_cont : ∀ b : Fin (q * r), ContinuousOn (hcoord b) K)
    {A_k : ℕ → E → Matrix (Fin (q * r)) (Fin (q * r)) ℝ}
    {A : E → Matrix (Fin (q * r)) (Fin (q * r)) ℝ}
    (hA : ∀ a b, TendstoUniformlyOn (fun k x ↦ A_k k x a b) (fun x ↦ A x a b) atTop K) :
    TendstoUniformlyOn (fun k x ↦ WithLp.toLp 2 (A_k k x *ᵥ (fun b ↦ hcoord b x)))
      (fun x ↦ WithLp.toLp 2 (A x *ᵥ (fun b ↦ hcoord b x))) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · simp
  have hB : ∃ M : ℝ, 0 < M ∧ ∀ b : Fin (q * r), ∀ x ∈ K, |hcoord b x| ≤ M := by
    have hbi : ∀ b : Fin (q * r), ∃ M : ℝ, ∀ x ∈ K, |hcoord b x| ≤ M := fun b ↦ by
      rcases hK.exists_isMaxOn hK_ne (continuous_abs.comp_continuousOn (hcoord_cont b)) with
        ⟨x₀, _, hx₀max⟩
      exact ⟨|hcoord b x₀|, fun x hx ↦ hx₀max hx⟩
    choose Mb hMb using hbi
    rcases Nat.eq_zero_or_pos (q * r) with hqr | hqr
    · refine ⟨1, one_pos, fun b ↦ ?_⟩
      exact absurd b.isLt (by omega)
    · have hne : (Finset.univ : Finset (Fin (q * r))).Nonempty :=
        ⟨⟨0, hqr⟩, Finset.mem_univ _⟩
      have hsup_nn : 0 ≤ Finset.univ.sup' hne (fun b ↦ max 0 (Mb b)) :=
        (le_max_left 0 (Mb ⟨0, hqr⟩)).trans
          (Finset.le_sup' (fun b ↦ max 0 (Mb b)) (Finset.mem_univ ⟨0, hqr⟩))
      refine ⟨1 + Finset.univ.sup' hne (fun b ↦ max 0 (Mb b)), by linarith, fun b x hx ↦ ?_⟩
      have h1 : |hcoord b x| ≤ max 0 (Mb b) := (hMb b x hx).trans (le_max_right _ _)
      have h2 : max 0 (Mb b) ≤ Finset.univ.sup' hne (fun b ↦ max 0 (Mb b)) :=
        Finset.le_sup' (fun b ↦ max 0 (Mb b)) (Finset.mem_univ b)
      linarith
  obtain ⟨M, hM_pos, hM⟩ := hB
  let N : ℝ := ((q * r : ℕ) : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  let δ : ℝ := ε / (N * N * M)
  have hδ_pos : 0 < δ := div_pos hε (mul_pos (mul_pos hN_pos hN_pos) hM_pos)
  have h_all : ∀ᶠ k in atTop, ∀ a b : Fin (q * r), ∀ x ∈ K,
      dist (A x a b) (A_k k x a b) < δ := by
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all]
    intro b
    exact Metric.tendstoUniformlyOn_iff.mp (hA a b) δ hδ_pos
  filter_upwards [h_all] with k hk x hx
  rw [dist_comm, dist_eq_norm]
  have hsub :
      WithLp.toLp 2 (A_k k x *ᵥ (fun b ↦ hcoord b x)) -
        WithLp.toLp 2 (A x *ᵥ (fun b ↦ hcoord b x)) =
      WithLp.toLp 2 (fun a ↦ ∑ b : Fin (q * r), (A_k k x a b - A x a b) * hcoord b x) := by
    ext a
    simp only [PiLp.sub_apply, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
  rw [hsub]
  calc ‖WithLp.toLp 2 (fun a ↦ ∑ b : Fin (q * r), (A_k k x a b - A x a b) * hcoord b x)‖
      ≤ ∑ a : Fin (q * r), |∑ b : Fin (q * r), (A_k k x a b - A x a b) * hcoord b x| :=
        norm_toLp_le_sum_abs _
    _ ≤ ∑ a : Fin (q * r), ∑ b : Fin (q * r), |(A_k k x a b - A x a b) * hcoord b x| :=
        Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Fin (q * r), ∑ b : Fin (q * r), |A_k k x a b - A x a b| * |hcoord b x| := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ abs_mul _ _
    _ ≤ ∑ _a : Fin (q * r), ∑ _b : Fin (q * r), δ * M := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
          mul_le_mul ?_ (hM b x hx) (abs_nonneg _) (by positivity)
        have hdab : dist (A x a b) (A_k k x a b) < δ := hk a b x hx
        rw [Real.dist_eq, abs_sub_comm] at hdab
        exact hdab.le
    _ = ((q * r : ℕ) : ℝ) * (((q * r : ℕ) : ℝ) * (δ * M)) := by simp
    _ = ((q * r : ℕ) : ℝ) / N * (((q * r : ℕ) : ℝ) / N * ε) := by
        dsimp only [δ]; field_simp [hM_pos.ne', hN_pos.ne']
    _ < 1 * (1 * ε) := by
        have hdiv : ((q * r : ℕ) : ℝ) / N < 1 := by
          rw [div_lt_one hN_pos]; dsimp only [N]; linarith
        rcases eq_or_lt_of_le (Nat.cast_nonneg (q * r) : (0 : ℝ) ≤ (q * r : ℕ)) with h0 | hpos
        · simp [← h0, hε]
        · exact mul_lt_mul' hdiv.le (mul_lt_mul_of_pos_right hdiv hε)
            (by positivity) (by positivity)
    _ = ε := by ring

private lemma tendstoUniformlyOn_comp_on_open {q r : ℕ}
    {ΩN : Set (EuclideanSpace ℝ (Fin (q * r)))} (hΩN : IsOpen ΩN)
    {Φ : EuclideanSpace ℝ (Fin (q * r)) → EuclideanSpace ℝ (Fin (q * r))}
    (hΦ_cont : ContinuousOn Φ ΩN)
    {Z_k : ℕ → EuclideanSpace ℝ (Fin (q * r)) → EuclideanSpace ℝ (Fin (q * r))}
    {Z : EuclideanSpace ℝ (Fin (q * r)) → EuclideanSpace ℝ (Fin (q * r))}
    (hZ_cont : ContinuousOn Z ΩN) (hZ_maps : ∀ X ∈ ΩN, Z X ∈ ΩN)
    {K : Set (EuclideanSpace ℝ (Fin (q * r)))} (hK : IsCompact K) (hKΩ : K ⊆ ΩN)
    (hZ_unif : TendstoUniformlyOn Z_k Z atTop K) :
    TendstoUniformlyOn (fun k X ↦ Φ (Z_k k X)) (fun X ↦ Φ (Z X)) atTop K := by
  let K₀ : Set (EuclideanSpace ℝ (Fin (q * r))) := Z '' K
  have hK₀ : IsCompact K₀ := hK.image_of_continuousOn (hZ_cont.mono hKΩ)
  have hK₀Ω : K₀ ⊆ ΩN := by
    rintro _ ⟨X, hX, rfl⟩
    exact hZ_maps X (hKΩ hX)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK₀.exists_cthickening_subset_open hΩN hK₀Ω
  let C₁ : Set (EuclideanSpace ℝ (Fin (q * r))) := Metric.cthickening δ K₀
  have hC₁_compact : IsCompact C₁ := hK₀.cthickening
  have hΦ_unif : UniformContinuousOn Φ C₁ :=
    hC₁_compact.uniformContinuousOn_of_continuous (hΦ_cont.mono hδ_sub)
  rw [Metric.uniformContinuousOn_iff] at hΦ_unif
  rw [Metric.tendstoUniformlyOn_iff] at hZ_unif ⊢
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := hΦ_unif ε hε
  filter_upwards [hZ_unif (min δ η) (lt_min hδ_pos hη_pos)] with k hk X hX
  have hdist : dist (Z X) (Z_k k X) < min δ η := hk X hX
  have hZX_mem : Z X ∈ C₁ := Metric.self_subset_cthickening (δ := δ) K₀ ⟨X, hX, rfl⟩
  have hZk_mem : Z_k k X ∈ C₁ := by
    refine Metric.mem_cthickening_iff.mpr ?_
    have hZ_in : Z X ∈ K₀ := ⟨X, hX, rfl⟩
    refine le_trans (Metric.infEDist_le_edist_of_mem hZ_in) ?_
    rw [edist_comm, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hdist.le.trans (min_le_left _ _))
  exact hη (Z X) hZX_mem (Z_k k X) hZk_mem (hdist.trans_le (min_le_right _ _))

private lemma tendstoUniformlyOn_zero_matrix {α β : Type*} [UniformSpace β]
    (s : Set α) (c : β) :
    TendstoUniformlyOn (fun (_ : ℕ) (_ : α) ↦ c) (fun (_ : α) ↦ c) atTop s := by
  intro u hu
  exact Eventually.of_forall fun _ _ _ ↦ mem_uniformity_of_eq hu rfl

private lemma satisfiesH1_H2_H3_of_blockScheme {q r : ℕ}
    (hq_pos : 0 < q) (hr_gt_one : 1 < r)
    {ΩN : Set (EuclideanSpace ℝ (Fin (q * r)))} {Ωq : Set (EuclideanSpace ℝ (Fin q))}
    (hΩN_open : IsOpen ΩN) (hΩN_ne : ΩN.Nonempty)
    {B_k : ℕ → (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ}
    (hB_cd : ∀ k i a b, ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin q) ↦ B_k k ⇑y i a b) Ωq)
    {v_lim : (Fin q → ℝ) → Fin q → Fin r → ℝ}
    (hv_cd : ∀ i α, ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin q) ↦ v_lim ⇑y i α) Ωq)
    (hB_unif : ∀ i (K : Set (Fin q → ℝ)), IsCompact K →
      K ⊆ (EuclideanSpace.equiv (Fin q) ℝ) '' Ωq →
      TendstoUniformlyOn (fun k Y ↦ B_k k Y i)
        (fun Y ↦ Matrix.vecMulVec (v_lim Y i) 1) atTop K)
    {Φ : EuclideanSpace ℝ (Fin (q * r)) → EuclideanSpace ℝ (Fin (q * r))}
    (hΦ_cd : ContDiffOn ℝ 1 Φ ΩN)
    (hG_maps : ∀ X ∈ ΩN, aggMap q r X ∈ Ωq)
    (hBk_maps : ∀ k : ℕ, ∀ X ∈ ΩN,
      WithLp.toLp 2 (blockDiagMatrix (B_k k (aggMatrix q r *ᵥ ⇑X)) *ᵥ ⇑X) ∈ ΩN)
    (hv_maps : ∀ Y ∈ Ωq,
      WithLp.toLp 2 (rankOneColBlockMatrix (v_lim ⇑Y) *ᵥ ⇑Y) ∈ ΩN)
    (hHk_maps : ∀ k : ℕ, ∀ X ∈ ΩN,
      Φ (WithLp.toLp 2 (blockDiagMatrix (B_k k (aggMatrix q r *ᵥ ⇑X)) *ᵥ ⇑X)) ∈ ΩN)
    (hT_maps : ∀ Y ∈ Ωq,
      Φ (WithLp.toLp 2 (rankOneColBlockMatrix (v_lim ⇑Y) *ᵥ ⇑Y)) ∈ ΩN) :
    let H_k : ℕ → EuclideanSpace ℝ (Fin (q * r)) → EuclideanSpace ℝ (Fin (q * r)) :=
      fun k X ↦ Φ (WithLp.toLp 2 (blockDiagMatrix (B_k k (aggMatrix q r *ᵥ ⇑X)) *ᵥ ⇑X))
    let T : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (q * r)) :=
      fun Y ↦ Φ (WithLp.toLp 2 (rankOneColBlockMatrix (v_lim ⇑Y) *ᵥ ⇑Y))
    let H : EuclideanSpace ℝ (Fin (q * r)) → EuclideanSpace ℝ (Fin (q * r)) := T ∘ aggMap q r
    SatisfiesH1 ΩN H_k H ∧ SatisfiesH2 ΩN H Ωq (aggMap q r) T ∧ SatisfiesH3 ΩN H_k H := by
  intro H_k T H
  let Z_k : ℕ → EuclideanSpace ℝ (Fin (q * r)) → EuclideanSpace ℝ (Fin (q * r)) :=
    fun k X ↦ WithLp.toLp 2 (blockDiagMatrix (B_k k (aggMatrix q r *ᵥ ⇑X)) *ᵥ ⇑X)
  let Z_0 : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (q * r)) :=
    fun Y ↦ WithLp.toLp 2 (rankOneColBlockMatrix (v_lim ⇑Y) *ᵥ ⇑Y)
  let Z_lim : EuclideanSpace ℝ (Fin (q * r)) → EuclideanSpace ℝ (Fin (q * r)) :=
    Z_0 ∘ aggMap q r
  have hZ_lim_eq : ∀ X, Z_lim X = WithLp.toLp 2
      (blockDiagMatrix (fun i ↦ Matrix.vecMulVec (v_lim (aggMatrix q r *ᵥ ⇑X) i) 1) *ᵥ ⇑X) :=
    fun X ↦ by
      dsimp only [Z_lim, Z_0, Function.comp_apply]
      congr 1
      exact (blockDiagMatrix_vecMulVec_mulVec (v_lim (aggMatrix q r *ᵥ ⇑X)) ⇑X).symm
  have hZ_k_cd : ∀ k, ContDiffOn ℝ 1 (Z_k k) ΩN := fun k ↦ by
    refine contDiffOn_toLp_of_coord fun a ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine ContDiffOn.sum fun b _ ↦ ?_
    have hX : ContDiffOn ℝ 1 (fun X : EuclideanSpace ℝ (Fin (q * r)) ↦ X b) ΩN :=
      (contDiffOn_coord b).contDiffOn
    by_cases hp : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
    · simp only [blockDiagMatrix_apply, hp, ↓reduceIte]
      have hB : ContDiffOn ℝ 1 (fun X : EuclideanSpace ℝ (Fin (q * r)) ↦
          B_k k (aggMatrix q r *ᵥ ⇑X) (finProdFinEquiv.symm b).1
            (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2) ΩN :=
        (hB_cd k _ _ _).comp (contDiff_aggMap q r).contDiffOn hG_maps
      simpa only [hp] using hB.mul hX
    · simp only [blockDiagMatrix_apply, hp, ↓reduceIte, zero_mul]
      exact contDiffOn_const
  have hZ_0_cd : ContDiffOn ℝ 1 Z_0 Ωq := by
    refine contDiffOn_toLp_of_coord fun a ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine ContDiffOn.sum fun j _ ↦ ?_
    have hY : ContDiffOn ℝ 1 (fun Y : EuclideanSpace ℝ (Fin q) ↦ Y j) Ωq :=
      (contDiffOn_coord j).contDiffOn
    by_cases hp : (finProdFinEquiv.symm a).1 = j
    · simp only [rankOneColBlockMatrix_apply, hp, ↓reduceIte]
      exact (hv_cd _ _).mul hY
    · simp only [rankOneColBlockMatrix_apply, hp, ↓reduceIte, zero_mul]
      exact contDiffOn_const
  have hT_cd : ContDiffOn ℝ 1 T Ωq := hΦ_cd.comp hZ_0_cd hv_maps
  have hHk_cd : ∀ k, ContDiffOn ℝ 1 (H_k k) ΩN := fun k ↦ hΦ_cd.comp (hZ_k_cd k) (hBk_maps k)
  have hH_cd : ContDiffOn ℝ 1 H ΩN := hT_cd.comp (contDiff_aggMap q r).contDiffOn hG_maps
  have hH_maps : ∀ X ∈ ΩN, H X ∈ ΩN := fun X hX ↦ hT_maps (aggMap q r X) (hG_maps X hX)
  have hZ_lim_maps : ∀ X ∈ ΩN, Z_lim X ∈ ΩN := fun X hX ↦ hv_maps (aggMap q r X) (hG_maps X hX)
  have hZ_lim_cd : ContDiffOn ℝ 1 Z_lim ΩN :=
    hZ_0_cd.comp (contDiff_aggMap q r).contDiffOn hG_maps
  have hH3 : SatisfiesH3 ΩN H_k H := by
    intro K hKΩ hK
    let eQ := EuclideanSpace.equiv (Fin q) ℝ
    let Kq : Set (Fin q → ℝ) := (fun X : EuclideanSpace ℝ (Fin (q * r)) ↦ aggMatrix q r *ᵥ ⇑X) '' K
    have hKq_compact : IsCompact Kq :=
      hK.image (eQ.continuous.comp (contDiff_aggMap q r).continuous)
    have hKq_sub : Kq ⊆ eQ '' Ωq := by
      rintro _ ⟨X, hX, rfl⟩
      exact ⟨aggMap q r X, hG_maps X (hKΩ hX), rfl⟩
    have hA_unif : ∀ a b : Fin (q * r),
        TendstoUniformlyOn
          (fun (k : ℕ) (X : EuclideanSpace ℝ (Fin (q * r))) ↦
            blockDiagMatrix (B_k k (aggMatrix q r *ᵥ ⇑X)) a b)
          (fun (X : EuclideanSpace ℝ (Fin (q * r))) ↦ blockDiagMatrix
            (fun i ↦ Matrix.vecMulVec (v_lim (aggMatrix q r *ᵥ ⇑X) i) 1) a b)
          atTop K := by
      intro a b
      by_cases hp : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
      · simp only [blockDiagMatrix_apply, hp, ↓reduceIte]
        have hi := hB_unif (finProdFinEquiv.symm b).1 Kq hKq_compact hKq_sub
        have hcomp := hi.comp (fun X : EuclideanSpace ℝ (Fin (q * r)) ↦ aggMatrix q r *ᵥ ⇑X)
        have hsub : K ⊆ (fun X : EuclideanSpace ℝ (Fin (q * r)) ↦ aggMatrix q r *ᵥ ⇑X) ⁻¹' Kq :=
          fun X hX ↦ ⟨X, hX, rfl⟩
        have hcompK := hcomp.mono hsub
        have hunif_entry : UniformContinuous (fun A : Matrix (Fin r) (Fin r) ℝ ↦
            A (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2) := by
          change UniformContinuous (fun A : Fin r → Fin r → ℝ ↦
            A (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2)
          exact (Pi.uniformContinuous_proj (fun _ : Fin r ↦ ℝ) _).comp
            (Pi.uniformContinuous_proj (fun _ : Fin r ↦ Fin r → ℝ) _)
        exact hunif_entry.comp_tendstoUniformlyOn hcompK
      · simp only [blockDiagMatrix_apply, hp, ↓reduceIte]
        exact tendstoUniformlyOn_zero_matrix K (0 : ℝ)
    have hZ_unif : TendstoUniformlyOn Z_k Z_lim atTop K := by
      have h := tendstoUniformlyOn_toLp_mulVec_of_entries hK (fun b X ↦ X b)
        (fun b ↦ (contDiffOn_coord b).continuous.continuousOn) hA_unif
      refine h.congr_right fun X _ ↦ ?_
      exact (hZ_lim_eq X).symm
    exact tendstoUniformlyOn_comp_on_open hΩN_open hΦ_cd.continuousOn hZ_lim_cd.continuousOn
      hZ_lim_maps hK hKΩ hZ_unif
  have hH1 : SatisfiesH1 ΩN H_k H := by
    refine ⟨mul_pos hq_pos (by omega), ?_, hHk_maps, hHk_cd, hH_maps, hH_cd, fun X hX ↦ ?_⟩
    · rw [hΩN_open.interior_eq]; exact hΩN_ne
    · have ht := hH3 {X} (Set.singleton_subset_iff.mpr hX) isCompact_singleton
      exact tendstoUniformlyOn_singleton_iff_tendsto.mp ht
  have hH2 : SatisfiesH2 ΩN H Ωq (aggMap q r) T :=
    ⟨by nlinarith, hG_maps, hT_maps, (contDiff_aggMap q r).contDiffOn, hT_cd, fun _ _ ↦ rfl⟩
  exact ⟨hH1, hH2, hH3⟩

end UnifiedReductionHelpers

/-! #### 2b. Verification of H1–H3 and Theorem 1 for `\eqref{mod1}` and `\eqref{mod2}` -/

namespace MetapopulationModel

/-- Model `\eqref{mod1}` satisfies Hypotheses H1, H2, and H3 with reduced system
`\eqref{mod1a}` (`mod1ReducedMap`, `ADE2019.tex:752-795`). -/
theorem mod1_satisfiesH1_H2_H3 {q r : ℕ} (m : MetapopulationModel q r) :
    SatisfiesH1 m.ΩN (mod1Map m.M m.d) (mod1LimitMap m.M m.d) ∧
      SatisfiesH2 m.ΩN (mod1LimitMap m.M m.d) m.Ωq (aggMap q r) (mod1DisaggMap m.M m.d) ∧
      SatisfiesH3 m.ΩN (mod1Map m.M m.d) (mod1LimitMap m.M m.d) := by
  have hr_pos : 0 < r := by have := m.hr_gt_one; omega
  have hnz : NeZero r := ⟨hr_pos.ne'⟩
  have hne : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
  let eQ := EuclideanSpace.equiv (Fin q) ℝ
  let Ωq_pi : Set (Fin q → ℝ) := eQ '' m.Ωq
  have hΩq_pi_open : IsOpen Ωq_pi := eQ.toHomeomorph.isOpenMap m.Ωq m.hΩq_open
  have hv_cd : ∀ i α,
      ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin q) ↦ perronProbVec (m.M ⇑y i) α) m.Ωq :=
    fun i ↦ contDiffOn_perronProbVec_entries (m.hM_contDiff i) (fun y hy ↦ m.hM_prim y hy i)
  have hB_cd : ∀ k i a b, ContDiffOn ℝ 1
      (fun y : EuclideanSpace ℝ (Fin q) ↦ (m.M ⇑y i ^ k) a b) m.Ωq :=
    fun k i ↦ contDiffOn_matrix_pow_entry (m.hM_contDiff i) k
  have hM_pi_cont : ∀ i, ContinuousOn (fun Y : Fin q → ℝ ↦ m.M Y i) Ωq_pi := fun i ↦ by
    change ContinuousOn (fun Y : Fin q → ℝ ↦ (fun a b ↦ m.M Y i a b)) Ωq_pi
    rw [continuousOn_pi]; intro a; rw [continuousOn_pi]; intro b
    refine (m.hM_contDiff i a b).continuousOn.comp eQ.symm.continuous.continuousOn ?_
    rintro Y ⟨y, hy, rfl⟩
    exact hy
  have hB_unif : ∀ i (K : Set (Fin q → ℝ)), IsCompact K → K ⊆ Ωq_pi →
      TendstoUniformlyOn (fun k Y ↦ m.M Y i ^ k)
        (fun Y ↦ Matrix.vecMulVec (perronProbVec (m.M Y i)) 1) atTop K := by
    intro i K hK hKΩ
    have hprop := (tendstoUniformlyOn_pow_exp_mul_and_mul_exp (I := Fin q) (J := Fin r)
      hΩq_pi_open (M := fun Y ↦ m.M Y i) (S := fun _ ↦ 1) (S' := fun _ ↦ 0)
      (hM_pi_cont i) continuousOn_const continuousOn_const
      (fun Y hY ↦ by rcases hY with ⟨y, hy, rfl⟩; exact m.hM_prim y hy i)
      (fun _ _ ↦ by simp) hK hKΩ).1
    intro u hu
    filter_upwards [hprop u hu] with k hk Y hY
    simpa [perronRankOneProj_def] using hk Y hY
  have hres := satisfiesH1_H2_H3_of_blockScheme m.hq_pos m.hr_gt_one m.hΩN_open m.hΩN_nonempty
    (B_k := fun k Y i ↦ m.M Y i ^ k) hB_cd hv_cd hB_unif (contDiffOn_demogMap m.hd_contDiff)
    m.hG_maps
    (fun k X hX ↦ by simpa only [blockDiagMatrix_pow] using m.hM_pow_maps k X hX)
    m.hV_maps
    (fun k X hX ↦ by simpa only [mod1Map_def, blockDiagMatrix_pow] using m.hmod1_maps k X hX)
    m.hT1_maps
  have h_eq1 : (fun (k : ℕ) (X : EuclideanSpace ℝ (Fin (q * r))) ↦
      WithLp.toLp 2 (demogMatrix m.d ((blockDiagMatrix
        (fun i ↦ m.M (aggMatrix q r *ᵥ ⇑X) i ^ k)) *ᵥ ⇑X) *ᵥ ((blockDiagMatrix
        (fun i ↦ m.M (aggMatrix q r *ᵥ ⇑X) i ^ k)) *ᵥ ⇑X))) = mod1Map m.M m.d := by
    funext k X
    simp only [mod1Map_def, blockDiagMatrix_pow]
  have h_eq2 : (fun (Y : EuclideanSpace ℝ (Fin q)) ↦
      WithLp.toLp 2 (demogMatrix m.d ((rankOneColBlockMatrix
        (fun i ↦ perronProbVec (m.M ⇑Y i))) *ᵥ ⇑Y) *ᵥ ((rankOneColBlockMatrix
        (fun i ↦ perronProbVec (m.M ⇑Y i))) *ᵥ ⇑Y))) = mod1DisaggMap m.M m.d := rfl
  rw [h_eq1, h_eq2] at hres
  exact hres

/-- Model `\eqref{mod2}` with fast-rescaled survival satisfies Hypotheses H1, H2, and H3 with
reduced system `\eqref{mod2a}` (`mod2ReducedMap`, `ADE2019.tex:796-836`). -/
theorem mod2_satisfiesH1_H2_H3 {q r : ℕ} (m : MetapopulationModel q r) :
    SatisfiesH1 m.ΩN (mod2Map m.M m.d m.s) (mod2LimitMap m.M m.d m.s) ∧
      SatisfiesH2 m.ΩN (mod2LimitMap m.M m.d m.s) m.Ωq (aggMap q r) (mod2DisaggMap m.M m.d m.s) ∧
      SatisfiesH3 m.ΩN (mod2Map m.M m.d m.s) (mod2LimitMap m.M m.d m.s) := by
  have hr_pos : 0 < r := by have := m.hr_gt_one; omega
  have hnz : NeZero r := ⟨hr_pos.ne'⟩
  have hne : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
  let eQ := EuclideanSpace.equiv (Fin q) ℝ
  let Ωq_pi : Set (Fin q → ℝ) := eQ '' m.Ωq
  have hΩq_pi_open : IsOpen Ωq_pi := eQ.toHomeomorph.isOpenMap m.Ωq m.hΩq_open
  have hv0_cd : ∀ i α,
      ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin q) ↦ perronProbVec (m.M ⇑y i) α) m.Ωq :=
    fun i ↦ contDiffOn_perronProbVec_entries (m.hM_contDiff i) (fun y hy ↦ m.hM_prim y hy i)
  have hlog_cd : ∀ i α, ContDiffOn ℝ 1
      (fun y : EuclideanSpace ℝ (Fin q) ↦ Real.log (m.s ⇑y i α)) m.Ωq := fun i α ↦ by
    refine Real.contDiffOn_log.comp (m.hs_contDiff i α) fun y hy ↦ ?_
    exact (m.hs_pos y hy i α).ne'
  have hgamma_cd : ∀ i, ContDiffOn ℝ 1
      (fun y : EuclideanSpace ℝ (Fin q) ↦ mod2Gamma m.M m.s ⇑y i) m.Ωq := fun i ↦ by
    simp only [mod2Gamma_def]
    exact Real.contDiff_exp.comp_contDiffOn
      (ContDiffOn.sum fun α _ ↦ (hlog_cd i α).mul (hv0_cd i α))
  have hv_cd : ∀ i α, ContDiffOn ℝ 1
      (fun y : EuclideanSpace ℝ (Fin q) ↦ mod2Gamma m.M m.s ⇑y i * perronProbVec (m.M ⇑y i) α)
      m.Ωq := fun i α ↦ (hgamma_cd i).mul (hv0_cd i α)
  let Sk : ℕ → (Fin q → ℝ) → Fin q → Matrix (Fin r) (Fin r) ℝ :=
    fun k Y i ↦ Matrix.diagonal (fun α ↦ (m.s Y i α) ^ ((1 : ℝ) / (k : ℝ)))
  have hSk_cd : ∀ k i a b, ContDiffOn ℝ 1
      (fun y : EuclideanSpace ℝ (Fin q) ↦ Sk k ⇑y i a b) m.Ωq := fun k i a b ↦ by
    simp only [Sk, Matrix.diagonal_apply]
    split_ifs with hab
    · exact ((m.hs_contDiff i a).rpow contDiffOn_const fun y hy ↦ (m.hs_pos y hy i a).ne')
    · exact contDiffOn_const
  have hB_cd : ∀ k i a b, ContDiffOn ℝ 1
      (fun y : EuclideanSpace ℝ (Fin q) ↦ ((Sk k ⇑y i * m.M ⇑y i) ^ k) a b) m.Ωq :=
    fun k i ↦ contDiffOn_matrix_pow_entry
      (contDiffOn_matrix_mul_entry (hSk_cd k i) (m.hM_contDiff i)) k
  have hM_pi_cont : ∀ i, ContinuousOn (fun Y : Fin q → ℝ ↦ m.M Y i) Ωq_pi := fun i ↦ by
    change ContinuousOn (fun Y : Fin q → ℝ ↦ (fun a b ↦ m.M Y i a b)) Ωq_pi
    rw [continuousOn_pi]; intro a; rw [continuousOn_pi]; intro b
    refine (m.hM_contDiff i a b).continuousOn.comp eQ.symm.continuous.continuousOn ?_
    rintro Y ⟨y, hy, rfl⟩
    exact hy
  have hs_pi_cont : ∀ i α, ContinuousOn (fun Y : Fin q → ℝ ↦ m.s Y i α) Ωq_pi := fun i α ↦ by
    refine (m.hs_contDiff i α).continuousOn.comp eQ.symm.continuous.continuousOn ?_
    rintro Y ⟨y, hy, rfl⟩
    exact hy
  have hB_unif : ∀ i (K : Set (Fin q → ℝ)), IsCompact K → K ⊆ Ωq_pi →
      TendstoUniformlyOn (fun k Y ↦ (Sk k Y i * m.M Y i) ^ k)
        (fun Y ↦ Matrix.vecMulVec (mod2Gamma m.M m.s Y i • perronProbVec (m.M Y i)) 1)
        atTop K := by
    intro i K hK hKΩ
    let S : (Fin q → ℝ) → Matrix (Fin r) (Fin r) ℝ :=
      fun Y ↦ Matrix.diagonal (fun α ↦ m.s Y i α)
    let S' : (Fin q → ℝ) → Matrix (Fin r) (Fin r) ℝ :=
      fun Y ↦ Matrix.diagonal (fun α ↦ Real.log (m.s Y i α))
    have hS_cont : ContinuousOn S Ωq_pi := by
      change ContinuousOn (fun Y : Fin q → ℝ ↦ (fun a b ↦ S Y a b)) Ωq_pi
      rw [continuousOn_pi]; intro a; rw [continuousOn_pi]; intro b
      simp only [S, Matrix.diagonal_apply]
      split_ifs
      · exact hs_pi_cont i a
      · exact continuousOn_const
    have hS'_cont : ContinuousOn S' Ωq_pi := by
      change ContinuousOn (fun Y : Fin q → ℝ ↦ (fun a b ↦ S' Y a b)) Ωq_pi
      rw [continuousOn_pi]; intro a; rw [continuousOn_pi]; intro b
      simp only [S', Matrix.diagonal_apply]
      split_ifs
      · refine ContinuousOn.log (hs_pi_cont i a) fun Y hY ↦ ?_
        rcases hY with ⟨y, hy, rfl⟩; exact (m.hs_pos y hy i a).ne'
      · exact continuousOn_const
    have hexp : ∀ Y ∈ Ωq_pi, NormedSpace.exp (S' Y) = S Y := fun Y hY ↦ by
      rw [Matrix.exp_diagonal]
      ext a b
      dsimp only [S]
      rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
      split_ifs with hab
      · rcases hY with ⟨y, hy, rfl⟩
        rw [Pi.exp_def]; dsimp only
        rw [← Real.exp_eq_exp_ℝ]
        change Real.exp (Real.log (m.s ⇑y i a)) = m.s ⇑y i a
        rw [Real.exp_log (m.hs_pos y hy i a)]
      · rfl
    have hprop := (tendstoUniformlyOn_pow_exp_mul_and_mul_exp (I := Fin q) (J := Fin r)
      hΩq_pi_open (M := fun Y ↦ m.M Y i) (S := S) (S' := S')
      (hM_pi_cont i) hS_cont hS'_cont
      (fun Y hY ↦ by rcases hY with ⟨y, hy, rfl⟩; exact m.hM_prim y hy i)
      hexp hK hKΩ).1
    intro u hu
    filter_upwards [hprop u hu] with k hk Y hY
    have hY_pos : ∀ α, 0 < m.s Y i α := by
      rcases hKΩ hY with ⟨y, hy, rfl⟩
      exact fun α ↦ m.hs_pos y hy i α
    have hleft :
        (NormedSpace.exp (((k : ℝ)⁻¹) • S' Y) * m.M Y i) ^ k = (Sk k Y i * m.M Y i) ^ k := by
      congr 2
      ext a b
      have hsmul :
          ((k : ℝ)⁻¹) • S' Y = Matrix.diagonal (fun α ↦ (k : ℝ)⁻¹ * Real.log (m.s Y i α)) := by
        ext α β; by_cases hαβ : α = β <;> simp [S', hαβ, smul_eq_mul]
      rw [hsmul, Matrix.exp_diagonal, Matrix.diagonal_apply]
      dsimp only [Sk]; rw [Matrix.diagonal_apply]
      split_ifs with hab
      · rw [Pi.exp_def]; dsimp only
        rw [← Real.exp_eq_exp_ℝ, Real.rpow_def_of_pos (hY_pos a), mul_comm, one_div]
      · rfl
    have hright :
        Real.exp (∑ a : Fin r, ∑ b : Fin r, S' Y a b * perronProbVec (m.M Y i) b) •
          perronRankOneProj (m.M Y i) =
          Matrix.vecMulVec (mod2Gamma m.M m.s Y i • perronProbVec (m.M Y i)) 1 := by
      have hsum_diag :
          ∑ a : Fin r, ∑ b : Fin r, S' Y a b * perronProbVec (m.M Y i) b =
            ∑ α : Fin r, Real.log (m.s Y i α) * perronProbVec (m.M Y i) α := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp [S']
        · intro b _ hb; simp [S', Ne.symm hb]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hsum_diag]
      ext a b
      simp [mod2Gamma_def, perronRankOneProj_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [← hleft, ← hright]
    exact hk Y hY
  have hpow_eq : ∀ k (X : EuclideanSpace ℝ (Fin (q * r))),
      blockDiagMatrix (fun i ↦
        (Sk k (aggMatrix q r *ᵥ ⇑X) i * m.M (aggMatrix q r *ᵥ ⇑X) i) ^ k) =
      (blockRescaledSurvivalMatrix m.s k (aggMatrix q r *ᵥ ⇑X) *
        blockDiagMatrix (m.M (aggMatrix q r *ᵥ ⇑X))) ^ k := fun k X ↦ by
    rw [blockRescaledSurvivalMatrix_def, blockDiagMatrix_mul, blockDiagMatrix_pow]
  have hres := satisfiesH1_H2_H3_of_blockScheme m.hq_pos m.hr_gt_one m.hΩN_open m.hΩN_nonempty
    (B_k := fun k Y i ↦ (Sk k Y i * m.M Y i) ^ k) hB_cd hv_cd hB_unif
    (contDiffOn_rescaledDemogMap m.hd_contDiff m.hs_pos m.hs_contDiff m.hG_maps)
    m.hG_maps
    (fun k X hX ↦ by rw [hpow_eq]; exact m.hSM_pow_maps k X hX)
    m.hVTilde_maps
    (fun k X hX ↦ by simpa only [mod2Map_def, hpow_eq] using m.hmod2_maps k X hX)
    m.hT2_maps
  have h_eq1 : (fun (k : ℕ) (X : EuclideanSpace ℝ (Fin (q * r))) ↦
      WithLp.toLp 2 (rescaledDemogMatrix m.d m.s
        ((blockDiagMatrix (fun i ↦
          (Sk k (aggMatrix q r *ᵥ ⇑X) i * m.M (aggMatrix q r *ᵥ ⇑X) i) ^ k)) *ᵥ ⇑X) *ᵥ
        ((blockDiagMatrix (fun i ↦
          (Sk k (aggMatrix q r *ᵥ ⇑X) i * m.M (aggMatrix q r *ᵥ ⇑X) i) ^ k)) *ᵥ ⇑X))) =
      mod2Map m.M m.d m.s := by
    funext k X
    simp only [mod2Map_def, hpow_eq]
  have h_eq2 : (fun (Y : EuclideanSpace ℝ (Fin q)) ↦
      WithLp.toLp 2 (rescaledDemogMatrix m.d m.s
        ((rankOneColBlockMatrix
          (fun i ↦ mod2Gamma m.M m.s ⇑Y i • perronProbVec (m.M ⇑Y i))) *ᵥ ⇑Y) *ᵥ
        ((rankOneColBlockMatrix
          (fun i ↦ mod2Gamma m.M m.s ⇑Y i • perronProbVec (m.M ⇑Y i))) *ᵥ ⇑Y))) =
      mod2DisaggMap m.M m.d m.s := rfl
  rw [h_eq1, h_eq2] at hres
  exact hres

/-- Theorem 1(1.a) applied to `\eqref{mod1}`: every hyperbolic locally
asymptotically stable periodic point `Ystar` of `\bar{H}^[m]` (`mod1ReducedMap`) induces an
adapted Stein-ellipsoid trapping region (and fixed point) in every neighborhood of `T Ystar`. -/
theorem mod1_theorem1_1a_nhds {q r m : ℕ} (M : MetapopulationModel q r)
    {Ystar : EuclideanSpace ℝ (Fin q)} (hm : 1 ≤ m) (hY_int : Ystar ∈ interior M.Ωq)
    (hY_hyp : Dynamics.IsDiscreteHyperbolicPt ((mod1ReducedMap M.M M.d)^[m]) Ystar)
    (hY_las : Dynamics.IsDiscreteLocallyAsymptoticallyStable
      ((mod1ReducedMap M.M M.d)^[m]) Ystar)
    (hX_int : mod1DisaggMap M.M M.d Ystar ∈ interior M.ΩN)
    {U : Set (EuclideanSpace ℝ (Fin (q * r)))} (hU_nhds : U ∈ 𝓝 (mod1DisaggMap M.M M.d Ystar)) :
    ∃ C : Set (EuclideanSpace ℝ (Fin (q * r))),
      IsCompact C ∧ Convex ℝ C ∧ C ⊆ U ∧ mod1DisaggMap M.M M.d Ystar ∈ interior C ∧
      ∃ k_U : ℕ, ∀ k ≥ k_U,
        IsTrappingRegion M.ΩN ((mod1Map M.M M.d k)^[m]) C ∧
        ∃ X_k ∈ interior C, Function.IsFixedPt ((mod1Map M.M M.d k)^[m]) X_k := by
  obtain ⟨h1, h2, h3⟩ := M.mod1_satisfiesH1_H2_H3
  exact theorem1_1a_nhds h1 h2 h3 hm hY_int hY_hyp hY_las hX_int hU_nhds

/-- Theorem 1(1.b) applied to `\eqref{mod1}`: orbit capture of the full system.
-/
theorem mod1_theorem1_1b_orbit_capture {q r m : ℕ} (M : MetapopulationModel q r)
    {Ystar : EuclideanSpace ℝ (Fin q)} {X₀ : EuclideanSpace ℝ (Fin (q * r))}
    (hm : 1 ≤ m) (hY_int : Ystar ∈ interior M.Ωq)
    (hY_hyp : Dynamics.IsDiscreteHyperbolicPt ((mod1ReducedMap M.M M.d)^[m]) Ystar)
    (hY_las : Dynamics.IsDiscreteLocallyAsymptoticallyStable
      ((mod1ReducedMap M.M M.d)^[m]) Ystar)
    (hX_int : mod1DisaggMap M.M M.d Ystar ∈ interior M.ΩN) (hX₀ : X₀ ∈ M.ΩN)
    (hlim : Tendsto (fun n : ℕ ↦ (mod1ReducedMap M.M M.d)^[m * n] (aggMap q r X₀))
      atTop (𝓝 Ystar)) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
      ∃ n_δ k_δ : ℕ, ∀ k ≥ k_δ, ∀ n ≥ n_δ,
        (mod1Map M.M M.d k)^[m * n + 1] X₀ ∈ Metric.ball (mod1DisaggMap M.M M.d Ystar) δ := by
  obtain ⟨h1, h2, h3⟩ := M.mod1_satisfiesH1_H2_H3
  exact theorem1_1b_orbit_capture h1 h2 h3 hm hY_int hY_hyp hY_las hX_int hX₀ hlim

/-- Theorem 1(2) applied to `\eqref{mod1}`: instability transfer and sphere escape.
-/
theorem mod1_theorem1_2_exists_escape_and_not_stable {q r m : ℕ} (M : MetapopulationModel q r)
    {Ystar : EuclideanSpace ℝ (Fin q)} (hm : 1 ≤ m) (hY_int : Ystar ∈ interior M.Ωq)
    (hY_hyp : Dynamics.IsDiscreteHyperbolicPt ((mod1ReducedMap M.M M.d)^[m]) Ystar)
    (hY_unstab : ¬ Dynamics.IsDiscreteLyapunovStable ((mod1ReducedMap M.M M.d)^[m]) Ystar)
    (hX_int : mod1DisaggMap M.M M.d Ystar ∈ interior M.ΩN) :
    (¬ Dynamics.IsDiscreteLyapunovStable
      ((mod1LimitMap M.M M.d)^[m]) (mod1DisaggMap M.M M.d Ystar)) ∧
      ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
        ∃ X ∈ M.ΩN, ‖X - mod1DisaggMap M.M M.d Ystar‖ = δ ∧
          ∃ k_δ : ℕ, ∀ k ≥ k_δ,
            (mod1Map M.M M.d k)^[m] X ∉ Metric.closedBall (mod1DisaggMap M.M M.d Ystar) δ ∧
            ¬ Set.MapsTo ((mod1Map M.M M.d k)^[m])
              (Metric.closedBall (mod1DisaggMap M.M M.d Ystar) δ)
              (Metric.closedBall (mod1DisaggMap M.M M.d Ystar) δ) := by
  obtain ⟨h1, h2, h3⟩ := M.mod1_satisfiesH1_H2_H3
  exact theorem1_2_exists_escape_and_not_stable h1 h2 h3 hm hY_int hY_hyp hY_unstab hX_int

/-- Theorem 1(1.a) applied to `\eqref{mod2}`: Stein-ellipsoid trapping regions
in every neighborhood of `\tilde{T} Ystar`. -/
theorem mod2_theorem1_1a_nhds {q r m : ℕ} (M : MetapopulationModel q r)
    {Ystar : EuclideanSpace ℝ (Fin q)} (hm : 1 ≤ m) (hY_int : Ystar ∈ interior M.Ωq)
    (hY_hyp : Dynamics.IsDiscreteHyperbolicPt ((mod2ReducedMap M.M M.d M.s)^[m]) Ystar)
    (hY_las : Dynamics.IsDiscreteLocallyAsymptoticallyStable
      ((mod2ReducedMap M.M M.d M.s)^[m]) Ystar)
    (hX_int : mod2DisaggMap M.M M.d M.s Ystar ∈ interior M.ΩN)
    {U : Set (EuclideanSpace ℝ (Fin (q * r)))}
    (hU_nhds : U ∈ 𝓝 (mod2DisaggMap M.M M.d M.s Ystar)) :
    ∃ C : Set (EuclideanSpace ℝ (Fin (q * r))),
      IsCompact C ∧ Convex ℝ C ∧ C ⊆ U ∧ mod2DisaggMap M.M M.d M.s Ystar ∈ interior C ∧
      ∃ k_U : ℕ, ∀ k ≥ k_U,
        IsTrappingRegion M.ΩN ((mod2Map M.M M.d M.s k)^[m]) C ∧
        ∃ X_k ∈ interior C, Function.IsFixedPt ((mod2Map M.M M.d M.s k)^[m]) X_k := by
  obtain ⟨h1, h2, h3⟩ := M.mod2_satisfiesH1_H2_H3
  exact theorem1_1a_nhds h1 h2 h3 hm hY_int hY_hyp hY_las hX_int hU_nhds

/-- Theorem 1(1.b) applied to `\eqref{mod2}`: orbit capture of `\eqref{mod2}`. -/
theorem mod2_theorem1_1b_orbit_capture {q r m : ℕ} (M : MetapopulationModel q r)
    {Ystar : EuclideanSpace ℝ (Fin q)} {X₀ : EuclideanSpace ℝ (Fin (q * r))}
    (hm : 1 ≤ m) (hY_int : Ystar ∈ interior M.Ωq)
    (hY_hyp : Dynamics.IsDiscreteHyperbolicPt ((mod2ReducedMap M.M M.d M.s)^[m]) Ystar)
    (hY_las : Dynamics.IsDiscreteLocallyAsymptoticallyStable
      ((mod2ReducedMap M.M M.d M.s)^[m]) Ystar)
    (hX_int : mod2DisaggMap M.M M.d M.s Ystar ∈ interior M.ΩN) (hX₀ : X₀ ∈ M.ΩN)
    (hlim : Tendsto (fun n : ℕ ↦ (mod2ReducedMap M.M M.d M.s)^[m * n] (aggMap q r X₀))
      atTop (𝓝 Ystar)) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
      ∃ n_δ k_δ : ℕ, ∀ k ≥ k_δ, ∀ n ≥ n_δ,
        (mod2Map M.M M.d M.s k)^[m * n + 1] X₀ ∈
          Metric.ball (mod2DisaggMap M.M M.d M.s Ystar) δ := by
  obtain ⟨h1, h2, h3⟩ := M.mod2_satisfiesH1_H2_H3
  exact theorem1_1b_orbit_capture h1 h2 h3 hm hY_int hY_hyp hY_las hX_int hX₀ hlim

/-- Theorem 1(2) applied to `\eqref{mod2}`: instability transfer and sphere escape.
-/
theorem mod2_theorem1_2_exists_escape_and_not_stable {q r m : ℕ} (M : MetapopulationModel q r)
    {Ystar : EuclideanSpace ℝ (Fin q)} (hm : 1 ≤ m) (hY_int : Ystar ∈ interior M.Ωq)
    (hY_hyp : Dynamics.IsDiscreteHyperbolicPt ((mod2ReducedMap M.M M.d M.s)^[m]) Ystar)
    (hY_unstab : ¬ Dynamics.IsDiscreteLyapunovStable ((mod2ReducedMap M.M M.d M.s)^[m]) Ystar)
    (hX_int : mod2DisaggMap M.M M.d M.s Ystar ∈ interior M.ΩN) :
    (¬ Dynamics.IsDiscreteLyapunovStable
      ((mod2LimitMap M.M M.d M.s)^[m]) (mod2DisaggMap M.M M.d M.s Ystar)) ∧
      ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
        ∃ X ∈ M.ΩN, ‖X - mod2DisaggMap M.M M.d M.s Ystar‖ = δ ∧
          ∃ k_δ : ℕ, ∀ k ≥ k_δ,
            (mod2Map M.M M.d M.s k)^[m] X ∉ Metric.closedBall (mod2DisaggMap M.M M.d M.s Ystar) δ ∧
            ¬ Set.MapsTo ((mod2Map M.M M.d M.s k)^[m])
              (Metric.closedBall (mod2DisaggMap M.M M.d M.s Ystar) δ)
              (Metric.closedBall (mod2DisaggMap M.M M.d M.s Ystar) δ) := by
  obtain ⟨h1, h2, h3⟩ := M.mod2_satisfiesH1_H2_H3
  exact theorem1_2_exists_escape_and_not_stable h1 h2 h3 hm hY_int hY_hyp hY_unstab hX_int

end MetapopulationModel

end GeneralReduction

end Papers.arxiv_2402_04803

end

end
