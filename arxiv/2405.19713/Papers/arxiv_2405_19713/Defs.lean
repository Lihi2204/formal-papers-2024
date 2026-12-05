module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Wang, JungHo Lee, Lek-Heng Lim,
   "Summing divergent matrix series", arXiv:2405.19713v2, https://arxiv.org/abs/2405.19713v2,
   journal DOI: https://doi.org/10.1007/s00211-025-01493-4. Original preprint copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Core Definitions for Summing Divergent Matrix Series

Shared definitions and basic API lemmas for the formalization of Rongbiao Wang, JungHo Lee, and
Lek-Heng Lim, *Summing divergent matrix series* (`arXiv:2405.19713v2`, Numerische Mathematik, 2025).

## Main declarations

* `Papers.arxiv_2405_19713.partialSum`, `ConvSummable`, `convSum`: conventional matrix series
  partial sums and convergence.
* `Papers.arxiv_2405_19713.NorlundWeight`, `norlundMean`, `NorlundSummable`: matrix Nörlund
  means with positive definite matrix weights.
* `Papers.arxiv_2405_19713.cesaroOrderWeight`, `cesaroMean`, `CesaroSummable`: higher-order
  Cesàro weights `(C, j)` and matrix Cesàro summation.
* `Papers.arxiv_2405_19713.eulerTransform`, `EulerSummable`: matrix Euler transform and
  `(\mathsf{E}, P)` summation.
* `Papers.arxiv_2405_19713.AbelianMeanWeight`, `AbelianMeanSummable`, `AbelSummable`: matrix
  Abelian means and Abel summation.
* `Papers.arxiv_2405_19713.lambertWeight`, `LambertSummable`, `LambertSummableZero`: matrix
  Lambert summation.
* `Papers.arxiv_2405_19713.weakBorelTransform`, `WeakBorelSummable`, `strongBorelTransform`,
  `StrongBorelSummable`, `mittagLefflerTransform`, `MittagLefflerSummable`: weak/strong Borel
  and Mittag-Leffler matrix summation methods.
* `Papers.arxiv_2405_19713.jordanBlockFun`, `primaryMatrixFun`, `fourierCoeffReal`: primary
  matrix function via Jordan normal form and real-line `2π`-periodic Fourier coefficients.
* `Papers.arxiv_2405_19713.maxEntryNorm`, `frobeniusNorm`: entrywise max and Frobenius matrix
  norms with bridge to `Matrix.maxNorm`.
* `Papers.arxiv_2405_19713.FloatArith`, `exactFloatArith`, `roundedFloatArith`, `naiveStopLoop`,
  `naiveStopSum`: floating-point arithmetic model and stopping-criterion recursive summation.

## Source correspondence

Corresponds to Sections 2, 3, 4, 5, and 6 of `arXiv.tex`
(`arXiv:2405.19713v2`, Definitions 2.1, 3.2, 3.4, 3.7, 4.2, 4.4, 4.8, 4.10, 4.12, 4.13).

## Formalization notes

See `Papers/arxiv_2405_19713/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2405_19713

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

/-! ### Disc domains and conventional matrix series convergence -/

/-- The complex open unit disc `{z ∈ ℂ : |z| < 1}`. -/
def openUnitDisc : Set ℂ := {z : ℂ | ‖z‖ < 1}

/-- The complex closed unit disc `{z ∈ ℂ : |z| ≤ 1}`. -/
def closedUnitDisc : Set ℂ := {z : ℂ | ‖z‖ ≤ 1}

@[simp]
theorem mem_openUnitDisc {z : ℂ} : z ∈ openUnitDisc ↔ ‖z‖ < 1 := Iff.rfl

@[simp]
theorem mem_closedUnitDisc {z : ℂ} : z ∈ closedUnitDisc ↔ ‖z‖ ≤ 1 := Iff.rfl

/-- The `n`-th partial sum `S_n = ∑_{k=0}^n A_k` of a matrix sequence `A`. -/
def partialSum {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ k ∈ Finset.range (n + 1), A k

theorem partialSum_def {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    partialSum A n = ∑ k ∈ Finset.range (n + 1), A k := by rfl

@[simp]
theorem partialSum_zero {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    partialSum A 0 = A 0 := by
  simp [partialSum]

@[simp]
theorem partialSum_succ {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    partialSum A (n + 1) = partialSum A n + A (n + 1) := by
  simp [partialSum, Finset.sum_range_succ]

theorem partialSum_add {d : ℕ} (A B : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    partialSum (fun k ↦ A k + B k) n = partialSum A n + partialSum B n := by
  simp [partialSum, Finset.sum_add_distrib]

theorem partialSum_mul_left {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    partialSum (fun k ↦ C * A k) n = C * partialSum A n := by
  simp [partialSum, Finset.mul_sum]

theorem partialSum_mul_right {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (C : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    partialSum (fun k ↦ A k * C) n = partialSum A n * C := by
  simp [partialSum, Finset.sum_mul]

theorem partialSum_smul {d : ℕ} (c : ℂ) (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    partialSum (fun k ↦ c • A k) n = c • partialSum A n := by
  simp [partialSum, Finset.smul_sum]

/-- A matrix series `∑_{k=0}^∞ A_k` is conventionally summable to `S` if its partial sums
`S_n = ∑_{k=0}^n A_k` converge to `S` in the spectral norm topology on `ℂ^{d × d}`. -/
def ConvSummable {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Tendsto (partialSum A) atTop (𝓝 S)

theorem convSummable_iff {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} :
    ConvSummable A S ↔ Tendsto (partialSum A) atTop (𝓝 S) := Iff.rfl

/-- Conventional summability of a series starting at index `k = 1`, i.e., `∑_{k=1}^∞ A_k = S`. -/
def ConvSummableFromOne {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, A k) atTop (𝓝 S)

theorem convSummableFromOne_iff {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} :
    ConvSummableFromOne A S ↔ Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n, A k) atTop (𝓝 S) := Iff.rfl

/-- The conventional sum `lim_{n → ∞} ∑_{k=0}^n A_k` (using `limUnder atTop`). -/
noncomputable def convSum {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  limUnder atTop (partialSum A)

theorem convSum_def {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    convSum A = limUnder atTop (partialSum A) := by rfl

theorem ConvSummable.convSum_eq {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} (h : ConvSummable A S) :
    convSum A = S :=
  h.limUnder_eq

/-- The conventional sum `lim_{n → ∞} ∑_{k=1}^n A_k` starting at index `1`. -/
noncomputable def convSumFromOne {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  limUnder atTop (fun n ↦ ∑ k ∈ Finset.Icc 1 n, A k)

theorem convSumFromOne_def {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    convSumFromOne A = limUnder atTop (fun n ↦ ∑ k ∈ Finset.Icc 1 n, A k) := by rfl

theorem ConvSummableFromOne.convSumFromOne_eq {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} (h : ConvSummableFromOne A S) :
    convSumFromOne A = S :=
  h.limUnder_eq

theorem ConvSummable.unique {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℂ} (h₁ : ConvSummable A S₁) (h₂ : ConvSummable A S₂) :
    S₁ = S₂ :=
  tendsto_nhds_unique h₁ h₂

theorem ConvSummable.of_hasSum {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} (h : HasSum A S) :
    ConvSummable A S := by
  rw [convSummable_iff]
  have h1 := h.tendsto_sum_nat
  exact h1.comp (tendsto_add_atTop_nat 1)

theorem ConvSummable.hasSum_eq_convSum {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} (h : HasSum A S) :
    convSum A = S :=
  (ConvSummable.of_hasSum h).convSum_eq

theorem ConvSummable.tendsto_zero {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} (h : ConvSummable A S) :
    Tendsto A atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ partialSum A (n + 1) - partialSum A n) atTop (𝓝 (S - S)) :=
    (h.comp (tendsto_add_atTop_nat 1)).sub h
  rw [sub_self] at h1
  have h2 : Tendsto (fun n ↦ A (n + 1)) atTop (𝓝 0) := by
    refine h1.congr fun n ↦ ?_
    simp [partialSum_succ]
  exact (tendsto_add_atTop_iff_nat 1).mp h2

theorem ConvSummable.mul_left {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} (C : Matrix (Fin d) (Fin d) ℂ) (h : ConvSummable A S) :
    ConvSummable (fun k ↦ C * A k) (C * S) := by
  rw [convSummable_iff]
  have heq : partialSum (fun k ↦ C * A k) = fun n ↦ C * partialSum A n := by
    ext n i j; simp [partialSum_mul_left]
  rw [heq]
  exact Filter.Tendsto.mul tendsto_const_nhds h

theorem ConvSummable.mul_right {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} (C : Matrix (Fin d) (Fin d) ℂ) (h : ConvSummable A S) :
    ConvSummable (fun k ↦ A k * C) (S * C) := by
  rw [convSummable_iff]
  have heq : partialSum (fun k ↦ A k * C) = fun n ↦ partialSum A n * C := by
    ext n i j; simp [partialSum_mul_right]
  rw [heq]
  exact Filter.Tendsto.mul h tendsto_const_nhds

theorem ConvSummable.add {d : ℕ} {A B : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S T : Matrix (Fin d) (Fin d) ℂ} (hA : ConvSummable A S) (hB : ConvSummable B T) :
    ConvSummable (fun k ↦ A k + B k) (S + T) := by
  rw [convSummable_iff]
  have heq : partialSum (fun k ↦ A k + B k) = fun n ↦ partialSum A n + partialSum B n := by
    ext n i j; simp [partialSum_add]
  rw [heq]
  exact Filter.Tendsto.add hA hB

theorem ConvSummable.smul {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} (c : ℂ) (h : ConvSummable A S) :
    ConvSummable (fun k ↦ c • A k) (c • S) := by
  rw [convSummable_iff]
  have heq : partialSum (fun k ↦ c • A k) = fun n ↦ c • partialSum A n := by
    ext n i j; simp [partialSum_smul]
  rw [heq]
  exact Filter.Tendsto.const_smul h c

/-! ### Section 3.1: Nörlund means and Cesàro summation -/

/-- The weight condition for matrix Nörlund means: each `P_k` is positive definite and
`lim_{k → ∞} ‖(P_0 + ⋯ + P_k)⁻¹‖ * ‖P_k‖ = 0`. -/
def NorlundWeight {d : ℕ} (P : ℕ → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ k, (P k).PosDef) ∧
    Tendsto (fun k ↦ ‖(∑ j ∈ Finset.range (k + 1), P j)⁻¹‖ * ‖P k‖) atTop (𝓝 0)

theorem norlundWeight_iff {d : ℕ} {P : ℕ → Matrix (Fin d) (Fin d) ℂ} :
    NorlundWeight P ↔
      (∀ k, (P k).PosDef) ∧
        Tendsto (fun k ↦ ‖(∑ j ∈ Finset.range (k + 1), P j)⁻¹‖ * ‖P k‖) atTop (𝓝 0) :=
  Iff.rfl

/-- The `n`-th Nörlund mean `(P_0 + ⋯ + P_n)⁻¹ (P_n S_0 + P_{n-1} S_1 + ⋯ + P_0 S_n)`. -/
noncomputable def norlundMean {d : ℕ} (P A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (∑ j ∈ Finset.range (n + 1), P j)⁻¹ *
    ∑ k ∈ Finset.range (n + 1), P (n - k) * partialSum A k

theorem norlundMean_def {d : ℕ} (P A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    norlundMean P A n =
      (∑ j ∈ Finset.range (n + 1), P j)⁻¹ *
        ∑ k ∈ Finset.range (n + 1), P (n - k) * partialSum A k := by rfl

/-- Nörlund summability of `∑ A_k` to `S` with respect to weight sequence `P`. -/
def NorlundSummable {d : ℕ} (P A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Tendsto (norlundMean P A) atTop (𝓝 S)

theorem norlundSummable_iff {d : ℕ} {P A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} :
    NorlundSummable P A S ↔ Tendsto (norlundMean P A) atTop (𝓝 S) := Iff.rfl

/-- The `n`-th Cesàro mean `Σ_n = (1/n) ∑_{k=0}^{n-1} S_k` of a matrix series `A`. -/
noncomputable def cesaroMean {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((n : ℂ)⁻¹) • ∑ k ∈ Finset.range n, partialSum A k

theorem cesaroMean_def {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    cesaroMean A n = ((n : ℂ)⁻¹) • ∑ k ∈ Finset.range n, partialSum A k := by rfl

/-- Cesàro summability of `∑ A_k` to `S`, i.e., `lim_{n → ∞} Σ_n = S`. -/
def CesaroSummable {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Tendsto (cesaroMean A) atTop (𝓝 S)

theorem cesaroSummable_iff {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} :
    CesaroSummable A S ↔ Tendsto (cesaroMean A) atTop (𝓝 S) := Iff.rfl

/-- The `(C, j)` higher-order Cesàro weight matrix (`arXiv.tex:355–359`, where `v2` specifies
`j ∈ ℕ \ {0}`): for `j ≥ 1`, `P_k = binom(k + j - 1, j - 1) I`, while `j = 0` encodes conventional
summation (`P_0 = I`, `P_k = 0` for `k ≥ 1`). -/
def cesaroOrderWeight (j d : ℕ) (k : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  if j = 0 then
    if k = 0 then (1 : Matrix (Fin d) (Fin d) ℂ) else 0
  else
    ((Nat.choose (k + j - 1) (j - 1) : ℕ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

@[simp]
theorem cesaroOrderWeight_zero_zero (d : ℕ) :
    cesaroOrderWeight 0 d 0 = (1 : Matrix (Fin d) (Fin d) ℂ) := by
  simp [cesaroOrderWeight]

@[simp]
theorem cesaroOrderWeight_zero_succ (d k : ℕ) :
    cesaroOrderWeight 0 d (k + 1) = 0 := by
  simp [cesaroOrderWeight]

@[simp]
theorem cesaroOrderWeight_succ (j d k : ℕ) :
    cesaroOrderWeight (j + 1) d k =
      ((Nat.choose (k + j) j : ℕ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  simp [cesaroOrderWeight]

/-! ### Section 3.2: Matrix Euler transform and Euler summation -/

/-- The `P`-Euler transform `ℰ_n^P(A) = ∑_{k=0}^n C(n, k) (I + P)^{-n-1} P^{n-k} A_k`. -/
noncomputable def eulerTransform {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k : ℂ) • ((1 + P)⁻¹ ^ (n + 1) * P ^ (n - k) * A k)

theorem eulerTransform_def {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    eulerTransform P A n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) • ((1 + P)⁻¹ ^ (n + 1) * P ^ (n - k) * A k) := by rfl

/-- Matrix `(\mathsf{E}, P)`-summability of `∑ A_k` to `S`: the Euler-transformed series
`∑_{n=0}^∞ ℰ_n^P(A)` converges conventionally to `S`. -/
def EulerSummable {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ)
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (S : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ConvSummable (eulerTransform P A) S

theorem eulerSummable_iff {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ} :
    EulerSummable P A S ↔ ConvSummable (eulerTransform P A) S := Iff.rfl

/-! ### Section 4.1: Abelian means and Abel summation -/

/-- The weight condition for matrix Abelian means: `0 ≺ P_0 ≺ P_1 ≺ ⋯` in the strict Loewner
order and `lim_{k → ∞} ‖P_k‖ = ∞`. -/
def AbelianMeanWeight {d : ℕ} (P : ℕ → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (P 0).PosDef ∧ (∀ k, (P (k + 1) - P k).PosDef) ∧ Tendsto (fun k ↦ ‖P k‖) atTop atTop

theorem abelianMeanWeight_iff {d : ℕ} {P : ℕ → Matrix (Fin d) (Fin d) ℂ} :
    AbelianMeanWeight P ↔
      (P 0).PosDef ∧ (∀ k, (P (k + 1) - P k).PosDef) ∧
        Tendsto (fun k ↦ ‖P k‖) atTop atTop := Iff.rfl

theorem AbelianMeanWeight.posDef {d : ℕ} {P : ℕ → Matrix (Fin d) (Fin d) ℂ}
    (hP : AbelianMeanWeight P) : ∀ k, (P k).PosDef := by
  intro k
  induction k with
  | zero => exact hP.1
  | succ k ih =>
    have hstep : P (k + 1) = P k + (P (k + 1) - P k) := by abel
    rw [hstep]
    exact ih.add (hP.2.1 k)

/-- Matrix Abelian mean summability of `∑ A_k` to `S` with respect to weight sequence `P`:
`∑_{k=0}^∞ A_k e^{-P_k x}` converges conventionally for all `x > 0` and tends to `S` as
`x → 0⁺`. -/
def AbelianMeanSummable {d : ℕ} (P A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ x : ℝ, 0 < x →
    ∃ L, ConvSummable (fun k ↦ A k * NormedSpace.exp ((-(x : ℂ)) • P k)) L) ∧
  Tendsto (fun x : ℝ ↦ convSum (fun k ↦ A k * NormedSpace.exp ((-(x : ℂ)) • P k)))
    (𝓝[>] 0) (𝓝 S)

theorem abelianMeanSummable_iff {d : ℕ} {P A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} :
    AbelianMeanSummable P A S ↔
      (∀ x : ℝ, 0 < x →
        ∃ L, ConvSummable (fun k ↦ A k * NormedSpace.exp ((-(x : ℂ)) • P k)) L) ∧
      Tendsto (fun x : ℝ ↦ convSum (fun k ↦ A k * NormedSpace.exp ((-(x : ℂ)) • P k)))
        (𝓝[>] 0) (𝓝 S) := Iff.rfl

/-- Matrix Abel summability of `∑_{k=0}^∞ A_k` to `S`: `∑_{k=0}^∞ A_k x^k` converges
conventionally for all `x ∈ (0, 1)` and tends to `S` as `x → 1⁻`. -/
def AbelSummable {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∃ L, ConvSummable (fun k ↦ ((x ^ k : ℝ) : ℂ) • A k) L) ∧
  Tendsto (fun x : ℝ ↦ convSum (fun k ↦ ((x ^ k : ℝ) : ℂ) • A k)) (𝓝[<] 1) (𝓝 S)

theorem abelSummable_iff {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} :
    AbelSummable A S ↔
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∃ L, ConvSummable (fun k ↦ ((x ^ k : ℝ) : ℂ) • A k) L) ∧
      Tendsto (fun x : ℝ ↦ convSum (fun k ↦ ((x ^ k : ℝ) : ℂ) • A k)) (𝓝[<] 1) (𝓝 S) :=
  Iff.rfl

/-- Abel summability starting at index `k = 1`, i.e., `∑_{k=1}^∞ A_k =_A S`. -/
def AbelSummableFromOne {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ x ∈ Set.Ioo (0 : ℝ) 1,
    ∃ L, ConvSummableFromOne (fun k ↦ ((x ^ k : ℝ) : ℂ) • A k) L) ∧
  Tendsto (fun x : ℝ ↦ convSumFromOne (fun k ↦ ((x ^ k : ℝ) : ℂ) • A k)) (𝓝[<] 1) (𝓝 S)

theorem abelSummableFromOne_iff {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} :
    AbelSummableFromOne A S ↔
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ∃ L, ConvSummableFromOne (fun k ↦ ((x ^ k : ℝ) : ℂ) • A k) L) ∧
      Tendsto (fun x : ℝ ↦ convSumFromOne (fun k ↦ ((x ^ k : ℝ) : ℂ) • A k))
        (𝓝[<] 1) (𝓝 S) := Iff.rfl

/-! ### Section 4.2: Matrix Lambert summation -/

/-- The Lambert weight `d_k(x) = (1 - x) k x^k / (1 - x^k)` for `k ≥ 1`, and `1` for `k = 0`. -/
noncomputable def lambertWeight (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 1 else (1 - x) * (k : ℝ) * x ^ k / (1 - x ^ k)

theorem lambertWeight_zero (x : ℝ) : lambertWeight 0 x = 1 := by
  simp [lambertWeight]

theorem lambertWeight_pos {k : ℕ} (hk : 0 < k) (x : ℝ) :
    lambertWeight k x = (1 - x) * (k : ℝ) * x ^ k / (1 - x ^ k) := by
  simp [lambertWeight, hk.ne']

/-- Matrix Lambert summability of `∑_{k=1}^∞ A_k` to `S` (Definition 4.8). -/
def LambertSummable {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ x ∈ Set.Ioo (0 : ℝ) 1,
    ∃ L, ConvSummableFromOne (fun k ↦ ((lambertWeight k x : ℝ) : ℂ) • A k) L) ∧
  Tendsto (fun x : ℝ ↦ convSumFromOne (fun k ↦ ((lambertWeight k x : ℝ) : ℂ) • A k))
    (𝓝[<] 1) (𝓝 S)

theorem lambertSummable_iff {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} :
    LambertSummable A S ↔
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ∃ L, ConvSummableFromOne (fun k ↦ ((lambertWeight k x : ℝ) : ℂ) • A k) L) ∧
      Tendsto (fun x : ℝ ↦ convSumFromOne (fun k ↦ ((lambertWeight k x : ℝ) : ℂ) • A k))
        (𝓝[<] 1) (𝓝 S) := Iff.rfl

/-- Matrix Lambert summability starting at `k = 0` with weight `d_0(x) = 1`. -/
def LambertSummableZero {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ x ∈ Set.Ioo (0 : ℝ) 1,
    ∃ L, ConvSummable (fun k ↦ ((lambertWeight k x : ℝ) : ℂ) • A k) L) ∧
  Tendsto (fun x : ℝ ↦ convSum (fun k ↦ ((lambertWeight k x : ℝ) : ℂ) • A k))
    (𝓝[<] 1) (𝓝 S)

theorem lambertSummableZero_iff {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} :
    LambertSummableZero A S ↔
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        ∃ L, ConvSummable (fun k ↦ ((lambertWeight k x : ℝ) : ℂ) • A k) L) ∧
      Tendsto (fun x : ℝ ↦ convSum (fun k ↦ ((lambertWeight k x : ℝ) : ℂ) • A k))
        (𝓝[<] 1) (𝓝 S) := Iff.rfl

/-! ### Section 4.3: Weak Borel, strong Borel, and Mittag-Leffler summation -/

/-- The weak Borel transform `WB(A)(x) = ∑_{k=0}^∞ S_k x^k / k!`. -/
noncomputable def weakBorelTransform {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (x : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  convSum (fun k ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • partialSum A k)

theorem weakBorelTransform_def {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (x : ℝ) :
    weakBorelTransform A x =
      convSum (fun k ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • partialSum A k) := by rfl

/-- Weak Borel summability of `∑ A_k` to `S`. -/
def WeakBorelSummable {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ x : ℝ, 0 < x →
    ∃ L, ConvSummable (fun k ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • partialSum A k) L) ∧
  Tendsto (fun x : ℝ ↦ ((Real.exp (-x) : ℝ) : ℂ) • weakBorelTransform A x) atTop (𝓝 S)

theorem weakBorelSummable_iff {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} :
    WeakBorelSummable A S ↔
      (∀ x : ℝ, 0 < x →
        ∃ L, ConvSummable (fun k ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • partialSum A k) L) ∧
      Tendsto (fun x : ℝ ↦ ((Real.exp (-x) : ℝ) : ℂ) • weakBorelTransform A x)
        atTop (𝓝 S) := Iff.rfl

/-- The strong Borel transform `SB(A)(x) = ∑_{k=0}^∞ A_k x^k / k!`. -/
noncomputable def strongBorelTransform {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (x : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  convSum (fun k ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A k)

theorem strongBorelTransform_def {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (x : ℝ) :
    strongBorelTransform A x =
      convSum (fun k ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A k) := by rfl

/-- Strong Borel summability of `∑ A_k` to `S`. -/
def StrongBorelSummable {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ t : ℝ, 0 < t →
    ∃ L, ConvSummable (fun k ↦ ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A k) L) ∧
  Tendsto (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, ((Real.exp (-t) : ℝ) : ℂ) • strongBorelTransform A t)
    atTop (𝓝 S)

theorem strongBorelSummable_iff {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} :
    StrongBorelSummable A S ↔
      (∀ t : ℝ, 0 < t →
        ∃ L, ConvSummable (fun k ↦ ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A k) L) ∧
      Tendsto
        (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, ((Real.exp (-t) : ℝ) : ℂ) • strongBorelTransform A t)
        atTop (𝓝 S) := Iff.rfl

/-- The Mittag-Leffler transform `∑_{k=0}^∞ A_k x^{α k} / Γ(1 + α k)` for `α > 0`. -/
noncomputable def mittagLefflerTransform {d : ℕ} (α : ℝ)
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (x : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  convSum (fun k ↦
    (((x ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ))) : ℝ) : ℂ) • A k)

theorem mittagLefflerTransform_def {d : ℕ} (α : ℝ)
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (x : ℝ) :
    mittagLefflerTransform α A x =
      convSum (fun k ↦
        (((x ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ))) : ℝ) : ℂ) • A k) := by rfl

/-- Matrix Mittag-Leffler summability of `∑ A_k` to `S` with parameter `α > 0`. -/
def MittagLefflerSummable {d : ℕ} (α : ℝ) (A : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (S : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  0 < α ∧
  (∀ t : ℝ, 0 < t →
    ∃ L, ConvSummable
      (fun k ↦ (((t ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ))) : ℝ) : ℂ) • A k) L) ∧
  Tendsto
    (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, ((Real.exp (-t) : ℝ) : ℂ) • mittagLefflerTransform α A t)
    atTop (𝓝 S)

theorem mittagLefflerSummable_iff {d : ℕ} {α : ℝ} {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    {S : Matrix (Fin d) (Fin d) ℂ} :
    MittagLefflerSummable α A S ↔
      0 < α ∧
      (∀ t : ℝ, 0 < t →
        ∃ L, ConvSummable
          (fun k ↦ (((t ^ (α * (k : ℝ)) / Real.Gamma (1 + α * (k : ℝ))) : ℝ) : ℂ) • A k) L) ∧
      Tendsto
        (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, ((Real.exp (-t) : ℝ) : ℂ) • mittagLefflerTransform α A t)
        atTop (𝓝 S) := Iff.rfl

/-! ### Primary matrix function and real-line Fourier coefficients -/

/-- The matrix function `f(J)` of an upper Jordan block `J` of size `m` with real eigenvalue `μ`,
whose `(i, j)` entry for `i ≤ j` is `f^{(j - i)}(μ) / (j - i)!`. -/
noncomputable def jordanBlockFun (f : ℝ → ℂ) (m : ℕ) (μ : ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦
    if (i : ℕ) ≤ j then
      iteratedDeriv ((j : ℕ) - i) f μ / (((j : ℕ) - i).factorial : ℂ)
    else 0

theorem jordanBlockFun_apply (f : ℝ → ℂ) (m : ℕ) (μ : ℝ) (i j : Fin m) :
    jordanBlockFun f m μ i j =
      if (i : ℕ) ≤ j then
        iteratedDeriv ((j : ℕ) - i) f μ / (((j : ℕ) - i).factorial : ℂ)
      else 0 := by rfl

/-- The primary matrix function `f(X)` for `f : ℝ → ℂ` and `X ∈ ℂ^{d × d}` with real spectrum,
defined via a Jordan decomposition of `X`. Independence of the chosen Jordan decomposition is
established in `Papers.arxiv_2405_19713.primaryMatrixFun_eq_conj_jordan`. -/
noncomputable def primaryMatrixFun {d : ℕ} (f : ℝ → ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  let hJ := Matrix.exists_isSimilar_jordanNormalMatrix X
  let r := hJ.choose_spec.choose
  let μ := hJ.choose_spec.choose_spec.choose
  let hsum := hJ.choose_spec.choose_spec.choose_spec.choose
  let hsim := hJ.choose_spec.choose_spec.choose_spec.choose_spec.2
  let P := (Matrix.isSimilar_iff.mp hsim).choose
  P.inv * Matrix.sigmaBlockDiag r hsum (fun i ↦ jordanBlockFun f (r i) (μ i).re) * P.val

/-- `primaryMatrixFun f X` is realized by a Jordan decomposition of `X` with positive block
sizes. -/
theorem primaryMatrixFun_exists_jordan {d : ℕ} (f : ℝ → ℂ) (X : Matrix (Fin d) (Fin d) ℂ) :
    ∃ (p : ℕ) (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = d)
      (P : (Matrix (Fin d) (Fin d) ℂ)ˣ),
      (∀ i, 0 < r i) ∧
      P.val * X * P.inv = Matrix.jordanNormalMatrix r μ hsum ∧
      primaryMatrixFun f X =
        P.inv * Matrix.sigmaBlockDiag r hsum (fun i ↦ jordanBlockFun f (r i) (μ i).re) * P.val := by
  let hJ := Matrix.exists_isSimilar_jordanNormalMatrix X
  let p := hJ.choose
  let r := hJ.choose_spec.choose
  let μ := hJ.choose_spec.choose_spec.choose
  let hsum := hJ.choose_spec.choose_spec.choose_spec.choose
  let hpos := hJ.choose_spec.choose_spec.choose_spec.choose_spec.1
  let hsim := hJ.choose_spec.choose_spec.choose_spec.choose_spec.2
  let P := (Matrix.isSimilar_iff.mp hsim).choose
  exact ⟨p, r, μ, hsum, P, hpos, (Matrix.isSimilar_iff.mp hsim).choose_spec, rfl⟩

/-- The `k`-th Fourier coefficient `(1 / 2π) ∫_{-π}^{π} f(t) e^{-ikt} dt` of `f : ℝ → ℂ`. -/
noncomputable def fourierCoeffReal (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ t in (-Real.pi)..Real.pi, f t * Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ)))

theorem fourierCoeffReal_def (f : ℝ → ℂ) (k : ℤ) :
    fourierCoeffReal f k =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi, f t * Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ))) := by rfl

/-! ### Entrywise max and Frobenius matrix norms with canonical bridges -/

/-- The elementwise maximum entry norm `max_{i,j} ‖B i j‖` on finite matrices. -/
noncomputable def maxEntryNorm {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (B : Matrix m n 𝕜) : ℝ :=
  @Norm.norm (Matrix m n 𝕜) Matrix.seminormedAddCommGroup.toNorm B

theorem maxEntryNorm_def {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (B : Matrix m n 𝕜) :
    maxEntryNorm B = @Norm.norm (Matrix m n 𝕜) Matrix.seminormedAddCommGroup.toNorm B := by rfl

theorem maxEntryNorm_nonneg {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (B : Matrix m n 𝕜) : 0 ≤ maxEntryNorm B := by
  let _ : SeminormedAddCommGroup (Matrix m n 𝕜) := Matrix.seminormedAddCommGroup
  exact norm_nonneg B

theorem norm_apply_le_maxEntryNorm {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (B : Matrix m n 𝕜) (i : m) (j : n) : ‖B i j‖ ≤ maxEntryNorm B := by
  let _ : SeminormedAddCommGroup (Matrix m n 𝕜) := Matrix.seminormedAddCommGroup
  exact Matrix.norm_apply_le_norm B

theorem abs_apply_le_maxEntryNorm {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (i : m) (j : n) : |B i j| ≤ maxEntryNorm B := by
  simpa only [Real.norm_eq_abs] using norm_apply_le_maxEntryNorm B i j

theorem maxEntryNorm_le_iff {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    {r : ℝ} (hr : 0 ≤ r) {B : Matrix m n 𝕜} :
    maxEntryNorm B ≤ r ↔ ∀ i j, ‖B i j‖ ≤ r := by
  let _ : SeminormedAddCommGroup (Matrix m n 𝕜) := Matrix.seminormedAddCommGroup
  exact Matrix.norm_le_iff hr

/-- Bridge between `maxEntryNorm` on real matrices and canonical `Matrix.maxNorm`. -/
@[simp]
theorem maxEntryNorm_eq_maxNorm {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    maxEntryNorm B = Matrix.maxNorm B := by
  refine le_antisymm ?_ ?_
  · rw [maxEntryNorm_le_iff (Matrix.maxNorm_nonneg B)]
    intro i j
    simpa only [Real.norm_eq_abs] using
      (Matrix.maxNorm_le_iff (Matrix.maxNorm_nonneg B)).mp le_rfl i j
  · rw [Matrix.maxNorm_le_iff (maxEntryNorm_nonneg B)]
    exact abs_apply_le_maxEntryNorm B

theorem maxEntryNorm_eq_sup' {m n : Type*} [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    (B : Matrix m n ℝ) :
    maxEntryNorm B =
      (Finset.univ : Finset (m × n)).sup' Finset.univ_nonempty (fun p ↦ |B p.1 p.2|) := by
  refine le_antisymm ?_ ?_
  · have hnn : 0 ≤ (Finset.univ : Finset (m × n)).sup' Finset.univ_nonempty
        (fun p ↦ |B p.1 p.2|) :=
      (abs_nonneg _).trans (Finset.le_sup' (fun p : m × n ↦ |B p.1 p.2|)
        (Finset.mem_univ (Classical.arbitrary m, Classical.arbitrary n)))
    rw [maxEntryNorm_le_iff hnn]
    intro i j
    simpa only [Real.norm_eq_abs] using
      Finset.le_sup' (fun p : m × n ↦ |B p.1 p.2|) (Finset.mem_univ (i, j))
  · exact Finset.sup'_le _ _ fun p _ ↦ abs_apply_le_maxEntryNorm B p.1 p.2

/-- The Frobenius norm `‖A‖_F = (∑ i j, ‖A i j‖^2)^(1/2)` on finite matrices. -/
noncomputable def frobeniusNorm {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (A : Matrix m n 𝕜) : ℝ :=
  @Norm.norm (Matrix m n 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm A

theorem frobeniusNorm_def {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (A : Matrix m n 𝕜) :
    frobeniusNorm A = (∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  let _ : SeminormedAddCommGroup (Matrix m n 𝕜) := Matrix.frobeniusSeminormedAddCommGroup
  exact Matrix.frobenius_norm_def A

theorem frobeniusNorm_nonneg {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (A : Matrix m n 𝕜) : 0 ≤ frobeniusNorm A := by
  let _ : SeminormedAddCommGroup (Matrix m n 𝕜) := Matrix.frobeniusSeminormedAddCommGroup
  exact norm_nonneg A

theorem frobeniusNorm_sq {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (A : Matrix m n 𝕜) : frobeniusNorm A ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [frobeniusNorm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two]
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Bridge to `TauCeti.Analysis.Matrix.Frobenius` expressing `frobeniusNorm A ^ 2` via
`Complex.normSq`. -/
theorem frobeniusNorm_sq_eq_sum_normSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusNorm A ^ 2 = ∑ i : m, ∑ j : n, Complex.normSq (A i j) := by
  let _ : SeminormedAddCommGroup (Matrix m n ℂ) := Matrix.frobeniusSeminormedAddCommGroup
  exact Matrix.frobenius_norm_sq_eq_sum_normSq A

/-- Unitary invariance of `frobeniusNorm` via `TauCeti.Analysis.Matrix.Frobenius`. -/
theorem frobeniusNorm_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U A : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    frobeniusNorm (Uᴴ * A * U) = frobeniusNorm A := by
  refine (sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
  simpa only [frobeniusNorm] using Matrix.frobenius_norm_sq_conj_unitary U A hU

theorem frobeniusNorm_add_le {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (A B : Matrix m n 𝕜) : frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  let _ : SeminormedAddCommGroup (Matrix m n 𝕜) := Matrix.frobeniusSeminormedAddCommGroup
  exact norm_add_le A B

theorem frobeniusNorm_sum_le {ι m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (s : Finset ι) (f : ι → Matrix m n 𝕜) :
    frobeniusNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, frobeniusNorm (f k) := by
  let _ : SeminormedAddCommGroup (Matrix m n 𝕜) := Matrix.frobeniusSeminormedAddCommGroup
  exact norm_sum_le s f

theorem frobeniusNorm_neg {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (A : Matrix m n 𝕜) : frobeniusNorm (-A) = frobeniusNorm A := by
  let _ : SeminormedAddCommGroup (Matrix m n 𝕜) := Matrix.frobeniusSeminormedAddCommGroup
  exact norm_neg A

theorem frobeniusNorm_sub_le {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (A B : Matrix m n 𝕜) : frobeniusNorm (A - B) ≤ frobeniusNorm A + frobeniusNorm B := by
  let _ : SeminormedAddCommGroup (Matrix m n 𝕜) := Matrix.frobeniusSeminormedAddCommGroup
  exact norm_sub_le A B

theorem frobeniusNorm_smul {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (c : 𝕜) (A : Matrix m n 𝕜) : frobeniusNorm (c • A) = ‖c‖ * frobeniusNorm A := by
  let _ : SeminormedAddCommGroup (Matrix m n 𝕜) := Matrix.frobeniusSeminormedAddCommGroup
  let _ : NormedSpace 𝕜 (Matrix m n 𝕜) := Matrix.frobeniusNormedSpace
  exact norm_smul c A

/-! ### Floating-point arithmetic model and stopping-criterion summation -/

/-- Standard floating-point arithmetic model with unit roundoff `u ≥ 0`:
`fl(a ± b) = (a ± b)(1 + δ)` with `|δ| ≤ u`. -/
structure FloatArith (u : ℝ) where
  /-- Floating-point addition `fl(a + b)`. -/
  flAdd : ℝ → ℝ → ℝ
  /-- Floating-point subtraction `fl(a - b)`. -/
  flSub : ℝ → ℝ → ℝ
  /-- Nonnegativity of unit roundoff `u`. -/
  u_nonneg : 0 ≤ u
  /-- Rounding error specification for floating-point addition. -/
  flAdd_spec : ∀ a b : ℝ, ∃ δ : ℝ, |δ| ≤ u ∧ flAdd a b = (a + b) * (1 + δ)
  /-- Rounding error specification for floating-point subtraction. -/
  flSub_spec : ∀ a b : ℝ, ∃ δ : ℝ, |δ| ≤ u ∧ flSub a b = (a - b) * (1 + δ)

/-- Bridge from `FloatArith.flAdd` to canonical `FloatingPoint.IsFloatRound`. -/
theorem FloatArith.isFloatRound_flAdd {u : ℝ} (fl : FloatArith u) (a b : ℝ) :
    FloatingPoint.IsFloatRound u (a + b) (fl.flAdd a b) :=
  (FloatingPoint.isFloatRound_iff u (a + b) (fl.flAdd a b)).mpr (fl.flAdd_spec a b)

/-- Bridge from `FloatArith.flSub` to canonical `FloatingPoint.IsFloatRound`. -/
theorem FloatArith.isFloatRound_flSub {u : ℝ} (fl : FloatArith u) (a b : ℝ) :
    FloatingPoint.IsFloatRound u (a - b) (fl.flSub a b) :=
  (FloatingPoint.isFloatRound_iff u (a - b) (fl.flSub a b)).mpr (fl.flSub_spec a b)

/-- Construct a `FloatArith u` model from canonical `FloatingPoint.flAdd` and `FloatingPoint.flSub`
perturbation functions bounded by `u`. -/
def FloatArith.ofPerturbations {u : ℝ} (hu : 0 ≤ u) (δAdd δSub : ℝ → ℝ → ℝ)
    (hAdd : ∀ a b, |δAdd a b| ≤ u) (hSub : ∀ a b, |δSub a b| ≤ u) : FloatArith u where
  flAdd a b := FloatingPoint.flAdd a b (δAdd a b)
  flSub a b := FloatingPoint.flSub a b (δSub a b)
  u_nonneg := hu
  flAdd_spec a b := ⟨δAdd a b, hAdd a b, FloatingPoint.flAdd_def a b (δAdd a b)⟩
  flSub_spec a b := ⟨δSub a b, hSub a b, FloatingPoint.flSub_def a b (δSub a b)⟩

/-- Exact real arithmetic instantiates `FloatArith u` for any `u ≥ 0` (in particular `u = 0`). -/
def exactFloatArith (u : ℝ) (hu : 0 ≤ u) : FloatArith u where
  flAdd a b := a + b
  flSub a b := a - b
  u_nonneg := hu
  flAdd_spec a b := ⟨0, by simpa using hu, by ring⟩
  flSub_spec a b := ⟨0, by simpa using hu, by ring⟩

/-- Non-exact rounded arithmetic witness achieving worst-case roundoff `u` for any `u ≥ 0`. -/
def roundedFloatArith (u : ℝ) (hu : 0 ≤ u) : FloatArith u where
  flAdd a b := (a + b) * (1 + u)
  flSub a b := (a - b) * (1 - u)
  u_nonneg := hu
  flAdd_spec a b := ⟨u, by rw [abs_of_nonneg hu], rfl⟩
  flSub_spec a b := ⟨-u, by rw [abs_neg, abs_of_nonneg hu], by ring⟩

/-- Recursive helper for naive stopping-criterion summation (`arXiv.tex:1077–1087`):
starting at step `k` with partial accumulator `s` and `rem` steps remaining, stops immediately
with `s` when `|a k| < ε` or `rem = 0`, and otherwise sets `s ← fl.flAdd s (a (k + 1))`. -/
noncomputable def naiveStopLoop {u : ℝ} (fl : FloatArith u) (a : ℕ → ℝ) (ε : ℝ) :
    ℕ → ℕ → ℝ → ℝ
  | 0, _, s => s
  | rem + 1, k, s =>
    if |a k| < ε then s
    else naiveStopLoop fl a ε rem (k + 1) (fl.flAdd s (a (k + 1)))

@[simp]
theorem naiveStopLoop_zero {u : ℝ} (fl : FloatArith u) (a : ℕ → ℝ) (ε : ℝ) (k : ℕ) (s : ℝ) :
    naiveStopLoop fl a ε 0 k s = s := by
  simp [naiveStopLoop]

theorem naiveStopLoop_succ {u : ℝ} (fl : FloatArith u) (a : ℕ → ℝ) (ε : ℝ)
    (rem k : ℕ) (s : ℝ) :
    naiveStopLoop fl a ε (rem + 1) k s =
      if |a k| < ε then s
      else naiveStopLoop fl a ε rem (k + 1) (fl.flAdd s (a (k + 1))) := by
  simp [naiveStopLoop]

/-- Naive recursive summation with termination criterion `|a_k| < ε` (`arXiv.tex:1077–1087`):
initializes `s ← a 0` at `k = 0` and iterates `s ← fl(s + a_{k+1})` until `|a_k| < ε` or
`maxSteps` additions have been performed. -/
noncomputable def naiveStopSum {u : ℝ} (fl : FloatArith u) (a : ℕ → ℝ) (ε : ℝ) (maxSteps : ℕ) : ℝ :=
  naiveStopLoop fl a ε maxSteps 0 (a 0)

theorem naiveStopSum_def {u : ℝ} (fl : FloatArith u) (a : ℕ → ℝ) (ε : ℝ) (maxSteps : ℕ) :
    naiveStopSum fl a ε maxSteps = naiveStopLoop fl a ε maxSteps 0 (a 0) := by
  simp [naiveStopSum]

end Papers.arxiv_2405_19713
