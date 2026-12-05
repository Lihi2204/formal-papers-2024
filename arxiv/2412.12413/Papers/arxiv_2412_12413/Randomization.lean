module

public import PaperLib.LinearAlgebra.QuantumInformation.SubspaceSuboptimality
public import PaperLib.Probability.RandomMatrix.RealGaussianSeries
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Papers.arxiv_2412_12413.Defs
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Senen-Cerda, "The suboptimality
   ratio of projective measurements restricted to low-rank subspaces", arXiv:2412.12413 (v1),
   https://arxiv.org/abs/2412.12413v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Gaussian Randomization and Trace Symmetrization Bounds

Formalization in Lean with standard axioms of the Gaussian randomization and trace symmetrization
inequalities from Albert Senen-Cerda, *"The suboptimality ratio of projective measurements
restricted to low-rank subspaces"*, `arXiv:2412.12413v1` (Section 4.3).

## Main declarations

- `Papers.arxiv_2412_12413.adjointTensorOp`,
  `Papers.arxiv_2412_12413.adjointTensorOp_def`,
  `Papers.arxiv_2412_12413.adjointTensorOp_apply`,
  `Papers.arxiv_2412_12413.adjointTensorOp_tensorProduct`: adjoint conjugation
  $\mathsf{Ad}_J[M] = (J \otimes J)\, M\, (J \otimes J)^\dagger$ on $S \otimes_{\mathbb{C}} S$
  and its action on elementary tensor operators.
- `Papers.arxiv_2412_12413.IsSeparablePositiveTensor`,
  `Papers.arxiv_2412_12413.isSeparablePositiveTensor_def`,
  `Papers.arxiv_2412_12413.isSeparablePositiveTensor_iff`,
  `Papers.arxiv_2412_12413.isSeparablePositiveTensor_tensorProduct`,
  `Papers.arxiv_2412_12413.isSeparablePositiveTensor_zero`,
  `Papers.arxiv_2412_12413.isSeparablePositiveTensor_add`,
  `Papers.arxiv_2412_12413.isSeparablePositiveTensor_smul`: separable positive cone on
  $S \otimes_{\mathbb{C}} S$ and cone closure lemmas.
- `Papers.arxiv_2412_12413.biweightedPMTrace`,
  `Papers.arxiv_2412_12413.biweightedPMTrace_def`,
  `Papers.arxiv_2412_12413.biweightedPMTrace_apply`,
  `Papers.arxiv_2412_12413.biweightedPMTrace_nonneg`,
  `Papers.arxiv_2412_12413.biweightedPMTrace_eq_tensor_trace`,
  `Papers.arxiv_2412_12413.biweightedPMTrace_self`: biweighted projective measurement trace
  functional, nonnegativity, tensor-product identity, and diagonal specialization.
- `Papers.arxiv_2412_12413.re_trace_mul_conj_convex`: convexity of
  $G \mapsto \mathrm{Re}\,\mathrm{Tr}(A G B G^\dagger)$ for positive operators $A, B$.
- `Papers.arxiv_2412_12413.re_trace_symmetrization_quadrature`: trace symmetrization quadrature
  inequality for separable positive tensor operators.
- `Papers.arxiv_2412_12413.sum_re_trace_weightedPM_le_expectation_biweighted`,
  `Papers.arxiv_2412_12413.sum_re_trace_weightedPM_le_three_mul_expectation`: Gaussian series
  randomization bounds on `gaussianWeightOp` decoupling the partition size $T$ from sums of
  weighted projective measurements.

## Source correspondence

- `arXiv:2412.12413` +
  `Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex`:
  - Eq. `\eqref{eqn:def_adjoint}`: `adjointTensorOp`, `adjointTensorOp_tensorProduct`
  - Eq. `\eqref{eqn:def_separable_operators}`: `IsSeparablePositiveTensor`
  - Eq. `\eqref{eqn:candidate_variable}`: `biweightedPMTrace`, `biweightedPMTrace_nonneg`,
    `biweightedPMTrace_eq_tensor_trace`
  - Lemma `\ref{lemma:trace_convexity}`: `re_trace_mul_conj_convex`
  - Lemma `\ref{lem:trace_symmetrization_quadrature}`: `re_trace_symmetrization_quadrature`
  - Eq. `\eqref{eqn:definition_L_hat}`: `gaussianWeightOp` (from `Defs.lean`)
  - Lemma `\ref{lem:lower_bound_expectation_by_objective_function}`:
    `sum_re_trace_weightedPM_le_expectation_biweighted`
  - Lemma `\ref{lem:upper_bound_expectation}`:
    `sum_re_trace_weightedPM_le_three_mul_expectation`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory QuantumInformation TauCeti TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal
  TensorProduct

namespace Papers.arxiv_2412_12413

/-! ### Tensor Adjoint Conjugation, Separable Positive Operators, and Biweighted Traces -/

section TensorAdjointAndSeparable

/-- Adjoint conjugation $\mathsf{Ad}_J[M] = (J \otimes J)\, M\, (J \otimes J)^\dagger$ of an
endomorphism $M$ on $S \otimes_{\mathbb{C}} S$ by $J : S \to_{\mathbb{C}} S$. -/
def adjointTensorOp {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (J : S →ₗ[ℂ] S)
    (M : (S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) : (S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S) :=
  TensorProduct.map J J * M * LinearMap.adjoint (TensorProduct.map J J)

theorem adjointTensorOp_def {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (J : S →ₗ[ℂ] S)
    (M : (S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) :
    adjointTensorOp J M =
      TensorProduct.map J J * M * LinearMap.adjoint (TensorProduct.map J J) := rfl

@[simp, grind =]
theorem adjointTensorOp_apply {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (J : S →ₗ[ℂ] S)
    (M : (S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) (x : S ⊗[ℂ] S) :
    adjointTensorOp J M x =
      TensorProduct.map J J (M (LinearMap.adjoint (TensorProduct.map J J) x)) := rfl

theorem adjointTensorOp_tensorProduct {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (J A B : S →ₗ[ℂ] S) :
    adjointTensorOp J (TensorProduct.map A B) =
      TensorProduct.map (J * A * LinearMap.adjoint J) (J * B * LinearMap.adjoint J) := by
  rw [adjointTensorOp_def, TensorProduct.adjoint_map]
  ext x y
  simp [mul_apply_eq_comp]

private lemma adjointTensorOp_add {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (J : S →ₗ[ℂ] S) (M N : (S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) :
    adjointTensorOp J (M + N) = adjointTensorOp J M + adjointTensorOp J N := by
  simp only [adjointTensorOp_def]
  noncomm_ring

private lemma adjointTensorOp_smul {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (J : S →ₗ[ℂ] S) (c : ℂ) (M : (S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) :
    adjointTensorOp J (c • M) = c • adjointTensorOp J M := by
  simp only [adjointTensorOp_def, mul_smul_comm, smul_mul_assoc]

/-- Separable positive cone on $S \otimes_{\mathbb{C}} S$ consisting of finite nonnegative real
linear combinations of elementary tensor products of positive operators. -/
def IsSeparablePositiveTensor {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (C : (S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) : Prop :=
  ∃ a : ℕ, ∃ (lam : Fin a → ℝ) (A B : Fin a → (S →ₗ[ℂ] S)),
    (∀ i, 0 ≤ lam i) ∧ (∀ i, (A i).IsPositive) ∧ (∀ i, (B i).IsPositive) ∧
      C = ∑ i, (lam i : ℂ) • TensorProduct.map (A i) (B i)

theorem isSeparablePositiveTensor_def {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] (C : (S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) :
    IsSeparablePositiveTensor C =
      (∃ a : ℕ, ∃ (lam : Fin a → ℝ) (A B : Fin a → (S →ₗ[ℂ] S)),
        (∀ i, 0 ≤ lam i) ∧ (∀ i, (A i).IsPositive) ∧ (∀ i, (B i).IsPositive) ∧
          C = ∑ i, (lam i : ℂ) • TensorProduct.map (A i) (B i)) := rfl

@[simp, grind =]
theorem isSeparablePositiveTensor_iff {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] (C : (S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) :
    IsSeparablePositiveTensor C ↔
      ∃ a : ℕ, ∃ (lam : Fin a → ℝ) (A B : Fin a → (S →ₗ[ℂ] S)),
        (∀ i, 0 ≤ lam i) ∧ (∀ i, (A i).IsPositive) ∧ (∀ i, (B i).IsPositive) ∧
          C = ∑ i, (lam i : ℂ) • TensorProduct.map (A i) (B i) := Iff.rfl

theorem isSeparablePositiveTensor_tensorProduct {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] {A B : S →ₗ[ℂ] S} (hA : A.IsPositive) (hB : B.IsPositive) :
    IsSeparablePositiveTensor (TensorProduct.map A B) := by
  refine ⟨1, fun _ ↦ 1, fun _ ↦ A, fun _ ↦ B, fun _ ↦ zero_le_one,
    fun _ ↦ hA, fun _ ↦ hB, ?_⟩
  simp

theorem isSeparablePositiveTensor_zero {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] :
    IsSeparablePositiveTensor (0 : (S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) := by
  refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
    fun i ↦ i.elim0, ?_⟩
  simp

theorem isSeparablePositiveTensor_add {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {C D : (S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)}
    (hC : IsSeparablePositiveTensor C) (hD : IsSeparablePositiveTensor D) :
    IsSeparablePositiveTensor (C + D) := by
  obtain ⟨a, lam₁, A₁, B₁, hlam₁, hA₁, hB₁, rfl⟩ := hC
  obtain ⟨b, lam₂, A₂, B₂, hlam₂, hA₂, hB₂, rfl⟩ := hD
  refine ⟨a + b, Fin.addCases lam₁ lam₂, Fin.addCases A₁ A₂, Fin.addCases B₁ B₂,
    ?_, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases <;> simp [*]
  · intro i
    induction i using Fin.addCases <;> simp [*]
  · intro i
    induction i using Fin.addCases <;> simp [*]
  · rw [Fin.sum_univ_add]
    simp

theorem isSeparablePositiveTensor_smul {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] {c : ℝ} (hc : 0 ≤ c) {C : (S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)}
    (hC : IsSeparablePositiveTensor C) :
    IsSeparablePositiveTensor ((c : ℂ) • C) := by
  obtain ⟨a, lam, A, B, hlam, hA, hB, rfl⟩ := hC
  refine ⟨a, fun i ↦ c * lam i, A, B, fun i ↦ mul_nonneg hc (hlam i), hA, hB, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, Complex.ofReal_mul]

/-- Biweighted measurement trace pairing
$\sum_i \mathrm{Re}\,\mathrm{Tr}(\rho\, L Q_i L^\dagger)\,
\mathrm{Re}\,\mathrm{Tr}(\tau\, B Q_i B^\dagger)$. -/
def biweightedPMTrace {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] [Fintype ι] (Q : ι → (S →ₗ[ℂ] S)) (L B ρ τ : S →ₗ[ℂ] S) : ℝ :=
  ∑ i, (LinearMap.trace ℂ S (ρ * (L * Q i * LinearMap.adjoint L))).re *
    (LinearMap.trace ℂ S (τ * (B * Q i * LinearMap.adjoint B))).re

theorem biweightedPMTrace_def {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] [Fintype ι] (Q : ι → (S →ₗ[ℂ] S)) (L B ρ τ : S →ₗ[ℂ] S) :
    biweightedPMTrace Q L B ρ τ =
      ∑ i, (LinearMap.trace ℂ S (ρ * (L * Q i * LinearMap.adjoint L))).re *
        (LinearMap.trace ℂ S (τ * (B * Q i * LinearMap.adjoint B))).re := rfl

@[simp, grind =]
theorem biweightedPMTrace_apply {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] [Fintype ι] (Q : ι → (S →ₗ[ℂ] S)) (L B ρ τ : S →ₗ[ℂ] S) :
    biweightedPMTrace Q L B ρ τ =
      ∑ i, (LinearMap.trace ℂ S (ρ * (L * Q i * LinearMap.adjoint L))).re *
        (LinearMap.trace ℂ S (τ * (B * Q i * LinearMap.adjoint B))).re := rfl

theorem biweightedPMTrace_nonneg {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] [Fintype ι] {Q : ι → (S →ₗ[ℂ] S)}
    (hQ : ∀ i, (Q i).IsPositive) (L B : S →ₗ[ℂ] S) {ρ τ : S →ₗ[ℂ] S}
    (hρ : ρ.IsPositive) (hτ : τ.IsPositive) :
    0 ≤ biweightedPMTrace Q L B ρ τ := by
  rw [biweightedPMTrace_def]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ ?_
  · exact re_trace_mul_nonneg_of_isPositive hρ ((hQ i).conj_adjoint L)
  · exact re_trace_mul_nonneg_of_isPositive hτ ((hQ i).conj_adjoint B)

theorem biweightedPMTrace_eq_tensor_trace {S ι : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [Fintype ι]
    {Q : ι → (S →ₗ[ℂ] S)} (hQ : ∀ i, (Q i).IsPositive) (L B : S →ₗ[ℂ] S)
    {ρ τ : S →ₗ[ℂ] S} (hρ : ρ.IsPositive) (hτ : τ.IsPositive) :
    biweightedPMTrace Q L B ρ τ =
      ∑ i, (LinearMap.trace ℂ (S ⊗[ℂ] S)
        (TensorProduct.map ρ τ * TensorProduct.map L B * TensorProduct.map (Q i) (Q i) *
          LinearMap.adjoint (TensorProduct.map L B))).re := by
  rw [biweightedPMTrace_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have him₁ : (LinearMap.trace ℂ S (ρ * (L * Q i * LinearMap.adjoint L))).im = 0 :=
    im_trace_mul_eq_zero_of_isPositive hρ ((hQ i).conj_adjoint L)
  have him₂ : (LinearMap.trace ℂ S (τ * (B * Q i * LinearMap.adjoint B))).im = 0 :=
    im_trace_mul_eq_zero_of_isPositive hτ ((hQ i).conj_adjoint B)
  have hmul :
      (LinearMap.trace ℂ S (ρ * (L * Q i * LinearMap.adjoint L))).re *
          (LinearMap.trace ℂ S (τ * (B * Q i * LinearMap.adjoint B))).re =
        (LinearMap.trace ℂ S (ρ * (L * Q i * LinearMap.adjoint L)) *
          LinearMap.trace ℂ S (τ * (B * Q i * LinearMap.adjoint B))).re := by
    rw [Complex.mul_re, him₁, him₂]
    ring
  have hmap :
      TensorProduct.map (ρ * (L * Q i * LinearMap.adjoint L))
          (τ * (B * Q i * LinearMap.adjoint B)) =
        TensorProduct.map ρ τ * TensorProduct.map L B * TensorProduct.map (Q i) (Q i) *
          LinearMap.adjoint (TensorProduct.map L B) := by
    rw [TensorProduct.adjoint_map]
    ext x y
    simp [mul_apply_eq_comp]
  rw [hmul, ← LinearMap.trace_tensorProduct', hmap]

/-- Diagonal specialization of `biweightedPMTrace` when both weights equal $M$:
$\mathrm{biweightedPMTrace}\,Q\,M\,M\,\rho\,\tau =
\mathrm{Re}\,\mathrm{Tr}(\rho\, M \mathcal{Q}[M^\dagger \tau M] M^\dagger)$. -/
theorem biweightedPMTrace_self {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] [Fintype ι] {Q : ι → (S →ₗ[ℂ] S)} (hQ : IsRankOnePMFamily Q)
    (M ρ : S →ₗ[ℂ] S) {τ : S →ₗ[ℂ] S} (hτ : τ.IsPositive) :
    biweightedPMTrace Q M M ρ τ =
      (LinearMap.trace ℂ S
        (ρ * (M * pmChannel Q (LinearMap.adjoint M * τ * M) * LinearMap.adjoint M))).re := by
  rw [biweightedPMTrace_def]
  have hterm : ∀ i : ι,
      (LinearMap.trace ℂ S (ρ * (M * Q i * LinearMap.adjoint M))).re *
          (LinearMap.trace ℂ S (τ * (M * Q i * LinearMap.adjoint M))).re =
        (LinearMap.trace ℂ S (Q i * (LinearMap.adjoint M * ρ * M))).re *
          (LinearMap.trace ℂ S (Q i * (LinearMap.adjoint M * τ * M))).re := fun i ↦ by
    have hc (X : S →ₗ[ℂ] S) :
        LinearMap.trace ℂ S (X * (M * Q i * LinearMap.adjoint M)) =
          LinearMap.trace ℂ S (Q i * (LinearMap.adjoint M * X * M)) := by
      have h1 : X * (M * Q i * LinearMap.adjoint M) =
          (X * M) * (Q i * LinearMap.adjoint M) := by noncomm_ring
      have h2 : (Q i * LinearMap.adjoint M) * (X * M) =
          Q i * (LinearMap.adjoint M * X * M) := by noncomm_ring
      rw [h1, LinearMap.trace_mul_comm, h2]
    rw [hc ρ, hc τ]
  have hpos : (LinearMap.adjoint M * τ * M).IsPositive := hτ.adjoint_conj M
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
    ← re_trace_mul_pmChannel_eq_sum_mul hQ hpos (LinearMap.adjoint M * ρ * M)]
  congr 1
  have h1 : (LinearMap.adjoint M * ρ * M) * pmChannel Q (LinearMap.adjoint M * τ * M) =
      LinearMap.adjoint M * (ρ * (M * pmChannel Q (LinearMap.adjoint M * τ * M))) := by
    noncomm_ring
  have h2 : (ρ * (M * pmChannel Q (LinearMap.adjoint M * τ * M))) * LinearMap.adjoint M =
      ρ * (M * pmChannel Q (LinearMap.adjoint M * τ * M) * LinearMap.adjoint M) := by
    noncomm_ring
  rw [h1, LinearMap.trace_mul_comm, h2]

end TensorAdjointAndSeparable

/-! ### Trace Convexity and Trace Symmetrization Quadrature -/

section TraceConvexityAndQuadrature

private noncomputable def cTraceQuad {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (A B X Y : S →ₗ[ℂ] S) : ℂ :=
  LinearMap.trace ℂ S (A * X * B * LinearMap.adjoint Y)

private noncomputable def traceQuad {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (A B X Y : S →ₗ[ℂ] S) : ℝ :=
  (cTraceQuad A B X Y).re

private lemma cTraceQuad_re_nonneg {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {A B : S →ₗ[ℂ] S} (hA : A.IsPositive) (hB : B.IsPositive)
    (X : S →ₗ[ℂ] S) : 0 ≤ (cTraceQuad A B X X).re := by
  rw [cTraceQuad, mul_assoc A X B, mul_assoc A (X * B) (LinearMap.adjoint X)]
  exact re_trace_mul_nonneg_of_isPositive hA (hB.conj_adjoint X)

private lemma cTraceQuad_im_eq_zero {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {A B : S →ₗ[ℂ] S} (hA : A.IsPositive) (hB : B.IsPositive)
    (X : S →ₗ[ℂ] S) : (cTraceQuad A B X X).im = 0 := by
  rw [cTraceQuad, mul_assoc A X B, mul_assoc A (X * B) (LinearMap.adjoint X)]
  exact im_trace_mul_eq_zero_of_isPositive hA (hB.conj_adjoint X)

private lemma cTraceQuad_conj_symm {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {A B : S →ₗ[ℂ] S} (hA : A.IsPositive) (hB : B.IsPositive)
    (X Y : S →ₗ[ℂ] S) : starRingEnd ℂ (cTraceQuad A B X Y) = cTraceQuad A B Y X := by
  rw [cTraceQuad, cTraceQuad]
  have hadj : LinearMap.adjoint (A * X * B * LinearMap.adjoint Y) =
      Y * B * LinearMap.adjoint X * A := by
    change star (A * X * B * star Y) = Y * B * star X * A
    rw [star_mul, star_mul, star_mul, star_star,
      LinearMap.star_eq_adjoint A, LinearMap.star_eq_adjoint B,
      hA.adjoint_eq, hB.adjoint_eq, mul_assoc, mul_assoc]
  have htr : LinearMap.trace ℂ S (Y * B * LinearMap.adjoint X * A) =
      starRingEnd ℂ (LinearMap.trace ℂ S (A * X * B * LinearMap.adjoint Y)) := by
    rw [← hadj, LinearMap.trace_adjoint]
  have hcomm : LinearMap.trace ℂ S (Y * B * LinearMap.adjoint X * A) =
      LinearMap.trace ℂ S (A * Y * B * LinearMap.adjoint X) := by
    rw [LinearMap.trace_mul_comm, ← mul_assoc, ← mul_assoc]
  rw [← hcomm, htr]

private lemma cTraceQuad_add_left {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (A B X₁ X₂ Y : S →ₗ[ℂ] S) :
    cTraceQuad A B (X₁ + X₂) Y = cTraceQuad A B X₁ Y + cTraceQuad A B X₂ Y := by
  simp only [cTraceQuad]
  have h : A * (X₁ + X₂) * B * LinearMap.adjoint Y =
      A * X₁ * B * LinearMap.adjoint Y + A * X₂ * B * LinearMap.adjoint Y := by
    noncomm_ring
  rw [h, map_add]

private lemma cTraceQuad_add_right {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (A B X Y₁ Y₂ : S →ₗ[ℂ] S) :
    cTraceQuad A B X (Y₁ + Y₂) = cTraceQuad A B X Y₁ + cTraceQuad A B X Y₂ := by
  simp only [cTraceQuad, map_add, mul_add]

private lemma cTraceQuad_smul_left {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (A B : S →ₗ[ℂ] S) (α : ℂ) (X Y : S →ₗ[ℂ] S) :
    cTraceQuad A B (α • X) Y = α * cTraceQuad A B X Y := by
  simp only [cTraceQuad, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]

private lemma cTraceQuad_smul_right {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (A B : S →ₗ[ℂ] S) (α : ℂ) (X Y : S →ₗ[ℂ] S) :
    cTraceQuad A B X (α • Y) = starRingEnd ℂ α * cTraceQuad A B X Y := by
  rw [cTraceQuad, map_smulₛₗ LinearMap.adjoint α Y, mul_smul_comm, map_smul, smul_eq_mul,
    cTraceQuad]

private lemma traceQuad_symm {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {A B : S →ₗ[ℂ] S} (hA : A.IsPositive) (hB : B.IsPositive)
    (X Y : S →ₗ[ℂ] S) : traceQuad A B X Y = traceQuad A B Y X := by
  rw [traceQuad, traceQuad, ← cTraceQuad_conj_symm hA hB X Y, Complex.conj_re]

private lemma traceQuad_add_left {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (A B X₁ X₂ Y : S →ₗ[ℂ] S) :
    traceQuad A B (X₁ + X₂) Y = traceQuad A B X₁ Y + traceQuad A B X₂ Y := by
  simp only [traceQuad, cTraceQuad_add_left, Complex.add_re]

private lemma traceQuad_add_right {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (A B X Y₁ Y₂ : S →ₗ[ℂ] S) :
    traceQuad A B X (Y₁ + Y₂) = traceQuad A B X Y₁ + traceQuad A B X Y₂ := by
  simp only [traceQuad, cTraceQuad_add_right, Complex.add_re]

private lemma traceQuad_sub_left {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (A B X₁ X₂ Y : S →ₗ[ℂ] S) :
    traceQuad A B (X₁ - X₂) Y = traceQuad A B X₁ Y - traceQuad A B X₂ Y := by
  simp only [traceQuad, cTraceQuad, sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul,
    map_add, map_neg, Complex.add_re, Complex.neg_re]

private lemma traceQuad_sub_right {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (A B X Y₁ Y₂ : S →ₗ[ℂ] S) :
    traceQuad A B X (Y₁ - Y₂) = traceQuad A B X Y₁ - traceQuad A B X Y₂ := by
  simp only [traceQuad, cTraceQuad, sub_eq_add_neg, map_add, map_neg, mul_add, mul_neg,
    Complex.add_re, Complex.neg_re]

private lemma traceQuad_smul_left {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (A B : S →ₗ[ℂ] S) (r : ℝ) (X Y : S →ₗ[ℂ] S) :
    traceQuad A B ((r : ℂ) • X) Y = r * traceQuad A B X Y := by
  simp only [traceQuad, cTraceQuad_smul_left, Complex.re_ofReal_mul]

private lemma traceQuad_smul_right {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (A B : S →ₗ[ℂ] S) (r : ℝ) (X Y : S →ₗ[ℂ] S) :
    traceQuad A B X ((r : ℂ) • Y) = r * traceQuad A B X Y := by
  simp only [traceQuad, cTraceQuad_smul_right, Complex.conj_ofReal, Complex.re_ofReal_mul]

/-- Convexity of $G \mapsto \mathrm{Re}\,\mathrm{Tr}(A G B G^\dagger)$ for positive operators
$A, B$ on a finite-dimensional complex inner product space. -/
theorem re_trace_mul_conj_convex {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {A B : S →ₗ[ℂ] S} (hA : A.IsPositive) (hB : B.IsPositive)
    (G₁ G₂ : S →ₗ[ℂ] S) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (LinearMap.trace ℂ S (A * ((lam : ℂ) • G₁ + ((1 - lam : ℝ) : ℂ) • G₂) * B *
      LinearMap.adjoint ((lam : ℂ) • G₁ + ((1 - lam : ℝ) : ℂ) • G₂))).re ≤
      lam * (LinearMap.trace ℂ S (A * G₁ * B * LinearMap.adjoint G₁)).re +
        (1 - lam) * (LinearMap.trace ℂ S (A * G₂ * B * LinearMap.adjoint G₂)).re := by
  change traceQuad A B ((lam : ℂ) • G₁ + ((1 - lam : ℝ) : ℂ) • G₂)
      ((lam : ℂ) • G₁ + ((1 - lam : ℝ) : ℂ) • G₂) ≤
    lam * traceQuad A B G₁ G₁ + (1 - lam) * traceQuad A B G₂ G₂
  have hcomb :
      traceQuad A B ((lam : ℂ) • G₁ + ((1 - lam : ℝ) : ℂ) • G₂)
          ((lam : ℂ) • G₁ + ((1 - lam : ℝ) : ℂ) • G₂) =
        lam ^ 2 * traceQuad A B G₁ G₁ + 2 * lam * (1 - lam) * traceQuad A B G₁ G₂ +
          (1 - lam) ^ 2 * traceQuad A B G₂ G₂ := by
    simp only [traceQuad_add_left, traceQuad_add_right, traceQuad_smul_left,
      traceQuad_smul_right, traceQuad_symm hA hB G₂ G₁]
    ring
  have hdiff_eq :
      traceQuad A B (G₁ - G₂) (G₁ - G₂) =
        traceQuad A B G₁ G₁ - 2 * traceQuad A B G₁ G₂ + traceQuad A B G₂ G₂ := by
    simp only [traceQuad_sub_left, traceQuad_sub_right, traceQuad_symm hA hB G₂ G₁]
    ring
  have hgap :
      lam * traceQuad A B G₁ G₁ + (1 - lam) * traceQuad A B G₂ G₂ -
          traceQuad A B ((lam : ℂ) • G₁ + ((1 - lam : ℝ) : ℂ) • G₂)
            ((lam : ℂ) • G₁ + ((1 - lam : ℝ) : ℂ) • G₂) =
        lam * (1 - lam) * traceQuad A B (G₁ - G₂) (G₁ - G₂) := by
    rw [hcomb, hdiff_eq]
    ring
  have hnn : 0 ≤ lam * (1 - lam) * traceQuad A B (G₁ - G₂) (G₁ - G₂) :=
    mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (cTraceQuad_re_nonneg hA hB (G₁ - G₂))
  linarith

private lemma re_cTraceQuad_sq_le {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {A B : S →ₗ[ℂ] S} (hA : A.IsPositive) (hB : B.IsPositive)
    (X Y : S →ₗ[ℂ] S) :
    (cTraceQuad A B X Y).re ^ 2 ≤ (cTraceQuad A B X X).re * (cTraceQuad A B Y Y).re := by
  set p := (cTraceQuad A B X X).re
  set q := (cTraceQuad A B Y Y).re
  set z := cTraceQuad A B X Y
  have hp : 0 ≤ p := cTraceQuad_re_nonneg hA hB X
  have hq : 0 ≤ q := cTraceQuad_re_nonneg hA hB Y
  have hquad : ∀ α : ℂ,
      0 ≤ p + 2 * (starRingEnd ℂ α * z).re + Complex.normSq α * q := fun α ↦ by
    have hpos := cTraceQuad_re_nonneg hA hB (X + α • Y)
    have hexp : cTraceQuad A B (X + α • Y) (X + α • Y) =
        cTraceQuad A B X X + (α * cTraceQuad A B Y X + starRingEnd ℂ α * z) +
          (α * starRingEnd ℂ α) * cTraceQuad A B Y Y := by
      simp only [cTraceQuad_add_left, cTraceQuad_add_right, cTraceQuad_smul_left,
        cTraceQuad_smul_right, z]
      ring
    have hconj : (α * cTraceQuad A B Y X + starRingEnd ℂ α * z).re =
        2 * (starRingEnd ℂ α * z).re := by
      have hmul_conj : starRingEnd ℂ (starRingEnd ℂ α * z) = α * cTraceQuad A B Y X := by
        rw [map_mul, starRingEnd_self_apply, cTraceQuad_conj_symm hA hB X Y]
      rw [← hmul_conj, Complex.add_re, Complex.conj_re]
      ring
    have hnorm : ((α * starRingEnd ℂ α) * cTraceQuad A B Y Y).re =
        Complex.normSq α * q := by
      rw [Complex.mul_conj, Complex.re_ofReal_mul]
    rw [hexp, Complex.add_re, Complex.add_re, hconj, hnorm] at hpos
    exact hpos
  have hreal : ∀ t : ℝ,
      0 ≤ p - 2 * Complex.normSq z * t + Complex.normSq z * q * t ^ 2 := fun t ↦ by
    have h := hquad (-((t : ℂ) * z))
    have h1 : starRingEnd ℂ (-((t : ℂ) * z)) * z =
        -(((t * Complex.normSq z : ℝ) : ℂ)) := by
      rw [map_neg, map_mul, Complex.conj_ofReal, neg_mul, mul_assoc, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
    have h2 : Complex.normSq (-((t : ℂ) * z)) = t ^ 2 * Complex.normSq z := by
      rw [Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_ofReal]
      ring
    rw [h1, Complex.neg_re, Complex.ofReal_re, h2] at h
    linarith
  have hns : Complex.normSq z ≤ p * q := by
    by_cases hz : Complex.normSq z = 0
    · rw [hz]
      exact mul_nonneg hp hq
    · have hz_pos : 0 < Complex.normSq z :=
        lt_of_le_of_ne (Complex.normSq_nonneg z) (Ne.symm hz)
      rcases eq_or_lt_of_le hq with hq0 | hq_pos
      · have hbad := hreal (p / (2 * Complex.normSq z) + 1)
        have hmul : 2 * Complex.normSq z * (p / (2 * Complex.normSq z) + 1) =
            p + 2 * Complex.normSq z := by
          field_simp [hz_pos.ne']
        rw [← hq0] at hbad
        simp only [mul_zero, zero_mul, add_zero] at hbad
        rw [hmul] at hbad
        linarith
      · have hgood := hreal (1 / q)
        have hring : p - 2 * Complex.normSq z * (1 / q) + Complex.normSq z * q * (1 / q) ^ 2 =
            p - Complex.normSq z / q := by
          field_simp [hq_pos.ne']
          ring
        rw [hring] at hgood
        exact (div_le_iff₀ hq_pos).mp (by linarith)
  have hre_sq : z.re ^ 2 ≤ Complex.normSq z := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg z.im]
  exact hre_sq.trans hns

private lemma re_trace_symmetrization_quadrature_tmul {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {C₁ C₂ D₁ D₂ : S →ₗ[ℂ] S}
    (hC₁ : C₁.IsPositive) (hC₂ : C₂.IsPositive) (hD₁ : D₁.IsPositive) (hD₂ : D₂.IsPositive)
    (X Y : S →ₗ[ℂ] S) :
    (LinearMap.trace ℂ (S ⊗[ℂ] S)
      (TensorProduct.map C₁ C₂ * TensorProduct.map X Y * TensorProduct.map D₁ D₂ *
        LinearMap.adjoint (TensorProduct.map X Y))).re +
      (LinearMap.trace ℂ (S ⊗[ℂ] S)
        (TensorProduct.map C₁ C₂ * TensorProduct.map Y X * TensorProduct.map D₁ D₂ *
          LinearMap.adjoint (TensorProduct.map Y X))).re ≤
      (1 / 2 : ℝ) *
        ((LinearMap.trace ℂ (S ⊗[ℂ] S)
          (TensorProduct.map C₁ C₂ * adjointTensorOp (X + Y) (TensorProduct.map D₁ D₂))).re +
         (LinearMap.trace ℂ (S ⊗[ℂ] S)
          (TensorProduct.map C₁ C₂ * adjointTensorOp (X - Y) (TensorProduct.map D₁ D₂))).re) +
      (LinearMap.trace ℂ (S ⊗[ℂ] S)
        (TensorProduct.map C₁ C₂ * adjointTensorOp X (TensorProduct.map D₁ D₂))).re +
      (LinearMap.trace ℂ (S ⊗[ℂ] S)
        (TensorProduct.map C₁ C₂ * adjointTensorOp Y (TensorProduct.map D₁ D₂))).re := by
  have hprod (U V : S →ₗ[ℂ] S) :
      (LinearMap.trace ℂ (S ⊗[ℂ] S)
        (TensorProduct.map C₁ C₂ * TensorProduct.map U V * TensorProduct.map D₁ D₂ *
          LinearMap.adjoint (TensorProduct.map U V))).re =
        (cTraceQuad C₁ D₁ U U).re * (cTraceQuad C₂ D₂ V V).re := by
    have hmap :
        TensorProduct.map C₁ C₂ * TensorProduct.map U V * TensorProduct.map D₁ D₂ *
            LinearMap.adjoint (TensorProduct.map U V) =
          TensorProduct.map (C₁ * U * D₁ * LinearMap.adjoint U)
            (C₂ * V * D₂ * LinearMap.adjoint V) := by
      rw [TensorProduct.adjoint_map]
      ext a b
      simp [mul_apply_eq_comp]
    rw [hmap, LinearMap.trace_tensorProduct']
    change (cTraceQuad C₁ D₁ U U * cTraceQuad C₂ D₂ V V).re =
      (cTraceQuad C₁ D₁ U U).re * (cTraceQuad C₂ D₂ V V).re
    rw [Complex.mul_re, cTraceQuad_im_eq_zero hC₁ hD₁ U, cTraceQuad_im_eq_zero hC₂ hD₂ V]
    ring
  have hadj (J : S →ₗ[ℂ] S) :
      (LinearMap.trace ℂ (S ⊗[ℂ] S)
        (TensorProduct.map C₁ C₂ * adjointTensorOp J (TensorProduct.map D₁ D₂))).re =
        (cTraceQuad C₁ D₁ J J).re * (cTraceQuad C₂ D₂ J J).re := by
    rw [adjointTensorOp_tensorProduct]
    have hmap :
        TensorProduct.map C₁ C₂ *
            TensorProduct.map (J * D₁ * LinearMap.adjoint J) (J * D₂ * LinearMap.adjoint J) =
          TensorProduct.map (C₁ * J * D₁ * LinearMap.adjoint J)
            (C₂ * J * D₂ * LinearMap.adjoint J) := by
      ext a b
      simp [mul_apply_eq_comp]
    rw [hmap, LinearMap.trace_tensorProduct']
    change (cTraceQuad C₁ D₁ J J * cTraceQuad C₂ D₂ J J).re =
      (cTraceQuad C₁ D₁ J J).re * (cTraceQuad C₂ D₂ J J).re
    rw [Complex.mul_re, cTraceQuad_im_eq_zero hC₁ hD₁ J, cTraceQuad_im_eq_zero hC₂ hD₂ J]
    ring
  have hadd {A B : S →ₗ[ℂ] S} (hA : A.IsPositive) (hB : B.IsPositive) :
      (cTraceQuad A B (X + Y) (X + Y)).re =
        (cTraceQuad A B X X).re + (cTraceQuad A B Y Y).re + 2 * (cTraceQuad A B X Y).re := by
    change traceQuad A B (X + Y) (X + Y) =
      traceQuad A B X X + traceQuad A B Y Y + 2 * traceQuad A B X Y
    simp only [traceQuad_add_left, traceQuad_add_right, traceQuad_symm hA hB Y X]
    ring
  have hsub {A B : S →ₗ[ℂ] S} (hA : A.IsPositive) (hB : B.IsPositive) :
      (cTraceQuad A B (X - Y) (X - Y)).re =
        (cTraceQuad A B X X).re + (cTraceQuad A B Y Y).re - 2 * (cTraceQuad A B X Y).re := by
    change traceQuad A B (X - Y) (X - Y) =
      traceQuad A B X X + traceQuad A B Y Y - 2 * traceQuad A B X Y
    simp only [traceQuad_sub_left, traceQuad_sub_right, traceQuad_symm hA hB Y X]
    ring
  rw [hprod X Y, hprod Y X, hadj (X + Y), hadj (X - Y), hadj X, hadj Y,
    hadd hC₁ hD₁, hadd hC₂ hD₂, hsub hC₁ hD₁, hsub hC₂ hD₂]
  set x₁ := (cTraceQuad C₁ D₁ X X).re
  set y₁ := (cTraceQuad C₁ D₁ Y Y).re
  set z₁ := (cTraceQuad C₁ D₁ X Y).re
  set x₂ := (cTraceQuad C₂ D₂ X X).re
  set y₂ := (cTraceQuad C₂ D₂ Y Y).re
  set z₂ := (cTraceQuad C₂ D₂ X Y).re
  have hx₁ : 0 ≤ x₁ := cTraceQuad_re_nonneg hC₁ hD₁ X
  have hy₁ : 0 ≤ y₁ := cTraceQuad_re_nonneg hC₁ hD₁ Y
  have hx₂ : 0 ≤ x₂ := cTraceQuad_re_nonneg hC₂ hD₂ X
  have hy₂ : 0 ≤ y₂ := cTraceQuad_re_nonneg hC₂ hD₂ Y
  have hcs₁ : z₁ ^ 2 ≤ x₁ * y₁ := re_cTraceQuad_sq_le hC₁ hD₁ X Y
  have hcs₂ : z₂ ^ 2 ≤ x₂ * y₂ := re_cTraceQuad_sq_le hC₂ hD₂ X Y
  have hsq : (2 * z₁ * z₂) ^ 2 ≤ (x₁ * x₂ + y₁ * y₂) ^ 2 := by
    have hprod_sq : (z₁ * z₂) ^ 2 ≤ (x₁ * x₂) * (y₁ * y₂) := by
      calc
        (z₁ * z₂) ^ 2 = z₁ ^ 2 * z₂ ^ 2 := by ring
        _ ≤ (x₁ * y₁) * (x₂ * y₂) :=
          mul_le_mul hcs₁ hcs₂ (sq_nonneg z₂) (mul_nonneg hx₁ hy₁)
        _ = (x₁ * x₂) * (y₁ * y₂) := by ring
    nlinarith [sq_nonneg (x₁ * x₂ - y₁ * y₂)]
  have habs :=
    (abs_le_of_sq_le_sq' hsq (add_nonneg (mul_nonneg hx₁ hx₂) (mul_nonneg hy₁ hy₂))).1
  linarith

private noncomputable def traceMulAdjointBilin {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (M : (S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) :
    ((S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) →ₗ[ℝ]
      ((S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) →ₗ[ℝ] ℝ where
  toFun C :=
    { toFun := fun D ↦ (LinearMap.trace ℂ (S ⊗[ℂ] S) (C * M * D * LinearMap.adjoint M)).re
      map_add' := fun D₁ D₂ ↦ by
        have h : C * M * (D₁ + D₂) * LinearMap.adjoint M =
            C * M * D₁ * LinearMap.adjoint M + C * M * D₂ * LinearMap.adjoint M := by
          noncomm_ring
        rw [h, map_add, Complex.add_re]
      map_smul' := fun r D ↦ by
        have h : C * M * ((r : ℂ) • D) * LinearMap.adjoint M =
            (r : ℂ) • (C * M * D * LinearMap.adjoint M) := by
          simp only [mul_smul_comm, smul_mul_assoc]
        change (LinearMap.trace ℂ (S ⊗[ℂ] S)
            (C * M * ((r : ℂ) • D) * LinearMap.adjoint M)).re =
          r * (LinearMap.trace ℂ (S ⊗[ℂ] S) (C * M * D * LinearMap.adjoint M)).re
        rw [h, map_smul, smul_eq_mul, Complex.re_ofReal_mul] }
  map_add' C₁ C₂ := by
    ext D
    have h : (C₁ + C₂) * M * D * LinearMap.adjoint M =
        C₁ * M * D * LinearMap.adjoint M + C₂ * M * D * LinearMap.adjoint M := by
      noncomm_ring
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, h, map_add, Complex.add_re]
  map_smul' r C := by
    ext D
    have h : ((r : ℂ) • C) * M * D * LinearMap.adjoint M =
        (r : ℂ) • (C * M * D * LinearMap.adjoint M) := by
      simp only [smul_mul_assoc]
    change (LinearMap.trace ℂ (S ⊗[ℂ] S)
        (((r : ℂ) • C) * M * D * LinearMap.adjoint M)).re =
      r * (LinearMap.trace ℂ (S ⊗[ℂ] S) (C * M * D * LinearMap.adjoint M)).re
    rw [h, map_smul, smul_eq_mul, Complex.re_ofReal_mul]

private noncomputable def traceAdjointTensorBilin {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] (J : S →ₗ[ℂ] S) :
    ((S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) →ₗ[ℝ]
      ((S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) →ₗ[ℝ] ℝ where
  toFun C :=
    { toFun := fun D ↦ (LinearMap.trace ℂ (S ⊗[ℂ] S) (C * adjointTensorOp J D)).re
      map_add' := fun D₁ D₂ ↦ by
        rw [adjointTensorOp_add, mul_add, map_add, Complex.add_re]
      map_smul' := fun r D ↦ by
        change (LinearMap.trace ℂ (S ⊗[ℂ] S) (C * adjointTensorOp J ((r : ℂ) • D))).re =
          r * (LinearMap.trace ℂ (S ⊗[ℂ] S) (C * adjointTensorOp J D)).re
        rw [adjointTensorOp_smul, mul_smul_comm, map_smul, smul_eq_mul, Complex.re_ofReal_mul] }
  map_add' C₁ C₂ := by
    ext D
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_mul, map_add,
      Complex.add_re]
  map_smul' r C := by
    ext D
    change (LinearMap.trace ℂ (S ⊗[ℂ] S) (((r : ℂ) • C) * adjointTensorOp J D)).re =
      r * (LinearMap.trace ℂ (S ⊗[ℂ] S) (C * adjointTensorOp J D)).re
    rw [smul_mul_assoc, map_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma bilin_sum_smul_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L R : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j)
    {u : ι → E} {v : κ → E} (huv : ∀ i j, L (u i) (v j) ≤ R (u i) (v j)) :
    L (∑ i, a i • u i) (∑ j, b j • v j) ≤ R (∑ i, a i • u i) (∑ j, b j • v j) := by
  have hexp (F : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
      F (∑ i, a i • u i) (∑ j, b j • v j) = ∑ i, ∑ j, a i * (b j * F (u i) (v j)) := by
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_left_comm]
    exact Finset.sum_comm
  rw [hexp L, hexp R]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (huv i j) (hb j)) (ha i)

/-- Trace symmetrization quadrature inequality: for separable positive tensor operators $C, D$ on
$S \otimes_{\mathbb{C}} S$ and arbitrary $X, Y : S \to_{\mathbb{C}} S$,
$\mathrm{Re}\,\mathrm{Tr}(C (X \otimes Y) D (X \otimes Y)^\dagger) +
\mathrm{Re}\,\mathrm{Tr}(C (Y \otimes X) D (Y \otimes X)^\dagger) \le
\frac{1}{2}(\mathrm{Re}\,\mathrm{Tr}(C\,\mathsf{Ad}_{X+Y}[D]) +
\mathrm{Re}\,\mathrm{Tr}(C\,\mathsf{Ad}_{X-Y}[D])) +
\mathrm{Re}\,\mathrm{Tr}(C\,\mathsf{Ad}_X[D]) +
\mathrm{Re}\,\mathrm{Tr}(C\,\mathsf{Ad}_Y[D])$. -/
theorem re_trace_symmetrization_quadrature {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    {C D : (S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)}
    (hC : IsSeparablePositiveTensor C) (hD : IsSeparablePositiveTensor D)
    (X Y : S →ₗ[ℂ] S) :
    (LinearMap.trace ℂ (S ⊗[ℂ] S)
      (C * TensorProduct.map X Y * D * LinearMap.adjoint (TensorProduct.map X Y))).re +
      (LinearMap.trace ℂ (S ⊗[ℂ] S)
        (C * TensorProduct.map Y X * D * LinearMap.adjoint (TensorProduct.map Y X))).re ≤
      (1 / 2 : ℝ) *
        ((LinearMap.trace ℂ (S ⊗[ℂ] S) (C * adjointTensorOp (X + Y) D)).re +
         (LinearMap.trace ℂ (S ⊗[ℂ] S) (C * adjointTensorOp (X - Y) D)).re) +
      (LinearMap.trace ℂ (S ⊗[ℂ] S) (C * adjointTensorOp X D)).re +
      (LinearMap.trace ℂ (S ⊗[ℂ] S) (C * adjointTensorOp Y D)).re := by
  let L : ((S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) →ₗ[ℝ]
      ((S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) →ₗ[ℝ] ℝ :=
    traceMulAdjointBilin (TensorProduct.map X Y) + traceMulAdjointBilin (TensorProduct.map Y X)
  let R : ((S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) →ₗ[ℝ]
      ((S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) →ₗ[ℝ] ℝ :=
    (1 / 2 : ℝ) • (traceAdjointTensorBilin (X + Y) + traceAdjointTensorBilin (X - Y)) +
      traceAdjointTensorBilin X + traceAdjointTensorBilin Y
  change L C D ≤ R C D
  obtain ⟨a, lam, A₁, A₂, hlam, hA₁, hA₂, rfl⟩ := hC
  obtain ⟨b, mu, B₁, B₂, hmu, hB₁, hB₂, rfl⟩ := hD
  have hsmul (r : ℝ) (M : (S ⊗[ℂ] S) →ₗ[ℂ] (S ⊗[ℂ] S)) : (r : ℂ) • M = r • M := rfl
  simp_rw [hsmul]
  refine bilin_sum_smul_le L R hlam hmu fun i j ↦ ?_
  exact re_trace_symmetrization_quadrature_tmul (hA₁ i) (hA₂ i) (hB₁ j) (hB₂ j) X Y

end TraceConvexityAndQuadrature

/-! ### Gaussian Randomization Bounds for Weighted Projective Measurements -/

section GaussianRandomization

private lemma realGaussianSeriesMeasure_prod_map_linear_combination
    (T : ℕ) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ((ProbabilityTheory.realGaussianSeriesMeasure (Fin T)).prod
      (ProbabilityTheory.realGaussianSeriesMeasure (Fin T))).map
      (fun p : (Fin T → ℝ) × (Fin T → ℝ) ↦ fun t : Fin T ↦ a * p.1 t + b * p.2 t) =
      ProbabilityTheory.realGaussianSeriesMeasure (Fin T) := by
  rw [realGaussianSeriesMeasure_def]
  set μ : Measure (Fin T → ℝ) := Measure.pi fun _ : Fin T ↦ gaussianReal 0 1
  set ν : Measure ℝ := gaussianReal 0 1
  set π : Measure (Fin T → ℝ × ℝ) := Measure.pi fun _ : Fin T ↦ ν.prod ν
  let proj : (Fin T → ℝ × ℝ) → (Fin T → ℝ) × (Fin T → ℝ) :=
    fun q ↦ (fun t ↦ (q t).1, fun t ↦ (q t).2)
  have hproj_meas : Measurable proj :=
    Measurable.prodMk
      (measurable_pi_iff.mpr fun t ↦ measurable_fst.comp (measurable_pi_apply t))
      (measurable_pi_iff.mpr fun t ↦ measurable_snd.comp (measurable_pi_apply t))
  have hprod_eq : μ.prod μ = π.map proj := by
    refine Measure.prod_eq_generateFrom generateFrom_pi generateFrom_pi
      isPiSystem_pi isPiSystem_pi ?_ ?_ ?_
    · exact ⟨fun _ ↦ Set.univ,
        fun _ ↦ ⟨fun _ ↦ Set.univ,
          Set.mem_univ_pi.mpr fun _ ↦ Set.mem_ofPred_eq.mpr MeasurableSet.univ, by simp⟩,
        fun _ ↦ measure_lt_top _ _, Set.iUnion_const Set.univ⟩
    · exact ⟨fun _ ↦ Set.univ,
        fun _ ↦ ⟨fun _ ↦ Set.univ,
          Set.mem_univ_pi.mpr fun _ ↦ Set.mem_ofPred_eq.mpr MeasurableSet.univ, by simp⟩,
        fun _ ↦ measure_lt_top _ _, Set.iUnion_const Set.univ⟩
    · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
      simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at hs₁ hs₂
      rw [Measure.map_apply hproj_meas
        ((MeasurableSet.univ_pi hs₁).prod (MeasurableSet.univ_pi hs₂))]
      have hpre : proj ⁻¹' (Set.univ.pi s₁ ×ˢ Set.univ.pi s₂) =
          Set.univ.pi fun t : Fin T ↦ s₁ t ×ˢ s₂ t := by
        ext q
        simp [proj, Set.mem_pi, Set.mem_prod, forall_and]
      rw [hpre, Measure.pi_pi]
      simp only [Measure.prod_prod]
      rw [Finset.prod_mul_distrib, Measure.pi_pi, Measure.pi_pi]
  let φ : (Fin T → ℝ) × (Fin T → ℝ) → (Fin T → ℝ) :=
    fun p t ↦ a * p.1 t + b * p.2 t
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun t ↦
      ((measurable_const.mul (measurable_pi_apply t)).comp measurable_fst).add
        ((measurable_const.mul (measurable_pi_apply t)).comp measurable_snd)
  rw [hprod_eq, Measure.map_map hφ_meas hproj_meas]
  have hcomp : φ ∘ proj = fun (q : Fin T → ℝ × ℝ) (t : Fin T) ↦ a * (q t).1 + b * (q t).2 := rfl
  rw [hcomp, Measure.pi_map_pi (f := fun (_ : Fin T) (z : ℝ × ℝ) ↦ a * z.1 + b * z.2)
    (fun _ ↦ by fun_prop)]
  dsimp only [ν]
  simp_rw [TauCeti.Probability.gaussianReal_map_linear_combination a b hab]
  rfl

private lemma integral_map_of_measurePreserving {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → β} {μ : Measure α} {ν : Measure β} (hmp : MeasurePreserving f μ ν)
    (g : β → E) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have hg' : AEStronglyMeasurable g (Measure.map f μ) := hmp.map_eq.symm ▸ hg
  rw [← integral_map hmp.measurable.aemeasurable hg', hmp.map_eq]

private lemma integrable_abs_coord_pow_realGaussianSeriesMeasure (T : ℕ) (t : Fin T) (p : ℕ) :
    Integrable (fun g : Fin T → ℝ ↦ |g t| ^ p)
      (ProbabilityTheory.realGaussianSeriesMeasure (Fin T)) := by
  rw [realGaussianSeriesMeasure_def]
  have hcoord : Integrable (fun x : ℝ ↦ |x| ^ p) (gaussianReal 0 1) := by
    by_cases hp : p = 0
    · subst hp
      simp
    · have hmem : MemLp (id : ℝ → ℝ) (p : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal p
      have hp_ne : ((p : ℝ≥0) : ENNReal) ≠ 0 := by exact_mod_cast hp
      refine (hmem.integrable_norm_rpow hp_ne ENNReal.coe_ne_top).congr (ae_of_all _ fun x ↦ ?_)
      simp [Real.norm_eq_abs]
  exact (measurePreserving_eval (fun _ : Fin T ↦ gaussianReal 0 1) t).integrable_comp
    hcoord.aestronglyMeasurable |>.mpr hcoord

private lemma integrable_coord_mul_coord_realGaussianSeriesMeasure (T : ℕ) (t₁ t₂ : Fin T) :
    Integrable (fun g : Fin T → ℝ ↦ g t₁ * g t₂)
      (ProbabilityTheory.realGaussianSeriesMeasure (Fin T)) := by
  refine ((integrable_abs_coord_pow_realGaussianSeriesMeasure T t₁ 2).add
    (integrable_abs_coord_pow_realGaussianSeriesMeasure T t₂ 2)).mono' (by fun_prop)
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (|g t₁| - |g t₂|), abs_nonneg (g t₁), abs_nonneg (g t₂)]

private lemma integrable_coord_four_mul_realGaussianSeriesMeasure
    (T : ℕ) (t₁ t₂ t₃ t₄ : Fin T) :
    Integrable (fun g : Fin T → ℝ ↦ g t₁ * g t₂ * g t₃ * g t₄)
      (ProbabilityTheory.realGaussianSeriesMeasure (Fin T)) := by
  refine ((((integrable_abs_coord_pow_realGaussianSeriesMeasure T t₁ 4).add
    (integrable_abs_coord_pow_realGaussianSeriesMeasure T t₂ 4)).add
    (integrable_abs_coord_pow_realGaussianSeriesMeasure T t₃ 4)).add
    (integrable_abs_coord_pow_realGaussianSeriesMeasure T t₄ 4)).mono' (by fun_prop)
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  dsimp only [Pi.add_apply]
  set a := |g t₁|
  set b := |g t₂|
  set c := |g t₃|
  set d := |g t₄|
  have habcd : 0 ≤ a * b * c * d :=
    mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
      (abs_nonneg _)
  nlinarith [sq_nonneg (a * b - c * d), sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2)]

private lemma integral_coord_mul_coord_realGaussianSeriesMeasure (T : ℕ) (t₁ t₂ : Fin T) :
    ∫ g : Fin T → ℝ, g t₁ * g t₂ ∂ProbabilityTheory.realGaussianSeriesMeasure (Fin T) =
      if t₁ = t₂ then 1 else 0 := by
  rw [realGaussianSeriesMeasure_def]
  by_cases ht : t₁ = t₂
  · subst ht
    simp only [↓reduceIte]
    have hmp := measurePreserving_eval (fun _ : Fin T ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)) t₁
    have hsq : (∫ g : Fin T → ℝ, g t₁ * g t₁ ∂Measure.pi fun _ : Fin T ↦
        gaussianReal (0 : ℝ) (1 : ℝ≥0)) =
        ∫ x : ℝ, x ^ 2 ∂(gaussianReal (0 : ℝ) (1 : ℝ≥0)) := by
      have hcongr : (fun g : Fin T → ℝ ↦ g t₁ * g t₁) =
          fun g : Fin T → ℝ ↦ (fun x : ℝ ↦ x ^ 2) (Function.eval t₁ g) := by
        ext g
        simp [sq]
      rw [hcongr]
      exact integral_map_of_measurePreserving hmp (fun x : ℝ ↦ x ^ 2) (by fun_prop)
    rw [hsq, TauCeti.Probability.integral_sq_gaussianReal 0 1]
    simp
  · simp only [ht, ↓reduceIte]
    have hmp :=
      TauCeti.measurePreserving_eval_pair (fun _ : Fin T ↦ gaussianReal (0 : ℝ) (1 : ℝ≥0)) ht
    have hpair : (∫ g : Fin T → ℝ, g t₁ * g t₂ ∂Measure.pi fun _ : Fin T ↦
        gaussianReal (0 : ℝ) (1 : ℝ≥0)) =
        ∫ z : ℝ × ℝ, z.1 * z.2 ∂((gaussianReal (0 : ℝ) (1 : ℝ≥0)).prod
          (gaussianReal (0 : ℝ) (1 : ℝ≥0))) :=
      integral_map_of_measurePreserving hmp (fun z : ℝ × ℝ ↦ z.1 * z.2) (by fun_prop)
    rw [hpair, MeasureTheory.integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y),
      integral_id_gaussianReal]
    simp

private lemma re_trace_mul_gaussianWeightOp_expand {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T : ℕ}
    (η Q₀ : S →ₗ[ℂ] S) (L : Fin T → (S →ₗ[ℂ] S)) (g : Fin T → ℝ) :
    (LinearMap.trace ℂ S
      (η * (gaussianWeightOp L g * Q₀ * LinearMap.adjoint (gaussianWeightOp L g)))).re =
      ∑ t : Fin T, ∑ t' : Fin T, (g t * g t') *
        (LinearMap.trace ℂ S (η * (L t * Q₀ * LinearMap.adjoint (L t')))).re := by
  have hadj : LinearMap.adjoint (gaussianWeightOp L g) =
      ∑ t' : Fin T, (g t' : ℂ) • LinearMap.adjoint (L t') := by
    rw [gaussianWeightOp_def, map_sum]
    refine Finset.sum_congr rfl fun t' _ ↦ ?_
    rw [map_smulₛₗ LinearMap.adjoint (g t' : ℂ) (L t'), Complex.conj_ofReal]
  rw [hadj, gaussianWeightOp_def]
  simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun t' _ ↦ ?_
  have hsmul :
      η * ((g t : ℂ) • L t * Q₀ * ((g t' : ℂ) • LinearMap.adjoint (L t'))) =
        ((g t * g t' : ℝ) : ℂ) • (η * (L t * Q₀ * LinearMap.adjoint (L t'))) := by
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Complex.ofReal_mul]
    ring_nf
  rw [hsmul, map_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma integrable_re_trace_mul_gaussianWeightOp {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T : ℕ}
    (η Q₀ : S →ₗ[ℂ] S) (L : Fin T → (S →ₗ[ℂ] S)) :
    Integrable
      (fun g : Fin T → ℝ ↦ (LinearMap.trace ℂ S
        (η * (gaussianWeightOp L g * Q₀ * LinearMap.adjoint (gaussianWeightOp L g)))).re)
      (ProbabilityTheory.realGaussianSeriesMeasure (Fin T)) := by
  simp_rw [re_trace_mul_gaussianWeightOp_expand η Q₀ L]
  refine integrable_finsetSum Finset.univ fun t _ ↦
    integrable_finsetSum Finset.univ fun t' _ ↦ ?_
  exact (integrable_coord_mul_coord_realGaussianSeriesMeasure T t t').mul_const _

private lemma integral_re_trace_mul_gaussianWeightOp {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T : ℕ}
    (η Q₀ : S →ₗ[ℂ] S) (L : Fin T → (S →ₗ[ℂ] S)) :
    ∫ g : Fin T → ℝ, (LinearMap.trace ℂ S
      (η * (gaussianWeightOp L g * Q₀ * LinearMap.adjoint (gaussianWeightOp L g)))).re ∂
      ProbabilityTheory.realGaussianSeriesMeasure (Fin T) =
      ∑ t : Fin T, (LinearMap.trace ℂ S (η * (L t * Q₀ * LinearMap.adjoint (L t)))).re := by
  set μ := ProbabilityTheory.realGaussianSeriesMeasure (Fin T)
  simp_rw [re_trace_mul_gaussianWeightOp_expand η Q₀ L]
  rw [integral_finsetSum Finset.univ fun t _ ↦ integrable_finsetSum Finset.univ fun t' _ ↦
    (integrable_coord_mul_coord_realGaussianSeriesMeasure T t t').mul_const _]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun t' _ ↦
    (integrable_coord_mul_coord_realGaussianSeriesMeasure T t t').mul_const _]
  have hterm : ∀ t' : Fin T,
      ∫ g : Fin T → ℝ, (g t * g t') *
        (LinearMap.trace ℂ S (η * (L t * Q₀ * LinearMap.adjoint (L t')))).re ∂μ =
      if t = t' then
        (LinearMap.trace ℂ S (η * (L t * Q₀ * LinearMap.adjoint (L t)))).re
      else 0 := fun t' ↦ by
    rw [integral_mul_const, integral_coord_mul_coord_realGaussianSeriesMeasure T t t']
    split_ifs with h
    · subst h
      simp
    · simp
  rw [Finset.sum_congr rfl fun t' _ ↦ hterm t']
  simp

private lemma integrable_biweightedPMTrace_gaussianWeightOp
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    {r T : ℕ} (ρ τ : S →ₗ[ℂ] S) (Q : Fin r → (S →ₗ[ℂ] S)) (L : Fin T → (S →ₗ[ℂ] S)) :
    Integrable
      (fun p : (Fin T → ℝ) × (Fin T → ℝ) ↦
        biweightedPMTrace Q (gaussianWeightOp L p.1) (gaussianWeightOp L p.2) ρ τ)
      ((ProbabilityTheory.realGaussianSeriesMeasure (Fin T)).prod
        (ProbabilityTheory.realGaussianSeriesMeasure (Fin T))) := by
  simp_rw [biweightedPMTrace_def]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  exact (integrable_re_trace_mul_gaussianWeightOp ρ (Q i) L).mul_prod
    (integrable_re_trace_mul_gaussianWeightOp τ (Q i) L)

private lemma integral_biweightedPMTrace_gaussianWeightOp
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    {r T : ℕ} (ρ τ : S →ₗ[ℂ] S) (Q : Fin r → (S →ₗ[ℂ] S)) (L : Fin T → (S →ₗ[ℂ] S)) :
    ∫ p : (Fin T → ℝ) × (Fin T → ℝ),
        biweightedPMTrace Q (gaussianWeightOp L p.1) (gaussianWeightOp L p.2) ρ τ ∂
        ((ProbabilityTheory.realGaussianSeriesMeasure (Fin T)).prod
          (ProbabilityTheory.realGaussianSeriesMeasure (Fin T))) =
      ∑ t : Fin T, ∑ z : Fin T, biweightedPMTrace Q (L t) (L z) ρ τ := by
  set μ := ProbabilityTheory.realGaussianSeriesMeasure (Fin T)
  simp_rw [biweightedPMTrace_def]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (integrable_re_trace_mul_gaussianWeightOp ρ (Q i) L).mul_prod
      (integrable_re_trace_mul_gaussianWeightOp τ (Q i) L)]
  have hterm : ∀ i : Fin r,
      ∫ p : (Fin T → ℝ) × (Fin T → ℝ),
        (LinearMap.trace ℂ S
          (ρ * (gaussianWeightOp L p.1 * Q i * LinearMap.adjoint (gaussianWeightOp L p.1)))).re *
        (LinearMap.trace ℂ S
          (τ * (gaussianWeightOp L p.2 * Q i * LinearMap.adjoint (gaussianWeightOp L p.2)))).re ∂
        (μ.prod μ) =
      (∑ t : Fin T, (LinearMap.trace ℂ S (ρ * (L t * Q i * LinearMap.adjoint (L t)))).re) *
      (∑ z : Fin T, (LinearMap.trace ℂ S (τ * (L z * Q i * LinearMap.adjoint (L z)))).re) :=
    fun i ↦ by
      rw [MeasureTheory.integral_prod_mul
        (fun g : Fin T → ℝ ↦ (LinearMap.trace ℂ S
          (ρ * (gaussianWeightOp L g * Q i * LinearMap.adjoint (gaussianWeightOp L g)))).re)
        (fun g : Fin T → ℝ ↦ (LinearMap.trace ℂ S
          (τ * (gaussianWeightOp L g * Q i * LinearMap.adjoint (gaussianWeightOp L g)))).re),
        integral_re_trace_mul_gaussianWeightOp ρ (Q i) L,
        integral_re_trace_mul_gaussianWeightOp τ (Q i) L]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_comm]

/-- Lower bound on the biweighted Gaussian expectation by the deterministic sum of weighted
projective measurements:
$\sum_{t=1}^T \mathrm{Re}\,\mathrm{Tr}(\rho\, L_t \mathcal{Q}[L_t^\dagger \tau L_t] L_t^\dagger)
\le \mathbb{E}[\mathrm{biweightedPMTrace}\,Q\,\hat{L}\,\hat{B}\,\rho\,\tau]$. -/
theorem sum_re_trace_weightedPM_le_expectation_biweighted
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    {r T : ℕ} {ρ τ : S →ₗ[ℂ] S} (hρ : ρ.IsPositive) (hτ : τ.IsPositive)
    {Q : Fin r → (S →ₗ[ℂ] S)} (hQ : IsRankOnePMFamily Q)
    (L : Fin T → (S →ₗ[ℂ] S)) :
    ∑ t : Fin T, (LinearMap.trace ℂ S
      (ρ * (L t * pmChannel Q (LinearMap.adjoint (L t) * τ * L t) *
        LinearMap.adjoint (L t)))).re ≤
      ∫ p : (Fin T → ℝ) × (Fin T → ℝ),
        biweightedPMTrace Q (gaussianWeightOp L p.1) (gaussianWeightOp L p.2) ρ τ ∂
        ((ProbabilityTheory.realGaussianSeriesMeasure (Fin T)).prod
          (ProbabilityTheory.realGaussianSeriesMeasure (Fin T))) := by
  rw [integral_biweightedPMTrace_gaussianWeightOp ρ τ Q L]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [← biweightedPMTrace_self hQ (L t) ρ hτ]
  exact Finset.single_le_sum
    (fun z _ ↦ biweightedPMTrace_nonneg hQ.isPositive (L t) (L z) hρ hτ)
    (Finset.mem_univ t)

private lemma weightedPMTrace_real_smul {S ι : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [Fintype ι]
    (Q : ι → (S →ₗ[ℂ] S)) (ρ τ M : S →ₗ[ℂ] S) (c : ℝ) :
    (LinearMap.trace ℂ S
      (ρ * (((c : ℂ) • M) * pmChannel Q (LinearMap.adjoint ((c : ℂ) • M) * τ * ((c : ℂ) • M)) *
        LinearMap.adjoint ((c : ℂ) • M)))).re =
      c ^ 4 * (LinearMap.trace ℂ S
        (ρ * (M * pmChannel Q (LinearMap.adjoint M * τ * M) * LinearMap.adjoint M))).re := by
  have hadj : LinearMap.adjoint ((c : ℂ) • M) = (c : ℂ) • LinearMap.adjoint M := by
    rw [map_smulₛₗ LinearMap.adjoint (c : ℂ) M, Complex.conj_ofReal]
  have hinner : LinearMap.adjoint ((c : ℂ) • M) * τ * ((c : ℂ) • M) =
      ((c ^ 2 : ℝ) : ℂ) • (LinearMap.adjoint M * τ * M) := by
    rw [hadj]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Complex.ofReal_pow]
    ring_nf
  have houter :
      ρ * (((c : ℂ) • M) * pmChannel Q (LinearMap.adjoint ((c : ℂ) • M) * τ * ((c : ℂ) • M)) *
          LinearMap.adjoint ((c : ℂ) • M)) =
        ((c ^ 4 : ℝ) : ℂ) •
          (ρ * (M * pmChannel Q (LinearMap.adjoint M * τ * M) * LinearMap.adjoint M)) := by
    rw [hinner, pmChannel_smul, hadj]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Complex.ofReal_pow]
    ring_nf
  rw [houter, map_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma pmChannel_sum {H ι κ : Type*} [AddCommMonoid H] [Module ℂ H] [Fintype ι]
    (P : ι → (H →ₗ[ℂ] H)) (s : Finset κ) (f : κ → H →ₗ[ℂ] H) :
    pmChannel P (∑ k ∈ s, f k) = ∑ k ∈ s, pmChannel P (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, pmChannel_add, ih, Finset.sum_insert ha]

private lemma integrable_weightedPMTrace_gaussianWeightOp {S ι : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [Fintype ι]
    (Q : ι → (S →ₗ[ℂ] S)) (ρ τ : S →ₗ[ℂ] S) {T : ℕ} (L : Fin T → (S →ₗ[ℂ] S)) :
    Integrable
      (fun g : Fin T → ℝ ↦ (LinearMap.trace ℂ S
        (ρ * (gaussianWeightOp L g *
          pmChannel Q (LinearMap.adjoint (gaussianWeightOp L g) * τ * gaussianWeightOp L g) *
          LinearMap.adjoint (gaussianWeightOp L g)))).re)
      (ProbabilityTheory.realGaussianSeriesMeasure (Fin T)) := by
  have hadj (g : Fin T → ℝ) :
      LinearMap.adjoint (∑ t : Fin T, (g t : ℂ) • L t) =
        ∑ t : Fin T, (g t : ℂ) • LinearMap.adjoint (L t) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_smulₛₗ LinearMap.adjoint (g t : ℂ) (L t), Complex.conj_ofReal]
  have hexp (g : Fin T → ℝ) :
      (LinearMap.trace ℂ S
        (ρ * (gaussianWeightOp L g *
          pmChannel Q (LinearMap.adjoint (gaussianWeightOp L g) * τ * gaussianWeightOp L g) *
          LinearMap.adjoint (gaussianWeightOp L g)))).re =
        ∑ t₁ : Fin T, ∑ t₄ : Fin T, ∑ t₂ : Fin T, ∑ t₃ : Fin T,
          (g t₃ * g t₂ * g t₄ * g t₁) *
            (LinearMap.trace ℂ S
              (ρ * (L t₃ * pmChannel Q (LinearMap.adjoint (L t₂) * τ * L t₄) *
                LinearMap.adjoint (L t₁)))).re := by
    rw [gaussianWeightOp_def, hadj g]
    simp only [Finset.sum_mul, Finset.mul_sum, pmChannel_sum, map_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₄ _ ↦
      Finset.sum_congr rfl fun t₂ _ ↦ Finset.sum_congr rfl fun t₃ _ ↦ ?_
    have hsmul :
        ρ * ((g t₃ : ℂ) • L t₃ *
            pmChannel Q ((g t₂ : ℂ) • LinearMap.adjoint (L t₂) * τ * ((g t₄ : ℂ) • L t₄)) *
            ((g t₁ : ℂ) • LinearMap.adjoint (L t₁))) =
          ((g t₃ * g t₂ * g t₄ * g t₁ : ℝ) : ℂ) •
            (ρ * (L t₃ * pmChannel Q (LinearMap.adjoint (L t₂) * τ * L t₄) *
              LinearMap.adjoint (L t₁))) := by
      simp only [mul_smul_comm, smul_mul_assoc, pmChannel_smul, smul_smul, Complex.ofReal_mul]
      ring_nf
    rw [hsmul, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp_rw [hexp]
  refine integrable_finsetSum Finset.univ fun t₁ _ ↦
    integrable_finsetSum Finset.univ fun t₄ _ ↦
    integrable_finsetSum Finset.univ fun t₂ _ ↦
    integrable_finsetSum Finset.univ fun t₃ _ ↦ ?_
  exact (integrable_coord_four_mul_realGaussianSeriesMeasure T t₃ t₂ t₄ t₁).mul_const _

/-- Gaussian randomization upper bound decoupling the partition size $T$ from sums of weighted
projective measurements:
$\sum_{t=1}^T \mathrm{Re}\,\mathrm{Tr}(\rho\, L_t \mathcal{Q}[L_t^\dagger \tau L_t] L_t^\dagger)
\le 3\,\mathbb{E}[\mathrm{Re}\,\mathrm{Tr}(\rho\, \hat{L} \mathcal{Q}[\hat{L}^\dagger \tau \hat{L}]
\hat{L}^\dagger)]$. -/
theorem sum_re_trace_weightedPM_le_three_mul_expectation
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    {r T : ℕ} {ρ τ : S →ₗ[ℂ] S} (hρ : ρ.IsPositive) (hτ : τ.IsPositive)
    {Q : Fin r → (S →ₗ[ℂ] S)} (hQ : IsRankOnePMFamily Q)
    (L : Fin T → (S →ₗ[ℂ] S)) :
    ∑ t : Fin T, (LinearMap.trace ℂ S
      (ρ * (L t * pmChannel Q (LinearMap.adjoint (L t) * τ * L t) *
        LinearMap.adjoint (L t)))).re ≤
      3 * ∫ g : Fin T → ℝ, (LinearMap.trace ℂ S
        (ρ * (gaussianWeightOp L g *
          pmChannel Q (LinearMap.adjoint (gaussianWeightOp L g) * τ * gaussianWeightOp L g) *
          LinearMap.adjoint (gaussianWeightOp L g)))).re ∂
        ProbabilityTheory.realGaussianSeriesMeasure (Fin T) := by
  set μ := ProbabilityTheory.realGaussianSeriesMeasure (Fin T)
  let Φ : (S →ₗ[ℂ] S) → ℝ := fun M ↦
    (LinearMap.trace ℂ S (ρ * (M * pmChannel Q (LinearMap.adjoint M * τ * M) *
      LinearMap.adjoint M))).re
  have hΦ_int : Integrable (fun g : Fin T → ℝ ↦ Φ (gaussianWeightOp L g)) μ :=
    integrable_weightedPMTrace_gaussianWeightOp Q ρ τ L
  have hbi_int : Integrable
      (fun p : (Fin T → ℝ) × (Fin T → ℝ) ↦
        biweightedPMTrace Q (gaussianWeightOp L p.1) (gaussianWeightOp L p.2) ρ τ)
      (μ.prod μ) :=
    integrable_biweightedPMTrace_gaussianWeightOp ρ τ Q L
  have hbi_swap_int : Integrable
      (fun p : (Fin T → ℝ) × (Fin T → ℝ) ↦
        biweightedPMTrace Q (gaussianWeightOp L p.2) (gaussianWeightOp L p.1) ρ τ)
      (μ.prod μ) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).integrable_comp_of_integrable hbi_int
  have hbi_swap_eq :
      ∫ p : (Fin T → ℝ) × (Fin T → ℝ),
          biweightedPMTrace Q (gaussianWeightOp L p.2) (gaussianWeightOp L p.1) ρ τ ∂
          (μ.prod μ) =
        ∫ p : (Fin T → ℝ) × (Fin T → ℝ),
          biweightedPMTrace Q (gaussianWeightOp L p.1) (gaussianWeightOp L p.2) ρ τ ∂
          (μ.prod μ) :=
    integral_prod_swap
      (fun p : (Fin T → ℝ) × (Fin T → ℝ) ↦
        biweightedPMTrace Q (gaussianWeightOp L p.1) (gaussianWeightOp L p.2) ρ τ)
  let c : ℝ := 1 / Real.sqrt 2
  have hc_sq : c ^ 2 + c ^ 2 = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hc_neg_sq : c ^ 2 + (-c) ^ 2 = 1 := by
    rw [neg_sq, hc_sq]
  let Tadd : (Fin T → ℝ) × (Fin T → ℝ) → (Fin T → ℝ) := fun p ↦ c • (p.1 + p.2)
  let Tsub : (Fin T → ℝ) × (Fin T → ℝ) → (Fin T → ℝ) := fun p ↦ c • (p.1 - p.2)
  have hTadd_mp : MeasurePreserving Tadd (μ.prod μ) μ := by
    have hfun : Tadd = fun p : (Fin T → ℝ) × (Fin T → ℝ) ↦ fun t : Fin T ↦
        c * p.1 t + c * p.2 t := by
      ext p t
      simp [Tadd]
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact measurable_pi_iff.mpr fun t ↦
        ((measurable_const.mul (measurable_pi_apply t)).comp measurable_fst).add
          ((measurable_const.mul (measurable_pi_apply t)).comp measurable_snd)
    · rw [hfun]
      exact realGaussianSeriesMeasure_prod_map_linear_combination T c c hc_sq
  have hTsub_mp : MeasurePreserving Tsub (μ.prod μ) μ := by
    have hfun : Tsub = fun p : (Fin T → ℝ) × (Fin T → ℝ) ↦ fun t : Fin T ↦
        c * p.1 t + (-c) * p.2 t := by
      ext p t
      simp [Tsub]
      ring
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact measurable_pi_iff.mpr fun t ↦
        ((measurable_const.mul (measurable_pi_apply t)).comp measurable_fst).add
          ((measurable_const.mul (measurable_pi_apply t)).comp measurable_snd)
    · rw [hfun]
      exact realGaussianSeriesMeasure_prod_map_linear_combination T c (-c) hc_neg_sq
  have hsqrt_scale (v : Fin T → ℝ) : v = Real.sqrt 2 • (c • v) := by
    ext t
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    simp only [Pi.smul_apply, smul_eq_mul, c]
    field_simp [hne]
  have hsqrt_pow4 : (Real.sqrt 2) ^ 4 = 4 := by
    calc
      (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 4 := by norm_num
  have hΦ_add_eq (p : (Fin T → ℝ) × (Fin T → ℝ)) :
      Φ (gaussianWeightOp L (p.1 + p.2)) = 4 * Φ (gaussianWeightOp L (Tadd p)) := by
    have hv : p.1 + p.2 = Real.sqrt 2 • Tadd p := hsqrt_scale (p.1 + p.2)
    rw [hv, gaussianWeightOp_smul]
    dsimp only [Φ]
    rw [weightedPMTrace_real_smul, hsqrt_pow4]
  have hΦ_sub_eq (p : (Fin T → ℝ) × (Fin T → ℝ)) :
      Φ (gaussianWeightOp L (p.1 - p.2)) = 4 * Φ (gaussianWeightOp L (Tsub p)) := by
    have hv : p.1 - p.2 = Real.sqrt 2 • Tsub p := hsqrt_scale (p.1 - p.2)
    rw [hv, gaussianWeightOp_smul]
    dsimp only [Φ]
    rw [weightedPMTrace_real_smul, hsqrt_pow4]
  have hΦ_add_int : Integrable (fun p : (Fin T → ℝ) × (Fin T → ℝ) ↦
      Φ (gaussianWeightOp L (p.1 + p.2))) (μ.prod μ) := by
    simp_rw [hΦ_add_eq]
    exact (hTadd_mp.integrable_comp_of_integrable hΦ_int).const_mul 4
  have hΦ_sub_int : Integrable (fun p : (Fin T → ℝ) × (Fin T → ℝ) ↦
      Φ (gaussianWeightOp L (p.1 - p.2))) (μ.prod μ) := by
    simp_rw [hΦ_sub_eq]
    exact (hTsub_mp.integrable_comp_of_integrable hΦ_int).const_mul 4
  have hΦ_fst_int : Integrable (fun p : (Fin T → ℝ) × (Fin T → ℝ) ↦
      Φ (gaussianWeightOp L p.1)) (μ.prod μ) :=
    (measurePreserving_fst (μ := μ) (ν := μ)).integrable_comp_of_integrable hΦ_int
  have hΦ_snd_int : Integrable (fun p : (Fin T → ℝ) × (Fin T → ℝ) ↦
      Φ (gaussianWeightOp L p.2)) (μ.prod μ) :=
    (measurePreserving_snd (μ := μ) (ν := μ)).integrable_comp_of_integrable hΦ_int
  have hΦ_add_val :
      ∫ p : (Fin T → ℝ) × (Fin T → ℝ), Φ (gaussianWeightOp L (p.1 + p.2)) ∂(μ.prod μ) =
        4 * ∫ g : Fin T → ℝ, Φ (gaussianWeightOp L g) ∂μ := by
    simp_rw [hΦ_add_eq]
    rw [integral_const_mul]
    exact congrArg (4 * ·) (integral_map_of_measurePreserving hTadd_mp
      (fun g : Fin T → ℝ ↦ Φ (gaussianWeightOp L g)) hΦ_int.aestronglyMeasurable)
  have hΦ_sub_val :
      ∫ p : (Fin T → ℝ) × (Fin T → ℝ), Φ (gaussianWeightOp L (p.1 - p.2)) ∂(μ.prod μ) =
        4 * ∫ g : Fin T → ℝ, Φ (gaussianWeightOp L g) ∂μ := by
    simp_rw [hΦ_sub_eq]
    rw [integral_const_mul]
    exact congrArg (4 * ·) (integral_map_of_measurePreserving hTsub_mp
      (fun g : Fin T → ℝ ↦ Φ (gaussianWeightOp L g)) hΦ_int.aestronglyMeasurable)
  have hΦ_fst_val :
      ∫ p : (Fin T → ℝ) × (Fin T → ℝ), Φ (gaussianWeightOp L p.1) ∂(μ.prod μ) =
        ∫ g : Fin T → ℝ, Φ (gaussianWeightOp L g) ∂μ :=
    integral_map_of_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
      (fun g : Fin T → ℝ ↦ Φ (gaussianWeightOp L g)) hΦ_int.aestronglyMeasurable
  have hΦ_snd_val :
      ∫ p : (Fin T → ℝ) × (Fin T → ℝ), Φ (gaussianWeightOp L p.2) ∂(μ.prod μ) =
        ∫ g : Fin T → ℝ, Φ (gaussianWeightOp L g) ∂μ :=
    integral_map_of_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
      (fun g : Fin T → ℝ ↦ Φ (gaussianWeightOp L g)) hΦ_int.aestronglyMeasurable
  have hpt : ∀ p : (Fin T → ℝ) × (Fin T → ℝ),
      biweightedPMTrace Q (gaussianWeightOp L p.1) (gaussianWeightOp L p.2) ρ τ +
        biweightedPMTrace Q (gaussianWeightOp L p.2) (gaussianWeightOp L p.1) ρ τ ≤
      (1 / 2 : ℝ) * (Φ (gaussianWeightOp L (p.1 + p.2)) + Φ (gaussianWeightOp L (p.1 - p.2))) +
        Φ (gaussianWeightOp L p.1) + Φ (gaussianWeightOp L p.2) := fun p ↦ by
    set X := gaussianWeightOp L p.1
    set Y := gaussianWeightOp L p.2
    have hC : IsSeparablePositiveTensor (TensorProduct.map ρ τ) :=
      isSeparablePositiveTensor_tensorProduct hρ hτ
    have hquad_i : ∀ i : Fin r,
        (LinearMap.trace ℂ (S ⊗[ℂ] S)
          (TensorProduct.map ρ τ * TensorProduct.map X Y * TensorProduct.map (Q i) (Q i) *
            LinearMap.adjoint (TensorProduct.map X Y))).re +
        (LinearMap.trace ℂ (S ⊗[ℂ] S)
          (TensorProduct.map ρ τ * TensorProduct.map Y X * TensorProduct.map (Q i) (Q i) *
            LinearMap.adjoint (TensorProduct.map Y X))).re ≤
        (1 / 2 : ℝ) *
          ((LinearMap.trace ℂ (S ⊗[ℂ] S)
            (TensorProduct.map ρ τ * adjointTensorOp (X + Y) (TensorProduct.map (Q i) (Q i)))).re +
           (LinearMap.trace ℂ (S ⊗[ℂ] S)
            (TensorProduct.map ρ τ * adjointTensorOp (X - Y) (TensorProduct.map (Q i) (Q i)))).re) +
        (LinearMap.trace ℂ (S ⊗[ℂ] S)
          (TensorProduct.map ρ τ * adjointTensorOp X (TensorProduct.map (Q i) (Q i)))).re +
        (LinearMap.trace ℂ (S ⊗[ℂ] S)
          (TensorProduct.map ρ τ * adjointTensorOp Y (TensorProduct.map (Q i) (Q i)))).re :=
      fun i ↦ re_trace_symmetrization_quadrature hC
        (isSeparablePositiveTensor_tensorProduct (hQ.isPositive i) (hQ.isPositive i)) X Y
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hquad_i i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hdiag (J : S →ₗ[ℂ] S) :
        ∑ i : Fin r, (LinearMap.trace ℂ (S ⊗[ℂ] S)
          (TensorProduct.map ρ τ * adjointTensorOp J (TensorProduct.map (Q i) (Q i)))).re =
          Φ J := by
      dsimp only [Φ]
      rw [← biweightedPMTrace_self hQ J ρ hτ,
        biweightedPMTrace_eq_tensor_trace hQ.isPositive J J hρ hτ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [adjointTensorOp_def, mul_assoc]
    rw [biweightedPMTrace_eq_tensor_trace hQ.isPositive X Y hρ hτ,
      biweightedPMTrace_eq_tensor_trace hQ.isPositive Y X hρ hτ,
      gaussianWeightOp_add, gaussianWeightOp_sub]
    change _ + _ ≤ (1 / 2 : ℝ) * (Φ (X + Y) + Φ (X - Y)) + Φ X + Φ Y
    rw [← hdiag (X + Y), ← hdiag (X - Y), ← hdiag X, ← hdiag Y]
    exact hsum
  have hΦ_sum_int : Integrable (fun p : (Fin T → ℝ) × (Fin T → ℝ) ↦
      (1 / 2 : ℝ) * (Φ (gaussianWeightOp L (p.1 + p.2)) + Φ (gaussianWeightOp L (p.1 - p.2))))
      (μ.prod μ) :=
    (hΦ_add_int.add hΦ_sub_int).const_mul (1 / 2 : ℝ)
  have hΦ_rhs_int : Integrable (fun p : (Fin T → ℝ) × (Fin T → ℝ) ↦
      (1 / 2 : ℝ) * (Φ (gaussianWeightOp L (p.1 + p.2)) + Φ (gaussianWeightOp L (p.1 - p.2))) +
        Φ (gaussianWeightOp L p.1)) (μ.prod μ) :=
    hΦ_sum_int.add hΦ_fst_int
  have hint_mono := integral_mono (hbi_int.add hbi_swap_int) (hΦ_rhs_int.add hΦ_snd_int) hpt
  dsimp only [Pi.add_apply] at hint_mono
  rw [integral_add hbi_int hbi_swap_int, hbi_swap_eq,
    integral_add hΦ_rhs_int hΦ_snd_int, integral_add hΦ_sum_int hΦ_fst_int,
    integral_const_mul, integral_add hΦ_add_int hΦ_sub_int,
    hΦ_add_val, hΦ_sub_val, hΦ_fst_val, hΦ_snd_val] at hint_mono
  have hbi_le :
      ∫ p : (Fin T → ℝ) × (Fin T → ℝ),
          biweightedPMTrace Q (gaussianWeightOp L p.1) (gaussianWeightOp L p.2) ρ τ ∂
          (μ.prod μ) ≤
        3 * ∫ g : Fin T → ℝ, Φ (gaussianWeightOp L g) ∂μ := by
    linarith
  exact (sum_re_trace_weightedPM_le_expectation_biweighted hρ hτ hQ L).trans hbi_le

end GaussianRandomization

end Papers.arxiv_2412_12413
