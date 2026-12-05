module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Alexander Tyurin, Peter
   Richtárik, "Improving the Worst-Case Bidirectional Communication Complexity for Nonconvex
   Distributed Optimization under Function Similarity", arXiv:2402.06412,
   https://arxiv.org/abs/2402.06412. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_06412/README.md.
-/

public import PaperLib.Optimization.Compression.Contractive
public import PaperLib.Optimization.Compression.Unbiased
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2402_06412.Defs
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Stochastic Compression Classes and Sub-σ-Algebra Independence Calculus

This module formalizes the stochastic compression families $\mathbb{U}(\omega)$,
$\mathbb{U}(A, B)$, $\mathbb{P}(\theta)$, and $\mathbb{B}(\alpha)$, the Euclidean variance
decomposition, sub-σ-algebra conditional variance/orthogonality laws for independent compressor
applications, `Bernoulli(p)` coin integration, and reusable primal `w`-step expectation bounds on
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_06412.Compressor`, `Papers.arxiv_2402_06412.IsUnbiasedCompressor`,
  `Papers.arxiv_2402_06412.AreIndependentCompressors`,
  `Papers.arxiv_2402_06412.IsABCompressorFamily`,
  `Papers.arxiv_2402_06412.IsCorrelatedCompressorFamily`,
  `Papers.arxiv_2402_06412.IsBiasedCompressor`,
  `Papers.arxiv_2402_06412.IsSparseCompressor`,
  `Papers.arxiv_2402_06412.measurable_vecSupportCard` — stochastic and sparse compression
  operator families.
* `Papers.arxiv_2402_06412.variance_decomp`,
  `Papers.arxiv_2402_06412.convex_comb_norm_sq_eq` — Euclidean bias–variance and two-point
  Bernoulli variance identities.
* `Papers.arxiv_2402_06412.unbiasedCompressor_indep_apply`,
  `Papers.arxiv_2402_06412.correlatedCompressor_indep_apply`,
  `Papers.arxiv_2402_06412.indepCompressors_indep_apply`,
  `Papers.arxiv_2402_06412.IsBernoulliCoin` — sub-σ-algebra independence and conditional
  variance/orthogonality calculus.
* `Papers.arxiv_2402_06412.primal_w_step_unbiased`,
  `Papers.arxiv_2402_06412.primal_w_step_correlated`,
  `Papers.arxiv_2402_06412.primal_w_step_correlated_eq_of_zero` — reusable one-step expectation
  bounds for Bernoulli(`p`) + primal compressor updates.

## Source correspondence

* `arXiv:2402.06412` (`neurips_2024.tex`): `\label{def:unbiased_compression}`,
  `\label{lemma:w_sum_x}`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2402_06412

/-! ### 1. Stochastic compression operator classes -/

/-- A stochastic compression operator on `ℝ^d` parameterized by sample space `Ω`. -/
abbrev Compressor (Ω : Type*) (d : ℕ) : Type _ :=
  Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)

/-- Unbiased compression operator `C ∈ 𝕌(ω)`, backed by `Optimization.IsUnbiasedCompressor C P ω`
together with `0 ≤ ω`. -/
def IsUnbiasedCompressor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (ω : ℝ) (C : Compressor Ω d) : Prop :=
  0 ≤ ω ∧ Optimization.IsUnbiasedCompressor C P ω

theorem isUnbiasedCompressor_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (ω : ℝ) (C : Compressor Ω d) :
    IsUnbiasedCompressor P ω C = (0 ≤ ω ∧ Optimization.IsUnbiasedCompressor C P ω) := by
  unfold IsUnbiasedCompressor; rfl

@[simp]
theorem isUnbiasedCompressor_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ω : ℝ} {C : Compressor Ω d} :
    IsUnbiasedCompressor P ω C ↔
      0 ≤ ω ∧ ∀ x : EuclideanSpace ℝ (Fin d),
        MemLp (fun s ↦ C s x) 2 P ∧ ∫ s, C s x ∂P = x ∧
          ∫ s, ‖C s x - x‖ ^ 2 ∂P ≤ ω * ‖x‖ ^ 2 := by
  rw [isUnbiasedCompressor_def, Optimization.isUnbiasedCompressor_iff]
  exact ⟨fun ⟨hω, h1, h2, h3⟩ ↦ ⟨hω, fun x ↦ ⟨h1 x, h2 x, h3 x⟩⟩,
    fun ⟨hω, hx⟩ ↦ ⟨hω, fun x ↦ (hx x).1, fun x ↦ (hx x).2.1, fun x ↦ (hx x).2.2⟩⟩

theorem IsUnbiasedCompressor.toHorizon {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ω : ℝ} {C : Compressor Ω d} (hC : IsUnbiasedCompressor P ω C) :
    Optimization.IsUnbiasedCompressor C P ω :=
  (isUnbiasedCompressor_def P ω C ▸ hC).2

theorem IsUnbiasedCompressor.nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ω : ℝ} {C : Compressor Ω d} (hC : IsUnbiasedCompressor P ω C) : 0 ≤ ω :=
  (isUnbiasedCompressor_def P ω C ▸ hC).1

theorem IsUnbiasedCompressor.memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ω : ℝ} {C : Compressor Ω d} (hC : IsUnbiasedCompressor P ω C)
    (x : EuclideanSpace ℝ (Fin d)) : MemLp (fun s ↦ C s x) 2 P :=
  hC.toHorizon.memLp_apply x

theorem IsUnbiasedCompressor.integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {d : ℕ} {ω : ℝ} {C : Compressor Ω d}
    (hC : IsUnbiasedCompressor P ω C) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun s ↦ C s x) P :=
  hC.toHorizon.integrable x

theorem IsUnbiasedCompressor.integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ω : ℝ} {C : Compressor Ω d} (hC : IsUnbiasedCompressor P ω C)
    (x : EuclideanSpace ℝ (Fin d)) : ∫ s, C s x ∂P = x :=
  hC.toHorizon.integral_eq x

theorem IsUnbiasedCompressor.integral_norm_sub_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {ω : ℝ} {C : Compressor Ω d}
    (hC : IsUnbiasedCompressor P ω C) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ s, ‖C s x - x‖ ^ 2 ∂P ≤ ω * ‖x‖ ^ 2 :=
  hC.toHorizon.integral_norm_sub_sq_le x

theorem IsUnbiasedCompressor.mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ω ω' : ℝ} {C : Compressor Ω d} (hω : ω ≤ ω') (hC : IsUnbiasedCompressor P ω C) :
    IsUnbiasedCompressor P ω' C :=
  (isUnbiasedCompressor_def P ω' C).mpr ⟨hC.nonneg.trans hω, hC.toHorizon.mono hω⟩

/-- Mutual independence of an `n`-tuple of compressors at any deterministic tuple of evaluation
points `x_1, …, x_n ∈ ℝ^d`. -/
def AreIndependentCompressors {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n d : ℕ}
    (C : Fin n → Compressor Ω d) : Prop :=
  ∀ x : Fin n → EuclideanSpace ℝ (Fin d), ProbabilityTheory.iIndepFun (fun i s ↦ C i s (x i)) P

theorem areIndependentCompressors_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n d : ℕ}
    (C : Fin n → Compressor Ω d) :
    AreIndependentCompressors P C =
      ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        ProbabilityTheory.iIndepFun (fun i s ↦ C i s (x i)) P := by
  unfold AreIndependentCompressors; rfl

@[simp]
theorem areIndependentCompressors_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
    {C : Fin n → Compressor Ω d} :
    AreIndependentCompressors P C ↔
      ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
        ProbabilityTheory.iIndepFun (fun i s ↦ C i s (x i)) P := by
  unfold AreIndependentCompressors; rfl

/-- Family of unbiased compressors satisfying the `AB`-inequality (`{C_i} ∈ 𝕌(A, B)`). -/
def IsABCompressorFamily {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n d : ℕ}
    (A B : ℝ) (C : Fin n → Compressor Ω d) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧
    (∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
      Integrable (fun s ↦ C i s x) P ∧ ∫ s, C i s x ∂P = x) ∧
    ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      Integrable (fun s ↦ ‖avgVec (fun i ↦ C i s (x i)) - avgVec x‖ ^ 2) P ∧
        ∫ s, ‖avgVec (fun i ↦ C i s (x i)) - avgVec x‖ ^ 2 ∂P ≤
          A * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2) - B * ‖avgVec x‖ ^ 2

theorem isABCompressorFamily_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n d : ℕ}
    (A B : ℝ) (C : Fin n → Compressor Ω d) :
    IsABCompressorFamily P A B C =
      (0 ≤ A ∧ 0 ≤ B ∧
        (∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
          Integrable (fun s ↦ C i s x) P ∧ ∫ s, C i s x ∂P = x) ∧
        ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
          Integrable (fun s ↦ ‖avgVec (fun i ↦ C i s (x i)) - avgVec x‖ ^ 2) P ∧
            ∫ s, ‖avgVec (fun i ↦ C i s (x i)) - avgVec x‖ ^ 2 ∂P ≤
              A * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2) - B * ‖avgVec x‖ ^ 2) := by
  unfold IsABCompressorFamily; rfl

@[simp]
theorem isABCompressorFamily_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
    {A B : ℝ} {C : Fin n → Compressor Ω d} :
    IsABCompressorFamily P A B C ↔
      0 ≤ A ∧ 0 ≤ B ∧
        (∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
          Integrable (fun s ↦ C i s x) P ∧ ∫ s, C i s x ∂P = x) ∧
        ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
          Integrable (fun s ↦ ‖avgVec (fun i ↦ C i s (x i)) - avgVec x‖ ^ 2) P ∧
            ∫ s, ‖avgVec (fun i ↦ C i s (x i)) - avgVec x‖ ^ 2 ∂P ≤
              A * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2) - B * ‖avgVec x‖ ^ 2 := by
  unfold IsABCompressorFamily; rfl

/-- Collection of correlated compressors `{C_i} ∈ ℙ(θ)`: unbiased worker compressors whose average
at a common input `x` has variance bounded by `θ * ‖x‖ ^ 2`. -/
def IsCorrelatedCompressorFamily {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n d : ℕ}
    (θ : ℝ) (C : Fin n → Compressor Ω d) : Prop :=
  0 ≤ θ ∧
    (∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
      Integrable (fun s ↦ C i s x) P ∧ ∫ s, C i s x ∂P = x) ∧
    ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun s ↦ ‖avgVec (fun i ↦ C i s x) - x‖ ^ 2) P ∧
        ∫ s, ‖avgVec (fun i ↦ C i s x) - x‖ ^ 2 ∂P ≤ θ * ‖x‖ ^ 2

theorem isCorrelatedCompressorFamily_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n d : ℕ}
    (θ : ℝ) (C : Fin n → Compressor Ω d) :
    IsCorrelatedCompressorFamily P θ C =
      (0 ≤ θ ∧
        (∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
          Integrable (fun s ↦ C i s x) P ∧ ∫ s, C i s x ∂P = x) ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          Integrable (fun s ↦ ‖avgVec (fun i ↦ C i s x) - x‖ ^ 2) P ∧
            ∫ s, ‖avgVec (fun i ↦ C i s x) - x‖ ^ 2 ∂P ≤ θ * ‖x‖ ^ 2) := by
  unfold IsCorrelatedCompressorFamily; rfl

@[simp]
theorem isCorrelatedCompressorFamily_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
    {θ : ℝ} {C : Fin n → Compressor Ω d} :
    IsCorrelatedCompressorFamily P θ C ↔
      0 ≤ θ ∧
        (∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
          Integrable (fun s ↦ C i s x) P ∧ ∫ s, C i s x ∂P = x) ∧
        ∀ x : EuclideanSpace ℝ (Fin d),
          Integrable (fun s ↦ ‖avgVec (fun i ↦ C i s x) - x‖ ^ 2) P ∧
            ∫ s, ‖avgVec (fun i ↦ C i s x) - x‖ ^ 2 ∂P ≤ θ * ‖x‖ ^ 2 := by
  unfold IsCorrelatedCompressorFamily; rfl

theorem IsCorrelatedCompressorFamily.nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {θ : ℝ} {C : Fin n → Compressor Ω d}
    (hC : IsCorrelatedCompressorFamily P θ C) : 0 ≤ θ :=
  (isCorrelatedCompressorFamily_iff.mp hC).1

theorem IsCorrelatedCompressorFamily.mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {θ θ' : ℝ} {C : Fin n → Compressor Ω d} (hθ : θ ≤ θ')
    (hC : IsCorrelatedCompressorFamily P θ C) : IsCorrelatedCompressorFamily P θ' C := by
  rcases isCorrelatedCompressorFamily_iff.mp hC with ⟨hθ0, hunb, hvar⟩
  exact isCorrelatedCompressorFamily_iff.mpr ⟨hθ0.trans hθ, hunb, fun x ↦ ⟨(hvar x).1,
    (hvar x).2.trans (mul_le_mul_of_nonneg_right hθ (sq_nonneg _))⟩⟩

/-- When `0 < n` and `0 < d`, any `AB`-compressor family satisfies `B ≤ A`. -/
theorem IsABCompressorFamily.le_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {A B : ℝ} {C : Fin n → Compressor Ω d}
    (hn : 0 < n) (hd : 0 < d) (hAB : IsABCompressorFamily P A B C) : B ≤ A := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hbound := ((isABCompressorFamily_iff.mp hAB).2.2.2 (fun _ ↦ e0)).2
  have hnn : 0 ≤ ∫ s, ‖avgVec (fun i ↦ C i s e0) - avgVec (fun _ : Fin n ↦ e0)‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [avgVec_const hn e0] at hbound hnn
  simp only [he0, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, inv_mul_cancel₀ hn'] at hbound
  linarith

/-- Any `AB`-compressor family with `B ≤ A` and `0 < n` belongs to `ℙ(A - B)`. -/
theorem IsABCompressorFamily.isCorrelatedCompressorFamily {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n d : ℕ} {A B : ℝ} {C : Fin n → Compressor Ω d}
    (hn : 0 < n) (hBA : B ≤ A) (hAB : IsABCompressorFamily P A B C) :
    IsCorrelatedCompressorFamily P (A - B) C := by
  rcases isABCompressorFamily_iff.mp hAB with ⟨_, _, hunb, hvar⟩
  refine isCorrelatedCompressorFamily_iff.mpr ⟨sub_nonneg.mpr hBA, hunb, fun x ↦ ?_⟩
  have hx := hvar (fun _ ↦ x)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [avgVec_const hn x] at hx
  refine ⟨hx.1, hx.2.trans_eq ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ hn']
  ring

/-- Biased contractive compressor `C ∈ 𝔹(α)`, backed by
`Optimization.IsContractiveCompressor C P α` together with `0 < α ≤ 1`. -/
def IsBiasedCompressor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (α : ℝ) (C : Compressor Ω d) : Prop :=
  0 < α ∧ α ≤ 1 ∧ Optimization.IsContractiveCompressor C P α

theorem isBiasedCompressor_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (α : ℝ) (C : Compressor Ω d) :
    IsBiasedCompressor P α C = (0 < α ∧ α ≤ 1 ∧ Optimization.IsContractiveCompressor C P α) := by
  unfold IsBiasedCompressor; rfl

@[simp]
theorem isBiasedCompressor_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {α : ℝ} {C : Compressor Ω d} :
    IsBiasedCompressor P α C ↔
      0 < α ∧ α ≤ 1 ∧ ∀ x : EuclideanSpace ℝ (Fin d),
        MemLp (fun s ↦ C s x) 2 P ∧ ∫ s, ‖C s x - x‖ ^ 2 ∂P ≤ (1 - α) * ‖x‖ ^ 2 := by
  rw [isBiasedCompressor_def, Optimization.isContractiveCompressor_iff]
  exact ⟨fun ⟨h0, h1, hL2, hle⟩ ↦ ⟨h0, h1, fun x ↦ ⟨hL2 x, hle x⟩⟩,
    fun ⟨h0, h1, hx⟩ ↦ ⟨h0, h1, fun x ↦ (hx x).1, fun x ↦ (hx x).2⟩⟩

theorem IsBiasedCompressor.toHorizon {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {α : ℝ} {C : Compressor Ω d} (hC : IsBiasedCompressor P α C) :
    Optimization.IsContractiveCompressor C P α :=
  (isBiasedCompressor_def P α C ▸ hC).2.2

theorem IsBiasedCompressor.pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {α : ℝ} {C : Compressor Ω d} (hC : IsBiasedCompressor P α C) : 0 < α :=
  (isBiasedCompressor_def P α C ▸ hC).1

theorem IsBiasedCompressor.le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {α : ℝ} {C : Compressor Ω d} (hC : IsBiasedCompressor P α C) : α ≤ 1 :=
  (isBiasedCompressor_def P α C ▸ hC).2.1

theorem IsBiasedCompressor.memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {α : ℝ} {C : Compressor Ω d} (hC : IsBiasedCompressor P α C)
    (x : EuclideanSpace ℝ (Fin d)) : MemLp (fun s ↦ C s x) 2 P :=
  hC.toHorizon.memLp_apply x

theorem IsBiasedCompressor.integral_norm_sub_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {α : ℝ} {C : Compressor Ω d} (hC : IsBiasedCompressor P α C)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ s, ‖C s x - x‖ ^ 2 ∂P ≤ (1 - α) * ‖x‖ ^ 2 :=
  hC.toHorizon.integral_norm_sub_sq_le x

/-- Sparsity condition for a compressor `C`: for every sample `s` and vector `x ∈ ℝ^d`, the
output `C s x` has at most `K` nonzero coordinates. -/
def IsSparseCompressor {Ω : Type*} {d : ℕ} (K : ℕ) (C : Compressor Ω d) : Prop :=
  ∀ (s : Ω) (x : EuclideanSpace ℝ (Fin d)), vecSupportCard (C s x) ≤ K

theorem isSparseCompressor_def {Ω : Type*} {d : ℕ} (K : ℕ) (C : Compressor Ω d) :
    IsSparseCompressor K C =
      ∀ (s : Ω) (x : EuclideanSpace ℝ (Fin d)), vecSupportCard (C s x) ≤ K := by
  unfold IsSparseCompressor; rfl

@[simp]
theorem isSparseCompressor_iff {Ω : Type*} {d : ℕ} {K : ℕ} {C : Compressor Ω d} :
    IsSparseCompressor K C ↔
      ∀ (s : Ω) (x : EuclideanSpace ℝ (Fin d)), vecSupportCard (C s x) ≤ K := by
  unfold IsSparseCompressor; rfl

/-- Monotonicity of `IsSparseCompressor` in the sparsity budget `K`. -/
theorem IsSparseCompressor.mono {Ω : Type*} {d K K' : ℕ} {C : Compressor Ω d}
    (hKK' : K ≤ K') (hC : IsSparseCompressor K C) : IsSparseCompressor K' C :=
  isSparseCompressor_iff.mpr fun s x ↦ (isSparseCompressor_iff.mp hC s x).trans hKK'

/-- Measurability of `s ↦ vecSupportCard (X s)` for a measurable random vector `X : Ω → ℝ^d`. -/
theorem measurable_vecSupportCard {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) :
    Measurable (fun s ↦ vecSupportCard (X s)) := by
  have heq : (fun s ↦ vecSupportCard (X s)) =
      fun s ↦ ∑ m : Fin d, if X s m ≠ 0 then (1 : ℕ) else 0 := by
    ext s
    rw [vecSupportCard_apply, Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
  have hcoord : Measurable (fun s ↦ X s m) :=
    ((measurable_pi_apply m).comp (PiLp.continuous_ofLp 2 _).measurable).comp hX
  exact Measurable.ite ((measurableSet_singleton (0 : ℝ)).compl.preimage hcoord)
    measurable_const measurable_const

/-! ### 2. Bias–variance decomposition and two-point Bernoulli variance identity -/

/-- Bias–variance decomposition `𝔼[‖X - c‖ ^ 2] = 𝔼[‖X - 𝔼[X]‖ ^ 2] + ‖𝔼[X] - c‖ ^ 2` for a
square-integrable random vector `X` on a probability space. -/
theorem variance_decomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : MemLp X 2 P) (c : EuclideanSpace ℝ (Fin d)) :
    ∫ s, ‖X s - c‖ ^ 2 ∂P =
      ∫ s, ‖X s - ∫ s', X s' ∂P‖ ^ 2 ∂P + ‖(∫ s', X s' ∂P) - c‖ ^ 2 := by
  set μX : EuclideanSpace ℝ (Fin d) := ∫ s', X s' ∂P
  have hY : MemLp (fun s ↦ X s - μX) 2 P := hX.sub (memLp_const μX)
  have hint_sq : Integrable (fun s ↦ ‖X s - μX‖ ^ 2) P := hY.integrable_norm_pow (by norm_num)
  have hint_Y : Integrable (fun s ↦ X s - μX) P := hY.integrable one_le_two
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (innerSL ℝ).flip (μX - c)
  have hint_cross : Integrable (fun s ↦ 2 * ⟪X s - μX, μX - c⟫_ℝ) P :=
    (L.integrable_comp hint_Y).const_mul 2
  have hexp : ∀ s, ‖X s - c‖ ^ 2 =
      ‖X s - μX‖ ^ 2 + 2 * ⟪X s - μX, μX - c⟫_ℝ + ‖μX - c‖ ^ 2 := fun s ↦ by
    have h : X s - c = (X s - μX) + (μX - c) := by abel
    rw [h, norm_add_sq_real]
  simp_rw [hexp]
  have h1 : ∫ s, (‖X s - μX‖ ^ 2 + 2 * ⟪X s - μX, μX - c⟫_ℝ + ‖μX - c‖ ^ 2) ∂P =
      ∫ s, (‖X s - μX‖ ^ 2 + 2 * ⟪X s - μX, μX - c⟫_ℝ) ∂P + ∫ _s, ‖μX - c‖ ^ 2 ∂P :=
    integral_add (hint_sq.add hint_cross) (integrable_const _)
  have h2 : ∫ s, (‖X s - μX‖ ^ 2 + 2 * ⟪X s - μX, μX - c⟫_ℝ) ∂P =
      ∫ s, ‖X s - μX‖ ^ 2 ∂P + ∫ s, 2 * ⟪X s - μX, μX - c⟫_ℝ ∂P :=
    integral_add hint_sq hint_cross
  have hzero : ∫ s, ⟪X s - μX, μX - c⟫_ℝ ∂P = 0 := by
    change ∫ s, L (X s - μX) ∂P = 0
    rw [L.integral_comp_comm hint_Y, integral_sub (hX.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self, map_zero]
  rw [h1, h2, integral_const_mul, hzero, mul_zero, add_zero, integral_const, probReal_univ,
    one_smul]

/-- Second-moment upper bound `𝔼[‖C(x)‖ ^ 2] ≤ (ω + 1) * ‖x‖ ^ 2` for an unbiased compressor
`C ∈ 𝕌(ω)` on a probability space. -/
theorem IsUnbiasedCompressor.integral_norm_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {ω : ℝ} {C : Compressor Ω d}
    (hC : IsUnbiasedCompressor P ω C) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ s, ‖C s x‖ ^ 2 ∂P ≤ (ω + 1) * ‖x‖ ^ 2 := by
  have hvd := variance_decomp (hC.memLp x) 0
  simp only [sub_zero, hC.integral_eq x] at hvd
  linarith [hC.integral_norm_sub_sq_le x]

/-- Two-point inner-product variance identity:
`p * ‖a‖ ^ 2 + (1 - p) * ‖b‖ ^ 2 = ‖p • a + (1 - p) • b‖ ^ 2 + p * (1 - p) * ‖a - b‖ ^ 2`. -/
theorem convex_comb_norm_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (a b : E) :
    p * ‖a‖ ^ 2 + (1 - p) * ‖b‖ ^ 2 =
      ‖p • a + (1 - p) • b‖ ^ 2 + p * (1 - p) * ‖a - b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  ring

/-! ### 3. Sub-σ-algebra independence calculus -/

private structure MeasCarrier (Ω : Type*) (m : MeasurableSpace Ω) where
  val : Ω

private instance (Ω : Type*) (m : MeasurableSpace Ω) : MeasurableSpace (MeasCarrier Ω m) :=
  MeasurableSpace.comap MeasCarrier.val m

/-- Monotonicity of product measurable spaces in both factors. -/
theorem prod_measurableSpace_mono {α β : Type*} {m₁ m₂ : MeasurableSpace α}
    {n₁ n₂ : MeasurableSpace β} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    @Prod.instMeasurableSpace α β m₁ n₁ ≤ @Prod.instMeasurableSpace α β m₂ n₂ :=
  sup_le_sup (MeasurableSpace.comap_mono (g := Prod.fst) hm)
    (MeasurableSpace.comap_mono (g := Prod.snd) hn)

private lemma integral_add_norm_sq_of_inner_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {V Δ : Ω → EuclideanSpace ℝ (Fin d)}
    (hV : MemLp V 2 P) (hΔ : MemLp Δ 2 P) (horth : ∫ s, ⟪Δ s, V s⟫_ℝ ∂P = 0) :
    ∫ s, ‖V s + Δ s‖ ^ 2 ∂P = ∫ s, ‖V s‖ ^ 2 ∂P + ∫ s, ‖Δ s‖ ^ 2 ∂P := by
  have hV2 : Integrable (fun s ↦ ‖V s‖ ^ 2) P := hV.integrable_norm_pow (by norm_num)
  have hΔ2 : Integrable (fun s ↦ ‖Δ s‖ ^ 2) P := hΔ.integrable_norm_pow (by norm_num)
  have hcross : Integrable (fun s ↦ 2 * ⟪Δ s, V s⟫_ℝ) P := (hΔ.integrable_inner hV).const_mul 2
  have hexp : ∀ s, ‖V s + Δ s‖ ^ 2 = (‖V s‖ ^ 2 + ‖Δ s‖ ^ 2) + 2 * ⟪Δ s, V s⟫_ℝ := fun s ↦ by
    rw [norm_add_sq_real, real_inner_comm]; ring
  simp_rw [hexp]
  rw [integral_add (f := fun s ↦ ‖V s‖ ^ 2 + ‖Δ s‖ ^ 2) (g := fun s ↦ 2 * ⟪Δ s, V s⟫_ℝ)
      (hV2.add hΔ2) hcross,
    integral_add (f := fun s ↦ ‖V s‖ ^ 2) (g := fun s ↦ ‖Δ s‖ ^ 2) hV2 hΔ2,
    integral_const_mul, horth, mul_zero, add_zero]

/-- Integrability of a finite sum of integrable functions. -/
theorem integrable_sum_finset {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {ι : Type*} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Linearity of Bochner integration over a finite sum. -/
theorem integral_sum_finset {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} {ι : Type*} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma kernel_prod_bound {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁] (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {U V : Ω₁ → EuclideanSpace ℝ (Fin d)}
    (hU_meas : Measurable U) (hU_L2 : MemLp U 2 μ₁) (hV_L2 : MemLp V 2 μ₁)
    {K : Ω₂ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_L2 : ∀ x, MemLp (fun ω₂ ↦ K ω₂ x) 2 μ₂)
    (hK_zero : ∀ x, ∫ ω₂, K ω₂ x ∂μ₂ = 0)
    (hK_var : ∀ x, ∫ ω₂, ‖K ω₂ x‖ ^ 2 ∂μ₂ ≤ c * ‖x‖ ^ 2) :
    MemLp (fun p : Ω₁ × Ω₂ ↦ K p.2 (U p.1)) 2 (μ₁.prod μ₂) ∧
      (∀ A : Set Ω₁, MeasurableSet A →
        ∫ p in A ×ˢ Set.univ, ‖K p.2 (U p.1)‖ ^ 2 ∂(μ₁.prod μ₂) ≤
          c * ∫ ω₁ in A, ‖U ω₁‖ ^ 2 ∂μ₁) ∧
      (∀ A : Set Ω₁, MeasurableSet A →
        ∫ p in A ×ˢ Set.univ, ⟪K p.2 (U p.1), V p.1⟫_ℝ ∂(μ₁.prod μ₂) = 0) := by
  let G : Ω₁ × Ω₂ → EuclideanSpace ℝ (Fin d) := fun p ↦ K p.2 (U p.1)
  have hG_meas : Measurable G := hK_meas.comp (measurable_snd.prodMk (hU_meas.comp measurable_fst))
  have hG_L2 : MemLp G 2 (μ₁.prod μ₂) := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        (by norm_num) (by norm_num) hG_meas.aestronglyMeasurable,
      ENNReal.toReal_ofNat, lintegral_prod _ (hG_meas.eNorm.pow_const (2 : ℝ)).aemeasurable]
    have hinner : ∀ ω₁, (∫⁻ ω₂, ‖K ω₂ (U ω₁)‖ₑ ^ (2 : ℝ) ∂μ₂) ≤
        ENNReal.ofReal c * ‖U ω₁‖ₑ ^ (2 : ℝ) := by
      intro ω₁
      have hconv : ∫⁻ ω₂, ‖K ω₂ (U ω₁)‖ₑ ^ (2 : ℝ) ∂μ₂ =
          ENNReal.ofReal (∫ ω₂, ‖K ω₂ (U ω₁)‖ ^ 2 ∂μ₂) := by
        rw [ofReal_integral_eq_lintegral_ofReal ((hK_L2 (U ω₁)).integrable_norm_pow (by norm_num))
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun ω₂ ↦ ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
      rw [hconv, ← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2,
        ← ENNReal.ofReal_mul hc]
      exact ENNReal.ofReal_le_ofReal (hK_var (U ω₁))
    calc
      (∫⁻ ω₁, ∫⁻ ω₂, ‖K ω₂ (U ω₁)‖ₑ ^ (2 : ℝ) ∂μ₂ ∂μ₁)
        ≤ ∫⁻ ω₁, ENNReal.ofReal c * ‖U ω₁‖ₑ ^ (2 : ℝ) ∂μ₁ := lintegral_mono hinner
      _ = ENNReal.ofReal c * ∫⁻ ω₁, ‖U ω₁‖ₑ ^ (2 : ℝ) ∂μ₁ :=
          lintegral_const_mul _ (hU_meas.eNorm.pow_const _)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
            (by norm_num) (by norm_num) hU_L2.aestronglyMeasurable).mp hU_L2)
  have hint_G2 : Integrable (fun p : Ω₁ × Ω₂ ↦ ‖K p.2 (U p.1)‖ ^ 2) (μ₁.prod μ₂) :=
    hG_L2.integrable_norm_pow (by norm_num)
  have hint_H : Integrable (fun p : Ω₁ × Ω₂ ↦ ⟪K p.2 (U p.1), V p.1⟫_ℝ) (μ₁.prod μ₂) :=
    hG_L2.integrable_inner (hV_L2.comp_fst μ₂)
  refine ⟨hG_L2, fun A hA ↦ ?_, fun A hA ↦ ?_⟩
  · rw [setIntegral_prod (fun p ↦ ‖K p.2 (U p.1)‖ ^ 2) hint_G2.integrableOn]
    simp only [Measure.restrict_univ]
    calc
      (∫ ω₁ in A, ∫ ω₂, ‖K ω₂ (U ω₁)‖ ^ 2 ∂μ₂ ∂μ₁)
        ≤ ∫ ω₁ in A, c * ‖U ω₁‖ ^ 2 ∂μ₁ :=
          setIntegral_mono_on hint_G2.integral_prod_left.integrableOn
            ((hU_L2.integrable_norm_pow (by norm_num)).const_mul c).integrableOn hA
            fun ω₁ _ ↦ hK_var (U ω₁)
      _ = c * ∫ ω₁ in A, ‖U ω₁‖ ^ 2 ∂μ₁ := integral_const_mul c _
  · rw [setIntegral_prod (fun p ↦ ⟪K p.2 (U p.1), V p.1⟫_ℝ) hint_H.integrableOn]
    simp only [Measure.restrict_univ]
    have hinner0 : ∀ ω₁, ∫ ω₂, ⟪K ω₂ (U ω₁), V ω₁⟫_ℝ ∂μ₂ = 0 := fun ω₁ ↦ by
      rw [integral_inner_left ((hK_L2 (U ω₁)).integrable one_le_two) (V ω₁),
        hK_zero (U ω₁), inner_zero_left]
    simp_rw [hinner0, integral_zero]

private lemma setIntegral_comp_measCarrier {Ω α : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} (hm : m ≤ mΩ)
    {φ : Ω → α} (hφ : Measurable φ) {μ : Measure α} (hmap : Measure.map φ P = μ)
    {A : Set Ω} (hA : @MeasurableSet Ω m A) {B : Set α} (hB : MeasurableSet B)
    (hpre : φ ⁻¹' B = A) {g : α → ℝ} (hg : IntegrableOn g B μ) :
    ∫ s in A, g (φ s) ∂P = ∫ y in B, g y ∂μ := by
  have h1 : A.indicator (fun s ↦ g (φ s)) = (B.indicator g) ∘ φ := by
    ext s; by_cases hs : s ∈ A
    · have : φ s ∈ B := by rw [← Set.mem_preimage, hpre]; exact hs
      simp [hs, this]
    · have : φ s ∉ B := by rw [← Set.mem_preimage, hpre]; exact hs
      simp [hs, this]
  rw [← integral_indicator (hm _ hA), h1]
  dsimp only [Function.comp]
  rw [← integral_map hφ.aemeasurable
      (by rw [hmap]; exact (hg.integrable_indicator hB).aestronglyMeasurable),
    hmap, integral_indicator hB]

private lemma compressor_kernel_indep_apply {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hind : ProbabilityTheory.Indep m₁ m₂ P)
    {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {U V : Ω → EuclideanSpace ℝ (Fin d)}
    (hU_meas : @Measurable Ω _ m₁ _ U) (hU_L2 : MemLp U 2 P)
    (hV_meas : @Measurable Ω _ m₁ _ V) (hV_L2 : MemLp V 2 P)
    {K : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hK_meas : @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ m₂ _) _ (Function.uncurry K))
    (hK_L2 : ∀ x, MemLp (fun s ↦ K s x) 2 P)
    (hK_zero : ∀ x, ∫ s, K s x ∂P = 0)
    (hK_var : ∀ x, ∫ s, ‖K s x‖ ^ 2 ∂P ≤ c * ‖x‖ ^ 2) :
    MemLp (fun s ↦ K s (U s)) 2 P ∧
      ∫ s, ‖K s (U s)‖ ^ 2 ∂P ≤ c * ∫ s, ‖U s‖ ^ 2 ∂P ∧
      ∫ s, ⟪K s (U s), V s⟫_ℝ ∂P = 0 ∧
      ∫ s, ‖V s + K s (U s)‖ ^ 2 ∂P = ∫ s, ‖V s‖ ^ 2 ∂P + ∫ s, ‖K s (U s)‖ ^ 2 ∂P ∧
      (∀ A : Set Ω, @MeasurableSet Ω m₁ A →
        ∫ s in A, ‖K s (U s)‖ ^ 2 ∂P ≤ c * ∫ s in A, ‖U s‖ ^ 2 ∂P) ∧
      (∀ A : Set Ω, @MeasurableSet Ω m₁ A →
        ∫ s in A, ⟪K s (U s), V s⟫_ℝ ∂P = 0) ∧
      condExp (m := m₁) P (fun s ↦ ‖K s (U s)‖ ^ 2) ≤ᵐ[P] fun s ↦ c * ‖U s‖ ^ 2 := by
  let to₁ : Ω → MeasCarrier Ω m₁ := MeasCarrier.mk
  let to₂ : Ω → MeasCarrier Ω m₂ := MeasCarrier.mk
  have hcomap₁ : MeasurableSpace.comap to₁ inferInstance = m₁ :=
    MeasurableSpace.ext fun s ↦
      ⟨fun ⟨_, ⟨u, hu, rfl⟩, htu⟩ ↦ by convert hu using 1; exact htu.symm,
       fun hs ↦ ⟨MeasCarrier.val ⁻¹' s, ⟨s, hs, rfl⟩, rfl⟩⟩
  have hcomap₂ : MeasurableSpace.comap to₂ inferInstance = m₂ :=
    MeasurableSpace.ext fun s ↦
      ⟨fun ⟨_, ⟨u, hu, rfl⟩, htu⟩ ↦ by convert hu using 1; exact htu.symm,
       fun hs ↦ ⟨MeasCarrier.val ⁻¹' s, ⟨s, hs, rfl⟩, rfl⟩⟩
  have hto₁ : Measurable to₁ := measurable_iff_comap_le.mpr (hcomap₁.le.trans hm₁)
  have hto₂ : Measurable to₂ := measurable_iff_comap_le.mpr (hcomap₂.le.trans hm₂)
  have hindFun : IndepFun to₁ to₂ P := by
    change ProbabilityTheory.Indep (MeasurableSpace.comap to₁ _) (MeasurableSpace.comap to₂ _) P
    rw [hcomap₁, hcomap₂]; exact hind
  let μ₁ : Measure (MeasCarrier Ω m₁) := Measure.map to₁ P
  let μ₂ : Measure (MeasCarrier Ω m₂) := Measure.map to₂ P
  have : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply hto₁ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.map_apply hto₂ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let U₁ : MeasCarrier Ω m₁ → EuclideanSpace ℝ (Fin d) := fun y ↦ U y.val
  let V₁ : MeasCarrier Ω m₁ → EuclideanSpace ℝ (Fin d) := fun y ↦ V y.val
  let K₂ : MeasCarrier Ω m₂ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y x ↦ K y.val x
  have hU₁_meas : Measurable U₁ := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap (U ∘ MeasCarrier.val) _ ≤
      MeasurableSpace.comap MeasCarrier.val m₁
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hU_meas)
  have hV₁_meas : Measurable V₁ := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap (V ∘ MeasCarrier.val) _ ≤
      MeasurableSpace.comap MeasCarrier.val m₁
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hV_meas)
  have hU₁_L2 : MemLp U₁ 2 μ₁ :=
    (memLp_map_measure_iff hU₁_meas.aestronglyMeasurable hto₁.aemeasurable).mpr hU_L2
  have hV₁_L2 : MemLp V₁ 2 μ₁ :=
    (memLp_map_measure_iff hV₁_meas.aestronglyMeasurable hto₁.aemeasurable).mpr hV_L2
  have hval₂ : @Measurable (MeasCarrier Ω m₂) Ω _ m₂ MeasCarrier.val :=
    measurable_iff_comap_le.mpr le_rfl
  have hK₂_meas : Measurable (Function.uncurry K₂) :=
    hK_meas.comp ((hval₂.comp measurable_fst).prodMk measurable_snd)
  have hK₂_L2 : ∀ x, MemLp (fun y ↦ K₂ y x) 2 μ₂ := fun x ↦
    (memLp_map_measure_iff
      ((hK₂_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      hto₂.aemeasurable).mpr (hK_L2 x)
  have hK₂_0 : ∀ x, ∫ y, K₂ y x ∂μ₂ = 0 := fun x ↦ by
    rw [integral_map (f := fun y ↦ K₂ y x) hto₂.aemeasurable
      ((hK₂_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)]
    exact hK_zero x
  have hK₂_var : ∀ x, ∫ y, ‖K₂ y x‖ ^ 2 ∂μ₂ ≤ c * ‖x‖ ^ 2 := fun x ↦ by
    rw [integral_map (f := fun y ↦ ‖K₂ y x‖ ^ 2) hto₂.aemeasurable
      (((hK₂_meas.comp
        (measurable_id.prodMk measurable_const)).norm.pow_const 2).aestronglyMeasurable)]
    exact hK_var x
  obtain ⟨hG_L2, hprod_var, hprod_orth⟩ :=
    kernel_prod_bound μ₁ μ₂ hc hU₁_meas hU₁_L2 hV₁_L2 hK₂_meas hK₂_L2 hK₂_0 hK₂_var
  let φ : Ω → MeasCarrier Ω m₁ × MeasCarrier Ω m₂ := fun s ↦ (to₁ s, to₂ s)
  have hφ : Measurable φ := hto₁.prodMk hto₂
  have hmap : Measure.map φ P = μ₁.prod μ₂ :=
    hindFun.map_prod_eq_prod_map_map hto₁.aemeasurable hto₂.aemeasurable
  have hKU_L2 : MemLp (fun s ↦ K s (U s)) 2 P := by
    change MemLp ((fun p : MeasCarrier Ω m₁ × MeasCarrier Ω m₂ ↦ K₂ p.2 (U₁ p.1)) ∘ φ) 2 P
    rw [← memLp_map_measure_iff (by rw [hmap]; exact hG_L2.aestronglyMeasurable) hφ.aemeasurable,
      hmap]
    exact hG_L2
  have hset_var : ∀ A : Set Ω, @MeasurableSet Ω m₁ A →
      ∫ s in A, ‖K s (U s)‖ ^ 2 ∂P ≤ c * ∫ s in A, ‖U s‖ ^ 2 ∂P := by
    intro A hA
    let A₁ : Set (MeasCarrier Ω m₁) := MeasCarrier.val ⁻¹' A
    have hA₁ : MeasurableSet A₁ := ⟨A, hA, rfl⟩
    rw [setIntegral_comp_measCarrier hm₁ hφ hmap hA (hA₁.prod MeasurableSet.univ)
        (by ext s; simp [φ, to₁, A₁]) (hG_L2.integrable_norm_pow (by norm_num)).integrableOn,
      setIntegral_comp_measCarrier hm₁ hto₁ rfl hA hA₁ rfl
        (hU₁_L2.integrable_norm_pow (by norm_num)).integrableOn]
    exact hprod_var A₁ hA₁
  have hset_orth : ∀ A : Set Ω, @MeasurableSet Ω m₁ A →
      ∫ s in A, ⟪K s (U s), V s⟫_ℝ ∂P = 0 := by
    intro A hA
    let A₁ : Set (MeasCarrier Ω m₁) := MeasCarrier.val ⁻¹' A
    have hA₁ : MeasurableSet A₁ := ⟨A, hA, rfl⟩
    rw [setIntegral_comp_measCarrier hm₁ hφ hmap hA (hA₁.prod MeasurableSet.univ)
      (by ext s; simp [φ, to₁, A₁]) (hG_L2.integrable_inner (hV₁_L2.comp_fst μ₂)).integrableOn]
    exact hprod_orth A₁ hA₁
  have hvar : ∫ s, ‖K s (U s)‖ ^ 2 ∂P ≤ c * ∫ s, ‖U s‖ ^ 2 ∂P := by
    simpa using hset_var Set.univ MeasurableSet.univ
  have horth : ∫ s, ⟪K s (U s), V s⟫_ℝ ∂P = 0 := by
    simpa using hset_orth Set.univ MeasurableSet.univ
  have hcond : P[fun s ↦ ‖K s (U s)‖ ^ 2 | m₁] ≤ᵐ[P] fun s ↦ c * ‖U s‖ ^ 2 := by
    let g : Ω → ℝ := fun s ↦ c * ‖U s‖ ^ 2
    have hsm_ce : StronglyMeasurable[m₁] (P[fun s ↦ ‖K s (U s)‖ ^ 2 | m₁]) :=
      stronglyMeasurable_condExp
    have hsm_g : StronglyMeasurable[m₁] g :=
      ((measurable_const.mul (measurable_norm.pow_const 2)).comp hU_meas).stronglyMeasurable
    have hint_ce_trim : Integrable (P[fun s ↦ ‖K s (U s)‖ ^ 2 | m₁]) (P.trim hm₁) := by
      rw [← memLp_one_iff_integrable, memLp_iff, eLpNorm_trim hm₁ hsm_ce]
      exact memLp_iff.mp (memLp_one_iff_integrable.mpr integrable_condExp)
    have hint_g_P : Integrable g P := (hU_L2.integrable_norm_pow (by norm_num)).const_mul c
    have hint_g_trim : Integrable g (P.trim hm₁) := by
      rw [← memLp_one_iff_integrable, memLp_iff, eLpNorm_trim hm₁ hsm_g]
      exact memLp_iff.mp (memLp_one_iff_integrable.mpr hint_g_P)
    refine ae_le_of_ae_le_trim (ae_le_of_forall_setIntegral_le hint_ce_trim hint_g_trim
      fun A hA _ ↦ ?_)
    rw [← setIntegral_trim hm₁ hsm_ce hA, ← setIntegral_trim hm₁ hsm_g hA,
      setIntegral_condExp hm₁ (hKU_L2.integrable_norm_pow (by norm_num)) hA]
    exact (hset_var A hA).trans_eq (integral_const_mul c _).symm
  exact ⟨hKU_L2, hvar, horth,
    integral_add_norm_sq_of_inner_eq_zero hV_L2 hKU_L2 horth, hset_var, hset_orth, hcond⟩

/-- Conditional variance, orthogonality, Pythagorean identity, and conditional-expectation bound
for an unbiased compressor `C ∈ 𝕌(ω)` applied to an `m₁`-measurable square-integrable vector `U`
when `m₁` and `m₂` are `P`-independent. -/
theorem unbiasedCompressor_indep_apply {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hind : ProbabilityTheory.Indep m₁ m₂ P)
    {d : ℕ} {ω : ℝ} {U V : Ω → EuclideanSpace ℝ (Fin d)}
    (hU_meas : @Measurable Ω _ m₁ _ U) (hU_L2 : MemLp U 2 P)
    (hV_meas : @Measurable Ω _ m₁ _ V) (hV_L2 : MemLp V 2 P)
    {C : Compressor Ω d}
    (hC_meas : @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ m₂ _) _ (Function.uncurry C))
    (hC : IsUnbiasedCompressor P ω C) :
    MemLp (fun s ↦ C s (U s) - U s) 2 P ∧
      MemLp (fun s ↦ C s (U s)) 2 P ∧
      ∫ s, ‖C s (U s) - U s‖ ^ 2 ∂P ≤ ω * ∫ s, ‖U s‖ ^ 2 ∂P ∧
      ∫ s, ⟪C s (U s) - U s, V s⟫_ℝ ∂P = 0 ∧
      ∫ s, ‖V s + (C s (U s) - U s)‖ ^ 2 ∂P =
        ∫ s, ‖V s‖ ^ 2 ∂P + ∫ s, ‖C s (U s) - U s‖ ^ 2 ∂P ∧
      (∀ A : Set Ω, @MeasurableSet Ω m₁ A →
        ∫ s in A, ‖C s (U s) - U s‖ ^ 2 ∂P ≤ ω * ∫ s in A, ‖U s‖ ^ 2 ∂P) ∧
      (∀ A : Set Ω, @MeasurableSet Ω m₁ A →
        ∫ s in A, ⟪C s (U s) - U s, V s⟫_ℝ ∂P = 0) ∧
      P[fun s ↦ ‖C s (U s) - U s‖ ^ 2 | m₁] ≤ᵐ[P] fun s ↦ ω * ‖U s‖ ^ 2 := by
  let K : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun s x ↦ C s x - x
  have hK_meas : @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ m₂ _) _ (Function.uncurry K) :=
    hC_meas.sub (@measurable_snd Ω _ m₂ _)
  have hK_L2 : ∀ x, MemLp (fun s ↦ K s x) 2 P := fun x ↦ (hC.memLp x).sub (memLp_const x)
  have hK_zero : ∀ x, ∫ s, K s x ∂P = 0 := fun x ↦ by
    rw [integral_sub (hC.integrable x) (integrable_const x), hC.integral_eq x, integral_const,
      probReal_univ, one_smul, sub_self]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    compressor_kernel_indep_apply (K := K) hm₁ hm₂ hind hC.nonneg
      hU_meas hU_L2 hV_meas hV_L2 hK_meas hK_L2 hK_zero hC.integral_norm_sub_sq_le
  have hCU_L2 : MemLp (fun s ↦ C s (U s)) 2 P := by
    have heq : (fun s ↦ C s (U s)) = (fun s ↦ K s (U s) + U s) := by ext s; simp [K]
    rw [heq]; exact h1.add hU_L2
  exact ⟨h1, hCU_L2, h2, h3, h4, h5, h6, h7⟩

/-- Conditional variance, orthogonality, Pythagorean identity, and conditional-expectation bound
for a correlated compressor family `{C_i} ∈ ℙ(θ)` applied to an `m₁`-measurable square-integrable
vector `U` when `m₁` and `m₂` are `P`-independent. -/
theorem correlatedCompressor_indep_apply {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hind : ProbabilityTheory.Indep m₁ m₂ P)
    {n d : ℕ} (hn : 0 < n) {θ : ℝ} {U V : Ω → EuclideanSpace ℝ (Fin d)}
    (hU_meas : @Measurable Ω _ m₁ _ U) (hU_L2 : MemLp U 2 P)
    (hV_meas : @Measurable Ω _ m₁ _ V) (hV_L2 : MemLp V 2 P)
    {C : Fin n → Compressor Ω d}
    (hC_meas : ∀ i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ m₂ _) _ (Function.uncurry (C i)))
    (hC : IsCorrelatedCompressorFamily P θ C) :
    MemLp (fun s ↦ avgVec (fun i ↦ C i s (U s)) - U s) 2 P ∧
      ∫ s, ‖avgVec (fun i ↦ C i s (U s)) - U s‖ ^ 2 ∂P ≤ θ * ∫ s, ‖U s‖ ^ 2 ∂P ∧
      ∫ s, ⟪avgVec (fun i ↦ C i s (U s)) - U s, V s⟫_ℝ ∂P = 0 ∧
      ∫ s, ‖V s + (avgVec (fun i ↦ C i s (U s)) - U s)‖ ^ 2 ∂P =
        ∫ s, ‖V s‖ ^ 2 ∂P + ∫ s, ‖avgVec (fun i ↦ C i s (U s)) - U s‖ ^ 2 ∂P ∧
      (∀ A : Set Ω, @MeasurableSet Ω m₁ A →
        ∫ s in A, ‖avgVec (fun i ↦ C i s (U s)) - U s‖ ^ 2 ∂P ≤ θ * ∫ s in A, ‖U s‖ ^ 2 ∂P) ∧
      (∀ A : Set Ω, @MeasurableSet Ω m₁ A →
        ∫ s in A, ⟪avgVec (fun i ↦ C i s (U s)) - U s, V s⟫_ℝ ∂P = 0) ∧
      P[fun s ↦ ‖avgVec (fun i ↦ C i s (U s)) - U s‖ ^ 2 | m₁] ≤ᵐ[P] fun s ↦ θ * ‖U s‖ ^ 2 := by
  let K : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun s x ↦ avgVec (fun i ↦ C i s x) - x
  have havg_meas : @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ m₂ _) _
      (fun p ↦ avgVec (fun i ↦ C i p.1 p.2)) := by
    simp only [avgVec_apply]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ hC_meas i).const_smul (n : ℝ)⁻¹
  have hK_meas : @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ m₂ _) _ (Function.uncurry K) :=
    havg_meas.sub (@measurable_snd Ω _ m₂ _)
  rcases isCorrelatedCompressorFamily_iff.mp hC with ⟨hθ0, hunb, hvar_x⟩
  have hK_L2 : ∀ x, MemLp (fun s ↦ K s x) 2 P := by
    intro x
    have hCi_m : ∀ i, Measurable (fun s ↦ C i s x) := fun i ↦
      ((hC_meas i).comp (measurable_id.prodMk measurable_const)).mono hm₂ le_rfl
    have hm : Measurable (fun s ↦ K s x) := by
      simp only [K, avgVec_apply]
      exact ((Finset.measurable_sum Finset.univ fun i _ ↦ hCi_m i).const_smul (n : ℝ)⁻¹).sub
        measurable_const
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr (hvar_x x).1
  have hK_zero : ∀ x, ∫ s, K s x ∂P = 0 := by
    intro x
    have hint_i : ∀ i ∈ Finset.univ, Integrable (fun s ↦ C i s x) P := fun i _ ↦ (hunb i x).1
    have havg_int : Integrable (fun s ↦ avgVec (fun i ↦ C i s x)) P := by
      simp only [avgVec_apply]
      exact (integrable_sum_finset Finset.univ hint_i).smul (n : ℝ)⁻¹
    have havg_eq : ∫ s, avgVec (fun i ↦ C i s x) ∂P = x := by
      simp only [avgVec_apply]
      rw [integral_smul, integral_sum_finset Finset.univ hint_i]
      simp_rw [fun i ↦ (hunb i x).2]
      rw [← avgVec_apply]
      exact avgVec_const hn x
    rw [integral_sub havg_int (integrable_const x), havg_eq, integral_const, probReal_univ,
      one_smul, sub_self]
  exact compressor_kernel_indep_apply (K := K) hm₁ hm₂ hind hθ0
    hU_meas hU_L2 hV_meas hV_L2 hK_meas hK_L2 hK_zero fun x ↦ (hvar_x x).2

/-- Conditional variance reduction `(ω_D / n)` and orthogonality for mutually independent
unbiased compressors `{Q_i}` applied to `m₁`-measurable square-integrable vectors `U_i`. -/
theorem indepCompressors_indep_apply {Ω : Type*} {m₁ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d : ℕ} {ω_D : ℝ} {mQ : Fin n → MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hmQ : ∀ i, mQ i ≤ mΩ)
    (hindQ : ProbabilityTheory.iIndep (fun k : Option (Fin n) ↦ Option.elim k m₁ mQ) P)
    {U : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hU_meas : ∀ i, @Measurable Ω _ m₁ _ (U i)) (hU_L2 : ∀ i, MemLp (U i) 2 P)
    {V : Ω → EuclideanSpace ℝ (Fin d)}
    (hV_meas : @Measurable Ω _ m₁ _ V) (hV_L2 : MemLp V 2 P)
    {Q : Fin n → Compressor Ω d}
    (hQ_meas : ∀ i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ (mQ i) _) _ (Function.uncurry (Q i)))
    (hQ : ∀ i, IsUnbiasedCompressor P ω_D (Q i)) :
    MemLp (fun s ↦ avgVec (fun i ↦ Q i s (U i s) - U i s)) 2 P ∧
      ∫ s, ‖avgVec (fun i ↦ Q i s (U i s) - U i s)‖ ^ 2 ∂P ≤
        (ω_D / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖U i s‖ ^ 2 ∂P) ∧
      ∫ s, ⟪avgVec (fun i ↦ Q i s (U i s) - U i s), V s⟫_ℝ ∂P = 0 ∧
      ∫ s, ‖V s + avgVec (fun i ↦ Q i s (U i s) - U i s)‖ ^ 2 ∂P =
        ∫ s, ‖V s‖ ^ 2 ∂P + ∫ s, ‖avgVec (fun i ↦ Q i s (U i s) - U i s)‖ ^ 2 ∂P ∧
      (∀ A : Set Ω, @MeasurableSet Ω m₁ A →
        ∫ s in A, ‖avgVec (fun i ↦ Q i s (U i s) - U i s)‖ ^ 2 ∂P ≤
          (ω_D / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s in A, ‖U i s‖ ^ 2 ∂P)) ∧
      (∀ A : Set Ω, @MeasurableSet Ω m₁ A →
        ∫ s in A, ⟪avgVec (fun i ↦ Q i s (U i s) - U i s), V s⟫_ℝ ∂P = 0) := by
  let Δ : Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun i s ↦ Q i s (U i s) - U i s
  have hind_i : ∀ i : Fin n, ProbabilityTheory.Indep m₁ (mQ i) P :=
    fun i ↦ hindQ.indep (Option.some_ne_none i).symm
  have hsingle : ∀ i : Fin n,
      MemLp (Δ i) 2 P ∧
      (∀ A : Set Ω, @MeasurableSet Ω m₁ A →
        ∫ s in A, ‖Δ i s‖ ^ 2 ∂P ≤ ω_D * ∫ s in A, ‖U i s‖ ^ 2 ∂P) ∧
      (∀ A : Set Ω, @MeasurableSet Ω m₁ A →
        ∫ s in A, ⟪Δ i s, V s⟫_ℝ ∂P = 0) := by
    intro i
    obtain ⟨h1, _, _, _, _, h6, h7, _⟩ := unbiasedCompressor_indep_apply hm₁ (hmQ i) (hind_i i)
      (hU_meas i) (hU_L2 i) hV_meas hV_L2 (hQ_meas i) (hQ i)
    exact ⟨h1, h6, h7⟩
  have havg_L2 : MemLp (fun s ↦ avgVec (fun i ↦ Δ i s)) 2 P := by
    simp only [avgVec_apply]
    exact (memLp_finsetSum Finset.univ fun i _ ↦ (hsingle i).1).const_smul (n : ℝ)⁻¹
  have hcross_zero : ∀ {i j : Fin n}, i ≠ j → ∀ A : Set Ω, @MeasurableSet Ω m₁ A →
      ∫ s in A, ⟪Δ i s, Δ j s⟫_ℝ ∂P = 0 := by
    intro i j hij A hA
    have hind_ij : ProbabilityTheory.Indep (m₁ ⊔ mQ j) (mQ i) P := by
      have hle_all : ∀ k : Option (Fin n), Option.elim k m₁ mQ ≤ mΩ
        | none => hm₁
        | some k => hmQ k
      have hdisj :
          Disjoint ({none, some j} : Set (Option (Fin n))) ({some i} : Set (Option (Fin n))) := by
        rw [Set.disjoint_singleton_right]
        rintro (h | h)
        · cases h
        · exact hij (Option.some.inj h)
      have hsup := indep_iSup_of_disjoint hle_all hindQ hdisj
      have hleft :
          m₁ ⊔ mQ j ≤ ⨆ k ∈ ({none, some j} : Set (Option (Fin n))), Option.elim k m₁ mQ :=
        sup_le (le_iSup₂ (f := fun k _ ↦ Option.elim k m₁ mQ) none (by simp))
          (le_iSup₂ (f := fun k _ ↦ Option.elim k m₁ mQ) (some j) (by simp))
      have hright : mQ i ≤ ⨆ k ∈ ({some i} : Set (Option (Fin n))), Option.elim k m₁ mQ :=
        le_iSup₂ (f := fun k _ ↦ Option.elim k m₁ mQ) (some i) (by simp)
      exact indep_of_indep_of_le hsup hleft hright
    have hΔj_meas : @Measurable Ω _ (m₁ ⊔ mQ j) _ (Δ j) := by
      have hQj_sub : @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
          (@Prod.instMeasurableSpace Ω _ (m₁ ⊔ mQ j) _) _ (Function.uncurry (Q j)) :=
        (hQ_meas j).mono (prod_measurableSpace_mono le_sup_right le_rfl) le_rfl
      have hUj_sub : @Measurable Ω _ (m₁ ⊔ mQ j) _ (U j) := (hU_meas j).mono le_sup_left le_rfl
      exact (hQj_sub.comp (measurable_id.prodMk hUj_sub)).sub hUj_sub
    let Ki : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun s x ↦ Q i s x - x
    have hKi_meas : @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
        (@Prod.instMeasurableSpace Ω _ (mQ i) _) _ (Function.uncurry Ki) :=
      (hQ_meas i).sub (@measurable_snd Ω _ (mQ i) _)
    have hKi_L2 : ∀ x, MemLp (fun s ↦ Ki s x) 2 P :=
      fun x ↦ ((hQ i).memLp x).sub (memLp_const x)
    have hKi_zero : ∀ x, ∫ s, Ki s x ∂P = 0 := fun x ↦ by
      rw [integral_sub ((hQ i).integrable x) (integrable_const x), (hQ i).integral_eq x,
        integral_const, probReal_univ, one_smul, sub_self]
    exact (compressor_kernel_indep_apply (K := Ki) (sup_le hm₁ (hmQ j)) (hmQ i) hind_ij
      (hQ i).nonneg ((hU_meas i).mono le_sup_left le_rfl) (hU_L2 i) hΔj_meas (hsingle j).1
      hKi_meas hKi_L2 hKi_zero ((hQ i).integral_norm_sub_sq_le)).2.2.2.2.2.1 A
      ((le_sup_left : m₁ ≤ m₁ ⊔ mQ j) _ hA)
  have hset_var : ∀ A : Set Ω, @MeasurableSet Ω m₁ A →
      ∫ s in A, ‖avgVec (fun i ↦ Δ i s)‖ ^ 2 ∂P ≤
        (ω_D / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s in A, ‖U i s‖ ^ 2 ∂P) := by
    intro A hA
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [avgVec_apply]
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hexp : ∀ s, ‖avgVec (fun i ↦ Δ i s)‖ ^ 2 =
          ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, ‖Δ i s‖ ^ 2 +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ⟪Δ i s, Δ j s⟫_ℝ) := by
        intro s
        rw [avgVec_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn'.le), mul_pow,
          ← real_inner_self_eq_norm_sq, sum_inner]
        have hinner_i : ∀ i : Fin n, ⟪Δ i s, ∑ j : Fin n, Δ j s⟫_ℝ =
            ‖Δ i s‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, ⟪Δ i s, Δ j s⟫_ℝ := fun i ↦ by
          rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            real_inner_self_eq_norm_sq]
        simp_rw [hinner_i, Finset.sum_add_distrib]
      have hint_diag : ∀ i ∈ Finset.univ, IntegrableOn (fun s ↦ ‖Δ i s‖ ^ 2) A P :=
        fun i _ ↦ ((hsingle i).1.integrable_norm_pow (by norm_num)).integrableOn
      have hint_off : ∀ i ∈ Finset.univ,
          IntegrableOn (fun s ↦ ∑ j ∈ Finset.univ.erase i, ⟪Δ i s, Δ j s⟫_ℝ) A P :=
        fun i _ ↦ integrable_sum_finset (Finset.univ.erase i) fun j _ ↦
          ((hsingle i).1.integrable_inner (𝕜 := ℝ) (hsingle j).1).integrableOn
      simp_rw [hexp]
      rw [integral_const_mul, integral_add (integrable_sum_finset Finset.univ hint_diag)
        (integrable_sum_finset Finset.univ hint_off),
        integral_sum_finset Finset.univ hint_diag,
        integral_sum_finset Finset.univ hint_off]
      have hoff_zero : ∑ i : Fin n, ∫ s in A,
          (∑ j ∈ Finset.univ.erase i, ⟪Δ i s, Δ j s⟫_ℝ) ∂P = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [integral_sum_finset (Finset.univ.erase i) fun j _ ↦
          ((hsingle i).1.integrable_inner (𝕜 := ℝ) (hsingle j).1).integrableOn]
        exact Finset.sum_eq_zero fun j hj ↦ hcross_zero (Finset.ne_of_mem_erase hj).symm A hA
      rw [hoff_zero, add_zero]
      have hdiag_le : ∑ i : Fin n, ∫ s in A, ‖Δ i s‖ ^ 2 ∂P ≤
          ω_D * ∑ i : Fin n, ∫ s in A, ‖U i s‖ ^ 2 ∂P := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ (hsingle i).2.1 A hA
      calc
        ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, ∫ s in A, ‖Δ i s‖ ^ 2 ∂P
          ≤ ((n : ℝ)⁻¹) ^ 2 * (ω_D * ∑ i : Fin n, ∫ s in A, ‖U i s‖ ^ 2 ∂P) :=
            mul_le_mul_of_nonneg_left hdiag_le (sq_nonneg _)
        _ = (ω_D / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s in A, ‖U i s‖ ^ 2 ∂P) := by
            field_simp [hn'.ne']
  have hset_orth : ∀ A : Set Ω, @MeasurableSet Ω m₁ A →
      ∫ s in A, ⟪avgVec (fun i ↦ Δ i s), V s⟫_ℝ ∂P = 0 := by
    intro A hA
    have hinner_eq : ∀ s, ⟪avgVec (fun i ↦ Δ i s), V s⟫_ℝ =
        (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪Δ i s, V s⟫_ℝ := fun s ↦ by
      rw [avgVec_apply, real_inner_smul_left, sum_inner]
    simp_rw [hinner_eq]
    rw [integral_const_mul, integral_sum_finset Finset.univ fun i _ ↦
      ((hsingle i).1.integrable_inner (𝕜 := ℝ) hV_L2).integrableOn]
    simp_rw [fun i ↦ (hsingle i).2.2 A hA]
    simp
  have hvar : ∫ s, ‖avgVec (fun i ↦ Δ i s)‖ ^ 2 ∂P ≤
      (ω_D / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ∫ s, ‖U i s‖ ^ 2 ∂P) := by
    simpa using hset_var Set.univ MeasurableSet.univ
  have horth : ∫ s, ⟪avgVec (fun i ↦ Δ i s), V s⟫_ℝ ∂P = 0 := by
    simpa using hset_orth Set.univ MeasurableSet.univ
  exact ⟨havg_L2, hvar, horth,
    integral_add_norm_sq_of_inner_eq_zero hV_L2 havg_L2 horth, hset_var, hset_orth⟩

/-! ### 4. Bernoulli coins and one-step primal `w`-contraction lemmas -/

/-- A `Bool`-valued random variable `c` measurable with respect to `mC ≤ mΩ` is a `Bernoulli(p)`
coin if `0 < p ≤ 1` and `P.real {s | c s = true} = p`. -/
def IsBernoulliCoin {Ω : Type*} (mC : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (p : ℝ) (c : Ω → Bool) : Prop :=
  mC ≤ mΩ ∧ @Measurable Ω Bool mC _ c ∧ 0 < p ∧ p ≤ 1 ∧
    P.real {s | c s = true} = p

theorem isBernoulliCoin_def {Ω : Type*} (mC : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (p : ℝ) (c : Ω → Bool) :
    IsBernoulliCoin mC P p c =
      (mC ≤ mΩ ∧ @Measurable Ω Bool mC _ c ∧ 0 < p ∧ p ≤ 1 ∧
        P.real {s | c s = true} = p) := by
  unfold IsBernoulliCoin; rfl

@[simp]
theorem isBernoulliCoin_iff {Ω : Type*} {mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {p : ℝ} {c : Ω → Bool} :
    IsBernoulliCoin mC P p c ↔
      mC ≤ mΩ ∧ @Measurable Ω Bool mC _ c ∧ 0 < p ∧ p ≤ 1 ∧
        P.real {s | c s = true} = p := by
  unfold IsBernoulliCoin; rfl

theorem IsBernoulliCoin.le {Ω : Type*} {mC : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {p : ℝ} {c : Ω → Bool} (hc : IsBernoulliCoin mC P p c) :
    mC ≤ mΩ :=
  (isBernoulliCoin_iff.mp hc).1

theorem IsBernoulliCoin.measurable {Ω : Type*} {mC : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℝ} {c : Ω → Bool} (hc : IsBernoulliCoin mC P p c) :
    @Measurable Ω Bool mC _ c :=
  (isBernoulliCoin_iff.mp hc).2.1

theorem IsBernoulliCoin.pos {Ω : Type*} {mC : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℝ} {c : Ω → Bool} (hc : IsBernoulliCoin mC P p c) :
    0 < p :=
  (isBernoulliCoin_iff.mp hc).2.2.1

theorem IsBernoulliCoin.le_one {Ω : Type*} {mC : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℝ} {c : Ω → Bool} (hc : IsBernoulliCoin mC P p c) :
    p ≤ 1 :=
  (isBernoulliCoin_iff.mp hc).2.2.2.1

theorem IsBernoulliCoin.prob_true {Ω : Type*} {mC : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℝ} {c : Ω → Bool} (hc : IsBernoulliCoin mC P p c) :
    P.real {s | c s = true} = p :=
  (isBernoulliCoin_iff.mp hc).2.2.2.2

theorem IsBernoulliCoin.prob_false {Ω : Type*} {mC : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {c : Ω → Bool}
    (hc : IsBernoulliCoin mC P p c) :
    P.real {s | c s = false} = 1 - p := by
  have hcompl : {s | c s = false} = {s | c s = true}ᶜ := by
    ext s; cases c s <;> simp
  have hm : MeasurableSet {s | c s = true} :=
    hc.le _ (hc.measurable (measurableSet_singleton true))
  rw [hcompl, measureReal_compl hm, probReal_univ, hc.prob_true]

theorem IsBernoulliCoin.memLp_ite_indep {Ω : Type*} {mC : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℝ} {c : Ω → Bool} (hc : IsBernoulliCoin mC P p c)
    {d : ℕ} {f₁ f₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hf₁ : MemLp f₁ 2 P) (hf₀ : MemLp f₀ 2 P) :
    MemLp (fun s ↦ if c s then f₁ s else f₀ s) 2 P := by
  have hm_true : MeasurableSet {s | c s = true} :=
    hc.le _ (hc.measurable (measurableSet_singleton true))
  have hm_false : MeasurableSet {s | c s = false} :=
    hc.le _ (hc.measurable (measurableSet_singleton false))
  have heq : (fun s ↦ if c s then f₁ s else f₀ s) =
      {s | c s = true}.indicator f₁ + {s | c s = false}.indicator f₀ := by
    ext s; cases hcs : c s <;> simp [hcs]
  rw [heq]
  exact (hf₁.indicator hm_true.nullMeasurableSet).add (hf₀.indicator hm_false.nullMeasurableSet)

theorem IsBernoulliCoin.setIntegral_ite_indep {Ω : Type*} {m₁ mC : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm₁ : m₁ ≤ mΩ) (hind : ProbabilityTheory.Indep m₁ mC P)
    {p : ℝ} {c : Ω → Bool} (hc : IsBernoulliCoin mC P p c)
    {f₁ f₀ : Ω → ℝ}
    (hf₁_meas : @Measurable Ω ℝ m₁ _ f₁) (hf₀_meas : @Measurable Ω ℝ m₁ _ f₀)
    (hf₁_int : Integrable f₁ P) (hf₀_int : Integrable f₀ P)
    {A : Set Ω} (hA : @MeasurableSet Ω m₁ A) :
    ∫ s in A, (if c s then f₁ s else f₀ s) ∂P =
      p * ∫ s in A, f₁ s ∂P + (1 - p) * ∫ s in A, f₀ s ∂P := by
  let S₁ := {s | c s = true}
  let S₀ := {s | c s = false}
  have hmS₁_C : @MeasurableSet Ω mC S₁ := hc.measurable (measurableSet_singleton true)
  have hmS₀_C : @MeasurableSet Ω mC S₀ := hc.measurable (measurableSet_singleton false)
  have hmS₁ : MeasurableSet S₁ := hc.le _ hmS₁_C
  have hmS₀ : MeasurableSet S₀ := hc.le _ hmS₀_C
  have hind₁ : IndepFun (A.indicator f₁) (S₁.indicator (1 : Ω → ℝ)) P :=
    indep_of_indep_of_le hind (hf₁_meas.indicator hA).comap_le
      (measurable_const.indicator hmS₁_C).comap_le
  have hind₀ : IndepFun (A.indicator f₀) (S₀.indicator (1 : Ω → ℝ)) P :=
    indep_of_indep_of_le hind (hf₀_meas.indicator hA).comap_le
      (measurable_const.indicator hmS₀_C).comap_le
  have hdecomp : (fun s ↦ A.indicator (fun s ↦ if c s then f₁ s else f₀ s) s) =
      (fun s ↦ A.indicator f₁ s * S₁.indicator (1 : Ω → ℝ) s +
        A.indicator f₀ s * S₀.indicator (1 : Ω → ℝ) s) := by
    ext s
    by_cases hsA : s ∈ A <;> cases hcs : c s <;> simp [S₁, S₀, hsA, hcs]
  rw [← integral_indicator (hm₁ _ hA), hdecomp]
  rw [integral_add
      (f := fun s ↦ A.indicator f₁ s * S₁.indicator (1 : Ω → ℝ) s)
      (g := fun s ↦ A.indicator f₀ s * S₀.indicator (1 : Ω → ℝ) s)
      (hind₁.integrable_mul (hf₁_int.indicator (hm₁ _ hA)) ((integrable_const 1).indicator hmS₁))
      (hind₀.integrable_mul (hf₀_int.indicator (hm₁ _ hA)) ((integrable_const 1).indicator hmS₀)),
    hind₁.integral_fun_mul_eq_mul_integral
      (hf₁_int.indicator (hm₁ _ hA)).aestronglyMeasurable
      ((integrable_const 1).indicator hmS₁).aestronglyMeasurable,
    hind₀.integral_fun_mul_eq_mul_integral
      (hf₀_int.indicator (hm₁ _ hA)).aestronglyMeasurable
      ((integrable_const 1).indicator hmS₀).aestronglyMeasurable,
    integral_indicator (hm₁ _ hA), integral_indicator (hm₁ _ hA),
    integral_indicator_one hmS₁, integral_indicator_one hmS₀,
    hc.prob_true, hc.prob_false, mul_comm _ p, mul_comm _ (1 - p)]

theorem IsBernoulliCoin.integral_ite_indep {Ω : Type*} {m₁ mC : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm₁ : m₁ ≤ mΩ) (hind : ProbabilityTheory.Indep m₁ mC P)
    {p : ℝ} {c : Ω → Bool} (hc : IsBernoulliCoin mC P p c)
    {f₁ f₀ : Ω → ℝ}
    (hf₁_meas : @Measurable Ω ℝ m₁ _ f₁) (hf₀_meas : @Measurable Ω ℝ m₁ _ f₀)
    (hf₁_int : Integrable f₁ P) (hf₀_int : Integrable f₀ P) :
    ∫ s, (if c s then f₁ s else f₀ s) ∂P =
      p * ∫ s, f₁ s ∂P + (1 - p) * ∫ s, f₀ s ∂P := by
  simpa using
    hc.setIntegral_ite_indep hm₁ hind hf₁_meas hf₀_meas hf₁_int hf₀_int MeasurableSet.univ

private lemma indep_sup_coin_of_iIndep3 {Ω : Type*} {mF mCoin mComp : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    (hmF : mF ≤ mΩ) (hmCoin : mCoin ≤ mΩ) (hmComp : mComp ≤ mΩ)
    (hind : ProbabilityTheory.iIndep (![mF, mCoin, mComp]) P) :
    ProbabilityTheory.Indep (mF ⊔ mComp) mCoin P := by
  have hle_all : ∀ k : Fin 3, (![mF, mCoin, mComp] : Fin 3 → MeasurableSpace Ω) k ≤ mΩ :=
    fun k ↦ by fin_cases k <;> assumption
  have hdisj : Disjoint ({0, 2} : Set (Fin 3)) ({1} : Set (Fin 3)) := by
    rw [Set.disjoint_singleton_right]
    rintro (h | h) <;> revert h <;> decide
  have hsup := indep_iSup_of_disjoint hle_all hind hdisj
  have hleft : mF ⊔ mComp ≤ ⨆ k ∈ ({0, 2} : Set (Fin 3)), ![mF, mCoin, mComp] k :=
    sup_le (le_iSup₂ (f := fun k _ ↦ ![mF, mCoin, mComp] k) 0 (by simp))
      (le_iSup₂ (f := fun k _ ↦ ![mF, mCoin, mComp] k) 2 (by simp))
  have hright : mCoin ≤ ⨆ k ∈ ({1} : Set (Fin 3)), ![mF, mCoin, mComp] k :=
    le_iSup₂ (f := fun k _ ↦ ![mF, mCoin, mComp] k) 1 (by simp)
  exact indep_of_indep_of_le hsup hleft hright

/-- Single-worker primal `w`-step expectation bound for an unbiased compressor `C ∈ 𝕌(ω_P)`. -/
theorem primal_w_step_unbiased {Ω : Type*} {mF mCoin mComp : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (hmF : mF ≤ mΩ) (hmComp : mComp ≤ mΩ)
    (hind : ProbabilityTheory.iIndep (![mF, mCoin, mComp]) P)
    {p ω_P : ℝ} {c : Ω → Bool} (hcoin : IsBernoulliCoin mCoin P p c)
    {C : Compressor Ω d}
    (hC_meas : @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ mComp _) _ (Function.uncurry C))
    (hC : IsUnbiasedCompressor P ω_P C)
    {x xNext w : Ω → EuclideanSpace ℝ (Fin d)}
    (hx_m : @Measurable Ω _ mF _ x) (hxNext_m : @Measurable Ω _ mF _ xNext)
    (hw_m : @Measurable Ω _ mF _ w)
    (hx_L2 : MemLp x 2 P) (hxNext_L2 : MemLp xNext 2 P) (hw_L2 : MemLp w 2 P) :
    ∫ s, ‖(if c s then xNext s else w s + C s (xNext s - x s)) - xNext s‖ ^ 2 ∂P ≤
      (1 - p) * ∫ s, ‖w s - x s‖ ^ 2 ∂P + (1 - p) * ω_P * ∫ s, ‖xNext s - x s‖ ^ 2 ∂P := by
  have hind_02 : ProbabilityTheory.Indep mF mComp P :=
    hind.indep (by decide : (0 : Fin 3) ≠ 2)
  have hind_coin : ProbabilityTheory.Indep (mF ⊔ mComp) mCoin P :=
    indep_sup_coin_of_iIndep3 hmF hcoin.le hmComp hind
  obtain ⟨hΔ_L2, _, hvar, _, hpyth, _, _, _⟩ :=
    unbiasedCompressor_indep_apply (U := fun s ↦ xNext s - x s) (V := fun s ↦ w s - x s)
      hmF hmComp hind_02
      (hxNext_m.sub hx_m) (hxNext_L2.sub hx_L2)
      (hw_m.sub hx_m) (hw_L2.sub hx_L2) hC_meas hC
  let f₀ : Ω → ℝ := fun s ↦ ‖(w s - x s) + (C s (xNext s - x s) - (xNext s - x s))‖ ^ 2
  have heq : (fun s ↦ ‖(if c s then xNext s else w s + C s (xNext s - x s)) - xNext s‖ ^ 2) =
      fun s ↦ if c s then (0 : ℝ) else f₀ s := by
    ext s; cases c s <;> simp [f₀]
    congr 1; abel
  have hf₀_m : @Measurable Ω ℝ (mF ⊔ mComp) _ f₀ := by
    have h1 : @Measurable Ω _ (mF ⊔ mComp) _ (fun s ↦ w s - x s) :=
      (hw_m.sub hx_m).mono le_sup_left le_rfl
    have hdiff : @Measurable Ω _ (mF ⊔ mComp) _ (fun s ↦ xNext s - x s) :=
      (hxNext_m.sub hx_m).mono le_sup_left le_rfl
    have hCm : @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
        (@Prod.instMeasurableSpace Ω _ (mF ⊔ mComp) _) _ (Function.uncurry C) :=
      hC_meas.mono (prod_measurableSpace_mono le_sup_right le_rfl) le_rfl
    let _ : MeasurableSpace Ω := mF ⊔ mComp
    exact ((h1.add ((hCm.comp (measurable_id.prodMk hdiff)).sub hdiff)).norm).pow_const 2
  have hf₀_int : Integrable f₀ P := ((hw_L2.sub hx_L2).add hΔ_L2).integrable_norm_pow (by norm_num)
  rw [heq, hcoin.integral_ite_indep (sup_le hmF hmComp) hind_coin
    (@measurable_const ℝ Ω _ (mF ⊔ mComp) 0) hf₀_m (integrable_const 0) hf₀_int]
  simp only [integral_zero, mul_zero, zero_add]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hcoin.le_one
  calc
    (1 - p) * ∫ s, f₀ s ∂P
      = (1 - p) * (∫ s, ‖w s - x s‖ ^ 2 ∂P +
          ∫ s, ‖C s (xNext s - x s) - (xNext s - x s)‖ ^ 2 ∂P) := by rw [hpyth]
    _ ≤ (1 - p) * (∫ s, ‖w s - x s‖ ^ 2 ∂P + ω_P * ∫ s, ‖xNext s - x s‖ ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hvar) h1p
    _ = (1 - p) * ∫ s, ‖w s - x s‖ ^ 2 ∂P + (1 - p) * ω_P * ∫ s, ‖xNext s - x s‖ ^ 2 ∂P := by
        ring

/-- Worker-averaged primal `w`-step expectation identity and `ℙ(θ)` bound. -/
theorem primal_w_step_correlated_decomp {Ω : Type*} {mF mCoin mComp : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    (hmF : mF ≤ mΩ) (hmComp : mComp ≤ mΩ)
    (hind : ProbabilityTheory.iIndep (![mF, mCoin, mComp]) P)
    {p θ : ℝ} {c : Ω → Bool} (hcoin : IsBernoulliCoin mCoin P p c)
    {C : Fin n → Compressor Ω d}
    (hC_meas : ∀ i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ mComp _) _ (Function.uncurry (C i)))
    (hC : IsCorrelatedCompressorFamily P θ C)
    {x xNext : Ω → EuclideanSpace ℝ (Fin d)} {w : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_m : @Measurable Ω _ mF _ x) (hxNext_m : @Measurable Ω _ mF _ xNext)
    (hw_m : ∀ i, @Measurable Ω _ mF _ (w i))
    (hx_L2 : MemLp x 2 P) (hxNext_L2 : MemLp xNext 2 P) (hw_L2 : ∀ i, MemLp (w i) 2 P) :
    ∫ s, ‖avgVec (fun i ↦ if c s then xNext s else w i s + C i s (xNext s - x s)) -
        xNext s‖ ^ 2 ∂P =
      (1 - p) * ∫ s, ‖avgVec (fun i ↦ w i s) - x s‖ ^ 2 ∂P +
        (1 - p) * ∫ s, ‖avgVec (fun i ↦ C i s (xNext s - x s)) - (xNext s - x s)‖ ^ 2 ∂P := by
  have hind_02 : ProbabilityTheory.Indep mF mComp P :=
    hind.indep (by decide : (0 : Fin 3) ≠ 2)
  have hind_coin : ProbabilityTheory.Indep (mF ⊔ mComp) mCoin P :=
    indep_sup_coin_of_iIndep3 hmF hcoin.le hmComp hind
  have hwBar_m : @Measurable Ω _ mF _ (fun s ↦ avgVec (fun i ↦ w i s)) := by
    simp only [avgVec_apply]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦ hw_m i).const_smul (n : ℝ)⁻¹
  have hwBar_L2 : MemLp (fun s ↦ avgVec (fun i ↦ w i s)) 2 P := by
    simp only [avgVec_apply]
    exact (memLp_finsetSum Finset.univ fun i _ ↦ hw_L2 i).const_smul (n : ℝ)⁻¹
  obtain ⟨hΔ_L2, _, _, hpyth, _, _, _⟩ :=
    correlatedCompressor_indep_apply
      (U := fun s ↦ xNext s - x s) (V := fun s ↦ avgVec (fun i ↦ w i s) - x s)
      hmF hmComp hind_02 hn
      (hxNext_m.sub hx_m) (hxNext_L2.sub hx_L2)
      (hwBar_m.sub hx_m) (hwBar_L2.sub hx_L2) hC_meas hC
  let f₀ : Ω → ℝ := fun s ↦ ‖(avgVec (fun i ↦ w i s) - x s) +
      (avgVec (fun i ↦ C i s (xNext s - x s)) - (xNext s - x s))‖ ^ 2
  have heq : (fun s ↦ ‖avgVec (fun i ↦ if c s then xNext s else w i s + C i s (xNext s - x s)) -
      xNext s‖ ^ 2) = fun s ↦ if c s then (0 : ℝ) else f₀ s := by
    ext s; cases c s
    · simp only [Bool.false_eq_true, ↓reduceIte, avgVec_add]
      congr 1; abel_nf
    · simp only [↓reduceIte, avgVec_const hn, sub_self, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hf₀_m : @Measurable Ω ℝ (mF ⊔ mComp) _ f₀ := by
    have h1 : @Measurable Ω _ (mF ⊔ mComp) _ (fun s ↦ avgVec (fun i ↦ w i s) - x s) :=
      (hwBar_m.sub hx_m).mono le_sup_left le_rfl
    have hdiff : @Measurable Ω _ (mF ⊔ mComp) _ (fun s ↦ xNext s - x s) :=
      (hxNext_m.sub hx_m).mono le_sup_left le_rfl
    have hCavg : @Measurable Ω _ (mF ⊔ mComp) _
        (fun s ↦ avgVec (fun i ↦ C i s (xNext s - x s))) := by
      simp only [avgVec_apply]
      refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_smul (n : ℝ)⁻¹
      have hCi : @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
          (@Prod.instMeasurableSpace Ω _ (mF ⊔ mComp) _) _ (Function.uncurry (C i)) :=
        (hC_meas i).mono (prod_measurableSpace_mono le_sup_right le_rfl) le_rfl
      let _ : MeasurableSpace Ω := mF ⊔ mComp
      exact hCi.comp (measurable_id.prodMk hdiff)
    let _ : MeasurableSpace Ω := mF ⊔ mComp
    exact ((h1.add (hCavg.sub hdiff)).norm).pow_const 2
  have hf₀_int : Integrable f₀ P :=
    ((hwBar_L2.sub hx_L2).add hΔ_L2).integrable_norm_pow (by norm_num)
  rw [heq, hcoin.integral_ite_indep (sup_le hmF hmComp) hind_coin
    (@measurable_const ℝ Ω _ (mF ⊔ mComp) 0) hf₀_m (integrable_const 0) hf₀_int]
  simp only [integral_zero, mul_zero, zero_add]
  rw [hpyth, mul_add]

/-- Worker-averaged primal `w`-step expectation bound for `{C_i} ∈ ℙ(θ)`. -/
theorem primal_w_step_correlated {Ω : Type*} {mF mCoin mComp : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    (hmF : mF ≤ mΩ) (hmComp : mComp ≤ mΩ)
    (hind : ProbabilityTheory.iIndep (![mF, mCoin, mComp]) P)
    {p θ : ℝ} {c : Ω → Bool} (hcoin : IsBernoulliCoin mCoin P p c)
    {C : Fin n → Compressor Ω d}
    (hC_meas : ∀ i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ mComp _) _ (Function.uncurry (C i)))
    (hC : IsCorrelatedCompressorFamily P θ C)
    {x xNext : Ω → EuclideanSpace ℝ (Fin d)} {w : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_m : @Measurable Ω _ mF _ x) (hxNext_m : @Measurable Ω _ mF _ xNext)
    (hw_m : ∀ i, @Measurable Ω _ mF _ (w i))
    (hx_L2 : MemLp x 2 P) (hxNext_L2 : MemLp xNext 2 P) (hw_L2 : ∀ i, MemLp (w i) 2 P) :
    ∫ s, ‖avgVec (fun i ↦ if c s then xNext s else w i s + C i s (xNext s - x s)) -
        xNext s‖ ^ 2 ∂P ≤
      (1 - p) * ∫ s, ‖avgVec (fun i ↦ w i s) - x s‖ ^ 2 ∂P +
        (1 - p) * θ * ∫ s, ‖xNext s - x s‖ ^ 2 ∂P := by
  rw [primal_w_step_correlated_decomp hn hmF hmComp hind hcoin hC_meas hC
    hx_m hxNext_m hw_m hx_L2 hxNext_L2 hw_L2]
  have hind_02 : ProbabilityTheory.Indep mF mComp P :=
    hind.indep (by decide : (0 : Fin 3) ≠ 2)
  have hvar := (correlatedCompressor_indep_apply
    (U := fun s ↦ xNext s - x s) (V := x) hmF hmComp hind_02 hn
    (hxNext_m.sub hx_m) (hxNext_L2.sub hx_L2) hx_m hx_L2 hC_meas hC).2.1
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hcoin.le_one
  have hle := mul_le_mul_of_nonneg_left hvar h1p
  linarith

/-- Exact equality `𝔼[‖w^{t+1} - x^{t+1}‖^2] = (1 - p) 𝔼[‖w^t - x^t‖^2]` when `{C_i} ∈ ℙ(0)`. -/
theorem primal_w_step_correlated_eq_of_zero {Ω : Type*} {mF mCoin mComp : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n)
    (hmF : mF ≤ mΩ) (hmComp : mComp ≤ mΩ)
    (hind : ProbabilityTheory.iIndep (![mF, mCoin, mComp]) P)
    {p : ℝ} {c : Ω → Bool} (hcoin : IsBernoulliCoin mCoin P p c)
    {C : Fin n → Compressor Ω d}
    (hC_meas : ∀ i, @Measurable (Ω × EuclideanSpace ℝ (Fin d)) _
      (@Prod.instMeasurableSpace Ω _ mComp _) _ (Function.uncurry (C i)))
    (hC : IsCorrelatedCompressorFamily P 0 C)
    {x xNext : Ω → EuclideanSpace ℝ (Fin d)} {w : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hx_m : @Measurable Ω _ mF _ x) (hxNext_m : @Measurable Ω _ mF _ xNext)
    (hw_m : ∀ i, @Measurable Ω _ mF _ (w i))
    (hx_L2 : MemLp x 2 P) (hxNext_L2 : MemLp xNext 2 P) (hw_L2 : ∀ i, MemLp (w i) 2 P) :
    ∫ s, ‖avgVec (fun i ↦ if c s then xNext s else w i s + C i s (xNext s - x s)) -
        xNext s‖ ^ 2 ∂P =
      (1 - p) * ∫ s, ‖avgVec (fun i ↦ w i s) - x s‖ ^ 2 ∂P := by
  have hle := primal_w_step_correlated hn hmF hmComp hind hcoin hC_meas hC
    hx_m hxNext_m hw_m hx_L2 hxNext_L2 hw_L2
  have hge : (1 - p) * ∫ s, ‖avgVec (fun i ↦ w i s) - x s‖ ^ 2 ∂P ≤
      ∫ s, ‖avgVec (fun i ↦ if c s then xNext s else w i s + C i s (xNext s - x s)) -
        xNext s‖ ^ 2 ∂P := by
    rw [primal_w_step_correlated_decomp hn hmF hmComp hind hcoin hC_meas hC
      hx_m hxNext_m hw_m hx_L2 hxNext_L2 hw_L2]
    have hnn : 0 ≤ (1 - p) *
        ∫ s, ‖avgVec (fun i ↦ C i s (xNext s - x s)) - (xNext s - x s)‖ ^ 2 ∂P :=
      mul_nonneg (sub_nonneg.mpr hcoin.le_one) (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  linarith

end Papers.arxiv_2402_06412
