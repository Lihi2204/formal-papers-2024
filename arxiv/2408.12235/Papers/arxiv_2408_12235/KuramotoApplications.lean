module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, S. Nirmala Jenifer,
   Paulsamy Muruganandam, Dibakar Ghosh, Timoteo Carletti, "Synchronization in adaptive
   higher-order networks", arXiv:2408.12235 (v1), https://arxiv.org/abs/2408.12235v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12235.Defs
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Generalized Adaptive Kuramoto Models and Cluster Coherence

Formalization of Sections 2.2, 3.1, and Appendix A.2 of `arXiv:2408.12235v1`: cluster order
parameter $R_c$, Kuramoto Models I, II, and III (adaptive pairwise weights with static three-body
coupling on all-to-all and nonlocal ring topologies), the full adaptive higher-order Kuramoto
model with phase lag, characteristic polynomials, Routh–Hurwitz Hurwitz-stability criteria, and
explicit counterexamples for source discrepancies.

## Main declarations

- `pairwiseCoherence`, `clusterOrderParam`: time-averaged pairwise phase coherence $R_{ij}$ and
  cluster order parameter $R_c = N^{-2} \sum_{i,j} R_{ij}$ (Eqs. (17)–(18)), with bounds
  $0 \le R_c \le 1$, full synchronization $R_c = 1$, and frequency-cluster value $R_c = 1/2$.
- `kuramotoModelINodeRHS`, `kuramotoModelIWeightRHS`, `kuramotoModelISyncFreq`,
  `kuramotoModelI_sync_sol`: Kuramoto Model I (Eqs. (15)–(16)) and its exact synchronous
  solution.
- `kuramotoModelIModeMatrix`, `kuramotoModelIAllToAllMatrix`,
  `kuramotoModelIAllToAllMatrix_charpoly`, `kuramotoModelIAllToAllMatrix_isHurwitzStable_iff`:
  transverse $2 \times 2$ Jacobian (Eq. (17)), quadratic characteristic polynomial, and
  Routh–Hurwitz stability equivalence.
- `kuramotoModelIINodeRHS`, `kuramotoModelII_sync_sol`, `kuramotoModelIIAllToAllMatrix`,
  `kuramotoModelIIAllToAllMatrix_charpoly`, `kuramotoModelIIAllToAllMatrix_isHurwitzStable_iff`:
  asymmetric triadic Kuramoto Model II (Eqs. (19)–(20)).
- `kuramotoNonlocalModeMatrix_charpoly`: nonlocal ring-topology transverse block characteristic
  polynomial (Section 2.2.3).
- `fullAdaptiveKuramotoNodeRHS`, `fullAdaptiveKuramotoWeight2RHS`,
  `fullAdaptiveKuramotoSyncFreq`, `fullAdaptiveKuramoto_sync_sol`,
  `fullAdaptiveKuramotoAllToAllMatrix`, `fullAdaptiveKuramotoAllToAllMatrix_charpoly`,
  `fullAdaptiveKuramotoAllToAllMatrix_isHurwitzStable_iff`,
  `fullAdaptiveKuramotoNoninvasive_isHurwitzStable_iff`: full adaptive higher-order Kuramoto
  model (Section 3.1 and Appendix A.2) with cubic characteristic polynomial and Routh–Hurwitz
  stability conditions.

## Source correspondence

- Cluster order parameter $R_c$ (`CarlettiEtAl.tex`, lines 263–272).
- Kuramoto Model I (`CarlettiEtAl.tex`, Section 2.2.1, lines 222–261).
- Kuramoto Model II (`CarlettiEtAl.tex`, Section 2.2.2, lines 288–321).
- Kuramoto Model III (`CarlettiEtAl.tex`, Section 2.2.3, lines 324–328).
- Full adaptive Kuramoto model (`CarlettiEtAl.tex`, Section 3.1, lines 456–470, and
  Appendix A.2, lines 603–612).

## Formalization Notes

- Section 2.2.3 (`CarlettiEtAl.tex`, line 327): the constant term of the nonlocal block
  characteristic polynomial writes `- \epsilon_1 \mu_i^{(1)} ((\sigma_1 / N)\sin(\alpha_1 + \beta_1)
  - 2(\sigma_2 / N^2)(N - 1)\cos\alpha_2)`, repeating the all-to-all factor $\mu_i^{(1)}(N - 1)$
  instead of $\mu_i^{(2)}$; the exact determinant gives
  `- \epsilon_1 ((\sigma_1 / N)\mu_i^{(1)}\sin(\alpha_1 + \beta_1) - 2(\sigma_2 / N^2)\mu_i^{(2)}
  \cos\alpha_2)` (see `kuramotoNonlocalModeMatrix_charpoly` and
  `kuramotoNonlocal_charpoly_erratum_counterexample`).
- Section 2.2.1 (`CarlettiEtAl.tex`, lines 252, 259): the factor `(N - 1)` in $M_{11}$ uses the
  degenerate triadic adjacency ($a^{(2)}_{ijp} = 1$ for $j \neq i, p \neq i$, where
  $L^{(2)} = (N - 1)L^{(1)}$); for simple loopless triads ($i, j, p$ pairwise distinct),
  $L^{(2)} = (N - 2)L^{(1)}$ replaces `(N - 1)` by `(N - 2)` (`kuramotoModelIModeMatrix`).
-/

public section

namespace Papers.arxiv_2408_12235

noncomputable section

open scoped Matrix BigOperators
open Polynomial MeasureTheory intervalIntegral

section ClusterOrderParameter

/-- Pairwise time-averaged phase coherence
`R_{ij} = ‖(1 / Δt) * ∫_{T - Δt}^T exp(I * (θᵢ(t) - θⱼ(t))) dt‖` (Eq. (18)). -/
def pairwiseCoherence (T Δt : ℝ) (θᵢ θⱼ : ℝ → ℝ) : ℝ :=
  ‖(Δt⁻¹ : ℂ) * ∫ t in (T - Δt)..T, Complex.exp (Complex.I * ((θᵢ t - θⱼ t : ℝ) : ℂ))‖

theorem pairwiseCoherence_def (T Δt : ℝ) (θᵢ θⱼ : ℝ → ℝ) :
    pairwiseCoherence T Δt θᵢ θⱼ =
      ‖(Δt⁻¹ : ℂ) * ∫ t in (T - Δt)..T, Complex.exp (Complex.I * ((θᵢ t - θⱼ t : ℝ) : ℂ))‖ := by
  rfl

/-- Cluster order parameter `R_c = (1 / N^2) * ∑_{i, j} R_{ij}` measuring pairwise phase
coherence across an `N`-oscillator ensemble (Eq. (17)). -/
def clusterOrderParam {V : Type*} [Fintype V] (T Δt : ℝ) (θ : V → ℝ → ℝ) : ℝ :=
  ((Fintype.card V : ℝ) ^ 2)⁻¹ * ∑ i : V, ∑ j : V, pairwiseCoherence T Δt (θ i) (θ j)

theorem clusterOrderParam_def {V : Type*} [Fintype V] (T Δt : ℝ) (θ : V → ℝ → ℝ) :
    clusterOrderParam T Δt θ =
      ((Fintype.card V : ℝ) ^ 2)⁻¹ * ∑ i : V, ∑ j : V, pairwiseCoherence T Δt (θ i) (θ j) := by
  rfl

theorem pairwiseCoherence_nonneg (T Δt : ℝ) (θᵢ θⱼ : ℝ → ℝ) :
    0 ≤ pairwiseCoherence T Δt θᵢ θⱼ :=
  norm_nonneg _

theorem clusterOrderParam_nonneg {V : Type*} [Fintype V] (T Δt : ℝ) (θ : V → ℝ → ℝ) :
    0 ≤ clusterOrderParam T Δt θ := by
  rw [clusterOrderParam_def]
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ pairwiseCoherence_nonneg T Δt _ _)

/-- Each pairwise coherence satisfies `R_{ij} ≤ 1` whenever `Δt > 0`. -/
theorem pairwiseCoherence_le_one {T Δt : ℝ} (hΔt : 0 < Δt) (θᵢ θⱼ : ℝ → ℝ) :
    pairwiseCoherence T Δt θᵢ θⱼ ≤ 1 := by
  rw [pairwiseCoherence_def, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hΔt.le)]
  have hab : T - Δt ≤ T := by linarith
  have hbound : ‖∫ t in (T - Δt)..T, Complex.exp (Complex.I * ((θᵢ t - θⱼ t : ℝ) : ℂ))‖ ≤
      1 * |T - (T - Δt)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ?_
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [one_mul, sub_sub_cancel, abs_of_pos hΔt] at hbound
  calc Δt⁻¹ * ‖∫ t in (T - Δt)..T, Complex.exp (Complex.I * ((θᵢ t - θⱼ t : ℝ) : ℂ))‖
      ≤ Δt⁻¹ * Δt := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hΔt.le)
    _ = 1 := inv_mul_cancel₀ hΔt.ne'

/-- Cluster order parameter bound `0 ≤ R_c ≤ 1` for nonempty oscillator ensembles. -/
theorem clusterOrderParam_le_one {V : Type*} [Fintype V] [Nonempty V] {T Δt : ℝ} (hΔt : 0 < Δt)
    (θ : V → ℝ → ℝ) :
    clusterOrderParam T Δt θ ≤ 1 := by
  rw [clusterOrderParam_def]
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)
  have hsum : ∑ i : V, ∑ j : V, pairwiseCoherence T Δt (θ i) (θ j) ≤
      (Fintype.card V : ℝ) ^ 2 := by
    calc ∑ i : V, ∑ j : V, pairwiseCoherence T Δt (θ i) (θ j)
        ≤ ∑ _ ∈ (Finset.univ : Finset V), ∑ _ ∈ (Finset.univ : Finset V), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            pairwiseCoherence_le_one hΔt (θ i) (θ j)
      _ = (Fintype.card V : ℝ) ^ 2 := by simp [sq]
  calc ((Fintype.card V : ℝ) ^ 2)⁻¹ * ∑ i : V, ∑ j : V, pairwiseCoherence T Δt (θ i) (θ j)
      ≤ ((Fintype.card V : ℝ) ^ 2)⁻¹ * (Fintype.card V : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
    _ = 1 := inv_mul_cancel₀ hcard_pos.ne'

/-- In a globally synchronized state `θ i t = s t` with `Δt > 0`, every pairwise coherence equals
`1` and hence `R_c = 1`. -/
theorem clusterOrderParam_sync_eq_one {V : Type*} [Fintype V] [Nonempty V] {T Δt : ℝ}
    (hΔt : 0 < Δt) (s : ℝ → ℝ) :
    clusterOrderParam T Δt (fun _ : V ↦ s) = 1 := by
  have hp : pairwiseCoherence T Δt s s = 1 := by
    rw [pairwiseCoherence_def]
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const (a := T - Δt) (b := T) (1 : ℂ), Complex.real_smul,
      mul_one, sub_sub_cancel]
    rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hΔt.le), Real.norm_of_nonneg hΔt.le,
      inv_mul_cancel₀ hΔt.ne']
  rw [clusterOrderParam_def]
  simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)
  rw [← sq, inv_mul_cancel₀ hcard_pos.ne']

/-- Explicit two-cluster frequency-desynchronized state (`θ₀(t) = 0`, `θ₁(t) = ω * t` over
one period `Δt = 2 * π / ω`, `ω > 0`) achieves the intermediate cluster order parameter
`R_c = 1 / 2 ∈ (0, 1)` (Section 2.2.1). -/
theorem clusterOrderParam_two_frequency_cluster {T ω : ℝ} (hω : 0 < ω) :
    let Δt := 2 * Real.pi / ω
    let θ : Fin 2 → ℝ → ℝ := ![fun _ ↦ 0, fun t ↦ ω * t]
    clusterOrderParam T Δt θ = 1 / 2 := by
  intro Δt θ
  have hΔt : 0 < Δt := div_pos Real.two_pi_pos hω
  have hself : ∀ i : Fin 2, pairwiseCoherence T Δt (θ i) (θ i) = 1 := fun i ↦ by
    rw [pairwiseCoherence_def]
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const (a := T - Δt) (b := T) (1 : ℂ), Complex.real_smul,
      mul_one, sub_sub_cancel]
    rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hΔt.le), Real.norm_of_nonneg hΔt.le,
      inv_mul_cancel₀ hΔt.ne']
  have hcross01 : pairwiseCoherence T Δt (θ 0) (θ 1) = 0 := by
    rw [pairwiseCoherence_def]
    have hint0 : ∫ t in (T - Δt)..T,
        Complex.exp (Complex.I * ((θ 0 t - θ 1 t : ℝ) : ℂ)) = 0 := by
      have hfn : (fun t : ℝ ↦ Complex.exp (Complex.I * ((θ 0 t - θ 1 t : ℝ) : ℂ))) =
          fun t : ℝ ↦ Complex.exp ((-Complex.I * (ω : ℂ)) * (t : ℂ)) := by
        ext t; simp [θ]; ring_nf
      rw [hfn, integral_exp_mul_complex (by simp [hω.ne'])]
      have harg : (-Complex.I * (ω : ℂ)) * (T - Δt : ℝ) =
          (-Complex.I * (ω : ℂ)) * (T : ℝ) + (2 * Real.pi * Complex.I) := by
        push_cast
        have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
        dsimp [Δt]; push_cast; field_simp [hωc]; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, sub_self, zero_div]
    rw [hint0, mul_zero, norm_zero]
  have hcross10 : pairwiseCoherence T Δt (θ 1) (θ 0) = 0 := by
    rw [pairwiseCoherence_def]
    have hint0 : ∫ t in (T - Δt)..T,
        Complex.exp (Complex.I * ((θ 1 t - θ 0 t : ℝ) : ℂ)) = 0 := by
      have hfn : (fun t : ℝ ↦ Complex.exp (Complex.I * ((θ 1 t - θ 0 t : ℝ) : ℂ))) =
          fun t : ℝ ↦ Complex.exp ((Complex.I * (ω : ℂ)) * (t : ℂ)) := by
        ext t; simp [θ]; ring_nf
      rw [hfn, integral_exp_mul_complex (by simp [hω.ne'])]
      have harg : (Complex.I * (ω : ℂ)) * (T - Δt : ℝ) =
          (Complex.I * (ω : ℂ)) * (T : ℝ) - (2 * Real.pi * Complex.I) := by
        push_cast
        have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
        dsimp [Δt]; push_cast; field_simp [hωc]
      rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, sub_self, zero_div]
    rw [hint0, mul_zero, norm_zero]
  rw [clusterOrderParam_def]
  simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, hself, hcross01, hcross10]
  norm_num

end ClusterOrderParameter

section KuramotoModelI

/-- Node phase velocity in Kuramoto Model I with pairwise adaptation and static three-body
coupling (Eq. (15)). -/
def kuramotoModelINodeRHS {V : Type*} [Fintype V] (ω σ₁ σ₂ α₁ α₂ : ℝ)
    (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ) (θ : V → ℝ) (k₁ : V × V → ℝ) (i : V) : ℝ :=
  let N : ℝ := Fintype.card V
  ω - (σ₁ / N) * ∑ j, a₁ i j * k₁ (i, j) * Real.sin (θ i - θ j + α₁) -
    (σ₂ / N ^ 2) * ∑ j, ∑ p, a₂ i j p * Real.sin (2 * θ i - θ j - θ p + α₂)

theorem kuramotoModelINodeRHS_def {V : Type*} [Fintype V] (ω σ₁ σ₂ α₁ α₂ : ℝ)
    (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ) (θ : V → ℝ) (k₁ : V × V → ℝ) (i : V) :
    kuramotoModelINodeRHS ω σ₁ σ₂ α₁ α₂ a₁ a₂ θ k₁ i =
      ω - (σ₁ / (Fintype.card V : ℝ)) * ∑ j, a₁ i j * k₁ (i, j) * Real.sin (θ i - θ j + α₁) -
        (σ₂ / (Fintype.card V : ℝ) ^ 2) *
          ∑ j, ∑ p, a₂ i j p * Real.sin (2 * θ i - θ j - θ p + α₂) := by
  rfl

/-- Adaptive pairwise coupling-weight velocity in Kuramoto Model I (Eq. (16)). -/
def kuramotoModelIWeightRHS {V : Type*} (ε₁ β₁ : ℝ) (a₁ : Matrix V V ℝ)
    (θ : V → ℝ) (k₁ : V × V → ℝ) (ij : V × V) : ℝ :=
  -ε₁ * (k₁ ij + a₁ ij.1 ij.2 * Real.sin (θ ij.1 - θ ij.2 + β₁))

theorem kuramotoModelIWeightRHS_def {V : Type*} (ε₁ β₁ : ℝ) (a₁ : Matrix V V ℝ)
    (θ : V → ℝ) (k₁ : V × V → ℝ) (ij : V × V) :
    kuramotoModelIWeightRHS ε₁ β₁ a₁ θ k₁ ij =
      -ε₁ * (k₁ ij + a₁ ij.1 ij.2 * Real.sin (θ ij.1 - θ ij.2 + β₁)) := by
  rfl

/-- Synchronous collective frequency of Kuramoto Model I on regular pairwise/triadic supports
with degrees `r₁, r₂`. -/
def kuramotoModelISyncFreq (N ω σ₁ σ₂ r₁ r₂ α₁ α₂ β₁ : ℝ) : ℝ :=
  ω + (σ₁ / N) * r₁ * Real.sin α₁ * Real.sin β₁ - (σ₂ / N ^ 2) * (2 * r₂) * Real.sin α₂

theorem kuramotoModelISyncFreq_def (N ω σ₁ σ₂ r₁ r₂ α₁ α₂ β₁ : ℝ) :
    kuramotoModelISyncFreq N ω σ₁ σ₂ r₁ r₂ α₁ α₂ β₁ =
      ω + (σ₁ / N) * r₁ * Real.sin α₁ * Real.sin β₁ - (σ₂ / N ^ 2) * (2 * r₂) * Real.sin α₂ := by
  rfl

private lemma kuramoto_pairwise_sync_sum {V : Type*} [Fintype V] {a₁ : Matrix V V ℝ} {r₁ : ℝ}
    (ha₁ : IsBinaryPairwiseAdj a₁) (hreg₁ : HasRegularPairwiseDegree a₁ r₁)
    (α₁ β₁ : ℝ) (i : V) :
    ∑ j, a₁ i j * (-a₁ i j * Real.sin β₁) * Real.sin α₁ = -r₁ * Real.sin β₁ * Real.sin α₁ := by
  have hterm : ∀ j, a₁ i j * (-a₁ i j * Real.sin β₁) * Real.sin α₁ =
      (-Real.sin β₁ * Real.sin α₁) * a₁ i j := fun j ↦ by
    calc a₁ i j * (-a₁ i j * Real.sin β₁) * Real.sin α₁
        = -(a₁ i j * a₁ i j) * Real.sin β₁ * Real.sin α₁ := by ring
      _ = -a₁ i j * Real.sin β₁ * Real.sin α₁ := by rw [ha₁.sq_eq]
      _ = (-Real.sin β₁ * Real.sin α₁) * a₁ i j := by ring
  simp_rw [hterm, ← Finset.mul_sum, hreg₁ i]
  ring

/-- Global synchronous solution `(s(t), k^{(s)}_{ij} = -a₁ i j * sin β₁)` of Kuramoto Model I
for arbitrary regular binary pairwise and triadic topologies. -/
theorem kuramotoModelI_sync_sol {V : Type*} [Fintype V] (ω σ₁ σ₂ ε₁ r₁ r₂ α₁ α₂ β₁ : ℝ)
    {a₁ : Matrix V V ℝ} {a₂ : V → V → V → ℝ}
    (ha₁ : IsBinaryPairwiseAdj a₁) (hreg₁ : HasRegularPairwiseDegree a₁ r₁)
    (hreg₂ : HasRegularTriadicDegree a₂ r₂) :
    let Ω := kuramotoModelISyncFreq (Fintype.card V : ℝ) ω σ₁ σ₂ r₁ r₂ α₁ α₂ β₁
    let s : ℝ → ℝ := fun t ↦ Ω * t
    let ks : V × V → ℝ := fun ij ↦ -a₁ ij.1 ij.2 * Real.sin β₁
    (∀ (t : ℝ) (i : V), HasDerivAt s Ω t ∧
      kuramotoModelINodeRHS ω σ₁ σ₂ α₁ α₂ a₁ a₂ (fun _ ↦ s t) ks i = Ω) ∧
    (∀ (t : ℝ) (ij : V × V),
      kuramotoModelIWeightRHS ε₁ β₁ a₁ (fun _ ↦ s t) ks ij = 0) := by
  intro Ω s ks
  refine ⟨fun t i ↦ ⟨?_, ?_⟩, fun t ij ↦ ?_⟩
  · simpa [s] using (hasDerivAt_id t).const_mul Ω
  · rw [kuramotoModelINodeRHS_def]
    simp only [sub_self, zero_add]
    have hsum1 : ∑ j, a₁ i j * ks (i, j) * Real.sin α₁ = -r₁ * Real.sin β₁ * Real.sin α₁ :=
      kuramoto_pairwise_sync_sum ha₁ hreg₁ α₁ β₁ i
    have hsum2 : ∑ j, ∑ p, a₂ i j p * Real.sin (2 * s t - s t - s t + α₂) =
        2 * r₂ * Real.sin α₂ := by
      have harg : 2 * s t - s t - s t + α₂ = α₂ := by ring
      simp_rw [harg, ← Finset.sum_mul, hreg₂ i]
    rw [hsum1, hsum2]
    dsimp [Ω]
    rw [kuramotoModelISyncFreq_def]
    ring
  · rw [kuramotoModelIWeightRHS_def]
    dsimp [ks]
    simp only [sub_self, zero_add]
    ring

/-- General transverse `2 × 2` mode stability matrix for Kuramoto Model I at Laplacian
eigenvalues `(μ₁, μ₂)`. -/
def kuramotoModelIModeMatrix (N σ₁ σ₂ ε₁ α₁ α₂ β₁ μ₁ μ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (σ₁ / N) * μ₁ * Real.cos α₁ * Real.sin β₁ - (2 * σ₂ / N ^ 2) * μ₂ * Real.cos α₂
    | 0, 1 => -(σ₁ / N) * Real.sin α₁
    | 1, 0 => -ε₁ * μ₁ * Real.cos β₁
    | 1, 1 => -ε₁

@[simp]
theorem kuramotoModelIModeMatrix_apply_00 (N σ₁ σ₂ ε₁ α₁ α₂ β₁ μ₁ μ₂ : ℝ) :
    kuramotoModelIModeMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁ μ₁ μ₂ 0 0 =
      (σ₁ / N) * μ₁ * Real.cos α₁ * Real.sin β₁ - (2 * σ₂ / N ^ 2) * μ₂ * Real.cos α₂ := by
  rfl

@[simp]
theorem kuramotoModelIModeMatrix_apply_01 (N σ₁ σ₂ ε₁ α₁ α₂ β₁ μ₁ μ₂ : ℝ) :
    kuramotoModelIModeMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁ μ₁ μ₂ 0 1 = -(σ₁ / N) * Real.sin α₁ := by
  rfl

@[simp]
theorem kuramotoModelIModeMatrix_apply_10 (N σ₁ σ₂ ε₁ α₁ α₂ β₁ μ₁ μ₂ : ℝ) :
    kuramotoModelIModeMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁ μ₁ μ₂ 1 0 = -ε₁ * μ₁ * Real.cos β₁ := by
  rfl

@[simp]
theorem kuramotoModelIModeMatrix_apply_11 (N σ₁ σ₂ ε₁ α₁ α₂ β₁ μ₁ μ₂ : ℝ) :
    kuramotoModelIModeMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁ μ₁ μ₂ 1 1 = -ε₁ := by
  rfl

/-- All-to-all transverse `2 × 2` stability matrix for Kuramoto Model I with `μ₁ = N` and
degenerate triadic eigenvalue `μ₂ = N * (N - 1)` (Eq. (17)). -/
def kuramotoModelIAllToAllMatrix (N σ₁ σ₂ ε₁ α₁ α₂ β₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => σ₁ * Real.cos α₁ * Real.sin β₁ - 2 * (σ₂ / N) * (N - 1) * Real.cos α₂
    | 0, 1 => -(σ₁ / N) * Real.sin α₁
    | 1, 0 => -ε₁ * N * Real.cos β₁
    | 1, 1 => -ε₁

@[simp]
theorem kuramotoModelIAllToAllMatrix_apply_00 (N σ₁ σ₂ ε₁ α₁ α₂ β₁ : ℝ) :
    kuramotoModelIAllToAllMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁ 0 0 =
      σ₁ * Real.cos α₁ * Real.sin β₁ - 2 * (σ₂ / N) * (N - 1) * Real.cos α₂ := by
  rfl

@[simp]
theorem kuramotoModelIAllToAllMatrix_apply_01 (N σ₁ σ₂ ε₁ α₁ α₂ β₁ : ℝ) :
    kuramotoModelIAllToAllMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁ 0 1 = -(σ₁ / N) * Real.sin α₁ := by
  rfl

@[simp]
theorem kuramotoModelIAllToAllMatrix_apply_10 (N σ₁ σ₂ ε₁ α₁ α₂ β₁ : ℝ) :
    kuramotoModelIAllToAllMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁ 1 0 = -ε₁ * N * Real.cos β₁ := by
  rfl

@[simp]
theorem kuramotoModelIAllToAllMatrix_apply_11 (N σ₁ σ₂ ε₁ α₁ α₂ β₁ : ℝ) :
    kuramotoModelIAllToAllMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁ 1 1 = -ε₁ := by
  rfl

/-- For `N ≠ 0`, `kuramotoModelIModeMatrix` at `μ₁ = N, μ₂ = N * (N - 1)` coincides with
`kuramotoModelIAllToAllMatrix`. -/
theorem kuramotoModelIModeMatrix_allToAll {N : ℝ} (hN : N ≠ 0) (σ₁ σ₂ ε₁ α₁ α₂ β₁ : ℝ) :
    kuramotoModelIModeMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁ N (N * (N - 1)) =
      kuramotoModelIAllToAllMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁ := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp; field_simp [hN]
  · simp
  · simp
  · simp

private lemma kuramotoAllToAll_det_eq {N : ℝ} (hN : N ≠ 0) (σ₁ ε₁ α₁ β₁ c₂ : ℝ) :
    (σ₁ * Real.cos α₁ * Real.sin β₁ + c₂) * -ε₁ -
      (-(σ₁ / N) * Real.sin α₁) * (-ε₁ * N * Real.cos β₁) =
      -(ε₁ * (σ₁ * Real.sin (α₁ + β₁) + c₂)) := by
  rw [Real.sin_add]
  have hcancel : (σ₁ / N) * Real.sin α₁ * (ε₁ * N * Real.cos β₁) =
      ε₁ * σ₁ * Real.sin α₁ * Real.cos β₁ := by
    field_simp [hN]
  linear_combination -hcancel

/-- Characteristic polynomial of the all-to-all Kuramoto Model I matrix (Eq. (17)). -/
theorem kuramotoModelIAllToAllMatrix_charpoly {N : ℝ} (hN : N ≠ 0) (σ₁ σ₂ ε₁ α₁ α₂ β₁ : ℝ) :
    (kuramotoModelIAllToAllMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁).charpoly =
      X ^ 2 +
        C (ε₁ - σ₁ * Real.cos α₁ * Real.sin β₁ + 2 * (σ₂ / N) * (N - 1) * Real.cos α₂) * X -
        C (ε₁ * (σ₁ * Real.sin (α₁ + β₁) - 2 * (σ₂ / N) * (N - 1) * Real.cos α₂)) := by
  rw [Matrix.charpoly_fin_two]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two,
    kuramotoModelIAllToAllMatrix_apply_00, kuramotoModelIAllToAllMatrix_apply_01,
    kuramotoModelIAllToAllMatrix_apply_10, kuramotoModelIAllToAllMatrix_apply_11]
  have htr : -((σ₁ * Real.cos α₁ * Real.sin β₁ - 2 * (σ₂ / N) * (N - 1) * Real.cos α₂) + -ε₁) =
      ε₁ - σ₁ * Real.cos α₁ * Real.sin β₁ + 2 * (σ₂ / N) * (N - 1) * Real.cos α₂ := by ring
  have hdet : (σ₁ * Real.cos α₁ * Real.sin β₁ - 2 * (σ₂ / N) * (N - 1) * Real.cos α₂) * -ε₁ -
      (-(σ₁ / N) * Real.sin α₁) * (-ε₁ * N * Real.cos β₁) =
      -(ε₁ * (σ₁ * Real.sin (α₁ + β₁) - 2 * (σ₂ / N) * (N - 1) * Real.cos α₂)) := by
    simpa only [sub_eq_add_neg] using
      kuramotoAllToAll_det_eq hN σ₁ ε₁ α₁ β₁ (-(2 * (σ₂ / N) * (N - 1) * Real.cos α₂))
  rw [sub_eq_add_neg (X ^ 2), ← neg_mul, ← map_neg, htr, hdet, map_neg, ← sub_eq_add_neg]

/-- Exact Routh–Hurwitz necessary and sufficient condition for linear stability of the
synchronous state in Kuramoto Model I (`N ≠ 0`). -/
theorem kuramotoModelIAllToAllMatrix_isHurwitzStable_iff {N : ℝ} (hN : N ≠ 0)
    (σ₁ σ₂ ε₁ α₁ α₂ β₁ : ℝ) :
    (kuramotoModelIAllToAllMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁).IsHurwitzStable ↔
      σ₁ * Real.cos α₁ * Real.sin β₁ - 2 * (σ₂ / N) * (N - 1) * Real.cos α₂ < ε₁ ∧
      ε₁ * (σ₁ * Real.sin (α₁ + β₁) - 2 * (σ₂ / N) * (N - 1) * Real.cos α₂) < 0 := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two,
    kuramotoModelIAllToAllMatrix_apply_00, kuramotoModelIAllToAllMatrix_apply_01,
    kuramotoModelIAllToAllMatrix_apply_10, kuramotoModelIAllToAllMatrix_apply_11]
  have hdet : (σ₁ * Real.cos α₁ * Real.sin β₁ - 2 * (σ₂ / N) * (N - 1) * Real.cos α₂) * -ε₁ -
      (-(σ₁ / N) * Real.sin α₁) * (-ε₁ * N * Real.cos β₁) =
      -(ε₁ * (σ₁ * Real.sin (α₁ + β₁) - 2 * (σ₂ / N) * (N - 1) * Real.cos α₂)) := by
    simpa only [sub_eq_add_neg] using
      kuramotoAllToAll_det_eq hN σ₁ ε₁ α₁ β₁ (-(2 * (σ₂ / N) * (N - 1) * Real.cos α₂))
  rw [hdet]
  constructor
  · rintro ⟨htr, hd⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨htr, hd⟩; exact ⟨by linarith, by linarith⟩

end KuramotoModelI

section KuramotoModelIIAndNonlocal

/-- Node phase velocity in Kuramoto Model II with asymmetric three-body coupling
`sin(2 θⱼ - θₚ - θᵢ + α₂)` (Eq. (19)). -/
def kuramotoModelIINodeRHS {V : Type*} [Fintype V] (ω σ₁ σ₂ α₁ α₂ : ℝ)
    (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ) (θ : V → ℝ) (k₁ : V × V → ℝ) (i : V) : ℝ :=
  let N : ℝ := Fintype.card V
  ω - (σ₁ / N) * ∑ j, a₁ i j * k₁ (i, j) * Real.sin (θ i - θ j + α₁) -
    (σ₂ / N ^ 2) * ∑ j, ∑ p, a₂ i j p * Real.sin (2 * θ j - θ p - θ i + α₂)

theorem kuramotoModelIINodeRHS_def {V : Type*} [Fintype V] (ω σ₁ σ₂ α₁ α₂ : ℝ)
    (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ) (θ : V → ℝ) (k₁ : V × V → ℝ) (i : V) :
    kuramotoModelIINodeRHS ω σ₁ σ₂ α₁ α₂ a₁ a₂ θ k₁ i =
      ω - (σ₁ / (Fintype.card V : ℝ)) * ∑ j, a₁ i j * k₁ (i, j) * Real.sin (θ i - θ j + α₁) -
        (σ₂ / (Fintype.card V : ℝ) ^ 2) *
          ∑ j, ∑ p, a₂ i j p * Real.sin (2 * θ j - θ p - θ i + α₂) := by
  rfl

/-- Global synchronous solution of Kuramoto Model II on regular topologies (Eq. (20)). -/
theorem kuramotoModelII_sync_sol {V : Type*} [Fintype V] (ω σ₁ σ₂ ε₁ r₁ r₂ α₁ α₂ β₁ : ℝ)
    {a₁ : Matrix V V ℝ} {a₂ : V → V → V → ℝ}
    (ha₁ : IsBinaryPairwiseAdj a₁) (hreg₁ : HasRegularPairwiseDegree a₁ r₁)
    (hreg₂ : HasRegularTriadicDegree a₂ r₂) :
    let Ω := kuramotoModelISyncFreq (Fintype.card V : ℝ) ω σ₁ σ₂ r₁ r₂ α₁ α₂ β₁
    let s : ℝ → ℝ := fun t ↦ Ω * t
    let ks : V × V → ℝ := fun ij ↦ -a₁ ij.1 ij.2 * Real.sin β₁
    (∀ (t : ℝ) (i : V),
      kuramotoModelIINodeRHS ω σ₁ σ₂ α₁ α₂ a₁ a₂ (fun _ ↦ s t) ks i = Ω) ∧
    (∀ (t : ℝ) (ij : V × V),
      kuramotoModelIWeightRHS ε₁ β₁ a₁ (fun _ ↦ s t) ks ij = 0) := by
  intro Ω s ks
  refine ⟨fun t i ↦ ?_, fun t ij ↦ ?_⟩
  · rw [kuramotoModelIINodeRHS_def]
    simp only [sub_self, zero_add]
    have hsum1 : ∑ j, a₁ i j * ks (i, j) * Real.sin α₁ = -r₁ * Real.sin β₁ * Real.sin α₁ :=
      kuramoto_pairwise_sync_sum ha₁ hreg₁ α₁ β₁ i
    have hsum2 : ∑ j, ∑ p, a₂ i j p * Real.sin (2 * s t - s t - s t + α₂) =
        2 * r₂ * Real.sin α₂ := by
      have harg : 2 * s t - s t - s t + α₂ = α₂ := by ring
      simp_rw [harg, ← Finset.sum_mul, hreg₂ i]
    rw [hsum1, hsum2]
    dsimp [Ω]
    rw [kuramotoModelISyncFreq_def]
    ring
  · rw [kuramotoModelIWeightRHS_def]
    dsimp [ks]
    simp only [sub_self, zero_add]
    ring

/-- All-to-all transverse `2 × 2` stability matrix for Kuramoto Model II (`D_s g₂ = cos α₂ / N²`
flips the sign and halves the magnitude of the `σ₂` term relative to Model I). -/
def kuramotoModelIIAllToAllMatrix (N σ₁ σ₂ ε₁ α₁ α₂ β₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => σ₁ * Real.cos α₁ * Real.sin β₁ + (σ₂ / N) * (N - 1) * Real.cos α₂
    | 0, 1 => -(σ₁ / N) * Real.sin α₁
    | 1, 0 => -ε₁ * N * Real.cos β₁
    | 1, 1 => -ε₁

@[simp]
theorem kuramotoModelIIAllToAllMatrix_apply_00 (N σ₁ σ₂ ε₁ α₁ α₂ β₁ : ℝ) :
    kuramotoModelIIAllToAllMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁ 0 0 =
      σ₁ * Real.cos α₁ * Real.sin β₁ + (σ₂ / N) * (N - 1) * Real.cos α₂ := by
  rfl

@[simp]
theorem kuramotoModelIIAllToAllMatrix_apply_01 (N σ₁ σ₂ ε₁ α₁ α₂ β₁ : ℝ) :
    kuramotoModelIIAllToAllMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁ 0 1 = -(σ₁ / N) * Real.sin α₁ := by
  rfl

@[simp]
theorem kuramotoModelIIAllToAllMatrix_apply_10 (N σ₁ σ₂ ε₁ α₁ α₂ β₁ : ℝ) :
    kuramotoModelIIAllToAllMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁ 1 0 = -ε₁ * N * Real.cos β₁ := by
  rfl

@[simp]
theorem kuramotoModelIIAllToAllMatrix_apply_11 (N σ₁ σ₂ ε₁ α₁ α₂ β₁ : ℝ) :
    kuramotoModelIIAllToAllMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁ 1 1 = -ε₁ := by
  rfl

/-- Characteristic polynomial of the all-to-all Kuramoto Model II matrix (Section 2.2.2). -/
theorem kuramotoModelIIAllToAllMatrix_charpoly {N : ℝ} (hN : N ≠ 0) (σ₁ σ₂ ε₁ α₁ α₂ β₁ : ℝ) :
    (kuramotoModelIIAllToAllMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁).charpoly =
      X ^ 2 +
        C (ε₁ - σ₁ * Real.cos α₁ * Real.sin β₁ - (σ₂ / N) * (N - 1) * Real.cos α₂) * X -
        C (ε₁ * (σ₁ * Real.sin (α₁ + β₁) + (σ₂ / N) * (N - 1) * Real.cos α₂)) := by
  rw [Matrix.charpoly_fin_two]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two,
    kuramotoModelIIAllToAllMatrix_apply_00, kuramotoModelIIAllToAllMatrix_apply_01,
    kuramotoModelIIAllToAllMatrix_apply_10, kuramotoModelIIAllToAllMatrix_apply_11]
  have htr : -((σ₁ * Real.cos α₁ * Real.sin β₁ + (σ₂ / N) * (N - 1) * Real.cos α₂) + -ε₁) =
      ε₁ - σ₁ * Real.cos α₁ * Real.sin β₁ - (σ₂ / N) * (N - 1) * Real.cos α₂ := by ring
  have hdet : (σ₁ * Real.cos α₁ * Real.sin β₁ + (σ₂ / N) * (N - 1) * Real.cos α₂) * -ε₁ -
      (-(σ₁ / N) * Real.sin α₁) * (-ε₁ * N * Real.cos β₁) =
      -(ε₁ * (σ₁ * Real.sin (α₁ + β₁) + (σ₂ / N) * (N - 1) * Real.cos α₂)) :=
    kuramotoAllToAll_det_eq hN σ₁ ε₁ α₁ β₁ ((σ₂ / N) * (N - 1) * Real.cos α₂)
  rw [sub_eq_add_neg (X ^ 2), ← neg_mul, ← map_neg, htr, hdet, map_neg, ← sub_eq_add_neg]

/-- Exact Routh–Hurwitz stability equivalence for Kuramoto Model II (`N ≠ 0`). -/
theorem kuramotoModelIIAllToAllMatrix_isHurwitzStable_iff {N : ℝ} (hN : N ≠ 0)
    (σ₁ σ₂ ε₁ α₁ α₂ β₁ : ℝ) :
    (kuramotoModelIIAllToAllMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁).IsHurwitzStable ↔
      σ₁ * Real.cos α₁ * Real.sin β₁ + (σ₂ / N) * (N - 1) * Real.cos α₂ < ε₁ ∧
      ε₁ * (σ₁ * Real.sin (α₁ + β₁) + (σ₂ / N) * (N - 1) * Real.cos α₂) < 0 := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two,
    kuramotoModelIIAllToAllMatrix_apply_00, kuramotoModelIIAllToAllMatrix_apply_01,
    kuramotoModelIIAllToAllMatrix_apply_10, kuramotoModelIIAllToAllMatrix_apply_11]
  rw [kuramotoAllToAll_det_eq hN σ₁ ε₁ α₁ β₁ ((σ₂ / N) * (N - 1) * Real.cos α₂)]
  constructor
  · rintro ⟨htr, hd⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨htr, hd⟩; exact ⟨by linarith, by linarith⟩

/-- Exact characteristic polynomial of the nonlocal mode block `kuramotoModelIModeMatrix`
at Laplacian eigenvalues `(μ₁, μ₂)` (Section 2.2.3). -/
theorem kuramotoNonlocalModeMatrix_charpoly {N : ℝ} (_hN : N ≠ 0)
    (σ₁ σ₂ ε₁ α₁ α₂ β₁ μ₁ μ₂ : ℝ) :
    (kuramotoModelIModeMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁ μ₁ μ₂).charpoly =
      X ^ 2 +
        C (ε₁ - (σ₁ / N) * μ₁ * Real.cos α₁ * Real.sin β₁ +
          (2 * σ₂ / N ^ 2) * μ₂ * Real.cos α₂) * X -
        C (ε₁ * ((σ₁ / N) * μ₁ * Real.sin (α₁ + β₁) -
          (2 * σ₂ / N ^ 2) * μ₂ * Real.cos α₂)) := by
  rw [Matrix.charpoly_fin_two]
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two,
    kuramotoModelIModeMatrix_apply_00, kuramotoModelIModeMatrix_apply_01,
    kuramotoModelIModeMatrix_apply_10, kuramotoModelIModeMatrix_apply_11]
  have htr : -(((σ₁ / N) * μ₁ * Real.cos α₁ * Real.sin β₁ -
      (2 * σ₂ / N ^ 2) * μ₂ * Real.cos α₂) + -ε₁) =
      ε₁ - (σ₁ / N) * μ₁ * Real.cos α₁ * Real.sin β₁ +
        (2 * σ₂ / N ^ 2) * μ₂ * Real.cos α₂ := by ring
  have hdet : ((σ₁ / N) * μ₁ * Real.cos α₁ * Real.sin β₁ -
      (2 * σ₂ / N ^ 2) * μ₂ * Real.cos α₂) * -ε₁ -
      (-(σ₁ / N) * Real.sin α₁) * (-ε₁ * μ₁ * Real.cos β₁) =
      -(ε₁ * ((σ₁ / N) * μ₁ * Real.sin (α₁ + β₁) -
        (2 * σ₂ / N ^ 2) * μ₂ * Real.cos α₂)) := by
    rw [Real.sin_add]
    have hcancel : (σ₁ / N) * Real.sin α₁ * (ε₁ * μ₁ * Real.cos β₁) =
        ε₁ * (σ₁ / N) * μ₁ * Real.sin α₁ * Real.cos β₁ := by ring
    linear_combination -hcancel
  rw [sub_eq_add_neg (X ^ 2), ← neg_mul, ← map_neg, htr, hdet, map_neg, ← sub_eq_add_neg]

/-- Counterexample demonstrating the typo in `CarlettiEtAl.tex`, line 327, where the constant
term writes `μ₁ * (N - 1)` instead of `μ₂` (for `N = 4`, `μ₁ = 2`, `μ₂ = 3`, `σ₂ = 1`, `ε₁ = 1`,
`α₁ = α₂ = β₁ = 0`). -/
theorem kuramotoNonlocal_charpoly_erratum_counterexample :
    let N : ℝ := 4
    let σ₁ : ℝ := 0
    let σ₂ : ℝ := 1
    let ε₁ : ℝ := 1
    let α₁ : ℝ := 0
    let α₂ : ℝ := 0
    let β₁ : ℝ := 0
    let μ₁ : ℝ := 2
    let μ₂ : ℝ := 3
    (kuramotoModelIModeMatrix N σ₁ σ₂ ε₁ α₁ α₂ β₁ μ₁ μ₂).charpoly.eval 0 = 3 / 8 ∧
    -ε₁ * μ₁ * ((σ₁ / N) * Real.sin (α₁ + β₁) -
      2 * (σ₂ / N ^ 2) * (N - 1) * Real.cos α₂) = 3 / 4 := by
  intro N σ₁ σ₂ ε₁ α₁ α₂ β₁ μ₁ μ₂
  rw [kuramotoNonlocalModeMatrix_charpoly (by norm_num : N ≠ 0)]
  simp only [N, σ₁, σ₂, ε₁, α₁, α₂, β₁, μ₁, μ₂, eval_sub, eval_add, eval_pow, eval_X, eval_C,
    Real.sin_zero, Real.cos_zero]
  norm_num

end KuramotoModelIIAndNonlocal

section FullAdaptiveKuramoto

/-- Node phase velocity in the full adaptive higher-order Kuramoto model with pairwise and
three-body adaptation (Section 3.1, Eq. (26)). -/
def fullAdaptiveKuramotoNodeRHS {V : Type*} [Fintype V] (ω σ₁ σ₂ α₁ α₂ : ℝ)
    (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ) (θ : V → ℝ)
    (k₁ : V × V → ℝ) (k₂ : V × V × V → ℝ) (i : V) : ℝ :=
  let N : ℝ := Fintype.card V
  ω - (σ₁ / N) * ∑ j, a₁ i j * k₁ (i, j) * Real.sin (θ i - θ j + α₁) -
    (σ₂ / N ^ 2) * ∑ j, ∑ p, a₂ i j p * k₂ (i, j, p) * Real.sin (2 * θ i - θ j - θ p + α₂)

theorem fullAdaptiveKuramotoNodeRHS_def {V : Type*} [Fintype V] (ω σ₁ σ₂ α₁ α₂ : ℝ)
    (a₁ : Matrix V V ℝ) (a₂ : V → V → V → ℝ) (θ : V → ℝ)
    (k₁ : V × V → ℝ) (k₂ : V × V × V → ℝ) (i : V) :
    fullAdaptiveKuramotoNodeRHS ω σ₁ σ₂ α₁ α₂ a₁ a₂ θ k₁ k₂ i =
      ω - (σ₁ / (Fintype.card V : ℝ)) * ∑ j, a₁ i j * k₁ (i, j) * Real.sin (θ i - θ j + α₁) -
        (σ₂ / (Fintype.card V : ℝ) ^ 2) *
          ∑ j, ∑ p, a₂ i j p * k₂ (i, j, p) * Real.sin (2 * θ i - θ j - θ p + α₂) := by
  rfl

/-- Adaptive three-body coupling-weight velocity in the full adaptive Kuramoto model. -/
def fullAdaptiveKuramotoWeight2RHS {V : Type*} (ε₂ β₂ : ℝ) (a₂ : V → V → V → ℝ)
    (θ : V → ℝ) (k₂ : V × V × V → ℝ) (ijp : V × V × V) : ℝ :=
  -ε₂ * (k₂ ijp + a₂ ijp.1 ijp.2.1 ijp.2.2 *
    Real.sin (2 * θ ijp.1 - θ ijp.2.1 - θ ijp.2.2 + β₂))

theorem fullAdaptiveKuramotoWeight2RHS_def {V : Type*} (ε₂ β₂ : ℝ) (a₂ : V → V → V → ℝ)
    (θ : V → ℝ) (k₂ : V × V × V → ℝ) (ijp : V × V × V) :
    fullAdaptiveKuramotoWeight2RHS ε₂ β₂ a₂ θ k₂ ijp =
      -ε₂ * (k₂ ijp + a₂ ijp.1 ijp.2.1 ijp.2.2 *
        Real.sin (2 * θ ijp.1 - θ ijp.2.1 - θ ijp.2.2 + β₂)) := by
  rfl

/-- Synchronous collective frequency of the full adaptive higher-order Kuramoto model. -/
def fullAdaptiveKuramotoSyncFreq (N ω σ₁ σ₂ r₁ r₂ α₁ α₂ β₁ β₂ : ℝ) : ℝ :=
  ω + (σ₁ / N) * r₁ * Real.sin α₁ * Real.sin β₁ +
    (2 * σ₂ / N ^ 2) * r₂ * Real.sin α₂ * Real.sin β₂

theorem fullAdaptiveKuramotoSyncFreq_def (N ω σ₁ σ₂ r₁ r₂ α₁ α₂ β₁ β₂ : ℝ) :
    fullAdaptiveKuramotoSyncFreq N ω σ₁ σ₂ r₁ r₂ α₁ α₂ β₁ β₂ =
      ω + (σ₁ / N) * r₁ * Real.sin α₁ * Real.sin β₁ +
        (2 * σ₂ / N ^ 2) * r₂ * Real.sin α₂ * Real.sin β₂ := by
  rfl

/-- Global synchronous solution `(s(t), -a₁ i j * sin β₁, -a₂ i j p * sin β₂)` of the full
adaptive higher-order Kuramoto model on regular topologies. -/
theorem fullAdaptiveKuramoto_sync_sol {V : Type*} [Fintype V]
    (ω σ₁ σ₂ ε₁ ε₂ r₁ r₂ α₁ α₂ β₁ β₂ : ℝ)
    {a₁ : Matrix V V ℝ} {a₂ : V → V → V → ℝ}
    (ha₁ : IsBinaryPairwiseAdj a₁) (ha₂ : IsSymmetricBinaryTriad a₂)
    (hreg₁ : HasRegularPairwiseDegree a₁ r₁) (hreg₂ : HasRegularTriadicDegree a₂ r₂) :
    let Ω := fullAdaptiveKuramotoSyncFreq (Fintype.card V : ℝ) ω σ₁ σ₂ r₁ r₂ α₁ α₂ β₁ β₂
    let s : ℝ → ℝ := fun t ↦ Ω * t
    let k₁s : V × V → ℝ := fun ij ↦ -a₁ ij.1 ij.2 * Real.sin β₁
    let k₂s : V × V × V → ℝ := fun ijp ↦ -a₂ ijp.1 ijp.2.1 ijp.2.2 * Real.sin β₂
    (∀ (t : ℝ) (i : V),
      fullAdaptiveKuramotoNodeRHS ω σ₁ σ₂ α₁ α₂ a₁ a₂ (fun _ ↦ s t) k₁s k₂s i = Ω) ∧
    (∀ (t : ℝ) (ij : V × V),
      kuramotoModelIWeightRHS ε₁ β₁ a₁ (fun _ ↦ s t) k₁s ij = 0) ∧
    (∀ (t : ℝ) (ijp : V × V × V),
      fullAdaptiveKuramotoWeight2RHS ε₂ β₂ a₂ (fun _ ↦ s t) k₂s ijp = 0) := by
  intro Ω s k₁s k₂s
  refine ⟨fun t i ↦ ?_, fun t ij ↦ ?_, fun t ijp ↦ ?_⟩
  · rw [fullAdaptiveKuramotoNodeRHS_def]
    simp only [sub_self, zero_add]
    have hsum1 : ∑ j, a₁ i j * k₁s (i, j) * Real.sin α₁ = -r₁ * Real.sin β₁ * Real.sin α₁ :=
      kuramoto_pairwise_sync_sum ha₁ hreg₁ α₁ β₁ i
    have hsum2 : ∑ j, ∑ p, a₂ i j p * k₂s (i, j, p) * Real.sin (2 * s t - s t - s t + α₂) =
        -(2 * r₂) * Real.sin β₂ * Real.sin α₂ := by
      have harg : 2 * s t - s t - s t + α₂ = α₂ := by ring
      have hterm : ∀ j p, a₂ i j p * k₂s (i, j, p) * Real.sin α₂ =
          (-Real.sin β₂ * Real.sin α₂) * a₂ i j p := fun j p ↦ by
        dsimp [k₂s]
        calc a₂ i j p * (-a₂ i j p * Real.sin β₂) * Real.sin α₂
            = -(a₂ i j p * a₂ i j p) * Real.sin β₂ * Real.sin α₂ := by ring
          _ = -a₂ i j p * Real.sin β₂ * Real.sin α₂ := by rw [ha₂.sq_eq]
          _ = (-Real.sin β₂ * Real.sin α₂) * a₂ i j p := by ring
      simp_rw [harg, hterm, ← Finset.mul_sum, hreg₂ i]
      ring
    rw [hsum1, hsum2]
    dsimp [Ω]
    rw [fullAdaptiveKuramotoSyncFreq_def]
    ring
  · rw [kuramotoModelIWeightRHS_def]
    dsimp [k₁s]
    simp only [sub_self, zero_add]
    ring
  · rw [fullAdaptiveKuramotoWeight2RHS_def]
    have harg : 2 * s t - s t - s t + β₂ = β₂ := by ring
    dsimp [k₂s]
    rw [harg]
    ring

/-- All-to-all transverse `3 × 3` stability matrix for the full adaptive higher-order Kuramoto
model at equal timescales `ε₁ = ε₂ = ε` (Section 3.1). -/
def fullAdaptiveKuramotoAllToAllMatrix (N σ₁ σ₂ ε α₁ α₂ β₁ β₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => σ₁ * Real.cos α₁ * Real.sin β₁ + 2 * (σ₂ / N) * (N - 1) * Real.cos α₂ * Real.sin β₂
    | 0, 1 => -(σ₁ / N) * Real.sin α₁
    | 0, 2 => -(σ₂ / N ^ 2) * Real.sin α₂
    | 1, 0 => -ε * N * Real.cos β₁
    | 1, 1 => -ε
    | 1, 2 => 0
    | 2, 0 => -2 * ε * N * (N - 1) * Real.cos β₂
    | 2, 1 => 0
    | 2, 2 => -ε

@[simp]
theorem fullAdaptiveKuramotoAllToAllMatrix_apply_00 (N σ₁ σ₂ ε α₁ α₂ β₁ β₂ : ℝ) :
    fullAdaptiveKuramotoAllToAllMatrix N σ₁ σ₂ ε α₁ α₂ β₁ β₂ 0 0 =
      σ₁ * Real.cos α₁ * Real.sin β₁ + 2 * (σ₂ / N) * (N - 1) * Real.cos α₂ * Real.sin β₂ := by
  rfl

@[simp]
theorem fullAdaptiveKuramotoAllToAllMatrix_apply_01 (N σ₁ σ₂ ε α₁ α₂ β₁ β₂ : ℝ) :
    fullAdaptiveKuramotoAllToAllMatrix N σ₁ σ₂ ε α₁ α₂ β₁ β₂ 0 1 = -(σ₁ / N) * Real.sin α₁ := by
  rfl

@[simp]
theorem fullAdaptiveKuramotoAllToAllMatrix_apply_02 (N σ₁ σ₂ ε α₁ α₂ β₁ β₂ : ℝ) :
    fullAdaptiveKuramotoAllToAllMatrix N σ₁ σ₂ ε α₁ α₂ β₁ β₂ 0 2 = -(σ₂ / N ^ 2) * Real.sin α₂ := by
  rfl

@[simp]
theorem fullAdaptiveKuramotoAllToAllMatrix_apply_10 (N σ₁ σ₂ ε α₁ α₂ β₁ β₂ : ℝ) :
    fullAdaptiveKuramotoAllToAllMatrix N σ₁ σ₂ ε α₁ α₂ β₁ β₂ 1 0 = -ε * N * Real.cos β₁ := by
  rfl

@[simp]
theorem fullAdaptiveKuramotoAllToAllMatrix_apply_11 (N σ₁ σ₂ ε α₁ α₂ β₁ β₂ : ℝ) :
    fullAdaptiveKuramotoAllToAllMatrix N σ₁ σ₂ ε α₁ α₂ β₁ β₂ 1 1 = -ε := by
  rfl

@[simp]
theorem fullAdaptiveKuramotoAllToAllMatrix_apply_12 (N σ₁ σ₂ ε α₁ α₂ β₁ β₂ : ℝ) :
    fullAdaptiveKuramotoAllToAllMatrix N σ₁ σ₂ ε α₁ α₂ β₁ β₂ 1 2 = 0 := by
  rfl

@[simp]
theorem fullAdaptiveKuramotoAllToAllMatrix_apply_20 (N σ₁ σ₂ ε α₁ α₂ β₁ β₂ : ℝ) :
    fullAdaptiveKuramotoAllToAllMatrix N σ₁ σ₂ ε α₁ α₂ β₁ β₂ 2 0 =
      -2 * ε * N * (N - 1) * Real.cos β₂ := by
  rfl

@[simp]
theorem fullAdaptiveKuramotoAllToAllMatrix_apply_21 (N σ₁ σ₂ ε α₁ α₂ β₁ β₂ : ℝ) :
    fullAdaptiveKuramotoAllToAllMatrix N σ₁ σ₂ ε α₁ α₂ β₁ β₂ 2 1 = 0 := by
  rfl

@[simp]
theorem fullAdaptiveKuramotoAllToAllMatrix_apply_22 (N σ₁ σ₂ ε α₁ α₂ β₁ β₂ : ℝ) :
    fullAdaptiveKuramotoAllToAllMatrix N σ₁ σ₂ ε α₁ α₂ β₁ β₂ 2 2 = -ε := by
  rfl

/-- Cubic characteristic polynomial `λ^3 + a₁ λ^2 + a₂ λ + a₃` of the all-to-all full adaptive
higher-order Kuramoto model (`N ≠ 0`). -/
theorem fullAdaptiveKuramotoAllToAllMatrix_charpoly {N : ℝ} (hN : N ≠ 0)
    (σ₁ σ₂ ε α₁ α₂ β₁ β₂ : ℝ) :
    let m₀ := σ₁ * Real.cos α₁ * Real.sin β₁ +
      2 * (σ₂ / N) * (N - 1) * Real.cos α₂ * Real.sin β₂
    let a₁ := 2 * ε - m₀
    let a₂ := ε ^ 2 - 2 * ε * m₀ - ε * σ₁ * Real.sin α₁ * Real.cos β₁ -
      2 * ε * (σ₂ / N) * (N - 1) * Real.sin α₂ * Real.cos β₂
    let a₃ := -ε ^ 2 * (σ₁ * Real.sin (α₁ + β₁) +
      2 * (σ₂ / N) * (N - 1) * Real.sin (α₂ + β₂))
    (fullAdaptiveKuramotoAllToAllMatrix N σ₁ σ₂ ε α₁ α₂ β₁ β₂).charpoly =
      X ^ 3 + C a₁ * X ^ 2 + C a₂ * X + C a₃ := by
  intro m₀ a₁ a₂ a₃
  rw [Matrix.charpoly_fin_three_eq]
  simp only [Matrix.trace_fin_three, Matrix.det_fin_three,
    fullAdaptiveKuramotoAllToAllMatrix_apply_00, fullAdaptiveKuramotoAllToAllMatrix_apply_01,
    fullAdaptiveKuramotoAllToAllMatrix_apply_02, fullAdaptiveKuramotoAllToAllMatrix_apply_10,
    fullAdaptiveKuramotoAllToAllMatrix_apply_11, fullAdaptiveKuramotoAllToAllMatrix_apply_12,
    fullAdaptiveKuramotoAllToAllMatrix_apply_20, fullAdaptiveKuramotoAllToAllMatrix_apply_21,
    fullAdaptiveKuramotoAllToAllMatrix_apply_22]
  have htr : -(m₀ + -ε + -ε) = a₁ := by dsimp [a₁]; ring
  have hpm : (m₀ * -ε - -(σ₁ / N) * Real.sin α₁ * (-ε * N * Real.cos β₁)) +
      (m₀ * -ε - -(σ₂ / N ^ 2) * Real.sin α₂ * (-2 * ε * N * (N - 1) * Real.cos β₂)) +
      (-ε * -ε - 0 * 0) = a₂ := by
    dsimp [a₂]
    have hc1 : (σ₁ / N) * Real.sin α₁ * (ε * N * Real.cos β₁) =
        ε * σ₁ * Real.sin α₁ * Real.cos β₁ := by field_simp [hN]
    have hc2 : (σ₂ / N ^ 2) * Real.sin α₂ * (2 * ε * N * (N - 1) * Real.cos β₂) =
        2 * ε * (σ₂ / N) * (N - 1) * Real.sin α₂ * Real.cos β₂ := by field_simp [hN]
    linear_combination -hc1 -hc2
  rw [sub_eq_add_neg (X ^ 3), ← neg_mul, ← map_neg, htr, hpm, sub_eq_add_neg _ (C _), ← map_neg]
  congr 1
  apply congr_arg C
  dsimp [a₃, m₀]
  rw [Real.sin_add, Real.sin_add]
  have hc1 : (σ₁ / N) * Real.sin α₁ * (ε * N * Real.cos β₁) * ε =
      ε ^ 2 * σ₁ * Real.sin α₁ * Real.cos β₁ := by field_simp [hN]
  have hc2 : (σ₂ / N ^ 2) * Real.sin α₂ * ε * (2 * ε * N * (N - 1) * Real.cos β₂) =
      ε ^ 2 * (2 * (σ₂ / N) * (N - 1) * Real.sin α₂ * Real.cos β₂) := by field_simp [hN]
  linear_combination -hc1 - hc2

/-- Exact Routh–Hurwitz necessary and sufficient criterion for Hurwitz stability of the
all-to-all full adaptive higher-order Kuramoto model (`N ≠ 0`). -/
theorem fullAdaptiveKuramotoAllToAllMatrix_isHurwitzStable_iff {N : ℝ} (hN : N ≠ 0)
    (σ₁ σ₂ ε α₁ α₂ β₁ β₂ : ℝ) :
    let m₀ := σ₁ * Real.cos α₁ * Real.sin β₁ +
      2 * (σ₂ / N) * (N - 1) * Real.cos α₂ * Real.sin β₂
    let a₁ := 2 * ε - m₀
    let a₂ := ε ^ 2 - 2 * ε * m₀ - ε * σ₁ * Real.sin α₁ * Real.cos β₁ -
      2 * ε * (σ₂ / N) * (N - 1) * Real.sin α₂ * Real.cos β₂
    let a₃ := -ε ^ 2 * (σ₁ * Real.sin (α₁ + β₁) +
      2 * (σ₂ / N) * (N - 1) * Real.sin (α₂ + β₂))
    (fullAdaptiveKuramotoAllToAllMatrix N σ₁ σ₂ ε α₁ α₂ β₁ β₂).IsHurwitzStable ↔
      0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ a₃ < a₁ * a₂ := by
  intro m₀ a₁ a₂ a₃
  exact Matrix.isHurwitzStable_fin_three_iff_of_charpoly
    (fullAdaptiveKuramotoAllToAllMatrix_charpoly hN σ₁ σ₂ ε α₁ α₂ β₁ β₂)

/-- Noninvasive Kuramoto specialization (`α₁ = α₂ = 0`, Appendix A.2): the transverse mode
matrix is lower-triangular with diagonal `(σ₁ * sin β₁ + 2 * (σ₂ / N) * (N - 1) * sin β₂, -ε, -ε)`,
so Hurwitz stability holds iff `ε > 0` and
`σ₁ * sin β₁ + 2 * (σ₂ / N) * (N - 1) * sin β₂ < 0`. -/
theorem fullAdaptiveKuramotoNoninvasive_isHurwitzStable_iff (N σ₁ σ₂ ε β₁ β₂ : ℝ) :
    (fullAdaptiveKuramotoAllToAllMatrix N σ₁ σ₂ ε 0 0 β₁ β₂).IsHurwitzStable ↔
      0 < ε ∧ σ₁ * Real.sin β₁ + 2 * (σ₂ / N) * (N - 1) * Real.sin β₂ < 0 := by
  rw [Matrix.isHurwitzStable_fin_three_iff_entries]
  simp only [Matrix.trace_fin_three, Matrix.det_fin_three,
    fullAdaptiveKuramotoAllToAllMatrix_apply_00, fullAdaptiveKuramotoAllToAllMatrix_apply_01,
    fullAdaptiveKuramotoAllToAllMatrix_apply_02, fullAdaptiveKuramotoAllToAllMatrix_apply_10,
    fullAdaptiveKuramotoAllToAllMatrix_apply_11, fullAdaptiveKuramotoAllToAllMatrix_apply_12,
    fullAdaptiveKuramotoAllToAllMatrix_apply_20, fullAdaptiveKuramotoAllToAllMatrix_apply_21,
    fullAdaptiveKuramotoAllToAllMatrix_apply_22, Real.sin_zero, Real.cos_zero, mul_one, mul_zero]
  set m₀ := σ₁ * Real.sin β₁ + 2 * (σ₂ / N) * (N - 1) * Real.sin β₂
  constructor
  · rintro ⟨htr, _, hdet, hprod⟩
    have hm₀ : m₀ < 0 := by
      have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
      nlinarith
    have hε : 0 < ε := by
      have hne : ε - m₀ ≠ 0 := by
        intro heq
        have : ε = m₀ := sub_eq_zero.mp heq
        linarith
      have hsq : 0 < (ε - m₀) ^ 2 := sq_pos_of_ne_zero hne
      have hfac : 0 < 2 * ε * (ε - m₀) ^ 2 := by linarith
      nlinarith
    exact ⟨hε, hm₀⟩
  · rintro ⟨hε, hm₀⟩
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    refine ⟨by linarith, by nlinarith, by nlinarith, ?_⟩
    have hsq : 0 < (ε - m₀) ^ 2 := sq_pos_of_pos (by linarith)
    have hfac : 0 < 2 * ε * (ε - m₀) ^ 2 := mul_pos (by linarith) hsq
    linarith

end FullAdaptiveKuramoto

end

end Papers.arxiv_2408_12235
