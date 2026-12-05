module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mikhail Moklyachuk, "Prediction
   problem for continuous time stochastic processes with periodically correlated increments
   observed with noise", arXiv:2401.08642v1, https://arxiv.org/abs/2401.08642. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08642.MinimaxDefs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Minimax-Robust Prediction in Spectral Density Classes `D_0^k × D_{1δ}^k`

Formalizes Section 5.1 (`\label{set1_e_n_c}`, `main.tex` L1426–1796) of Maksym Luz and Mikhail
Moklyachuk, *Prediction problem for continuous time stochastic processes with periodically
correlated increments observed with noise*, `arXiv:2401.08642v1`, under standard Lean axioms.

## Main declarations

- **Spectral density classes**: `classD0_1`, `classD0_2`, `classD0_3`, `classD0_4`,
  `classD1Delta_1`, `classD1Delta_2`, `classD1Delta_3`, `classD1Delta_4`, with `_def` and `@[simp]`
  `mem_*_iff` APIs.
- **KKT optimality lemmas & transpose-repaired equivalences**: `optimality_D0_1`..`optimality_D0_4`,
  `optimality_D1Delta_1`..`optimality_D1Delta_4`, `loewnerLe_rankOne_unfactored_iff`,
  `loewnerLe_rankOne_unfactored_smul_iff`, `eq_rankOne_unfactored_iff`,
  `comp_eq_zero_rankOne_unfactored_iff`.

The unfactored Theorem 5.1 (`theorem_5_1_unfactored_D0_D1Delta_k1`..`_k4`), Section 5.1
counterexamples (`cex_*`), and `HVec (Fin 2)` witness live in `MinimaxTheorem51.lean`,
`MinimaxCounterexamples.lean`, and `MinimaxWitnessD0D1.lean`.

## Source correspondence

Cites `main.tex` (`arXiv:2401.08642v1`): Section 5.1
(`\label{set1_e_n_c}`, L1426–1630): definitions of `D_0^k` and `D_{1δ}^k` (L1433–1466) and
unfactored KKT optimality relations `\eqref{eq_4_1f_e_n_c}`–`\eqref{eq_5_4c_e_n_c}` (L1478–1629).

Note: In `main.tex` L1478–1768, the printed optimality equations omit the transpose `^\top` on
`p⁰(λ) = f⁰(λ) + λ^{2d} g⁰(λ)` in the unfactored equations and on `B₁, B₂` in the factored fourth
class, and write rank-one outer products equal to scalar identity multiples in the second class;
each discrepancy is formally demonstrated by an explicit counterexample on `HVec (Fin 2)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08642

open MeasureTheory Complex Filter InnerProductSpace
open scoped ComplexConjugate Topology ENNReal

/-! ### 1. Spectral Density Classes `D_0^k` and `D_{1δ}^k` (`k = 1, 2, 3, 4`) -/

/-- Spectral density class `D_0^1`: positive a.e. densities whose weighted integral equals `P`. -/
def classD0_1 {ι : Type*} (d τ : ℕ) (P : HOp ι) : Set (ℝ → HOp ι) :=
  {f | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (f ω).IsPositive) ∧
    IntervalIntegrable (fun ω ↦ (incWeight d τ ω : ℂ) • f ω) volume (-Real.pi) Real.pi ∧
    (2 * Real.pi : ℂ)⁻¹ • ∫ ω in (-Real.pi)..Real.pi, (incWeight d τ ω : ℂ) • f ω = P}

theorem classD0_1_def {ι : Type*} (d τ : ℕ) (P : HOp ι) :
    classD0_1 d τ P = {f | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (f ω).IsPositive) ∧
      IntervalIntegrable (fun ω ↦ (incWeight d τ ω : ℂ) • f ω) volume (-Real.pi) Real.pi ∧
      (2 * Real.pi : ℂ)⁻¹ • ∫ ω in (-Real.pi)..Real.pi, (incWeight d τ ω : ℂ) • f ω = P} := by rfl

@[simp] theorem mem_classD0_1_iff {ι : Type*} {d τ : ℕ} {P : HOp ι} {f : ℝ → HOp ι} :
    f ∈ classD0_1 d τ P ↔
      (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (f ω).IsPositive) ∧
      IntervalIntegrable (fun ω ↦ (incWeight d τ ω : ℂ) • f ω) volume (-Real.pi) Real.pi ∧
      (2 * Real.pi : ℂ)⁻¹ • ∫ ω in (-Real.pi)..Real.pi, (incWeight d τ ω : ℂ) • f ω = P := by rfl

/-- Spectral density class `D_0^2`: positive finite-trace densities with weighted trace integral
equal to `p`. -/
def classD0_2 {ι : Type*} (d τ : ℕ) (p : ℝ) : Set (ℝ → HOp ι) :=
  {f | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ HasFiniteTrace (f ω)) ∧
    IntervalIntegrable (fun ω ↦ incWeight d τ ω * opTrace (f ω)) volume (-Real.pi) Real.pi ∧
    (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * opTrace (f ω) = p}

theorem classD0_2_def {ι : Type*} (d τ : ℕ) (p : ℝ) :
    classD0_2 (ι := ι) d τ p = {f | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (f ω).IsPositive ∧ HasFiniteTrace (f ω)) ∧
      IntervalIntegrable (fun ω ↦ incWeight d τ ω * opTrace (f ω)) volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * opTrace (f ω) = p} := by rfl

@[simp] theorem mem_classD0_2_iff {ι : Type*} {d τ : ℕ} {p : ℝ} {f : ℝ → HOp ι} :
    f ∈ classD0_2 d τ p ↔ (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (f ω).IsPositive ∧ HasFiniteTrace (f ω)) ∧
      IntervalIntegrable (fun ω ↦ incWeight d τ ω * opTrace (f ω)) volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * opTrace (f ω) = p := by rfl

/-- Spectral density class `D_0^3`: positive densities with weighted diagonal entry integrals
equal to `p k`. -/
def classD0_3 {ι : Type*} (d τ : ℕ) (p : ι → ℝ) : Set (ℝ → HOp ι) :=
  {f | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (f ω).IsPositive) ∧
    (∀ k : ι, IntervalIntegrable (fun ω ↦ incWeight d τ ω * (opEntry (f ω) k k).re)
      volume (-Real.pi) Real.pi) ∧
    ∀ k : ι, (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * (opEntry (f ω) k k).re = p k}

theorem classD0_3_def {ι : Type*} (d τ : ℕ) (p : ι → ℝ) :
    classD0_3 d τ p = {f | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (f ω).IsPositive) ∧
      (∀ k : ι, IntervalIntegrable (fun ω ↦ incWeight d τ ω * (opEntry (f ω) k k).re)
        volume (-Real.pi) Real.pi) ∧
      ∀ k : ι, (2 * Real.pi)⁻¹ *
        ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * (opEntry (f ω) k k).re = p k} := by rfl

@[simp] theorem mem_classD0_3_iff {ι : Type*} {d τ : ℕ} {p : ι → ℝ} {f : ℝ → HOp ι} :
    f ∈ classD0_3 d τ p ↔ (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (f ω).IsPositive) ∧
      (∀ k : ι, IntervalIntegrable (fun ω ↦ incWeight d τ ω * (opEntry (f ω) k k).re)
        volume (-Real.pi) Real.pi) ∧
      ∀ k : ι, (2 * Real.pi)⁻¹ *
        ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * (opEntry (f ω) k k).re = p k := by rfl

/-- Spectral density class `D_0^4`: positive finite-trace densities with weighted `opInner B₁`
integral equal to `p`. -/
def classD0_4 {ι : Type*} (d τ : ℕ) (B₁ : HOp ι) (p : ℝ) : Set (ℝ → HOp ι) :=
  {f | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ HasFiniteTrace (f ω)) ∧
    IntervalIntegrable (fun ω ↦ incWeight d τ ω * opInner B₁ (f ω)) volume (-Real.pi) Real.pi ∧
    (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * opInner B₁ (f ω) = p}

theorem classD0_4_def {ι : Type*} (d τ : ℕ) (B₁ : HOp ι) (p : ℝ) :
    classD0_4 d τ B₁ p = {f | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (f ω).IsPositive ∧ HasFiniteTrace (f ω)) ∧
      IntervalIntegrable (fun ω ↦ incWeight d τ ω * opInner B₁ (f ω))
        volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
        incWeight d τ ω * opInner B₁ (f ω) = p} := by rfl

@[simp] theorem mem_classD0_4_iff {ι : Type*} {d τ : ℕ} {B₁ : HOp ι} {p : ℝ} {f : ℝ → HOp ι} :
    f ∈ classD0_4 d τ B₁ p ↔ (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (f ω).IsPositive ∧ HasFiniteTrace (f ω)) ∧
      IntervalIntegrable (fun ω ↦ incWeight d τ ω * opInner B₁ (f ω))
        volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
        incWeight d τ ω * opInner B₁ (f ω) = p := by rfl

/-- Spectral density class `D_{1δ}^1`: entrywise `L¹`-neighborhood of `g₁` with radii `δ i j`. -/
def classD1Delta_1 {ι : Type*} (g₁ : ℝ → HOp ι) (δ : ι → ι → ℝ) : Set (ℝ → HOp ι) :=
  {g | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (g ω).IsPositive) ∧
    (∀ i j : ι, IntervalIntegrable (fun ω ↦ ‖opEntry (g ω - g₁ ω) i j‖)
      volume (-Real.pi) Real.pi) ∧
    ∀ i j : ι, (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, ‖opEntry (g ω - g₁ ω) i j‖ ≤ δ i j}

theorem classD1Delta_1_def {ι : Type*} (g₁ : ℝ → HOp ι) (δ : ι → ι → ℝ) :
    classD1Delta_1 g₁ δ = {g | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (g ω).IsPositive) ∧
      (∀ i j : ι, IntervalIntegrable (fun ω ↦ ‖opEntry (g ω - g₁ ω) i j‖)
        volume (-Real.pi) Real.pi) ∧
      ∀ i j : ι, (2 * Real.pi)⁻¹ *
        ∫ ω in (-Real.pi)..Real.pi, ‖opEntry (g ω - g₁ ω) i j‖ ≤ δ i j} := by rfl

@[simp] theorem mem_classD1Delta_1_iff {ι : Type*} {g₁ : ℝ → HOp ι} {δ : ι → ι → ℝ}
    {g : ℝ → HOp ι} :
    g ∈ classD1Delta_1 g₁ δ ↔ (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (g ω).IsPositive) ∧
      (∀ i j : ι, IntervalIntegrable (fun ω ↦ ‖opEntry (g ω - g₁ ω) i j‖)
        volume (-Real.pi) Real.pi) ∧
      ∀ i j : ι, (2 * Real.pi)⁻¹ *
        ∫ ω in (-Real.pi)..Real.pi, ‖opEntry (g ω - g₁ ω) i j‖ ≤ δ i j := by rfl

/-- Spectral density class `D_{1δ}^2`: trace-`L¹`-neighborhood of `g₁` with radius `δ`. -/
def classD1Delta_2 {ι : Type*} (g₁ : ℝ → HOp ι) (δ : ℝ) : Set (ℝ → HOp ι) :=
  {g | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (g ω).IsPositive ∧ HasFiniteTrace (g ω)) ∧
    IntervalIntegrable (fun ω ↦ |opTrace (g ω - g₁ ω)|) volume (-Real.pi) Real.pi ∧
    (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, |opTrace (g ω - g₁ ω)| ≤ δ}

theorem classD1Delta_2_def {ι : Type*} (g₁ : ℝ → HOp ι) (δ : ℝ) :
    classD1Delta_2 g₁ δ = {g | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (g ω).IsPositive ∧ HasFiniteTrace (g ω)) ∧
      IntervalIntegrable (fun ω ↦ |opTrace (g ω - g₁ ω)|) volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, |opTrace (g ω - g₁ ω)| ≤ δ} := by rfl

@[simp] theorem mem_classD1Delta_2_iff {ι : Type*} {g₁ : ℝ → HOp ι} {δ : ℝ} {g : ℝ → HOp ι} :
    g ∈ classD1Delta_2 g₁ δ ↔ (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (g ω).IsPositive ∧ HasFiniteTrace (g ω)) ∧
      IntervalIntegrable (fun ω ↦ |opTrace (g ω - g₁ ω)|) volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, |opTrace (g ω - g₁ ω)| ≤ δ := by rfl

/-- Spectral density class `D_{1δ}^3`: diagonal-`L¹`-neighborhood of `g₁` with radii `δ k`. -/
def classD1Delta_3 {ι : Type*} (g₁ : ℝ → HOp ι) (δ : ι → ℝ) : Set (ℝ → HOp ι) :=
  {g | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (g ω).IsPositive) ∧
    (∀ k : ι, IntervalIntegrable (fun ω ↦ |(opEntry (g ω - g₁ ω) k k).re|)
      volume (-Real.pi) Real.pi) ∧
    ∀ k : ι, (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, |(opEntry (g ω - g₁ ω) k k).re| ≤ δ k}

theorem classD1Delta_3_def {ι : Type*} (g₁ : ℝ → HOp ι) (δ : ι → ℝ) :
    classD1Delta_3 g₁ δ = {g | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (g ω).IsPositive) ∧
      (∀ k : ι, IntervalIntegrable (fun ω ↦ |(opEntry (g ω - g₁ ω) k k).re|)
        volume (-Real.pi) Real.pi) ∧
      ∀ k : ι, (2 * Real.pi)⁻¹ *
        ∫ ω in (-Real.pi)..Real.pi, |(opEntry (g ω - g₁ ω) k k).re| ≤ δ k} := by rfl

@[simp] theorem mem_classD1Delta_3_iff {ι : Type*} {g₁ : ℝ → HOp ι} {δ : ι → ℝ} {g : ℝ → HOp ι} :
    g ∈ classD1Delta_3 g₁ δ ↔ (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (g ω).IsPositive) ∧
      (∀ k : ι, IntervalIntegrable (fun ω ↦ |(opEntry (g ω - g₁ ω) k k).re|)
        volume (-Real.pi) Real.pi) ∧
      ∀ k : ι, (2 * Real.pi)⁻¹ *
        ∫ ω in (-Real.pi)..Real.pi, |(opEntry (g ω - g₁ ω) k k).re| ≤ δ k := by rfl

/-- Spectral density class `D_{1δ}^4`: `B₂`-weighted `L¹`-neighborhood of `g₁` with radius `δ`. -/
def classD1Delta_4 {ι : Type*} (g₁ : ℝ → HOp ι) (B₂ : HOp ι) (δ : ℝ) : Set (ℝ → HOp ι) :=
  {g | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (g ω).IsPositive ∧ HasFiniteTrace (g ω)) ∧
    IntervalIntegrable (fun ω ↦ |opInner B₂ (g ω - g₁ ω)|) volume (-Real.pi) Real.pi ∧
    (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, |opInner B₂ (g ω - g₁ ω)| ≤ δ}

theorem classD1Delta_4_def {ι : Type*} (g₁ : ℝ → HOp ι) (B₂ : HOp ι) (δ : ℝ) :
    classD1Delta_4 g₁ B₂ δ = {g | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (g ω).IsPositive ∧ HasFiniteTrace (g ω)) ∧
      IntervalIntegrable (fun ω ↦ |opInner B₂ (g ω - g₁ ω)|) volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, |opInner B₂ (g ω - g₁ ω)| ≤ δ} := by rfl

@[simp] theorem mem_classD1Delta_4_iff {ι : Type*} {g₁ : ℝ → HOp ι} {B₂ : HOp ι} {δ : ℝ}
    {g : ℝ → HOp ι} :
    g ∈ classD1Delta_4 g₁ B₂ δ ↔ (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (g ω).IsPositive ∧ HasFiniteTrace (g ω)) ∧
      IntervalIntegrable (fun ω ↦ |opInner B₂ (g ω - g₁ ω)|) volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, |opInner B₂ (g ω - g₁ ω)| ≤ δ := by rfl

/-! ### 2. Loewner, Rank-One, Diagonal, and Transpose-Repaired KKT Helpers -/

section KKTHelpers

private abbrev Iocπ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
private abbrev IIπ (φ : ℝ → ℝ) : Prop := IntervalIntegrable φ volume (-Real.pi) Real.pi
private lemma neg_pi_le_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
private lemma clm_comp_one {ι : Type*} (M : HOp ι) : M ∘L 1 = M := by ext1 v; simp
private lemma clm_one_comp {ι : Type*} (M : HOp ι) : 1 ∘L M = M := by ext1 v; simp

private lemma re_inner_rankOne_diff {ι : Type*} (v w x : HVec ι) :
    (inner ℂ x ((rankOne ℂ w w - rankOne ℂ v v) x)).re =
      ‖inner ℂ w x‖ ^ 2 - ‖inner ℂ v x‖ ^ 2 := by
  have h1 : ∀ u : HVec ι, inner ℂ x (rankOne ℂ u u x) = ((‖inner ℂ u x‖ ^ 2 : ℝ) : ℂ) := fun u ↦ by
    rw [rankOne_apply, inner_smul_right, ← inner_conj_symm x u, mul_conj, normSq_eq_norm_sq,
      ofReal_pow]
  rw [sub_apply, inner_sub_right, h1 w, h1 v, sub_re, ofReal_re, ofReal_re]

private lemma loewnerLe_rankOne_vec {ι : Type*} {v w : HVec ι}
    (h : LoewnerLe (rankOne ℂ v v) (rankOne ℂ w w)) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ v = c • w := by
  have hle : ∀ x : HVec ι, ‖inner ℂ v x‖ ^ 2 ≤ ‖inner ℂ w x‖ ^ 2 := fun x ↦ by
    have hp := (loewnerLe_iff.mp h).re_inner_nonneg_right x
    rw [RCLike.re_to_complex, re_inner_rankOne_diff] at hp; linarith
  by_cases hw : w = 0
  · subst hw
    have hv0 : ‖inner ℂ v v‖ ^ 2 ≤ 0 := by simpa using hle v
    have hre : ‖v‖ ^ 2 = (inner ℂ v v).re := norm_sq_eq_re_inner (𝕜 := ℂ) v
    have h0 : ‖inner ℂ v v‖ = 0 := by nlinarith [sq_nonneg ‖inner ℂ v v‖]
    exact ⟨0, by norm_num, by
      rw [zero_smul]
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg v, re_le_norm (inner ℂ v v)])⟩
  · have hw2 : (‖w‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have hww : inner ℂ w w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    let c : ℂ := inner ℂ w v / ((‖w‖ ^ 2 : ℝ) : ℂ)
    have hwz : inner ℂ w (v - c • w) = 0 := by
      dsimp [c]; rw [inner_sub_right, inner_smul_right, hww,
        div_mul_cancel₀ _ (ofReal_ne_zero.mpr hw2), sub_self]
    have hvz : inner ℂ v (v - c • w) = 0 := by
      have h0 : ‖inner ℂ v (v - c • w)‖ ^ 2 ≤ ‖inner ℂ w (v - c • w)‖ ^ 2 := hle _
      rw [hwz, norm_zero, zero_pow two_ne_zero] at h0
      exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖inner ℂ v (v - c • w)‖])
    have hv_eq : v = c • w := sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, inner_sub_left, inner_smul_left,
        hvz, hwz]; simp
    have hcw := hv_eq ▸ hle w
    rw [inner_smul_left, hww, norm_mul, starRingEnd_apply, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg ‖w‖), mul_pow] at hcw
    have hc2 : ‖c‖ ^ 2 ≤ 1 := by nlinarith [sq_pos_of_ne_zero hw2, sq_nonneg (‖w‖ ^ 2)]
    exact ⟨c, by nlinarith [norm_nonneg c], hv_eq⟩

/-- Rank-one Loewner domination `v ⊗ v ≤ w ⊗ w` implies quadratic-form domination for every
positive operator `M`, without requiring `HasFiniteTrace M`. -/
theorem loewnerLe_rankOne_re_inner_le {ι : Type*} {v w : HVec ι} {M : HOp ι}
    (h : LoewnerLe (rankOne ℂ v v) (rankOne ℂ w w)) (hM : M.IsPositive) :
    (inner ℂ v (M v)).re ≤ (inner ℂ w (M w)).re := by
  obtain ⟨c, hc, rfl⟩ := loewnerLe_rankOne_vec h
  have hin : inner ℂ (c • w) (M (c • w)) = ((‖c‖ ^ 2 : ℝ) : ℂ) * inner ℂ w (M w) := by
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm (starRingEnd ℂ c) c,
      mul_conj, normSq_eq_norm_sq, ofReal_pow]
  have hw := hM.re_inner_nonneg_right w
  rw [RCLike.re_to_complex] at hw; rw [hin, re_ofReal_mul]
  nlinarith [show ‖c‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg c]]

/-- Complementary slackness `(w ⊗ w - v ⊗ v) ∘L M = 0` under `v ⊗ v ≤ w ⊗ w` yields quadratic
equality `(inner ℂ v (M v)).re = (inner ℂ w (M w)).re`. -/
theorem loewnerLe_rankOne_re_inner_eq {ι : Type*} {v w : HVec ι} {M : HOp ι}
    (h : LoewnerLe (rankOne ℂ v v) (rankOne ℂ w w))
    (hcs : (rankOne ℂ w w - rankOne ℂ v v) ∘L M = 0) :
    (inner ℂ v (M v)).re = (inner ℂ w (M w)).re := by
  obtain ⟨c, _, rfl⟩ := loewnerLe_rankOne_vec h
  by_cases hw : w = 0
  · subst hw; simp
  · have hrank : rankOne ℂ (c • w) (c • w) = ((‖c‖ ^ 2 : ℝ) : ℂ) • rankOne ℂ w w := by
      ext1 x; rw [rankOne_apply, smul_apply, rankOne_apply, inner_smul_left, smul_smul, smul_smul]
      congr 1; rw [mul_right_comm, mul_comm _ c, mul_conj, normSq_eq_norm_sq, ofReal_pow]
    have h0 := congrArg (fun T : HOp ι ↦ inner ℂ w (T w)) hcs
    simp only [zero_apply, ContinuousLinearMap.comp_apply, sub_apply, hrank, smul_apply,
      rankOne_apply, inner_zero_right, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K] at h0
    have hprod : ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) * inner ℂ w (M w) = 0 := by
      push_cast; rw [show ((1 : ℂ) - (‖c‖ : ℂ) ^ 2) * (‖w‖ : ℂ) ^ 2 * inner ℂ w (M w) =
        inner ℂ w (M w) * (‖w‖ : ℂ) ^ 2 - (‖c‖ : ℂ) ^ 2 * (inner ℂ w (M w) * (‖w‖ : ℂ) ^ 2)
        by ring]
      simpa [ofReal_pow] using h0
    have hw2 : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))
    rcases mul_eq_zero.mp hprod with h1 | hmw
    · have hceq := (sub_eq_zero.mp (ofReal_injective ((mul_eq_zero.mp h1).resolve_right hw2))).symm
      rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
        mul_comm (starRingEnd ℂ c) c, mul_conj, normSq_eq_norm_sq, hceq, ofReal_one, one_mul]
    · rw [map_smul, inner_smul_left, inner_smul_right, hmw]; simp

/-- Matrix entry of a rank-one operator `rankOne ℂ u v`. -/
@[simp] theorem opEntry_rankOne {ι : Type*} (u v : HVec ι) (i j : ι) :
    opEntry (rankOne ℂ u v) i j = u i * star (v j) := by
  rw [opEntry_def, rankOne_apply, inner_smul_right, inner_stdBasis_left, inner_stdBasis_right,
    mul_comm]

/-- Matrix entry of `rankOne ℂ (conjVec u) (conjVec u)`. -/
theorem opEntry_rankOne_conjVec {ι : Type*} (u : HVec ι) (i j : ι) :
    opEntry (rankOne ℂ (conjVec u) (conjVec u)) i j = star (u i) * u j := by
  simp [opEntry_rankOne]

private lemma finset_sum_stdBasis_apply {ι : Type*} [DecidableEq ι] (F : Finset ι)
    (f : ι → ℂ) (k : ι) : (∑ i ∈ F, f i • stdBasis i) k = if k ∈ F then f k else 0 := by
  rw [← inner_stdBasis_left k, inner_sum]
  have hterm : ∀ i ∈ F, inner ℂ (stdBasis k) (f i • stdBasis i) =
      if i = k then f i else 0 := fun i _ ↦ by
    rw [inner_smul_right, inner_stdBasis_stdBasis]; by_cases h : i = k <;> simp [h, Ne.symm]
  rw [Finset.sum_congr rfl hterm]; split_ifs with hk <;> simp [hk]

private lemma tendsto_finset_sum_stdBasis {ι : Type*} (x : HVec ι) :
    Tendsto (fun F : Finset ι ↦ ∑ i ∈ F, x i • stdBasis i) atTop (𝓝 x) := by
  classical
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hsum : Summable fun i : ι ↦ ‖x i‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp x).summable hp
  have htend : Tendsto (fun F : Finset ι ↦ (∑' i, ‖x i‖ ^ 2) - ∑ i ∈ F, ‖x i‖ ^ 2)
      atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := ∑' i, ‖x i‖ ^ 2)).sub hsum.hasSum; rwa [sub_self] at hsub
  rw [Metric.tendsto_nhds] at htend ⊢; intro ε hε
  filter_upwards [htend (ε ^ 2) (sq_pos_of_pos hε)] with F hF
  have hdiff : ∀ k : ι, (x - ∑ i ∈ F, x i • stdBasis i) k = if k ∈ F then 0 else x k := fun k ↦ by
    change x k - (∑ i ∈ F, x i • stdBasis i) k = _
    rw [finset_sum_stdBasis_apply]; split_ifs <;> simp
  have hnorm_sq : ‖x - ∑ i ∈ F, x i • stdBasis i‖ ^ 2 =
      (∑' i, ‖x i‖ ^ 2) - ∑ i ∈ F, ‖x i‖ ^ 2 := by
    have h1 : ‖x - ∑ i ∈ F, x i • stdBasis i‖ ^ 2 = ∑' k, if k ∈ F then 0 else ‖x k‖ ^ 2 := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two, hdiff, apply_ite norm] using
        lp.norm_rpow_eq_tsum hp (x - ∑ i ∈ F, x i • stdBasis i)
    have hsub : Summable fun k : ι ↦ if k ∈ F then (0 : ℝ) else ‖x k‖ ^ 2 :=
      hsum.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ by split_ifs <;> simp)
    have hadd := (summable_of_ne_finset_zero (f := fun k ↦ if k ∈ F then ‖x k‖ ^ 2 else 0)
      (s := F) fun k hk ↦ by simp [hk]).tsum_add hsub
    have heq1 : (∑' k, (if k ∈ F then ‖x k‖ ^ 2 else 0)) = ∑ k ∈ F, ‖x k‖ ^ 2 :=
      (tsum_eq_sum fun k hk ↦ by simp [hk]).trans (Finset.sum_congr rfl fun k hk ↦ by simp [hk])
    have heq2 : (∑' k, ((if k ∈ F then ‖x k‖ ^ 2 else 0) +
        if k ∈ F then 0 else ‖x k‖ ^ 2)) = ∑' k, ‖x k‖ ^ 2 :=
      tsum_congr fun k ↦ by split_ifs <;> simp
    linarith [h1, hadd, heq1, heq2]
  rw [dist_comm, dist_eq_norm]; rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (by rw [← hnorm_sq]; exact sq_nonneg _), ← hnorm_sq] at hF
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hF

/-- Infinite-dimensional double-sum formula for `spectralPairing M u v` via `opEntry M p.1 p.2`
whenever the product series is `Summable` over `ι × ι`, requiring no `[Fintype ι]`. -/
theorem spectralPairing_eq_tsum_opEntry {ι : Type*} (M : HOp ι) (u v : HVec ι)
    (hsum : Summable fun p : ι × ι ↦ u p.1 * star (v p.2) * opEntry M p.1 p.2) :
    spectralPairing M u v = ∑' p : ι × ι, u p.1 * star (v p.2) * opEntry M p.1 p.2 := by
  classical
  let uF : Finset ι → HVec ι := fun F ↦ ∑ i ∈ F, u i • stdBasis i
  let vF : Finset ι → HVec ι := fun F ↦ ∑ j ∈ F, v j • stdBasis j
  have hconj : ∀ (F : Finset ι) (w : HVec ι),
      conjVec (∑ i ∈ F, w i • stdBasis i) = ∑ i ∈ F, star (w i) • stdBasis i := fun F w ↦ by
    ext k; rw [conjVec_apply, finset_sum_stdBasis_apply, finset_sum_stdBasis_apply]
    split_ifs <;> simp
  have hfin : ∀ F : Finset ι, spectralPairing M (uF F) (vF F) =
      ∑ p ∈ F ×ˢ F, u p.1 * star (v p.2) * opEntry M p.1 p.2 := fun F ↦ by
    rw [spectralPairing_def, hconj F u, hconj F v, map_sum, sum_inner]
    trans (∑ i ∈ F, ∑ j ∈ F, u i * star (v j) * opEntry M i j)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_star, opEntry_def,
          mul_assoc]
    · exact (Finset.sum_product' F F _).symm
  have htend1 : Tendsto (fun F : Finset ι ↦ spectralPairing M (uF F) (vF F))
      atTop (𝓝 (spectralPairing M u v)) := by
    simp_rw [spectralPairing_def]
    have hcont : Continuous fun p : HVec ι × HVec ι ↦ inner ℂ (conjVec p.1) (M (conjVec p.2)) :=
      continuous_inner.comp ((continuous_conjVec.comp continuous_fst).prodMk
        (M.continuous.comp (continuous_conjVec.comp continuous_snd)))
    exact (hcont.tendsto (u, v)).comp
      ((tendsto_finset_sum_stdBasis u).prodMk_nhds (tendsto_finset_sum_stdBasis v))
  have hcof : Tendsto (fun F : Finset ι ↦ F ×ˢ F) atTop atTop :=
    tendsto_atTop_atTop.mpr fun S ↦ ⟨S.image Prod.fst ∪ S.image Prod.snd, fun F hF p hp ↦
      Finset.mem_product.mpr ⟨hF (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)),
        hF (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩⟩
  exact tendsto_nhds_unique htend1 ((hsum.hasSum.comp hcof).congr fun F ↦ (hfin F).symm)

private noncomputable def truncProj {ι : Type*} [DecidableEq ι] (F : Finset ι) : HOp ι :=
  diagOp (fun k ↦ if k ∈ F then (1 : ℝ) else 0)

private lemma truncProj_apply_coord {ι : Type*} [DecidableEq ι] (F : Finset ι)
    (x : HVec ι) (k : ι) : (truncProj F x) k = if k ∈ F then x k else 0 := by
  have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ j, |(if j ∈ F then (1 : ℝ) else 0)| ≤ C :=
    ⟨1, zero_le_one, fun j ↦ by split_ifs <;> norm_num⟩
  change (diagOp (fun j ↦ if j ∈ F then (1 : ℝ) else 0) x) k = _
  rw [diagOp_apply hbd]; split_ifs <;> simp

/-- Diagonal Loewner domination `v ⊗ v ≤ diagOp μ` implies `(inner ℂ v (M v)).re ≤ ∑' k, μ k *
(opEntry M k k).re` for positive `M` without requiring `HasFiniteTrace M`. -/
theorem loewnerLe_diagOp_re_inner_le {ι : Type*} {μ : ι → ℝ} (hnn : ∀ k, 0 ≤ μ k)
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, μ k ≤ C) {M : HOp ι} (hM : M.IsPositive) (v : HVec ι)
    (hloew : LoewnerLe (rankOne ℂ v v) (diagOp μ))
    (hsum : Summable fun k ↦ μ k * (opEntry M k k).re) :
    (inner ℂ v (M v)).re ≤ ∑' k, μ k * (opEntry M k k).re := by
  classical
  obtain ⟨C, hC0, hC⟩ := hbd
  have hbd_abs : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ k, |μ k| ≤ C' :=
    ⟨C, hC0, fun k ↦ by rw [abs_of_nonneg (hnn k)]; exact hC k⟩
  have hfin : ∀ F : Finset ι,
      (inner ℂ (truncProj F v) (M (truncProj F v))).re ≤ ∑' k, μ k * (opEntry M k k).re := by
    intro F
    let MF : HOp ι := truncProj F ∘L M ∘L truncProj F
    have hPF_sa : (truncProj F).adjoint = truncProj F :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (diagOp_isSelfAdjoint _)
    have hMF_pos : MF.IsPositive := ⟨fun x y ↦ by
      change inner ℂ (truncProj F (M (truncProj F x))) y =
        inner ℂ x (truncProj F (M (truncProj F y)))
      rw [← hPF_sa, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_right, hPF_sa]; exact hM.isSymmetric _ _, fun x ↦ by
      rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      change (inner ℂ (truncProj F (M (truncProj F x))) x).re ≥ 0
      rw [← hPF_sa, ContinuousLinearMap.adjoint_inner_left, hPF_sa]
      exact hM.re_inner_nonneg_left _⟩
    have hMF_entry : ∀ k : ι, opEntry MF k k = if k ∈ F then opEntry M k k else 0 := fun k ↦ by
      have hPk : truncProj F (stdBasis k) = if k ∈ F then stdBasis k else 0 := by
        ext j; rw [truncProj_apply_coord]; split_ifs with hk hj hj
        · rfl
        · exact stdBasis_ne (fun h ↦ by subst h; exact hj hk)
        · exact (stdBasis_ne (fun h ↦ by subst h; exact hk hj)).symm
        · rfl
      rw [opEntry_def]; change inner ℂ (stdBasis k) (truncProj F (M (truncProj F (stdBasis k)))) = _
      rw [← hPF_sa, ContinuousLinearMap.adjoint_inner_right, hPF_sa, hPk]
      split_ifs with hk <;> [exact (opEntry_def M k k).symm; simp]
    have hMF_tr : HasFiniteTrace MF := by
      rw [hasFiniteTrace_iff]
      exact summable_of_ne_finset_zero (s := F) fun k hk ↦ by simp [hMF_entry k, hk]
    have hle := opInner_le_opInner_of_loewnerLe hloew hMF_pos hMF_tr
    rw [opInner_rankOne v hMF_pos.isSelfAdjoint, opInner_diagOp hbd_abs MF] at hle
    have hlhs : (inner ℂ v (MF v)).re = (inner ℂ (truncProj F v) (M (truncProj F v))).re := by
      change (inner ℂ v (truncProj F (M (truncProj F v)))).re = _
      rw [← hPF_sa, ContinuousLinearMap.adjoint_inner_right, hPF_sa]
    have hrhs : (∑' k, μ k * (opEntry MF k k).re) = ∑ k ∈ F, μ k * (opEntry M k k).re :=
      (tsum_eq_sum (s := F) fun k hk ↦ by simp [hMF_entry k, hk]).trans
        (Finset.sum_congr rfl fun k hk ↦ by simp [hMF_entry k, hk])
    rw [hlhs, hrhs] at hle
    exact hle.trans (hsum.sum_le_tsum F fun k _ ↦
      mul_nonneg (hnn k) (by rw [opEntry_def]; exact hM.re_inner_nonneg_right (stdBasis k)))
  have ht_proj : Tendsto (fun F : Finset ι ↦ truncProj F v) atTop (𝓝 v) := by
    have heq : ∀ F : Finset ι, truncProj F v = ∑ i ∈ F, v i • stdBasis i := fun F ↦ by
      ext k; rw [truncProj_apply_coord, finset_sum_stdBasis_apply]
    simpa [heq] using tendsto_finset_sum_stdBasis v
  exact le_of_tendsto (((Complex.continuous_re.comp (continuous_inner.comp
    (continuous_id.prodMk M.continuous))).tendsto v).comp ht_proj) (Eventually.of_forall hfin)

/-- Diagonal complementary slackness `(diagOp μ - rankOne ℂ v v) ∘L M = 0` yields summability
and exact equality `(inner ℂ v (M v)).re = ∑' k, μ k * (opEntry M k k).re` without
requiring `HasFiniteTrace M`. -/
theorem diagOp_comp_eq_zero_re_inner {ι : Type*} {μ : ι → ℝ}
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, |μ k| ≤ C) {M : HOp ι} (hM : M.IsPositive) (v : HVec ι)
    (hcs : (diagOp μ - rankOne ℂ v v) ∘L M = 0) :
    Summable (fun k ↦ μ k * (opEntry M k k).re) ∧
      (inner ℂ v (M v)).re = ∑' k, μ k * (opEntry M k k).re := by
  have hM_adj : M.adjoint = M := ContinuousLinearMap.isSelfAdjoint_iff'.mp hM.isSelfAdjoint
  have hdiag_adj : (diagOp μ).adjoint = diagOp μ :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (diagOp_isSelfAdjoint μ)
  have hterm : ∀ k : ι, μ k * (opEntry M k k).re = (inner ℂ (v k) ((M v) k)).re := fun k ↦ by
    have hk := congrArg (fun T : HOp ι ↦ inner ℂ (stdBasis k) (T (stdBasis k))) hcs
    rw [zero_apply, inner_zero_right, ContinuousLinearMap.comp_apply, sub_apply,
      inner_sub_right] at hk
    have hlhs : inner ℂ (stdBasis k) (diagOp μ (M (stdBasis k))) = (μ k : ℂ) * opEntry M k k := by
      have hdk : diagOp μ (stdBasis k) = (μ k : ℂ) • stdBasis k := by
        classical
        ext j; rw [diagOp_apply hbd, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          stdBasis_eq_single, lp.coeFn_single]; by_cases hj : j = k <;> simp [hj]
      rw [← hdiag_adj, ContinuousLinearMap.adjoint_inner_right, hdk, inner_smul_left, conj_ofReal,
        opEntry_def]
    have hrhs : inner ℂ (stdBasis k) (rankOne ℂ v v (M (stdBasis k))) =
        starRingEnd ℂ (inner ℂ (v k) ((M v) k)) := by
      rw [rankOne_apply, inner_smul_right, inner_stdBasis_left, ← hM_adj,
        ContinuousLinearMap.adjoint_inner_right, hM_adj, inner_stdBasis_right, RCLike.inner_apply,
        map_mul, starRingEnd_apply, starRingEnd_self_apply, mul_comm]
    rw [hlhs, hrhs, sub_eq_zero] at hk
    have hre := congrArg Complex.re hk; rwa [re_ofReal_mul, Complex.conj_re] at hre
  refine ⟨(Complex.reCLM.summable (lp.summable_inner v (M v))).congr fun k ↦ (hterm k).symm, ?_⟩
  rw [tsum_congr hterm]; simp_rw [← Complex.reCLM_apply]
  rw [← Complex.reCLM.map_tsum (lp.summable_inner v (M v)), Complex.reCLM_apply,
    ← lp.inner_eq_tsum]; rfl

private lemma intervalIntegral_tsum_nonneg_of_countable {α : Type*} [Countable α] (F : α → ℝ → ℝ)
    (hnn : ∀ a : α, ∀ᵐ ω ∂Iocπ, 0 ≤ F a ω) (hF : ∀ a : α, IIπ (F a))
    (hsum : Summable fun a : α ↦ ∫ ω in (-Real.pi)..Real.pi, F a ω) :
    (∀ᵐ ω ∂Iocπ, Summable fun a : α ↦ F a ω) ∧ IIπ (fun ω ↦ ∑' a : α, F a ω) ∧
      ∫ ω in (-Real.pi)..Real.pi, (∑' a : α, F a ω) =
        ∑' a : α, ∫ ω in (-Real.pi)..Real.pi, F a ω := by
  let G : α → ℝ → ℝ≥0∞ := fun a ω ↦ ENNReal.ofReal (F a ω)
  have hG_meas : ∀ a, AEMeasurable (G a) Iocπ :=
    fun a ↦ (hF a).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlin : ∫⁻ ω, (∑' a, G a ω) ∂Iocπ = ∑' a, ∫⁻ ω, G a ω ∂Iocπ := lintegral_tsum hG_meas
  have hlin_eq : ∀ a : α, ∫⁻ ω, G a ω ∂Iocπ =
      ENNReal.ofReal (∫ ω in (-Real.pi)..Real.pi, F a ω) := fun a ↦ by
    rw [intervalIntegral.integral_of_le neg_pi_le_pi,
      ← ofReal_integral_eq_lintegral_ofReal (hF a).1 (hnn a)]
  have hint_nn : ∀ a : α, 0 ≤ ∫ ω in (-Real.pi)..Real.pi, F a ω := fun a ↦ by
    rw [intervalIntegral.integral_of_le neg_pi_le_pi]; exact integral_nonneg_of_ae (hnn a)
  simp_rw [hlin_eq] at hlin; rw [← ENNReal.ofReal_tsum_of_nonneg hint_nn hsum] at hlin
  have hne_top : ∫⁻ ω, (∑' a, G a ω) ∂Iocπ ≠ ⊤ := hlin ▸ ENNReal.ofReal_ne_top
  have hae_nn : ∀ᵐ ω ∂Iocπ, ∀ a, 0 ≤ F a ω := ae_all_iff.mpr hnn
  have hae_sum : ∀ᵐ ω ∂Iocπ, Summable fun a : α ↦ F a ω := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hG_meas) hne_top, hae_nn] with ω hω_lt hω_nn
    exact (ENNReal.summable_toReal hω_lt.ne).congr fun a ↦ ENNReal.toReal_ofReal (hω_nn a)
  have hInt : Integrable (fun ω ↦ ∑' a, F a ω) Iocπ :=
    ⟨(AEMeasurable.tsum fun a ↦ (hF a).1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable,
      by rw [hasFiniteIntegral_def]
         refine (lintegral_mono_ae ?_).trans_lt (Ne.lt_top hne_top)
         filter_upwards [hae_sum, hae_nn] with ω hω_s hω_nn
         rw [Real.eNorm_of_nonneg (tsum_nonneg hω_nn), ENNReal.ofReal_tsum_of_nonneg hω_nn hω_s]⟩
  refine ⟨hae_sum, (intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi).mpr hInt, ?_⟩
  rw [intervalIntegral.integral_of_le neg_pi_le_pi, integral_eq_lintegral_of_nonneg_ae
    (hae_nn.mono fun ω hω ↦ tsum_nonneg hω) hInt.1]
  have hlin_eq' : (fun ω ↦ ENNReal.ofReal (∑' a, F a ω)) =ᵐ[Iocπ] fun ω ↦ ∑' a, G a ω := by
    filter_upwards [hae_sum, hae_nn] with ω hω_s hω_nn
    exact ENNReal.ofReal_tsum_of_nonneg hω_nn hω_s
  rw [lintegral_congr_ae hlin_eq', hlin, ENNReal.toReal_ofReal (tsum_nonneg hint_nn)]

private lemma unfactored_conj_setup {ι : Type*} {w : ℝ} (hw : w ≠ 0) {p0 p0Inv : HOp ι}
    (hp_sa : IsSelfAdjoint p0) (hpL : p0Inv ∘L p0 = 1) (C : HVec ι) :
    (transposeOp ((w : ℂ) • p0)).adjoint = transposeOp ((w : ℂ) • p0) ∧
    transposeOp ((w : ℂ) • p0) ∘L ((w⁻¹ : ℂ) • transposeOp p0Inv) = 1 ∧
    transposeOp ((w : ℂ) • p0) ∘L
      rankOne ℂ ((w⁻¹ : ℂ) • transposeOp p0Inv C) ((w⁻¹ : ℂ) • transposeOp p0Inv C) ∘L
      transposeOp ((w : ℂ) • p0) = rankOne ℂ C C := by
  have hwC : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw
  have hA_eq : transposeOp ((w : ℂ) • p0) = (w : ℂ) • transposeOp p0 := transposeOp_smul _ p0
  have hA_adj : (transposeOp ((w : ℂ) • p0)).adjoint = transposeOp ((w : ℂ) • p0) := by
    rw [hA_eq, map_smulₛₗ, ContinuousLinearMap.isSelfAdjoint_iff'.mp
      ((transposeOp_isSelfAdjoint_iff p0).mpr hp_sa), conj_ofReal]
  have hAB : transposeOp ((w : ℂ) • p0) ∘L ((w⁻¹ : ℂ) • transposeOp p0Inv) = 1 := by
    ext1 x; rw [ContinuousLinearMap.comp_apply, hA_eq, smul_apply, smul_apply, map_smul, smul_smul,
      mul_inv_cancel₀ hwC, one_smul, ← ContinuousLinearMap.comp_apply, ← transposeOp_comp, hpL,
      transposeOp_one, one_apply_eq_self]
  have hAu : transposeOp ((w : ℂ) • p0) ((w⁻¹ : ℂ) • transposeOp p0Inv C) = C := by
    rw [← smul_apply, ← ContinuousLinearMap.comp_apply, hAB, one_apply_eq_self]
  refine ⟨hA_adj, hAB, ?_⟩
  ext1 x; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, rankOne_apply,
    map_smul, hAu, rankOne_apply, ← hA_adj, ContinuousLinearMap.adjoint_inner_right, hAu]

private lemma unfactored_BA {ι : Type*} {w : ℝ} (hw : w ≠ 0) {p0 p0Inv : HOp ι}
    (hpR : p0 ∘L p0Inv = 1) :
    ((w⁻¹ : ℂ) • transposeOp p0Inv) ∘L transposeOp ((w : ℂ) • p0) = 1 := by
  ext1 x; rw [ContinuousLinearMap.comp_apply, transposeOp_smul, smul_apply, smul_apply, map_smul,
    smul_smul, inv_mul_cancel₀ (ofReal_ne_zero.mpr hw), one_smul,
    ← ContinuousLinearMap.comp_apply, ← transposeOp_comp, hpR, transposeOp_one, one_apply_eq_self]

/-- Transpose-repaired unfactored KKT equivalence: `rankOne ℂ (conjVec u) (conjVec u) ≤ K`
for `u = w⁻¹ • p0Invᵀ C` is equivalent to `rankOne ℂ C C ≤ (w • p0)ᵀ ∘L Kᵀ ∘L (w • p0)ᵀ`. -/
theorem loewnerLe_rankOne_unfactored_iff {ι : Type*} {w : ℝ} (hw : w ≠ 0)
    {p0 p0Inv K : HOp ι} (hp_sa : IsSelfAdjoint p0)
    (hpL : p0Inv ∘L p0 = 1) (hK_sa : IsSelfAdjoint K) (C : HVec ι) :
    let u := (w⁻¹ : ℂ) • transposeOp p0Inv C
    LoewnerLe (rankOne ℂ (conjVec u) (conjVec u)) K ↔
      LoewnerLe (rankOne ℂ C C)
        (transposeOp ((w : ℂ) • p0) ∘L transposeOp K ∘L transposeOp ((w : ℂ) • p0)) := by
  intro u
  set A : HOp ι := transposeOp ((w : ℂ) • p0)
  set B : HOp ι := (w⁻¹ : ℂ) • transposeOp p0Inv
  obtain ⟨hA_adj, hAB, hArank⟩ := unfactored_conj_setup hw hp_sa hpL C
  change A.adjoint = A at hA_adj; change A ∘L B = 1 at hAB
  change A ∘L rankOne ℂ u u ∘L A = rankOne ℂ C C at hArank
  have hconj : ∀ T : HOp ι, IsSelfAdjoint T → (T.IsPositive ↔ (A ∘L T ∘L A).IsPositive) :=
    fun T hT ↦ ⟨fun hTp ↦ ⟨fun x y ↦ by
      change inner ℂ (A (T (A x))) y = inner ℂ x (A (T (A y)))
      rw [← hA_adj, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_right, hA_adj]; exact hT.isSymmetric (A x) (A y),
      fun x ↦ by
        rw [ContinuousLinearMap.reApplyInnerSelf_apply]
        change 0 ≤ (inner ℂ (A (T (A x))) x).re
        rw [← hA_adj, ContinuousLinearMap.adjoint_inner_left, hA_adj]
        exact hTp.re_inner_nonneg_left _⟩,
      fun hATAp ↦ ⟨hT.isSymmetric, fun x ↦ by
        rw [ContinuousLinearMap.reApplyInnerSelf_apply]
        have hx : x = A (B x) := by
          rw [← ContinuousLinearMap.comp_apply A B, hAB, one_apply_eq_self]
        have hpos := hATAp.re_inner_nonneg_left (B x)
        change 0 ≤ (inner ℂ (A (T (A (B x)))) (B x)).re at hpos
        rw [← hA_adj, ContinuousLinearMap.adjoint_inner_left, hA_adj, ← hx] at hpos; exact hpos⟩⟩
  have hTK_sa : IsSelfAdjoint (transposeOp K - rankOne ℂ u u) :=
    ((transposeOp_isSelfAdjoint_iff K).mpr hK_sa).sub (rankOne_self_isSelfAdjoint u)
  rw [← loewnerLe_transposeOp_iff, transposeOp_rankOne_conjVec, loewnerLe_iff, loewnerLe_iff,
    hconj (transposeOp K - rankOne ℂ u u) hTK_sa, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub, hArank]

/-- Unfactored scalar-multiple specialization of `loewnerLe_rankOne_unfactored_iff`, exposing
`transposeOp B` directly (`B₁ᵀ`, `B₂ᵀ`). -/
theorem loewnerLe_rankOne_unfactored_smul_iff {ι : Type*} {w c : ℝ} (hw : w ≠ 0)
    {p0 p0Inv B : HOp ι} (hp_sa : IsSelfAdjoint p0) (hpL : p0Inv ∘L p0 = 1)
    (hB_sa : IsSelfAdjoint B) (C : HVec ι) :
    let u := (w⁻¹ : ℂ) • transposeOp p0Inv C
    LoewnerLe (rankOne ℂ (conjVec u) (conjVec u)) ((c : ℂ) • B) ↔
      LoewnerLe (rankOne ℂ C C)
        ((c : ℂ) • (transposeOp ((w : ℂ) • p0) ∘L transposeOp B ∘L
          transposeOp ((w : ℂ) • p0))) := by
  intro u
  have hK_sa : IsSelfAdjoint ((c : ℂ) • B) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_smulₛₗ,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hB_sa, conj_ofReal]
  have h := loewnerLe_rankOne_unfactored_iff hw hp_sa hpL hK_sa C
  rwa [transposeOp_smul (c : ℂ) B, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul] at h

/-- Transpose-repaired unfactored KKT equality equivalence:
`rankOne ℂ (conjVec u) (conjVec u) = K` iff
`rankOne ℂ C C = (w • p0)ᵀ ∘L Kᵀ ∘L (w • p0)ᵀ` when `p0` is self-adjoint and invertible. -/
theorem eq_rankOne_unfactored_iff {ι : Type*} {w : ℝ} (hw : w ≠ 0)
    {p0 p0Inv K : HOp ι} (hp_sa : IsSelfAdjoint p0)
    (hpL : p0Inv ∘L p0 = 1) (hpR : p0 ∘L p0Inv = 1) (C : HVec ι) :
    let u := (w⁻¹ : ℂ) • transposeOp p0Inv C
    rankOne ℂ (conjVec u) (conjVec u) = K ↔
      rankOne ℂ C C =
        transposeOp ((w : ℂ) • p0) ∘L transposeOp K ∘L transposeOp ((w : ℂ) • p0) := by
  intro u
  set A : HOp ι := transposeOp ((w : ℂ) • p0)
  set B : HOp ι := (w⁻¹ : ℂ) • transposeOp p0Inv
  obtain ⟨_, hAB, hArank⟩ := unfactored_conj_setup hw hp_sa hpL C
  change A ∘L B = 1 at hAB; change A ∘L rankOne ℂ u u ∘L A = rankOne ℂ C C at hArank
  have hBA : B ∘L A = 1 := unfactored_BA hw hpR
  refine ⟨fun h ↦ by rw [← hArank, ← h, transposeOp_rankOne_conjVec], fun h ↦ ?_⟩
  have htr : rankOne ℂ u u = transposeOp K := by
    calc rankOne ℂ u u = (B ∘L A) ∘L rankOne ℂ u u ∘L (A ∘L B) := by
            rw [hBA, hAB, clm_one_comp, clm_comp_one]
      _ = B ∘L (A ∘L rankOne ℂ u u ∘L A) ∘L B := by simp only [ContinuousLinearMap.comp_assoc]
      _ = (B ∘L A) ∘L transposeOp K ∘L (A ∘L B) := by
            rw [hArank, h]; simp only [ContinuousLinearMap.comp_assoc]
      _ = transposeOp K := by rw [hBA, hAB, clm_one_comp, clm_comp_one]
  have htr2 := congrArg transposeOp htr
  rwa [← transposeOp_rankOne_conjVec, transposeOp_transposeOp, transposeOp_transposeOp] at htr2

/-- Transpose-repaired complementary slackness equivalence:
`(K - rankOne ℂ (conjVec u) (conjVec u)) ∘L M = 0` iff
`transposeOp (p0Inv ∘L M) ∘L ((w • p0)ᵀ ∘L Kᵀ ∘L (w • p0)ᵀ - rankOne ℂ C C) = 0`. -/
theorem comp_eq_zero_rankOne_unfactored_iff {ι : Type*} {w : ℝ} (hw : w ≠ 0)
    {p0 p0Inv K : HOp ι} (hp_sa : IsSelfAdjoint p0)
    (hpL : p0Inv ∘L p0 = 1) (hpR : p0 ∘L p0Inv = 1) (C : HVec ι) (M : HOp ι) :
    let u := (w⁻¹ : ℂ) • transposeOp p0Inv C
    (K - rankOne ℂ (conjVec u) (conjVec u)) ∘L M = 0 ↔
      transposeOp (p0Inv ∘L M) ∘L
        (transposeOp ((w : ℂ) • p0) ∘L transposeOp K ∘L transposeOp ((w : ℂ) • p0) -
          rankOne ℂ C C) = 0 := by
  intro u
  set A : HOp ι := transposeOp ((w : ℂ) • p0)
  set B : HOp ι := (w⁻¹ : ℂ) • transposeOp p0Inv
  obtain ⟨_, hAB, hArank⟩ := unfactored_conj_setup hw hp_sa hpL C
  change A ∘L B = 1 at hAB; change A ∘L rankOne ℂ u u ∘L A = rankOne ℂ C C at hArank
  have hwC : (w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw
  have hBA : B ∘L A = 1 := unfactored_BA hw hpR
  have hmid : A ∘L transposeOp K ∘L A - rankOne ℂ C C =
      A ∘L (transposeOp K - rankOne ℂ u u) ∘L A := by
    rw [← hArank, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  have hB_eq : transposeOp (p0Inv ∘L M) = (w : ℂ) • (transposeOp M ∘L B) := by
    rw [transposeOp_comp]; dsimp only [B]
    rw [ContinuousLinearMap.comp_smul, smul_smul, mul_inv_cancel₀ hwC, one_smul]
  rw [hmid, hB_eq, ContinuousLinearMap.smul_comp]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have ht := congrArg transposeOp h
    rw [transposeOp_comp, transposeOp_sub, transposeOp_rankOne_conjVec, transposeOp_zero] at ht
    calc (w : ℂ) • ((transposeOp M ∘L B) ∘L (A ∘L (transposeOp K - rankOne ℂ u u) ∘L A))
        = (w : ℂ) • ((transposeOp M ∘L ((B ∘L A) ∘L (transposeOp K - rankOne ℂ u u))) ∘L A) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = 0 := by rw [hBA, clm_one_comp, ht, ContinuousLinearMap.zero_comp, smul_zero]
  · have h0 := (smul_eq_zero.mp h).resolve_left hwC
    have ht : transposeOp M ∘L (transposeOp K - rankOne ℂ u u) = 0 := by
      calc transposeOp M ∘L (transposeOp K - rankOne ℂ u u)
          = (transposeOp M ∘L (B ∘L A)) ∘L (transposeOp K - rankOne ℂ u u) ∘L (A ∘L B) := by
              rw [hBA, hAB, clm_comp_one, clm_comp_one]
        _ = ((transposeOp M ∘L B) ∘L (A ∘L (transposeOp K - rankOne ℂ u u) ∘L A)) ∘L B := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = 0 := by rw [h0, ContinuousLinearMap.zero_comp]
    have ht' := congrArg transposeOp ht
    rw [transposeOp_comp, transposeOp_sub, ← transposeOp_rankOne_conjVec, transposeOp_zero] at ht'
    simpa only [transposeOp_transposeOp] using ht'

end KKTHelpers

/-! ### 3. Sharp KKT Optimality Lemmas on `D_0^k` and `D_{1δ}^k` -/

section KKTOptimality

private lemma ae_integral_mono_pi {φ ψ : ℝ → ℝ} (hφ : IIπ φ) (hψ : IIπ ψ)
    (hle : ∀ᵐ ω ∂Iocπ, φ ω ≤ ψ ω) :
    (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, φ ω ≤
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, ψ ω := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp_rw [intervalIntegral.integral_of_le neg_pi_le_pi]; exact integral_mono_ae hφ.1 hψ.1 hle

private lemma ae_integral_congr_pi {φ ψ : ℝ → ℝ} (heq : ∀ᵐ ω ∂Iocπ, φ ω = ψ ω) :
    (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, φ ω =
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, ψ ω := by
  congr 1; simp_rw [intervalIntegral.integral_of_le neg_pi_le_pi]; exact integral_congr_ae heq

private lemma countable_tonelli_abs_bound {α : Type*} [Countable α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (Φ : α → ℝ → ℝ) (bd : α → ℝ)
    (hΦ_nn : ∀ a, ∀ᵐ ω ∂Iocπ, 0 ≤ Φ a ω) (hΦ_int : ∀ a, IIπ (Φ a))
    (hΦ_le : ∀ a, (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, Φ a ω ≤ bd a)
    (hsum : Summable fun a ↦ w a * bd a) :
    (∀ᵐ ω ∂Iocπ, Summable fun a ↦ w a * Φ a ω) ∧ IIπ (fun ω ↦ ∑' a, w a * Φ a ω) ∧
    Summable (fun a ↦ w a * ((2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, Φ a ω)) ∧
    (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, (∑' a, w a * Φ a ω) =
      ∑' a, w a * ((2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, Φ a ω) := by
  let F : α → ℝ → ℝ := fun a ω ↦ w a * Φ a ω
  have hnn : ∀ a, ∀ᵐ ω ∂Iocπ, 0 ≤ F a ω := fun a ↦ (hΦ_nn a).mono fun _ h ↦ mul_nonneg (hw a) h
  have hterm : ∀ a, (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, F a ω =
      w a * ((2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, Φ a ω) := fun a ↦ by
    dsimp only [F]; rw [intervalIntegral.integral_const_mul]; ring
  have hF_sum : Summable fun a ↦ ∫ ω in (-Real.pi)..Real.pi, F a ω :=
    (hsum.mul_left (2 * Real.pi)).of_nonneg_of_le (fun a ↦ by
        rw [intervalIntegral.integral_of_le neg_pi_le_pi]; exact integral_nonneg_of_ae (hnn a))
      fun a ↦ by
        rw [show ∫ ω in (-Real.pi)..Real.pi, F a ω = (2 * Real.pi) *
            ((2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, F a ω) by field_simp, hterm a]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hΦ_le a) (hw a)) (by positivity)
  obtain ⟨hs_ae, hII, hint_eq⟩ :=
    intervalIntegral_tsum_nonneg_of_countable F hnn (fun a ↦ (hΦ_int a).const_mul _) hF_sum
  exact ⟨hs_ae, hII, (hF_sum.mul_left (2 * Real.pi)⁻¹).congr hterm,
    by rw [hint_eq, ← tsum_mul_left]; exact tsum_congr hterm⟩

private lemma integral_tsum_diff_le_zero {α : Type*} {φ₀ φ₁ F₀ F₁ : ℝ → ℝ}
    {w b₀ b₁ bd : α → ℝ} (hw : ∀ a, 0 ≤ w a) (hb₀ : ∀ a, b₀ a ≤ bd a)
    (hb₁ : ∀ a, w a * b₁ a = w a * bd a) (hsum₀ : Summable fun a ↦ w a * b₀ a)
    (hsumd : Summable fun a ↦ w a * bd a) (hφ₀ : IIπ φ₀) (hφ₁ : IIπ φ₁)
    (hF₀ : IIπ F₀) (hF₁ : IIπ F₁) (hle : ∀ᵐ ω ∂Iocπ, φ₀ ω - φ₁ ω ≤ F₀ ω - F₁ ω)
    (hint₀ : (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, F₀ ω = ∑' a, w a * b₀ a)
    (hint₁ : (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, F₁ ω = ∑' a, w a * b₁ a) :
    (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, φ₀ ω ≤
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, φ₁ ω := by
  have h1 := ae_integral_mono_pi (hφ₀.sub hφ₁) (hF₀.sub hF₁) hle
  rw [intervalIntegral.integral_sub hφ₀ hφ₁, mul_sub,
    intervalIntegral.integral_sub hF₀ hF₁, mul_sub, hint₀, hint₁] at h1
  have hle_r := hsum₀.tsum_le_tsum (fun a ↦ mul_le_mul_of_nonneg_left (hb₀ a) (hw a)) hsumd
  have heq_r : ∑' a, w a * b₁ a = ∑' a, w a * bd a := tsum_congr hb₁
  linarith

private lemma optimality_D0_opInner {ι : Type*} {d τ : ℕ} {B₁ : HOp ι} {p : ℝ}
    {u_f : ℝ → HVec ι} (α_f : ℝ) {f₀ f : ℝ → HOp ι}
    (hf0_pos : ∀ᵐ ω ∂Iocπ, (f₀ ω).IsPositive ∧ HasFiniteTrace (f₀ ω))
    (hf0_eq : (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
      incWeight d τ ω * opInner B₁ (f₀ ω) = p)
    (hf_pos : ∀ᵐ ω ∂Iocπ, (f ω).IsPositive ∧ HasFiniteTrace (f ω))
    (hf_int_B : IIπ (fun ω ↦ incWeight d τ ω * opInner B₁ (f ω)))
    (hf_eq : (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
      incWeight d τ ω * opInner B₁ (f ω) = p)
    (hloew : ∀ᵐ ω ∂Iocπ,
      LoewnerLe (rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) (((α_f ^ 2 : ℝ) : ℂ) • B₁))
    (hcs : ∀ᵐ ω ∂Iocπ,
      (((α_f ^ 2 : ℝ) : ℂ) • B₁ - rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) ∘L f₀ ω = 0)
    (hf_int : IIπ (fun ω ↦ incWeight d τ ω * (spectralPairing (f ω) (u_f ω) (u_f ω)).re)) :
    linearErrorF (incWeight d τ) u_f f ≤ linearErrorF (incWeight d τ) u_f f₀ := by
  have hle_ae : ∀ᵐ ω ∂Iocπ, incWeight d τ ω * (spectralPairing (f ω) (u_f ω) (u_f ω)).re ≤
      α_f ^ 2 * (incWeight d τ ω * opInner B₁ (f ω)) := by
    filter_upwards [hf_pos, hloew] with ω ⟨hfpos, hftr⟩ hloew_ω
    have hin : (spectralPairing (f ω) (u_f ω) (u_f ω)).re ≤ α_f ^ 2 * opInner B₁ (f ω) := by
      rw [spectralPairing_eq_opInner_rankOne_conjVec _ hfpos.isSelfAdjoint]
      exact (opInner_le_opInner_of_loewnerLe hloew_ω hfpos hftr).trans_eq (opInner_smul_left _ B₁ _)
    exact (mul_le_mul_of_nonneg_left hin (incWeight_nonneg d τ ω)).trans_eq (by ring)
  have heq_ae : ∀ᵐ ω ∂Iocπ, incWeight d τ ω * (spectralPairing (f₀ ω) (u_f ω) (u_f ω)).re =
      α_f ^ 2 * (incWeight d τ ω * opInner B₁ (f₀ ω)) := by
    filter_upwards [hf0_pos, hcs] with ω ⟨hf0pos, hf0tr⟩ hcs_ω
    rw [spectralPairing_eq_opInner_rankOne_conjVec _ hf0pos.isSelfAdjoint,
      opInner_eq_of_comp_eq_zero hf0pos hf0tr hcs_ω, opInner_smul_left]; ring
  rw [linearErrorF_def, linearErrorF_def, (ae_integral_congr_pi heq_ae).trans
    (by rw [intervalIntegral.integral_const_mul, mul_left_comm, hf0_eq])]
  exact (ae_integral_mono_pi hf_int (hf_int_B.const_mul _) hle_ae).trans_eq
    (by rw [intervalIntegral.integral_const_mul, mul_left_comm, hf_eq])

private lemma optimality_D1Delta_opInner {ι : Type*} {g₁ : ℝ → HOp ι} {B₂ : HOp ι} {δ : ℝ}
    {u_g : ℝ → HVec ι} (β : ℝ) (γ : ℝ → ℝ) {g₀ g : ℝ → HOp ι}
    (hg0_pos : ∀ᵐ ω ∂Iocπ, (g₀ ω).IsPositive ∧ HasFiniteTrace (g₀ ω))
    (hg0_intB : IIπ (fun ω ↦ |opInner B₂ (g₀ ω - g₁ ω)|))
    (hg_pos : ∀ᵐ ω ∂Iocπ, (g ω).IsPositive ∧ HasFiniteTrace (g ω))
    (hg_intB : IIπ (fun ω ↦ |opInner B₂ (g ω - g₁ ω)|))
    (hg_le : (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, |opInner B₂ (g ω - g₁ ω)| ≤ δ)
    (hloew : ∀ᵐ ω ∂Iocπ,
      LoewnerLe (rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω)))
        (((β ^ 2 * γ ω : ℝ) : ℂ) • B₂))
    (hcs : ∀ᵐ ω ∂Iocπ,
      (((β ^ 2 * γ ω : ℝ) : ℂ) • B₂ - rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω))) ∘L
        g₀ ω = 0)
    (hγ_bd : ∀ᵐ ω ∂Iocπ, |γ ω| ≤ 1)
    (hγ_cs : ∀ᵐ ω ∂Iocπ, γ ω * opInner B₂ (g₀ ω - g₁ ω) = |opInner B₂ (g₀ ω - g₁ ω)|)
    (hsub_eq : ∀ᵐ ω ∂Iocπ, opInner B₂ (g ω) - opInner B₂ (g₀ ω) =
        opInner B₂ (g ω - g₁ ω) - opInner B₂ (g₀ ω - g₁ ω))
    (hbdy : β = 0 ∨ (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, |opInner B₂ (g₀ ω - g₁ ω)| = δ)
    (hg_int : IIπ (fun ω ↦ (spectralPairing (g ω) (u_g ω) (u_g ω)).re))
    (hg0_int : IIπ (fun ω ↦ (spectralPairing (g₀ ω) (u_g ω) (u_g ω)).re)) :
    linearErrorG u_g g ≤ linearErrorG u_g g₀ := by
  have hle_ae : ∀ᵐ ω ∂Iocπ, (spectralPairing (g ω) (u_g ω) (u_g ω)).re -
        (spectralPairing (g₀ ω) (u_g ω) (u_g ω)).re ≤
      β ^ 2 * (|opInner B₂ (g ω - g₁ ω)| - |opInner B₂ (g₀ ω - g₁ ω)|) := by
    filter_upwards [hg_pos, hg0_pos, hloew, hcs, hγ_bd, hγ_cs, hsub_eq] with
      ω ⟨hgpos, hgtr⟩ ⟨hg0pos, hg0tr⟩ hloew_ω hcs_ω hbd_ω hcsγ_ω heq
    have hsp_g : (spectralPairing (g ω) (u_g ω) (u_g ω)).re ≤
        (β ^ 2 * γ ω) * opInner B₂ (g ω) := by
      rw [spectralPairing_eq_opInner_rankOne_conjVec _ hgpos.isSelfAdjoint]
      exact (opInner_le_opInner_of_loewnerLe hloew_ω hgpos hgtr).trans_eq
        (opInner_smul_left _ B₂ _)
    have hsp_g0 : (spectralPairing (g₀ ω) (u_g ω) (u_g ω)).re =
        (β ^ 2 * γ ω) * opInner B₂ (g₀ ω) := by
      rw [spectralPairing_eq_opInner_rankOne_conjVec _ hg0pos.isSelfAdjoint,
        opInner_eq_of_comp_eq_zero hg0pos hg0tr hcs_ω, opInner_smul_left]
    have hbd_g : γ ω * opInner B₂ (g ω - g₁ ω) ≤ |opInner B₂ (g ω - g₁ ω)| := by
      calc γ ω * opInner B₂ (g ω - g₁ ω)
          ≤ |γ ω * opInner B₂ (g ω - g₁ ω)| := le_abs_self _
        _ = |γ ω| * |opInner B₂ (g ω - g₁ ω)| := abs_mul _ _
        _ ≤ 1 * |opInner B₂ (g ω - g₁ ω)| :=
              mul_le_mul_of_nonneg_right hbd_ω (abs_nonneg _)
        _ = |opInner B₂ (g ω - g₁ ω)| := one_mul _
    have hdiff : (β ^ 2 * γ ω) * opInner B₂ (g ω) - (β ^ 2 * γ ω) * opInner B₂ (g₀ ω) ≤
        β ^ 2 * (|opInner B₂ (g ω - g₁ ω)| - |opInner B₂ (g₀ ω - g₁ ω)|) := by
      calc (β ^ 2 * γ ω) * opInner B₂ (g ω) - (β ^ 2 * γ ω) * opInner B₂ (g₀ ω)
          = β ^ 2 * (γ ω * (opInner B₂ (g ω) - opInner B₂ (g₀ ω))) := by ring
        _ = β ^ 2 * (γ ω * opInner B₂ (g ω - g₁ ω) - γ ω * opInner B₂ (g₀ ω - g₁ ω)) := by
              rw [heq]; ring
        _ ≤ β ^ 2 * (|opInner B₂ (g ω - g₁ ω)| - |opInner B₂ (g₀ ω - g₁ ω)|) :=
              mul_le_mul_of_nonneg_left (by linarith [hbd_g, hcsγ_ω]) (sq_nonneg β)
    linarith
  have h1 := ae_integral_mono_pi (hg_int.sub hg0_int) ((hg_intB.sub hg0_intB).const_mul _) hle_ae
  rw [intervalIntegral.integral_sub hg_int hg0_int, mul_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hg_intB hg0_intB] at h1
  have hrhs : β ^ 2 * ((2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, |opInner B₂ (g ω - g₁ ω)|) ≤
      β ^ 2 * ((2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, |opInner B₂ (g₀ ω - g₁ ω)|) := by
    rcases hbdy with rfl | hδ
    · simp
    · rw [hδ]; exact mul_le_mul_of_nonneg_left hg_le (sq_nonneg β)
  rw [linearErrorG_def, linearErrorG_def]; linarith

/-- KKT optimality on `D_0^1`: rank-one Loewner domination `u_f ⊗ u_f ≤ α_f ⊗ α_f` a.e. and
complementary slackness at `f₀` imply `f₀` maximizes `linearErrorF (incWeight d τ) u_f` over
`classD0_1 d τ P`, without requiring `HasFiniteTrace` or `[Countable ι]`. -/
theorem optimality_D0_1 {ι : Type*} {d τ : ℕ} {P : HOp ι} {u_f : ℝ → HVec ι}
    (α_f : HVec ι) {f₀ f : ℝ → HOp ι}
    (hf0 : f₀ ∈ classD0_1 d τ P) (hf : f ∈ classD0_1 d τ P)
    (hloew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      LoewnerLe (rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω)))
        (rankOne ℂ (conjVec α_f) (conjVec α_f)))
    (hcs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (rankOne ℂ (conjVec α_f) (conjVec α_f) -
        rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) ∘L f₀ ω = 0)
    (hf_int : IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (u_f ω) (u_f ω)).re) volume (-Real.pi) Real.pi) :
    linearErrorF (incWeight d τ) u_f f ≤ linearErrorF (incWeight d τ) u_f f₀ := by
  rw [mem_classD0_1_iff] at hf0 hf
  let Φ : HOp ι →L[ℝ] ℝ := Complex.reCLM.comp
    (((innerSL ℂ (conjVec α_f)).comp
      (ContinuousLinearMap.apply ℂ (HVec ι) (conjVec α_f))).restrictScalars ℝ)
  have hΦ_apply : ∀ (M : HOp ι) (c : ℝ),
      Φ ((c : ℂ) • M) = c * (spectralPairing M α_f α_f).re := fun M c ↦ by
    change (inner ℂ (conjVec α_f) (((c : ℂ) • M) (conjVec α_f))).re = _
    rw [smul_apply, inner_smul_right, re_ofReal_mul, spectralPairing_def]
  have hΦ_P : ∀ {g : ℝ → HOp ι},
      IntervalIntegrable (fun ω ↦ (incWeight d τ ω : ℂ) • g ω) volume (-Real.pi) Real.pi →
      (2 * Real.pi : ℂ)⁻¹ • ∫ ω in (-Real.pi)..Real.pi, (incWeight d τ ω : ℂ) • g ω = P →
      IIπ (fun ω ↦ incWeight d τ ω * (spectralPairing (g ω) α_f α_f).re) ∧
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
        incWeight d τ ω * (spectralPairing (g ω) α_f α_f).re =
        (spectralPairing P α_f α_f).re := fun {g} hg_int hg_eq ↦ by
    refine ⟨by simpa only [hΦ_apply] using (intervalIntegrable_iff_integrableOn_Ioc_of_le
      neg_pi_le_pi).mpr (Φ.integrable_comp hg_int.1), ?_⟩
    have hcomm := Φ.intervalIntegral_comp_comm hg_int; simp only [hΦ_apply] at hcomm
    have hP' : ((2 * Real.pi)⁻¹ : ℝ) • ∫ ω in (-Real.pi)..Real.pi,
        (incWeight d τ ω : ℂ) • g ω = P := by
      rw [← algebraMap_smul ℂ ((2 * Real.pi)⁻¹ : ℝ)]
      change (((2 * Real.pi)⁻¹ : ℝ) : ℂ) • _ = P; push_cast; exact hg_eq
    rw [hcomm, ← smul_eq_mul, ← Φ.map_smul, hP']; simpa using hΦ_apply P 1
  obtain ⟨hαf_int, hαf_eq⟩ := hΦ_P hf.2.1 hf.2.2; obtain ⟨_, hαf0_eq⟩ := hΦ_P hf0.2.1 hf0.2.2
  have hle_ae : ∀ᵐ ω ∂Iocπ, incWeight d τ ω * (spectralPairing (f ω) (u_f ω) (u_f ω)).re ≤
      incWeight d τ ω * (spectralPairing (f ω) α_f α_f).re :=
    hf.1.mp (hloew.mono fun ω hloew_ω hpos ↦ mul_le_mul_of_nonneg_left (by
      simpa only [spectralPairing_def] using loewnerLe_rankOne_re_inner_le hloew_ω hpos)
      (incWeight_nonneg d τ ω))
  have heq_ae : ∀ᵐ ω ∂Iocπ, incWeight d τ ω * (spectralPairing (f₀ ω) (u_f ω) (u_f ω)).re =
      incWeight d τ ω * (spectralPairing (f₀ ω) α_f α_f).re :=
    hloew.mp (hcs.mono fun ω hcs_ω hloew_ω ↦ by
      rw [spectralPairing_def, spectralPairing_def, loewnerLe_rankOne_re_inner_eq hloew_ω hcs_ω])
  rw [linearErrorF_def, linearErrorF_def, ae_integral_congr_pi heq_ae, hαf0_eq, ← hαf_eq]
  exact ae_integral_mono_pi hf_int hαf_int hle_ae

/-- KKT optimality on `D_0^2`: scalar domination `u_f ⊗ u_f ≤ α_f^2 • 1` a.e. and complementary
slackness at `f₀` imply `f₀` maximizes `linearErrorF (incWeight d τ) u_f` over `classD0_2 d τ p`,
without requiring `[Countable ι]`. -/
theorem optimality_D0_2 {ι : Type*} {d τ : ℕ} {p : ℝ} {u_f : ℝ → HVec ι}
    (α_f : ℝ) {f₀ f : ℝ → HOp ι}
    (hf0 : f₀ ∈ classD0_2 d τ p) (hf : f ∈ classD0_2 d τ p)
    (hloew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      LoewnerLe (rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) (((α_f ^ 2 : ℝ) : ℂ) • 1))
    (hcs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (((α_f ^ 2 : ℝ) : ℂ) • (1 : HOp ι) -
        rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) ∘L f₀ ω = 0)
    (hf_int : IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (u_f ω) (u_f ω)).re) volume (-Real.pi) Real.pi) :
    linearErrorF (incWeight d τ) u_f f ≤ linearErrorF (incWeight d τ) u_f f₀ := by
  rw [mem_classD0_2_iff] at hf0 hf
  simpa only [opInner_one] using optimality_D0_opInner α_f hf0.1 (by simpa using hf0.2.2)
    hf.1 (by simpa using hf.2.1) (by simpa using hf.2.2) hloew hcs hf_int

/-- KKT optimality on `D_0^3` (`[Countable ι]`): diagonal domination `u_f ⊗ u_f ≤ diagOp (α_f^2)`
a.e. and complementary slackness at `f₀` imply `f₀` maximizes `linearErrorF (incWeight d τ) u_f`
over `classD0_3 d τ p`, without requiring `HasFiniteTrace`. -/
theorem optimality_D0_3 {ι : Type*} [Countable ι] {d τ : ℕ} {p : ι → ℝ} {u_f : ℝ → HVec ι}
    (α_f : ι → ℝ) {f₀ f : ℝ → HOp ι}
    (hf0 : f₀ ∈ classD0_3 d τ p) (hf : f ∈ classD0_3 d τ p)
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι, α_f k ^ 2 ≤ C)
    (hsum : Summable fun k : ι ↦ α_f k ^ 2 * p k)
    (hloew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      LoewnerLe (rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) (diagOp (fun k ↦ α_f k ^ 2)))
    (hcs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (diagOp (fun k ↦ α_f k ^ 2) -
        rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) ∘L f₀ ω = 0)
    (hf_int : IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (u_f ω) (u_f ω)).re) volume (-Real.pi) Real.pi) :
    linearErrorF (incWeight d τ) u_f f ≤ linearErrorF (incWeight d τ) u_f f₀ := by
  obtain ⟨C, hC0, hC⟩ := hbd; rw [mem_classD0_3_iff] at hf0 hf
  have hbd_abs : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι, |α_f k ^ 2| ≤ C :=
    ⟨C, hC0, fun k ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact hC k⟩
  obtain ⟨hs_f, hII_f, _, hint_f⟩ := countable_tonelli_abs_bound (fun k ↦ α_f k ^ 2)
    (fun _ ↦ sq_nonneg _) (fun k ω ↦ incWeight d τ ω * (opEntry (f ω) k k).re) p
    (fun k ↦ hf.1.mono fun _ hp ↦ mul_nonneg (incWeight_nonneg _ _ _)
      (by rw [opEntry_def]; exact hp.re_inner_nonneg_right _)) hf.2.1 (fun k ↦ (hf.2.2 k).le) hsum
  obtain ⟨_, _, _, hint_f0⟩ := countable_tonelli_abs_bound (fun k ↦ α_f k ^ 2)
    (fun _ ↦ sq_nonneg _) (fun k ω ↦ incWeight d τ ω * (opEntry (f₀ ω) k k).re) p
    (fun k ↦ hf0.1.mono fun _ hp ↦ mul_nonneg (incWeight_nonneg _ _ _)
      (by rw [opEntry_def]; exact hp.re_inner_nonneg_right _)) hf0.2.1 (fun k ↦ (hf0.2.2 k).le) hsum
  have hle_ae : ∀ᵐ ω ∂Iocπ, incWeight d τ ω * (spectralPairing (f ω) (u_f ω) (u_f ω)).re ≤
      ∑' k : ι, α_f k ^ 2 * (incWeight d τ ω * (opEntry (f ω) k k).re) := by
    filter_upwards [hf.1, hloew, hs_f] with ω hfpos hloew_ω hs_ω
    by_cases hw : incWeight d τ ω = 0
    · simp [hw]
    · have hre := loewnerLe_diagOp_re_inner_le (fun _ ↦ sq_nonneg _) ⟨C, hC0, hC⟩ hfpos
        (conjVec (u_f ω)) hloew_ω
        ((hs_ω.mul_left (incWeight d τ ω)⁻¹).congr fun k ↦ by field_simp [hw])
      rw [← spectralPairing_def] at hre
      exact (mul_le_mul_of_nonneg_left hre (incWeight_nonneg d τ ω)).trans_eq
        (by rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring)
  have heq_ae : ∀ᵐ ω ∂Iocπ, incWeight d τ ω * (spectralPairing (f₀ ω) (u_f ω) (u_f ω)).re =
      ∑' k : ι, α_f k ^ 2 * (incWeight d τ ω * (opEntry (f₀ ω) k k).re) := by
    filter_upwards [hf0.1, hcs] with ω hf0pos hcs_ω
    obtain ⟨_, hinner⟩ := diagOp_comp_eq_zero_re_inner hbd_abs hf0pos (conjVec (u_f ω)) hcs_ω
    rw [← spectralPairing_def] at hinner
    rw [hinner, ← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
  have heq_f : (∑' k : ι, α_f k ^ 2 * ((2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * (opEntry (f ω) k k).re)) =
      ∑' k : ι, α_f k ^ 2 * p k := tsum_congr fun k ↦ by rw [hf.2.2 k]
  have heq_f0 : (∑' k : ι, α_f k ^ 2 * ((2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * (opEntry (f₀ ω) k k).re)) =
      ∑' k : ι, α_f k ^ 2 * p k := tsum_congr fun k ↦ by rw [hf0.2.2 k]
  rw [linearErrorF_def, linearErrorF_def, ae_integral_congr_pi heq_ae, hint_f0, heq_f0, ← heq_f,
    ← hint_f]
  exact ae_integral_mono_pi hf_int hII_f hle_ae

/-- KKT optimality on `D_0^4`: `B₁`-weighted domination `u_f ⊗ u_f ≤ α_f^2 • B₁` a.e. and
complementary slackness at `f₀` imply `f₀` maximizes `linearErrorF (incWeight d τ) u_f` over
`classD0_4 d τ B₁ p`, without requiring `[Countable ι]`. -/
theorem optimality_D0_4 {ι : Type*} {d τ : ℕ} {B₁ : HOp ι} {p : ℝ} {u_f : ℝ → HVec ι}
    (α_f : ℝ) {f₀ f : ℝ → HOp ι}
    (hf0 : f₀ ∈ classD0_4 d τ B₁ p) (hf : f ∈ classD0_4 d τ B₁ p)
    (hloew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      LoewnerLe (rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) (((α_f ^ 2 : ℝ) : ℂ) • B₁))
    (hcs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (((α_f ^ 2 : ℝ) : ℂ) • B₁ -
        rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) ∘L f₀ ω = 0)
    (hf_int : IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (spectralPairing (f ω) (u_f ω) (u_f ω)).re) volume (-Real.pi) Real.pi) :
    linearErrorF (incWeight d τ) u_f f ≤ linearErrorF (incWeight d τ) u_f f₀ := by
  rw [mem_classD0_4_iff] at hf0 hf
  exact optimality_D0_opInner α_f hf0.1 hf0.2.2 hf.1 hf.2.1 hf.2.2 hloew hcs hf_int

/-- KKT optimality on `D_{1δ}^1` (`[Countable ι]`): entrywise dual multiplier domination
`‖(u_g ω ⊗ u_g ω)_{ij}‖ ≤ β i j` a.e., boundary saturation, and complementary equality at `g₀`
imply `g₀` maximizes `linearErrorG u_g` over `classD1Delta_1 g₁ δ`. -/
theorem optimality_D1Delta_1 {ι : Type*} [Countable ι] {g₁ : ℝ → HOp ι} {δ : ι → ι → ℝ}
    {u_g : ℝ → HVec ι} (β : ι → ι → ℝ) {g₀ g : ℝ → HOp ι}
    (hg0 : g₀ ∈ classD1Delta_1 g₁ δ) (hg : g ∈ classD1Delta_1 g₁ δ)
    (hβ : ∀ i j : ι, 0 ≤ β i j)
    (hsum : Summable fun p : ι × ι ↦ β p.1 p.2 * δ p.1 p.2)
    (hbound : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∀ i j : ι, ‖opEntry (rankOne ℂ (u_g ω) (u_g ω)) i j‖ ≤ β i j)
    (hcs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (spectralPairing (g₀ ω - g₁ ω) (u_g ω) (u_g ω)).re =
        ∑' p : ι × ι, β p.1 p.2 * ‖opEntry (g₀ ω - g₁ ω) p.1 p.2‖)
    (hbdy : ∀ i j : ι, β i j = 0 ∨ (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, ‖opEntry (g₀ ω - g₁ ω) i j‖ = δ i j)
    (hg_int : IntervalIntegrable (fun ω ↦
      (spectralPairing (g ω) (u_g ω) (u_g ω)).re) volume (-Real.pi) Real.pi)
    (hg0_int : IntervalIntegrable (fun ω ↦
      (spectralPairing (g₀ ω) (u_g ω) (u_g ω)).re) volume (-Real.pi) Real.pi) :
    linearErrorG u_g g ≤ linearErrorG u_g g₀ := by
  rw [mem_classD1Delta_1_iff] at hg0 hg
  obtain ⟨hs_g, hII_g, hsum_g, hint_g⟩ := countable_tonelli_abs_bound
    (fun p : ι × ι ↦ β p.1 p.2) (fun p ↦ hβ p.1 p.2)
    (fun p ω ↦ ‖opEntry (g ω - g₁ ω) p.1 p.2‖) (fun p ↦ δ p.1 p.2)
    (fun _ ↦ Eventually.of_forall fun _ ↦ norm_nonneg _)
    (fun p ↦ hg.2.1 p.1 p.2) (fun p ↦ hg.2.2 p.1 p.2) hsum
  obtain ⟨_, hII_g0, _, hint_g0⟩ := countable_tonelli_abs_bound
    (fun p : ι × ι ↦ β p.1 p.2) (fun p ↦ hβ p.1 p.2)
    (fun p ω ↦ ‖opEntry (g₀ ω - g₁ ω) p.1 p.2‖) (fun p ↦ δ p.1 p.2)
    (fun _ ↦ Eventually.of_forall fun _ ↦ norm_nonneg _)
    (fun p ↦ hg0.2.1 p.1 p.2) (fun p ↦ hg0.2.2 p.1 p.2) hsum
  have hle_ae : ∀ᵐ ω ∂Iocπ, (spectralPairing (g ω) (u_g ω) (u_g ω)).re -
        (spectralPairing (g₀ ω) (u_g ω) (u_g ω)).re ≤
      (∑' p : ι × ι, β p.1 p.2 * ‖opEntry (g ω - g₁ ω) p.1 p.2‖) -
        (∑' p : ι × ι, β p.1 p.2 * ‖opEntry (g₀ ω - g₁ ω) p.1 p.2‖) := by
    filter_upwards [hbound, hs_g, hcs] with ω hb_ω hs_ω hcs_ω
    have hbd_p : ∀ p : ι × ι, ‖u_g ω p.1 * star (u_g ω p.2) * opEntry (g ω - g₁ ω) p.1 p.2‖ ≤
        β p.1 p.2 * ‖opEntry (g ω - g₁ ω) p.1 p.2‖ := fun p ↦ by
      rw [norm_mul, ← opEntry_rankOne]
      exact mul_le_mul_of_nonneg_right (hb_ω p.1 p.2) (norm_nonneg _)
    have hprod_sum := Summable.of_norm_bounded hs_ω hbd_p
    have hsp_le : (spectralPairing (g ω - g₁ ω) (u_g ω) (u_g ω)).re ≤
        ∑' p : ι × ι, β p.1 p.2 * ‖opEntry (g ω - g₁ ω) p.1 p.2‖ :=
      (re_le_norm _).trans <| by
        rw [spectralPairing_eq_tsum_opEntry _ _ _ hprod_sum]
        exact (norm_tsum_le_tsum_norm hprod_sum.norm).trans (hprod_sum.norm.tsum_le_tsum hbd_p hs_ω)
    rw [spectralPairing_op_sub, sub_re] at hsp_le hcs_ω; linarith
  rw [linearErrorG_def, linearErrorG_def]
  exact integral_tsum_diff_le_zero (w := fun p : ι × ι ↦ β p.1 p.2) (fun p ↦ hβ p.1 p.2)
    (fun p ↦ hg.2.2 p.1 p.2)
    (fun p ↦ (hbdy p.1 p.2).elim (fun h0 ↦ by simp [h0]) fun hδ ↦ by rw [hδ])
    hsum_g hsum hg_int hg0_int hII_g hII_g0 hle_ae hint_g hint_g0

/-- KKT optimality on `D_{1δ}^2`: scalar subgradient domination `u_g ⊗ u_g ≤ (β^2 * γ₂ ω) • 1`
a.e., complementary slackness at `g₀`, `|γ₂ ω| ≤ 1` with `γ₂ ω * opTrace (g₀ ω - g₁ ω) = |...|`,
and boundary saturation imply `g₀` maximizes `linearErrorG u_g` over `classD1Delta_2 g₁ δ`, without
requiring `[Countable ι]`. -/
theorem optimality_D1Delta_2 {ι : Type*} {g₁ : ℝ → HOp ι} {δ : ℝ}
    {u_g : ℝ → HVec ι} (β : ℝ) {γ₂ : ℝ → ℝ} {g₀ g : ℝ → HOp ι}
    (hg0 : g₀ ∈ classD1Delta_2 g₁ δ) (hg : g ∈ classD1Delta_2 g₁ δ)
    (hg1_tr : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), HasFiniteTrace (g₁ ω))
    (hloew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      LoewnerLe (rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω)))
        (((β ^ 2 * γ₂ ω : ℝ) : ℂ) • 1))
    (hcs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (((β ^ 2 * γ₂ ω : ℝ) : ℂ) • (1 : HOp ι) -
        rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω))) ∘L g₀ ω = 0)
    (hγ_bd : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), |γ₂ ω| ≤ 1)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₂ ω * opTrace (g₀ ω - g₁ ω) = |opTrace (g₀ ω - g₁ ω)|)
    (hbdy : β = 0 ∨ (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, |opTrace (g₀ ω - g₁ ω)| = δ)
    (hg_int : IntervalIntegrable (fun ω ↦
      (spectralPairing (g ω) (u_g ω) (u_g ω)).re) volume (-Real.pi) Real.pi)
    (hg0_int : IntervalIntegrable (fun ω ↦
      (spectralPairing (g₀ ω) (u_g ω) (u_g ω)).re) volume (-Real.pi) Real.pi) :
    linearErrorG u_g g ≤ linearErrorG u_g g₀ := by
  rw [mem_classD1Delta_2_iff] at hg0 hg
  have opTrace_sub : ∀ {M N : HOp ι}, HasFiniteTrace M → HasFiniteTrace N →
      opTrace (M - N) = opTrace M - opTrace N := fun hM hN ↦ by
    rw [hasFiniteTrace_iff] at hM hN; simp only [opTrace_def, opEntry_sub, sub_re]
    exact hM.tsum_sub hN
  have hsub : ∀ᵐ ω ∂Iocπ, opInner 1 (g ω) - opInner 1 (g₀ ω) =
      opInner 1 (g ω - g₁ ω) - opInner 1 (g₀ ω - g₁ ω) := by
    filter_upwards [hg.1, hg0.1, hg1_tr] with ω ⟨_, hgtr⟩ ⟨_, hg0tr⟩ hg1tr
    simp only [opInner_one]
    rw [opTrace_sub hgtr hg1tr, opTrace_sub hg0tr hg1tr]; ring
  exact optimality_D1Delta_opInner (B₂ := 1) β γ₂ hg0.1 (by simpa using hg0.2.1)
    hg.1 (by simpa using hg.2.1) (by simpa using hg.2.2) hloew hcs hγ_bd
    (by simpa using hγ_cs) hsub (by simpa using hbdy) hg_int hg0_int

/-- KKT optimality on `D_{1δ}^3` (`[Countable ι]`): diagonal subgradient domination
`u_g ⊗ u_g ≤ diagOp (fun k ↦ β k ^ 2 * γ₂ k ω)` a.e., complementary slackness at `g₀`,
`|γ₂ k ω| ≤ 1` with `γ₂ k ω * (opEntry (g₀ ω - g₁ ω) k k).re = |...|`, and boundary saturation
imply `g₀` maximizes `linearErrorG u_g` over `classD1Delta_3 g₁ δ`, without requiring
`HasFiniteTrace`. -/
theorem optimality_D1Delta_3 {ι : Type*} [Countable ι] {g₁ : ℝ → HOp ι} {δ : ι → ℝ}
    {u_g : ℝ → HVec ι} (β : ι → ℝ) {γ₂ : ι → ℝ → ℝ} {g₀ g : ℝ → HOp ι}
    (hg0 : g₀ ∈ classD1Delta_3 g₁ δ) (hg : g ∈ classD1Delta_3 g₁ δ)
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι, β k ^ 2 ≤ C)
    (hsum : Summable fun k : ι ↦ β k ^ 2 * δ k)
    (hloew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      LoewnerLe (rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω)))
        (diagOp fun k ↦ β k ^ 2 * γ₂ k ω))
    (hcs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (diagOp (fun k ↦ β k ^ 2 * γ₂ k ω) -
        rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω))) ∘L g₀ ω = 0)
    (hγ_bd : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), ∀ k : ι, |γ₂ k ω| ≤ 1)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∀ k : ι, γ₂ k ω * (opEntry (g₀ ω - g₁ ω) k k).re = |(opEntry (g₀ ω - g₁ ω) k k).re|)
    (hbdy : ∀ k : ι, β k = 0 ∨ (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, |(opEntry (g₀ ω - g₁ ω) k k).re| = δ k)
    (hg_int : IntervalIntegrable (fun ω ↦
      (spectralPairing (g ω) (u_g ω) (u_g ω)).re) volume (-Real.pi) Real.pi)
    (hg0_int : IntervalIntegrable (fun ω ↦
      (spectralPairing (g₀ ω) (u_g ω) (u_g ω)).re) volume (-Real.pi) Real.pi) :
    linearErrorG u_g g ≤ linearErrorG u_g g₀ := by
  obtain ⟨C, hC0, hC⟩ := hbd; rw [mem_classD1Delta_3_iff] at hg0 hg
  obtain ⟨hs_g, hII_g, hsum_g, hint_g⟩ := countable_tonelli_abs_bound (fun k ↦ β k ^ 2)
    (fun _ ↦ sq_nonneg _) (fun k ω ↦ |(opEntry (g ω - g₁ ω) k k).re|) δ
    (fun _ ↦ Eventually.of_forall fun _ ↦ abs_nonneg _) hg.2.1 hg.2.2 hsum
  obtain ⟨hs_g0, hII_g0, _, hint_g0⟩ := countable_tonelli_abs_bound (fun k ↦ β k ^ 2)
    (fun _ ↦ sq_nonneg _) (fun k ω ↦ |(opEntry (g₀ ω - g₁ ω) k k).re|) δ
    (fun _ ↦ Eventually.of_forall fun _ ↦ abs_nonneg _) hg0.2.1 hg0.2.2 hsum
  have hle_ae : ∀ᵐ ω ∂Iocπ, (spectralPairing (g ω) (u_g ω) (u_g ω)).re -
        (spectralPairing (g₀ ω) (u_g ω) (u_g ω)).re ≤
      (∑' k : ι, β k ^ 2 * |(opEntry (g ω - g₁ ω) k k).re|) -
        (∑' k : ι, β k ^ 2 * |(opEntry (g₀ ω - g₁ ω) k k).re|) := by
    filter_upwards [hg.1, hg0.1, hloew, hcs, hγ_bd, hγ_cs, hs_g, hs_g0] with
      ω hgpos hg0pos hloew_ω hcs_ω hbd_ω hcsγ_ω hs_gω hs_g0ω
    let μ : ι → ℝ := fun k ↦ β k ^ 2 * γ₂ k ω
    have hbd_μ : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ k : ι, |μ k| ≤ C' :=
      ⟨C, hC0, fun k ↦ by
        dsimp only [μ]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (hbd_ω k) (sq_nonneg _)).trans (by simpa using hC k)⟩
    have hμ_nn : ∀ k : ι, 0 ≤ μ k := fun k ↦ by
      have hrk : 0 ≤ (inner ℂ (stdBasis k)
          (rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω)) (stdBasis k))).re := by
        simpa only [RCLike.re_to_complex] using
          (rankOne_self_isPositive (conjVec (u_g ω))).re_inner_nonneg_right (stdBasis k)
      have hdiff : 0 ≤ (inner ℂ (stdBasis k)
          ((diagOp μ - rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω))) (stdBasis k))).re := by
        simpa only [RCLike.re_to_complex] using
          (loewnerLe_iff.mp hloew_ω).re_inner_nonneg_right (stdBasis k)
      have hdiag : (inner ℂ (stdBasis k) (diagOp μ (stdBasis k))).re = μ k := by
        rw [inner_stdBasis_left, diagOp_apply hbd_μ, stdBasis_self, mul_one, ofReal_re]
      rw [sub_apply, inner_sub_right, sub_re, hdiag] at hdiff
      linarith
    have hμ_le : ∀ k : ι, μ k ≤ β k ^ 2 := fun k ↦ by
      dsimp only [μ]
      calc β k ^ 2 * γ₂ k ω ≤ β k ^ 2 * |γ₂ k ω| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
        _ ≤ β k ^ 2 * 1 := mul_le_mul_of_nonneg_left (hbd_ω k) (sq_nonneg _)
        _ = β k ^ 2 := mul_one _
    obtain ⟨hsum_g0, hinner_g0⟩ :=
      diagOp_comp_eq_zero_re_inner hbd_μ hg0pos (conjVec (u_g ω)) hcs_ω
    rw [← spectralPairing_def] at hinner_g0
    have hsum_g0_sub : Summable fun k : ι ↦ μ k * (opEntry (g₀ ω - g₁ ω) k k).re :=
      hs_g0ω.of_norm_bounded fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ_nn k)]
        exact mul_le_mul_of_nonneg_right (hμ_le k) (abs_nonneg _)
    have hsum_g1 : Summable fun k : ι ↦ μ k * (opEntry (g₁ ω) k k).re :=
      (hsum_g0.sub hsum_g0_sub).congr fun k ↦ by rw [opEntry_sub, sub_re]; ring
    have hsum_g_sub : Summable fun k : ι ↦ μ k * (opEntry (g ω - g₁ ω) k k).re :=
      hs_gω.of_norm_bounded fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hμ_nn k)]
        exact mul_le_mul_of_nonneg_right (hμ_le k) (abs_nonneg _)
    have hsum_g_ω : Summable fun k : ι ↦ μ k * (opEntry (g ω) k k).re :=
      (hsum_g_sub.add hsum_g1).congr fun k ↦ by rw [opEntry_sub, sub_re]; ring
    have hinner_g := loewnerLe_diagOp_re_inner_le hμ_nn
      ⟨C, hC0, fun k ↦ (hμ_le k).trans (hC k)⟩ hgpos (conjVec (u_g ω)) hloew_ω hsum_g_ω
    rw [← spectralPairing_def] at hinner_g
    have hdiff_eq : (∑' k : ι, μ k * (opEntry (g ω) k k).re) -
          (∑' k : ι, μ k * (opEntry (g₀ ω) k k).re) =
        (∑' k : ι, μ k * (opEntry (g ω - g₁ ω) k k).re) -
          (∑' k : ι, β k ^ 2 * |(opEntry (g₀ ω - g₁ ω) k k).re|) := by
      have htsum_cs : (∑' k : ι, μ k * (opEntry (g₀ ω - g₁ ω) k k).re) =
          ∑' k : ι, β k ^ 2 * |(opEntry (g₀ ω - g₁ ω) k k).re| :=
        tsum_congr fun k ↦ by dsimp only [μ]; rw [mul_assoc, hcsγ_ω k]
      rw [← htsum_cs, ← hsum_g_ω.tsum_sub hsum_g0, ← hsum_g_sub.tsum_sub hsum_g0_sub]
      exact tsum_congr fun k ↦ by simp only [opEntry_sub, sub_re]; ring
    have hbd_g : ∀ k : ι, μ k * (opEntry (g ω - g₁ ω) k k).re ≤
        β k ^ 2 * |(opEntry (g ω - g₁ ω) k k).re| := fun k ↦ by
      dsimp only [μ]; rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc γ₂ k ω * (opEntry (g ω - g₁ ω) k k).re
          ≤ |γ₂ k ω * (opEntry (g ω - g₁ ω) k k).re| := le_abs_self _
        _ = |γ₂ k ω| * |(opEntry (g ω - g₁ ω) k k).re| := abs_mul _ _
        _ ≤ 1 * |(opEntry (g ω - g₁ ω) k k).re| :=
              mul_le_mul_of_nonneg_right (hbd_ω k) (abs_nonneg _)
        _ = |(opEntry (g ω - g₁ ω) k k).re| := one_mul _
    have hle_abs := hsum_g_sub.tsum_le_tsum hbd_g hs_gω
    linarith
  rw [linearErrorG_def, linearErrorG_def]
  exact integral_tsum_diff_le_zero (w := fun k ↦ β k ^ 2) (fun _ ↦ sq_nonneg _) hg.2.2
    (fun k ↦ (hbdy k).elim (fun h0 ↦ by simp [h0]) fun hδ ↦ by rw [hδ])
    hsum_g hsum hg_int hg0_int hII_g hII_g0 hle_ae hint_g hint_g0

/-- KKT optimality on `D_{1δ}^4`: `B₂`-weighted subgradient domination
`u_g ⊗ u_g ≤ (β^2 * γ₂' ω) • B₂` a.e., complementary slackness at `g₀`, `|γ₂' ω| ≤ 1` with
`γ₂' ω * opInner B₂ (g₀ ω - g₁ ω) = |...|`, and boundary saturation imply `g₀` maximizes
`linearErrorG u_g` over `classD1Delta_4 g₁ B₂ δ`, without requiring `[Countable ι]`. -/
theorem optimality_D1Delta_4 {ι : Type*} {g₁ : ℝ → HOp ι} {B₂ : HOp ι}
    {δ : ℝ} {u_g : ℝ → HVec ι} (β : ℝ) {γ₂' : ℝ → ℝ} {g₀ g : ℝ → HOp ι}
    (hg0 : g₀ ∈ classD1Delta_4 g₁ B₂ δ) (hg : g ∈ classD1Delta_4 g₁ B₂ δ)
    (hg1 : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (g₁ ω).IsPositive ∧ HasFiniteTrace (g₁ ω))
    (hloew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      LoewnerLe (rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω)))
        (((β ^ 2 * γ₂' ω : ℝ) : ℂ) • B₂))
    (hcs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (((β ^ 2 * γ₂' ω : ℝ) : ℂ) • B₂ -
        rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω))) ∘L g₀ ω = 0)
    (hγ_bd : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), |γ₂' ω| ≤ 1)
    (hγ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₂' ω * opInner B₂ (g₀ ω - g₁ ω) = |opInner B₂ (g₀ ω - g₁ ω)|)
    (hbdy : β = 0 ∨ (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, |opInner B₂ (g₀ ω - g₁ ω)| = δ)
    (hg_int : IntervalIntegrable (fun ω ↦
      (spectralPairing (g ω) (u_g ω) (u_g ω)).re) volume (-Real.pi) Real.pi)
    (hg0_int : IntervalIntegrable (fun ω ↦
      (spectralPairing (g₀ ω) (u_g ω) (u_g ω)).re) volume (-Real.pi) Real.pi) :
    linearErrorG u_g g ≤ linearErrorG u_g g₀ := by
  rw [mem_classD1Delta_4_iff] at hg0 hg
  have hsub : ∀ᵐ ω ∂Iocπ, opInner B₂ (g ω) - opInner B₂ (g₀ ω) =
      opInner B₂ (g ω - g₁ ω) - opInner B₂ (g₀ ω - g₁ ω) := by
    filter_upwards [hg.1, hg0.1, hg1] with
      ω ⟨hgpos, hgtr⟩ ⟨hg0pos, hg0tr⟩ ⟨hg1pos, hg1tr⟩
    rw [opInner_sub_right B₂ hgpos hgtr hg1pos hg1tr,
      opInner_sub_right B₂ hg0pos hg0tr hg1pos hg1tr]; ring
  exact optimality_D1Delta_opInner β γ₂' hg0.1 hg0.2.1 hg.1 hg.2.1 hg.2.2 hloew hcs hγ_bd hγ_cs
    hsub hbdy hg_int hg0_int

end KKTOptimality

end Papers.arxiv_2401_08642
