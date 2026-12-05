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

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spectral Density Classes `D_ε^k` and `D_V^{Uk}` and KKT Optimality

Formalizes the spectral density uncertainty classes `D_ε^k` and `D_V^{Uk}` (`k = 1, 2, 3, 4`) and
their sharp KKT optimality conditions (Section 5.2) of Maksym Luz and Mikhail Moklyachuk,
*Prediction problem for continuous time stochastic processes with periodically correlated increments
observed with noise*, `arXiv:2401.08642v1` (`main.tex`,
L1805–2023), under standard Lean axioms.

## Main declarations

- **Spectral density classes (`k = 1, 2, 3, 4`)**: `classDEps_1`..`classDEps_4` and
  `classDVU_1`..`classDVU_4`, with `_def`/`mem_*_iff` APIs and bound characterizations
  (`loewnerLe_of_mem_classDEps_1`, `trace_ge_of_mem_classDEps_2`, `diag_ge_of_mem_classDEps_3`,
  `opInner_ge_of_mem_classDEps_4`, `ae_hasFiniteTrace_of_mem_classDEps_3`,
  `ae_hasFiniteTrace_of_mem_classDVU_3`).
- **Moment pairing linearity**: `linearErrorF_const_of_mem_classDEps_1`,
  `linearErrorG_const_of_mem_classDVU_1`.
- **Sharp KKT optimality lemmas**: `optimality_DEps_1`..`optimality_DEps_4` and
  `optimality_DVU_1`..`optimality_DVU_4`.

Unfactored Theorem 5.4 and the `HVec (Fin 2)` joint-satisfiability witness live in
`MinimaxTheorem54.lean` and `MinimaxWitnessDEpsDVU.lean`.

## Source correspondence

Cites `main.tex` (`arXiv:2401.08642v1`): Section 5.2
(`\label{set2_e_n_c}`, L1805–2023): class definitions (L1809–1864) and unfactored KKT equations
`\eqref{eq_5_1f_e_n_c}`–`\eqref{eq_4_4g_e_n_c}` (L1872–2023).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08642

open MeasureTheory Complex Filter InnerProductSpace
open scoped ComplexConjugate Topology

/-! ### 1. Spectral Density Classes `D_ε^k` and `D_V^{Uk}` (`k = 1, 2, 3, 4`) -/

section DensityClasses

private abbrev Iocπ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
private lemma neg_pi_le_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]

private lemma isPositive_ofReal_smul {ι : Type*} {r : ℝ} (hr : 0 ≤ r) {M : HOp ι}
    (hM : M.IsPositive) : ((r : ℂ) • M).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex] at hM ⊢; intro x; obtain ⟨hre, hnn⟩ := hM x
  simp only [smul_apply, inner_smul_left, conj_ofReal, RCLike.re_to_complex]
  have hre' : ((inner ℂ (M x) x).re : ℂ) = inner ℂ (M x) x := by simpa using hre
  rw [← hre', ← ofReal_mul, ofReal_re]; exact ⟨rfl, mul_nonneg hr hnn⟩

private lemma opTrace_nonneg_of_isPositive {ι : Type*} {M : HOp ι} (hM : M.IsPositive) :
    0 ≤ opTrace M := by
  rw [opTrace_def]
  exact tsum_nonneg fun k ↦ by rw [opEntry_def]; exact hM.re_inner_nonneg_right (stdBasis k)

private lemma opEntry_re_nonneg_of_isPositive {ι : Type*} {M : HOp ι} (hM : M.IsPositive)
    (k : ι) : 0 ≤ (opEntry M k k).re := by
  rw [opEntry_def]; exact hM.re_inner_nonneg_right (stdBasis k)

private lemma hasFiniteTrace_ofReal_smul {ι : Type*} (r : ℝ) {M : HOp ι}
    (hM : HasFiniteTrace M) : HasFiniteTrace ((r : ℂ) • M) := by
  rw [hasFiniteTrace_iff] at hM ⊢
  exact (hM.mul_left r).congr fun k ↦ by rw [opEntry_smul, re_ofReal_mul]

/-- Signal spectral density class `D_ε^1` of ε-contaminated positive trace-class densities
with fixed increment-weighted operator moment `P`. -/
def classDEps_1 {ι : Type*} (d τ : ℕ) (ε : ℝ) (f₁ : ℝ → HOp ι) (P : HOp ι) : Set (ℝ → HOp ι) :=
  {f | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ HasFiniteTrace (f ω)) ∧
    IntervalIntegrable (fun ω ↦ (incWeight d τ ω : ℂ) • f ω) volume (-Real.pi) Real.pi ∧
    (2 * Real.pi : ℂ)⁻¹ • ∫ ω in (-Real.pi)..Real.pi, (incWeight d τ ω : ℂ) • f ω = P ∧
    ∃ W : ℝ → HOp ι, (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (W ω).IsPositive ∧ HasFiniteTrace (W ω)) ∧ ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi)
      Real.pi), f ω = ((1 - ε : ℝ) : ℂ) • f₁ ω + (ε : ℂ) • W ω}

theorem classDEps_1_def {ι : Type*} (d τ : ℕ) (ε : ℝ) (f₁ : ℝ → HOp ι) (P : HOp ι) :
    classDEps_1 d τ ε f₁ P = {f | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ HasFiniteTrace (f ω)) ∧ IntervalIntegrable
      (fun ω ↦ (incWeight d τ ω : ℂ) • f ω) volume (-Real.pi) Real.pi ∧ (2 * Real.pi : ℂ)⁻¹ •
      ∫ ω in (-Real.pi)..Real.pi, (incWeight d τ ω : ℂ) • f ω = P ∧ ∃ W : ℝ → HOp ι,
      (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (W ω).IsPositive ∧ HasFiniteTrace
      (W ω)) ∧ ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), f ω =
      ((1 - ε : ℝ) : ℂ) • f₁ ω + (ε : ℂ) • W ω} := by rfl

@[simp] theorem mem_classDEps_1_iff {ι : Type*} {d τ : ℕ} {ε : ℝ} {f₁ : ℝ → HOp ι} {P : HOp ι}
    {f : ℝ → HOp ι} : f ∈ classDEps_1 d τ ε f₁ P ↔ (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi)
      Real.pi), (f ω).IsPositive ∧ HasFiniteTrace (f ω)) ∧ IntervalIntegrable
      (fun ω ↦ (incWeight d τ ω : ℂ) • f ω) volume (-Real.pi) Real.pi ∧ (2 * Real.pi : ℂ)⁻¹ •
      ∫ ω in (-Real.pi)..Real.pi, (incWeight d τ ω : ℂ) • f ω = P ∧ ∃ W : ℝ → HOp ι,
      (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (W ω).IsPositive ∧ HasFiniteTrace
      (W ω)) ∧ ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), f ω =
      ((1 - ε : ℝ) : ℂ) • f₁ ω + (ε : ℂ) • W ω := by rfl

/-- Signal spectral density class `D_ε^2` with trace contamination and trace moment `p`. -/
def classDEps_2 {ι : Type*} (d τ : ℕ) (ε : ℝ) (f₁ : ℝ → HOp ι) (p : ℝ) : Set (ℝ → HOp ι) :=
  {f | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ HasFiniteTrace (f ω)) ∧
    IntervalIntegrable (fun ω ↦ incWeight d τ ω * opTrace (f ω)) volume (-Real.pi) Real.pi ∧
    (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * opTrace (f ω) = p ∧
    ∃ W : ℝ → HOp ι, (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (W ω).IsPositive ∧ HasFiniteTrace (W ω)) ∧ ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi)
      Real.pi), opTrace (f ω) = (1 - ε) * opTrace (f₁ ω) + ε * opTrace (W ω)}

theorem classDEps_2_def {ι : Type*} (d τ : ℕ) (ε : ℝ) (f₁ : ℝ → HOp ι) (p : ℝ) :
    classDEps_2 d τ ε f₁ p = {f | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ HasFiniteTrace (f ω)) ∧ IntervalIntegrable
      (fun ω ↦ incWeight d τ ω * opTrace (f ω)) volume (-Real.pi) Real.pi ∧ (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * opTrace (f ω) = p ∧ ∃ W : ℝ → HOp ι,
      (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (W ω).IsPositive ∧ HasFiniteTrace
      (W ω)) ∧ ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), opTrace (f ω) =
      (1 - ε) * opTrace (f₁ ω) + ε * opTrace (W ω)} := by rfl

@[simp] theorem mem_classDEps_2_iff {ι : Type*} {d τ : ℕ} {ε : ℝ} {f₁ : ℝ → HOp ι} {p : ℝ}
    {f : ℝ → HOp ι} : f ∈ classDEps_2 d τ ε f₁ p ↔ (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi)
      Real.pi), (f ω).IsPositive ∧ HasFiniteTrace (f ω)) ∧ IntervalIntegrable
      (fun ω ↦ incWeight d τ ω * opTrace (f ω)) volume (-Real.pi) Real.pi ∧ (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * opTrace (f ω) = p ∧ ∃ W : ℝ → HOp ι,
      (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (W ω).IsPositive ∧ HasFiniteTrace
      (W ω)) ∧ ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), opTrace (f ω) =
      (1 - ε) * opTrace (f₁ ω) + ε * opTrace (W ω) := by rfl

/-- Signal spectral density class `D_ε^3` with diagonal-entry contamination and moments `p k`. -/
def classDEps_3 {ι : Type*} (d τ : ℕ) (ε : ℝ) (f₁ : ℝ → HOp ι) (p : ι → ℝ) : Set (ℝ → HOp ι) :=
  {f | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (f ω).IsPositive) ∧ (∀ k : ι,
      IntervalIntegrable (fun ω ↦ incWeight d τ ω * (opEntry (f ω) k k).re) volume (-Real.pi)
      Real.pi) ∧ (∀ k : ι, (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω *
      (opEntry (f ω) k k).re = p k) ∧ ∃ W : ℝ → HOp ι, (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi)
      Real.pi), (W ω).IsPositive) ∧ ∀ k : ι, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (opEntry (f ω) k k).re = (1 - ε) * (opEntry (f₁ ω) k k).re + ε * (opEntry (W ω) k k).re}

theorem classDEps_3_def {ι : Type*} (d τ : ℕ) (ε : ℝ) (f₁ : ℝ → HOp ι) (p : ι → ℝ) :
    classDEps_3 d τ ε f₁ p = {f | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive) ∧ (∀ k : ι, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (opEntry (f ω) k k).re) volume (-Real.pi) Real.pi) ∧ (∀ k : ι, (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * (opEntry (f ω) k k).re = p k) ∧
      ∃ W : ℝ → HOp ι, (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (W ω).IsPositive) ∧
      ∀ k : ι, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (opEntry (f ω) k k).re =
      (1 - ε) * (opEntry (f₁ ω) k k).re + ε * (opEntry (W ω) k k).re} := by rfl

@[simp] theorem mem_classDEps_3_iff {ι : Type*} {d τ : ℕ} {ε : ℝ} {f₁ : ℝ → HOp ι} {p : ι → ℝ}
    {f : ℝ → HOp ι} : f ∈ classDEps_3 d τ ε f₁ p ↔ (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi)
      Real.pi), (f ω).IsPositive) ∧ (∀ k : ι, IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      (opEntry (f ω) k k).re) volume (-Real.pi) Real.pi) ∧ (∀ k : ι, (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * (opEntry (f ω) k k).re = p k) ∧
      ∃ W : ℝ → HOp ι, (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (W ω).IsPositive) ∧
      ∀ k : ι, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (opEntry (f ω) k k).re =
      (1 - ε) * (opEntry (f₁ ω) k k).re + ε * (opEntry (W ω) k k).re := by rfl

/-- Signal spectral density class `D_ε^4` with `B₁`-pairing contamination and moment `p`. -/
def classDEps_4 {ι : Type*} (d τ : ℕ) (ε : ℝ) (f₁ : ℝ → HOp ι) (B₁ : HOp ι) (p : ℝ) :
    Set (ℝ → HOp ι) :=
  {f | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ HasFiniteTrace (f ω)) ∧
    IntervalIntegrable (fun ω ↦ incWeight d τ ω * opInner B₁ (f ω)) volume (-Real.pi) Real.pi ∧
    (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * opInner B₁ (f ω) = p ∧
    ∃ W : ℝ → HOp ι, (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (W ω).IsPositive ∧ HasFiniteTrace (W ω)) ∧ ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi)
      Real.pi), opInner B₁ (f ω) = (1 - ε) * opInner B₁ (f₁ ω) + ε * opInner B₁ (W ω)}

theorem classDEps_4_def {ι : Type*} (d τ : ℕ) (ε : ℝ) (f₁ : ℝ → HOp ι) (B₁ : HOp ι) (p : ℝ) :
    classDEps_4 d τ ε f₁ B₁ p = {f | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ HasFiniteTrace (f ω)) ∧ IntervalIntegrable (fun ω ↦ incWeight d τ ω *
      opInner B₁ (f ω)) volume (-Real.pi) Real.pi ∧ (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
      incWeight d τ ω * opInner B₁ (f ω) = p ∧ ∃ W : ℝ → HOp ι, (∀ᵐ ω ∂volume.restrict (Set.Ioc
      (-Real.pi) Real.pi), (W ω).IsPositive ∧ HasFiniteTrace (W ω)) ∧ ∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), opInner B₁ (f ω) =
      (1 - ε) * opInner B₁ (f₁ ω) + ε * opInner B₁ (W ω)} := by rfl

@[simp] theorem mem_classDEps_4_iff {ι : Type*} {d τ : ℕ} {ε : ℝ} {f₁ : ℝ → HOp ι} {B₁ : HOp ι}
    {p : ℝ} {f : ℝ → HOp ι} : f ∈ classDEps_4 d τ ε f₁ B₁ p ↔ (∀ᵐ ω ∂volume.restrict
      (Set.Ioc (-Real.pi) Real.pi), (f ω).IsPositive ∧ HasFiniteTrace (f ω)) ∧
      IntervalIntegrable (fun ω ↦ incWeight d τ ω * opInner B₁ (f ω)) volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * opInner B₁ (f ω) = p ∧
      ∃ W : ℝ → HOp ι, (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (W ω).IsPositive ∧ HasFiniteTrace (W ω)) ∧ ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi)
      Real.pi), opInner B₁ (f ω) = (1 - ε) * opInner B₁ (f₁ ω) + ε * opInner B₁ (W ω) := by rfl

/-- Noise spectral density class `D_V^{U1}` of positive trace-class densities satisfying
operator Loewner bounds `V ≤ g ≤ U` and operator integral moment `Q`. -/
def classDVU_1 {ι : Type*} (V U : ℝ → HOp ι) (Q : HOp ι) : Set (ℝ → HOp ι) :=
  {g | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (g ω).IsPositive ∧
      HasFiniteTrace (g ω) ∧ LoewnerLe (V ω) (g ω) ∧ LoewnerLe (g ω) (U ω)) ∧
    IntervalIntegrable g volume (-Real.pi) Real.pi ∧
    (2 * Real.pi : ℂ)⁻¹ • ∫ ω in (-Real.pi)..Real.pi, g ω = Q}

theorem classDVU_1_def {ι : Type*} (V U : ℝ → HOp ι) (Q : HOp ι) :
    classDVU_1 V U Q = {g | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (g ω).IsPositive ∧
      HasFiniteTrace (g ω) ∧ LoewnerLe (V ω) (g ω) ∧ LoewnerLe (g ω) (U ω)) ∧
      IntervalIntegrable g volume (-Real.pi) Real.pi ∧
      (2 * Real.pi : ℂ)⁻¹ • ∫ ω in (-Real.pi)..Real.pi, g ω = Q} := by rfl

@[simp] theorem mem_classDVU_1_iff {ι : Type*} {V U : ℝ → HOp ι} {Q : HOp ι} {g : ℝ → HOp ι} :
    g ∈ classDVU_1 V U Q ↔ (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (g ω).IsPositive ∧
      HasFiniteTrace (g ω) ∧ LoewnerLe (V ω) (g ω) ∧ LoewnerLe (g ω) (U ω)) ∧
      IntervalIntegrable g volume (-Real.pi) Real.pi ∧
      (2 * Real.pi : ℂ)⁻¹ • ∫ ω in (-Real.pi)..Real.pi, g ω = Q := by rfl

/-- Noise spectral density class `D_V^{U2}` with trace bounds `Tr V ≤ Tr g ≤ Tr U` and
moment `q`. -/
def classDVU_2 {ι : Type*} (V U : ℝ → HOp ι) (q : ℝ) : Set (ℝ → HOp ι) :=
  {g | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (g ω).IsPositive ∧
      HasFiniteTrace (g ω) ∧ opTrace (V ω) ≤ opTrace (g ω) ∧ opTrace (g ω) ≤ opTrace (U ω)) ∧
    IntervalIntegrable (fun ω ↦ opTrace (g ω)) volume (-Real.pi) Real.pi ∧
    (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, opTrace (g ω) = q}

theorem classDVU_2_def {ι : Type*} (V U : ℝ → HOp ι) (q : ℝ) :
    classDVU_2 V U q = {g | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (g ω).IsPositive ∧
      HasFiniteTrace (g ω) ∧ opTrace (V ω) ≤ opTrace (g ω) ∧ opTrace (g ω) ≤ opTrace (U ω)) ∧
      IntervalIntegrable (fun ω ↦ opTrace (g ω)) volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, opTrace (g ω) = q} := by rfl

@[simp] theorem mem_classDVU_2_iff {ι : Type*} {V U : ℝ → HOp ι} {q : ℝ} {g : ℝ → HOp ι} :
    g ∈ classDVU_2 V U q ↔ (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (g ω).IsPositive ∧
      HasFiniteTrace (g ω) ∧ opTrace (V ω) ≤ opTrace (g ω) ∧ opTrace (g ω) ≤ opTrace (U ω)) ∧
      IntervalIntegrable (fun ω ↦ opTrace (g ω)) volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, opTrace (g ω) = q := by rfl

/-- Noise spectral density class `D_V^{U3}` with diagonal entry bounds `v_{kk} ≤ g_{kk} ≤ u_{kk}`
and moments `q k`. -/
def classDVU_3 {ι : Type*} (V U : ℝ → HOp ι) (q : ι → ℝ) : Set (ℝ → HOp ι) :=
  {g | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (g ω).IsPositive) ∧
    (∀ k : ι, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (opEntry (V ω) k k).re ≤ (opEntry (g ω) k k).re ∧
      (opEntry (g ω) k k).re ≤ (opEntry (U ω) k k).re) ∧
    (∀ k : ι, IntervalIntegrable (fun ω ↦ (opEntry (g ω) k k).re) volume (-Real.pi) Real.pi) ∧
    ∀ k : ι, (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, (opEntry (g ω) k k).re = q k}

theorem classDVU_3_def {ι : Type*} (V U : ℝ → HOp ι) (q : ι → ℝ) :
    classDVU_3 V U q = {g | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (g ω).IsPositive) ∧ (∀ k : ι, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (opEntry (V ω) k k).re ≤ (opEntry (g ω) k k).re ∧ (opEntry (g ω) k k).re ≤
        (opEntry (U ω) k k).re) ∧ (∀ k : ι, IntervalIntegrable (fun ω ↦ (opEntry (g ω) k k).re)
      volume (-Real.pi) Real.pi) ∧ ∀ k : ι, (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
      (opEntry (g ω) k k).re = q k} := by rfl

@[simp] theorem mem_classDVU_3_iff {ι : Type*} {V U : ℝ → HOp ι} {q : ι → ℝ} {g : ℝ → HOp ι} :
    g ∈ classDVU_3 V U q ↔ (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (g ω).IsPositive) ∧ (∀ k : ι, ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
        (opEntry (V ω) k k).re ≤ (opEntry (g ω) k k).re ∧ (opEntry (g ω) k k).re ≤
        (opEntry (U ω) k k).re) ∧ (∀ k : ι, IntervalIntegrable (fun ω ↦ (opEntry (g ω) k k).re)
      volume (-Real.pi) Real.pi) ∧ ∀ k : ι, (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
      (opEntry (g ω) k k).re = q k := by rfl

/-- Noise spectral density class `D_V^{U4}` with `B₂`-pairing bounds and moment `q`. -/
def classDVU_4 {ι : Type*} (V U : ℝ → HOp ι) (B₂ : HOp ι) (q : ℝ) : Set (ℝ → HOp ι) :=
  {g | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (g ω).IsPositive ∧
      HasFiniteTrace (g ω) ∧ opInner B₂ (V ω) ≤ opInner B₂ (g ω) ∧
      opInner B₂ (g ω) ≤ opInner B₂ (U ω)) ∧
    IntervalIntegrable (fun ω ↦ opInner B₂ (g ω)) volume (-Real.pi) Real.pi ∧
    (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, opInner B₂ (g ω) = q}

theorem classDVU_4_def {ι : Type*} (V U : ℝ → HOp ι) (B₂ : HOp ι) (q : ℝ) :
    classDVU_4 V U B₂ q = {g | (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (g ω).IsPositive ∧ HasFiniteTrace (g ω) ∧ opInner B₂ (V ω) ≤ opInner B₂ (g ω) ∧
      opInner B₂ (g ω) ≤ opInner B₂ (U ω)) ∧ IntervalIntegrable (fun ω ↦ opInner B₂ (g ω))
      volume (-Real.pi) Real.pi ∧ (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
      opInner B₂ (g ω) = q} := by rfl

@[simp] theorem mem_classDVU_4_iff {ι : Type*} {V U : ℝ → HOp ι} {B₂ : HOp ι} {q : ℝ}
    {g : ℝ → HOp ι} : g ∈ classDVU_4 V U B₂ q ↔ (∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi)
      Real.pi), (g ω).IsPositive ∧ HasFiniteTrace (g ω) ∧ opInner B₂ (V ω) ≤ opInner B₂ (g ω) ∧
      opInner B₂ (g ω) ≤ opInner B₂ (U ω)) ∧ IntervalIntegrable (fun ω ↦ opInner B₂ (g ω))
      volume (-Real.pi) Real.pi ∧ (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
      opInner B₂ (g ω) = q := by rfl

/-- Any `f ∈ classDEps_1 d τ ε f₁ P` with `0 ≤ ε` satisfies `(1 - ε) • f₁ ω ≤ f ω` a.e. -/
theorem loewnerLe_of_mem_classDEps_1 {ι : Type*} {d τ : ℕ} {ε : ℝ} {f₁ : ℝ → HOp ι}
    {P : HOp ι} {f : ℝ → HOp ι} (hε : 0 ≤ ε) (hf : f ∈ classDEps_1 d τ ε f₁ P) :
    ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      LoewnerLe (((1 - ε : ℝ) : ℂ) • f₁ ω) (f ω) := by
  obtain ⟨_, _, _, W, hW_pos, hf_eq⟩ := mem_classDEps_1_iff.mp hf
  filter_upwards [hW_pos, hf_eq] with ω hW hω
  rw [loewnerLe_iff, hω, add_sub_cancel_left]; exact isPositive_ofReal_smul hε hW.1

/-- Any `f ∈ classDEps_2 d τ ε f₁ p` with `0 ≤ ε` satisfies
`(1 - ε) * opTrace (f₁ ω) ≤ opTrace (f ω)` a.e. -/
theorem trace_ge_of_mem_classDEps_2 {ι : Type*} {d τ : ℕ} {ε : ℝ} {f₁ : ℝ → HOp ι} {p : ℝ}
    {f : ℝ → HOp ι} (hε : 0 ≤ ε) (hf : f ∈ classDEps_2 d τ ε f₁ p) :
    ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (1 - ε) * opTrace (f₁ ω) ≤ opTrace (f ω) := by
  obtain ⟨_, _, _, W, hW_pos, hf_eq⟩ := mem_classDEps_2_iff.mp hf
  filter_upwards [hW_pos, hf_eq] with ω hW hω
  rw [hω]; linarith [mul_nonneg hε (opTrace_nonneg_of_isPositive hW.1)]

/-- Any `f ∈ classDEps_3 d τ ε f₁ p` with `0 ≤ ε` satisfies
`(1 - ε) * (opEntry (f₁ ω) k k).re ≤ (opEntry (f ω) k k).re` a.e. for each `k`. -/
theorem diag_ge_of_mem_classDEps_3 {ι : Type*} {d τ : ℕ} {ε : ℝ} {f₁ : ℝ → HOp ι}
    {p : ι → ℝ} {f : ℝ → HOp ι} (hε : 0 ≤ ε) (hf : f ∈ classDEps_3 d τ ε f₁ p) (k : ι) :
    ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (1 - ε) * (opEntry (f₁ ω) k k).re ≤ (opEntry (f ω) k k).re := by
  obtain ⟨_, _, _, W, hW_pos, hf_eq⟩ := mem_classDEps_3_iff.mp hf
  filter_upwards [hW_pos, hf_eq k] with ω hW hω
  rw [hω]; linarith [mul_nonneg hε (opEntry_re_nonneg_of_isPositive hW k)]

/-- Any `f ∈ classDEps_4 d τ ε f₁ B₁ p` with `0 ≤ ε` and `B₁.IsPositive` satisfies
`(1 - ε) * opInner B₁ (f₁ ω) ≤ opInner B₁ (f ω)` a.e. -/
theorem opInner_ge_of_mem_classDEps_4 {ι : Type*} {d τ : ℕ} {ε : ℝ} {f₁ : ℝ → HOp ι}
    {B₁ : HOp ι} {p : ℝ} {f : ℝ → HOp ι} (hε : 0 ≤ ε) (hB₁ : B₁.IsPositive)
    (hf : f ∈ classDEps_4 d τ ε f₁ B₁ p) :
    ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (1 - ε) * opInner B₁ (f₁ ω) ≤ opInner B₁ (f ω) := by
  obtain ⟨_, _, _, W, hW_pos, hf_eq⟩ := mem_classDEps_4_iff.mp hf
  filter_upwards [hW_pos, hf_eq] with ω hW hω
  rw [hω]; linarith [mul_nonneg hε (opInner_nonneg_of_isPositive hB₁ hW.1 hW.2)]

private lemma tonelli_diag_sum {ι : Type*} [Countable ι] {c : ι → ℝ} {φ : ι → ℝ → ℝ}
    {m : ι → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hφ_nn : ∀ k, ∀ᵐ ω ∂Iocπ, 0 ≤ φ k ω)
    (hφ_int : ∀ k, IntervalIntegrable (φ k) volume (-Real.pi) Real.pi)
    (hm_eq : ∀ k, (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, φ k ω = m k)
    (hsum : Summable fun k ↦ c k * m k) :
    (∀ᵐ ω ∂Iocπ, Summable fun k ↦ c k * φ k ω) ∧
      IntervalIntegrable (fun ω ↦ ∑' k, c k * φ k ω) volume (-Real.pi) Real.pi ∧
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, (∑' k, c k * φ k ω) = ∑' k, c k * m k := by
  let ψ : ι → ℝ → ℝ := fun k ω ↦ c k * φ k ω
  have hψ_nn : ∀ k, ∀ᵐ ω ∂Iocπ, 0 ≤ ψ k ω := fun k ↦ (hφ_nn k).mono fun _ h ↦ mul_nonneg (hc_nn k) h
  have hall : ∀ᵐ ω ∂Iocπ, ∀ k, 0 ≤ ψ k ω := ae_all_iff.mpr hψ_nn
  have hIoc : ∀ k, IntegrableOn (ψ k) (Set.Ioc (-Real.pi) Real.pi) volume := fun k ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi).mp ((hφ_int k).const_mul (c k))
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hm_nn : ∀ k, 0 ≤ m k := fun k ↦ by
    rw [← hm_eq k, intervalIntegral.integral_of_le neg_pi_le_pi]
    exact mul_nonneg (inv_nonneg.mpr (by positivity))
      (setIntegral_nonneg_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp (hφ_nn k)))
  have hcm_nn : ∀ k, 0 ≤ 2 * Real.pi * (c k * m k) :=
    fun k ↦ mul_nonneg (by positivity) (mul_nonneg (hc_nn k) (hm_nn k))
  have hψ_int : ∀ k, ∫ ω in Set.Ioc (-Real.pi) Real.pi, ψ k ω = 2 * Real.pi * (c k * m k) :=
    fun k ↦ by rw [← intervalIntegral.integral_of_le neg_pi_le_pi,
      intervalIntegral.integral_const_mul, ← hm_eq k]; field_simp [h2pi]
  have hlin : ∫⁻ ω, ∑' k, ENNReal.ofReal (ψ k ω) ∂Iocπ =
      ENNReal.ofReal (∑' k, 2 * Real.pi * (c k * m k)) := by
    rw [lintegral_tsum fun k ↦ (hIoc k).aemeasurable.ennreal_ofReal]
    calc ∑' k, ∫⁻ ω, ENNReal.ofReal (ψ k ω) ∂Iocπ = ∑' k, ENNReal.ofReal (2 * Real.pi *
          (c k * m k)) := tsum_congr fun k ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hIoc k) (hψ_nn k), hψ_int k]
      _ = ENNReal.ofReal (∑' k, 2 * Real.pi * (c k * m k)) :=
          (ENNReal.ofReal_tsum_of_nonneg hcm_nn (hsum.mul_left _)).symm
  have hmeas_enn : AEMeasurable (fun ω ↦ ∑' k, ENNReal.ofReal (ψ k ω)) Iocπ :=
    AEMeasurable.tsum fun k ↦ (hIoc k).aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ ω ∂Iocπ, ∑' k, ENNReal.ofReal (ψ k ω) < ⊤ :=
    ae_lt_top' hmeas_enn (by rw [hlin]; exact ENNReal.ofReal_ne_top)
  have hsum_ae : ∀ᵐ ω ∂Iocπ, Summable fun k ↦ ψ k ω := by
    filter_upwards [hall, hlt] with ω hnn hω
    exact (ENNReal.summable_toReal hω.ne).congr fun k ↦ ENNReal.toReal_ofReal (hnn k)
  have hof : (fun ω ↦ ENNReal.ofReal (∑' k, ψ k ω)) =ᵐ[Iocπ]
      fun ω ↦ ∑' k, ENNReal.ofReal (ψ k ω) := by
    filter_upwards [hall, hsum_ae] with ω hnn hs; exact ENNReal.ofReal_tsum_of_nonneg hnn hs
  have haes : AEStronglyMeasurable (fun ω ↦ ∑' k, ψ k ω) Iocπ := by
    refine hmeas_enn.ennreal_toReal.aestronglyMeasurable.congr ?_
    filter_upwards [hof, hall, hsum_ae] with ω h1 hnn _
    rw [← h1, ENNReal.toReal_ofReal (tsum_nonneg hnn)]
  refine ⟨hsum_ae, (intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi).mpr ⟨haes, ?_⟩, ?_⟩
  · rw [HasFiniteIntegral, lintegral_congr_ae (by
        filter_upwards [hall, hof] with ω hnn h1
        rw [Real.eNorm_of_nonneg (tsum_nonneg hnn), h1]), hlin]
    exact ENNReal.ofReal_lt_top
  · rw [intervalIntegral.integral_of_le neg_pi_le_pi, integral_eq_lintegral_of_nonneg_ae
      (hall.mono fun _ h ↦ tsum_nonneg h) haes, lintegral_congr_ae hof, hlin,
      ENNReal.toReal_ofReal (tsum_nonneg hcm_nn), tsum_mul_left]; field_simp [h2pi]

/-- When `[Countable ι]`, `0 < τ`, and `Summable p`, every `f ∈ classDEps_3 d τ ε f₁ p` has
finite trace a.e. on `(-π, π]`. -/
theorem ae_hasFiniteTrace_of_mem_classDEps_3 {ι : Type*} [Countable ι] {d τ : ℕ} (hτ : 0 < τ)
    {ε : ℝ} {f₁ : ℝ → HOp ι} {p : ι → ℝ} {f : ℝ → HOp ι}
    (hp_sum : Summable p) (hf : f ∈ classDEps_3 d τ ε f₁ p) :
    ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), HasFiniteTrace (f ω) := by
  obtain ⟨hf_pos, hf_int, hf_mom, _⟩ := mem_classDEps_3_iff.mp hf
  have hton := tonelli_diag_sum (c := fun _ : ι ↦ (1 : ℝ)) (φ := fun k ω ↦ incWeight d τ ω *
    (opEntry (f ω) k k).re) (m := p) (fun _ ↦ zero_le_one) (fun k ↦ hf_pos.mono fun _ hω ↦
    mul_nonneg (incWeight_nonneg d τ _) (opEntry_re_nonneg_of_isPositive hω k))
    hf_int hf_mom (by simpa using hp_sum)
  filter_upwards [hton.1, ae_ne_zero_and_cexp_ne_one hτ] with ω hsum ⟨hω, hexp⟩
  exact (hasFiniteTrace_iff _).mpr ((hsum.mul_left (incWeight d τ ω)⁻¹).congr fun k ↦ by
    field_simp [incWeight_ne_zero (d := d) hω hexp])

/-- When `[Countable ι]` and `Summable q`, every `g ∈ classDVU_3 V U q` has finite trace a.e. on
`(-π, π]`. -/
theorem ae_hasFiniteTrace_of_mem_classDVU_3 {ι : Type*} [Countable ι] {V U : ℝ → HOp ι}
    {q : ι → ℝ} {g : ℝ → HOp ι} (hq_sum : Summable q) (hg : g ∈ classDVU_3 V U q) :
    ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), HasFiniteTrace (g ω) := by
  obtain ⟨hg_pos, _, hg_int, hg_mom⟩ := mem_classDVU_3_iff.mp hg
  have hton := tonelli_diag_sum (c := fun _ : ι ↦ (1 : ℝ)) (φ := fun k ω ↦ (opEntry (g ω) k k).re)
    (m := q) (fun _ ↦ zero_le_one) (fun k ↦ hg_pos.mono fun _ hω ↦
    opEntry_re_nonneg_of_isPositive hω k) hg_int hg_mom (by simpa using hq_sum)
  filter_upwards [hton.1] with ω hsum; simpa [hasFiniteTrace_iff] using hsum

end DensityClasses

/-! ### 2. Sharp KKT Optimality Lemmas for `D_ε^k` and `D_V^{Uk}` (`k = 1, 2, 3, 4`) -/

section KKT_Optimality

private def pairingCLM {ι : Type*} (u : HVec ι) : HOp ι →L[ℝ] ℝ :=
  Complex.reCLM.comp (((innerSL ℂ (conjVec u)).comp
    (ContinuousLinearMap.apply ℂ (HVec ι) (conjVec u))).restrictScalars ℝ)

private lemma ii_opInner {ι : Type*} {w : ℝ → ℝ} {u : ℝ → HVec ι} {M : ℝ → HOp ι}
    (hM_pos : ∀ᵐ ω ∂Iocπ, (M ω).IsPositive) (hM_int : IntervalIntegrable
      (fun ω ↦ w ω * (spectralPairing (M ω) (u ω) (u ω)).re) volume (-Real.pi) Real.pi) :
    IntervalIntegrable (fun ω ↦ w ω * opInner (rankOne ℂ (conjVec (u ω)) (conjVec (u ω))) (M ω))
      volume (-Real.pi) Real.pi := by
  refine hM_int.congr_ae ?_; rw [Set.uIoc_of_le neg_pi_le_pi]
  exact hM_pos.mono fun _ hω ↦ congrArg (w _ * ·)
    (spectralPairing_eq_opInner_rankOne_conjVec (u _) hω.isSelfAdjoint)

private lemma linearError_pairing_const {ι : Type*} {w : ℝ → ℝ} {M : ℝ → HOp ι} {P : HOp ι}
    (α : HVec ι) (hM_pos : ∀ᵐ ω ∂Iocπ, (M ω).IsPositive)
    (hM_int : IntervalIntegrable (fun ω ↦ (w ω : ℂ) • M ω) volume (-Real.pi) Real.pi)
    (hM_mom : (2 * Real.pi : ℂ)⁻¹ • ∫ ω in (-Real.pi)..Real.pi, (w ω : ℂ) • M ω = P) :
    IntervalIntegrable (fun ω ↦ w ω * opInner (rankOne ℂ (conjVec α) (conjVec α)) (M ω)) volume
      (-Real.pi) Real.pi ∧ ∫ ω in (-Real.pi)..Real.pi, w ω * opInner (rankOne ℂ (conjVec α)
      (conjVec α)) (M ω) = (2 * Real.pi) * (spectralPairing P α α).re := by
  let L : HOp ι →L[ℝ] ℝ := pairingCLM α
  have hLa : ∀ N : HOp ι, L N = (spectralPairing N α α).re := fun _ ↦ by
    rw [spectralPairing_def]; rfl
  have hL_smul : ∀ ω, L ((w ω : ℂ) • M ω) = w ω * (spectralPairing (M ω) α α).re := fun ω ↦ by
    rw [hLa, spectralPairing_op_smul, re_ofReal_mul]
  have hL_int : IntervalIntegrable (fun ω ↦ w ω * (spectralPairing (M ω) α α).re) volume
      (-Real.pi) Real.pi := ((intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi).mpr
    (L.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi).mp
      hM_int))).congr fun ω _ ↦ hL_smul ω
  have hae : (fun ω ↦ w ω * (spectralPairing (M ω) α α).re) =ᵐ[volume.restrict (Set.uIoc
      (-Real.pi) Real.pi)] fun ω ↦ w ω * opInner (rankOne ℂ (conjVec α) (conjVec α)) (M ω) := by
    rw [Set.uIoc_of_le neg_pi_le_pi]; exact hM_pos.mono fun _ hω ↦ congrArg (w _ * ·)
      (spectralPairing_eq_opInner_rankOne_conjVec α hω.isSelfAdjoint)
  refine ⟨hL_int.congr_ae hae, ?_⟩; rw [← intervalIntegral.integral_congr_ae_restrict hae]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hmom_eq : ∫ ω in (-Real.pi)..Real.pi, (w ω : ℂ) • M ω = (2 * Real.pi : ℂ) • P := by
    rw [← hM_mom, smul_smul, mul_inv_cancel₀ h2pi, one_smul]
  rw [show (fun ω ↦ w ω * (spectralPairing (M ω) α α).re) = fun ω ↦ L ((w ω : ℂ) • M ω) from
      (funext hL_smul).symm, L.intervalIntegral_comp_comm hM_int, hmom_eq, hLa,
    spectralPairing_op_smul, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    re_ofReal_mul]

/-- Weighted moment constancy for `classDEps_1` densities paired with a rank-one matrix. -/
theorem linearErrorF_const_of_mem_classDEps_1 {ι : Type*} {d τ : ℕ} {ε : ℝ}
    {f₁ : ℝ → HOp ι} {P : HOp ι} {f : ℝ → HOp ι} (α : HVec ι) (hf : f ∈ classDEps_1 d τ ε f₁ P) :
    IntervalIntegrable (fun ω ↦ incWeight d τ ω * opInner (rankOne ℂ (conjVec α) (conjVec α))
      (f ω)) volume (-Real.pi) Real.pi ∧ ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * opInner
      (rankOne ℂ (conjVec α) (conjVec α)) (f ω) = (2 * Real.pi) * (spectralPairing P α α).re := by
  obtain ⟨hf_pos, hf_int, hf_mom, _⟩ := mem_classDEps_1_iff.mp hf
  exact linearError_pairing_const α (hf_pos.mono fun _ h ↦ h.1) hf_int hf_mom

/-- Moment constancy for `classDVU_1` noise densities paired with a rank-one matrix. -/
theorem linearErrorG_const_of_mem_classDVU_1 {ι : Type*} {V U : ℝ → HOp ι} {Q : HOp ι}
    {g : ℝ → HOp ι} (β : HVec ι) (hg : g ∈ classDVU_1 V U Q) :
    IntervalIntegrable (fun ω ↦ opInner (rankOne ℂ (conjVec β) (conjVec β)) (g ω)) volume
      (-Real.pi) Real.pi ∧ ∫ ω in (-Real.pi)..Real.pi, opInner (rankOne ℂ (conjVec β) (conjVec β))
      (g ω) = (2 * Real.pi) * (spectralPairing Q β β).re := by
  obtain ⟨hg_pos, hg_int, hg_mom⟩ := mem_classDVU_1_iff.mp hg
  simpa using linearError_pairing_const (w := fun _ ↦ 1) β (hg_pos.mono fun _ h ↦ h.1)
    (by simpa using hg_int) (by simpa using hg_mom)

private lemma intervalIntegral_opInner_le {ι : Type*} (w : ℝ → ℝ) {u : ℝ → HVec ι}
    {M₀ M : ℝ → HOp ι} {Φ₀ Φ : ℝ → ℝ} (hM₀_pos : ∀ᵐ ω ∂Iocπ, (M₀ ω).IsPositive)
    (hM_pos : ∀ᵐ ω ∂Iocπ, (M ω).IsPositive)
    (hM₀_int : IntervalIntegrable (fun ω ↦ w ω * (spectralPairing (M₀ ω) (u ω) (u ω)).re) volume
      (-Real.pi) Real.pi) (hM_int : IntervalIntegrable (fun ω ↦ w ω * (spectralPairing (M ω)
      (u ω) (u ω)).re) volume (-Real.pi) Real.pi) (hΦ₀_int : IntervalIntegrable Φ₀ volume
      (-Real.pi) Real.pi) (hΦ_int : IntervalIntegrable Φ volume (-Real.pi) Real.pi)
    (hΦ_eq : ∫ ω in (-Real.pi)..Real.pi, Φ ω = ∫ ω in (-Real.pi)..Real.pi, Φ₀ ω)
    (hpt : ∀ᵐ ω ∂Iocπ, w ω * opInner (rankOne ℂ (conjVec (u ω)) (conjVec (u ω))) (M ω) - Φ ω ≤
      w ω * opInner (rankOne ℂ (conjVec (u ω)) (conjVec (u ω))) (M₀ ω) - Φ₀ ω) :
    (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, w ω * (spectralPairing (M ω) (u ω) (u ω)).re ≤
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
        w ω * (spectralPairing (M₀ ω) (u ω) (u ω)).re := by
  have hi := ii_opInner hM_pos hM_int; have hi₀ := ii_opInner hM₀_pos hM₀_int
  have hmono : ∫ ω in (-Real.pi)..Real.pi, (w ω * opInner (rankOne ℂ (conjVec (u ω))
      (conjVec (u ω))) (M ω) - Φ ω) ≤ ∫ ω in (-Real.pi)..Real.pi, (w ω * opInner (rankOne ℂ
      (conjVec (u ω)) (conjVec (u ω))) (M₀ ω) - Φ₀ ω) := by
    refine intervalIntegral.integral_mono_ae_restrict neg_pi_le_pi (hi.sub hΦ_int)
      (hi₀.sub hΦ₀_int) ?_
    dsimp only [Iocπ] at hpt; rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hpt
  rw [intervalIntegral.integral_sub hi hΦ_int, intervalIntegral.integral_sub hi₀ hΦ₀_int,
    hΦ_eq] at hmono
  have hcongr : ∀ {N : ℝ → HOp ι}, (∀ᵐ ω ∂Iocπ, (N ω).IsPositive) →
      ∫ ω in (-Real.pi)..Real.pi, w ω * (spectralPairing (N ω) (u ω) (u ω)).re =
        ∫ ω in (-Real.pi)..Real.pi,
          w ω * opInner (rankOne ℂ (conjVec (u ω)) (conjVec (u ω))) (N ω) := fun hN ↦ by
    refine intervalIntegral.integral_congr_ae_restrict ?_; rw [Set.uIoc_of_le neg_pi_le_pi]
    exact hN.mono fun _ hω ↦ congrArg (w _ * ·)
      (spectralPairing_eq_opInner_rankOne_conjVec (u _) hω.isSelfAdjoint)
  rw [hcongr hM_pos, hcongr hM₀_pos]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (by positivity))

private lemma linearErrorG_le {ι : Type*} {u : ℝ → HVec ι} {M₀ M : ℝ → HOp ι} {Φ₀ Φ : ℝ → ℝ}
    (hM₀_pos : ∀ᵐ ω ∂Iocπ, (M₀ ω).IsPositive) (hM_pos : ∀ᵐ ω ∂Iocπ, (M ω).IsPositive)
    (hM₀_int : IntervalIntegrable (fun ω ↦ (spectralPairing (M₀ ω) (u ω) (u ω)).re) volume
      (-Real.pi) Real.pi) (hM_int : IntervalIntegrable (fun ω ↦ (spectralPairing (M ω) (u ω)
      (u ω)).re) volume (-Real.pi) Real.pi) (hΦ₀_int : IntervalIntegrable Φ₀ volume (-Real.pi)
      Real.pi) (hΦ_int : IntervalIntegrable Φ volume (-Real.pi) Real.pi)
    (hΦ_eq : ∫ ω in (-Real.pi)..Real.pi, Φ ω = ∫ ω in (-Real.pi)..Real.pi, Φ₀ ω)
    (hpt : ∀ᵐ ω ∂Iocπ, opInner (rankOne ℂ (conjVec (u ω)) (conjVec (u ω))) (M ω) - Φ ω ≤
      opInner (rankOne ℂ (conjVec (u ω)) (conjVec (u ω))) (M₀ ω) - Φ₀ ω) :
    linearErrorG u M ≤ linearErrorG u M₀ := by
  simpa [linearErrorG_def] using intervalIntegral_opInner_le (fun _ ↦ (1 : ℝ)) hM₀_pos hM_pos
    (by simpa using hM₀_int) (by simpa using hM_int) hΦ₀_int hΦ_int hΦ_eq
    (hpt.mono fun _ h ↦ by simpa using h)

/-- Sharp KKT optimality lemma for `classDEps_1`. -/
theorem optimality_DEps_1 {ι : Type*} {d τ : ℕ} {ε : ℝ} {f₁ : ℝ → HOp ι} {P : HOp ι}
    {u_f : ℝ → HVec ι} {f₀ f : ℝ → HOp ι} {α_f : HVec ι} {Γ : ℝ → HOp ι} (hε : 0 ≤ ε)
    (hf₀ : f₀ ∈ classDEps_1 d τ ε f₁ P) (hf : f ∈ classDEps_1 d τ ε f₁ P)
    (hf₀_int : IntervalIntegrable (fun ω ↦ incWeight d τ ω * (spectralPairing (f₀ ω) (u_f ω)
      (u_f ω)).re) volume (-Real.pi) Real.pi) (hf_int : IntervalIntegrable (fun ω ↦ incWeight d
      τ ω * (spectralPairing (f ω) (u_f ω) (u_f ω)).re) volume (-Real.pi) Real.pi)
    (hR_eq : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), rankOne ℂ (conjVec (u_f ω))
      (conjVec (u_f ω)) = rankOne ℂ (conjVec α_f) (conjVec α_f) + Γ ω)
    (hΓ_neg : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (-Γ ω).IsPositive)
    (hΓ_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      Γ ω ∘L (f₀ ω - ((1 - ε : ℝ) : ℂ) • f₁ ω) = 0) :
    linearErrorF (incWeight d τ) u_f f ≤ linearErrorF (incWeight d τ) u_f f₀ := by
  obtain ⟨hf₀_pos, _, _, W₀, hW₀_pos, hf₀_eq⟩ := mem_classDEps_1_iff.mp hf₀
  obtain ⟨hf_pos, _, _, W, hW_pos, hf_eq⟩ := mem_classDEps_1_iff.mp hf
  have hΦ₀ := linearErrorF_const_of_mem_classDEps_1 α_f hf₀
  have hΦ := linearErrorF_const_of_mem_classDEps_1 α_f hf
  rw [linearErrorF_def, linearErrorF_def]
  refine intervalIntegral_opInner_le (incWeight d τ) (hf₀_pos.mono fun _ h ↦ h.1)
    (hf_pos.mono fun _ h ↦ h.1) hf₀_int hf_int hΦ₀.1 hΦ.1 (hΦ.2.trans hΦ₀.2.symm) ?_
  filter_upwards [hf₀_pos, hf_pos, hW₀_pos, hW_pos, hf₀_eq, hf_eq, hR_eq, hΓ_neg, hΓ_cs]
    with ω h0_pt h_pt hw0 hw h0_eq h_eq hR hΓn hcs
  have h_add := congrArg (opInner (Γ ω)) (by rw [h_eq, h0_eq]; abel :
    f ω + (ε : ℂ) • W₀ ω = f₀ ω + (ε : ℂ) • W ω)
  rw [opInner_add_right (Γ ω) h_pt.1 h_pt.2 (isPositive_ofReal_smul hε hw0.1)
      (hasFiniteTrace_ofReal_smul ε hw0.2), opInner_add_right (Γ ω) h0_pt.1 h0_pt.2
      (isPositive_ofReal_smul hε hw.1) (hasFiniteTrace_ofReal_smul ε hw.2)] at h_add
  have hcs0 : opInner (Γ ω) ((ε : ℂ) • W₀ ω) = 0 := by rw [opInner_def,
    show (ε : ℂ) • W₀ ω = f₀ ω - ((1 - ε : ℝ) : ℂ) • f₁ ω by rw [h0_eq, add_sub_cancel_left],
    hcs, opTrace_zero]
  have hΓW : opInner (Γ ω) ((ε : ℂ) • W ω) ≤ 0 := by
    have hp := opInner_nonneg_of_isPositive hΓn (isPositive_ofReal_smul hε hw.1)
      (hasFiniteTrace_ofReal_smul ε hw.2)
    rw [show -Γ ω = ((-1 : ℝ) : ℂ) • Γ ω by simp, opInner_smul_left] at hp; linarith
  have hRf : opInner (rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) (f ω) = opInner (rankOne ℂ
    (conjVec α_f) (conjVec α_f)) (f ω) + opInner (Γ ω) (f ω) := by
    rw [hR, opInner_add_left _ _ h_pt.1 h_pt.2]
  have hRf₀ : opInner (rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) (f₀ ω) = opInner (rankOne ℂ
    (conjVec α_f) (conjVec α_f)) (f₀ ω) + opInner (Γ ω) (f₀ ω) := by
    rw [hR, opInner_add_left _ _ h0_pt.1 h0_pt.2]
  nlinarith [incWeight_nonneg d τ ω]

private lemma optimality_DEps_inner {ι : Type*} {d τ : ℕ} {ε : ℝ} {f₁ : ℝ → HOp ι}
    {B₁ : HOp ι} {p : ℝ} {u_f : ℝ → HVec ι} {f₀ f : ℝ → HOp ι} {α_f : ℝ} {γ : ℝ → ℝ}
    (hf₀_pos : ∀ᵐ ω ∂Iocπ, (f₀ ω).IsPositive ∧ HasFiniteTrace (f₀ ω))
    (hf_pos : ∀ᵐ ω ∂Iocπ, (f ω).IsPositive ∧ HasFiniteTrace (f ω))
    (hf₀_int : IntervalIntegrable (fun ω ↦ incWeight d τ ω * (spectralPairing (f₀ ω) (u_f ω)
      (u_f ω)).re) volume (-Real.pi) Real.pi) (hf_int : IntervalIntegrable (fun ω ↦ incWeight d
      τ ω * (spectralPairing (f ω) (u_f ω) (u_f ω)).re) volume (-Real.pi) Real.pi)
    (hf₀_tr_int : IntervalIntegrable (fun ω ↦ incWeight d τ ω * opInner B₁ (f₀ ω)) volume
      (-Real.pi) Real.pi) (hf_tr_int : IntervalIntegrable (fun ω ↦ incWeight d τ ω * opInner B₁
      (f ω)) volume (-Real.pi) Real.pi) (hf₀_mom : (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
      incWeight d τ ω * opInner B₁ (f₀ ω) = p) (hf_mom : (2 * Real.pi)⁻¹ * ∫ ω in
      (-Real.pi)..Real.pi, incWeight d τ ω * opInner B₁ (f ω) = p)
    (hf_ge : ∀ᵐ ω ∂Iocπ, (1 - ε) * opInner B₁ (f₁ ω) ≤ opInner B₁ (f ω))
    (hloew : ∀ᵐ ω ∂Iocπ, LoewnerLe (rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω)))
      (((α_f ^ 2 + γ ω : ℝ) : ℂ) • B₁)) (hcs_op : ∀ᵐ ω ∂Iocπ, (((α_f ^ 2 + γ ω : ℝ) : ℂ) •
      B₁ - rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) ∘L f₀ ω = 0)
    (hγ_nonpos : ∀ᵐ ω ∂Iocπ, γ ω ≤ 0)
    (hcs_γ : ∀ᵐ ω ∂Iocπ, γ ω * (opInner B₁ (f₀ ω) - (1 - ε) * opInner B₁ (f₁ ω)) = 0) :
    linearErrorF (incWeight d τ) u_f f ≤ linearErrorF (incWeight d τ) u_f f₀ := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [linearErrorF_def, linearErrorF_def]
  refine intervalIntegral_opInner_le (incWeight d τ) (hf₀_pos.mono fun _ h ↦ h.1)
    (hf_pos.mono fun _ h ↦ h.1) hf₀_int hf_int (hf₀_tr_int.const_mul (α_f ^ 2))
    (hf_tr_int.const_mul (α_f ^ 2)) ?_ ?_
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      show ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * opInner B₁ (f ω) = 2 * Real.pi * p by
        rw [← hf_mom]; field_simp [h2pi],
      show ∫ ω in (-Real.pi)..Real.pi, incWeight d τ ω * opInner B₁ (f₀ ω) = 2 * Real.pi * p by
        rw [← hf₀_mom]; field_simp [h2pi]]
  · filter_upwards [hf₀_pos, hf_pos, hloew, hcs_op, hγ_nonpos, hcs_γ, hf_ge]
      with ω h0_pt h_pt hlw hcs hγ hγ0 hge
    have h_le : opInner (rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) (f ω) ≤ (α_f ^ 2 + γ ω) *
      opInner B₁ (f ω) := by have := opInner_le_opInner_of_loewnerLe hlw h_pt.1 h_pt.2; rwa
      [opInner_smul_left] at this
    have h_eq : opInner (rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) (f₀ ω) = (α_f ^ 2 + γ ω) *
      opInner B₁ (f₀ ω) := by have := opInner_eq_of_comp_eq_zero h0_pt.1 h0_pt.2 hcs; rwa
      [opInner_smul_left] at this
    have hmul := mul_nonpos_of_nonpos_of_nonneg hγ (sub_nonneg.mpr hge)
    nlinarith [incWeight_nonneg d τ ω]

/-- Sharp KKT optimality lemma for `classDEps_2`. -/
theorem optimality_DEps_2 {ι : Type*} {d τ : ℕ} {ε : ℝ} {f₁ : ℝ → HOp ι} {p : ℝ}
    {u_f : ℝ → HVec ι} {f₀ f : ℝ → HOp ι} {α_f : ℝ} {γ : ℝ → ℝ} (hε : 0 ≤ ε)
    (hf₀ : f₀ ∈ classDEps_2 d τ ε f₁ p) (hf : f ∈ classDEps_2 d τ ε f₁ p)
    (hf₀_int : IntervalIntegrable (fun ω ↦ incWeight d τ ω * (spectralPairing (f₀ ω) (u_f ω)
      (u_f ω)).re) volume (-Real.pi) Real.pi) (hf_int : IntervalIntegrable (fun ω ↦ incWeight d
      τ ω * (spectralPairing (f ω) (u_f ω) (u_f ω)).re) volume (-Real.pi) Real.pi)
    (hloew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      LoewnerLe (rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) (((α_f ^ 2 + γ ω : ℝ) : ℂ) • 1))
    (hcs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (((α_f ^ 2 + γ ω : ℝ) : ℂ) •
      (1 : HOp ι) - rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) ∘L f₀ ω = 0)
    (hγ_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), γ ω ≤ 0)
    (hcs_γ : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ ω * (opTrace (f₀ ω) - (1 - ε) * opTrace (f₁ ω)) = 0) :
    linearErrorF (incWeight d τ) u_f f ≤ linearErrorF (incWeight d τ) u_f f₀ := by
  obtain ⟨hf₀_pos, hf₀_tr_int, hf₀_mom, _⟩ := mem_classDEps_2_iff.mp hf₀
  obtain ⟨hf_pos, hf_tr_int, hf_mom, _⟩ := mem_classDEps_2_iff.mp hf
  simp_rw [← opInner_one] at hf₀_tr_int hf_tr_int hf₀_mom hf_mom hcs_γ
  exact optimality_DEps_inner hf₀_pos hf_pos hf₀_int hf_int hf₀_tr_int hf_tr_int hf₀_mom hf_mom
    ((trace_ge_of_mem_classDEps_2 hε hf).mono fun _ h ↦ by simpa [opInner_one] using h)
    hloew hcs_op hγ_nonpos hcs_γ

private lemma opInner_diagOp_tsum_le {ι : Type*} {M₀ M : HOp ι} {u : HVec ι} {μ c : ι → ℝ}
    (hM₀ : M₀.IsPositive) (hM : M.IsPositive) (hTr₀ : HasFiniteTrace M₀)
    (hTr : HasFiniteTrace M) (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι, |μ k| ≤ C)
    (hlw : LoewnerLe (rankOne ℂ (conjVec u) (conjVec u)) (diagOp μ))
    (hcs : (diagOp μ - rankOne ℂ (conjVec u) (conjVec u)) ∘L M₀ = 0)
    (hs₀ : Summable fun k ↦ c k * (opEntry M₀ k k).re)
    (hs : Summable fun k ↦ c k * (opEntry M k k).re) (hterm : ∀ k,
      μ k * ((opEntry M k k).re - (opEntry M₀ k k).re) ≤
        c k * ((opEntry M k k).re - (opEntry M₀ k k).re)) :
    opInner (rankOne ℂ (conjVec u) (conjVec u)) M - ∑' k, c k * (opEntry M k k).re ≤
      opInner (rankOne ℂ (conjVec u) (conjVec u)) M₀ - ∑' k, c k * (opEntry M₀ k k).re := by
  obtain ⟨C, hC_nn, hC_bd⟩ := hbd; rw [hasFiniteTrace_iff] at hTr hTr₀
  have hs_dM : Summable fun k ↦ μ k * (opEntry M k k).re :=
    Summable.of_norm_bounded (hTr.mul_left C) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (opEntry_re_nonneg_of_isPositive hM k)]
      exact mul_le_mul_of_nonneg_right (hC_bd k) (opEntry_re_nonneg_of_isPositive hM k)
  have hs_dM₀ : Summable fun k ↦ μ k * (opEntry M₀ k k).re :=
    Summable.of_norm_bounded (hTr₀.mul_left C) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (opEntry_re_nonneg_of_isPositive hM₀ k)]
      exact mul_le_mul_of_nonneg_right (hC_bd k) (opEntry_re_nonneg_of_isPositive hM₀ k)
  have h_le : opInner (rankOne ℂ (conjVec u) (conjVec u)) M ≤ ∑' k, μ k * (opEntry M k k).re := by
    have h1 := opInner_le_opInner_of_loewnerLe hlw hM ((hasFiniteTrace_iff _).mpr hTr)
    rwa [opInner_diagOp ⟨C, hC_nn, hC_bd⟩] at h1
  have h_eq : opInner (rankOne ℂ (conjVec u) (conjVec u)) M₀ = ∑' k, μ k * (opEntry M₀ k k).re :=
    by have h1 := opInner_eq_of_comp_eq_zero hM₀ ((hasFiniteTrace_iff _).mpr hTr₀) hcs
       rwa [opInner_diagOp ⟨C, hC_nn, hC_bd⟩] at h1
  have hts := ((hs_dM.sub hs_dM₀).congr fun k ↦ by ring).tsum_le_tsum hterm
    ((hs.sub hs₀).congr fun k ↦ by ring)
  have hts1 : ∑' k, μ k * ((opEntry M k k).re - (opEntry M₀ k k).re) = (∑' k, μ k *
    (opEntry M k k).re) - ∑' k, μ k * (opEntry M₀ k k).re := by
    rw [← hs_dM.tsum_sub hs_dM₀]; exact tsum_congr fun k ↦ by ring
  have hts2 : ∑' k, c k * ((opEntry M k k).re - (opEntry M₀ k k).re) = (∑' k, c k *
    (opEntry M k k).re) - ∑' k, c k * (opEntry M₀ k k).re := by
    rw [← hs.tsum_sub hs₀]; exact tsum_congr fun k ↦ by ring
  rw [hts1, hts2] at hts; linarith

private lemma optimality_diag_inner {ι : Type*} [Countable ι] (w : ℝ → ℝ)
    (hw_nn : ∀ ω, 0 ≤ w ω) (hw_ne : ∀ᵐ ω ∂Iocπ, w ω ≠ 0) {u : ℝ → HVec ι}
    {M₀ M : ℝ → HOp ι} {c : ι → ℝ} {μ : ι → ℝ → ℝ} {m : ι → ℝ}
    (hM₀_pos : ∀ᵐ ω ∂Iocπ, (M₀ ω).IsPositive) (hM_pos : ∀ᵐ ω ∂Iocπ, (M ω).IsPositive)
    (hTr₀ : ∀ᵐ ω ∂Iocπ, HasFiniteTrace (M₀ ω)) (hTr : ∀ᵐ ω ∂Iocπ, HasFiniteTrace (M ω))
    (hM₀_int : IntervalIntegrable (fun ω ↦ w ω * (spectralPairing (M₀ ω) (u ω) (u ω)).re) volume
      (-Real.pi) Real.pi) (hM_int : IntervalIntegrable (fun ω ↦ w ω * (spectralPairing (M ω)
      (u ω) (u ω)).re) volume (-Real.pi) Real.pi) (hM₀_dint : ∀ k : ι, IntervalIntegrable
      (fun ω ↦ w ω * (opEntry (M₀ ω) k k).re) volume (-Real.pi) Real.pi)
    (hM_dint : ∀ k : ι, IntervalIntegrable (fun ω ↦ w ω * (opEntry (M ω) k k).re) volume
      (-Real.pi) Real.pi) (hM₀_mom : ∀ k : ι, (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
      w ω * (opEntry (M₀ ω) k k).re = m k) (hM_mom : ∀ k : ι, (2 * Real.pi)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, w ω * (opEntry (M ω) k k).re = m k)
    (hbd : ∀ᵐ ω ∂Iocπ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι, |μ k ω| ≤ C)
    (hloew : ∀ᵐ ω ∂Iocπ, LoewnerLe (rankOne ℂ (conjVec (u ω)) (conjVec (u ω)))
      (diagOp fun k ↦ μ k ω)) (hcs : ∀ᵐ ω ∂Iocπ, (diagOp (fun k ↦ μ k ω) - rankOne ℂ
      (conjVec (u ω)) (conjVec (u ω))) ∘L M₀ ω = 0) (hsum : Summable fun k ↦ c k ^ 2 * m k)
    (hterm : ∀ᵐ ω ∂Iocπ, ∀ k : ι, μ k ω * ((opEntry (M ω) k k).re - (opEntry (M₀ ω) k k).re) ≤
      c k ^ 2 * ((opEntry (M ω) k k).re - (opEntry (M₀ ω) k k).re)) :
    (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, w ω * (spectralPairing (M ω) (u ω) (u ω)).re ≤
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
        w ω * (spectralPairing (M₀ ω) (u ω) (u ω)).re := by
  have hton₀ := tonelli_diag_sum (c := fun k ↦ c k ^ 2) (φ := fun k ω ↦ w ω *
    (opEntry (M₀ ω) k k).re) (m := m) (fun _ ↦ sq_nonneg _) (fun k ↦ hM₀_pos.mono fun _ hω ↦
    mul_nonneg (hw_nn _) (opEntry_re_nonneg_of_isPositive hω k)) hM₀_dint hM₀_mom hsum
  have hton := tonelli_diag_sum (c := fun k ↦ c k ^ 2) (φ := fun k ω ↦ w ω *
    (opEntry (M ω) k k).re) (m := m) (fun _ ↦ sq_nonneg _) (fun k ↦ hM_pos.mono fun _ hω ↦
    mul_nonneg (hw_nn _) (opEntry_re_nonneg_of_isPositive hω k)) hM_dint hM_mom hsum
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine intervalIntegral_opInner_le w hM₀_pos hM_pos hM₀_int hM_int hton₀.2.1 hton.2.1 ?_ ?_
  · rw [show ∫ ω in (-Real.pi)..Real.pi, ∑' k, c k ^ 2 * (w ω * (opEntry (M ω) k k).re) =
        2 * Real.pi * ∑' k, c k ^ 2 * m k by rw [← hton.2.2]; field_simp [h2pi],
      show ∫ ω in (-Real.pi)..Real.pi, ∑' k, c k ^ 2 * (w ω * (opEntry (M₀ ω) k k).re) =
        2 * Real.pi * ∑' k, c k ^ 2 * m k by rw [← hton₀.2.2]; field_simp [h2pi]]
  · filter_upwards [hM₀_pos, hM_pos, hTr₀, hTr, hbd, hloew, hcs, hterm, hton₀.1, hton.1, hw_ne]
      with ω h0_pt h_pt htr0 htr hbdω hlw hcsω htm hs0 hs hwn
    have hs_M : Summable fun k ↦ c k ^ 2 * (opEntry (M ω) k k).re :=
      (hs.mul_left (w ω)⁻¹).congr fun k ↦ by field_simp [hwn]
    have hs_M₀ : Summable fun k ↦ c k ^ 2 * (opEntry (M₀ ω) k k).re :=
      (hs0.mul_left (w ω)⁻¹).congr fun k ↦ by field_simp [hwn]
    have hpt := opInner_diagOp_tsum_le h0_pt h_pt htr0 htr hbdω hlw hcsω hs_M₀ hs_M htm
    rw [show ∑' k, c k ^ 2 * (w ω * (opEntry (M ω) k k).re) = w ω * ∑' k, c k ^ 2 *
        (opEntry (M ω) k k).re by rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring,
      show ∑' k, c k ^ 2 * (w ω * (opEntry (M₀ ω) k k).re) = w ω * ∑' k, c k ^ 2 *
        (opEntry (M₀ ω) k k).re by rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring]
    nlinarith [hw_nn ω]

/-- Sharp KKT optimality lemma for `classDEps_3`. -/
theorem optimality_DEps_3 {ι : Type*} [Countable ι] {d τ : ℕ} (hτ : 0 < τ) {ε : ℝ}
    {f₁ : ℝ → HOp ι} {p : ι → ℝ} {u_f : ℝ → HVec ι} {f₀ f : ℝ → HOp ι} {α_f : ι → ℝ}
    {γ : ι → ℝ → ℝ} (hε : 0 ≤ ε) (hf₀ : f₀ ∈ classDEps_3 d τ ε f₁ p)
    (hf : f ∈ classDEps_3 d τ ε f₁ p)
    (hTr_f₀ : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), HasFiniteTrace (f₀ ω))
    (hTr_f : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), HasFiniteTrace (f ω))
    (hf₀_int : IntervalIntegrable (fun ω ↦ incWeight d τ ω * (spectralPairing (f₀ ω) (u_f ω)
      (u_f ω)).re) volume (-Real.pi) Real.pi) (hf_int : IntervalIntegrable (fun ω ↦ incWeight d
      τ ω * (spectralPairing (f ω) (u_f ω) (u_f ω)).re) volume (-Real.pi) Real.pi)
    (hbd : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι,
      |α_f k ^ 2 + γ k ω| ≤ C) (hloew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      LoewnerLe (rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) (diagOp fun k ↦ α_f k ^ 2 + γ k ω))
    (hcs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (diagOp (fun k ↦ α_f k ^ 2 +
      γ k ω) - rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) ∘L f₀ ω = 0)
    (hγ_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), ∀ k : ι, γ k ω ≤ 0)
    (hcs_γ : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∀ k : ι, γ k ω * ((opEntry (f₀ ω) k k).re - (1 - ε) * (opEntry (f₁ ω) k k).re) = 0)
    (hsum : Summable fun k ↦ α_f k ^ 2 * p k) :
    linearErrorF (incWeight d τ) u_f f ≤ linearErrorF (incWeight d τ) u_f f₀ := by
  obtain ⟨hf₀_pos, hf₀_dint, hf₀_mom, _⟩ := mem_classDEps_3_iff.mp hf₀
  obtain ⟨hf_pos, hf_dint, hf_mom, _⟩ := mem_classDEps_3_iff.mp hf
  have hge_all := ae_all_iff.mpr fun k ↦ diag_ge_of_mem_classDEps_3 hε hf k
  rw [linearErrorF_def, linearErrorF_def]
  refine optimality_diag_inner (incWeight d τ) (incWeight_nonneg d τ)
    ((ae_ne_zero_and_cexp_ne_one hτ).mono fun _ h ↦ incWeight_ne_zero h.1 h.2)
    hf₀_pos hf_pos hTr_f₀ hTr_f hf₀_int hf_int hf₀_dint hf_dint hf₀_mom hf_mom hbd hloew hcs_op
    hsum (by filter_upwards [hγ_nonpos, hcs_γ, hge_all] with ω hγ hγ0 hge k
             have hmul := mul_nonpos_of_nonpos_of_nonneg (hγ k) (sub_nonneg.mpr (hge k))
             linarith [hγ0 k])

/-- Sharp KKT optimality lemma for `classDEps_4`. -/
theorem optimality_DEps_4 {ι : Type*} {d τ : ℕ} {ε : ℝ} {f₁ : ℝ → HOp ι} {B₁ : HOp ι} {p : ℝ}
    {u_f : ℝ → HVec ι} {f₀ f : ℝ → HOp ι} {α_f : ℝ} {γ' : ℝ → ℝ} (hε : 0 ≤ ε)
    (hB₁ : B₁.IsPositive) (hf₀ : f₀ ∈ classDEps_4 d τ ε f₁ B₁ p)
    (hf : f ∈ classDEps_4 d τ ε f₁ B₁ p)
    (hf₀_int : IntervalIntegrable (fun ω ↦ incWeight d τ ω * (spectralPairing (f₀ ω) (u_f ω)
      (u_f ω)).re) volume (-Real.pi) Real.pi) (hf_int : IntervalIntegrable (fun ω ↦ incWeight d
      τ ω * (spectralPairing (f ω) (u_f ω) (u_f ω)).re) volume (-Real.pi) Real.pi)
    (hloew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), LoewnerLe
      (rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) (((α_f ^ 2 + γ' ω : ℝ) : ℂ) • B₁))
    (hcs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (((α_f ^ 2 + γ' ω : ℝ) : ℂ) •
      B₁ - rankOne ℂ (conjVec (u_f ω)) (conjVec (u_f ω))) ∘L f₀ ω = 0)
    (hγ_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), γ' ω ≤ 0)
    (hcs_γ : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ' ω * (opInner B₁ (f₀ ω) - (1 - ε) * opInner B₁ (f₁ ω)) = 0) :
    linearErrorF (incWeight d τ) u_f f ≤ linearErrorF (incWeight d τ) u_f f₀ := by
  obtain ⟨hf₀_pos, hf₀_tr_int, hf₀_mom, _⟩ := mem_classDEps_4_iff.mp hf₀
  obtain ⟨hf_pos, hf_tr_int, hf_mom, _⟩ := mem_classDEps_4_iff.mp hf
  exact optimality_DEps_inner hf₀_pos hf_pos hf₀_int hf_int hf₀_tr_int hf_tr_int hf₀_mom hf_mom
    (opInner_ge_of_mem_classDEps_4 hε hB₁ hf) hloew hcs_op hγ_nonpos hcs_γ

/-- Sharp KKT optimality lemma for `classDVU_1`. -/
theorem optimality_DVU_1 {ι : Type*} {V U : ℝ → HOp ι} {Q : HOp ι} {u_g : ℝ → HVec ι}
    {g₀ g : ℝ → HOp ι} {β : HVec ι} {Γ₁ Γ₂ : ℝ → HOp ι} (hg₀ : g₀ ∈ classDVU_1 V U Q)
    (hg : g ∈ classDVU_1 V U Q)
    (hTr_V : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), HasFiniteTrace (V ω))
    (hTr_U : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), HasFiniteTrace (U ω))
    (hg₀_int : IntervalIntegrable (fun ω ↦ (spectralPairing (g₀ ω) (u_g ω) (u_g ω)).re) volume
      (-Real.pi) Real.pi) (hg_int : IntervalIntegrable (fun ω ↦ (spectralPairing (g ω) (u_g ω)
      (u_g ω)).re) volume (-Real.pi) Real.pi)
    (hR_eq : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), rankOne ℂ (conjVec (u_g ω))
      (conjVec (u_g ω)) = rankOne ℂ (conjVec β) (conjVec β) + Γ₁ ω + Γ₂ ω)
    (hΓ₁_neg : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (-Γ₁ ω).IsPositive)
    (hΓ₂_pos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (Γ₂ ω).IsPositive)
    (hΓ₁_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), Γ₁ ω ∘L (g₀ ω - V ω) = 0)
    (hΓ₂_cs : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), Γ₂ ω ∘L (U ω - g₀ ω) = 0) :
    linearErrorG u_g g ≤ linearErrorG u_g g₀ := by
  obtain ⟨hg₀_pos, _, _⟩ := mem_classDVU_1_iff.mp hg₀
  obtain ⟨hg_pos, _, _⟩ := mem_classDVU_1_iff.mp hg
  have hΦ₀ := linearErrorG_const_of_mem_classDVU_1 β hg₀
  have hΦ := linearErrorG_const_of_mem_classDVU_1 β hg
  refine linearErrorG_le (hg₀_pos.mono fun _ h ↦ h.1) (hg_pos.mono fun _ h ↦ h.1)
    hg₀_int hg_int hΦ₀.1 hΦ.1 (hΦ.2.trans hΦ₀.2.symm) ?_
  filter_upwards [hg₀_pos, hg_pos, hTr_V, hTr_U, hR_eq, hΓ₁_neg, hΓ₂_pos, hΓ₁_cs, hΓ₂_cs]
    with ω h0_pt h_pt htrV htrU hR hΓ1n hΓ2p hcs1 hcs2
  have h_add1 := congrArg (opInner (Γ₁ ω)) (by abel : g ω + (g₀ ω - V ω) = g₀ ω + (g ω - V ω))
  rw [opInner_add_right (Γ₁ ω) h_pt.1 h_pt.2.1 (loewnerLe_iff.mp h0_pt.2.2.1) (hasFiniteTrace_sub
    h0_pt.2.1 htrV), opInner_add_right (Γ₁ ω) h0_pt.1 h0_pt.2.1 (loewnerLe_iff.mp h_pt.2.2.1)
    (hasFiniteTrace_sub h_pt.2.1 htrV)] at h_add1
  have hcs1_eq : opInner (Γ₁ ω) (g₀ ω - V ω) = 0 := by rw [opInner_def, hcs1, opTrace_zero]
  have hΓ1_le0 : opInner (Γ₁ ω) (g ω - V ω) ≤ 0 := by
    have hp := opInner_nonneg_of_isPositive hΓ1n (loewnerLe_iff.mp h_pt.2.2.1)
      (hasFiniteTrace_sub h_pt.2.1 htrV)
    rw [show -Γ₁ ω = ((-1 : ℝ) : ℂ) • Γ₁ ω by simp, opInner_smul_left] at hp; linarith
  have h_add2 := congrArg (opInner (Γ₂ ω)) (by abel : g ω + (U ω - g ω) = g₀ ω + (U ω - g₀ ω))
  rw [opInner_add_right (Γ₂ ω) h_pt.1 h_pt.2.1 (loewnerLe_iff.mp h_pt.2.2.2) (hasFiniteTrace_sub
    htrU h_pt.2.1), opInner_add_right (Γ₂ ω) h0_pt.1 h0_pt.2.1 (loewnerLe_iff.mp h0_pt.2.2.2)
    (hasFiniteTrace_sub htrU h0_pt.2.1)] at h_add2
  have hcs2_eq : opInner (Γ₂ ω) (U ω - g₀ ω) = 0 := by rw [opInner_def, hcs2, opTrace_zero]
  have hΓ2_ge0 := opInner_nonneg_of_isPositive hΓ2p (loewnerLe_iff.mp h_pt.2.2.2)
    (hasFiniteTrace_sub htrU h_pt.2.1)
  have hRg : opInner (rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω))) (g ω) = opInner (rankOne ℂ
    (conjVec β) (conjVec β)) (g ω) + opInner (Γ₁ ω) (g ω) + opInner (Γ₂ ω) (g ω) := by
    rw [hR, opInner_add_left _ _ h_pt.1 h_pt.2.1, opInner_add_left _ _ h_pt.1 h_pt.2.1]
  have hRg₀ : opInner (rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω))) (g₀ ω) = opInner (rankOne ℂ
    (conjVec β) (conjVec β)) (g₀ ω) + opInner (Γ₁ ω) (g₀ ω) + opInner (Γ₂ ω) (g₀ ω) := by
    rw [hR, opInner_add_left _ _ h0_pt.1 h0_pt.2.1, opInner_add_left _ _ h0_pt.1 h0_pt.2.1]
  linarith

private lemma optimality_DVU_inner {ι : Type*} {V U : ℝ → HOp ι} {B₂ : HOp ι} {q : ℝ}
    {u_g : ℝ → HVec ι} {g₀ g : ℝ → HOp ι} {β : ℝ} {γ₁ γ₂ : ℝ → ℝ}
    (hg₀_pos : ∀ᵐ ω ∂Iocπ, (g₀ ω).IsPositive ∧ HasFiniteTrace (g₀ ω) ∧
      opInner B₂ (V ω) ≤ opInner B₂ (g₀ ω) ∧ opInner B₂ (g₀ ω) ≤ opInner B₂ (U ω))
    (hg_pos : ∀ᵐ ω ∂Iocπ, (g ω).IsPositive ∧ HasFiniteTrace (g ω) ∧
      opInner B₂ (V ω) ≤ opInner B₂ (g ω) ∧ opInner B₂ (g ω) ≤ opInner B₂ (U ω))
    (hg₀_int : IntervalIntegrable (fun ω ↦ (spectralPairing (g₀ ω) (u_g ω) (u_g ω)).re) volume
      (-Real.pi) Real.pi) (hg_int : IntervalIntegrable (fun ω ↦ (spectralPairing (g ω) (u_g ω)
      (u_g ω)).re) volume (-Real.pi) Real.pi)
    (hg₀_tr_int : IntervalIntegrable (fun ω ↦ opInner B₂ (g₀ ω)) volume (-Real.pi) Real.pi)
    (hg_tr_int : IntervalIntegrable (fun ω ↦ opInner B₂ (g ω)) volume (-Real.pi) Real.pi)
    (hg₀_mom : (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, opInner B₂ (g₀ ω) = q)
    (hg_mom : (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, opInner B₂ (g ω) = q)
    (hloew : ∀ᵐ ω ∂Iocπ, LoewnerLe (rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω)))
      (((β ^ 2 + γ₁ ω + γ₂ ω : ℝ) : ℂ) • B₂)) (hcs_op : ∀ᵐ ω ∂Iocπ,
      (((β ^ 2 + γ₁ ω + γ₂ ω : ℝ) : ℂ) • B₂ - rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω))) ∘L
      g₀ ω = 0) (hγ₁_nonpos : ∀ᵐ ω ∂Iocπ, γ₁ ω ≤ 0)
    (hcs_γ₁ : ∀ᵐ ω ∂Iocπ, γ₁ ω * (opInner B₂ (g₀ ω) - opInner B₂ (V ω)) = 0)
    (hγ₂_nonneg : ∀ᵐ ω ∂Iocπ, 0 ≤ γ₂ ω)
    (hcs_γ₂ : ∀ᵐ ω ∂Iocπ, γ₂ ω * (opInner B₂ (U ω) - opInner B₂ (g₀ ω)) = 0) :
    linearErrorG u_g g ≤ linearErrorG u_g g₀ := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine linearErrorG_le (hg₀_pos.mono fun _ h ↦ h.1) (hg_pos.mono fun _ h ↦ h.1)
    hg₀_int hg_int (hg₀_tr_int.const_mul (β ^ 2)) (hg_tr_int.const_mul (β ^ 2)) ?_ ?_
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      show ∫ ω in (-Real.pi)..Real.pi, opInner B₂ (g ω) = 2 * Real.pi * q by
        rw [← hg_mom]; field_simp [h2pi],
      show ∫ ω in (-Real.pi)..Real.pi, opInner B₂ (g₀ ω) = 2 * Real.pi * q by
        rw [← hg₀_mom]; field_simp [h2pi]]
  · filter_upwards [hg₀_pos, hg_pos, hloew, hcs_op, hγ₁_nonpos, hcs_γ₁, hγ₂_nonneg, hcs_γ₂]
      with ω h0_pt h_pt hlw hcs hγ1 hγ1_0 hγ2 hγ2_0
    have h_le : opInner (rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω))) (g ω) ≤
      (β ^ 2 + γ₁ ω + γ₂ ω) * opInner B₂ (g ω) := by
      have := opInner_le_opInner_of_loewnerLe hlw h_pt.1 h_pt.2.1; rwa [opInner_smul_left] at this
    have h_eq : opInner (rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω))) (g₀ ω) =
      (β ^ 2 + γ₁ ω + γ₂ ω) * opInner B₂ (g₀ ω) := by
      have := opInner_eq_of_comp_eq_zero h0_pt.1 h0_pt.2.1 hcs; rwa [opInner_smul_left] at this
    have h1 := mul_nonpos_of_nonpos_of_nonneg hγ1 (sub_nonneg.mpr h_pt.2.2.1)
    have h2 := mul_nonneg hγ2 (sub_nonneg.mpr h_pt.2.2.2); nlinarith

/-- Sharp KKT optimality lemma for `classDVU_2`. -/
theorem optimality_DVU_2 {ι : Type*} {V U : ℝ → HOp ι} {q : ℝ} {u_g : ℝ → HVec ι}
    {g₀ g : ℝ → HOp ι} {β : ℝ} {γ₁ γ₂ : ℝ → ℝ} (hg₀ : g₀ ∈ classDVU_2 V U q)
    (hg : g ∈ classDVU_2 V U q)
    (hg₀_int : IntervalIntegrable (fun ω ↦ (spectralPairing (g₀ ω) (u_g ω) (u_g ω)).re) volume
      (-Real.pi) Real.pi) (hg_int : IntervalIntegrable (fun ω ↦ (spectralPairing (g ω) (u_g ω)
      (u_g ω)).re) volume (-Real.pi) Real.pi)
    (hloew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), LoewnerLe (rankOne ℂ
      (conjVec (u_g ω)) (conjVec (u_g ω))) (((β ^ 2 + γ₁ ω + γ₂ ω : ℝ) : ℂ) • 1))
    (hcs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (((β ^ 2 + γ₁ ω + γ₂ ω : ℝ) :
      ℂ) • (1 : HOp ι) - rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω))) ∘L g₀ ω = 0)
    (hγ₁_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), γ₁ ω ≤ 0)
    (hcs_γ₁ : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₁ ω * (opTrace (g₀ ω) - opTrace (V ω)) = 0)
    (hγ₂_nonneg : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), 0 ≤ γ₂ ω)
    (hcs_γ₂ : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₂ ω * (opTrace (U ω) - opTrace (g₀ ω)) = 0) :
    linearErrorG u_g g ≤ linearErrorG u_g g₀ := by
  obtain ⟨hg₀_pos, hg₀_tr_int, hg₀_mom⟩ := mem_classDVU_2_iff.mp hg₀
  obtain ⟨hg_pos, hg_tr_int, hg_mom⟩ := mem_classDVU_2_iff.mp hg
  simp_rw [← opInner_one] at hg₀_pos hg_pos hg₀_tr_int hg_tr_int hg₀_mom hg_mom hcs_γ₁ hcs_γ₂
  exact optimality_DVU_inner hg₀_pos hg_pos hg₀_int hg_int hg₀_tr_int hg_tr_int hg₀_mom hg_mom
    hloew hcs_op hγ₁_nonpos hcs_γ₁ hγ₂_nonneg hcs_γ₂

/-- Sharp KKT optimality lemma for `classDVU_3`. -/
theorem optimality_DVU_3 {ι : Type*} [Countable ι] {V U : ℝ → HOp ι} {q : ι → ℝ}
    {u_g : ℝ → HVec ι} {g₀ g : ℝ → HOp ι} {β : ι → ℝ} {γ₁ γ₂ : ι → ℝ → ℝ}
    (hg₀ : g₀ ∈ classDVU_3 V U q) (hg : g ∈ classDVU_3 V U q)
    (hTr_g₀ : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), HasFiniteTrace (g₀ ω))
    (hTr_g : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), HasFiniteTrace (g ω))
    (hg₀_int : IntervalIntegrable (fun ω ↦ (spectralPairing (g₀ ω) (u_g ω) (u_g ω)).re) volume
      (-Real.pi) Real.pi) (hg_int : IntervalIntegrable (fun ω ↦ (spectralPairing (g ω) (u_g ω)
      (u_g ω)).re) volume (-Real.pi) Real.pi)
    (hbd : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι,
      |β k ^ 2 + γ₁ k ω + γ₂ k ω| ≤ C) (hloew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      LoewnerLe (rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω)))
        (diagOp fun k ↦ β k ^ 2 + γ₁ k ω + γ₂ k ω))
    (hcs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (diagOp
      (fun k ↦ β k ^ 2 + γ₁ k ω + γ₂ k ω) - rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω))) ∘L
      g₀ ω = 0)
    (hγ₁_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), ∀ k : ι, γ₁ k ω ≤ 0)
    (hcs_γ₁ : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∀ k : ι, γ₁ k ω * ((opEntry (g₀ ω) k k).re - (opEntry (V ω) k k).re) = 0)
    (hγ₂_nonneg : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), ∀ k : ι, 0 ≤ γ₂ k ω)
    (hcs_γ₂ : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ∀ k : ι, γ₂ k ω * ((opEntry (U ω) k k).re - (opEntry (g₀ ω) k k).re) = 0)
    (hsum : Summable fun k ↦ β k ^ 2 * q k) :
    linearErrorG u_g g ≤ linearErrorG u_g g₀ := by
  obtain ⟨hg₀_pos, _, hg₀_dint, hg₀_mom⟩ := mem_classDVU_3_iff.mp hg₀
  obtain ⟨hg_pos, hg_bd, hg_dint, hg_mom⟩ := mem_classDVU_3_iff.mp hg
  have hbd_all := ae_all_iff.mpr hg_bd
  rw [linearErrorG_def, linearErrorG_def]
  have hopt := optimality_diag_inner (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    (Eventually.of_forall fun _ ↦ one_ne_zero) hg₀_pos hg_pos hTr_g₀ hTr_g
    (by simpa using hg₀_int) (by simpa using hg_int)
    (fun k ↦ by simpa using hg₀_dint k) (fun k ↦ by simpa using hg_dint k)
    (fun k ↦ by simpa using hg₀_mom k) (fun k ↦ by simpa using hg_mom k) hbd hloew hcs_op hsum
    (by filter_upwards [hγ₁_nonpos, hcs_γ₁, hγ₂_nonneg, hcs_γ₂, hbd_all]
          with ω hγ1 hγ1_0 hγ2 hγ2_0 hvg k
        have h1 := mul_nonpos_of_nonpos_of_nonneg (hγ1 k) (sub_nonneg.mpr (hvg k).1)
        have h2 := mul_nonneg (hγ2 k) (sub_nonneg.mpr (hvg k).2); linarith [hγ1_0 k, hγ2_0 k])
  simpa only [one_mul] using hopt

/-- Sharp KKT optimality lemma for `classDVU_4`. -/
theorem optimality_DVU_4 {ι : Type*} {V U : ℝ → HOp ι} {B₂ : HOp ι} {q : ℝ} {u_g : ℝ → HVec ι}
    {g₀ g : ℝ → HOp ι} {β : ℝ} {γ₁' γ₂' : ℝ → ℝ}
    (hg₀ : g₀ ∈ classDVU_4 V U B₂ q) (hg : g ∈ classDVU_4 V U B₂ q)
    (hg₀_int : IntervalIntegrable (fun ω ↦ (spectralPairing (g₀ ω) (u_g ω) (u_g ω)).re) volume
      (-Real.pi) Real.pi) (hg_int : IntervalIntegrable (fun ω ↦ (spectralPairing (g ω) (u_g ω)
      (u_g ω)).re) volume (-Real.pi) Real.pi)
    (hloew : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), LoewnerLe
      (rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω))) (((β ^ 2 + γ₁' ω + γ₂' ω : ℝ) : ℂ) • B₂))
    (hcs_op : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), (((β ^ 2 + γ₁' ω + γ₂' ω : ℝ) :
      ℂ) • B₂ - rankOne ℂ (conjVec (u_g ω)) (conjVec (u_g ω))) ∘L g₀ ω = 0)
    (hγ₁_nonpos : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), γ₁' ω ≤ 0)
    (hcs_γ₁ : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₁' ω * (opInner B₂ (g₀ ω) - opInner B₂ (V ω)) = 0)
    (hγ₂_nonneg : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), 0 ≤ γ₂' ω)
    (hcs_γ₂ : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      γ₂' ω * (opInner B₂ (U ω) - opInner B₂ (g₀ ω)) = 0) :
    linearErrorG u_g g ≤ linearErrorG u_g g₀ := by
  obtain ⟨hg₀_pos, hg₀_tr_int, hg₀_mom⟩ := mem_classDVU_4_iff.mp hg₀
  obtain ⟨hg_pos, hg_tr_int, hg_mom⟩ := mem_classDVU_4_iff.mp hg
  exact optimality_DVU_inner hg₀_pos hg_pos hg₀_int hg_int hg₀_tr_int hg_tr_int hg₀_mom hg_mom
    hloew hcs_op hγ₁_nonpos hcs_γ₁ hγ₂_nonneg hcs_γ₂

end KKT_Optimality

end Papers.arxiv_2401_08642
