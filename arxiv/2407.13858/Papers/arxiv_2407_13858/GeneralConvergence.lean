module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Aamir Sohail, Mohsen Heidari, S.
   Sandeep Pradhan, "Quantum Natural Stochastic Pairwise Coordinate Descent", arXiv:2407.13858
   (v1), https://arxiv.org/abs/2407.13858v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Papers.arxiv_2407_13858.Algorithm2QNSCD
public import Papers.arxiv_2407_13858.Convergence2QNSCD
public import Papers.arxiv_2407_13858.Defs
public import Papers.arxiv_2407_13858.EnsembleMetric
public import Papers.arxiv_2407_13858.GradEstimator
public import Papers.arxiv_2407_13858.QFIMEstimator
public import Papers.arxiv_2407_13858.UpdateEquiv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact

/-!
# General-Loss Theorem 3 and Global Bounded-Gradient Assumption 2 Obstruction

This module formalizes the general-loss convergence theory and global Assumption 2 obstruction for
Theorem 3 (`thm:2QNCDconv`) of Sohail, Heidari, and Pradhan, *Quantum Natural Stochastic Pairwise
Coordinate Descent* (`arXiv:2407.13858v1`):

1. **General-loss Theorem 3 (`general_twoQnscd_convergence_on` and
   `general_twoQnscd_convergence`)**: formalizes the stochastic 2-QNSCD trajectory process for an
   arbitrary differentiable loss `L` with gradient `gradL` paired with unbiased pairwise E-QFIM
   (`zBarMat`) and arbitrary unbiased coordinate gradient estimators `(Pg, Gg)` (`gradEstimator`),
   proving both the invariant-basin form (`general_twoQnscd_convergence_on`) and the global
   `IsPairwiseSmooth` + `SatisfiesRegQGI` convergence theorem (`general_twoQnscd_convergence`)
   with second-moment constant `α²` evaluated along reachable trajectories.
2. **Global bounded-gradient / bounded-moment Assumption 2 obstruction
   (`erratum5_bounded_grad_global_regQGI_forces_const`,
   `erratum5_bounded_moment_global_regQGI_forces_const`)**: proves that any coordinatewise
   differentiable loss on `ℝ^c` (`1 < c`) with uniformly bounded gradient (or any uniformly bounded
   unbiased gradient second moment) that satisfies global `SatisfiesRegQGI` must be constant.

(Full non-vacuous trajectory-invariant instantiation Witness 1 and bounded-basin escape Witness 2
live in `Papers/arxiv_2407_13858/WitnessTrajectories.lean`.)

## Source correspondence

- `ArticleFile_npj.tex` lines 4252–4295 (Assumptions 1–2, Theorem 3 `thm:2QNCDconv`)
- `SupplementMaterial_npj.tex` lines 773–821 (Supplementary Note 13)

## Formalization Notes

See `README.md#formalization-notes` (§5) for global Assumption 2 obstructions (`4π`-periodic
PQC losses and uniformly bounded-gradient losses) and constant-step bounded-basin escape under
single-shot noise.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2407_13858

/-! ### 1. General-Loss Stochastic 2-QNSCD Process and Theorem 3 -/

section GeneralTheorem3

/-- One-iteration sample space for general-loss 2-QNSCD: selected pair `(i, j)`,
4-sample E-QFIM states + outcomes, and two coordinate-gradient estimator outcomes in `Ωg`. -/
abbrev GenStepSample (d L : ℕ) (χ Ωg : Type*) : Type _ :=
  Coord d L × Coord d L × (χ × χ × χ × χ) × QFIMOutcome × Ωg × Ωg

/-- Single-step joint probability mass over `(i, j)` (uniform over distinct pairs), E-QFIM
Algorithm 2 outcome, and two independent coordinate-gradient samples in `Ωg`. -/
def genStepSampleProb {d L : ℕ} {χ Ωg : Type*} [Fintype χ]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (θ : Coord d L → ℝ) (s : GenStepSample d L χ Ωg) : ℝ :=
  let c := Fintype.card (Coord d L)
  let (i, j, xs, ω, g₁, g₂) := s
  if i ≠ j then
    ((c : ℝ) * ((c : ℝ) - 1))⁻¹ *
      qfimSampleProb C θ E (orderedPair i j).1 (orderedPair i j).2 xs ω *
      Pg θ i g₁ * Pg θ j g₂
  else 0

lemma genStepSampleProb_apply {d L : ℕ} {χ Ωg : Type*} [Fintype χ]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (θ : Coord d L → ℝ) (i j : Coord d L) (xs : χ × χ × χ × χ) (ω : QFIMOutcome)
    (g₁ g₂ : Ωg) :
    genStepSampleProb C E Pg θ (i, j, xs, ω, g₁, g₂) =
      if i ≠ j then
        ((Fintype.card (Coord d L) : ℝ) * ((Fintype.card (Coord d L) : ℝ) - 1))⁻¹ *
          qfimSampleProb C θ E (orderedPair i j).1 (orderedPair i j).2 xs ω *
          Pg θ i g₁ * Pg θ j g₂
      else 0 := by
  unfold genStepSampleProb; rfl

lemma genStepSampleProb_nonneg {d L : ℕ} {χ Ωg : Type*} [Fintype χ]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ} (hPg : ∀ θ k ωg, 0 ≤ Pg θ k ωg)
    (θ : Coord d L → ℝ) (s : GenStepSample d L χ Ωg) :
    0 ≤ genStepSampleProb C E Pg θ s := by
  rcases s with ⟨i, j, xs, ω, g₁, g₂⟩
  simp only [genStepSampleProb]
  split_ifs with hij
  · have hc1 : (0 : ℝ) ≤ (Fintype.card (Coord d L) : ℝ) - 1 := by
      have : 2 ≤ Fintype.card (Coord d L) := by
        by_contra hlt; push Not at hlt
        exact hij (Fintype.card_le_one_iff.mp (by omega) i j)
      have h2 : (2 : ℝ) ≤ (Fintype.card (Coord d L) : ℝ) := by exact_mod_cast this
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hc1))
      (qfimSampleProb_nonneg C θ E _ _ xs ω)) (hPg θ i g₁)) (hPg θ j g₂)
  · exact le_rfl

lemma sum_genStepSampleProb_eq_one {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (hc : 2 ≤ Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ} (hPg_sum : ∀ θ k, ∑ ωg : Ωg, Pg θ k ωg = 1)
    (θ : Coord d L → ℝ) :
    ∑ s : GenStepSample d L χ Ωg, genStepSampleProb C E Pg θ s = 1 := by
  let c := Fintype.card (Coord d L)
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc1 : (c : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    linarith
  have hcard : ((Finset.univ : Finset (Coord d L)).offDiag.card : ℝ) =
      (c : ℝ) * ((c : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ,
      show c * c - c = c * (c - 1) by rw [Nat.mul_sub_left_distrib, mul_one],
      Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  let e : (Coord d L × Coord d L) ×
      ((χ × χ × χ × χ) × QFIMOutcome × Ωg × Ωg) ≃ GenStepSample d L χ Ωg :=
    Equiv.prodAssoc _ _ _
  have hsplit : (∑ s : GenStepSample d L χ Ωg, genStepSampleProb C E Pg θ s) =
      ∑ p : Coord d L × Coord d L,
        ∑ rest : (χ × χ × χ × χ) × QFIMOutcome × Ωg × Ωg,
          genStepSampleProb C E Pg θ (p.1, p.2, rest) := by
    rw [← Fintype.sum_equiv e _ (fun s ↦ genStepSampleProb C E Pg θ s) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    rfl
  rw [hsplit]
  have hfilt : (Finset.univ.filter fun p : Coord d L × Coord d L ↦ p.1 ≠ p.2) =
      (Finset.univ : Finset (Coord d L)).offDiag := by ext ⟨i, j⟩; simp
  have hdiag : ∑ p : Coord d L × Coord d L,
      ∑ rest : (χ × χ × χ × χ) × QFIMOutcome × Ωg × Ωg,
        genStepSampleProb C E Pg θ (p.1, p.2, rest) =
      ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        ∑ rest : (χ × χ × χ × χ) × QFIMOutcome × Ωg × Ωg,
          genStepSampleProb C E Pg θ (p.1, p.2, rest) := by
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hne : p.1 ≠ p.2
    · simp [hne]
    · simp only [hne, ↓reduceIte]
      exact Finset.sum_eq_zero fun rest _ ↦ by
        rcases rest with ⟨xs, ω, g₁, g₂⟩; simp [genStepSampleProb, hne]
  rw [hdiag]
  have hterm : ∀ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
      (∑ rest : (χ × χ × χ × χ) × QFIMOutcome × Ωg × Ωg,
        genStepSampleProb C E Pg θ (p.1, p.2, rest)) =
        ((c : ℝ) * ((c : ℝ) - 1))⁻¹ := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    rw [Fintype.sum_prod_type]
    have h1 : ∀ xs : χ × χ × χ × χ,
        (∑ rest₁ : QFIMOutcome × Ωg × Ωg,
          genStepSampleProb C E Pg θ (p.1, p.2, xs, rest₁)) =
        ∑ ω : QFIMOutcome, ((c : ℝ) * ((c : ℝ) - 1))⁻¹ *
          qfimSampleProb C θ E (orderedPair p.1 p.2).1 (orderedPair p.1 p.2).2 xs ω := by
      intro xs
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Fintype.sum_prod_type]
      simp only [genStepSampleProb_apply, ne_eq, hne, not_false_eq_true, ↓reduceIte]
      simp_rw [← Finset.mul_sum, hPg_sum θ p.2, mul_one]
      rw [← Finset.mul_sum, hPg_sum θ p.1, mul_one]
    simp_rw [h1, ← Finset.mul_sum, sum_qfimSampleProb, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard]
  exact mul_inv_cancel₀ (mul_ne_zero hc0 hc1)

/-- Single step of general-loss 2-QNSCD (`eq:2QNCD update`):
`θ - η • |Z̄(i, j)|⁻¹ ((c/2) (G_i e_i + G_j e_j))`. -/
def genQnscdStep {d L : ℕ} {χ Ωg : Type*}
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ) (β η : ℝ)
    (θ : Coord d L → ℝ) (s : GenStepSample d L χ Ωg) : Coord d L → ℝ :=
  let c := Fintype.card (Coord d L)
  let (i, j, _, ω, g₁, g₂) := s
  θ - η • ((matAbs (zBarMat c β i j ω))⁻¹ *ᵥ gradEstimator c i j (Gg θ i g₁) (Gg θ j g₂))

lemma genQnscdStep_def {d L : ℕ} {χ Ωg : Type*}
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ) (β η : ℝ)
    (θ : Coord d L → ℝ) (s : GenStepSample d L χ Ωg) :
    genQnscdStep Gg β η θ s =
      θ - η • ((matAbs (zBarMat (Fintype.card (Coord d L)) β s.1 s.2.1 s.2.2.2.1))⁻¹ *ᵥ
        gradEstimator (Fintype.card (Coord d L)) s.1 s.2.1
          (Gg θ s.1 s.2.2.2.2.1) (Gg θ s.2.1 s.2.2.2.2.2)) := by
  unfold genQnscdStep; rfl

/-- Deterministic iterate `θ^(t)` generated along a `t`-step general 2-QNSCD trajectory. -/
def genQnscdPathState {d L : ℕ} {χ Ωg : Type*}
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ) (β η : ℝ) (θ₀ : Coord d L → ℝ) :
    ∀ {t : ℕ}, (Fin t → GenStepSample d L χ Ωg) → (Coord d L → ℝ)
  | 0, _ => θ₀
  | t + 1, path =>
      genQnscdStep Gg β η (genQnscdPathState Gg β η θ₀ (Fin.init path)) (path (Fin.last t))

lemma genQnscdPathState_zero {d L : ℕ} {χ Ωg : Type*}
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ) (β η : ℝ) (θ₀ : Coord d L → ℝ)
    (path : Fin 0 → GenStepSample d L χ Ωg) :
    genQnscdPathState Gg β η θ₀ path = θ₀ := by
  simp only [genQnscdPathState]

lemma genQnscdPathState_succ {d L : ℕ} {χ Ωg : Type*}
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ) (β η : ℝ) (θ₀ : Coord d L → ℝ)
    {t : ℕ} (path : Fin (t + 1) → GenStepSample d L χ Ωg) :
    genQnscdPathState Gg β η θ₀ path =
      genQnscdStep Gg β η (genQnscdPathState Gg β η θ₀ (Fin.init path)) (path (Fin.last t)) := by
  simp only [genQnscdPathState]

/-- Joint probability of a `t`-step stochastic trajectory under general-loss 2-QNSCD. -/
def genQnscdPathProb {d L : ℕ} {χ Ωg : Type*} [Fintype χ]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β η : ℝ) (θ₀ : Coord d L → ℝ) :
    ∀ {t : ℕ}, (Fin t → GenStepSample d L χ Ωg) → ℝ
  | 0, _ => 1
  | t + 1, path =>
      let θprev := genQnscdPathState Gg β η θ₀ (Fin.init path)
      genQnscdPathProb C E Pg Gg β η θ₀ (Fin.init path) *
        genStepSampleProb C E Pg θprev (path (Fin.last t))

lemma genQnscdPathProb_zero {d L : ℕ} {χ Ωg : Type*} [Fintype χ]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β η : ℝ) (θ₀ : Coord d L → ℝ)
    (path : Fin 0 → GenStepSample d L χ Ωg) :
    genQnscdPathProb C E Pg Gg β η θ₀ path = 1 := by
  simp only [genQnscdPathProb]

lemma genQnscdPathProb_succ {d L : ℕ} {χ Ωg : Type*} [Fintype χ]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β η : ℝ) (θ₀ : Coord d L → ℝ) {t : ℕ}
    (path : Fin (t + 1) → GenStepSample d L χ Ωg) :
    genQnscdPathProb C E Pg Gg β η θ₀ path =
      genQnscdPathProb C E Pg Gg β η θ₀ (Fin.init path) *
        genStepSampleProb C E Pg (genQnscdPathState Gg β η θ₀ (Fin.init path))
          (path (Fin.last t)) := by
  simp only [genQnscdPathProb]

lemma genQnscdPathProb_nonneg {d L : ℕ} {χ Ωg : Type*} [Fintype χ]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ} (hPg : ∀ θ k ωg, 0 ≤ Pg θ k ωg)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β η : ℝ) (θ₀ : Coord d L → ℝ) {t : ℕ}
    (path : Fin t → GenStepSample d L χ Ωg) :
    0 ≤ genQnscdPathProb C E Pg Gg β η θ₀ path := by
  induction t with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg (ih (Fin.init path)) (genStepSampleProb_nonneg C E hPg _ _)

/-- Exact expectation `𝔼[f(θ^(t))]` under the `t`-step general-loss 2-QNSCD trajectory. -/
def genQnscdExpectation {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β η : ℝ) (θ₀ : Coord d L → ℝ) (t : ℕ)
    (f : (Coord d L → ℝ) → ℝ) : ℝ :=
  ∑ path : Fin t → GenStepSample d L χ Ωg,
    genQnscdPathProb C E Pg Gg β η θ₀ path * f (genQnscdPathState Gg β η θ₀ path)

lemma genQnscdExpectation_def {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β η : ℝ) (θ₀ : Coord d L → ℝ) (t : ℕ)
    (f : (Coord d L → ℝ) → ℝ) :
    genQnscdExpectation C E Pg Gg β η θ₀ t f =
      ∑ path : Fin t → GenStepSample d L χ Ωg,
        genQnscdPathProb C E Pg Gg β η θ₀ path * f (genQnscdPathState Gg β η θ₀ path) := by
  unfold genQnscdExpectation; rfl

@[simp]
lemma genQnscdExpectation_zero {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β η : ℝ) (θ₀ : Coord d L → ℝ) (f : (Coord d L → ℝ) → ℝ) :
    genQnscdExpectation C E Pg Gg β η θ₀ 0 f = f θ₀ := by
  simp [genQnscdExpectation, genQnscdPathProb, genQnscdPathState]

private lemma sum_pi_fin_succ_gen {α : Type*} [Fintype α] (k : ℕ) (F : (Fin (k + 1) → α) → ℝ) :
    ∑ path : Fin (k + 1) → α, F path =
      ∑ prev : Fin k → α, ∑ last : α, F (Fin.snoc prev last) := by
  let e : (Fin k → α) × α ≃ (Fin (k + 1) → α) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun path ↦ (Fin.init path, path (Fin.last k))
      left_inv := fun ⟨prev, last⟩ ↦ Prod.ext (by simp) (by simp)
      right_inv := fun path ↦ Fin.snoc_init_self path }
  rw [← Fintype.sum_equiv e (fun p ↦ F (Fin.snoc p.1 p.2)) F (fun _ ↦ rfl), Fintype.sum_prod_type]

/-- Markov tower identity for `genQnscdExpectation`. -/
theorem genQnscdExpectation_succ {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β η : ℝ) (θ₀ : Coord d L → ℝ) (t : ℕ)
    (f : (Coord d L → ℝ) → ℝ) :
    genQnscdExpectation C E Pg Gg β η θ₀ (t + 1) f =
      genQnscdExpectation C E Pg Gg β η θ₀ t
        (fun θ ↦ ∑ s : GenStepSample d L χ Ωg,
          genStepSampleProb C E Pg θ s * f (genQnscdStep Gg β η θ s)) := by
  rw [genQnscdExpectation, genQnscdExpectation, sum_pi_fin_succ_gen]
  refine Finset.sum_congr rfl fun prev _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun last _ ↦ ?_
  dsimp only [genQnscdPathProb, genQnscdPathState]
  rw [Fin.init_snoc, Fin.snoc_last, mul_assoc]

lemma sum_genQnscdPathProb_eq_one {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (hc : 2 ≤ Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ} (hPg_sum : ∀ θ k, ∑ ωg : Ωg, Pg θ k ωg = 1)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β η : ℝ) (θ₀ : Coord d L → ℝ) (t : ℕ) :
    ∑ path : Fin t → GenStepSample d L χ Ωg, genQnscdPathProb C E Pg Gg β η θ₀ path = 1 := by
  have hexp : genQnscdExpectation C E Pg Gg β η θ₀ t (fun _ ↦ 1) = 1 := by
    induction t with
    | zero => simp
    | succ k ih =>
      rw [genQnscdExpectation_succ]
      simp_rw [mul_one, sum_genStepSampleProb_eq_one hc C E hPg_sum]
      exact ih
  simpa only [genQnscdExpectation, mul_one] using hexp

lemma genQnscdExpectation_mono_on {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ} (hPg : ∀ θ k ωg, 0 ≤ Pg θ k ωg)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β η : ℝ) (θ₀ : Coord d L → ℝ) (t : ℕ)
    {f g : (Coord d L → ℝ) → ℝ}
    (hfg : ∀ path : Fin t → GenStepSample d L χ Ωg,
      0 < genQnscdPathProb C E Pg Gg β η θ₀ path →
      f (genQnscdPathState Gg β η θ₀ path) ≤ g (genQnscdPathState Gg β η θ₀ path)) :
    genQnscdExpectation C E Pg Gg β η θ₀ t f ≤
      genQnscdExpectation C E Pg Gg β η θ₀ t g := by
  refine Finset.sum_le_sum fun path _ ↦ ?_
  have hnn := genQnscdPathProb_nonneg C E hPg Gg β η θ₀ path
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · rw [← h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hfg path hpos) hnn

lemma genQnscdExpectation_mono {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ} (hPg : ∀ θ k ωg, 0 ≤ Pg θ k ωg)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β η : ℝ) (θ₀ : Coord d L → ℝ) (t : ℕ)
    {f g : (Coord d L → ℝ) → ℝ} (hfg : ∀ θ, f θ ≤ g θ) :
    genQnscdExpectation C E Pg Gg β η θ₀ t f ≤
      genQnscdExpectation C E Pg Gg β η θ₀ t g :=
  Finset.sum_le_sum fun path _ ↦ mul_le_mul_of_nonneg_left (hfg _)
    (genQnscdPathProb_nonneg C E hPg Gg β η θ₀ path)

lemma genQnscdExpectation_add {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β η : ℝ) (θ₀ : Coord d L → ℝ) (t : ℕ) (f g : (Coord d L → ℝ) → ℝ) :
    genQnscdExpectation C E Pg Gg β η θ₀ t (fun θ ↦ f θ + g θ) =
      genQnscdExpectation C E Pg Gg β η θ₀ t f +
        genQnscdExpectation C E Pg Gg β η θ₀ t g := by
  simp only [genQnscdExpectation, mul_add, Finset.sum_add_distrib]

lemma genQnscdExpectation_const_mul {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β η : ℝ) (θ₀ : Coord d L → ℝ) (t : ℕ) (a : ℝ) (f : (Coord d L → ℝ) → ℝ) :
    genQnscdExpectation C E Pg Gg β η θ₀ t (fun θ ↦ a * f θ) =
      a * genQnscdExpectation C E Pg Gg β η θ₀ t f := by
  simp only [genQnscdExpectation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

lemma genQnscdExpectation_const {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (hc : 2 ≤ Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ} (hPg_sum : ∀ θ k, ∑ ωg : Ωg, Pg θ k ωg = 1)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β η : ℝ) (θ₀ : Coord d L → ℝ) (t : ℕ) (a : ℝ) :
    genQnscdExpectation C E Pg Gg β η θ₀ t (fun _ ↦ a) = a := by
  rw [genQnscdExpectation, ← Finset.sum_mul, sum_genQnscdPathProb_eq_one hc C E hPg_sum, one_mul]

/-- Conditional expectation `𝔼_θ[gᵢ² + gⱼ²]` for a fixed pair `(i, j)` under `(Pg, Gg)`. -/
def genStepGradPairSqMoment {d L : ℕ} {Ωg : Type*} [Fintype Ωg]
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (θ : Coord d L → ℝ) (i j : Coord d L) : ℝ :=
  ∑ g₁ : Ωg, ∑ g₂ : Ωg, Pg θ i g₁ * Pg θ j g₂ * ((Gg θ i g₁) ^ 2 + (Gg θ j g₂) ^ 2)

lemma genStepGradPairSqMoment_def {d L : ℕ} {Ωg : Type*} [Fintype Ωg]
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (θ : Coord d L → ℝ) (i j : Coord d L) :
    genStepGradPairSqMoment Pg Gg θ i j =
      ∑ g₁ : Ωg, ∑ g₂ : Ωg, Pg θ i g₁ * Pg θ j g₂ * ((Gg θ i g₁) ^ 2 + (Gg θ j g₂) ^ 2) := by
  unfold genStepGradPairSqMoment; rfl

lemma genStepGradPairSqMoment_nonneg {d L : ℕ} {Ωg : Type*} [Fintype Ωg]
    {Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ} (hPg : ∀ θ k ωg, 0 ≤ Pg θ k ωg)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (θ : Coord d L → ℝ) (i j : Coord d L) :
    0 ≤ genStepGradPairSqMoment Pg Gg θ i j :=
  Finset.sum_nonneg fun g₁ _ ↦ Finset.sum_nonneg fun g₂ _ ↦
    mul_nonneg (mul_nonneg (hPg θ i g₁) (hPg θ j g₂)) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Second-moment constant `α²(Ω)` over a domain `Ω`:
`sup_{θ ∈ Ω, i ≠ j} 𝔼[‖(Z̃_{[i,j]} - (2β/c)I₂)⁻¹‖²] 𝔼[gᵢ² + gⱼ²]`. -/
def genAlphaSqOn {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β : ℝ) (Ω : Set (Coord d L → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ (θ : Coord d L → ℝ), θ ∈ Ω ∧ ∃ (i j : Coord d L), i ≠ j ∧
    r = stepInvZSqMoment C E β θ i j * genStepGradPairSqMoment Pg Gg θ i j}

/-- Set of parameter vectors reachable with strictly positive probability from `θ₀` across all
time steps `t : ℕ`. -/
def genReachable {d L : ℕ} {χ Ωg : Type*} [Fintype χ]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β η : ℝ) (θ₀ : Coord d L → ℝ) : Set (Coord d L → ℝ) :=
  {θ | ∃ (t : ℕ) (path : Fin t → GenStepSample d L χ Ωg),
    0 < genQnscdPathProb C E Pg Gg β η θ₀ path ∧ θ = genQnscdPathState Gg β η θ₀ path}

lemma genReachable_mem {d L : ℕ} {χ Ωg : Type*} [Fintype χ]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β η : ℝ) (θ₀ : Coord d L → ℝ)
    (t : ℕ) (path : Fin t → GenStepSample d L χ Ωg)
    (hp : 0 < genQnscdPathProb C E Pg Gg β η θ₀ path) :
    genQnscdPathState Gg β η θ₀ path ∈ genReachable C E Pg Gg β η θ₀ :=
  ⟨t, path, hp, rfl⟩

lemma genReachable_mem_iff {d L : ℕ} {χ Ωg : Type*} [Fintype χ]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β η : ℝ) (θ₀ θ : Coord d L → ℝ) :
    θ ∈ genReachable C E Pg Gg β η θ₀ ↔
      ∃ (t : ℕ) (path : Fin t → GenStepSample d L χ Ωg),
        0 < genQnscdPathProb C E Pg Gg β η θ₀ path ∧
          θ = genQnscdPathState Gg β η θ₀ path := by
  unfold genReachable; rfl

lemma genAlphaSqOn_nonneg {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ} (hPg : ∀ θ k ωg, 0 ≤ Pg θ k ωg)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β : ℝ) {Ω : Set (Coord d L → ℝ)} {θ₀ : Coord d L → ℝ} (hθ₀ : θ₀ ∈ Ω)
    (hBdd : ∃ B : ℝ, ∀ θ ∈ Ω, ∀ i j : Coord d L, i ≠ j →
      stepInvZSqMoment C E β θ i j * genStepGradPairSqMoment Pg Gg θ i j ≤ B) :
    0 ≤ genAlphaSqOn C E Pg Gg β Ω := by
  have hcard1 : 1 < (Finset.univ : Finset (Coord d L)).card := by
    simpa [Finset.card_univ] using (by omega : 1 < Fintype.card (Coord d L))
  obtain ⟨i₀, _, j₀, _, hij₀⟩ := Finset.one_lt_card.mp hcard1
  obtain ⟨B, hB⟩ := hBdd
  have hBddAbove : BddAbove {r : ℝ | ∃ (θ : Coord d L → ℝ), θ ∈ Ω ∧ ∃ (i j : Coord d L),
      i ≠ j ∧ r = stepInvZSqMoment C E β θ i j * genStepGradPairSqMoment Pg Gg θ i j} := by
    refine ⟨B, ?_⟩
    rintro r ⟨θ, hθ, i, j, hij, rfl⟩
    exact hB θ hθ i j hij
  have hr0 : 0 ≤ stepInvZSqMoment C E β θ₀ i₀ j₀ * genStepGradPairSqMoment Pg Gg θ₀ i₀ j₀ :=
    mul_nonneg (stepInvZSqMoment_nonneg C E β θ₀ i₀ j₀)
      (genStepGradPairSqMoment_nonneg hPg Gg θ₀ i₀ j₀)
  exact hr0.trans (le_csSup hBddAbove ⟨θ₀, hθ₀, i₀, j₀, hij₀, rfl⟩)

lemma genAlphaSqOn_le {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β : ℝ) {Ω : Set (Coord d L → ℝ)} {θ₀ : Coord d L → ℝ} (hθ₀ : θ₀ ∈ Ω) {B : ℝ}
    (hB : ∀ θ ∈ Ω, ∀ i j : Coord d L, i ≠ j →
      stepInvZSqMoment C E β θ i j * genStepGradPairSqMoment Pg Gg θ i j ≤ B) :
    genAlphaSqOn C E Pg Gg β Ω ≤ B := by
  have hcard1 : 1 < (Finset.univ : Finset (Coord d L)).card := by
    simpa [Finset.card_univ] using (by omega : 1 < Fintype.card (Coord d L))
  obtain ⟨i₀, _, j₀, _, hij₀⟩ := Finset.one_lt_card.mp hcard1
  refine csSup_le ⟨_, ⟨θ₀, hθ₀, i₀, j₀, hij₀, rfl⟩⟩ ?_
  rintro r ⟨θ, hθ, i, j, hij, rfl⟩
  exact hB θ hθ i j hij

lemma stepMomentPair_le_genAlphaSqOn {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (β : ℝ) {Ω : Set (Coord d L → ℝ)}
    (hBdd : ∃ B : ℝ, ∀ θ ∈ Ω, ∀ i j : Coord d L, i ≠ j →
      stepInvZSqMoment C E β θ i j * genStepGradPairSqMoment Pg Gg θ i j ≤ B)
    {θ : Coord d L → ℝ} (hθ : θ ∈ Ω) {i j : Coord d L} (hij : i ≠ j) :
    stepInvZSqMoment C E β θ i j * genStepGradPairSqMoment Pg Gg θ i j ≤
      genAlphaSqOn C E Pg Gg β Ω := by
  obtain ⟨B, hB⟩ := hBdd
  have hBddAbove : BddAbove {r : ℝ | ∃ (θ' : Coord d L → ℝ), θ' ∈ Ω ∧ ∃ (i' j' : Coord d L),
      i' ≠ j' ∧ r = stepInvZSqMoment C E β θ' i' j' * genStepGradPairSqMoment Pg Gg θ' i' j'} := by
    refine ⟨B, ?_⟩
    rintro r ⟨θ', hθ', i', j', hij', rfl⟩
    exact hB θ' hθ' i' j' hij'
  exact le_csSup hBddAbove ⟨θ, hθ, i, j, hij, rfl⟩

private lemma offDiag_card_cast_gen {κ : Type*} [Fintype κ] (hc : 1 ≤ Fintype.card κ) :
    ((Finset.univ : Finset κ).offDiag.card : ℝ) =
      (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ,
    show Fintype.card κ * Fintype.card κ - Fintype.card κ =
        Fintype.card κ * (Fintype.card κ - 1) by rw [Nat.mul_sub_left_distrib, mul_one],
    Nat.cast_mul, Nat.cast_sub hc, Nat.cast_one]

private lemma sum_offDiag_inv_card_eq_one_gen {κ : Type*} [Fintype κ] (hc : 2 ≤ Fintype.card κ) :
    ∑ _p ∈ (Finset.univ : Finset κ).offDiag,
        ((Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) - 1))⁻¹ = 1 := by
  have hc0 : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card κ)
  have hc1 : (0 : ℝ) < (Fintype.card κ : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hc
    linarith
  rw [Finset.sum_const, nsmul_eq_mul, offDiag_card_cast_gen (by omega)]
  exact mul_inv_cancel₀ (mul_ne_zero hc0.ne' hc1.ne')

private lemma dotProduct_mulVec_le_l2_opNorm_sq_gen {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : n → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ ‖M‖ ^ 2 * (v ⬝ᵥ v) := by
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 v)‖ ≤
      ‖M‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 v)
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 v)‖ ^ 2 ≤
      (‖M‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hlhs : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 v)‖ ^ 2 =
      (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    change ‖M.toEuclideanLin (WithLp.toLp 2 v)‖ ^ 2 = (M *ᵥ v) ⬝ᵥ (M *ᵥ v)
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  have hrhs : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hlhs, mul_pow, hrhs] at hsq
  exact hsq

private lemma sum_genStepSampleProb_mul {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (θ : Coord d L → ℝ) (F : GenStepSample d L χ Ωg → ℝ) :
    let c := Fintype.card (Coord d L)
    ∑ s : GenStepSample d L χ Ωg, genStepSampleProb C E Pg θ s * F s =
      ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        ((c : ℝ) * ((c : ℝ) - 1))⁻¹ *
          ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
            qfimSampleProb C θ E (orderedPair p.1 p.2).1 (orderedPair p.1 p.2).2 xs ω *
              ∑ g₁ : Ωg, ∑ g₂ : Ωg,
                Pg θ p.1 g₁ * Pg θ p.2 g₂ * F (p.1, p.2, xs, ω, g₁, g₂) := by
  let e : (Coord d L × Coord d L) × ((χ × χ × χ × χ) × QFIMOutcome × Ωg × Ωg) ≃
      GenStepSample d L χ Ωg := Equiv.prodAssoc _ _ _
  have hsplit : (∑ s : GenStepSample d L χ Ωg, genStepSampleProb C E Pg θ s * F s) =
      ∑ p : Coord d L × Coord d L,
        ∑ rest : (χ × χ × χ × χ) × QFIMOutcome × Ωg × Ωg,
          genStepSampleProb C E Pg θ (p.1, p.2, rest) * F (p.1, p.2, rest) := by
    rw [← Fintype.sum_equiv e _ (fun s ↦ genStepSampleProb C E Pg θ s * F s) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    rfl
  rw [hsplit]
  have hfilt : (Finset.univ.filter fun p : Coord d L × Coord d L ↦ p.1 ≠ p.2) =
      (Finset.univ : Finset (Coord d L)).offDiag := by ext ⟨i, j⟩; simp
  have hdiag : ∑ p : Coord d L × Coord d L,
      ∑ rest : (χ × χ × χ × χ) × QFIMOutcome × Ωg × Ωg,
        genStepSampleProb C E Pg θ (p.1, p.2, rest) * F (p.1, p.2, rest) =
      ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        ∑ rest : (χ × χ × χ × χ) × QFIMOutcome × Ωg × Ωg,
          genStepSampleProb C E Pg θ (p.1, p.2, rest) * F (p.1, p.2, rest) := by
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hne : p.1 ≠ p.2
    · simp [hne]
    · simp only [hne, ↓reduceIte]
      exact Finset.sum_eq_zero fun rest _ ↦ by
        rcases rest with ⟨xs, ω, g₁, g₂⟩; simp [genStepSampleProb_apply, hne]
  rw [hdiag]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xs _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Fintype.sum_prod_type, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
  simp only [genStepSampleProb_apply, ne_eq, hne, not_false_eq_true, ↓reduceIte]; ring

private lemma embedVec_eq_add_smul_gen {κ : Type*} [DecidableEq κ] (i j : κ) (v : Fin 2 → ℝ) :
    embedVec i j v = v 0 • Pi.single i 1 + v 1 • Pi.single j 1 := by
  ext k; simp [embedVec_apply, Pi.single_apply]

private lemma gradEstimator_eq_add_basis_gen {κ : Type*} [DecidableEq κ]
    (c : ℕ) (i j : κ) (gi gj : ℝ) :
    gradEstimator c i j gi gj =
      gi • gradEstimator c i j 1 0 + gj • gradEstimator c i j 0 1 := by
  ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gradEstimator_apply]; ring

private lemma dotProduct_gradPairVec_embedVec_gen {d L : ℕ} (g : Coord d L → ℝ)
    {i j : Coord d L} (hij : i ≠ j) (w : Fin 2 → ℝ) :
    let k₁ := (orderedPair i j).1
    let k₂ := (orderedPair i j).2
    g ⬝ᵥ embedVec k₁ k₂ w = gradPairVec g i j ⬝ᵥ embedVec k₁ k₂ w := by
  intro k₁ k₂
  have hne : k₁ ≠ k₂ := orderedPair_fst_ne_snd hij
  rw [dotProduct_embedVec hne g w, dotProduct_embedVec hne (gradPairVec g i j) w]
  congr 1
  dsimp only [k₁, k₂]; rw [orderedPair_def]
  split_ifs <;> · ext idx; fin_cases idx <;> simp [gradPairVec_apply, hij, hij.symm]

private lemma inv_matAbs_zTildeMat_mulVec_gradPairVec_gen {d L : ℕ} {c : ℕ} {β : ℝ}
    (hc : 2 < c) (hβ : (c : ℝ) / (2 * ((c : ℝ) - 2)) < β)
    (g : Coord d L → ℝ) {i j : Coord d L} (hij : i ≠ j) (ω : QFIMOutcome) :
    (matAbs (zTildeMat c β i j ω - (2 * β / (c : ℝ)) • 1))⁻¹ *ᵥ gradPairVec g i j =
      embedVec (orderedPair i j).1 (orderedPair i j).2
        ((shiftedZSubmat c β ω)⁻¹ *ᵥ orderedGradVec i j (g i) (g j)) := by
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc2 : (0 : ℝ) < (c : ℝ) - 2 := by
    have h2 : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  have hβ_pos : 0 < β := lt_trans (div_pos hc0 (by positivity)) hβ
  have hr_pos : 0 < 2 * β / (c : ℝ) := by positivity
  have hne : (orderedPair i j).1 ≠ (orderedPair i j).2 := orderedPair_fst_ne_snd hij
  rw [matAbs_zTildeMat_sub_eq hc hβ hij ω,
    inv_embedSubmat_add_diagOffBlock hne (shiftedZSubmat_posDef hc hβ ω) hr_pos.ne',
    gradPairVec_eq_embedVec, Matrix.add_mulVec, embedSubmat_mulVec_embedVec hne,
    diagOffBlock_mulVec_embedVec, add_zero]

private lemma dotProduct_sum_smul_mulVec_gen {ι₁ ι₂ κ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ] (w : ι₁ → ι₂ → ℝ) (A : ι₂ → Matrix κ κ ℝ) (v : κ → ℝ) :
    v ⬝ᵥ (∑ i : ι₁, ∑ j : ι₂, w i j • A j) *ᵥ v =
      ∑ i : ι₁, ∑ j : ι₂, w i j * (v ⬝ᵥ A j *ᵥ v) := by
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]

private lemma gen_t1_inner_pair_eq {d L : ℕ} {Ωg : Type*} [Fintype Ωg]
    (hc : 2 < Fintype.card (Coord d L))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (gradL : (Coord d L → ℝ) → (Coord d L → ℝ))
    (hPg_sum : ∀ θ k, ∑ ωg : Ωg, Pg θ k ωg = 1)
    (hGg_unbiased : ∀ θ k, ∑ ωg : Ωg, Pg θ k ωg * Gg θ k ωg = gradL θ k)
    {β : ℝ} (hβ : (Fintype.card (Coord d L) : ℝ) / (2 * ((Fintype.card (Coord d L) : ℝ) - 2)) < β)
    (θ : Coord d L → ℝ) {i j : Coord d L} (hij : i ≠ j) (ω : QFIMOutcome) :
    let c := Fintype.card (Coord d L)
    let gL := gradL θ
    ∑ g₁ : Ωg, ∑ g₂ : Ωg,
        Pg θ i g₁ * Pg θ j g₂ *
          (gL ⬝ᵥ ((matAbs (zBarMat c β i j ω))⁻¹ *ᵥ gradEstimator c i j (Gg θ i g₁) (Gg θ j g₂))) =
      ((c : ℝ) - 1)⁻¹ *
        (gradPairVec gL i j ⬝ᵥ
          (matAbs (zTildeMat c β i j ω - (2 * β / (c : ℝ)) • 1))⁻¹ *ᵥ
            gradPairVec gL i j) := by
  intro c gL
  let M : Matrix (Coord d L) (Coord d L) ℝ := (matAbs (zBarMat c β i j ω))⁻¹
  let c₁ : ℝ := gL ⬝ᵥ (M *ᵥ gradEstimator c i j 1 0)
  let c₂ : ℝ := gL ⬝ᵥ (M *ᵥ gradEstimator c i j 0 1)
  have hlin : ∀ a b : ℝ, gL ⬝ᵥ (M *ᵥ gradEstimator c i j a b) = a * c₁ + b * c₂ := fun a b ↦ by
    rw [gradEstimator_eq_add_basis_gen c i j a b, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
  have hstep : ∑ g₁ : Ωg, ∑ g₂ : Ωg,
        Pg θ i g₁ * Pg θ j g₂ * (gL ⬝ᵥ (M *ᵥ gradEstimator c i j (Gg θ i g₁) (Gg θ j g₂))) =
      gL i * c₁ + gL j * c₂ := by
    simp_rw [hlin, mul_add, Finset.sum_add_distrib]
    have ht1 : ∑ g₁ : Ωg, ∑ g₂ : Ωg, Pg θ i g₁ * Pg θ j g₂ * (Gg θ i g₁ * c₁) = gL i * c₁ := by
      simp_rw [show ∀ g₁ g₂, Pg θ i g₁ * Pg θ j g₂ * (Gg θ i g₁ * c₁) =
          (Pg θ i g₁ * Gg θ i g₁ * c₁) * Pg θ j g₂ from fun _ _ ↦ by ring,
        ← Finset.mul_sum, hPg_sum θ j, mul_one, ← Finset.sum_mul, hGg_unbiased θ i]; rfl
    have ht2 : ∑ g₁ : Ωg, ∑ g₂ : Ωg, Pg θ i g₁ * Pg θ j g₂ * (Gg θ j g₂ * c₂) = gL j * c₂ := by
      simp_rw [show ∀ g₁ g₂, Pg θ i g₁ * Pg θ j g₂ * (Gg θ j g₂ * c₂) =
          Pg θ i g₁ * (Pg θ j g₂ * Gg θ j g₂ * c₂) from fun _ _ ↦ by ring,
        ← Finset.mul_sum, ← Finset.sum_mul, hGg_unbiased θ j, hPg_sum θ i, one_mul]; rfl
    rw [ht1, ht2]
  change ∑ g₁ : Ωg, ∑ g₂ : Ωg, Pg θ i g₁ * Pg θ j g₂ * (gL ⬝ᵥ (M *ᵥ _)) = _
  rw [hstep, ← hlin (gL i) (gL j)]
  have hup := (twoQnscd_updateVec_equiv hc hβ hij ω (gL i) (gL j)).2.1
  dsimp only [M]
  rw [hup, dotProduct_smul, smul_eq_mul, dotProduct_gradPairVec_embedVec_gen gL hij,
    ← inv_matAbs_zTildeMat_mulVec_gradPairVec_gen hc hβ gL hij ω]

/-- **General-loss step `T₂` second-moment bound (`SupplementMaterial_npj.tex:786-792`)**:
for any `θ ∈ Ω` with bounded second moments `genAlphaSqOn C E Pg Gg β Ω`,
`𝔼[(θ' - θ)ᵀ(θ' - θ)] ≤ (η² / (c - 1)²) α²`. -/
theorem gen_step_t2_bound {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ} (hPg_nonneg : ∀ θ k ωg, 0 ≤ Pg θ k ωg)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ) {β : ℝ}
    (hβ : (Fintype.card (Coord d L) : ℝ) / (2 * ((Fintype.card (Coord d L) : ℝ) - 2)) < β)
    {Ω : Set (Coord d L → ℝ)}
    (hBdd : ∃ B : ℝ, ∀ θ ∈ Ω, ∀ i j : Coord d L, i ≠ j →
      stepInvZSqMoment C E β θ i j * genStepGradPairSqMoment Pg Gg θ i j ≤ B)
    (η : ℝ) {θ : Coord d L → ℝ} (hθ : θ ∈ Ω) :
    let c := Fintype.card (Coord d L)
    ∑ s : GenStepSample d L χ Ωg,
        genStepSampleProb C E Pg θ s *
          ((genQnscdStep Gg β η θ s - θ) ⬝ᵥ (genQnscdStep Gg β η θ s - θ)) ≤
      (η ^ 2 / ((c : ℝ) - 1) ^ 2) * genAlphaSqOn C E Pg Gg β Ω := by
  intro c
  have hstep : ∀ {i j : Coord d L} (hij : i ≠ j) (ω : QFIMOutcome) (gi gj : ℝ),
      ((-(η • ((matAbs (zBarMat c β i j ω))⁻¹ *ᵥ gradEstimator c i j gi gj))) ⬝ᵥ
        (-(η • ((matAbs (zBarMat c β i j ω))⁻¹ *ᵥ gradEstimator c i j gi gj)))) ≤
        η ^ 2 * ((c : ℝ) - 1)⁻¹ ^ 2 * (‖(shiftedZSubmat c β ω)⁻¹‖ ^ 2 * (gi ^ 2 + gj ^ 2)) := by
    intro i j hij ω gi gj
    have hup := (twoQnscd_updateVec_equiv hc hβ hij ω gi gj).2.1
    rw [dotProduct_neg, neg_dotProduct, neg_neg, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, hup, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      embedVec_dotProduct_embedVec (orderedPair_fst_ne_snd hij)]
    have hnorm := dotProduct_mulVec_le_l2_opNorm_sq_gen (shiftedZSubmat c β ω)⁻¹
      (orderedGradVec i j gi gj)
    rw [orderedGradVec_dotProduct_self] at hnorm
    have hle := mul_le_mul_of_nonneg_left hnorm
      (mul_nonneg (sq_nonneg η) (sq_nonneg (((c : ℝ) - 1)⁻¹)))
    nlinarith [sq η, sq ((c : ℝ) - 1)⁻¹]
  rw [sum_genStepSampleProb_mul]
  have hpair_le : ∀ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
      ((c : ℝ) * ((c : ℝ) - 1))⁻¹ *
        ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
          qfimSampleProb C θ E (orderedPair p.1 p.2).1 (orderedPair p.1 p.2).2 xs ω *
            ∑ g₁ : Ωg, ∑ g₂ : Ωg,
              Pg θ p.1 g₁ * Pg θ p.2 g₂ *
                ((genQnscdStep Gg β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ) ⬝ᵥ
                  (genQnscdStep Gg β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ)) ≤
        ((c : ℝ) * ((c : ℝ) - 1))⁻¹ *
          (η ^ 2 * ((c : ℝ) - 1)⁻¹ ^ 2 * genAlphaSqOn C E Pg Gg β Ω) := by
    intro p hp
    have hij : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hinner1 : ∀ (xs : χ × χ × χ × χ) (ω : QFIMOutcome),
        ∑ g₁ : Ωg, ∑ g₂ : Ωg, Pg θ p.1 g₁ * Pg θ p.2 g₂ *
            ((genQnscdStep Gg β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ) ⬝ᵥ
              (genQnscdStep Gg β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ)) ≤
          η ^ 2 * ((c : ℝ) - 1)⁻¹ ^ 2 * ‖(shiftedZSubmat c β ω)⁻¹‖ ^ 2 *
            genStepGradPairSqMoment Pg Gg θ p.1 p.2 := fun xs ω ↦ by
      rw [genStepGradPairSqMoment, Finset.mul_sum]
      refine Finset.sum_le_sum fun g₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun g₂ _ ↦ ?_
      have hp_nn : 0 ≤ Pg θ p.1 g₁ * Pg θ p.2 g₂ :=
        mul_nonneg (hPg_nonneg θ p.1 g₁) (hPg_nonneg θ p.2 g₂)
      have hstep_diff : genQnscdStep Gg β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ =
          -(η • ((matAbs (zBarMat c β p.1 p.2 ω))⁻¹ *ᵥ
            gradEstimator c p.1 p.2 (Gg θ p.1 g₁) (Gg θ p.2 g₂))) := by
        unfold genQnscdStep; exact sub_sub_cancel_left θ _
      rw [hstep_diff]
      exact (mul_le_mul_of_nonneg_left
        (hstep hij ω (Gg θ p.1 g₁) (Gg θ p.2 g₂)) hp_nn).trans_eq (by ring)
    have hsum_xs :
        ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
          qfimSampleProb C θ E (orderedPair p.1 p.2).1 (orderedPair p.1 p.2).2 xs ω *
            ∑ g₁ : Ωg, ∑ g₂ : Ωg, Pg θ p.1 g₁ * Pg θ p.2 g₂ *
              ((genQnscdStep Gg β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ) ⬝ᵥ
                (genQnscdStep Gg β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ)) ≤
          η ^ 2 * ((c : ℝ) - 1)⁻¹ ^ 2 *
            (stepInvZSqMoment C E β θ p.1 p.2 * genStepGradPairSqMoment Pg Gg θ p.1 p.2) := by
      refine (Finset.sum_le_sum fun xs _ ↦ Finset.sum_le_sum fun ω _ ↦
        mul_le_mul_of_nonneg_left (hinner1 xs ω) (qfimSampleProb_nonneg C θ E _ _ xs ω)).trans_eq ?_
      dsimp only [c]
      rw [stepInvZSqMoment_def, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xs _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ ↦ by ring
    have h2c : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    exact mul_le_mul_of_nonneg_left (hsum_xs.trans (mul_le_mul_of_nonneg_left
      (stepMomentPair_le_genAlphaSqOn C E Pg Gg β hBdd hθ hij) (by positivity)))
      (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (by linarith)))
  exact (Finset.sum_le_sum hpair_le).trans_eq (by
    rw [← Finset.sum_mul, sum_offDiag_inv_card_eq_one_gen (by omega), one_mul, div_eq_mul_inv,
      inv_pow])

/-- **General-loss one-step conditional expectation descent (`SupplementMaterial_npj.tex:811`)**:
for any loss `L`, gradient map `gradL`, and unbiased coordinate estimators `(Pg, Gg)`, whenever
`θ ∈ Ω` under `IsPairwiseSmoothOn Ω Ls₂ L gradL` and
`SatisfiesRegQGIOn Ω (pqcEqfi C E) β μBar θStar L gradL`,
`𝔼[L(θ') - L(θ*) | θ] ≤ (1 - 4 μ̄ β / (c(c-1)Ls₂)) (L(θ) - L(θ*)) + α²β² / (2(c-1)²Ls₂)`. -/
theorem general_one_step_qnscd_descent {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    {lossFn : (Coord d L → ℝ) → ℝ} {gradL : (Coord d L → ℝ) → (Coord d L → ℝ)}
    (hPg_nonneg : ∀ θ k ωg, 0 ≤ Pg θ k ωg) (hPg_sum : ∀ θ k, ∑ ωg : Ωg, Pg θ k ωg = 1)
    (hGg_unbiased : ∀ θ k, ∑ ωg : Ωg, Pg θ k ωg * Gg θ k ωg = gradL θ k)
    {Ω : Set (Coord d L → ℝ)} {Ls₂ β μBar : ℝ} {θStar : Coord d L → ℝ}
    (hβ : (Fintype.card (Coord d L) : ℝ) / (2 * ((Fintype.card (Coord d L) : ℝ) - 2)) < β)
    (hSmooth : IsPairwiseSmoothOn Ω Ls₂ lossFn gradL)
    (hQGI : SatisfiesRegQGIOn Ω (pqcEqfi C E) β μBar θStar lossFn gradL)
    (hBdd : ∃ B : ℝ, ∀ θ ∈ Ω, ∀ i j : Coord d L, i ≠ j →
      stepInvZSqMoment C E β θ i j * genStepGradPairSqMoment Pg Gg θ i j ≤ B)
    {θ : Coord d L → ℝ} (hθ : θ ∈ Ω) :
    let c := Fintype.card (Coord d L)
    let η := β / Ls₂
    ∑ s : GenStepSample d L χ Ωg,
        genStepSampleProb C E Pg θ s * (lossFn (genQnscdStep Gg β η θ s) - lossFn θStar) ≤
      (1 - 4 * μBar * β / ((c : ℝ) * ((c : ℝ) - 1) * Ls₂)) * (lossFn θ - lossFn θStar) +
        genAlphaSqOn C E Pg Gg β Ω * β ^ 2 / (2 * ((c : ℝ) - 1) ^ 2 * Ls₂) := by
  intro c η
  obtain ⟨hLs, hup⟩ := (isPairwiseSmoothOn_iff _ _ _ _).mp hSmooth
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
    have h2 : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  have hc2 : (0 : ℝ) < (c : ℝ) - 2 := by
    have h2 : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  have hβ_pos : 0 < β := lt_trans (div_pos hc0 (by positivity)) hβ
  have hη_pos : 0 < η := div_pos hβ_pos hLs
  let gL := gradL θ
  have hsample : ∀ (i j : Coord d L) (hij : i ≠ j) xs ω g₁ g₂,
      let s : GenStepSample d L χ Ωg := (i, j, xs, ω, g₁, g₂)
      lossFn (genQnscdStep Gg β η θ s) - lossFn θStar ≤
        (lossFn θ - lossFn θStar) + gL ⬝ᵥ (genQnscdStep Gg β η θ s - θ) +
          (Ls₂ / 2) * ((genQnscdStep Gg β η θ s - θ) ⬝ᵥ (genQnscdStep Gg β η θ s - θ)) := by
    intro i j hij xs ω g₁ g₂ s
    let gi := Gg θ i g₁
    let gj := Gg θ j g₂
    let k₁ := (orderedPair i j).1
    let k₂ := (orderedPair i j).2
    let w : Fin 2 → ℝ := (shiftedZSubmat c β ω)⁻¹ *ᵥ orderedGradVec i j gi gj
    have hup_s := (twoQnscd_updateVec_equiv hc hβ hij ω gi gj).2.1
    have hstep_vec : genQnscdStep Gg β η θ s - θ =
        (-(η * ((c : ℝ) - 1)⁻¹ * w 0)) • Pi.single k₁ 1 +
          (-(η * ((c : ℝ) - 1)⁻¹ * w 1)) • Pi.single k₂ 1 := by
      rw [show genQnscdStep Gg β η θ s - θ =
            -(η • ((matAbs (zBarMat c β i j ω))⁻¹ *ᵥ gradEstimator c i j gi gj)) by
          rw [genQnscdStep_def]; abel, hup_s, embedVec_eq_add_smul_gen]
      ext k; simp only [Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    have hsm := hup k₁ k₂ θ hθ (-(η * ((c : ℝ) - 1)⁻¹ * w 0)) (-(η * ((c : ℝ) - 1)⁻¹ * w 1))
    dsimp only at hsm
    rw [← hstep_vec, show θ + (genQnscdStep Gg β η θ s - θ) = genQnscdStep Gg β η θ s by abel]
      at hsm
    linarith
  have hsum_le :
      ∑ s : GenStepSample d L χ Ωg,
          genStepSampleProb C E Pg θ s * (lossFn (genQnscdStep Gg β η θ s) - lossFn θStar) ≤
      ∑ s : GenStepSample d L χ Ωg, genStepSampleProb C E Pg θ s *
        ((lossFn θ - lossFn θStar) + gL ⬝ᵥ (genQnscdStep Gg β η θ s - θ) +
          (Ls₂ / 2) * ((genQnscdStep Gg β η θ s - θ) ⬝ᵥ (genQnscdStep Gg β η θ s - θ))) := by
    rw [sum_genStepSampleProb_mul, sum_genStepSampleProb_mul]
    refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun xs _ ↦ Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun g₁ _ ↦ Finset.sum_le_sum fun g₂ _ ↦ mul_le_mul_of_nonneg_left
          (hsample p.1 p.2 (Finset.mem_offDiag.mp hp).2.2 xs ω g₁ g₂)
          (mul_nonneg (hPg_nonneg θ p.1 g₁) (hPg_nonneg θ p.2 g₂)))
        (qfimSampleProb_nonneg C θ E _ _ xs ω)) (by positivity)
  have hsplit_rhs :
      ∑ s : GenStepSample d L χ Ωg, genStepSampleProb C E Pg θ s *
        ((lossFn θ - lossFn θStar) + gL ⬝ᵥ (genQnscdStep Gg β η θ s - θ) +
          (Ls₂ / 2) * ((genQnscdStep Gg β η θ s - θ) ⬝ᵥ (genQnscdStep Gg β η θ s - θ))) =
      (lossFn θ - lossFn θStar) +
        (∑ s : GenStepSample d L χ Ωg, genStepSampleProb C E Pg θ s *
          (gL ⬝ᵥ (genQnscdStep Gg β η θ s - θ))) +
        (Ls₂ / 2) * (∑ s : GenStepSample d L χ Ωg, genStepSampleProb C E Pg θ s *
          ((genQnscdStep Gg β η θ s - θ) ⬝ᵥ (genQnscdStep Gg β η θ s - θ))) := by
    have hconst : ∑ s : GenStepSample d L χ Ωg,
        genStepSampleProb C E Pg θ s * (lossFn θ - lossFn θStar) = lossFn θ - lossFn θStar := by
      rw [← Finset.sum_mul, sum_genStepSampleProb_eq_one (by omega) C E hPg_sum θ, one_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, hconst, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have ht1_eq :
      ∑ s : GenStepSample d L χ Ωg,
          genStepSampleProb C E Pg θ s * (gL ⬝ᵥ (genQnscdStep Gg β η θ s - θ)) =
      -(η * ((c : ℝ) - 1)⁻¹) *
        ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
          ((c : ℝ) * ((c : ℝ) - 1))⁻¹ *
            ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
              qfimSampleProb C θ E (orderedPair p.1 p.2).1 (orderedPair p.1 p.2).2 xs ω *
                (gradPairVec gL p.1 p.2 ⬝ᵥ
                  (matAbs (zTildeMat c β p.1 p.2 ω - (2 * β / (c : ℝ)) • 1))⁻¹ *ᵥ
                    gradPairVec gL p.1 p.2) := by
    rw [sum_genStepSampleProb_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hij : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hinner : ∀ (xs : χ × χ × χ × χ) (ω : QFIMOutcome),
        ∑ g₁ : Ωg, ∑ g₂ : Ωg, Pg θ p.1 g₁ * Pg θ p.2 g₂ *
            (gL ⬝ᵥ (genQnscdStep Gg β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ)) =
          -(η * ((c : ℝ) - 1)⁻¹) *
            (gradPairVec gL p.1 p.2 ⬝ᵥ
              (matAbs (zTildeMat c β p.1 p.2 ω - (2 * β / (c : ℝ)) • 1))⁻¹ *ᵥ
                gradPairVec gL p.1 p.2) := fun xs ω ↦ by
      have hsub_dot : ∀ g₁ g₂ : Ωg,
          gL ⬝ᵥ (genQnscdStep Gg β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ) =
            (-η) * (gL ⬝ᵥ ((matAbs (zBarMat c β p.1 p.2 ω))⁻¹ *ᵥ
              gradEstimator c p.1 p.2 (Gg θ p.1 g₁) (Gg θ p.2 g₂))) := fun g₁ g₂ ↦ by
        have hstep_diff : genQnscdStep Gg β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ =
            -(η • ((matAbs (zBarMat c β p.1 p.2 ω))⁻¹ *ᵥ
              gradEstimator c p.1 p.2 (Gg θ p.1 g₁) (Gg θ p.2 g₂))) := by
          unfold genQnscdStep; exact sub_sub_cancel_left θ _
        rw [hstep_diff, dotProduct_neg, dotProduct_smul, smul_eq_mul]; ring
      simp_rw [hsub_dot, show ∀ a b, a * (-η * b) = (-η) * (a * b) from fun _ _ ↦ by ring,
        ← Finset.mul_sum]
      rw [gen_t1_inner_pair_eq hc Pg Gg gradL hPg_sum hGg_unbiased hβ θ hij ω]; ring
    have hmul_c : ∀ (xs : χ × χ × χ × χ) (ω : QFIMOutcome),
        qfimSampleProb C θ E (orderedPair p.1 p.2).1 (orderedPair p.1 p.2).2 xs ω *
          (-(η * ((c : ℝ) - 1)⁻¹) *
            (gradPairVec gL p.1 p.2 ⬝ᵥ
              (matAbs (zTildeMat c β p.1 p.2 ω - (2 * β / (c : ℝ)) • 1))⁻¹ *ᵥ
                gradPairVec gL p.1 p.2)) =
        -(η * ((c : ℝ) - 1)⁻¹) *
          (qfimSampleProb C θ E (orderedPair p.1 p.2).1 (orderedPair p.1 p.2).2 xs ω *
            (gradPairVec gL p.1 p.2 ⬝ᵥ
              (matAbs (zTildeMat c β p.1 p.2 ω - (2 * β / (c : ℝ)) • 1))⁻¹ *ᵥ
                gradPairVec gL p.1 p.2)) := fun xs ω ↦ by ring
    have houter :
        ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
          qfimSampleProb C θ E (orderedPair p.1 p.2).1 (orderedPair p.1 p.2).2 xs ω *
            ∑ g₁ : Ωg, ∑ g₂ : Ωg, Pg θ p.1 g₁ * Pg θ p.2 g₂ *
              (gL ⬝ᵥ (genQnscdStep Gg β η θ (p.1, p.2, xs, ω, g₁, g₂) - θ)) =
          -(η * ((c : ℝ) - 1)⁻¹) *
            ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
              qfimSampleProb C θ E (orderedPair p.1 p.2).1 (orderedPair p.1 p.2).2 xs ω *
                (gradPairVec gL p.1 p.2 ⬝ᵥ
                  (matAbs (zTildeMat c β p.1 p.2 ω - (2 * β / (c : ℝ)) • 1))⁻¹ *ᵥ
                    gradPairVec gL p.1 p.2) := by
      simp_rw [hinner, hmul_c, ← Finset.mul_sum]
    rw [houter]; ring
  have ht1_lb :
      (4 * μBar / (c : ℝ)) * (lossFn θ - lossFn θStar) ≤
        ∑ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
          ((c : ℝ) * ((c : ℝ) - 1))⁻¹ *
            ∑ xs : χ × χ × χ × χ, ∑ ω : QFIMOutcome,
              qfimSampleProb C θ E (orderedPair p.1 p.2).1 (orderedPair p.1 p.2).2 xs ω *
                (gradPairVec gL p.1 p.2 ⬝ᵥ
                  (matAbs (zTildeMat c β p.1 p.2 ω - (2 * β / (c : ℝ)) • 1))⁻¹ *ᵥ
                    gradPairVec gL p.1 p.2) := by
    have hstep_a : ∀ p ∈ (Finset.univ : Finset (Coord d L)).offDiag,
        gradPairVec gL p.1 p.2 ⬝ᵥ (expectedShiftedZ C E β θ p.1 p.2)⁻¹ *ᵥ gradPairVec gL p.1 p.2 ≤
          ∑ xs, ∑ ω, qfimSampleProb C θ E (orderedPair p.1 p.2).1 (orderedPair p.1 p.2).2 xs ω *
            (gradPairVec gL p.1 p.2 ⬝ᵥ
              (matAbs (zTildeMat c β p.1 p.2 ω - (2 * β / (c : ℝ)) • 1))⁻¹ *ᵥ
                gradPairVec gL p.1 p.2) := fun p hp ↦ by
      have hq := quad_inv_expectedShiftedZ_le hc C E hβ θ (Finset.mem_offDiag.mp hp).2.2
        (gradPairVec gL p.1 p.2)
      dsimp only at hq; rwa [dotProduct_sum_smul_mulVec_gen] at hq
    have hsum_cd_a := (regEqfiMetric_quad_le_sum_offDiag_inv_expectedShiftedZ hc C E hβ θ gL).trans
      (Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hstep_a p hp) (by positivity))
    have hqgi := (satisfiesRegQGIOn_iff _ _ _ _ _ _ _).mp hQGI θ hθ
    have he := mul_le_mul_of_nonneg_left hqgi (by positivity : 0 ≤ 4 / (c : ℝ))
    have hlhs_eq : (4 / (c : ℝ)) * (μBar * (lossFn θ - lossFn θStar)) =
        (4 * μBar / (c : ℝ)) * (lossFn θ - lossFn θStar) := by ring
    have hrhs_eq : (4 / (c : ℝ)) *
        ((1 / 2 : ℝ) * (gL ⬝ᵥ (regEqfiMetric (pqcEqfi C E) β θ)⁻¹.mulVec gL)) =
        (2 / (c : ℝ)) * (gL ⬝ᵥ (regEqfiMetric (pqcEqfi C E) β θ)⁻¹ *ᵥ gL) := by ring
    rw [hlhs_eq, hrhs_eq] at he
    exact he.trans hsum_cd_a
  have ht1_ub :
      ∑ s : GenStepSample d L χ Ωg,
          genStepSampleProb C E Pg θ s * (gL ⬝ᵥ (genQnscdStep Gg β η θ s - θ)) ≤
        -(4 * μBar * β / ((c : ℝ) * ((c : ℝ) - 1) * Ls₂)) * (lossFn θ - lossFn θStar) := by
    rw [ht1_eq]
    have hmul := mul_le_mul_of_nonneg_left ht1_lb (mul_nonneg hη_pos.le (inv_nonneg.mpr hc1.le))
    have hrhs_simp : -(η * ((c : ℝ) - 1)⁻¹) * ((4 * μBar / (c : ℝ)) * (lossFn θ - lossFn θStar)) =
        -(4 * μBar * β / ((c : ℝ) * ((c : ℝ) - 1) * Ls₂)) * (lossFn θ - lossFn θStar) := by
      dsimp only [η]; field_simp [hc0.ne', hc1.ne', hLs.ne']
    linarith [hmul, hrhs_simp]
  have ht2_ub :
      (Ls₂ / 2) * ∑ s : GenStepSample d L χ Ωg, genStepSampleProb C E Pg θ s *
          ((genQnscdStep Gg β η θ s - θ) ⬝ᵥ (genQnscdStep Gg β η θ s - θ)) ≤
        genAlphaSqOn C E Pg Gg β Ω * β ^ 2 / (2 * ((c : ℝ) - 1) ^ 2 * Ls₂) := by
    have hmul := mul_le_mul_of_nonneg_left
      (gen_step_t2_bound hc C E hPg_nonneg Gg hβ hBdd η hθ) (by positivity : 0 ≤ Ls₂ / 2)
    exact hmul.trans_eq (by dsimp only [c, η]; field_simp [hc1.ne', hLs.ne'])
  rw [hsplit_rhs] at hsum_le
  linarith [hsum_le, ht1_ub, ht2_ub]

/-- **General-loss basin-restricted Theorem 3 (`thm:2QNCDconv`)**: convergence of 2-QNSCD for any
loss `lossFn` with gradient `gradL` and unbiased bounded-moment estimators `(Pg, Gg)` on a
trajectory-invariant domain `Ω` satisfying `IsPairwiseSmoothOn Ω` and `SatisfiesRegQGIOn Ω`. -/
theorem general_twoQnscd_convergence_on {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (lossFn : (Coord d L → ℝ) → ℝ) (gradL : (Coord d L → ℝ) → (Coord d L → ℝ))
    (hPg_nonneg : ∀ θ k ωg, 0 ≤ Pg θ k ωg) (hPg_sum : ∀ θ k, ∑ ωg : Ωg, Pg θ k ωg = 1)
    (hGg_unbiased : ∀ θ k, ∑ ωg : Ωg, Pg θ k ωg * Gg θ k ωg = gradL θ k)
    {Ω : Set (Coord d L → ℝ)} {Ls₂ β μBar : ℝ} {θStar θ₀ : Coord d L → ℝ}
    (hβ : (Fintype.card (Coord d L) : ℝ) / (2 * ((Fintype.card (Coord d L) : ℝ) - 2)) < β)
    (hμ : 0 < μBar)
    (hmin : ∀ θ, lossFn θStar ≤ lossFn θ)
    (hSmooth : IsPairwiseSmoothOn Ω Ls₂ lossFn gradL)
    (hQGI : SatisfiesRegQGIOn Ω (pqcEqfi C E) β μBar θStar lossFn gradL)
    (hBdd : ∃ B : ℝ, ∀ θ ∈ Ω, ∀ i j : Coord d L, i ≠ j →
      stepInvZSqMoment C E β θ i j * genStepGradPairSqMoment Pg Gg θ i j ≤ B)
    (hΩ : ∀ (t : ℕ) (path : Fin t → GenStepSample d L χ Ωg),
      0 < genQnscdPathProb C E Pg Gg β (β / Ls₂) θ₀ path →
      genQnscdPathState Gg β (β / Ls₂) θ₀ path ∈ Ω) :
    let c := Fintype.card (Coord d L)
    let αSq := genAlphaSqOn C E Pg Gg β Ω
    let η := β / Ls₂
    (∀ t : ℕ,
      genQnscdExpectation C E Pg Gg β η θ₀ t (fun θ ↦ lossFn θ - lossFn θStar) ≤
        (1 - 4 * μBar * β / ((c : ℝ) ^ 2 * Ls₂)) ^ t * (lossFn θ₀ - lossFn θStar) +
          αSq * β / (4 * μBar)) ∧
    Filter.limsup
      (fun t : ℕ ↦ genQnscdExpectation C E Pg Gg β η θ₀ t (fun θ ↦ lossFn θ - lossFn θStar))
      Filter.atTop ≤ αSq * β / (4 * μBar) := by
  intro c αSq η
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by
    have h2 : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  have hc2 : (0 : ℝ) < (c : ℝ) - 2 := by
    have h2 : (2 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    linarith
  have hβ_pos : 0 < β := lt_trans (div_pos hc0 (by positivity)) hβ
  have hLs : 0 < Ls₂ := ((isPairwiseSmoothOn_iff _ _ _ _).mp hSmooth).1
  have hθ₀ : θ₀ ∈ Ω := by
    have hp0 : 0 < genQnscdPathProb C E Pg Gg β η θ₀ Fin.elim0 := by
      rw [genQnscdPathProb_zero]; exact zero_lt_one
    have hs0 := hΩ 0 Fin.elim0 hp0
    rwa [genQnscdPathState_zero] at hs0
  have hα_nonneg : 0 ≤ αSq := genAlphaSqOn_nonneg hc C E hPg_nonneg Gg β hθ₀ hBdd
  have hΔ_nonneg : 0 ≤ αSq * β / (4 * μBar) := by positivity
  let u : ℕ → ℝ := fun t ↦
    genQnscdExpectation C E Pg Gg β η θ₀ t (fun θ ↦ lossFn θ - lossFn θStar)
  rcases basin_contraction_le hc hβ_pos (pqcEqfi_posSemidef C E) hmin hSmooth hQGI with
      hconst | ⟨_, hr_le1, _⟩
  · have hu_zero : ∀ t : ℕ, u t = 0 := fun t ↦ by
      dsimp only [u]
      rw [genQnscdExpectation_def]
      refine Finset.sum_eq_zero fun path _ ↦ ?_
      have hnn := genQnscdPathProb_nonneg C E hPg_nonneg Gg β η θ₀ path
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · rw [← h0, zero_mul]
      · have hcp := hconst _ (hΩ t path hpos)
        dsimp only [η] at hcp ⊢
        rw [hcp, sub_self, mul_zero]
    have h0_diff : lossFn θ₀ - lossFn θStar = 0 := sub_eq_zero.mpr (hconst θ₀ hθ₀)
    refine ⟨fun t ↦ ?_, ?_⟩
    · change u t ≤ _; rw [hu_zero t, h0_diff, mul_zero, zero_add]; exact hΔ_nonneg
    · change Filter.limsup u Filter.atTop ≤ _
      rw [show u = fun _ ↦ (0 : ℝ) from funext hu_zero]
      exact tendsto_const_nhds.limsup_eq.le.trans hΔ_nonneg
  · let r : ℝ := 4 * μBar * β / ((c : ℝ) * ((c : ℝ) - 1) * Ls₂)
    let r' : ℝ := 4 * μBar * β / ((c : ℝ) ^ 2 * Ls₂)
    let b : ℝ := αSq * β ^ 2 / (2 * ((c : ℝ) - 1) ^ 2 * Ls₂)
    have hr0 : 0 < r := by positivity
    have hr'0 : 0 < r' := by positivity
    have hc_ge3 : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 3 ≤ c)
    have hr1 : r ≤ 1 := hr_le1.trans ((inv_le_one₀ hc1).mpr (by linarith))
    have hr'_le_r : r' ≤ r :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hb0 : 0 ≤ b := by positivity
    have hstep : ∀ t : ℕ, u (t + 1) ≤ (1 - r) * u t + b := fun t ↦ by
      dsimp only [u]; rw [genQnscdExpectation_succ]
      have hmono := genQnscdExpectation_mono_on C E hPg_nonneg Gg β η θ₀ t
        (f := fun θ ↦ ∑ s : GenStepSample d L χ Ωg,
          genStepSampleProb C E Pg θ s * (lossFn (genQnscdStep Gg β η θ s) - lossFn θStar))
        (g := fun θ ↦ (1 - r) * (lossFn θ - lossFn θStar) + b)
        fun path hp ↦ general_one_step_qnscd_descent hc C E Pg Gg hPg_nonneg hPg_sum hGg_unbiased
          hβ hSmooth hQGI hBdd (hΩ t path hp)
      rwa [genQnscdExpectation_add, genQnscdExpectation_const_mul,
        genQnscdExpectation_const (by omega) C E hPg_sum] at hmono
    have hrec : ∀ t : ℕ, u t ≤ (1 - r) ^ t * (lossFn θ₀ - lossFn θStar) + b / r := fun t ↦ by
      have h := geometric_recurrence_le hr0 hr1 hb0 hstep t
      have hu0 : u 0 = lossFn θ₀ - lossFn θStar := by simp [u]
      rwa [hu0] at h
    have hbr : b / r ≤ αSq * β / (4 * μBar) := by
      have heq : b / r = ((c : ℝ) / (2 * ((c : ℝ) - 1))) * (αSq * β / (4 * μBar)) := by
        dsimp only [b, r]; field_simp [hc0.ne', hc1.ne', hLs.ne', hβ_pos.ne', hμ.ne']
      rw [heq]
      exact mul_le_of_le_one_left hΔ_nonneg ((div_le_one (by positivity)).mpr (by linarith))
    have h1r_le : 1 - r ≤ 1 - r' := sub_le_sub_left hr'_le_r 1
    have h1r_nn : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    have hbound : ∀ t : ℕ,
        u t ≤ (1 - r') ^ t * (lossFn θ₀ - lossFn θStar) + αSq * β / (4 * μBar) := fun t ↦
      (hrec t).trans (add_le_add (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ h1r_nn h1r_le t) (sub_nonneg.mpr (hmin θ₀))) hbr)
    have hu_nn : ∀ t : ℕ, 0 ≤ u t := fun t ↦ by
      have h := genQnscdExpectation_mono C E hPg_nonneg Gg β η θ₀ t
        (f := fun _ ↦ (0 : ℝ)) (g := fun θ ↦ lossFn θ - lossFn θStar)
        (fun θ ↦ sub_nonneg.mpr (hmin θ))
      rwa [genQnscdExpectation_const (by omega) C E hPg_sum] at h
    exact ⟨hbound, limsup_le_of_geometric_bound (h1r_nn.trans h1r_le) (sub_lt_self 1 hr'0) hu_nn
      hbound⟩

/-- **General-loss global Theorem 3 (`thm:2QNCDconv`, `ArticleFile_npj.tex:4277-4294`)**:
convergence of 2-QNSCD for any loss `lossFn` with gradient `gradL` under **global** pairwise
`L₂`-smoothness (`IsPairwiseSmooth`, Assumption 1) and **global** regularized QGI
(`SatisfiesRegQGI`, Assumption 2) on all of `ℝ^c`, with second-moment constant `α²` taken over the
reachable iterates `genReachable C E Pg Gg β (β / Ls₂) θ₀`. -/
theorem general_twoQnscd_convergence {d L : ℕ} {χ Ωg : Type*} [Fintype χ] [Fintype Ωg]
    (hc : 2 < Fintype.card (Coord d L))
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    (Pg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (Gg : (Coord d L → ℝ) → Coord d L → Ωg → ℝ)
    (lossFn : (Coord d L → ℝ) → ℝ) (gradL : (Coord d L → ℝ) → (Coord d L → ℝ))
    (hPg_nonneg : ∀ θ k ωg, 0 ≤ Pg θ k ωg) (hPg_sum : ∀ θ k, ∑ ωg : Ωg, Pg θ k ωg = 1)
    (hGg_unbiased : ∀ θ k, ∑ ωg : Ωg, Pg θ k ωg * Gg θ k ωg = gradL θ k)
    {Ls₂ β μBar : ℝ} {θStar θ₀ : Coord d L → ℝ}
    (hβ : (Fintype.card (Coord d L) : ℝ) / (2 * ((Fintype.card (Coord d L) : ℝ) - 2)) < β)
    (hμ : 0 < μBar)
    (hmin : ∀ θ, lossFn θStar ≤ lossFn θ)
    (hSmooth : IsPairwiseSmooth Ls₂ lossFn gradL)
    (hQGI : SatisfiesRegQGI (pqcEqfi C E) β μBar θStar lossFn gradL)
    (hBdd : ∃ B : ℝ, ∀ θ ∈ genReachable C E Pg Gg β (β / Ls₂) θ₀,
      ∀ i j : Coord d L, i ≠ j →
      stepInvZSqMoment C E β θ i j * genStepGradPairSqMoment Pg Gg θ i j ≤ B) :
    let c := Fintype.card (Coord d L)
    let η := β / Ls₂
    let αSq := genAlphaSqOn C E Pg Gg β (genReachable C E Pg Gg β η θ₀)
    (∀ t : ℕ,
      genQnscdExpectation C E Pg Gg β η θ₀ t (fun θ ↦ lossFn θ - lossFn θStar) ≤
        (1 - 4 * μBar * β / ((c : ℝ) ^ 2 * Ls₂)) ^ t * (lossFn θ₀ - lossFn θStar) +
          αSq * β / (4 * μBar)) ∧
    Filter.limsup
      (fun t : ℕ ↦ genQnscdExpectation C E Pg Gg β η θ₀ t (fun θ ↦ lossFn θ - lossFn θStar))
      Filter.atTop ≤ αSq * β / (4 * μBar) :=
  general_twoQnscd_convergence_on hc C E Pg Gg lossFn gradL hPg_nonneg hPg_sum hGg_unbiased
    hβ hμ hmin
    ((isPairwiseSmoothOn_iff _ Ls₂ lossFn gradL).mpr
      ⟨((isPairwiseSmooth_iff Ls₂ lossFn gradL).mp hSmooth).1,
        fun i j θ _ αi αj ↦ ((isPairwiseSmooth_iff Ls₂ lossFn gradL).mp hSmooth).2 i j θ αi αj⟩)
    ((satisfiesRegQGIOn_iff _ (pqcEqfi C E) β μBar θStar lossFn gradL).mpr
      fun θ _ ↦ (satisfiesRegQGI_iff (pqcEqfi C E) β μBar θStar lossFn gradL).mp hQGI θ)
    hBdd
    (fun t path hp ↦ genReachable_mem C E Pg Gg β (β / Ls₂) θ₀ t path hp)

end GeneralTheorem3

/-! ### 2. Global Bounded-Gradient and Bounded-Moment Obstruction under Assumption 2 -/

section BoundedGradientObstruction

private lemma coord_lipschitz_of_hasDerivAt_bound {κ : Type*} [DecidableEq κ]
    {L : (κ → ℝ) → ℝ} {gradL : (κ → ℝ) → (κ → ℝ)} {B : ℝ}
    (hDeriv : ∀ θ k, HasDerivAt (fun t : ℝ ↦ L (Function.update θ k t)) (gradL θ k) (θ k))
    (hBdd : ∀ θ k, |gradL θ k| ≤ B) (θ : κ → ℝ) (k : κ) (x y : ℝ) :
    |L (Function.update θ k y) - L (Function.update θ k x)| ≤ B * |y - x| := by
  let f : ℝ → ℝ := fun t ↦ L (Function.update θ k t)
  have hf : ∀ t ∈ Set.univ, HasDerivWithinAt f (gradL (Function.update θ k t) k) Set.univ t := by
    intro t _
    have hd := hDeriv (Function.update θ k t) k
    have hfun : (fun s : ℝ ↦ L (Function.update (Function.update θ k t) k s)) = f := by
      funext s; simp only [f, Function.update_idem]
    rw [hfun, Function.update_self] at hd
    exact hd.hasDerivWithinAt
  have hf_bd : ∀ t ∈ Set.univ, ‖gradL (Function.update θ k t) k‖ ≤ B := by
    intro t _; simpa [Real.norm_eq_abs] using hBdd (Function.update θ k t) k
  have hdiff := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hf_bd convex_univ
    (Set.mem_univ x) (Set.mem_univ y)
  simpa only [f, Real.norm_eq_abs] using hdiff

private lemma continuous_of_coord_hasDerivAt_bound {κ : Type*} [Finite κ] [DecidableEq κ]
    {L : (κ → ℝ) → ℝ} {gradL : (κ → ℝ) → (κ → ℝ)} {B : ℝ}
    (hDeriv : ∀ θ k, HasDerivAt (fun t : ℝ ↦ L (Function.update θ k t)) (gradL θ k) (θ k))
    (hBdd : ∀ θ k, |gradL θ k| ≤ B) :
    Continuous L := by
  classical
  let _ := Fintype.ofFinite κ
  rw [continuous_iff_continuousAt]
  intro θ₀
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  let c : ℕ := Fintype.card κ
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hc0
    refine ⟨1, one_pos, fun θ _ ↦ ?_⟩
    have hsub : θ = θ₀ := funext fun k ↦ this.elim k
    rw [hsub, dist_self]; exact hε
  · have hB_nn : 0 ≤ B := by
      obtain ⟨k₀⟩ := Fintype.card_pos_iff.mp hcpos
      exact (abs_nonneg (gradL 0 k₀)).trans (hBdd 0 k₀)
    have hsum_bound : ∀ θ θ' : κ → ℝ, |L θ - L θ'| ≤ B * ∑ k : κ, |θ k - θ' k| := by
      intro θ θ'
      let P : Finset κ → Prop := fun s ↦
        |L (fun k ↦ if k ∈ s then θ k else θ' k) - L θ'| ≤ B * ∑ k ∈ s, |θ k - θ' k|
      have hP : ∀ s : Finset κ, P s := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [P, Finset.notMem_empty, ↓reduceIte, sub_self, abs_zero, Finset.sum_empty,
            mul_zero, le_rfl]
        | insert a s ha ih =>
          simp only [P] at ih ⊢
          let θs : κ → ℝ := fun k ↦ if k ∈ s then θ k else θ' k
          let θas : κ → ℝ := fun k ↦ if k ∈ insert a s then θ k else θ' k
          have hupd1 : θas = Function.update θs a (θ a) := by
            ext k
            by_cases hka : k = a
            · subst hka; simp [θas, θs]
            · simp [θas, θs, hka]
          have hupd2 : θs = Function.update θs a (θ' a) := by
            ext k
            by_cases hka : k = a
            · subst hka; simp [θs, ha]
            · simp [θs, hka]
          have hcoord : |L θas - L θs| ≤ B * |θ a - θ' a| := by
            rw [hupd1]
            nth_rw 2 [hupd2]
            exact coord_lipschitz_of_hasDerivAt_bound hDeriv hBdd θs a (θ' a) (θ a)
          have htri : |L θas - L θ'| ≤ |L θas - L θs| + |L θs - L θ'| := by
            rw [show L θas - L θ' = (L θas - L θs) + (L θs - L θ') by ring]
            exact abs_add_le _ _
          have hsum_ins : ∑ k ∈ insert a s, |θ k - θ' k| =
              |θ a - θ' a| + ∑ k ∈ s, |θ k - θ' k| := Finset.sum_insert ha
          rw [hsum_ins, mul_add]
          linarith
      have hfull := hP Finset.univ
      simpa only [P, Finset.mem_univ, ↓reduceIte] using hfull
    refine ⟨ε / (B * (c : ℝ) + 1), by positivity, fun θ hdist ↦ ?_⟩
    have hterm : ∀ k : κ, |θ k - θ₀ k| < ε / (B * (c : ℝ) + 1) := fun k ↦
      (norm_le_pi_norm (θ - θ₀) k).trans_lt hdist
    have hsum_lt : ∑ k : κ, |θ k - θ₀ k| ≤ (c : ℝ) * (ε / (B * (c : ℝ) + 1)) := by
      have hle : ∑ k : κ, |θ k - θ₀ k| ≤ ∑ _k : κ, (ε / (B * (c : ℝ) + 1)) :=
        Finset.sum_le_sum fun k _ ↦ (hterm k).le
      simpa [Finset.card_univ, nsmul_eq_mul, c] using hle
    have hlt : B * ((c : ℝ) * (ε / (B * (c : ℝ) + 1))) < ε := by
      have hden : 0 < B * (c : ℝ) + 1 := by positivity
      rw [show B * ((c : ℝ) * (ε / (B * (c : ℝ) + 1))) =
          ((B * (c : ℝ)) / (B * (c : ℝ) + 1)) * ε by ring]
      have hfrac : (B * (c : ℝ)) / (B * (c : ℝ) + 1) < 1 :=
        (div_lt_one hden).mpr (by linarith)
      exact mul_lt_of_lt_one_left hε hfrac
    exact lt_of_le_of_lt ((hsum_bound θ θ₀).trans (mul_le_mul_of_nonneg_left hsum_lt hB_nn)) hlt

/-- **Erratum 5 / Global Assumption 2 obstruction (`ArticleFile_npj.tex:4265-4294`)**:
any coordinatewise differentiable function `L : ℝ^c → ℝ` (`1 < c`) with uniformly bounded
gradient (`|gradL θ k| ≤ B`) that satisfies global `SatisfiesRegQGI` (`β, μBar > 0`) on all of
`ℝ^c` must be constant (`L θ = L θStar`). -/
theorem erratum5_bounded_grad_global_regQGI_forces_const {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hc : 1 < Fintype.card κ) {F : (κ → ℝ) → Matrix κ κ ℝ} (hPSD : ∀ θ, (F θ).PosSemidef)
    {β μBar : ℝ} (hβ : 0 < β) (hμ : 0 < μBar) {θStar : κ → ℝ}
    {L : (κ → ℝ) → ℝ} {gradL : (κ → ℝ) → (κ → ℝ)}
    (hmin : ∀ θ, L θStar ≤ L θ)
    (hDeriv : ∀ θ k, HasDerivAt (fun t : ℝ ↦ L (Function.update θ k t)) (gradL θ k) (θ k))
    {B : ℝ} (hBdd : ∀ θ k, |gradL θ k| ≤ B)
    (hQGI : SatisfiesRegQGI F β μBar θStar L gradL) :
    ∀ θ, L θ = L θStar := by
  by_contra hnot
  push Not at hnot
  obtain ⟨θ₀, hne⟩ := hnot
  have hΔ_pos : 0 < L θ₀ - L θStar := sub_pos.mpr (lt_of_le_of_ne (hmin θ₀) hne.symm)
  set Δ : ℝ := L θ₀ - L θStar
  have hPL := satisfiesRegQGI_implies_PL hc hβ hPSD hQGI
  have hL_ub : ∀ θ, L θ ≤ L θStar + ((Fintype.card κ : ℝ) * B ^ 2) / (4 * β * μBar) := by
    intro θ
    have hpl := hPL θ
    have hgn : gradL θ ⬝ᵥ gradL θ ≤ (Fintype.card κ : ℝ) * B ^ 2 := by
      have hsq : ∀ k, (gradL θ k) ^ 2 ≤ B ^ 2 := fun k ↦ by
        rw [← sq_abs (gradL θ k)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hBdd θ k) 2
      calc
        gradL θ ⬝ᵥ gradL θ = ∑ k : κ, (gradL θ k) ^ 2 := by simp [dotProduct, sq]
        _ ≤ ∑ _k : κ, B ^ 2 := Finset.sum_le_sum fun k _ ↦ hsq k
        _ = (Fintype.card κ : ℝ) * B ^ 2 := by simp
    have h1 : 2 * β * μBar * (L θ - L θStar) ≤ ((Fintype.card κ : ℝ) * B ^ 2) / 2 := by linarith
    have h2 : L θ - L θStar ≤ ((Fintype.card κ : ℝ) * B ^ 2) / (4 * β * μBar) := by
      have hden : 0 < 2 * β * μBar := by positivity
      have hdiv := (le_div_iff₀' hden).mpr h1
      exact hdiv.trans_eq (by ring)
    linarith
  set M₀ : ℝ := L θStar + ((Fintype.card κ : ℝ) * B ^ 2) / (4 * β * μBar)
  let r₀ : ℝ := Real.sqrt (1 + θ₀ ⬝ᵥ θ₀)
  have hr₀_pos : 0 < r₀ := by
    have hdot : 0 ≤ θ₀ ⬝ᵥ θ₀ := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (θ₀ k)
    exact Real.sqrt_pos.mpr (by linarith)
  let ε : ℝ := min (Δ / (3 * r₀)) (Real.sqrt (β * μBar * Δ))
  have hε_pos : 0 < ε := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hε_mul_r₀ : ε * r₀ ≤ Δ / 3 := by
    have hle : ε ≤ Δ / (3 * r₀) := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hle hr₀_pos.le
    exact hmul.trans_eq (by field_simp [hr₀_pos.ne'])
  have hε_sq : ε ^ 2 ≤ β * μBar * Δ := by
    have hle : ε ≤ Real.sqrt (β * μBar * Δ) := min_le_right _ _
    have hsq := pow_le_pow_left₀ hε_pos.le hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  let h : (κ → ℝ) → ℝ := fun θ ↦ L θ - ε * Real.sqrt (1 + θ ⬝ᵥ θ)
  have hcont_L : Continuous L := continuous_of_coord_hasDerivAt_bound hDeriv hBdd
  have hcont_dot : Continuous (fun θ : κ → ℝ ↦ 1 + θ ⬝ᵥ θ) := by
    simp only [dotProduct]
    fun_prop
  have hcont_h : Continuous h := hcont_L.sub (continuous_const.mul hcont_dot.sqrt)
  set R : ℝ := max 1 ((M₀ - h 0 + 1) / ε)
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  let K : Set (κ → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-R) R
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h0_mem : (0 : κ → ℝ) ∈ K := fun _ _ ↦ ⟨neg_nonpos.mpr hR_pos.le, hR_pos.le⟩
  have hK_ne : K.Nonempty := ⟨0, h0_mem⟩
  obtain ⟨θ₁, _, hθ₁_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont_h.continuousOn
  have hθ₁_global : ∀ θ : κ → ℝ, h θ ≤ h θ₁ := by
    intro θ
    by_cases hmem : θ ∈ K
    · exact hθ₁_max hmem
    · have hex : ∃ k : κ, R < |θ k| := by
        by_contra hall
        push Not at hall
        exact hmem fun k _ ↦ abs_le.mp (hall k)
      obtain ⟨k, hk⟩ := hex
      have hdot_ge : R ^ 2 < 1 + θ ⬝ᵥ θ := by
        have hterm : R ^ 2 < θ k ^ 2 := by
          have := pow_lt_pow_left₀ hk hR_pos.le two_ne_zero
          rwa [sq_abs] at this
        have hk_le : θ k ^ 2 ≤ θ ⬝ᵥ θ := by
          have h1 := Finset.single_le_sum (f := fun j : κ ↦ θ j * θ j)
            (fun j _ ↦ mul_self_nonneg (θ j)) (Finset.mem_univ k)
          simpa only [dotProduct, sq] using h1
        linarith
      have hsqrt_gt : R < Real.sqrt (1 + θ ⬝ᵥ θ) :=
        Real.lt_sqrt_of_sq_lt hdot_ge
      have hbd1 : h θ < M₀ - ε * R := by
        have hm := mul_lt_mul_of_pos_left hsqrt_gt hε_pos
        have hl := hL_ub θ
        dsimp only [h]; linarith
      have hbd2 : M₀ - ε * R ≤ h 0 - 1 := by
        have hle : (M₀ - h 0 + 1) / ε ≤ R := le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_left hle hε_pos.le
        have heq : ε * ((M₀ - h 0 + 1) / ε) = M₀ - h 0 + 1 := by field_simp [hε_pos.ne']
        linarith
      exact le_trans (by linarith) (hθ₁_max h0_mem)
  have hθ₁_deriv : ∀ k : κ,
      gradL θ₁ k - ε * (θ₁ k / Real.sqrt (1 + θ₁ ⬝ᵥ θ₁)) = 0 := by
    intro k
    let g : ℝ → ℝ := fun t ↦ h (Function.update θ₁ k t)
    have hlocal : IsLocalMax g (θ₁ k) :=
      Filter.Eventually.of_forall fun t ↦ by
        simpa only [g, Function.update_eq_self] using hθ₁_global (Function.update θ₁ k t)
    have hupd_dot : ∀ t : ℝ,
        1 + Function.update θ₁ k t ⬝ᵥ Function.update θ₁ k t =
          (1 + ∑ j ∈ Finset.univ.erase k, θ₁ j ^ 2) + t ^ 2 := by
      intro t
      simp only [dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
      have hrest : ∑ j ∈ Finset.univ.erase k,
          Function.update θ₁ k t j * Function.update θ₁ k t j =
          ∑ j ∈ Finset.univ.erase k, θ₁ j ^ 2 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]; ring
      rw [hrest]; ring
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase k, θ₁ j ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hbase_pos : 0 < (1 + ∑ j ∈ Finset.univ.erase k, θ₁ j ^ 2) + θ₁ k ^ 2 := by positivity
    have hdot_eq : (1 + ∑ j ∈ Finset.univ.erase k, θ₁ j ^ 2) + θ₁ k ^ 2 = 1 + θ₁ ⬝ᵥ θ₁ := by
      rw [← hupd_dot (θ₁ k), Function.update_eq_self]
    have hd_dot : HasDerivAt
        (fun t : ℝ ↦ 1 + Function.update θ₁ k t ⬝ᵥ Function.update θ₁ k t)
        (2 * θ₁ k) (θ₁ k) := by
      rw [show (fun t : ℝ ↦ 1 + Function.update θ₁ k t ⬝ᵥ Function.update θ₁ k t) =
          fun t ↦ (1 + ∑ j ∈ Finset.univ.erase k, θ₁ j ^ 2) + t ^ 2 from funext hupd_dot]
      exact ((hasDerivAt_pow 2 (θ₁ k)).const_add _).congr_deriv (by ring)
    have hd_sqrt : HasDerivAt
        (fun t : ℝ ↦ Real.sqrt (1 + Function.update θ₁ k t ⬝ᵥ Function.update θ₁ k t))
        (θ₁ k / Real.sqrt (1 + θ₁ ⬝ᵥ θ₁)) (θ₁ k) := by
      have hne0 : 1 + Function.update θ₁ k (θ₁ k) ⬝ᵥ Function.update θ₁ k (θ₁ k) ≠ 0 := by
        rw [Function.update_eq_self, ← hdot_eq]; exact hbase_pos.ne'
      have hs := hd_dot.sqrt hne0
      refine hs.congr_deriv ?_
      rw [Function.update_eq_self]
      ring
    have hd_g : HasDerivAt g (gradL θ₁ k - ε * (θ₁ k / Real.sqrt (1 + θ₁ ⬝ᵥ θ₁))) (θ₁ k) :=
      (hDeriv θ₁ k).sub (hd_sqrt.const_mul ε)
    have hz := hlocal.deriv_eq_zero
    rw [hd_g.deriv] at hz
    exact hz
  have hgrad_sq : gradL θ₁ ⬝ᵥ gradL θ₁ < ε ^ 2 := by
    have heq : gradL θ₁ ⬝ᵥ gradL θ₁ =
        ε ^ 2 * ((θ₁ ⬝ᵥ θ₁) / (1 + θ₁ ⬝ᵥ θ₁)) := by
      have hterm : ∀ k : κ, gradL θ₁ k = ε * (θ₁ k / Real.sqrt (1 + θ₁ ⬝ᵥ θ₁)) := fun k ↦
        sub_eq_zero.mp (hθ₁_deriv k)
      have h1nn : 0 ≤ 1 + θ₁ ⬝ᵥ θ₁ := by
        have hdot_nn : 0 ≤ θ₁ ⬝ᵥ θ₁ := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (θ₁ k)
        linarith
      have hsq : ∀ k : κ,
          (ε * (θ₁ k / Real.sqrt (1 + θ₁ ⬝ᵥ θ₁))) *
            (ε * (θ₁ k / Real.sqrt (1 + θ₁ ⬝ᵥ θ₁))) =
          (ε ^ 2 / (1 + θ₁ ⬝ᵥ θ₁)) * (θ₁ k * θ₁ k) := fun k ↦ by
        have hrs := Real.sq_sqrt h1nn
        calc
          (ε * (θ₁ k / Real.sqrt (1 + θ₁ ⬝ᵥ θ₁))) * (ε * (θ₁ k / Real.sqrt (1 + θ₁ ⬝ᵥ θ₁)))
              = ε ^ 2 * (θ₁ k * θ₁ k) / (Real.sqrt (1 + θ₁ ⬝ᵥ θ₁)) ^ 2 := by ring
          _ = (ε ^ 2 / (1 + θ₁ ⬝ᵥ θ₁)) * (θ₁ k * θ₁ k) := by rw [hrs]; ring
      calc
        gradL θ₁ ⬝ᵥ gradL θ₁
            = ∑ k : κ, (ε * (θ₁ k / Real.sqrt (1 + θ₁ ⬝ᵥ θ₁))) *
                (ε * (θ₁ k / Real.sqrt (1 + θ₁ ⬝ᵥ θ₁))) := by
                simp only [dotProduct, hterm]
        _ = ∑ k : κ, (ε ^ 2 / (1 + θ₁ ⬝ᵥ θ₁)) * (θ₁ k * θ₁ k) :=
              Finset.sum_congr rfl fun k _ ↦ hsq k
        _ = (ε ^ 2 / (1 + θ₁ ⬝ᵥ θ₁)) * (θ₁ ⬝ᵥ θ₁) := by
              rw [← Finset.mul_sum]; rfl
        _ = ε ^ 2 * ((θ₁ ⬝ᵥ θ₁) / (1 + θ₁ ⬝ᵥ θ₁)) := by ring
    have hdot_nn : 0 ≤ θ₁ ⬝ᵥ θ₁ := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (θ₁ k)
    have hfrac : (θ₁ ⬝ᵥ θ₁) / (1 + θ₁ ⬝ᵥ θ₁) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    rw [heq]
    nlinarith [sq_pos_of_pos hε_pos]
  have hpl_ub : L θ₁ - L θStar < Δ / 2 := by
    have hpl1 := hPL θ₁
    have h1 : 2 * β * μBar * (L θ₁ - L θStar) < ε ^ 2 / 2 := by linarith
    have h2 : L θ₁ - L θStar < ε ^ 2 / (4 * β * μBar) := by
      have hden : 0 < 2 * β * μBar := by positivity
      have hlt := (lt_div_iff₀' hden).mpr h1
      exact hlt.trans_eq (by ring)
    have h3 : ε ^ 2 / (4 * β * μBar) ≤ Δ / 4 := by
      have hden : 0 < 4 * β * μBar := by positivity
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
      nlinarith [hε_sq]
    linarith
  have hLθ₁_lb : (2 / 3 : ℝ) * Δ ≤ L θ₁ - L θStar := by
    have hmax0 := hθ₁_global θ₀
    have h1nn : 0 ≤ 1 + θ₁ ⬝ᵥ θ₁ := by
      have hdot_nn : 0 ≤ θ₁ ⬝ᵥ θ₁ := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (θ₁ k)
      linarith
    have hsq_pos : 0 ≤ ε * Real.sqrt (1 + θ₁ ⬝ᵥ θ₁) :=
      mul_nonneg hε_pos.le (Real.sqrt_nonneg _)
    dsimp only [h] at hmax0
    have hL1 : L θ₀ - ε * r₀ ≤ L θ₁ := by
      dsimp only [r₀] at hε_mul_r₀ ⊢
      linarith
    dsimp only [Δ] at hε_mul_r₀ ⊢
    linarith
  linarith

/-- **Bounded-moment global Assumption 2 obstruction**: if an unbiased estimator `(Pg, Gg)` has
uniformly bounded second moment `∑ ωg, Pg θ k ωg * (Gg θ k ωg)^2 ≤ B` globally over all
`θ ∈ ℝ^c` (`1 < c`), then `gradL` is uniformly bounded (`|gradL θ k| ≤ √B`) and global
`SatisfiesRegQGI` forces `L` to be constant. -/
theorem erratum5_bounded_moment_global_regQGI_forces_const {κ Ωg : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype Ωg]
    (hc : 1 < Fintype.card κ) {F : (κ → ℝ) → Matrix κ κ ℝ} (hPSD : ∀ θ, (F θ).PosSemidef)
    {β μBar : ℝ} (hβ : 0 < β) (hμ : 0 < μBar) {θStar : κ → ℝ}
    {L : (κ → ℝ) → ℝ} {gradL : (κ → ℝ) → (κ → ℝ)}
    (Pg : (κ → ℝ) → κ → Ωg → ℝ) (Gg : (κ → ℝ) → κ → Ωg → ℝ)
    (hPg_nonneg : ∀ θ k ωg, 0 ≤ Pg θ k ωg) (hPg_sum : ∀ θ k, ∑ ωg : Ωg, Pg θ k ωg = 1)
    (hGg_unbiased : ∀ θ k, ∑ ωg : Ωg, Pg θ k ωg * Gg θ k ωg = gradL θ k)
    {B : ℝ} (hMomBdd : ∀ θ k, ∑ ωg : Ωg, Pg θ k ωg * (Gg θ k ωg) ^ 2 ≤ B)
    (hmin : ∀ θ, L θStar ≤ L θ)
    (hDeriv : ∀ θ k, HasDerivAt (fun t : ℝ ↦ L (Function.update θ k t)) (gradL θ k) (θ k))
    (hQGI : SatisfiesRegQGI F β μBar θStar L gradL) :
    ∀ θ, L θ = L θStar := by
  have hk_ne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hB0 : 0 ≤ B :=
    (Finset.sum_nonneg fun ωg _ ↦ mul_nonneg (hPg_nonneg 0 (Classical.arbitrary κ) ωg)
      (sq_nonneg _)).trans (hMomBdd 0 (Classical.arbitrary κ))
  have hgradBdd : ∀ θ k, |gradL θ k| ≤ Real.sqrt B := fun θ k ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ωg)
      (fun ωg ↦ Real.sqrt (Pg θ k ωg)) (fun ωg ↦ Real.sqrt (Pg θ k ωg) * Gg θ k ωg)
    have hlhs : ∑ ωg : Ωg, Real.sqrt (Pg θ k ωg) * (Real.sqrt (Pg θ k ωg) * Gg θ k ωg) =
        gradL θ k := by
      rw [← hGg_unbiased θ k]
      refine Finset.sum_congr rfl fun ωg _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hPg_nonneg θ k ωg)]
    have hr1 : ∑ ωg : Ωg, Real.sqrt (Pg θ k ωg) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hPg_nonneg θ k _), hPg_sum θ k]
    have hr2 : ∑ ωg : Ωg, (Real.sqrt (Pg θ k ωg) * Gg θ k ωg) ^ 2 =
        ∑ ωg : Ωg, Pg θ k ωg * (Gg θ k ωg) ^ 2 := by
      refine Finset.sum_congr rfl fun ωg _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hPg_nonneg θ k ωg)]
    rw [hlhs, hr1, hr2, one_mul] at hcs
    have hsq_le : gradL θ k ^ 2 ≤ Real.sqrt B ^ 2 := hcs.trans ((hMomBdd θ k).trans_eq
      (Real.sq_sqrt hB0).symm)
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (Real.sqrt_nonneg B))
  exact erratum5_bounded_grad_global_regQGI_forces_const hc hPSD hβ hμ hmin hDeriv hgradBdd hQGI

end BoundedGradientObstruction

end Papers.arxiv_2407_13858


