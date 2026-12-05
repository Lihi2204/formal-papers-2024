module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tea Martinić Bilać, Stjepan Meljanac,
   Salvatore Mignemi, "Generalized Triply Special Relativity models and their classical limit",
   arXiv:2407.10616 (v1), https://arxiv.org/abs/2407.10616v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10616.PhaseSpacePoisson
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized TSR Poisson Jacobi Characterization, Master PDEs, Symmetries, and Snyder Limits

This module formalizes the first half of Section 4 of `arXiv:2407.10616v1` under standard Lean
axioms: the 14-generator Jacobi identity equivalence (`tsrPoisson_jacobi_iff`,
`tsrPoisson_jacobi_smoothPhaseFun_iff`, `snyderJacobi_iff_div`), canonical Poisson bracket
expansion of the phase-space ansatz into the seven master PDEs, sufficiency
(`ansatz_isTSRPoissonAlgebra`) and 5-tensor necessity (`ansatz_isTSRPdeAt_iff`), coordinate-swap
symmetries (`u ↔ v`), and the Snyder (`α = 0`) and dual Snyder (`β = 0`) Poisson limits.

## Formalization Notes

In `main.tex` (`arXiv:2407.10616v1`), Section 4, `\eqref{e-5}`
(line 375) prints `-2 f ∂f̃/∂u` instead of `+2 f ∂f̃/∂u` (`tsrPde5` vs. `tsrPde5Paper`), refuted
in `tsrPde5Paper_false_on_realization`.
-/

public section
noncomputable section
namespace Papers.arxiv_2407_10616
open scoped ContDiff Topology

private lemma tsrPde1LHS_eq (f g q) : tsrPde1LHS f g q =
    -2 * f q * du f q - 2 * g q * dv g q + invBracket0 f g q + f q * dz g q + g q * dz f q := rfl
private lemma tsrPde1_iff (f g q) : tsrPde1 f g q ↔ tsrPde1LHS f g q = 1 := Iff.rfl
private lemma tsrPde2LHS_eq (fT gT q) : tsrPde2LHS fT gT q = -2 * fT q * dv fT q -
    2 * gT q * du gT q - invBracket0 fT gT q + fT q * dz gT q + gT q * dz fT q := rfl
private lemma tsrPde2_iff (fT gT q) : tsrPde2 fT gT q ↔ tsrPde2LHS fT gT q = 1 := Iff.rfl
private lemma tsrPde3LHS_eq (f g fT gT q) :
    tsrPde3LHS f g fT gT q = f q * fT q - g q * gT q := rfl
private lemma tsrPde3_iff (f g fT gT φ₁ q) :
    tsrPde3 f g fT gT φ₁ q ↔ tsrPde3LHS f g fT gT q = φ₁ := Iff.rfl
private lemma tsrPde4LHS_eq (f g fT gT q) : tsrPde4LHS f g fT gT q = 2 * fT q * dv f q -
    2 * g q * dv gT q + invBracket0 f gT q + f q * dz gT q - gT q * dz f q := rfl
private lemma tsrPde4_iff (f g fT gT φ₂ q) :
    tsrPde4 f g fT gT φ₂ q ↔ tsrPde4LHS f g fT gT q = (f q + gT q) ^ 2 * φ₂ := Iff.rfl
private lemma tsrPde5LHS_eq (f g fT gT q) : tsrPde5LHS f g fT gT q = 2 * f q * du fT q -
    2 * gT q * du g q - invBracket0 fT g q + fT q * dz g q - g q * dz fT q := rfl
private lemma tsrPde5_iff (f g fT gT φ₂ q) :
    tsrPde5 f g fT gT φ₂ q ↔ tsrPde5LHS f g fT gT q = (fT q + g q) ^ 2 * φ₂ := Iff.rfl
private lemma tsrPde5PaperLHS_eq (f g fT gT q) : tsrPde5PaperLHS f g fT gT q = -2 * f q * du fT q
    - 2 * gT q * du g q - invBracket0 fT g q + fT q * dz g q - g q * dz fT q := rfl
private lemma tsrPde5Paper_iff (f g fT gT φ₂ q) :
    tsrPde5Paper f g fT gT φ₂ q ↔ tsrPde5PaperLHS f g fT gT q = (fT q + g q) ^ 2 * φ₂ := Iff.rfl
private lemma tsrPde6LHS_eq (f g fT gT q) : tsrPde6LHS f g fT gT q = -2 * gT q * du f q -
    2 * g q * dv fT q + invBracket0 f fT q + f q * dz fT q + fT q * dz f q := rfl
private lemma tsrPde6_iff (f g fT gT φ₂ q) : tsrPde6 f g fT gT φ₂ q ↔
    tsrPde6LHS f g fT gT q = (f q + gT q) * (fT q + g q) * φ₂ - 1 := Iff.rfl
private lemma tsrPde7LHS_eq (f g fT gT q) : tsrPde7LHS f g fT gT q = 2 * f q * du gT q +
    2 * fT q * dv g q + invBracket0 g gT q - g q * dz gT q - gT q * dz g q := rfl
private lemma tsrPde7_iff (f g fT gT φ₂ q) : tsrPde7 f g fT gT φ₂ q ↔
    tsrPde7LHS f g fT gT q = (f q + gT q) * (fT q + g q) * φ₂ + 1 := Iff.rfl

/-! ### Jacobi Identity Characterization for the Generalized TSR Poisson Algebra -/

section JacobiCharacterization
variable {P : Type*} [CommRing P] [Algebra ℝ P]
/-- Cyclic Jacobi sum `B a (B b c) + B b (B c a) + B c (B a b)` of an `ℝ`-bilinear map `B`. -/
def jacobiSum (B : P →ₗ[ℝ] P →ₗ[ℝ] P) (a b c : P) : P := B a (B b c) + B b (B c a) + B c (B a b)
/-- Definitional unfolding of `jacobiSum`. -/
theorem jacobiSum_def (B : P →ₗ[ℝ] P →ₗ[ℝ] P) (a b c : P) :
    jacobiSum B a b c = B a (B b c) + B b (B c a) + B c (B a b) := by rfl
/-- Linear combination `q_ρ = α x̂_ρ + β p̂_ρ` of generalized TSR generators. -/
def tsrGenCombo (α β : ℝ) (xHat pHat : Fin 4 → P) (ρ : Fin 4) : P := α • xHat ρ + β • pHat ρ
/-- Definitional unfolding of `tsrGenCombo`. -/
theorem tsrGenCombo_def (α β : ℝ) (xHat pHat : Fin 4 → P) (ρ : Fin 4) :
    tsrGenCombo α β xHat pHat ρ = α • xHat ρ + β • pHat ρ := by rfl
/-- Minkowski squared norm `u = ∑ ρ, η_{ρρ} (α x̂_ρ + β p̂_ρ)²` of `tsrGenCombo`. -/
def tsrGenInv (α β : ℝ) (xHat pHat : Fin 4 → P) : P :=
  ∑ ρ : Fin 4, minkowskiSign ρ • (tsrGenCombo α β xHat pHat ρ * tsrGenCombo α β xHat pHat ρ)
/-- Definitional unfolding of `tsrGenInv`. -/
theorem tsrGenInv_def (α β : ℝ) (xHat pHat : Fin 4 → P) : tsrGenInv α β xHat pHat = ∑ ρ,
    minkowskiSign ρ • (tsrGenCombo α β xHat pHat ρ * tsrGenCombo α β xHat pHat ρ) := by rfl
/-- Set of all 14 generators `{x̂_μ, p̂_μ, M_{μν}}` of a generalized TSR Poisson algebra. -/
def tsrGeneratorSet {Q : Type*} (xHat pHat : Fin 4 → Q) (M : Fin 4 → Fin 4 → Q) : Set Q :=
  Set.range xHat ∪ Set.range pHat ∪ {m | ∃ μ ν, m = M μ ν}
/-- Definitional unfolding of `tsrGeneratorSet`. -/
theorem tsrGeneratorSet_def {Q : Type*} (xHat pHat : Fin 4 → Q) (M : Fin 4 → Fin 4 → Q) :
    tsrGeneratorSet xHat pHat M =
      Set.range xHat ∪ Set.range pHat ∪ {m | ∃ μ ν, m = M μ ν} := by rfl
/-- Membership characterization for `tsrGeneratorSet`. -/
@[simp, grind =]
theorem mem_tsrGeneratorSet_iff {Q : Type*} (xHat pHat : Fin 4 → Q) (M : Fin 4 → Fin 4 → Q)
    (g : Q) : g ∈ tsrGeneratorSet xHat pHat M ↔
      (∃ μ, xHat μ = g) ∨ (∃ μ, pHat μ = g) ∨ ∃ μ ν, g = M μ ν := by
  rw [tsrGeneratorSet_def, Set.mem_union, Set.mem_union, Set.mem_range, Set.mem_range, or_assoc]
  rfl

private lemma alt_skew {B : P →ₗ[ℝ] P →ₗ[ℝ] P} (hAlt : ∀ a : P, B a a = 0) (a b : P) :
    B a b = -B b a := by
  have h := hAlt (a + b); simp only [map_add, LinearMap.add_apply, hAlt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h
/-- Cyclic permutation invariance of `jacobiSum`. -/
theorem jacobiSum_cyclic (B : P →ₗ[ℝ] P →ₗ[ℝ] P) (a b c : P) :
    jacobiSum B b c a = jacobiSum B a b c := by rw [jacobiSum_def, jacobiSum_def]; abel
/-- Antisymmetry of `jacobiSum` under swapping the first two arguments for an alternating map. -/
theorem jacobiSum_swap_left {B : P →ₗ[ℝ] P →ₗ[ℝ] P} (hAlt : ∀ x : P, B x x = 0) (a b c : P) :
    jacobiSum B b a c = -jacobiSum B a b c := by
  rw [jacobiSum_def, jacobiSum_def, alt_skew hAlt a c, alt_skew hAlt c b, alt_skew hAlt b a]
  simp only [map_neg]; abel

private lemma sum_minkowskiSign_mul_metric (μ : Fin 4) (v : Fin 4 → P) :
    (∑ ρ : Fin 4, (minkowskiSign ρ * minkowskiMetric μ ρ) • v ρ) = v μ := by
  fin_cases μ <;> simp [minkowskiMetric_def]
private lemma bracket_sum_sq {B : P →ₗ[ℝ] P →ₗ[ℝ] P}
    (hLeib : ∀ a b c : P, B a (b * c) = B a b * c + b * B a c) (q : Fin 4 → P) (a : P) :
    B a (∑ ρ : Fin 4, minkowskiSign ρ • (q ρ * q ρ)) =
      ∑ ρ : Fin 4, (2 * minkowskiSign ρ) • (B a (q ρ) * q ρ) := by
  rw [map_sum]; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [map_smul, hLeib, mul_comm (q ρ) (B a (q ρ)), ← two_smul ℝ (B a (q ρ) * q ρ), smul_smul,
    mul_comm (minkowskiSign ρ) 2]

section TSRAlgebraJacobi
variable {B : P →ₗ[ℝ] P →ₗ[ℝ] P} {α β : ℝ} {xHat pHat : Fin 4 → P} {M : Fin 4 → Fin 4 → P}
  {φ₁ φ₂ φ₁' φ₂' : P}
/-- Bracket `B (x̂_λ) (α x̂_ρ + β p̂_ρ)` in a generalized TSR Poisson algebra. -/
theorem tsrPoisson_xHat_combo (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂) (μ ρ : Fin 4) :
    B (xHat μ) (tsrGenCombo α β xHat pHat ρ) = β • (minkowskiMetric μ ρ • φ₁ +
      tsrGenCombo α β xHat pHat μ * tsrGenCombo α β xHat pHat ρ * φ₂) := by
  rcases (isTSRPoissonAlgebra_def B α β xHat pHat M φ₁ φ₂).mp hTSR with ⟨_, _, _, hxx, _, hxp⟩
  rw [tsrGenCombo_def, map_add, map_smul, map_smul, hxx, hxp]; simp only [tsrGenCombo_def]; module
/-- Bracket `B (p̂_λ) (α x̂_ρ + β p̂_ρ)` in a generalized TSR Poisson algebra. -/
theorem tsrPoisson_pHat_combo (hAlt : ∀ a : P, B a a = 0)
    (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂) (hM : ∀ μ ν, M ν μ = -M μ ν)
    (μ ρ : Fin 4) : B (pHat μ) (tsrGenCombo α β xHat pHat ρ) = -α • (minkowskiMetric μ ρ • φ₁ +
      tsrGenCombo α β xHat pHat μ * tsrGenCombo α β xHat pHat ρ * φ₂) := by
  rcases (isTSRPoissonAlgebra_def B α β xHat pHat M φ₁ φ₂).mp hTSR with ⟨_, _, _, _, hpp, hxp⟩
  rw [tsrGenCombo_def, map_add, map_smul, map_smul, alt_skew hAlt (pHat μ) (xHat ρ), hxp, hpp,
    minkowskiMetric_symm ρ μ, hM ρ μ, mul_comm (α • xHat ρ + β • pHat ρ)]
  simp only [tsrGenCombo_def]; module
/-- Commutativity `B (α x̂_μ + β p̂_μ) (α x̂_ρ + β p̂_ρ) = 0` under `B`. -/
theorem tsrPoisson_combo_combo (hAlt : ∀ a : P, B a a = 0)
    (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂) (hM : ∀ μ ν, M ν μ = -M μ ν)
    (μ ρ : Fin 4) : B (tsrGenCombo α β xHat pHat μ) (tsrGenCombo α β xHat pHat ρ) = 0 := by
  rw [tsrGenCombo_def α β xHat pHat μ, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, tsrPoisson_xHat_combo hTSR,
    tsrPoisson_pHat_combo hAlt hTSR hM]; module
/-- Lorentz vector action `B (M_{μν}) (α x̂_ρ + β p̂_ρ)` on `tsrGenCombo`. -/
theorem tsrPoisson_lorentz_combo (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂)
    (μ ν ρ : Fin 4) : B (M μ ν) (tsrGenCombo α β xHat pHat ρ) =
      minkowskiMetric μ ρ • tsrGenCombo α β xHat pHat ν -
        minkowskiMetric ν ρ • tsrGenCombo α β xHat pHat μ := by
  rcases (isTSRPoissonAlgebra_def B α β xHat pHat M φ₁ φ₂).mp hTSR with ⟨_, hMx, hMp, _, _, _⟩
  rw [tsrGenCombo_def, map_add, map_smul, map_smul, hMx, hMp, tsrGenCombo_def, tsrGenCombo_def]
  module

private lemma tsrPoisson_gen_inv_of_combo {c : ℝ} {a : P} {μ : Fin 4}
    (hLeib : ∀ x y z : P, B x (y * z) = B x y * z + y * B x z)
    (hCombo : ∀ ρ, B a (tsrGenCombo α β xHat pHat ρ) = c • (minkowskiMetric μ ρ • φ₁ +
      tsrGenCombo α β xHat pHat μ * tsrGenCombo α β xHat pHat ρ * φ₂)) :
    B a (tsrGenInv α β xHat pHat) =
      (2 * c) • ((φ₁ + tsrGenInv α β xHat pHat * φ₂) * tsrGenCombo α β xHat pHat μ) := by
  rw [tsrGenInv_def, bracket_sum_sq hLeib]
  have h1 := sum_minkowskiSign_mul_metric μ (fun ρ ↦ φ₁ * tsrGenCombo α β xHat pHat ρ)
  have hterm : ∀ ρ : Fin 4, (2 * minkowskiSign ρ) •
      (B a (tsrGenCombo α β xHat pHat ρ) * tsrGenCombo α β xHat pHat ρ) =
      (2 * c) • ((minkowskiSign ρ * minkowskiMetric μ ρ) • (φ₁ * tsrGenCombo α β xHat pHat ρ) +
        (φ₂ * tsrGenCombo α β xHat pHat μ) * (minkowskiSign ρ •
          (tsrGenCombo α β xHat pHat ρ * tsrGenCombo α β xHat pHat ρ))) := fun ρ ↦ by
    rw [hCombo]; simp only [Algebra.smul_def, map_mul, map_ofNat]; ring
  rw [Finset.sum_congr rfl fun ρ _ ↦ hterm ρ, ← Finset.smul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, h1, ← tsrGenInv_def]; congr 1; ring
/-- Bracket `B (x̂_μ) u` with the invariant `u = tsrGenInv α β xHat pHat`. -/
theorem tsrPoisson_xHat_inv (hLeib : ∀ a b c : P, B a (b * c) = B a b * c + b * B a c)
    (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂) (μ : Fin 4) :
    B (xHat μ) (tsrGenInv α β xHat pHat) =
      (2 * β) • ((φ₁ + tsrGenInv α β xHat pHat * φ₂) * tsrGenCombo α β xHat pHat μ) :=
  tsrPoisson_gen_inv_of_combo hLeib (tsrPoisson_xHat_combo hTSR μ)
/-- Bracket `B (p̂_μ) u` with the invariant `u = tsrGenInv α β xHat pHat`. -/
theorem tsrPoisson_pHat_inv (hAlt : ∀ a : P, B a a = 0)
    (hLeib : ∀ a b c : P, B a (b * c) = B a b * c + b * B a c)
    (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂) (hM : ∀ μ ν, M ν μ = -M μ ν)
    (μ : Fin 4) : B (pHat μ) (tsrGenInv α β xHat pHat) =
      -(2 * α) • ((φ₁ + tsrGenInv α β xHat pHat * φ₂) * tsrGenCombo α β xHat pHat μ) := by
  simpa [mul_neg, neg_smul] using tsrPoisson_gen_inv_of_combo (c := -α) hLeib fun ρ ↦ by
    simpa [neg_smul] using tsrPoisson_pHat_combo hAlt hTSR hM μ ρ
/-- Lorentz invariance `B (M_{μν}) u = 0` of `tsrGenInv`. -/
theorem tsrPoisson_lorentz_inv (hLeib : ∀ a b c : P, B a (b * c) = B a b * c + b * B a c)
    (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂) (μ ν : Fin 4) :
    B (M μ ν) (tsrGenInv α β xHat pHat) = 0 := by
  rw [tsrGenInv_def, bracket_sum_sq hLeib]
  have hterm : ∀ ρ : Fin 4, (2 * minkowskiSign ρ) •
      (B (M μ ν) (tsrGenCombo α β xHat pHat ρ) * tsrGenCombo α β xHat pHat ρ) =
      (2 : ℝ) • ((minkowskiSign ρ * minkowskiMetric μ ρ) •
          (tsrGenCombo α β xHat pHat ν * tsrGenCombo α β xHat pHat ρ) -
        (minkowskiSign ρ * minkowskiMetric ν ρ) •
          (tsrGenCombo α β xHat pHat μ * tsrGenCombo α β xHat pHat ρ)) := fun ρ ↦ by
    rw [tsrPoisson_lorentz_combo hTSR]; simp only [Algebra.smul_def, map_mul, map_ofNat]; ring
  rw [Finset.sum_congr rfl fun ρ _ ↦ hterm ρ, ← Finset.smul_sum, Finset.sum_sub_distrib,
    sum_minkowskiSign_mul_metric μ, sum_minkowskiSign_mul_metric ν,
    mul_comm (tsrGenCombo α β xHat pHat ν), sub_self, smul_zero]
/-- Vanishing Jacobi sum on any three Lorentz generators `M_{μν}, M_{ρσ}, M_{κτ}`. -/
theorem jacobiSum_lorentz_lorentz_lorentz (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂)
    (hM : ∀ a b, M b a = -M a b) (μ ν ρ σ κ τ : Fin 4) :
    jacobiSum B (M μ ν) (M ρ σ) (M κ τ) = 0 := by
  rcases (isTSRPoissonAlgebra_def B α β xHat pHat M φ₁ φ₂).mp hTSR with ⟨hMM, _, _, _, _, _⟩
  rw [jacobiSum_def, hMM ρ σ κ τ, hMM κ τ μ ν, hMM μ ν ρ σ]
  simp only [map_add, map_sub, map_smul, hMM, minkowskiMetric_symm]
  rw [hM κ ρ, hM τ ρ, hM τ σ, hM κ σ, hM τ ν, hM τ μ, hM κ ν, hM κ μ,
    hM σ ν, hM σ μ, hM ρ ν, hM ρ μ]; simp only [Algebra.smul_def]; ring
private lemma jacobiSum_lorentz_lorentz_vec {v : Fin 4 → P} (hAlt : ∀ a : P, B a a = 0)
    (hMM : ∀ a b c d, B (M a b) (M c d) = minkowskiMetric a c • M b d -
      minkowskiMetric a d • M b c - minkowskiMetric b c • M a d + minkowskiMetric b d • M a c)
    (hMv : ∀ a b c, B (M a b) (v c) = minkowskiMetric a c • v b - minkowskiMetric b c • v a)
    (μ ν ρ σ κ : Fin 4) : jacobiSum B (M μ ν) (M ρ σ) (v κ) = 0 := by
  rw [jacobiSum_def, hMv ρ σ κ, alt_skew hAlt (v κ) (M μ ν), hMv μ ν κ,
    alt_skew hAlt (v κ) (B (M μ ν) (M ρ σ)), hMM μ ν ρ σ]
  simp only [map_neg, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, hMv, minkowskiMetric_symm]
  simp only [Algebra.smul_def]; ring

/-- Vanishing Jacobi sum on `(M_{μν}, M_{ρσ}, x̂_κ)`. -/
theorem jacobiSum_lorentz_lorentz_xHat (hAlt : ∀ a : P, B a a = 0)
    (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂) (μ ν ρ σ κ : Fin 4) :
    jacobiSum B (M μ ν) (M ρ σ) (xHat κ) = 0 :=
  have ⟨hMM, hMx, _⟩ := (isTSRPoissonAlgebra_def B α β xHat pHat M φ₁ φ₂).mp hTSR
  jacobiSum_lorentz_lorentz_vec hAlt hMM hMx μ ν ρ σ κ
/-- Vanishing Jacobi sum on `(M_{μν}, M_{ρσ}, p̂_κ)`. -/
theorem jacobiSum_lorentz_lorentz_pHat (hAlt : ∀ a : P, B a a = 0)
    (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂) (μ ν ρ σ κ : Fin 4) :
    jacobiSum B (M μ ν) (M ρ σ) (pHat κ) = 0 :=
  have ⟨hMM, _, hMp, _⟩ := (isTSRPoissonAlgebra_def B α β xHat pHat M φ₁ φ₂).mp hTSR
  jacobiSum_lorentz_lorentz_vec hAlt hMM hMp μ ν ρ σ κ

private lemma jacobiSum_lorentz_vec_vec {c : ℝ} {v : Fin 4 → P}
    (hAlt : ∀ a : P, B a a = 0) (hM : ∀ a b, M b a = -M a b)
    (hMM : ∀ a b c d, B (M a b) (M c d) = minkowskiMetric a c • M b d -
      minkowskiMetric a d • M b c - minkowskiMetric b c • M a d + minkowskiMetric b d • M a c)
    (hMv : ∀ a b d, B (M a b) (v d) = minkowskiMetric a d • v b - minkowskiMetric b d • v a)
    (hvv : ∀ a b, B (v a) (v b) = c • M a b) (μ ν ρ σ : Fin 4) :
    jacobiSum B (M μ ν) (v ρ) (v σ) = 0 := by
  rw [jacobiSum_def, hvv ρ σ, alt_skew hAlt (v σ) (M μ ν), hMv μ ν σ, hMv μ ν ρ]
  simp only [map_neg, map_sub, map_smul, hMM, hvv]; rw [hM σ μ, hM σ ν, hM ρ μ, hM ρ ν]; module
/-- Vanishing Jacobi sum on `(M_{μν}, x̂_ρ, x̂_σ)`. -/
theorem jacobiSum_lorentz_xHat_xHat (hAlt : ∀ a : P, B a a = 0)
    (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂) (hM : ∀ a b, M b a = -M a b)
    (μ ν ρ σ : Fin 4) : jacobiSum B (M μ ν) (xHat ρ) (xHat σ) = 0 :=
  have ⟨hMM, hMx, _, hxx, _⟩ := (isTSRPoissonAlgebra_def B α β xHat pHat M φ₁ φ₂).mp hTSR
  jacobiSum_lorentz_vec_vec hAlt hM hMM hMx hxx μ ν ρ σ
/-- Vanishing Jacobi sum on `(M_{μν}, p̂_ρ, p̂_σ)`. -/
theorem jacobiSum_lorentz_pHat_pHat (hAlt : ∀ a : P, B a a = 0)
    (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂) (hM : ∀ a b, M b a = -M a b)
    (μ ν ρ σ : Fin 4) : jacobiSum B (M μ ν) (pHat ρ) (pHat σ) = 0 :=
  have ⟨hMM, _, hMp, _, hpp, _⟩ := (isTSRPoissonAlgebra_def B α β xHat pHat M φ₁ φ₂).mp hTSR
  jacobiSum_lorentz_vec_vec hAlt hM hMM hMp hpp μ ν ρ σ
/-- Vanishing Jacobi sum on `(M_{μν}, x̂_ρ, p̂_σ)`. -/
theorem jacobiSum_lorentz_xHat_pHat (hAlt : ∀ a : P, B a a = 0)
    (hLeib : ∀ a b c : P, B a (b * c) = B a b * c + b * B a c)
    (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂) (hM : ∀ a b, M b a = -M a b)
    (hφ₁ : ∀ a : P, B a φ₁ = φ₁' * B a (tsrGenInv α β xHat pHat))
    (hφ₂ : ∀ a : P, B a φ₂ = φ₂' * B a (tsrGenInv α β xHat pHat)) (μ ν ρ σ : Fin 4) :
    jacobiSum B (M μ ν) (xHat ρ) (pHat σ) = 0 := by
  have hTSR' := hTSR
  rcases (isTSRPoissonAlgebra_def B α β xHat pHat M φ₁ φ₂).mp hTSR with ⟨hMM, hMx, hMp, _, _, hxp⟩
  have hMu := tsrPoisson_lorentz_inv hLeib hTSR' μ ν
  have hxp_q : ∀ a b, B (xHat a) (pHat b) = minkowskiMetric a b • φ₁ +
      (tsrGenCombo α β xHat pHat a * tsrGenCombo α β xHat pHat b) * φ₂ - (α * β) • M a b :=
    fun a b ↦ by simpa [tsrGenCombo_def] using hxp a b
  rw [jacobiSum_def, hxp_q ρ σ, alt_skew hAlt (pHat σ) (M μ ν), hMp μ ν σ, hMx μ ν ρ]
  simp only [map_neg, map_add, map_sub, map_smul, hLeib, hφ₁, hφ₂, hMu, mul_zero,
    tsrPoisson_lorentz_combo hTSR', hMM, hxp_q, alt_skew hAlt (pHat σ) (xHat ν),
    alt_skew hAlt (pHat σ) (xHat μ), hM ρ μ, hM ρ ν, minkowskiMetric_symm]
  simp only [Algebra.smul_def, map_mul]; ring
private lemma jacobiSum_vec_vec_vec {c : ℝ} {v : Fin 4 → P} (hAlt : ∀ a : P, B a a = 0)
    (hMv : ∀ a b d, B (M a b) (v d) = minkowskiMetric a d • v b - minkowskiMetric b d • v a)
    (hvv : ∀ a b, B (v a) (v b) = c • M a b) (κ μ ν : Fin 4) :
    jacobiSum B (v κ) (v μ) (v ν) = 0 := by
  rw [jacobiSum_def, hvv μ ν, hvv ν κ, hvv κ μ]
  simp only [map_smul, alt_skew hAlt (v _) (M _ _), hMv, minkowskiMetric_symm]; module
/-- Vanishing Jacobi sum on `(x̂_κ, x̂_μ, x̂_ν)`. -/
theorem jacobiSum_xHat_xHat_xHat (hAlt : ∀ a : P, B a a = 0)
    (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂) (κ μ ν : Fin 4) :
    jacobiSum B (xHat κ) (xHat μ) (xHat ν) = 0 :=
  have ⟨_, hMx, _, hxx, _⟩ := (isTSRPoissonAlgebra_def B α β xHat pHat M φ₁ φ₂).mp hTSR
  jacobiSum_vec_vec_vec hAlt hMx hxx κ μ ν
/-- Vanishing Jacobi sum on `(p̂_κ, p̂_μ, p̂_ν)`. -/
theorem jacobiSum_pHat_pHat_pHat (hAlt : ∀ a : P, B a a = 0)
    (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂) (κ μ ν : Fin 4) :
    jacobiSum B (pHat κ) (pHat μ) (pHat ν) = 0 :=
  have ⟨_, _, hMp, _, hpp, _⟩ := (isTSRPoissonAlgebra_def B α β xHat pHat M φ₁ φ₂).mp hTSR
  jacobiSum_vec_vec_vec hAlt hMp hpp κ μ ν
/-- Mixed Jacobi sum `jacobiSum B (x̂_κ) (x̂_μ) (p̂_ν)` in a generalized TSR Poisson algebra. -/
theorem jacobiSum_xHat_xHat_pHat (hAlt : ∀ a : P, B a a = 0)
    (hLeib : ∀ a b c : P, B a (b * c) = B a b * c + b * B a c)
    (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂)
    (hφ₁ : ∀ a : P, B a φ₁ = φ₁' * B a (tsrGenInv α β xHat pHat))
    (hφ₂ : ∀ a : P, B a φ₂ = φ₂' * B a (tsrGenInv α β xHat pHat)) (κ μ ν : Fin 4) :
    jacobiSum B (xHat κ) (xHat μ) (pHat ν) =
      β • (((1 + 2 * φ₁ * φ₁') - (φ₁ - 2 * tsrGenInv α β xHat pHat * φ₁') * φ₂) *
        (minkowskiMetric μ ν • tsrGenCombo α β xHat pHat κ -
          minkowskiMetric κ ν • tsrGenCombo α β xHat pHat μ)) := by
  have hTSR' := hTSR
  rcases (isTSRPoissonAlgebra_def B α β xHat pHat M φ₁ φ₂).mp hTSR with ⟨_, hMx, hMp, hxx, _, hxp⟩
  have hxp_q : ∀ a b, B (xHat a) (pHat b) = minkowskiMetric a b • φ₁ +
      (tsrGenCombo α β xHat pHat a * tsrGenCombo α β xHat pHat b) * φ₂ - (α * β) • M a b :=
    fun a b ↦ by simpa [tsrGenCombo_def] using hxp a b
  rw [jacobiSum_def, alt_skew hAlt (pHat ν) (xHat κ), map_neg, hxp_q μ ν, hxp_q κ ν, hxx κ μ]
  simp only [map_add, map_sub, map_smul, hLeib, hφ₁, hφ₂, tsrPoisson_xHat_inv hLeib hTSR',
    tsrPoisson_xHat_combo hTSR', alt_skew hAlt (xHat κ) (M μ ν),
    alt_skew hAlt (xHat μ) (M κ ν), alt_skew hAlt (pHat ν) (M κ μ), hMx, hMp,
    minkowskiMetric_symm]
  simp only [tsrGenCombo_def, Algebra.smul_def, map_mul, map_pow, map_ofNat]; ring
/-- Mixed Jacobi sum `jacobiSum B (p̂_κ) (p̂_μ) (x̂_ν)` in a generalized TSR Poisson algebra. -/
theorem jacobiSum_pHat_pHat_xHat (hAlt : ∀ a : P, B a a = 0)
    (hLeib : ∀ a b c : P, B a (b * c) = B a b * c + b * B a c)
    (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂) (hM : ∀ a b, M b a = -M a b)
    (hφ₁ : ∀ a : P, B a φ₁ = φ₁' * B a (tsrGenInv α β xHat pHat))
    (hφ₂ : ∀ a : P, B a φ₂ = φ₂' * B a (tsrGenInv α β xHat pHat)) (κ μ ν : Fin 4) :
    jacobiSum B (pHat κ) (pHat μ) (xHat ν) =
      α • (((1 + 2 * φ₁ * φ₁') - (φ₁ - 2 * tsrGenInv α β xHat pHat * φ₁') * φ₂) *
        (minkowskiMetric μ ν • tsrGenCombo α β xHat pHat κ -
          minkowskiMetric κ ν • tsrGenCombo α β xHat pHat μ)) := by
  have hTSR' := hTSR
  rcases (isTSRPoissonAlgebra_def B α β xHat pHat M φ₁ φ₂).mp hTSR with ⟨_, hMx, hMp, _, hpp, hxp⟩
  have hpx_q : ∀ a b, B (pHat a) (xHat b) = -(minkowskiMetric a b • φ₁ +
      (tsrGenCombo α β xHat pHat a * tsrGenCombo α β xHat pHat b) * φ₂ + (α * β) • M a b) :=
    fun a b ↦ by
      rw [alt_skew hAlt (pHat a) (xHat b), hxp b a, minkowskiMetric_symm b a, hM b a,
        ← tsrGenCombo_def α β xHat pHat b, ← tsrGenCombo_def α β xHat pHat a,
        mul_comm (tsrGenCombo α β xHat pHat b) (tsrGenCombo α β xHat pHat a)]; module
  rw [jacobiSum_def, alt_skew hAlt (xHat ν) (pHat κ), map_neg, hpx_q μ ν, hpx_q κ ν, hpp κ μ]
  simp only [map_neg, map_add, map_smul, hLeib, hφ₁, hφ₂, tsrPoisson_pHat_inv hAlt hLeib hTSR' hM,
    tsrPoisson_pHat_combo hAlt hTSR' hM, alt_skew hAlt (pHat κ) (M μ ν),
    alt_skew hAlt (pHat μ) (M κ ν), alt_skew hAlt (xHat ν) (M κ μ), hMx, hMp,
    minkowskiMetric_symm]
  simp only [tsrGenCombo_def, Algebra.smul_def, map_neg, map_mul, map_pow, map_ofNat]; ring

private lemma jacobiSum_eq_zero_of_perm (hAlt : ∀ a : P, B a a = 0) {a b c : P}
    (h : jacobiSum B a b c = 0) : jacobiSum B b c a = 0 ∧ jacobiSum B c a b = 0 ∧
      jacobiSum B b a c = 0 ∧ jacobiSum B a c b = 0 ∧ jacobiSum B c b a = 0 := by
  have h1 := (jacobiSum_cyclic B a b c).trans h; have h2 := (jacobiSum_cyclic B b c a).trans h1
  have h3 : jacobiSum B b a c = 0 := by rw [jacobiSum_swap_left hAlt, h, neg_zero]
  have h4 := (jacobiSum_cyclic B b a c).trans h3
  exact ⟨h1, h2, h3, h4, (jacobiSum_cyclic B a c b).trans h4⟩
/-- Necessary and sufficient condition for all TSR generator Jacobi sums to vanish. -/
theorem tsrPoisson_jacobi_iff (hAlt : ∀ a : P, B a a = 0)
    (hLeib : ∀ a b c : P, B a (b * c) = B a b * c + b * B a c)
    (hTSR : IsTSRPoissonAlgebra B α β xHat pHat M φ₁ φ₂) (hM : ∀ a b, M b a = -M a b)
    (hφ₁ : ∀ a : P, B a φ₁ = φ₁' * B a (tsrGenInv α β xHat pHat))
    (hφ₂ : ∀ a : P, B a φ₂ = φ₂' * B a (tsrGenInv α β xHat pHat))
    (hαβ : α ≠ 0 ∨ β ≠ 0) (hReg : ∀ r : P, r * tsrGenCombo α β xHat pHat 0 = 0 → r = 0) :
    (∀ a ∈ tsrGeneratorSet xHat pHat M, ∀ b ∈ tsrGeneratorSet xHat pHat M,
      ∀ c ∈ tsrGeneratorSet xHat pHat M, jacobiSum B a b c = 0) ↔
      1 + 2 * φ₁ * φ₁' = (φ₁ - 2 * tsrGenInv α β xHat pHat * φ₁') * φ₂ := by
  constructor
  · intro hAll
    have hx1 := (mem_tsrGeneratorSet_iff xHat pHat M (xHat 1)).mpr (Or.inl ⟨1, rfl⟩)
    have hp1 := (mem_tsrGeneratorSet_iff xHat pHat M (pHat 1)).mpr (Or.inr (Or.inl ⟨1, rfl⟩))
    have hq : minkowskiMetric 1 1 • tsrGenCombo α β xHat pHat 0 -
        minkowskiMetric 0 1 • tsrGenCombo α β xHat pHat 1 = tsrGenCombo α β xHat pHat 0 := by
      rw [minkowskiMetric_self, minkowskiSign_one, one_smul,
        minkowskiMetric_of_ne (by decide), zero_smul, sub_zero]
    refine sub_eq_zero.mp (hReg _ ?_)
    rcases hαβ with hα | hβ
    · have hp0 := (mem_tsrGeneratorSet_iff xHat pHat M (pHat 0)).mpr (Or.inr (Or.inl ⟨0, rfl⟩))
      have hJ := hAll (pHat 0) hp0 (pHat 1) hp1 (xHat 1) hx1
      rw [jacobiSum_pHat_pHat_xHat hAlt hLeib hTSR hM hφ₁ hφ₂, hq] at hJ
      simpa [smul_smul, inv_mul_cancel₀ hα] using congrArg (α⁻¹ • ·) hJ
    · have hx0 := (mem_tsrGeneratorSet_iff xHat pHat M (xHat 0)).mpr (Or.inl ⟨0, rfl⟩)
      have hJ := hAll (xHat 0) hx0 (xHat 1) hx1 (pHat 1) hp1
      rw [jacobiSum_xHat_xHat_pHat hAlt hLeib hTSR hφ₁ hφ₂, hq] at hJ
      simpa [smul_smul, inv_mul_cancel₀ hβ] using congrArg (β⁻¹ • ·) hJ
  · intro hRel a ha b hb c hc
    have hSub := sub_eq_zero.mpr hRel
    have hxxp : ∀ κ μ ν, jacobiSum B (xHat κ) (xHat μ) (pHat ν) = 0 := fun κ μ ν ↦ by
      rw [jacobiSum_xHat_xHat_pHat hAlt hLeib hTSR hφ₁ hφ₂, hSub, zero_mul, smul_zero]
    have hppx : ∀ κ μ ν, jacobiSum B (pHat κ) (pHat μ) (xHat ν) = 0 := fun κ μ ν ↦ by
      rw [jacobiSum_pHat_pHat_xHat hAlt hLeib hTSR hM hφ₁ hφ₂, hSub, zero_mul, smul_zero]
    have hMxp := jacobiSum_lorentz_xHat_pHat hAlt hLeib hTSR hM hφ₁ hφ₂
    have hMxx := jacobiSum_lorentz_xHat_xHat hAlt hTSR hM
    have hMpp := jacobiSum_lorentz_pHat_pHat hAlt hTSR hM
    have hMMx := jacobiSum_lorentz_lorentz_xHat hAlt hTSR
    have hMMp := jacobiSum_lorentz_lorentz_pHat hAlt hTSR
    have hP := fun {u v w} h ↦ jacobiSum_eq_zero_of_perm (a := u) (b := v) (c := w) hAlt h
    rw [mem_tsrGeneratorSet_iff] at ha hb hc
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨μa, νa, rfl⟩ <;>
      rcases hb with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨μb, νb, rfl⟩ <;>
      rcases hc with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨μc, νc, rfl⟩
    exacts [jacobiSum_xHat_xHat_xHat hAlt hTSR i j k, hxxp i j k, (hP (hMxx μc νc i j)).1,
      (hP (hxxp i k j)).2.2.2.1, (hP (hppx j k i)).2.1, (hP (hMxp μc νc i j)).1,
      (hP (hMxx μb νb i k)).2.2.1, (hP (hMxp μb νb i k)).2.2.1, (hP (hMMx μb νb μc νc i)).2.1,
      (hP (hxxp j k i)).2.1, (hP (hppx i k j)).2.2.2.1, (hP (hMxp μc νc j i)).2.2.2.2,
      hppx i j k, jacobiSum_pHat_pHat_pHat hAlt hTSR i j k, (hP (hMpp μc νc i j)).1,
      (hP (hMxp μb νb k i)).2.1, (hP (hMpp μb νb i k)).2.2.1, (hP (hMMp μb νb μc νc i)).2.1,
      hMxx μa νa j k, hMxp μa νa j k, (hP (hMMx μa νa μc νc j)).2.2.2.1,
      (hP (hMxp μa νa k j)).2.2.2.1, hMpp μa νa j k, (hP (hMMp μa νa μc νc j)).2.2.2.1,
      hMMx μa νa μb νb k, hMMp μa νa μb νb k,
      jacobiSum_lorentz_lorentz_lorentz hTSR hM μa νa μb νb μc νc]
end TSRAlgebraJacobi

/-- Equivalence between polynomial and rational forms of the Snyder-TSR Jacobi relation when
`φ₁ u - 2 * u * deriv φ₁ u ≠ 0`. -/
theorem snyderJacobi_iff_div (φ₁ φ₂ : ℝ → ℝ) (u : ℝ) (hDenom : φ₁ u - 2 * u * deriv φ₁ u ≠ 0) :
    1 + 2 * φ₁ u * deriv φ₁ u = (φ₁ u - 2 * u * deriv φ₁ u) * φ₂ u ↔
      φ₂ u = (1 + 2 * φ₁ u * deriv φ₁ u) / (φ₁ u - 2 * u * deriv φ₁ u) := by
  rw [eq_div_iff hDenom, mul_comm (φ₂ u), eq_comm]
end JacobiCharacterization

/-! ### Pointwise Bracket Expansion of the Phase-Space Ansatz -/

section AnsatzBracketExpansion
/-- Linear combination `α x̂_μ + β p̂_μ` on the canonical phase-space ansatz. -/
theorem ansatz_linearCombo_eq {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (μ : Fin 4) (w : PhaseSpace) :
    α * ansatzX α β f g μ w + β * ansatzP α β fTilde gTilde μ w =
      α * (f (phaseInvMap α β w) + gTilde (phaseInvMap α β w)) * w.1 μ +
        β * (fTilde (phaseInvMap α β w) + g (phaseInvMap α β w)) * w.2 μ := by
  rw [ansatzX_def, ansatzP_def]; field_simp; ring
/-- Squared Minkowski norm of `α x̂ + β p̂` on the canonical phase-space ansatz equals
`tsrAnsatzInv f g fTilde gTilde (phaseInvMap α β w)`. -/
theorem minkowskiNormSq_ansatz_linearCombo {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (w : PhaseSpace) :
    minkowskiNormSq (fun μ ↦ α * ansatzX α β f g μ w + β * ansatzP α β fTilde gTilde μ w) =
      tsrAnsatzInv f g fTilde gTilde (phaseInvMap α β w) := by
  let q := phaseInvMap α β w
  have hvec : (fun μ ↦ α * ansatzX α β f g μ w + β * ansatzP α β fTilde gTilde μ w) =
      (α * (f q + gTilde q)) • w.1 + (β * (fTilde q + g q)) • w.2 := by
    ext μ; simpa [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      ansatz_linearCombo_eq hα hβ f g fTilde gTilde μ w
  rw [hvec, minkowskiNormSq_add, minkowskiNormSq_smul, minkowskiNormSq_smul,
    minkowskiDot_smul_left, minkowskiDot_smul_right, tsrAnsatzInv_def]
  simp only [q, phaseInvMap_def, phaseU_def, phaseV_def, phaseZ_def]; ring

private def coordXCLM (μ : Fin 4) : PhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
    (ContinuousLinearMap.fst ℝ Spacetime Spacetime)
private def coordPCLM (μ : Fin 4) : PhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) μ).comp
    (ContinuousLinearMap.snd ℝ Spacetime Spacetime)
private lemma diffAt_fst_coord (μ : Fin 4) (w : PhaseSpace) :
    DifferentiableAt ℝ (fun y : PhaseSpace ↦ y.1 μ) w := (coordXCLM μ).differentiableAt
private lemma diffAt_snd_coord (μ : Fin 4) (w : PhaseSpace) :
    DifferentiableAt ℝ (fun y : PhaseSpace ↦ y.2 μ) w := (coordPCLM μ).differentiableAt
/-- Smoothness (`C^∞`) of the invariant map `phaseInvMap α β`. -/
theorem contDiff_phaseInvMap (α β : ℝ) : ContDiff ℝ ⊤ (phaseInvMap α β) :=
  (contDiff_phaseU β).prodMk ((contDiff_phaseV α).prodMk (contDiff_phaseZ α β))
private lemma diffAt_comp_phaseInvMap (α β : ℝ) {F : ℝ × ℝ × ℝ → ℝ} {w : PhaseSpace}
    (hF : DifferentiableAt ℝ F (phaseInvMap α β w)) :
    DifferentiableAt ℝ (fun y ↦ F (phaseInvMap α β y)) w :=
  hF.comp w ((contDiff_phaseInvMap α β).contDiffAt.differentiableAt (by simp))
private lemma pointwisePoisson_coord_of_univ {A B : SmoothPhaseFun Set.univ}
    {F G : PhaseSpace → ℝ} {c : ℝ} {w : PhaseSpace} (hA : ∀ y, A y = F y) (hB : ∀ y, B y = G y)
    (h : canonicalPoissonBracket Set.univ isOpen_univ A B w = c) :
    pointwisePoisson F G w = c := by
  rw [canonicalPoissonBracket_apply_of_mem _ isOpen_univ _ _ (Set.mem_univ w)] at h
  rwa [show (A : PhaseSpace → ℝ) = F from funext hA,
    show (B : PhaseSpace → ℝ) = G from funext hB] at h
private lemma pointwisePoisson_coordX_coordX (μ ν : Fin 4) (w : PhaseSpace) :
    pointwisePoisson (fun y : PhaseSpace ↦ y.1 μ) (fun y : PhaseSpace ↦ y.1 ν) w = 0 :=
  pointwisePoisson_coord_of_univ (fun _ ↦ coordX_apply_of_mem μ (Set.mem_univ _))
    (fun _ ↦ coordX_apply_of_mem ν (Set.mem_univ _))
    (by rw [canonicalPoissonBracket_coordX_coordX, SmoothPhaseFun.zero_apply])
private lemma pointwisePoisson_coordP_coordP (μ ν : Fin 4) (w : PhaseSpace) :
    pointwisePoisson (fun y : PhaseSpace ↦ y.2 μ) (fun y : PhaseSpace ↦ y.2 ν) w = 0 :=
  pointwisePoisson_coord_of_univ (fun _ ↦ coordP_apply_of_mem μ (Set.mem_univ _))
    (fun _ ↦ coordP_apply_of_mem ν (Set.mem_univ _))
    (by rw [canonicalPoissonBracket_coordP_coordP, SmoothPhaseFun.zero_apply])
private lemma pointwisePoisson_coordX_coordP (μ ν : Fin 4) (w : PhaseSpace) :
    pointwisePoisson (fun y : PhaseSpace ↦ y.1 μ) (fun y : PhaseSpace ↦ y.2 ν) w =
      minkowskiMetric μ ν :=
  pointwisePoisson_coord_of_univ (fun _ ↦ coordX_apply_of_mem μ (Set.mem_univ _))
    (fun _ ↦ coordP_apply_of_mem ν (Set.mem_univ _)) (by
      rw [canonicalPoissonBracket_coordX_coordP,
        SmoothPhaseFun.algebraMap_apply_of_mem _ (Set.mem_univ w)])
private lemma invPoissonExpr_eq_invBracket0 (α β : ℝ) (F G : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    invPoissonExpr α β F G q = α * β * invBracket0 F G q := by
  rw [invPoissonExpr_def, invBracket0_def]; ring
private lemma pointwisePoisson_coordMul_coordMul (α β : ℝ) {X Y : PhaseSpace → ℝ}
    {F G : ℝ × ℝ × ℝ → ℝ} {w : PhaseSpace} (hX : DifferentiableAt ℝ X w)
    (hY : DifferentiableAt ℝ Y w) (hF : DifferentiableAt ℝ F (phaseInvMap α β w))
    (hG : DifferentiableAt ℝ G (phaseInvMap α β w)) :
    pointwisePoisson (fun y ↦ X y * F (phaseInvMap α β y))
      (fun y ↦ Y y * G (phaseInvMap α β y)) w =
      pointwisePoisson X Y w * F (phaseInvMap α β w) * G (phaseInvMap α β w) +
        X w * G (phaseInvMap α β w) * pointwisePoisson (fun y ↦ F (phaseInvMap α β y)) Y w -
        Y w * F (phaseInvMap α β w) * pointwisePoisson (fun y ↦ G (phaseInvMap α β y)) X w +
        X w * Y w * (α * β * invBracket0 F G (phaseInvMap α β w)) := by
  have hdG := diffAt_comp_phaseInvMap α β hG
  rw [pointwisePoisson_mul_left hX (diffAt_comp_phaseInvMap α β hF),
    pointwisePoisson_mul_right hY hdG, pointwisePoisson_mul_right hY hdG,
    pointwisePoisson_comp_phaseInvMap α β hF hG, invPoissonExpr_eq_invBracket0,
    pointwisePoisson_skew X (fun y ↦ G (phaseInvMap α β y))]; ring
private lemma pointwisePoisson_xMul_xMul (α β : ℝ) {F G : ℝ × ℝ × ℝ → ℝ} {w : PhaseSpace}
    (hF : DifferentiableAt ℝ F (phaseInvMap α β w))
    (hG : DifferentiableAt ℝ G (phaseInvMap α β w)) (μ ν : Fin 4) :
    pointwisePoisson (fun y ↦ y.1 μ * F (phaseInvMap α β y))
      (fun y ↦ y.1 ν * G (phaseInvMap α β y)) w =
      -2 * β ^ 2 * G (phaseInvMap α β w) * du F (phaseInvMap α β w) * (w.1 μ * w.2 ν) +
        2 * β ^ 2 * F (phaseInvMap α β w) * du G (phaseInvMap α β w) * (w.1 ν * w.2 μ) +
        α * β * (F (phaseInvMap α β w) * dz G (phaseInvMap α β w) -
          G (phaseInvMap α β w) * dz F (phaseInvMap α β w) +
          invBracket0 F G (phaseInvMap α β w)) * (w.1 μ * w.1 ν) := by
  rw [pointwisePoisson_coordMul_coordMul α β (diffAt_fst_coord μ w) (diffAt_fst_coord ν w) hF hG,
    pointwisePoisson_comp_phaseInvMap_coordX α β hF ν,
    pointwisePoisson_comp_phaseInvMap_coordX α β hG μ, pointwisePoisson_coordX_coordX μ ν w]; ring
private lemma pointwisePoisson_pMul_pMul (α β : ℝ) {F G : ℝ × ℝ × ℝ → ℝ} {w : PhaseSpace}
    (hF : DifferentiableAt ℝ F (phaseInvMap α β w))
    (hG : DifferentiableAt ℝ G (phaseInvMap α β w)) (μ ν : Fin 4) :
    pointwisePoisson (fun y ↦ y.2 μ * F (phaseInvMap α β y))
      (fun y ↦ y.2 ν * G (phaseInvMap α β y)) w =
      2 * α ^ 2 * G (phaseInvMap α β w) * dv F (phaseInvMap α β w) * (w.1 ν * w.2 μ) -
        2 * α ^ 2 * F (phaseInvMap α β w) * dv G (phaseInvMap α β w) * (w.1 μ * w.2 ν) +
        α * β * (G (phaseInvMap α β w) * dz F (phaseInvMap α β w) -
          F (phaseInvMap α β w) * dz G (phaseInvMap α β w) +
          invBracket0 F G (phaseInvMap α β w)) * (w.2 μ * w.2 ν) := by
  rw [pointwisePoisson_coordMul_coordMul α β (diffAt_snd_coord μ w) (diffAt_snd_coord ν w) hF hG,
    pointwisePoisson_comp_phaseInvMap_coordP α β hF ν,
    pointwisePoisson_comp_phaseInvMap_coordP α β hG μ, pointwisePoisson_coordP_coordP μ ν w]; ring
private lemma pointwisePoisson_xMul_pMul (α β : ℝ) {F G : ℝ × ℝ × ℝ → ℝ} {w : PhaseSpace}
    (hF : DifferentiableAt ℝ F (phaseInvMap α β w))
    (hG : DifferentiableAt ℝ G (phaseInvMap α β w)) (μ ν : Fin 4) :
    pointwisePoisson (fun y ↦ y.1 μ * F (phaseInvMap α β y))
      (fun y ↦ y.2 ν * G (phaseInvMap α β y)) w =
      minkowskiMetric μ ν * (F (phaseInvMap α β w) * G (phaseInvMap α β w)) +
        2 * α ^ 2 * G (phaseInvMap α β w) * dv F (phaseInvMap α β w) * (w.1 μ * w.1 ν) +
        2 * β ^ 2 * F (phaseInvMap α β w) * du G (phaseInvMap α β w) * (w.2 μ * w.2 ν) +
        α * β * (F (phaseInvMap α β w) * dz G (phaseInvMap α β w) +
          G (phaseInvMap α β w) * dz F (phaseInvMap α β w) +
          invBracket0 F G (phaseInvMap α β w)) * (w.1 μ * w.2 ν) := by
  rw [pointwisePoisson_coordMul_coordMul α β (diffAt_fst_coord μ w) (diffAt_snd_coord ν w) hF hG,
    pointwisePoisson_comp_phaseInvMap_coordP α β hF ν,
    pointwisePoisson_comp_phaseInvMap_coordX α β hG μ, pointwisePoisson_coordX_coordP μ ν w]; ring

private lemma invBracket0_self (F : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    invBracket0 F F q = 0 := by rw [invBracket0_def]; ring
private lemma invBracket0_skew (F G : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    invBracket0 G F q = -invBracket0 F G q := by rw [invBracket0_def, invBracket0_def]; ring
private lemma pointwisePoisson_linComb {A₁ A₂ B₁ B₂ : PhaseSpace → ℝ} {c d : ℝ} {w : PhaseSpace}
    (hA₁ : DifferentiableAt ℝ A₁ w) (hA₂ : DifferentiableAt ℝ A₂ w)
    (hB₁ : DifferentiableAt ℝ B₁ w) (hB₂ : DifferentiableAt ℝ B₂ w) :
    pointwisePoisson (fun y ↦ A₁ y + c * A₂ y) (fun y ↦ B₁ y + d * B₂ y) w =
      pointwisePoisson A₁ B₁ w + d * pointwisePoisson A₁ B₂ w +
        c * pointwisePoisson A₂ B₁ w + c * d * pointwisePoisson A₂ B₂ w := by
  rw [pointwisePoisson_add_left hA₁ (hA₂.const_mul c),
    pointwisePoisson_add_right hB₁ (hB₂.const_mul d),
    pointwisePoisson_add_right hB₁ (hB₂.const_mul d),
    pointwisePoisson_smul_right d hB₂, pointwisePoisson_smul_left c hA₂,
    pointwisePoisson_smul_left c hA₂, pointwisePoisson_smul_right d hB₂]; ring
private lemma ansatzX_split (α β : ℝ) (f g : ℝ × ℝ × ℝ → ℝ) (ρ : Fin 4) : ansatzX α β f g ρ =
    fun y ↦ y.1 ρ * f (phaseInvMap α β y) + (β / α) * (y.2 ρ * g (phaseInvMap α β y)) := by
  ext y; rw [ansatzX_def]; ring
private lemma ansatzP_split (α β : ℝ) (fTilde gTilde : ℝ × ℝ × ℝ → ℝ) (ρ : Fin 4) :
    ansatzP α β fTilde gTilde ρ = fun y ↦
      y.2 ρ * fTilde (phaseInvMap α β y) + (α / β) * (y.1 ρ * gTilde (phaseInvMap α β y)) := by
  ext y; rw [ansatzP_def]; ring
/-- Pointwise Poisson bracket `{x̂_μ, x̂_ν}` of the canonical phase-space ansatz. -/
theorem pointwisePoisson_ansatzX_ansatzX {α β : ℝ} (hα : α ≠ 0) {f g : ℝ × ℝ × ℝ → ℝ}
    {w : PhaseSpace} (hf : DifferentiableAt ℝ f (phaseInvMap α β w))
    (hg : DifferentiableAt ℝ g (phaseInvMap α β w)) (μ ν : Fin 4) :
    pointwisePoisson (ansatzX α β f g μ) (ansatzX α β f g ν) w =
      β ^ 2 * tsrPde1LHS f g (phaseInvMap α β w) * lorentzTensor w.1 w.2 μ ν := by
  have hd1 := fun ρ ↦ (diffAt_fst_coord ρ w).fun_mul (diffAt_comp_phaseInvMap α β hf)
  have hd2 := fun ρ ↦ (diffAt_snd_coord ρ w).fun_mul (diffAt_comp_phaseInvMap α β hg)
  rw [ansatzX_split α β f g μ, ansatzX_split α β f g ν,
    pointwisePoisson_linComb (hd1 μ) (hd2 μ) (hd1 ν) (hd2 ν),
    pointwisePoisson_skew (fun y ↦ y.2 μ * g (phaseInvMap α β y)),
    pointwisePoisson_xMul_xMul α β hf hf μ ν, pointwisePoisson_xMul_pMul α β hf hg μ ν,
    pointwisePoisson_xMul_pMul α β hf hg ν μ, pointwisePoisson_pMul_pMul α β hg hg μ ν,
    minkowskiMetric_symm ν μ, invBracket0_self, invBracket0_self,
    tsrPde1LHS_eq, lorentzTensor_def]; field_simp; ring
/-- Pointwise Poisson bracket `{p̂_μ, p̂_ν}` of the canonical phase-space ansatz. -/
theorem pointwisePoisson_ansatzP_ansatzP {α β : ℝ} (hβ : β ≠ 0) {fTilde gTilde : ℝ × ℝ × ℝ → ℝ}
    {w : PhaseSpace} (hfT : DifferentiableAt ℝ fTilde (phaseInvMap α β w))
    (hgT : DifferentiableAt ℝ gTilde (phaseInvMap α β w)) (μ ν : Fin 4) :
    pointwisePoisson (ansatzP α β fTilde gTilde μ) (ansatzP α β fTilde gTilde ν) w =
      α ^ 2 * tsrPde2LHS fTilde gTilde (phaseInvMap α β w) * lorentzTensor w.1 w.2 μ ν := by
  have hd1 := fun ρ ↦ (diffAt_snd_coord ρ w).fun_mul (diffAt_comp_phaseInvMap α β hfT)
  have hd2 := fun ρ ↦ (diffAt_fst_coord ρ w).fun_mul (diffAt_comp_phaseInvMap α β hgT)
  rw [ansatzP_split α β fTilde gTilde μ, ansatzP_split α β fTilde gTilde ν,
    pointwisePoisson_linComb (hd1 μ) (hd2 μ) (hd1 ν) (hd2 ν),
    pointwisePoisson_skew (fun y ↦ y.2 μ * fTilde (phaseInvMap α β y))
      (fun y ↦ y.1 ν * gTilde (phaseInvMap α β y)),
    pointwisePoisson_pMul_pMul α β hfT hfT μ ν, pointwisePoisson_xMul_pMul α β hgT hfT ν μ,
    pointwisePoisson_xMul_pMul α β hgT hfT μ ν, pointwisePoisson_xMul_xMul α β hgT hgT μ ν,
    minkowskiMetric_symm ν μ, invBracket0_self, invBracket0_self, invBracket0_skew fTilde gTilde,
    tsrPde2LHS_eq, lorentzTensor_def]; field_simp; ring
/-- Pointwise Poisson bracket `{x̂_μ, p̂_ν}` of the canonical phase-space ansatz decomposed along
the five basis tensors `η_{μν}`, `x_μ x_ν`, `p_μ p_ν`, `x_μ p_ν`, and `x_ν p_μ`. -/
theorem pointwisePoisson_ansatzX_ansatzP {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ} {w : PhaseSpace}
    (hf : DifferentiableAt ℝ f (phaseInvMap α β w))
    (hg : DifferentiableAt ℝ g (phaseInvMap α β w))
    (hfT : DifferentiableAt ℝ fTilde (phaseInvMap α β w))
    (hgT : DifferentiableAt ℝ gTilde (phaseInvMap α β w)) (μ ν : Fin 4) :
    pointwisePoisson (ansatzX α β f g μ) (ansatzP α β fTilde gTilde ν) w =
      minkowskiMetric μ ν * tsrPde3LHS f g fTilde gTilde (phaseInvMap α β w) +
        α ^ 2 * tsrPde4LHS f g fTilde gTilde (phaseInvMap α β w) * (w.1 μ * w.1 ν) +
        β ^ 2 * tsrPde5LHS f g fTilde gTilde (phaseInvMap α β w) * (w.2 μ * w.2 ν) +
        α * β * tsrPde6LHS f g fTilde gTilde (phaseInvMap α β w) * (w.1 μ * w.2 ν) +
        α * β * tsrPde7LHS f g fTilde gTilde (phaseInvMap α β w) * (w.1 ν * w.2 μ) := by
  have hdx := (diffAt_fst_coord μ w).fun_mul (diffAt_comp_phaseInvMap α β hf)
  have hdp := (diffAt_snd_coord μ w).fun_mul (diffAt_comp_phaseInvMap α β hg)
  have hdpT := (diffAt_snd_coord ν w).fun_mul (diffAt_comp_phaseInvMap α β hfT)
  have hdxT := (diffAt_fst_coord ν w).fun_mul (diffAt_comp_phaseInvMap α β hgT)
  rw [ansatzX_split α β f g μ, ansatzP_split α β fTilde gTilde ν,
    pointwisePoisson_linComb hdx hdp hdpT hdxT,
    pointwisePoisson_skew (fun y ↦ y.2 μ * g (phaseInvMap α β y))
      (fun y ↦ y.1 ν * gTilde (phaseInvMap α β y)),
    pointwisePoisson_xMul_pMul α β hf hfT μ ν, pointwisePoisson_xMul_xMul α β hf hgT μ ν,
    pointwisePoisson_pMul_pMul α β hg hfT μ ν, pointwisePoisson_xMul_pMul α β hgT hg ν μ,
    minkowskiMetric_symm ν μ, invBracket0_skew fTilde g, invBracket0_skew g gTilde,
    tsrPde3LHS_eq, tsrPde4LHS_eq, tsrPde5LHS_eq, tsrPde6LHS_eq, tsrPde7LHS_eq]; field_simp; ring

private lemma pointwisePoisson_lorentz_coordX (μ ν ρ : Fin 4) (w : PhaseSpace) :
    pointwisePoisson (fun y : PhaseSpace ↦ lorentzTensor y.1 y.2 μ ν)
      (fun y : PhaseSpace ↦ y.1 ρ) w =
      minkowskiMetric μ ρ * w.1 ν - minkowskiMetric ν ρ * w.1 μ :=
  pointwisePoisson_coord_of_univ (fun _ ↦ lorentzPhaseGen_apply_of_mem μ ν (Set.mem_univ _))
    (fun _ ↦ coordX_apply_of_mem ρ (Set.mem_univ _)) (by
      rw [canonicalPoissonBracket_lorentzPhaseGen_coordX, SmoothPhaseFun.sub_apply,
        SmoothPhaseFun.smul_apply, SmoothPhaseFun.smul_apply,
        coordX_apply_of_mem ν (Set.mem_univ w), coordX_apply_of_mem μ (Set.mem_univ w)])
private lemma pointwisePoisson_lorentz_coordP (μ ν ρ : Fin 4) (w : PhaseSpace) :
    pointwisePoisson (fun y : PhaseSpace ↦ lorentzTensor y.1 y.2 μ ν)
      (fun y : PhaseSpace ↦ y.2 ρ) w =
      minkowskiMetric μ ρ * w.2 ν - minkowskiMetric ν ρ * w.2 μ :=
  pointwisePoisson_coord_of_univ (fun _ ↦ lorentzPhaseGen_apply_of_mem μ ν (Set.mem_univ _))
    (fun _ ↦ coordP_apply_of_mem ρ (Set.mem_univ _)) (by
      rw [canonicalPoissonBracket_lorentzPhaseGen_coordP, SmoothPhaseFun.sub_apply,
        SmoothPhaseFun.smul_apply, SmoothPhaseFun.smul_apply,
        coordP_apply_of_mem ν (Set.mem_univ w), coordP_apply_of_mem μ (Set.mem_univ w)])
private lemma pointwisePoisson_lorentz_comp_phaseInvMap (α β : ℝ) {F : ℝ × ℝ × ℝ → ℝ}
    {w : PhaseSpace} (hF : DifferentiableAt ℝ F (phaseInvMap α β w)) (μ ν : Fin 4) :
    pointwisePoisson (fun y : PhaseSpace ↦ lorentzTensor y.1 y.2 μ ν)
      (fun y ↦ F (phaseInvMap α β y)) w = 0 := by
  have hsub : (fun y : PhaseSpace ↦ lorentzTensor y.1 y.2 μ ν) =
      fun y : PhaseSpace ↦ y.1 μ * y.2 ν + (-1 : ℝ) * (y.1 ν * y.2 μ) := by
    ext y; rw [lorentzTensor_def]; ring
  have hd1 := (diffAt_fst_coord μ w).fun_mul (diffAt_snd_coord ν w)
  have hd2 := (diffAt_fst_coord ν w).fun_mul (diffAt_snd_coord μ w)
  rw [hsub, pointwisePoisson_skew, pointwisePoisson_add_right hd1 (hd2.const_mul (-1)),
    pointwisePoisson_smul_right (-1) hd2,
    pointwisePoisson_mul_right (diffAt_fst_coord μ w) (diffAt_snd_coord ν w),
    pointwisePoisson_mul_right (diffAt_fst_coord ν w) (diffAt_snd_coord μ w),
    pointwisePoisson_comp_phaseInvMap_coordX α β hF,
    pointwisePoisson_comp_phaseInvMap_coordP α β hF,
    pointwisePoisson_comp_phaseInvMap_coordX α β hF,
    pointwisePoisson_comp_phaseInvMap_coordP α β hF]; ring
private lemma pointwisePoisson_lorentz_linComb {A B : PhaseSpace → ℝ} {c : ℝ} {w : PhaseSpace}
    (μ ν : Fin 4) (hA : DifferentiableAt ℝ A w) (hB : DifferentiableAt ℝ B w)
    {F : PhaseSpace → ℝ} (hEq : F = fun y ↦ A y + c * B y) :
    pointwisePoisson (fun y : PhaseSpace ↦ lorentzTensor y.1 y.2 μ ν) F w =
      pointwisePoisson (fun y : PhaseSpace ↦ lorentzTensor y.1 y.2 μ ν) A w +
        c * pointwisePoisson (fun y : PhaseSpace ↦ lorentzTensor y.1 y.2 μ ν) B w := by
  rw [hEq, pointwisePoisson_add_right hA (hB.const_mul c), pointwisePoisson_smul_right c hB]
private lemma pointwisePoisson_lorentz_mul_inv (α β : ℝ) {F : ℝ × ℝ × ℝ → ℝ} {w : PhaseSpace}
    (hF : DifferentiableAt ℝ F (phaseInvMap α β w)) {X : PhaseSpace → ℝ}
    (hX : DifferentiableAt ℝ X w) (μ ν : Fin 4) :
    pointwisePoisson (fun y : PhaseSpace ↦ lorentzTensor y.1 y.2 μ ν)
      (fun y ↦ X y * F (phaseInvMap α β y)) w =
      pointwisePoisson (fun y : PhaseSpace ↦ lorentzTensor y.1 y.2 μ ν) X w *
        F (phaseInvMap α β w) := by
  rw [pointwisePoisson_mul_right hX (diffAt_comp_phaseInvMap α β hF),
    pointwisePoisson_lorentz_comp_phaseInvMap α β hF, mul_zero, add_zero]
/-- Pointwise Lorentz covariance `{M_{μν}, x̂_ρ} = η_{μρ} x̂_ν - η_{νρ} x̂_μ` of `ansatzX`. -/
theorem pointwisePoisson_lorentzTensor_ansatzX (α β : ℝ) {f g : ℝ × ℝ × ℝ → ℝ} {w : PhaseSpace}
    (hf : DifferentiableAt ℝ f (phaseInvMap α β w))
    (hg : DifferentiableAt ℝ g (phaseInvMap α β w)) (μ ν ρ : Fin 4) :
    pointwisePoisson (fun y : PhaseSpace ↦ lorentzTensor y.1 y.2 μ ν) (ansatzX α β f g ρ) w =
      minkowskiMetric μ ρ * ansatzX α β f g ν w - minkowskiMetric ν ρ * ansatzX α β f g μ w := by
  have hdf := (diffAt_fst_coord ρ w).fun_mul (diffAt_comp_phaseInvMap α β hf)
  have hdg := (diffAt_snd_coord ρ w).fun_mul (diffAt_comp_phaseInvMap α β hg)
  rw [pointwisePoisson_lorentz_linComb μ ν hdf hdg (ansatzX_split α β f g ρ),
    pointwisePoisson_lorentz_mul_inv α β hf (diffAt_fst_coord ρ w),
    pointwisePoisson_lorentz_mul_inv α β hg (diffAt_snd_coord ρ w),
    pointwisePoisson_lorentz_coordX, pointwisePoisson_lorentz_coordP, ansatzX_def, ansatzX_def]
  ring
/-- Pointwise Lorentz covariance `{M_{μν}, p̂_ρ} = η_{μρ} p̂_ν - η_{νρ} p̂_μ` of `ansatzP`. -/
theorem pointwisePoisson_lorentzTensor_ansatzP (α β : ℝ) {fTilde gTilde : ℝ × ℝ × ℝ → ℝ}
    {w : PhaseSpace} (hfT : DifferentiableAt ℝ fTilde (phaseInvMap α β w))
    (hgT : DifferentiableAt ℝ gTilde (phaseInvMap α β w)) (μ ν ρ : Fin 4) :
    pointwisePoisson (fun y : PhaseSpace ↦ lorentzTensor y.1 y.2 μ ν)
        (ansatzP α β fTilde gTilde ρ) w =
      minkowskiMetric μ ρ * ansatzP α β fTilde gTilde ν w -
        minkowskiMetric ν ρ * ansatzP α β fTilde gTilde μ w := by
  have hdfT := (diffAt_snd_coord ρ w).fun_mul (diffAt_comp_phaseInvMap α β hfT)
  have hdgT := (diffAt_fst_coord ρ w).fun_mul (diffAt_comp_phaseInvMap α β hgT)
  rw [pointwisePoisson_lorentz_linComb μ ν hdfT hdgT (ansatzP_split α β fTilde gTilde ρ),
    pointwisePoisson_lorentz_mul_inv α β hfT (diffAt_snd_coord ρ w),
    pointwisePoisson_lorentz_mul_inv α β hgT (diffAt_fst_coord ρ w),
    pointwisePoisson_lorentz_coordP, pointwisePoisson_lorentz_coordX, ansatzP_def, ansatzP_def]
  ring
end AnsatzBracketExpansion

/-! ### Sufficiency, 5-Tensor Necessity, and Counterexample for the Master PDEs -/

section MasterPDESufficiencyAndNecessity

private lemma contDiffOn_coordX_raw (Ω : Set PhaseSpace) (μ : Fin 4) :
    ContDiffOn ℝ ⊤ (fun w : PhaseSpace ↦ w.1 μ) Ω := (coordXCLM μ).contDiff.contDiffOn
private lemma contDiffOn_coordP_raw (Ω : Set PhaseSpace) (μ : Fin 4) :
    ContDiffOn ℝ ⊤ (fun w : PhaseSpace ↦ w.2 μ) Ω := (coordPCLM μ).contDiff.contDiffOn
/-- Smoothness (`C^∞`) of `ansatzX α β f g μ` on `Ω`. -/
theorem contDiffOn_ansatzX {Ω : Set PhaseSpace} {U₃ : Set (ℝ × ℝ × ℝ)} (α β : ℝ)
    (hMaps : ∀ w ∈ Ω, phaseInvMap α β w ∈ U₃) {f g : ℝ × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f U₃) (hg : ContDiffOn ℝ ⊤ g U₃) (μ : Fin 4) :
    ContDiffOn ℝ ⊤ (ansatzX α β f g μ) Ω :=
  ((contDiffOn_coordX_raw Ω μ).mul (hf.comp (contDiff_phaseInvMap α β).contDiffOn hMaps)).add
    ((contDiffOn_const.mul (contDiffOn_coordP_raw Ω μ)).mul
      (hg.comp (contDiff_phaseInvMap α β).contDiffOn hMaps))
/-- Smoothness (`C^∞`) of `ansatzP α β fTilde gTilde μ` on `Ω`. -/
theorem contDiffOn_ansatzP {Ω : Set PhaseSpace} {U₃ : Set (ℝ × ℝ × ℝ)} (α β : ℝ)
    (hMaps : ∀ w ∈ Ω, phaseInvMap α β w ∈ U₃) {fTilde gTilde : ℝ × ℝ × ℝ → ℝ}
    (hfT : ContDiffOn ℝ ⊤ fTilde U₃) (hgT : ContDiffOn ℝ ⊤ gTilde U₃) (μ : Fin 4) :
    ContDiffOn ℝ ⊤ (ansatzP α β fTilde gTilde μ) Ω :=
  ((contDiffOn_coordP_raw Ω μ).mul (hfT.comp (contDiff_phaseInvMap α β).contDiffOn hMaps)).add
    ((contDiffOn_const.mul (contDiffOn_coordX_raw Ω μ)).mul
      (hgT.comp (contDiff_phaseInvMap α β).contDiffOn hMaps))

section AnsatzLift
variable (Ω : Set PhaseSpace) (α β : ℝ) {U₃ : Set (ℝ × ℝ × ℝ)}
  (hMaps : ∀ w ∈ Ω, phaseInvMap α β w ∈ U₃) {f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ}
/-- Deformed position generator `x̂_μ` lifted to `SmoothPhaseFun Ω`. -/
def ansatzXFun (hf : ContDiffOn ℝ ⊤ f U₃) (hg : ContDiffOn ℝ ⊤ g U₃) (μ : Fin 4) :
    SmoothPhaseFun Ω :=
  SmoothPhaseFun.ofContDiffOn (ansatzX α β f g μ) (contDiffOn_ansatzX α β hMaps hf hg μ)
/-- Definitional unfolding of `ansatzXFun`. -/
theorem ansatzXFun_def (hf : ContDiffOn ℝ ⊤ f U₃) (hg : ContDiffOn ℝ ⊤ g U₃) (μ : Fin 4) :
    ansatzXFun Ω α β hMaps hf hg μ =
      SmoothPhaseFun.ofContDiffOn (ansatzX α β f g μ)
        (contDiffOn_ansatzX α β hMaps hf hg μ) := by rfl
/-- Pointwise indicator formula for `ansatzXFun`. -/
@[simp, grind =]
theorem ansatzXFun_apply (hf : ContDiffOn ℝ ⊤ f U₃) (hg : ContDiffOn ℝ ⊤ g U₃) (μ : Fin 4)
    (w : PhaseSpace) :
    ansatzXFun Ω α β hMaps hf hg μ w = Set.indicator Ω (ansatzX α β f g μ) w := by
  rw [ansatzXFun_def, SmoothPhaseFun.ofContDiffOn_apply]
/-- Pointwise evaluation of `ansatzXFun` on `Ω`. -/
theorem ansatzXFun_apply_of_mem {Ω : Set PhaseSpace} {α β : ℝ}
    (hMaps : ∀ w ∈ Ω, phaseInvMap α β w ∈ U₃) (hf : ContDiffOn ℝ ⊤ f U₃)
    (hg : ContDiffOn ℝ ⊤ g U₃) (μ : Fin 4) {w : PhaseSpace} (hw : w ∈ Ω) :
    ansatzXFun Ω α β hMaps hf hg μ w = ansatzX α β f g μ w := by
  rw [ansatzXFun_apply, Set.indicator_of_mem hw]
/-- Deformed momentum generator `p̂_μ` lifted to `SmoothPhaseFun Ω`. -/
def ansatzPFun (hfT : ContDiffOn ℝ ⊤ fTilde U₃) (hgT : ContDiffOn ℝ ⊤ gTilde U₃) (μ : Fin 4) :
    SmoothPhaseFun Ω :=
  SmoothPhaseFun.ofContDiffOn (ansatzP α β fTilde gTilde μ)
    (contDiffOn_ansatzP α β hMaps hfT hgT μ)
/-- Definitional unfolding of `ansatzPFun`. -/
theorem ansatzPFun_def (hfT : ContDiffOn ℝ ⊤ fTilde U₃) (hgT : ContDiffOn ℝ ⊤ gTilde U₃)
    (μ : Fin 4) : ansatzPFun Ω α β hMaps hfT hgT μ =
      SmoothPhaseFun.ofContDiffOn (ansatzP α β fTilde gTilde μ)
        (contDiffOn_ansatzP α β hMaps hfT hgT μ) := by rfl
/-- Pointwise indicator formula for `ansatzPFun`. -/
@[simp, grind =]
theorem ansatzPFun_apply (hfT : ContDiffOn ℝ ⊤ fTilde U₃) (hgT : ContDiffOn ℝ ⊤ gTilde U₃)
    (μ : Fin 4) (w : PhaseSpace) :
    ansatzPFun Ω α β hMaps hfT hgT μ w = Set.indicator Ω (ansatzP α β fTilde gTilde μ) w := by
  rw [ansatzPFun_def, SmoothPhaseFun.ofContDiffOn_apply]
/-- Pointwise evaluation of `ansatzPFun` on `Ω`. -/
theorem ansatzPFun_apply_of_mem {Ω : Set PhaseSpace} {α β : ℝ}
    (hMaps : ∀ w ∈ Ω, phaseInvMap α β w ∈ U₃) (hfT : ContDiffOn ℝ ⊤ fTilde U₃)
    (hgT : ContDiffOn ℝ ⊤ gTilde U₃) (μ : Fin 4) {w : PhaseSpace} (hw : w ∈ Ω) :
    ansatzPFun Ω α β hMaps hfT hgT μ w = ansatzP α β fTilde gTilde μ w := by
  rw [ansatzPFun_apply, Set.indicator_of_mem hw]
end AnsatzLift

private lemma pointwisePoisson_congr {F₁ F₂ G₁ G₂ : PhaseSpace → ℝ} {w : PhaseSpace}
    (hF : F₁ =ᶠ[𝓝 w] F₂) (hG : G₁ =ᶠ[𝓝 w] G₂) :
    pointwisePoisson F₁ G₁ w = pointwisePoisson F₂ G₂ w := by
  simp only [pointwisePoisson_def, partialX_def, partialP_def, hF.fderiv_eq, hG.fderiv_eq]
private lemma contDiffOn_diffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ ⊤ F U) {x : E} (hx : x ∈ U) :
    DifferentiableAt ℝ F x :=
  (hF.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
private lemma canonicalPoissonBracket_eq_of_pointwise {Ω : Set PhaseSpace} (hΩ : IsOpen Ω)
    {A B R : SmoothPhaseFun Ω} {F G : PhaseSpace → ℝ} (hA : ∀ w ∈ Ω, A w = F w)
    (hB : ∀ w ∈ Ω, B w = G w) (hEq : ∀ w ∈ Ω, pointwisePoisson F G w = R w) :
    canonicalPoissonBracket Ω hΩ A B = R := by
  ext w; by_cases hw : w ∈ Ω
  · rw [canonicalPoissonBracket_apply_of_mem Ω hΩ _ _ hw,
      pointwisePoisson_congr (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) hA)
        (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) hB)]
    exact hEq w hw
  · rw [canonicalPoissonBracket_apply_of_notMem Ω hΩ _ _ hw, R.eq_zero_of_not_mem hw]
private lemma smoothPhaseFun_two_apply {Ω : Set PhaseSpace} (w : PhaseSpace) :
    (2 : SmoothPhaseFun Ω) w = Set.indicator Ω (fun _ ↦ (2 : ℝ)) w := by
  rw [show (2 : SmoothPhaseFun Ω) = 1 + 1 by norm_num, SmoothPhaseFun.add_apply,
    SmoothPhaseFun.one_apply]
  by_cases hw : w ∈ Ω <;> simp [hw]; norm_num

/-- Smooth phase-space Jacobi characterization on an open domain `Ω` where `α x̂₀ + β p̂₀` is
pointwise nonvanishing. -/
theorem tsrPoisson_jacobi_smoothPhaseFun_iff {Ω : Set PhaseSpace}
    {B : SmoothPhaseFun Ω →ₗ[ℝ] SmoothPhaseFun Ω →ₗ[ℝ] SmoothPhaseFun Ω}
    {α β : ℝ} {xHat pHat : Fin 4 → SmoothPhaseFun Ω} {Φ₁ Φ₂ Φ₁' Φ₂' : SmoothPhaseFun Ω}
    (hAlt : ∀ a, B a a = 0) (hLeib : ∀ a b c, B a (b * c) = B a b * c + b * B a c)
    (hTSR : IsTSRPoissonAlgebra B α β xHat pHat (lorentzPhaseGen Ω) Φ₁ Φ₂)
    (hφ₁ : ∀ a, B a Φ₁ = Φ₁' * B a (tsrGenInv α β xHat pHat))
    (hφ₂ : ∀ a, B a Φ₂ = Φ₂' * B a (tsrGenInv α β xHat pHat))
    (hαβ : α ≠ 0 ∨ β ≠ 0) (hNonzero : ∀ w ∈ Ω, tsrGenCombo α β xHat pHat 0 w ≠ 0) :
    (∀ a ∈ tsrGeneratorSet xHat pHat (lorentzPhaseGen Ω),
      ∀ b ∈ tsrGeneratorSet xHat pHat (lorentzPhaseGen Ω),
      ∀ c ∈ tsrGeneratorSet xHat pHat (lorentzPhaseGen Ω), jacobiSum B a b c = 0) ↔
      ∀ w ∈ Ω, 1 + 2 * Φ₁ w * Φ₁' w = (Φ₁ w - 2 * tsrGenInv α β xHat pHat w * Φ₁' w) * Φ₂ w := by
  have hM : ∀ a b, lorentzPhaseGen Ω b a = -lorentzPhaseGen Ω a b := fun a b ↦ by
    ext w; rw [lorentzPhaseGen_def, lorentzPhaseGen_def]; simp
  have hReg : ∀ r : SmoothPhaseFun Ω, r * tsrGenCombo α β xHat pHat 0 = 0 → r = 0 := fun r hr ↦ by
    ext w; rw [SmoothPhaseFun.zero_apply]; by_cases hw : w ∈ Ω
    · have h := congrArg (· w) hr; rw [SmoothPhaseFun.mul_apply, SmoothPhaseFun.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_right (hNonzero w hw)
    · exact r.eq_zero_of_not_mem hw
  rw [tsrPoisson_jacobi_iff hAlt hLeib hTSR hM hφ₁ hφ₂ hαβ hReg]; constructor
  · intro h w hw; simpa only [SmoothPhaseFun.add_apply, SmoothPhaseFun.sub_apply,
      SmoothPhaseFun.mul_apply, SmoothPhaseFun.one_apply_of_mem hw, smoothPhaseFun_two_apply,
      Set.indicator_of_mem hw] using congrArg (· w) h
  · intro h; ext w; by_cases hw : w ∈ Ω
    · simpa only [SmoothPhaseFun.add_apply, SmoothPhaseFun.sub_apply, SmoothPhaseFun.mul_apply,
        SmoothPhaseFun.one_apply_of_mem hw, smoothPhaseFun_two_apply,
        Set.indicator_of_mem hw] using h w hw
    · simp only [SmoothPhaseFun.add_apply, SmoothPhaseFun.sub_apply, SmoothPhaseFun.mul_apply,
        SmoothPhaseFun.one_apply, smoothPhaseFun_two_apply, Set.indicator_of_notMem hw,
        Φ₁.eq_zero_of_not_mem hw, Φ₂.eq_zero_of_not_mem hw, Φ₁'.eq_zero_of_not_mem hw]; ring
section SufficiencyCorollaries
variable {Ω : Set PhaseSpace} (hΩ : IsOpen Ω) {U₃ : Set (ℝ × ℝ × ℝ)} (hU₃ : IsOpen U₃)
  {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (hMaps : ∀ w ∈ Ω, phaseInvMap α β w ∈ U₃)
  {f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ⊤ f U₃) (hg : ContDiffOn ℝ ⊤ g U₃)
  (hfT : ContDiffOn ℝ ⊤ fTilde U₃) (hgT : ContDiffOn ℝ ⊤ gTilde U₃)
include hU₃ hα hβ
/-- Sufficiency of the seven master PDEs on an open phase-space domain `Ω`: if `IsTSRPdeAt` holds
pointwise on `Ω`, the canonical ansatz satisfies `IsTSRPoissonAlgebra`. -/
theorem ansatz_isTSRPoissonAlgebra (Φ₁ Φ₂ : SmoothPhaseFun Ω)
    (hPDE : ∀ w ∈ Ω, IsTSRPdeAt f g fTilde gTilde (Φ₁ w) (Φ₂ w) (phaseInvMap α β w)) :
    IsTSRPoissonAlgebra (canonicalPoissonBracket Ω hΩ) α β
      (ansatzXFun Ω α β hMaps hf hg) (ansatzPFun Ω α β hMaps hfT hgT)
      (lorentzPhaseGen Ω) Φ₁ Φ₂ := by
  rw [isTSRPoissonAlgebra_def]
  have hd : ∀ w ∈ Ω, DifferentiableAt ℝ f (phaseInvMap α β w) ∧
      DifferentiableAt ℝ g (phaseInvMap α β w) ∧ DifferentiableAt ℝ fTilde (phaseInvMap α β w) ∧
      DifferentiableAt ℝ gTilde (phaseInvMap α β w) := fun w hw ↦
    ⟨contDiffOn_diffAt hU₃ hf (hMaps w hw), contDiffOn_diffAt hU₃ hg (hMaps w hw),
      contDiffOn_diffAt hU₃ hfT (hMaps w hw), contDiffOn_diffAt hU₃ hgT (hMaps w hw)⟩
  have hM := fun μ ν (w : PhaseSpace) (hw : w ∈ Ω) ↦ lorentzPhaseGen_apply_of_mem μ ν hw
  have hX := fun μ (w : PhaseSpace) (hw : w ∈ Ω) ↦ ansatzXFun_apply_of_mem hMaps hf hg μ hw
  have hP := fun μ (w : PhaseSpace) (hw : w ∈ Ω) ↦ ansatzPFun_apply_of_mem hMaps hfT hgT μ hw
  refine ⟨canonicalPoissonBracket_lorentzPhaseGen Ω hΩ,
    fun μ ν ρ ↦ canonicalPoissonBracket_eq_of_pointwise hΩ (hM μ ν) (hX ρ) fun w hw ↦ by
      rw [pointwisePoisson_lorentzTensor_ansatzX α β (hd w hw).1 (hd w hw).2.1]
      simp [ansatzXFun_apply_of_mem hMaps hf hg _ hw],
    fun μ ν ρ ↦ canonicalPoissonBracket_eq_of_pointwise hΩ (hM μ ν) (hP ρ) fun w hw ↦ by
      rw [pointwisePoisson_lorentzTensor_ansatzP α β (hd w hw).2.2.1 (hd w hw).2.2.2]
      simp [ansatzPFun_apply_of_mem hMaps hfT hgT _ hw],
    fun μ ν ↦ canonicalPoissonBracket_eq_of_pointwise hΩ (hX μ) (hX ν) fun w hw ↦ ?_,
    fun μ ν ↦ canonicalPoissonBracket_eq_of_pointwise hΩ (hP μ) (hP ν) fun w hw ↦ ?_,
    fun μ ν ↦ canonicalPoissonBracket_eq_of_pointwise hΩ (hX μ) (hP ν) fun w hw ↦ ?_⟩
  · rcases (isTSRPdeAt_def _ _ _ _ _ _ _).mp (hPDE w hw) with ⟨h1, _, _, _, _, _, _⟩
    rw [pointwisePoisson_ansatzX_ansatzX hα (hd w hw).1 (hd w hw).2.1, (tsrPde1_iff _ _ _).mp h1,
      SmoothPhaseFun.smul_apply, lorentzPhaseGen_apply_of_mem μ ν hw]; ring
  · rcases (isTSRPdeAt_def _ _ _ _ _ _ _).mp (hPDE w hw) with ⟨_, h2, _, _, _, _, _⟩
    rw [pointwisePoisson_ansatzP_ansatzP hβ (hd w hw).2.2.1 (hd w hw).2.2.2,
      (tsrPde2_iff _ _ _).mp h2, SmoothPhaseFun.smul_apply, lorentzPhaseGen_apply_of_mem μ ν hw]
    ring
  · rcases (isTSRPdeAt_def _ _ _ _ _ _ _).mp (hPDE w hw) with ⟨_, _, h3, h4, h5, h6, h7⟩
    rw [pointwisePoisson_ansatzX_ansatzP hα hβ (hd w hw).1 (hd w hw).2.1 (hd w hw).2.2.1
        (hd w hw).2.2.2, (tsrPde3_iff _ _ _ _ _ _).mp h3, (tsrPde4_iff _ _ _ _ _ _).mp h4,
      (tsrPde5_iff _ _ _ _ _ _).mp h5, (tsrPde6_iff _ _ _ _ _ _).mp h6,
      (tsrPde7_iff _ _ _ _ _ _).mp h7]
    simp only [SmoothPhaseFun.sub_apply, SmoothPhaseFun.add_apply, SmoothPhaseFun.mul_apply,
      SmoothPhaseFun.smul_apply, ansatzXFun_apply_of_mem hMaps hf hg _ hw,
      ansatzPFun_apply_of_mem hMaps hfT hgT _ hw, lorentzPhaseGen_apply_of_mem μ ν hw,
      ansatz_linearCombo_eq hα hβ, lorentzTensor_def]; ring
/-- Sufficiency corollary when structure functions have the form `φᵢ(u)` with `u = phaseU β`. -/
theorem ansatz_isTSRPoissonAlgebra_comp_phaseU {I : Set ℝ} (hMapsU : ∀ w ∈ Ω, phaseU β w ∈ I)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiffOn ℝ ⊤ φ₁ I) (hφ₂ : ContDiffOn ℝ ⊤ φ₂ I)
    (hPDE : ∀ w ∈ Ω, IsTSRPdeAt f g fTilde gTilde
      (φ₁ (phaseU β w)) (φ₂ (phaseU β w)) (phaseInvMap α β w)) :
    IsTSRPoissonAlgebra (canonicalPoissonBracket Ω hΩ) α β
      (ansatzXFun Ω α β hMaps hf hg) (ansatzPFun Ω α β hMaps hfT hgT) (lorentzPhaseGen Ω)
      (SmoothPhaseFun.ofContDiffOn (φ₁ ∘ phaseU β)
        (hφ₁.comp (contDiff_phaseU β).contDiffOn hMapsU))
      (SmoothPhaseFun.ofContDiffOn (φ₂ ∘ phaseU β)
        (hφ₂.comp (contDiff_phaseU β).contDiffOn hMapsU)) :=
  ansatz_isTSRPoissonAlgebra hΩ hU₃ hα hβ hMaps hf hg hfT hgT _ _ fun w hw ↦ by
    simpa [SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw] using hPDE w hw
/-- Sufficiency corollary when structure functions are evaluated on `tsrAnsatzInv`. -/
theorem ansatz_isTSRPoissonAlgebra_comp_tsrAnsatzInv {I : Set ℝ}
    (hMapsInv : ∀ w ∈ Ω, tsrAnsatzInv f g fTilde gTilde (phaseInvMap α β w) ∈ I)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiffOn ℝ ⊤ φ₁ I) (hφ₂ : ContDiffOn ℝ ⊤ φ₂ I)
    (hPDE : ∀ w ∈ Ω, IsTSRPdeAt f g fTilde gTilde
      (φ₁ (tsrAnsatzInv f g fTilde gTilde (phaseInvMap α β w)))
      (φ₂ (tsrAnsatzInv f g fTilde gTilde (phaseInvMap α β w))) (phaseInvMap α β w)) :
    have hInvSmooth :
        ContDiffOn ℝ ⊤ (fun w ↦ tsrAnsatzInv f g fTilde gTilde (phaseInvMap α β w)) Ω :=
      (((((hf.add hgT).pow 2).mul (contDiff_fst.comp contDiff_snd).contDiffOn).add
        (((contDiffOn_const.mul (hf.add hgT)).mul (hfT.add hg)).mul
          (contDiff_snd.comp contDiff_snd).contDiffOn)).add
        (((hfT.add hg).pow 2).mul contDiff_fst.contDiffOn)).comp
        (contDiff_phaseInvMap α β).contDiffOn hMaps
    IsTSRPoissonAlgebra (canonicalPoissonBracket Ω hΩ) α β
      (ansatzXFun Ω α β hMaps hf hg) (ansatzPFun Ω α β hMaps hfT hgT) (lorentzPhaseGen Ω)
      (SmoothPhaseFun.ofContDiffOn _ (hφ₁.comp hInvSmooth hMapsInv))
      (SmoothPhaseFun.ofContDiffOn _ (hφ₂.comp hInvSmooth hMapsInv)) := by
  intro hInvSmooth
  exact ansatz_isTSRPoissonAlgebra hΩ hU₃ hα hβ hMaps hf hg hfT hgT _ _ fun w hw ↦ by
    simpa [SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw] using hPDE w hw
end SufficiencyCorollaries

private lemma minkowskiDot_spatial (a b c : ℝ) (v : Spacetime) :
    minkowskiDot ![0, a, b, c] v = a * v 1 + b * v 2 + c * v 3 := by
  rw [minkowskiDot_def, Fin.sum_univ_four]; simp
private lemma minkowskiNormSq_spatial (a b c : ℝ) :
    minkowskiNormSq ![0, a, b, c] = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [minkowskiNormSq_def, minkowskiDot_spatial]; simp; ring
/-- In 4-dimensional Minkowski spacetime, any two vectors admit a strictly spacelike orthogonal
vector. -/
theorem exists_spatial_orth_spacetime (x p : Spacetime) :
    ∃ n : Spacetime, minkowskiDot n x = 0 ∧ minkowskiDot n p = 0 ∧ 0 < minkowskiNormSq n := by
  by_cases hc : x 2 * p 3 - x 3 * p 2 ≠ 0 ∨ x 3 * p 1 - x 1 * p 3 ≠ 0 ∨ x 1 * p 2 - x 2 * p 1 ≠ 0
  · refine ⟨![0, x 2 * p 3 - x 3 * p 2, x 3 * p 1 - x 1 * p 3, x 1 * p 2 - x 2 * p 1],
      by rw [minkowskiDot_spatial]; ring, by rw [minkowskiDot_spatial]; ring, ?_⟩
    rw [minkowskiNormSq_spatial]; rcases hc with h | h | h <;> positivity
  · push Not at hc; rcases hc with ⟨_, _, hc3⟩
    by_cases hx1 : x 1 ≠ 0
    · refine ⟨![0, -x 2, x 1, 0], by rw [minkowskiDot_spatial]; ring, by
          rw [minkowskiDot_spatial]; exact mul_left_cancel₀ hx1 (by linear_combination x 1 * hc3),
        by rw [minkowskiNormSq_spatial]; positivity⟩
    · push Not at hx1; by_cases hp1 : p 1 ≠ 0
      · have hx2 : x 2 = 0 := mul_right_cancel₀ hp1 (by linear_combination -hc3 + p 2 * hx1)
        refine ⟨![0, -p 2, p 1, 0], by rw [minkowskiDot_spatial, hx1, hx2]; ring,
          by rw [minkowskiDot_spatial]; ring, by rw [minkowskiNormSq_spatial]; positivity⟩
      · push Not at hp1; refine ⟨![0, 1, 0, 0], by rw [minkowskiDot_spatial, hx1]; ring,
          by rw [minkowskiDot_spatial, hp1]; ring, by rw [minkowskiNormSq_spatial]; norm_num⟩
/-- Two spacetime vectors are linearly independent iff some component of `lorentzTensor` is
nonzero. -/
theorem linearIndependent_iff_exists_lorentzTensor_ne_zero (x p : Spacetime) :
    LinearIndependent ℝ ![x, p] ↔ ∃ μ ν : Fin 4, lorentzTensor x p μ ν ≠ 0 := by
  rw [Fintype.linearIndependent_iff]; constructor
  · intro hli; by_contra h0; push Not at h0
    have hx : x ≠ 0 := fun hx0 ↦ by
      have h1 := hli ![1, 0] (by simp [Fin.sum_univ_two, hx0]) 0; norm_num at h1
    rcases Function.ne_iff.mp hx with ⟨μ₀, hμ₀⟩
    refine hμ₀ (hli ![-p μ₀, x μ₀] (by
      ext ν; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have h := h0 μ₀ ν; rw [lorentzTensor_def] at h; linarith) 1)
  · rintro ⟨μ, ν, hD⟩ g hg i
    have hμ : g 0 * x μ + g 1 * p μ = 0 := by
      simpa [Fin.sum_univ_two, smul_eq_mul] using congrFun hg μ
    have hν : g 0 * x ν + g 1 * p ν = 0 := by
      simpa [Fin.sum_univ_two, smul_eq_mul] using congrFun hg ν
    rw [lorentzTensor_def] at hD; fin_cases i
    · change g 0 = 0; exact mul_right_cancel₀ hD (by linear_combination p ν * hμ - p μ * hν)
    · change g 1 = 0; exact mul_right_cancel₀ hD (by linear_combination x μ * hν - x ν * hμ)
/-- Linear independence of the five rank-2 tensors `η_{μν}`, `x_μ x_ν`, `p_μ p_ν`, `x_μ p_ν`, and
`x_ν p_μ` in 4-dimensional Minkowski spacetime whenever `x` and `p` are linearly independent. -/
theorem five_tensor_eq_zero_of_linearIndependent {x p : Spacetime}
    (hli : LinearIndependent ℝ ![x, p]) {c₀ c₁ c₂ c₃ c₄ : ℝ}
    (hT : ∀ μ ν : Fin 4, c₀ * minkowskiMetric μ ν + c₁ * (x μ * x ν) + c₂ * (p μ * p ν) +
      c₃ * (x μ * p ν) + c₄ * (x ν * p μ) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
  rcases exists_spatial_orth_spacetime x p with ⟨n, hnx, hnp, hnn⟩
  have hc₀ : c₀ = 0 := by
    have hsum : (∑ μ : Fin 4, ∑ ν : Fin 4, (minkowskiSign μ * n μ) * (minkowskiSign ν * n ν) *
        (c₀ * minkowskiMetric μ ν + c₁ * (x μ * x ν) + c₂ * (p μ * p ν) +
          c₃ * (x μ * p ν) + c₄ * (x ν * p μ))) = 0 := by simp [hT]
    have hC : (∑ μ : Fin 4, ∑ ν : Fin 4, (minkowskiSign μ * n μ) * (minkowskiSign ν * n ν) *
          (c₀ * minkowskiMetric μ ν + c₁ * (x μ * x ν) + c₂ * (p μ * p ν) +
            c₃ * (x μ * p ν) + c₄ * (x ν * p μ))) = c₀ * minkowskiNormSq n +
        c₁ * (minkowskiDot n x * minkowskiDot n x) + c₂ * (minkowskiDot n p * minkowskiDot n p) +
        c₃ * (minkowskiDot n x * minkowskiDot n p) +
        c₄ * (minkowskiDot n p * minkowskiDot n x) := by
      rw [minkowskiNormSq_def, minkowskiDot_def, minkowskiDot_def, minkowskiDot_def]
      simp [Fin.sum_univ_four, minkowskiMetric_def]; ring
    rw [hC, hnx, hnp] at hsum; exact mul_right_cancel₀ hnn.ne' (by linarith)
  rcases (linearIndependent_iff_exists_lorentzTensor_ne_zero x p).mp hli with ⟨μ, ν, hD⟩
  have hD2 : (x μ * p ν - x ν * p μ) ^ 2 ≠ 0 := by
    rw [← lorentzTensor_def]; exact pow_ne_zero 2 hD
  have h00 := hT μ μ; have h01 := hT μ ν; have h10 := hT ν μ; have h11 := hT ν ν
  rw [hc₀, zero_mul, zero_add] at h00 h01 h10 h11
  exact ⟨hc₀,
    mul_right_cancel₀ hD2 (by
      linear_combination p ν ^ 2 * h00 - p ν * p μ * h01 - p μ * p ν * h10 + p μ ^ 2 * h11),
    mul_right_cancel₀ hD2 (by
      linear_combination x ν ^ 2 * h00 - x ν * x μ * h01 - x μ * x ν * h10 + x μ ^ 2 * h11),
    mul_right_cancel₀ hD2 (by
      linear_combination -p ν * x ν * h00 + p ν * x μ * h01 + p μ * x ν * h10 - p μ * x μ * h11),
    mul_right_cancel₀ hD2 (by
      linear_combination -x ν * p ν * h00 + x ν * p μ * h01 + x μ * p ν * h10 - x μ * p μ * h11)⟩
/-- Pointwise equivalence between the generalized TSR Poisson relations on the ansatz and the
seven master PDEs at any phase-space point where `x` and `p` are linearly independent. -/
theorem ansatz_isTSRPdeAt_iff {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) {w : PhaseSpace}
    (hli : LinearIndependent ℝ ![w.1, w.2]) {f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (phaseInvMap α β w))
    (hg : DifferentiableAt ℝ g (phaseInvMap α β w))
    (hfT : DifferentiableAt ℝ fTilde (phaseInvMap α β w))
    (hgT : DifferentiableAt ℝ gTilde (phaseInvMap α β w)) (φ₁Val φ₂Val : ℝ) :
    ((∀ μ ν, pointwisePoisson (ansatzX α β f g μ) (ansatzX α β f g ν) w =
        β ^ 2 * lorentzTensor w.1 w.2 μ ν) ∧
      (∀ μ ν, pointwisePoisson (ansatzP α β fTilde gTilde μ) (ansatzP α β fTilde gTilde ν) w =
        α ^ 2 * lorentzTensor w.1 w.2 μ ν) ∧
      (∀ μ ν, pointwisePoisson (ansatzX α β f g μ) (ansatzP α β fTilde gTilde ν) w =
        minkowskiMetric μ ν * φ₁Val +
          (α * ansatzX α β f g μ w + β * ansatzP α β fTilde gTilde μ w) *
            (α * ansatzX α β f g ν w + β * ansatzP α β fTilde gTilde ν w) * φ₂Val -
          α * β * lorentzTensor w.1 w.2 μ ν)) ↔
      IsTSRPdeAt f g fTilde gTilde φ₁Val φ₂Val (phaseInvMap α β w) := by
  rw [isTSRPdeAt_def, tsrPde1_iff, tsrPde2_iff, tsrPde3_iff, tsrPde4_iff, tsrPde5_iff,
    tsrPde6_iff, tsrPde7_iff]; constructor
  · rintro ⟨hxx, hpp, hxp⟩
    rcases (linearIndependent_iff_exists_lorentzTensor_ne_zero w.1 w.2).mp hli with ⟨μ₀, ν₀, hM₀⟩
    have h1 : tsrPde1LHS f g (phaseInvMap α β w) = 1 := by
      have h := hxx μ₀ ν₀; rw [pointwisePoisson_ansatzX_ansatzX hα hf hg] at h
      exact mul_right_cancel₀ hM₀ (mul_left_cancel₀ (pow_ne_zero 2 hβ) (by linarith))
    have h2 : tsrPde2LHS fTilde gTilde (phaseInvMap α β w) = 1 := by
      have h := hpp μ₀ ν₀; rw [pointwisePoisson_ansatzP_ansatzP hβ hfT hgT] at h
      exact mul_right_cancel₀ hM₀ (mul_left_cancel₀ (pow_ne_zero 2 hα) (by linarith))
    let q := phaseInvMap α β w
    have h5T : ∀ μ ν : Fin 4,
        (tsrPde3LHS f g fTilde gTilde q - φ₁Val) * minkowskiMetric μ ν +
          (α ^ 2 * (tsrPde4LHS f g fTilde gTilde q - (f q + gTilde q) ^ 2 * φ₂Val)) *
            (w.1 μ * w.1 ν) +
          (β ^ 2 * (tsrPde5LHS f g fTilde gTilde q - (fTilde q + g q) ^ 2 * φ₂Val)) *
            (w.2 μ * w.2 ν) +
          (α * β * (tsrPde6LHS f g fTilde gTilde q -
              ((f q + gTilde q) * (fTilde q + g q) * φ₂Val - 1))) * (w.1 μ * w.2 ν) +
          (α * β * (tsrPde7LHS f g fTilde gTilde q -
              ((f q + gTilde q) * (fTilde q + g q) * φ₂Val + 1))) * (w.1 ν * w.2 μ) = 0 := by
      intro μ ν; have h := hxp μ ν
      rw [pointwisePoisson_ansatzX_ansatzP hα hβ hf hg hfT hgT, ansatz_linearCombo_eq hα hβ,
        ansatz_linearCombo_eq hα hβ, lorentzTensor_def] at h; dsimp only [q]; linarith
    rcases five_tensor_eq_zero_of_linearIndependent hli h5T with ⟨hc₀, hc₁, hc₂, hc₃, hc₄⟩
    have hαβ : α * β ≠ 0 := mul_ne_zero hα hβ
    exact ⟨h1, h2, sub_eq_zero.mp hc₀,
      sub_eq_zero.mp (mul_left_cancel₀ (pow_ne_zero 2 hα) (by linarith)),
      sub_eq_zero.mp (mul_left_cancel₀ (pow_ne_zero 2 hβ) (by linarith)),
      sub_eq_zero.mp (mul_left_cancel₀ hαβ (by linarith)),
      sub_eq_zero.mp (mul_left_cancel₀ hαβ (by linarith))⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨fun μ ν ↦ by rw [pointwisePoisson_ansatzX_ansatzX hα hf hg, h1, mul_one],
      fun μ ν ↦ by rw [pointwisePoisson_ansatzP_ansatzP hβ hfT hgT, h2, mul_one], fun μ ν ↦ ?_⟩
    rw [pointwisePoisson_ansatzX_ansatzP hα hβ hf hg hfT hgT, h3, h4, h5, h6, h7,
      ansatz_linearCombo_eq hα hβ, ansatz_linearCombo_eq hα hβ, lorentzTensor_def]; ring
/-- Every spacelike invariant triple `(u, v, z)` with `0 < v` and `0 < u * v - z ^ 2` is realized
by a linearly independent phase-space point `(x, p)`. -/
theorem exists_linearIndependent_phaseInvMap_of_pos {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {u v z : ℝ} (hv : 0 < v) (hΔ : 0 < u * v - z ^ 2) :
    ∃ w : PhaseSpace, phaseInvMap α β w = (u, v, z) ∧ LinearIndependent ℝ ![w.1, w.2] := by
  let sv := Real.sqrt v; let sΔ := Real.sqrt (u * v - z ^ 2)
  have hsv : sv ≠ 0 := (Real.sqrt_pos.mpr hv).ne'; have hsΔ : sΔ ≠ 0 := (Real.sqrt_pos.mpr hΔ).ne'
  refine ⟨(![0, sv / α, 0, 0], ![0, z / (β * sv), sΔ / (β * sv), 0]), ?_, ?_⟩
  · rw [phaseInvMap_def, phaseU_def, phaseV_def, phaseZ_def, minkowskiNormSq_spatial,
      minkowskiNormSq_spatial, minkowskiDot_spatial]
    ext <;> dsimp <;> field_simp
    · rw [Real.sq_sqrt hv.le, Real.sq_sqrt hΔ.le]; ring
    · rw [Real.sq_sqrt hv.le]; ring
    · ring
  · rw [linearIndependent_iff_exists_lorentzTensor_ne_zero]; refine ⟨1, 2, ?_⟩
    rw [lorentzTensor_def]; simp only [Matrix.cons_val_one]
    change sv / α * (sΔ / (β * sv)) - 0 * (z / (β * sv)) ≠ 0
    rw [zero_mul, sub_zero, show sv / α * (sΔ / (β * sv)) = sΔ / (α * β) by field_simp]
    exact div_ne_zero hsΔ (mul_ne_zero hα hβ)
/-- Every Lorentzian invariant triple `(u, v, z)` with `0 < v` and `u * v - z ^ 2 < 0` is realized
by a linearly independent phase-space point `(x, p)`. -/
theorem exists_linearIndependent_phaseInvMap_of_neg {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {u v z : ℝ} (hv : 0 < v) (hΔ : u * v - z ^ 2 < 0) :
    ∃ w : PhaseSpace, phaseInvMap α β w = (u, v, z) ∧ LinearIndependent ℝ ![w.1, w.2] := by
  let sv := Real.sqrt v; let sΔ := Real.sqrt (z ^ 2 - u * v)
  have hpos : 0 < z ^ 2 - u * v := by linarith
  have hsv : sv ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hsΔ : sΔ ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨(![0, sv / α, 0, 0], ![sΔ / (β * sv), z / (β * sv), 0, 0]), ?_, ?_⟩
  · rw [phaseInvMap_def, phaseU_def, phaseV_def, phaseZ_def, minkowskiNormSq_spatial,
      minkowskiDot_spatial, minkowskiNormSq_def, minkowskiDot_def, Fin.sum_univ_four]
    ext
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        minkowskiSign_zero, minkowskiSign_one, minkowskiSign_two, minkowskiSign_three]
      field_simp; rw [Real.sq_sqrt hv.le, Real.sq_sqrt hpos.le]; ring
    · dsimp; field_simp; rw [Real.sq_sqrt hv.le]; ring
    · dsimp; field_simp; ring
  · rw [linearIndependent_iff_exists_lorentzTensor_ne_zero]; refine ⟨1, 0, ?_⟩
    rw [lorentzTensor_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [zero_mul, sub_zero, show sv / α * (sΔ / (β * sv)) = sΔ / (α * β) by field_simp]
    exact div_ne_zero hsΔ (mul_ne_zero hα hβ)

/-! #### Partial-Derivative Value Lemmas on `ℝ × ℝ × ℝ` -/

private def projUCLM : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def projVCLM : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def projZCLM : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private lemma partials_const (c : ℝ) (q : ℝ × ℝ × ℝ) :
    du (fun _ ↦ c) q = 0 ∧ dv (fun _ ↦ c) q = 0 ∧ dz (fun _ ↦ c) q = 0 := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) c q).fderiv
  exact ⟨by rw [du_def, h]; rfl, by rw [dv_def, h]; rfl, by rw [dz_def, h]; rfl⟩
private lemma partials_comp_proj (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) {φ : ℝ → ℝ} {d : ℝ} {q : ℝ × ℝ × ℝ}
    (hφ : HasDerivAt φ d (L q)) :
    du (fun r ↦ φ (L r)) q = d * L (1, 0, 0) ∧
    dv (fun r ↦ φ (L r)) q = d * L (0, 1, 0) ∧
    dz (fun r ↦ φ (L r)) q = d * L (0, 0, 1) := by
  have h : HasFDerivAt (fun r ↦ φ (L r)) (d • L) q := hφ.comp_hasFDerivAt q L.hasFDerivAt
  exact ⟨by rw [du_def, h.fderiv]; simp [smul_eq_mul],
    by rw [dv_def, h.fderiv]; simp [smul_eq_mul],
    by rw [dz_def, h.fderiv]; simp [smul_eq_mul]⟩
private lemma partials_z_mul_comp_proj (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) {φ : ℝ → ℝ} {d : ℝ}
    {q : ℝ × ℝ × ℝ} (hφ : HasDerivAt φ d (L q)) :
    du (fun r ↦ r.2.2 * φ (L r)) q = q.2.2 * (d * L (1, 0, 0)) ∧
    dv (fun r ↦ r.2.2 * φ (L r)) q = q.2.2 * (d * L (0, 1, 0)) ∧
    dz (fun r ↦ r.2.2 * φ (L r)) q = q.2.2 * (d * L (0, 0, 1)) + φ (L q) := by
  have h : HasFDerivAt (fun r ↦ r.2.2 * φ (L r))
      (projZCLM q • (d • L) + φ (L q) • projZCLM) q :=
    projZCLM.hasFDerivAt.mul (hφ.comp_hasFDerivAt q L.hasFDerivAt)
  exact ⟨by rw [du_def, h.fderiv]; simp [projZCLM, smul_eq_mul],
    by rw [dv_def, h.fderiv]; simp [projZCLM, smul_eq_mul],
    by rw [dz_def, h.fderiv]; simp [projZCLM, smul_eq_mul]⟩
private lemma partials_comp_u {φ : ℝ → ℝ} {d : ℝ} {q : ℝ × ℝ × ℝ} (hφ : HasDerivAt φ d q.1) :
    du (fun r : ℝ × ℝ × ℝ ↦ φ r.1) q = d ∧
    dv (fun r : ℝ × ℝ × ℝ ↦ φ r.1) q = 0 ∧ dz (fun r : ℝ × ℝ × ℝ ↦ φ r.1) q = 0 := by
  simpa [projUCLM] using partials_comp_proj projUCLM hφ
private lemma partials_z_mul_comp_u {φ : ℝ → ℝ} {d : ℝ} {q : ℝ × ℝ × ℝ}
    (hφ : HasDerivAt φ d q.1) : du (fun r : ℝ × ℝ × ℝ ↦ r.2.2 * φ r.1) q = q.2.2 * d ∧
    dv (fun r : ℝ × ℝ × ℝ ↦ r.2.2 * φ r.1) q = 0 ∧
    dz (fun r : ℝ × ℝ × ℝ ↦ r.2.2 * φ r.1) q = φ q.1 := by
  simpa [projUCLM] using partials_z_mul_comp_proj projUCLM hφ
private lemma partials_comp_v {φ : ℝ → ℝ} {d : ℝ} {q : ℝ × ℝ × ℝ} (hφ : HasDerivAt φ d q.2.1) :
    du (fun r : ℝ × ℝ × ℝ ↦ φ r.2.1) q = 0 ∧
    dv (fun r : ℝ × ℝ × ℝ ↦ φ r.2.1) q = d ∧ dz (fun r : ℝ × ℝ × ℝ ↦ φ r.2.1) q = 0 := by
  simpa [projVCLM] using partials_comp_proj projVCLM hφ
private lemma partials_z_mul_comp_v {φ : ℝ → ℝ} {d : ℝ} {q : ℝ × ℝ × ℝ}
    (hφ : HasDerivAt φ d q.2.1) : du (fun r : ℝ × ℝ × ℝ ↦ r.2.2 * φ r.2.1) q = 0 ∧
    dv (fun r : ℝ × ℝ × ℝ ↦ r.2.2 * φ r.2.1) q = q.2.2 * d ∧
    dz (fun r : ℝ × ℝ × ℝ ↦ r.2.2 * φ r.2.1) q = φ q.2.1 := by
  simpa [projVCLM] using partials_z_mul_comp_proj projVCLM hφ

private def erratumF (q : ℝ × ℝ × ℝ) : ℝ := 1 + q.1
private def erratumG (q : ℝ × ℝ × ℝ) : ℝ := q.2.2 * ((3 + 2 * q.1) / (1 - q.1))
private def erratumFTilde (q : ℝ × ℝ × ℝ) : ℝ := 1 - q.2.2 * ((3 + 2 * q.1) / (1 - q.1))
private def erratumGTilde (q : ℝ × ℝ × ℝ) : ℝ := -(1 + q.1)
private lemma erratum_partials {q : ℝ × ℝ × ℝ} (hq : q.1 < 1) :
    du erratumF q = 1 ∧ dv erratumF q = 0 ∧ dz erratumF q = 0 ∧
    du erratumGTilde q = -1 ∧ dv erratumGTilde q = 0 ∧ dz erratumGTilde q = 0 ∧
    du erratumG q = q.2.2 * (5 / (1 - q.1) ^ 2) ∧ dv erratumG q = 0 ∧
    dz erratumG q = (3 + 2 * q.1) / (1 - q.1) ∧
    du erratumFTilde q = -(q.2.2 * (5 / (1 - q.1) ^ 2)) ∧ dv erratumFTilde q = 0 ∧
    dz erratumFTilde q = -((3 + 2 * q.1) / (1 - q.1)) := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 q.1 := by
    simpa using (hasDerivAt_id q.1).const_add 1
  have hd2 : HasDerivAt (fun t : ℝ ↦ (3 + 2 * t) / (1 - t)) (5 / (1 - q.1) ^ 2) q.1 :=
    ((by simpa using ((hasDerivAt_id q.1).const_mul 2).const_add 3 :
        HasDerivAt (fun t : ℝ ↦ 3 + 2 * t) 2 q.1).div
      (by simpa using (hasDerivAt_id q.1).const_sub 1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) q.1)
      (sub_ne_zero.mpr hq.ne')).congr_deriv (by ring)
  rcases partials_comp_u hd1 with ⟨hduF, hdvF, hdzF⟩
  rcases partials_z_mul_comp_u hd2 with ⟨hduG, hdvG, hdzG⟩
  rcases partials_comp_u hd1.neg with ⟨hduGT, hdvGT, hdzGT⟩
  have hsubG : HasFDerivAt erratumFTilde (0 - fderiv ℝ erratumG q) q :=
    (hasFDerivAt_const (𝕜 := ℝ) 1 q).sub
      (projZCLM.hasFDerivAt.mul
        (hd2.comp_hasFDerivAt q projUCLM.hasFDerivAt)).differentiableAt.hasFDerivAt
  refine ⟨hduF, hdvF, hdzF, hduGT, hdvGT, hdzGT, hduG, hdvG, hdzG,
    by rw [du_def, hsubG.fderiv]; simp [← du_def, show du erratumG q = _ from hduG],
    by rw [dv_def, hsubG.fderiv]; simp [← dv_def, show dv erratumG q = 0 from hdvG],
    by rw [dz_def, hsubG.fderiv]; simp [← dz_def, show dz erratumG q = _ from hdzG]⟩
private lemma erratum_isTSRPdeAt {q : ℝ × ℝ × ℝ} (hq : q.1 < 1) :
    IsTSRPdeAt erratumF erratumG erratumFTilde erratumGTilde
      (1 + q.1) ((3 + 2 * q.1) / (1 - q.1)) q := by
  have hu : 1 - q.1 ≠ 0 := sub_ne_zero.mpr hq.ne'
  rcases erratum_partials hq with
    ⟨hdu_f, hdv_f, hdz_f, hdu_gT, hdv_gT, hdz_gT, hdu_g, hdv_g, hdz_g, hdu_fT, hdv_fT, hdz_fT⟩
  rw [isTSRPdeAt_def, tsrPde1_iff, tsrPde2_iff, tsrPde3_iff, tsrPde4_iff, tsrPde5_iff,
    tsrPde6_iff, tsrPde7_iff, tsrPde1LHS_eq, tsrPde2LHS_eq, tsrPde3LHS_eq, tsrPde4LHS_eq,
    tsrPde5LHS_eq, tsrPde6LHS_eq, tsrPde7LHS_eq]
  simp only [invBracket0_def, hdu_f, hdv_f, hdz_f, hdu_g, hdv_g, hdz_g, hdu_fT, hdv_fT, hdz_fT,
    hdu_gT, hdv_gT, hdz_gT]
  dsimp only [erratumF, erratumG, erratumFTilde, erratumGTilde]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
/-- Counterexample refuting `tsrPde5Paper` on a genuine smooth TSR Poisson realization: on the
nonempty open phase-space domain `{w | phaseU 1 w < 1}`, `(f, g, f̃, g̃)` with `f = 1 + u`,
`g = z (3 + 2u) / (1 - u)`, `f̃ = 1 - g`, `g̃ = -f` forms a smooth `IsTSRPoissonAlgebra`
realization, yet `tsrPde5Paper` fails at `w₀ = (![0, 1, 0, 0], ![1, 1, 0, 0])`. -/
theorem tsrPde5Paper_false_on_realization :
    let Ω : Set PhaseSpace := {w | phaseU 1 w < 1}
    let U₃ : Set (ℝ × ℝ × ℝ) := {q | q.1 < 1}
    let w₀ : PhaseSpace := (![0, 1, 0, 0], ![1, 1, 0, 0])
    let f : ℝ × ℝ × ℝ → ℝ := fun q ↦ 1 + q.1
    let g : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2 * ((3 + 2 * q.1) / (1 - q.1))
    let fT : ℝ × ℝ × ℝ → ℝ := fun q ↦ 1 - q.2.2 * ((3 + 2 * q.1) / (1 - q.1))
    let gT : ℝ × ℝ × ℝ → ℝ := fun q ↦ -(1 + q.1)
    ∃ (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ⊤ f U₃) (hg : ContDiffOn ℝ ⊤ g U₃)
      (hfT : ContDiffOn ℝ ⊤ fT U₃) (hgT : ContDiffOn ℝ ⊤ gT U₃) (Φ₁ Φ₂ : SmoothPhaseFun Ω),
      w₀ ∈ Ω ∧
      Φ₂ w₀ = (3 + 2 * (phaseInvMap 1 1 w₀).1) / (1 - (phaseInvMap 1 1 w₀).1) ∧
      IsTSRPoissonAlgebra (canonicalPoissonBracket Ω hΩ) 1 1
        (ansatzXFun Ω 1 1 (fun _ hw ↦ hw) hf hg)
        (ansatzPFun Ω 1 1 (fun _ hw ↦ hw) hfT hgT) (lorentzPhaseGen Ω) Φ₁ Φ₂ ∧
      ¬ tsrPde5Paper f g fT gT (Φ₂ w₀) (phaseInvMap 1 1 w₀) := by
  intro Ω U₃ w₀ f g fT gT
  have hΩ : IsOpen Ω := isOpen_lt (contDiff_phaseU 1).continuous continuous_const
  have hU₃ : IsOpen U₃ := isOpen_lt continuous_fst continuous_const
  have hRat : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ (3 + 2 * q.1) / (1 - q.1)) U₃ :=
    (contDiffOn_const.add (contDiffOn_const.mul contDiff_fst.contDiffOn)).div
      (contDiffOn_const.sub contDiff_fst.contDiffOn) fun q hq ↦
        sub_ne_zero.mpr (show q.1 < 1 from hq).ne'
  have hf : ContDiffOn ℝ ⊤ erratumF U₃ := contDiffOn_const.add contDiff_fst.contDiffOn
  have hg : ContDiffOn ℝ ⊤ erratumG U₃ := (contDiff_snd.comp contDiff_snd).contDiffOn.mul hRat
  have hfT : ContDiffOn ℝ ⊤ erratumFTilde U₃ := contDiffOn_const.sub hg
  have hgT : ContDiffOn ℝ ⊤ erratumGTilde U₃ := hf.neg
  have hΦ₁ : ContDiffOn ℝ ⊤ (fun w : PhaseSpace ↦ 1 + phaseU 1 w) Ω :=
    contDiffOn_const.add (contDiff_phaseU 1).contDiffOn
  have hΦ₂ : ContDiffOn ℝ ⊤ (fun w : PhaseSpace ↦ (3 + 2 * phaseU 1 w) / (1 - phaseU 1 w)) Ω :=
    hRat.comp (contDiff_phaseInvMap 1 1).contDiffOn (fun _ hw ↦ hw)
  have hw₀U : phaseU 1 w₀ = 0 := by
    rw [phaseU_def, minkowskiNormSq_def, minkowskiDot_def, Fin.sum_univ_four]; simp [w₀]
  have hw₀ : w₀ ∈ Ω := by change phaseU 1 w₀ < 1; rw [hw₀U]; norm_num
  have hq₀ : phaseInvMap 1 1 w₀ = (0, 1, 1) := by
    rw [phaseInvMap_def, hw₀U, phaseV_def, phaseZ_def, minkowskiNormSq_spatial,
      minkowskiDot_spatial]; ext <;> simp [w₀]
  refine ⟨hΩ, hf, hg, hfT, hgT, SmoothPhaseFun.ofContDiffOn _ hΦ₁,
    SmoothPhaseFun.ofContDiffOn _ hΦ₂, hw₀, SmoothPhaseFun.ofContDiffOn_apply_of_mem hΦ₂ hw₀,
    ansatz_isTSRPoissonAlgebra hΩ hU₃ one_ne_zero one_ne_zero (fun _ hw ↦ hw) hf hg hfT hgT _ _
      (fun w hw ↦ by
        rw [SmoothPhaseFun.ofContDiffOn_apply_of_mem hΦ₁ hw,
          SmoothPhaseFun.ofContDiffOn_apply_of_mem hΦ₂ hw]
        exact erratum_isTSRPdeAt hw), ?_⟩
  rcases erratum_partials (q := ((0 : ℝ), (1 : ℝ), (1 : ℝ))) (by norm_num) with
    ⟨_, _, _, _, _, _, hdu_g, hdv_g, hdz_g, hdu_fT, hdv_fT, hdz_fT⟩
  change ¬ tsrPde5Paper erratumF erratumG erratumFTilde erratumGTilde _ (phaseInvMap 1 1 w₀)
  rw [SmoothPhaseFun.ofContDiffOn_apply_of_mem hΦ₂ hw₀, hw₀U, hq₀, tsrPde5Paper_iff,
    tsrPde5PaperLHS_eq, invBracket0_def, hdu_fT, hdv_fT, hdz_fT, hdu_g, hdv_g, hdz_g]
  dsimp only [erratumF, erratumG, erratumFTilde, erratumGTilde]; norm_num
end MasterPDESufficiencyAndNecessity

/-! ### Coordinate-Swap Symmetries and Snyder Poisson Limits -/

section SymmetriesAndSnyderLimits
/-- Coordinate swap `(swapUV F)(u, v, z) = F(v, u, z)` interchanging `u` and `v`. -/
def swapUV (F : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := F (q.2.1, q.1, q.2.2)
/-- Definitional unfolding of `swapUV`. -/
theorem swapUV_def (F : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : swapUV F q = F (q.2.1, q.1, q.2.2) := by
  rfl
/-- Pointwise evaluation of `swapUV`. -/
@[simp, grind =]
theorem swapUV_apply (F : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    swapUV F q = F (q.2.1, q.1, q.2.2) := by rfl
private def swapPtCLM : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := projVCLM.prod (projUCLM.prod projZCLM)
private lemma hasFDerivAt_swapUV {F : ℝ × ℝ × ℝ → ℝ} {u v z : ℝ}
    (hF : DifferentiableAt ℝ F (v, u, z)) :
    HasFDerivAt (swapUV F) ((fderiv ℝ F (v, u, z)).comp swapPtCLM) (u, v, z) :=
  hF.hasFDerivAt.comp (u, v, z) swapPtCLM.hasFDerivAt
section SwapUVSymmetry
variable {f g fTilde gTilde : ℝ × ℝ × ℝ → ℝ} {u v z : ℝ}
/-- Partial derivative `du` under `swapUV`. -/
theorem du_swapUV (hf : DifferentiableAt ℝ f (v, u, z)) :
    du (swapUV f) (u, v, z) = dv f (v, u, z) := by
  rw [du_def, (hasFDerivAt_swapUV hf).fderiv]; rfl
/-- Partial derivative `dv` under `swapUV`. -/
theorem dv_swapUV (hf : DifferentiableAt ℝ f (v, u, z)) :
    dv (swapUV f) (u, v, z) = du f (v, u, z) := by
  rw [dv_def, (hasFDerivAt_swapUV hf).fderiv]; rfl
/-- Partial derivative `dz` under `swapUV`. -/
theorem dz_swapUV (hf : DifferentiableAt ℝ f (v, u, z)) :
    dz (swapUV f) (u, v, z) = dz f (v, u, z) := by
  rw [dz_def, (hasFDerivAt_swapUV hf).fderiv]; rfl
/-- Sign reversal of `invBracket0` under `swapUV`. -/
theorem invBracket0_swapUV (hf : DifferentiableAt ℝ f (v, u, z))
    (hg : DifferentiableAt ℝ g (v, u, z)) :
    invBracket0 (swapUV f) (swapUV g) (u, v, z) = -invBracket0 f g (v, u, z) := by
  rw [invBracket0_def, invBracket0_def, du_swapUV hf, dv_swapUV hf, dz_swapUV hf,
    du_swapUV hg, dv_swapUV hg, dz_swapUV hg]; ring
/-- Invariance of `tsrPde1` under `(f, g) ↦ (swapUV g, swapUV f)`. -/
theorem tsrPde1_swap (hf : DifferentiableAt ℝ f (v, u, z)) (hg : DifferentiableAt ℝ g (v, u, z)) :
    tsrPde1 (swapUV g) (swapUV f) (u, v, z) ↔ tsrPde1 f g (v, u, z) := by
  simp only [tsrPde1_iff, tsrPde1LHS_eq, invBracket0_swapUV hg hf, du_swapUV hg, dv_swapUV hf,
    dz_swapUV hg, dz_swapUV hf, invBracket0_skew g f, swapUV_apply]
  constructor <;> intro h <;> linarith
/-- Invariance of `tsrPde2` under `(f̃, g̃) ↦ (swapUV g̃, swapUV f̃)`. -/
theorem tsrPde2_swap (hfT : DifferentiableAt ℝ fTilde (v, u, z))
    (hgT : DifferentiableAt ℝ gTilde (v, u, z)) :
    tsrPde2 (swapUV gTilde) (swapUV fTilde) (u, v, z) ↔ tsrPde2 fTilde gTilde (v, u, z) := by
  simp only [tsrPde2_iff, tsrPde2LHS_eq, invBracket0_swapUV hgT hfT, dv_swapUV hgT, du_swapUV hfT,
    dz_swapUV hgT, dz_swapUV hfT, invBracket0_skew gTilde fTilde, swapUV_apply]
  constructor <;> intro h <;> linarith
/-- Equivalence between `tsrPde1` and `tsrPde2` under `(f, g) = (swapUV f̃, swapUV g̃)`. -/
theorem tsrPde1_iff_tsrPde2_swap (hfT : DifferentiableAt ℝ fTilde (v, u, z))
    (hgT : DifferentiableAt ℝ gTilde (v, u, z)) :
    tsrPde1 (swapUV fTilde) (swapUV gTilde) (u, v, z) ↔ tsrPde2 fTilde gTilde (v, u, z) := by
  simp only [tsrPde1_iff, tsrPde2_iff, tsrPde1LHS_eq, tsrPde2LHS_eq, invBracket0_swapUV hfT hgT,
    du_swapUV hfT, dv_swapUV hgT, dz_swapUV hfT, dz_swapUV hgT, swapUV_apply]
  constructor <;> intro h <;> linarith
/-- Sign-reversal symmetry of `tsrPde3LHS`, `tsrPde4LHS`↔`-tsrPde5LHS`, and
`tsrPde6LHS`↔`-tsrPde7LHS` under `(f, g, f̃, g̃) ↦ (swapUV g, swapUV f, swapUV g̃, swapUV f̃)`. -/
theorem tsrPde3_to_7LHS_swap (hf : DifferentiableAt ℝ f (v, u, z))
    (hg : DifferentiableAt ℝ g (v, u, z)) (hfT : DifferentiableAt ℝ fTilde (v, u, z))
    (hgT : DifferentiableAt ℝ gTilde (v, u, z)) :
    tsrPde3LHS (swapUV g) (swapUV f) (swapUV gTilde) (swapUV fTilde) (u, v, z) =
      -tsrPde3LHS f g fTilde gTilde (v, u, z) ∧
    tsrPde4LHS (swapUV g) (swapUV f) (swapUV gTilde) (swapUV fTilde) (u, v, z) =
      -tsrPde5LHS f g fTilde gTilde (v, u, z) ∧
    tsrPde5LHS (swapUV g) (swapUV f) (swapUV gTilde) (swapUV fTilde) (u, v, z) =
      -tsrPde4LHS f g fTilde gTilde (v, u, z) ∧
    tsrPde6LHS (swapUV g) (swapUV f) (swapUV gTilde) (swapUV fTilde) (u, v, z) =
      -tsrPde7LHS f g fTilde gTilde (v, u, z) ∧
    tsrPde7LHS (swapUV g) (swapUV f) (swapUV gTilde) (swapUV fTilde) (u, v, z) =
      -tsrPde6LHS f g fTilde gTilde (v, u, z) := by
  simp only [tsrPde3LHS_eq, tsrPde4LHS_eq, tsrPde5LHS_eq, tsrPde6LHS_eq, tsrPde7LHS_eq,
    invBracket0_swapUV hg hfT, invBracket0_swapUV hgT hf, invBracket0_swapUV hg hgT,
    invBracket0_swapUV hf hfT, du_swapUV hg, dv_swapUV hg, dz_swapUV hg, du_swapUV hf,
    dv_swapUV hf, dz_swapUV hf, du_swapUV hgT, dv_swapUV hgT, dz_swapUV hgT, du_swapUV hfT,
    dv_swapUV hfT, dz_swapUV hfT, invBracket0_skew g fTilde, invBracket0_skew gTilde f,
    swapUV_apply]; exact ⟨by ring, by ring, by ring, by ring, by ring⟩
end SwapUVSymmetry

/-- Deformed position `x̂_μ = x_μ φ₁(u) + β² (x · p) p_μ φ₂(u)` in the `α = 0` Snyder limit. -/
def snyderPoissonX (β : ℝ) (φ₁ φ₂ : ℝ → ℝ) (μ : Fin 4) (w : PhaseSpace) : ℝ :=
  w.1 μ * φ₁ (phaseU β w) + β ^ 2 * minkowskiDot w.1 w.2 * w.2 μ * φ₂ (phaseU β w)
/-- Definitional unfolding of `snyderPoissonX`. -/
theorem snyderPoissonX_def (β : ℝ) (φ₁ φ₂ : ℝ → ℝ) (μ : Fin 4) (w : PhaseSpace) :
    snyderPoissonX β φ₁ φ₂ μ w =
      w.1 μ * φ₁ (phaseU β w) + β ^ 2 * minkowskiDot w.1 w.2 * w.2 μ * φ₂ (phaseU β w) := by rfl
/-- For `α ≠ 0`, the ansatz `f = φ₁(u), g = z φ₂(u)` coincides with `snyderPoissonX`. -/
theorem ansatzX_primary_eq_snyderPoissonX {α : ℝ} (hα : α ≠ 0) (β : ℝ) (φ₁ φ₂ : ℝ → ℝ)
    (μ : Fin 4) (w : PhaseSpace) :
    ansatzX α β (fun q ↦ φ₁ q.1) (fun q ↦ q.2.2 * φ₂ q.1) μ w = snyderPoissonX β φ₁ φ₂ μ w := by
  rw [ansatzX_def, snyderPoissonX_def, phaseInvMap_def, phaseZ_def]; dsimp; field_simp
/-- Classical Snyder Poisson limit (`α = 0`): choosing `p̂_μ = p_μ` and `snyderPoissonX` yields a
smooth `IsTSRPoissonAlgebra` realization at `α = 0` whenever `φ₁, φ₂` satisfy the Jacobi ODE. -/
theorem snyderPoisson_isTSRPoissonAlgebra {Ω : Set PhaseSpace} (hΩ : IsOpen Ω) {I : Set ℝ}
    (hI : IsOpen I) (β : ℝ) (hMapsU : ∀ w ∈ Ω, phaseU β w ∈ I) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ContDiffOn ℝ ⊤ φ₁ I) (hφ₂ : ContDiffOn ℝ ⊤ φ₂ I)
    (hJac : ∀ u ∈ I, 1 + 2 * φ₁ u * deriv φ₁ u = (φ₁ u - 2 * u * deriv φ₁ u) * φ₂ u) :
    let U₃ : Set (ℝ × ℝ × ℝ) := {q | q.1 ∈ I}
    have hf : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ φ₁ q.1) U₃ :=
      hφ₁.comp contDiff_fst.contDiffOn (fun _ hq ↦ hq)
    have hg : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ q.2.2 * φ₂ q.1) U₃ :=
      (contDiff_snd.comp contDiff_snd).contDiffOn.mul
        (hφ₂.comp contDiff_fst.contDiffOn (fun _ hq ↦ hq))
    IsTSRPoissonAlgebra (canonicalPoissonBracket Ω hΩ) 0 β
      (ansatzXFun Ω 1 β hMapsU hf hg) (coordP Ω) (lorentzPhaseGen Ω)
      (SmoothPhaseFun.ofContDiffOn (φ₁ ∘ phaseU β)
        (hφ₁.comp (contDiff_phaseU β).contDiffOn hMapsU))
      (SmoothPhaseFun.ofContDiffOn (φ₂ ∘ phaseU β)
        (hφ₂.comp (contDiff_phaseU β).contDiffOn hMapsU)) := by
  intro U₃ hf hg; rw [isTSRPoissonAlgebra_def]
  have hU₃ : IsOpen U₃ := hI.preimage continuous_fst
  have hd : ∀ w ∈ Ω, DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ φ₁ q.1) (phaseInvMap 1 β w) ∧
      DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.2 * φ₂ q.1) (phaseInvMap 1 β w) := fun w hw ↦
    ⟨contDiffOn_diffAt hU₃ hf (hMapsU w hw), contDiffOn_diffAt hU₃ hg (hMapsU w hw)⟩
  have hM := fun μ ν (w : PhaseSpace) (hw : w ∈ Ω) ↦ lorentzPhaseGen_apply_of_mem μ ν hw
  have hX (μ) (w) (hw : w ∈ Ω) := ansatzXFun_apply_of_mem (α := 1) hMapsU hf hg μ hw
  have hP := fun μ (w : PhaseSpace) (hw : w ∈ Ω) ↦ coordP_apply_of_mem μ hw
  refine ⟨canonicalPoissonBracket_lorentzPhaseGen Ω hΩ,
    fun μ ν ρ ↦ canonicalPoissonBracket_eq_of_pointwise hΩ (hM μ ν) (hX ρ) fun w hw ↦ by
      rw [pointwisePoisson_lorentzTensor_ansatzX 1 β (hd w hw).1 (hd w hw).2]
      simp [ansatzXFun_apply_of_mem (α := 1) hMapsU hf hg _ hw],
    canonicalPoissonBracket_lorentzPhaseGen_coordP Ω hΩ,
    fun μ ν ↦ canonicalPoissonBracket_eq_of_pointwise hΩ (hX μ) (hX ν) fun w hw ↦ ?_,
    fun μ ν ↦ by rw [canonicalPoissonBracket_coordP_coordP, zero_pow two_ne_zero, zero_smul],
    fun μ ν ↦ canonicalPoissonBracket_eq_of_pointwise hΩ (hX μ) (hP ν) fun w hw ↦ ?_⟩
  · rcases partials_comp_u (q := phaseInvMap 1 β w)
      (contDiffOn_diffAt hI hφ₁ (hMapsU w hw)).hasDerivAt with ⟨hu1, hv1, hz1⟩
    rcases partials_z_mul_comp_u (q := phaseInvMap 1 β w)
      (contDiffOn_diffAt hI hφ₂ (hMapsU w hw)).hasDerivAt with ⟨hu2, hv2, hz2⟩
    rw [pointwisePoisson_ansatzX_ansatzX one_ne_zero (hd w hw).1 (hd w hw).2, tsrPde1LHS_eq,
      invBracket0_def, hu1, hv1, hz1, hu2, hv2, hz2, SmoothPhaseFun.smul_apply,
      lorentzPhaseGen_apply_of_mem μ ν hw, phaseInvMap_def]
    dsimp only; linear_combination -β ^ 2 * lorentzTensor w.1 w.2 μ ν * hJac _ (hMapsU w hw)
  · rcases partials_comp_u (q := phaseInvMap 1 β w)
      (contDiffOn_diffAt hI hφ₁ (hMapsU w hw)).hasDerivAt with ⟨hu1, hv1, hz1⟩
    rcases partials_z_mul_comp_u (q := phaseInvMap 1 β w)
      (contDiffOn_diffAt hI hφ₂ (hMapsU w hw)).hasDerivAt with ⟨_, hv2, hz2⟩
    rcases partials_const (1 : ℝ) (phaseInvMap 1 β w) with ⟨hu0, hv0, hz0⟩
    have hP1 : (fun y : PhaseSpace ↦ y.2 ν) =
        fun y ↦ y.2 ν * (fun _ ↦ (1 : ℝ)) (phaseInvMap 1 β y) := by ext y; simp
    have hdx := (diffAt_fst_coord μ w).fun_mul (diffAt_comp_phaseInvMap 1 β (hd w hw).1)
    have hdp := (diffAt_snd_coord μ w).fun_mul (diffAt_comp_phaseInvMap 1 β (hd w hw).2)
    rw [ansatzX_split 1 β _ _ μ, hP1, pointwisePoisson_add_left hdx (hdp.const_mul (β / 1)),
      pointwisePoisson_smul_left (β / 1) hdp,
      pointwisePoisson_xMul_pMul 1 β (hd w hw).1 (differentiableAt_const 1),
      pointwisePoisson_pMul_pMul 1 β (hd w hw).2 (differentiableAt_const 1),
      invBracket0_def, invBracket0_def, hu0, hv0, hz0, hu1, hv1, hz1, hv2, hz2]
    simp only [SmoothPhaseFun.sub_apply, SmoothPhaseFun.add_apply, SmoothPhaseFun.mul_apply,
      SmoothPhaseFun.smul_apply, SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw,
      coordP_apply_of_mem _ hw, Function.comp_apply, phaseInvMap_def]
    simp only [zero_mul, sub_zero, zero_add]; ring
/-- Deformed momentum `p̂_μ = p_μ φ₁(v) + α² (x · p) x_μ φ₂(v)` in the `β = 0` dual Snyder
limit. -/
def dualSnyderPoissonP (α : ℝ) (φ₁ φ₂ : ℝ → ℝ) (μ : Fin 4) (w : PhaseSpace) : ℝ :=
  w.2 μ * φ₁ (phaseV α w) + α ^ 2 * minkowskiDot w.1 w.2 * w.1 μ * φ₂ (phaseV α w)
/-- Definitional unfolding of `dualSnyderPoissonP`. -/
theorem dualSnyderPoissonP_def (α : ℝ) (φ₁ φ₂ : ℝ → ℝ) (μ : Fin 4) (w : PhaseSpace) :
    dualSnyderPoissonP α φ₁ φ₂ μ w =
      w.2 μ * φ₁ (phaseV α w) + α ^ 2 * minkowskiDot w.1 w.2 * w.1 μ * φ₂ (phaseV α w) := by rfl
/-- For `β ≠ 0`, the dual ansatz `f̃ = φ₁(v), g̃ = z φ₂(v)` agrees with `dualSnyderPoissonP`. -/
theorem ansatzP_dual_eq_dualSnyderPoissonP (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (φ₁ φ₂ : ℝ → ℝ)
    (μ : Fin 4) (w : PhaseSpace) :
    ansatzP α β (fun q ↦ φ₁ q.2.1) (fun q ↦ q.2.2 * φ₂ q.2.1) μ w =
      dualSnyderPoissonP α φ₁ φ₂ μ w := by
  rw [ansatzP_def, dualSnyderPoissonP_def, phaseInvMap_def, phaseZ_def]; dsimp; field_simp
/-- Classical dual Snyder Poisson limit (`β = 0`): choosing `x̂_μ = x_μ` and `dualSnyderPoissonP`
yields a smooth `IsTSRPoissonAlgebra` realization at `β = 0` whenever `φ₁, φ₂` satisfy the Jacobi
ODE in `v`. -/
theorem dualSnyderPoisson_isTSRPoissonAlgebra {Ω : Set PhaseSpace} (hΩ : IsOpen Ω) {I : Set ℝ}
    (hI : IsOpen I) (α : ℝ) (hMapsV : ∀ w ∈ Ω, phaseV α w ∈ I) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ContDiffOn ℝ ⊤ φ₁ I) (hφ₂ : ContDiffOn ℝ ⊤ φ₂ I)
    (hJac : ∀ v ∈ I, 1 + 2 * φ₁ v * deriv φ₁ v = (φ₁ v - 2 * v * deriv φ₁ v) * φ₂ v) :
    let U₃ : Set (ℝ × ℝ × ℝ) := {q | q.2.1 ∈ I}
    have hfT : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ φ₁ q.2.1) U₃ :=
      hφ₁.comp (contDiff_fst.comp contDiff_snd).contDiffOn (fun _ hq ↦ hq)
    have hgT : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ × ℝ ↦ q.2.2 * φ₂ q.2.1) U₃ :=
      (contDiff_snd.comp contDiff_snd).contDiffOn.mul
        (hφ₂.comp (contDiff_fst.comp contDiff_snd).contDiffOn (fun _ hq ↦ hq))
    IsTSRPoissonAlgebra (canonicalPoissonBracket Ω hΩ) α 0
      (coordX Ω) (ansatzPFun Ω α 1 hMapsV hfT hgT) (lorentzPhaseGen Ω)
      (SmoothPhaseFun.ofContDiffOn (φ₁ ∘ phaseV α)
        (hφ₁.comp (contDiff_phaseV α).contDiffOn hMapsV))
      (SmoothPhaseFun.ofContDiffOn (φ₂ ∘ phaseV α)
        (hφ₂.comp (contDiff_phaseV α).contDiffOn hMapsV)) := by
  intro U₃ hfT hgT; rw [isTSRPoissonAlgebra_def]
  have hU₃ : IsOpen U₃ := hI.preimage (continuous_fst.comp continuous_snd)
  have hd : ∀ w ∈ Ω, DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ φ₁ q.2.1) (phaseInvMap α 1 w) ∧
      DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.2 * φ₂ q.2.1) (phaseInvMap α 1 w) := fun w hw ↦
    ⟨contDiffOn_diffAt hU₃ hfT (hMapsV w hw), contDiffOn_diffAt hU₃ hgT (hMapsV w hw)⟩
  have hM := fun μ ν (w : PhaseSpace) (hw : w ∈ Ω) ↦ lorentzPhaseGen_apply_of_mem μ ν hw
  have hX := fun μ (w : PhaseSpace) (hw : w ∈ Ω) ↦ coordX_apply_of_mem μ hw
  have hP (μ) (w) (hw : w ∈ Ω) := ansatzPFun_apply_of_mem (β := 1) hMapsV hfT hgT μ hw
  refine ⟨canonicalPoissonBracket_lorentzPhaseGen Ω hΩ,
    canonicalPoissonBracket_lorentzPhaseGen_coordX Ω hΩ,
    fun μ ν ρ ↦ canonicalPoissonBracket_eq_of_pointwise hΩ (hM μ ν) (hP ρ) fun w hw ↦ by
      rw [pointwisePoisson_lorentzTensor_ansatzP α 1 (hd w hw).1 (hd w hw).2]
      simp [ansatzPFun_apply_of_mem (β := 1) hMapsV hfT hgT _ hw],
    fun μ ν ↦ by rw [canonicalPoissonBracket_coordX_coordX, zero_pow two_ne_zero, zero_smul],
    fun μ ν ↦ canonicalPoissonBracket_eq_of_pointwise hΩ (hP μ) (hP ν) fun w hw ↦ ?_,
    fun μ ν ↦ canonicalPoissonBracket_eq_of_pointwise hΩ (hX μ) (hP ν) fun w hw ↦ ?_⟩
  · rcases partials_comp_v (q := phaseInvMap α 1 w)
      (contDiffOn_diffAt hI hφ₁ (hMapsV w hw)).hasDerivAt with ⟨hu1, hv1, hz1⟩
    rcases partials_z_mul_comp_v (q := phaseInvMap α 1 w)
      (contDiffOn_diffAt hI hφ₂ (hMapsV w hw)).hasDerivAt with ⟨hu2, hv2, hz2⟩
    rw [pointwisePoisson_ansatzP_ansatzP one_ne_zero (hd w hw).1 (hd w hw).2, tsrPde2LHS_eq,
      invBracket0_def, hu1, hv1, hz1, hu2, hv2, hz2, SmoothPhaseFun.smul_apply,
      lorentzPhaseGen_apply_of_mem μ ν hw, phaseInvMap_def]
    dsimp only; linear_combination -α ^ 2 * lorentzTensor w.1 w.2 μ ν * hJac _ (hMapsV w hw)
  · rcases partials_comp_v (q := phaseInvMap α 1 w)
      (contDiffOn_diffAt hI hφ₁ (hMapsV w hw)).hasDerivAt with ⟨hu1, _, hz1⟩
    rcases partials_z_mul_comp_v (q := phaseInvMap α 1 w)
      (contDiffOn_diffAt hI hφ₂ (hMapsV w hw)).hasDerivAt with ⟨hu2, _, hz2⟩
    rcases partials_const (1 : ℝ) (phaseInvMap α 1 w) with ⟨hu0, hv0, hz0⟩
    have hX1 : (fun y : PhaseSpace ↦ y.1 μ) =
        fun y ↦ y.1 μ * (fun _ ↦ (1 : ℝ)) (phaseInvMap α 1 y) := by ext y; simp
    have hdp := (diffAt_snd_coord ν w).fun_mul (diffAt_comp_phaseInvMap α 1 (hd w hw).1)
    have hdx := (diffAt_fst_coord ν w).fun_mul (diffAt_comp_phaseInvMap α 1 (hd w hw).2)
    rw [hX1, ansatzP_split α 1 _ _ ν, pointwisePoisson_add_right hdp (hdx.const_mul (α / 1)),
      pointwisePoisson_smul_right (α / 1) hdx,
      pointwisePoisson_xMul_pMul α 1 (differentiableAt_const 1) (hd w hw).1,
      pointwisePoisson_xMul_xMul α 1 (differentiableAt_const 1) (hd w hw).2,
      invBracket0_def, invBracket0_def, hu0, hv0, hz0, hu1, hz1, hu2, hz2]
    simp only [SmoothPhaseFun.sub_apply, SmoothPhaseFun.add_apply, SmoothPhaseFun.mul_apply,
      SmoothPhaseFun.smul_apply, SmoothPhaseFun.ofContDiffOn_apply_of_mem _ hw,
      coordX_apply_of_mem _ hw, Function.comp_apply, phaseInvMap_def]
    simp only [zero_mul, add_zero, sub_zero]; ring
end SymmetriesAndSnyderLimits
end Papers.arxiv_2407_10616
end
