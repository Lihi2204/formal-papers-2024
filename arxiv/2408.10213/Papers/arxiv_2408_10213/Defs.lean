module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Seung-Yeal Ha, Franca Hoffmann, Dohyeon Kim, and Wook Yoon, "Mono-cluster flocking and
uniform-in-time stability of the discrete Motsch-Tadmor model", arXiv:2408.10213,
https://arxiv.org/abs/2408.10213. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_10213/README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Foundations of the Continuous and Discrete Motsch–Tadmor Models

This module defines the particle phase spaces, pairwise shape discrepancies, normalized
communication weights, structural kernel assumptions, Cucker–Smale and Motsch–Tadmor continuous
and forward-Euler discrete dynamics, and flocking parameters from Sections 1–3 of
`arXiv:2408.10213`.

## Main declarations

- `ParticleEnsemble`, `MTPhaseSpace`: `ℓ²` particle-ensemble space `(ℝ^d)^N` and phase space
  `(ℝ^d)^N × (ℝ^d)^N`.
- `pairDiff`, `frobPairNorm`, `frobPairDiffNorm`, `diamEnsemble`: pairwise differences `Δ^x_{ij}`,
  Frobenius discrepancy norms `‖Δ^x‖_F` and `‖Δ^x - Δ^{\bar x}‖_F`, and diameters `𝒟(X)`.
- `IsMTKernel`: structural kernel bounds `0 < c₁ ≤ a(r) ≤ c₂` and `Lₐ`-Lipschitz continuity on
  `[0, ∞)`.
- `commWeight`: normalized communication weight `φ_{ij}(X)`.
- `csVelRHS`, `IsContinuousCSSol`, `cs_momentum_deriv_eq_zero`, `cs_energy_deriv_eq`:
  Cucker–Smale ODE dynamics, momentum conservation, and energy dissipation.
- `mtVelRHS`, `mtVectorField`, `IsContinuousMTSol`, `IsMonoClusterFlocking`: continuous
  Motsch–Tadmor ODE and mono-cluster flocking.
- `discreteMTStep`, `discreteMTSol`, `IsDiscreteMTSol`: forward-Euler discrete Motsch–Tadmor
  dynamics.
- `phiLip`, `flockingThreshold`, `psiDecay`: flocking threshold `M` and rate profile `ψ`.

## Source correspondence

- `main.tex` (`arXiv:2408.10213`):
  - Section 1: `ParticleEnsemble`, `MTPhaseSpace`, `pairDiff`,
    `frobPairNorm`, `frobPairDiffNorm`, `commWeight`, `IsContinuousCSSol`, `IsContinuousMTSol`,
    `IsDiscreteMTSol`, `discreteMTSol`.
  - Section 2.1:
    `cs_momentum_deriv_eq`, `cs_momentum_deriv_eq_zero`, `cs_energy_deriv_eq`, `IsMTKernel`.
  - Section 2.2: `diamEnsemble`, `IsMonoClusterFlocking`.
  - Section 3.1–3.2: `phiLip`, `flockingThreshold`, `psiDecay`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2408_10213

/-! ### 1. Particle Ensembles, Pairwise Discrepancies, and Diameters -/

/-- The `ℓ²`-normed configuration space `(ℝ^d)^N` of `N` particles in `ℝ^d`, equipped with the
ensemble norm `‖X‖ = √(∑ i, ‖X i‖²)`. -/
abbrev ParticleEnsemble (N d : ℕ) : Type :=
  PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))

/-- The `ℓ²`-normed phase space `(ℝ^d)^N × (ℝ^d)^N` of particle positions and velocities, with
norm `‖(X, V)‖ = √(‖X‖² + ‖V‖²)`. -/
abbrev MTPhaseSpace (N d : ℕ) : Type :=
  WithLp 2 (ParticleEnsemble N d × ParticleEnsemble N d)

section PairDiscrepancies

variable {N d : ℕ}

/-- Pairwise discrepancy `Δ_{ij}(X) = x_i - x_j` between particles `i` and `j`. -/
def pairDiff (X : ParticleEnsemble N d) (i j : Fin N) : EuclideanSpace ℝ (Fin d) :=
  X i - X j

lemma pairDiff_def (X : ParticleEnsemble N d) (i j : Fin N) :
    pairDiff X i j = X i - X j := rfl

@[simp, grind =]
lemma pairDiff_apply (X : ParticleEnsemble N d) (i j : Fin N) :
    pairDiff X i j = X i - X j := rfl

lemma pairDiff_self (X : ParticleEnsemble N d) (i : Fin N) : pairDiff X i i = 0 :=
  sub_self (X i)

lemma pairDiff_antisymm (X : ParticleEnsemble N d) (i j : Fin N) :
    pairDiff X i j = -pairDiff X j i :=
  (neg_sub (X j) (X i)).symm

lemma pairDiff_triangle (X : ParticleEnsemble N d) (i j k : Fin N) :
    pairDiff X i k = pairDiff X i j + pairDiff X j k := by
  simp [pairDiff]

/-- Frobenius discrepancy norm `‖Δ(X)‖_F = √(∑ i, ∑ j, ‖x_i - x_j‖²)`. -/
noncomputable def frobPairNorm (X : ParticleEnsemble N d) : ℝ :=
  √(∑ i : Fin N, ∑ j : Fin N, ‖X i - X j‖ ^ 2)

lemma frobPairNorm_def (X : ParticleEnsemble N d) :
    frobPairNorm X = √(∑ i : Fin N, ∑ j : Fin N, ‖X i - X j‖ ^ 2) := rfl

/-- Non-negativity of `frobPairNorm`. -/
theorem frobPairNorm_nonneg (X : ParticleEnsemble N d) : 0 ≤ frobPairNorm X :=
  Real.sqrt_nonneg _

/-- Squared Frobenius discrepancy norm identity `‖Δ(X)‖_F² = ∑ i, ∑ j, ‖x_i - x_j‖²`. -/
@[simp, grind =]
theorem frobPairNorm_sq (X : ParticleEnsemble N d) :
    frobPairNorm X ^ 2 = ∑ i : Fin N, ∑ j : Fin N, ‖X i - X j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Every pairwise discrepancy norm is bounded by the Frobenius discrepancy norm. -/
theorem norm_sub_le_frobPairNorm (X : ParticleEnsemble N d) (i j : Fin N) :
    ‖X i - X j‖ ≤ frobPairNorm X := by
  have hsq : ‖X i - X j‖ ^ 2 ≤ frobPairNorm X ^ 2 := by
    rw [frobPairNorm_sq]
    have hj : ‖X i - X j‖ ^ 2 ≤ ∑ k : Fin N, ‖X i - X k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin N ↦ ‖X i - X k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact hj.trans (Finset.single_le_sum
      (f := fun a : Fin N ↦ ∑ k : Fin N, ‖X a - X k‖ ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  exact le_of_sq_le_sq hsq (frobPairNorm_nonneg X)

/-- Frobenius norm of the difference of two pairwise discrepancy matrices:
`‖Δ(X) - Δ(X')‖_F = √(∑ i, ∑ j, ‖(x_i - x_j) - (x'_i - x'_j)‖²)`. -/
noncomputable def frobPairDiffNorm (X X' : ParticleEnsemble N d) : ℝ :=
  √(∑ i : Fin N, ∑ j : Fin N, ‖(X i - X j) - (X' i - X' j)‖ ^ 2)

lemma frobPairDiffNorm_def (X X' : ParticleEnsemble N d) :
    frobPairDiffNorm X X' =
      √(∑ i : Fin N, ∑ j : Fin N, ‖(X i - X j) - (X' i - X' j)‖ ^ 2) := rfl

/-- Non-negativity of `frobPairDiffNorm`. -/
theorem frobPairDiffNorm_nonneg (X X' : ParticleEnsemble N d) :
    0 ≤ frobPairDiffNorm X X' :=
  Real.sqrt_nonneg _

/-- Squared Frobenius discrepancy difference norm. -/
@[simp, grind =]
theorem frobPairDiffNorm_sq (X X' : ParticleEnsemble N d) :
    frobPairDiffNorm X X' ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, ‖(X i - X j) - (X' i - X' j)‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Symmetry of `frobPairDiffNorm`. -/
theorem frobPairDiffNorm_comm (X X' : ParticleEnsemble N d) :
    frobPairDiffNorm X X' = frobPairDiffNorm X' X := by
  simp only [frobPairDiffNorm_def, norm_sub_rev]

/-- Self-difference of `frobPairDiffNorm` is zero. -/
@[simp, grind =]
theorem frobPairDiffNorm_self (X : ParticleEnsemble N d) :
    frobPairDiffNorm X X = 0 := by
  simp only [frobPairDiffNorm_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, Real.sqrt_zero]

/-- Relationship `frobPairDiffNorm X X' = frobPairNorm (X - X')`. -/
theorem frobPairDiffNorm_eq_frobPairNorm_sub (X X' : ParticleEnsemble N d) :
    frobPairDiffNorm X X' = frobPairNorm (X - X') := by
  simp only [frobPairDiffNorm_def, frobPairNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (X i - X j) - (X' i - X' j) = (X - X') i - (X - X') j := by
    simp only [PiLp.sub_apply]
    abel
  rw [hsub]

/-- Quadratic triangle bound `‖Δ(X) - Δ(X')‖_F² ≤ 2 (‖Δ(X)‖_F² + ‖Δ(X')‖_F²)`. -/
theorem frobPairDiffNorm_sq_le (X X' : ParticleEnsemble N d) :
    frobPairDiffNorm X X' ^ 2 ≤ 2 * (frobPairNorm X ^ 2 + frobPairNorm X' ^ 2) := by
  rw [frobPairDiffNorm_sq, frobPairNorm_sq, frobPairNorm_sq, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have htri : ‖(X i - X j) - (X' i - X' j)‖ ≤ ‖X i - X j‖ + ‖X' i - X' j‖ :=
    norm_sub_le _ _
  have hsq : ‖(X i - X j) - (X' i - X' j)‖ ^ 2 ≤ (‖X i - X j‖ + ‖X' i - X' j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖X i - X j‖ - ‖X' i - X' j‖)]

/-- Relation between `frobPairNorm` and the ensemble `ℓ²`-norm:
`‖Δ(X)‖_F² ≤ 2 * N * ‖X‖²`. -/
theorem frobPairNorm_sq_le_mul_norm_sq (X : ParticleEnsemble N d) :
    frobPairNorm X ^ 2 ≤ 2 * N * ‖X‖ ^ 2 := by
  rw [frobPairNorm_sq, PiLp.norm_sq_eq_of_L2]
  have hterm : ∀ i j : Fin N, ‖X i - X j‖ ^ 2 = ‖X i‖ ^ 2 + ‖X j‖ ^ 2 - 2 * ⟪X i, X j⟫ :=
    fun i j ↦ by rw [norm_sub_sq_real]; ring
  have hsum_add :
      ∑ i : Fin N, ∑ j : Fin N, (‖X i‖ ^ 2 + ‖X j‖ ^ 2) =
        2 * (N : ℝ) * ∑ i : Fin N, ‖X i‖ ^ 2 := by
    calc
      ∑ i : Fin N, ∑ j : Fin N, (‖X i‖ ^ 2 + ‖X j‖ ^ 2)
          = ∑ i : Fin N, ((∑ _j : Fin N, ‖X i‖ ^ 2) + ∑ j : Fin N, ‖X j‖ ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib
      _ = ∑ i : Fin N, ((N : ℝ) * ‖X i‖ ^ 2 + ∑ j : Fin N, ‖X j‖ ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (∑ i : Fin N, (N : ℝ) * ‖X i‖ ^ 2) + ∑ _i : Fin N, ∑ j : Fin N, ‖X j‖ ^ 2 :=
            Finset.sum_add_distrib
      _ = (N : ℝ) * (∑ i : Fin N, ‖X i‖ ^ 2) + (N : ℝ) * (∑ j : Fin N, ‖X j‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
      _ = 2 * (N : ℝ) * ∑ i : Fin N, ‖X i‖ ^ 2 := by ring
  have hinner : ∑ i : Fin N, ∑ j : Fin N, 2 * ⟪X i, X j⟫ = 2 * ‖∑ i : Fin N, X i‖ ^ 2 := by
    simp only [← Finset.mul_sum]
    congr 1
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
  have hid :
      ∑ i : Fin N, ∑ j : Fin N, ‖X i - X j‖ ^ 2 =
        2 * (N : ℝ) * (∑ i : Fin N, ‖X i‖ ^ 2) - 2 * ‖∑ i : Fin N, X i‖ ^ 2 := by
    calc
      ∑ i : Fin N, ∑ j : Fin N, ‖X i - X j‖ ^ 2
          = ∑ i : Fin N, ∑ j : Fin N, (‖X i‖ ^ 2 + ‖X j‖ ^ 2 - 2 * ⟪X i, X j⟫) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
      _ = (∑ i : Fin N, ∑ j : Fin N, (‖X i‖ ^ 2 + ‖X j‖ ^ 2)) -
            ∑ i : Fin N, ∑ j : Fin N, 2 * ⟪X i, X j⟫ := by
            simp_rw [Finset.sum_sub_distrib]
      _ = 2 * (N : ℝ) * (∑ i : Fin N, ‖X i‖ ^ 2) - 2 * ‖∑ i : Fin N, X i‖ ^ 2 := by
            rw [hsum_add, hinner]
  rw [hid]
  linarith [sq_nonneg ‖∑ i : Fin N, X i‖]

/-- Ensemble diameter `𝒟(X) = max_{i, j} ‖x_i - x_j‖` for a nonempty ensemble `[NeZero N]`. -/
noncomputable def diamEnsemble [NeZero N] (X : ParticleEnsemble N d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin N × Fin N ↦ ‖X p.1 - X p.2‖)

lemma diamEnsemble_def [NeZero N] (X : ParticleEnsemble N d) :
    diamEnsemble X =
      Finset.univ.sup' Finset.univ_nonempty (fun p : Fin N × Fin N ↦ ‖X p.1 - X p.2‖) := rfl

/-- Non-negativity of `diamEnsemble`. -/
theorem diamEnsemble_nonneg [NeZero N] (X : ParticleEnsemble N d) :
    0 ≤ diamEnsemble X :=
  (norm_nonneg (X 0 - X 0)).trans
    (Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖X p.1 - X p.2‖) (Finset.mem_univ (0, 0)))

/-- Every pairwise distance is at most the ensemble diameter. -/
theorem norm_sub_le_diamEnsemble [NeZero N] (X : ParticleEnsemble N d) (i j : Fin N) :
    ‖X i - X j‖ ≤ diamEnsemble X :=
  Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖X p.1 - X p.2‖) (Finset.mem_univ (i, j))

/-- There exists a pair of particles attaining `diamEnsemble X`. -/
theorem exists_norm_sub_eq_diamEnsemble [NeZero N] (X : ParticleEnsemble N d) :
    ∃ i j : Fin N, ‖X i - X j‖ = diamEnsemble X := by
  obtain ⟨⟨i, j⟩, -, hij⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun p : Fin N × Fin N ↦ ‖X p.1 - X p.2‖)
  exact ⟨i, j, hij.symm⟩

/-- Upper bound `𝒟(X) ≤ ‖Δ(X)‖_F`. -/
theorem diamEnsemble_le_frobPairNorm [NeZero N] (X : ParticleEnsemble N d) :
    diamEnsemble X ≤ frobPairNorm X := by
  obtain ⟨i, j, hij⟩ := exists_norm_sub_eq_diamEnsemble X
  rw [← hij]
  exact norm_sub_le_frobPairNorm X i j

/-- Upper bound `‖Δ(X)‖_F ≤ N * 𝒟(X)`. -/
theorem frobPairNorm_le_mul_diamEnsemble [NeZero N] (X : ParticleEnsemble N d) :
    frobPairNorm X ≤ (N : ℝ) * diamEnsemble X := by
  have hsq : frobPairNorm X ^ 2 ≤ ((N : ℝ) * diamEnsemble X) ^ 2 := by
    rw [frobPairNorm_sq]
    calc
      ∑ i : Fin N, ∑ j : Fin N, ‖X i - X j‖ ^ 2
          ≤ ∑ _i : Fin N, ∑ _j : Fin N, diamEnsemble X ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_diamEnsemble X i j) 2
      _ = ((N : ℝ) * diamEnsemble X) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  exact le_of_sq_le_sq hsq (mul_nonneg (Nat.cast_nonneg N) (diamEnsemble_nonneg X))

/-- Lipschitz estimate `|𝒟(X) - 𝒟(Y)| ≤ 2 * ‖X - Y‖` for the ensemble diameter. -/
theorem diamEnsemble_sub_le_two_mul_norm [NeZero N] (X Y : ParticleEnsemble N d) :
    |diamEnsemble X - diamEnsemble Y| ≤ 2 * ‖X - Y‖ := by
  have hbound : ∀ A B : ParticleEnsemble N d, diamEnsemble A - diamEnsemble B ≤ 2 * ‖A - B‖ := by
    intro A B
    obtain ⟨i, j, hij⟩ := exists_norm_sub_eq_diamEnsemble A
    have hAB : ‖A i - A j‖ ≤ ‖A i - B i‖ + ‖B i - B j‖ + ‖B j - A j‖ := by
      have h1 : A i - A j = (A i - B i) + (B i - B j) + (B j - A j) := by abel
      rw [h1]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hAi : ‖A i - B i‖ ≤ ‖A - B‖ := by
      have hsq : ‖(A - B) i‖ ^ 2 ≤ ∑ k : Fin N, ‖(A - B) k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin N ↦ ‖(A - B) k‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [← PiLp.norm_sq_eq_of_L2] at hsq
      simpa only [PiLp.sub_apply] using le_of_sq_le_sq hsq (norm_nonneg _)
    have hAj : ‖B j - A j‖ ≤ ‖A - B‖ := by
      rw [norm_sub_rev]
      have hsq : ‖(A - B) j‖ ^ 2 ≤ ∑ k : Fin N, ‖(A - B) k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin N ↦ ‖(A - B) k‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      rw [← PiLp.norm_sq_eq_of_L2] at hsq
      simpa only [PiLp.sub_apply] using le_of_sq_le_sq hsq (norm_nonneg _)
    linarith [norm_sub_le_diamEnsemble B i j]
  exact abs_le.mpr ⟨by linarith [hbound Y X, norm_sub_rev X Y], hbound X Y⟩

end PairDiscrepancies

/-! ### 2. Structural Kernel Assumptions and Normalized Communication Weights -/

/-- Structural conditions (1) and (2) of Assumption 2.1 on the unnormalized communication
weight `a : ℝ → ℝ`: uniform positive bounds `0 < c₁ ≤ a r ≤ c₂` and `Lₐ`-Lipschitz continuity
(`0 < Lₐ`) on `[0, ∞)`. -/
structure IsMTKernel (a : ℝ → ℝ) (c₁ c₂ Lₐ : ℝ) : Prop where
  /-- Uniform lower bound positivity `0 < c₁`. -/
  c₁_pos : 0 < c₁
  /-- Uniform upper bound positivity `0 < c₂`. -/
  c₂_pos : 0 < c₂
  /-- Positivity of the Lipschitz constant `0 < Lₐ`. -/
  Lₐ_pos : 0 < Lₐ
  /-- Uniform lower and upper bounds `c₁ ≤ a r ≤ c₂` for all `r ≥ 0`. -/
  bounds : ∀ r, 0 ≤ r → c₁ ≤ a r ∧ a r ≤ c₂
  /-- Lipschitz continuity `|a r₁ - a r₂| ≤ Lₐ * |r₁ - r₂|` for all `r₁, r₂ ≥ 0`. -/
  lipschitz : ∀ r₁, 0 ≤ r₁ → ∀ r₂, 0 ≤ r₂ → |a r₁ - a r₂| ≤ Lₐ * |r₁ - r₂|

lemma IsMTKernel.c₁_le_c₂ {a : ℝ → ℝ} {c₁ c₂ Lₐ : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) :
    c₁ ≤ c₂ :=
  (ha.bounds 0 le_rfl).1.trans (ha.bounds 0 le_rfl).2

/-- Normalized communication weight `φ_{ij}(X) = a(‖x_i - x_j‖) / ∑_k a(‖x_i - x_k‖)` in the
Motsch–Tadmor model. -/
noncomputable def commWeight {N d : ℕ} (a : ℝ → ℝ) (X : ParticleEnsemble N d)
    (i j : Fin N) : ℝ :=
  a ‖X i - X j‖ / ∑ k : Fin N, a ‖X i - X k‖

lemma commWeight_def {N d : ℕ} (a : ℝ → ℝ) (X : ParticleEnsemble N d) (i j : Fin N) :
    commWeight a X i j = a ‖X i - X j‖ / ∑ k : Fin N, a ‖X i - X k‖ := rfl

section CommWeightProps

variable {N d : ℕ} {a : ℝ → ℝ}

/-- Non-negativity of `commWeight` whenever `a ≥ 0` on `[0, ∞)`. -/
theorem commWeight_nonneg (ha : ∀ r, 0 ≤ r → 0 ≤ a r) (X : ParticleEnsemble N d)
    (i j : Fin N) : 0 ≤ commWeight a X i j :=
  div_nonneg (ha _ (norm_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ ha _ (norm_nonneg _))

/-- Row-sum normalization `∑_j φ_{ij}(X) = 1` whenever `a > 0` on `[0, ∞)` and `N ≥ 1`. -/
theorem sum_commWeight_eq_one [NeZero N] (ha : ∀ r, 0 ≤ r → 0 < a r)
    (X : ParticleEnsemble N d) (i : Fin N) :
    ∑ j : Fin N, commWeight a X i j = 1 := by
  have hden : 0 < ∑ k : Fin N, a ‖X i - X k‖ :=
    Finset.sum_pos (fun k _ ↦ ha _ (norm_nonneg _)) Finset.univ_nonempty
  simp only [commWeight_def]
  rw [← Finset.sum_div, div_self hden.ne']

/-- Upper bound `φ_{ij}(X) ≤ 1` whenever `a ≥ 0` on `[0, ∞)`. -/
theorem commWeight_le_one (ha : ∀ r, 0 ≤ r → 0 ≤ a r) (X : ParticleEnsemble N d)
    (i j : Fin N) : commWeight a X i j ≤ 1 := by
  rw [commWeight_def]
  exact div_le_one_of_le₀
    (Finset.single_le_sum (f := fun k : Fin N ↦ a ‖X i - X k‖)
      (fun k _ ↦ ha _ (norm_nonneg _)) (Finset.mem_univ j))
    (Finset.sum_nonneg fun k _ ↦ ha _ (norm_nonneg _))

/-- Off-diagonal row-sum bound `∑_{j ≠ i} φ_{ij}(X) ≤ 1`. -/
theorem sum_commWeight_ne_le_one [NeZero N] (ha : ∀ r, 0 ≤ r → 0 < a r)
    (X : ParticleEnsemble N d) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, commWeight a X i j ≤ 1 := by
  calc
    ∑ j ∈ Finset.univ.erase i, commWeight a X i j
        ≤ ∑ j : Fin N, commWeight a X i j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
            fun j _ _ ↦ commWeight_nonneg (fun r hr ↦ (ha r hr).le) X i j
    _ = 1 := sum_commWeight_eq_one ha X i

/-- Uniform positive lower and upper bounds `(c₁ / (N * c₂)) ≤ φ_{ij}(X) ≤ (c₂ / (N * c₁))`
under `IsMTKernel a c₁ c₂ Lₐ`. -/
theorem commWeight_bounds [NeZero N] {c₁ c₂ Lₐ : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ)
    (X : ParticleEnsemble N d) (i j : Fin N) :
    c₁ / (N * c₂) ≤ commWeight a X i j ∧ commWeight a X i j ≤ c₂ / (N * c₁) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hnum := ha.bounds ‖X i - X j‖ (norm_nonneg _)
  have ha_nonneg : 0 ≤ a ‖X i - X j‖ := (ha.c₁_pos.le).trans hnum.1
  have hden_lo : (N : ℝ) * c₁ ≤ ∑ k : Fin N, a ‖X i - X k‖ := by
    calc
      (N : ℝ) * c₁ = ∑ _k : Fin N, c₁ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ k : Fin N, a ‖X i - X k‖ :=
        Finset.sum_le_sum fun k _ ↦ (ha.bounds _ (norm_nonneg _)).1
  have hden_hi : ∑ k : Fin N, a ‖X i - X k‖ ≤ (N : ℝ) * c₂ := by
    calc
      ∑ k : Fin N, a ‖X i - X k‖ ≤ ∑ _k : Fin N, c₂ :=
        Finset.sum_le_sum fun k _ ↦ (ha.bounds _ (norm_nonneg _)).2
      _ = (N : ℝ) * c₂ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hden_pos : 0 < ∑ k : Fin N, a ‖X i - X k‖ := (mul_pos hN ha.c₁_pos).trans_le hden_lo
  rw [commWeight_def]
  exact ⟨div_le_div₀ ha_nonneg hnum.1 hden_pos hden_hi,
    div_le_div₀ ha.c₂_pos.le hnum.2 (mul_pos hN ha.c₁_pos) hden_lo⟩

end CommWeightProps

/-! ### 3. Continuous Cucker–Smale and Motsch–Tadmor Models -/

section ContinuousModels

variable {N d : ℕ}

/-- Velocity right-hand side of the continuous Cucker–Smale model:
`(csVelRHS a κ N X V) i = (κ / N) • ∑ j, a(‖x_j - x_i‖) • (v_j - v_i)`. -/
noncomputable def csVelRHS (a : ℝ → ℝ) (κ : ℝ) (N : ℕ)
    (X V : ParticleEnsemble N d) : ParticleEnsemble N d :=
  WithLp.toLp 2 (fun i : Fin N ↦
    (κ / (N : ℝ)) • ∑ j : Fin N, a ‖X j - X i‖ • (V j - V i))

lemma csVelRHS_def (a : ℝ → ℝ) (κ : ℝ) (N : ℕ) (X V : ParticleEnsemble N d) :
    csVelRHS a κ N X V = WithLp.toLp 2 (fun i : Fin N ↦
      (κ / (N : ℝ)) • ∑ j : Fin N, a ‖X j - X i‖ • (V j - V i)) := rfl

@[simp, grind =]
lemma csVelRHS_apply (a : ℝ → ℝ) (κ : ℝ) (N : ℕ) (X V : ParticleEnsemble N d) (i : Fin N) :
    csVelRHS a κ N X V i =
      (κ / (N : ℝ)) • ∑ j : Fin N, a ‖X j - X i‖ • (V j - V i) := rfl

/-- Predicate stating that `(X, V)` is a global forward solution (`t ≥ 0`) of the continuous
Cucker–Smale ODE. -/
def IsContinuousCSSol (a : ℝ → ℝ) (κ : ℝ) (X V : ℝ → ParticleEnsemble N d) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt X (V t) (Set.Ici 0) t ∧
    HasDerivWithinAt V (csVelRHS a κ N (X t) (V t)) (Set.Ici 0) t

lemma isContinuousCSSol_def (a : ℝ → ℝ) (κ : ℝ) (X V : ℝ → ParticleEnsemble N d) :
    IsContinuousCSSol a κ X V = ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt X (V t) (Set.Ici 0) t ∧
      HasDerivWithinAt V (csVelRHS a κ N (X t) (V t)) (Set.Ici 0) t := rfl

@[simp, grind =]
lemma isContinuousCSSol_iff {a : ℝ → ℝ} {κ : ℝ} {X V : ℝ → ParticleEnsemble N d} :
    IsContinuousCSSol a κ X V ↔ ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt X (V t) (Set.Ici 0) t ∧
      HasDerivWithinAt V (csVelRHS a κ N (X t) (V t)) (Set.Ici 0) t := Iff.rfl

/-- Skew-symmetric momentum derivative identity for the continuous Cucker–Smale model:
`d/dt (∑ i v_i) = (κ / (2 N)) ∑_{i, j} (a_{ij} - a_{ji}) • (v_j - v_i)`. -/
theorem cs_momentum_deriv_eq {a : ℝ → ℝ} {κ : ℝ} {X V : ℝ → ParticleEnsemble N d}
    (hsol : IsContinuousCSSol a κ X V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ ∑ i : Fin N, V s i)
      ((κ / (2 * (N : ℝ))) • ∑ i : Fin N, ∑ j : Fin N,
        (a ‖X t j - X t i‖ - a ‖X t i - X t j‖) • (V t j - V t i))
      (Set.Ici 0) t := by
  let P : Fin N → ParticleEnsemble N d →L[ℝ] EuclideanSpace ℝ (Fin d) := fun i ↦
    PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i
  have hcoord : ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ V s i) (csVelRHS a κ N (X t) (V t) i) (Set.Ici 0) t := fun i ↦
    (P i).hasFDerivAt.comp_hasDerivWithinAt t (hsol t ht).2
  have hsum' := HasDerivWithinAt.sum (u := Finset.univ) fun i _ ↦ hcoord i
  have hsum : HasDerivWithinAt (fun s ↦ ∑ i : Fin N, V s i)
      (∑ i : Fin N, csVelRHS a κ N (X t) (V t) i) (Set.Ici 0) t := by
    convert hsum' using 1
    funext s
    exact (Finset.sum_apply s Finset.univ (fun i r ↦ V r i)).symm
  have hsymm :
      ∑ i : Fin N, ∑ j : Fin N, a ‖X t j - X t i‖ • (V t j - V t i) =
        -∑ i : Fin N, ∑ j : Fin N, a ‖X t i - X t j‖ • (V t j - V t i) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j ↦ a ‖X t j - X t i‖ • (V t j - V t i))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_neg, neg_sub]
  have htwo :
      (2 : ℝ) • ∑ i : Fin N, ∑ j : Fin N, a ‖X t j - X t i‖ • (V t j - V t i) =
        ∑ i : Fin N, ∑ j : Fin N,
          (a ‖X t j - X t i‖ - a ‖X t i - X t j‖) • (V t j - V t i) := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [two_smul, sub_eq_add_neg, ← hsymm]
  have hzero :
      ∑ i : Fin N, csVelRHS a κ N (X t) (V t) i =
        (κ / (2 * (N : ℝ))) • ∑ i : Fin N, ∑ j : Fin N,
          (a ‖X t j - X t i‖ - a ‖X t i - X t j‖) • (V t j - V t i) := by
    calc
      ∑ i : Fin N, csVelRHS a κ N (X t) (V t) i
          = (κ / (N : ℝ)) • ∑ i : Fin N, ∑ j : Fin N, a ‖X t j - X t i‖ • (V t j - V t i) := by
            simp only [csVelRHS_apply, Finset.smul_sum]
      _ = (κ / (2 * (N : ℝ))) •
            ((2 : ℝ) • ∑ i : Fin N, ∑ j : Fin N, a ‖X t j - X t i‖ • (V t j - V t i)) := by
            rw [smul_smul]; ring_nf
      _ = (κ / (2 * (N : ℝ))) • ∑ i : Fin N, ∑ j : Fin N,
            (a ‖X t j - X t i‖ - a ‖X t i - X t j‖) • (V t j - V t i) := by
            rw [htwo]
  rwa [hzero] at hsum

/-- Conservation of total momentum in the continuous Cucker–Smale model. -/
theorem cs_momentum_deriv_eq_zero {a : ℝ → ℝ} {κ : ℝ} {X V : ℝ → ParticleEnsemble N d}
    (hsol : IsContinuousCSSol a κ X V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ ∑ i : Fin N, V s i) 0 (Set.Ici 0) t := by
  have h := cs_momentum_deriv_eq hsol ht
  have hsimp :
      (κ / (2 * (N : ℝ))) • ∑ i : Fin N, ∑ j : Fin N,
        (a ‖X t j - X t i‖ - a ‖X t i - X t j‖) • (V t j - V t i) = 0 := by
    have h0 : ∀ i j : Fin N, a ‖X t j - X t i‖ - a ‖X t i - X t j‖ = 0 := fun i j ↦ by
      rw [norm_sub_rev, sub_self]
    simp [h0]
  rwa [hsimp] at h

/-- Energy dissipation identity for the continuous Cucker–Smale model:
`d/dt (∑ i ‖v_i‖²) = -(κ / N) ∑_{i, j} a(‖x_j - x_i‖) ‖v_j - v_i‖²`. -/
theorem cs_energy_deriv_eq {a : ℝ → ℝ} {κ : ℝ} {X V : ℝ → ParticleEnsemble N d}
    (hsol : IsContinuousCSSol a κ X V) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ ∑ i : Fin N, ‖V s i‖ ^ 2)
      (-(κ / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, a ‖X t j - X t i‖ * ‖V t j - V t i‖ ^ 2)
      (Set.Ici 0) t := by
  let P : Fin N → ParticleEnsemble N d →L[ℝ] EuclideanSpace ℝ (Fin d) := fun i ↦
    PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i
  have hcoord : ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ V s i) (csVelRHS a κ N (X t) (V t) i) (Set.Ici 0) t := fun i ↦
    (P i).hasFDerivAt.comp_hasDerivWithinAt t (hsol t ht).2
  have hnorm_sq : ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ ‖V s i‖ ^ 2)
        (2 * ⟪V t i, csVelRHS a κ N (X t) (V t) i⟫) (Set.Ici 0) t := fun i ↦
    (hcoord i).norm_sq
  have hsum' := HasDerivWithinAt.sum (u := Finset.univ) fun i _ ↦ hnorm_sq i
  have hsum : HasDerivWithinAt (fun s ↦ ∑ i : Fin N, ‖V s i‖ ^ 2)
      (∑ i : Fin N, 2 * ⟪V t i, csVelRHS a κ N (X t) (V t) i⟫) (Set.Ici 0) t := by
    convert hsum' using 1
    ext s
    exact (Finset.sum_apply s Finset.univ (fun i r ↦ ‖V r i‖ ^ 2)).symm
  have h1 :
      ∑ i : Fin N, 2 * ⟪V t i, csVelRHS a κ N (X t) (V t) i⟫ =
        (κ / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
          a ‖X t j - X t i‖ * (2 * ⟪V t i, V t j - V t i⟫) := by
    simp_rw [csVelRHS_apply, inner_smul_right, inner_sum, inner_smul_right]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hswap :
      ∑ i : Fin N, ∑ j : Fin N, a ‖X t j - X t i‖ * (2 * ⟪V t i, V t j - V t i⟫) =
        ∑ i : Fin N, ∑ j : Fin N, a ‖X t j - X t i‖ * (-2 * ⟪V t j, V t j - V t i⟫) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j ↦ a ‖X t j - X t i‖ * (2 * ⟪V t i, V t j - V t i⟫))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_sub_rev (X t i) (X t j), ← neg_sub (V t j) (V t i), inner_neg_right]
    ring
  have hnorm :
      ∀ i j : Fin N, 2 * ⟪V t i, V t j - V t i⟫ + (-2 * ⟪V t j, V t j - V t i⟫) =
        -2 * ‖V t j - V t i‖ ^ 2 := fun i j ↦ by
    have h : ⟪V t j - V t i, V t j - V t i⟫ = ‖V t j - V t i‖ ^ 2 :=
      real_inner_self_eq_norm_sq _
    rw [inner_sub_left] at h
    linarith
  have hsum_add :
      2 * ∑ i : Fin N, ∑ j : Fin N, a ‖X t j - X t i‖ * (2 * ⟪V t i, V t j - V t i⟫) =
        -2 * ∑ i : Fin N, ∑ j : Fin N, a ‖X t j - X t i‖ * ‖V t j - V t i‖ ^ 2 := by
    calc
      2 * ∑ i : Fin N, ∑ j : Fin N, a ‖X t j - X t i‖ * (2 * ⟪V t i, V t j - V t i⟫)
          = ∑ i : Fin N, ∑ j : Fin N, a ‖X t j - X t i‖ * (2 * ⟪V t i, V t j - V t i⟫) +
            ∑ i : Fin N, ∑ j : Fin N, a ‖X t j - X t i‖ * (-2 * ⟪V t j, V t j - V t i⟫) := by
              rw [← hswap, two_mul]
      _ = ∑ i : Fin N, ∑ j : Fin N,
            a ‖X t j - X t i‖ * (2 * ⟪V t i, V t j - V t i⟫ + -2 * ⟪V t j, V t j - V t i⟫) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
      _ = ∑ i : Fin N, ∑ j : Fin N, a ‖X t j - X t i‖ * (-2 * ‖V t j - V t i‖ ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hnorm i j]
      _ = -2 * ∑ i : Fin N, ∑ j : Fin N, a ‖X t j - X t i‖ * ‖V t j - V t i‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
  have hneg :
      ∑ i : Fin N, ∑ j : Fin N, a ‖X t j - X t i‖ * (2 * ⟪V t i, V t j - V t i⟫) =
        -∑ i : Fin N, ∑ j : Fin N, a ‖X t j - X t i‖ * ‖V t j - V t i‖ ^ 2 := by
    linarith [hsum_add]
  have hid :
      ∑ i : Fin N, 2 * ⟪V t i, csVelRHS a κ N (X t) (V t) i⟫ =
        -(κ / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
          a ‖X t j - X t i‖ * ‖V t j - V t i‖ ^ 2 := by
    rw [h1, hneg]
    ring
  rwa [hid] at hsum

/-- Velocity right-hand side of the Motsch–Tadmor model:
`(mtVelRHS a κ X V) i = κ • ∑ j, φ_{ij}(X) • (v_j - v_i)`. -/
noncomputable def mtVelRHS (a : ℝ → ℝ) (κ : ℝ)
    (X V : ParticleEnsemble N d) : ParticleEnsemble N d :=
  WithLp.toLp 2 (fun i : Fin N ↦ κ • ∑ j : Fin N, commWeight a X i j • (V j - V i))

lemma mtVelRHS_def (a : ℝ → ℝ) (κ : ℝ) (X V : ParticleEnsemble N d) :
    mtVelRHS a κ X V = WithLp.toLp 2 (fun i : Fin N ↦
      κ • ∑ j : Fin N, commWeight a X i j • (V j - V i)) := rfl

@[simp, grind =]
lemma mtVelRHS_apply (a : ℝ → ℝ) (κ : ℝ) (X V : ParticleEnsemble N d) (i : Fin N) :
    mtVelRHS a κ X V i = κ • ∑ j : Fin N, commWeight a X i j • (V j - V i) := rfl

/-- Phase-space vector field `f(X, V) = (V, mtVelRHS a κ X V)` of the continuous Motsch–Tadmor
ODE on `MTPhaseSpace N d`. -/
noncomputable def mtVectorField (a : ℝ → ℝ) (κ : ℝ) (z : MTPhaseSpace N d) :
    MTPhaseSpace N d :=
  WithLp.toLp 2 (z.snd, mtVelRHS a κ z.fst z.snd)

lemma mtVectorField_def (a : ℝ → ℝ) (κ : ℝ) (z : MTPhaseSpace N d) :
    mtVectorField a κ z = WithLp.toLp 2 (z.snd, mtVelRHS a κ z.fst z.snd) := rfl

@[simp, grind =]
lemma mtVectorField_fst (a : ℝ → ℝ) (κ : ℝ) (z : MTPhaseSpace N d) :
    (mtVectorField a κ z).fst = z.snd := rfl

@[simp, grind =]
lemma mtVectorField_snd (a : ℝ → ℝ) (κ : ℝ) (z : MTPhaseSpace N d) :
    (mtVectorField a κ z).snd = mtVelRHS a κ z.fst z.snd := rfl

/-- Predicate stating that `(X, V)` is a global forward solution (`t ≥ 0`) of the continuous
Motsch–Tadmor ODE. -/
def IsContinuousMTSol (a : ℝ → ℝ) (κ : ℝ) (X V : ℝ → ParticleEnsemble N d) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt X (V t) (Set.Ici 0) t ∧
    HasDerivWithinAt V (mtVelRHS a κ (X t) (V t)) (Set.Ici 0) t

lemma isContinuousMTSol_def (a : ℝ → ℝ) (κ : ℝ) (X V : ℝ → ParticleEnsemble N d) :
    IsContinuousMTSol a κ X V = ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt X (V t) (Set.Ici 0) t ∧
      HasDerivWithinAt V (mtVelRHS a κ (X t) (V t)) (Set.Ici 0) t := rfl

@[simp, grind =]
lemma isContinuousMTSol_iff {a : ℝ → ℝ} {κ : ℝ} {X V : ℝ → ParticleEnsemble N d} :
    IsContinuousMTSol a κ X V ↔ ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt X (V t) (Set.Ici 0) t ∧
      HasDerivWithinAt V (mtVelRHS a κ (X t) (V t)) (Set.Ici 0) t := Iff.rfl

/-- Equivalence between `IsContinuousMTSol` and being a forward solution to
`mtVectorField a κ` in `MTPhaseSpace N d`. -/
theorem isContinuousMTSol_iff_phaseSpace {a : ℝ → ℝ} {κ : ℝ}
    {X V : ℝ → ParticleEnsemble N d} :
    IsContinuousMTSol a κ X V ↔
      ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ WithLp.toLp 2 (X s, V s))
          (mtVectorField a κ (WithLp.toLp 2 (X t, V t))) (Set.Ici 0) t := by
  let L₁ : MTPhaseSpace N d →L[ℝ] ParticleEnsemble N d :=
    WithLp.fstL 2 ℝ (ParticleEnsemble N d) (ParticleEnsemble N d)
  let L₂ : MTPhaseSpace N d →L[ℝ] ParticleEnsemble N d :=
    WithLp.sndL 2 ℝ (ParticleEnsemble N d) (ParticleEnsemble N d)
  let R : ParticleEnsemble N d × ParticleEnsemble N d →L[ℝ] MTPhaseSpace N d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (ParticleEnsemble N d)
      (ParticleEnsemble N d)).symm.toContinuousLinearMap
  constructor
  · intro h t ht
    have hp : HasDerivWithinAt (fun s ↦ (X s, V s))
        (V t, mtVelRHS a κ (X t) (V t)) (Set.Ici 0) t :=
      (h t ht).1.prodMk (h t ht).2
    exact R.hasFDerivAt.comp_hasDerivWithinAt t hp
  · intro h t ht
    exact ⟨L₁.hasFDerivAt.comp_hasDerivWithinAt t (h t ht),
      L₂.hasFDerivAt.comp_hasDerivWithinAt t (h t ht)⟩

/-- Componentwise derivative characterization of `IsContinuousMTSol`. -/
theorem isContinuousMTSol_iff_forall {a : ℝ → ℝ} {κ : ℝ} {X V : ℝ → ParticleEnsemble N d} :
    IsContinuousMTSol a κ X V ↔ ∀ t ∈ Set.Ici (0 : ℝ), ∀ i : Fin N,
      HasDerivWithinAt (fun s ↦ X s i) (V t i) (Set.Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ V s i)
        (κ • ∑ j : Fin N, commWeight a (X t) i j • (V t j - V t i)) (Set.Ici 0) t := by
  let P : Fin N → ParticleEnsemble N d →L[ℝ] EuclideanSpace ℝ (Fin d) := fun i ↦
    PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i
  let I : (Fin N → EuclideanSpace ℝ (Fin d)) →L[ℝ] ParticleEnsemble N d :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
  constructor
  · intro h t ht i
    exact ⟨(P i).hasFDerivAt.comp_hasDerivWithinAt t (h t ht).1,
      (P i).hasFDerivAt.comp_hasDerivWithinAt t (h t ht).2⟩
  · intro h t ht
    have hx : HasDerivWithinAt (fun s i ↦ X s i) (fun i ↦ V t i) (Set.Ici 0) t :=
      hasDerivWithinAt_pi.2 fun i ↦ (h t ht i).1
    have hv : HasDerivWithinAt (fun s i ↦ V s i)
        (fun i ↦ mtVelRHS a κ (X t) (V t) i) (Set.Ici 0) t :=
      hasDerivWithinAt_pi.2 fun i ↦ (h t ht i).2
    exact ⟨I.hasFDerivAt.comp_hasDerivWithinAt t hx,
      I.hasFDerivAt.comp_hasDerivWithinAt t hv⟩

/-- Definition 2.3: asymptotic mono-cluster flocking for a continuous particle evolution `(X, V)`.
The spatial diameter `𝒟(X(t))` is uniformly bounded on `[0, ∞)` and the velocity diameter
`𝒟(V(t))` converges to `0` as `t → ∞`. -/
def IsMonoClusterFlocking [NeZero N] (X V : ℝ → ParticleEnsemble N d) : Prop :=
  BddAbove (Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ diamEnsemble (X t.1))) ∧
    Tendsto (fun t ↦ diamEnsemble (V t)) atTop (𝓝 0)

lemma isMonoClusterFlocking_def [NeZero N] (X V : ℝ → ParticleEnsemble N d) :
    IsMonoClusterFlocking X V =
      (BddAbove (Set.range (fun t : {t : ℝ // 0 ≤ t} ↦ diamEnsemble (X t.1))) ∧
        Tendsto (fun t ↦ diamEnsemble (V t)) atTop (𝓝 0)) := rfl

@[simp, grind =]
lemma isMonoClusterFlocking_iff [NeZero N] {X V : ℝ → ParticleEnsemble N d} :
    IsMonoClusterFlocking X V ↔
      (∃ D : ℝ, ∀ t ≥ 0, diamEnsemble (X t) ≤ D) ∧
        Tendsto (fun t ↦ diamEnsemble (V t)) atTop (𝓝 0) := by
  rw [isMonoClusterFlocking_def]
  constructor
  · rintro ⟨⟨D, hD⟩, hlim⟩
    exact ⟨⟨D, fun t ht ↦ hD ⟨⟨t, ht⟩, rfl⟩⟩, hlim⟩
  · rintro ⟨⟨D, hD⟩, hlim⟩
    exact ⟨⟨D, by rintro _ ⟨⟨t, ht⟩, rfl⟩; exact hD t ht⟩, hlim⟩

end ContinuousModels

/-! ### 4. Forward-Euler Discrete Motsch–Tadmor Model and Flocking Parameters -/

section DiscreteModel

variable {N d : ℕ}

/-- One step of the forward-Euler discrete Motsch–Tadmor scheme with step size `h`:
`Φ_h(X, V) = (X + h • V, V + h • mtVelRHS a κ X V)`. -/
noncomputable def discreteMTStep (a : ℝ → ℝ) (κ h : ℝ) (z : MTPhaseSpace N d) :
    MTPhaseSpace N d :=
  forwardEulerStep (mtVectorField a κ) h z

lemma discreteMTStep_def (a : ℝ → ℝ) (κ h : ℝ) (z : MTPhaseSpace N d) :
    discreteMTStep a κ h z = forwardEulerStep (mtVectorField a κ) h z := rfl

@[simp, grind =]
lemma discreteMTStep_fst (a : ℝ → ℝ) (κ h : ℝ) (z : MTPhaseSpace N d) :
    (discreteMTStep a κ h z).fst = z.fst + h • z.snd := rfl

@[simp, grind =]
lemma discreteMTStep_snd (a : ℝ → ℝ) (κ h : ℝ) (z : MTPhaseSpace N d) :
    (discreteMTStep a κ h z).snd = z.snd + h • mtVelRHS a κ z.fst z.snd := rfl

/-- The explicit global trajectory of the forward-Euler discrete Motsch–Tadmor model starting from
initial state `(X₀, V₀)`. -/
noncomputable def discreteMTSol (a : ℝ → ℝ) (κ h : ℝ)
    (X₀ V₀ : ParticleEnsemble N d) (n : ℕ) : MTPhaseSpace N d :=
  (discreteMTStep a κ h)^[n] (WithLp.toLp 2 (X₀, V₀))

lemma discreteMTSol_def (a : ℝ → ℝ) (κ h : ℝ) (X₀ V₀ : ParticleEnsemble N d) (n : ℕ) :
    discreteMTSol a κ h X₀ V₀ n = (discreteMTStep a κ h)^[n] (WithLp.toLp 2 (X₀, V₀)) := rfl

@[simp, grind =]
lemma discreteMTSol_zero (a : ℝ → ℝ) (κ h : ℝ) (X₀ V₀ : ParticleEnsemble N d) :
    discreteMTSol a κ h X₀ V₀ 0 = WithLp.toLp 2 (X₀, V₀) := rfl

@[simp, grind =]
lemma discreteMTSol_succ (a : ℝ → ℝ) (κ h : ℝ) (X₀ V₀ : ParticleEnsemble N d) (n : ℕ) :
    discreteMTSol a κ h X₀ V₀ (n + 1) = discreteMTStep a κ h (discreteMTSol a κ h X₀ V₀ n) := by
  rw [discreteMTSol_def, Function.iterate_succ_apply', ← discreteMTSol_def]

/-- Predicate asserting that sequences `X, V : ℕ → ParticleEnsemble N d` satisfy the discrete
Motsch–Tadmor recurrence for all `n : ℕ`. -/
def IsDiscreteMTSol (a : ℝ → ℝ) (κ h : ℝ) (X V : ℕ → ParticleEnsemble N d) : Prop :=
  ∀ n : ℕ,
    X (n + 1) = X n + h • V n ∧
    V (n + 1) = V n + h • mtVelRHS a κ (X n) (V n)

lemma isDiscreteMTSol_def (a : ℝ → ℝ) (κ h : ℝ) (X V : ℕ → ParticleEnsemble N d) :
    IsDiscreteMTSol a κ h X V = ∀ n : ℕ,
      X (n + 1) = X n + h • V n ∧ V (n + 1) = V n + h • mtVelRHS a κ (X n) (V n) := rfl

@[simp, grind =]
lemma isDiscreteMTSol_iff {a : ℝ → ℝ} {κ h : ℝ} {X V : ℕ → ParticleEnsemble N d} :
    IsDiscreteMTSol a κ h X V ↔ ∀ n : ℕ,
      X (n + 1) = X n + h • V n ∧ V (n + 1) = V n + h • mtVelRHS a κ (X n) (V n) := Iff.rfl

/-- Componentwise recurrence characterization of `IsDiscreteMTSol`. -/
theorem isDiscreteMTSol_iff_forall {a : ℝ → ℝ} {κ h : ℝ}
    {X V : ℕ → ParticleEnsemble N d} :
    IsDiscreteMTSol a κ h X V ↔ ∀ n : ℕ, ∀ i : Fin N,
      X (n + 1) i = X n i + h • V n i ∧
      V (n + 1) i =
        V n i + (h * κ) • ∑ j : Fin N, commWeight a (X n) i j • (V n j - V n i) := by
  constructor
  · intro hsol n i
    obtain ⟨hx, hv⟩ := hsol n
    refine ⟨?_, ?_⟩
    · simpa only [PiLp.add_apply, PiLp.smul_apply] using
        congrArg (fun z : ParticleEnsemble N d ↦ z i) hx
    · have hvi := congrArg (fun z : ParticleEnsemble N d ↦ z i) hv
      simpa only [PiLp.add_apply, PiLp.smul_apply, mtVelRHS_apply, smul_smul] using hvi
  · intro hsol n
    refine ⟨PiLp.ext fun i ↦ (hsol n i).1, PiLp.ext fun i ↦ ?_⟩
    simpa only [PiLp.add_apply, PiLp.smul_apply, mtVelRHS_apply, smul_smul] using (hsol n i).2

/-- The explicit iterate sequence `discreteMTSol` is a solution to the discrete MT recurrence. -/
theorem isDiscreteMTSol_discreteMTSol (a : ℝ → ℝ) (κ h : ℝ)
    (X₀ V₀ : ParticleEnsemble N d) :
    IsDiscreteMTSol a κ h
      (fun n ↦ (discreteMTSol a κ h X₀ V₀ n).fst)
      (fun n ↦ (discreteMTSol a κ h X₀ V₀ n).snd) := fun n ↦ by
  dsimp only
  rw [discreteMTSol_succ]
  exact ⟨rfl, rfl⟩

/-- Any discrete MT solution coincides with `discreteMTSol` from its initial data `(X 0, V 0)`. -/
theorem IsDiscreteMTSol.eq_discreteMTSol {a : ℝ → ℝ} {κ h : ℝ}
    {X V : ℕ → ParticleEnsemble N d} (hsol : IsDiscreteMTSol a κ h X V) (n : ℕ) :
    WithLp.toLp 2 (X n, V n) = discreteMTSol a κ h (X 0) (V 0) n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [discreteMTSol_succ, ← ih]
    apply WithLp.ofLp_injective 2
    exact Prod.ext (hsol k).1 (hsol k).2

/-- Telescoping representation of positions in a discrete MT solution. -/
theorem IsDiscreteMTSol.pos_eq_add_sum {a : ℝ → ℝ} {κ h : ℝ}
    {X V : ℕ → ParticleEnsemble N d} (hsol : IsDiscreteMTSol a κ h X V) (n : ℕ) (i : Fin N) :
    X n i = X 0 i + h • ∑ m ∈ Finset.range n, V m i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [((isDiscreteMTSol_iff_forall.mp hsol) k i).1, ih, Finset.sum_range_succ, smul_add,
      add_assoc]

/-- Telescoping representation of velocities in a discrete MT solution. -/
theorem IsDiscreteMTSol.vel_eq_add_sum {a : ℝ → ℝ} {κ h : ℝ}
    {X V : ℕ → ParticleEnsemble N d} (hsol : IsDiscreteMTSol a κ h X V) (n : ℕ) (i : Fin N) :
    V n i = V 0 i +
      (h * κ) • ∑ m ∈ Finset.range n,
        ∑ j : Fin N, commWeight a (X m) i j • (V m j - V m i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [((isDiscreteMTSol_iff_forall.mp hsol) k i).2]
    nth_rw 1 [ih]
    rw [Finset.sum_range_succ, smul_add, add_assoc]

/-- Convex-hull uniform velocity norm bound for the discrete MT model when `0 ≤ h * κ ≤ 1`:
`max_i ‖v_i(n)‖ ≤ max_i ‖v_i(0)‖`. -/
theorem IsDiscreteMTSol.norm_vel_le [NeZero N] {a : ℝ → ℝ} {κ h : ℝ}
    {X V : ℕ → ParticleEnsemble N d} (hsol : IsDiscreteMTSol a κ h X V)
    (ha : ∀ r, 0 ≤ r → 0 < a r) (hhκ₀ : 0 ≤ h * κ) (hhκ₁ : h * κ ≤ 1) :
    ∀ n : ℕ, ∀ i : Fin N,
      ‖V n i‖ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖V 0 j‖) := by
  set R := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖V 0 j‖)
  intro n
  induction n with
  | zero =>
    intro i
    exact Finset.le_sup' (fun j ↦ ‖V 0 j‖) (Finset.mem_univ i)
  | succ k ih =>
    intro i
    have hstep := ((isDiscreteMTSol_iff_forall.mp hsol) k i).2
    have hsum1 : ∑ j : Fin N, commWeight a (X k) i j = 1 := sum_commWeight_eq_one ha (X k) i
    have hrew :
        V k i + (h * κ) • ∑ j : Fin N, commWeight a (X k) i j • (V k j - V k i) =
          (1 - h * κ) • V k i + (h * κ) • ∑ j : Fin N, commWeight a (X k) i j • V k j := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul, smul_sub,
        sub_smul, one_smul]
      abel
    rw [hstep, hrew]
    have hw_nonneg : ∀ j : Fin N, 0 ≤ commWeight a (X k) i j := fun j ↦
      commWeight_nonneg (fun r hr ↦ (ha r hr).le) (X k) i j
    have havg : ‖∑ j : Fin N, commWeight a (X k) i j • V k j‖ ≤ R := by
      calc
        ‖∑ j : Fin N, commWeight a (X k) i j • V k j‖
            ≤ ∑ j : Fin N, ‖commWeight a (X k) i j • V k j‖ := norm_sum_le _ _
        _ = ∑ j : Fin N, commWeight a (X k) i j * ‖V k j‖ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (hw_nonneg j)]
        _ ≤ ∑ j : Fin N, commWeight a (X k) i j * R :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (hw_nonneg j)
        _ = (∑ j : Fin N, commWeight a (X k) i j) * R := by rw [← Finset.sum_mul]
        _ = R := by rw [hsum1, one_mul]
    calc
      ‖(1 - h * κ) • V k i + (h * κ) • ∑ j : Fin N, commWeight a (X k) i j • V k j‖
          ≤ ‖(1 - h * κ) • V k i‖ +
              ‖(h * κ) • ∑ j : Fin N, commWeight a (X k) i j • V k j‖ :=
            norm_add_le _ _
      _ = (1 - h * κ) * ‖V k i‖ +
            (h * κ) * ‖∑ j : Fin N, commWeight a (X k) i j • V k j‖ := by
            rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hhκ₁), norm_smul,
              Real.norm_of_nonneg hhκ₀]
      _ ≤ (1 - h * κ) * R + (h * κ) * R :=
            add_le_add (mul_le_mul_of_nonneg_left (ih i) (sub_nonneg.mpr hhκ₁))
              (mul_le_mul_of_nonneg_left havg hhκ₀)
      _ = R := by ring

end DiscreteModel

/-! ### 5. Flocking Parameters and Threshold Functions -/

section FlockingParams

variable {N : ℕ}

/-- Lipschitz constant `‖φ‖_{\mathrm{Lip}} = (Lₐ / (N c₁)) (1 + c₂ / c₁)` of the normalized
communication weight from Lemma 3.1. -/
noncomputable def phiLip (c₁ c₂ Lₐ : ℝ) (N : ℕ) : ℝ :=
  Lₐ / ((N : ℝ) * c₁) * (1 + c₂ / c₁)

lemma phiLip_def (c₁ c₂ Lₐ : ℝ) (N : ℕ) :
    phiLip c₁ c₂ Lₐ N = Lₐ / ((N : ℝ) * c₁) * (1 + c₂ / c₁) := rfl

/-- Positivity of `phiLip` for `N ≥ 1` and `c₁, c₂, Lₐ > 0`. -/
theorem phiLip_pos [NeZero N] {c₁ c₂ Lₐ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hLₐ : 0 < Lₐ) :
    0 < phiLip c₁ c₂ Lₐ N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [phiLip_def]
  positivity

/-- Identity `N * phiLip = (Lₐ / c₁) * (1 + c₂ / c₁)` for `N ≥ 1`. -/
theorem mul_phiLip [NeZero N] (c₁ c₂ Lₐ : ℝ) :
    (N : ℝ) * phiLip c₁ c₂ Lₐ N = (Lₐ / c₁) * (1 + c₂ / c₁) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [phiLip_def]
  field_simp

/-- Spatial discrepancy threshold `M = 1 / (4 N ‖φ‖_{\mathrm{Lip}})` from Theorem 3.5. -/
noncomputable def flockingThreshold (c₁ c₂ Lₐ : ℝ) (N : ℕ) : ℝ :=
  1 / (4 * (N : ℝ) * phiLip c₁ c₂ Lₐ N)

lemma flockingThreshold_def (c₁ c₂ Lₐ : ℝ) (N : ℕ) :
    flockingThreshold c₁ c₂ Lₐ N = 1 / (4 * (N : ℝ) * phiLip c₁ c₂ Lₐ N) := rfl

/-- Positivity of `flockingThreshold` for `N ≥ 1` and `c₁, c₂, Lₐ > 0`. -/
theorem flockingThreshold_pos [NeZero N] {c₁ c₂ Lₐ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hLₐ : 0 < Lₐ) : 0 < flockingThreshold c₁ c₂ Lₐ N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hphi : 0 < phiLip c₁ c₂ Lₐ N := phiLip_pos hc₁ hc₂ hLₐ
  rw [flockingThreshold_def]
  positivity

/-- Damping profile `ψ(s) = 1 - ‖φ‖_{\mathrm{Lip}} N s`. -/
noncomputable def psiDecay (c₁ c₂ Lₐ : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  1 - phiLip c₁ c₂ Lₐ N * (N : ℝ) * s

lemma psiDecay_def (c₁ c₂ Lₐ : ℝ) (N : ℕ) (s : ℝ) :
    psiDecay c₁ c₂ Lₐ N s = 1 - phiLip c₁ c₂ Lₐ N * (N : ℝ) * s := rfl

@[simp, grind =]
lemma psiDecay_apply (c₁ c₂ Lₐ : ℝ) (N : ℕ) (s : ℝ) :
    psiDecay c₁ c₂ Lₐ N s = 1 - phiLip c₁ c₂ Lₐ N * (N : ℝ) * s := rfl

/-- Value at threshold: `ψ(M) = 3 / 4` when `N ≥ 1` and `c₁, c₂, Lₐ > 0`. -/
theorem psiDecay_flockingThreshold [NeZero N] {c₁ c₂ Lₐ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hLₐ : 0 < Lₐ) :
    psiDecay c₁ c₂ Lₐ N (flockingThreshold c₁ c₂ Lₐ N) = 3 / 4 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hphi : phiLip c₁ c₂ Lₐ N ≠ 0 := (phiLip_pos hc₁ hc₂ hLₐ).ne'
  rw [psiDecay_apply, flockingThreshold_def]
  field_simp
  norm_num

/-- Strict positivity `ψ(s) > 1 / 2` whenever `s < 2 * M`. -/
theorem half_lt_psiDecay_of_lt_two_mul [NeZero N] {c₁ c₂ Lₐ s : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hLₐ : 0 < Lₐ) (hs : s < 2 * flockingThreshold c₁ c₂ Lₐ N) :
    1 / 2 < psiDecay c₁ c₂ Lₐ N s := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hphi : 0 < phiLip c₁ c₂ Lₐ N := phiLip_pos hc₁ hc₂ hLₐ
  have hmul : phiLip c₁ c₂ Lₐ N * (N : ℝ) * s <
      phiLip c₁ c₂ Lₐ N * (N : ℝ) * (2 * flockingThreshold c₁ c₂ Lₐ N) :=
    mul_lt_mul_of_pos_left hs (mul_pos hphi hN)
  have hval : phiLip c₁ c₂ Lₐ N * (N : ℝ) * (2 * flockingThreshold c₁ c₂ Lₐ N) = 1 / 2 := by
    rw [flockingThreshold_def]
    field_simp [hN.ne', hphi.ne']
    norm_num
  rw [psiDecay_apply]
  linarith

/-- Strict antitonicity of `ψ(s)` for `N ≥ 1` and `c₁, c₂, Lₐ > 0`. -/
theorem psiDecay_strictAnti [NeZero N] {c₁ c₂ Lₐ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hLₐ : 0 < Lₐ) : StrictAnti (psiDecay c₁ c₂ Lₐ N) := by
  intro a b hab
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hphi : 0 < phiLip c₁ c₂ Lₐ N := phiLip_pos hc₁ hc₂ hLₐ
  simp only [psiDecay_apply]
  linarith [mul_lt_mul_of_pos_left hab (mul_pos hphi hN)]

/-- Non-positivity of the Cucker–Smale kinetic energy dissipation rate when
`a ≥ 0` on `[0, ∞)` and `0 ≤ κ`. -/
theorem cs_energy_deriv_nonpos {N d : ℕ} {a : ℝ → ℝ} {κ : ℝ}
    (ha : ∀ r, 0 ≤ r → 0 ≤ a r) (hκ : 0 ≤ κ) (X V : ParticleEnsemble N d) :
    -(κ / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, a ‖X j - X i‖ * ‖V j - V i‖ ^ 2 ≤ 0 := by
  have hsum : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, a ‖X j - X i‖ * ‖V j - V i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (ha _ (norm_nonneg _)) (sq_nonneg _)
  have hfac : 0 ≤ κ / (N : ℝ) := div_nonneg hκ (Nat.cast_nonneg N)
  nlinarith

private lemma isMTKernel_tent : IsMTKernel (fun r : ℝ ↦ max 1 (2 - max r 0)) 1 2 1 := by
  refine ⟨zero_lt_one, zero_lt_two, zero_lt_one, fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
  · rw [max_eq_left hr]
    exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
  · rw [max_eq_left hr₁, max_eq_left hr₂]
    cases h1 : le_total (2 - r₁) 1 <;> cases h2 : le_total (2 - r₂) 1
    · rw [max_eq_left ‹2 - r₁ ≤ 1›, max_eq_left ‹2 - r₂ ≤ 1›, sub_self, abs_zero]
      exact mul_nonneg zero_le_one (abs_nonneg _)
    · rw [max_eq_left ‹2 - r₁ ≤ 1›, max_eq_right ‹1 ≤ 2 - r₂›, abs_le]
      constructor <;> cases le_total r₁ r₂ <;>
        simp only [abs_of_nonneg (sub_nonneg.mpr ‹_›), abs_of_nonpos (sub_nonpos.mpr ‹_›)] <;>
        linarith
    · rw [max_eq_right ‹1 ≤ 2 - r₁›, max_eq_left ‹2 - r₂ ≤ 1›, abs_le]
      constructor <;> cases le_total r₁ r₂ <;>
        simp only [abs_of_nonneg (sub_nonneg.mpr ‹_›), abs_of_nonpos (sub_nonpos.mpr ‹_›)] <;>
        linarith
    · rw [max_eq_right ‹1 ≤ 2 - r₁›, max_eq_right ‹1 ≤ 2 - r₂›]
      have h : |(2 - r₁) - (2 - r₂)| = |r₁ - r₂| := by
        rw [show (2 - r₁) - (2 - r₂) = -(r₁ - r₂) by ring, abs_neg]
      linarith

/-- Asymmetry of the normalized communication weights (`φ_{i₀ j₀} ≠ φ_{j₀ i₀}`) in general:
for `N = 3`, `d = 1`, there exist an `IsMTKernel` weight `a` and configuration `X` such that
`commWeight a X 0 2 ≠ commWeight a X 2 0`. -/
theorem exists_commWeight_ne_symm :
    ∃ (a : ℝ → ℝ) (X : ParticleEnsemble 3 1),
      IsMTKernel a 1 2 1 ∧ commWeight a X 0 2 ≠ commWeight a X 2 0 := by
  let a : ℝ → ℝ := fun r ↦ max 1 (2 - max r 0)
  let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun c ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ c)
  have hnorm_e : ∀ c₁ c₂ : ℝ, ‖e c₁ - e c₂‖ = |c₁ - c₂| := fun c₁ c₂ ↦ by
    have hsq : ‖e c₁ - e c₂‖ ^ 2 = |c₁ - c₂| ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [e, sq_abs]
    exact le_antisymm (le_of_sq_le_sq hsq.le (abs_nonneg _))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  let X : ParticleEnsemble 3 1 :=
    WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then e 0 else if i = 1 then e 0 else e 1)
  refine ⟨a, X, isMTKernel_tent, ?_⟩
  rw [commWeight_def, commWeight_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [X, Fin.isValue, ↓reduceIte, sub_self, norm_zero,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, hnorm_e]
  norm_num [a]

/-- Non-conservation of total momentum in the Motsch–Tadmor model: there exist an `IsMTKernel`
weight `a` and state `(X, V)` (`N = 3`, `d = 1`, `κ = 1`) such that the total momentum time
derivative `∑ i, mtVelRHS a 1 X V i` is nonzero. -/
theorem exists_mtVelRHS_sum_ne_zero :
    ∃ (a : ℝ → ℝ) (X V : ParticleEnsemble 3 1),
      IsMTKernel a 1 2 1 ∧ ∑ i : Fin 3, mtVelRHS a 1 X V i ≠ 0 := by
  let a : ℝ → ℝ := fun r ↦ max 1 (2 - max r 0)
  let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun c ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ c)
  have hnorm_e : ∀ c₁ c₂ : ℝ, ‖e c₁ - e c₂‖ = |c₁ - c₂| := fun c₁ c₂ ↦ by
    have hsq : ‖e c₁ - e c₂‖ ^ 2 = |c₁ - c₂| ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [e, sq_abs]
    exact le_antisymm (le_of_sq_le_sq hsq.le (abs_nonneg _))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  let X : ParticleEnsemble 3 1 :=
    WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then e 0 else if i = 1 then e 0 else e 1)
  let V : ParticleEnsemble 3 1 :=
    WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then e 1 else e 0)
  refine ⟨a, X, V, isMTKernel_tent, fun hzero ↦ ?_⟩
  have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hzero
  simp only [PiLp.zero_apply, Fin.sum_univ_three, mtVelRHS_apply, one_smul,
    commWeight_def, X, V, e, Fin.isValue, ↓reduceIte, sub_self, norm_zero,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, hnorm_e] at hcoord
  norm_num [a] at hcoord

end FlockingParams

end Papers.arxiv_2408_10213

