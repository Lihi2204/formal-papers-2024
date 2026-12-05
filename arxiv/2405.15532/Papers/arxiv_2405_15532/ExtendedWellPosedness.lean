module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Zinihi, Moulay Rchid Sidi Ammi,
   Matthias Ehrhardt, Ahmed Bachir, "Dynamical Analysis of a Cocaine-Heroin Epidemiological
   Model with Spatial Distributions", arXiv:2405.15532 (v1), https://arxiv.org/abs/2405.15532,
   DOI: https://doi.org/10.1186/s13662-025-03924-w. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15532.ExtendedModel
public import Papers.arxiv_2405_15532.WellPosedness

/-!
# Global Well-Posedness and Strict Positivity for the Extended 6-Compartment SCHR System

This module formalizes Section 7.1 (Theorem 5) of `arXiv:2405.15532v1` for the extended
6-compartment cocaine-heroin reaction-diffusion system `(7.1)`–`(7.3)`: finite-horizon and global
strong existence, unconditional uniqueness, Stampacchia non-negativity, `L^∞` mass-dissipation
bounds, and uniform exponential lower bounds under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_15532.extSchrMinDeathRate`, `extSchrMinDeathRate_def`,
  `extSchrMinDeathRate_pos`: minimum natural death rate `min(η₁, η₂, η₃, η₄, η₅, η₆) > 0`.
- `Papers.arxiv_2405_15532.exists_strongExtSCHRSolution`, `eqOn_of_isStrongExtSCHRSolution`,
  `existsUnique_globalStrongExtSCHRSolution`, `nonneg_and_sum_le_of_isGlobalStrongExtSCHRSolution`,
  `exists_sum_bound_of_isGlobalStrongExtSCHRSolution`,
  `ae_ge_exp_of_isGlobalStrongExtSCHRSolution`: Theorem 5 well-posedness, `L^∞` regularity,
  and strict positivity.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 7.1 (Theorem 5).
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Interval NNReal Topology

/-- Minimum natural death rate `min(η₁, η₂, η₃, η₄, η₅, η₆) > 0` for the extended 6-compartment
SCHR model. -/
def extSchrMinDeathRate (r : ExtEpidemicRates) : ℝ :=
  min (schrMinDeathRate r.toEpidemicRates) (min r.η₅ r.η₆)

theorem extSchrMinDeathRate_def (r : ExtEpidemicRates) :
    extSchrMinDeathRate r = min (schrMinDeathRate r.toEpidemicRates) (min r.η₅ r.η₆) := by rfl

/-- Positivity of `extSchrMinDeathRate r`. -/
theorem extSchrMinDeathRate_pos (r : ExtEpidemicRates) : 0 < extSchrMinDeathRate r := by
  rw [extSchrMinDeathRate_def]
  exact lt_min (schrMinDeathRate_pos r.toEpidemicRates) (lt_min r.η₅_pos r.η₆_pos)

private lemma abs_mul_sub_mul_le_sum6 {m : ℕ} (y z : Fin m → ℝ) (i j : Fin m) :
    |y i * y j - z i * z j| ≤ (∑ k, |y k| + ∑ k, |z k|) * ∑ k, |y k - z k| := by
  have hprod : |y i * y j - z i * z j| ≤ |y j| * |y i - z i| + |z i| * |y j - z j| := by
    rw [show y i * y j - z i * z j = y j * (y i - z i) + z i * (y j - z j) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
  have hi := Finset.single_le_sum (fun k _ ↦ abs_nonneg (y k - z k)) (Finset.mem_univ i)
  have hj := Finset.single_le_sum (fun k _ ↦ abs_nonneg (y k - z k)) (Finset.mem_univ j)
  have hyj := Finset.single_le_sum (fun k _ ↦ abs_nonneg (y k)) (Finset.mem_univ j)
  have hzi := Finset.single_le_sum (fun k _ ↦ abs_nonneg (z k)) (Finset.mem_univ i)
  have h1 : |y j| * |y i - z i| + |z i| * |y j - z j| ≤ (|y j| + |z i|) * ∑ k, |y k - z k| := by
    nlinarith [abs_nonneg (y j), abs_nonneg (z i)]
  exact hprod.trans (h1.trans (mul_le_mul_of_nonneg_right (by linarith)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))

/-- Quadratic local-Lipschitz estimate for `extSchrReaction r`. -/
theorem extSchrReaction_quadLip (r : ExtEpidemicRates) :
    ∃ L₀ L₁ : ℝ, 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ ∀ (y z : Fin 6 → ℝ) (i : Fin 6),
      |extSchrReaction r y i - extSchrReaction r z i| ≤
        (L₀ + L₁ * (∑ j, |y j| + ∑ j, |z j|)) * ∑ j, |y j - z j| := by
  let L₀ : ℝ := r.η₁ + r.η₂ + r.η₃ + r.η₄ + r.η₅ + r.η₆ + r.σ +
    r.γ₁ + r.γ₂ + r.γ₃ + r.γ₄ + r.μ₁ + r.μ₂ + r.κ₁ + r.κ₂
  have hη₁ := r.η₁_pos; have hη₂ := r.η₂_pos; have hη₃ := r.η₃_pos; have hη₄ := r.η₄_pos
  have hη₅ := r.η₅_pos; have hη₆ := r.η₆_pos; have hσ := r.σ_pos; have hβ := r.β_pos
  have hγ₁ := r.γ₁_pos; have hγ₂ := r.γ₂_pos; have hγ₃ := r.γ₃_pos; have hγ₄ := r.γ₄_pos
  have hμ₁ := r.μ₁_pos; have hμ₂ := r.μ₂_pos; have hκ₁ := r.κ₁_pos; have hκ₂ := r.κ₂_pos
  refine ⟨L₀, r.β, by positivity, hβ.le, fun y z i ↦ ?_⟩
  let S : ℝ := ∑ k : Fin 6, |y k - z k|
  let B : ℝ := r.β * (∑ k, |y k| + ∑ k, |z k|) * S
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB : 0 ≤ B := by positivity
  have hprod : r.β * |y 0 * y 1 - z 0 * z 1| ≤ B :=
    (mul_le_mul_of_nonneg_left (abs_mul_sub_mul_le_sum6 y z 0 1) hβ.le).trans_eq
      (by dsimp [B, S]; ring)
  have hl : ∀ j : Fin 6, |y j - z j| ≤ S :=
    fun j ↦ Finset.single_le_sum (fun k _ ↦ abs_nonneg (y k - z k)) (Finset.mem_univ j)
  fin_cases i <;> dsimp only
  · simp only [Fin.zero_eta, extSchrReaction_zero]
    have hdiff : r.Λ - r.β * y 0 * y 1 - r.η₁ * y 0 - (r.Λ - r.β * z 0 * z 1 - r.η₁ * z 0) =
        -(r.β * (y 0 * y 1 - z 0 * z 1)) - r.η₁ * (y 0 - z 0) := by ring
    have h1 : |-(r.β * (y 0 * y 1 - z 0 * z 1)) - r.η₁ * (y 0 - z 0)| ≤
        r.β * |y 0 * y 1 - z 0 * z 1| + r.η₁ * |y 0 - z 0| := by
      calc |-(r.β * (y 0 * y 1 - z 0 * z 1)) - r.η₁ * (y 0 - z 0)|
          ≤ |-(r.β * (y 0 * y 1 - z 0 * z 1))| + |r.η₁ * (y 0 - z 0)| := abs_sub _ _
        _ = r.β * |y 0 * y 1 - z 0 * z 1| + r.η₁ * |y 0 - z 0| := by
          rw [abs_neg, abs_mul, abs_of_pos hβ, abs_mul, abs_of_pos hη₁]
    have h2 : r.η₁ * |y 0 - z 0| ≤ L₀ * S :=
      (mul_le_mul_of_nonneg_left (hl 0) hη₁.le).trans
        (mul_le_mul_of_nonneg_right (by dsimp [L₀]; linarith) hS)
    rw [hdiff]; dsimp only [S, B] at h2 hprod ⊢; linarith
  · simp only [Fin.mk_one, extSchrReaction_one]
    have hdiff : r.β * y 0 * y 1 + r.μ₂ * y 2 - (r.η₂ + r.σ + r.γ₁ + r.μ₁) * y 1 -
        (r.β * z 0 * z 1 + r.μ₂ * z 2 - (r.η₂ + r.σ + r.γ₁ + r.μ₁) * z 1) =
        r.β * (y 0 * y 1 - z 0 * z 1) + r.μ₂ * (y 2 - z 2) -
          (r.η₂ + r.σ + r.γ₁ + r.μ₁) * (y 1 - z 1) := by ring
    have hA : 0 < r.η₂ + r.σ + r.γ₁ + r.μ₁ := by linarith
    have h1 : |r.β * (y 0 * y 1 - z 0 * z 1) + r.μ₂ * (y 2 - z 2) -
          (r.η₂ + r.σ + r.γ₁ + r.μ₁) * (y 1 - z 1)| ≤
        r.β * |y 0 * y 1 - z 0 * z 1| + r.μ₂ * |y 2 - z 2| +
          (r.η₂ + r.σ + r.γ₁ + r.μ₁) * |y 1 - z 1| := by
      calc |r.β * (y 0 * y 1 - z 0 * z 1) + r.μ₂ * (y 2 - z 2) -
            (r.η₂ + r.σ + r.γ₁ + r.μ₁) * (y 1 - z 1)|
          ≤ |r.β * (y 0 * y 1 - z 0 * z 1) + r.μ₂ * (y 2 - z 2)| +
            |(r.η₂ + r.σ + r.γ₁ + r.μ₁) * (y 1 - z 1)| := abs_sub _ _
        _ ≤ (|r.β * (y 0 * y 1 - z 0 * z 1)| + |r.μ₂ * (y 2 - z 2)|) +
            |(r.η₂ + r.σ + r.γ₁ + r.μ₁) * (y 1 - z 1)| := add_le_add (abs_add_le _ _) le_rfl
        _ = r.β * |y 0 * y 1 - z 0 * z 1| + r.μ₂ * |y 2 - z 2| +
            (r.η₂ + r.σ + r.γ₁ + r.μ₁) * |y 1 - z 1| := by
          rw [abs_mul, abs_of_pos hβ, abs_mul, abs_of_pos hμ₂, abs_mul, abs_of_pos hA]
    have h2 : r.μ₂ * |y 2 - z 2| + (r.η₂ + r.σ + r.γ₁ + r.μ₁) * |y 1 - z 1| ≤ L₀ * S := by
      have hsum := add_le_add (mul_le_mul_of_nonneg_left (hl 2) hμ₂.le)
        (mul_le_mul_of_nonneg_left (hl 1) hA.le)
      have hL_ge : r.μ₂ + (r.η₂ + r.σ + r.γ₁ + r.μ₁) ≤ L₀ := by dsimp [L₀]; linarith
      exact hsum.trans (by nlinarith [mul_le_mul_of_nonneg_right hL_ge hS])
    rw [hdiff]; dsimp only [S, B] at h2 hprod ⊢; linarith
  · simp only [Fin.reduceFinMk, extSchrReaction_two]
    have hdiff : r.μ₁ * y 1 - (r.η₅ + r.γ₃ + r.μ₂) * y 2 -
        (r.μ₁ * z 1 - (r.η₅ + r.γ₃ + r.μ₂) * z 2) =
        r.μ₁ * (y 1 - z 1) - (r.η₅ + r.γ₃ + r.μ₂) * (y 2 - z 2) := by ring
    have hA : 0 < r.η₅ + r.γ₃ + r.μ₂ := by linarith
    have h1 : |r.μ₁ * (y 1 - z 1) - (r.η₅ + r.γ₃ + r.μ₂) * (y 2 - z 2)| ≤
        r.μ₁ * |y 1 - z 1| + (r.η₅ + r.γ₃ + r.μ₂) * |y 2 - z 2| := by
      calc |r.μ₁ * (y 1 - z 1) - (r.η₅ + r.γ₃ + r.μ₂) * (y 2 - z 2)|
          ≤ |r.μ₁ * (y 1 - z 1)| + |(r.η₅ + r.γ₃ + r.μ₂) * (y 2 - z 2)| := abs_sub _ _
        _ = r.μ₁ * |y 1 - z 1| + (r.η₅ + r.γ₃ + r.μ₂) * |y 2 - z 2| := by
          rw [abs_mul, abs_of_pos hμ₁, abs_mul, abs_of_pos hA]
    have h2 : r.μ₁ * |y 1 - z 1| + (r.η₅ + r.γ₃ + r.μ₂) * |y 2 - z 2| ≤ L₀ * S := by
      have hsum := add_le_add (mul_le_mul_of_nonneg_left (hl 1) hμ₁.le)
        (mul_le_mul_of_nonneg_left (hl 2) hA.le)
      have hL_ge : r.μ₁ + (r.η₅ + r.γ₃ + r.μ₂) ≤ L₀ := by dsimp [L₀]; linarith
      exact hsum.trans (by nlinarith [mul_le_mul_of_nonneg_right hL_ge hS])
    rw [hdiff]; dsimp only [S, B] at h2 hB ⊢; linarith
  · simp only [Fin.reduceFinMk, extSchrReaction_three]
    have hdiff : r.σ * y 1 + r.κ₂ * y 4 - (r.η₃ + r.γ₂ + r.κ₁) * y 3 -
        (r.σ * z 1 + r.κ₂ * z 4 - (r.η₃ + r.γ₂ + r.κ₁) * z 3) =
        (r.σ * (y 1 - z 1) + r.κ₂ * (y 4 - z 4)) - (r.η₃ + r.γ₂ + r.κ₁) * (y 3 - z 3) := by ring
    have hA : 0 < r.η₃ + r.γ₂ + r.κ₁ := by linarith
    have h1 : |(r.σ * (y 1 - z 1) + r.κ₂ * (y 4 - z 4)) - (r.η₃ + r.γ₂ + r.κ₁) * (y 3 - z 3)| ≤
        r.σ * |y 1 - z 1| + r.κ₂ * |y 4 - z 4| + (r.η₃ + r.γ₂ + r.κ₁) * |y 3 - z 3| := by
      calc |(r.σ * (y 1 - z 1) + r.κ₂ * (y 4 - z 4)) - (r.η₃ + r.γ₂ + r.κ₁) * (y 3 - z 3)|
          ≤ |r.σ * (y 1 - z 1) + r.κ₂ * (y 4 - z 4)| +
            |(r.η₃ + r.γ₂ + r.κ₁) * (y 3 - z 3)| := abs_sub _ _
        _ ≤ (|r.σ * (y 1 - z 1)| + |r.κ₂ * (y 4 - z 4)|) +
            |(r.η₃ + r.γ₂ + r.κ₁) * (y 3 - z 3)| := add_le_add (abs_add_le _ _) le_rfl
        _ = r.σ * |y 1 - z 1| + r.κ₂ * |y 4 - z 4| +
            (r.η₃ + r.γ₂ + r.κ₁) * |y 3 - z 3| := by
          rw [abs_mul, abs_of_pos hσ, abs_mul, abs_of_pos hκ₂, abs_mul, abs_of_pos hA]
    have h2 : r.σ * |y 1 - z 1| + r.κ₂ * |y 4 - z 4| + (r.η₃ + r.γ₂ + r.κ₁) * |y 3 - z 3| ≤
        L₀ * S := by
      have hsum := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hl 1) hσ.le)
        (mul_le_mul_of_nonneg_left (hl 4) hκ₂.le)) (mul_le_mul_of_nonneg_left (hl 3) hA.le)
      have hL_ge : r.σ + r.κ₂ + (r.η₃ + r.γ₂ + r.κ₁) ≤ L₀ := by dsimp [L₀]; linarith
      exact hsum.trans (by nlinarith [mul_le_mul_of_nonneg_right hL_ge hS])
    rw [hdiff]; dsimp only [S, B] at h2 hB ⊢; linarith
  · simp only [Fin.reduceFinMk, extSchrReaction_four]
    have hdiff : r.κ₁ * y 3 - (r.η₆ + r.γ₄ + r.κ₂) * y 4 -
        (r.κ₁ * z 3 - (r.η₆ + r.γ₄ + r.κ₂) * z 4) =
        r.κ₁ * (y 3 - z 3) - (r.η₆ + r.γ₄ + r.κ₂) * (y 4 - z 4) := by ring
    have hA : 0 < r.η₆ + r.γ₄ + r.κ₂ := by linarith
    have h1 : |r.κ₁ * (y 3 - z 3) - (r.η₆ + r.γ₄ + r.κ₂) * (y 4 - z 4)| ≤
        r.κ₁ * |y 3 - z 3| + (r.η₆ + r.γ₄ + r.κ₂) * |y 4 - z 4| := by
      calc |r.κ₁ * (y 3 - z 3) - (r.η₆ + r.γ₄ + r.κ₂) * (y 4 - z 4)|
          ≤ |r.κ₁ * (y 3 - z 3)| + |(r.η₆ + r.γ₄ + r.κ₂) * (y 4 - z 4)| := abs_sub _ _
        _ = r.κ₁ * |y 3 - z 3| + (r.η₆ + r.γ₄ + r.κ₂) * |y 4 - z 4| := by
          rw [abs_mul, abs_of_pos hκ₁, abs_mul, abs_of_pos hA]
    have h2 : r.κ₁ * |y 3 - z 3| + (r.η₆ + r.γ₄ + r.κ₂) * |y 4 - z 4| ≤ L₀ * S := by
      have hsum := add_le_add (mul_le_mul_of_nonneg_left (hl 3) hκ₁.le)
        (mul_le_mul_of_nonneg_left (hl 4) hA.le)
      have hL_ge : r.κ₁ + (r.η₆ + r.γ₄ + r.κ₂) ≤ L₀ := by dsimp [L₀]; linarith
      exact hsum.trans (by nlinarith [mul_le_mul_of_nonneg_right hL_ge hS])
    rw [hdiff]; dsimp only [S, B] at h2 hB ⊢; linarith
  · simp only [Fin.reduceFinMk, extSchrReaction_five]
    have hdiff : r.γ₁ * y 1 + r.γ₂ * y 3 + r.γ₃ * y 2 + r.γ₄ * y 4 - r.η₄ * y 5 -
        (r.γ₁ * z 1 + r.γ₂ * z 3 + r.γ₃ * z 2 + r.γ₄ * z 4 - r.η₄ * z 5) =
        ((r.γ₁ * (y 1 - z 1) + r.γ₂ * (y 3 - z 3)) +
          (r.γ₃ * (y 2 - z 2) + r.γ₄ * (y 4 - z 4))) - r.η₄ * (y 5 - z 5) := by ring
    have h1 : |((r.γ₁ * (y 1 - z 1) + r.γ₂ * (y 3 - z 3)) +
          (r.γ₃ * (y 2 - z 2) + r.γ₄ * (y 4 - z 4))) - r.η₄ * (y 5 - z 5)| ≤
        r.γ₁ * |y 1 - z 1| + r.γ₂ * |y 3 - z 3| + r.γ₃ * |y 2 - z 2| +
          r.γ₄ * |y 4 - z 4| + r.η₄ * |y 5 - z 5| := by
      calc |((r.γ₁ * (y 1 - z 1) + r.γ₂ * (y 3 - z 3)) +
            (r.γ₃ * (y 2 - z 2) + r.γ₄ * (y 4 - z 4))) - r.η₄ * (y 5 - z 5)|
          ≤ |(r.γ₁ * (y 1 - z 1) + r.γ₂ * (y 3 - z 3)) +
              (r.γ₃ * (y 2 - z 2) + r.γ₄ * (y 4 - z 4))| + |r.η₄ * (y 5 - z 5)| := abs_sub _ _
        _ ≤ (|r.γ₁ * (y 1 - z 1) + r.γ₂ * (y 3 - z 3)| +
              |r.γ₃ * (y 2 - z 2) + r.γ₄ * (y 4 - z 4)|) + |r.η₄ * (y 5 - z 5)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ ((|r.γ₁ * (y 1 - z 1)| + |r.γ₂ * (y 3 - z 3)|) +
              (|r.γ₃ * (y 2 - z 2)| + |r.γ₄ * (y 4 - z 4)|)) + |r.η₄ * (y 5 - z 5)| :=
            add_le_add (add_le_add (abs_add_le _ _) (abs_add_le _ _)) le_rfl
        _ = r.γ₁ * |y 1 - z 1| + r.γ₂ * |y 3 - z 3| + r.γ₃ * |y 2 - z 2| +
              r.γ₄ * |y 4 - z 4| + r.η₄ * |y 5 - z 5| := by
            rw [abs_mul, abs_of_pos hγ₁, abs_mul, abs_of_pos hγ₂, abs_mul, abs_of_pos hγ₃,
              abs_mul, abs_of_pos hγ₄, abs_mul, abs_of_pos hη₄]
            ring
    have h2 : r.γ₁ * |y 1 - z 1| + r.γ₂ * |y 3 - z 3| + r.γ₃ * |y 2 - z 2| +
        r.γ₄ * |y 4 - z 4| + r.η₄ * |y 5 - z 5| ≤ L₀ * S := by
      have hsum := add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hl 1)
        hγ₁.le) (mul_le_mul_of_nonneg_left (hl 3) hγ₂.le)) (mul_le_mul_of_nonneg_left (hl 2)
        hγ₃.le)) (mul_le_mul_of_nonneg_left (hl 4) hγ₄.le))
        (mul_le_mul_of_nonneg_left (hl 5) hη₄.le)
      have hL_ge : r.γ₁ + r.γ₂ + r.γ₃ + r.γ₄ + r.η₄ ≤ L₀ := by dsimp [L₀]; linarith
      exact hsum.trans (by nlinarith [mul_le_mul_of_nonneg_right hL_ge hS])
    rw [hdiff]; dsimp only [S, B] at h2 hB ⊢; linarith

/-- Quasi-positivity of `extSchrReaction r` on `ℝ≥0⁶`. -/
theorem extSchrReaction_quasiPos (r : ExtEpidemicRates) :
    ∀ (y : Fin 6 → ℝ) (i : Fin 6), (∀ j, 0 ≤ y j) → y i = 0 → 0 ≤ extSchrReaction r y i := by
  intro y i hy hyi
  fin_cases i
  · change 0 ≤ extSchrReaction r y 0
    rw [extSchrReaction_zero, show y 0 = 0 from hyi]; simp [r.Λ_pos.le]
  · change 0 ≤ extSchrReaction r y 1
    rw [extSchrReaction_one, show y 1 = 0 from hyi]
    simpa using mul_nonneg r.μ₂_pos.le (hy 2)
  · change 0 ≤ extSchrReaction r y 2
    rw [extSchrReaction_two, show y 2 = 0 from hyi]
    simpa using mul_nonneg r.μ₁_pos.le (hy 1)
  · change 0 ≤ extSchrReaction r y 3
    rw [extSchrReaction_three, show y 3 = 0 from hyi]
    simpa using add_nonneg (mul_nonneg r.σ_pos.le (hy 1)) (mul_nonneg r.κ₂_pos.le (hy 4))
  · change 0 ≤ extSchrReaction r y 4
    rw [extSchrReaction_four, show y 4 = 0 from hyi]
    simpa using mul_nonneg r.κ₁_pos.le (hy 3)
  · change 0 ≤ extSchrReaction r y 5
    rw [extSchrReaction_five, show y 5 = 0 from hyi]
    simpa using add_nonneg (add_nonneg (add_nonneg (mul_nonneg r.γ₁_pos.le (hy 1))
      (mul_nonneg r.γ₂_pos.le (hy 3))) (mul_nonneg r.γ₃_pos.le (hy 2)))
      (mul_nonneg r.γ₄_pos.le (hy 4))

/-- Mass-dissipation inequality for `extSchrReaction r` on `ℝ≥0⁶`. -/
theorem extSchrReaction_diss (r : ExtEpidemicRates) :
    ∀ y : Fin 6 → ℝ, (∀ j, 0 ≤ y j) →
      ∑ i : Fin 6, extSchrReaction r y i ≤ r.Λ - extSchrMinDeathRate r * ∑ i : Fin 6, y i := by
  intro y hy
  rw [sum_extSchrReaction]
  have hmin : extSchrMinDeathRate r * ∑ i : Fin 6, y i ≤
      ∑ i : Fin 6, extSchrDeathRate r i * y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hy i)
    rw [extSchrMinDeathRate_def, schrMinDeathRate_def]
    fin_cases i
    · change _ ≤ extSchrDeathRate r 0; rw [extSchrDeathRate_zero]
      exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · change _ ≤ extSchrDeathRate r 1; rw [extSchrDeathRate_one]
      exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · change _ ≤ extSchrDeathRate r 2; rw [extSchrDeathRate_two]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · change _ ≤ extSchrDeathRate r 3; rw [extSchrDeathRate_three]
      exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · change _ ≤ extSchrDeathRate r 4; rw [extSchrDeathRate_four]
      exact (min_le_right _ _).trans (min_le_right _ _)
    · change _ ≤ extSchrDeathRate r 5; rw [extSchrDeathRate_five]
      exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  linarith

private lemma extSchrReaction_lower (r : ExtEpidemicRates) (K : ℝ) (hK : 0 ≤ K) :
    ∃ α : ℝ, 0 < α ∧ ∀ (y : Fin 6 → ℝ) (i : Fin 6),
      (∀ j, 0 ≤ y j ∧ y j ≤ K) → -α * y i ≤ extSchrReaction r y i := by
  let α : ℝ := r.β * K + r.η₁ + r.η₂ + r.η₃ + r.η₄ + r.η₅ + r.η₆ +
    r.σ + r.γ₁ + r.γ₂ + r.γ₃ + r.γ₄ + r.μ₁ + r.μ₂ + r.κ₁ + r.κ₂
  have hΛ := r.Λ_pos; have hβ := r.β_pos; have hμ₁ := r.μ₁_pos; have hμ₂ := r.μ₂_pos
  have hσ := r.σ_pos; have hκ₁ := r.κ₁_pos; have hκ₂ := r.κ₂_pos
  have hγ₁ := r.γ₁_pos; have hγ₂ := r.γ₂_pos; have hγ₃ := r.γ₃_pos; have hγ₄ := r.γ₄_pos
  have hη₁ := r.η₁_pos; have hη₂ := r.η₂_pos; have hη₃ := r.η₃_pos
  have hη₄ := r.η₄_pos; have hη₅ := r.η₅_pos; have hη₆ := r.η₆_pos
  have hβK : 0 ≤ r.β * K := mul_nonneg hβ.le hK
  refine ⟨α, by positivity, fun y i hy ↦ ?_⟩
  fin_cases i
  · change -α * y 0 ≤ extSchrReaction r y 0
    rw [extSchrReaction_zero]
    have h1 : r.β * y 0 * y 1 ≤ r.β * K * y 0 :=
      (mul_le_mul_of_nonneg_left (hy 1).2 (mul_nonneg hβ.le (hy 0).1)).trans_eq (by ring)
    have h2 : (r.β * K + r.η₁) * y 0 ≤ α * y 0 :=
      mul_le_mul_of_nonneg_right (by dsimp [α]; linarith) (hy 0).1
    linarith
  · change -α * y 1 ≤ extSchrReaction r y 1
    rw [extSchrReaction_one]
    have h1 : 0 ≤ r.β * y 0 * y 1 + r.μ₂ * y 2 :=
      add_nonneg (mul_nonneg (mul_nonneg hβ.le (hy 0).1) (hy 1).1) (mul_nonneg hμ₂.le (hy 2).1)
    have h2 : (r.η₂ + r.σ + r.γ₁ + r.μ₁) * y 1 ≤ α * y 1 :=
      mul_le_mul_of_nonneg_right (by dsimp [α]; linarith) (hy 1).1
    linarith
  · change -α * y 2 ≤ extSchrReaction r y 2
    rw [extSchrReaction_two]
    have h1 : 0 ≤ r.μ₁ * y 1 := mul_nonneg hμ₁.le (hy 1).1
    have h2 : (r.η₅ + r.γ₃ + r.μ₂) * y 2 ≤ α * y 2 :=
      mul_le_mul_of_nonneg_right (by dsimp [α]; linarith) (hy 2).1
    linarith
  · change -α * y 3 ≤ extSchrReaction r y 3
    rw [extSchrReaction_three]
    have h1 : 0 ≤ r.σ * y 1 + r.κ₂ * y 4 :=
      add_nonneg (mul_nonneg hσ.le (hy 1).1) (mul_nonneg hκ₂.le (hy 4).1)
    have h2 : (r.η₃ + r.γ₂ + r.κ₁) * y 3 ≤ α * y 3 :=
      mul_le_mul_of_nonneg_right (by dsimp [α]; linarith) (hy 3).1
    linarith
  · change -α * y 4 ≤ extSchrReaction r y 4
    rw [extSchrReaction_four]
    have h1 : 0 ≤ r.κ₁ * y 3 := mul_nonneg hκ₁.le (hy 3).1
    have h2 : (r.η₆ + r.γ₄ + r.κ₂) * y 4 ≤ α * y 4 :=
      mul_le_mul_of_nonneg_right (by dsimp [α]; linarith) (hy 4).1
    linarith
  · change -α * y 5 ≤ extSchrReaction r y 5
    rw [extSchrReaction_five]
    have h1 : 0 ≤ r.γ₁ * y 1 + r.γ₂ * y 3 + r.γ₃ * y 2 + r.γ₄ * y 4 :=
      add_nonneg (add_nonneg (add_nonneg (mul_nonneg hγ₁.le (hy 1).1)
        (mul_nonneg hγ₂.le (hy 3).1)) (mul_nonneg hγ₃.le (hy 2).1))
        (mul_nonneg hγ₄.le (hy 4).1)
    have h2 : r.η₄ * y 5 ≤ α * y 5 := mul_le_mul_of_nonneg_right (by dsimp [α]; linarith) (hy 5).1
    linarith

/-! ### Theorem 5 (`ExtSCHR`, `m = 6`) -/

/-- **Theorem 5 (Finite-horizon existence, non-negativity, `L^∞` regularity, and strict
positivity)**: for any smooth bounded 2D domain `𝒰`, horizon `b > 0`, and non-negative
`ϑ₀ ∈ (H²(𝒰))⁶`, there exists a strong solution of the extended 6-compartment SCHR PDE system on
`[0, b] × 𝒰` satisfying `ϑ_i ≥ 0` a.e., `ϑ_i ∈ L^∞(0, b; H¹(𝒰))`, and `ϑ_i ∈ L^∞(Ω_b)`, and
whenever `c₀ ≤ ϑ₀ i` a.e. with `0 < c₀`, there exists `c_b > 0` with `c_b ≤ ϑ_i` a.e. on `[0, b]`
and on `Ω_b`. -/
theorem exists_strongExtSCHRSolution (r : ExtEpidemicRates)
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {b : ℝ} (hb : 0 < b) (ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2)
    (hϑ₀ : ∀ i : Fin 6, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) :
    ∃ (U_sp : Fin 6 → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b)))
      (U_tm : Fin 6 → BochnerW1p b 2 (SpatialL2 𝒰)) (u : Fin 6 → ℝ → W1p volume 𝒰 2)
      (u_cyl v_dt : Fin 6 → Lp ℝ 2
        (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)),
      IsStrongExtSCHRSolution r 𝒰 b ϑ₀ U_sp U_tm u u_cyl v_dt ∧
      (∀ i : Fin 6, ∀ t ∈ Icc 0 b, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
      (∀ i : Fin 6, MemLp (u i) ∞ (volume.restrict (Ioo (0 : ℝ) b))) ∧
      (∀ i : Fin 6, MemLp (u_cyl i) ∞
        (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)) ∧
      ∀ {c₀ : ℝ}, 0 < c₀ →
        (∀ i : Fin 6, (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀)
          ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
          (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) →
        ∃ c_b : ℝ, 0 < c_b ∧
          (∀ i : Fin 6, ∀ t ∈ Icc 0 b, (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c_b)
            ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
            (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
          ∀ i : Fin 6, (fun _ : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c_b)
            ≤ᵐ[parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b] u_cyl i := by
  obtain ⟨M₀, hM₀, hsum₀⟩ := exists_wkp_sum_bound_le h𝒰 r.Λ_pos (extSchrMinDeathRate_pos r) ϑ₀
  obtain ⟨u, hu_glob, hinv, hloc⟩ := exists_clamped_strong_and_global h𝒰 r.d_pos r.Λ_pos
    (extSchrMinDeathRate_pos r) hM₀ (extSchrReaction_quadLip r) (extSchrReaction_quasiPos r)
    (extSchrReaction_diss r) ϑ₀ hϑ₀ hsum₀
  obtain ⟨U_sp, U_tm, u_cyl, v_dt, hs, hmem_u, hmem_cyl⟩ := hloc b hb
  refine ⟨U_sp, U_tm, u, u_cyl, v_dt, isStrongExtSCHRSolution_iff.mpr hs,
    fun i t ht ↦ (hinv t ht.1).1 i, hmem_u, hmem_cyl, fun {c₀} hc₀_pos hc₀ ↦ ?_⟩
  obtain ⟨α, hα, hlow⟩ := global_exp_lower_of_clamped h𝒰 r.d_pos r.Λ_pos (extSchrMinDeathRate_pos r)
    (extSchrReaction_quadLip r) (extSchrReaction_quasiPos r) (extSchrReaction_diss r)
    (extSchrReaction_lower r) hϑ₀ hu_glob hb hc₀
  let c_b : ℝ := c₀ * Real.exp (-α * b)
  have hcb_pos : 0 < c_b := mul_pos hc₀_pos (Real.exp_pos _)
  have hcb_le : ∀ i : Fin 6, ∀ t ∈ Icc 0 b, (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c_b)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) := fun i t ht ↦
    (hlow i t ht).mono fun _ hx ↦ (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [ht.2])) hc₀_pos.le).trans hx
  have hcyl_sl := (isStrongReactionDiffusionSolution_iff.mp hs).2.2.2.1
  refine ⟨c_b, hcb_pos, hcb_le, fun i ↦ ae_ge_parabolicCylinder_of_slice (u_cyl i) (hcyl_sl i)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hcb_le i t (Ioo_subset_Icc_self ht))⟩

/-- **Theorem 5 (Unconditional finite-horizon uniqueness)**: any two strong solutions of the
extended 6-compartment SCHR PDE system on `[0, b] × 𝒰` with the same initial datum agree on
`Icc 0 b`. -/
theorem eqOn_of_isStrongExtSCHRSolution (r : ExtEpidemicRates)
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {b : ℝ} (hb : 0 < b) {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2}
    {U_sp₁ U_sp₂ : Fin 6 → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b))}
    {U_tm₁ U_tm₂ : Fin 6 → BochnerW1p b 2 (SpatialL2 𝒰)} {u₁ u₂ : Fin 6 → ℝ → W1p volume 𝒰 2}
    {u_cyl₁ v_dt₁ u_cyl₂ v_dt₂ : Fin 6 → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)}
    (h₁ : IsStrongExtSCHRSolution r 𝒰 b ϑ₀ U_sp₁ U_tm₁ u₁ u_cyl₁ v_dt₁)
    (h₂ : IsStrongExtSCHRSolution r 𝒰 b ϑ₀ U_sp₂ U_tm₂ u₂ u_cyl₂ v_dt₂) :
    ∀ i : Fin 6, EqOn (u₁ i) (u₂ i) (Icc 0 b) :=
  eqOn_of_isStrongReactionDiffusionSolution_of_quadratic_lip h𝒰 hb r.d_pos
    (extSchrReaction_quadLip r)
    (isStrongExtSCHRSolution_iff.mp h₁) (isStrongExtSCHRSolution_iff.mp h₂)

/-- **Theorem 5 (Global existence and unconditional uniqueness)**: for any non-negative initial
datum `ϑ₀ ∈ (H²(𝒰))⁶`, there exists a unique global strong solution `u` on `[0, ∞)` of the
extended 6-compartment SCHR PDE system. -/
theorem existsUnique_globalStrongExtSCHRSolution (r : ExtEpidemicRates)
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2)
    (hϑ₀ : ∀ i : Fin 6, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) :
    ∃ u : Fin 6 → ℝ → W1p volume 𝒰 2,
      IsGlobalStrongExtSCHRSolution r 𝒰 ϑ₀ u ∧
      ∀ v : Fin 6 → ℝ → W1p volume 𝒰 2,
        IsGlobalStrongExtSCHRSolution r 𝒰 ϑ₀ v → ∀ i : Fin 6, EqOn (v i) (u i) (Ici 0) := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_global_of_clamped h𝒰 r.d_pos r.Λ_pos
    (extSchrMinDeathRate_pos r) (extSchrReaction_quadLip r) (extSchrReaction_quasiPos r)
    (extSchrReaction_diss r) ϑ₀ hϑ₀
  exact ⟨u, isGlobalStrongExtSCHRSolution_iff.mpr hu,
    fun v hv ↦ huniq v (isGlobalStrongExtSCHRSolution_iff.mp hv)⟩

/-- **Theorem 5 (Explicit-`M₀` non-negativity and `L^∞` mass-dissipation invariant)**: every
global strong solution of the extended 6-compartment SCHR PDE system from non-negative `ϑ₀` with
`∑ i, ϑ₀ i ≤ Λ / η_min + M₀` remains non-negative and satisfies
`∑ i, u i t ≤ Λ / η_min + M₀ exp(-η_min t)` a.e. for all `t ≥ 0`. -/
theorem nonneg_and_sum_le_of_isGlobalStrongExtSCHRSolution (r : ExtEpidemicRates)
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2}
    (hϑ₀ : ∀ i : Fin 6, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hsum₀ : (fun x ↦ ∑ i : Fin 6, (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) x)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun _ ↦ r.Λ / extSchrMinDeathRate r + M₀)
    {u : Fin 6 → ℝ → W1p volume 𝒰 2} (hu : IsGlobalStrongExtSCHRSolution r 𝒰 ϑ₀ u) :
    ∀ t : ℝ, 0 ≤ t →
      (∀ i : Fin 6, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
      (fun x ↦ ∑ i : Fin 6, (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) x)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        fun _ ↦ r.Λ / extSchrMinDeathRate r + M₀ * Real.exp (-extSchrMinDeathRate r * t) :=
  global_invariants_of_clamped h𝒰 r.d_pos r.Λ_pos (extSchrMinDeathRate_pos r) hM₀
    (extSchrReaction_quadLip r) (extSchrReaction_quasiPos r) (extSchrReaction_diss r) ϑ₀ hϑ₀ hsum₀
    (isGlobalStrongExtSCHRSolution_iff.mp hu)

/-- **Theorem 5 (Automatic `H²`-to-`L^∞` mass bound)**: for any non-negative initial datum
`ϑ₀ ∈ (H²(𝒰))⁶`, there exists `M₀ ≥ 0` such that every global strong extended SCHR solution remains
non-negative and satisfies `∑ i, u i t ≤ Λ / η_min + M₀ exp(-η_min t)` a.e. for all `t ≥ 0`. -/
theorem exists_sum_bound_of_isGlobalStrongExtSCHRSolution (r : ExtEpidemicRates)
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2}
    (hϑ₀ : ∀ i : Fin 6, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    {u : Fin 6 → ℝ → W1p volume 𝒰 2} (hu : IsGlobalStrongExtSCHRSolution r 𝒰 ϑ₀ u) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ t : ℝ, 0 ≤ t →
      (∀ i : Fin 6, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
      (fun x ↦ ∑ i : Fin 6, (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) x)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        fun _ ↦ r.Λ / extSchrMinDeathRate r + M₀ * Real.exp (-extSchrMinDeathRate r * t) := by
  obtain ⟨M₀, hM₀, hsum₀⟩ := exists_wkp_sum_bound_le h𝒰 r.Λ_pos (extSchrMinDeathRate_pos r) ϑ₀
  exact ⟨M₀, hM₀, nonneg_and_sum_le_of_isGlobalStrongExtSCHRSolution r h𝒰 hM₀ hϑ₀ hsum₀ hu⟩

/-- **Theorem 5 (Exponential lower bound and strict positivity)**: if `c₀ ≤ ϑ₀ i` a.e. for all
6 compartments, then on any `[0, T]` there exists `α > 0` with `c₀ exp(-α t) ≤ u i t` a.e. -/
theorem ae_ge_exp_of_isGlobalStrongExtSCHRSolution (r : ExtEpidemicRates)
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {ϑ₀ : Fin 6 → Wkp volume 𝒰 2 2}
    (hϑ₀ : ∀ i : Fin 6, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    {u : Fin 6 → ℝ → W1p volume 𝒰 2} (hu : IsGlobalStrongExtSCHRSolution r 𝒰 ϑ₀ u)
    {T c₀ : ℝ} (hT : 0 < T)
    (hc₀ : ∀ i : Fin 6, (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ϑ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) :
    ∃ α : ℝ, 0 < α ∧ ∀ i : Fin 6, ∀ t ∈ Icc 0 T,
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀ * Real.exp (-α * t))
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) :=
  global_exp_lower_of_clamped h𝒰 r.d_pos r.Λ_pos (extSchrMinDeathRate_pos r)
    (extSchrReaction_quadLip r) (extSchrReaction_quasiPos r) (extSchrReaction_diss r)
    (extSchrReaction_lower r) hϑ₀ (isGlobalStrongExtSCHRSolution_iff.mp hu) hT hc₀

end Papers.arxiv_2405_15532
