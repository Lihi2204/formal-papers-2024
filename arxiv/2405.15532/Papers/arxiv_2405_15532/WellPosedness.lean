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

public import Papers.arxiv_2405_15532.ParabolicInvariants

/-!
# Global Well-Posedness and Parabolic A Priori Bounds for the 4-Compartment SCHR System

This module formalizes Section 3 (Theorems 1 and 2) of `arXiv:2405.15532v1` for the 4-compartment
cocaine-heroin system `(2.1)`–`(2.2)`: finite-horizon and global strong existence, unconditional
uniqueness, Stampacchia non-negativity, `L^∞` mass-dissipation bounds, exponential lower bounds, and
the exact parabolic `L²`-square energy identity with 4-norm finiteness, proved under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2405.15532».schrMinDeathRate`, `schrMinDeathRate_def`, `schrMinDeathRate_pos`:
  minimum death rate `η_min = min(η₁, η₂, η₃, η₄) > 0`.
- `Papers.«arxiv-2405.15532».exists_strongSCHRSolution`, `eqOn_of_isStrongSCHRSolution`,
  `existsUnique_globalStrongSCHRSolution`, `nonneg_and_sum_le_of_isGlobalStrongSCHRSolution`,
  `exists_sum_bound_of_isGlobalStrongSCHRSolution`, `ae_ge_exp_of_isGlobalStrongSCHRSolution`:
  Theorem 1 well-posedness, positivity, `L^∞` mass bounds, and exponential lower bounds.
- `Papers.«arxiv-2405.15532».schr_strongSolution_parabolic_bounds`: Theorem 2 parabolic `L²`-square
  energy identity and 4-norm finiteness.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 3 (Theorems 1 and 2).

## Formalization notes

In `paper.tex` lines 500–509 (proof of Theorem 2), integrating
`∫₀ᵗ ∫_𝒰 ∂_τ ψ₁ Δ ψ₁ = (1 / 2) ∫_𝒰 (-|∇ψ₁|² + |∇ψ₁⁰|²)` omits the `1 / 2` factor,
yielding `2 d` instead of `d` on the gradient terms; `schr_strongSolution_parabolic_bounds`
formalizes the exact identity with `r.d`.
-/

public section

namespace Papers.arxiv_2405_15532

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Interval NNReal Topology

private lemma isFiniteMeasure_restrict_Ioo_schr (b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegral_congr_Ioo_schr {f g : ℝ → ℝ} {b t : ℝ} (ht : t ∈ Icc 0 b)
    (hfg : f =ᵐ[volume.restrict (Ioo 0 b)] g) :
    ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, g s := by
  refine intervalIntegral.integral_congr_ae ?_
  have h1 := (ae_restrict_iff' measurableSet_Ioo).mp hfg
  have hne : ∀ᵐ s ∂volume, s ≠ t := by rw [ae_iff]; simp
  filter_upwards [h1, hne] with s hs hst hmem
  rw [uIoc_of_le ht.1] at hmem
  exact hs ⟨hmem.1, (lt_of_le_of_ne hmem.2 hst).trans_le ht.2⟩

/-- Minimum death rate `η_min = min(η₁, η₂, η₃, η₄) > 0` for the 4-compartment SCHR model. -/
def schrMinDeathRate (r : EpidemicRates) : ℝ :=
  min (min r.η₁ r.η₂) (min r.η₃ r.η₄)

theorem schrMinDeathRate_def (r : EpidemicRates) :
    schrMinDeathRate r = min (min r.η₁ r.η₂) (min r.η₃ r.η₄) := by rfl

/-- Positivity of `schrMinDeathRate r`. -/
theorem schrMinDeathRate_pos (r : EpidemicRates) : 0 < schrMinDeathRate r := by
  rw [schrMinDeathRate_def]
  exact lt_min (lt_min r.η₁_pos r.η₂_pos) (lt_min r.η₃_pos r.η₄_pos)

private lemma abs_mul_sub_mul_le_sum4 {m : ℕ} (y z : Fin m → ℝ) (i j : Fin m) :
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

/-- Quadratic local-Lipschitz estimate for `schrReaction r`. -/
theorem schrReaction_quadLip (r : EpidemicRates) :
    ∃ L₀ L₁ : ℝ, 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ ∀ (y z : Fin 4 → ℝ) (i : Fin 4),
      |schrReaction r y i - schrReaction r z i| ≤
        (L₀ + L₁ * (∑ j, |y j| + ∑ j, |z j|)) * ∑ j, |y j - z j| := by
  let L₀ : ℝ := r.η₁ + r.η₂ + r.η₃ + r.η₄ + r.σ + r.γ₁ + r.γ₂
  have hη₁ := r.η₁_pos; have hη₂ := r.η₂_pos; have hη₃ := r.η₃_pos; have hη₄ := r.η₄_pos
  have hσ := r.σ_pos; have hγ₁ := r.γ₁_pos; have hγ₂ := r.γ₂_pos; have hβ := r.β_pos
  refine ⟨L₀, r.β, by positivity, hβ.le, fun y z i ↦ ?_⟩
  let S : ℝ := ∑ k : Fin 4, |y k - z k|
  let B : ℝ := r.β * (∑ k, |y k| + ∑ k, |z k|) * S
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB : 0 ≤ B := by positivity
  have hprod : r.β * |y 0 * y 1 - z 0 * z 1| ≤ B :=
    (mul_le_mul_of_nonneg_left (abs_mul_sub_mul_le_sum4 y z 0 1) hβ.le).trans_eq
      (by dsimp [B, S]; ring)
  have hl : ∀ j : Fin 4, |y j - z j| ≤ S :=
    fun j ↦ Finset.single_le_sum (fun k _ ↦ abs_nonneg (y k - z k)) (Finset.mem_univ j)
  fin_cases i <;> dsimp only
  · simp only [Fin.zero_eta, schrReaction_zero]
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
  · simp only [Fin.mk_one, schrReaction_one]
    have hdiff : r.β * y 0 * y 1 - (r.η₂ + r.σ + r.γ₁) * y 1 -
        (r.β * z 0 * z 1 - (r.η₂ + r.σ + r.γ₁) * z 1) =
        r.β * (y 0 * y 1 - z 0 * z 1) - (r.η₂ + r.σ + r.γ₁) * (y 1 - z 1) := by ring
    have hA : 0 < r.η₂ + r.σ + r.γ₁ := by linarith
    have h1 : |r.β * (y 0 * y 1 - z 0 * z 1) - (r.η₂ + r.σ + r.γ₁) * (y 1 - z 1)| ≤
        r.β * |y 0 * y 1 - z 0 * z 1| + (r.η₂ + r.σ + r.γ₁) * |y 1 - z 1| := by
      calc |r.β * (y 0 * y 1 - z 0 * z 1) - (r.η₂ + r.σ + r.γ₁) * (y 1 - z 1)|
          ≤ |r.β * (y 0 * y 1 - z 0 * z 1)| + |(r.η₂ + r.σ + r.γ₁) * (y 1 - z 1)| := abs_sub _ _
        _ = r.β * |y 0 * y 1 - z 0 * z 1| + (r.η₂ + r.σ + r.γ₁) * |y 1 - z 1| := by
          rw [abs_mul, abs_of_pos hβ, abs_mul, abs_of_pos hA]
    have h2 : (r.η₂ + r.σ + r.γ₁) * |y 1 - z 1| ≤ L₀ * S :=
      (mul_le_mul_of_nonneg_left (hl 1) hA.le).trans
        (mul_le_mul_of_nonneg_right (by dsimp [L₀]; linarith) hS)
    rw [hdiff]; dsimp only [S, B] at h2 hprod ⊢; linarith
  · simp only [Fin.reduceFinMk, schrReaction_two]
    have hdiff : -(r.η₃ + r.γ₂) * y 2 + r.σ * y 1 - (-(r.η₃ + r.γ₂) * z 2 + r.σ * z 1) =
        r.σ * (y 1 - z 1) - (r.η₃ + r.γ₂) * (y 2 - z 2) := by ring
    have hA : 0 < r.η₃ + r.γ₂ := by linarith
    have h1 : |r.σ * (y 1 - z 1) - (r.η₃ + r.γ₂) * (y 2 - z 2)| ≤
        r.σ * |y 1 - z 1| + (r.η₃ + r.γ₂) * |y 2 - z 2| := by
      calc |r.σ * (y 1 - z 1) - (r.η₃ + r.γ₂) * (y 2 - z 2)|
          ≤ |r.σ * (y 1 - z 1)| + |(r.η₃ + r.γ₂) * (y 2 - z 2)| := abs_sub _ _
        _ = r.σ * |y 1 - z 1| + (r.η₃ + r.γ₂) * |y 2 - z 2| := by
          rw [abs_mul, abs_of_pos hσ, abs_mul, abs_of_pos hA]
    have h2 : r.σ * |y 1 - z 1| + (r.η₃ + r.γ₂) * |y 2 - z 2| ≤ L₀ * S := by
      have hsum := add_le_add (mul_le_mul_of_nonneg_left (hl 1) hσ.le)
        (mul_le_mul_of_nonneg_left (hl 2) hA.le)
      have hL_ge : r.σ + (r.η₃ + r.γ₂) ≤ L₀ := by dsimp [L₀]; linarith
      exact hsum.trans (by nlinarith [mul_le_mul_of_nonneg_right hL_ge hS])
    rw [hdiff]; dsimp only [S, B] at h2 hB ⊢; linarith
  · simp only [Fin.reduceFinMk, schrReaction_three]
    have hdiff : r.γ₁ * y 1 + r.γ₂ * y 2 - r.η₄ * y 3 - (r.γ₁ * z 1 + r.γ₂ * z 2 - r.η₄ * z 3) =
        (r.γ₁ * (y 1 - z 1) + r.γ₂ * (y 2 - z 2)) - r.η₄ * (y 3 - z 3) := by ring
    have h1 : |(r.γ₁ * (y 1 - z 1) + r.γ₂ * (y 2 - z 2)) - r.η₄ * (y 3 - z 3)| ≤
        r.γ₁ * |y 1 - z 1| + r.γ₂ * |y 2 - z 2| + r.η₄ * |y 3 - z 3| := by
      calc |(r.γ₁ * (y 1 - z 1) + r.γ₂ * (y 2 - z 2)) - r.η₄ * (y 3 - z 3)|
          ≤ |r.γ₁ * (y 1 - z 1) + r.γ₂ * (y 2 - z 2)| + |r.η₄ * (y 3 - z 3)| := abs_sub _ _
        _ ≤ (|r.γ₁ * (y 1 - z 1)| + |r.γ₂ * (y 2 - z 2)|) + |r.η₄ * (y 3 - z 3)| :=
          add_le_add (abs_add_le _ _) le_rfl
        _ = r.γ₁ * |y 1 - z 1| + r.γ₂ * |y 2 - z 2| + r.η₄ * |y 3 - z 3| := by
          rw [abs_mul, abs_of_pos hγ₁, abs_mul, abs_of_pos hγ₂, abs_mul, abs_of_pos hη₄]
    have h2 : r.γ₁ * |y 1 - z 1| + r.γ₂ * |y 2 - z 2| + r.η₄ * |y 3 - z 3| ≤ L₀ * S := by
      have hsum := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hl 1) hγ₁.le)
        (mul_le_mul_of_nonneg_left (hl 2) hγ₂.le)) (mul_le_mul_of_nonneg_left (hl 3) hη₄.le)
      have hL_ge : r.γ₁ + r.γ₂ + r.η₄ ≤ L₀ := by dsimp [L₀]; linarith
      exact hsum.trans (by nlinarith [mul_le_mul_of_nonneg_right hL_ge hS])
    rw [hdiff]; dsimp only [S, B] at h2 hB ⊢; linarith

/-- Quasi-positivity of `schrReaction r` on `ℝ≥0⁴`. -/
theorem schrReaction_quasiPos (r : EpidemicRates) :
    ∀ (y : Fin 4 → ℝ) (i : Fin 4), (∀ j, 0 ≤ y j) → y i = 0 → 0 ≤ schrReaction r y i := by
  intro y i hy hyi
  fin_cases i
  · change 0 ≤ schrReaction r y 0
    rw [schrReaction_zero, show y 0 = 0 from hyi]
    simp [r.Λ_pos.le]
  · change 0 ≤ schrReaction r y 1
    rw [schrReaction_one, show y 1 = 0 from hyi]
    simp
  · change 0 ≤ schrReaction r y 2
    rw [schrReaction_two, show y 2 = 0 from hyi]
    simpa using mul_nonneg r.σ_pos.le (hy 1)
  · change 0 ≤ schrReaction r y 3
    rw [schrReaction_three, show y 3 = 0 from hyi]
    simpa using add_nonneg (mul_nonneg r.γ₁_pos.le (hy 1)) (mul_nonneg r.γ₂_pos.le (hy 2))

/-- Mass-dissipation inequality `∑ i, schrReaction r y i ≤ Λ - η_min ∑ i, y i` on `ℝ≥0⁴`. -/
theorem schrReaction_diss (r : EpidemicRates) :
    ∀ y : Fin 4 → ℝ, (∀ j, 0 ≤ y j) →
      ∑ i : Fin 4, schrReaction r y i ≤ r.Λ - schrMinDeathRate r * ∑ i : Fin 4, y i := by
  intro y hy
  rw [sum_schrReaction]
  have hmin : schrMinDeathRate r * ∑ i : Fin 4, y i ≤ ∑ i : Fin 4, schrDeathRate r i * y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hy i)
    rw [schrMinDeathRate_def]
    fin_cases i
    · change _ ≤ schrDeathRate r 0; rw [schrDeathRate_zero]
      exact (min_le_left _ _).trans (min_le_left _ _)
    · change _ ≤ schrDeathRate r 1; rw [schrDeathRate_one]
      exact (min_le_left _ _).trans (min_le_right _ _)
    · change _ ≤ schrDeathRate r 2; rw [schrDeathRate_two]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · change _ ≤ schrDeathRate r 3; rw [schrDeathRate_three]
      exact (min_le_right _ _).trans (min_le_right _ _)
  linarith

private lemma schrReaction_lower (r : EpidemicRates) (K : ℝ) (hK : 0 ≤ K) :
    ∃ α : ℝ, 0 < α ∧ ∀ (y : Fin 4 → ℝ) (i : Fin 4),
      (∀ j, 0 ≤ y j ∧ y j ≤ K) → -α * y i ≤ schrReaction r y i := by
  let α : ℝ := r.β * K + r.η₁ + r.η₂ + r.η₃ + r.η₄ + r.σ + r.γ₁ + r.γ₂
  have hΛ := r.Λ_pos; have hβ := r.β_pos; have hσ := r.σ_pos
  have hγ₁ := r.γ₁_pos; have hγ₂ := r.γ₂_pos
  have hη₁ := r.η₁_pos; have hη₂ := r.η₂_pos; have hη₃ := r.η₃_pos; have hη₄ := r.η₄_pos
  have hβK : 0 ≤ r.β * K := mul_nonneg hβ.le hK
  refine ⟨α, by positivity, fun y i hy ↦ ?_⟩
  fin_cases i
  · change -α * y 0 ≤ schrReaction r y 0
    rw [schrReaction_zero]
    have h1 : r.β * y 0 * y 1 ≤ r.β * K * y 0 :=
      (mul_le_mul_of_nonneg_left (hy 1).2 (mul_nonneg hβ.le (hy 0).1)).trans_eq (by ring)
    have h2 : (r.β * K + r.η₁) * y 0 ≤ α * y 0 :=
      mul_le_mul_of_nonneg_right (by dsimp [α]; linarith) (hy 0).1
    linarith
  · change -α * y 1 ≤ schrReaction r y 1
    rw [schrReaction_one]
    have h1 : 0 ≤ r.β * y 0 * y 1 := mul_nonneg (mul_nonneg hβ.le (hy 0).1) (hy 1).1
    have h2 : (r.η₂ + r.σ + r.γ₁) * y 1 ≤ α * y 1 :=
      mul_le_mul_of_nonneg_right (by dsimp [α]; linarith) (hy 1).1
    linarith
  · change -α * y 2 ≤ schrReaction r y 2
    rw [schrReaction_two]
    have h1 : 0 ≤ r.σ * y 1 := mul_nonneg hσ.le (hy 1).1
    have h2 : (r.η₃ + r.γ₂) * y 2 ≤ α * y 2 :=
      mul_le_mul_of_nonneg_right (by dsimp [α]; linarith) (hy 2).1
    linarith
  · change -α * y 3 ≤ schrReaction r y 3
    rw [schrReaction_three]
    have h1 : 0 ≤ r.γ₁ * y 1 + r.γ₂ * y 2 :=
      add_nonneg (mul_nonneg hγ₁.le (hy 1).1) (mul_nonneg hγ₂.le (hy 2).1)
    have h2 : r.η₄ * y 3 ≤ α * y 3 := mul_le_mul_of_nonneg_right (by dsimp [α]; linarith) (hy 3).1
    linarith

/-! ### Theorem 1 (`SCHR`, `m = 4`) -/

/-- **Theorem 1 (Finite-horizon existence, non-negativity, and `L^∞` regularity)**: for any
smooth bounded 2D domain `𝒰`, horizon `b > 0`, and non-negative `ψ₀ ∈ (H²(𝒰))⁴`, there exists a
strong solution of the 4-compartment SCHR PDE system on `[0, b] × 𝒰` satisfying `u_i ≥ 0` a.e.,
`u_i ∈ L^∞(0, b; H¹(𝒰))`, and `u_i ∈ L^∞(Ω_b)`. -/
theorem exists_strongSCHRSolution (r : EpidemicRates)
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {b : ℝ} (hb : 0 < b) (ψ₀ : Fin 4 → Wkp volume 𝒰 2 2)
    (hψ₀ : ∀ i : Fin 4, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) :
    ∃ (U_sp : Fin 4 → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b)))
      (U_tm : Fin 4 → BochnerW1p b 2 (SpatialL2 𝒰)) (u : Fin 4 → ℝ → W1p volume 𝒰 2)
      (u_cyl v_dt : Fin 4 → Lp ℝ 2
        (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)),
      IsStrongSCHRSolution r 𝒰 b ψ₀ U_sp U_tm u u_cyl v_dt ∧
      (∀ i : Fin 4, ∀ t ∈ Icc 0 b, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
      (∀ i : Fin 4, MemLp (u i) ∞ (volume.restrict (Ioo (0 : ℝ) b))) ∧
      ∀ i : Fin 4, MemLp (u_cyl i) ∞
        (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b) := by
  obtain ⟨M₀, hM₀, hsum₀⟩ := exists_wkp_sum_bound_le h𝒰 r.Λ_pos (schrMinDeathRate_pos r) ψ₀
  obtain ⟨u, _, hinv, hloc⟩ := exists_clamped_strong_and_global h𝒰 r.d_pos r.Λ_pos
    (schrMinDeathRate_pos r) hM₀ (schrReaction_quadLip r) (schrReaction_quasiPos r)
    (schrReaction_diss r) ψ₀ hψ₀ hsum₀
  obtain ⟨U_sp, U_tm, u_cyl, v_dt, hs, hmem_u, hmem_cyl⟩ := hloc b hb
  exact ⟨U_sp, U_tm, u, u_cyl, v_dt, isStrongSCHRSolution_iff.mpr hs,
    fun i t ht ↦ (hinv t ht.1).1 i, hmem_u, hmem_cyl⟩

/-- **Theorem 1 (Unconditional finite-horizon uniqueness)**: any two strong solutions of the
4-compartment SCHR PDE system on `[0, b] × 𝒰` with the same initial datum agree on `Icc 0 b`. -/
theorem eqOn_of_isStrongSCHRSolution (r : EpidemicRates)
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {b : ℝ} (hb : 0 < b) {ψ₀ : Fin 4 → Wkp volume 𝒰 2 2}
    {U_sp₁ U_sp₂ : Fin 4 → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b))}
    {U_tm₁ U_tm₂ : Fin 4 → BochnerW1p b 2 (SpatialL2 𝒰)} {u₁ u₂ : Fin 4 → ℝ → W1p volume 𝒰 2}
    {u_cyl₁ v_dt₁ u_cyl₂ v_dt₂ : Fin 4 → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)}
    (h₁ : IsStrongSCHRSolution r 𝒰 b ψ₀ U_sp₁ U_tm₁ u₁ u_cyl₁ v_dt₁)
    (h₂ : IsStrongSCHRSolution r 𝒰 b ψ₀ U_sp₂ U_tm₂ u₂ u_cyl₂ v_dt₂) :
    ∀ i : Fin 4, EqOn (u₁ i) (u₂ i) (Icc 0 b) :=
  eqOn_of_isStrongReactionDiffusionSolution_of_quadratic_lip h𝒰 hb r.d_pos
    (schrReaction_quadLip r) (isStrongSCHRSolution_iff.mp h₁) (isStrongSCHRSolution_iff.mp h₂)

/-- **Theorem 1 (Global existence and unconditional uniqueness)**: for any non-negative initial
datum `ψ₀ ∈ (H²(𝒰))⁴`, there exists a unique global strong solution `u` on `[0, ∞)` of the
4-compartment SCHR PDE system. -/
theorem existsUnique_globalStrongSCHRSolution (r : EpidemicRates)
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    (ψ₀ : Fin 4 → Wkp volume 𝒰 2 2)
    (hψ₀ : ∀ i : Fin 4, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) :
    ∃ u : Fin 4 → ℝ → W1p volume 𝒰 2,
      IsGlobalStrongSCHRSolution r 𝒰 ψ₀ u ∧
      ∀ v : Fin 4 → ℝ → W1p volume 𝒰 2,
        IsGlobalStrongSCHRSolution r 𝒰 ψ₀ v → ∀ i : Fin 4, EqOn (v i) (u i) (Ici 0) := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_global_of_clamped h𝒰 r.d_pos r.Λ_pos
    (schrMinDeathRate_pos r) (schrReaction_quadLip r) (schrReaction_quasiPos r)
    (schrReaction_diss r) ψ₀ hψ₀
  exact ⟨u, isGlobalStrongSCHRSolution_iff.mpr hu,
    fun v hv ↦ huniq v (isGlobalStrongSCHRSolution_iff.mp hv)⟩

/-- **Theorem 1 (Explicit-`M₀` non-negativity and `L^∞` mass-dissipation invariant)**: every
global strong solution of the 4-compartment SCHR PDE system from non-negative `ψ₀` with
`∑ i, ψ₀ i ≤ Λ / η_min + M₀` remains non-negative and satisfies
`∑ i, u i t ≤ Λ / η_min + M₀ exp(-η_min t)` a.e. for all `t ≥ 0`. -/
theorem nonneg_and_sum_le_of_isGlobalStrongSCHRSolution (r : EpidemicRates)
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) {ψ₀ : Fin 4 → Wkp volume 𝒰 2 2}
    (hψ₀ : ∀ i : Fin 4, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hsum₀ : (fun x ↦ ∑ i : Fin 4, (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ) x)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun _ ↦ r.Λ / schrMinDeathRate r + M₀)
    {u : Fin 4 → ℝ → W1p volume 𝒰 2} (hu : IsGlobalStrongSCHRSolution r 𝒰 ψ₀ u) :
    ∀ t : ℝ, 0 ≤ t →
      (∀ i : Fin 4, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
      (fun x ↦ ∑ i : Fin 4, (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) x)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        fun _ ↦ r.Λ / schrMinDeathRate r + M₀ * Real.exp (-schrMinDeathRate r * t) :=
  global_invariants_of_clamped h𝒰 r.d_pos r.Λ_pos (schrMinDeathRate_pos r) hM₀
    (schrReaction_quadLip r) (schrReaction_quasiPos r) (schrReaction_diss r) ψ₀ hψ₀ hsum₀
    (isGlobalStrongSCHRSolution_iff.mp hu)

/-- **Theorem 1 (Automatic `H²`-to-`L^∞` mass bound)**: for any non-negative initial datum
`ψ₀ ∈ (H²(𝒰))⁴`, there exists `M₀ ≥ 0` such that every global strong SCHR solution remains
non-negative and satisfies `∑ i, u i t ≤ Λ / η_min + M₀ exp(-η_min t)` a.e. for all `t ≥ 0`. -/
theorem exists_sum_bound_of_isGlobalStrongSCHRSolution (r : EpidemicRates)
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {ψ₀ : Fin 4 → Wkp volume 𝒰 2 2}
    (hψ₀ : ∀ i : Fin 4, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    {u : Fin 4 → ℝ → W1p volume 𝒰 2} (hu : IsGlobalStrongSCHRSolution r 𝒰 ψ₀ u) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ t : ℝ, 0 ≤ t →
      (∀ i : Fin 4, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ)) ∧
      (fun x ↦ ∑ i : Fin 4, (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) x)
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        fun _ ↦ r.Λ / schrMinDeathRate r + M₀ * Real.exp (-schrMinDeathRate r * t) := by
  obtain ⟨M₀, hM₀, hsum₀⟩ := exists_wkp_sum_bound_le h𝒰 r.Λ_pos (schrMinDeathRate_pos r) ψ₀
  exact ⟨M₀, hM₀, nonneg_and_sum_le_of_isGlobalStrongSCHRSolution r h𝒰 hM₀ hψ₀ hsum₀ hu⟩

/-- **Theorem 1 (Exponential lower bound and strict positivity)**: if `c₀ ≤ ψ₀ i` a.e. for all
compartments, then on any `[0, T]` there exists `α > 0` with `c₀ exp(-α t) ≤ u i t` a.e. -/
theorem ae_ge_exp_of_isGlobalStrongSCHRSolution (r : EpidemicRates)
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {ψ₀ : Fin 4 → Wkp volume 𝒰 2 2}
    (hψ₀ : ∀ i : Fin 4, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    {u : Fin 4 → ℝ → W1p volume 𝒰 2} (hu : IsGlobalStrongSCHRSolution r 𝒰 ψ₀ u)
    {T c₀ : ℝ} (hT : 0 < T)
    (hc₀ : ∀ i : Fin 4, (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀)
      ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ)) :
    ∃ α : ℝ, 0 < α ∧ ∀ i : Fin 4, ∀ t ∈ Icc 0 T,
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₀ * Real.exp (-α * t))
        ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
        (W1p.value (u i t) : EuclideanSpace ℝ (Fin 2) → ℝ) :=
  global_exp_lower_of_clamped h𝒰 r.d_pos r.Λ_pos (schrMinDeathRate_pos r)
    (schrReaction_quadLip r) (schrReaction_quasiPos r) (schrReaction_diss r)
    (schrReaction_lower r) hψ₀ (isGlobalStrongSCHRSolution_iff.mp hu) hT hc₀

/-! ### Theorem 2 (`SCHR`, `m = 4`) -/

/-- **Theorem 2 (Parabolic `L²`-square energy identity and 4-norm finiteness)**: for any strong
solution of the 4-compartment SCHR PDE system on `[0, b] × 𝒰` from non-negative `ψ₀ ∈ (H²(𝒰))⁴`,
the exact parabolic `L²(0, t; L²(𝒰))` identity holds for each compartment and the 4-norm sum
`‖∂_t ψ_i‖_{L²(Ω_b)} + ‖ψ_i‖_{L²(0,b;H²(𝒰))} + ‖ψ_i(t)‖_{H¹(𝒰)} + ‖ψ_i‖_{L^∞(Ω_b)}`
is finite. -/
theorem schr_strongSolution_parabolic_bounds (r : EpidemicRates)
    {𝒰 : Opens (EuclideanSpace ℝ (Fin 2))}
    (h𝒰 : IsSmoothBoundedDomain (𝒰 : Set (EuclideanSpace ℝ (Fin 2))))
    {b : ℝ} (hb : 0 < b) {ψ₀ : Fin 4 → Wkp volume 𝒰 2 2}
    (hψ₀ : ∀ i : Fin 4, 0 ≤ᵐ[volume.restrict (𝒰 : Set (EuclideanSpace ℝ (Fin 2)))]
      (Wkp.value 2 (ψ₀ i) : EuclideanSpace ℝ (Fin 2) → ℝ))
    {U_sp : Fin 4 → Lp (Wkp volume 𝒰 2 2) 2 (volume.restrict (Ioo (0 : ℝ) b))}
    {U_tm : Fin 4 → BochnerW1p b 2 (SpatialL2 𝒰)} {u : Fin 4 → ℝ → W1p volume 𝒰 2}
    {u_cyl v_dt : Fin 4 → Lp ℝ 2
      (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b)}
    (hstrong : IsStrongSCHRSolution r 𝒰 b ψ₀ U_sp U_tm u u_cyl v_dt) :
    (∀ i : Fin 4, ∀ t ∈ Icc 0 b,
      (∫ s in (0 : ℝ)..t, ‖(bochnerW1pDeriv (U_tm i) : ℝ → SpatialL2 𝒰) s‖ ^ 2) +
        r.d ^ 2 * (∫ s in (0 : ℝ)..t, ‖wkpWeakLaplacian (U_sp i s)‖ ^ 2) +
        r.d * ‖W1p.gradient (u i t)‖ ^ 2 =
      r.d * ‖W1p.gradient (Wkp.firstOrder 1 (ψ₀ i))‖ ^ 2 +
        ∫ s in (0 : ℝ)..t, ‖(bochnerW1pDeriv (U_tm i) : ℝ → SpatialL2 𝒰) s +
          neumannDiffusionOp 𝒰 4 r.d (fun j ↦ U_sp j s) i‖ ^ 2) ∧
    ∀ i : Fin 4, ∀ t ∈ Icc 0 b,
      ‖v_dt i‖ₑ + ‖U_sp i‖ₑ + ‖u i t‖ₑ +
        eLpNorm (u_cyl i) ∞ (parabolicCylinderMeasure (𝒰 : Set (EuclideanSpace ℝ (Fin 2))) b) <
          ⊤ := by
  have := isFiniteMeasure_restrict_Ioo_schr b
  have hs := isStrongSCHRSolution_iff.mp hstrong
  obtain ⟨h_f, u', hh_mem, hsol, hF, hu'_eq⟩ :=
    exists_linear_of_isStrongReactionDiffusionSolution h𝒰 hb r.d_pos hs
  obtain ⟨U_sp', _, _, _, hs', _, hen⟩ :=
    exists_isStrongReactionDiffusionSolution_of_linear h𝒰 hb r.d_pos (schrReaction r)
      (fun i ↦ Wkp.firstOrder 1 (ψ₀ i)) hh_mem hsol hF
  obtain ⟨hsp_eq, _, _, _⟩ := eq_of_isStrongReactionDiffusionSolution_of_eqOn hs hs'
    (eqOn_of_isStrongReactionDiffusionSolution_of_quadratic_lip h𝒰 hb r.d_pos
      (schrReaction_quadLip r) hs hs')
  obtain ⟨_, _, u₀, u_cyl₀, _, hs₀, _, _, hmem_cyl₀⟩ :=
    exists_strongSCHRSolution r h𝒰 hb ψ₀ hψ₀
  obtain ⟨_, _, hcyl₀, _⟩ := eq_of_isStrongReactionDiffusionSolution_of_eqOn
    hs (isStrongSCHRSolution_iff.mp hs₀) (eqOn_of_isStrongSCHRSolution r h𝒰 hb hstrong hs₀)
  refine ⟨fun i t ht ↦ ?_, fun i t _ ↦ ?_⟩
  · have h1 : ∫ s in (0 : ℝ)..t, ‖u' i s‖ ^ 2 =
        ∫ s in (0 : ℝ)..t, ‖(bochnerW1pDeriv (U_tm i) : ℝ → SpatialL2 𝒰) s‖ ^ 2 :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [hu'_eq i s]
    have h2 : ∫ s in (0 : ℝ)..t, ‖wkpWeakLaplacian (U_sp' i s)‖ ^ 2 =
        ∫ s in (0 : ℝ)..t, ‖wkpWeakLaplacian (U_sp i s)‖ ^ 2 := by rw [← hsp_eq]
    have hpde_eq : h_f i =ᵐ[volume.restrict (Ioo 0 b)] fun s ↦
        (bochnerW1pDeriv (U_tm i) : ℝ → SpatialL2 𝒰) s +
          neumannDiffusionOp 𝒰 4 r.d (fun j ↦ U_sp j s) i := by
      have hpde_i := (isStrongReactionDiffusionSolution_iff.mp hs).2.2.2.2.2.2.2.2 i
      filter_upwards [hF i, hpde_i] with s hs1 hs2
      exact Lp.ext (hs1.trans hs2.symm)
    have h3 : ∫ s in (0 : ℝ)..t, ‖h_f i s‖ ^ 2 =
        ∫ s in (0 : ℝ)..t, ‖(bochnerW1pDeriv (U_tm i) : ℝ → SpatialL2 𝒰) s +
          neumannDiffusionOp 𝒰 4 r.d (fun j ↦ U_sp j s) i‖ ^ 2 :=
      intervalIntegral_congr_Ioo_schr ht (hpde_eq.mono fun s hs ↦ congrArg (‖·‖ ^ 2) hs)
    refine (congrArg (· + r.d * ‖W1p.gradient (u i t)‖ ^ 2)
      (congrArg₂ (· + r.d ^ 2 * ·) h1.symm h2.symm)).trans ((hen i t ht).trans (congrArg
        (r.d * ‖W1p.gradient (Wkp.firstOrder 1 (ψ₀ i))‖ ^ 2 + ·) h3))
  · rw [hcyl₀]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨eNorm_lt_top, eNorm_lt_top⟩, eNorm_lt_top⟩,
      (hmem_cyl₀ i).eLpNorm_lt_top⟩

end Papers.arxiv_2405_15532
