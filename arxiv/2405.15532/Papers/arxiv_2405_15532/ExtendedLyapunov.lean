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
import Mathlib.Tactic

/-!
# Extended Equilibrium Classification and Algebraic Lyapunov Structures

This module formalizes the equilibrium classification and algebraic Lyapunov analysis of
Section 7.2 (`\label{E7.4}`, Sections 7.2.1 and 7.2.2) of `arXiv:2405.15532v1` under standard Lean
axioms:

1. **Extended non-negative equilibrium classification**:
   complete classification of all non-negative roots of `extSchrReaction` on `ℝ≥0⁶` into
   `extDrugFreeEquilibrium` and (when `1 < extBasicReproductionNumber`) `extEndemicEquilibrium`.
2. **Section 7.2.1 linear drug-free Lyapunov functional**:
   the linear combination `F̃(y) = C + α₁ U_c + α₂ H + α₃ U_h`, its exact reaction directional
   derivative `∇F̃ · ξ̃`, constructive positive weights with carrying-capacity slack when
   `extBasicReproductionNumber < 1`, algebraic obstruction when `1 ≤ extBasicReproductionNumber`,
   and the sharp equivalence `exists_pos_extDrugFreeLyapunov_weights_iff`.
3. **Section 7.2.2 endemic subsystem dissipation identities and unweighted quadratic analysis**:
   the exact Volterra reaction identity for the `(S, C, U_c)` subsystem at `E*`, the weighted
   quadratic sum-of-squares dissipation identity for the `(H, U_h)` treatment subsystem at `E*`,
   and the exact centered expansion together with a positive invariant-region counterexample on
   `table4EndemicRates` for the unweighted 5-compartment quadratic sum `F̂`.

## Main declarations

- `Papers.arxiv_2405_15532.eq_extDrugFree_or_extEndemic_of_extSchrReaction_eq_zero`: complete
  non-negative equilibrium classification for the 6-compartment treatment model.
- `Papers.arxiv_2405_15532.extDrugFreeLyapunov`, `extDrugFreeLyapunov_deriv_eq`,
  `not_exists_pos_extDrugFreeLyapunov_weights_of_one_le`,
  `exists_pos_extDrugFreeLyapunov_weights_of_lt_one`,
  `exists_pos_extDrugFreeLyapunov_weights_iff`: Section 7.2.1 linear Lyapunov functional and sharp
  `R₀_ext < 1` weight theorem.
- `Papers.arxiv_2405_15532.extVolterraCocaine_deriv_eq`, `extHeroinQuad_deriv_eq`: Volterra
  `(S, C, U_c)` dissipation identity and `(H, U_h)` weighted sum-of-squares dissipation identity
  at `E*`.
- `Papers.arxiv_2405_15532.extPaperQuadLyapunov`, `extPaperQuadLyapunovDeriv`,
  `extPaperQuadLyapunovDeriv_eq`, `exists_pos_extPaperQuadLyapunovDeriv_pos_le_carrying`,
  `exists_pos_extPaperQuadLyapunovDeriv_pos`: Section 7.2.2 unweighted quadratic expansion and
  positive-cone sign-indefiniteness witness on Table 4 endemic parameters.

## Source correspondence

- `paper.tex` (`arXiv:2405.15532v1`):
  Section 7.2 (`\label{E7.4}`, Sections 7.2.1 and 7.2.2) and Table 4 (`\label{Tab4}`).
-/

public section

namespace Papers.arxiv_2405_15532

open Matrix

/-! ### Extended Equilibrium Classification on `ℝ≥0⁶` -/

/-- Complete classification of non-negative equilibria of `extSchrReaction`: any `y ∈ ℝ≥0⁶` with
`extSchrReaction r y = 0` equals either `extDrugFreeEquilibrium r` or (when
`1 < extBasicReproductionNumber r`) `extEndemicEquilibrium r`. -/
theorem eq_extDrugFree_or_extEndemic_of_extSchrReaction_eq_zero (r : ExtEpidemicRates)
    {y : Fin 6 → ℝ} (hy_nn : ∀ i, 0 ≤ y i) (hy_eq : extSchrReaction r y = 0) :
    y = extDrugFreeEquilibrium r ∨
      (1 < extBasicReproductionNumber r ∧ y = extEndemicEquilibrium r) := by
  have h0 : r.Λ - r.β * y 0 * y 1 - r.η₁ * y 0 = 0 := by
    simpa [extSchrReaction_zero] using congrFun hy_eq 0
  have h1 : r.β * y 0 * y 1 + r.μ₂ * y 2 - (r.η₂ + r.σ + r.γ₁ + r.μ₁) * y 1 = 0 := by
    simpa [extSchrReaction_one] using congrFun hy_eq 1
  have h2 : r.μ₁ * y 1 - (r.η₅ + r.γ₃ + r.μ₂) * y 2 = 0 := by
    simpa [extSchrReaction_two] using congrFun hy_eq 2
  have h3 : r.σ * y 1 + r.κ₂ * y 4 - (r.η₃ + r.γ₂ + r.κ₁) * y 3 = 0 := by
    simpa [extSchrReaction_three] using congrFun hy_eq 3
  have h4 : r.κ₁ * y 3 - (r.η₆ + r.γ₄ + r.κ₂) * y 4 = 0 := by
    simpa [extSchrReaction_four] using congrFun hy_eq 4
  have h5 : r.γ₁ * y 1 + r.γ₂ * y 3 + r.γ₃ * y 2 + r.γ₄ * y 4 - r.η₄ * y 5 = 0 := by
    simpa [extSchrReaction_five] using congrFun hy_eq 5
  have hBc_pos : 0 < r.μ₂ + r.η₅ + r.γ₃ := by linarith [r.μ₂_pos, r.η₅_pos, r.γ₃_pos]
  have hBh_pos : 0 < r.κ₂ + r.η₆ + r.γ₄ := by linarith [r.κ₂_pos, r.η₆_pos, r.γ₄_pos]
  have hdC_pos := extCocaineDet_pos r
  have hdH_pos := extHeroinDet_pos r
  by_cases hy1 : y 1 = 0
  · left
    have hy0 : y 0 = r.Λ / r.η₁ := by
      rw [hy1] at h0; field_simp [r.η₁_pos.ne']; linarith
    have hy2 : y 2 = 0 := by rw [hy1] at h2; nlinarith [hBc_pos]
    have hy3 : y 3 = 0 := by
      rw [hy1] at h3
      have hcomb : ((r.κ₁ + r.η₃ + r.γ₂) * (r.κ₂ + r.η₆ + r.γ₄) - r.κ₁ * r.κ₂) * y 3 = 0 := by
        linear_combination -(r.κ₂ + r.η₆ + r.γ₄) * h3 - r.κ₂ * h4
      exact (mul_eq_zero.mp hcomb).resolve_left hdH_pos.ne'
    have hy4 : y 4 = 0 := by rw [hy3] at h4; nlinarith [hBh_pos]
    have hy5 : y 5 = 0 := by rw [hy1, hy2, hy3, hy4] at h5; nlinarith [r.η₄_pos]
    ext i
    fin_cases i <;> simp [hy0, hy1, hy2, hy3, hy4, hy5]
  · right
    have hy1_pos : 0 < y 1 := lt_of_le_of_ne (hy_nn 1) (Ne.symm hy1)
    have hcomb_c :
        (r.β * (r.μ₂ + r.η₅ + r.γ₃) * y 0 -
          ((r.η₂ + r.σ + r.γ₁ + r.μ₁) * (r.μ₂ + r.η₅ + r.γ₃) - r.μ₁ * r.μ₂)) * y 1 = 0 := by
      linear_combination (r.μ₂ + r.η₅ + r.γ₃) * h1 + r.μ₂ * h2
    have hy0_mul :
        r.β * (r.μ₂ + r.η₅ + r.γ₃) * y 0 =
          (r.η₂ + r.σ + r.γ₁ + r.μ₁) * (r.μ₂ + r.η₅ + r.γ₃) - r.μ₁ * r.μ₂ := by
      linarith [(mul_eq_zero.mp hcomb_c).resolve_right hy1]
    have hy0_eq : y 0 = extEndemicEquilibrium r 0 := by
      rw [extEndemicEquilibrium_zero_eq, extBasicReproductionNumber_def]
      have hΛ := r.Λ_pos.ne'; have hβ := r.β_pos.ne'; have hη₁ := r.η₁_pos.ne'
      have hBc := hBc_pos.ne'; have hdC := hdC_pos.ne'
      field_simp
      linarith
    have hy0_pos : 0 < y 0 := hy0_eq ▸ extEndemicEquilibrium_zero_pos r
    have hy1_eq : y 1 = extEndemicEquilibrium r 1 := by
      rw [extEndemicEquilibrium_one_def, ← hy0_eq]
      exact eq_div_of_mul_eq (mul_pos r.β_pos hy0_pos).ne' (by linear_combination -h0)
    have hR0 : 1 < extBasicReproductionNumber r := by
      have hβy : 0 < r.β * y 0 * y 1 := mul_pos (mul_pos r.β_pos hy0_pos) hy1_pos
      have hηS : r.η₁ * y 0 < r.Λ := by linarith
      rw [hy0_eq, extEndemicEquilibrium_zero_eq] at hηS
      have hRpos := extBasicReproductionNumber_pos r
      have hdiv : r.Λ / extBasicReproductionNumber r < r.Λ := by
        have h := r.η₁_pos.ne'
        have h' : r.η₁ * (r.Λ / (r.η₁ * extBasicReproductionNumber r)) =
            r.Λ / extBasicReproductionNumber r := by field_simp
        linarith
      rw [div_lt_iff₀ hRpos] at hdiv
      nlinarith [r.Λ_pos]
    have hy2_eq : y 2 = extEndemicEquilibrium r 2 := by
      rw [extEndemicEquilibrium_two_def, ← hy1_eq]
      exact eq_div_of_mul_eq hBc_pos.ne' (by linear_combination -h2)
    have hy3_eq : y 3 = extEndemicEquilibrium r 3 := by
      rw [extEndemicEquilibrium_three_def, ← hy1_eq]
      exact eq_div_of_mul_eq hdH_pos.ne'
        (by linear_combination -(r.κ₂ + r.η₆ + r.γ₄) * h3 - r.κ₂ * h4)
    have hy4_eq : y 4 = extEndemicEquilibrium r 4 := by
      rw [extEndemicEquilibrium_four_def, ← hy3_eq]
      exact eq_div_of_mul_eq hBh_pos.ne' (by linear_combination -h4)
    have hy5_eq : y 5 = extEndemicEquilibrium r 5 := by
      rw [extEndemicEquilibrium_five_def, ← hy1_eq, ← hy2_eq, ← hy3_eq, ← hy4_eq]
      exact eq_div_of_mul_eq r.η₄_pos.ne' (by linear_combination -h5)
    refine ⟨hR0, ?_⟩
    ext i
    fin_cases i <;> simp [hy0_eq, hy1_eq, hy2_eq, hy3_eq, hy4_eq, hy5_eq]

/-! ### Linear Drug-Free Lyapunov Functional `F̃` -/

/-- Linear drug-free Lyapunov density `F̃(y) = C + α₁ U_c + α₂ H + α₃ U_h` for the active and
treated drug-using compartments. -/
def extDrugFreeLyapunov (α₁ α₂ α₃ : ℝ) (y : Fin 6 → ℝ) : ℝ :=
  y 1 + α₁ * y 2 + α₂ * y 3 + α₃ * y 4

theorem extDrugFreeLyapunov_def (α₁ α₂ α₃ : ℝ) (y : Fin 6 → ℝ) :
    extDrugFreeLyapunov α₁ α₂ α₃ y = y 1 + α₁ * y 2 + α₂ * y 3 + α₃ * y 4 := by rfl

/-- Exact reaction directional derivative `∇F̃(y) · ξ̃(y) = F̃(ξ̃(y))` of `extDrugFreeLyapunov`,
retaining `+ α₁ μ₁ C`, `+ α₂ σ C`, and `(α₃ κ₁ - α₂(η₃ + γ₂ + κ₁)) H`. -/
theorem extDrugFreeLyapunov_deriv_eq (r : ExtEpidemicRates) (α₁ α₂ α₃ : ℝ) (y : Fin 6 → ℝ) :
    extDrugFreeLyapunov α₁ α₂ α₃ (extSchrReaction r y) =
      (r.β * y 0 - (r.η₂ + r.σ + r.γ₁ + r.μ₁) + α₁ * r.μ₁ + α₂ * r.σ) * y 1 +
        (r.μ₂ - α₁ * (r.μ₂ + r.η₅ + r.γ₃)) * y 2 +
        (α₃ * r.κ₁ - α₂ * (r.η₃ + r.γ₂ + r.κ₁)) * y 3 +
        (α₂ * r.κ₂ - α₃ * (r.κ₂ + r.η₆ + r.γ₄)) * y 4 := by
  rw [extDrugFreeLyapunov_def]
  simp only [extSchrReaction_one, extSchrReaction_two, extSchrReaction_three,
    extSchrReaction_four]
  ring

/-- Algebraic obstruction when `1 ≤ extBasicReproductionNumber r`: no positive weights
`(α₁, α₂, α₃)` can simultaneously make the `C` and `U_c` coefficients at `S = Λ / η₁`
non-positive (in particular, not even in the gap `extPaperR0 r < 1 ≤ extBasicReproductionNumber r`).
-/
theorem not_exists_pos_extDrugFreeLyapunov_weights_of_one_le (r : ExtEpidemicRates)
    (hR0 : 1 ≤ extBasicReproductionNumber r) (α₁ α₂ α₃ : ℝ)
    (_hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (_hα₃ : 0 < α₃) :
    ¬ (r.β * (r.Λ / r.η₁) - (r.η₂ + r.σ + r.γ₁ + r.μ₁) + α₁ * r.μ₁ + α₂ * r.σ ≤ 0 ∧
        r.μ₂ - α₁ * (r.μ₂ + r.η₅ + r.γ₃) ≤ 0) := by
  rintro ⟨hC, hUc⟩
  have hBc : 0 < r.μ₂ + r.η₅ + r.γ₃ := by linarith [r.μ₂_pos, r.η₅_pos, r.γ₃_pos]
  have hdC := extCocaineDet_pos r
  have hη₁ := r.η₁_pos
  have hR_ineq :
      (r.η₂ + r.σ + r.γ₁ + r.μ₁) * (r.μ₂ + r.η₅ + r.γ₃) - r.μ₁ * r.μ₂ ≤
        r.β * (r.Λ / r.η₁) * (r.μ₂ + r.η₅ + r.γ₃) := by
    rw [extBasicReproductionNumber_def, le_div_iff₀ (mul_pos hη₁ hdC), one_mul] at hR0
    have hdiv : r.β * (r.Λ / r.η₁) * (r.μ₂ + r.η₅ + r.γ₃) * r.η₁ =
        r.β * r.Λ * (r.μ₂ + r.η₅ + r.γ₃) := by
      field_simp [hη₁.ne']
    nlinarith
  have hpos : 0 < α₂ * r.σ * (r.μ₂ + r.η₅ + r.γ₃) := mul_pos (mul_pos hα₂ r.σ_pos) hBc
  nlinarith [r.μ₁_pos]

/-- Constructive existence of positive weights `(α₁, α₂, α₃)` and slack `δ_S > 0` when
`extBasicReproductionNumber r < 1` such that `F̃(ξ̃(y)) ≤ -κ (C + U_c + H + U_h)` whenever
`y ≥ 0` and `y 0 ≤ Λ / η₁ + δ_S`. -/
theorem exists_pos_extDrugFreeLyapunov_weights_of_lt_one (r : ExtEpidemicRates)
    (hR0 : extBasicReproductionNumber r < 1) :
    ∃ α₁ α₂ α₃ κ δ_S : ℝ, 0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃ ∧ 0 < κ ∧ 0 < δ_S ∧
      ∀ y : Fin 6 → ℝ, (∀ i, 0 ≤ y i) → y 0 ≤ r.Λ / r.η₁ + δ_S →
        extDrugFreeLyapunov α₁ α₂ α₃ (extSchrReaction r y) ≤
          -κ * (y 1 + y 2 + y 3 + y 4) := by
  set Ac := r.η₂ + r.σ + r.γ₁ + r.μ₁
  set Bc := r.μ₂ + r.η₅ + r.γ₃
  set Bh := r.κ₂ + r.η₆ + r.γ₄
  set dC := Ac * Bc - r.μ₁ * r.μ₂
  have hBc : 0 < Bc := by dsimp only [Bc]; linarith [r.μ₂_pos, r.η₅_pos, r.γ₃_pos]
  have hBh : 0 < Bh := by dsimp only [Bh]; linarith [r.κ₂_pos, r.η₆_pos, r.γ₄_pos]
  have hdC : 0 < dC := extCocaineDet_pos r
  have hη₁ := r.η₁_pos
  set gap := dC - r.β * (r.Λ / r.η₁) * Bc
  have hgap : 0 < gap := by
    rw [extBasicReproductionNumber_def, div_lt_one (mul_pos hη₁ hdC)] at hR0
    have hdiv : r.β * (r.Λ / r.η₁) * Bc * r.η₁ = r.β * r.Λ * Bc := by
      field_simp [hη₁.ne']
    dsimp only [gap]
    nlinarith
  set α₁ := r.μ₂ / Bc + gap / (4 * Bc * r.μ₁)
  set α₂ := gap / (4 * Bc * r.σ)
  set α₃ := α₂ * (r.κ₂ + r.η₆ / 2) / Bh
  set δ_S := gap / (4 * Bc * r.β)
  have hμ₁ := r.μ₁_pos; have hμ₂ := r.μ₂_pos; have hσ := r.σ_pos; have hβ := r.β_pos
  have hκ₂ := r.κ₂_pos; have hη₆ := r.η₆_pos
  have hα₁ : 0 < α₁ := by positivity
  have hα₂ : 0 < α₂ := by positivity
  have hα₃ : 0 < α₃ := by positivity
  have hδ : 0 < δ_S := by positivity
  have hc1_eq :
      r.β * (r.Λ / r.η₁ + δ_S) - Ac + α₁ * r.μ₁ + α₂ * r.σ = -(gap / (4 * Bc)) := by
    dsimp only [α₁, α₂, δ_S, gap, dC]
    field_simp [hBc.ne', hμ₁.ne', hσ.ne', hβ.ne']
    ring
  have hc2_eq : r.μ₂ - α₁ * Bc = -(gap / (4 * r.μ₁)) := by
    dsimp only [α₁]
    field_simp [hBc.ne', hμ₁.ne']
    ring
  set c3_pos :=
    α₂ * ((r.η₃ + r.γ₂) * Bh + r.κ₁ * (r.η₆ / 2 + r.γ₄)) / Bh
  have hc3_pos : 0 < c3_pos := by
    have h1 := r.η₃_pos; have h2 := r.γ₂_pos; have h3 := r.κ₁_pos; have h4 := r.γ₄_pos
    dsimp only [c3_pos]
    positivity
  have hc3_eq : α₃ * r.κ₁ - α₂ * (r.η₃ + r.γ₂ + r.κ₁) = -c3_pos := by
    have hBh_ne : r.κ₂ + r.η₆ + r.γ₄ ≠ 0 := hBh.ne'
    dsimp only [α₃, c3_pos, Bh]
    field_simp [hBh_ne]
    ring
  have hc4_eq : α₂ * r.κ₂ - α₃ * Bh = -(α₂ * r.η₆ / 2) := by
    dsimp only [α₃]
    field_simp [hBh.ne']
    ring
  set κ := min (gap / (4 * Bc)) (min (gap / (4 * r.μ₁)) (min c3_pos (α₂ * r.η₆ / 2)))
  have hκ : 0 < κ :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min hc3_pos (by positivity)))
  refine ⟨α₁, α₂, α₃, κ, δ_S, hα₁, hα₂, hα₃, hκ, hδ, fun y hy_nn hy0 ↦ ?_⟩
  rw [extDrugFreeLyapunov_deriv_eq]
  have hle1 : κ ≤ gap / (4 * Bc) := min_le_left _ _
  have hle2 : κ ≤ gap / (4 * r.μ₁) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hle3 : κ ≤ c3_pos :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hle4 : κ ≤ α₂ * r.η₆ / 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hb1 :
      (r.β * y 0 - (r.η₂ + r.σ + r.γ₁ + r.μ₁) + α₁ * r.μ₁ + α₂ * r.σ) * y 1 ≤ (-κ) * y 1 := by
    refine mul_le_mul_of_nonneg_right ?_ (hy_nn 1)
    have hβ_le : r.β * y 0 ≤ r.β * (r.Λ / r.η₁ + δ_S) := mul_le_mul_of_nonneg_left hy0 hβ.le
    dsimp only [Ac] at hc1_eq
    linarith
  have hb2 : (r.μ₂ - α₁ * (r.μ₂ + r.η₅ + r.γ₃)) * y 2 ≤ (-κ) * y 2 :=
    mul_le_mul_of_nonneg_right (by dsimp only [Bc] at hc2_eq; linarith) (hy_nn 2)
  have hb3 : (α₃ * r.κ₁ - α₂ * (r.η₃ + r.γ₂ + r.κ₁)) * y 3 ≤ (-κ) * y 3 :=
    mul_le_mul_of_nonneg_right (by linarith) (hy_nn 3)
  have hb4 : (α₂ * r.κ₂ - α₃ * (r.κ₂ + r.η₆ + r.γ₄)) * y 4 ≤ (-κ) * y 4 :=
    mul_le_mul_of_nonneg_right (by dsimp only [Bh] at hc4_eq; linarith) (hy_nn 4)
  linarith

/-- Exact characterization: positive weights `(α₁, α₂, α₃)` making `extDrugFreeLyapunov` strictly
dissipative on `{y ≥ 0 | y 0 ≤ Λ / η₁}` exist if and only if `extBasicReproductionNumber r < 1`. -/
theorem exists_pos_extDrugFreeLyapunov_weights_iff (r : ExtEpidemicRates) :
    (∃ α₁ α₂ α₃ κ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧ 0 < α₃ ∧ 0 < κ ∧
      ∀ y : Fin 6 → ℝ, (∀ i, 0 ≤ y i) → y 0 ≤ r.Λ / r.η₁ →
        extDrugFreeLyapunov α₁ α₂ α₃ (extSchrReaction r y) ≤
          -κ * (y 1 + y 2 + y 3 + y 4)) ↔
      extBasicReproductionNumber r < 1 := by
  constructor
  · rintro ⟨α₁, α₂, α₃, κ, hα₁, hα₂, hα₃, hκ, hlyap⟩
    by_contra hge
    push Not at hge
    have hSf : 0 ≤ r.Λ / r.η₁ := (div_pos r.Λ_pos r.η₁_pos).le
    have htestC := hlyap ![r.Λ / r.η₁, 1, 0, 0, 0, 0]
      (fun i ↦ by fin_cases i <;> simp [hSf]) (by simp)
    have htestUc := hlyap ![r.Λ / r.η₁, 0, 1, 0, 0, 0]
      (fun i ↦ by fin_cases i <;> simp [hSf]) (by simp)
    rw [extDrugFreeLyapunov_deriv_eq] at htestC htestUc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at htestC htestUc
    have hC_le :
        r.β * (r.Λ / r.η₁) - (r.η₂ + r.σ + r.γ₁ + r.μ₁) + α₁ * r.μ₁ + α₂ * r.σ ≤ 0 := by
      linarith
    have hUc_le : r.μ₂ - α₁ * (r.μ₂ + r.η₅ + r.γ₃) ≤ 0 := by linarith
    exact not_exists_pos_extDrugFreeLyapunov_weights_of_one_le r hge α₁ α₂ α₃ hα₁ hα₂ hα₃
      ⟨hC_le, hUc_le⟩
  · intro hR0
    obtain ⟨α₁, α₂, α₃, κ, δ_S, hα₁, hα₂, hα₃, hκ, hδ, hlyap⟩ :=
      exists_pos_extDrugFreeLyapunov_weights_of_lt_one r hR0
    exact ⟨α₁, α₂, α₃, κ, hα₁, hα₂, hα₃, hκ, fun y hy hy0 ↦ hlyap y hy (by linarith)⟩

/-! ### Endemic Subsystem Lyapunov Identities and Unweighted Quadratic Analysis -/

/-- Exact Volterra Lyapunov reaction identity for the `(S, C, U_c)` subsystem at `E*` when
`1 < extBasicReproductionNumber r` and `S, C, U_c > 0`. -/
theorem extVolterraCocaine_deriv_eq (r : ExtEpidemicRates)
    (hR0 : 1 < extBasicReproductionNumber r) {y : Fin 6 → ℝ}
    (hy0 : 0 < y 0) (hy1 : 0 < y 1) (hy2 : 0 < y 2) :
    let sStar := extEndemicEquilibrium r 0
    let cStar := extEndemicEquilibrium r 1
    let ucStar := extEndemicEquilibrium r 2
    let wUc := r.μ₂ / (r.μ₂ + r.η₅ + r.γ₃)
    (1 - sStar / y 0) * extSchrReaction r y 0 +
        (1 - cStar / y 1) * extSchrReaction r y 1 +
        wUc * (1 - ucStar / y 2) * extSchrReaction r y 2 =
      -((r.η₁ + r.β * cStar) / y 0) * (y 0 - sStar) ^ 2 -
        r.μ₂ * ucStar * (y 1 / cStar - y 2 / ucStar) ^ 2 /
          ((y 1 / cStar) * (y 2 / ucStar)) := by
  intro sStar cStar ucStar wUc
  have hpos := (extEndemicEquilibrium_pos_iff r).mpr hR0
  have hc_pos : 0 < cStar := hpos 1
  have huc_pos : 0 < ucStar := hpos 2
  have hBc_pos : 0 < r.μ₂ + r.η₅ + r.γ₃ := by linarith [r.μ₂_pos, r.η₅_pos, r.γ₃_pos]
  have heq := extSchrReaction_extEndemicEquilibrium r
  have heq0 : r.Λ = r.β * sStar * cStar + r.η₁ * sStar := by
    have h := congrFun heq 0
    simp only [extSchrReaction_zero, Pi.zero_apply] at h
    linarith
  have heq1 : (r.η₂ + r.σ + r.γ₁ + r.μ₁) = r.β * sStar + r.μ₂ * ucStar / cStar := by
    have h := congrFun heq 1
    simp only [extSchrReaction_one, Pi.zero_apply] at h
    dsimp only [sStar, cStar, ucStar] at *
    field_simp [hc_pos.ne']
    linarith
  have heq2 : r.μ₁ = (r.η₅ + r.γ₃ + r.μ₂) * ucStar / cStar := by
    have h := congrFun heq 2
    simp only [extSchrReaction_two, Pi.zero_apply] at h
    dsimp only [cStar, ucStar] at *
    field_simp [hc_pos.ne']
    linarith
  simp only [extSchrReaction_zero, extSchrReaction_one, extSchrReaction_two]
  dsimp only [wUc]
  rw [heq0, heq1, heq2]
  have hy0_ne := hy0.ne'; have hy1_ne := hy1.ne'; have hy2_ne := hy2.ne'
  have hc_ne := hc_pos.ne'; have huc_ne := huc_pos.ne'; have hBc_ne := hBc_pos.ne'
  field_simp
  ring

/-- Weighted quadratic sum-of-squares dissipation identity for the `(H, U_h)` treatment subsystem
around `E*`, balancing relapse/entry coupling via weight `κ₂ / κ₁`. -/
theorem extHeroinQuad_deriv_eq (r : ExtEpidemicRates) (y : Fin 6 → ℝ) :
    let yStar := extEndemicEquilibrium r
    let hTilde := y 3 - yStar 3
    let uhTilde := y 4 - yStar 4
    let cTilde := y 1 - yStar 1
    2 * hTilde * extSchrReaction r y 3 +
        2 * (r.κ₂ / r.κ₁) * uhTilde * extSchrReaction r y 4 =
      -2 * (r.η₃ + r.γ₂) * hTilde ^ 2 -
        2 * (r.κ₂ * (r.η₆ + r.γ₄) / r.κ₁) * uhTilde ^ 2 -
        2 * r.κ₁ * (hTilde - (r.κ₂ / r.κ₁) * uhTilde) ^ 2 +
        2 * r.σ * hTilde * cTilde := by
  intro yStar hTilde uhTilde cTilde
  have heq := extSchrReaction_extEndemicEquilibrium r
  have h3 : r.σ * yStar 1 = (r.η₃ + r.γ₂ + r.κ₁) * yStar 3 - r.κ₂ * yStar 4 := by
    have h := congrFun heq 3
    simp only [extSchrReaction_three, Pi.zero_apply] at h
    dsimp only [yStar]
    linarith
  have h4 : r.κ₁ * yStar 3 = (r.η₆ + r.γ₄ + r.κ₂) * yStar 4 := by
    have h := congrFun heq 4
    simp only [extSchrReaction_four, Pi.zero_apply] at h
    dsimp only [yStar]
    linarith
  have h3_dev :
      extSchrReaction r y 3 =
        r.σ * cTilde + r.κ₂ * uhTilde - (r.η₃ + r.γ₂ + r.κ₁) * hTilde := by
    rw [extSchrReaction_three]
    dsimp only [cTilde, uhTilde, hTilde]
    linarith [h3]
  have h4_dev :
      extSchrReaction r y 4 =
        r.κ₁ * hTilde - (r.η₆ + r.γ₄ + r.κ₂) * uhTilde := by
    rw [extSchrReaction_four]
    dsimp only [uhTilde, hTilde]
    linarith [h4]
  rw [h3_dev, h4_dev]
  have hκ₁ : r.κ₁ ≠ 0 := r.κ₁_pos.ne'
  field_simp [hκ₁]
  ring

/-- Unweighted 5-compartment quadratic sum `F̂(y) = ∑_{i < 5} (y_i - y_i*)²` around
`extEndemicEquilibrium`. -/
noncomputable def extPaperQuadLyapunov (r : ExtEpidemicRates) (y : Fin 6 → ℝ) : ℝ :=
  ∑ i : Fin 5, (y (Fin.castSucc i) - extEndemicEquilibrium r (Fin.castSucc i)) ^ 2

theorem extPaperQuadLyapunov_def (r : ExtEpidemicRates) (y : Fin 6 → ℝ) :
    extPaperQuadLyapunov r y =
      ∑ i : Fin 5, (y (Fin.castSucc i) - extEndemicEquilibrium r (Fin.castSucc i)) ^ 2 := by
  rfl

/-- Reaction directional derivative `∇F̂(y) · ξ̃(y) = ∑_{i < 5} 2 (y_i - y_i*) ξ̃_i(y)` of
`extPaperQuadLyapunov` along the reduced 5-compartment reaction vector field. -/
noncomputable def extPaperQuadLyapunovDeriv (r : ExtEpidemicRates) (y : Fin 6 → ℝ) : ℝ :=
  ∑ i : Fin 5,
    2 * (y (Fin.castSucc i) - extEndemicEquilibrium r (Fin.castSucc i)) *
      extSchrReaction r y (Fin.castSucc i)

theorem extPaperQuadLyapunovDeriv_def (r : ExtEpidemicRates) (y : Fin 6 → ℝ) :
    extPaperQuadLyapunovDeriv r y =
      ∑ i : Fin 5,
        2 * (y (Fin.castSucc i) - extEndemicEquilibrium r (Fin.castSucc i)) *
          extSchrReaction r y (Fin.castSucc i) := by
  rfl

/-- Exact centered deviation expansion of `extPaperQuadLyapunovDeriv` around
`extEndemicEquilibrium`. -/
theorem extPaperQuadLyapunovDeriv_eq (r : ExtEpidemicRates) (y : Fin 6 → ℝ) :
    let yStar := extEndemicEquilibrium r
    extPaperQuadLyapunovDeriv r y =
      -2 * (y 0 - yStar 0) * (r.β * (y 0 * y 1 - yStar 0 * yStar 1) + r.η₁ * (y 0 - yStar 0)) +
        2 * (y 1 - yStar 1) *
          (r.β * (y 0 * y 1 - yStar 0 * yStar 1) + r.μ₂ * (y 2 - yStar 2) -
            (r.η₂ + r.σ + r.γ₁ + r.μ₁) * (y 1 - yStar 1)) +
        2 * (y 2 - yStar 2) *
          (r.μ₁ * (y 1 - yStar 1) - (r.μ₂ + r.η₅ + r.γ₃) * (y 2 - yStar 2)) +
        2 * (y 3 - yStar 3) *
          (r.σ * (y 1 - yStar 1) + r.κ₂ * (y 4 - yStar 4) -
            (r.η₃ + r.γ₂ + r.κ₁) * (y 3 - yStar 3)) +
        2 * (y 4 - yStar 4) *
          (r.κ₁ * (y 3 - yStar 3) - (r.κ₂ + r.η₆ + r.γ₄) * (y 4 - yStar 4)) := by
  intro yStar
  have heq := extSchrReaction_extEndemicEquilibrium r
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  have h3 := congrFun heq 3
  have h4 := congrFun heq 4
  simp only [extSchrReaction_zero, extSchrReaction_one, extSchrReaction_two,
    extSchrReaction_three, extSchrReaction_four, Pi.zero_apply] at h0 h1 h2 h3 h4
  have h0_dev :
      extSchrReaction r y 0 =
        -(r.β * (y 0 * y 1 - yStar 0 * yStar 1) + r.η₁ * (y 0 - yStar 0)) := by
    rw [extSchrReaction_zero]; dsimp only [yStar]; linarith
  have h1_dev :
      extSchrReaction r y 1 =
        r.β * (y 0 * y 1 - yStar 0 * yStar 1) + r.μ₂ * (y 2 - yStar 2) -
          (r.η₂ + r.σ + r.γ₁ + r.μ₁) * (y 1 - yStar 1) := by
    rw [extSchrReaction_one]; dsimp only [yStar]; linarith
  have h2_dev :
      extSchrReaction r y 2 =
        r.μ₁ * (y 1 - yStar 1) - (r.μ₂ + r.η₅ + r.γ₃) * (y 2 - yStar 2) := by
    rw [extSchrReaction_two]; dsimp only [yStar]; linarith
  have h3_dev :
      extSchrReaction r y 3 =
        r.σ * (y 1 - yStar 1) + r.κ₂ * (y 4 - yStar 4) -
          (r.η₃ + r.γ₂ + r.κ₁) * (y 3 - yStar 3) := by
    rw [extSchrReaction_three]; dsimp only [yStar]; linarith
  have h4_dev :
      extSchrReaction r y 4 =
        r.κ₁ * (y 3 - yStar 3) - (r.κ₂ + r.η₆ + r.γ₄) * (y 4 - yStar 4) := by
    rw [extSchrReaction_four]; dsimp only [yStar]; linarith
  rw [extPaperQuadLyapunovDeriv_def, Fin.sum_univ_five]
  dsimp only [yStar] at *
  change 2 * (y 0 - extEndemicEquilibrium r 0) * extSchrReaction r y 0 +
      2 * (y 1 - extEndemicEquilibrium r 1) * extSchrReaction r y 1 +
      2 * (y 2 - extEndemicEquilibrium r 2) * extSchrReaction r y 2 +
      2 * (y 3 - extEndemicEquilibrium r 3) * extSchrReaction r y 3 +
      2 * (y 4 - extEndemicEquilibrium r 4) * extSchrReaction r y 4 = _
  rw [h0_dev, h1_dev, h2_dev, h3_dev, h4_dev]
  ring

/-- Counterexample in the positive invariant region on `table4EndemicRates`: there exists `y ∈ ℝ₊⁶`
with `y 0 ≤ Λ / η₁` where `extPaperQuadLyapunovDeriv table4EndemicRates y > 0`. -/
theorem exists_pos_extPaperQuadLyapunovDeriv_pos_le_carrying :
    ∃ y : Fin 6 → ℝ, (∀ i, 0 < y i) ∧
      y 0 ≤ table4EndemicRates.Λ / table4EndemicRates.η₁ ∧
      0 < extPaperQuadLyapunovDeriv table4EndemicRates y := by
  refine ⟨![134, 13, 1, 23, 2, 1], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · simp; norm_num
  · rw [extPaperQuadLyapunovDeriv_def, Fin.sum_univ_five]
    change 0 <
      2 * ((![134, 13, 1, 23, 2, 1] : Fin 6 → ℝ) 0 -
            extEndemicEquilibrium table4EndemicRates 0) *
          extSchrReaction table4EndemicRates ![134, 13, 1, 23, 2, 1] 0 +
        2 * ((![134, 13, 1, 23, 2, 1] : Fin 6 → ℝ) 1 -
            extEndemicEquilibrium table4EndemicRates 1) *
          extSchrReaction table4EndemicRates ![134, 13, 1, 23, 2, 1] 1 +
        2 * ((![134, 13, 1, 23, 2, 1] : Fin 6 → ℝ) 2 -
            extEndemicEquilibrium table4EndemicRates 2) *
          extSchrReaction table4EndemicRates ![134, 13, 1, 23, 2, 1] 2 +
        2 * ((![134, 13, 1, 23, 2, 1] : Fin 6 → ℝ) 3 -
            extEndemicEquilibrium table4EndemicRates 3) *
          extSchrReaction table4EndemicRates ![134, 13, 1, 23, 2, 1] 3 +
        2 * ((![134, 13, 1, 23, 2, 1] : Fin 6 → ℝ) 4 -
            extEndemicEquilibrium table4EndemicRates 4) *
          extSchrReaction table4EndemicRates ![134, 13, 1, 23, 2, 1] 4
    rw [extEndemicEquilibrium_four_def, extEndemicEquilibrium_three_def,
      extEndemicEquilibrium_two_def, extEndemicEquilibrium_one_def,
      extEndemicEquilibrium_zero_def, extPaperR0_def]
    simp
    norm_num

/-- On `table4EndemicRates` (where `1 < extPaperR0` and `1 < extBasicReproductionNumber`), there
exists a strictly positive state `y ∈ ℝ₊⁶` at which `0 < extPaperQuadLyapunovDeriv`. -/
theorem exists_pos_extPaperQuadLyapunovDeriv_pos :
    ∃ y : Fin 6 → ℝ, (∀ i, 0 < y i) ∧
      0 < extPaperQuadLyapunovDeriv table4EndemicRates y := by
  obtain ⟨y, hy_pos, _, hy_deriv⟩ := exists_pos_extPaperQuadLyapunovDeriv_pos_le_carrying
  exact ⟨y, hy_pos, hy_deriv⟩

end Papers.arxiv_2405_15532
