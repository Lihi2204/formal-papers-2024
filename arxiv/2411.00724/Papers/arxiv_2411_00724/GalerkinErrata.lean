module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valentina Bucur and Bakhtier Vasiev, "Formation of stationary periodic patterns in a model of two
competing populations with chemotaxis", arXiv:2411.00724 (v1), https://arxiv.org/abs/2411.00724v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_00724.FourierAnalysis

/-!
# Section 4 Galerkin Errata Witnesses (`arXiv:2411.00724`)

Compiling positive-parameter, positive-density counterexamples separating exact PDE cosine-mode
projections and stationary solutions from printed discrepancies in Section 4
(`manuscript_arxiv.tex`, lines 426–438) of Bucur–Vasiev (`arXiv:2411.00724v1`):

1. `erratum_galerkin_count_2M_witness` (`2M` vs `2M + 2`, line 426): positive constant
   non-equilibrium profile solving all `2M` positive-mode residuals (`1 ≤ m ≤ M`) and chemical
   equations while violating `galerkinMode₀₁ = 0`, `galerkinMode₀₂ = 0`, and
   `IsStationaryChemotaxis`.
2. `printedGalerkinMode₂One` and `erratum_galerkin_mode1_v_mismatch` (`α₀ g - 1` vs `α₀ γ₁`,
   line 434): positive-parameter, positive-density mismatch against `galerkinMode₂` and the
   exact PDE cosine-mode integral.
3. `printedGalerkinMode₁TwoChemotaxis` and `erratum_galerkin_mode2_chemotaxis_mismatch` (`α₁`
   vs `αᵢ` in the `m = 2` chemotaxis sum, line 436): positive-parameter, positive-density mismatch
   against `galerkinMode₁` and the exact PDE cosine-mode integral.
4. `printedGalerkinMode₁TwoReaction` and `erratum_galerkin_mode2_reaction_mismatch` (`r₂` vs
   `r₁` in the `m = 2` first-species logistic term, line 438): positive-parameter, positive-density
   mismatch against `galerkinMode₁` and the exact PDE cosine-mode integral.

## Main declarations

* `Papers.arxiv_2411_00724.printedGalerkinMode₂One`,
  `Papers.arxiv_2411_00724.printedGalerkinMode₂One_def`,
  `Papers.arxiv_2411_00724.printedGalerkinMode₁TwoChemotaxis`,
  `Papers.arxiv_2411_00724.printedGalerkinMode₁TwoChemotaxis_def`,
  `Papers.arxiv_2411_00724.printedGalerkinMode₁TwoReaction`,
  `Papers.arxiv_2411_00724.printedGalerkinMode₁TwoReaction_def`,
  `Papers.arxiv_2411_00724.erratum_galerkin_count_2M_witness`,
  `Papers.arxiv_2411_00724.erratum_galerkin_mode1_v_mismatch`,
  `Papers.arxiv_2411_00724.erratum_galerkin_mode2_chemotaxis_mismatch`,
  `Papers.arxiv_2411_00724.erratum_galerkin_mode2_reaction_mismatch`.

## Source correspondence

Read against `manuscript_arxiv.tex` (`arXiv:2411.00724v1`):
- Section 4, Eq. `\eqref{Fsimeqs_twosp}` and surrounding prose (lines 426–438):
  `erratum_galerkin_count_2M_witness`, `printedGalerkinMode₂One`,
  `erratum_galerkin_mode1_v_mismatch`, `printedGalerkinMode₁TwoChemotaxis`,
  `erratum_galerkin_mode2_chemotaxis_mismatch`, `printedGalerkinMode₁TwoReaction`,
  `erratum_galerkin_mode2_reaction_mismatch`.

## Formalization Notes

See `README.md#formalization-notes` Items 3–4.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_00724

open MeasureTheory intervalIntegral

/-- Counterexample showing why all `2 M + 2` Galerkin equations (not merely the `2 M` positive
modes `1 ≤ m ≤ M`) are necessary: on a positive spatially constant non-equilibrium profile
`u = v = c = 1 / 2` under weak competition `b₁ = b₂ = 1 / 2` and positive parameters
(`D₁ = D₂ = 1`, `r₁ = r₂ = 1`, `L = 1`, `χ = -1`), all `2 M` positive-mode equations (`1 ≤ m ≤ M`)
and all chemical equations vanish identically, yet `galerkinMode₀₁ ≠ 0`, `galerkinMode₀₂ ≠ 0`, and
`(u, v, c)` fails `IsStationaryChemotaxis`. -/
theorem erratum_galerkin_count_2M_witness (M : ℕ) :
    let α : ℕ → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
    let γ : ℕ → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
    let β : ℕ → ℝ := chemicalFourierCoeff 1 γ
    (∀ i ≤ M, β i = chemicalFourierCoeff 1 γ i) ∧
    (∀ m : ℕ, 0 < m → m ≤ M →
      galerkinMode₁ 1 (-1) 1 (1 / 2) 1 M m α γ = 0 ∧
      galerkinMode₂ 1 1 (1 / 2) 1 M m α γ = 0) ∧
    galerkinMode₀₁ (1 / 2) M α γ ≠ 0 ∧
    galerkinMode₀₂ (1 / 2) M α γ ≠ 0 ∧
    ¬ IsStationaryChemotaxis 1 1 (-1) 1 1 (1 / 2) (1 / 2) 1
      (cosineSeries 1 M α) (cosineSeries 1 M γ) (cosineSeries 1 M β) := by
  intro α γ β
  have hm_zero : ∀ m : ℕ, 0 < m → m ≤ M →
      galerkinMode₁ 1 (-1) 1 (1 / 2) 1 M m α γ = 0 ∧
      galerkinMode₂ 1 1 (1 / 2) 1 M m α γ = 0 := by
    intro m hm _
    have hα_pos : ∀ i : ℕ, 0 < i → α i = 0 := fun i hi ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hi.ne'
    have hγ_pos : ∀ i : ℕ, 0 < i → γ i = 0 := fun i hi ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hi.ne'
    have hβ_pos : ∀ i : ℕ, 0 < i → chemicalFourierCoeff 1 γ i = 0 := by
      intro i hi
      rw [chemicalFourierCoeff_def, hγ_pos i hi, zero_div]
    have hs1 : ∑ i ∈ Finset.Ico 1 m,
        ((m - i : ℕ) : ℝ) * α i * chemicalFourierCoeff 1 γ (m - i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hα_pos i (Finset.mem_Ico.mp hi).1, mul_zero, zero_mul]
    have hs2 : ∑ i ∈ Finset.Ico 1 (M + 1 - m),
        ((i + m : ℕ) : ℝ) * α i * chemicalFourierCoeff 1 γ (i + m) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [hα_pos i (Finset.mem_Ico.mp hi).1, mul_zero, zero_mul]
    have hs3 : ∑ i ∈ Finset.Ico (m + 1) (M + 1),
        ((i - m : ℕ) : ℝ) * α i * chemicalFourierCoeff 1 γ (i - m) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi_gt : 0 < i := by have := (Finset.mem_Ico.mp hi).1; omega
        rw [hα_pos i hi_gt, mul_zero, zero_mul]
    have hs4 : ∑ i ∈ Finset.Ico 1 m, α i * γ (m - i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hα_pos i (Finset.mem_Ico.mp hi).1, zero_mul]
    have hs5 : ∑ i ∈ Finset.Ico 1 (M + 1 - m), (α i * γ (i + m) + α (i + m) * γ i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi1 := (Finset.mem_Ico.mp hi).1
        rw [hα_pos i hi1, hγ_pos i hi1, zero_mul, mul_zero, add_zero]
    have hs6 : ∑ i ∈ Finset.Ico 1 m, α i * α (m - i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hα_pos i (Finset.mem_Ico.mp hi).1, zero_mul]
    have hs7 : ∑ i ∈ Finset.Ico 1 (M + 1 - m), α i * α (i + m) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hα_pos i (Finset.mem_Ico.mp hi).1, zero_mul]
    have hs8 : ∑ i ∈ Finset.Ico 1 m, γ i * γ (m - i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hγ_pos i (Finset.mem_Ico.mp hi).1, zero_mul]
    have hs9 : ∑ i ∈ Finset.Ico 1 (M + 1 - m), γ i * γ (i + m) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hγ_pos i (Finset.mem_Ico.mp hi).1, zero_mul]
    constructor
    · rw [galerkinMode₁_def, hα_pos m hm, hγ_pos m hm, hβ_pos m hm]
      simp only [hs1, hs2, hs3, hs4, hs5, hs6, hs7]
      ring
    · rw [galerkinMode₂_def, hα_pos m hm, hγ_pos m hm]
      simp only [hs4, hs5, hs8, hs9]
      ring
  have hm01 : galerkinMode₀₁ (1 / 2) M α γ ≠ 0 := by
    rw [galerkinMode₀₁_def]
    have ha2 : ∑ i ∈ Finset.Ico 1 (M + 1), α i ^ 2 / 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
        simp [α, hi0]
    have hag : ∑ i ∈ Finset.Ico 1 (M + 1), α i * γ i / 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
        simp [α, hi0]
    rw [ha2, hag]
    norm_num [α, γ]
  have hm02 : galerkinMode₀₂ (1 / 2) M α γ ≠ 0 := by
    rw [galerkinMode₀₂_def]
    have hg2 : ∑ i ∈ Finset.Ico 1 (M + 1), γ i ^ 2 / 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
        simp [γ, hi0]
    have hag : ∑ i ∈ Finset.Ico 1 (M + 1), α i * γ i / 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi0 : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
        simp [α, hi0]
    rw [hg2, hag]
    norm_num [α, γ]
  refine ⟨fun _ _ ↦ rfl, hm_zero, hm01, hm02, fun hstat ↦ ?_⟩
  have hg := isStationaryChemotaxis_cosineSeries_implies_galerkin one_ne_zero one_ne_zero hstat
  exact hm01 hg.2.1

/-- Printed mode-`1` second-species equation from line 434 of `\eqref{Fsimeqs_twosp}`, where the
printed expression replaces `α₀ * γ₁` by `α₀ * g - 1` (for scalar `g`). -/
def printedGalerkinMode₂One (D₂ r₂ b₂ L g : ℝ) (M : ℕ) (α γ : ℕ → ℝ) : ℝ :=
  -D₂ * γ 1 * (Real.pi / L) ^ 2 -
    r₂ * b₂ *
      (α 0 * g - 1 + α 1 * γ 0 +
        ∑ i ∈ Finset.Ico 1 M, (α i * γ (i + 1) / 2 + α (i + 1) * γ i / 2)) +
    r₂ * (γ 1 - 2 * γ 0 * γ 1 - ∑ i ∈ Finset.Ico 1 M, γ i * γ (i + 1))

/-- Definitional unfolding of `printedGalerkinMode₂One`. -/
theorem printedGalerkinMode₂One_def (D₂ r₂ b₂ L g : ℝ) (M : ℕ) (α γ : ℕ → ℝ) :
    printedGalerkinMode₂One D₂ r₂ b₂ L g M α γ =
      -D₂ * γ 1 * (Real.pi / L) ^ 2 -
        r₂ * b₂ *
          (α 0 * g - 1 + α 1 * γ 0 +
            ∑ i ∈ Finset.Ico 1 M, (α i * γ (i + 1) / 2 + α (i + 1) * γ i / 2)) +
        r₂ * (γ 1 - 2 * γ 0 * γ 1 - ∑ i ∈ Finset.Ico 1 M, γ i * γ (i + 1)) :=
  rfl

/-- Printed mode-`2` first-species equation from line 436 of `\eqref{Fsimeqs_twosp}` using the
printed fixed-index sum `∑ i ∈ Ico 1 (M - 1), (i + 2) * α 1 * β (i + 2)` in place of `α i`
(while keeping the exact reaction coefficients). -/
def printedGalerkinMode₁TwoChemotaxis (D₁ χ r₁ b₁ L : ℝ) (M : ℕ) (α γ : ℕ → ℝ) : ℝ :=
  -4 * D₁ * α 2 * (Real.pi / L) ^ 2 +
    χ * (Real.pi / L) ^ 2 *
      (4 * α 0 * chemicalFourierCoeff L γ 2 + α 1 * chemicalFourierCoeff L γ 1 +
        ∑ i ∈ Finset.Ico 1 (M - 1),
          ((i + 2 : ℕ) : ℝ) * α 1 * chemicalFourierCoeff L γ (i + 2) -
        ∑ i ∈ Finset.Ico 3 (M + 1),
          ((i - 2 : ℕ) : ℝ) * α i * chemicalFourierCoeff L γ (i - 2)) -
    r₁ * b₁ *
      (α 0 * γ 2 + α 2 * γ 0 + α 1 * γ 1 / 2 +
        ∑ i ∈ Finset.Ico 1 (M - 1), (α i * γ (i + 2) / 2 + α (i + 2) * γ i / 2)) +
    r₁ * (α 2 - α 1 ^ 2 / 2 - 2 * α 0 * α 2 - ∑ i ∈ Finset.Ico 1 (M - 1), α i * α (i + 2))

/-- Definitional unfolding of `printedGalerkinMode₁TwoChemotaxis`. -/
theorem printedGalerkinMode₁TwoChemotaxis_def (D₁ χ r₁ b₁ L : ℝ) (M : ℕ) (α γ : ℕ → ℝ) :
    printedGalerkinMode₁TwoChemotaxis D₁ χ r₁ b₁ L M α γ =
      -4 * D₁ * α 2 * (Real.pi / L) ^ 2 +
        χ * (Real.pi / L) ^ 2 *
          (4 * α 0 * chemicalFourierCoeff L γ 2 + α 1 * chemicalFourierCoeff L γ 1 +
            ∑ i ∈ Finset.Ico 1 (M - 1),
              ((i + 2 : ℕ) : ℝ) * α 1 * chemicalFourierCoeff L γ (i + 2) -
            ∑ i ∈ Finset.Ico 3 (M + 1),
              ((i - 2 : ℕ) : ℝ) * α i * chemicalFourierCoeff L γ (i - 2)) -
        r₁ * b₁ *
          (α 0 * γ 2 + α 2 * γ 0 + α 1 * γ 1 / 2 +
            ∑ i ∈ Finset.Ico 1 (M - 1), (α i * γ (i + 2) / 2 + α (i + 2) * γ i / 2)) +
        r₁ * (α 2 - α 1 ^ 2 / 2 - 2 * α 0 * α 2 -
          ∑ i ∈ Finset.Ico 1 (M - 1), α i * α (i + 2)) :=
  rfl

/-- Printed mode-`2` first-species equation from line 438 of `\eqref{Fsimeqs_twosp}` using `r₂`
in place of `r₁` on the single-species quadratic logistic term. -/
def printedGalerkinMode₁TwoReaction (D₁ χ r₁ r₂ b₁ L : ℝ) (M : ℕ) (α γ : ℕ → ℝ) : ℝ :=
  -4 * D₁ * α 2 * (Real.pi / L) ^ 2 +
    χ * (Real.pi / L) ^ 2 *
      (4 * α 0 * chemicalFourierCoeff L γ 2 + α 1 * chemicalFourierCoeff L γ 1 +
        ∑ i ∈ Finset.Ico 1 (M - 1),
          ((i + 2 : ℕ) : ℝ) * α i * chemicalFourierCoeff L γ (i + 2) -
        ∑ i ∈ Finset.Ico 3 (M + 1),
          ((i - 2 : ℕ) : ℝ) * α i * chemicalFourierCoeff L γ (i - 2)) -
    r₁ * b₁ *
      (α 0 * γ 2 + α 2 * γ 0 + α 1 * γ 1 / 2 +
        ∑ i ∈ Finset.Ico 1 (M - 1), (α i * γ (i + 2) / 2 + α (i + 2) * γ i / 2)) +
    r₂ * (α 2 - α 1 ^ 2 / 2 - 2 * α 0 * α 2 - ∑ i ∈ Finset.Ico 1 (M - 1), α i * α (i + 2))

/-- Definitional unfolding of `printedGalerkinMode₁TwoReaction`. -/
theorem printedGalerkinMode₁TwoReaction_def (D₁ χ r₁ r₂ b₁ L : ℝ) (M : ℕ) (α γ : ℕ → ℝ) :
    printedGalerkinMode₁TwoReaction D₁ χ r₁ r₂ b₁ L M α γ =
      -4 * D₁ * α 2 * (Real.pi / L) ^ 2 +
        χ * (Real.pi / L) ^ 2 *
          (4 * α 0 * chemicalFourierCoeff L γ 2 + α 1 * chemicalFourierCoeff L γ 1 +
            ∑ i ∈ Finset.Ico 1 (M - 1),
              ((i + 2 : ℕ) : ℝ) * α i * chemicalFourierCoeff L γ (i + 2) -
            ∑ i ∈ Finset.Ico 3 (M + 1),
              ((i - 2 : ℕ) : ℝ) * α i * chemicalFourierCoeff L γ (i - 2)) -
        r₁ * b₁ *
          (α 0 * γ 2 + α 2 * γ 0 + α 1 * γ 1 / 2 +
            ∑ i ∈ Finset.Ico 1 (M - 1), (α i * γ (i + 2) / 2 + α (i + 2) * γ i / 2)) +
        r₂ * (α 2 - α 1 ^ 2 / 2 - 2 * α 0 * α 2 -
          ∑ i ∈ Finset.Ico 1 (M - 1), α i * α (i + 2)) :=
  rfl

/-- Positive-parameter, positive-density counterexample separating the printed `α₀ g - 1` term
(`printedGalerkinMode₂One`, line 434 of `\eqref{Fsimeqs_twosp}`) from both `galerkinMode₂` and
the exact PDE cosine-mode integral: under `D₂ = 1`, `r₂ = 1/10`, `b₂ = 7/10 ∈ (0, 1)`, `L = 1`,
`M = 1`, and positive densities `u(x) = 1/2 > 0`, `v(x) = 1/2 + (1/10) cos (π x) > 0`, evaluating
`printedGalerkinMode₂One` at `g = γ 1` disagrees with `galerkinMode₂` and the PDE projection. -/
theorem erratum_galerkin_mode1_v_mismatch :
    let α : ℕ → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
    let γ : ℕ → ℝ := fun i ↦ if i = 0 then 1 / 2 else if i = 1 then 1 / 10 else 0
    (∀ x : ℝ, 0 < cosineSeries 1 1 α x ∧ 0 < cosineSeries 1 1 γ x) ∧
    galerkinMode₂ 1 (1 / 10) (7 / 10) 1 1 1 α γ =
      (2 / 1) * ∫ x in (0 : ℝ)..1,
        chemotaxisSpatial₂ 1 (1 / 10) (7 / 10)
          (cosineSeries 1 1 α) (cosineSeries 1 1 γ) x * Real.cos ((1 : ℝ) * (Real.pi / 1) * x) ∧
    printedGalerkinMode₂One 1 (1 / 10) (7 / 10) 1 (γ 1) 1 α γ ≠
      galerkinMode₂ 1 (1 / 10) (7 / 10) 1 1 1 α γ := by
  intro α γ
  have hpos : ∀ x : ℝ, 0 < cosineSeries 1 1 α x ∧ 0 < cosineSeries 1 1 γ x := by
    intro x
    have hcos : -1 ≤ Real.cos (Real.pi * x) := Real.neg_one_le_cos _
    have hu : cosineSeries 1 1 α x = 1 / 2 := by
      rw [cosineSeries_def]
      norm_num [Finset.sum_range_succ, α]
    have hv : cosineSeries 1 1 γ x = 1 / 2 + (1 / 10) * Real.cos (Real.pi * x) := by
      rw [cosineSeries_def]
      norm_num [Finset.sum_range_succ, γ]
    rw [hu, hv]
    exact ⟨by norm_num, by linarith⟩
  have hint : galerkinMode₂ 1 (1 / 10) (7 / 10) 1 1 1 α γ =
      (2 / 1) * ∫ x in (0 : ℝ)..1,
        chemotaxisSpatial₂ 1 (1 / 10) (7 / 10)
          (cosineSeries 1 1 α) (cosineSeries 1 1 γ) x *
          Real.cos ((1 : ℝ) * (Real.pi / 1) * x) := by
    have h := (integral_chemotaxisSpatial₂_mul_cos_eq_galerkin one_ne_zero 1 (1 / 10) (7 / 10)
      1 1 one_pos (le_refl 1) α γ).symm
    push_cast at h
    exact h
  refine ⟨hpos, hint, ?_⟩
  rw [printedGalerkinMode₂One_def, galerkinMode₂_one 1 (1 / 10) (7 / 10) 1 (le_refl 1)]
  rw [Finset.Ico_self 1]
  simp only [Finset.sum_empty]
  have hdiff :
      (-1 * γ 1 * (Real.pi / 1) ^ 2 -
          1 / 10 * (7 / 10) * (α 0 * γ 1 - 1 + α 1 * γ 0 + 0) +
          1 / 10 * (γ 1 - 2 * γ 0 * γ 1 - 0)) -
        (-1 * γ 1 * (Real.pi / 1) ^ 2 -
          1 / 10 * (7 / 10) * (α 0 * γ 1 + α 1 * γ 0 + 0) +
          1 / 10 * (γ 1 - 2 * γ 0 * γ 1 - 0)) =
        7 / 100 := by
    norm_num [α, γ]
  intro heq
  linarith

/-- Positive-parameter, positive-density counterexample separating
`printedGalerkinMode₁TwoChemotaxis` (line 436 of `\eqref{Fsimeqs_twosp}`, using `α₁` instead of
`αᵢ`) from both `galerkinMode₁` and the exact PDE cosine-mode integral under `D₁ = 1`,
`χ = -10 < 0`, `r₁ = 1/10`, `b₁ = 7/10 ∈ (0, 1)`, `L = 1`, `M = 4`, and strictly positive densities
`u(x) = 1/2 + (1/20) cos (π x) + (1/10) cos (2 π x) > 0`,
`v(x) = 1/2 + (1/10) cos (4 π x) > 0`. -/
theorem erratum_galerkin_mode2_chemotaxis_mismatch :
    let α : ℕ → ℝ := fun i ↦
      if i = 0 then 1 / 2 else if i = 1 then 1 / 20 else if i = 2 then 1 / 10 else 0
    let γ : ℕ → ℝ := fun i ↦ if i = 0 then 1 / 2 else if i = 4 then 1 / 10 else 0
    (∀ x : ℝ, 0 < cosineSeries 1 4 α x ∧ 0 < cosineSeries 1 4 γ x) ∧
    galerkinMode₁ 1 (-10) (1 / 10) (7 / 10) 1 4 2 α γ =
      (2 / 1) * ∫ x in (0 : ℝ)..1,
        chemotaxisSpatial₁ 1 (-10) (1 / 10) (7 / 10)
          (cosineSeries 1 4 α) (cosineSeries 1 4 γ)
          (cosineSeries 1 4 (chemicalFourierCoeff 1 γ)) x *
          Real.cos ((2 : ℝ) * (Real.pi / 1) * x) ∧
    printedGalerkinMode₁TwoChemotaxis 1 (-10) (1 / 10) (7 / 10) 1 4 α γ ≠
      galerkinMode₁ 1 (-10) (1 / 10) (7 / 10) 1 4 2 α γ := by
  intro α γ
  have hpos : ∀ x : ℝ, 0 < cosineSeries 1 4 α x ∧ 0 < cosineSeries 1 4 γ x := by
    intro x
    have hc1 := Real.neg_one_le_cos (Real.pi * x)
    have hc2 := Real.neg_one_le_cos (2 * Real.pi * x)
    have hc4 := Real.neg_one_le_cos (4 * Real.pi * x)
    have hu : cosineSeries 1 4 α x =
        1 / 2 + (1 / 20) * Real.cos (Real.pi * x) + (1 / 10) * Real.cos (2 * Real.pi * x) := by
      rw [cosineSeries_def]
      norm_num [Finset.sum_range_succ, α, mul_assoc]
    have hv : cosineSeries 1 4 γ x = 1 / 2 + (1 / 10) * Real.cos (4 * Real.pi * x) := by
      rw [cosineSeries_def]
      norm_num [Finset.sum_range_succ, γ, mul_assoc]
    rw [hu, hv]
    exact ⟨by linarith, by linarith⟩
  have hint : galerkinMode₁ 1 (-10) (1 / 10) (7 / 10) 1 4 2 α γ =
      (2 / 1) * ∫ x in (0 : ℝ)..1,
        chemotaxisSpatial₁ 1 (-10) (1 / 10) (7 / 10)
          (cosineSeries 1 4 α) (cosineSeries 1 4 γ)
          (cosineSeries 1 4 (chemicalFourierCoeff 1 γ)) x *
          Real.cos ((2 : ℝ) * (Real.pi / 1) * x) := by
    have h := (integral_chemotaxisSpatial₁_mul_cos_eq_galerkin one_ne_zero 1 (-10) (1 / 10)
      (7 / 10) 4 2 (by decide) (by decide) α γ).symm
    push_cast at h
    exact h
  refine ⟨hpos, hint, ?_⟩
  rw [printedGalerkinMode₁TwoChemotaxis_def, galerkinMode₁_two 1 (-10) (1 / 10) (7 / 10) 1
    (by decide : 2 ≤ 4)]
  have hico : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hico]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden4 : 0 < 1 + (4 * Real.pi) ^ 2 := by positivity
  intro hEq
  have hsum_eq :
      ∑ i ∈ ({1, 2} : Finset ℕ), ((i + 2 : ℕ) : ℝ) * α 1 * chemicalFourierCoeff 1 γ (i + 2) =
        ∑ i ∈ ({1, 2} : Finset ℕ), ((i + 2 : ℕ) : ℝ) * α i *
          chemicalFourierCoeff 1 γ (i + 2) := by
    have hmul :
        ((-10 : ℝ) * (Real.pi / 1) ^ 2) *
          (∑ i ∈ ({1, 2} : Finset ℕ), ((i + 2 : ℕ) : ℝ) * α 1 *
            chemicalFourierCoeff 1 γ (i + 2)) =
        ((-10 : ℝ) * (Real.pi / 1) ^ 2) *
          (∑ i ∈ ({1, 2} : Finset ℕ), ((i + 2 : ℕ) : ℝ) * α i *
            chemicalFourierCoeff 1 γ (i + 2)) := by
      linarith
    have hneg : (-10 : ℝ) * (Real.pi / 1) ^ 2 ≠ 0 := by
      have hsq : 0 < (Real.pi / 1) ^ 2 := by positivity
      linarith
    exact mul_left_cancel₀ hneg hmul
  simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    not_false_eq_true, Finset.sum_singleton, Nat.reduceAdd, Nat.cast_ofNat] at hsum_eq
  have hterm4 : (4 : ℝ) * α 1 * chemicalFourierCoeff 1 γ 4 =
      (4 : ℝ) * α 2 * chemicalFourierCoeff 1 γ 4 := by
    linarith
  have hbeta4 : chemicalFourierCoeff 1 γ 4 = (1 / 10) / (1 + (4 * Real.pi) ^ 2) := by
    rw [chemicalFourierCoeff_def]
    simp [γ]
  have hbeta4_pos : 0 < chemicalFourierCoeff 1 γ 4 := by
    rw [hbeta4]
    exact div_pos (by norm_num) hden4
  have hα : α 1 = α 2 := by
    have h' : ((4 : ℝ) * chemicalFourierCoeff 1 γ 4) * α 1 =
        ((4 : ℝ) * chemicalFourierCoeff 1 γ 4) * α 2 := by
      linarith
    exact mul_left_cancel₀ (by positivity : (4 : ℝ) * chemicalFourierCoeff 1 γ 4 ≠ 0) h'
  norm_num [α] at hα

/-- Positive-parameter, positive-density counterexample separating `printedGalerkinMode₁TwoReaction`
(line 438 of `\eqref{Fsimeqs_twosp}`, using `r₂` instead of `r₁`) from both `galerkinMode₁` and
the exact PDE cosine-mode integral: under `D₁ = 1`, `χ = -10 < 0`, `r₁ = 1/10`, `r₂ = 1/5`,
`b₁ = 7/10 ∈ (0, 1)`, `L = 1`, `M = 2`, and positive densities
`u(x) = 2/5 + (1/10) cos (2 π x) > 0`, `v(x) = 1/2 > 0`, `printedGalerkinMode₁TwoReaction`
disagrees with `galerkinMode₁` and the PDE projection whenever `r₁ ≠ r₂`. -/
theorem erratum_galerkin_mode2_reaction_mismatch :
    let α : ℕ → ℝ := fun i ↦ if i = 0 then 2 / 5 else if i = 2 then 1 / 10 else 0
    let γ : ℕ → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
    (∀ x : ℝ, 0 < cosineSeries 1 2 α x ∧ 0 < cosineSeries 1 2 γ x) ∧
    galerkinMode₁ 1 (-10) (1 / 10) (7 / 10) 1 2 2 α γ =
      (2 / 1) * ∫ x in (0 : ℝ)..1,
        chemotaxisSpatial₁ 1 (-10) (1 / 10) (7 / 10)
          (cosineSeries 1 2 α) (cosineSeries 1 2 γ)
          (cosineSeries 1 2 (chemicalFourierCoeff 1 γ)) x *
          Real.cos ((2 : ℝ) * (Real.pi / 1) * x) ∧
    printedGalerkinMode₁TwoReaction 1 (-10) (1 / 10) (1 / 5) (7 / 10) 1 2 α γ ≠
      galerkinMode₁ 1 (-10) (1 / 10) (7 / 10) 1 2 2 α γ := by
  intro α γ
  have hpos : ∀ x : ℝ, 0 < cosineSeries 1 2 α x ∧ 0 < cosineSeries 1 2 γ x := by
    intro x
    have hc2 := Real.neg_one_le_cos (2 * Real.pi * x)
    have hu : cosineSeries 1 2 α x = 2 / 5 + (1 / 10) * Real.cos (2 * Real.pi * x) := by
      rw [cosineSeries_def]
      norm_num [Finset.sum_range_succ, α, mul_assoc]
    have hv : cosineSeries 1 2 γ x = 1 / 2 := by
      rw [cosineSeries_def]
      norm_num [Finset.sum_range_succ, γ]
    rw [hu, hv]
    exact ⟨by linarith, by norm_num⟩
  have hint : galerkinMode₁ 1 (-10) (1 / 10) (7 / 10) 1 2 2 α γ =
      (2 / 1) * ∫ x in (0 : ℝ)..1,
        chemotaxisSpatial₁ 1 (-10) (1 / 10) (7 / 10)
          (cosineSeries 1 2 α) (cosineSeries 1 2 γ)
          (cosineSeries 1 2 (chemicalFourierCoeff 1 γ)) x *
          Real.cos ((2 : ℝ) * (Real.pi / 1) * x) := by
    have h := (integral_chemotaxisSpatial₁_mul_cos_eq_galerkin one_ne_zero 1 (-10) (1 / 10)
      (7 / 10) 2 2 (by decide) (by decide) α γ).symm
    push_cast at h
    exact h
  refine ⟨hpos, hint, ?_⟩
  rw [printedGalerkinMode₁TwoReaction_def,
    galerkinMode₁_two 1 (-10) (1 / 10) (7 / 10) 1 (le_refl 2)]
  rw [Finset.Ico_self 1]
  simp only [Finset.sum_empty]
  have hdiff :
      ((-4 : ℝ) * 1 * α 2 * (Real.pi / 1) ^ 2 + (-10) * (Real.pi / 1) ^ 2 *
            (4 * α 0 * chemicalFourierCoeff 1 γ 2 + α 1 * chemicalFourierCoeff 1 γ 1 + 0 -
              ∑ i ∈ Finset.Ico 3 3,
                ((i - 2 : ℕ) : ℝ) * α i * chemicalFourierCoeff 1 γ (i - 2)) -
          (1 / 10) * (7 / 10) * (α 0 * γ 2 + α 2 * γ 0 + α 1 * γ 1 / 2 + 0) +
          (1 / 5) * (α 2 - α 1 ^ 2 / 2 - 2 * α 0 * α 2 - 0)) -
        ((-4 : ℝ) * 1 * α 2 * (Real.pi / 1) ^ 2 + (-10) * (Real.pi / 1) ^ 2 *
            (4 * α 0 * chemicalFourierCoeff 1 γ 2 + α 1 * chemicalFourierCoeff 1 γ 1 + 0 -
              ∑ i ∈ Finset.Ico 3 3,
                ((i - 2 : ℕ) : ℝ) * α i * chemicalFourierCoeff 1 γ (i - 2)) -
          (1 / 10) * (7 / 10) * (α 0 * γ 2 + α 2 * γ 0 + α 1 * γ 1 / 2 + 0) +
          (1 / 10) * (α 2 - α 1 ^ 2 / 2 - 2 * α 0 * α 2 - 0)) =
        1 / 500 := by
    norm_num [α]
  intro heq
  linarith

end Papers.arxiv_2411_00724
