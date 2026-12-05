module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, Cory D. Hauck, Jingwei Hu,
   Jeffrey R. Haack, "A Nonlinear, Conservative, Entropic Fokker-Planck Model for Multi-Species
   Collisions", arXiv:2404.11775 (v1), https://arxiv.org/abs/2404.11775. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11775.ConservationLaws
public import Papers.arxiv_2404_11775.RelaxationMatching

/-!
# Two-Species Model Comparison and Pirner Admissibility Conditions

Two-species collision-rate ratio parameterization, pairwise conservation equivalences, Pirner
admissibility conditions, deduction of off-diagonal and full physical parameter admissibility under
pairwise conservation, positive and strict-gap witnesses, and compiled typographical disproofs
(`arXiv:2404.11775v1`, Appendix A).

## Main declarations

* `Papers.arxiv_2404_11775.pirnerRateCoeff12`, `Papers.arxiv_2404_11775.pirnerRateCoeff21`,
  `Papers.arxiv_2404_11775.pirnerEpsilon`,
  `Papers.arxiv_2404_11775.pirnerRateCoeff_div_eq_pirnerEpsilon`,
  `Papers.arxiv_2404_11775.IsTwoSpeciesConservationParams`,
  `Papers.arxiv_2404_11775.isTwoSpeciesConservationParams_iff_conservationRelations`,
  `Papers.arxiv_2404_11775.isTwoSpeciesConservationParams_iff_isConservationParameterRelations`,
  `Papers.arxiv_2404_11775.isTwoSpeciesConservationParams_iff_isModelSymmetric`, and
  `Papers.arxiv_2404_11775.isTwoSpeciesConservationParams_iff_isPairwiseConservative`:
  two-species parameterization and conservation-symmetry equivalences.
* `Papers.arxiv_2404_11775.IsPirnerAdmissible`,
  `Papers.arxiv_2404_11775.pirner_alpha_bounds`,
  `Papers.arxiv_2404_11775.pirner_beta_bounds`,
  `Papers.arxiv_2404_11775.pirner_gamma_bounds`,
  `Papers.arxiv_2404_11775.isPhysicallyAdmissibleParams_offDiag_of_isPirnerAdmissible`, and
  `Papers.arxiv_2404_11775.isPhysicallyAdmissibleParams_of_isPirnerAdmissible`: Pirner
  admissibility conditions and implication of physical parameter admissibility under pairwise
  conservation.
* `Papers.arxiv_2404_11775.exists_pirnerAdmissible_and_symmetric`,
  `Papers.arxiv_2404_11775.exists_physicallyAdmissible_symmetric_not_pirnerAdmissible`,
  `Papers.arxiv_2404_11775.counterexample_pirnerEpsilon_print_typo`, and
  `Papers.arxiv_2404_11775.counterexample_alpha21_self_ref_typo`: positive witness, strict
  generalization gap witness, and compiled print-typo counterexamples.

## Source correspondence

* `main.tex` (`arXiv:2404.11775v1`): Appendix A.

## Formalization Notes

* In `main.tex` (`arXiv:2404.11775v1`, Appendix A), the display for
  `\varepsilon` (line 1645) prints `\lambda_{1,2}/\lambda_{1,2}` in place of
  `\lambda_{1,2}/\lambda_{2,1}`, and `\label{eq:alpha_21_def}` (line 1656) prints `\alpha_{2,1}`
  on the right-hand side in place of `\alpha_{1,2}`. Both are disproved on positive tuples below.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2404_11775

open Real

/-! ### 1. Two-Species Parameterization and Conservation Equivalences -/

section TwoSpeciesParameterization

/-- Rescaled cross-species collision-rate coefficient $c_{1,2} = \lambda_{1,2} / n_2$ in the
two-species parameterization. -/
def pirnerRateCoeff12 (n : Fin 2 → ℝ) (lam : Fin 2 → Fin 2 → ℝ) : ℝ := lam 0 1 / n 1
theorem pirnerRateCoeff12_def (n : Fin 2 → ℝ) (lam : Fin 2 → Fin 2 → ℝ) :
    pirnerRateCoeff12 n lam = lam 0 1 / n 1 := rfl

/-- Rescaled cross-species collision-rate coefficient $c_{2,1} = \lambda_{2,1} / n_1$ in the
two-species parameterization. -/
def pirnerRateCoeff21 (n : Fin 2 → ℝ) (lam : Fin 2 → Fin 2 → ℝ) : ℝ := lam 1 0 / n 0
theorem pirnerRateCoeff21_def (n : Fin 2 → ℝ) (lam : Fin 2 → Fin 2 → ℝ) :
    pirnerRateCoeff21 n lam = lam 1 0 / n 0 := rfl

/-- Collision-rate ratio $\varepsilon = \frac{n_1}{n_2}\frac{\lambda_{1,2}}{\lambda_{2,1}}$ in
the two-species parameterization. -/
def pirnerEpsilon (n : Fin 2 → ℝ) (lam : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (n 0 / n 1) * (lam 0 1 / lam 1 0)
theorem pirnerEpsilon_def (n : Fin 2 → ℝ) (lam : Fin 2 → Fin 2 → ℝ) :
    pirnerEpsilon n lam = (n 0 / n 1) * (lam 0 1 / lam 1 0) := rfl

/-- Nonnegativity of `pirnerEpsilon` for `0 ≤ n 0`, `0 < n 1`, `0 ≤ lam 0 1`, and `0 < lam 1 0`. -/
theorem pirnerEpsilon_nonneg {n : Fin 2 → ℝ} {lam : Fin 2 → Fin 2 → ℝ}
    (hn0 : 0 ≤ n 0) (hn1 : 0 < n 1) (hlam01 : 0 ≤ lam 0 1) (hlam10 : 0 < lam 1 0) :
    0 ≤ pirnerEpsilon n lam := by
  rw [pirnerEpsilon_def]
  exact mul_nonneg (div_nonneg hn0 hn1.le) (div_nonneg hlam01 hlam10.le)

/-- Strict positivity of `pirnerEpsilon` when `0 < n 0`, `0 < n 1`, `0 < lam 0 1`, and
`0 < lam 1 0`. -/
theorem pirnerEpsilon_pos {n : Fin 2 → ℝ} {lam : Fin 2 → Fin 2 → ℝ}
    (hn0 : 0 < n 0) (hn1 : 0 < n 1) (hlam01 : 0 < lam 0 1) (hlam10 : 0 < lam 1 0) :
    0 < pirnerEpsilon n lam := by
  rw [pirnerEpsilon_def]; positivity

/-- For nonzero `n 0`, `n 1`, and `lam 1 0`, the ratio
`pirnerRateCoeff12 n lam / pirnerRateCoeff21 n lam` equals `pirnerEpsilon n lam`. -/
theorem pirnerRateCoeff_div_eq_pirnerEpsilon {n : Fin 2 → ℝ} {lam : Fin 2 → Fin 2 → ℝ}
    (hn0 : n 0 ≠ 0) (hn1 : n 1 ≠ 0) (hlam10 : lam 1 0 ≠ 0) :
    pirnerRateCoeff12 n lam / pirnerRateCoeff21 n lam = pirnerEpsilon n lam := by
  rw [pirnerRateCoeff12_def, pirnerRateCoeff21_def, pirnerEpsilon_def]
  field_simp [hn0, hn1, hlam10]

/-- Two-species `(1, 0)` pairwise conservation parameter relations expressed in terms of
`pirnerEpsilon`. -/
def IsTwoSpeciesConservationParams (m n : Fin 2 → ℝ) (lam α β γ : Fin 2 → Fin 2 → ℝ) : Prop :=
  (α 1 0 = 1 - ((m 0 * n 0 * lam 0 1) / (m 1 * n 1 * lam 1 0)) * (1 - α 0 1)) ∧
    (β 1 0 = 1 - ((n 0 * lam 0 1) / (n 1 * lam 1 0)) * (1 - β 0 1)) ∧
    (γ 1 0 = m 0 * pirnerEpsilon n lam * (1 - α 0 1) - pirnerEpsilon n lam * γ 0 1)

@[simp] theorem isTwoSpeciesConservationParams_iff (m n : Fin 2 → ℝ)
    (lam α β γ : Fin 2 → Fin 2 → ℝ) :
    IsTwoSpeciesConservationParams m n lam α β γ ↔
      (α 1 0 = 1 - ((m 0 * n 0 * lam 0 1) / (m 1 * n 1 * lam 1 0)) * (1 - α 0 1)) ∧
        (β 1 0 = 1 - ((n 0 * lam 0 1) / (n 1 * lam 1 0)) * (1 - β 0 1)) ∧
        (γ 1 0 = m 0 * pirnerEpsilon n lam * (1 - α 0 1) - pirnerEpsilon n lam * γ 0 1) :=
  Iff.rfl

/-- For nonzero masses, number densities, and cross-species collision frequencies,
`IsTwoSpeciesConservationParams` is equivalent to the off-diagonal `(0, 1)` and `(1, 0)`
pairwise conservation parameter relations. -/
theorem isTwoSpeciesConservationParams_iff_conservationRelations {m n : Fin 2 → ℝ}
    {lam α β γ : Fin 2 → Fin 2 → ℝ} (hm0 : m 0 ≠ 0) (hm1 : m 1 ≠ 0) (hn0 : n 0 ≠ 0)
    (hn1 : n 1 ≠ 0) (hlam01 : lam 0 1 ≠ 0) (hlam10 : lam 1 0 ≠ 0) :
    IsTwoSpeciesConservationParams m n lam α β γ ↔
      ∀ i j : Fin 2, i ≠ j →
        α j i = 1 - ((m i * n i * lam i j) / (m j * n j * lam j i)) * (1 - α i j) ∧
        β j i = 1 - ((n i * lam i j) / (n j * lam j i)) * (1 - β i j) ∧
        γ j i = (1 / (n j * lam j i)) *
          (m i * n i * lam i j * (1 - α i j) - n i * lam i j * γ i j) := by
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ ?_⟩
  · rw [isTwoSpeciesConservationParams_iff, pirnerEpsilon_def] at h
    rcases h with ⟨hα, hβ, hγ⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact absurd rfl hij
    · refine ⟨hα, hβ, ?_⟩
      rw [hγ]; field_simp [hn1, hlam10]
    · refine ⟨?_, ?_, ?_⟩
      · field_simp [hm0, hm1, hn0, hn1, hlam01, hlam10] at hα ⊢; linarith
      · field_simp [hn0, hn1, hlam01, hlam10] at hβ ⊢; linarith
      · field_simp [hm1, hn0, hn1, hlam01, hlam10] at hα hγ ⊢; linarith
    · exact absurd rfl hij
  · rcases h 0 1 (by decide) with ⟨hα, hβ, hγ⟩
    rw [isTwoSpeciesConservationParams_iff, pirnerEpsilon_def]
    refine ⟨hα, hβ, ?_⟩
    rw [hγ]; field_simp [hn1, hlam10]

/-- Under nonzero masses, number densities, and collision frequencies together with the diagonal
compatibility condition `2 * γ i i = m i * (1 - α i i)`, `IsTwoSpeciesConservationParams` is
equivalent to `IsConservationParameterRelations`. -/
theorem isTwoSpeciesConservationParams_iff_isConservationParameterRelations
    {m n : Fin 2 → ℝ} {lam α β γ : Fin 2 → Fin 2 → ℝ}
    (hm : ∀ i, m i ≠ 0) (hn : ∀ i, n i ≠ 0) (hlam : ∀ i j, lam i j ≠ 0)
    (hdiag : ∀ i, 2 * γ i i = m i * (1 - α i i)) :
    IsTwoSpeciesConservationParams m n lam α β γ ↔
      IsConservationParameterRelations m n lam α β γ := by
  rw [isTwoSpeciesConservationParams_iff_conservationRelations (hm 0) (hm 1) (hn 0) (hn 1)
      (hlam 0 1) (hlam 1 0), isConservationParameterRelations_iff]
  refine ⟨fun h i j ↦ ?_, fun h i j _ ↦ h i j⟩
  by_cases hij : i = j
  · subst hij
    have hd := hdiag i
    exact ⟨by field_simp [hm i, hn i, hlam i i]; ring,
      by field_simp [hn i, hlam i i]; ring,
      by field_simp [hn i, hlam i i]; linarith⟩
  · exact h i j hij

/-- Under nonzero masses, number densities, and collision frequencies together with the diagonal
compatibility condition `2 * γ i i = m i * (1 - α i i)`, `IsTwoSpeciesConservationParams` is
equivalent to `IsModelSymmetric`. -/
theorem isTwoSpeciesConservationParams_iff_isModelSymmetric
    {m n : Fin 2 → ℝ} {lam α β γ : Fin 2 → Fin 2 → ℝ}
    (hm : ∀ i, m i ≠ 0) (hn : ∀ i, n i ≠ 0) (hlam : ∀ i j, lam i j ≠ 0)
    (hdiag : ∀ i, 2 * γ i i = m i * (1 - α i i)) :
    IsTwoSpeciesConservationParams m n lam α β γ ↔ IsModelSymmetric m n lam α β γ :=
  (isTwoSpeciesConservationParams_iff_isConservationParameterRelations hm hn hlam hdiag).trans
    (isModelSymmetric_iff_isConservationParameterRelations hm hn hlam).symm

/-- Universal pairwise conservation across admissible two-species velocity densities with
prescribed number densities `n` is equivalent to `IsTwoSpeciesConservationParams`. -/
theorem isTwoSpeciesConservationParams_iff_isPairwiseConservative {d : ℕ} (hd : 0 < d)
    {m n : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    {lam α β γ : Fin 2 → Fin 2 → ℝ} (hlam : ∀ i j, lam i j ≠ 0) :
    (∀ f : Fin 2 → Vel d → ℝ,
      (∀ i, IsAdmissibleVelocityDensity d (f i) ∧ numberDensity (f i) = n i) →
      (∀ i j, 0 < mixtureTheta (m i) (mixtureTemperature d β γ
        (fun k ↦ bulkVelocity (m k) (f k)) (fun k ↦ temperature d (m k) (f k)) i j)) →
      IsPairwiseConservative d 2 m lam α β γ f) ↔
    IsTwoSpeciesConservationParams m n lam α β γ :=
  (isPairwiseConservative_iff_parameterRelations_ne hd hm hn hlam).trans
    (isTwoSpeciesConservationParams_iff_conservationRelations (hm 0).ne' (hm 1).ne'
      (hn 0).ne' (hn 1).ne' (hlam 0 1) (hlam 1 0)).symm

end TwoSpeciesParameterization

/-! ### 2. Pirner Admissibility Conditions and Physical Parameter Bounds -/

section PirnerAdmissibility

/-- Two-species admissibility conditions on `pirnerEpsilon`, `γ 0 1`, `α 0 1`, and `β 0 1`. -/
def IsPirnerAdmissible (m n : Fin 2 → ℝ) (lam α β γ : Fin 2 → Fin 2 → ℝ) : Prop :=
  let ε := pirnerEpsilon n lam
  ε ≤ 1 ∧ ε ≤ m 1 / m 0 ∧ (0 ≤ γ 0 1 ∧ γ 0 1 ≤ m 0 * (1 - α 0 1)) ∧
    (ε / (1 + ε) ≤ α 0 1 ∧ α 0 1 ≤ 1) ∧ (ε / (1 + ε) ≤ β 0 1 ∧ β 0 1 ≤ 1)

@[simp] theorem isPirnerAdmissible_iff (m n : Fin 2 → ℝ) (lam α β γ : Fin 2 → Fin 2 → ℝ) :
    IsPirnerAdmissible m n lam α β γ ↔
      pirnerEpsilon n lam ≤ 1 ∧ pirnerEpsilon n lam ≤ m 1 / m 0 ∧
        (0 ≤ γ 0 1 ∧ γ 0 1 ≤ m 0 * (1 - α 0 1)) ∧
        (pirnerEpsilon n lam / (1 + pirnerEpsilon n lam) ≤ α 0 1 ∧ α 0 1 ≤ 1) ∧
        (pirnerEpsilon n lam / (1 + pirnerEpsilon n lam) ≤ β 0 1 ∧ β 0 1 ≤ 1) :=
  Iff.rfl

/-- Under two-species conservation and Pirner admissibility, both cross-species bulk-velocity
weights satisfy `0 ≤ α 0 1 ≤ 1` and `0 ≤ α 1 0 ≤ 1`. -/
theorem pirner_alpha_bounds {m n : Fin 2 → ℝ} {lam α β γ : Fin 2 → Fin 2 → ℝ}
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) (hlam : ∀ i j, 0 ≤ lam i j)
    (hlam10 : 0 < lam 1 0) (hcons : IsTwoSpeciesConservationParams m n lam α β γ)
    (hpirner : IsPirnerAdmissible m n lam α β γ) :
    (0 ≤ α 0 1 ∧ α 0 1 ≤ 1) ∧ (0 ≤ α 1 0 ∧ α 1 0 ≤ 1) := by
  rw [isTwoSpeciesConservationParams_iff] at hcons
  rw [isPirnerAdmissible_iff] at hpirner
  rcases hcons with ⟨hα10, _, _⟩
  rcases hpirner with ⟨_, hεm, _, ⟨hα01_lb, hα01_ub⟩, _⟩
  have hε_nonneg : 0 ≤ pirnerEpsilon n lam :=
    pirnerEpsilon_nonneg (hn 0).le (hn 1) (hlam 0 1) hlam10
  have hα01_nonneg : 0 ≤ α 0 1 := (div_nonneg hε_nonneg (by linarith)).trans hα01_lb
  have hm0 : 0 < m 0 := hm 0
  have hm1 : 0 < m 1 := hm 1
  have hcoeff_eq :
      (m 0 * n 0 * lam 0 1) / (m 1 * n 1 * lam 1 0) = (m 0 / m 1) * pirnerEpsilon n lam := by
    rw [pirnerEpsilon_def]
    field_simp [hm1.ne', (hn 1).ne', hlam10.ne']
  have hcoeff_nonneg : 0 ≤ (m 0 * n 0 * lam 0 1) / (m 1 * n 1 * lam 1 0) := by
    rw [hcoeff_eq]; positivity
  have hcoeff_le : (m 0 * n 0 * lam 0 1) / (m 1 * n 1 * lam 1 0) ≤ 1 := by
    rw [hcoeff_eq]
    calc (m 0 / m 1) * pirnerEpsilon n lam
        ≤ (m 0 / m 1) * (m 1 / m 0) := mul_le_mul_of_nonneg_left hεm (by positivity)
      _ = 1 := by field_simp [hm0.ne', hm1.ne']
  have h1α_nonneg : 0 ≤ 1 - α 0 1 := sub_nonneg.mpr hα01_ub
  have hprod_le : ((m 0 * n 0 * lam 0 1) / (m 1 * n 1 * lam 1 0)) * (1 - α 0 1) ≤ 1 :=
    (mul_le_mul hcoeff_le (by linarith) h1α_nonneg zero_le_one).trans_eq (mul_one 1)
  have hprod_nonneg : 0 ≤ ((m 0 * n 0 * lam 0 1) / (m 1 * n 1 * lam 1 0)) * (1 - α 0 1) :=
    mul_nonneg hcoeff_nonneg h1α_nonneg
  exact ⟨⟨hα01_nonneg, hα01_ub⟩, ⟨by linarith, by linarith⟩⟩

/-- Under two-species conservation and Pirner admissibility, both cross-species temperature
weights satisfy `0 ≤ β 0 1 ≤ 1` and `0 ≤ β 1 0 ≤ 1`. -/
theorem pirner_beta_bounds {m n : Fin 2 → ℝ} {lam α β γ : Fin 2 → Fin 2 → ℝ}
    (hn : ∀ i, 0 < n i) (hlam : ∀ i j, 0 ≤ lam i j) (hlam10 : 0 < lam 1 0)
    (hcons : IsTwoSpeciesConservationParams m n lam α β γ)
    (hpirner : IsPirnerAdmissible m n lam α β γ) :
    (0 ≤ β 0 1 ∧ β 0 1 ≤ 1) ∧ (0 ≤ β 1 0 ∧ β 1 0 ≤ 1) := by
  rw [isTwoSpeciesConservationParams_iff] at hcons
  rw [isPirnerAdmissible_iff] at hpirner
  rcases hcons with ⟨_, hβ10, _⟩
  rcases hpirner with ⟨hε1, _, _, _, ⟨hβ01_lb, hβ01_ub⟩⟩
  have hε_nonneg : 0 ≤ pirnerEpsilon n lam :=
    pirnerEpsilon_nonneg (hn 0).le (hn 1) (hlam 0 1) hlam10
  have hβ01_nonneg : 0 ≤ β 0 1 := (div_nonneg hε_nonneg (by linarith)).trans hβ01_lb
  have hcoeff_eq : (n 0 * lam 0 1) / (n 1 * lam 1 0) = pirnerEpsilon n lam := by
    rw [pirnerEpsilon_def]
    field_simp [(hn 1).ne', hlam10.ne']
  have h1β_nonneg : 0 ≤ 1 - β 0 1 := sub_nonneg.mpr hβ01_ub
  have hprod_le : ((n 0 * lam 0 1) / (n 1 * lam 1 0)) * (1 - β 0 1) ≤ 1 := by
    rw [hcoeff_eq]
    exact (mul_le_mul hε1 (by linarith) h1β_nonneg zero_le_one).trans_eq (mul_one 1)
  have hprod_nonneg : 0 ≤ ((n 0 * lam 0 1) / (n 1 * lam 1 0)) * (1 - β 0 1) := by
    rw [hcoeff_eq]
    exact mul_nonneg hε_nonneg h1β_nonneg
  exact ⟨⟨hβ01_nonneg, hβ01_ub⟩, ⟨by linarith, by linarith⟩⟩

/-- Under two-species conservation and Pirner admissibility, both cross-species
friction-heating coefficients satisfy `0 ≤ γ 0 1` and `0 ≤ γ 1 0`. -/
theorem pirner_gamma_bounds {m n : Fin 2 → ℝ} {lam α β γ : Fin 2 → Fin 2 → ℝ}
    (hn : ∀ i, 0 < n i) (hlam : ∀ i j, 0 ≤ lam i j) (hlam10 : 0 < lam 1 0)
    (hcons : IsTwoSpeciesConservationParams m n lam α β γ)
    (hpirner : IsPirnerAdmissible m n lam α β γ) :
    0 ≤ γ 0 1 ∧ 0 ≤ γ 1 0 := by
  rw [isTwoSpeciesConservationParams_iff] at hcons
  rw [isPirnerAdmissible_iff] at hpirner
  rcases hcons with ⟨_, _, hγ10⟩
  rcases hpirner with ⟨_, _, ⟨hγ01_lb, hγ01_ub⟩, _, _⟩
  have hε_nonneg : 0 ≤ pirnerEpsilon n lam :=
    pirnerEpsilon_nonneg (hn 0).le (hn 1) (hlam 0 1) hlam10
  have hγ10_eq : γ 1 0 = pirnerEpsilon n lam * (m 0 * (1 - α 0 1) - γ 0 1) := by
    rw [hγ10]; ring
  exact ⟨hγ01_lb, hγ10_eq ▸ mul_nonneg hε_nonneg (sub_nonneg.mpr hγ01_ub)⟩

/-- Off-diagonal physical parameter admissibility derived from universal pairwise conservation
together with Pirner admissibility for a positive two-species mixture. -/
theorem isPhysicallyAdmissibleParams_offDiag_of_isPirnerAdmissible {d : ℕ} (hd : 0 < d)
    {m n : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    {lam α β γ : Fin 2 → Fin 2 → ℝ} (hlam : ∀ i j, 0 < lam i j)
    (hcons : ∀ f : Fin 2 → Vel d → ℝ,
      (∀ i, IsAdmissibleVelocityDensity d (f i) ∧ numberDensity (f i) = n i) →
      (∀ i j, 0 < mixtureTheta (m i) (mixtureTemperature d β γ
        (fun k ↦ bulkVelocity (m k) (f k)) (fun k ↦ temperature d (m k) (f k)) i j)) →
      IsPairwiseConservative d 2 m lam α β γ f)
    (hpirner : IsPirnerAdmissible m n lam α β γ) :
    ∀ i j : Fin 2, i ≠ j →
      (0 ≤ α i j ∧ α i j ≤ 1) ∧ (0 ≤ β i j ∧ β i j ≤ 1) ∧ 0 ≤ γ i j := by
  have h2 : IsTwoSpeciesConservationParams m n lam α β γ :=
    (isTwoSpeciesConservationParams_iff_isPairwiseConservative hd hm hn
      (fun i j ↦ (hlam i j).ne')).mp hcons
  have hα := pirner_alpha_bounds hm hn (fun i j ↦ (hlam i j).le) (hlam 1 0) h2 hpirner
  have hβ := pirner_beta_bounds hn (fun i j ↦ (hlam i j).le) (hlam 1 0) h2 hpirner
  have hγ := pirner_gamma_bounds hn (fun i j ↦ (hlam i j).le) (hlam 1 0) h2 hpirner
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨hα.1, hβ.1, hγ.1⟩
  · exact ⟨hα.2, hβ.2, hγ.2⟩
  · exact absurd rfl hij

/-- Full physical parameter admissibility `IsPhysicallyAdmissibleParams α β γ` for two species
derived from universal pairwise conservation, Pirner admissibility, and intra-species diagonal
parameter bounds. -/
theorem isPhysicallyAdmissibleParams_of_isPirnerAdmissible {d : ℕ} (hd : 0 < d)
    {m n : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    {lam α β γ : Fin 2 → Fin 2 → ℝ} (hlam : ∀ i j, 0 < lam i j)
    (hcons : ∀ f : Fin 2 → Vel d → ℝ,
      (∀ i, IsAdmissibleVelocityDensity d (f i) ∧ numberDensity (f i) = n i) →
      (∀ i j, 0 < mixtureTheta (m i) (mixtureTemperature d β γ
        (fun k ↦ bulkVelocity (m k) (f k)) (fun k ↦ temperature d (m k) (f k)) i j)) →
      IsPairwiseConservative d 2 m lam α β γ f)
    (hpirner : IsPirnerAdmissible m n lam α β γ)
    (hdiag : ∀ i : Fin 2,
      (0 ≤ α i i ∧ α i i ≤ 1) ∧ (0 ≤ β i i ∧ β i i ≤ 1) ∧ 0 ≤ γ i i) :
    IsPhysicallyAdmissibleParams α β γ := by
  have hoff := isPhysicallyAdmissibleParams_offDiag_of_isPirnerAdmissible hd hm hn hlam hcons
    hpirner
  rw [isPhysicallyAdmissibleParams_iff]
  intro i j
  by_cases hij : i = j
  · subst hij; exact hdiag i
  · exact hoff i j hij

end PirnerAdmissibility

/-! ### 3. Non-Vacuity Witnesses, Strict Separation Gap, and Typographical Disproofs -/

section WitnessesAndErrata

/-- Non-vacuity witness: there exist unequal-mass, unequal-density positive two-species
parameters satisfying Pirner admissibility, two-species conservation, pairwise model symmetry,
physical parameter admissibility with strict couplings, and universal pairwise conservation. -/
theorem exists_pirnerAdmissible_and_symmetric :
    ∃ (m n : Fin 2 → ℝ) (lam α β γ : Fin 2 → Fin 2 → ℝ),
      m 0 ≠ m 1 ∧ n 0 ≠ n 1 ∧
      (∀ i, 0 < m i) ∧ (∀ i, 0 < n i) ∧ (∀ i j, 0 < lam i j) ∧
      IsPirnerAdmissible m n lam α β γ ∧ IsTwoSpeciesConservationParams m n lam α β γ ∧
      IsModelSymmetric m n lam α β γ ∧ IsPhysicallyAdmissibleParams α β γ ∧
      (∀ i j, 0 < α i j ∧ α i j < 1 ∧ 0 < β i j ∧ β i j < 1 ∧ 0 < γ i j) ∧
      (∀ (d : ℕ), 0 < d → ∀ f : Fin 2 → Vel d → ℝ,
        (∀ i, IsAdmissibleVelocityDensity d (f i) ∧ numberDensity (f i) = n i) →
        (∀ i j, 0 < mixtureTheta (m i) (mixtureTemperature d β γ
          (fun k ↦ bulkVelocity (m k) (f k)) (fun k ↦ temperature d (m k) (f k)) i j)) →
        IsPairwiseConservative d 2 m lam α β γ f) := by
  let m : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let n : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let lam : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let α : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 0 then 7 / 8 else 1 / 2
  let β : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 0 then 3 / 4 else 1 / 2
  let γ : Fin 2 → Fin 2 → ℝ := fun i j ↦
    if i = 0 then (1 / 4 : ℝ) else if j = 0 then 1 / 8 else 1 / 2
  have hm_pos : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
  have hn_pos : ∀ i, 0 < n i := fun i ↦ by fin_cases i <;> norm_num [n]
  have hlam_pos : ∀ i j, 0 < lam i j := fun _ _ ↦ by norm_num [lam]
  have hpirner : IsPirnerAdmissible m n lam α β γ := by
    rw [isPirnerAdmissible_iff, pirnerEpsilon_def]
    norm_num [m, n, lam, α, β, γ]
  have hcons : IsTwoSpeciesConservationParams m n lam α β γ := by
    rw [isTwoSpeciesConservationParams_iff, pirnerEpsilon_def]
    norm_num [m, n, lam, α, β, γ]
  have hsym : IsModelSymmetric m n lam α β γ :=
    (isTwoSpeciesConservationParams_iff_isModelSymmetric (fun i ↦ (hm_pos i).ne')
      (fun i ↦ (hn_pos i).ne') (fun i j ↦ (hlam_pos i j).ne')
      (fun i ↦ by fin_cases i <;> norm_num [m, α, γ])).mp hcons
  have hstrict : ∀ i j, 0 < α i j ∧ α i j < 1 ∧ 0 < β i j ∧ β i j < 1 ∧ 0 < γ i j :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [α, β, γ]
  have hadm : IsPhysicallyAdmissibleParams α β γ := by
    rw [isPhysicallyAdmissibleParams_iff]
    intro i j
    rcases hstrict i j with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩, h5.le⟩
  refine ⟨m, n, lam, α, β, γ, by norm_num [m], by norm_num [n], hm_pos, hn_pos, hlam_pos,
    hpirner, hcons, hsym, hadm, hstrict, fun d hd f hf hθ ↦ ?_⟩
  exact isPairwiseConservative_of_isModelSymmetric hd.ne' (fun i ↦ (hm_pos i).ne') hsym
    (fun i ↦ (hf i).1) (fun i ↦ (hf i).2) hθ

/-- Strict generalization gap: there exist unequal-mass, positive two-species symmetric mixture
parameters satisfying pairwise model symmetry, physical admissibility, and strict coupling
bounds (`0 < α, β < 1`, `0 < γ`) while violating Pirner admissibility. -/
theorem exists_physicallyAdmissible_symmetric_not_pirnerAdmissible :
    ∃ (m n : Fin 2 → ℝ) (lam α β γ : Fin 2 → Fin 2 → ℝ),
      m 0 ≠ m 1 ∧ (∀ i, 0 < m i) ∧ (∀ i, 0 < n i) ∧ (∀ i j, 0 < lam i j) ∧
      IsModelSymmetric m n lam α β γ ∧ IsTwoSpeciesConservationParams m n lam α β γ ∧
      IsPhysicallyAdmissibleParams α β γ ∧
      (∀ i j, 0 < α i j ∧ α i j < 1 ∧ 0 < β i j ∧ β i j < 1 ∧ 0 < γ i j) ∧
      ¬ IsPirnerAdmissible m n lam α β γ := by
  let m : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let n : Fin 2 → ℝ := fun _ ↦ 1
  let lam : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 2 else 1
  let α := symmetricMixtureAlpha m n lam
  let β := symmetricMixtureBeta n lam
  let γ := symmetricMixtureGamma m n lam
  have hm_pos : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
  have hn_pos : ∀ i, 0 < n i := fun _ ↦ zero_lt_one
  have hlam_pos : ∀ i j, 0 < lam i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [lam]
  have hsym : IsModelSymmetric m n lam α β γ :=
    isModelSymmetric_symmetricMixture
      (fun i j ↦ ne_of_gt <| by
        have := hm_pos i; have := hm_pos j; have := hn_pos i; have := hn_pos j
        have := hlam_pos i j; have := hlam_pos j i; positivity)
      (fun i j ↦ ne_of_gt <| by
        have := hn_pos i; have := hn_pos j; have := hlam_pos i j; have := hlam_pos j i
        positivity)
  have hcons : IsTwoSpeciesConservationParams m n lam α β γ :=
    (isTwoSpeciesConservationParams_iff_isModelSymmetric (fun i ↦ (hm_pos i).ne')
      (fun i ↦ (hn_pos i).ne') (fun i j ↦ (hlam_pos i j).ne') (fun i ↦ by
        simp only [α, γ, symmetricMixtureGamma_def, symmetricMixtureDelta_def,
          symmetricMixtureAlpha_def]
        fin_cases i <;> norm_num [m, n, lam])).mpr hsym
  have hstrict : ∀ i j, 0 < α i j ∧ α i j < 1 ∧ 0 < β i j ∧ β i j < 1 ∧ 0 < γ i j := by
    intro i j
    simp only [α, β, γ, symmetricMixtureAlpha_def, symmetricMixtureBeta_def,
      symmetricMixtureGamma_def, symmetricMixtureDelta_def]
    fin_cases i <;> fin_cases j <;> norm_num [m, n, lam]
  have hadm : IsPhysicallyAdmissibleParams α β γ := by
    rw [isPhysicallyAdmissibleParams_iff]
    intro i j
    rcases hstrict i j with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩, h5.le⟩
  have hnot : ¬ IsPirnerAdmissible m n lam α β γ := by
    intro h
    rw [isPirnerAdmissible_iff, pirnerEpsilon_def] at h
    norm_num [n, lam] at h
  exact ⟨m, n, lam, α, β, γ, by norm_num [m], hm_pos, hn_pos, hlam_pos, hsym, hcons, hadm,
    hstrict, hnot⟩

/-- Explicit counterexample showing that the literal printed expression
`(n 0 / n 1) * (lam 0 1 / lam 0 1)` differs from `pirnerRateCoeff12 n lam / pirnerRateCoeff21 n lam`
on positive number densities and collision frequencies. -/
theorem counterexample_pirnerEpsilon_print_typo :
    ∃ (n : Fin 2 → ℝ) (lam : Fin 2 → Fin 2 → ℝ),
      (∀ i, 0 < n i) ∧ (∀ i j, 0 < lam i j) ∧
      (n 0 / n 1) * (lam 0 1 / lam 0 1) ≠ pirnerRateCoeff12 n lam / pirnerRateCoeff21 n lam := by
  let n : Fin 2 → ℝ := fun _ ↦ 1
  let lam : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 0 then 2 else 1
  refine ⟨n, lam, fun _ ↦ zero_lt_one,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [lam], ?_⟩
  rw [pirnerRateCoeff12_def, pirnerRateCoeff21_def]
  norm_num [n, lam]

/-- Explicit counterexample showing that the self-referential printed equation for `α 1 0` fails
on a valid positive, model-symmetric, physically admissible, and Pirner-admissible two-species
parameter tuple. -/
theorem counterexample_alpha21_self_ref_typo :
    ∃ (m n : Fin 2 → ℝ) (lam α β γ : Fin 2 → Fin 2 → ℝ),
      (∀ i, 0 < m i) ∧ (∀ i, 0 < n i) ∧ (∀ i j, 0 < lam i j) ∧
      IsModelSymmetric m n lam α β γ ∧ IsTwoSpeciesConservationParams m n lam α β γ ∧
      IsPhysicallyAdmissibleParams α β γ ∧ IsPirnerAdmissible m n lam α β γ ∧
      α 1 0 ≠ 1 - ((m 0 * n 0 * lam 0 1) / (m 1 * n 1 * lam 1 0)) * (1 - α 1 0) := by
  let m : Fin 2 → ℝ := fun _ ↦ 1
  let n : Fin 2 → ℝ := fun _ ↦ 1
  let lam : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 0 then 2 else 1
  let α : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 0 then 3 / 4 else 1 / 2
  let β : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 0 then 3 / 4 else 1 / 2
  let γ : Fin 2 → Fin 2 → ℝ := fun i j ↦
    if i = 1 ∧ j = 0 then (1 / 8 : ℝ) else 1 / 4
  have hm_pos : ∀ i, 0 < m i := fun _ ↦ zero_lt_one
  have hn_pos : ∀ i, 0 < n i := fun _ ↦ zero_lt_one
  have hlam_pos : ∀ i j, 0 < lam i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [lam]
  have hcons : IsTwoSpeciesConservationParams m n lam α β γ := by
    rw [isTwoSpeciesConservationParams_iff, pirnerEpsilon_def]
    norm_num [m, n, lam, α, β, γ]
  have hsym : IsModelSymmetric m n lam α β γ :=
    (isTwoSpeciesConservationParams_iff_isModelSymmetric (fun i ↦ (hm_pos i).ne')
      (fun i ↦ (hn_pos i).ne') (fun i j ↦ (hlam_pos i j).ne')
      (fun i ↦ by fin_cases i <;> norm_num [m, α, γ])).mp hcons
  have hadm : IsPhysicallyAdmissibleParams α β γ := by
    rw [isPhysicallyAdmissibleParams_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [α, β, γ]
  have hpirner : IsPirnerAdmissible m n lam α β γ := by
    rw [isPirnerAdmissible_iff, pirnerEpsilon_def]
    norm_num [m, n, lam, α, β, γ]
  refine ⟨m, n, lam, α, β, γ, hm_pos, hn_pos, hlam_pos, hsym, hcons, hadm, hpirner, ?_⟩
  norm_num [m, n, lam, α]

end WitnessesAndErrata
end Papers.arxiv_2404_11775
