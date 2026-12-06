module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeni Grishin, "Irregular Fixation: I.
   Fixed points and librating orbits of the Brown Hamiltonian", arXiv:2407.05122 (v1),
   https://arxiv.org/abs/2407.05122, DOI: https://doi.org/10.1093/mnras/stae1833. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05122.FixedPoints

/-!
# Phase Space, Separatrix Energy, and Bifurcation Curves of the Brown Hamiltonian

Formalizes the normalized total Hamiltonian (`C = 1`), the separatrix energy `ℋ_sep`, the
fixed-point energy `ℋ_fixed`, the exact energy-gap identity `ℋ_fixed - ℋ_sep = 9 (1 - u) e_fix⁴`,
global 2D `(e₁, ω₁)` phase-space maximality at the fixed point, prograde/retrograde symmetry
breaking of `ℋ_fixed - ℋ_sep`, the Appendix A bifurcation curve `ε_SA(j_z)`, and concrete
astrophysical non-vacuity benchmarks from Sections 2.3, 3, and Appendix A of Evgeni Grishin,
*Irregular Fixation: I. Fixed points and librating orbits of the Brown Hamiltonian*
(`arXiv:2407.05122v1`).

## Main declarations

- `normalizedHamiltonian`: total Hamiltonian normalized by `C = 1`.
- `separatrixEnergy`: separatrix energy `ℋ_sep = 1 - 3 j_z² - (9/8) ε_SA j_z (1 - j_z²)`.
- `fixedPointEnergy`: energy `ℋ_fixed` evaluated at `(e_fix, ι_fix, π / 2)`.
- `fixedPointEnergy_sub_separatrixEnergy`: exact identity
  `ℋ_fixed - ℋ_sep = 9 (1 - (9/8) ε_SA j_z) e_fix⁴`.
- `normalizedHamiltonian_le_fixedPointEnergy`: global 2D `(e₁, ω₁)` phase-space maximality of
  `ℋ_fixed` over all `0 ≤ e₁ < 1` and `ω₁ ∈ ℝ` at fixed `j_z`.
- `fixedPointEnergy_gap_anti_prograde`, `fixedPointEnergy_gap_mono_retrograde`: prograde vs.
  retrograde monotonicity of `ℋ_fixed - ℋ_sep` in `ε_SA`.
- `bifurcationEps`, `fixedPointComplementSq_eq_one_iff_bifurcationEps`,
  `hasDerivAt_bifurcationEps_sqrt_three_fifths`: bifurcation curve `ε_SA(j_z)` and its
  first-order expansion at `j_z = ±√(3/5)`.
- `empiricalBoundaryEps`: empirical librating-circulating transition fit.
- `retrograde_birth_benchmark`: concrete proof that `j_z = -0.8` has no ZLK fixed point at
  `ε_SA = 0` (`|-0.8| > √(3/5)`) but acquires an interior fixed point at `ε_SA = 0.1`.

## Source correspondence

- `mnras_guide.tex`, Section 2.3 (`Eq. (19)`,
  lines 290–325), Section 3 (`Eq. (20)`, lines 389–411), and Appendix A
  (`Eq. (21)`, lines 467–475).
-/

public section

namespace Papers.arxiv_2407_05122

noncomputable section

/-- Total Hamiltonian normalized by `C = 1`. -/
def normalizedHamiltonian (epsSA jz e₁ inc ω₁ : ℝ) : ℝ :=
  totalHamiltonian 1 epsSA jz e₁ inc ω₁

/-- Separatrix energy `ℋ_sep = 1 - 3 j_z² - (9/8) ε_SA j_z (1 - j_z²)`. -/
def separatrixEnergy (epsSA jz : ℝ) : ℝ :=
  1 - 3 * jz ^ 2 - ((9 : ℝ) / 8) * epsSA * jz * (1 - jz ^ 2)

/-- Normalized Hamiltonian evaluated at the interior fixed point `(e_fix, ι_fix, π / 2)`. -/
def fixedPointEnergy (epsSA jz : ℝ) : ℝ :=
  normalizedHamiltonian epsSA jz (fixedPointEcc epsSA jz)
    (Real.arccos (fixedPointCosInc epsSA jz)) (Real.pi / 2)

/-- Bifurcation curve `ε_SA(j_z) = (8 / (9 j_z)) (1 - (5/3) j_z²) / (1 + (5/3) j_z²)` where
`e_fix = 0`. -/
def bifurcationEps (jz : ℝ) : ℝ :=
  (8 / (9 * jz)) * ((1 - ((5 : ℝ) / 3) * jz ^ 2) / (1 + ((5 : ℝ) / 3) * jz ^ 2))

/-- Piecewise empirical fit for the librating-circulating transition boundary. -/
def empiricalBoundaryEps (epsSA jz : ℝ) : ℝ :=
  if 0 < jz then
    (2 : ℝ) / 5 * (Real.sqrt ((3 : ℝ) / 5) - jz) ^ ((7 : ℝ) / 10)
  else if ((2 : ℝ) / 25) ≤ epsSA then
    (2 : ℝ) / 25 + (1 : ℝ) / 2 * ((4 : ℝ) / 5 + jz) ^ ((13 : ℝ) / 25)
  else
    (2 : ℝ) / 25 - (27 : ℝ) / 50 * ((4 : ℝ) / 5 + jz) ^ ((13 : ℝ) / 25)

theorem normalizedHamiltonian_def (epsSA jz e₁ inc ω₁ : ℝ) :
    normalizedHamiltonian epsSA jz e₁ inc ω₁ =
      totalHamiltonian 1 epsSA jz e₁ inc ω₁ := by
  unfold normalizedHamiltonian; rfl

theorem separatrixEnergy_def (epsSA jz : ℝ) :
    separatrixEnergy epsSA jz =
      1 - 3 * jz ^ 2 - ((9 : ℝ) / 8) * epsSA * jz * (1 - jz ^ 2) := by
  unfold separatrixEnergy; rfl

theorem fixedPointEnergy_def (epsSA jz : ℝ) :
    fixedPointEnergy epsSA jz =
      normalizedHamiltonian epsSA jz (fixedPointEcc epsSA jz)
        (Real.arccos (fixedPointCosInc epsSA jz)) (Real.pi / 2) := by
  unfold fixedPointEnergy; rfl

theorem bifurcationEps_def (jz : ℝ) :
    bifurcationEps jz =
      (8 / (9 * jz)) * ((1 - ((5 : ℝ) / 3) * jz ^ 2) / (1 + ((5 : ℝ) / 3) * jz ^ 2)) := by
  unfold bifurcationEps; rfl

theorem empiricalBoundaryEps_def (epsSA jz : ℝ) :
    empiricalBoundaryEps epsSA jz =
      if 0 < jz then
        (2 : ℝ) / 5 * (Real.sqrt ((3 : ℝ) / 5) - jz) ^ ((7 : ℝ) / 10)
      else if ((2 : ℝ) / 25) ≤ epsSA then
        (2 : ℝ) / 25 + (1 : ℝ) / 2 * ((4 : ℝ) / 5 + jz) ^ ((13 : ℝ) / 25)
      else
        (2 : ℝ) / 25 - (27 : ℝ) / 50 * ((4 : ℝ) / 5 + jz) ^ ((13 : ℝ) / 25) := by
  unfold empiricalBoundaryEps; rfl

/-- Rescaling property `ℋ / C = ℋ_{C=1}`. -/
theorem totalHamiltonian_div_C (C epsSA jz e₁ inc ω₁ : ℝ) (hC : C ≠ 0) :
    totalHamiltonian C epsSA jz e₁ inc ω₁ / C =
      normalizedHamiltonian epsSA jz e₁ inc ω₁ := by
  rw [normalizedHamiltonian_def, totalHamiltonian_apply, totalHamiltonian_apply,
    quadrupoleHamiltonian_apply, quadrupoleHamiltonian_apply,
    brownHamiltonian_apply, brownHamiltonian_apply]
  field_simp [hC]

/-- At `e₁ = 0` with `cos ι = j_z`, the normalized Hamiltonian equals `ℋ_sep` identically for
every argument of pericentre `ω₁`. -/
theorem normalizedHamiltonian_circular_eq_separatrixEnergy (epsSA jz inc ω₁ : ℝ)
    (hinc : Real.cos inc = jz) :
    normalizedHamiltonian epsSA jz 0 inc ω₁ = separatrixEnergy epsSA jz := by
  rw [normalizedHamiltonian_def, totalHamiltonian_apply, quadrupoleHamiltonian_apply,
    brownHamiltonian_apply, separatrixEnergy_def, hinc]
  ring

/-- Decomposition of `ℋ(e₁, ι, π / 2) - ℋ_sep` along the constant-`j_z` slice `ω₁ = π / 2`
in terms of `x² = 1 - e₁²`. -/
theorem normalizedHamiltonian_pi_div_two_sub_separatrixEnergy {epsSA jz e₁ inc : ℝ}
    (he0 : 0 ≤ e₁) (he1 : e₁ < 1) (hvam : verticalAngularMomentum e₁ inc = jz) :
    normalizedHamiltonian epsSA jz e₁ inc (Real.pi / 2) - separatrixEnergy epsSA jz =
      3 * e₁ ^ 2 *
        (3 * (1 - ((9 : ℝ) / 8) * epsSA * jz) -
          5 * (1 + ((9 : ℝ) / 8) * epsSA * jz) * (jz ^ 2 / (1 - e₁ ^ 2))) := by
  have hx_pos : 0 < 1 - e₁ ^ 2 := by nlinarith
  have hxs_pos : 0 < Real.sqrt (1 - e₁ ^ 2) := Real.sqrt_pos.mpr hx_pos
  have hcos : Real.cos inc = jz / Real.sqrt (1 - e₁ ^ 2) := by
    rw [verticalAngularMomentum_apply] at hvam
    exact eq_div_of_mul_eq hxs_pos.ne'
      (mul_comm (Real.sqrt (1 - e₁ ^ 2)) (Real.cos inc) ▸ hvam)
  have hsin_sq : Real.sin inc ^ 2 = 1 - Real.cos inc ^ 2 := Real.sin_sq inc
  have hsq : Real.sqrt (1 - e₁ ^ 2) ^ 2 = 1 - e₁ ^ 2 := Real.sq_sqrt hx_pos.le
  rw [normalizedHamiltonian_def, totalHamiltonian_apply, quadrupoleHamiltonian_apply,
    brownHamiltonian_apply, separatrixEnergy_def, Real.sin_pi_div_two, hsin_sq, hcos]
  have hxs_ne := hxs_pos.ne'
  have hx_ne := hx_pos.ne'
  field_simp [hxs_ne, hx_ne]
  rw [hsq]
  ring

/-- Exact distance of the fixed-point energy from the separatrix:
`ℋ_fixed - ℋ_sep = 9 (1 - (9/8) ε_SA j_z) e_fix⁴`. -/
theorem fixedPointEnergy_sub_separatrixEnergy {epsSA jz : ℝ} (h : HasInteriorFixedPoint epsSA jz) :
    fixedPointEnergy epsSA jz - separatrixEnergy epsSA jz =
      9 * (1 - ((9 : ℝ) / 8) * epsSA * jz) * fixedPointEcc epsSA jz ^ 4 := by
  have hb := fixedPoint_bounds h
  have hx_pos : 0 < fixedPointComplementSq epsSA jz := fixedPointComplementSq_pos h
  rcases (hasInteriorFixedPoint_iff epsSA jz).mp h with ⟨hu, hjz, _, _⟩
  have hr_pos : 0 < fixedPointRatio epsSA jz := fixedPointRatio_pos hu
  rw [abs_lt] at hu
  have hu1 : 1 - ((9 : ℝ) / 8) * epsSA * jz ≠ 0 := by linarith
  have hslice := @normalizedHamiltonian_pi_div_two_sub_separatrixEnergy epsSA
    _ _ _ hb.1.le hb.2.1 hb.2.2.2.2
  rw [fixedPointEnergy_def, hslice, hb.2.2.1]
  have hx4 : fixedPointComplementSq epsSA jz ^ 2 = fixedPointRatio epsSA jz * jz ^ 2 := by
    rw [fixedPointComplementSq_def, mul_pow, Real.sq_sqrt hr_pos.le, sq_abs]
  have hmul := fixedPointRatio_mul_denom hu1
  have hbal :
      5 * (1 + ((9 : ℝ) / 8) * epsSA * jz) * jz ^ 2 =
        3 * (1 - ((9 : ℝ) / 8) * epsSA * jz) * fixedPointComplementSq epsSA jz ^ 2 := by
    rw [hx4]
    linear_combination -(jz ^ 2) * hmul
  have hx_ne : fixedPointComplementSq epsSA jz ≠ 0 := hx_pos.ne'
  have he_sq : fixedPointEcc epsSA jz ^ 2 = 1 - fixedPointComplementSq epsSA jz := by
    linarith [hb.2.2.1]
  calc
    3 * fixedPointEcc epsSA jz ^ 2 *
        (3 * (1 - ((9 : ℝ) / 8) * epsSA * jz) -
          5 * (1 + ((9 : ℝ) / 8) * epsSA * jz) * (jz ^ 2 / fixedPointComplementSq epsSA jz))
      = 3 * fixedPointEcc epsSA jz ^ 2 *
          ((3 * (1 - ((9 : ℝ) / 8) * epsSA * jz) * fixedPointComplementSq epsSA jz -
            5 * (1 + ((9 : ℝ) / 8) * epsSA * jz) * jz ^ 2) /
            fixedPointComplementSq epsSA jz) := by
          field_simp [hx_ne]
    _ = 3 * fixedPointEcc epsSA jz ^ 2 *
          ((3 * (1 - ((9 : ℝ) / 8) * epsSA * jz) * fixedPointComplementSq epsSA jz -
            3 * (1 - ((9 : ℝ) / 8) * epsSA * jz) * fixedPointComplementSq epsSA jz ^ 2) /
            fixedPointComplementSq epsSA jz) := by
          rw [hbal]
    _ = 9 * (1 - ((9 : ℝ) / 8) * epsSA * jz) * fixedPointEcc epsSA jz ^ 2 *
          (1 - fixedPointComplementSq epsSA jz) := by
          field_simp [hx_ne]
          ring
    _ = 9 * (1 - ((9 : ℝ) / 8) * epsSA * jz) * fixedPointEcc epsSA jz ^ 4 := by
          rw [← he_sq]
          ring

/-- Strictly positive energy separation `ℋ_sep < ℋ_fixed` on the interior fixed-point domain. -/
theorem separatrixEnergy_lt_fixedPointEnergy {epsSA jz : ℝ} (h : HasInteriorFixedPoint epsSA jz) :
    separatrixEnergy epsSA jz < fixedPointEnergy epsSA jz := by
  have hb := fixedPoint_bounds h
  have hdiff := fixedPointEnergy_sub_separatrixEnergy h
  have hu := ((hasInteriorFixedPoint_iff epsSA jz).mp h).1
  rw [abs_lt] at hu
  have hu1 : 0 < 1 - ((9 : ℝ) / 8) * epsSA * jz := by linarith
  have he4 : 0 < fixedPointEcc epsSA jz ^ 4 := pow_pos hb.1 4
  nlinarith

/-- Maximality of `ℋ_fixed` along the slice `ω₁ = π / 2` for fixed `j_z`. -/
theorem normalizedHamiltonian_le_fixedPointEnergy_pi_div_two {epsSA jz e₁ inc : ℝ}
    (h : HasInteriorFixedPoint epsSA jz) (he0 : 0 ≤ e₁) (he1 : e₁ < 1)
    (hvam : verticalAngularMomentum e₁ inc = jz) :
    normalizedHamiltonian epsSA jz e₁ inc (Real.pi / 2) ≤ fixedPointEnergy epsSA jz := by
  have hb := fixedPoint_bounds h
  have hx1_pos : 0 < 1 - e₁ ^ 2 := by nlinarith
  rcases (hasInteriorFixedPoint_iff epsSA jz).mp h with ⟨hu, hjz, _, _⟩
  have hr_pos : 0 < fixedPointRatio epsSA jz := fixedPointRatio_pos hu
  rw [abs_lt] at hu
  have hu1 : 0 < 1 - ((9 : ℝ) / 8) * epsSA * jz := by linarith
  have hx4 : fixedPointComplementSq epsSA jz ^ 2 = fixedPointRatio epsSA jz * jz ^ 2 := by
    rw [fixedPointComplementSq_def, mul_pow, Real.sq_sqrt hr_pos.le, sq_abs]
  have hmul := fixedPointRatio_mul_denom hu1.ne'
  have hbal :
      5 * (1 + ((9 : ℝ) / 8) * epsSA * jz) * jz ^ 2 =
        3 * (1 - ((9 : ℝ) / 8) * epsSA * jz) * fixedPointComplementSq epsSA jz ^ 2 := by
    rw [hx4]
    linear_combination -(jz ^ 2) * hmul
  have hslice := @normalizedHamiltonian_pi_div_two_sub_separatrixEnergy epsSA
    _ _ _ he0 he1 hvam
  have hfix := fixedPointEnergy_sub_separatrixEnergy h
  have he_sq : fixedPointEcc epsSA jz ^ 2 = 1 - fixedPointComplementSq epsSA jz := by
    linarith [hb.2.2.1]
  have hx1_ne : 1 - e₁ ^ 2 ≠ 0 := hx1_pos.ne'
  have hdiff_id :
      normalizedHamiltonian epsSA jz e₁ inc (Real.pi / 2) - separatrixEnergy epsSA jz =
        9 * (1 - ((9 : ℝ) / 8) * epsSA * jz) *
          (fixedPointEcc epsSA jz ^ 4 -
            ((1 - e₁ ^ 2) - fixedPointComplementSq epsSA jz) ^ 2 / (1 - e₁ ^ 2)) := by
    rw [hslice]
    have hstep :
        3 * e₁ ^ 2 *
            (3 * (1 - ((9 : ℝ) / 8) * epsSA * jz) -
              5 * (1 + ((9 : ℝ) / 8) * epsSA * jz) * (jz ^ 2 / (1 - e₁ ^ 2))) =
          3 * e₁ ^ 2 *
            ((3 * (1 - ((9 : ℝ) / 8) * epsSA * jz) * (1 - e₁ ^ 2) -
              3 * (1 - ((9 : ℝ) / 8) * epsSA * jz) * fixedPointComplementSq epsSA jz ^ 2) /
              (1 - e₁ ^ 2)) := by
      have h1 :
          3 * e₁ ^ 2 *
              (3 * (1 - ((9 : ℝ) / 8) * epsSA * jz) -
                5 * (1 + ((9 : ℝ) / 8) * epsSA * jz) * (jz ^ 2 / (1 - e₁ ^ 2))) =
            3 * e₁ ^ 2 *
              ((3 * (1 - ((9 : ℝ) / 8) * epsSA * jz) * (1 - e₁ ^ 2) -
                5 * (1 + ((9 : ℝ) / 8) * epsSA * jz) * jz ^ 2) / (1 - e₁ ^ 2)) := by
        field_simp [hx1_ne]
      rw [h1, hbal]
    rw [hstep]
    have he_pow4 : fixedPointEcc epsSA jz ^ 4 = (1 - fixedPointComplementSq epsSA jz) ^ 2 := by
      have hsq2 : fixedPointEcc epsSA jz ^ 4 = (fixedPointEcc epsSA jz ^ 2) ^ 2 := by ring
      rw [hsq2, he_sq]
    rw [he_pow4]
    field_simp [hx1_ne]
    ring
  have hsq_nonneg :
      0 ≤ ((1 - e₁ ^ 2) - fixedPointComplementSq epsSA jz) ^ 2 / (1 - e₁ ^ 2) := by
    positivity
  nlinarith

/-- Global 2D phase-space maximality: for any fixed `(ε_SA, j_z)` admitting an interior fixed
point, the normalized Hamiltonian attains its global maximum over all `(e₁, ι, ω₁)` with
`0 ≤ e₁ < 1` and `√(1 - e₁²) cos ι = j_z` at `(e_fix, ι_fix, π / 2)`. -/
theorem normalizedHamiltonian_le_fixedPointEnergy {epsSA jz e₁ inc ω₁ : ℝ}
    (h : HasInteriorFixedPoint epsSA jz) (he0 : 0 ≤ e₁) (he1 : e₁ < 1)
    (hvam : verticalAngularMomentum e₁ inc = jz) :
    normalizedHamiltonian epsSA jz e₁ inc ω₁ ≤ fixedPointEnergy epsSA jz := by
  have hu := ((hasInteriorFixedPoint_iff epsSA jz).mp h).1
  rw [abs_lt] at hu
  have hu_pos : 0 < 1 + ((9 : ℝ) / 8) * epsSA * jz := by linarith
  have hdiff :
      normalizedHamiltonian epsSA jz e₁ inc (Real.pi / 2) -
          normalizedHamiltonian epsSA jz e₁ inc ω₁ =
        15 * (1 + ((9 : ℝ) / 8) * epsSA * jz) * e₁ ^ 2 * Real.sin inc ^ 2 *
          (1 - Real.sin ω₁ ^ 2) := by
    simp only [normalizedHamiltonian_def, totalHamiltonian_apply, quadrupoleHamiltonian_apply,
      brownHamiltonian_apply, Real.sin_pi_div_two]
    ring
  have hsin_le : 0 ≤ 1 - Real.sin ω₁ ^ 2 := by
    have := Real.sin_sq_le_one ω₁
    linarith
  have hω : normalizedHamiltonian epsSA jz e₁ inc ω₁ ≤
      normalizedHamiltonian epsSA jz e₁ inc (Real.pi / 2) := by
    have hnn : 0 ≤ 15 * (1 + ((9 : ℝ) / 8) * epsSA * jz) * e₁ ^ 2 * Real.sin inc ^ 2 *
        (1 - Real.sin ω₁ ^ 2) := by positivity
    linarith
  exact hω.trans (normalizedHamiltonian_le_fixedPointEnergy_pi_div_two h he0 he1 hvam)

/-- Prograde energy-gap trend (`j_z > 0`): on the interior fixed-point domain, increasing `ε_SA`
decreases `ℋ_fixed - ℋ_sep`. -/
theorem fixedPointEnergy_gap_anti_prograde {jz eps₁ eps₂ : ℝ} (hjz : 0 < jz) (heps : eps₁ ≤ eps₂)
    (h₁ : HasInteriorFixedPoint eps₁ jz) (h₂ : HasInteriorFixedPoint eps₂ jz) :
    fixedPointEnergy eps₂ jz - separatrixEnergy eps₂ jz ≤
      fixedPointEnergy eps₁ jz - separatrixEnergy eps₁ jz := by
  rw [fixedPointEnergy_sub_separatrixEnergy h₁, fixedPointEnergy_sub_separatrixEnergy h₂]
  have he_le := fixedPointEcc_anti_prograde hjz heps h₁ h₂
  have he0 : 0 ≤ fixedPointEcc eps₂ jz := by
    rw [fixedPointEcc_def]; exact Real.sqrt_nonneg _
  have he4_le : fixedPointEcc eps₂ jz ^ 4 ≤ fixedPointEcc eps₁ jz ^ 4 :=
    pow_le_pow_left₀ he0 he_le 4
  have he1_nonneg : 0 ≤ fixedPointEcc eps₁ jz ^ 4 := by
    rw [fixedPointEcc_def]; exact pow_nonneg (Real.sqrt_nonneg _) 4
  have hu₁ := ((hasInteriorFixedPoint_iff eps₁ jz).mp h₁).1
  have hu₂ := ((hasInteriorFixedPoint_iff eps₂ jz).mp h₂).1
  rw [abs_lt] at hu₁ hu₂
  have hu2_nonneg : 0 ≤ 1 - ((9 : ℝ) / 8) * eps₂ * jz := by linarith
  have hu_le : 1 - ((9 : ℝ) / 8) * eps₂ * jz ≤ 1 - ((9 : ℝ) / 8) * eps₁ * jz := by nlinarith
  have hmul : (1 - ((9 : ℝ) / 8) * eps₂ * jz) * fixedPointEcc eps₂ jz ^ 4 ≤
      (1 - ((9 : ℝ) / 8) * eps₁ * jz) * fixedPointEcc eps₁ jz ^ 4 :=
    mul_le_mul hu_le he4_le (pow_nonneg he0 4) (by linarith)
  nlinarith

/-- Retrograde energy-gap trend (`j_z < 0`): on the interior fixed-point domain, increasing `ε_SA`
increases `ℋ_fixed - ℋ_sep`. -/
theorem fixedPointEnergy_gap_mono_retrograde {jz eps₁ eps₂ : ℝ} (hjz : jz < 0) (heps : eps₁ ≤ eps₂)
    (h₁ : HasInteriorFixedPoint eps₁ jz) (h₂ : HasInteriorFixedPoint eps₂ jz) :
    fixedPointEnergy eps₁ jz - separatrixEnergy eps₁ jz ≤
      fixedPointEnergy eps₂ jz - separatrixEnergy eps₂ jz := by
  rw [fixedPointEnergy_sub_separatrixEnergy h₁, fixedPointEnergy_sub_separatrixEnergy h₂]
  have he_le := fixedPointEcc_mono_retrograde hjz heps h₁ h₂
  have he0 : 0 ≤ fixedPointEcc eps₁ jz := by
    rw [fixedPointEcc_def]; exact Real.sqrt_nonneg _
  have he4_le : fixedPointEcc eps₁ jz ^ 4 ≤ fixedPointEcc eps₂ jz ^ 4 :=
    pow_le_pow_left₀ he0 he_le 4
  have hu₁ := ((hasInteriorFixedPoint_iff eps₁ jz).mp h₁).1
  have hu₂ := ((hasInteriorFixedPoint_iff eps₂ jz).mp h₂).1
  rw [abs_lt] at hu₁ hu₂
  have hu1_nonneg : 0 ≤ 1 - ((9 : ℝ) / 8) * eps₁ * jz := by linarith
  have hu_le : 1 - ((9 : ℝ) / 8) * eps₁ * jz ≤ 1 - ((9 : ℝ) / 8) * eps₂ * jz := by nlinarith
  have hmul : (1 - ((9 : ℝ) / 8) * eps₁ * jz) * fixedPointEcc eps₁ jz ^ 4 ≤
      (1 - ((9 : ℝ) / 8) * eps₂ * jz) * fixedPointEcc eps₂ jz ^ 4 :=
    mul_le_mul hu_le he4_le (pow_nonneg he0 4) (by linarith)
  nlinarith

/-- Bifurcation curve characterization: for `j_z ≠ 0` and `|(9/8) ε_SA j_z| < 1`, the fixed point
reaches the circular boundary `x_fix² = 1` (`e_fix = 0`) if and only if
`ε_SA = (8 / (9 j_z)) (1 - (5/3) j_z²) / (1 + (5/3) j_z²)`. -/
theorem fixedPointComplementSq_eq_one_iff_bifurcationEps {epsSA jz : ℝ}
    (hu : |((9 : ℝ) / 8) * epsSA * jz| < 1) (hjz : jz ≠ 0) :
    fixedPointComplementSq epsSA jz = 1 ↔ epsSA = bifurcationEps jz := by
  have hr_pos : 0 < fixedPointRatio epsSA jz := fixedPointRatio_pos hu
  rw [abs_lt] at hu
  have hu1 : 0 < 1 - ((9 : ℝ) / 8) * epsSA * jz := by linarith
  have hden : 0 < 1 + ((5 : ℝ) / 3) * jz ^ 2 := by positivity
  have hmul := fixedPointRatio_mul_denom hu1.ne'
  constructor
  · intro hx1
    rw [fixedPointComplementSq_def] at hx1
    have hsq : (Real.sqrt (fixedPointRatio epsSA jz) * |jz|) ^ 2 = 1 ^ 2 := by rw [hx1]
    rw [mul_pow, Real.sq_sqrt hr_pos.le, sq_abs, one_pow] at hsq
    have hlin : 5 * (1 + ((9 : ℝ) / 8) * epsSA * jz) * jz ^ 2 =
        3 * (1 - ((9 : ℝ) / 8) * epsSA * jz) := by
      linear_combination -(jz ^ 2) * hmul + (3 * (1 - ((9 : ℝ) / 8) * epsSA * jz)) * hsq
    rw [bifurcationEps_def, div_mul_div_comm,
      eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hjz) hden.ne')]
    linarith
  · intro heps
    rw [fixedPointComplementSq_def]
    have hsq1 : Real.sqrt (fixedPointRatio epsSA jz) * |jz| =
        Real.sqrt (fixedPointRatio epsSA jz * jz ^ 2) := by
      rw [Real.sqrt_mul hr_pos.le, Real.sqrt_sq_eq_abs]
    rw [hsq1, Real.sqrt_eq_one]
    have hden' : 3 * (1 - ((9 : ℝ) / 8) * epsSA * jz) ≠ 0 := mul_ne_zero (by norm_num) hu1.ne'
    have heps' : epsSA * (9 * jz) * (1 + ((5 : ℝ) / 3) * jz ^ 2) =
        8 * (1 - ((5 : ℝ) / 3) * jz ^ 2) := by
      rw [heps, bifurcationEps_def]
      field_simp [hjz, hden.ne']
    have hlin2 : 5 * (1 + ((9 : ℝ) / 8) * epsSA * jz) * jz ^ 2 =
        3 * (1 - ((9 : ℝ) / 8) * epsSA * jz) := by
      linarith
    refine mul_right_cancel₀ hden' ?_
    linear_combination (jz ^ 2) * hmul + hlin2

/-- The bifurcation curve vanishes at the classical Lidov–Kozai critical values
`j_z = ±√(3/5)`. -/
theorem bifurcationEps_zero_at_sqrt_three_fifths :
    bifurcationEps (Real.sqrt ((3 : ℝ) / 5)) = 0 ∧
      bifurcationEps (-Real.sqrt ((3 : ℝ) / 5)) = 0 := by
  have hsq : Real.sqrt ((3 : ℝ) / 5) ^ 2 = (3 : ℝ) / 5 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [bifurcationEps_def, hsq]
    norm_num
  · rw [bifurcationEps_def, neg_sq, hsq]
    norm_num

/-- First-order expansion of the bifurcation curve at `j_z = √(3/5)`:
`dε_SA / dj_z |_{j_z = √(3/5)} = -40 / 27`. -/
theorem hasDerivAt_bifurcationEps_sqrt_three_fifths :
    HasDerivAt bifurcationEps (-(40 : ℝ) / 27) (Real.sqrt ((3 : ℝ) / 5)) := by
  let j₀ := Real.sqrt ((3 : ℝ) / 5)
  have hj₀_pos : 0 < j₀ := Real.sqrt_pos.mpr (by norm_num)
  have hj₀_sq : j₀ ^ 2 = (3 : ℝ) / 5 := Real.sq_sqrt (by norm_num)
  have hden0 : 1 + ((5 : ℝ) / 3) * j₀ ^ 2 = 2 := by rw [hj₀_sq]; norm_num
  have hnum0 : 1 - ((5 : ℝ) / 3) * j₀ ^ 2 = 0 := by rw [hj₀_sq]; norm_num
  have hj_sq : HasDerivAt (fun j : ℝ ↦ j ^ 2) (2 * j₀) j₀ := by
    have h : HasDerivAt (fun j : ℝ ↦ j * j) (1 * j₀ + j₀ * 1) j₀ :=
      (hasDerivAt_id' j₀).mul (hasDerivAt_id' j₀)
    simpa only [sq, one_mul, mul_one, two_mul] using h
  have hnum : HasDerivAt (fun j : ℝ ↦ 1 - ((5 : ℝ) / 3) * j ^ 2)
      (-((5 : ℝ) / 3) * (2 * j₀)) j₀ := by
    convert (hasDerivAt_const j₀ (1 : ℝ)).sub (hj_sq.const_mul ((5 : ℝ) / 3)) using 1
    ring
  have hden : HasDerivAt (fun j : ℝ ↦ 1 + ((5 : ℝ) / 3) * j ^ 2)
      (((5 : ℝ) / 3) * (2 * j₀)) j₀ := by
    convert (hasDerivAt_const j₀ (1 : ℝ)).add (hj_sq.const_mul ((5 : ℝ) / 3)) using 1
    ring
  have hquot := hnum.div hden (by rw [hden0]; norm_num)
  have hpref : HasDerivAt (fun j : ℝ ↦ 8 / (9 * j))
      (-8 * 9 / (9 * j₀) ^ 2) j₀ := by
    have h9 : HasDerivAt (fun j : ℝ ↦ 9 * j) 9 j₀ := by
      simpa using (hasDerivAt_id' j₀).const_mul (9 : ℝ)
    convert (h9.inv (mul_ne_zero (by norm_num) hj₀_pos.ne')).const_mul (8 : ℝ) using 1
    · ext j
      simp only [Pi.inv_apply, div_eq_mul_inv]
    · ring
  have hprod := hpref.mul hquot
  refine hprod.congr_deriv ?_
  simp only [Pi.div_apply, hnum0, hden0]
  have hj₀_ne : j₀ ≠ 0 := hj₀_pos.ne'
  field_simp [hj₀_ne]
  ring

/-- The empirical boundary fit vanishes at `j_z = √(3/5)`. -/
theorem empiricalBoundaryEps_sqrt_three_fifths :
    empiricalBoundaryEps 0 (Real.sqrt ((3 : ℝ) / 5)) = 0 := by
  have hpos : 0 < Real.sqrt ((3 : ℝ) / 5) := Real.sqrt_pos.mpr (by norm_num)
  rw [empiricalBoundaryEps]
  split_ifs
  simp [Real.zero_rpow]

/-- Intended-domain non-vacuity benchmark: for retrograde `j_z = -0.8`, the unperturbed
double-averaging limit (`ε_SA = 0`) admits no interior fixed point (`|-0.8| > √(3/5)`), whereas
including the Brown Hamiltonian at `ε_SA = 0.1` creates a genuine interior fixed point. -/
theorem retrograde_birth_benchmark :
    ¬ HasInteriorFixedPoint 0 (-((4 : ℝ) / 5)) ∧
      HasInteriorFixedPoint ((1 : ℝ) / 10) (-((4 : ℝ) / 5)) := by
  constructor
  · intro h
    rcases (hasInteriorFixedPoint_iff 0 (-((4 : ℝ) / 5))).mp h with ⟨_, _, hx, _⟩
    rw [fixedPointComplementSq_def, fixedPointRatio_def] at hx
    have hrat : 5 * (1 + ((9 : ℝ) / 8) * 0 * (-((4 : ℝ) / 5))) /
        (3 * (1 - ((9 : ℝ) / 8) * 0 * (-((4 : ℝ) / 5)))) = (5 : ℝ) / 3 := by
      norm_num
    have habs : |-((4 : ℝ) / 5)| = (4 : ℝ) / 5 := by norm_num
    rw [hrat, habs] at hx
    have hsq : (1 : ℝ) ^ 2 < (Real.sqrt ((5 : ℝ) / 3) * ((4 : ℝ) / 5)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg ((5 : ℝ) / 3)]
  · apply hasInteriorFixedPoint_of_u_ge_neg_quarter
    · norm_num
    · norm_num
    · norm_num
    · rw [fixedPointComplementSq_def, fixedPointRatio_def]
      have hrat : 5 * (1 + ((9 : ℝ) / 8) * ((1 : ℝ) / 10) * (-((4 : ℝ) / 5))) /
          (3 * (1 - ((9 : ℝ) / 8) * ((1 : ℝ) / 10) * (-((4 : ℝ) / 5)))) = (455 : ℝ) / 327 := by
        norm_num
      have habs : |-((4 : ℝ) / 5)| = (4 : ℝ) / 5 := by norm_num
      rw [hrat, habs]
      have hsq : (Real.sqrt ((455 : ℝ) / 327) * ((4 : ℝ) / 5)) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg ((455 : ℝ) / 327)]

end

end Papers.arxiv_2407_05122
