module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Orbits of the hyperoctahedral
   group as Euclidean designs", arXiv:2406.04023, https://arxiv.org/abs/2406.04023. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import Papers.arxiv_2406_04023.OrbitExamples

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.MvPolynomial.Sphere

/-!
# Tight Euclidean Designs (`\ref{FG}`), Spherical Design Bridge, and Low-Dimensional Examples

Formalizes:
1. The $n = 4, J = \{1, 2, 3, 4\}$ $7$-design classifications (`n4_full_J_seven_iff_R2`,
   `n4_full_J_seven_iff_R3`, `n4_full_J_seven_R3_counterexample`);
2. The equivalence between constant-weight unit-sphere `IsEuclideanDesign` and
   `Quadrature.IsSphericalDesign` (`isEuclideanDesign_unitSphere_iff_isSphericalDesign`),
   instantiated on the $24$ minimal nonzero norm vectors of $D_4$ and $D_4^*$
   (`d4_minimal_isSphericalDesign`, `d4_dual_minimal_isSphericalDesign`);
3. The introductory antipodal tight designs for $t = 1$ (antipodal pairs,
   `antipodalPair_tight_one_design`) and $t = 3$ (scaled coordinate axes with inverse-squared-norm
   weights `scaledAxes_tight_three_design` and the regular cross-polytope
   `octahedron_tight_three_design`, `main.tex` line 372);
4. Corollary `\ref{FG}` (`cor_FG_1`, `cor_FG_2`, `cor_FG_3`, `cor_FG`), the $\rho = r$
   strength-preservation and non-tightness theorem (`cor_FG_eq_radii`, `main.tex` line 422), and
   the special-parameter examples at `main.tex` lines 1056–1059
   (`cor_FG_2_remark_sqrt_three_eighths`, `cor_FG_2_remark_rho_counterexample`,
   `cor_FG_2_remark_sqrt_six`, `cor_FG_3_remark_sqrt_two`).

## Main declarations

* `Papers.«arxiv-2406.04023».n4_full_J_seven_iff_R2`,
  `Papers.«arxiv-2406.04023».n4_full_J_seven_iff_R3`,
  `Papers.«arxiv-2406.04023».n4_full_J_seven_R3_counterexample`
* `Papers.«arxiv-2406.04023».isEuclideanDesign_unitSphere_iff_isSphericalDesign`,
  `Papers.«arxiv-2406.04023».d4_minimal_spherical_five_design`,
  `Papers.«arxiv-2406.04023».d4_dual_minimal_spherical_five_design`,
  `Papers.«arxiv-2406.04023».d4_minimal_isSphericalDesign`,
  `Papers.«arxiv-2406.04023».d4_dual_minimal_isSphericalDesign`
* `Papers.«arxiv-2406.04023».antipodalPair_tight_one_design`,
  `Papers.«arxiv-2406.04023».scaledAxes_tight_three_design`,
  `Papers.«arxiv-2406.04023».octahedron_tight_three_design`
* `Papers.«arxiv-2406.04023».cor_FG_1`, `Papers.«arxiv-2406.04023».cor_FG_2`,
  `Papers.«arxiv-2406.04023».cor_FG_3`, `Papers.«arxiv-2406.04023».cor_FG`,
  `Papers.«arxiv-2406.04023».cor_FG_eq_radii`,
  `Papers.«arxiv-2406.04023».cor_FG_2_remark_sqrt_three_eighths`,
  `Papers.«arxiv-2406.04023».cor_FG_2_remark_rho_counterexample`,
  `Papers.«arxiv-2406.04023».cor_FG_2_remark_sqrt_six`,
  `Papers.«arxiv-2406.04023».cor_FG_3_remark_sqrt_two`

## Source correspondence

* `main.tex`:
  * Section 1 & 4 (lines 79, 1021): `isEuclideanDesign_unitSphere_iff_isSphericalDesign`,
    `d4_minimal_spherical_five_design`, `d4_dual_minimal_spherical_five_design`,
    `d4_minimal_isSphericalDesign`, `d4_dual_minimal_isSphericalDesign`.
  * Section 1 (line 372): `antipodalPair_tight_one_design`, `scaledAxesConfig`,
    `scaledAxes_tight_three_design`, `octahedron_tight_three_design`.
  * Section 1 & 4 (`\label{FG}`, lines 385–422, 1028–1059): `cor_FG_1`, `cor_FG_2`, `cor_FG_3`,
    `cor_FG`, `cor_FG_eq_radii`, `cor_FG_2_remark_sqrt_three_eighths`,
    `cor_FG_2_remark_sqrt_six`, `cor_FG_3_remark_sqrt_two`.
  * Section 4 ($n = 4$ table, line 999): `n4_full_J_seven_iff_R2`, `n4_full_J_seven_iff_R3`.

## Formalization notes

* `main.tex` line 733 (`\label{LEM}` (3)(b)): `lemma_LEM_ineq_index_counterexample`.
* `main.tex` line 999 ($n = 4, p = 3$): `n4_full_J_seven_R3_counterexample` and
  `n4_full_J_seven_iff_R3`.
* `main.tex` lines 1056–1057 ($\rho = \sqrt{8/3}$ vs $\sqrt{3/8}$):
  `cor_FG_2_remark_rho_counterexample` and `cor_FG_2_remark_sqrt_three_eighths`.
-/

@[expose] public section

namespace Papers.arxiv_2406_04023

/-- **Section 4 (`main.tex` line 999)**: In dimension $n = 4$ with $J = \{1, 2, 3, 4\}$ and
$p = |R| = 2$ concentric spheres, there exists a positive weight function $w$ making
$(\mathcal{X}(J), w)$ a Euclidean $7$-design if and only if $r_1 = r_3 = r_4 \ne r_2$. -/
theorem n4_full_J_seven_iff_R2 {r : ℕ → ℝ}
    (hr1 : 0 < r 1) (hr2 : 0 < r 2) (hr3 : 0 < r 3) (hr4 : 0 < r 4)
    (hR2 : (normSpectrum (hyperoctUnion 4 {1, 2, 3, 4} r)).card = 2) :
    (∃ w : ℕ → ℝ, 0 < w 1 ∧ 0 < w 2 ∧ 0 < w 3 ∧ 0 < w 4 ∧
      IsEuclideanDesign (hyperoctUnion 4 {1, 2, 3, 4} r)
        (orbitWeight 4 {1, 2, 3, 4} r w) 7) ↔
    r 1 = r 3 ∧ r 3 = r 4 ∧ r 1 ≠ r 2 := by
  have hJ : ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ), 1 ≤ j ∧ j ≤ 4 := by
    intro j hj; fin_cases hj <;> decide
  have hr : ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < r j := by
    intro j hj; fin_cases hj <;> assumption
  rw [normSpectrum_hyperoctUnion hJ hr] at hR2
  constructor
  · rintro ⟨w, hw1, hw2, hw3, hw4, hdes⟩
    have hw : ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < w j := by
      intro j hj; fin_cases hj <;> assumption
    rw [isEuclideanDesign_hyperoctUnion_seven_iff (by decide) hJ hr hw] at hdes
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)] at hdes
    rcases hdes with ⟨heq1, heq2, heq3⟩
    have hP2 : polyP 4 2 = 0 := by rw [polyP_def]; push_cast; norm_num
    have hP1 : polyP 4 1 = 1 := by rw [polyP_def]; push_cast; norm_num
    have hP3 : polyP 4 3 = -3 := by rw [polyP_def]; push_cast; norm_num
    have hP4 : polyP 4 4 = -8 := by rw [polyP_def]; push_cast; norm_num
    have hQ1 : polyQ 4 1 = 3 := by rw [polyQ_def]; push_cast; norm_num
    have hQ2 : polyQ 4 2 = -12 := by rw [polyQ_def]; push_cast; norm_num
    have hQ3 : polyQ 4 3 = 3 := by rw [polyQ_def]; push_cast; norm_num
    have hQ4 : polyQ 4 4 = 48 := by rw [polyQ_def]; push_cast; norm_num
    simp only [hP1, hP2, hP3, hP4, hQ1, hQ2, hQ3, hQ4] at heq1 heq2 heq3
    let u₁ := orbitCoeffU 4 w 1
    let u₃ := orbitCoeffU 4 w 3
    let u₄ := orbitCoeffU 4 w 4
    have hu1 : 0 < u₁ := orbitCoeffU_pos (by decide) (by decide) hw1
    have hu3 : 0 < u₃ := orbitCoeffU_pos (by decide) (by decide) hw3
    have hu4 : 0 < u₄ := orbitCoeffU_pos (by decide) (by decide) hw4
    change u₁ * r 1 ^ 4 * 1 + (orbitCoeffU 4 w 2 * r 2 ^ 4 * 0 +
      (u₃ * r 3 ^ 4 * (-3) + u₄ * r 4 ^ 4 * (-8))) = 0 at heq1
    change u₁ * r 1 ^ 6 * 1 + (orbitCoeffU 4 w 2 * r 2 ^ 6 * 0 +
      (u₃ * r 3 ^ 6 * (-3) + u₄ * r 4 ^ 6 * (-8))) = 0 at heq3
    have hdiff13 : u₁ * r 1 ^ 4 * (r 4 ^ 2 - r 1 ^ 2) +
        3 * u₃ * r 3 ^ 4 * (r 3 ^ 2 - r 4 ^ 2) = 0 := by
      linear_combination r 4 ^ 2 * heq1 - heq3
    have hr14 : r 1 = r 4 := by
      by_contra hne14
      have himg : ({1, 2, 3, 4} : Finset ℕ).image r = {r 1, r 4} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Finset.mem_image.mpr ⟨1, by decide, rfl⟩
          · exact Finset.mem_image.mpr ⟨4, by decide, rfl⟩
        · rw [hR2, Finset.card_pair hne14]
      have hr3_mem : r 3 ∈ ({r 1, r 4} : Finset ℝ) :=
        himg ▸ Finset.mem_image.mpr ⟨3, by decide, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr3_mem
      rcases hr3_mem with h31 | h34
      · rw [h31] at heq1 hdiff13
        have hpos_diff : 0 < u₁ - 3 * u₃ := by
          have hpos8 : 0 < 8 * u₄ * r 4 ^ 4 := by positivity
          have hr1_pos : 0 < r 1 ^ 4 := by positivity
          have hmul_pos : 0 < (u₁ - 3 * u₃) * r 1 ^ 4 := by linarith
          exact pos_of_mul_pos_left hmul_pos hr1_pos.le
        have hfac : (u₁ - 3 * u₃) * r 1 ^ 4 * (r 4 ^ 2 - r 1 ^ 2) = 0 := by linarith
        have hsq : r 4 ^ 2 = r 1 ^ 2 := by
          have := (mul_eq_zero.mp hfac).resolve_left (by positivity)
          linarith
        exact hne14 (by nlinarith only [hr1, hr4, hsq])
      · rw [h34] at hdiff13
        have hfac : u₁ * r 1 ^ 4 * (r 4 ^ 2 - r 1 ^ 2) = 0 := by linarith
        have hsq : r 4 ^ 2 = r 1 ^ 2 := by
          have := (mul_eq_zero.mp hfac).resolve_left (by positivity)
          linarith
        exact hne14 (by nlinarith only [hr1, hr4, hsq])
    rw [← hr14] at hdiff13
    have hfac3 : 3 * u₃ * r 3 ^ 4 * (r 3 ^ 2 - r 1 ^ 2) = 0 := by linarith
    have hr31 : r 3 = r 1 := by
      have hsq : r 3 ^ 2 = r 1 ^ 2 := by
        have := (mul_eq_zero.mp hfac3).resolve_left (by positivity)
        linarith
      nlinarith only [hr1, hr3, hsq]
    have hne12 : r 1 ≠ r 2 := by
      intro hr12
      have himg : ({1, 2, 3, 4} : Finset ℕ).image r = {r 1} := by
        ext x; simp [hr12, hr31, ← hr14]
      rw [himg, Finset.card_singleton] at hR2
      omega
    exact ⟨hr31.symm, hr31.trans hr14, hne12⟩
  · rintro ⟨hr13, hr34, _hne12⟩
    let w : ℕ → ℝ := fun k ↦
      if k = 1 then 7 else if k = 2 then (43 / 9) * (r 1 / r 2) ^ 6 else 3
    have hw1 : 0 < w 1 := by simp [w]
    have hw2 : 0 < w 2 := by simp only [w, Nat.reduceEqDiff, ↓reduceIte]; positivity
    have hw3 : 0 < w 3 := by simp [w]
    have hw4 : 0 < w 4 := by simp [w]
    refine ⟨w, hw1, hw2, hw3, hw4, ?_⟩
    have hw : ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < w j := by
      intro j hj; fin_cases hj <;> assumption
    rw [isEuclideanDesign_hyperoctUnion_seven_iff (by decide) hJ hr hw]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_pair (by decide : (3 : ℕ) ≠ 4), orbitCoeffU_def, polyP_def, polyQ_def,
      w, Nat.reduceEqDiff, ↓reduceIte, hr13, hr34]
    push_cast
    norm_num
    field_simp [hr2.ne']
    norm_num

/-- **Section 4 (`main.tex` line 999, sharp characterization)**: In dimension $n = 4$ with
$J = \{1, 2, 3, 4\}$ and $p = |R| = 3$ concentric spheres, there exists a positive weight
function $w$ making $(\mathcal{X}(J), w)$ a Euclidean $7$-design if and only if
$(r_3 < r_1 < r_4 \lor r_4 < r_1 < r_3)$ and $r_2 \in \{r_1, r_3, r_4\}$. -/
theorem n4_full_J_seven_iff_R3 {r : ℕ → ℝ}
    (hr1 : 0 < r 1) (hr2 : 0 < r 2) (hr3 : 0 < r 3) (hr4 : 0 < r 4)
    (hR3 : (normSpectrum (hyperoctUnion 4 {1, 2, 3, 4} r)).card = 3) :
    (∃ w : ℕ → ℝ, 0 < w 1 ∧ 0 < w 2 ∧ 0 < w 3 ∧ 0 < w 4 ∧
      IsEuclideanDesign (hyperoctUnion 4 {1, 2, 3, 4} r)
        (orbitWeight 4 {1, 2, 3, 4} r w) 7) ↔
    ((r 3 < r 1 ∧ r 1 < r 4) ∨ (r 4 < r 1 ∧ r 1 < r 3)) ∧
      (r 2 = r 1 ∨ r 2 = r 3 ∨ r 2 = r 4) := by
  have hJ : ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ), 1 ≤ j ∧ j ≤ 4 := by
    intro j hj; fin_cases hj <;> decide
  have hr : ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < r j := by
    intro j hj; fin_cases hj <;> assumption
  rw [normSpectrum_hyperoctUnion hJ hr] at hR3
  have hP2 : polyP 4 2 = 0 := by rw [polyP_def]; push_cast; norm_num
  have hP1 : polyP 4 1 = 1 := by rw [polyP_def]; push_cast; norm_num
  have hP3 : polyP 4 3 = -3 := by rw [polyP_def]; push_cast; norm_num
  have hP4 : polyP 4 4 = -8 := by rw [polyP_def]; push_cast; norm_num
  have hQ1 : polyQ 4 1 = 3 := by rw [polyQ_def]; push_cast; norm_num
  have hQ2 : polyQ 4 2 = -12 := by rw [polyQ_def]; push_cast; norm_num
  have hQ3 : polyQ 4 3 = 3 := by rw [polyQ_def]; push_cast; norm_num
  have hQ4 : polyQ 4 4 = 48 := by rw [polyQ_def]; push_cast; norm_num
  constructor
  · rintro ⟨w, hw1, hw2, hw3, hw4, hdes⟩
    have hw : ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < w j := by
      intro j hj; fin_cases hj <;> assumption
    rw [isEuclideanDesign_hyperoctUnion_seven_iff (by decide) hJ hr hw] at hdes
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_pair (by decide : (3 : ℕ) ≠ 4),
      hP1, hP2, hP3, hP4, hQ1, hQ2, hQ3, hQ4] at hdes
    rcases hdes with ⟨heq1, _, heq3⟩
    let u₁ := orbitCoeffU 4 w 1
    let u₃ := orbitCoeffU 4 w 3
    let u₄ := orbitCoeffU 4 w 4
    have hu1 : 0 < u₁ := orbitCoeffU_pos (by decide) (by decide) hw1
    have hu3 : 0 < u₃ := orbitCoeffU_pos (by decide) (by decide) hw3
    have hu4 : 0 < u₄ := orbitCoeffU_pos (by decide) (by decide) hw4
    change u₁ * r 1 ^ 4 * 1 + (orbitCoeffU 4 w 2 * r 2 ^ 4 * 0 +
      (u₃ * r 3 ^ 4 * (-3) + u₄ * r 4 ^ 4 * (-8))) = 0 at heq1
    change u₁ * r 1 ^ 6 * 1 + (orbitCoeffU 4 w 2 * r 2 ^ 6 * 0 +
      (u₃ * r 3 ^ 6 * (-3) + u₄ * r 4 ^ 6 * (-8))) = 0 at heq3
    have hdiff13 : u₁ * r 1 ^ 4 * (r 4 ^ 2 - r 1 ^ 2) +
        3 * u₃ * r 3 ^ 4 * (r 3 ^ 2 - r 4 ^ 2) = 0 := by
      linear_combination r 4 ^ 2 * heq1 - heq3
    have hdiff13' : u₁ * r 1 ^ 4 * (r 3 ^ 2 - r 1 ^ 2) +
        8 * u₄ * r 4 ^ 4 * (r 4 ^ 2 - r 3 ^ 2) = 0 := by
      linear_combination r 3 ^ 2 * heq1 - heq3
    have hne34 : r 3 ≠ r 4 := by
      intro hr34
      rw [hr34] at hdiff13
      have hfac : u₁ * r 1 ^ 4 * (r 4 ^ 2 - r 1 ^ 2) = 0 := by linarith
      have hr14 : r 1 = r 4 := by
        have hsq := (mul_eq_zero.mp hfac).resolve_left (by positivity)
        nlinarith only [hr1, hr4, hsq]
      have himg : ({1, 2, 3, 4} : Finset ℕ).image r ⊆ {r 2, r 4} := by
        intro x hx; simp [hr34, hr14] at hx ⊢; tauto
      have hle := Finset.card_le_card himg
      have hle2 : ({r 2, r 4} : Finset ℝ).card ≤ 2 := Finset.card_le_two
      omega
    have hne14 : r 1 ≠ r 4 := by
      intro hr14
      rw [hr14] at hdiff13
      have hfac : 3 * u₃ * r 3 ^ 4 * (r 3 ^ 2 - r 4 ^ 2) = 0 := by linarith
      have hsq := (mul_eq_zero.mp hfac).resolve_left (by positivity)
      exact hne34 (by nlinarith only [hr3, hr4, hsq])
    have hne13 : r 1 ≠ r 3 := by
      intro hr13
      rw [hr13] at hdiff13'
      have hfac : 8 * u₄ * r 4 ^ 4 * (r 4 ^ 2 - r 3 ^ 2) = 0 := by linarith
      have hsq := (mul_eq_zero.mp hfac).resolve_left (by positivity)
      exact hne34 (by nlinarith only [hr3, hr4, hsq])
    have himg : ({1, 2, 3, 4} : Finset ℕ).image r = {r 1, r 3, r 4} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_image.mpr ⟨1, by decide, rfl⟩
        · exact Finset.mem_image.mpr ⟨3, by decide, rfl⟩
        · exact Finset.mem_image.mpr ⟨4, by decide, rfl⟩
      · rw [hR3, Finset.card_insert_of_notMem (by simp [hne13, hne14]),
          Finset.card_insert_of_notMem (by simp [hne34]), Finset.card_singleton]
    have hu1r1 : 0 < u₁ * r 1 ^ 4 := by positivity
    have hbetween : (r 3 < r 1 ∧ r 1 < r 4) ∨ (r 4 < r 1 ∧ r 1 < r 3) := by
      rcases lt_or_gt_of_ne hne34 with h34 | h43
      · left
        have hpos34 : 0 < r 4 ^ 2 - r 3 ^ 2 := by nlinarith only [hr3, hr4, h34]
        have hpos41 : 0 < r 4 ^ 2 - r 1 ^ 2 := by
          have : 0 < 3 * u₃ * r 3 ^ 4 * (r 4 ^ 2 - r 3 ^ 2) := by positivity
          nlinarith only [hu1r1, hdiff13, this]
        have hpos13 : 0 < r 1 ^ 2 - r 3 ^ 2 := by
          have : 0 < 8 * u₄ * r 4 ^ 4 * (r 4 ^ 2 - r 3 ^ 2) := by positivity
          nlinarith only [hu1r1, hdiff13', this]
        exact ⟨by nlinarith only [hr1, hr3, hpos13], by nlinarith only [hr1, hr4, hpos41]⟩
      · right
        have hpos43 : 0 < r 3 ^ 2 - r 4 ^ 2 := by nlinarith only [hr3, hr4, h43]
        have hpos14 : 0 < r 1 ^ 2 - r 4 ^ 2 := by
          have : 0 < 3 * u₃ * r 3 ^ 4 * (r 3 ^ 2 - r 4 ^ 2) := by positivity
          nlinarith only [hu1r1, hdiff13, this]
        have hpos31 : 0 < r 3 ^ 2 - r 1 ^ 2 := by
          have : 0 < 8 * u₄ * r 4 ^ 4 * (r 3 ^ 2 - r 4 ^ 2) := by positivity
          nlinarith only [hu1r1, hdiff13', this]
        exact ⟨by nlinarith only [hr1, hr4, hpos14], by nlinarith only [hr1, hr3, hpos31]⟩
    have hr2_mem : r 2 ∈ ({r 1, r 3, r 4} : Finset ℝ) :=
      himg ▸ Finset.mem_image.mpr ⟨2, by decide, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr2_mem
    exact ⟨hbetween, hr2_mem⟩
  · rintro ⟨hbetween, _⟩
    have hdiff_ne : r 4 ^ 2 - r 3 ^ 2 ≠ 0 := by
      rcases hbetween with ⟨h31, h14⟩ | ⟨h41, h13⟩
      · nlinarith only [hr1, hr3, hr4, h31, h14]
      · nlinarith only [hr1, hr3, hr4, h41, h13]
    have hnum3_pos : 0 < (r 4 ^ 2 - r 1 ^ 2) / (r 4 ^ 2 - r 3 ^ 2) := by
      rcases hbetween with ⟨h31, h14⟩ | ⟨h41, h13⟩
      · exact div_pos (by nlinarith only [hr1, hr4, h14])
          (by nlinarith only [hr1, hr3, hr4, h31, h14])
      · exact div_pos_of_neg_of_neg (by nlinarith only [hr1, hr4, h41])
          (by nlinarith only [hr1, hr3, hr4, h41, h13])
    have hnum4_pos : 0 < (r 1 ^ 2 - r 3 ^ 2) / (r 4 ^ 2 - r 3 ^ 2) := by
      rcases hbetween with ⟨h31, h14⟩ | ⟨h41, h13⟩
      · exact div_pos (by nlinarith only [hr1, hr3, h31])
          (by nlinarith only [hr1, hr3, hr4, h31, h14])
      · exact div_pos_of_neg_of_neg (by nlinarith only [hr1, hr3, h13])
          (by nlinarith only [hr1, hr3, hr4, h41, h13])
    let u₀₁ := orbitCoeffU 4 (fun _ ↦ 1) 1
    let u₀₂ := orbitCoeffU 4 (fun _ ↦ 1) 2
    let u₀₃ := orbitCoeffU 4 (fun _ ↦ 1) 3
    let u₀₄ := orbitCoeffU 4 (fun _ ↦ 1) 4
    have hu₀₁ : 0 < u₀₁ := orbitCoeffU_pos (by decide) (by decide) zero_lt_one
    have hu₀₂ : 0 < u₀₂ := orbitCoeffU_pos (by decide) (by decide) zero_lt_one
    have hu₀₃ : 0 < u₀₃ := orbitCoeffU_pos (by decide) (by decide) zero_lt_one
    have hu₀₄ : 0 < u₀₄ := orbitCoeffU_pos (by decide) (by decide) zero_lt_one
    let u₃ : ℝ := (r 1 ^ 4 / (3 * r 3 ^ 4)) * ((r 4 ^ 2 - r 1 ^ 2) / (r 4 ^ 2 - r 3 ^ 2)) * u₀₁
    let u₄ : ℝ := (r 1 ^ 4 / (8 * r 4 ^ 4)) * ((r 1 ^ 2 - r 3 ^ 2) / (r 4 ^ 2 - r 3 ^ 2)) * u₀₁
    let u₂ : ℝ :=
      (u₃ * r 3 ^ 4 * r 1 ^ 2 + ((8 * r 1 ^ 2 + 10 * r 4 ^ 2) / 3) * u₄ * r 4 ^ 4) / r 2 ^ 6
    have hu3 : 0 < u₃ := by dsimp only [u₃]; positivity
    have hu4 : 0 < u₄ := by dsimp only [u₄]; positivity
    have hu2 : 0 < u₂ := by dsimp only [u₂]; positivity
    let w : ℕ → ℝ := fun k ↦
      if k = 1 then 1
      else if k = 2 then u₂ / u₀₂
      else if k = 3 then u₃ / u₀₃
      else u₄ / u₀₄
    have hw1 : 0 < w 1 := by simp [w]
    have hw2 : 0 < w 2 := by simp only [w, Nat.reduceEqDiff, ↓reduceIte]; positivity
    have hw3 : 0 < w 3 := by simp only [w, Nat.reduceEqDiff, ↓reduceIte]; positivity
    have hw4 : 0 < w 4 := by simp only [w, Nat.reduceEqDiff, ↓reduceIte]; positivity
    refine ⟨w, hw1, hw2, hw3, hw4, ?_⟩
    have hw : ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < w j := by
      intro j hj; fin_cases hj <;> assumption
    rw [isEuclideanDesign_hyperoctUnion_seven_iff (by decide) hJ hr hw]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_pair (by decide : (3 : ℕ) ≠ 4),
      hP1, hP2, hP3, hP4, hQ1, hQ2, hQ3, hQ4]
    have hu1_eq : orbitCoeffU 4 w 1 = u₀₁ := by simp [u₀₁, orbitCoeffU_def, w]
    have hu2_eq : orbitCoeffU 4 w 2 = u₂ := by
      simp only [u₀₂, orbitCoeffU_def, w, Nat.reduceEqDiff, ↓reduceIte]
      push_cast; norm_num
    have hu3_eq : orbitCoeffU 4 w 3 = u₃ := by
      simp only [u₀₃, orbitCoeffU_def, w, Nat.reduceEqDiff, ↓reduceIte]
      push_cast; norm_num; ring
    have hu4_eq : orbitCoeffU 4 w 4 = u₄ := by
      simp only [u₀₄, orbitCoeffU_def, w, Nat.reduceEqDiff, ↓reduceIte]
      push_cast; norm_num
    rw [hu1_eq, hu2_eq, hu3_eq, hu4_eq]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [u₃, u₄]
      field_simp [hr3.ne', hr4.ne', hdiff_ne]
      ring
    · dsimp only [u₂, u₃, u₄]
      field_simp [hr2.ne', hr3.ne', hr4.ne', hdiff_ne]
      ring
    · dsimp only [u₃, u₄]
      field_simp [hr3.ne', hr4.ne', hdiff_ne]
      ring

/-- Counterexample ($n = 4, J = \{1, 2, 3, 4\}, p = 3$ with $r_1 = \sqrt{2}, r_2 = r_3 = 1,
r_4 = 2$) showing that the remark at `main.tex` line 999 omits solutions with $r_2 = r_3$
(or $r_2 = r_4$). -/
theorem n4_full_J_seven_R3_counterexample :
    let r : ℕ → ℝ := fun k ↦ if k = 1 then Real.sqrt 2 else if k = 4 then 2 else 1
    let w : ℕ → ℝ := fun k ↦
      if k = 1 then 48 else if k = 2 then 2816 / 9 else if k = 3 then 96 else 4
    (normSpectrum (hyperoctUnion 4 {1, 2, 3, 4} r)).card = 3 ∧
    r 2 ≠ r 1 ∧
    IsEuclideanDesign (hyperoctUnion 4 {1, 2, 3, 4} r)
      (orbitWeight 4 {1, 2, 3, 4} r w) 7 := by
  intro r w
  have hr1 : 0 < r 1 := by simp [r]
  have hr2 : 0 < r 2 := by simp [r]
  have hr3 : 0 < r 3 := by simp [r]
  have hr4 : 0 < r 4 := by simp [r]
  have hw1 : 0 < w 1 := by simp [w]
  have hw2 : 0 < w 2 := by simp [w]
  have hw3 : 0 < w 3 := by simp [w]
  have hw4 : 0 < w 4 := by simp [w]
  have hJ : ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ), 1 ≤ j ∧ j ≤ 4 := by
    intro j hj; fin_cases hj <;> decide
  have hr : ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < r j := by
    intro j hj; fin_cases hj <;> assumption
  have hw : ∀ j ∈ ({1, 2, 3, 4} : Finset ℕ), 0 < w j := by
    intro j hj; fin_cases hj <;> assumption
  have hne12 : Real.sqrt 2 ≠ 1 := by
    intro h; have := congrArg (· ^ 2) h; rw [Real.sq_sqrt (by norm_num)] at this; norm_num at this
  have hne14 : Real.sqrt 2 ≠ 2 := by
    intro h; have := congrArg (· ^ 2) h; rw [Real.sq_sqrt (by norm_num)] at this; norm_num at this
  have hspec : (normSpectrum (hyperoctUnion 4 {1, 2, 3, 4} r)).card = 3 := by
    rw [normSpectrum_hyperoctUnion hJ hr]
    have himg : ({1, 2, 3, 4} : Finset ℕ).image r = {Real.sqrt 2, 1, 2} := by
      ext x; simp [r]
    rw [himg, Finset.card_insert_of_notMem (by simp [hne12, hne14]),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  refine ⟨hspec, by simp [r, hne12.symm], ?_⟩
  rw [isEuclideanDesign_hyperoctUnion_seven_iff (by decide) hJ hr hw]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4), orbitCoeffU_def, polyP_def, polyQ_def,
    r, w, Nat.reduceEqDiff, ↓reduceIte]
  push_cast
  norm_num
  have hsq4 : Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
  have hsq6 : Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 := by ring
  rw [hsq4, hsq6, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **Section 4 (`main.tex` line 1021)**: The $24$ minimal nonzero norm vectors $\mathcal{I}_2^4$
of the $D_4$ root lattice form a spherical ($p = 1$, constant weight) Euclidean $5$-design in
$\mathbb{R}^4$. -/
theorem d4_minimal_spherical_five_design :
    (hyperoctUnion 4 {2} (fun _ ↦ 1)).card = 24 ∧
    (normSpectrum (hyperoctUnion 4 {2} (fun _ ↦ 1))).card = 1 ∧
    IsEuclideanDesign (hyperoctUnion 4 {2} (fun _ ↦ 1))
      (orbitWeight 4 {2} (fun _ ↦ 1) (fun _ ↦ 1)) 5 := by
  have hJ : ∀ j ∈ ({2} : Finset ℕ), 1 ≤ j ∧ j ≤ 4 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [card_hyperoctUnion (fun j hj ↦ (hJ j hj).1) (fun _ _ ↦ zero_lt_one)]; decide
  · rw [normSpectrum_hyperoctUnion hJ (fun _ _ ↦ zero_lt_one)]; simp
  · exact (prop_L_card_one (by decide) (by decide) (by decide) zero_lt_one zero_lt_one).mpr
      ⟨rfl, rfl⟩

/-- **Section 4 (`main.tex` line 1021)**: The $24$ minimal nonzero norm vectors
$\mathcal{I}_1^4 \cup \frac{1}{2} \mathcal{I}_4^4$ ($r_1 = r_4 = 1$, since
$\frac{1}{\sqrt{4}} = \frac{1}{2}$) of the dual lattice $D_4^*$ form a spherical ($p = 1$,
constant weight) Euclidean $5$-design in $\mathbb{R}^4$. -/
theorem d4_dual_minimal_spherical_five_design :
    (hyperoctUnion 4 {1, 4} (fun _ ↦ 1)).card = 24 ∧
    (normSpectrum (hyperoctUnion 4 {1, 4} (fun _ ↦ 1))).card = 1 ∧
    IsEuclideanDesign (hyperoctUnion 4 {1, 4} (fun _ ↦ 1))
      (orbitWeight 4 {1, 4} (fun _ ↦ 1) (fun _ ↦ 1)) 5 := by
  have hJ : ∀ j ∈ ({1, 4} : Finset ℕ), 1 ≤ j ∧ j ≤ 4 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [card_hyperoctUnion (fun j hj ↦ (hJ j hj).1) (fun _ _ ↦ zero_lt_one)]; decide
  · rw [normSpectrum_hyperoctUnion hJ (fun _ _ ↦ zero_lt_one)]
    have : ({1, 4} : Finset ℕ).image (fun _ ↦ (1 : ℝ)) = {1} := by ext x; simp
    rw [this, Finset.card_singleton]
  · refine (prop_L_pair_one_n (by decide) zero_lt_one zero_lt_one zero_lt_one zero_lt_one).mpr ?_
    norm_num

/-! ### 4. Corollary `\ref{FG}` (Antipodal Tight Euclidean Designs) -/

/-- **Corollary `\ref{FG}` (1)**: For $n = 3$, $p = 2$, $t = 5$, and $r, \rho, w > 0$ with
$\rho \ne r$, the union $\mathcal{X}(\{1, 3\})$ with radii $(r_1, r_3) = (r, \rho)$ and weights
$(w_1, w_3) = (w, \frac{9}{8}\frac{r^4}{\rho^4} w)$ is an antipodal tight Euclidean $5$-design
of size $14$ in $\mathbb{R}^3$. -/
theorem cor_FG_1 {r ρ w : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hne : ρ ≠ r) (hw : 0 < w) :
    let rFn : ℕ → ℝ := fun k ↦ if k = 1 then r else ρ
    let wFn : ℕ → ℝ := fun k ↦ if k = 1 then w else (9 / 8) * (r ^ 4 / ρ ^ 4) * w
    let X := hyperoctUnion 3 {1, 3} rFn
    let wt := orbitWeight 3 {1, 3} rFn wFn
    X.card = 14 ∧
    (normSpectrum X).card = 2 ∧
    IsAntipodal X wt ∧
    IsTightEuclideanDesign X wt 5 := by
  intro rFn wFn X wt
  have hJ : ∀ j ∈ ({1, 3} : Finset ℕ), 1 ≤ j ∧ j ≤ 3 := by decide
  have hr1 : 0 < rFn 1 := by simp [rFn, hr]
  have hr3 : 0 < rFn 3 := by simp [rFn, hρ]
  have hw1 : 0 < wFn 1 := by simp [wFn, hw]
  have hw3 : 0 < wFn 3 := by simp only [wFn, Nat.reduceEqDiff, ↓reduceIte]; positivity
  have hrFn : ∀ j ∈ ({1, 3} : Finset ℕ), 0 < rFn j := by
    intro j hj; fin_cases hj <;> assumption
  have hcard : X.card = 14 := by
    dsimp only [X]; rw [card_hyperoctUnion (fun j hj ↦ (hJ j hj).1) hrFn]; decide
  have hspec : (normSpectrum X).card = 2 := by
    dsimp only [X]; rw [normSpectrum_hyperoctUnion hJ hrFn]
    have himg : ({1, 3} : Finset ℕ).image rFn = {r, ρ} := by ext x; simp [rFn]
    rw [himg, Finset.card_pair hne.symm]
  have hant : IsAntipodal X wt :=
    (isFullySymmetricDesign_hyperoctUnion (fun j hj ↦ (hJ j hj).1) hrFn).isAntipodal
  have hdes : IsEuclideanDesign X wt 5 := by
    refine (prop_L_pair_one_n (by decide) hr1 hr3 hw1 hw3).mpr ?_
    simp only [rFn, wFn, Nat.reduceEqDiff, ↓reduceIte]
    field_simp [hρ.ne', hw.ne']
    ring
  refine ⟨hcard, hspec, hant, hdes, ?_⟩
  rw [hcard, hspec, delsarteBoundN_3_2_5]

/-- **Corollary `\ref{FG}` (2)**: For $n = 3$, $p = 3$, $t = 7$, and $r, \rho, w > 0$ with
$\rho \ne r$, the union $\mathcal{X}(\{1, 2, 3\})$ with
$r_1 = r$, $r_2 = \sqrt{\frac{3r^2 + 2\rho^2}{5}} \cdot \frac{r}{\rho}$,
$r_3 = \sqrt{\frac{3r^2 + 2\rho^2}{5}}$ and weights
$w_1 = w$, $w_2 = \frac{100 \rho^6}{(3r^2 + 2\rho^2)^3} w$,
$w_3 = \frac{675 r^6}{8(3r^2 + 2\rho^2)^3} w$
is an antipodal tight Euclidean $7$-design of size $26$ in $\mathbb{R}^3$. -/
theorem cor_FG_2 {r ρ w : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hne : ρ ≠ r) (hw : 0 < w) :
    let s := Real.sqrt ((3 * r ^ 2 + 2 * ρ ^ 2) / 5)
    let rFn : ℕ → ℝ := fun k ↦ if k = 1 then r else if k = 2 then s * (r / ρ) else s
    let wFn : ℕ → ℝ := fun k ↦
      if k = 1 then w
      else if k = 2 then (100 * ρ ^ 6 / (3 * r ^ 2 + 2 * ρ ^ 2) ^ 3) * w
      else (675 * r ^ 6 / (8 * (3 * r ^ 2 + 2 * ρ ^ 2) ^ 3)) * w
    let X := hyperoctUnion 3 {1, 2, 3} rFn
    let wt := orbitWeight 3 {1, 2, 3} rFn wFn
    X.card = 26 ∧
    (normSpectrum X).card = 3 ∧
    IsAntipodal X wt ∧
    IsTightEuclideanDesign X wt 7 := by
  intro s rFn wFn X wt
  have hsum_pos : 0 < 3 * r ^ 2 + 2 * ρ ^ 2 := by positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hsum_pos (by norm_num))
  have hs_sq : s ^ 2 = (3 * r ^ 2 + 2 * ρ ^ 2) / 5 := Real.sq_sqrt (by positivity)
  have hJ : ∀ j ∈ ({1, 2, 3} : Finset ℕ), 1 ≤ j ∧ j ≤ 3 := by decide
  have hr1 : 0 < rFn 1 := by simp [rFn, hr]
  have hr2 : 0 < rFn 2 := by simp only [rFn, Nat.reduceEqDiff, ↓reduceIte]; positivity
  have hr3 : 0 < rFn 3 := by simp only [rFn, Nat.reduceEqDiff, ↓reduceIte]; exact hs_pos
  have hw1 : 0 < wFn 1 := by simp [wFn, hw]
  have hw2 : 0 < wFn 2 := by simp only [wFn, Nat.reduceEqDiff, ↓reduceIte]; positivity
  have hw3 : 0 < wFn 3 := by simp only [wFn, Nat.reduceEqDiff, ↓reduceIte]; positivity
  have hrFn : ∀ j ∈ ({1, 2, 3} : Finset ℕ), 0 < rFn j := by
    intro j hj; fin_cases hj <;> assumption
  have hwFn : ∀ j ∈ ({1, 2, 3} : Finset ℕ), 0 < wFn j := by
    intro j hj; fin_cases hj <;> assumption
  have hne12 : rFn 1 ≠ rFn 2 := by
    intro heq
    simp only [rFn, Nat.reduceEqDiff, ↓reduceIte] at heq
    have hsq := congrArg (· ^ 2) heq
    have h1 : (s * (r / ρ)) ^ 2 = s ^ 2 * (r ^ 2 / ρ ^ 2) := by ring
    rw [h1, hs_sq] at hsq
    field_simp [hρ.ne'] at hsq
    have : r ^ 2 = ρ ^ 2 := by linarith
    exact hne (by nlinarith only [hr, hρ, this])
  have hne13 : rFn 1 ≠ rFn 3 := by
    intro heq
    simp only [rFn, Nat.reduceEqDiff, ↓reduceIte] at heq
    have hsq := congrArg (· ^ 2) heq
    rw [hs_sq] at hsq
    have : r ^ 2 = ρ ^ 2 := by linarith
    exact hne (by nlinarith only [hr, hρ, this])
  have hne23 : rFn 2 ≠ rFn 3 := by
    intro heq
    simp only [rFn, Nat.reduceEqDiff, ↓reduceIte] at heq
    have hdiv : r / ρ = 1 := mul_left_cancel₀ hs_pos.ne' (heq.trans (mul_one s).symm)
    exact hne ((div_eq_one_iff_eq hρ.ne').mp hdiv).symm
  have hcard : X.card = 26 := by
    dsimp only [X]; rw [card_hyperoctUnion (fun j hj ↦ (hJ j hj).1) hrFn]; decide
  have hspec : (normSpectrum X).card = 3 := by
    dsimp only [X]; rw [normSpectrum_hyperoctUnion hJ hrFn]
    have himg : ({1, 2, 3} : Finset ℕ).image rFn = {rFn 1, rFn 2, rFn 3} := by
      ext x; simp [Finset.mem_insert, Finset.mem_singleton]
    rw [himg, Finset.card_insert_of_notMem (by simp [hne12, hne13]),
      Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
  have hant : IsAntipodal X wt :=
    (isFullySymmetricDesign_hyperoctUnion (fun j hj ↦ (hJ j hj).1) hrFn).isAntipodal
  have hdes : IsEuclideanDesign X wt 7 := by
    rw [isEuclideanDesign_hyperoctUnion_seven_iff (by decide) hJ hrFn hwFn]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), orbitCoeffU_def, polyP_def, polyQ_def]
    push_cast
    norm_num
    simp only [rFn, wFn, Nat.reduceEqDiff, ↓reduceIte]
    have hpow4_2 : (s * (r / ρ)) ^ 4 = (s ^ 2) ^ 2 * (r ^ 4 / ρ ^ 4) := by ring
    have hpow6_2 : (s * (r / ρ)) ^ 6 = (s ^ 2) ^ 3 * (r ^ 6 / ρ ^ 6) := by ring
    have hpow4_3 : s ^ 4 = (s ^ 2) ^ 2 := by ring
    have hpow6_3 : s ^ 6 = (s ^ 2) ^ 3 := by ring
    rw [hpow4_2, hpow6_2, hpow4_3, hpow6_3, hs_sq]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hρ.ne', hsum_pos.ne']; ring
    · field_simp [hρ.ne', hsum_pos.ne']; ring
    · field_simp [hρ.ne', hsum_pos.ne']; ring
  refine ⟨hcard, hspec, hant, hdes, ?_⟩
  rw [hcard, hspec, delsarteBoundN_3_3_7]

/-- **Corollary `\ref{FG}` (3)**: For $n = 4$, $p = 2$, $t = 7$, and $r, \rho, w > 0$ with
$\rho \ne r$, the union $\mathcal{X}(\{1, 2, 4\})$ with radii $(r_1, r_2, r_4) = (r, \rho, r)$ and
weights $(w_1, w_2, w_4) = (w, \frac{r^6}{\rho^6} w, w)$ is an antipodal tight Euclidean
$7$-design of size $48$ in $\mathbb{R}^4$. -/
theorem cor_FG_3 {r ρ w : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hne : ρ ≠ r) (hw : 0 < w) :
    let rFn : ℕ → ℝ := fun k ↦ if k = 2 then ρ else r
    let wFn : ℕ → ℝ := fun k ↦ if k = 2 then (r ^ 6 / ρ ^ 6) * w else w
    let X := hyperoctUnion 4 {1, 2, 4} rFn
    let wt := orbitWeight 4 {1, 2, 4} rFn wFn
    X.card = 48 ∧
    (normSpectrum X).card = 2 ∧
    IsAntipodal X wt ∧
    IsTightEuclideanDesign X wt 7 := by
  intro rFn wFn X wt
  have hJ : ∀ j ∈ ({1, 2, 4} : Finset ℕ), 1 ≤ j ∧ j ≤ 4 := by decide
  have hr1 : 0 < rFn 1 := by simp [rFn, hr]
  have hr2 : 0 < rFn 2 := by simp [rFn, hρ]
  have hr4 : 0 < rFn 4 := by simp [rFn, hr]
  have hw1 : 0 < wFn 1 := by simp [wFn, hw]
  have hw2 : 0 < wFn 2 := by simp only [wFn, ↓reduceIte]; positivity
  have hw4 : 0 < wFn 4 := by simp [wFn, hw]
  have hrFn : ∀ j ∈ ({1, 2, 4} : Finset ℕ), 0 < rFn j := by
    intro j hj; fin_cases hj <;> assumption
  have hwFn : ∀ j ∈ ({1, 2, 4} : Finset ℕ), 0 < wFn j := by
    intro j hj; fin_cases hj <;> assumption
  have hcard : X.card = 48 := by
    dsimp only [X]; rw [card_hyperoctUnion (fun j hj ↦ (hJ j hj).1) hrFn]; decide
  have hspec : (normSpectrum X).card = 2 := by
    dsimp only [X]; rw [normSpectrum_hyperoctUnion hJ hrFn]
    have himg : ({1, 2, 4} : Finset ℕ).image rFn = {r, ρ} := by ext x; simp [rFn]; tauto
    rw [himg, Finset.card_pair hne.symm]
  have hant : IsAntipodal X wt :=
    (isFullySymmetricDesign_hyperoctUnion (fun j hj ↦ (hJ j hj).1) hrFn).isAntipodal
  have hdes : IsEuclideanDesign X wt 7 := by
    rw [isEuclideanDesign_hyperoctUnion_seven_iff (by decide) hJ hrFn hwFn]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 4), orbitCoeffU_def, polyP_def, polyQ_def]
    push_cast
    norm_num
    simp only [rFn, wFn, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · ring
    · field_simp [hρ.ne']; ring
    · ring
  refine ⟨hcard, hspec, hant, hdes, ?_⟩
  rw [hcard, hspec, delsarteBoundN_4_2_7]

/-- **Corollary `\ref{FG}` (Section 1 & Section 4)**: Summary of the three new families of
antipodal tight Euclidean designs supported on unions of generalized regular hyperoctahedra:
$(n, p, t) = (3, 2, 5)$ (size $14$), $(3, 3, 7)$ (size $26$), and $(4, 2, 7)$ (size $48$). -/
theorem cor_FG {r ρ w : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hne : ρ ≠ r) (hw : 0 < w) :
    (let rFn : ℕ → ℝ := fun k ↦ if k = 1 then r else ρ
     let wFn : ℕ → ℝ := fun k ↦ if k = 1 then w else (9 / 8) * (r ^ 4 / ρ ^ 4) * w
     let X := hyperoctUnion 3 {1, 3} rFn
     let wt := orbitWeight 3 {1, 3} rFn wFn
     X.card = 14 ∧ (normSpectrum X).card = 2 ∧ IsAntipodal X wt ∧ IsTightEuclideanDesign X wt 5) ∧
    (let s := Real.sqrt ((3 * r ^ 2 + 2 * ρ ^ 2) / 5)
     let rFn : ℕ → ℝ := fun k ↦ if k = 1 then r else if k = 2 then s * (r / ρ) else s
     let wFn : ℕ → ℝ := fun k ↦
       if k = 1 then w
       else if k = 2 then (100 * ρ ^ 6 / (3 * r ^ 2 + 2 * ρ ^ 2) ^ 3) * w
       else (675 * r ^ 6 / (8 * (3 * r ^ 2 + 2 * ρ ^ 2) ^ 3)) * w
     let X := hyperoctUnion 3 {1, 2, 3} rFn
     let wt := orbitWeight 3 {1, 2, 3} rFn wFn
     X.card = 26 ∧ (normSpectrum X).card = 3 ∧ IsAntipodal X wt ∧ IsTightEuclideanDesign X wt 7) ∧
    (let rFn : ℕ → ℝ := fun k ↦ if k = 2 then ρ else r
     let wFn : ℕ → ℝ := fun k ↦ if k = 2 then (r ^ 6 / ρ ^ 6) * w else w
     let X := hyperoctUnion 4 {1, 2, 4} rFn
     let wt := orbitWeight 4 {1, 2, 4} rFn wFn
     X.card = 48 ∧ (normSpectrum X).card = 2 ∧ IsAntipodal X wt ∧ IsTightEuclideanDesign X wt 7) :=
  ⟨cor_FG_1 hr hρ hne hw, cor_FG_2 hr hρ hne hw, cor_FG_3 hr hρ hne hw⟩

/-- Concrete counterexample ($n = 21, k_1 = 1, k_2 = 4, k_3 = 20, k_4 = 21$) showing that the
literal subscript typo "$p_2 > 0$ and $p_3 < 0$" (instead of "$p_{k_2} > 0$ and $p_{k_3} < 0$")
in Lemma `\ref{LEM}` (3)(b) at `main.tex` line 733 of `arXiv:2406.04023v1` fails when $k_3 \ne 3$:
here $G(4, 20) = -25 \le 0$ and $p_3 = 21 / 10 > 0$. -/
theorem lemma_LEM_ineq_index_counterexample :
    polyG 21 4 20 ≤ 0 ∧ ¬ (polyP 21 3 < 0) ∧ 0 < polyP 21 4 ∧ polyP 21 20 < 0 := by
  simp only [polyG_def, polyP_def]
  push_cast
  norm_num

/-! ### 5. Bridge to `Quadrature.IsSphericalDesign` (`main.tex` lines 79 & 1021) -/

/-- **Section 1 & Section 4 (`main.tex` lines 79 and 1021)**: a nonempty finite configuration
$\mathcal{X} = \{u_1, \dots, u_N\} \subset S^d \subset \mathbb{R}^{d + 1}$ on the unit sphere with
constant positive weight $w(x) = c > 0$ on $\mathcal{X}$ is a Euclidean $t$-design if and only if
$u : \mathrm{Fin}\, N \to S^d$ is a spherical $t$-design (`Quadrature.IsSphericalDesign`). -/
theorem isEuclideanDesign_unitSphere_iff_isSphericalDesign {d t N : ℕ}
    {u : Fin N → Quadrature.UnitSphere d} (hu : Function.Injective u)
    {X : Finset (EuclideanSpace ℝ (Fin (d + 1)))}
    (hX : X = Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin (d + 1)))))
    {w : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {c : ℝ} (hc : 0 < c)
    (hw : ∀ x ∈ X, w x = c) :
    (X.Nonempty ∧ IsEuclideanDesign X w t) ↔ Quadrature.IsSphericalDesign d t u := by
  have hinj : Function.Injective (fun i : Fin N ↦ (u i : EuclideanSpace ℝ (Fin (d + 1)))) :=
    Subtype.val_injective.comp hu
  have hcard : X.card = N := by
    rw [hX, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hne_iff : X.Nonempty ↔ 1 ≤ N := by
    rw [← Finset.card_pos, hcard]
    omega
  have hnorm : ∀ x ∈ X, ‖x‖ = 1 := by
    intro x hx
    rw [hX, Finset.mem_image] at hx
    rcases hx with ⟨i, _, rfl⟩
    exact mem_sphere_zero_iff_norm.mp (u i).2
  rw [Quadrature.isSphericalDesign_iff]
  by_cases hN : 1 ≤ N
  · have hXne : X.Nonempty := hne_iff.mpr hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hspec : normSpectrum X = {1} := by
      ext r
      simp only [normSpectrum_def, Finset.mem_image, Finset.mem_singleton]
      exact ⟨fun ⟨x, hx, hr⟩ ↦ hr ▸ hnorm x hx,
        fun hr ↦ let ⟨x, hx⟩ := hXne; ⟨x, hx, hr ▸ hnorm x hx⟩⟩
    have hlayer1 : layer X 1 = X := by
      ext x
      simp only [layer_def, Finset.mem_filter, and_iff_left_iff_imp]
      exact hnorm x
    have hwd1 : weightDist X w 1 = (N : ℝ) * c := by
      rw [weightDist_def, hlayer1, Finset.sum_congr rfl (fun x hx ↦ hw x hx), Finset.sum_const,
        hcard, nsmul_eq_mul]
    have hsphAvg : ∀ P : MvPolynomial (Fin (d + 1)) ℝ,
        sphereAverage 1 P = ∫ y, MvPolynomial.sphereEval P y ∂(Quadrature.sphereProbMeasure d) := by
      intro P
      rw [sphereAverage_one, Quadrature.sphereProbMeasure_def]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [MvPolynomial.sphereEval_apply, evalVec_def]
    have hsumX : ∀ P : MvPolynomial (Fin (d + 1)) ℝ,
        ∑ x ∈ X, w x * evalVec P x = c * ∑ i : Fin N, MvPolynomial.sphereEval P (u i) := by
      intro P
      rw [hX, Finset.sum_image (fun i _ j _ h ↦ hinj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hw _ (hX ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)),
        MvPolynomial.sphereEval_apply, evalVec_def]
    simp only [hXne, hN, true_and, isEuclideanDesign_def, hspec, Finset.sum_singleton, hwd1]
    refine ⟨fun ⟨_, _, hP⟩ P hdeg ↦ ?_, fun hP ↦ ⟨?_, ?_, fun P hdeg ↦ ?_⟩⟩
    · have heq := hP P hdeg
      rw [hsphAvg P, hsumX P] at heq
      field_simp [hc.ne', hN_pos.ne'] at heq ⊢
      linarith
    · intro x hx h0
      have := hnorm x hx
      rw [h0, norm_zero] at this
      norm_num at this
    · intro x hx
      rw [hw x hx]
      exact hc
    · rw [hsphAvg P, hsumX P, hP P hdeg]
      field_simp [hc.ne', hN_pos.ne']
  · simp [hN, hne_iff.not.mpr hN]

private lemma exists_isSphericalDesign_of_unitSphere {d t N : ℕ}
    {X : Finset (EuclideanSpace ℝ (Fin (d + 1)))} (hcard : X.card = N) (hN : 1 ≤ N)
    (hnorm : ∀ x ∈ X, ‖x‖ = 1) {w : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {c : ℝ}
    (hc : 0 < c) (hw : ∀ x ∈ X, w x = c) (hdes : IsEuclideanDesign X w t) :
    ∃ u : Fin N → Quadrature.UnitSphere d,
      Function.Injective u ∧
      Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin (d + 1)))) = X ∧
      Quadrature.IsSphericalDesign d t u := by
  let e : Fin N ≃ { x // x ∈ X } := (X.equivFinOfCardEq hcard).symm
  let u : Fin N → Quadrature.UnitSphere d :=
    fun i ↦ ⟨(e i).1, mem_sphere_zero_iff_norm.mpr (hnorm _ (e i).2)⟩
  have hu : Function.Injective u := fun i j hij ↦
    e.injective (Subtype.ext (congrArg (fun p : Quadrature.UnitSphere d ↦ p.1) hij))
  have hX : X = Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin (d + 1)))) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, u]
    exact ⟨fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩, fun ⟨i, hi⟩ ↦ hi ▸ (e i).2⟩
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨u, hu, hX.symm,
    (isEuclideanDesign_unitSphere_iff_isSphericalDesign hu hX hc hw).mp ⟨hXne, hdes⟩⟩

/-- **Section 4 (`main.tex` line 1021, canonical `Quadrature.IsSphericalDesign` form)**: the $24$
minimal nonzero norm vectors $\mathcal{I}_2^4$ (scaled by $1 / \sqrt{2}$ to the unit sphere $S^3$)
of the $D_4$ root lattice form a spherical $5$-design on $S^3$. -/
theorem d4_minimal_isSphericalDesign :
    ∃ u : Fin 24 → Quadrature.UnitSphere 3,
      Function.Injective u ∧
      Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin 4))) =
        hyperoctUnion 4 {2} (fun _ ↦ 1) ∧
      Quadrature.IsSphericalDesign 3 5 u := by
  obtain ⟨hcard, _, hdes⟩ := d4_minimal_spherical_five_design
  have hJ : ∀ j ∈ ({2} : Finset ℕ), 1 ≤ j ∧ j ≤ 4 := by decide
  refine exists_isSphericalDesign_of_unitSphere hcard (by decide) ?_ zero_lt_one ?_ hdes
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hxk⟩
    rcases Finset.mem_image.mp hxk with ⟨y, hy, rfl⟩
    exact norm_scaled_of_mem_genHyperoctahedron (hJ k hk).1 zero_lt_one hy
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hxk⟩
    rcases Finset.mem_image.mp hxk with ⟨y, hy, rfl⟩
    exact orbitWeight_apply_of_mem (fun j hj ↦ (hJ j hj).1) (fun _ _ ↦ zero_lt_one) hk hy

/-- **Section 4 (`main.tex` line 1021, canonical `Quadrature.IsSphericalDesign` form)**: the $24$
minimal nonzero norm vectors $\mathcal{I}_1^4 \cup \frac{1}{2}\mathcal{I}_4^4$ of the dual lattice
$D_4^*$ form a spherical $5$-design on $S^3$. -/
theorem d4_dual_minimal_isSphericalDesign :
    ∃ u : Fin 24 → Quadrature.UnitSphere 3,
      Function.Injective u ∧
      Finset.univ.image (fun i ↦ (u i : EuclideanSpace ℝ (Fin 4))) =
        hyperoctUnion 4 {1, 4} (fun _ ↦ 1) ∧
      Quadrature.IsSphericalDesign 3 5 u := by
  obtain ⟨hcard, _, hdes⟩ := d4_dual_minimal_spherical_five_design
  have hJ : ∀ j ∈ ({1, 4} : Finset ℕ), 1 ≤ j ∧ j ≤ 4 := by decide
  refine exists_isSphericalDesign_of_unitSphere hcard (by decide) ?_ zero_lt_one ?_ hdes
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hxk⟩
    rcases Finset.mem_image.mp hxk with ⟨y, hy, rfl⟩
    exact norm_scaled_of_mem_genHyperoctahedron (hJ k hk).1 zero_lt_one hy
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hxk⟩
    rcases Finset.mem_image.mp hxk with ⟨y, hy, rfl⟩
    exact orbitWeight_apply_of_mem (fun j hj ↦ (hJ j hj).1) (fun _ _ ↦ zero_lt_one) hk hy

/-! ### 6. Introductory Tight Designs for $t = 1$ and $t = 3$ (`main.tex` line 372) -/

/-- For $n \ge 1$, the Delsarte–Seidel lower bound $N(n, 1, 1)$ equals $2$. -/
theorem delsarteBoundN_one_one {n : ℕ} (_hn : 1 ≤ n) : delsarteBoundN n 1 1 = 2 := by
  simp [delsarteBoundN_def, delsarteLayerDim_def, homSpaceDim_def]

/-- For $n \ge 1$ and $p \ge 1$, the Delsarte–Seidel lower bound $N(n, p, 3)$ equals $2n$. -/
theorem delsarteBoundN_three {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    delsarteBoundN n p 3 = 2 * n := by
  rw [delsarteBoundN_def, Finset.sum_eq_single 1]
  · have h1 : ((3 : ℕ) : ℤ) / 2 + 2 - 2 * ((1 : ℕ) : ℤ) = (1 : ℕ) := by decide
    have h2 : (((3 : ℕ) : ℤ) - 1) / 2 + 2 - 2 * ((1 : ℕ) : ℤ) = (1 : ℕ) := by decide
    rw [delsarteLayerDim_def, h1, h2, homSpaceDim_ofNat]
    have hsub : 1 + n - 1 = (n - 1) + 1 := by omega
    rw [hsub, Nat.choose_succ_self_right]
    omega
  · intro k hk hne1
    have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hneg1 : ((3 : ℕ) : ℤ) / 2 + 2 - 2 * (k : ℤ) < 0 := by omega
    have hneg2 : (((3 : ℕ) : ℤ) - 1) / 2 + 2 - 2 * (k : ℤ) < 0 := by omega
    rw [delsarteLayerDim_def, homSpaceDim_neg hneg1, homSpaceDim_neg hneg2, add_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hp⟩))

/-- **Section 1 (`main.tex` line 372)**: for $n \ge 1$, any pair $\{x_0, -x_0\}$ of nonzero
antipodal points in $\mathbb{R}^n$ with equal positive weights $w_0 > 0$ forms an antipodal tight
Euclidean $1$-design of size $2$. -/
theorem antipodalPair_tight_one_design {n : ℕ} (hn : 1 ≤ n) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ≠ 0) {w₀ : ℝ} (hw₀ : 0 < w₀) :
    ({x₀, -x₀} : Finset (EuclideanSpace ℝ (Fin n))).card = 2 ∧
    IsAntipodal {x₀, -x₀} (fun _ ↦ w₀) ∧
    IsTightEuclideanDesign {x₀, -x₀} (fun _ ↦ w₀) 1 := by
  have hne : x₀ ≠ -x₀ := fun h ↦ hx₀ (by
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h
    simp only [PiLp.neg_apply, PiLp.zero_apply] at hi ⊢
    linarith)
  have hcard : ({x₀, -x₀} : Finset (EuclideanSpace ℝ (Fin n))).card = 2 := Finset.card_pair hne
  have hant : IsAntipodal {x₀, -x₀} (fun _ ↦ w₀) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have hspec : normSpectrum ({x₀, -x₀} : Finset (EuclideanSpace ℝ (Fin n))) = {‖x₀‖} := by
    ext r
    simp [normSpectrum_def]
  have hdes : IsEuclideanDesign {x₀, -x₀} (fun _ ↦ w₀) 1 := by
    rw [prop_FH hn]
    refine ⟨?_, fun _ _ ↦ hw₀, fun s₁ s hs₁ hs hst f hf ↦ ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hx₀
      · exact neg_ne_zero.mpr hx₀
    · obtain rfl : s₁ = 0 := by omega
      obtain rfl : s = 1 := by omega
      have hhom := (MvPolynomial.mem_harmonicSubmodule_iff.mp hf).1
      have hneg_ev : evalVec f (-x₀) = -evalVec f x₀ := by
        have hsmul : (fun i ↦ (-x₀) i) = (-1 : ℝ) • (fun i ↦ x₀ i) := by ext i; simp
        rw [evalVec_def, hsmul, hhom.eval_smul, pow_one, neg_one_mul, ← evalVec_def]
      rw [Finset.sum_pair hne, hneg_ev]
      ring
  refine ⟨hcard, hant, hdes, ?_⟩
  rw [hcard, hspec, Finset.card_singleton, delsarteBoundN_one_one hn]

/-- The union $\bigcup_{i=1}^n \{r_i e_i, -r_i e_i\}$ of $n$ scaled coordinate-axis pairs in
$\mathbb{R}^n$ (`main.tex` line 372). -/
noncomputable def scaledAxesConfig (n : ℕ) (r : Fin n → ℝ) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  (Finset.univ : Finset (Fin n)).biUnion fun i ↦
    {r i • EuclideanSpace.single i (1 : ℝ), -(r i • EuclideanSpace.single i (1 : ℝ))}

private lemma scaledAxesConfig_one_eq_genHyperoctahedron (n : ℕ) :
    scaledAxesConfig n (fun _ ↦ 1) = genHyperoctahedron n 1 := by
  classical
  ext x
  simp only [scaledAxesConfig, one_smul, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, mem_genHyperoctahedron_iff]
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · refine ⟨fun j ↦ ?_, ?_⟩
      · by_cases hji : j = i <;> simp [hji]
      · have hfilt : (Finset.univ.filter fun j : Fin n ↦
            EuclideanSpace.single i (1 : ℝ) j ≠ 0) = {i} := by
          ext j; by_cases hji : j = i <;> simp [hji]
        rw [hfilt, Finset.card_singleton]
    · refine ⟨fun j ↦ ?_, ?_⟩
      · by_cases hji : j = i <;> simp [hji]
      · have hfilt : (Finset.univ.filter fun j : Fin n ↦
            (-EuclideanSpace.single i (1 : ℝ)) j ≠ 0) = {i} := by
          ext j; by_cases hji : j = i <;> simp [hji]
        rw [hfilt, Finset.card_singleton]
  · rintro ⟨hx1, hxcard⟩
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hxcard
    have hmem_i : i ∈ Finset.univ.filter (fun j : Fin n ↦ x j ≠ 0) := by simp [hi]
    have hxi_ne : x i ≠ 0 := (Finset.mem_filter.mp hmem_i).2
    have hzero : ∀ j : Fin n, j ≠ i → x j = 0 := by
      intro j hji
      by_contra hxj
      have hj_mem : j ∈ Finset.univ.filter (fun k : Fin n ↦ x k ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
      rw [hi, Finset.mem_singleton] at hj_mem
      exact hji hj_mem
    rcases hx1 i with h | h | h
    · refine ⟨i, Or.inr ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji; simp [h]
      · simp [hji, hzero j hji]
    · exact False.elim (hxi_ne h)
    · refine ⟨i, Or.inl ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji; simp [h]
      · simp [hji, hzero j hji]

/-- **Section 1 (`main.tex` line 372)**: for $n \ge 1$, positive radii $r_i > 0$, and $c > 0$, the
$n$ antipodal pairs $\pm r_i e_i$ (`scaledAxesConfig n r`) with weights $w(x) = c / \|x\|^2$
(inversely proportional to squared norms) form an antipodal tight Euclidean $3$-design of size
$2n$ in $\mathbb{R}^n$. -/
theorem scaledAxes_tight_three_design {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℝ}
    (hr : ∀ i : Fin n, 0 < r i) {c : ℝ} (hc : 0 < c) :
    let X := scaledAxesConfig n r
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ c / ‖x‖ ^ 2
    X.card = 2 * n ∧
    (∀ i : Fin n,
      w (r i • EuclideanSpace.single i (1 : ℝ)) = c / r i ^ 2 ∧
      w (-(r i • EuclideanSpace.single i (1 : ℝ))) = c / r i ^ 2) ∧
    IsAntipodal X w ∧
    IsTightEuclideanDesign X w 3 := by
  intro X w
  have he_norm : ∀ i : Fin n, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
    EuclideanSpace.orthonormal_single.1
  have hnorm_pos : ∀ i : Fin n, ‖r i • EuclideanSpace.single i (1 : ℝ)‖ = r i := by
    intro i
    rw [norm_smul, Real.norm_of_nonneg (hr i).le, he_norm i, mul_one]
  have hpair_ne : ∀ i : Fin n,
      r i • EuclideanSpace.single i (1 : ℝ) ≠ -(r i • EuclideanSpace.single i (1 : ℝ)) := by
    intro i heq
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) heq
    simp only [PiLp.smul_apply, PiLp.neg_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul,
      mul_one] at hi
    linarith [hr i]
  have hdisj :
      ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint fun i : Fin n ↦
        ({r i • EuclideanSpace.single i (1 : ℝ),
          -(r i • EuclideanSpace.single i (1 : ℝ))} : Finset (EuclideanSpace ℝ (Fin n))) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro z hzi hzj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzi hzj
    have h1 : z i ≠ 0 := by
      rcases hzi with rfl | rfl <;> simp [(hr i).ne']
    have h2 : z i = 0 := by
      rcases hzj with rfl | rfl <;> simp [hij]
    exact h1 h2
  have hcard : X.card = 2 * n := by
    dsimp only [X, scaledAxesConfig]
    rw [Finset.card_biUnion hdisj]
    have h2 : ∀ i : Fin n,
        ({r i • EuclideanSpace.single i (1 : ℝ),
          -(r i • EuclideanSpace.single i (1 : ℝ))} :
            Finset (EuclideanSpace ℝ (Fin n))).card = 2 :=
      fun i ↦ Finset.card_pair (hpair_ne i)
    simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hw_axes : ∀ i : Fin n,
      w (r i • EuclideanSpace.single i (1 : ℝ)) = c / r i ^ 2 ∧
      w (-(r i • EuclideanSpace.single i (1 : ℝ))) = c / r i ^ 2 := by
    intro i
    dsimp only [w]
    rw [norm_neg, hnorm_pos i]
    exact ⟨rfl, rfl⟩
  have hant : IsAntipodal X w := by
    intro x hx
    dsimp only [X, scaledAxesConfig] at hx ⊢
    rw [Finset.mem_biUnion] at hx ⊢
    rcases hx with ⟨i, _, hxi⟩
    refine ⟨⟨i, Finset.mem_univ i, ?_⟩, by dsimp only [w]; rw [norm_neg]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxi ⊢
    rcases hxi with rfl | rfl <;> simp
  have hdes : IsEuclideanDesign X w 3 := by
    rw [prop_FH hn]
    refine ⟨?_, ?_, fun s₁ s hs₁ hs hst f hf ↦ ?_⟩
    · intro x hx
      dsimp only [X, scaledAxesConfig] at hx
      rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxi
      rcases hxi with rfl | rfl <;> intro h0
      · have := hnorm_pos i; rw [h0, norm_zero] at this; linarith [hr i]
      · have := hnorm_pos i; rw [ ← norm_neg, h0, norm_zero] at this; linarith [hr i]
    · intro x hx
      dsimp only [X, scaledAxesConfig] at hx
      rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxi
      rcases hxi with rfl | rfl
      · rw [(hw_axes i).1]; have := hr i; positivity
      · rw [(hw_axes i).2]; have := hr i; positivity
    · have hhom := (MvPolynomial.mem_harmonicSubmodule_iff.mp hf).1
      dsimp only [X, scaledAxesConfig]
      rw [Finset.sum_biUnion hdisj]
      have hterm : ∀ i : Fin n,
          (∑ x ∈ ({r i • EuclideanSpace.single i (1 : ℝ),
              -(r i • EuclideanSpace.single i (1 : ℝ))} : Finset (EuclideanSpace ℝ (Fin n))),
            w x * ‖x‖ ^ (2 * s₁) * evalVec f x) =
          (c / r i ^ 2) * r i ^ (2 * s₁) * r i ^ s *
            (evalVec f (EuclideanSpace.single i (1 : ℝ)) +
              (-1 : ℝ) ^ s * evalVec f (EuclideanSpace.single i (1 : ℝ))) := by
        intro i
        rw [Finset.sum_pair (hpair_ne i), (hw_axes i).1, (hw_axes i).2, norm_neg, hnorm_pos i]
        have hpos_ev : evalVec f (r i • EuclideanSpace.single i (1 : ℝ)) =
            r i ^ s * evalVec f (EuclideanSpace.single i (1 : ℝ)) := by
          have hsmul : (fun j ↦ (r i • EuclideanSpace.single i (1 : ℝ)) j) =
              r i • (fun j ↦ EuclideanSpace.single i (1 : ℝ) j) := rfl
          rw [evalVec_def, hsmul, hhom.eval_smul, ← evalVec_def]
        have hneg_ev : evalVec f (-(r i • EuclideanSpace.single i (1 : ℝ))) =
            (-1 : ℝ) ^ s * (r i ^ s * evalVec f (EuclideanSpace.single i (1 : ℝ))) := by
          have hsmul : (fun j ↦ (-(r i • EuclideanSpace.single i (1 : ℝ))) j) =
              (-1 : ℝ) • (fun j ↦ (r i • EuclideanSpace.single i (1 : ℝ)) j) := by
            ext j; simp only [PiLp.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
          rw [evalVec_def, hsmul, hhom.eval_smul, ← evalVec_def, hpos_ev]
        rw [hpos_ev, hneg_ev]
        ring
      simp_rw [hterm]
      rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl
      · simp
      · obtain rfl : s₁ = 0 := by omega
        have hsimp : ∀ i : Fin n,
            c / r i ^ 2 * r i ^ (2 * 0) * r i ^ 2 *
              (evalVec f (EuclideanSpace.single i (1 : ℝ)) +
                (-1 : ℝ) ^ 2 * evalVec f (EuclideanSpace.single i (1 : ℝ))) =
            c * (evalVec f (EuclideanSpace.single i (1 : ℝ)) +
              evalVec f (-EuclideanSpace.single i (1 : ℝ))) := by
          intro i
          have hneg_e : evalVec f (-EuclideanSpace.single i (1 : ℝ)) =
              evalVec f (EuclideanSpace.single i (1 : ℝ)) := by
            have hsmul : (fun j ↦ (-EuclideanSpace.single i (1 : ℝ)) j) =
                (-1 : ℝ) • (fun j ↦ EuclideanSpace.single i (1 : ℝ) j) := by
              ext j; simp only [PiLp.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
            rw [evalVec_def, hsmul, hhom.eval_smul, neg_one_sq, one_mul, ← evalVec_def]
          rw [hneg_e]
          field_simp [(hr i).ne']
          ring
        simp_rw [hsimp, ← Finset.mul_sum]
        have hoct := ((prop_FH hn (hyperoctUnion n {1} (fun _ ↦ 1))
          (orbitWeight n {1} (fun _ ↦ 1) (fun _ ↦ 1)) 3).mp
          (prop_BBBB_three_design hn (fun k hk ↦ ⟨by simp_all, by simp_all⟩)
            (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one))).2.2
          0 2 (by decide) (by decide) (by decide) f hf
        rw [sum_hyperoctUnion_orbitWeight_hom
          (fun k hk ↦ ⟨by simp_all, by simp_all⟩) (fun _ _ ↦ zero_lt_one) hhom,
          Finset.sum_singleton] at hoct
        simp only [Nat.cast_one, Real.sqrt_one, div_one, one_pow, mul_one, one_mul,
          ← scaledAxesConfig_one_eq_genHyperoctahedron] at hoct
        have hdisj1 :
            ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint fun i : Fin n ↦
              ({(1 : ℝ) • EuclideanSpace.single i (1 : ℝ),
                -((1 : ℝ) • EuclideanSpace.single i (1 : ℝ))} :
                  Finset (EuclideanSpace ℝ (Fin n))) := by
          intro i _ j _ hij
          rw [Function.onFun, Finset.disjoint_left]
          intro z hzi hzj
          simp only [one_smul, Finset.mem_insert, Finset.mem_singleton] at hzi hzj
          have h1 : z i ≠ 0 := by rcases hzi with rfl | rfl <;> simp
          have h2 : z i = 0 := by rcases hzj with rfl | rfl <;> simp [hij]
          exact h1 h2
        rw [scaledAxesConfig, Finset.sum_biUnion hdisj1] at hoct
        have hpair1 : ∀ i : Fin n,
            (∑ x ∈ ({(1 : ℝ) • EuclideanSpace.single i (1 : ℝ),
                -((1 : ℝ) • EuclideanSpace.single i (1 : ℝ))} :
                  Finset (EuclideanSpace ℝ (Fin n))), evalVec f x) =
            evalVec f (EuclideanSpace.single i (1 : ℝ)) +
              evalVec f (-EuclideanSpace.single i (1 : ℝ)) := by
          intro i
          have hne1 : EuclideanSpace.single i (1 : ℝ) ≠ -EuclideanSpace.single i (1 : ℝ) := by
            intro heq
            have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) heq
            simp only [PiLp.neg_apply, PiLp.single_apply, ↓reduceIte] at hi
            norm_num at hi
          simp [one_smul, Finset.sum_pair hne1]
        simp_rw [hpair1] at hoct
        rw [hoct, mul_zero]
      · simp [show (-1 : ℝ) ^ 3 = -1 by norm_num]
  have hp_pos : 1 ≤ (normSpectrum X).card := by
    rw [Finset.one_le_card]
    have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
    rcases hXne with ⟨x, hx⟩
    exact ⟨‖x‖, Finset.mem_image_of_mem _ hx⟩
  refine ⟨hcard, hw_axes, hant, hdes, ?_⟩
  rw [hcard, delsarteBoundN_three hn hp_pos]

/-- **Section 1 (`main.tex` line 372, regular cross-polytope special case)**: for $n \ge 1$, the
$2n$ vertices of the regular cross-polytope (octahedron) $r_0 \mathcal{I}_1^n$ with constant
positive weight $w_0 > 0$ form an antipodal tight Euclidean $3$-design in $\mathbb{R}^n$. -/
theorem octahedron_tight_three_design {n : ℕ} (hn : 1 ≤ n) {r₀ w₀ : ℝ} (hr₀ : 0 < r₀)
    (hw₀ : 0 < w₀) :
    let X := hyperoctUnion n {1} (fun _ ↦ r₀)
    let wt := orbitWeight n {1} (fun _ ↦ r₀) (fun _ ↦ w₀)
    X.card = 2 * n ∧
    IsAntipodal X wt ∧
    IsTightEuclideanDesign X wt 3 := by
  intro X wt
  have hJ : ∀ k ∈ ({1} : Finset ℕ), 1 ≤ k ∧ k ≤ n := by
    intro k hk; rw [Finset.mem_singleton.mp hk]; exact ⟨le_rfl, hn⟩
  have hr : ∀ k ∈ ({1} : Finset ℕ), 0 < (fun _ ↦ r₀) k := fun _ _ ↦ hr₀
  have hw : ∀ k ∈ ({1} : Finset ℕ), 0 < (fun _ ↦ w₀) k := fun _ _ ↦ hw₀
  have hcard : X.card = 2 * n := by
    dsimp only [X]
    rw [card_hyperoctUnion (fun k hk ↦ (hJ k hk).1) hr, Finset.sum_singleton, pow_one,
      Nat.choose_one_right]
  have hspec : (normSpectrum X).card = 1 := by
    dsimp only [X]
    rw [normSpectrum_hyperoctUnion hJ hr, Finset.image_singleton, Finset.card_singleton]
  have hant : IsAntipodal X wt :=
    (isFullySymmetricDesign_hyperoctUnion (fun k hk ↦ (hJ k hk).1) hr).isAntipodal
  have hdes : IsEuclideanDesign X wt 3 := prop_BBBB_three_design hn hJ hr hw
  refine ⟨hcard, hant, hdes, ?_⟩
  rw [hcard, hspec, delsarteBoundN_three hn le_rfl]

/-! ### 7. Equal-Radii ($\rho = r$) Behavior and Remarks (`main.tex` lines 422, 1056–1059) -/

/-- **Section 1 & Section 4 (`main.tex` line 422)**: when $\rho = r > 0$ ($w > 0$), each of the
three constructions in Corollary `\ref{FG}` collapses onto a single sphere ($|R| = 1$), retains
its exact stated maximum strength ($5$, $7$, and $7$, respectively), and is **not** tight. -/
theorem cor_FG_eq_radii {r w : ℝ} (hr : 0 < r) (hw : 0 < w) :
    (let rFn : ℕ → ℝ := fun _ ↦ r
     let wFn : ℕ → ℝ := fun k ↦ if k = 1 then w else (9 / 8) * (r ^ 4 / r ^ 4) * w
     let X := hyperoctUnion 3 {1, 3} rFn
     let wt := orbitWeight 3 {1, 3} rFn wFn
     (normSpectrum X).card = 1 ∧ HasMaxStrength X wt 5 ∧ ¬ IsTightEuclideanDesign X wt 5) ∧
    (let s := Real.sqrt ((3 * r ^ 2 + 2 * r ^ 2) / 5)
     let rFn : ℕ → ℝ := fun k ↦ if k = 1 then r else if k = 2 then s * (r / r) else s
     let wFn : ℕ → ℝ := fun k ↦
       if k = 1 then w
       else if k = 2 then (100 * r ^ 6 / (3 * r ^ 2 + 2 * r ^ 2) ^ 3) * w
       else (675 * r ^ 6 / (8 * (3 * r ^ 2 + 2 * r ^ 2) ^ 3)) * w
     let X := hyperoctUnion 3 {1, 2, 3} rFn
     let wt := orbitWeight 3 {1, 2, 3} rFn wFn
     (∀ k ∈ ({1, 2, 3} : Finset ℕ), rFn k = r) ∧
     (normSpectrum X).card = 1 ∧ HasMaxStrength X wt 7 ∧ ¬ IsTightEuclideanDesign X wt 7) ∧
    (let rFn : ℕ → ℝ := fun _ ↦ r
     let wFn : ℕ → ℝ := fun k ↦ if k = 2 then (r ^ 6 / r ^ 6) * w else w
     let X := hyperoctUnion 4 {1, 2, 4} rFn
     let wt := orbitWeight 4 {1, 2, 4} rFn wFn
     (normSpectrum X).card = 1 ∧ HasMaxStrength X wt 7 ∧ ¬ IsTightEuclideanDesign X wt 7) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Family (1): n = 3, J = {1, 3}, t = 5
    intro rFn wFn X wt
    have hJ : ∀ j ∈ ({1, 3} : Finset ℕ), 1 ≤ j ∧ j ≤ 3 := by decide
    have hrFn : ∀ j ∈ ({1, 3} : Finset ℕ), 0 < rFn j := fun _ _ ↦ hr
    have hw3 : 0 < wFn 3 := by simp only [wFn, Nat.reduceEqDiff, ↓reduceIte]; positivity
    have hwFn : ∀ j ∈ ({1, 3} : Finset ℕ), 0 < wFn j := by
      intro j hj; fin_cases hj
      · simpa [wFn] using hw
      · exact hw3
    have hcard : X.card = 14 := by
      dsimp only [X]; rw [card_hyperoctUnion (fun j hj ↦ (hJ j hj).1) hrFn]; decide
    have hspec : (normSpectrum X).card = 1 := by
      dsimp only [X]; rw [normSpectrum_hyperoctUnion hJ hrFn]
      have : ({1, 3} : Finset ℕ).image rFn = {r} := by ext x; simp [rFn]
      rw [this, Finset.card_singleton]
    have hdes : IsEuclideanDesign X wt 5 := by
      refine (prop_L_pair_one_n (by decide) hr hr (by simpa [wFn] using hw) hw3).mpr ?_
      simp only [rFn, wFn, Nat.reduceEqDiff, ↓reduceIte]
      field_simp [hr.ne', hw.ne']
      ring
    have hnot7 : ¬ IsEuclideanDesign X wt 7 := by
      intro h7
      have hG := (prop_HHA_card_two (n := 3) (k₁ := 1) (k₂ := 3) (by decide) (by decide)
        (by decide) (by decide) hr hr).mp ⟨wFn, by simpa [wFn] using hw, hw3, h7⟩
      have hGval : polyG 3 1 3 = -4 := by decide
      have := hG.2
      omega
    obtain ⟨τ, hτ_mem, hτ_max⟩ :=
      theorem_GGA_strength (by decide) (by decide) hJ hrFn hwFn
    have hτ5 : τ = 5 := by
      have h5le : 5 ≤ τ := hτ_max.2 5 hdes
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ_mem
      rcases hτ_mem with rfl | rfl | rfl
      · omega
      · rfl
      · exact False.elim (hnot7 hτ_max.1)
    subst hτ5
    refine ⟨hspec, hτ_max, ?_⟩
    rintro ⟨_, htight⟩
    rw [hcard, hspec, show delsarteBoundN 3 1 5 = 12 by decide] at htight
    omega
  · -- Family (2): n = 3, J = {1, 2, 3}, t = 7
    intro s rFn wFn X wt
    have hs_eq : s = r := by
      dsimp only [s]
      rw [show (3 * r ^ 2 + 2 * r ^ 2) / 5 = r ^ 2 by ring, Real.sqrt_sq hr.le]
    have hr_all : ∀ k ∈ ({1, 2, 3} : Finset ℕ), rFn k = r := by
      intro k hk
      fin_cases hk <;> simp [rFn, hs_eq, hr.ne']
    have hJ : ∀ j ∈ ({1, 2, 3} : Finset ℕ), 1 ≤ j ∧ j ≤ 3 := by decide
    have hrFn : ∀ j ∈ ({1, 2, 3} : Finset ℕ), 0 < rFn j := by
      intro j hj; rw [hr_all j hj]; exact hr
    have hwFn : ∀ j ∈ ({1, 2, 3} : Finset ℕ), 0 < wFn j := by
      intro j hj
      fin_cases hj <;> simp only [wFn, Nat.reduceEqDiff, ↓reduceIte] <;> positivity
    have hcard : X.card = 26 := by
      dsimp only [X]; rw [card_hyperoctUnion (fun j hj ↦ (hJ j hj).1) hrFn]; decide
    have hspec : (normSpectrum X).card = 1 := by
      dsimp only [X]; rw [normSpectrum_hyperoctUnion hJ hrFn]
      have : ({1, 2, 3} : Finset ℕ).image rFn = {r} := by
        ext x; simp only [Finset.mem_image, Finset.mem_singleton]
        exact ⟨fun ⟨k, hk, hxk⟩ ↦ hxk ▸ hr_all k hk, fun hxr ↦ ⟨1, by decide, hxr.symm⟩⟩
      rw [this, Finset.card_singleton]
    have hdes : IsEuclideanDesign X wt 7 := by
      rw [isEuclideanDesign_hyperoctUnion_seven_iff (by decide) hJ hrFn hwFn]
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), orbitCoeffU_def, polyP_def, polyQ_def,
        rFn, wFn, hs_eq, div_self hr.ne', mul_one, Nat.reduceEqDiff, ↓reduceIte]
      push_cast
      norm_num
      refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hr.ne']; ring)
    obtain ⟨τ, hτ_mem, hτ_max⟩ :=
      theorem_GGA_strength (by decide) (by decide) hJ hrFn hwFn
    have hτ7 : τ = 7 := by
      have h7le : 7 ≤ τ := hτ_max.2 7 hdes
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ_mem
      omega
    subst hτ7
    refine ⟨hr_all, hspec, hτ_max, ?_⟩
    rintro ⟨_, htight⟩
    rw [hcard, hspec, show delsarteBoundN 3 1 7 = 20 by decide] at htight
    omega
  · -- Family (3): n = 4, J = {1, 2, 4}, t = 7
    intro rFn wFn X wt
    have hJ : ∀ j ∈ ({1, 2, 4} : Finset ℕ), 1 ≤ j ∧ j ≤ 4 := by decide
    have hrFn : ∀ j ∈ ({1, 2, 4} : Finset ℕ), 0 < rFn j := fun _ _ ↦ hr
    have hwFn : ∀ j ∈ ({1, 2, 4} : Finset ℕ), 0 < wFn j := by
      intro j hj; fin_cases hj <;> simp only [wFn, Nat.reduceEqDiff, ↓reduceIte] <;> positivity
    have hcard : X.card = 48 := by
      dsimp only [X]; rw [card_hyperoctUnion (fun j hj ↦ (hJ j hj).1) hrFn]; decide
    have hspec : (normSpectrum X).card = 1 := by
      dsimp only [X]; rw [normSpectrum_hyperoctUnion hJ hrFn]
      have : ({1, 2, 4} : Finset ℕ).image rFn = {r} := by ext x; simp [rFn]
      rw [this, Finset.card_singleton]
    have hdes : IsEuclideanDesign X wt 7 := by
      rw [isEuclideanDesign_hyperoctUnion_seven_iff (by decide) hJ hrFn hwFn]
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4} : Finset ℕ)),
        Finset.sum_pair (by decide : (2 : ℕ) ≠ 4), orbitCoeffU_def, polyP_def, polyQ_def,
        rFn, wFn, Nat.reduceEqDiff, ↓reduceIte]
      push_cast
      norm_num
      refine ⟨by ring, ?_, by ring⟩
      field_simp [hr.ne']; ring
    obtain ⟨τ, hτ_mem, hτ_max⟩ :=
      theorem_GGA_strength (by decide) (by decide) hJ hrFn hwFn
    have hτ7 : τ = 7 := by
      have h7le : 7 ≤ τ := hτ_max.2 7 hdes
      simp only [Finset.mem_insert, Finset.mem_singleton] at hτ_mem
      omega
    subst hτ7
    refine ⟨hspec, hτ_max, ?_⟩
    rintro ⟨_, htight⟩
    rw [hcard, hspec, show delsarteBoundN 4 1 7 = 40 by decide] at htight
    omega

/-- **Section 4 Remark (`main.tex` lines 1056–1057, repaired $\rho = \sqrt{3 / 8}$)**:
specializing Corollary `\ref{FG}` (2) to $r = 1$ and $\rho = \sqrt{3 / 8}$ gives radii
$(r_1, r_2, r_3) = (1, \sqrt{2}, \sqrt{3} / 2)$ — so that
$\mathcal{X} = \mathcal{I}_1^3 \cup \mathcal{I}_2^3 \cup \frac{1}{2} \mathcal{I}_3^3$ — and
weights $(w_1, w_2, w_3) = (w, \frac{1}{10} w, \frac{8}{5} w)$, forming an antipodal tight
Euclidean $7$-design of size $26$ in $\mathbb{R}^3$. -/
theorem cor_FG_2_remark_sqrt_three_eighths {w : ℝ} (hw : 0 < w) :
    let ρ := Real.sqrt (3 / 8)
    let s := Real.sqrt ((3 * (1 : ℝ) ^ 2 + 2 * ρ ^ 2) / 5)
    let rFn : ℕ → ℝ := fun k ↦ if k = 1 then 1 else if k = 2 then s * (1 / ρ) else s
    let wFn : ℕ → ℝ := fun k ↦
      if k = 1 then w
      else if k = 2 then (100 * ρ ^ 6 / (3 * (1 : ℝ) ^ 2 + 2 * ρ ^ 2) ^ 3) * w
      else (675 * (1 : ℝ) ^ 6 / (8 * (3 * (1 : ℝ) ^ 2 + 2 * ρ ^ 2) ^ 3)) * w
    rFn 1 / Real.sqrt 1 = 1 ∧
    rFn 2 / Real.sqrt 2 = 1 ∧
    rFn 3 / Real.sqrt 3 = 1 / 2 ∧
    wFn 2 = (1 / 10) * w ∧
    wFn 3 = (8 / 5) * w ∧
    IsAntipodal (hyperoctUnion 3 {1, 2, 3} rFn) (orbitWeight 3 {1, 2, 3} rFn wFn) ∧
    IsTightEuclideanDesign (hyperoctUnion 3 {1, 2, 3} rFn) (orbitWeight 3 {1, 2, 3} rFn wFn) 7 := by
  intro ρ s rFn wFn
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by norm_num)
  have hρ_sq : ρ ^ 2 = 3 / 8 := Real.sq_sqrt (by norm_num)
  have hρ_ne : ρ ≠ 1 := by
    intro h; have := congrArg (· ^ 2) h; rw [hρ_sq] at this; norm_num at this
  have hs_eq : s = Real.sqrt 3 / 2 := by
    dsimp only [s]
    rw [hρ_sq, show (3 * (1 : ℝ) ^ 2 + 2 * (3 / 8 : ℝ)) / 5 = 3 / 4 by norm_num,
      Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hr2 : rFn 2 / Real.sqrt 2 = 1 := by
    dsimp only [rFn]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hs_eq, one_div]
    have hρ_val : ρ = Real.sqrt 3 / (2 * Real.sqrt 2) := by
      dsimp only [ρ]
      rw [Real.sqrt_div (by norm_num),
        show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hρ_val]
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [h2, h3]
  have hr3 : rFn 3 / Real.sqrt 3 = 1 / 2 := by
    dsimp only [rFn]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hs_eq]
    have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [h3]
  have hw2 : wFn 2 = (1 / 10) * w := by
    dsimp only [wFn]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show ρ ^ 6 = (ρ ^ 2) ^ 3 by ring, hρ_sq]
    norm_num
  have hw3 : wFn 3 = (8 / 5) * w := by
    dsimp only [wFn]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hρ_sq]
    norm_num
  obtain ⟨_, _, hant, htight⟩ := cor_FG_2 zero_lt_one hρ_pos hρ_ne hw
  exact ⟨by simp [rFn], hr2, hr3, hw2, hw3, hant, htight⟩

/-- Concrete counterexample showing that the literal parameter $\rho = \sqrt{8 / 3}$ printed at
`main.tex` line 1056 (instead of its reciprocal $\rho = \sqrt{3 / 8}$) does not yield the scale
factor $r_3 / \sqrt{3} = 1 / 2$ or the weights $w_2 = \frac{1}{10} w$, $w_3 = \frac{8}{5} w$
of Corollary `\ref{FG}` (2). -/
theorem cor_FG_2_remark_rho_counterexample :
    let ρ := Real.sqrt (8 / 3)
    let s := Real.sqrt ((3 * (1 : ℝ) ^ 2 + 2 * ρ ^ 2) / 5)
    s / Real.sqrt 3 ≠ 1 / 2 ∧
    (100 * ρ ^ 6 / (3 * (1 : ℝ) ^ 2 + 2 * ρ ^ 2) ^ 3) ≠ 1 / 10 ∧
    (675 * (1 : ℝ) ^ 6 / (8 * (3 * (1 : ℝ) ^ 2 + 2 * ρ ^ 2) ^ 3)) ≠ 8 / 5 := by
  intro ρ s
  have hρ_sq : ρ ^ 2 = 8 / 3 := Real.sq_sqrt (by norm_num)
  have hs_sq : s ^ 2 = 5 / 3 := by
    dsimp only [s]
    rw [hρ_sq, show (3 * (1 : ℝ) ^ 2 + 2 * (8 / 3 : ℝ)) / 5 = 5 / 3 by norm_num,
      Real.sq_sqrt (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hsq := congrArg (· ^ 2) h
    rw [div_pow, hs_sq, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · rw [show ρ ^ 6 = (ρ ^ 2) ^ 3 by ring, hρ_sq]; norm_num
  · rw [hρ_sq]; norm_num

/-- **Section 4 Remark (`main.tex` lines 1057–1058, $r = 1, \rho = \sqrt{6}$)**:
specializing Corollary `\ref{FG}` (2) to $r = 1$ and $\rho = \sqrt{6}$ gives
$\mathcal{X} = \mathcal{I}_1^3 \cup \frac{1}{2} \mathcal{I}_2^3 \cup \mathcal{I}_3^3$ with
weights $(w_1, w_2, w_3) = (w, \frac{32}{5} w, \frac{1}{40} w)$, forming an antipodal tight
Euclidean $7$-design of size $26$ in $\mathbb{R}^3$. -/
theorem cor_FG_2_remark_sqrt_six {w : ℝ} (hw : 0 < w) :
    let ρ := Real.sqrt 6
    let s := Real.sqrt ((3 * (1 : ℝ) ^ 2 + 2 * ρ ^ 2) / 5)
    let rFn : ℕ → ℝ := fun k ↦ if k = 1 then 1 else if k = 2 then s * (1 / ρ) else s
    let wFn : ℕ → ℝ := fun k ↦
      if k = 1 then w
      else if k = 2 then (100 * ρ ^ 6 / (3 * (1 : ℝ) ^ 2 + 2 * ρ ^ 2) ^ 3) * w
      else (675 * (1 : ℝ) ^ 6 / (8 * (3 * (1 : ℝ) ^ 2 + 2 * ρ ^ 2) ^ 3)) * w
    rFn 1 / Real.sqrt 1 = 1 ∧
    rFn 2 / Real.sqrt 2 = 1 / 2 ∧
    rFn 3 / Real.sqrt 3 = 1 ∧
    wFn 2 = (32 / 5) * w ∧
    wFn 3 = (1 / 40) * w ∧
    IsAntipodal (hyperoctUnion 3 {1, 2, 3} rFn) (orbitWeight 3 {1, 2, 3} rFn wFn) ∧
    IsTightEuclideanDesign (hyperoctUnion 3 {1, 2, 3} rFn) (orbitWeight 3 {1, 2, 3} rFn wFn) 7 := by
  intro ρ s rFn wFn
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by norm_num)
  have hρ_sq : ρ ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hρ_ne : ρ ≠ 1 := by
    intro h; have := congrArg (· ^ 2) h; rw [hρ_sq] at this; norm_num at this
  have hs_eq : s = Real.sqrt 3 := by
    dsimp only [s]
    rw [hρ_sq, show (3 * (1 : ℝ) ^ 2 + 2 * (6 : ℝ)) / 5 = 3 by norm_num]
  have hr2 : rFn 2 / Real.sqrt 2 = 1 / 2 := by
    dsimp only [rFn]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hs_eq, one_div]
    have hρ_val : ρ = Real.sqrt 3 * Real.sqrt 2 := by
      dsimp only [ρ]
      rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
    rw [hρ_val]
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [h2, h3]
    rw [Real.sq_sqrt (by norm_num)]
  have hr3 : rFn 3 / Real.sqrt 3 = 1 := by
    dsimp only [rFn]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hs_eq]
    exact div_self (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hw2 : wFn 2 = (32 / 5) * w := by
    dsimp only [wFn]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show ρ ^ 6 = (ρ ^ 2) ^ 3 by ring, hρ_sq]
    norm_num
  have hw3 : wFn 3 = (1 / 40) * w := by
    dsimp only [wFn]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hρ_sq]
    norm_num
  obtain ⟨_, _, hant, htight⟩ := cor_FG_2 zero_lt_one hρ_pos hρ_ne hw
  exact ⟨by simp [rFn], hr2, hr3, hw2, hw3, hant, htight⟩

/-- **Section 4 Remark (`main.tex` lines 1058–1059, $r = 1, \rho = \sqrt{2}$, $D_4 \cup D_4^*$
minimal vectors)**: specializing Corollary `\ref{FG}` (3) to $r = 1$ and $\rho = \sqrt{2}$ gives
$\mathcal{X} = (\mathcal{I}_1^4 \cup \frac{1}{2} \mathcal{I}_4^4) \cup \mathcal{I}_2^4$ with
weights $(w_1, w_2, w_4) = (w, \frac{1}{8} w, w)$, forming an antipodal tight Euclidean $7$-design
of size $48$ in $\mathbb{R}^4$. -/
theorem cor_FG_3_remark_sqrt_two {w : ℝ} (hw : 0 < w) :
    let ρ := Real.sqrt 2
    let rFn : ℕ → ℝ := fun k ↦ if k = 2 then ρ else 1
    let wFn : ℕ → ℝ := fun k ↦ if k = 2 then ((1 : ℝ) ^ 6 / ρ ^ 6) * w else w
    rFn 1 / Real.sqrt 1 = 1 ∧
    rFn 2 / Real.sqrt 2 = 1 ∧
    rFn 4 / Real.sqrt 4 = 1 / 2 ∧
    wFn 2 = (1 / 8) * w ∧
    IsAntipodal (hyperoctUnion 4 {1, 2, 4} rFn) (orbitWeight 4 {1, 2, 4} rFn wFn) ∧
    IsTightEuclideanDesign (hyperoctUnion 4 {1, 2, 4} rFn) (orbitWeight 4 {1, 2, 4} rFn wFn) 7 := by
  intro ρ rFn wFn
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by norm_num)
  have hρ_sq : ρ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hρ_ne : ρ ≠ 1 := by
    intro h; have := congrArg (· ^ 2) h; rw [hρ_sq] at this; norm_num at this
  have hr2 : rFn 2 / Real.sqrt 2 = 1 := by
    dsimp only [rFn, ρ]
    simp only [↓reduceIte]
    exact div_self (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hr4 : rFn 4 / Real.sqrt 4 = 1 / 2 := by
    dsimp only [rFn]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hw2 : wFn 2 = (1 / 8) * w := by
    dsimp only [wFn]
    simp only [↓reduceIte]
    rw [show ρ ^ 6 = (ρ ^ 2) ^ 3 by ring, hρ_sq]
    norm_num
  obtain ⟨_, _, hant, htight⟩ := cor_FG_3 zero_lt_one hρ_pos hρ_ne hw
  exact ⟨by simp [rFn], hr2, hr4, hw2, hant, htight⟩

end Papers.arxiv_2406_04023
