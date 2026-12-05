module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "The nerd
   snipers problem", arXiv:2409.06068, https://arxiv.org/abs/2409.06068. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06068.QuadrantSymmetry
public import Papers.arxiv_2409_06068.WedgeLowerBound

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Certificate Configurations, Inversion Change of Variables, and `n = 5` Analytic Bounds

Formalizes the verification constructions and bounds from Sections 3 and 4 of Alexeev and Mixon:

- **First certificate configuration (`certConfig1`)**: the 5-point configuration
  `θ_1 = θ_2 = θ_3 = θ_4 = 2π / 5` and `t_1 = t_2 = t_3 = t_4 = 3 / 2` (in the paper's indexing),
  which satisfies all four Tao–Wu ratio constraints yet violates
  `t_5 ∈ (2 cos θ_5, 1 / (2 cos θ_5))` and fails the pairwise sniping condition
  (`¬ CloserToOrigin (certConfig1 4) (certConfig1 0)`).
- **Second certificate configuration (`certConfig2Orig`) and repaired witness (`repairedConfig2`)**:
  shows that the parameters `θ_1 = θ_2 = θ_3 = θ_4 = 11π / 28`, `t_1 = t_2 = t_3 = 3 / 2`,
  `t_4 = 1 / 2` stated in `main.tex` line 526 actually fail `CloserToOrigin` between points `4` and
  `5` (`t_4 = 1 / 2 < 2 cos (11π / 28)`), and constructs a valid configuration `repairedConfig2`
  that lies in `XQuadDomain 5 quadI_I_I_I_I` (hence `repairedConfig2 ∈ YSet 5`, so all five points
  snipe the origin in counterclockwise order) while violating the mismatched Tao–Wu bound
  `t_4 ∈ (2 cos θ_5, 1 / (2 cos θ_5))`.
- **Inversion substitution `u = 1 / t` (`integral_Ioo_inv_sq_change`)**: formalizes the change of
  variables on `(1, b)` used in Section 4 (`main.tex`, line 648).
- **Five-sniper analytic bound (`cCoeff_five_le_bound`, `quadIntegral_five_I_I_I_I_II_le`)**:
  combines `five_snipers_area_lower_bound` with the `5! = 120` counterclockwise permutation count
  and Gaussian integration to prove `c_5 < 1 / 9` and `∫(I, I, I, I, II) < 1 / 45`, rigorously
  separating the `n = 5` contributions from `c_2, c_3, c_4` (Table 3).

## Main declarations

* `Papers.«arxiv-2409.06068».certConfig1Params`, `Papers.«arxiv-2409.06068».certConfig1`,
  `Papers.«arxiv-2409.06068».certConfig1_mem_taoWu_region`,
  `Papers.«arxiv-2409.06068».certConfig1_not_closerToOrigin_four_zero`,
  `Papers.«arxiv-2409.06068».certConfig1_not_mem_YSet`.
* `Papers.«arxiv-2409.06068».certConfig2OrigParams`, `Papers.«arxiv-2409.06068».certConfig2Orig`,
  `Papers.«arxiv-2409.06068».certConfig2Orig_not_closerToOrigin_three_four`,
  `Papers.«arxiv-2409.06068».certConfig2Orig_not_mem_YSet`.
* `Papers.«arxiv-2409.06068».repairedConfig2Params`, `Papers.«arxiv-2409.06068».repairedConfig2`,
  `Papers.«arxiv-2409.06068».repairedConfig2_mem_XQuadDomain`,
  `Papers.«arxiv-2409.06068».repairedConfig2_mem_YSet`.
* `Papers.«arxiv-2409.06068».integral_Ioo_inv_sq_change`,
  `Papers.«arxiv-2409.06068».cCoeff_five_le_bound`,
  `Papers.«arxiv-2409.06068».quadIntegral_five_I_I_I_I_II_le`.

## Source correspondence

* `main.tex`, Section 3 (`\label{fig.certificate configurations}`,
  lines 524–553) and Section 4 (`u_i = 1 / t_i` substitution on line 648 and Table 3 /
  `\label{table.small ints}`, lines 939–951).

-/

@[expose] public section

namespace Papers.arxiv_2409_06068

open EuclideanGeometry MeasureTheory Metric Set
open scoped BigOperators ENNReal InnerProductSpace Real

noncomputable section

/-! ### Section 1: Elementary Trigonometric and Inner-Product Helpers -/

section TrigBounds

private lemma unitDir_inner (a b : ℝ) : ⟪unitDir a, unitDir b⟫_ℝ = Real.cos (a - b) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, unitDir_apply_zero, unitDir_apply_one,
    Real.cos_sub]
  ring

private lemma cos_five_pi_div_twelve :
    Real.cos (5 * Real.pi / 12) = Real.sqrt 2 * (Real.sqrt 3 - 1) / 4 := by
  have heq : 5 * Real.pi / 12 = Real.pi / 4 + Real.pi / 6 := by ring
  rw [heq, Real.cos_add, Real.cos_pi_div_four, Real.cos_pi_div_six,
    Real.sin_pi_div_four, Real.sin_pi_div_six]
  ring

private lemma sqrt_two_bounds : (141 / 100 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 142 / 100 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 142 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_three_bounds : (173 / 100 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 174 / 100 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 173 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 174 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma two_cos_five_pi_div_twelve_bounds :
    (1 / 2 : ℝ) < 2 * Real.cos (5 * Real.pi / 12) ∧
      2 * Real.cos (5 * Real.pi / 12) < 5 / 6 := by
  rw [cos_five_pi_div_twelve]
  obtain ⟨h2l, h2u⟩ := sqrt_two_bounds
  obtain ⟨h3l, h3u⟩ := sqrt_three_bounds
  constructor <;> nlinarith

private lemma two_cos_two_pi_div_five_bounds :
    (16 / 81 : ℝ) < 2 * Real.cos (2 * Real.pi / 5) ∧
      2 * Real.cos (2 * Real.pi / 5) < 2 / 3 := by
  have hpi := Real.pi_pos
  have h1 : 2 * Real.pi / 5 < 5 * Real.pi / 12 := by linarith
  have hc1 : Real.cos (5 * Real.pi / 12) < Real.cos (2 * Real.pi / 5) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1
  have hlo : (16 / 81 : ℝ) < 2 * Real.cos (2 * Real.pi / 5) := by
    linarith [two_cos_five_pi_div_twelve_bounds.1]
  have hlt2 : Real.cos (2 * Real.pi / 5) < Real.cos (Real.pi / 3) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  rw [Real.cos_pi_div_three] at hlt2
  set c : ℝ := Real.cos (2 * Real.pi / 5)
  have hpos : 0 < c := by linarith
  have hcos45 : Real.cos (4 * Real.pi / 5) = -Real.cos (Real.pi / 5) := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
  have hdbl1 : Real.cos (4 * Real.pi / 5) = 2 * c ^ 2 - 1 := by
    rw [show 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) by ring, Real.cos_two_mul]
  have hdbl2 : c = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    dsimp [c]
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul]
  have hpoly : 8 * c ^ 4 - 8 * c ^ 2 - c + 1 = 0 := by nlinarith
  have hfac : (c - 1) * (2 * c + 1) * (4 * c ^ 2 + 2 * c - 1) = 0 := by
    linarith [show 8 * c ^ 4 - 8 * c ^ 2 - c + 1 =
      (c - 1) * (2 * c + 1) * (4 * c ^ 2 + 2 * c - 1) by ring]
  have hquad : 4 * c ^ 2 + 2 * c - 1 = 0 := by
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · linarith
      · linarith
    · exact h3
  have hhi : 2 * c < 2 / 3 := by nlinarith
  exact ⟨hlo, hhi⟩

private lemma two_cos_eleven_pi_div_twenty_eight_gt_half :
    (1 / 2 : ℝ) < 2 * Real.cos (11 * Real.pi / 28) := by
  have hpi := Real.pi_pos
  have hlt : 11 * Real.pi / 28 < 5 * Real.pi / 12 := by linarith
  have hc : Real.cos (5 * Real.pi / 12) < Real.cos (11 * Real.pi / 28) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
  linarith [two_cos_five_pi_div_twelve_bounds.1]

private lemma two_cos_twenty_nine_pi_div_seventy_two_bounds :
    (0 : ℝ) < 2 * Real.cos (29 * Real.pi / 72) ∧
      2 * Real.cos (29 * Real.pi / 72) < 3 / 4 := by
  have hpi := Real.pi_pos
  have h1 : 7 * Real.pi / 18 < 29 * Real.pi / 72 := by linarith
  have h2 : 29 * Real.pi / 72 < 5 * Real.pi / 12 := by linarith
  have hc1 : Real.cos (5 * Real.pi / 12) < Real.cos (29 * Real.pi / 72) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h2
  have hc2 : Real.cos (29 * Real.pi / 72) < Real.cos (7 * Real.pi / 18) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1
  have hsin : Real.cos (7 * Real.pi / 18) = Real.sin (Real.pi / 9) := by
    rw [show 7 * Real.pi / 18 = Real.pi / 2 - Real.pi / 9 by ring, Real.cos_pi_div_two_sub]
  have hsin_lt : Real.sin (Real.pi / 9) < Real.pi / 9 := Real.sin_lt (by positivity)
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  exact ⟨by linarith [two_cos_five_pi_div_twelve_bounds.1], by linarith⟩

private lemma two_cos_twenty_five_pi_div_seventy_two_bounds :
    (3 / 4 : ℝ) < 2 * Real.cos (25 * Real.pi / 72) ∧
      2 * Real.cos (25 * Real.pi / 72) < 3993 / 4000 := by
  have hpi := Real.pi_pos
  have h2 : 25 * Real.pi / 72 < 3 * Real.pi / 8 := by linarith
  have hc2 : Real.cos (3 * Real.pi / 8) < Real.cos (25 * Real.pi / 72) :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h2
  have hdbl : Real.cos (3 * Real.pi / 4) = 2 * Real.cos (3 * Real.pi / 8) ^ 2 - 1 := by
    rw [show 3 * Real.pi / 4 = 2 * (3 * Real.pi / 8) by ring, Real.cos_two_mul]
  have hcos34 : Real.cos (3 * Real.pi / 4) = -Real.cos (Real.pi / 4) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
  rw [Real.cos_pi_div_four] at hcos34
  have h2u := sqrt_two_bounds.2
  have hpos38 : 0 < Real.cos (3 * Real.pi / 8) := by
    have hlt38 : 3 * Real.pi / 8 < Real.pi / 2 := by linarith
    have hc38 := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlt38
    rw [Real.cos_pi_div_two] at hc38; exact hc38
  have hsq38 : (3 / 8 : ℝ) ^ 2 < Real.cos (3 * Real.pi / 8) ^ 2 := by nlinarith
  have hlo38 : (3 / 8 : ℝ) < Real.cos (3 * Real.pi / 8) := by nlinarith
  have hsplit : 25 * Real.pi / 72 = Real.pi / 3 + Real.pi / 72 := by ring
  have hcos_add : Real.cos (25 * Real.pi / 72) =
      Real.cos (Real.pi / 3) * Real.cos (Real.pi / 72) -
        Real.sin (Real.pi / 3) * Real.sin (Real.pi / 72) := by
    rw [hsplit, Real.cos_add]
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three] at hcos_add
  have hcos72 : Real.cos (Real.pi / 72) ≤ 1 := Real.cos_le_one _
  have hsin72 : (2 / Real.pi) * (Real.pi / 72) ≤ Real.sin (Real.pi / 72) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have hsin72' : (1 / 36 : ℝ) ≤ Real.sin (Real.pi / 72) := by
    have hpi_ne : Real.pi ≠ 0 := hpi.ne'
    have heq : (2 / Real.pi) * (Real.pi / 72) = 1 / 36 := by field_simp; ring
    linarith
  have h3l := sqrt_three_bounds.1
  exact ⟨by linarith, by nlinarith⟩

end TrigBounds

/-! ### Section 2: First Certificate Configuration (`fig.certificate configurations`, Left) -/

section Certificate1

/-- Parameter pair `(θs, ts)` for the left configuration in `fig.certificate configurations`
(`main.tex`, line 524): `θ_1 = θ_2 = θ_3 = θ_4 = 2π / 5` and `t_1 = t_2 = t_3 = t_4 = 3 / 2`. -/
def certConfig1Params : (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  (fun _ ↦ 2 * Real.pi / 5, fun _ ↦ 3 / 2)

/-- Definitional unfolding of `certConfig1Params`. -/
theorem certConfig1Params_def :
    certConfig1Params = (fun _ : Fin 4 ↦ 2 * Real.pi / 5, fun _ : Fin 4 ↦ 3 / 2) := rfl

/-- Five-point configuration in `ℝ²` corresponding to `certConfig1Params` (`θ = 0`, `r = 1`). -/
def certConfig1 : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  paramTuple 0 1 certConfig1Params.1 certConfig1Params.2

/-- Definitional unfolding of `certConfig1`. -/
theorem certConfig1_def :
    certConfig1 = paramTuple 0 1 certConfig1Params.1 certConfig1Params.2 := rfl

/-- All five angles of `certConfig1Params` lie in `(π / 3, π / 2)` and the four independent
ratios `t_0, t_1, t_2, t_3` satisfy `2 cos θ_j < t_j < 1 / (2 cos θ_j)` (so the point lies in
Tao and Wu's region of integration), while `t_4 = 16 / 81 < 2 cos θ_4`. -/
theorem certConfig1_mem_taoWu_region :
    (∀ i : Fin 5, totalTheta (n := 5) certConfig1Params.1 i ∈
      Set.Ioo (Real.pi / 3) (Real.pi / 2)) ∧
    (∀ j : Fin 4, certConfig1Params.2 j ∈
      Set.Ioo (2 * Real.cos (totalTheta (n := 5) certConfig1Params.1 (Fin.castSucc j)))
        (1 / (2 * Real.cos (totalTheta (n := 5) certConfig1Params.1 (Fin.castSucc j))))) ∧
    totalT (n := 5) certConfig1Params.2 (Fin.last 4) <
      2 * Real.cos (totalTheta (n := 5) certConfig1Params.1 (Fin.last 4)) := by
  have hpi := Real.pi_pos
  have htot_θ : ∀ i : Fin 5, totalTheta (n := 5) certConfig1Params.1 i = 2 * Real.pi / 5 := by
    intro i; fin_cases i
    · change totalTheta (n := 5) certConfig1Params.1 (Fin.castSucc 0) = _
      rw [totalTheta_castSucc]; rfl
    · change totalTheta (n := 5) certConfig1Params.1 (Fin.castSucc 1) = _
      rw [totalTheta_castSucc]; rfl
    · change totalTheta (n := 5) certConfig1Params.1 (Fin.castSucc 2) = _
      rw [totalTheta_castSucc]; rfl
    · change totalTheta (n := 5) certConfig1Params.1 (Fin.castSucc 3) = _
      rw [totalTheta_castSucc]; rfl
    · change totalTheta (n := 5) certConfig1Params.1 (Fin.last 4) = _
      rw [totalTheta_last]; simp [certConfig1Params_def]; ring
  obtain ⟨hlo, hhi⟩ := two_cos_two_pi_div_five_bounds
  have hc0 : 0 < 2 * Real.cos (2 * Real.pi / 5) := by linarith
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [htot_θ i]; exact ⟨by linarith, by linarith⟩
  · rw [htot_θ (Fin.castSucc j)]
    have ht : certConfig1Params.2 j = 3 / 2 := rfl
    rw [ht]
    exact ⟨by linarith, (lt_div_iff₀ hc0).mpr (by linarith)⟩
  · rw [htot_θ (Fin.last 4), totalT_last]
    have hprod : (∏ k : Fin 4, certConfig1Params.2 k)⁻¹ = 16 / 81 := by
      simp [certConfig1Params_def]; norm_num
    rw [hprod]; exact hlo

/-- In `certConfig1`, the fifth point (`index 4`) is strictly closer to the first point
(`index 0`) than to the origin, so it fails to snipe the origin (`main.tex`, line 525). -/
theorem certConfig1_not_closerToOrigin_four_zero :
    ¬ CloserToOrigin (certConfig1 4) (certConfig1 0) := by
  rw [closerToOrigin_def, not_lt, ← sq_le_sq₀ (dist_nonneg) (norm_nonneg _),
    dist_eq_norm_sub, norm_sub_sq_real]
  have hp0 : certConfig1 0 = (1 : ℝ) • unitDir 0 := by
    rw [certConfig1_def, paramTuple_def]
    change (1 * cumRad (n := 5) certConfig1Params.2 ⟨0, by decide⟩) •
      unitDir (0 + cumAngle (n := 5) certConfig1Params.1 ⟨0, by decide⟩) = 1 • unitDir 0
    rw [cumRad_mk_zero, cumAngle_mk_zero, add_zero, one_mul]
  have hp4 : certConfig1 4 = ((81 / 16 : ℝ)) • unitDir (8 * Real.pi / 5) := by
    rw [certConfig1_def, paramTuple_def]
    have hcr : cumRad (n := 5) certConfig1Params.2 (4 : Fin 5) = 81 / 16 := by
      rw [cumRad_def]
      have hf : Finset.univ.filter (fun k : Fin 4 ↦ k.1 < (4 : Fin 5).1) = Finset.univ := by
        ext k; simp
      rw [hf]; simp [certConfig1Params_def]; norm_num
    have hca : cumAngle (n := 5) certConfig1Params.1 (4 : Fin 5) = 8 * Real.pi / 5 := by
      rw [cumAngle_def]
      have hf : Finset.univ.filter (fun k : Fin 4 ↦ k.1 < (4 : Fin 5).1) = Finset.univ := by
        ext k; simp
      rw [hf]; simp [certConfig1Params_def]; ring
    rw [hcr, hca, one_mul, zero_add]
  have hn0 : ‖certConfig1 0‖ = 1 := by rw [hp0, norm_smul, Real.norm_of_nonneg (by norm_num),
    norm_unitDir, mul_one]
  have hn4 : ‖certConfig1 4‖ = 81 / 16 := by rw [hp4, norm_smul, Real.norm_of_nonneg (by norm_num),
    norm_unitDir, mul_one]
  have hinner : ⟪certConfig1 4, certConfig1 0⟫_ℝ = (81 / 16) * Real.cos (2 * Real.pi / 5) := by
    rw [hp4, hp0, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    have hdot : ⟪unitDir (8 * Real.pi / 5), unitDir 0⟫_ℝ = Real.cos (2 * Real.pi / 5) := by
      rw [unitDir_inner, sub_zero,
        show 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring, Real.cos_two_pi_sub]
    rw [hdot]; ring
  rw [hn0, hn4, hinner]
  linarith [two_cos_two_pi_div_five_bounds.1]

/-- `certConfig1` does not belong to `YSet 5`. -/
theorem certConfig1_not_mem_YSet : certConfig1 ∉ YSet 5 := fun h ↦
  certConfig1_not_closerToOrigin_four_zero (h.1.closerToOrigin (by decide))

end Certificate1

/-! ### Section 3: Second Certificate Configuration (`fig.certificate configurations`, Right) -/

section Certificate2

/-- Parameter pair `(θs, ts)` stated in `main.tex` line 526 (`θ_1 = θ_2 = θ_3 = θ_4 = 11π / 28`,
`t_1 = t_2 = t_3 = 3 / 2`, `t_4 = 1 / 2`). -/
def certConfig2OrigParams : (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  (fun _ ↦ 11 * Real.pi / 28, ![3 / 2, 3 / 2, 3 / 2, 1 / 2])

/-- Definitional unfolding of `certConfig2OrigParams`. -/
theorem certConfig2OrigParams_def :
    certConfig2OrigParams = (fun _ : Fin 4 ↦ 11 * Real.pi / 28, ![3 / 2, 3 / 2, 3 / 2, 1 / 2]) :=
  rfl

/-- Five-point configuration corresponding to `certConfig2OrigParams`. -/
def certConfig2Orig : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  paramTuple 0 1 certConfig2OrigParams.1 certConfig2OrigParams.2

/-- Definitional unfolding of `certConfig2Orig`. -/
theorem certConfig2Orig_def :
    certConfig2Orig = paramTuple 0 1 certConfig2OrigParams.1 certConfig2OrigParams.2 := rfl

/-- In `certConfig2Orig` (`main.tex`, line 526), the fourth point (`index 3`) is strictly closer
to the fifth point (`index 4`) than to the origin because `t_4 = 1 / 2 < 2 cos(11π / 28)`. -/
theorem certConfig2Orig_not_closerToOrigin_three_four :
    ¬ CloserToOrigin (certConfig2Orig 3) (certConfig2Orig 4) := by
  rw [closerToOrigin_def, not_lt, ← sq_le_sq₀ (dist_nonneg) (norm_nonneg _),
    dist_eq_norm_sub, norm_sub_sq_real]
  have hp3 : certConfig2Orig 3 = ((27 / 8 : ℝ)) • unitDir (33 * Real.pi / 28) := by
    rw [certConfig2Orig_def, paramTuple_def]
    have hcr : cumRad certConfig2OrigParams.2 (3 : Fin 5) = 27 / 8 := by
      rw [cumRad_def]
      have hf : Finset.univ.filter (fun k : Fin 4 ↦ k.1 < (3 : Fin 5).1) = {0, 1, 2} := by
        ext k; fin_cases k <;> simp
      rw [hf, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      simp [certConfig2OrigParams_def]; norm_num
    have hca : cumAngle certConfig2OrigParams.1 (3 : Fin 5) = 33 * Real.pi / 28 := by
      rw [cumAngle_def]
      have hf : Finset.univ.filter (fun k : Fin 4 ↦ k.1 < (3 : Fin 5).1) = {0, 1, 2} := by
        ext k; fin_cases k <;> simp
      rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      simp [certConfig2OrigParams_def]; ring
    rw [hcr, hca, one_mul, zero_add]
  have hp4 : certConfig2Orig 4 = ((27 / 16 : ℝ)) • unitDir (44 * Real.pi / 28) := by
    rw [certConfig2Orig_def, paramTuple_def]
    have hcr : cumRad (n := 5) certConfig2OrigParams.2 (4 : Fin 5) = 27 / 16 := by
      rw [cumRad_def]
      have hf : Finset.univ.filter (fun k : Fin 4 ↦ k.1 < (4 : Fin 5).1) = Finset.univ := by
        ext k; simp
      rw [hf]; simp [certConfig2OrigParams_def, Fin.prod_univ_four]; norm_num
    have hca : cumAngle (n := 5) certConfig2OrigParams.1 (4 : Fin 5) = 44 * Real.pi / 28 := by
      rw [cumAngle_def]
      have hf : Finset.univ.filter (fun k : Fin 4 ↦ k.1 < (4 : Fin 5).1) = Finset.univ := by
        ext k; simp
      rw [hf]; simp [certConfig2OrigParams_def]; ring
    rw [hcr, hca, one_mul, zero_add]
  have hn3 : ‖certConfig2Orig 3‖ = 27 / 8 := by
    rw [hp3, norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitDir, mul_one]
  have hn4 : ‖certConfig2Orig 4‖ = 27 / 16 := by
    rw [hp4, norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitDir, mul_one]
  have hinner : ⟪certConfig2Orig 3, certConfig2Orig 4⟫_ℝ =
      (27 / 8) * (27 / 16) * Real.cos (11 * Real.pi / 28) := by
    rw [hp3, hp4, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    have hdot : ⟪unitDir (33 * Real.pi / 28), unitDir (44 * Real.pi / 28)⟫_ℝ =
        Real.cos (11 * Real.pi / 28) := by
      rw [unitDir_inner,
        show 33 * Real.pi / 28 - 44 * Real.pi / 28 = -(11 * Real.pi / 28) by ring, Real.cos_neg]
    rw [hdot]; ring
  rw [hn3, hn4, hinner]
  linarith [two_cos_eleven_pi_div_twenty_eight_gt_half]

/-- `certConfig2Orig` does not belong to `YSet 5`. -/
theorem certConfig2Orig_not_mem_YSet : certConfig2Orig ∉ YSet 5 := fun h ↦
  certConfig2Orig_not_closerToOrigin_three_four (h.1.closerToOrigin (by decide))

/-- Repaired second certificate parameter pair:
`θ_1 = θ_2 = θ_3 = 5π / 12`, `θ_4 = 29π / 72` (forcing `θ_5 = 25π / 72`),
`t_1 = t_2 = t_3 = 11 / 10`, `t_4 = 3 / 4` (forcing `t_5 = 4000 / 3993`). -/
def repairedConfig2Params : (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  (![5 * Real.pi / 12, 5 * Real.pi / 12, 5 * Real.pi / 12, 29 * Real.pi / 72],
   ![11 / 10, 11 / 10, 11 / 10, 3 / 4])

/-- Definitional unfolding of `repairedConfig2Params`. -/
theorem repairedConfig2Params_def :
    repairedConfig2Params =
      (![5 * Real.pi / 12, 5 * Real.pi / 12, 5 * Real.pi / 12, 29 * Real.pi / 72],
       ![11 / 10, 11 / 10, 11 / 10, 3 / 4]) := rfl

/-- Repaired five-point certificate configuration in `ℝ²`. -/
def repairedConfig2 : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  paramTuple 0 1 repairedConfig2Params.1 repairedConfig2Params.2

/-- Definitional unfolding of `repairedConfig2`. -/
theorem repairedConfig2_def :
    repairedConfig2 = paramTuple 0 1 repairedConfig2Params.1 repairedConfig2Params.2 := rfl

/-- `repairedConfig2Params` lies inside `XQuadDomain 5 quadI_I_I_I_I`, and simultaneously
violates the mismatched Tao–Wu bound `t_4 ∈ (2 cos θ_5, 1 / (2 cos θ_5))`. -/
theorem repairedConfig2_mem_XQuadDomain :
    repairedConfig2Params ∈ XQuadDomain 5 quadI_I_I_I_I ∧
      repairedConfig2Params.2 3 < 2 * Real.cos (totalTheta (n := 5) repairedConfig2Params.1 4) := by
  have hpi := Real.pi_pos
  obtain ⟨h5l, h5u⟩ := two_cos_five_pi_div_twelve_bounds
  obtain ⟨h29l, h29u⟩ := two_cos_twenty_nine_pi_div_seventy_two_bounds
  obtain ⟨h25l, h25u⟩ := two_cos_twenty_five_pi_div_seventy_two_bounds
  have htot4 : totalTheta (n := 5) repairedConfig2Params.1 (4 : Fin 5) = 25 * Real.pi / 72 := by
    change totalTheta (n := 5) repairedConfig2Params.1 (Fin.last 4) = 25 * Real.pi / 72
    rw [totalTheta_last]
    simp [repairedConfig2Params_def, Fin.sum_univ_four]; ring
  have h1 : repairedConfig2Params.1 0 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) := by
    simp only [repairedConfig2Params_def, Matrix.cons_val_zero, Set.mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  have h2 : repairedConfig2Params.1 1 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) := by
    change (5 * Real.pi / 12 : ℝ) ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)
    exact ⟨by linarith, by linarith⟩
  have h3 : repairedConfig2Params.1 2 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) := by
    change (5 * Real.pi / 12 : ℝ) ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)
    exact ⟨by linarith, by linarith⟩
  have h4 : repairedConfig2Params.1 3 ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2) := by
    change (29 * Real.pi / 72 : ℝ) ∈ Set.Ioo (Real.pi / 3) (Real.pi / 2)
    exact ⟨by linarith, by linarith⟩
  have hsum : ∑ j : Fin 4, repairedConfig2Params.1 j = 119 * Real.pi / 72 := by
    simp [repairedConfig2Params_def, Fin.sum_univ_four]; ring
  have h5 : 2 * Real.pi - ∑ j : Fin 4, repairedConfig2Params.1 j ∈
      Set.Ioo (Real.pi / 3) (Real.pi / 2) := by
    rw [hsum]; exact ⟨by linarith, by linarith⟩
  have ht1 : repairedConfig2Params.2 0 ∈
      Set.Ioo (2 * Real.cos (repairedConfig2Params.1 0))
        (1 / (2 * Real.cos (repairedConfig2Params.1 0))) := by
    change (11 / 10 : ℝ) ∈ Set.Ioo (2 * Real.cos (5 * Real.pi / 12))
      (1 / (2 * Real.cos (5 * Real.pi / 12)))
    exact ⟨by linarith, (lt_div_iff₀ (by linarith)).mpr (by linarith)⟩
  have ht2 : repairedConfig2Params.2 1 ∈
      Set.Ioo (2 * Real.cos (repairedConfig2Params.1 1))
        (1 / (2 * Real.cos (repairedConfig2Params.1 1))) := by
    change (11 / 10 : ℝ) ∈ Set.Ioo (2 * Real.cos (5 * Real.pi / 12))
      (1 / (2 * Real.cos (5 * Real.pi / 12)))
    exact ⟨by linarith, (lt_div_iff₀ (by linarith)).mpr (by linarith)⟩
  have ht3 : repairedConfig2Params.2 2 ∈
      Set.Ioo (2 * Real.cos (repairedConfig2Params.1 2))
        (1 / (2 * Real.cos (repairedConfig2Params.1 2))) := by
    change (11 / 10 : ℝ) ∈ Set.Ioo (2 * Real.cos (5 * Real.pi / 12))
      (1 / (2 * Real.cos (5 * Real.pi / 12)))
    exact ⟨by linarith, (lt_div_iff₀ (by linarith)).mpr (by linarith)⟩
  have ht4 : repairedConfig2Params.2 3 ∈
      Set.Ioo (2 * Real.cos (repairedConfig2Params.1 3))
        (1 / (2 * Real.cos (repairedConfig2Params.1 3))) := by
    change (3 / 4 : ℝ) ∈ Set.Ioo (2 * Real.cos (29 * Real.pi / 72))
      (1 / (2 * Real.cos (29 * Real.pi / 72)))
    exact ⟨by linarith, (lt_div_iff₀ h29l).mpr (by linarith)⟩
  have ht5 : (∏ j : Fin 4, repairedConfig2Params.2 j)⁻¹ ∈
      Set.Ioo (2 * Real.cos (2 * Real.pi - ∑ j : Fin 4, repairedConfig2Params.1 j))
        (1 / (2 * Real.cos (2 * Real.pi - ∑ j : Fin 4, repairedConfig2Params.1 j))) := by
    have hprod : (∏ j : Fin 4, repairedConfig2Params.2 j)⁻¹ = 4000 / 3993 := by
      simp [repairedConfig2Params_def, Fin.prod_univ_four]; norm_num
    rw [hprod, hsum, show 2 * Real.pi - 119 * Real.pi / 72 = 25 * Real.pi / 72 by ring]
    exact ⟨by linarith, (lt_div_iff₀ (by linarith)).mpr (by linarith)⟩
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · fin_cases i
    · change totalTheta (n := 5) repairedConfig2Params.1 (Fin.castSucc 0) ∈ _ ∧
        0 < totalT (n := 5) repairedConfig2Params.2 (Fin.castSucc 0) ∧ _
      rw [totalTheta_castSucc, totalT_castSucc]
      exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by norm_num [repairedConfig2Params_def],
        fun _ ↦ ht1⟩
    · change totalTheta (n := 5) repairedConfig2Params.1 (Fin.castSucc 1) ∈ _ ∧
        0 < totalT (n := 5) repairedConfig2Params.2 (Fin.castSucc 1) ∧ _
      rw [totalTheta_castSucc, totalT_castSucc]
      exact ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, by norm_num [repairedConfig2Params_def],
        fun _ ↦ ht2⟩
    · change totalTheta (n := 5) repairedConfig2Params.1 (Fin.castSucc 2) ∈ _ ∧
        0 < totalT (n := 5) repairedConfig2Params.2 (Fin.castSucc 2) ∧ _
      rw [totalTheta_castSucc, totalT_castSucc]
      exact ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, by norm_num [repairedConfig2Params_def],
        fun _ ↦ ht3⟩
    · change totalTheta (n := 5) repairedConfig2Params.1 (Fin.castSucc 3) ∈ _ ∧
        0 < totalT (n := 5) repairedConfig2Params.2 (Fin.castSucc 3) ∧ _
      rw [totalTheta_castSucc, totalT_castSucc]
      exact ⟨⟨by linarith [h4.1], by linarith [h4.2]⟩, by norm_num [repairedConfig2Params_def],
        fun _ ↦ ht4⟩
    · change totalTheta (n := 5) repairedConfig2Params.1 (Fin.last 4) ∈ _ ∧
        0 < totalT (n := 5) repairedConfig2Params.2 (Fin.last 4) ∧ _
      rw [totalTheta_last, totalT_last]
      have hpos5 : 0 < (∏ j : Fin 4, repairedConfig2Params.2 j)⁻¹ := by
        simp [repairedConfig2Params_def, Fin.prod_univ_four]
      exact ⟨⟨by linarith [h5.1], by linarith [h5.2]⟩, hpos5, fun _ ↦ ht5⟩
  · fin_cases i
    · change Quadrant.I.mem (totalTheta (n := 5) repairedConfig2Params.1 (Fin.castSucc 0))
      rw [Quadrant.mem_I, totalTheta_castSucc]; exact ⟨by linarith [h1.1], h1.2⟩
    · change Quadrant.I.mem (totalTheta (n := 5) repairedConfig2Params.1 (Fin.castSucc 1))
      rw [Quadrant.mem_I, totalTheta_castSucc]; exact ⟨by linarith [h2.1], h2.2⟩
    · change Quadrant.I.mem (totalTheta (n := 5) repairedConfig2Params.1 (Fin.castSucc 2))
      rw [Quadrant.mem_I, totalTheta_castSucc]; exact ⟨by linarith [h3.1], h3.2⟩
    · change Quadrant.I.mem (totalTheta (n := 5) repairedConfig2Params.1 (Fin.castSucc 3))
      rw [Quadrant.mem_I, totalTheta_castSucc]; exact ⟨by linarith [h4.1], h4.2⟩
    · change Quadrant.I.mem (totalTheta (n := 5) repairedConfig2Params.1 (Fin.last 4))
      rw [Quadrant.mem_I, totalTheta_last]; exact ⟨by linarith [h5.1], h5.2⟩
  · rw [htot4]
    change (3 / 4 : ℝ) < 2 * Real.cos (25 * Real.pi / 72)
    exact h25l

/-- Every point of `repairedConfig2` snipes the origin in counterclockwise order
(`repairedConfig2 ∈ YSet 5`). -/
theorem repairedConfig2_mem_YSet : repairedConfig2 ∈ YSet 5 := by
  have hp : ((0, repairedConfig2Params.1), (1, repairedConfig2Params.2)) ∈ XDomain 5 :=
    ⟨⟨le_rfl, by positivity⟩, zero_lt_one, repairedConfig2_mem_XQuadDomain.1.1⟩
  exact paramTuple_bijOn_XDomain_YSet (by decide) |>.mapsTo hp

end Certificate2

/-! ### Section 4: Section 4 Inversion Change of Variables and `n = 5` Analytic Separation Bound -/

section Section4Verification

/-- **Inversion substitution `u = 1 / t` on `(1, b)`** (`main.tex`, line 648):
for `1 < b` and continuous `f`,
`∫ t in Set.Ioo 1 b, f t = ∫ u in Set.Ioo b⁻¹ 1, u⁻¹ ^ 2 * f u⁻¹`. -/
theorem integral_Ioo_inv_sq_change {b : ℝ} (hb : 1 < b) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ t in Set.Ioo 1 b, f t = ∫ u in Set.Ioo b⁻¹ 1, u⁻¹ ^ 2 * f u⁻¹ := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hbinv : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hb.le,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hbinv.le]
  have hne : ∀ u ∈ Set.uIcc b⁻¹ 1, u ≠ 0 := fun u hu ↦ by
    rw [Set.uIcc_of_le hbinv.le] at hu
    exact ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hb0) hu.1)
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (fun u hu ↦ hasDerivAt_inv (hne u hu))
    (((continuousOn_id.pow 2).inv₀ (fun u hu ↦ pow_ne_zero 2 (hne u hu))).neg) hf
  simp only [Function.comp_apply, inv_inv, inv_one, mul_neg] at hsub
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm 1 b] at hsub
  have hsub' := neg_inj.mp hsub
  refine Eq.trans hsub'.symm ?_
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  ring

/-- **Analytic upper bound on `c_5`** using `five_snipers_area_lower_bound` from
`WedgeLowerBound.lean` and the `5! = 120` counterclockwise permutation count:
`c_5 ≤ 120⁻¹ * (π / (π / 3 + √3 / 2)) ^ 5 < 1 / 9`. -/
theorem cCoeff_five_le_bound :
    cCoeff 5 ≤ (120 : ℝ)⁻¹ * (Real.pi / (Real.pi / 3 + Real.sqrt 3 / 2)) ^ 5 ∧
      cCoeff 5 < 1 / 9 := by
  let α : ℝ := Real.pi / 3 + Real.sqrt 3 / 2
  have hα_pos : 0 < α := by positivity
  have hπ := Real.pi_pos
  have h3l := sqrt_three_bounds.1
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hα_gt : 3 / 5 < α := by
    dsimp [α]
    have h1 : 15 * Real.sqrt 3 > 8 * Real.pi := by nlinarith
    nlinarith
  have hratio_lt : Real.pi / α < 5 / 3 := by
    rw [div_lt_div_iff₀ hα_pos (by norm_num : (0 : ℝ) < 3)]
    dsimp [α]
    nlinarith
  let g : (Fin 5 → EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun r ↦ Real.exp (-α * ∑ i : Fin 5, ‖r i‖ ^ 2)
  have hg_nonneg (r : Fin 5 → EuclideanSpace ℝ (Fin 2)) : 0 ≤ g r := Real.exp_nonneg _
  have hg_perm (σ : Equiv.Perm (Fin 5)) (r : Fin 5 → EuclideanSpace ℝ (Fin 2)) :
      g (r ∘ σ) = g r := by
    dsimp [g]; congr 2; exact Equiv.sum_comp σ (fun i : Fin 5 ↦ ‖r i‖ ^ 2)
  have hg_int_single : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-α * ‖x‖ ^ 2)) := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding]
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-α * ‖x‖ ^ 2)) ∘
        WithLp.toLp 2 = fun v : Fin 2 → ℝ ↦ ∏ j : Fin 2, Real.exp (-α * v j ^ 2) := by
      ext v; simp only [Function.comp_apply]
      have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : Fin 2, v j ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm, Finset.mul_sum, Real.exp_sum]
    rw [heq, MeasureTheory.volume_pi]
    exact Integrable.fintype_prod (f := fun _ (t : ℝ) ↦ Real.exp (-α * t ^ 2))
      (fun _ ↦ integrable_exp_neg_mul_sq hα_pos)
  have hg_int_val :
      (∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-α * ‖x‖ ^ 2)) = Real.pi / α := by
    have h1 : ∫ t : ℝ, Real.exp (-α * t ^ 2) = Real.sqrt (Real.pi / α) :=
      integral_gaussian α
    have h2 := (PiLp.volume_preserving_toLp (Fin 2)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-α * ‖x‖ ^ 2)) Set.univ
    simp only [Set.preimage_univ, MeasureTheory.setIntegral_univ] at h2
    rw [← h2]
    have heq : (fun v : Fin 2 → ℝ ↦ Real.exp (-α * ‖WithLp.toLp 2 v‖ ^ 2)) =
        fun v : Fin 2 → ℝ ↦ ∏ j : Fin 2, Real.exp (-α * v j ^ 2) := by
      ext v
      have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : Fin 2, v j ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm, Finset.mul_sum, Real.exp_sum]
    rw [heq, MeasureTheory.volume_pi,
      MeasureTheory.integral_fintype_prod_eq_prod (f := fun _ (t : ℝ) ↦ Real.exp (-α * t ^ 2)),
      Fin.prod_univ_two, h1, Real.mul_self_sqrt (div_nonneg hπ.le hα_pos.le)]
  have hg_int : Integrable g := by
    have heq : g = fun r : Fin 5 → EuclideanSpace ℝ (Fin 2) ↦
        ∏ i : Fin 5, Real.exp (-α * ‖r i‖ ^ 2) := by
      ext r; dsimp [g]; rw [← Real.exp_sum, Finset.mul_sum]
    rw [heq, MeasureTheory.volume_pi]
    exact Integrable.fintype_prod (f := fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦
      Real.exp (-α * ‖x‖ ^ 2)) (fun _ ↦ hg_int_single)
  have hg_total : (∫ r : Fin 5 → EuclideanSpace ℝ (Fin 2), g r) = (Real.pi / α) ^ 5 := by
    have heq : g = fun r : Fin 5 → EuclideanSpace ℝ (Fin 2) ↦
        ∏ i : Fin 5, Real.exp (-α * ‖r i‖ ^ 2) := by
      ext r; dsimp [g]; rw [← Real.exp_sum, Finset.mul_sum]
    rw [heq, MeasureTheory.volume_pi,
      MeasureTheory.integral_fintype_prod_eq_prod (f := fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦
        Real.exp (-α * ‖x‖ ^ 2)), Finset.prod_const, Finset.card_fin, hg_int_val]
  let S : Finset (Equiv.Perm (Fin 5)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin 5) ↦ σ 0 = 0
  have hS_card : S.card = 24 := by decide
  have hdisj : Set.PairwiseDisjoint (↑S : Set (Equiv.Perm (Fin 5)))
      (fun σ ↦ (fun r : Fin 5 → EuclideanSpace ℝ (Fin 2) ↦ r ∘ σ) ⁻¹' YSet 5) := by
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]; intro r hr₁ hr₂
    apply hne
    let f : Fin 5 → ℝ := fun i ↦
      let a0 := arg02pi (r 0); let ai := arg02pi (r i)
      if ai < a0 then ai + 2 * Real.pi else ai
    have h01 : σ₁ 0 = 0 := (Finset.mem_filter.mp hσ₁).2
    have h02 : σ₂ 0 = 0 := (Finset.mem_filter.mp hσ₂).2
    have hmono1 : StrictMono (f ∘ σ₁) := by
      intro i j hij
      have hm := hr₁.2 (by decide : 0 < 5) hij
      dsimp only [Function.comp_apply, f] at hm ⊢
      have h0' : arg02pi (r (σ₁ ⟨0, by decide⟩)) = arg02pi (r 0) := by
        change arg02pi (r (σ₁ 0)) = arg02pi (r 0); rw [h01]
      rw [h0'] at hm
      exact hm
    have hmono2 : StrictMono (f ∘ σ₂) := by
      intro i j hij
      have hm := hr₂.2 (by decide : 0 < 5) hij
      dsimp only [Function.comp_apply, f] at hm ⊢
      have h0' : arg02pi (r (σ₂ ⟨0, by decide⟩)) = arg02pi (r 0) := by
        change arg02pi (r (σ₂ 0)) = arg02pi (r 0); rw [h02]
      rw [h0'] at hm
      exact hm
    have hfinj : Function.Injective f := fun a b hab ↦ by
      have h1 := hmono1.injective (a₁ := σ₁.symm a) (a₂ := σ₁.symm b)
        (by simp only [Function.comp_apply, Equiv.apply_symm_apply, hab])
      simpa using congrArg σ₁ h1
    have hind : ∀ k (hk : k < 5), σ₁ ⟨k, hk⟩ = σ₂ ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        let i : Fin 5 := ⟨k, hk⟩
        let j₁ : Fin 5 := σ₂.symm (σ₁ i)
        let j₂ : Fin 5 := σ₁.symm (σ₂ i)
        have hij1 : i ≤ j₁ := by
          by_contra hlt; push Not at hlt
          have hprev := ih j₁.1 hlt (j₁.2.trans_eq rfl)
          have heq1 : σ₂ j₁ = σ₁ i := Equiv.apply_symm_apply σ₂ (σ₁ i)
          have heq2 : σ₁ j₁ = σ₁ i := hprev.trans heq1
          exact ne_of_lt hlt (σ₁.injective heq2)
        have hij2 : i ≤ j₂ := by
          by_contra hlt; push Not at hlt
          have hprev := ih j₂.1 hlt (j₂.2.trans_eq rfl)
          have heq1 : σ₁ j₂ = σ₂ i := Equiv.apply_symm_apply σ₁ (σ₂ i)
          have heq2 : σ₂ j₂ = σ₂ i := hprev.symm.trans heq1
          exact ne_of_lt hlt (σ₂.injective heq2)
        have hle1 : f (σ₂ i) ≤ f (σ₁ i) := by
          have := hmono2.monotone hij1
          simpa [Function.comp_apply, j₁] using this
        have hle2 : f (σ₁ i) ≤ f (σ₂ i) := by
          have := hmono1.monotone hij2
          simpa [Function.comp_apply, j₂] using this
        exact hfinj (le_antisymm hle2 hle1)
    ext i
    exact congrArg Fin.val (hind i.1 i.2)
  have hpiece (σ : Equiv.Perm (Fin 5)) :
      ∫ r in (fun r : Fin 5 → EuclideanSpace ℝ (Fin 2) ↦ r ∘ σ) ⁻¹' YSet 5, g r =
        ∫ r in YSet 5, g r := by
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 5 ↦ EuclideanSpace ℝ (Fin 2)) σ.symm
    have hmp : MeasurePreserving e volume volume :=
      measurePreserving_piCongrLeft (fun _ : Fin 5 ↦ (volume : Measure
        (EuclideanSpace ℝ (Fin 2)))) σ.symm
    have he_apply (r : Fin 5 → EuclideanSpace ℝ (Fin 2)) : e r = r ∘ σ := by
      ext i; simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]
    have hpre : e ⁻¹' YSet 5 =
        (fun r : Fin 5 → EuclideanSpace ℝ (Fin 2) ↦ r ∘ σ) ⁻¹' YSet 5 := by
      ext r; simp [he_apply]
    have hmp_eq := hmp.setIntegral_preimage_emb e.measurableEmbedding g (YSet 5)
    rw [← hmp_eq, hpre]
    refine setIntegral_congr_fun ((measurableSet_YSet 5).preimage
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i))) fun r _ ↦ ?_
    rw [he_apply, hg_perm σ r]
  have hsum_le : (24 : ℝ) * ∫ r in YSet 5, g r ≤ (Real.pi / α) ^ 5 := by
    calc (24 : ℝ) * ∫ r in YSet 5, g r
        = ∑ _σ ∈ S, ∫ r in YSet 5, g r := by
            rw [Finset.sum_const, hS_card, nsmul_eq_mul]; norm_num
      _ = ∑ σ ∈ S, ∫ r in (fun r : Fin 5 → EuclideanSpace ℝ (Fin 2) ↦ r ∘ σ) ⁻¹' YSet 5, g r :=
            Finset.sum_congr rfl fun σ _ ↦ (hpiece σ).symm
      _ = ∫ r in ⋃ σ ∈ S, (fun r : Fin 5 → EuclideanSpace ℝ (Fin 2) ↦ r ∘ σ) ⁻¹' YSet 5, g r := by
            rw [integral_biUnion_finset S (fun σ _ ↦ (measurableSet_YSet 5).preimage
              (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i))) hdisj
              (fun _ _ ↦ hg_int.integrableOn)]
      _ ≤ ∫ r : Fin 5 → EuclideanSpace ℝ (Fin 2), g r :=
            setIntegral_le_integral hg_int (.of_forall hg_nonneg)
      _ = (Real.pi / α) ^ 5 := hg_total
  have hY_le : ∫ r in YSet 5, Real.exp (-sniperDiskVol r) ≤ ∫ r in YSet 5, g r := by
    let c : ℝ := Real.pi / 5
    have hc : 0 < c := by positivity
    have hbound_single :
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-c * ‖x‖ ^ 2)) := by
      rw [← (PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding]
      have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-c * ‖x‖ ^ 2)) ∘
          WithLp.toLp 2 = fun v : Fin 2 → ℝ ↦ ∏ j : Fin 2, Real.exp (-c * v j ^ 2) := by
        ext v; simp only [Function.comp_apply]
        have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = ∑ j : Fin 2, v j ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          simp [Real.norm_eq_abs, sq_abs]
        rw [hnorm, Finset.mul_sum, Real.exp_sum]
      rw [heq, MeasureTheory.volume_pi]
      exact Integrable.fintype_prod (f := fun _ (t : ℝ) ↦ Real.exp (-c * t ^ 2))
        (fun _ ↦ integrable_exp_neg_mul_sq hc)
    have hbound_int : Integrable (fun r : Fin 5 → EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-c * ∑ i : Fin 5, ‖r i‖ ^ 2)) := by
      have heq : (fun r : Fin 5 → EuclideanSpace ℝ (Fin 2) ↦
          Real.exp (-c * ∑ i : Fin 5, ‖r i‖ ^ 2)) =
          fun r : Fin 5 → EuclideanSpace ℝ (Fin 2) ↦ ∏ i : Fin 5, Real.exp (-c * ‖r i‖ ^ 2) := by
        ext r; rw [← Real.exp_sum, Finset.mul_sum]
      rw [heq, MeasureTheory.volume_pi]
      exact Integrable.fintype_prod (f := fun _ (x : EuclideanSpace ℝ (Fin 2)) ↦
        Real.exp (-c * ‖x‖ ^ 2)) (fun _ ↦ hbound_single)
    refine setIntegral_mono_on ?_ hg_int.integrableOn (measurableSet_YSet 5) fun r hr ↦ ?_
    · refine hbound_int.integrableOn.mono' ((Measurable.exp
          ((measurable_sniperDiskVol 5).neg)).aestronglyMeasurable) (.of_forall fun r ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.mpr
      have hle_i (i : Fin 5) : Real.pi * ‖r i‖ ^ 2 ≤ sniperDiskVol r := by
        have hfin : (volume : Measure (EuclideanSpace ℝ (Fin 2)))
            (⋃ k : Fin 5, Metric.closedBall (r k) ‖r k‖) ≠ ∞ :=
          (isCompact_iUnion fun k ↦ isCompact_closedBall (r k) ‖r k‖).measure_lt_top.ne
        have hball : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
            (Metric.closedBall (r i) ‖r i‖) = Real.pi * ‖r i‖ ^ 2 := by
          rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
            ENNReal.toReal_pow, ENNReal.toReal_ofReal (norm_nonneg _),
            ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]
        rw [sniperDiskVol_def, ← hball]
        exact measureReal_mono
          (Set.subset_iUnion (fun k : Fin 5 ↦ Metric.closedBall (r k) ‖r k‖) i) hfin
      have hsum : Real.pi * ∑ i : Fin 5, ‖r i‖ ^ 2 ≤ (5 : ℝ) * sniperDiskVol r := by
        rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun i _ ↦ hle_i i).trans_eq (by simp)
      have hlow : c * ∑ i : Fin 5, ‖r i‖ ^ 2 ≤ sniperDiskVol r := by
        dsimp only [c]; linarith
      linarith
    · apply Real.exp_le_exp.mpr
      have hvol : α * ∑ i : Fin 5, ‖r i‖ ^ 2 ≤ sniperDiskVol r :=
        five_snipers_area_lower_bound r (fun i ↦ norm_pos_iff.mpr (hr.1.ne_zero i))
          (fun _ _ hij ↦ hr.1.max_norm_lt_dist hij)
      linarith
  have hc5_le : cCoeff 5 ≤ (120 : ℝ)⁻¹ * (Real.pi / α) ^ 5 := by
    rw [cCoeff_eq_counterclockwise_integral (by decide : 1 ≤ 5)]
    have hY_nonneg : 0 ≤ ∫ r in YSet 5, Real.exp (-sniperDiskVol r) :=
      setIntegral_nonneg (measurableSet_YSet 5) fun _ _ ↦ Real.exp_nonneg _
    have h1 : ∫ r in YSet 5, Real.exp (-sniperDiskVol r) ≤ (24 : ℝ)⁻¹ * (Real.pi / α) ^ 5 := by
      linarith
    have h2 : ((5 : ℕ) : ℝ)⁻¹ * ∫ r in YSet 5, Real.exp (-sniperDiskVol r) ≤
        ((5 : ℕ) : ℝ)⁻¹ * ((24 : ℝ)⁻¹ * (Real.pi / α) ^ 5) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h120 : ((5 : ℕ) : ℝ)⁻¹ * ((24 : ℝ)⁻¹ * (Real.pi / α) ^ 5) =
        (120 : ℝ)⁻¹ * (Real.pi / α) ^ 5 := by norm_num; ring
    linarith
  have hpow_lt : (Real.pi / α) ^ 5 < (5 / 3 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ hratio_lt (div_nonneg hπ.le hα_pos.le) (by decide)
  have hnum : (120 : ℝ)⁻¹ * (5 / 3 : ℝ) ^ 5 < 1 / 9 := by norm_num
  exact ⟨hc5_le, lt_of_le_of_lt hc5_le (by linarith)⟩

/-- **Separation bound for `∫(I, I, I, I, II)`** (Table 3, `main.tex` line 949):
`0 ≤ quadIntegral 5 quadI_I_I_I_II` and `quadIntegral 5 quadI_I_I_I_II < 1 / 45`. -/
theorem quadIntegral_five_I_I_I_I_II_le :
    0 ≤ quadIntegral 5 quadI_I_I_I_II ∧ quadIntegral 5 quadI_I_I_I_II < 1 / 45 := by
  refine ⟨quadIntegral_nonneg (by decide) quadI_I_I_I_II, ?_⟩
  have h1 := quadIntegral_nonneg (by decide) quadI_I_I_I_I
  have h2 := cCoeff_five_eq
  have h3 := cCoeff_five_le_bound.2
  linarith

end Section4Verification

end

end Papers.arxiv_2409_06068
