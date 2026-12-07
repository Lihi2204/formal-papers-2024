module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirasek, Martin Horak, Emma La Malfa
   Ribolla, Chiara Bonvissuto, "Shear-flexible geometrically exact beam element based on finite
   differences", arXiv:2410.04915 (v3), https://arxiv.org/abs/2410.04915v3, DOI:
   https://doi.org/10.1016/j.cma.2024.117671. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04915.ReissnerBuckling
public import Papers.arxiv_2410_04915.ReissnerFiniteDiff

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reissner Tensile Bifurcations, Eigenmodes, and Exact Post-Critical Response

Analytical and discrete theory of tensile bifurcations, critical strains, eigenmodes, and exact
nonlinear post-critical response in planar Reissner bars under standard Lean axioms for Milan
Jirásek, Martin Horák, Emma La Malfa Ribolla, and Chiara Bonvissuto, *Shear-flexible geometrically
exact beam element based on finite differences* (`arXiv:2410.04915v3`, Sections 5.3–5.4 and
Appendix C.2.3).

## Main declarations (`namespace Papers.arxiv_2410_04915`)

* **Cantilever & simply supported**: `reissnerTensileLoadCantilever`, `reissnerTensileStrain`,
  `simplySupportedTensileStrain`, `simplySupportedTensileStrain_values`,
  `reissnerTensileStrain_gt_and_tendsto`, `reissnerTensileLoadCantilever_root_and_strain`,
  `reissnerCantileverTensile_isLeast`, `reissnerSimplySupportedTensile_isLeast`,
  `reissnerFD_simplySupported_tensile_nullmode`.
* **Double-clamped transcendental root**: `doubleClampedTensileArg`, `doubleClampedTensileF`,
  `doubleClampedPole1`, `doubleClampedTensile_dimless_iff`, `doubleClampedPole1_and_arg_special`,
  `doubleClampedTensileF_strictMonoOn_below_pole`, `doubleClampedTensileF_pos_below_pole`,
  `doubleClampedTensileF_strictMonoOn_above_pole`,
  `doubleClampedTensileF_tendsto_pole_right_and_end_pos`, `doubleClampedTensileStrain`,
  `doubleClampedTensileStrain_spec`, `reissnerClampedClampedTensile_isLeast`.
* **Eigenmodes & counterexamples**: `cantileverTensilePhi`, `cantileverTensileZs`,
  `printedCantileverTensileZs`, `cantileverTensileEigenmode_solves`,
  `cantileverTensile_benchmark_ratio`, `printedCantileverTensileZs_not_solution`,
  `simplySupportedTensileEigenmode_solves`, `doubleClampedNormCoord`, `doubleClampedTensileKappa`,
  `printedDoubleClampedKappa`, `doubleClampedTensilePhi`, `doubleClampedTensileZs`,
  `printedDoubleClampedZs`, `doubleClampedTensileEigenmode_solves`,
  `printedDoubleClampedZs_violates_right_bc`.

## Formalization Notes

* **Appendix C.2.3, line 3490 (`arXiv:2410.04915v3`)**: The printed radical
  `√(1 + (1 - Γ) π^2 / (Γ s^2)) - 1` in `δz_s(ξ)` omits the factor `4`; integrating
  `δz_s' = -(1 + β P) δφ` yields `cantileverTensileZs` and the `33.3` ratio on lines 3508–3512
  (`cantileverTensile_benchmark_ratio`), while `printedCantileverTensileZs_not_solution` refutes the
  printed formula.
* **Appendix C.2.3, lines 3532 & 3541 (`arXiv:2410.04915v3`)**: Under
  `s = L_b / i_y` with `L_b = L / 2` (lines 3434 & 3479), the auxiliary parameter is
  `doubleClampedTensileKappa` (factor `s`, vs. `s / 2` at line 3541) and the trigonometric
  coefficient in `δz_s(ξ̃)` is `κ / (2 s^2 ε_{Rt}^{(dc)})` (`doubleClampedTensileZs`, vs.
  `2 κ / (s^2 ε_{Rt}^{(dc)})` at line 3532); `printedDoubleClampedZs_violates_right_bc` fails
  `δz_s(L) = 0`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2410_04915

open Set Filter Topology
open Real (cos sin tan sqrt)

local notation:max "I0" => Icc (0 : ℝ)
local notation:max "∂[" L "](" f ")" => derivWithin f (Icc (0 : ℝ) L)

private lemma c2_to_c1 {s : Set ℝ} {g : ℝ → ℝ} (h : ContDiffOn ℝ 2 g s) : ContDiffOn ℝ 1 g s :=
  h.of_le (by norm_num)

private lemma eq_of_sq_eq_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : a ^ 2 = b ^ 2) :
    a = b := by
  have h0 : (a - b) * (a + b) = 0 := by linear_combination h
  linarith [(mul_eq_zero.mp h0).resolve_right (by linarith)]

private lemma subcritical_nontrivial_absurd {S : SectionStiffness} (hS : S.IsPositive)
    (hΓ1 : S.stiffnessRatio < 1) {L P δZab δMab : ℝ} (hL : 0 < L)
    (hP_neg : P < 0) (hP_gt : -(1 / S.reissnerBeta) < P)
    {δxs δzs δφ : ℝ → ℝ} (hx : DifferentiableOn ℝ δxs (I0 L))
    (hz : DifferentiableOn ℝ δzs (I0 L)) (hφ : ContDiffOn ℝ 2 δφ (I0 L))
    (hlin : ReissnerLinearizedODE S L P δZab δMab δxs δzs δφ)
    (hbc : LinearClampedFreeBC L P δZab δMab δxs δzs δφ ∨
      LinearSimplySupportedBC L δZab δMab δxs δzs ∨ LinearClampedClampedBC L δxs δzs δφ)
    (hnt : ∃ ξ ∈ I0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) : False := by
  have hβ := (S.reissnerBeta_pos_iff_stiffnessRatio_lt_one hS).mpr hΓ1
  have hmul : -1 < S.reissnerBeta * P := by
    have := mul_lt_mul_of_pos_left hP_gt hβ; rwa [mul_neg, mul_one_div_cancel hβ.ne'] at this
  have htriv := reissnerHyperbolic_trivial_of_bcs hS hL
    (mul_neg_of_pos_of_neg (by linarith) hP_neg) hx hz hφ hlin hbc
  rcases hnt with ⟨ξ, hξ, h1 | h2 | h3⟩ <;>
    first | exact h1 (htriv ξ hξ).1 | exact h2 (htriv ξ hξ).2.1 | exact h3 (htriv ξ hξ).2.2

private lemma degenerate_cf_cc_nontrivial_absurd {S : SectionStiffness} (hS : S.IsPositive)
    (hΓ1 : S.stiffnessRatio < 1) {L P δZab δMab : ℝ} (hL : 0 < L)
    (hP_eq : P = -(1 / S.reissnerBeta)) {δxs δzs δφ : ℝ → ℝ}
    (hx : DifferentiableOn ℝ δxs (I0 L)) (hz : DifferentiableOn ℝ δzs (I0 L))
    (hφ : ContDiffOn ℝ 2 δφ (I0 L))
    (hlin : ReissnerLinearizedODE S L P δZab δMab δxs δzs δφ)
    (hbc : LinearClampedFreeBC L P δZab δMab δxs δzs δφ ∨ LinearClampedClampedBC L δxs δzs δφ)
    (hnt : ∃ ξ ∈ I0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) : False := by
  have hβ := (S.reissnerBeta_pos_iff_stiffnessRatio_lt_one hS).mpr hΓ1
  have hdeg : 1 + S.reissnerBeta * P = 0 := by rw [hP_eq]; field_simp [hβ.ne']; ring
  have htriv := (reissnerDegenerate_solutions hS hL hdeg).2.1 δZab δMab δxs δzs δφ hx hz
    ((c2_to_c1 hφ).differentiableOn (by simp)) hlin hbc
  rcases hnt with ⟨ξ, hξ, h1 | h2 | h3⟩ <;>
    first | exact h1 (htriv ξ hξ).1 | exact h2 (htriv ξ hξ).2.1 | exact h3 (htriv ξ hξ).2.2

/-! ### 1. Cantilever & Simply Supported Tensile Critical Loads, Strains, and Discrete Nullmode -/

/-- Critical tensile load magnitude `|P_{Rt}| = (1 + √(1 + 4 P_E(2 L) β)) / (2 β)` of a cantilever
Reissner bar of length `L` with `Γ < 1` (`β > 0`). -/
def reissnerTensileLoadCantilever (S : SectionStiffness) (L : ℝ) : ℝ :=
  (1 + sqrt (1 + 4 * eulerBucklingLoad S.bending (2 * L) * S.reissnerBeta)) / (2 * S.reissnerBeta)
theorem reissnerTensileLoadCantilever_def (S : SectionStiffness) (L : ℝ) :
    reissnerTensileLoadCantilever S L = (1 + sqrt (1 + 4 * eulerBucklingLoad S.bending (2 * L) *
      S.reissnerBeta)) / (2 * S.reissnerBeta) := rfl

/-- Dimensionless critical tensile strain
`ε_{Rt}(Γ, s) = (Γ / (2 (1 - Γ))) (1 + √(1 + 4 (1 - Γ) π^2 / (Γ s^2)))` of a cantilever bar. -/
def reissnerTensileStrain (Γ s : ℝ) : ℝ :=
  (Γ / (2 * (1 - Γ))) * (1 + sqrt (1 + 4 * (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2)))
theorem reissnerTensileStrain_def (Γ s : ℝ) : reissnerTensileStrain Γ s =
    (Γ / (2 * (1 - Γ))) * (1 + sqrt (1 + 4 * (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2))) := rfl

/-- Slenderness-independent critical tensile strain `ε_{Rt}^{(ss)}(Γ) = Γ / (1 - Γ)` of a simply
supported Reissner bar. -/
def simplySupportedTensileStrain (Γ : ℝ) : ℝ := Γ / (1 - Γ)
theorem simplySupportedTensileStrain_def (Γ : ℝ) :
    simplySupportedTensileStrain Γ = Γ / (1 - Γ) := rfl

/-- Benchmark values `1 / 2`, `1 / 9`, `1 / 99` of `simplySupportedTensileStrain` at
`Γ = 1 / 3, 1 / 10, 1 / 100`, together with `ε_{Rt}^{(ss)} = GA_s / (EA - GA_s)` and
`EA ε_{Rt}^{(ss)} = 1 / β`. -/
theorem simplySupportedTensileStrain_values {S : SectionStiffness} (hS : S.IsPositive)
    (hΓ : S.stiffnessRatio ≠ 1) :
    simplySupportedTensileStrain (1 / 3) = 1 / 2 ∧
      simplySupportedTensileStrain (1 / 10) = 1 / 9 ∧
      simplySupportedTensileStrain (1 / 100) = 1 / 99 ∧
      simplySupportedTensileStrain S.stiffnessRatio = S.shear / (S.axial - S.shear) ∧
      S.axial * simplySupportedTensileStrain S.stiffnessRatio = 1 / S.reissnerBeta := by
  have hEA0 := S.axial_ne_zero hS; have hGA0 := S.shear_ne_zero hS
  have h1Γ : 1 - S.stiffnessRatio ≠ 0 := sub_ne_zero.mpr hΓ.symm
  have hsub0 : S.axial - S.shear ≠ 0 :=
    fun h0 ↦ hΓ <| (S.stiffnessRatio_eq_one_iff hS).mpr (sub_eq_zero.mp h0).symm
  refine ⟨by norm_num [simplySupportedTensileStrain_def],
    by norm_num [simplySupportedTensileStrain_def],
    by norm_num [simplySupportedTensileStrain_def],
    by rw [simplySupportedTensileStrain_def, S.stiffnessRatio_def]; field_simp [hEA0, hsub0],
    by rw [simplySupportedTensileStrain_def, S.reissnerBeta_eq_div_stiffnessRatio hEA0 hGA0]
       field_simp [hEA0, S.stiffnessRatio_ne_zero hS, h1Γ]⟩

/-- For `0 < Γ < 1`, `reissnerTensileStrain Γ s` strictly exceeds `Γ / (1 - Γ)` for every `0 < s`
and converges to `Γ / (1 - Γ)` as `s → ∞`. -/
theorem reissnerTensileStrain_gt_and_tendsto {Γ : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ < 1) :
    (∀ {s : ℝ}, 0 < s → simplySupportedTensileStrain Γ < reissnerTensileStrain Γ s) ∧
      Tendsto (reissnerTensileStrain Γ) atTop (𝓝 (simplySupportedTensileStrain Γ)) := by
  have h1Γ : 0 < 1 - Γ := sub_pos.mpr hΓ1
  have hc : 0 < Γ / (2 * (1 - Γ)) := div_pos hΓ0 (by positivity)
  refine ⟨fun {s} hs ↦ ?_, ?_⟩
  · have hrad : 1 < sqrt (1 + 4 * (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2)) := by
      rw [Real.lt_sqrt zero_le_one]
      linarith [show 0 < 4 * (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2) by positivity]
    rw [simplySupportedTensileStrain_def, reissnerTensileStrain_def,
      show Γ / (1 - Γ) = (Γ / (2 * (1 - Γ))) * 2 by field_simp [h1Γ.ne']]; nlinarith
  · set A := 4 * (1 - Γ) * Real.pi ^ 2 / Γ
    have h0 : Tendsto (fun s : ℝ ↦ A * (s⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul A
    have h1 : Tendsto (fun s : ℝ ↦ (Γ / (2 * (1 - Γ))) * (1 + sqrt (1 + A * (s⁻¹) ^ 2)))
        atTop (𝓝 ((Γ / (2 * (1 - Γ))) * (1 + sqrt (1 + 0)))) :=
      (((tendsto_const_nhds.add h0).sqrt).const_add 1).const_mul _
    rw [show (Γ / (2 * (1 - Γ))) * (1 + sqrt (1 + 0)) = simplySupportedTensileStrain Γ by
      rw [simplySupportedTensileStrain_def, add_zero, Real.sqrt_one]; field_simp [h1Γ.ne']; ring]
      at h1
    exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ by
      dsimp only [A]; rw [reissnerTensileStrain_def]; congr 3; field_simp [hΓ0.ne', hs.ne'])

/-- For `S.IsPositive`, `Γ < 1`, and `0 < L`, `reissnerTensileLoadCantilever S L` is positive,
equals `EA · reissnerTensileStrain Γ (S.slenderness (2 L))`, and `-reissnerTensileLoadCantilever`
is the unique negative root of `(1 + β P) P = P_E(2 L)`. -/
theorem reissnerTensileLoadCantilever_root_and_strain {S : SectionStiffness} (hS : S.IsPositive)
    (hΓ1 : S.stiffnessRatio < 1) {L : ℝ} (hL : 0 < L) :
    let P_Rt := reissnerTensileLoadCantilever S L
    0 < P_Rt ∧
      P_Rt = S.axial * reissnerTensileStrain S.stiffnessRatio (S.slenderness (2 * L)) ∧
      ∀ P : ℝ, (P < 0 ∧ (1 + S.reissnerBeta * P) * P = eulerBucklingLoad S.bending (2 * L)) ↔
        P = -P_Rt := by
  intro P_Rt; have hEA := S.axial_pos hS; have hGA := S.shear_pos hS; have hEI := S.bending_pos hS
  have hβ := (S.reissnerBeta_pos_iff_stiffnessRatio_lt_one hS).mpr hΓ1
  have h2L : 0 < 2 * L := by positivity
  set PE := eulerBucklingLoad S.bending (2 * L); have hPE := eulerBucklingLoad_pos hEI h2L
  set d := sqrt (1 + 4 * PE * S.reissnerBeta)
  have hd_sq : d ^ 2 = 1 + 4 * PE * S.reissnerBeta := Real.sq_sqrt (by positivity)
  have hPRt_pos : 0 < P_Rt := by
    dsimp only [P_Rt]; rw [reissnerTensileLoadCantilever_def]; positivity
  refine ⟨hPRt_pos, ?_, fun P ↦ ⟨fun ⟨hP_neg, hEq⟩ ↦ ?_, fun hEq ↦ ?_⟩⟩
  · set Γ := S.stiffnessRatio; set s := S.slenderness (2 * L)
    have hΓ0 := S.stiffnessRatio_ne_zero hS; have h1Γ := (sub_pos.mpr hΓ1).ne'
    have hrad : 4 * PE * S.reissnerBeta = 4 * (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2) := by
      rw [show 4 * PE * S.reissnerBeta = 4 * (PE / S.axial) * (S.reissnerBeta * S.axial) by
            field_simp [hEA.ne'],
        eulerBucklingLoad_div_axial_eq hS h2L, S.reissnerBeta_eq_div_stiffnessRatio hEA.ne' hGA.ne']
      dsimp only [Γ, s] at *; field_simp [hΓ0, hEA.ne', (S.slenderness_pos hS h2L).ne']
    dsimp only [P_Rt]; rw [reissnerTensileLoadCantilever_def, reissnerTensileStrain_def]
    change (1 + sqrt (1 + 4 * PE * S.reissnerBeta)) / (2 * S.reissnerBeta) = _
    rw [hrad, S.reissnerBeta_eq_div_stiffnessRatio hEA.ne' hGA.ne']
    dsimp only [Γ] at *; field_simp [hEA.ne', hΓ0, h1Γ]
  · have hpos_prod : 0 < (1 + S.reissnerBeta * P) * P := by rw [hEq]; exact hPE
    have hneg : 1 + 2 * S.reissnerBeta * P < 0 := by
      linarith [neg_of_mul_pos_left hpos_prod hP_neg.le, mul_neg_of_pos_of_neg hβ hP_neg]
    have h2 : -(1 + 2 * S.reissnerBeta * P) = d := eq_of_sq_eq_pos (by linarith)
      (by linarith [show 1 < d by rw [Real.lt_sqrt zero_le_one]; nlinarith [hPE, hβ]])
      (by rw [hd_sq, ← hEq]; ring)
    dsimp only [P_Rt]; rw [reissnerTensileLoadCantilever_def]
    change P = -((1 + d) / (2 * S.reissnerBeta)); field_simp [hβ.ne']; linarith
  · rw [hEq]; refine ⟨neg_lt_zero.mpr hPRt_pos, ?_⟩
    dsimp only [P_Rt]; rw [reissnerTensileLoadCantilever_def]
    change (1 + S.reissnerBeta * -((1 + d) / (2 * S.reissnerBeta))) *
      -((1 + d) / (2 * S.reissnerBeta)) = PE
    field_simp [hβ.ne']; nlinarith [hd_sq]

/-- `reissnerTensileLoadCantilever S L` is the exact smallest tensile load magnitude at which
`ReissnerLinearizedODE` with `LinearClampedFreeBC` admits a nontrivial `C^2` mode. -/
theorem reissnerCantileverTensile_isLeast {S : SectionStiffness} (hS : S.IsPositive)
    (hΓ1 : S.stiffnessRatio < 1) {L : ℝ} (hL : 0 < L) :
    IsLeast {P_abs : ℝ | 0 < P_abs ∧ ∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
        DifferentiableOn ℝ δxs (Icc 0 L) ∧ DifferentiableOn ℝ δzs (Icc 0 L) ∧
        ContDiffOn ℝ 2 δφ (Icc 0 L) ∧ ReissnerLinearizedODE S L (-P_abs) δZab δMab δxs δzs δφ ∧
        LinearClampedFreeBC L (-P_abs) δZab δMab δxs δzs δφ ∧
        ∃ ξ ∈ Icc 0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0}
      (reissnerTensileLoadCantilever S L) := by
  have hβ := (S.reissnerBeta_pos_iff_stiffnessRatio_lt_one hS).mpr hΓ1
  have hEI := S.bending_pos hS; set P_Rt := reissnerTensileLoadCantilever S L
  set PE := eulerBucklingLoad S.bending (2 * L)
  have hPE := eulerBucklingLoad_pos hEI (by positivity : 0 < 2 * L)
  obtain ⟨hPRt_pos, _, hPRt_root⟩ := reissnerTensileLoadCantilever_root_and_strain hS hΓ1 hL
  have hEq_Rt : (1 + S.reissnerBeta * (-P_Rt)) * (-P_Rt) = PE := (hPRt_root (-P_Rt)).mpr rfl |>.2
  have hosc_Rt : 0 < (1 + S.reissnerBeta * (-P_Rt)) * (-P_Rt) := by rw [hEq_Rt]; exact hPE
  obtain ⟨hkRt_pos, hkRt_sq⟩ := reissnerWavenumber_pos_and_sq hS hosc_Rt
  have hkL_Rt : reissnerWavenumber S (-P_Rt) * L = Real.pi / 2 :=
    eq_of_sq_eq_pos (mul_pos hkRt_pos hL).le (by positivity) (mul_left_cancel₀ hEI.ne' <| by
      rw [show S.bending * (reissnerWavenumber S (-P_Rt) * L) ^ 2 =
          (S.bending * reissnerWavenumber S (-P_Rt) ^ 2) * L ^ 2 by ring, hkRt_sq, hEq_Rt]
      dsimp only [PE]; rw [eulerBucklingLoad_def]; field_simp [hL.ne'])
  refine ⟨⟨hPRt_pos, (reissnerClampedFree_nontrivial_iff hS hL hosc_Rt).mpr
    (by rw [hkL_Rt, Real.cos_pi_div_two])⟩, ?_⟩
  rintro P_abs ⟨hP_pos, δZab, δMab, δxs, δzs, δφ, hx, hz, hφ, hlin, hbc, hnt⟩; by_contra! hlt
  rcases lt_trichotomy (-P_abs) (-(1 / S.reissnerBeta)) with h_osc | h_deg | h_hyp
  · have h1β_neg : 1 + S.reissnerBeta * (-P_abs) < 0 := by
      have := mul_lt_mul_of_pos_left (neg_lt_neg_iff.mp h_osc) hβ
      rw [mul_one_div_cancel hβ.ne'] at this; linarith
    have hosc : 0 < (1 + S.reissnerBeta * (-P_abs)) * (-P_abs) :=
      mul_pos_of_neg_of_neg h1β_neg (neg_lt_zero.mpr hP_pos)
    have hcos0 := (reissnerClampedFree_nontrivial_iff hS hL hosc).mp
      ⟨δZab, δMab, δxs, δzs, δφ, hx, hz, hφ, hlin, hbc, hnt⟩
    have hprod_lt : (1 + S.reissnerBeta * (-P_abs)) * (-P_abs) < PE := by
      rw [← hEq_Rt] at *
      have hdiff : (1 + S.reissnerBeta * (-P_Rt)) * (-P_Rt) -
          (1 + S.reissnerBeta * (-P_abs)) * (-P_abs) =
          (P_Rt - P_abs) * (S.reissnerBeta * P_Rt + (S.reissnerBeta * P_abs - 1)) := by ring
      linarith [mul_pos (sub_pos.mpr hlt) (by linarith [mul_pos hβ hPRt_pos, h1β_neg] :
        0 < S.reissnerBeta * P_Rt + (S.reissnerBeta * P_abs - 1))]
    obtain ⟨hk_pos, hk_sq⟩ := reissnerWavenumber_pos_and_sq hS hosc
    have hk_lt : reissnerWavenumber S (-P_abs) < reissnerWavenumber S (-P_Rt) := by
      have hsq_lt : reissnerWavenumber S (-P_abs) ^ 2 < reissnerWavenumber S (-P_Rt) ^ 2 :=
        lt_of_mul_lt_mul_left (by rw [hk_sq, hkRt_sq, hEq_Rt]; exact hprod_lt) hEI.le
      by_contra! hge; nlinarith [mul_le_mul hge hge hkRt_pos.le hk_pos.le, hsq_lt]
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_pos hk_pos hL],
      hkL_Rt ▸ mul_lt_mul_of_pos_right hk_lt hL⟩).ne' hcos0
  · exact degenerate_cf_cc_nontrivial_absurd hS hΓ1 hL h_deg hx hz hφ hlin (Or.inl hbc) hnt
  · exact subcritical_nontrivial_absurd hS hΓ1 hL (neg_lt_zero.mpr hP_pos) h_hyp
      hx hz hφ hlin (Or.inl hbc) hnt

/-- `EA · simplySupportedTensileStrain Γ = 1 / β` is the exact smallest tensile load magnitude at
which `ReissnerLinearizedODE` with `LinearSimplySupportedBC` admits a nontrivial `C^2` mode. -/
theorem reissnerSimplySupportedTensile_isLeast {S : SectionStiffness} (hS : S.IsPositive)
    (hΓ1 : S.stiffnessRatio < 1) {L : ℝ} (hL : 0 < L) :
    let P_ss := S.axial * simplySupportedTensileStrain S.stiffnessRatio
    P_ss = 1 / S.reissnerBeta ∧
      IsLeast {P_abs : ℝ | 0 < P_abs ∧ ∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
          DifferentiableOn ℝ δxs (Icc 0 L) ∧ DifferentiableOn ℝ δzs (Icc 0 L) ∧
          ContDiffOn ℝ 2 δφ (Icc 0 L) ∧
          ReissnerLinearizedODE S L (-P_abs) δZab δMab δxs δzs δφ ∧
          LinearSimplySupportedBC L δZab δMab δxs δzs ∧
          ∃ ξ ∈ Icc 0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0} P_ss := by
  intro P_ss; have hβ := (S.reissnerBeta_pos_iff_stiffnessRatio_lt_one hS).mpr hΓ1
  have hPss_eq : P_ss = 1 / S.reissnerBeta :=
    (simplySupportedTensileStrain_values hS hΓ1.ne).2.2.2.2
  have hdeg : 1 + S.reissnerBeta * (-P_ss) = 0 := by rw [hPss_eq]; field_simp [hβ.ne']; ring
  refine ⟨hPss_eq, ⟨⟨by rw [hPss_eq]; positivity, ?_⟩, ?_⟩⟩
  · obtain ⟨hlin, hbc⟩ := ((reissnerDegenerate_solutions hS hL hdeg).2.2 0 0 (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 1) (differentiableOn_const 0) (differentiableOn_const 0)
      (differentiableOn_const 1)).mpr ⟨rfl, rfl, 1, fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩
    exact ⟨0, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, differentiableOn_const 0,
      differentiableOn_const 0, contDiffOn_const, hlin, hbc, 0, ⟨le_rfl, hL.le⟩,
      Or.inr (Or.inr one_ne_zero)⟩
  · rintro P_abs ⟨hP_pos, δZab, δMab, δxs, δzs, δφ, hx, hz, hφ, hlin, hbc, hnt⟩; by_contra! hlt
    exact subcritical_nontrivial_absurd hS hΓ1 hL (neg_lt_zero.mpr hP_pos)
      (by linarith [hPss_eq, hlt] : -(1 / S.reissnerBeta) < -P_abs) hx hz hφ hlin
      (Or.inr (Or.inl hbc)) hnt

/-- Discretization-independent zero eigenvalue of the simply supported finite-difference element in
tension: at `fa = ![-EA ε_{Rt}^{(ss)}, 0, 0]` (`X_ab = -1 / β`), for every segment count `N`,
`reissnerFDLoop` produces the exact uniform stretched state
`x_N = (1 + ε_{Rt}^{(ss)}) N Δξ, z_N = 0, φ_N = 0, M_N = 0` and `reissnerFDTangentLoop` seeded
with `(dfa = 0, dφa)` yields `dx_N = 0, dz_N = 0, dφ_N = dφa, dM_N = 0`. -/
theorem reissnerFD_simplySupported_tensile_nullmode {S : SectionStiffness} (hS : S.IsPositive)
    (hΓ1 : S.stiffnessRatio < 1) (N : ℕ) (dξ dφa : ℝ) :
    let ε_ss := simplySupportedTensileStrain S.stiffnessRatio
    let fa : Fin 3 → ℝ := ![-S.axial * ε_ss, 0, 0]
    let ra : Fin 3 → ℝ := ![0, 0, 0]
    let C_seg : Fin N → SectionCompliance := fun _ ↦ S.toCompliance
    reissnerFDLoop N C_seg dξ 0 0 0 fa ra = ⟨(1 + ε_ss) * (N : ℝ) * dξ, 0, 0, 0, 0⟩ ∧
      reissnerFDTangentLoop N C_seg dξ 0 0 0 fa ra 0 dφa = ⟨0, 0, dφa, 0, 0⟩ := by
  intro ε_ss fa ra C_seg; have hEA0 := S.axial_ne_zero hS
  have hβ := (S.reissnerBeta_pos_iff_stiffnessRatio_lt_one hS).mpr hΓ1
  have hdeg : (S.axial * ε_ss) / S.shear - (1 + ε_ss) = 0 := by
    rw [show (S.axial * ε_ss) / S.shear - (1 + ε_ss) =
        (1 / S.shear - 1 / S.axial) * (S.axial * ε_ss) - 1 by field_simp [hEA0]; ring,
      ← S.reissnerBeta_def, (simplySupportedTensileStrain_values hS hΓ1.ne).2.2.2.2,
      mul_one_div_cancel hβ.ne', sub_self]
  let stCurve (n : ℕ) (t : ℝ) : ReissnerFDStepState :=
    reissnerFDLoop n (fun _ ↦ S.toCompliance) dξ 0 0 0 (fa + t • (0 : Fin 3 → ℝ))
      (ra + t • ![0, 0, dφa])
  have h_ind : ∀ n : ℕ, stCurve n 0 = ⟨(1 + ε_ss) * (n : ℝ) * dξ, 0, 0, 0, 0⟩ ∧
      HasReissnerFDStateDerivAt (stCurve n) ⟨0, 0, dφa, 0, 0⟩ := by
    intro n; induction n with
    | zero =>
      refine ⟨by ext <;> simp [stCurve, reissnerFDInit_def, fa, ra], ?_⟩
      rw [hasReissnerFDStateDerivAt_def]
      exact ⟨by simpa [stCurve, reissnerFDInit_def, fa, ra] using hasDerivAt_const (0 : ℝ) (0 : ℝ),
        by simpa [stCurve, reissnerFDInit_def, fa, ra] using hasDerivAt_const (0 : ℝ) (0 : ℝ),
        by simpa [stCurve, reissnerFDInit_def, ra] using
          ((hasDerivAt_id (0 : ℝ)).mul_const dφa).congr_deriv (one_mul dφa),
        by simpa [stCurve, reissnerFDInit_def, fa, ra] using hasDerivAt_const (0 : ℝ) (0 : ℝ),
        by simpa [stCurve, reissnerFDInit_def, fa, ra] using hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩
    | succ m ih =>
      obtain ⟨hst0, hder⟩ := ih; rw [hasReissnerFDStateDerivAt_def] at hder
      obtain ⟨hdx', hdz', hdφ', hdMp', hdM'⟩ := hder
      have hstep_eq (t : ℝ) : stCurve (m + 1) t = reissnerFDStep S.toCompliance dξ 0 0 0 fa
          (ra + t • ![0, 0, dφa]) (stCurve m t) := by
        simp only [stCurve, reissnerFDLoop_succ, show fa + t • (0 : Fin 3 → ℝ) = fa by simp]; rfl
      set φh := fun t ↦ (stCurve m t).φ + (stCurve m t).M / S.bending * (dξ / 2)
      have hφh0 : φh 0 = 0 := by simp [φh, hst0]
      have hd_φh : HasDerivAt φh dφa 0 :=
        ((hdφ'.fun_add ((hdM'.div_const S.bending).mul_const (dξ / 2))).congr_deriv
          (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      set εh := fun t ↦ (-cos (φh t) * (-S.axial * ε_ss)) / S.axial
      set γh := fun t ↦ (-sin (φh t) * (-S.axial * ε_ss)) / S.shear
      have hεh0 : εh 0 = ε_ss := by simp [εh, hφh0, mul_div_cancel_left₀ _ hEA0]
      have hγh0 : γh 0 = 0 := by simp [γh, hφh0]
      have hd_cos : HasDerivAt (fun t ↦ cos (φh t)) 0 0 :=
        hd_φh.cos.congr_deriv (by rw [hφh0, Real.sin_zero, neg_zero, zero_mul])
      have hd_sin : HasDerivAt (fun t ↦ sin (φh t)) dφa 0 :=
        hd_φh.sin.congr_deriv (by rw [hφh0, Real.cos_zero, one_mul])
      have hd_εh : HasDerivAt εh 0 0 :=
        (((hd_cos.neg).mul_const (-S.axial * ε_ss)).div_const S.axial).congr_deriv (by ring)
      have hd_γh : HasDerivAt γh ((S.axial * ε_ss) / S.shear * dφa) 0 :=
        (((hd_sin.neg).mul_const (-S.axial * ε_ss)).div_const S.shear).congr_deriv (by ring)
      have hstep_fields (t : ℝ) : (stCurve (m + 1) t).x =
          (stCurve m t).x + (cos (φh t) * (1 + εh t) + sin (φh t) * γh t) * dξ ∧
          (stCurve (m + 1) t).z =
          (stCurve m t).z + (cos (φh t) * γh t - sin (φh t) * (1 + εh t)) * dξ ∧
          (stCurve (m + 1) t).Mp = (stCurve m t).Mp ∧
          (stCurve (m + 1) t).M = (-S.axial * ε_ss) * (stCurve (m + 1) t).z +
            (stCurve (m + 1) t).Mp ∧
          (stCurve (m + 1) t).φ = φh t + (stCurve (m + 1) t).M / S.bending * (dξ / 2) := by
        rw [hstep_eq t, reissnerFDStep_toCompliance_eq]
        refine ⟨by simp [fa, φh, εh, γh], by simp [fa, φh, εh, γh], by simp,
          by simp [fa, ra], by simp [fa, ra, φh]⟩
      have hd_z1 : HasDerivAt (fun t ↦ (stCurve (m + 1) t).z) 0 0 :=
        ((hdz'.fun_add ((((hd_cos.mul hd_γh).fun_sub (hd_sin.mul (hd_εh.const_add 1))).mul_const
          dξ).congr_deriv (by rw [hφh0, hεh0, hγh0, Real.cos_zero, Real.sin_zero]
                              linear_combination dφa * dξ * hdeg))).congr_deriv
          (add_zero 0)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hstep_fields t).2.1)
      have hd_Mp1 : HasDerivAt (fun t ↦ (stCurve (m + 1) t).Mp) 0 0 :=
        hdMp'.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hstep_fields t).2.2.1)
      have hd_M1 : HasDerivAt (fun t ↦ (stCurve (m + 1) t).M) 0 0 :=
        (((hd_z1.const_mul (-S.axial * ε_ss)).fun_add hd_Mp1).congr_deriv
          (by ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ (hstep_fields t).2.2.2.1)
      have hst1 : stCurve (m + 1) 0 = ⟨(1 + ε_ss) * ((m + 1 : ℕ) : ℝ) * dξ, 0, 0, 0, 0⟩ := by
        rw [hstep_eq 0, hst0, reissnerFDStep_toCompliance_eq]
        ext <;> simp [fa, ra]
        field_simp [hEA0]
      rw [hasReissnerFDStateDerivAt_def]
      exact ⟨hst1,
        ((hdx'.fun_add ((((hd_cos.mul (hd_εh.const_add 1)).fun_add (hd_sin.mul hd_γh)).mul_const
          dξ).congr_deriv (by simp [hφh0, hεh0, hγh0]))).congr_deriv
          (add_zero 0)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (hstep_fields t).1),
        hd_z1, ((hd_φh.fun_add ((hd_M1.div_const S.bending).mul_const (dξ / 2))).congr_deriv
          (by ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ (hstep_fields t).2.2.2.2), hd_Mp1, hd_M1⟩
  obtain ⟨hstN, hderN⟩ := h_ind N
  have halg := hasDerivAt_reissnerFDLoop N C_seg dξ 0 0 0 fa ra 0 dφa
  rw [hasReissnerFDStateDerivAt_def] at hderN halg
  refine ⟨by simpa [stCurve, C_seg, ra] using hstN, ?_⟩; ext
  exacts [halg.1.unique hderN.1, halg.2.1.unique hderN.2.1, halg.2.2.1.unique hderN.2.2.1,
    halg.2.2.2.1.unique hderN.2.2.2.1, halg.2.2.2.2.unique hderN.2.2.2.2]

/-! ### 2. Double-Clamped Tensile Transcendental Equation, Monotonicity & Unique Root -/

/-- Dimensionless half-angle `θ(Γ, s, ε) = s √(((1 - Γ) / Γ · ε - 1) ε)` entering the
double-clamped tensile transcendental bifurcation equation. -/
def doubleClampedTensileArg (Γ s ε : ℝ) : ℝ := s * sqrt (((1 - Γ) / Γ * ε - 1) * ε)
theorem doubleClampedTensileArg_def (Γ s ε : ℝ) :
    doubleClampedTensileArg Γ s ε = s * sqrt (((1 - Γ) / Γ * ε - 1) * ε) := rfl

/-- Dimensionless double-clamped tensile bifurcation function
`F(Γ, s, ε) = √((1 - Γ) / Γ - 1 / ε) tan(doubleClampedTensileArg Γ s ε) + s (1 + ε)`. -/
def doubleClampedTensileF (Γ s ε : ℝ) : ℝ :=
  sqrt ((1 - Γ) / Γ - 1 / ε) * tan (doubleClampedTensileArg Γ s ε) + s * (1 + ε)
theorem doubleClampedTensileF_def (Γ s ε : ℝ) : doubleClampedTensileF Γ s ε =
    sqrt ((1 - Γ) / Γ - 1 / ε) * tan (doubleClampedTensileArg Γ s ε) + s * (1 + ε) := rfl

/-- First tangent-pole strain `ε_1(Γ, s) = (Γ / (2 (1 - Γ))) (√(1 + (1 - Γ) π^2 / (Γ s^2)) + 1)`
at which `doubleClampedTensileArg Γ s ε_1 = π / 2`. -/
def doubleClampedPole1 (Γ s : ℝ) : ℝ :=
  (Γ / (2 * (1 - Γ))) * (sqrt (1 + (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2)) + 1)
theorem doubleClampedPole1_def (Γ s : ℝ) : doubleClampedPole1 Γ s =
    (Γ / (2 * (1 - Γ))) * (sqrt (1 + (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2)) + 1) := rfl

private lemma doubleClampedArg_eq_mul_u {Γ s ε : ℝ} (hε : 0 < ε) :
    doubleClampedTensileArg Γ s ε = s * ε * sqrt ((1 - Γ) / Γ - 1 / ε) := by
  rw [doubleClampedTensileArg_def, show ((1 - Γ) / Γ * ε - 1) * ε = ε ^ 2 * ((1 - Γ) / Γ - 1 / ε)
      by field_simp [hε.ne'], Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]; ring

private lemma doubleClampedF_mul_cos {Γ s ε : ℝ} (hcos : cos (doubleClampedTensileArg Γ s ε) ≠ 0) :
    doubleClampedTensileF Γ s ε * cos (doubleClampedTensileArg Γ s ε) =
      sqrt ((1 - Γ) / Γ - 1 / ε) * sin (doubleClampedTensileArg Γ s ε) +
        s * (1 + ε) * cos (doubleClampedTensileArg Γ s ε) := by
  rw [doubleClampedTensileF_def, Real.tan_eq_sin_div_cos, add_mul, mul_assoc,
    div_mul_cancel₀ _ hcos]

/-- Equivalence of the secondary clamped-clamped eigenvalue branch under tensile load `P = -EA ε`
(`ε > Γ / (1 - Γ)`) with the dimensionless root condition `cos(θ(ε)) ≠ 0 ∧ F(ε) = 0`. -/
theorem doubleClampedTensile_dimless_iff {S : SectionStiffness} (hS : S.IsPositive)
    (hΓ1 : S.stiffnessRatio < 1) {L ε : ℝ} (hL : 0 < L)
    (hε_gt : S.stiffnessRatio / (1 - S.stiffnessRatio) < ε) :
    let Γ := S.stiffnessRatio; let s := S.slenderness (L / 2)
    let P := -S.axial * ε; let k := reissnerWavenumber S P
    0 < (1 + S.reissnerBeta * P) * P ∧
      k * L / 2 = doubleClampedTensileArg Γ s ε ∧
      ((2 * k * sin (k * L / 2) = (1 - P / S.axial) * P * L / S.bending * cos (k * L / 2)) ↔
        (cos (doubleClampedTensileArg Γ s ε) ≠ 0 ∧ doubleClampedTensileF Γ s ε = 0)) := by
  intro Γ s P k; have hEA := S.axial_pos hS; have hGA := S.shear_pos hS
  have hEI := S.bending_pos hS; have hΓ_pos := S.stiffnessRatio_pos hS
  have h1Γ : 0 < 1 - Γ := sub_pos.mpr hΓ1
  have hε_pos : 0 < ε := lt_trans (div_pos hΓ_pos h1Γ) hε_gt
  have haε_gt : 1 < (1 - Γ) / Γ * ε := by
    have := (div_lt_iff₀ h1Γ).mp hε_gt; rw [div_mul_eq_mul_div, one_lt_div hΓ_pos]; linarith
  have hq_pos : 0 < ((1 - Γ) / Γ * ε - 1) * ε := mul_pos (sub_pos.mpr haε_gt) hε_pos
  have hu_pos : 0 < sqrt ((1 - Γ) / Γ - 1 / ε) :=
    Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_iff₀ hε_pos).mpr haε_gt))
  have hprod_eq : (1 + S.reissnerBeta * P) * P = S.axial * (((1 - Γ) / Γ * ε - 1) * ε) := by
    dsimp only [P, Γ]; rw [S.reissnerBeta_eq_div_stiffnessRatio hEA.ne' hGA.ne']
    field_simp [hEA.ne', hΓ_pos.ne']; ring
  have hosc : 0 < (1 + S.reissnerBeta * P) * P := by rw [hprod_eq]; positivity
  obtain ⟨_, hk_sq⟩ := reissnerWavenumber_pos_and_sq hS hosc
  have hs_pos := S.slenderness_pos hS (by positivity : 0 < L / 2)
  have hs_sq := S.sq_slenderness hS (L / 2)
  have hkL_eq : k * L / 2 = doubleClampedTensileArg Γ s ε :=
    eq_of_sq_eq_pos (by positivity) (by rw [doubleClampedTensileArg_def]; positivity) (by
      rw [doubleClampedTensileArg_def, mul_pow, Real.sq_sqrt hq_pos.le, hs_sq,
        show (k * L / 2) ^ 2 = (S.bending * k ^ 2) * (L / 2) ^ 2 / S.bending by
          field_simp [hEI.ne'], hk_sq, hprod_eq]; ring)
  refine ⟨hosc, hkL_eq, ?_⟩; rw [hkL_eq]; set θ := doubleClampedTensileArg Γ s ε
  generalize hu_def : sqrt ((1 - Γ) / Γ - 1 / ε) = u at hu_pos
  have hθ_u : θ = s * ε * u := by rw [← hu_def]; exact doubleClampedArg_eq_mul_u hε_pos
  have hEI_val : S.bending = S.axial * L ^ 2 / (4 * s ^ 2) := by
    dsimp only [s]; rw [hs_sq]; field_simp [hEI.ne', hEA.ne', hL.ne']; ring
  rw [show (1 - P / S.axial) * P * L / S.bending = -4 * s ^ 2 * ε * (1 + ε) / L by
        dsimp only [P]; rw [hEI_val]; field_simp [hEA.ne', hL.ne', hs_pos.ne']; ring,
    show k = 2 * θ / L by rw [← hkL_eq]; field_simp [hL.ne'],
    show (2 * (2 * θ / L) * sin θ = -4 * s ^ 2 * ε * (1 + ε) / L * cos θ) ↔
        u * sin θ + s * (1 + ε) * cos θ = 0 by
      refine ⟨fun h ↦ (mul_eq_zero.mp (by
        calc (4 * s * ε / L) * (u * sin θ + s * (1 + ε) * cos θ)
            = 2 * (2 * (s * ε * u) / L) * sin θ + 4 * s ^ 2 * ε * (1 + ε) / L * cos θ := by ring
          _ = 0 := by rw [← hθ_u, h]; ring)).resolve_left (by positivity), fun h ↦ by
        have hh2 : 2 * (2 * (s * ε * u) / L) * sin θ + 4 * s ^ 2 * ε * (1 + ε) / L * cos θ = 0 := by
          linear_combination (4 * s * ε / L) * h
        rw [← hθ_u] at hh2; exact (eq_neg_of_add_eq_zero_left hh2).trans (by ring)⟩]
  refine ⟨fun hnum ↦ ?_, fun ⟨hcos0, hF0⟩ ↦ ?_⟩
  · have hcos0 : cos θ ≠ 0 := fun hc0 ↦ by
      rw [hc0, mul_zero, add_zero] at hnum
      have h1 := Real.sin_sq_add_cos_sq θ
      rw [hc0, (mul_eq_zero.mp hnum).resolve_left hu_pos.ne'] at h1; norm_num at h1
    have hmul := doubleClampedF_mul_cos (Γ := Γ) (s := s) (ε := ε) hcos0
    rw [hu_def, hnum] at hmul; exact ⟨hcos0, (mul_eq_zero.mp hmul).resolve_right hcos0⟩
  · have hmul := doubleClampedF_mul_cos (Γ := Γ) (s := s) (ε := ε) hcos0
    rw [hF0, zero_mul, hu_def] at hmul; exact hmul.symm

/-- Ordering `Γ / (1 - Γ) < ε_1 < ε_{Rt}` and special argument values `0`, `π / 2`, `π` of
`doubleClampedTensileArg Γ s`, together with strict monotonicity on `[Γ / (1 - Γ), ∞)`. -/
theorem doubleClampedPole1_and_arg_special {Γ s : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ < 1) (hs : 0 < s) :
    Γ / (1 - Γ) < doubleClampedPole1 Γ s ∧
      doubleClampedPole1 Γ s < reissnerTensileStrain Γ s ∧
      doubleClampedTensileArg Γ s (Γ / (1 - Γ)) = 0 ∧
      doubleClampedTensileArg Γ s (doubleClampedPole1 Γ s) = Real.pi / 2 ∧
      doubleClampedTensileArg Γ s (reissnerTensileStrain Γ s) = Real.pi ∧
      StrictMonoOn (doubleClampedTensileArg Γ s) (Ici (Γ / (1 - Γ))) := by
  have h1Γ : 0 < 1 - Γ := sub_pos.mpr hΓ1
  set X := (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2); have hX_pos : 0 < X := by dsimp only [X]; positivity
  have hd1_gt : 1 < sqrt (1 + X) := by rw [Real.lt_sqrt zero_le_one]; linarith
  have hd2_gt : sqrt (1 + X) < sqrt (1 + 4 * X) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hc_pos : 0 < Γ / (2 * (1 - Γ)) := div_pos hΓ0 (by positivity)
  have hlt1 : Γ / (1 - Γ) < doubleClampedPole1 Γ s := by
    rw [doubleClampedPole1_def, show Γ / (1 - Γ) = (Γ / (2 * (1 - Γ))) * 2 by field_simp [h1Γ.ne']]
    change (Γ / (2 * (1 - Γ))) * 2 < (Γ / (2 * (1 - Γ))) * (sqrt (1 + X) + 1); nlinarith
  have hlt2 : doubleClampedPole1 Γ s < reissnerTensileStrain Γ s := by
    rw [doubleClampedPole1_def, reissnerTensileStrain_def,
      show 4 * (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2) = 4 * X by dsimp only [X]; ring]
    change (Γ / (2 * (1 - Γ))) * (sqrt (1 + X) + 1) <
      (Γ / (2 * (1 - Γ))) * (1 + sqrt (1 + 4 * X)); nlinarith
  have hq_formula (c : ℝ) (hc0 : 0 ≤ c) :
      let ε_c := (Γ / (2 * (1 - Γ))) * (sqrt (1 + c * X) + 1)
      ((1 - Γ) / Γ * ε_c - 1) * ε_c = c * Real.pi ^ 2 / (4 * s ^ 2) := by
    intro ε_c; have hsq : sqrt (1 + c * X) ^ 2 = 1 + c * X := Real.sq_sqrt (by positivity)
    rw [show (1 - Γ) / Γ * ε_c - 1 = (sqrt (1 + c * X) - 1) / 2 by
      dsimp only [ε_c]; field_simp [hΓ0.ne', h1Γ.ne']; ring,
      show (sqrt (1 + c * X) - 1) / 2 * ε_c = (Γ / (4 * (1 - Γ))) * (sqrt (1 + c * X) ^ 2 - 1) by
        dsimp only [ε_c]; field_simp [h1Γ.ne']; ring, hsq]
    dsimp only [X]; field_simp [hΓ0.ne', h1Γ.ne']; ring
  have harg0 : doubleClampedTensileArg Γ s (Γ / (1 - Γ)) = 0 := by
    rw [doubleClampedTensileArg_def,
      show (1 - Γ) / Γ * (Γ / (1 - Γ)) - 1 = 0 by field_simp [hΓ0.ne', h1Γ.ne']; ring,
      zero_mul, Real.sqrt_zero, mul_zero]
  have harg1 : doubleClampedTensileArg Γ s (doubleClampedPole1 Γ s) = Real.pi / 2 := by
    have hq1 := hq_formula 1 zero_le_one; simp only [one_mul] at hq1
    rw [doubleClampedTensileArg_def, doubleClampedPole1_def]
    change s * sqrt (((1 - Γ) / Γ * ((Γ / (2 * (1 - Γ))) * (sqrt (1 + X) + 1)) - 1) *
      ((Γ / (2 * (1 - Γ))) * (sqrt (1 + X) + 1))) = Real.pi / 2
    rw [hq1, show Real.pi ^ 2 / (4 * s ^ 2) = (Real.pi / (2 * s)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]; field_simp [hs.ne']
  have harg2 : doubleClampedTensileArg Γ s (reissnerTensileStrain Γ s) = Real.pi := by
    have hq4 := hq_formula 4 (by norm_num)
    have hRt : reissnerTensileStrain Γ s = (Γ / (2 * (1 - Γ))) * (sqrt (1 + 4 * X) + 1) := by
      rw [reissnerTensileStrain_def,
        show 1 + 4 * (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2) = 1 + 4 * X by dsimp only [X]; ring]; ring
    rw [doubleClampedTensileArg_def, hRt, hq4,
      show 4 * Real.pi ^ 2 / (4 * s ^ 2) = (Real.pi / s) ^ 2 by field_simp [hs.ne'],
      Real.sqrt_sq (by positivity), mul_div_cancel₀ _ hs.ne']
  refine ⟨hlt1, hlt2, harg0, harg1, harg2, fun x hx y hy hxy ↦ ?_⟩; rw [mem_Ici] at hx hy
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hΓ0 h1Γ) hx
  have hax_nn : 0 ≤ (1 - Γ) / Γ * x - 1 := by
    have := mul_le_mul_of_nonneg_left hx (div_pos h1Γ hΓ0).le
    linarith [show (1 - Γ) / Γ * (Γ / (1 - Γ)) = 1 by field_simp [hΓ0.ne', h1Γ.ne']]
  have hax_lt : (1 - Γ) / Γ * x - 1 < (1 - Γ) / Γ * y - 1 := by
    linarith [mul_lt_mul_of_pos_left hxy (div_pos h1Γ hΓ0)]
  rw [doubleClampedTensileArg_def, doubleClampedTensileArg_def]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (mul_nonneg hax_nn hx_pos.le)
    (by nlinarith [hx_pos, hxy, hax_nn, hax_lt])) hs

/-- Strict monotonicity of `doubleClampedTensileF Γ s` on
`[Γ / (1 - Γ), doubleClampedPole1 Γ s)`. -/
theorem doubleClampedTensileF_strictMonoOn_below_pole {Γ s : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ < 1)
    (hs : 0 < s) :
    StrictMonoOn (doubleClampedTensileF Γ s) (Ico (Γ / (1 - Γ)) (doubleClampedPole1 Γ s)) := by
  obtain ⟨hlt1, _, harg0, harg1, _, hmono_arg⟩ := doubleClampedPole1_and_arg_special hΓ0 hΓ1 hs
  intro x hx y hy hxy
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos hΓ0 (sub_pos.mpr hΓ1)) hx.1
  have hθx_nn : 0 ≤ doubleClampedTensileArg Γ s x := by
    rw [← harg0]; exact hmono_arg.monotoneOn (le_rfl : Γ / (1 - Γ) ∈ Ici _) hx.1 hx.1
  have hθxy := hmono_arg hx.1 hy.1 hxy
  have hθy_lt : doubleClampedTensileArg Γ s y < Real.pi / 2 := by
    rw [← harg1]; exact hmono_arg hy.1 hlt1.le hy.2
  have htan_x_nn : 0 ≤ tan (doubleClampedTensileArg Γ s x) := by
    rcases eq_or_lt_of_le hθx_nn with h0 | hpos
    · simp [← h0]
    · exact (Real.tan_pos_of_pos_of_lt_pi_div_two hpos (hθxy.trans hθy_lt)).le
  have htan_lt := Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], hθxy.trans hθy_lt⟩
    ⟨by linarith [Real.pi_pos], hθy_lt⟩ hθxy
  have hprod_le := mul_le_mul
    (Real.sqrt_le_sqrt (sub_le_sub_left (one_div_le_one_div_of_le hx_pos hxy.le) ((1 - Γ) / Γ)))
    htan_lt.le htan_x_nn (Real.sqrt_nonneg _)
  rw [doubleClampedTensileF_def, doubleClampedTensileF_def]
  linarith [mul_lt_mul_of_pos_left (by linarith : 1 + x < 1 + y) hs]

/-- Strict positivity of `doubleClampedTensileF Γ s` at `Γ / (1 - Γ)` and across the entire
first branch `[Γ / (1 - Γ), doubleClampedPole1 Γ s)`. -/
theorem doubleClampedTensileF_pos_below_pole {Γ s : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ < 1) (hs : 0 < s) :
    doubleClampedTensileF Γ s (Γ / (1 - Γ)) = s * (1 + Γ / (1 - Γ)) ∧
      0 < doubleClampedTensileF Γ s (Γ / (1 - Γ)) ∧
      ∀ ε ∈ Ico (Γ / (1 - Γ)) (doubleClampedPole1 Γ s), 0 < doubleClampedTensileF Γ s ε := by
  obtain ⟨hlt1, _, harg0, _, _, _⟩ := doubleClampedPole1_and_arg_special hΓ0 hΓ1 hs
  have h1Γ : 0 < 1 - Γ := sub_pos.mpr hΓ1
  have hval : doubleClampedTensileF Γ s (Γ / (1 - Γ)) = s * (1 + Γ / (1 - Γ)) := by
    rw [doubleClampedTensileF_def, harg0, Real.tan_zero, mul_zero, zero_add]
  have hpos0 : 0 < doubleClampedTensileF Γ s (Γ / (1 - Γ)) := by rw [hval]; positivity
  refine ⟨hval, hpos0, fun ε hε ↦ hpos0.trans_le <|
    (doubleClampedTensileF_strictMonoOn_below_pole hΓ0 hΓ1 hs).monotoneOn ⟨le_rfl, hlt1⟩ hε hε.1⟩

private lemma doubleClampedArg_cos_neg {Γ s ε : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ < 1) (hs : 0 < s)
    (hε : ε ∈ Ioc (doubleClampedPole1 Γ s) (reissnerTensileStrain Γ s)) :
    cos (doubleClampedTensileArg Γ s ε) < 0 := by
  obtain ⟨hlt1, _, _, harg1, harg2, hmono_arg⟩ := doubleClampedPole1_and_arg_special hΓ0 hΓ1 hs
  have hgt : Real.pi / 2 < doubleClampedTensileArg Γ s ε := by
    rw [← harg1]; exact hmono_arg hlt1.le (hlt1.trans hε.1).le hε.1
  have hle : doubleClampedTensileArg Γ s ε ≤ Real.pi := by
    rw [← harg2]
    exact hmono_arg.monotoneOn (hlt1.trans hε.1).le ((hlt1.trans hε.1).trans_le hε.2).le hε.2
  rcases hle.lt_or_eq with hlt | heq
  · exact Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])
  · rw [heq, Real.cos_pi]; norm_num

private lemma hasDerivAt_doubleClampedTensileF_pos {Γ s ε : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ < 1)
    (hs : 0 < s) (hε_pole : doubleClampedPole1 Γ s < ε)
    (hcos0 : cos (doubleClampedTensileArg Γ s ε) ≠ 0) :
    ∃ f' : ℝ, 0 < f' ∧ HasDerivAt (doubleClampedTensileF Γ s) f' ε := by
  obtain ⟨hlt1, _, _, harg1, _, hmono_arg⟩ := doubleClampedPole1_and_arg_special hΓ0 hΓ1 hs
  have h1Γ : 0 < 1 - Γ := sub_pos.mpr hΓ1; have hε_gt0 : Γ / (1 - Γ) < ε := hlt1.trans hε_pole
  have hε_pos : 0 < ε := (div_pos hΓ0 h1Γ).trans hε_gt0; set a := (1 - Γ) / Γ
  have hg_pos : 0 < a - 1 / ε := by
    rw [sub_pos, div_lt_iff₀ hε_pos]; have := (div_lt_iff₀ h1Γ).mp hε_gt0
    dsimp only [a]; rw [mul_comm, mul_div_assoc', one_lt_div hΓ0]; linarith
  set u := sqrt (a - 1 / ε); have hu_pos : 0 < u := Real.sqrt_pos.mpr hg_pos
  set θ := doubleClampedTensileArg Γ s ε
  have hθ_gt_one : 1 < θ := by
    have : Real.pi / 2 < θ := by rw [← harg1]; exact hmono_arg hlt1.le hε_gt0.le hε_pole
    linarith [Real.pi_gt_three]
  have hθ_eq : θ = s * ε * u := doubleClampedArg_eq_mul_u hε_pos
  have hdg : HasDerivAt (fun x : ℝ ↦ a - 1 / x) (1 / ε ^ 2) ε :=
    (((hasDerivAt_const ε a).fun_sub (hasDerivAt_inv hε_pos.ne')).congr_deriv
      (by simp [one_div])).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [one_div])
  have hdu : HasDerivAt (fun x : ℝ ↦ sqrt (a - 1 / x)) (1 / (2 * ε ^ 2 * u)) ε :=
    (hdg.sqrt hg_pos.ne').congr_deriv (by dsimp only [u]; field_simp [hε_pos.ne', hu_pos.ne'])
  have hdθ : HasDerivAt (doubleClampedTensileArg Γ s) (s * (u ^ 2 + 1 / (2 * ε)) / u) ε :=
    (((((hasDerivAt_id ε).const_mul s).congr_deriv (mul_one s)).mul hdu).congr_deriv
      (by change s * u + s * ε * (1 / (2 * ε ^ 2 * u)) = _
          field_simp [hε_pos.ne', hu_pos.ne'])).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hε_pos) fun x hx ↦
        doubleClampedArg_eq_mul_u (Γ := Γ) (s := s) hx)
  set T := tan θ
  have hsec_eq : 1 / cos θ ^ 2 = 1 + T ^ 2 := by
    dsimp only [T]; rw [Real.tan_eq_sin_div_cos]; field_simp [hcos0]
    linarith [Real.sin_sq_add_cos_sq θ]
  have hdtan : HasDerivAt (fun x ↦ tan (doubleClampedTensileArg Γ s x))
      ((1 + T ^ 2) * (s * (u ^ 2 + 1 / (2 * ε)) / u)) ε := by
    rw [← hsec_eq]; exact (Real.hasDerivAt_tan hcos0).comp ε hdθ
  set Aq := s * (u ^ 2 + 1 / (2 * ε)); set Bq := 1 / (2 * ε ^ 2 * u)
  set Cq := s * (u ^ 2 + 1 + 1 / (2 * ε))
  refine ⟨Aq * T ^ 2 + Bq * T + Cq, ?_,
    (((hdu.mul hdtan).fun_add
      (((hasDerivAt_id ε).const_add 1).const_mul s)).congr_deriv (by
      change Bq * T + u * ((1 + T ^ 2) * (Aq / u)) + s * 1 = _
      dsimp only [Aq, Bq, Cq]; field_simp [hu_pos.ne']; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ (doubleClampedTensileF_def Γ s x).symm)⟩
  have hAq_pos : 0 < Aq := by dsimp only [Aq]; positivity
  have hdisc_pos : Bq ^ 2 < 4 * Aq * Cq := by
    refine lt_of_mul_lt_mul_right ?_ (by positivity : 0 ≤ 4 * ε ^ 4 * u ^ 2)
    rw [show Bq ^ 2 * (4 * ε ^ 4 * u ^ 2) = 1 by
          dsimp only [Bq]; field_simp [hε_pos.ne', hu_pos.ne']; ring,
      show 4 * Aq * Cq * (4 * ε ^ 4 * u ^ 2) =
          4 * θ ^ 2 * (2 * ε * u ^ 2 + 1) * (2 * ε * u ^ 2 + 2 * ε + 1) by
        dsimp only [Aq, Cq]; rw [hθ_eq]; field_simp [hε_pos.ne']; ring]
    have hf1 : 1 < 2 * ε * u ^ 2 + 1 := by
      linarith [mul_pos (by positivity : 0 < 2 * ε) (sq_pos_of_pos hu_pos)]
    nlinarith [show 1 < θ ^ 2 by nlinarith [hθ_gt_one],
      show 1 < (2 * ε * u ^ 2 + 1) * (2 * ε * u ^ 2 + 2 * ε + 1) by nlinarith [hf1, hε_pos]]
  have h4pos : 0 < 4 * Aq * (Aq * T ^ 2 + Bq * T + Cq) := by
    rw [show 4 * Aq * (Aq * T ^ 2 + Bq * T + Cq) =
      (2 * Aq * T + Bq) ^ 2 + (4 * Aq * Cq - Bq ^ 2) by ring]
    linarith [sq_nonneg (2 * Aq * T + Bq), hdisc_pos]
  nlinarith [hAq_pos, h4pos]

/-- Strict monotonicity of `doubleClampedTensileF Γ s` on
`(doubleClampedPole1 Γ s, reissnerTensileStrain Γ s]` via `F'(ε) > 0` across `(π / 2, π]`. -/
theorem doubleClampedTensileF_strictMonoOn_above_pole {Γ s : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ < 1)
    (hs : 0 < s) :
    StrictMonoOn (doubleClampedTensileF Γ s)
      (Ioc (doubleClampedPole1 Γ s) (reissnerTensileStrain Γ s)) :=
  strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun ε hε ↦ (hasDerivAt_doubleClampedTensileF_pos hΓ0 hΓ1 hs hε.1
      (doubleClampedArg_cos_neg hΓ0 hΓ1 hs hε).ne).choose_spec.2.continuousAt.continuousWithinAt)
    (fun ε hε ↦ by
      rw [interior_Ioc] at hε
      obtain ⟨f', hf'_pos, hd⟩ := hasDerivAt_doubleClampedTensileF_pos hΓ0 hΓ1 hs hε.1
        (doubleClampedArg_cos_neg hΓ0 hΓ1 hs ⟨hε.1, hε.2.le⟩).ne
      rwa [hd.deriv])

/-- Right-hand limit `F(ε) → -∞` at `doubleClampedPole1 Γ s` and positive endpoint value
`F(ε_{Rt}) = s (1 + ε_{Rt}) > 0` at `reissnerTensileStrain Γ s`. -/
theorem doubleClampedTensileF_tendsto_pole_right_and_end_pos {Γ s : ℝ} (hΓ0 : 0 < Γ)
    (hΓ1 : Γ < 1) (hs : 0 < s) :
    Tendsto (doubleClampedTensileF Γ s) (𝓝[>] (doubleClampedPole1 Γ s)) atBot ∧
      doubleClampedTensileF Γ s (reissnerTensileStrain Γ s) =
        s * (1 + reissnerTensileStrain Γ s) ∧
      0 < doubleClampedTensileF Γ s (reissnerTensileStrain Γ s) := by
  obtain ⟨hlt1, hlt2, _, harg1, harg2, hmono_arg⟩ := doubleClampedPole1_and_arg_special hΓ0 hΓ1 hs
  have h1Γ : 0 < 1 - Γ := sub_pos.mpr hΓ1
  set ε1 := doubleClampedPole1 Γ s; set εRt := reissnerTensileStrain Γ s
  have hε1_pos : 0 < ε1 := (div_pos hΓ0 h1Γ).trans hlt1
  have hend : doubleClampedTensileF Γ s εRt = s * (1 + εRt) := by
    rw [doubleClampedTensileF_def, harg2, Real.tan_pi, mul_zero, zero_add]
  have hRt_pos : 0 < εRt := (div_pos hΓ0 h1Γ).trans (hlt1.trans hlt2)
  refine ⟨?_, hend, by rw [hend]; exact mul_pos hs (by positivity)⟩
  have htan_bot : Tendsto tan (𝓝[>] (Real.pi / 2)) atBot := by
    have hshift_nhds : Tendsto (fun x : ℝ ↦ x - Real.pi) (𝓝[>] (Real.pi / 2))
        (𝓝 (-(Real.pi / 2))) := by
      simpa [show Real.pi / 2 - Real.pi = -(Real.pi / 2) by ring] using
        ((continuous_sub_right Real.pi).tendsto (Real.pi / 2)).mono_left
          (nhdsWithin_le_nhds (s := Ioi (Real.pi / 2)))
    have hshift : Tendsto (fun x : ℝ ↦ x - Real.pi) (𝓝[>] (Real.pi / 2))
        (𝓝[>] (-(Real.pi / 2))) := tendsto_nhdsWithin_iff.mpr
      ⟨hshift_nhds, eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x
        (hx : Real.pi / 2 < x) ↦ by simp only [mem_Ioi]; linarith)⟩
    exact (Real.tendsto_tan_neg_pi_div_two.comp hshift).congr fun x ↦ Real.tan_sub_pi x
  have harg_cont : ContinuousAt (doubleClampedTensileArg Γ s) ε1 := by
    rw [funext (doubleClampedTensileArg_def Γ s)]; fun_prop
  have harg_tend : Tendsto (doubleClampedTensileArg Γ s) (𝓝[>] ε1) (𝓝[>] (Real.pi / 2)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by rw [← harg1]; exact harg_cont.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x (hx : ε1 < x) ↦ by
          simp only [mem_Ioi, ← harg1]; exact hmono_arg hlt1.le (hlt1.trans hx).le hx)⟩
  set u1 := sqrt ((1 - Γ) / Γ - 1 / ε1)
  have hu1_pos : 0 < u1 := Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_iff₀ hε1_pos).mpr <| by
    have := (div_lt_iff₀ h1Γ).mp hlt1; rw [mul_comm, mul_div_assoc', one_lt_div hΓ0]; linarith))
  have hev_u : ∀ᶠ ε in 𝓝[>] ε1, u1 / 2 < sqrt ((1 - Γ) / Γ - 1 / ε) :=
    (((continuousAt_const.sub (continuousAt_const.div continuousAt_id
      hε1_pos.ne')).sqrt).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi ε1))).eventually
      (Ioi_mem_nhds (by linarith : u1 / 2 < u1))
  have hev_l : ∀ᶠ ε in 𝓝[>] ε1, s * (1 + ε) < s * (1 + ε1) + 1 :=
    ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi ε1))).eventually
      (Iio_mem_nhds (by linarith : s * (1 + ε1) < s * (1 + ε1) + 1))
  rw [tendsto_atBot]; intro B
  refine (hev_u.and (hev_l.and (tendsto_atBot.mp (htan_bot.comp harg_tend)
    (min (-1) ((B - (s * (1 + ε1) + 1)) / (u1 / 2)))))).mono fun ε ⟨hu_gt, hl_lt, ht_le⟩ ↦ ?_
  have ht_neg : tan (doubleClampedTensileArg Γ s ε) < 0 :=
    lt_of_le_of_lt ht_le (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  have ht_bound : (u1 / 2) * tan (doubleClampedTensileArg Γ s ε) ≤ B - (s * (1 + ε1) + 1) := by
    have := mul_le_mul_of_nonneg_left (ht_le.trans (min_le_right _ _)) (by positivity : 0 ≤ u1 / 2)
    rwa [mul_div_cancel₀ _ (by positivity : u1 / 2 ≠ 0)] at this
  rw [doubleClampedTensileF_def]; nlinarith [hu_gt, ht_neg, ht_bound, hl_lt]

/-- Critical tensile strain `ε_{Rt}^{(dc)}(Γ, s)` of a double-clamped Reissner bar, defined as the
infimum (unique element when `0 < Γ < 1` and `0 < s`) of the root set of `doubleClampedTensileF` in
`(doubleClampedPole1 Γ s, reissnerTensileStrain Γ s)`. -/
def doubleClampedTensileStrain (Γ s : ℝ) : ℝ :=
  sInf {ε ∈ Ioo (doubleClampedPole1 Γ s) (reissnerTensileStrain Γ s) |
    doubleClampedTensileF Γ s ε = 0}
theorem doubleClampedTensileStrain_def (Γ s : ℝ) : doubleClampedTensileStrain Γ s =
    sInf {ε ∈ Ioo (doubleClampedPole1 Γ s) (reissnerTensileStrain Γ s) |
      doubleClampedTensileF Γ s ε = 0} := rfl

/-- Existence, uniqueness, strict ordering
`simplySupportedTensileStrain Γ < doubleClampedPole1 Γ s < doubleClampedTensileStrain Γ s <
reissnerTensileStrain Γ s`, and negative-cosine property of `doubleClampedTensileStrain Γ s`. -/
theorem doubleClampedTensileStrain_spec {Γ s : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ < 1) (hs : 0 < s) :
    let ε_dc := doubleClampedTensileStrain Γ s
    (∃! ε, ε ∈ Ioo (Γ / (1 - Γ)) (reissnerTensileStrain Γ s) ∧ doubleClampedTensileF Γ s ε = 0) ∧
      simplySupportedTensileStrain Γ < doubleClampedPole1 Γ s ∧
      doubleClampedPole1 Γ s < ε_dc ∧
      ε_dc < reissnerTensileStrain Γ s ∧
      doubleClampedTensileF Γ s ε_dc = 0 ∧
      cos (doubleClampedTensileArg Γ s ε_dc) < 0 ∧
      ∀ ε ∈ Icc (Γ / (1 - Γ)) (reissnerTensileStrain Γ s),
        doubleClampedTensileF Γ s ε = 0 ↔ ε = ε_dc := by
  intro ε_dc
  obtain ⟨hlt1, hlt2, _, harg1, _, _⟩ := doubleClampedPole1_and_arg_special hΓ0 hΓ1 hs
  obtain ⟨htend_bot, _, hend_pos⟩ := doubleClampedTensileF_tendsto_pole_right_and_end_pos hΓ0 hΓ1 hs
  have hpos_below := (doubleClampedTensileF_pos_below_pole hΓ0 hΓ1 hs).2.2
  have hmono_above := doubleClampedTensileF_strictMonoOn_above_pole hΓ0 hΓ1 hs
  set ε1 := doubleClampedPole1 Γ s; set εRt := reissnerTensileStrain Γ s
  have hF_pole_pos : 0 < doubleClampedTensileF Γ s ε1 := by
    rw [doubleClampedTensileF_def, harg1, Real.tan_pi_div_two, mul_zero, zero_add]
    exact mul_pos hs (by linarith [div_pos hΓ0 (sub_pos.mpr hΓ1), hlt1])
  obtain ⟨ε_low, ⟨hlow_gt, hlow_lt⟩, hF_low_neg⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT hlt2)
      ((tendsto_atBot.mp htend_bot (-1)).mono fun _ h ↦
        lt_of_le_of_lt h (by norm_num : (-1 : ℝ) < 0))).exists
  have hcont_Icc : ContinuousOn (doubleClampedTensileF Γ s) (Icc ε_low εRt) := fun x hx ↦
    (hasDerivAt_doubleClampedTensileF_pos hΓ0 hΓ1 hs (hlow_gt.trans_le hx.1)
      (doubleClampedArg_cos_neg hΓ0 hΓ1 hs ⟨hlow_gt.trans_le hx.1, hx.2⟩).ne
      ).choose_spec.2.continuousAt.continuousWithinAt
  obtain ⟨r, hr_mem, hFr⟩ :=
    intermediate_value_Icc hlow_lt.le hcont_Icc ⟨hF_low_neg.le, hend_pos.le⟩
  have hr_gt : ε1 < r := hlow_gt.trans_le hr_mem.1
  have hr_lt : r < εRt := lt_of_le_of_ne hr_mem.2 fun heq ↦ by rw [heq] at hFr; linarith
  have hiff_all : ∀ ε ∈ Icc (Γ / (1 - Γ)) εRt, doubleClampedTensileF Γ s ε = 0 ↔ ε = r := by
    intro ε hε; refine ⟨fun h0 ↦ ?_, fun heq ↦ heq ▸ hFr⟩
    rcases lt_trichotomy ε ε1 with hlt_p | rfl | hgt_p
    · exfalso; linarith [hpos_below ε ⟨hε.1, hlt_p⟩]
    · exfalso; linarith [hF_pole_pos]
    · exact hmono_above.injOn ⟨hgt_p, hε.2⟩ ⟨hr_gt, hr_lt.le⟩ (h0.trans hFr.symm)
  have hset_eq : {ε ∈ Ioo ε1 εRt | doubleClampedTensileF Γ s ε = 0} = {r} := by
    ext ε; exact ⟨fun ⟨⟨h1, h2⟩, h0⟩ ↦ (hiff_all ε ⟨(hlt1.trans h1).le, h2.le⟩).mp h0,
      fun h ↦ h ▸ ⟨⟨hr_gt, hr_lt⟩, hFr⟩⟩
  rw [show ε_dc = r by
    dsimp only [ε_dc]; rw [doubleClampedTensileStrain_def, hset_eq, csInf_singleton]]
  exact ⟨⟨r, ⟨⟨hlt1.trans hr_gt, hr_lt⟩, hFr⟩,
      fun y ⟨hy, hFy⟩ ↦ (hiff_all y ⟨hy.1.le, hy.2.le⟩).mp hFy⟩,
    by rwa [simplySupportedTensileStrain_def], hr_gt, hr_lt, hFr,
    doubleClampedArg_cos_neg hΓ0 hΓ1 hs ⟨hr_gt, hr_lt.le⟩, hiff_all⟩

/-- `EA · doubleClampedTensileStrain Γ (S.slenderness (L / 2))` is the exact smallest tensile load
magnitude at which `ReissnerLinearizedODE` with `LinearClampedClampedBC` admits a nontrivial `C^2`
mode. -/
theorem reissnerClampedClampedTensile_isLeast {S : SectionStiffness} (hS : S.IsPositive)
    (hΓ1 : S.stiffnessRatio < 1) {L : ℝ} (hL : 0 < L) :
    let P_dc := S.axial * doubleClampedTensileStrain S.stiffnessRatio (S.slenderness (L / 2))
    IsLeast {P_abs : ℝ | 0 < P_abs ∧ ∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
        DifferentiableOn ℝ δxs (Icc 0 L) ∧ DifferentiableOn ℝ δzs (Icc 0 L) ∧
        ContDiffOn ℝ 2 δφ (Icc 0 L) ∧
        ReissnerLinearizedODE S L (-P_abs) δZab δMab δxs δzs δφ ∧
        LinearClampedClampedBC L δxs δzs δφ ∧
        ∃ ξ ∈ Icc 0 L, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0} P_dc := by
  intro P_dc; have hEA := S.axial_pos hS; have hΓ0 := S.stiffnessRatio_pos hS
  set Γ := S.stiffnessRatio; set s := S.slenderness (L / 2)
  have hs := S.slenderness_pos hS (by positivity : 0 < L / 2)
  set ε_dc := doubleClampedTensileStrain Γ s
  obtain ⟨_, hss_lt, hpole_lt, hlt_Rt, hF_dc, hcos_dc, hiff_dc⟩ :=
    doubleClampedTensileStrain_spec hΓ0 hΓ1 hs
  rw [simplySupportedTensileStrain_def] at hss_lt
  have hεdc_gt : Γ / (1 - Γ) < ε_dc := hss_lt.trans hpole_lt
  obtain ⟨hosc_dc, _, hsec_dc⟩ := doubleClampedTensile_dimless_iff hS hΓ1 hL hεdc_gt
  refine ⟨⟨mul_pos hEA ((div_pos hΓ0 (sub_pos.mpr hΓ1)).trans hεdc_gt), by
    rw [show -P_dc = -S.axial * ε_dc by dsimp only [P_dc, ε_dc, Γ, s]; ring]
    exact (reissnerClampedClamped_nontrivial_iff hS hL hosc_dc).mpr
      (Or.inr (hsec_dc.mpr ⟨hcos_dc.ne, hF_dc⟩))⟩, ?_⟩
  rintro P_abs ⟨hP_pos, δZab, δMab, δxs, δzs, δφ, hx, hz, hφ, hlin, hbc, hnt⟩; by_contra! hlt
  set ε := P_abs / S.axial
  have hε_lt : ε < ε_dc := by dsimp only [ε]; rw [div_lt_iff₀ hEA]; linarith
  have hinv_β : S.axial * (Γ / (1 - Γ)) = 1 / S.reissnerBeta := by
    simpa [simplySupportedTensileStrain_def] using
      (simplySupportedTensileStrain_values hS hΓ1.ne).2.2.2.2
  rcases lt_trichotomy ε (Γ / (1 - Γ)) with h_hyp | h_deg | h_osc
  · exact subcritical_nontrivial_absurd hS hΓ1 hL (neg_lt_zero.mpr hP_pos)
      (by have := mul_lt_mul_of_pos_left h_hyp hEA
          rw [hinv_β, mul_div_cancel₀ _ hEA.ne'] at this; linarith)
      hx hz hφ hlin (Or.inr (Or.inr hbc)) hnt
  · exact degenerate_cf_cc_nontrivial_absurd hS hΓ1 hL (by
      have := congrArg (S.axial * ·) h_deg
      dsimp only [ε] at this; rw [mul_div_cancel₀ _ hEA.ne', hinv_β] at this; linarith)
      hx hz hφ hlin (Or.inr hbc) hnt
  · obtain ⟨hosc, hkL_eq, hsec_iff⟩ := doubleClampedTensile_dimless_iff hS hΓ1 hL h_osc
    rw [show -P_abs = -S.axial * ε by dsimp only [ε]; field_simp [hEA.ne']] at hlin
    have hdisj := (reissnerClampedClamped_nontrivial_iff hS hL hosc).mp
      ⟨δZab, δMab, δxs, δzs, δφ, hx, hz, hφ, hlin, hbc, hnt⟩
    obtain ⟨_, _, harg0, _, harg2, hmono_arg⟩ := doubleClampedPole1_and_arg_special hΓ0 hΓ1 hs
    rcases hdisj with hsin0 | hsec
    · rw [hkL_eq] at hsin0
      have harg_pos : 0 < doubleClampedTensileArg Γ (S.slenderness (L / 2)) ε := by
        rw [← harg0]; exact hmono_arg (le_rfl : Γ / (1 - Γ) ∈ Ici _) h_osc.le h_osc
      have harg_lt_pi : doubleClampedTensileArg Γ (S.slenderness (L / 2)) ε < Real.pi := by
        rw [← harg2]
        exact hmono_arg h_osc.le (h_osc.trans (hε_lt.trans hlt_Rt)).le (hε_lt.trans hlt_Rt)
      exact (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt_pi).ne' hsin0
    · exact hε_lt.ne ((hiff_dc ε ⟨h_osc.le, (hε_lt.trans hlt_Rt).le⟩).mp (hsec_iff.mp hsec).2)

/-! ### 3. Tensile Bifurcation Eigenmodes and Counterexamples -/

/-- Rotation mode `δφ(ξ) = A sin(π ξ / (2 L))` of a cantilever Reissner bar at tensile
bifurcation. -/
def cantileverTensilePhi (L A ξ : ℝ) : ℝ := A * sin (Real.pi * ξ / (2 * L))
theorem cantileverTensilePhi_def (L A : ℝ) :
    cantileverTensilePhi L A = fun ξ ↦ A * sin (Real.pi * ξ / (2 * L)) := rfl
@[simp, grind =] theorem cantileverTensilePhi_apply (L A ξ : ℝ) :
    cantileverTensilePhi L A ξ = A * sin (Real.pi * ξ / (2 * L)) := rfl

/-- Exact lateral deflection mode
`δz_s(ξ) = (√(1 + 4 (1 - Γ) π^2 / (Γ s^2)) - 1) (L A / π) (1 - cos(π ξ / (2 L)))`
of a cantilever Reissner bar at tensile bifurcation. -/
def cantileverTensileZs (Γ s L A ξ : ℝ) : ℝ :=
  (sqrt (1 + 4 * (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2)) - 1) * (L * A / Real.pi) *
    (1 - cos (Real.pi * ξ / (2 * L)))
theorem cantileverTensileZs_def (Γ s L A : ℝ) : cantileverTensileZs Γ s L A = fun ξ ↦
    (sqrt (1 + 4 * (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2)) - 1) * (L * A / Real.pi) *
      (1 - cos (Real.pi * ξ / (2 * L))) := rfl
@[simp, grind =] theorem cantileverTensileZs_apply (Γ s L A ξ : ℝ) :
    cantileverTensileZs Γ s L A ξ = (sqrt (1 + 4 * (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2)) - 1) *
      (L * A / Real.pi) * (1 - cos (Real.pi * ξ / (2 * L))) := rfl

/-- Printed cantilever deflection expression `(√(1 + (1 - Γ) π^2 / (Γ s^2)) - 1) (L A / π)
(1 - cos(π ξ / (2 L)))` omitting the factor `4` under the radical. -/
def printedCantileverTensileZs (Γ s L A ξ : ℝ) : ℝ :=
  (sqrt (1 + (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2)) - 1) * (L * A / Real.pi) *
    (1 - cos (Real.pi * ξ / (2 * L)))
theorem printedCantileverTensileZs_def (Γ s L A : ℝ) :
    printedCantileverTensileZs Γ s L A = fun ξ ↦
      (sqrt (1 + (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2)) - 1) * (L * A / Real.pi) *
        (1 - cos (Real.pi * ξ / (2 * L))) := rfl
@[simp, grind =] theorem printedCantileverTensileZs_apply (Γ s L A ξ : ℝ) :
    printedCantileverTensileZs Γ s L A ξ = (sqrt (1 + (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2)) - 1) *
      (L * A / Real.pi) * (1 - cos (Real.pi * ξ / (2 * L))) := rfl

private lemma cantilever_betaP_eq {S : SectionStiffness} (hS : S.IsPositive)
    (hΓ1 : S.stiffnessRatio < 1) {L : ℝ} (hL : 0 < L) :
    let Γ := S.stiffnessRatio; let s := S.slenderness (2 * L)
    let P := -reissnerTensileLoadCantilever S L
    let d := sqrt (1 + 4 * (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2))
    P = -S.axial * reissnerTensileStrain Γ s ∧ -(1 + S.reissnerBeta * P) = (d - 1) / 2 := by
  intro Γ s P d; have hEA := S.axial_pos hS; have hGA := S.shear_pos hS
  have hΓ0 := S.stiffnessRatio_pos hS; have h1Γ : 0 < 1 - Γ := sub_pos.mpr hΓ1
  have hP : P = -S.axial * reissnerTensileStrain Γ s := by
    dsimp only [P, Γ, s]; rw [(reissnerTensileLoadCantilever_root_and_strain hS hΓ1 hL).2.1]; ring
  refine ⟨hP, ?_⟩
  rw [hP, S.reissnerBeta_eq_div_stiffnessRatio hEA.ne' hGA.ne', reissnerTensileStrain_def]
  change -(1 + (1 - Γ) / (Γ * S.axial) * (-S.axial * ((Γ / (2 * (1 - Γ))) * (1 + d)))) =
    (d - 1) / 2
  dsimp only [Γ]; field_simp [hΓ0.ne', hEA.ne', h1Γ.ne']; ring

private lemma hasDerivWithinAt_cantilever_arg (L ξ : ℝ) :
    HasDerivWithinAt (fun r ↦ Real.pi * r / (2 * L)) (Real.pi / (2 * L)) (I0 L) ξ :=
  (((hasDerivWithinAt_id ξ (I0 L)).const_mul Real.pi).div_const (2 * L)).congr_deriv (by ring)

private lemma derivWithin_cantilever_one_sub_cos {L c A ξ : ℝ} (hL : 0 < L) (hξ : ξ ∈ I0 L) :
    ∂[L](fun r ↦ c * (L * A / Real.pi) * (1 - cos (Real.pi * r / (2 * L)))) ξ =
      (c / 2) * (A * sin (Real.pi * ξ / (2 * L))) :=
  (((((hasDerivWithinAt_const ξ (I0 L) (1 : ℝ)).fun_sub
    (hasDerivWithinAt_cantilever_arg L ξ).cos).const_mul
    (c * (L * A / Real.pi)))).congr_deriv
    (by field_simp [hL.ne', Real.pi_pos.ne']; ring)).derivWithin (uniqueDiffOn_Icc hL ξ hξ)

/-- The cantilever tensile eigenmode `(0, cantileverTensileZs, cantileverTensilePhi)` solves
`ReissnerLinearizedODE` and `LinearClampedFreeBC` at `P = -reissnerTensileLoadCantilever`, satisfies
`δz_s(ξ) > 0` on `(0, L]` when `0 < A`, and has constant shear-to-Euler angle ratio
`1 + 2 (1 + ε_{Rt}) / (√(1 + 4 (1 - Γ) π^2 / (Γ s^2)) - 1)`. -/
theorem cantileverTensileEigenmode_solves {S : SectionStiffness} (hS : S.IsPositive)
    (hΓ1 : S.stiffnessRatio < 1) {L : ℝ} (hL : 0 < L) (A : ℝ) :
    let Γ := S.stiffnessRatio; let s := S.slenderness (2 * L)
    let P := -reissnerTensileLoadCantilever S L
    let δzs := cantileverTensileZs Γ s L A; let δφ := cantileverTensilePhi L A
    let d := sqrt (1 + 4 * (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2))
    let ε_Rt := reissnerTensileStrain Γ s
    ReissnerLinearizedODE S L P 0 (P * δzs L) (fun _ ↦ 0) δzs δφ ∧
      LinearClampedFreeBC L P 0 (P * δzs L) (fun _ ↦ 0) δzs δφ ∧
      (0 < A → ∀ ξ ∈ Ioc 0 L, 0 < δzs ξ) ∧
      ∀ ξ ∈ Icc 0 L, δφ ξ ≠ 0 →
        (δφ ξ + ∂[L](δzs) ξ / (1 + ε_Rt)) / (∂[L](δzs) ξ / (1 + ε_Rt)) =
          1 + 2 * (1 + ε_Rt) / (d - 1) := by
  intro Γ s P δzs δφ d ε_Rt; have hud := uniqueDiffOn_Icc hL; have hpi := Real.pi_pos
  have hEA := S.axial_pos hS; have hEI := S.bending_pos hS; have hΓ0 := S.stiffnessRatio_pos hS
  have h1Γ : 0 < 1 - Γ := sub_pos.mpr hΓ1
  have hs := S.slenderness_pos hS (by positivity : 0 < 2 * L)
  have hd_gt : 1 < d := by
    dsimp only [d]; rw [Real.lt_sqrt zero_le_one]
    linarith [show 0 < 4 * (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2) by positivity]
  have hd_sq : d ^ 2 = 1 + 4 * (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2) := Real.sq_sqrt (by positivity)
  obtain ⟨hP_strain, hβP⟩ := cantilever_betaP_eq hS hΓ1 hL
  have hs_sq : s ^ 2 = 4 * L ^ 2 * S.axial / S.bending := by
    have h := S.sq_slenderness hS (2 * L); dsimp only [s]; rw [h]; ring
  have hdz_deriv (ξ : ℝ) (hξ : ξ ∈ I0 L) : ∂[L](δzs) ξ = (d - 1) / 2 * δφ ξ :=
    derivWithin_cantilever_one_sub_cos hL hξ
  have hzL : δzs L = (d - 1) * (L * A / Real.pi) := by
    dsimp only [δzs]; rw [cantileverTensileZs_apply]
    change (d - 1) * (L * A / Real.pi) * (1 - cos (Real.pi * L / (2 * L))) = _
    rw [show Real.pi * L / (2 * L) = Real.pi / 2 by field_simp [hL.ne'], Real.cos_pi_div_two]; ring
  rw [ReissnerLinearizedODE_def, LinearClampedFreeBC_def]
  refine ⟨fun ξ hξ ↦ ⟨(hasDerivWithinAt_const ξ (I0 L) (0 : ℝ)).derivWithin (hud ξ hξ), ?_, ?_⟩,
    ⟨rfl, by simp [δzs], by simp [δφ], rfl, rfl⟩, fun hA ξ hξ ↦ ?_, fun ξ hξ hφ_ne ↦ ?_⟩
  · rw [hdz_deriv ξ hξ, show -(P * δφ ξ + 0) / S.shear - (1 - P / S.axial) * δφ ξ =
        -(1 + S.reissnerBeta * P) * δφ ξ by rw [S.reissnerBeta_def]; ring]
    exact congrArg (· * δφ ξ) hβP.symm
  · have hdφ : ∂[L](δφ) ξ = A * (Real.pi / (2 * L)) * cos (Real.pi * ξ / (2 * L)) := by
      dsimp only [δφ]; rw [cantileverTensilePhi_def]
      exact ((((hasDerivWithinAt_cantilever_arg L ξ).sin.const_mul A).congr_deriv
        (by ring)).derivWithin (hud ξ hξ))
    rw [hdφ, hzL]; dsimp only [δzs]; rw [cantileverTensileZs_apply]
    change A * (Real.pi / (2 * L)) * cos (Real.pi * ξ / (2 * L)) =
      (-(P * ((d - 1) * (L * A / Real.pi))) + P * ((d - 1) * (L * A / Real.pi) *
        (1 - cos (Real.pi * ξ / (2 * L)))) - 0 * (1 - P / S.axial) * ξ) / S.bending
    have hPd : -P * (d - 1) = S.axial * (2 * Real.pi ^ 2 / s ^ 2) := by
      dsimp only [P]; rw [hP_strain, reissnerTensileStrain_def]
      change -(-S.axial * ((Γ / (2 * (1 - Γ))) * (1 + d))) * (d - 1) = _
      rw [show -(-S.axial * (Γ / (2 * (1 - Γ)) * (1 + d))) * (d - 1) =
          S.axial * (Γ / (2 * (1 - Γ))) * ((1 + d) * (d - 1)) by ring,
        show (1 + d) * (d - 1) = 4 * (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2) by nlinarith [hd_sq]]
      dsimp only [Γ, s]; field_simp [hΓ0.ne', h1Γ.ne', hs.ne']; ring
    have hEI_s : S.axial / (s ^ 2 * S.bending) = 1 / (4 * L ^ 2) := by
      rw [hs_sq]; field_simp [hEA.ne', hEI.ne', hL.ne']
    calc A * (Real.pi / (2 * L)) * cos (Real.pi * ξ / (2 * L))
        = (S.axial / (s ^ 2 * S.bending)) * (2 * Real.pi ^ 2) * (L * A / Real.pi) *
            cos (Real.pi * ξ / (2 * L)) := by rw [hEI_s]; field_simp [hL.ne', hpi.ne']; ring
      _ = ((-P * (d - 1)) / S.bending) * (L * A / Real.pi) *
            cos (Real.pi * ξ / (2 * L)) := by rw [hPd]; field_simp [hs.ne', hEI.ne']
      _ = _ := by ring
  · dsimp only [δzs]; rw [cantileverTensileZs_apply]
    change 0 < (d - 1) * (L * A / Real.pi) * (1 - cos (Real.pi * ξ / (2 * L)))
    have harg_pos : 0 < Real.pi * ξ / (2 * L) := div_pos (mul_pos hpi hξ.1) (by positivity)
    exact mul_pos (mul_pos (sub_pos.mpr hd_gt) (by positivity)) (sub_pos.mpr <| by
      rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨harg_pos.le, by
        rw [div_le_iff₀ (by positivity : 0 < 2 * L)]
        linarith [mul_le_mul_of_nonneg_left hξ.2 hpi.le, mul_pos hpi hL]⟩ harg_pos)
  · rw [hdz_deriv ξ hξ]
    have h1ε_pos : 0 < 1 + ε_Rt := by
      have := (reissnerTensileStrain_gt_and_tendsto hΓ0 hΓ1).1 hs
      rw [simplySupportedTensileStrain_def] at this; linarith [div_pos hΓ0 h1Γ]
    field_simp [hφ_ne, h1ε_pos.ne', (sub_pos.mpr hd_gt).ne']; ring

/-- Benchmark bounds at `Γ = 1 / 3` and `s = 20`: `reissnerTensileStrain (1 / 3) 20 ∈
(0.5235, 0.5237)` and the cantilever shear-to-Euler angle ratio lies in `(33.32, 33.34)`. -/
theorem cantileverTensile_benchmark_ratio :
    let ε_Rt := reissnerTensileStrain (1 / 3) 20
    let d := sqrt (1 + 4 * (1 - (1 / 3 : ℝ)) * Real.pi ^ 2 / ((1 / 3 : ℝ) * 20 ^ 2))
    (0.5235 : ℝ) < ε_Rt ∧ ε_Rt < 0.5237 ∧ (33.32 : ℝ) < 1 + 2 * (1 + ε_Rt) / (d - 1) ∧
      1 + 2 * (1 + ε_Rt) / (d - 1) < 33.34 := by
  intro ε_Rt d; have hpi_lo := Real.pi_gt_d6; have hpi_hi := Real.pi_lt_d6
  have hd_eq : d = sqrt (1 + Real.pi ^ 2 / 50) := by dsimp only [d]; congr 1; ring
  have hd_lo : (1.094254 : ℝ) < d := by rw [hd_eq, Real.lt_sqrt (by norm_num)]; nlinarith [hpi_lo]
  have hd_hi : d < 1.094255 := by
    rw [hd_eq, Real.sqrt_lt' (by norm_num)]; nlinarith [hpi_hi, Real.pi_pos]
  have hε_eq : ε_Rt = (1 + d) / 4 := by
    dsimp only [ε_Rt]; rw [reissnerTensileStrain_def, hd_eq,
      show 1 + 4 * (1 - (1 / 3 : ℝ)) * Real.pi ^ 2 / ((1 / 3 : ℝ) * 20 ^ 2) =
        1 + Real.pi ^ 2 / 50 by ring]; ring
  have hd1_pos : 0 < d - 1 := by linarith
  exact ⟨by rw [hε_eq]; linarith, by rw [hε_eq]; linarith,
    by rw [hε_eq]; linarith [(lt_div_iff₀ hd1_pos).mpr (by linarith :
      (32.32 : ℝ) * (d - 1) < 2 * (1 + (1 + d) / 4))],
    by rw [hε_eq]; linarith [(div_lt_iff₀ hd1_pos).mpr (by linarith :
      2 * (1 + (1 + d) / 4) < (32.34 : ℝ) * (d - 1))]⟩

/-- Counterexample showing that for every positive section `S` with `Γ < 1`, `0 < L`, and `A ≠ 0`
— and concretely on `SectionStiffness.isotropicRectangular 1 (1 / 4) 1 (√3 / 5)` (`Γ = 1 / 3,
s = 20`) and `SectionStiffness.isotropicRectangular 1 (1 / 4) 1 (2 * √3 / 5)` (`Γ = 1 / 3,
s = 10`) — `printedCantileverTensileZs` fails `ReissnerLinearizedODE` for every `(δZab, δMab,
δxs)`. -/
theorem printedCantileverTensileZs_not_solution :
    (∀ {S : SectionStiffness} {L A : ℝ}, S.IsPositive → S.stiffnessRatio < 1 → 0 < L → A ≠ 0 →
      ∀ δZab δMab : ℝ, ∀ δxs : ℝ → ℝ,
        ¬ ReissnerLinearizedODE S L (-reissnerTensileLoadCantilever S L) δZab δMab δxs
          (printedCantileverTensileZs S.stiffnessRatio (S.slenderness (2 * L)) L A)
          (cantileverTensilePhi L A)) ∧
    (let S20 := SectionStiffness.isotropicRectangular 1 (1 / 4) 1 (sqrt 3 / 5);
      S20.IsPositive ∧ S20.stiffnessRatio = 1 / 3 ∧ S20.slenderness 2 = 20 ∧
        ∀ δZab δMab : ℝ, ∀ δxs : ℝ → ℝ,
          ¬ ReissnerLinearizedODE S20 1 (-reissnerTensileLoadCantilever S20 1) δZab δMab δxs
            (printedCantileverTensileZs (1 / 3) 20 1 1) (cantileverTensilePhi 1 1)) ∧
    (let S10 := SectionStiffness.isotropicRectangular 1 (1 / 4) 1 (2 * sqrt 3 / 5);
      S10.IsPositive ∧ S10.stiffnessRatio = 1 / 3 ∧ S10.slenderness 2 = 10 ∧
        ∀ δZab δMab : ℝ, ∀ δxs : ℝ → ℝ,
          ¬ ReissnerLinearizedODE S10 1 (-reissnerTensileLoadCantilever S10 1) δZab δMab δxs
            (printedCantileverTensileZs S10.stiffnessRatio (S10.slenderness 2) 1 1)
            (cantileverTensilePhi 1 1)) := by
  have hgen : ∀ {S : SectionStiffness} {L A : ℝ}, S.IsPositive → S.stiffnessRatio < 1 →
      0 < L → A ≠ 0 → ∀ δZab δMab : ℝ, ∀ δxs : ℝ → ℝ,
        ¬ ReissnerLinearizedODE S L (-reissnerTensileLoadCantilever S L) δZab δMab δxs
          (printedCantileverTensileZs S.stiffnessRatio (S.slenderness (2 * L)) L A)
          (cantileverTensilePhi L A) := by
    intro S L A hS hΓ1 hL hA δZab δMab δxs hlin; rw [ReissnerLinearizedODE_def] at hlin
    have hGA := S.shear_pos hS; set Γ := S.stiffnessRatio; set s := S.slenderness (2 * L)
    have hΓ0 := S.stiffnessRatio_pos hS; have h1Γ : 0 < 1 - Γ := sub_pos.mpr hΓ1
    have hs := S.slenderness_pos hS (by positivity : 0 < 2 * L)
    set X := (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2)
    have hX_pos : 0 < X := by dsimp only [X]; positivity
    set d4 := sqrt (1 + 4 * X); set d1 := sqrt (1 + X)
    have hd_lt : d1 < d4 := Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hdz_p (ξ : ℝ) (hξ : ξ ∈ I0 L) : ∂[L](printedCantileverTensileZs Γ s L A) ξ =
        (d1 - 1) / 2 * (A * sin (Real.pi * ξ / (2 * L))) := by
      rw [printedCantileverTensileZs_def]
      simpa [d1, X] using derivWithin_cantilever_one_sub_cos (c := d1 - 1) (A := A) hL hξ
    have heq0 := (hlin 0 ⟨le_rfl, hL.le⟩).2.1
    rw [hdz_p 0 ⟨le_rfl, hL.le⟩, cantileverTensilePhi_apply] at heq0
    simp only [mul_zero, zero_div, Real.sin_zero, zero_add, sub_zero] at heq0
    have hZ0 : δZab = 0 := by
      have : -δZab / S.shear = 0 := heq0.symm
      rw [div_eq_zero_iff] at this; linarith [this.resolve_right hGA.ne']
    have heqL := (hlin L ⟨hL.le, le_rfl⟩).2.1
    rw [hdz_p L ⟨hL.le, le_rfl⟩, cantileverTensilePhi_apply, hZ0,
      show Real.pi * L / (2 * L) = Real.pi / 2 by field_simp [hL.ne'], Real.sin_pi_div_two, mul_one,
      show -((-reissnerTensileLoadCantilever S L) * A + 0) / S.shear -
        (1 - (-reissnerTensileLoadCantilever S L) / S.axial) * A =
        -(1 + S.reissnerBeta * (-reissnerTensileLoadCantilever S L)) * A by
        rw [S.reissnerBeta_def]; ring] at heqL
    have hβP := (cantilever_betaP_eq hS hΓ1 hL).2
    rw [show sqrt (1 + 4 * (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2)) = d4 by
      dsimp only [d4, X]; congr 1; ring] at hβP; rw [hβP] at heqL
    exact (by linarith [hd_lt] : (d1 - d4) / 2 ≠ 0)
      ((mul_eq_zero.mp (by linarith : ((d1 - d4) / 2) * A = 0)).resolve_right hA)
  have hs3_pos : 0 < sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrect (h : ℝ) (hh : 0 < h) :
      let S := SectionStiffness.isotropicRectangular 1 (1 / 4) 1 h
      S.IsPositive ∧ S.stiffnessRatio = 1 / 3 ∧ S.slenderness 2 = 4 * sqrt 3 / h := by
    refine ⟨SectionStiffness.isPositive_isotropicRectangular (ν := (1 / 4 : ℝ)) zero_lt_one
        (by norm_num) zero_lt_one hh,
      SectionStiffness.isotropicRectangular_stiffnessRatio_quarter
        one_ne_zero one_ne_zero hh.ne', ?_⟩
    have h21 := SectionStiffness.isotropicRectangular_slenderness_two (E := 1) (ν := 1 / 4)
      (b := 1) (h := h) 1 zero_lt_one zero_lt_one hh; rwa [mul_one, mul_one] at h21
  obtain ⟨hS20, hΓ20, hs20_raw⟩ := hrect (sqrt 3 / 5) (by positivity)
  have hs20 : (SectionStiffness.isotropicRectangular 1 (1 / 4) 1 (sqrt 3 / 5)).slenderness 2 = 20 :=
    by rw [hs20_raw]; field_simp [hs3_pos.ne']; ring
  obtain ⟨hS10, hΓ10, hs10_raw⟩ := hrect (2 * sqrt 3 / 5) (by positivity)
  have hs10 : (SectionStiffness.isotropicRectangular 1 (1 / 4) 1 (2 * sqrt 3 / 5)).slenderness 2 =
      10 := by rw [hs10_raw]; field_simp [hs3_pos.ne']; ring
  exact ⟨hgen, ⟨hS20, hΓ20, hs20, fun δZab δMab δxs ↦ by
      have h := hgen hS20 (by rw [hΓ20]; norm_num) zero_lt_one one_ne_zero δZab δMab δxs
      rwa [hΓ20, show 2 * (1 : ℝ) = 2 by ring, hs20] at h⟩,
    ⟨hS10, hΓ10, hs10, fun δZab δMab δxs ↦ by
      have h := hgen hS10 (by rw [hΓ10]; norm_num) zero_lt_one one_ne_zero δZab δMab δxs
      rwa [show 2 * (1 : ℝ) = 2 by ring] at h⟩⟩

/-- Simply supported tensile eigenmode `(δx_s, δz_s, δφ) = (0, 0, A)` at
`P = -EA · simplySupportedTensileStrain Γ`. -/
theorem simplySupportedTensileEigenmode_solves {S : SectionStiffness} (hS : S.IsPositive)
    (hΓ1 : S.stiffnessRatio < 1) {L : ℝ} (hL : 0 < L) (A : ℝ) :
    let P := -S.axial * simplySupportedTensileStrain S.stiffnessRatio
    ReissnerLinearizedODE S L P 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ A) ∧
      LinearSimplySupportedBC L 0 0 (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro P; have hβ := (S.reissnerBeta_pos_iff_stiffnessRatio_lt_one hS).mpr hΓ1
  have hdeg : 1 + S.reissnerBeta * P = 0 := by
    dsimp only [P]; rw [neg_mul, (simplySupportedTensileStrain_values hS hΓ1.ne).2.2.2.2]
    field_simp [hβ.ne']; ring
  exact ((reissnerDegenerate_solutions hS hL hdeg).2.2 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ A)
    (differentiableOn_const 0) (differentiableOn_const 0) (differentiableOn_const A)).mpr
    ⟨rfl, rfl, A, fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩

/-- Normalized coordinate `ξ̃ = 2 ξ / L - 1 ∈ [-1, 1]` on a double-clamped bar. -/
def doubleClampedNormCoord (L ξ : ℝ) : ℝ := 2 * ξ / L - 1
theorem doubleClampedNormCoord_def (L : ℝ) : doubleClampedNormCoord L = fun ξ ↦ 2 * ξ / L - 1 := rfl
@[simp, grind =] theorem doubleClampedNormCoord_apply (L ξ : ℝ) :
    doubleClampedNormCoord L ξ = 2 * ξ / L - 1 := rfl

/-- Auxiliary dimensionless half-angle
`κ = s √(((1 - Γ) / Γ · ε_{Rt}^{(dc)} - 1) ε_{Rt}^{(dc)})` of the double-clamped tensile
eigenmode. -/
def doubleClampedTensileKappa (Γ s : ℝ) : ℝ :=
  doubleClampedTensileArg Γ s (doubleClampedTensileStrain Γ s)
theorem doubleClampedTensileKappa_def (Γ s : ℝ) : doubleClampedTensileKappa Γ s =
    doubleClampedTensileArg Γ s (doubleClampedTensileStrain Γ s) := rfl

/-- Printed auxiliary parameter `κ_printed = (s / 2) √(((1 - Γ) / Γ · ε_{Rt}^{(dc)} - 1)
ε_{Rt}^{(dc)})` with factor `s / 2` in place of `s`. -/
def printedDoubleClampedKappa (Γ s : ℝ) : ℝ :=
  (s / 2) * sqrt (((1 - Γ) / Γ * doubleClampedTensileStrain Γ s - 1) *
    doubleClampedTensileStrain Γ s)
theorem printedDoubleClampedKappa_def (Γ s : ℝ) : printedDoubleClampedKappa Γ s =
    (s / 2) * sqrt (((1 - Γ) / Γ * doubleClampedTensileStrain Γ s - 1) *
      doubleClampedTensileStrain Γ s) := rfl

/-- Double-clamped tensile rotation mode `δφ(ξ) = (A / (1 - cos κ)) (cos(κ ξ̃) - cos κ)`. -/
def doubleClampedTensilePhi (Γ s L A ξ : ℝ) : ℝ :=
  let κ := doubleClampedTensileKappa Γ s
  (A / (1 - cos κ)) * (cos (κ * doubleClampedNormCoord L ξ) - cos κ)
theorem doubleClampedTensilePhi_def (Γ s L A : ℝ) : doubleClampedTensilePhi Γ s L A = fun ξ ↦
    let κ := doubleClampedTensileKappa Γ s
    (A / (1 - cos κ)) * (cos (κ * doubleClampedNormCoord L ξ) - cos κ) := rfl
@[simp, grind =] theorem doubleClampedTensilePhi_apply (Γ s L A ξ : ℝ) :
    doubleClampedTensilePhi Γ s L A ξ = (A / (1 - cos (doubleClampedTensileKappa Γ s))) *
      (cos (doubleClampedTensileKappa Γ s * doubleClampedNormCoord L ξ) -
        cos (doubleClampedTensileKappa Γ s)) := rfl

/-- Exact double-clamped tensile lateral deflection mode
`δz_s(ξ) = (L A / (1 - cos κ)) ((κ / (2 s^2 ε_{dc})) (sin κ + sin(κ ξ̃)) +
(1 + ε_{dc}) ((1 + ξ̃) / 2) cos κ)`. -/
def doubleClampedTensileZs (Γ s L A ξ : ℝ) : ℝ :=
  let ε := doubleClampedTensileStrain Γ s; let κ := doubleClampedTensileKappa Γ s
  let ξt := doubleClampedNormCoord L ξ
  (L * A / (1 - cos κ)) *
    ((κ / (2 * s ^ 2 * ε)) * (sin κ + sin (κ * ξt)) + (1 + ε) * ((1 + ξt) / 2) * cos κ)
theorem doubleClampedTensileZs_def (Γ s L A : ℝ) : doubleClampedTensileZs Γ s L A = fun ξ ↦
    let ε := doubleClampedTensileStrain Γ s; let κ := doubleClampedTensileKappa Γ s
    let ξt := doubleClampedNormCoord L ξ
    (L * A / (1 - cos κ)) *
      ((κ / (2 * s ^ 2 * ε)) * (sin κ + sin (κ * ξt)) + (1 + ε) * ((1 + ξt) / 2) * cos κ) := rfl
@[simp, grind =] theorem doubleClampedTensileZs_apply (Γ s L A ξ : ℝ) :
    doubleClampedTensileZs Γ s L A ξ =
      (L * A / (1 - cos (doubleClampedTensileKappa Γ s))) *
        ((doubleClampedTensileKappa Γ s / (2 * s ^ 2 * doubleClampedTensileStrain Γ s)) *
          (sin (doubleClampedTensileKappa Γ s) +
            sin (doubleClampedTensileKappa Γ s * doubleClampedNormCoord L ξ)) +
          (1 + doubleClampedTensileStrain Γ s) * ((1 + doubleClampedNormCoord L ξ) / 2) *
            cos (doubleClampedTensileKappa Γ s)) := rfl

/-- Printed double-clamped deflection expression with trigonometric coefficient `2 κ / (s^2 ε)`. -/
def printedDoubleClampedZs (κ ε L s A ξ : ℝ) : ℝ :=
  let ξt := doubleClampedNormCoord L ξ
  (L * A / (1 - cos κ)) *
    ((2 * κ / (s ^ 2 * ε)) * (sin κ + sin (κ * ξt)) + (1 + ε) * ((1 + ξt) / 2) * cos κ)
theorem printedDoubleClampedZs_def (κ ε L s A : ℝ) : printedDoubleClampedZs κ ε L s A = fun ξ ↦
    let ξt := doubleClampedNormCoord L ξ
    (L * A / (1 - cos κ)) *
      ((2 * κ / (s ^ 2 * ε)) * (sin κ + sin (κ * ξt)) + (1 + ε) * ((1 + ξt) / 2) * cos κ) := rfl
@[simp, grind =] theorem printedDoubleClampedZs_apply (κ ε L s A ξ : ℝ) :
    printedDoubleClampedZs κ ε L s A ξ = (L * A / (1 - cos κ)) *
      ((2 * κ / (s ^ 2 * ε)) * (sin κ + sin (κ * doubleClampedNormCoord L ξ)) +
        (1 + ε) * ((1 + doubleClampedNormCoord L ξ) / 2) * cos κ) := rfl

private lemma doubleClampedKappa_key_bc {Γ s : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ < 1) (hs : 0 < s) :
    let ε := doubleClampedTensileStrain Γ s; let κ := doubleClampedTensileKappa Γ s
    (κ / (s ^ 2 * ε)) * sin κ + (1 + ε) * cos κ = 0 := by
  intro ε κ
  obtain ⟨_, hss_lt, hpole_lt, _, hF_dc, hcos_dc, _⟩ := doubleClampedTensileStrain_spec hΓ0 hΓ1 hs
  rw [simplySupportedTensileStrain_def] at hss_lt
  have hε_pos : 0 < ε := (div_pos hΓ0 (sub_pos.mpr hΓ1)).trans (hss_lt.trans hpole_lt)
  have hmul := doubleClampedF_mul_cos (Γ := Γ) (s := s) (ε := ε) hcos_dc.ne
  rw [hF_dc, zero_mul, ← doubleClampedTensileKappa_def] at hmul
  have hu_eq : sqrt ((1 - Γ) / Γ - 1 / ε) = s * (κ / (s ^ 2 * ε)) := by
    rw [show κ = s * ε * sqrt ((1 - Γ) / Γ - 1 / ε) from by
      dsimp only [κ]; rw [doubleClampedTensileKappa_def]; exact doubleClampedArg_eq_mul_u hε_pos]
    generalize sqrt ((1 - Γ) / Γ - 1 / ε) = u; field_simp [hs.ne', hε_pos.ne']
  change 0 = sqrt ((1 - Γ) / Γ - 1 / ε) * sin κ + s * (1 + ε) * cos κ at hmul
  rw [hu_eq] at hmul
  exact (mul_eq_zero.mp (by linarith : s * ((κ / (s ^ 2 * ε)) * sin κ + (1 + ε) * cos κ) = 0)
    ).resolve_left hs.ne'

/-- The double-clamped tensile eigenmode `(0, doubleClampedTensileZs, doubleClampedTensilePhi)`
solves `ReissnerLinearizedODE` and `LinearClampedClampedBC` at
`P = -EA · doubleClampedTensileStrain Γ s` (`s = S.slenderness (L / 2)`), attains `δφ(L / 2) = A`
and `δz_s(L / 2) = 0`, and is skew-symmetric in deflection (`δz_s(L - ξ) = -δz_s(ξ)`). -/
theorem doubleClampedTensileEigenmode_solves {S : SectionStiffness} (hS : S.IsPositive)
    (hΓ1 : S.stiffnessRatio < 1) {L : ℝ} (hL : 0 < L) (A : ℝ) :
    let Γ := S.stiffnessRatio; let s := S.slenderness (L / 2)
    let ε := doubleClampedTensileStrain Γ s; let κ := doubleClampedTensileKappa Γ s
    let P := -S.axial * ε; let cA := A / (1 - cos κ)
    let δZab := P * cA * cos κ; let δMab := -S.bending * cA * (2 * κ / L) * sin κ
    let δzs := doubleClampedTensileZs Γ s L A; let δφ := doubleClampedTensilePhi Γ s L A
    ReissnerLinearizedODE S L P δZab δMab (fun _ ↦ 0) δzs δφ ∧
      LinearClampedClampedBC L (fun _ ↦ 0) δzs δφ ∧
      δφ (L / 2) = A ∧ δzs (L / 2) = 0 ∧ ∀ ξ, δzs (L - ξ) = -δzs ξ := by
  intro Γ s ε κ P cA δZab δMab δzs δφ
  have hud := uniqueDiffOn_Icc hL; have hEA := S.axial_pos hS; have hEI := S.bending_pos hS
  have hΓ0 := S.stiffnessRatio_pos hS; have h1Γ : 0 < 1 - Γ := sub_pos.mpr hΓ1
  have hs := S.slenderness_pos hS (by positivity : 0 < L / 2)
  obtain ⟨_, hss_lt, hpole_lt, _, _, hcos_dc, _⟩ := doubleClampedTensileStrain_spec hΓ0 hΓ1 hs
  rw [simplySupportedTensileStrain_def] at hss_lt
  have hε_gt : Γ / (1 - Γ) < ε := hss_lt.trans hpole_lt
  have hε_pos : 0 < ε := (div_pos hΓ0 h1Γ).trans hε_gt
  have hcos_κ : cos κ < 0 := by dsimp only [κ]; rw [doubleClampedTensileKappa_def]; exact hcos_dc
  have h1_sub_cos : 1 - cos κ ≠ 0 := (by linarith [hcos_κ] : 0 < 1 - cos κ).ne'
  have hκ_sq : κ ^ 2 = s ^ 2 * (((1 - Γ) / Γ * ε - 1) * ε) := by
    have haε_gt : 1 < (1 - Γ) / Γ * ε := by
      have := (div_lt_iff₀ h1Γ).mp hε_gt; rw [div_mul_eq_mul_div, one_lt_div hΓ0]; linarith
    dsimp only [κ]; rw [doubleClampedTensileKappa_def, doubleClampedTensileArg_def, mul_pow,
      Real.sq_sqrt (mul_pos (sub_pos.mpr haε_gt) hε_pos).le]
  have hkey_bc := doubleClampedKappa_key_bc hΓ0 hΓ1 hs
  have hs_sq : s ^ 2 = L ^ 2 * S.axial / (4 * S.bending) := by
    have h := S.sq_slenderness hS (L / 2); dsimp only [s]; rw [h]; ring
  have hlin_ξt (ξ : ℝ) :
      HasDerivWithinAt (fun r ↦ κ * doubleClampedNormCoord L r) (2 * κ / L) (I0 L) ξ :=
    ((((((hasDerivWithinAt_id ξ (I0 L)).const_mul 2).div_const L).sub_const 1).const_mul
      κ).congr_deriv (by ring)).congr (fun _ _ ↦ rfl) rfl
  have hnc_add (r : ℝ) : (1 + doubleClampedNormCoord L r) / 2 = r / L := by
    rw [doubleClampedNormCoord_apply]; field_simp [hL.ne']; ring
  have hdz_at (ξ : ℝ) : HasDerivWithinAt δzs
      (cA * ((κ ^ 2 / (s ^ 2 * ε)) * cos (κ * doubleClampedNormCoord L ξ) +
        (1 + ε) * cos κ)) (I0 L) ξ :=
    ((((((hlin_ξt ξ).sin.const_add (sin κ)).const_mul (κ / (2 * s ^ 2 * ε))).fun_add
      ((((hasDerivWithinAt_id ξ (I0 L)).div_const L).const_mul (1 + ε)).mul_const
        (cos κ))).const_mul (L * cA)).congr_deriv
      (by field_simp [hL.ne', hs.ne', hε_pos.ne'])).congr
      (fun r _ ↦ by
        dsimp only [δzs, cA, κ, ε, id]; rw [doubleClampedTensileZs_apply, hnc_add]; ring)
      (by dsimp only [δzs, cA, κ, ε, id]; rw [doubleClampedTensileZs_apply, hnc_add]; ring)
  have hdφ_at (ξ : ℝ) : HasDerivWithinAt δφ
      (-cA * (2 * κ / L) * sin (κ * doubleClampedNormCoord L ξ)) (I0 L) ξ :=
    ((((hlin_ξt ξ).cos.sub_const (cos κ)).const_mul cA).congr_deriv (by ring)).congr
      (fun _ _ ↦ rfl) rfl
  rw [ReissnerLinearizedODE_def, LinearClampedClampedBC_def]
  refine ⟨fun ξ hξ ↦ ⟨(hasDerivWithinAt_const ξ (I0 L) (0 : ℝ)).derivWithin (hud ξ hξ), ?_, ?_⟩,
    ⟨rfl, by dsimp only [δzs]; rw [doubleClampedTensileZs_apply, doubleClampedNormCoord_apply]
             simp,
      by dsimp only [δφ]; rw [doubleClampedTensilePhi_apply, doubleClampedNormCoord_apply]; simp,
      by dsimp only [δzs]; rw [doubleClampedTensileZs_apply, doubleClampedNormCoord_apply,
          show 2 * L / L - 1 = 1 by field_simp [hL.ne']; ring, mul_one,
          show (1 + (1 : ℝ)) / 2 = 1 by norm_num]
         linear_combination (L * A / (1 - cos κ)) * hkey_bc,
      by dsimp only [δφ]; rw [doubleClampedTensilePhi_apply, doubleClampedNormCoord_apply,
          show 2 * L / L - 1 = 1 by field_simp [hL.ne']; ring, mul_one, sub_self, mul_zero]⟩,
    ?_, ?_, fun ξ ↦ ?_⟩
  · rw [(hdz_at ξ).derivWithin (hud ξ hξ), show κ ^ 2 / (s ^ 2 * ε) = (1 - Γ) / Γ * ε - 1 by
      rw [hκ_sq]; dsimp only [s]; field_simp [hs.ne', hε_pos.ne']]
    dsimp only [δφ, δZab, P, cA, κ, ε]; rw [doubleClampedTensilePhi_apply, show S.shear =
      Γ * S.axial by dsimp only [Γ]; rw [S.stiffnessRatio_def, div_mul_cancel₀ _ hEA.ne']]
    dsimp only [Γ]; field_simp [hEA.ne', hΓ0.ne', h1_sub_cos]; ring
  · have hzs_eq : δzs ξ = L * cA * ((κ / (2 * s ^ 2 * ε)) * (sin κ +
        sin (κ * doubleClampedNormCoord L ξ)) + (1 + ε) * (ξ / L) * cos κ) := by
      dsimp only [δzs, cA, κ, ε]; rw [doubleClampedTensileZs_apply, hnc_add]; ring
    rw [(hdφ_at ξ).derivWithin (hud ξ hξ), hzs_eq]
    dsimp only [δMab, δZab, P]; rw [show S.bending = L ^ 2 * S.axial / (4 * s ^ 2) by
      dsimp only [s]; rw [hs_sq]; field_simp [hEI.ne']]
    field_simp [hEA.ne', hL.ne', hs.ne', hε_pos.ne']
    linear_combination (4 * cA * κ * L * sin (κ * doubleClampedNormCoord L ξ)) *
      (by rw [← mul_pow, mul_inv_cancel₀ hs.ne', one_pow] : s ^ 2 * s⁻¹ ^ 2 = 1)
  · dsimp only [δφ]; rw [doubleClampedTensilePhi_apply, doubleClampedNormCoord_apply,
      show 2 * (L / 2) / L - 1 = 0 by field_simp [hL.ne']; ring, mul_zero, Real.cos_zero]
    exact div_mul_cancel₀ A h1_sub_cos
  · dsimp only [δzs]; rw [doubleClampedTensileZs_apply, doubleClampedNormCoord_apply,
      show 2 * (L / 2) / L - 1 = 0 by field_simp [hL.ne']; ring, mul_zero, Real.sin_zero, add_zero]
    linear_combination (L * A / (1 - cos κ) / 2) * hkey_bc
  · dsimp only [δzs]; rw [doubleClampedTensileZs_apply, doubleClampedTensileZs_apply,
      show doubleClampedNormCoord L (L - ξ) = -doubleClampedNormCoord L ξ by
        rw [doubleClampedNormCoord_apply, doubleClampedNormCoord_apply]; field_simp [hL.ne']; ring,
      mul_neg, Real.sin_neg]
    linear_combination (L * A / (1 - cos κ)) * hkey_bc

/-- Counterexample on the positive rectangular section
`S = SectionStiffness.isotropicRectangular 1 (1 / 4) 1 (1 / 6)` (`Γ = 1 / 3`, `h / L = 1 / 6`,
`L = 1`, `A = 1`) showing `printedDoubleClampedZs` violates the right-end boundary condition
`δz_s(1) = 0` both with `doubleClampedTensileKappa` and with `printedDoubleClampedKappa`. -/
theorem printedDoubleClampedZs_violates_right_bc :
    let S := SectionStiffness.isotropicRectangular 1 (1 / 4) 1 (1 / 6)
    let Γ := S.stiffnessRatio; let s := S.slenderness (1 / 2)
    let ε := doubleClampedTensileStrain Γ s
    S.IsPositive ∧ Γ = 1 / 3 ∧
      printedDoubleClampedZs (doubleClampedTensileKappa Γ s) ε 1 s 1 1 ≠ 0 ∧
      printedDoubleClampedZs (printedDoubleClampedKappa Γ s) ε 1 s 1 1 ≠ 0 ∧
      (∀ δxs δφ : ℝ → ℝ, ¬ LinearClampedClampedBC 1 δxs
        (printedDoubleClampedZs (doubleClampedTensileKappa Γ s) ε 1 s 1) δφ) ∧
      (∀ δxs δφ : ℝ → ℝ, ¬ LinearClampedClampedBC 1 δxs
        (printedDoubleClampedZs (printedDoubleClampedKappa Γ s) ε 1 s 1) δφ) := by
  intro S Γ s ε
  have hS := SectionStiffness.isPositive_isotropicRectangular (E := 1) (ν := (1 / 4 : ℝ))
    (b := 1) (h := 1 / 6) zero_lt_one (by norm_num) zero_lt_one (by norm_num)
  have hΓ : Γ = 1 / 3 := SectionStiffness.isotropicRectangular_stiffnessRatio_quarter
    (E := 1) (b := 1) (h := 1 / 6) one_ne_zero one_ne_zero (by norm_num)
  have hΓ0 : 0 < Γ := by linarith
  have hΓ1 : Γ < 1 := by linarith
  have hs : 0 < s := S.slenderness_pos hS (by norm_num)
  obtain ⟨_, hss_lt, hpole_lt, hlt_Rt, _, hcos_dc, _⟩ := doubleClampedTensileStrain_spec hΓ0 hΓ1 hs
  rw [simplySupportedTensileStrain_def] at hss_lt
  have hε_gt : Γ / (1 - Γ) < ε := hss_lt.trans hpole_lt
  have hε_pos : 0 < ε := (div_pos hΓ0 (sub_pos.mpr hΓ1)).trans hε_gt
  obtain ⟨hlt1, _, _, harg1, harg2, hmono_arg⟩ := doubleClampedPole1_and_arg_special hΓ0 hΓ1 hs
  set κ := doubleClampedTensileKappa Γ s
  have hcos_κ : cos κ < 0 := by dsimp only [κ]; rw [doubleClampedTensileKappa_def]; exact hcos_dc
  have hκ_gt : Real.pi / 2 < κ := by
    dsimp only [κ]; rw [doubleClampedTensileKappa_def, ← harg1]
    exact hmono_arg hlt1.le hε_gt.le hpole_lt
  have hκ_pos : 0 < κ := lt_trans (by positivity) hκ_gt
  have hsin_κ_pos : 0 < sin κ := Real.sin_pos_of_pos_of_lt_pi hκ_pos (by
    dsimp only [κ]; rw [doubleClampedTensileKappa_def, ← harg2]
    exact hmono_arg hε_gt.le (hε_gt.trans hlt_Rt).le hlt_Rt)
  have hkey_bc := doubleClampedKappa_key_bc hΓ0 hΓ1 hs
  have hne1 : printedDoubleClampedZs κ ε 1 s 1 1 ≠ 0 := by
    rw [printedDoubleClampedZs_apply, doubleClampedNormCoord_apply]
    simp only [mul_one, div_one, show (2 : ℝ) - 1 = 1 by norm_num,
      show (1 + (1 : ℝ)) / 2 = 1 by norm_num, show (1 / (1 - cos κ)) *
        ((2 * κ / (s ^ 2 * ε)) * (sin κ + sin κ) + (1 + ε) * cos κ) =
        (1 / (1 - cos κ)) * (3 * (κ / (s ^ 2 * ε)) * sin κ) by
      linear_combination (1 / (1 - cos κ)) * hkey_bc]
    exact (mul_pos (div_pos zero_lt_one (by linarith [hcos_κ])) (by positivity)).ne'
  set κp := printedDoubleClampedKappa Γ s
  have hκp_eq : κp = κ / 2 := by
    dsimp only [κp, κ]
    rw [printedDoubleClampedKappa_def, doubleClampedTensileKappa_def, doubleClampedTensileArg_def]
    ring
  have hne2 : printedDoubleClampedZs κp ε 1 s 1 1 ≠ 0 := by
    rw [printedDoubleClampedZs_apply, doubleClampedNormCoord_apply]
    simp only [mul_one, div_one, show (2 : ℝ) - 1 = 1 by norm_num,
      show (1 + (1 : ℝ)) / 2 = 1 by norm_num]
    have hκ_lt : κ < Real.pi := by
      dsimp only [κ]; rw [doubleClampedTensileKappa_def, ← harg2]
      exact hmono_arg hε_gt.le (hε_gt.trans hlt_Rt).le hlt_Rt
    have hκp_pos : 0 < κp := by rw [hκp_eq]; exact half_pos hκ_pos
    have hsin_p := Real.sin_pos_of_pos_of_lt_pi hκp_pos (by rw [hκp_eq]; linarith)
    have hcos_p : 0 < cos κp :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hκp_pos], by rw [hκp_eq]; linarith⟩
    have hcos_p_lt : cos κp < 1 := by
      rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hκp_pos.le, by rw [hκp_eq]; linarith⟩ hκp_pos
    exact (mul_pos (div_pos one_pos (sub_pos.mpr hcos_p_lt))
      (by positivity : 0 < 2 * κp / (s ^ 2 * ε) * (sin κp + sin κp) + (1 + ε) * cos κp)).ne'
  refine ⟨hS, hΓ, hne1, hne2,
    fun _ _ hbc ↦ by rw [LinearClampedClampedBC_def] at hbc; exact hne1 hbc.2.2.2.1,
    fun _ _ hbc ↦ by rw [LinearClampedClampedBC_def] at hbc; exact hne2 hbc.2.2.2.1⟩

/-- Slender-bar asymptotic limit (`s → ∞`) and stocky-bar blowup (`s → 0⁺`) of the double-clamped
and cantilever tensile critical strains (`Section 5.3`, lines 2110–2113, and `Fig. 13`): for
`0 < Γ < 1`, `doubleClampedTensileStrain Γ s → simplySupportedTensileStrain Γ` as `s → ∞`, whereas
both `reissnerTensileStrain Γ s → +∞` and `doubleClampedTensileStrain Γ s → +∞` as `s → 0⁺`. -/
theorem doubleClamped_and_reissnerTensileStrain_limits {Γ : ℝ} (hΓ0 : 0 < Γ) (hΓ1 : Γ < 1) :
    Tendsto (doubleClampedTensileStrain Γ) atTop (𝓝 (simplySupportedTensileStrain Γ)) ∧
      Tendsto (reissnerTensileStrain Γ) (𝓝[>] 0) atTop ∧
      Tendsto (doubleClampedTensileStrain Γ) (𝓝[>] 0) atTop := by
  have h1Γ : 0 < 1 - Γ := sub_pos.mpr hΓ1
  have hc : 0 < Γ / (2 * (1 - Γ)) := div_pos hΓ0 (by positivity)
  have hRt_top := (reissnerTensileStrain_gt_and_tendsto hΓ0 hΓ1).2
  have h_atTop :
      Tendsto (doubleClampedTensileStrain Γ) atTop (𝓝 (simplySupportedTensileStrain Γ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRt_top
      ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ by
        obtain ⟨_, hss_lt, hpole_lt, _, _, _, _⟩ := doubleClampedTensileStrain_spec hΓ0 hΓ1 hs
        exact (hss_lt.trans hpole_lt).le)
      ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦
        (doubleClampedTensileStrain_spec hΓ0 hΓ1 hs).2.2.2.1.le)
  have hpole_bot : Tendsto (doubleClampedPole1 Γ) (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]
    intro B
    set M := max 1 ((2 * (1 - Γ) / Γ) * max 0 B)
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
    set δ := Real.pi * sqrt ((1 - Γ) / Γ) / M
    have hδ_pos : 0 < δ :=
      div_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (div_pos h1Γ hΓ0))) hM_pos
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with s ⟨hs_pos, hs_lt⟩
    have hM_sq : M ^ 2 < (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2) := by
      have h1 : M * s < Real.pi * sqrt ((1 - Γ) / Γ) := by
        have := mul_lt_mul_of_pos_left hs_lt hM_pos
        rwa [show M * δ = Real.pi * sqrt ((1 - Γ) / Γ) by
          dsimp only [δ]; field_simp [hM_pos.ne']] at this
      have h2 : (M * s) ^ 2 < (Real.pi * sqrt ((1 - Γ) / Γ)) ^ 2 :=
        pow_lt_pow_left₀ h1 (mul_pos hM_pos hs_pos).le (by norm_num)
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos h1Γ hΓ0).le] at h2
      rw [lt_div_iff₀ (by positivity : 0 < Γ * s ^ 2)]
      have h3 := mul_lt_mul_of_pos_left h2 hΓ0
      calc M ^ 2 * (Γ * s ^ 2) = Γ * (M ^ 2 * s ^ 2) := by ring
        _ < Γ * (Real.pi ^ 2 * ((1 - Γ) / Γ)) := h3
        _ = (1 - Γ) * Real.pi ^ 2 := by field_simp [hΓ0.ne']
    have hsqrt_gt : M < sqrt (1 + (1 - Γ) * Real.pi ^ 2 / (Γ * s ^ 2)) :=
      Real.lt_sqrt_of_sq_lt (by linarith [hM_sq])
    have hB_le : B ≤ (Γ / (2 * (1 - Γ))) * M := by
      calc B ≤ max 0 B := le_max_right 0 B
        _ = (Γ / (2 * (1 - Γ))) * ((2 * (1 - Γ) / Γ) * max 0 B) := by
              field_simp [hΓ0.ne', h1Γ.ne']
        _ ≤ (Γ / (2 * (1 - Γ))) * M := mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
    rw [doubleClampedPole1_def]
    linarith [mul_lt_mul_of_pos_left (by linarith : M < sqrt (1 + (1 - Γ) * Real.pi ^ 2 /
      (Γ * s ^ 2)) + 1) hc, hB_le]
  have hdc_bot : Tendsto (doubleClampedTensileStrain Γ) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' _ (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun s
      (hs : 0 < s) ↦ (doubleClampedTensileStrain_spec hΓ0 hΓ1 hs).2.2.1.le) hpole_bot
  have hRt_bot : Tendsto (reissnerTensileStrain Γ) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' _ (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun s
      (hs : 0 < s) ↦ (doubleClampedTensileStrain_spec hΓ0 hΓ1 hs).2.2.2.1.le) hdc_bot
  exact ⟨h_atTop, hRt_bot, hdc_bot⟩

/-- Concrete joint-hypothesis non-vacuity witness on `S = isotropicRectangular 1 (1 / 4) 1 (1 / 6)`
with unit length `L = 1` (`Γ = 1 / 3 < 1`), jointly witnessing strict critical-strain ordering and
nontrivial cantilever and double-clamped tensile eigenmodes. -/
theorem nonvacuity_tensileBifurcation_hierarchy :
    let S := SectionStiffness.isotropicRectangular 1 (1 / 4) 1 (1 / 6)
    let Γ := S.stiffnessRatio
    S.IsPositive ∧ Γ = 1 / 3 ∧
      0 < simplySupportedTensileStrain Γ ∧
      simplySupportedTensileStrain Γ < doubleClampedTensileStrain Γ (S.slenderness (1 / 2)) ∧
      doubleClampedTensileStrain Γ (S.slenderness (1 / 2)) <
        reissnerTensileStrain Γ (S.slenderness (1 / 2)) ∧
      (∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
        ReissnerLinearizedODE S 1 (-reissnerTensileLoadCantilever S 1) δZab δMab δxs δzs δφ ∧
        LinearClampedFreeBC 1 (-reissnerTensileLoadCantilever S 1) δZab δMab δxs δzs δφ ∧
        ∃ ξ ∈ Icc 0 1, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) ∧
      (∃ δZab δMab : ℝ, ∃ δxs δzs δφ : ℝ → ℝ,
        ReissnerLinearizedODE S 1 (-S.axial * doubleClampedTensileStrain Γ (S.slenderness (1 / 2)))
          δZab δMab δxs δzs δφ ∧
        LinearClampedClampedBC 1 δxs δzs δφ ∧
        ∃ ξ ∈ Icc 0 1, δxs ξ ≠ 0 ∨ δzs ξ ≠ 0 ∨ δφ ξ ≠ 0) := by
  intro S Γ
  have hS : S.IsPositive :=
    SectionStiffness.isPositive_isotropicRectangular one_pos (by norm_num) one_pos (by norm_num)
  have hΓ : Γ = 1 / 3 :=
    SectionStiffness.isotropicRectangular_stiffnessRatio_quarter one_ne_zero one_ne_zero
      (by norm_num)
  have hΓ0 : 0 < Γ := by rw [hΓ]; norm_num
  have hΓ1 : Γ < 1 := by rw [hΓ]; norm_num
  have hs : 0 < S.slenderness (1 / 2) := S.slenderness_pos hS (by norm_num)
  obtain ⟨_, hss_lt, hpole_lt, hlt_Rt, _, _, _⟩ := doubleClampedTensileStrain_spec hΓ0 hΓ1 hs
  obtain ⟨_, hcf_ex⟩ := (reissnerCantileverTensile_isLeast hS hΓ1 one_pos).1
  obtain ⟨_, hdc_ex⟩ := (reissnerClampedClampedTensile_isLeast hS hΓ1 one_pos).1
  refine ⟨hS, hΓ, by rw [simplySupportedTensileStrain_def, hΓ]; norm_num,
    hss_lt.trans hpole_lt, hlt_Rt, ?_, ?_⟩
  · obtain ⟨δZab, δMab, δxs, δzs, δφ, _, _, _, hode, hbc, hnt⟩ := hcf_ex
    exact ⟨δZab, δMab, δxs, δzs, δφ, hode, hbc, hnt⟩
  · obtain ⟨δZab, δMab, δxs, δzs, δφ, _, _, _, hode, hbc, hnt⟩ := hdc_ex
    rw [show -(S.axial * doubleClampedTensileStrain Γ (S.slenderness (1 / 2))) =
      -S.axial * doubleClampedTensileStrain Γ (S.slenderness (1 / 2)) by ring] at hode
    exact ⟨δZab, δMab, δxs, δzs, δφ, hode, hbc, hnt⟩

end Papers.arxiv_2410_04915
