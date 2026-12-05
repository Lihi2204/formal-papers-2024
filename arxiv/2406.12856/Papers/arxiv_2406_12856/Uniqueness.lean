module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanzeela Kanwal, Azhar Hussain, İbrahim
   Avcı, Sina Etemad, Shahram Rezapour, Delfim F. M. Torres, "Dynamics of a Model of Polluted
   Lakes via Fractal-Fractional Operators with Two Different Numerical Algorithms",
   arXiv:2406.12856, https://arxiv.org/abs/2406.12856, DOI:
   https://doi.org/10.1016/j.chaos.2024.114653. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12856.Existence
public import Mathlib.Topology.MetricSpace.Contracting

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Uniqueness Theory for the Fractal-Fractional Polluted Lake Model

Formalizes Section 4 (Uniqueness) of Kanwal, Hussain, Avcı, Etemad, Rezapour, and Torres
(*Dynamics of a Model of Polluted Lakes via Fractal-Fractional Operators with Two Different
Numerical Algorithms*, `arXiv:2406.12856`).

## Main declarations

- **Boundedness condition `(C1)` and componentwise Lipschitz bounds** (`\label{lem51}`,
  `\eqref{eq51}`, `\eqref{eq:above}`):
  - `Papers.arxiv_2406_12856.HasComponentBounds`, `Papers.arxiv_2406_12856.hasComponentBounds_def`,
    `Papers.arxiv_2406_12856.hasComponentBounds_scalarPath`,
    `abs_rhs₁_scalarPath_sub_le`, `abs_rhs₂_scalarPath_sub_le`,
    `Papers.arxiv_2406_12856.abs_rhs₃_scalarPath_sub_le`,
    `Papers.arxiv_2406_12856.abs_rhs₁_scalarPath_sub_le_norm`,
    `Papers.arxiv_2406_12856.abs_rhs₂_scalarPath_sub_le_norm`,
    `Papers.arxiv_2406_12856.abs_rhs₃_scalarPath_sub_le_norm`,
    `Papers.arxiv_2406_12856.biazarLakeNetwork_lip_pos`.
- **Counterexamples to literal `\label{thm52}`**:
  - `Papers.arxiv_2406_12856.not_abs_rhs₁_sub_le_lip₁`,
    `Papers.arxiv_2406_12856.not_contraction_ffmlMap_of_componentwise_bound`,
    `Papers.arxiv_2406_12856.not_exists_fixedPoint_ffmlRaw_biazar_of_componentwise_bound`.
- **Repaired `\label{thm52}` — Contractive regime (Banach fixed-point theorem & Picard
  iteration)**:
  - `norm_generalFfmlMap_sub_le`, `contractingWith_generalFfmlMap`,
    `Papers.arxiv_2406_12856.existsUnique_fixedPoint_generalFfmlMap_of_contracting`,
    `Papers.arxiv_2406_12856.tendsto_iterate_generalFfmlMap`,
    `Papers.arxiv_2406_12856.contractingWith_ffmlMap`,
    `Papers.arxiv_2406_12856.existsUnique_fixedPoint_ffmlMap_of_contracting`,
    `Papers.arxiv_2406_12856.tendsto_iterate_ffmlMap`,
    `Papers.arxiv_2406_12856.existsUnique_fixedPoint_biazar_of_contracting`.
- **Repaired `\label{thm52}` — Global uniqueness and existence-uniqueness for all $S \ge 0$**:
  - `norm_ffmlMap_sub_apply_one_left`, `dist_le_gronwall_one_left`,
    `Papers.arxiv_2406_12856.fixedPoint_generalFfmlMap_one_left_unique`,
    `Papers.arxiv_2406_12856.fixedPoint_ffmlMap_one_left_unique`,
    `Papers.arxiv_2406_12856.existsUnique_fixedPoint_ffmlMap_one_left`,
    `Papers.arxiv_2406_12856.existsUnique_fixedPoint_biazar_one_left`.
  - `norm_ffmlMap_sub_apply_one_right`, `dist_le_gronwall_one_right`,
    `Papers.arxiv_2406_12856.fixedPoint_ffmlMap_one_right_unique`,
    `Papers.arxiv_2406_12856.existsUnique_fixedPoint_ffmlMap_one_right`,
    `Papers.arxiv_2406_12856.existsUnique_fixedPoint_biazar_one_right`.

## Source correspondence

* `Kanwal_Hussain_Avci_Etemad_Rezapour_Torres-rv.tex`,
  Section 4 (`\label{sec:4}`):
  - `(C1)` and `\label{lem51}` (`\eqref{eq51}`, `\eqref{eq:above}`, lines 615–678):
    `HasComponentBounds`, `hasComponentBounds_scalarPath`,
    `abs_rhs₁_scalarPath_sub_le`, `abs_rhs₂_scalarPath_sub_le`,
    `abs_rhs₃_scalarPath_sub_le`, and `biazarLakeNetwork_lip_pos`.
  - `\label{thm52}` (`\eqref{eq52}`, lines 683–809):
    `Papers.arxiv_2406_12856.not_abs_rhs₁_sub_le_lip₁`,
    `Papers.arxiv_2406_12856.not_contraction_ffmlMap_of_componentwise_bound`, and
    `not_exists_fixedPoint_ffmlRaw_biazar_of_componentwise_bound` refute the literal
    decoupled estimate, contraction claim, and interior fractional-fractal claim; the repaired
    theorem is formalized both in the contractive Banach regime
    (`existsUnique_fixedPoint_ffmlMap_of_contracting`) and globally for all $S \ge 0$
    in Regimes A (`Papers.arxiv_2406_12856.existsUnique_fixedPoint_ffmlMap_one_left`) and B
    (`Papers.arxiv_2406_12856.existsUnique_fixedPoint_ffmlMap_one_right`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2406_12856

/-! ### Boundedness Condition `(C1)` and Componentwise Lipschitz Estimates (`\label{lem51}`) -/

section Lemma1

/-- Componentwise boundedness condition `(C1)` of Section 4 on a triple of continuous scalar
trajectories $L_1, L_2, L_3 \in \mathbb{C} = C([0, S], \mathbb{R})$: there exist $\beta_1, \beta_2,
\beta_3 > 0$ such that $\|L_j\|_{\mathbb{C}} \le \beta_j$. -/
def HasComponentBounds {S : ℝ} (L₁ L₂ L₃ : ScalarPath S) : Prop :=
  ∃ β₁ β₂ β₃ : ℝ, 0 < β₁ ∧ 0 < β₂ ∧ 0 < β₃ ∧ ‖L₁‖ ≤ β₁ ∧ ‖L₂‖ ≤ β₂ ∧ ‖L₃‖ ≤ β₃

/-- Definitional unfolding of `PollutedLake.HasComponentBounds`. -/
lemma hasComponentBounds_def {S : ℝ} (L₁ L₂ L₃ : ScalarPath S) :
    HasComponentBounds L₁ L₂ L₃ ↔
      ∃ β₁ β₂ β₃ : ℝ, 0 < β₁ ∧ 0 < β₂ ∧ 0 < β₃ ∧ ‖L₁‖ ≤ β₁ ∧ ‖L₂‖ ≤ β₂ ∧ ‖L₃‖ ≤ β₃ :=
  Iff.rfl

/-- Condition `(C1)` holds automatically for every triple `L₁, L₂, L₃ : ScalarPath S`, since
every continuous function on the compact interval $[0, S]$ is bounded. -/
theorem hasComponentBounds_scalarPath {S : ℝ} (L₁ L₂ L₃ : ScalarPath S) :
    HasComponentBounds L₁ L₂ L₃ :=
  ⟨‖L₁‖ + 1, ‖L₂‖ + 1, ‖L₃‖ + 1, by positivity, by positivity, by positivity,
    by linarith [norm_nonneg L₁], by linarith [norm_nonneg L₂], by linarith [norm_nonneg L₃]⟩

/-- Componentwise pointwise Lipschitz estimate for $\mathbb{Q}_1$ (`\label{lem51}`,
`\eqref{eq:above}`) with $L_2, L_3$ fixed. -/
theorem abs_rhs₁_scalarPath_sub_le (N : LakeNetwork) (c : ℝ → ℝ) {S : ℝ}
    (L₁ L₁star L₂ L₃ : ScalarPath S) (s : Set.Icc (0 : ℝ) S) :
    |N.rhs₁ c s.1 (lakeVec (L₁ s) (L₂ s) (L₃ s)) -
        N.rhs₁ c s.1 (lakeVec (L₁star s) (L₂ s) (L₃ s))| ≤
      N.lip₁ * |L₁ s - L₁star s| := by
  simpa using N.abs_rhs₁_sub_of_eq c s.1
    (x := lakeVec (L₁ s) (L₂ s) (L₃ s)) (y := lakeVec (L₁star s) (L₂ s) (L₃ s)) rfl

/-- Componentwise sup-norm Lipschitz estimate for $\mathbb{Q}_1$ (`\label{lem51}`,
`\eqref{eq:above}`). -/
theorem abs_rhs₁_scalarPath_sub_le_norm (N : LakeNetwork) (c : ℝ → ℝ) {S : ℝ}
    (L₁ L₁star L₂ L₃ : ScalarPath S) (s : Set.Icc (0 : ℝ) S) :
    |N.rhs₁ c s.1 (lakeVec (L₁ s) (L₂ s) (L₃ s)) -
        N.rhs₁ c s.1 (lakeVec (L₁star s) (L₂ s) (L₃ s))| ≤
      N.lip₁ * ‖L₁ - L₁star‖ :=
  (abs_rhs₁_scalarPath_sub_le N c L₁ L₁star L₂ L₃ s).trans
    (mul_le_mul_of_nonneg_left (by
      simpa [ContinuousMap.sub_apply] using ContinuousMap.norm_coe_le_norm (L₁ - L₁star) s)
      N.lip₁_nonneg)

/-- Componentwise pointwise Lipschitz estimate for $\mathbb{Q}_2$ (`\label{lem51}`) with
$L_1, L_3$ fixed. -/
theorem abs_rhs₂_scalarPath_sub_le (N : LakeNetwork) {S : ℝ}
    (L₁ L₂ L₂star : ScalarPath S) (s : Set.Icc (0 : ℝ) S) :
    |N.rhs₂ (lakeVec (L₁ s) (L₂ s) 0) - N.rhs₂ (lakeVec (L₁ s) (L₂star s) 0)| ≤
      N.lip₂ * |L₂ s - L₂star s| := by
  simpa using N.abs_rhs₂_sub_of_eq
    (x := lakeVec (L₁ s) (L₂ s) 0) (y := lakeVec (L₁ s) (L₂star s) 0) rfl

/-- Componentwise sup-norm Lipschitz estimate for $\mathbb{Q}_2$ (`\label{lem51}`). -/
theorem abs_rhs₂_scalarPath_sub_le_norm (N : LakeNetwork) {S : ℝ}
    (L₁ L₂ L₂star : ScalarPath S) (s : Set.Icc (0 : ℝ) S) :
    |N.rhs₂ (lakeVec (L₁ s) (L₂ s) 0) - N.rhs₂ (lakeVec (L₁ s) (L₂star s) 0)| ≤
      N.lip₂ * ‖L₂ - L₂star‖ :=
  (abs_rhs₂_scalarPath_sub_le N L₁ L₂ L₂star s).trans
    (mul_le_mul_of_nonneg_left (by
      simpa [ContinuousMap.sub_apply] using ContinuousMap.norm_coe_le_norm (L₂ - L₂star) s)
      N.lip₂_nonneg)

/-- Componentwise pointwise Lipschitz estimate for $\mathbb{Q}_3$ (`\label{lem51}`) with
$L_1, L_2$ fixed. -/
theorem abs_rhs₃_scalarPath_sub_le (N : LakeNetwork) {S : ℝ}
    (L₁ L₂ L₃ L₃star : ScalarPath S) (s : Set.Icc (0 : ℝ) S) :
    |N.rhs₃ (lakeVec (L₁ s) (L₂ s) (L₃ s)) - N.rhs₃ (lakeVec (L₁ s) (L₂ s) (L₃star s))| ≤
      N.lip₃ * |L₃ s - L₃star s| := by
  simpa using N.abs_rhs₃_sub_of_eq
    (x := lakeVec (L₁ s) (L₂ s) (L₃ s)) (y := lakeVec (L₁ s) (L₂ s) (L₃star s)) rfl rfl

/-- Componentwise sup-norm Lipschitz estimate for $\mathbb{Q}_3$ (`\label{lem51}`). -/
theorem abs_rhs₃_scalarPath_sub_le_norm (N : LakeNetwork) {S : ℝ}
    (L₁ L₂ L₃ L₃star : ScalarPath S) (s : Set.Icc (0 : ℝ) S) :
    |N.rhs₃ (lakeVec (L₁ s) (L₂ s) (L₃ s)) - N.rhs₃ (lakeVec (L₁ s) (L₂ s) (L₃star s))| ≤
      N.lip₃ * ‖L₃ - L₃star‖ :=
  (abs_rhs₃_scalarPath_sub_le N L₁ L₂ L₃ L₃star s).trans
    (mul_le_mul_of_nonneg_left (by
      simpa [ContinuousMap.sub_apply] using ContinuousMap.norm_coe_le_norm (L₃ - L₃star) s)
      N.lip₃_nonneg)

/-- Strict positivity of the three Lipschitz constants $\alpha_1, \alpha_2, \alpha_3 > 0$ on the
benchmark `biazarLakeNetwork` (`\label{lem51}`). -/
theorem biazarLakeNetwork_lip_pos :
    0 < biazarLakeNetwork.lip₁ ∧ 0 < biazarLakeNetwork.lip₂ ∧ 0 < biazarLakeNetwork.lip₃ := by
  simp only [biazarLakeNetwork_lip₁, biazarLakeNetwork_lip₂, biazarLakeNetwork_lip₃]
  norm_num

end Lemma1

/-! ### Counterexamples to Literal `\label{thm52}` -/

section Counterexamples

private lemma abConst_one_half_gt : (3 / 4 : ℝ) < abConst (1 / 2) := by
  have hsqrt_hi : √Real.pi < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have hab_val : abConst (1 / 2) = 1 / 2 + 1 / (2 * √Real.pi) := by
    rw [abConst_def, Real.Gamma_one_half_eq]; ring
  rw [hab_val]
  have hlo : (1 / 4 : ℝ) < 1 / (2 * √Real.pi) := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith
  linarith

private lemma biazar_flow₁₃ : biazarLakeNetwork.flow₁₃ = 38 := rfl
private lemma biazar_vol₃ : biazarLakeNetwork.vol₃ = 1180 := rfl

/-- Counterexample refuting the decoupled proof step in `\label{thm52}` (`\eqref{eq52}` proof):
at $c = 0$, $s = 0$, $x = (0, 0, 0)^T$, and $y = (0, 0, 1)^T$ on `biazarLakeNetwork`,
$|\mathbb{Q}_1(0, x) - \mathbb{Q}_1(0, y)| = 38 / 1180 > 0 = \alpha_1 |x_0 - y_0|$. -/
theorem not_abs_rhs₁_sub_le_lip₁ :
    let x : LakeState := 0
    let y : LakeState := lakeVec 0 0 1
    biazarLakeNetwork.lip₁ * |x 0 - y 0| <
      |biazarLakeNetwork.rhs₁ (fun _ ↦ 0) 0 x - biazarLakeNetwork.rhs₁ (fun _ ↦ 0) 0 y| := by
  dsimp only
  simp [LakeNetwork.rhs₁_def, biazar_flow₁₃, biazar_vol₃]

/-- Counterexample refuting contraction under the componentwise condition `\eqref{eq52}` alone:
on `biazarLakeNetwork` with $\theta = \sigma = 1$, $S = 20$, $c \equiv 0$, and $K_0 = 0$, the
condition $\Lambda(1, 1, 20) \alpha_j < 1$ holds for every $j \in \{1, 2, 3\}$, yet
$\mathrm{dist}(F(\mathrm{const}\, (0, 0, 1)^T), F(0)) > 1 =
\mathrm{dist}(\mathrm{const}\, (0, 0, 1)^T, 0)$, so $F$ is not a contraction on
`LakePath 20`. -/
theorem not_contraction_ffmlMap_of_componentwise_bound :
    let hS : (0 : ℝ) ≤ 20 := by norm_num
    let hc : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 20) := continuousOn_const
    let F := ffmlMap biazarLakeNetwork (fun _ ↦ 0) 1 1 20 hS zero_lt_one zero_lt_one
      (Or.inl rfl) hc 0
    let K : LakePath 20 := ContinuousMap.const _ (lakeVec 0 0 1)
    (∀ j : Fin 3, ffmlCoeff 1 1 20 * biazarLakeNetwork.lip j < 1) ∧
      dist K 0 < dist (F K) (F 0) := by
  dsimp only
  constructor
  · intro j
    rw [ffmlCoeff_one_one]
    fin_cases j <;>
      simp [LakeNetwork.lip_zero, LakeNetwork.lip_one, LakeNetwork.lip_two] <;> norm_num
  · have hK0 : dist (ContinuousMap.const (Set.Icc (0 : ℝ) 20) (lakeVec 0 0 1))
        (0 : LakePath 20) = 1 := by
      rw [dist_eq_norm, sub_zero]
      refine le_antisymm ?_ ?_
      · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ ?_
        simp [norm_lakeVec]
      · simpa [norm_lakeVec] using
          norm_lakePath_apply_le (ContinuousMap.const (Set.Icc (0 : ℝ) 20) (lakeVec 0 0 1))
            ⟨0, ⟨le_rfl, by norm_num⟩⟩
    have hs20 : (20 : ℝ) ∈ Set.Icc (0 : ℝ) 20 := ⟨by norm_num, le_rfl⟩
    let F := ffmlMap biazarLakeNetwork (fun _ ↦ 0) 1 1 20 (by norm_num) zero_lt_one zero_lt_one
      (Or.inl rfl) continuousOn_const 0
    have hFK_val : F (ContinuousMap.const _ (lakeVec 0 0 1)) ⟨20, hs20⟩ =
        lakeVec (760 / 1180) 0 (-(760 / 1180)) := by
      rw [ffmlMap_apply, ffmlRaw_def, zero_add, ffmlIntegral_one_one]
      have hrhs : (fun w : ℝ ↦ biazarLakeNetwork.rhs (fun _ ↦ 0) w
          ((ContinuousMap.const (Set.Icc (0 : ℝ) 20) (lakeVec 0 0 1))
            (Set.projIcc 0 20 (by norm_num) w))) =
          fun _ ↦ lakeVec (38 / 1180) 0 (-(38 / 1180)) := by
        ext w i; fin_cases i <;>
          simp [LakeNetwork.rhs_def, LakeNetwork.rhs₁_def, LakeNetwork.rhs₂_def,
            LakeNetwork.rhs₃_def, biazar_flow₁₃, biazar_vol₃]
      rw [hrhs, intervalIntegral.integral_const, sub_zero]
      simp [lakeVec_smul]
      norm_num
    have hF0_val : F 0 ⟨20, hs20⟩ = 0 := by
      rw [ffmlMap_apply, ffmlRaw_def, zero_add, ffmlIntegral_one_one]
      have hrhs0 : ∀ w : ℝ, biazarLakeNetwork.rhs (fun _ ↦ 0) w 0 = 0 := by
        intro w; ext i; fin_cases i <;>
          simp [LakeNetwork.rhs_def, LakeNetwork.rhs₁_def, LakeNetwork.rhs₂_def,
            LakeNetwork.rhs₃_def]
      simp [hrhs0]
    have hnorm : 1 < ‖F (ContinuousMap.const _ (lakeVec 0 0 1)) - F 0‖ := by
      have h1 : ‖(F (ContinuousMap.const _ (lakeVec 0 0 1)) - F 0) ⟨20, hs20⟩‖ ≤
          ‖F (ContinuousMap.const _ (lakeVec 0 0 1)) - F 0‖ :=
        norm_lakePath_apply_le _ ⟨20, hs20⟩
      rw [ContinuousMap.sub_apply, hFK_val, hF0_val, sub_zero, norm_lakeVec] at h1
      linarith [show (1 : ℝ) < |760 / 1180| + |0| + |-(760 / 1180)| by norm_num]
    rwa [hK0, dist_eq_norm]

/-- Counterexample refuting `\label{thm52}` when $0 < \theta < 1$ and $0 < \sigma < 1$: on
`biazarLakeNetwork` with $\theta = \sigma = 1/2$, $S = 1$, $c \equiv 1$, and $K_0 = 0$, the
componentwise condition `\eqref{eq52}` holds for all $j \in \{1, 2, 3\}$, yet no continuous
trajectory $K \in \mathrm{LakePath}\ 1$ with $K(0) = 0$ solves the integral equation
`ffmlRaw biazarLakeNetwork (fun _ ↦ 1) (1/2) (1/2) 1 zero_le_one 0 K s = K s` on $(0, 1]$. -/
theorem not_exists_fixedPoint_ffmlRaw_biazar_of_componentwise_bound :
    (∀ j : Fin 3, ffmlCoeff (1 / 2) (1 / 2) 1 * biazarLakeNetwork.lip j < 1) ∧
      ¬ ∃ K : LakePath 1,
        K ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 0 ∧
        ∀ s (hs0 : 0 < s) (hs1 : s ≤ 1),
          ffmlRaw biazarLakeNetwork (fun _ ↦ 1) (1 / 2) (1 / 2) 1 zero_le_one 0 K s =
            K ⟨s, ⟨hs0.le, hs1⟩⟩ := by
  have hθ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hab_lo : (3 / 4 : ℝ) < abConst (1 / 2) := abConst_one_half_gt
  have hab : 0 < abConst (1 / 2) := by linarith
  have hG_half : Real.Gamma (1 / 2 : ℝ) = √Real.pi := Real.Gamma_one_half_eq
  have hsqrt_hi : √Real.pi < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have hcoeff_lt : ffmlCoeff (1 / 2) (1 / 2) 1 < 1 := by
    rw [ffmlCoeff_def]
    norm_num [hG_half]
    have hnum : (1 / 4 : ℝ) + (1 / 4 : ℝ) * √Real.pi < 3 / 4 := by linarith
    have heq : (1 / 4 : ℝ) / abConst (1 / 2) + (1 / 4 : ℝ) * √Real.pi / abConst (1 / 2) =
        (1 / 4 + 1 / 4 * √Real.pi) / abConst (1 / 2) := by ring
    rw [heq, div_lt_one hab]
    linarith
  constructor
  · intro j
    have hcoeff_nn : 0 ≤ ffmlCoeff (1 / 2) (1 / 2) 1 :=
      ffmlCoeff_nonneg hθ0.le (by norm_num) hθ0.le zero_le_one
    have hlip_le : biazarLakeNetwork.lip j ≤ 38 / 1180 := by
      fin_cases j <;> simp [LakeNetwork.lip_zero, LakeNetwork.lip_one, LakeNetwork.lip_two] <;>
        norm_num
    nlinarith [biazarLakeNetwork.lip_nonneg j]
  · rintro ⟨K, hK0, hK⟩
    let A : ℝ := (1 - (1 / 2 : ℝ)) * (1 / 2) / abConst (1 / 2)
    have hA : 0 < A := by positivity
    have hcont0 : ContinuousAt (fun s : Set.Icc (0 : ℝ) 1 ↦
        biazarLakeNetwork.rhs₁ (fun _ ↦ 1) s.1 (K s)) ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
      have hcr := (biazarLakeNetwork.continuousOn_rhs_comp zero_le_one
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1)) K)
      have hsub : Continuous fun s : Set.Icc (0 : ℝ) 1 ↦
          biazarLakeNetwork.rhs (fun _ ↦ 1) s.1 (K s) :=
        (hcr.comp_continuous continuous_subtype_val (fun s ↦ s.2)).congr fun s ↦ by
          simp only [Function.comp_apply, Set.projIcc_of_mem zero_le_one s.2]
      exact (((continuous_apply (0 : Fin 3)).comp (PiLp.continuous_ofLp 1 _)).comp
        hsub).continuousAt
    have hval0 : biazarLakeNetwork.rhs₁ (fun _ ↦ 1) (0 : ℝ)
        (K ⟨0, ⟨le_rfl, zero_le_one⟩⟩) = 1 := by
      rw [hK0]
      simp [LakeNetwork.rhs₁_def]
    have hnhds : ∀ᶠ s : Set.Icc (0 : ℝ) 1 in 𝓝 ⟨0, ⟨le_rfl, zero_le_one⟩⟩,
        (1 / 2 : ℝ) < biazarLakeNetwork.rhs₁ (fun _ ↦ 1) s.1 (K s) := by
      have hlim := hcont0.tendsto
      rw [hval0] at hlim
      exact hlim.eventually (lt_mem_nhds (by norm_num))
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hnhds
    let M : ℝ := |1| + 2 * (38 / 1180) * ‖K‖
    have hM_nn : 0 ≤ M := by positivity
    have hQ_bd : ∀ w ∈ Set.Icc (0 : ℝ) 1,
        ‖biazarLakeNetwork.rhs (fun _ ↦ 1) w (K (Set.projIcc 0 1 zero_le_one w))‖ ≤ M := by
      intro w _
      have h1 := biazarLakeNetwork.norm_rhs_le (fun _ ↦ 1) w (K (Set.projIcc 0 1 zero_le_one w))
      rw [biazarLakeNetwork_max_lip] at h1
      have hKw := norm_lakePath_apply_le K (Set.projIcc 0 1 zero_le_one w)
      exact h1.trans (by dsimp only [M]; gcongr)
    let C : ℝ := ((1 / 2 : ℝ) * (1 / 2) / (abConst (1 / 2) * Real.Gamma (1 / 2))) *
      (Real.pi * M)
    have hC_nn : 0 ≤ C := by dsimp only [C]; rw [hG_half]; positivity
    have hden_pos : 0 < ‖K‖ + C + 1 := by positivity
    let s : ℝ := min (min (δ / 2) 1) ((A / (2 * (‖K‖ + C + 1))) ^ 2)
    have hs_pos : 0 < s := by positivity
    have hs_le1 : s ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hs_ltδ : s < δ :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_pos.le, hs_le1⟩
    have hs_dist : dist (⟨s, hs_mem⟩ : Set.Icc (0 : ℝ) 1) ⟨0, ⟨le_rfl, zero_le_one⟩⟩ < δ := by
      simpa [Subtype.dist_eq, Real.dist_eq, abs_of_pos hs_pos] using hs_ltδ
    have hrhs_gt : (1 / 2 : ℝ) < biazarLakeNetwork.rhs₁ (fun _ ↦ 1) s (K ⟨s, hs_mem⟩) :=
      hδ_prop hs_dist
    have hKeq := congrArg (fun x : LakeState ↦ x 0) (hK s hs_pos hs_le1)
    rw [ffmlRaw_def, zero_add, ffmlIntegral_def] at hKeq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.projIcc_of_mem zero_le_one hs_mem,
      LakeNetwork.rhs_zero] at hKeq
    have hint_bd : |((1 / 2 : ℝ) * (1 / 2) / (abConst (1 / 2) * Real.Gamma (1 / 2)) *
        (∫ w in (0 : ℝ)..s, (w ^ ((1 / 2 : ℝ) - 1) * (s - w) ^ ((1 / 2 : ℝ) - 1)) •
          biazarLakeNetwork.rhs (fun _ ↦ 1) w (K (Set.projIcc 0 1 zero_le_one w))) 0)| ≤ C := by
      have hint_norm : ‖∫ w in (0 : ℝ)..s, (w ^ ((1 / 2 : ℝ) - 1) * (s - w) ^ ((1 / 2 : ℝ) - 1)) •
          biazarLakeNetwork.rhs (fun _ ↦ 1) w (K (Set.projIcc 0 1 zero_le_one w))‖ ≤
          Real.pi * M := by
        have hdom : IntervalIntegrable
            (fun w : ℝ ↦ (w ^ ((1 / 2 : ℝ) - 1) * (s - w) ^ ((1 / 2 : ℝ) - 1)) * M) volume 0 s :=
          (intervalIntegrable_rpow_mul_sub_rpow hθ0 hθ0 hs_pos.le).mul_const M
        have hnorm1 :
            ‖∫ w in (0 : ℝ)..s, (w ^ ((1 / 2 : ℝ) - 1) * (s - w) ^ ((1 / 2 : ℝ) - 1)) •
              biazarLakeNetwork.rhs (fun _ ↦ 1) w (K (Set.projIcc 0 1 zero_le_one w))‖ ≤
            ∫ w in (0 : ℝ)..s, (w ^ ((1 / 2 : ℝ) - 1) * (s - w) ^ ((1 / 2 : ℝ) - 1)) * M := by
          refine intervalIntegral.norm_integral_le_of_norm_le hs_pos.le ?_ hdom
          filter_upwards with w hw
          have hker : 0 ≤ w ^ ((1 / 2 : ℝ) - 1) * (s - w) ^ ((1 / 2 : ℝ) - 1) :=
            mul_nonneg (Real.rpow_nonneg hw.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hw.2) _)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hker]
          exact mul_le_mul_of_nonneg_left (hQ_bd w ⟨hw.1.le, hw.2.trans hs_le1⟩) hker
        rw [intervalIntegral.integral_mul_const, integral_rpow_mul_sub_rpow_eq_gamma hθ0 hθ0 hs_pos]
          at hnorm1
        have hs0_pow : s ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ) - 1) = 1 := by norm_num
        have hbeta_eq : Real.Gamma (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) /
            Real.Gamma ((1 / 2 : ℝ) + 1 / 2) = Real.pi := by
          norm_num [hG_half, Real.mul_self_sqrt Real.pi_pos.le]
        rw [hs0_pow, one_mul, hbeta_eq] at hnorm1
        exact hnorm1
      have hsc_nn : 0 ≤ (1 / 2 : ℝ) * (1 / 2) / (abConst (1 / 2) * Real.Gamma (1 / 2)) := by
        rw [hG_half]; positivity
      have h0 : |((1 / 2 : ℝ) * (1 / 2) / (abConst (1 / 2) * Real.Gamma (1 / 2)) *
          (∫ w in (0 : ℝ)..s, (w ^ ((1 / 2 : ℝ) - 1) * (s - w) ^ ((1 / 2 : ℝ) - 1)) •
            biazarLakeNetwork.rhs (fun _ ↦ 1) w (K (Set.projIcc 0 1 zero_le_one w))) 0)| =
          ((1 / 2 : ℝ) * (1 / 2) / (abConst (1 / 2) * Real.Gamma (1 / 2))) *
            |(∫ w in (0 : ℝ)..s, (w ^ ((1 / 2 : ℝ) - 1) * (s - w) ^ ((1 / 2 : ℝ) - 1)) •
              biazarLakeNetwork.rhs (fun _ ↦ 1) w (K (Set.projIcc 0 1 zero_le_one w))) 0| := by
        rw [abs_mul, abs_of_nonneg hsc_nn]
      rw [h0]
      exact mul_le_mul_of_nonneg_left ((abs_apply_le_norm_lakeState _ 0).trans hint_norm) hsc_nn
    have hK_bd : |K ⟨s, hs_mem⟩ 0| ≤ ‖K‖ :=
      (abs_apply_le_norm_lakeState _ 0).trans (norm_lakePath_apply_le K ⟨s, hs_mem⟩)
    have hbig : 2 * (‖K‖ + C + 1) ≤ A * s ^ (-(1 / 2 : ℝ)) := by
      have hs_inv : s ^ (-(1 / 2 : ℝ)) = (√s)⁻¹ := by
        rw [Real.rpow_neg hs_pos.le, ← Real.sqrt_eq_rpow]
      have hsqrt_le : √s ≤ A / (2 * (‖K‖ + C + 1)) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, min_le_right _ _⟩
      rw [hs_inv, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hs_pos)]
      calc 2 * (‖K‖ + C + 1) * √s
          ≤ 2 * (‖K‖ + C + 1) * (A / (2 * (‖K‖ + C + 1))) := by gcongr
        _ = A := by field_simp [hden_pos.ne']
    have h_upper : A * s ^ (-(1 / 2 : ℝ)) ≤ ‖K‖ + C := by
      have hterm_ge : (1 / 2 : ℝ) * (A * s ^ (-(1 / 2 : ℝ))) ≤
          A * s ^ (-(1 / 2 : ℝ)) *
            biazarLakeNetwork.rhs₁ (fun _ ↦ 1) s (K ⟨s, hs_mem⟩) := by
        have hsrpow_nn : 0 ≤ A * s ^ (-(1 / 2 : ℝ)) :=
          mul_nonneg hA.le (Real.rpow_nonneg hs_pos.le _)
        nlinarith
      have hcoeff_eq : (1 - (1 / 2 : ℝ)) * (1 / 2) * s ^ ((1 / 2 : ℝ) - 1) / abConst (1 / 2) =
          A * s ^ (-(1 / 2 : ℝ)) := by
        dsimp only [A]; norm_num; ring
      have hint_low := (abs_le.mp hint_bd).1
      have hK_up := (abs_le.mp hK_bd).2
      rw [hcoeff_eq] at hKeq
      linarith
    linarith [norm_nonneg K]

end Counterexamples

/-! ### Repaired `\label{thm52}`: Banach Contraction and Picard Convergence -/

section Contraction

/-- Global Lipschitz bound on `LakePath S` for `generalFfmlMap` whenever the kernel `Q` is
globally `L`-Lipschitz in its second argument on $[0, S]$ and $\theta = 1 \lor \sigma = 1$. -/
theorem norm_generalFfmlMap_sub_le (Q : ℝ → LakeState → LakeState) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hQ : ContinuousOn (fun p : ℝ × LakeState ↦ Q p.1 p.2) (Set.Icc 0 S ×ˢ Set.univ))
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ s ∈ Set.Icc 0 S, ∀ x y : LakeState, ‖Q s x - Q s y‖ ≤ L * ‖x - y‖)
    (K₀ : LakeState) (K₁ K₂ : LakePath S) :
    ‖generalFfmlMap Q θ σ S hS hθ0 hσ0 hreg hQ K₀ K₁ -
      generalFfmlMap Q θ σ S hS hθ0 hσ0 hreg hQ K₀ K₂‖ ≤
      ffmlCoeff θ σ S * L * ‖K₁ - K₂‖ := by
  have hM0 : 0 ≤ L * ‖K₁ - K₂‖ := mul_nonneg hL0 (norm_nonneg _)
  have hcoeff : 0 ≤ ffmlCoeff θ σ S := ffmlCoeff_nonneg hθ0.le hθ1 hσ0.le hS
  rw [ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hcoeff hL0) (norm_nonneg _))]
  intro s
  have hcont : ∀ K : LakePath S, ContinuousOn (fun w ↦ Q w (K (Set.projIcc 0 S hS w)))
      (Set.Icc 0 s.1) := fun K ↦
    (hQ.comp (continuous_id.prodMk (K.continuous.comp continuous_projIcc)).continuousOn
      fun _ hw ↦ ⟨hw, Set.mem_univ _⟩).mono (Set.Icc_subset_Icc_right s.2.2)
  rw [ContinuousMap.sub_apply, generalFfmlMap_apply, generalFfmlMap_apply,
    generalFfmlRaw_def, generalFfmlRaw_def, add_sub_add_left_eq_sub,
    ← ffmlIntegral_sub (intervalIntegrable_ffml hθ0 hσ0 s.2.1 (hcont K₁))
      (intervalIntegrable_ffml hθ0 hσ0 s.2.1 (hcont K₂))]
  have hbd : ∀ w ∈ Set.Icc 0 s.1,
      ‖Q w (K₁ (Set.projIcc 0 S hS w)) - Q w (K₂ (Set.projIcc 0 S hS w))‖ ≤ L * ‖K₁ - K₂‖ := by
    intro w hw
    have hwS : w ∈ Set.Icc 0 S := ⟨hw.1, hw.2.trans s.2.2⟩
    rw [Set.projIcc_of_mem hS hwS]
    refine (hLip w hwS _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
    simpa only [ContinuousMap.sub_apply] using norm_lakePath_apply_le (K₁ - K₂) ⟨w, hwS⟩
  calc ‖ffmlIntegral θ σ 0 (fun w ↦ Q w (K₁ (Set.projIcc 0 S hS w)) -
          Q w (K₂ (Set.projIcc 0 S hS w))) s.1‖
      ≤ ffmlCoeff θ σ S * (L * ‖K₁ - K₂‖) :=
        norm_ffmlIntegral_le_ffmlCoeff hθ0 hθ1 hσ0 hreg s.2.1 s.2.2 hM0 hbd
    _ = ffmlCoeff θ σ S * L * ‖K₁ - K₂‖ := by ring

/-- `generalFfmlMap` is a strict contraction (`ContractingWith`) on `LakePath S` when `Q` is
globally `L`-Lipschitz on $[0, S]$ and $\Lambda(\theta, \sigma, S) L < 1$. -/
theorem contractingWith_generalFfmlMap (Q : ℝ → LakeState → LakeState) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hQ : ContinuousOn (fun p : ℝ × LakeState ↦ Q p.1 p.2) (Set.Icc 0 S ×ˢ Set.univ))
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ s ∈ Set.Icc 0 S, ∀ x y : LakeState, ‖Q s x - Q s y‖ ≤ L * ‖x - y‖)
    (K₀ : LakeState) (hcontract : ffmlCoeff θ σ S * L < 1) :
    ContractingWith
      ⟨ffmlCoeff θ σ S * L, mul_nonneg (ffmlCoeff_nonneg hθ0.le hθ1 hσ0.le hS) hL0⟩
      (generalFfmlMap Q θ σ S hS hθ0 hσ0 hreg hQ K₀) := by
  let K : NNReal := ⟨ffmlCoeff θ σ S * L, mul_nonneg (ffmlCoeff_nonneg hθ0.le hθ1 hσ0.le hS) hL0⟩
  refine ⟨NNReal.coe_lt_coe.mp hcontract, fun K₁ K₂ ↦ ?_⟩
  change edist (generalFfmlMap Q θ σ S hS hθ0 hσ0 hreg hQ K₀ K₁)
      (generalFfmlMap Q θ σ S hS hθ0 hσ0 hreg hQ K₀ K₂) ≤ K * edist K₁ K₂
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_generalFfmlMap_sub_le Q θ σ S hS hθ0 hθ1 hσ0 hreg hQ hL0 hLip K₀ K₁ K₂

/-- Banach contraction existence and uniqueness (`\label{thm52}`) for `generalFfmlMap` under the
contractive condition $\Lambda(\theta, \sigma, S) L < 1$. -/
theorem existsUnique_fixedPoint_generalFfmlMap_of_contracting (Q : ℝ → LakeState → LakeState)
    (θ σ S : ℝ) (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hQ : ContinuousOn (fun p : ℝ × LakeState ↦ Q p.1 p.2) (Set.Icc 0 S ×ˢ Set.univ))
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ s ∈ Set.Icc 0 S, ∀ x y : LakeState, ‖Q s x - Q s y‖ ≤ L * ‖x - y‖)
    (K₀ : LakeState) (hcontract : ffmlCoeff θ σ S * L < 1) :
    ∃! K : LakePath S, generalFfmlMap Q θ σ S hS hθ0 hσ0 hreg hQ K₀ K = K := by
  let hcw := contractingWith_generalFfmlMap Q θ σ S hS hθ0 hθ1 hσ0 hreg hQ hL0 hLip K₀ hcontract
  exact ⟨hcw.fixedPoint _, hcw.fixedPoint_isFixedPt, fun _ hK ↦ hcw.fixedPoint_unique hK⟩

/-- Picard iterates of `generalFfmlMap` converge uniformly in `LakePath S` from any initial guess
`Kinit` to the unique fixed point under $\Lambda(\theta, \sigma, S) L < 1$. -/
theorem tendsto_iterate_generalFfmlMap (Q : ℝ → LakeState → LakeState) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hQ : ContinuousOn (fun p : ℝ × LakeState ↦ Q p.1 p.2) (Set.Icc 0 S ×ˢ Set.univ))
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ s ∈ Set.Icc 0 S, ∀ x y : LakeState, ‖Q s x - Q s y‖ ≤ L * ‖x - y‖)
    (K₀ : LakeState) (hcontract : ffmlCoeff θ σ S * L < 1) (Kinit : LakePath S) :
    ∃ Kstar : LakePath S,
      generalFfmlMap Q θ σ S hS hθ0 hσ0 hreg hQ K₀ Kstar = Kstar ∧
      Tendsto (fun n ↦ (generalFfmlMap Q θ σ S hS hθ0 hσ0 hreg hQ K₀)^[n] Kinit)
        atTop (𝓝 Kstar) := by
  let hcw := contractingWith_generalFfmlMap Q θ σ S hS hθ0 hθ1 hσ0 hreg hQ hL0 hLip K₀ hcontract
  exact ⟨hcw.fixedPoint _, hcw.fixedPoint_isFixedPt, hcw.tendsto_iterate_fixedPoint Kinit⟩

/-- `ffmlMap` is a strict contraction (`ContractingWith`) on `LakePath S` when
$\Lambda(\theta, \sigma, S) \cdot 2\max(\alpha_1, \alpha_2, \alpha_3) < 1$ and
$\theta = 1 \lor \sigma = 1$. -/
theorem contractingWith_ffmlMap (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (hcontract : ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1) :
    ContractingWith
      ⟨ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃),
        mul_nonneg (ffmlCoeff_nonneg hθ0.le hθ1 hσ0.le hS)
          (mul_nonneg (by norm_num)
            (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _))))⟩
      (ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀) :=
  ⟨NNReal.coe_lt_coe.mp hcontract,
    lipschitzWith_ffmlMap N c θ σ S hS hθ0 hθ1 hσ0 hreg hc K₀⟩

/-- Repaired Banach contraction theorem (`\label{thm52}`) for the compartmental system `ffmlMap`:
existence and uniqueness whenever
$\Lambda(\theta, \sigma, S) \cdot 2\max(\alpha_1, \alpha_2, \alpha_3) < 1$ and
$\theta = 1 \lor \sigma = 1$. -/
theorem existsUnique_fixedPoint_ffmlMap_of_contracting (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ)
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (hcontract : ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1) :
    ∃! K : LakePath S, ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ K = K := by
  let hcw := contractingWith_ffmlMap N c θ σ S hS hθ0 hθ1 hσ0 hreg hc K₀ hcontract
  exact ⟨hcw.fixedPoint _, hcw.fixedPoint_isFixedPt, fun _ hK ↦ hcw.fixedPoint_unique hK⟩

/-- Picard iterates of `ffmlMap` converge uniformly in `LakePath S` to the unique fixed point under
the coupled contraction condition
$\Lambda(\theta, \sigma, S) \cdot 2\max(\alpha_1, \alpha_2, \alpha_3) < 1$. -/
theorem tendsto_iterate_ffmlMap (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (hcontract : ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1)
    (Kinit : LakePath S) :
    ∃ Kstar : LakePath S,
      ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ Kstar = Kstar ∧
      Tendsto (fun n ↦ (ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀)^[n] Kinit)
        atTop (𝓝 Kstar) := by
  let hcw := contractingWith_ffmlMap N c θ σ S hS hθ0 hθ1 hσ0 hreg hc K₀ hcontract
  exact ⟨hcw.fixedPoint _, hcw.fixedPoint_isFixedPt, hcw.tendsto_iterate_fixedPoint Kinit⟩

/-- Contractive existence and uniqueness for `biazarLakeNetwork` whenever
$\Lambda(\theta, \sigma, S) \cdot \frac{76}{1180} < 1$ and $\theta = 1 \lor \sigma = 1$. -/
theorem existsUnique_fixedPoint_biazar_of_contracting (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (hcontract : ffmlCoeff θ σ S * (2 * (38 / 1180 : ℝ)) < 1) :
    ∃! K : LakePath S,
      ffmlMap biazarLakeNetwork c θ σ S hS hθ0 hσ0 hreg hc K₀ K = K :=
  existsUnique_fixedPoint_ffmlMap_of_contracting biazarLakeNetwork c θ σ S hS hθ0 hθ1 hσ0 hreg hc K₀
    (by rwa [biazarLakeNetwork_max_lip])

end Contraction

/-! ### Repaired `\label{thm52}`: Global Uniqueness via Fractional Gronwall -/

section GlobalUniqueness

private lemma intervalIntegrable_rpow_mul_norm {S σ : ℝ} (hσ0 : 0 < σ)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 S)) {r : ℝ} (hr0 : 0 ≤ r) (hrS : r ≤ S) :
    IntervalIntegrable (fun w : ℝ ↦ w ^ (σ - 1) * φ w) volume 0 r := by
  have h1 : IntervalIntegrable (fun w : ℝ ↦ w ^ (σ - 1)) volume 0 r := by
    simpa only [sub_self, Real.rpow_zero, mul_one] using
      intervalIntegrable_rpow_mul_sub_rpow zero_lt_one hσ0 hr0
  exact h1.mul_continuousOn (by
    rw [Set.uIcc_of_le hr0]; exact hφ.mono (Set.Icc_subset_Icc_right hrS))

private lemma intervalIntegrable_sub_rpow_mul_norm {S θ : ℝ} (hθ0 : 0 < θ)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 S)) {r : ℝ} (hr0 : 0 ≤ r) (hrS : r ≤ S) :
    IntervalIntegrable (fun w : ℝ ↦ (r - w) ^ (θ - 1) * φ w) volume 0 r := by
  have h1 : IntervalIntegrable (fun w : ℝ ↦ (r - w) ^ (θ - 1)) volume 0 r := by
    simpa only [sub_self, Real.rpow_zero, one_mul] using
      intervalIntegrable_rpow_mul_sub_rpow hθ0 zero_lt_one hr0
  exact h1.mul_continuousOn (by
    rw [Set.uIcc_of_le hr0]; exact hφ.mono (Set.Icc_subset_Icc_right hrS))

private lemma integral_rpow_mul_change_of_vars {S σ : ℝ} (hS : 0 ≤ S) (hσ0 : 0 < σ)
    (φ : Set.Icc (0 : ℝ) S → ℝ) {s : ℝ} (hs : s ∈ Set.Icc 0 S) :
    σ * ∫ w in (0 : ℝ)..s, w ^ (σ - 1) * φ (Set.projIcc 0 S hS w) =
      ∫ τ in (0 : ℝ)..(s ^ σ), φ (Set.projIcc 0 S hS (τ ^ σ⁻¹)) := by
  let u : ℝ → ℝ := fun τ ↦ φ (Set.projIcc 0 S hS (τ ^ σ⁻¹))
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := s) (f := fun w ↦ w ^ σ) (f' := fun w ↦ σ * w ^ (σ - 1)) (g := u)
    (by rw [Set.uIcc_of_le hs.1]; exact continuousOn_id.rpow_const fun _ _ ↦ Or.inr hσ0.le)
    (fun w hw ↦ by
      rw [min_eq_left hs.1, max_eq_right hs.1] at hw
      exact Real.hasDerivAt_rpow_const (Or.inl hw.1.ne'))
    (fun w hw ↦ by
      rw [min_eq_left hs.1, max_eq_right hs.1] at hw
      exact mul_nonneg hσ0.le (Real.rpow_nonneg hw.1.le _))
  rw [Real.zero_rpow hσ0.ne'] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun w hw ↦ ?_
  rw [Set.uIcc_of_le hs.1] at hw
  simp only [Function.comp_apply, u, Real.rpow_rpow_inv hw.1 hσ0.ne']
  ring

/-- Pointwise fractional integral bound in Regime A ($\theta = 1$, $\sigma > 0$):
$\|F(K_1)(s) - F(K_2)(s)\|_1 \le 2\max(\alpha_1, \alpha_2, \alpha_3) \cdot \sigma \int_0^s
w^{\sigma - 1} \|K_1(w) - K_2(w)\|_1\,\mathrm{d}w$. -/
theorem norm_ffmlMap_sub_apply_one_left (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ}
    (hS : 0 ≤ S) (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    (K₁ K₂ : LakePath S) (s : Set.Icc (0 : ℝ) S) :
    ‖ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ K₁ s -
        ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ K₂ s‖ ≤
      (2 * max (max N.lip₁ N.lip₂) N.lip₃) *
        (σ * ∫ w in (0 : ℝ)..s.1, w ^ (σ - 1) *
          ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖) := by
  let L : ℝ := 2 * max (max N.lip₁ N.lip₂) N.lip₃
  have h1 := intervalIntegrable_ffml zero_lt_one hσ0 s.2.1
    ((N.continuousOn_rhs_comp hS hc K₁).mono (Set.Icc_subset_Icc_right s.2.2))
  have h2 := intervalIntegrable_ffml zero_lt_one hσ0 s.2.1
    ((N.continuousOn_rhs_comp hS hc K₂).mono (Set.Icc_subset_Icc_right s.2.2))
  have hφ_cont : Continuous fun w : ℝ ↦
      ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖ :=
    ((K₁.continuous.comp continuous_projIcc).sub (K₂.continuous.comp continuous_projIcc)).norm
  have hdom : IntervalIntegrable
      (fun w : ℝ ↦ L * (w ^ (σ - 1) *
        ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖))
      volume 0 s.1 :=
    (intervalIntegrable_rpow_mul_norm hσ0 hφ_cont.continuousOn s.2.1 s.2.2).const_mul L
  have hint_norm :
      ‖∫ w in (0 : ℝ)..s.1, (w ^ (σ - 1)) •
        (N.rhs c w (K₁ (Set.projIcc 0 S hS w)) - N.rhs c w (K₂ (Set.projIcc 0 S hS w)))‖ ≤
      L * ∫ w in (0 : ℝ)..s.1, w ^ (σ - 1) *
        ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖ := by
    have hnorm :
        ‖∫ w in (0 : ℝ)..s.1, (w ^ (σ - 1)) •
          (N.rhs c w (K₁ (Set.projIcc 0 S hS w)) - N.rhs c w (K₂ (Set.projIcc 0 S hS w)))‖ ≤
        ∫ w in (0 : ℝ)..s.1, L * (w ^ (σ - 1) *
          ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖) := by
      refine intervalIntegral.norm_integral_le_of_norm_le s.2.1 ?_ hdom
      filter_upwards with w hw
      have hker : 0 ≤ w ^ (σ - 1) := Real.rpow_nonneg hw.1.le _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hker]
      exact (mul_le_mul_of_nonneg_left (N.norm_rhs_sub_le c w _ _) hker).trans_eq (by ring)
    exact hnorm.trans_eq (intervalIntegral.integral_const_mul _ _)
  rw [ffmlMap_apply, ffmlMap_apply, ffmlRaw_def, ffmlRaw_def, add_sub_add_left_eq_sub,
    ← ffmlIntegral_sub h1 h2, ffmlIntegral_one_left, norm_smul, Real.norm_eq_abs, abs_of_pos hσ0]
  calc σ * ‖∫ w in (0 : ℝ)..s.1, (w ^ (σ - 1)) •
          (N.rhs c w (K₁ (Set.projIcc 0 S hS w)) - N.rhs c w (K₂ (Set.projIcc 0 S hS w)))‖
      ≤ σ * (L * ∫ w in (0 : ℝ)..s.1, w ^ (σ - 1) *
          ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖) :=
        mul_le_mul_of_nonneg_left hint_norm hσ0.le
    _ = L * (σ * ∫ w in (0 : ℝ)..s.1, w ^ (σ - 1) *
          ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖) := by ring

/-- Gronwall comparison estimate in Regime A ($\theta = 1$, $\sigma > 0$): any two trajectories
$K_1, K_2 \in \mathrm{LakePath}\ S$ satisfying a pointwise $\sigma$-weighted Gronwall inequality
with constant forcing $\varepsilon \ge 0$ and slope $L \ge 0$ obey
$\|K_1 - K_2\|_{\mathbb{X}} \le \varepsilon \exp(L S^\sigma)$. -/
theorem dist_le_gronwall_one_left {S σ ε L : ℝ} (hS : 0 ≤ S) (hσ0 : 0 < σ)
    (hε : 0 ≤ ε) (hL : 0 ≤ L) (K₁ K₂ : LakePath S)
    (hstep : ∀ s : Set.Icc (0 : ℝ) S,
      ‖K₁ s - K₂ s‖ ≤ ε + L * (σ * ∫ w in (0 : ℝ)..s.1, w ^ (σ - 1) *
        ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖)) :
    ‖K₁ - K₂‖ ≤ ε * Real.exp (L * S ^ σ) := by
  let B : ℝ := S ^ σ
  have hB : 0 ≤ B := Real.rpow_nonneg hS σ
  let φ : ℝ → ℝ := fun w ↦ ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖
  let u : ℝ → ℝ := fun τ ↦ φ (τ ^ σ⁻¹)
  have hu_cont : ContinuousOn u (Set.Icc 0 B) :=
    ((K₁.continuous.comp continuous_projIcc).sub
      (K₂.continuous.comp continuous_projIcc)).norm.comp_continuousOn
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (inv_pos.mpr hσ0).le)
  have hstep_u : ∀ r ∈ Set.Ioc 0 B,
      u r ≤ ε * r ^ ((1 : ℝ) - 1) + L * ∫ τ in (0 : ℝ)..r, (r - τ) ^ ((1 : ℝ) - 1) * u τ := by
    intro r hr
    let s : ℝ := r ^ σ⁻¹
    have hs0 : 0 ≤ s := Real.rpow_nonneg hr.1.le _
    have hsS : s ≤ S := (Real.rpow_le_rpow hr.1.le hr.2 (inv_pos.mpr hσ0).le).trans_eq
      (Real.rpow_rpow_inv hS hσ0.ne')
    have hs_mem : s ∈ Set.Icc 0 S := ⟨hs0, hsS⟩
    have h1 := hstep ⟨s, hs_mem⟩
    have hchg := integral_rpow_mul_change_of_vars hS hσ0
      (fun x : Set.Icc (0 : ℝ) S ↦ ‖K₁ x - K₂ x‖) hs_mem
    have h2 : σ * ∫ w in (0 : ℝ)..s, w ^ (σ - 1) * φ w = ∫ τ in (0 : ℝ)..r, u τ := by
      calc σ * ∫ w in (0 : ℝ)..s, w ^ (σ - 1) * φ w
          = ∫ τ in (0 : ℝ)..(s ^ σ), u τ := hchg
        _ = ∫ τ in (0 : ℝ)..r, u τ := by rw [Real.rpow_inv_rpow hr.1.le hσ0.ne']
    have hu_eq : u r = ‖K₁ ⟨s, hs_mem⟩ - K₂ ⟨s, hs_mem⟩‖ := by
      dsimp only [u, φ]; rw [Set.projIcc_of_mem hS hs_mem]
    change _ ≤ ε + L * (σ * ∫ w in (0 : ℝ)..s, w ^ (σ - 1) * φ w) at h1
    rw [h2] at h1
    simpa only [hu_eq, sub_self, Real.rpow_zero, mul_one, one_mul] using h1
  have hu_gron : ∀ τ ∈ Set.Icc 0 B, u τ ≤ ε * Real.exp (L * B) := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · have hexp : 1 ≤ Real.exp (L * B) := Real.one_le_exp (mul_nonneg hL hB)
      have h0 := hstep ⟨0, ⟨le_rfl, hS⟩⟩
      simp only [intervalIntegral.integral_same, mul_zero, add_zero] at h0
      calc u 0 = ‖K₁ ⟨0, ⟨le_rfl, hS⟩⟩ - K₂ ⟨0, ⟨le_rfl, hS⟩⟩‖ := by
            simp [u, φ, Real.zero_rpow (inv_pos.mpr hσ0).ne', Set.projIcc_left]
        _ ≤ ε := h0
        _ ≤ ε * Real.exp (L * B) := le_mul_of_one_le_right hε hexp
    · have hgr := MeasureTheory.fractional_gronwall_rpow_mittagLeffler
        zero_lt_one zero_lt_one hε (fun _ _ ↦ norm_nonneg _)
        (hu_cont.intervalIntegrable_of_Icc hB) (fun _ _ ↦ hL) monotoneOn_const hstep_u
        ⟨hτ_pos, hτ.2⟩ le_rfl
      simp only [Real.Gamma_one, mul_one, sub_self, Real.rpow_zero, Real.rpow_one,
        Real.mittagLeffler_one_one] at hgr
      exact hgr.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hL)) hε)
  rw [ContinuousMap.norm_le _ (mul_nonneg hε (Real.exp_pos _).le)]
  intro s
  have hs_pow : s.1 ^ σ ∈ Set.Icc 0 B :=
    ⟨Real.rpow_nonneg s.2.1 σ, Real.rpow_le_rpow s.2.1 s.2.2 hσ0.le⟩
  simpa [ContinuousMap.sub_apply, u, φ, Real.rpow_rpow_inv s.2.1 hσ0.ne',
    Set.projIcc_of_mem hS s.2] using hu_gron (s.1 ^ σ) hs_pow

/-- Global uniqueness of fixed points of `generalFfmlMap` at $\theta = 1$, $\sigma > 0$, for ALL
$S \ge 0$, whenever `Q` is globally `L`-Lipschitz in its state argument on $[0, S]$. -/
theorem fixedPoint_generalFfmlMap_one_left_unique (Q : ℝ → LakeState → LakeState)
    {σ S : ℝ} (hS : 0 ≤ S) (hσ0 : 0 < σ)
    (hQ : ContinuousOn (fun p : ℝ × LakeState ↦ Q p.1 p.2) (Set.Icc 0 S ×ˢ Set.univ))
    {L : ℝ} (hL0 : 0 ≤ L)
    (hLip : ∀ s ∈ Set.Icc 0 S, ∀ x y : LakeState, ‖Q s x - Q s y‖ ≤ L * ‖x - y‖)
    (K₀ : LakeState) {K₁ K₂ : LakePath S}
    (hK₁ : generalFfmlMap Q 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hQ K₀ K₁ = K₁)
    (hK₂ : generalFfmlMap Q 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hQ K₀ K₂ = K₂) :
    K₁ = K₂ := by
  have hnorm : ‖K₁ - K₂‖ ≤ 0 * Real.exp (L * S ^ σ) := by
    refine dist_le_gronwall_one_left hS hσ0 le_rfl hL0 K₁ K₂ fun s ↦ ?_
    have hcont : ∀ K : LakePath S, ContinuousOn (fun w ↦ Q w (K (Set.projIcc 0 S hS w)))
        (Set.Icc 0 s.1) := fun K ↦
      (hQ.comp (continuous_id.prodMk (K.continuous.comp continuous_projIcc)).continuousOn
        fun _ hw ↦ ⟨hw, Set.mem_univ _⟩).mono (Set.Icc_subset_Icc_right s.2.2)
    have hφ_cont : Continuous fun w : ℝ ↦
        ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖ :=
      ((K₁.continuous.comp continuous_projIcc).sub (K₂.continuous.comp continuous_projIcc)).norm
    have hdom : IntervalIntegrable
        (fun w : ℝ ↦ L * (w ^ (σ - 1) * ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖))
        volume 0 s.1 :=
      (intervalIntegrable_rpow_mul_norm hσ0 hφ_cont.continuousOn s.2.1 s.2.2).const_mul L
    have hKs₁ := congrArg (fun M : LakePath S ↦ M s) hK₁
    have hKs₂ := congrArg (fun M : LakePath S ↦ M s) hK₂
    rw [← hKs₁, ← hKs₂, generalFfmlMap_apply, generalFfmlMap_apply, generalFfmlRaw_def,
      generalFfmlRaw_def, add_sub_add_left_eq_sub,
      ← ffmlIntegral_sub (intervalIntegrable_ffml zero_lt_one hσ0 s.2.1 (hcont K₁))
        (intervalIntegrable_ffml zero_lt_one hσ0 s.2.1 (hcont K₂)),
      ffmlIntegral_one_left, norm_smul, Real.norm_eq_abs, abs_of_pos hσ0, zero_add]
    have hint_norm :
        ‖∫ w in (0 : ℝ)..s.1, (w ^ (σ - 1)) •
          (Q w (K₁ (Set.projIcc 0 S hS w)) - Q w (K₂ (Set.projIcc 0 S hS w)))‖ ≤
        L * ∫ w in (0 : ℝ)..s.1, w ^ (σ - 1) *
          ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖ := by
      have h1 :
          ‖∫ w in (0 : ℝ)..s.1, (w ^ (σ - 1)) •
            (Q w (K₁ (Set.projIcc 0 S hS w)) - Q w (K₂ (Set.projIcc 0 S hS w)))‖ ≤
          ∫ w in (0 : ℝ)..s.1, L * (w ^ (σ - 1) *
            ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖) := by
        refine intervalIntegral.norm_integral_le_of_norm_le s.2.1 ?_ hdom
        filter_upwards with w hw
        have hker : 0 ≤ w ^ (σ - 1) := Real.rpow_nonneg hw.1.le _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hker]
        exact (mul_le_mul_of_nonneg_left
          (hLip w ⟨hw.1.le, hw.2.trans s.2.2⟩ _ _) hker).trans_eq (by ring)
      exact h1.trans_eq (intervalIntegral.integral_const_mul _ _)
    calc σ * ‖∫ w in (0 : ℝ)..s.1, (w ^ (σ - 1)) •
            (Q w (K₁ (Set.projIcc 0 S hS w)) - Q w (K₂ (Set.projIcc 0 S hS w)))‖
        ≤ σ * (L * ∫ w in (0 : ℝ)..s.1, w ^ (σ - 1) *
            ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖) :=
          mul_le_mul_of_nonneg_left hint_norm hσ0.le
      _ = L * (σ * ∫ w in (0 : ℝ)..s.1, w ^ (σ - 1) *
            ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖) := by ring
  rw [zero_mul] at hnorm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-- Global uniqueness of fixed points for `ffmlMap` at $\theta = 1$, $\sigma > 0$, for ALL
$S \ge 0$. -/
theorem fixedPoint_ffmlMap_one_left_unique (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ}
    (hS : 0 ≤ S) (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    {K₁ K₂ : LakePath S}
    (hK₁ : ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ K₁ = K₁)
    (hK₂ : ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ K₂ = K₂) :
    K₁ = K₂ := by
  have hL_nn : 0 ≤ 2 * max (max N.lip₁ N.lip₂) N.lip₃ :=
    mul_nonneg (by norm_num)
      (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hF := generalFfmlMap_rhs_eq_ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀
  rw [← hF] at hK₁ hK₂
  exact fixedPoint_generalFfmlMap_one_left_unique (N.rhs c) hS hσ0 (N.continuousOn_rhs hc)
    hL_nn (fun s _ x y ↦ N.norm_rhs_sub_le c s x y) K₀ hK₁ hK₂

/-- Global existence and uniqueness (`\label{thm52}`, Regime A) for `ffmlMap` at $\theta = 1$,
for ALL $S \ge 0$, $\sigma > 0$, continuous $c$, and initial condition $K_0$. -/
theorem existsUnique_fixedPoint_ffmlMap_one_left (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ}
    (hS : 0 ≤ S) (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) :
    ∃! K : LakePath S, ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ K = K := by
  obtain ⟨K, hK⟩ := exists_fixedPoint_ffmlMap_one_left N c hS hσ0 hc K₀
  exact ⟨K, hK, fun K' hK' ↦ fixedPoint_ffmlMap_one_left_unique N c hS hσ0 hc K₀ hK' hK⟩

/-- Global existence and uniqueness for `biazarLakeNetwork` at $\theta = 1$, for ALL $S \ge 0$,
$\sigma > 0$, continuous $c$, and $K_0$. -/
theorem existsUnique_fixedPoint_biazar_one_left (c : ℝ → ℝ) {σ S : ℝ} (hS : 0 ≤ S) (hσ0 : 0 < σ)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) :
    ∃! K : LakePath S,
      ffmlMap biazarLakeNetwork c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ K = K :=
  existsUnique_fixedPoint_ffmlMap_one_left biazarLakeNetwork c hS hσ0 hc K₀

/-- Pointwise operator difference estimate in Regime B ($\sigma = 1$, $\theta \in (0, 1]$):
$$\|F(K_1)(s) - F(K_2)(s)\|_1 \le \frac{1 - \theta}{\mathcal{AB}(\theta)} L \|K_1(s) - K_2(s)\|_1
+ \frac{\theta L}{\mathcal{AB}(\theta)\Gamma(\theta)} \int_0^s (s - w)^{\theta - 1}
\|K_1(w) - K_2(w)\|_1\,\mathrm{d}w,$$
where $L = 2 \max(\alpha_1, \alpha_2, \alpha_3)$. -/
theorem norm_ffmlMap_sub_apply_one_right (N : LakeNetwork) (c : ℝ → ℝ) {θ S : ℝ}
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState) (K₁ K₂ : LakePath S) (s : Set.Icc (0 : ℝ) S) :
    let L : ℝ := 2 * max (max N.lip₁ N.lip₂) N.lip₃
    ‖ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ K₁ s -
        ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ K₂ s‖ ≤
      ((1 - θ) / abConst θ * L) * ‖K₁ s - K₂ s‖ +
      (θ * L / (abConst θ * Real.Gamma θ)) *
        ∫ w in (0 : ℝ)..s.1, (s.1 - w) ^ (θ - 1) *
          ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖ := by
  intro L
  have hL_nn : 0 ≤ L := mul_nonneg (by norm_num)
    (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hab : 0 < abConst θ := abConst_pos hθ0.le hθ1
  have hGθ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ0
  have hκ_nn : 0 ≤ (1 - θ) / abConst θ := div_nonneg (sub_nonneg.mpr hθ1) hab.le
  have hsc_nn : 0 ≤ θ / (abConst θ * Real.Gamma θ) := by positivity
  have h1 := intervalIntegrable_ffml hθ0 zero_lt_one s.2.1
    ((N.continuousOn_rhs_comp hS hc K₁).mono (Set.Icc_subset_Icc_right s.2.2))
  have h2 := intervalIntegrable_ffml hθ0 zero_lt_one s.2.1
    ((N.continuousOn_rhs_comp hS hc K₂).mono (Set.Icc_subset_Icc_right s.2.2))
  have hφ_cont : Continuous fun w : ℝ ↦
      ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖ :=
    ((K₁.continuous.comp continuous_projIcc).sub (K₂.continuous.comp continuous_projIcc)).norm
  have hdom : IntervalIntegrable
      (fun w : ℝ ↦ L * ((s.1 - w) ^ (θ - 1) *
        ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖))
      volume 0 s.1 :=
    (intervalIntegrable_sub_rpow_mul_norm hθ0 hφ_cont.continuousOn s.2.1 s.2.2).const_mul L
  have hint_norm :
      ‖∫ w in (0 : ℝ)..s.1, ((s.1 - w) ^ (θ - 1)) •
        (N.rhs c w (K₁ (Set.projIcc 0 S hS w)) - N.rhs c w (K₂ (Set.projIcc 0 S hS w)))‖ ≤
      L * ∫ w in (0 : ℝ)..s.1, (s.1 - w) ^ (θ - 1) *
        ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖ := by
    have hnorm :
        ‖∫ w in (0 : ℝ)..s.1, ((s.1 - w) ^ (θ - 1)) •
          (N.rhs c w (K₁ (Set.projIcc 0 S hS w)) - N.rhs c w (K₂ (Set.projIcc 0 S hS w)))‖ ≤
        ∫ w in (0 : ℝ)..s.1, L * ((s.1 - w) ^ (θ - 1) *
          ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖) := by
      refine intervalIntegral.norm_integral_le_of_norm_le s.2.1 ?_ hdom
      filter_upwards with w hw
      have hker : 0 ≤ (s.1 - w) ^ (θ - 1) := Real.rpow_nonneg (sub_nonneg.mpr hw.2) _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hker]
      exact (mul_le_mul_of_nonneg_left (N.norm_rhs_sub_le c w _ _) hker).trans_eq (by ring)
    exact hnorm.trans_eq (intervalIntegral.integral_const_mul _ _)
  have hbd_term :
      ‖((1 - θ) / abConst θ) • (N.rhs c s.1 (K₁ s) - N.rhs c s.1 (K₂ s))‖ ≤
        ((1 - θ) / abConst θ * L) * ‖K₁ s - K₂ s‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hκ_nn]
    calc (1 - θ) / abConst θ * ‖N.rhs c s.1 (K₁ s) - N.rhs c s.1 (K₂ s)‖
        ≤ (1 - θ) / abConst θ * (L * ‖K₁ s - K₂ s‖) :=
          mul_le_mul_of_nonneg_left (N.norm_rhs_sub_le c s.1 (K₁ s) (K₂ s)) hκ_nn
      _ = ((1 - θ) / abConst θ * L) * ‖K₁ s - K₂ s‖ := by ring
  rw [ffmlMap_apply, ffmlMap_apply, ffmlRaw_def, ffmlRaw_def, add_sub_add_left_eq_sub,
    ← ffmlIntegral_sub h1 h2, ffmlIntegral_def]
  simp only [sub_self, Real.rpow_zero, one_mul, mul_one, Pi.sub_apply, Set.projIcc_of_mem hS s.2]
  refine (norm_add_le _ _).trans ?_
  rw [add_comm (((1 - θ) / abConst θ * L) * ‖K₁ s - K₂ s‖)]
  refine add_le_add ?_ hbd_term
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsc_nn]
  calc θ / (abConst θ * Real.Gamma θ) *
        ‖∫ w in (0 : ℝ)..s.1, ((s.1 - w) ^ (θ - 1)) •
          (N.rhs c w (K₁ (Set.projIcc 0 S hS w)) - N.rhs c w (K₂ (Set.projIcc 0 S hS w)))‖
      ≤ θ / (abConst θ * Real.Gamma θ) * (L * ∫ w in (0 : ℝ)..s.1, (s.1 - w) ^ (θ - 1) *
          ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖) :=
        mul_le_mul_of_nonneg_left hint_norm hsc_nn
    _ = θ * L / (abConst θ * Real.Gamma θ) *
          ∫ w in (0 : ℝ)..s.1, (s.1 - w) ^ (θ - 1) *
            ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖ := by ring

/-- Gronwall comparison estimate in Regime B ($\sigma = 1$, $\theta \in (0, 1]$): any two
trajectories $K_1, K_2 \in \mathrm{LakePath}\ S$ obeying a pointwise implicit-Volterra inequality
with boundary contraction factor $\kappa L < 1$, constant forcing $\varepsilon \ge 0$, and
Volterra slope $g \ge 0$ satisfy
$$\|K_1 - K_2\|_{\mathbb{X}} \le \frac{\varepsilon}{1 - \kappa L}
E_{\theta, 1}\!\left(\frac{g}{1 - \kappa L} \Gamma(\theta) S^\theta\right).$$ -/
theorem dist_le_gronwall_one_right {S θ ε κL g : ℝ} (hS : 0 ≤ S) (hθ0 : 0 < θ)
    (hε : 0 ≤ ε) (hκL : κL < 1) (hg : 0 ≤ g) (K₁ K₂ : LakePath S)
    (hstep : ∀ s : Set.Icc (0 : ℝ) S,
      ‖K₁ s - K₂ s‖ ≤ ε + κL * ‖K₁ s - K₂ s‖ + g * ∫ w in (0 : ℝ)..s.1,
        (s.1 - w) ^ (θ - 1) * ‖K₁ (Set.projIcc 0 S hS w) - K₂ (Set.projIcc 0 S hS w)‖) :
    ‖K₁ - K₂‖ ≤ (ε / (1 - κL)) * Real.mittagLeffler θ 1 (g / (1 - κL) * Real.Gamma θ * S ^ θ) := by
  have hden : 0 < 1 - κL := sub_pos.mpr hκL
  have hc0 : 0 ≤ ε / (1 - κL) := div_nonneg hε hden.le
  have hg0 : 0 ≤ g / (1 - κL) := div_nonneg hg hden.le
  have hGθ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ0
  have hml_ge1 : 1 ≤ Real.mittagLeffler θ 1 (g / (1 - κL) * Real.Gamma θ * S ^ θ) := by
    simpa using MeasureTheory.mittagLeffler_mono_of_nonneg hθ0 zero_lt_one le_rfl (by positivity)
  let u : ℝ → ℝ := fun r ↦ ‖K₁ (Set.projIcc 0 S hS r) - K₂ (Set.projIcc 0 S hS r)‖
  have hu_cont : ContinuousOn u (Set.Icc 0 S) :=
    ((K₁.continuous.comp continuous_projIcc).sub (K₂.continuous.comp continuous_projIcc)).norm
      |>.continuousOn
  have hstep_div : ∀ r ∈ Set.Icc (0 : ℝ) S,
      u r ≤ ε / (1 - κL) + (g / (1 - κL)) * ∫ w in (0 : ℝ)..r, (r - w) ^ (θ - 1) * u w := by
    intro r hr
    have hr1 := hstep ⟨r, hr⟩
    have hu_eq : u r = ‖K₁ ⟨r, hr⟩ - K₂ ⟨r, hr⟩‖ := by
      dsimp only [u]; rw [Set.projIcc_of_mem hS hr]
    have hmul : (1 - κL) * u r ≤ ε + g * ∫ w in (0 : ℝ)..r, (r - w) ^ (θ - 1) * u w := by
      rw [hu_eq]; linarith [hr1]
    calc u r = ((1 - κL) * u r) / (1 - κL) := by field_simp [hden.ne']
      _ ≤ (ε + g * ∫ w in (0 : ℝ)..r, (r - w) ^ (θ - 1) * u w) / (1 - κL) :=
          div_le_div_of_nonneg_right hmul hden.le
      _ = ε / (1 - κL) + (g / (1 - κL)) * ∫ w in (0 : ℝ)..r, (r - w) ^ (θ - 1) * u w := by ring
  have hu_gron : ∀ t ∈ Set.Icc (0 : ℝ) S,
      u t ≤ (ε / (1 - κL)) * Real.mittagLeffler θ 1 (g / (1 - κL) * Real.Gamma θ * S ^ θ) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have h0 := hstep_div 0 ⟨le_rfl, hS⟩
      simp only [intervalIntegral.integral_same, mul_zero, add_zero] at h0
      exact h0.trans (le_mul_of_one_le_right hc0 hml_ge1)
    · have hgr := MeasureTheory.fractional_gronwall_rpow_mittagLeffler hθ0 zero_lt_one hc0
        (fun _ _ ↦ norm_nonneg _) (hu_cont.intervalIntegrable_of_Icc hS)
        (fun _ _ ↦ hg0) monotoneOn_const
        (fun r hr ↦ by simpa using hstep_div r (Set.Ioc_subset_Icc_self hr))
        ⟨ht_pos, ht.2⟩ le_rfl
      simp only [Real.Gamma_one, mul_one, sub_self, Real.rpow_zero] at hgr
      have hmono := MeasureTheory.mittagLeffler_mono_of_nonneg hθ0 zero_lt_one
        (x := g / (1 - κL) * Real.Gamma θ * t ^ θ) (y := g / (1 - κL) * Real.Gamma θ * S ^ θ)
        (by positivity) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 hθ0.le)
          (by positivity))
      exact hgr.trans (mul_le_mul_of_nonneg_left hmono hc0)
  rw [ContinuousMap.norm_le _ (mul_nonneg hc0 (by linarith))]
  intro s
  simpa [ContinuousMap.sub_apply, u, Set.projIcc_of_mem hS s.2] using hu_gron s.1 s.2

/-- Global uniqueness of fixed points for `ffmlMap` at $\sigma = 1$, $\theta \in (0, 1]$, for ALL
$S \ge 0$, whenever
$\frac{1 - \theta}{\mathcal{AB}(\theta)} \cdot 2\max(\alpha_1, \alpha_2, \alpha_3) < 1$. -/
theorem fixedPoint_ffmlMap_one_right_unique (N : LakeNetwork) (c : ℝ → ℝ) {θ S : ℝ}
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState)
    (hsmall : ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1)
    {K₁ K₂ : LakePath S}
    (hK₁ : ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ K₁ = K₁)
    (hK₂ : ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ K₂ = K₂) :
    K₁ = K₂ := by
  let L : ℝ := 2 * max (max N.lip₁ N.lip₂) N.lip₃
  have hL_nn : 0 ≤ L := mul_nonneg (by norm_num)
    (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hab : 0 < abConst θ := abConst_pos hθ0.le hθ1
  have hGθ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ0
  have hnorm : ‖K₁ - K₂‖ ≤
      (0 / (1 - (1 - θ) / abConst θ * L)) *
        Real.mittagLeffler θ 1 ((θ * L / (abConst θ * Real.Gamma θ)) /
          (1 - (1 - θ) / abConst θ * L) * Real.Gamma θ * S ^ θ) := by
    refine dist_le_gronwall_one_right hS hθ0 le_rfl hsmall (by positivity) K₁ K₂ fun s ↦ ?_
    have hKs₁ := congrArg (fun M : LakePath S ↦ M s) hK₁
    have hKs₂ := congrArg (fun M : LakePath S ↦ M s) hK₂
    have hbd := norm_ffmlMap_sub_apply_one_right N c hS hθ0 hθ1 hc K₀ K₁ K₂ s
    rw [hKs₁, hKs₂] at hbd
    simpa only [zero_add] using hbd
  simp only [zero_div, zero_mul] at hnorm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-- Global existence and uniqueness (`\label{thm52}`, Regime B) for `ffmlMap` at $\sigma = 1$,
$\theta \in (0, 1]$, for ALL $S \ge 0$, continuous $c$, and $K_0$, whenever
$\frac{1 - \theta}{\mathcal{AB}(\theta)} \cdot 2\max(\alpha_1, \alpha_2, \alpha_3) < 1$. -/
theorem existsUnique_fixedPoint_ffmlMap_one_right (N : LakeNetwork) (c : ℝ → ℝ) {θ S : ℝ}
    (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState)
    (hsmall : ((1 - θ) / abConst θ) * (2 * max (max N.lip₁ N.lip₂) N.lip₃) < 1) :
    ∃! K : LakePath S, ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ K = K := by
  obtain ⟨K, hK⟩ := exists_fixedPoint_ffmlMap_one_right N c hS hθ0 hθ1 hc K₀ hsmall
  exact ⟨K, hK, fun K' hK' ↦
    fixedPoint_ffmlMap_one_right_unique N c hS hθ0 hθ1 hc K₀ hsmall hK' hK⟩

/-- Global existence and uniqueness for `biazarLakeNetwork` at $\sigma = 1$, for EVERY
$\theta \in (0, 1]$, EVERY $S \ge 0$, continuous $c$, and $K_0$. -/
theorem existsUnique_fixedPoint_biazar_one_right (c : ℝ → ℝ) {θ S : ℝ} (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) :
    ∃! K : LakePath S,
      ffmlMap biazarLakeNetwork c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ K = K := by
  have hab : 0 < abConst θ := abConst_pos hθ0.le hθ1
  have hGθ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ0
  have hκ_lt : (1 - θ) / abConst θ < 1 := by
    rw [div_lt_one hab, abConst_def]
    linarith [div_pos hθ0 hGθ]
  have hsmall : ((1 - θ) / abConst θ) *
      (2 * max (max biazarLakeNetwork.lip₁ biazarLakeNetwork.lip₂) biazarLakeNetwork.lip₃) < 1 := by
    rw [biazarLakeNetwork_max_lip]
    calc ((1 - θ) / abConst θ) * (2 * (38 / 1180 : ℝ))
        ≤ 1 * (2 * (38 / 1180 : ℝ)) := mul_le_mul_of_nonneg_right hκ_lt.le (by norm_num)
      _ < 1 := by norm_num
  exact existsUnique_fixedPoint_ffmlMap_one_right biazarLakeNetwork c hS hθ0 hθ1 hc K₀ hsmall

end GlobalUniqueness

end Papers.arxiv_2406_12856
