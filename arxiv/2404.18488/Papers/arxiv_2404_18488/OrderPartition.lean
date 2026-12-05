module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingting Zhu, Xiongtao Zhang, "Emergent
   dynamics of the inertial Kuramoto model with frustration on a locally coupled graph",
   arXiv:2404.18488, https://arxiv.org/abs/2404.18488v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tingting Zhu and Xiongtao Zhang,
"Emergent dynamics of the inertial Kuramoto model with frustration on a locally coupled graph",
arXiv:2404.18488 (v1), https://arxiv.org/abs/2404.18488v1 (Nonlinearity, 2025-09-09,
DOI: https://doi.org/10.1088/1361-6544/adfff4). Original paper copyright (c) 2024 Tingting Zhu and
Xiongtao Zhang, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or copyright
holders is implied. See Papers/arxiv_2404_18488/README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2404_18488.Defs
public import TauCeti.Analysis.ODE.GlobalSolution

import PaperLib.Analysis.ODE.AnalyticSystem
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Real-Analytic Global Flow, Piecewise-Monotone Time Partition, and Interval Differentiation

Global Cauchy existence, uniqueness, and real-analyticity for the inertial Kuramoto system with
phase frustration, countable time-line partitioning into half-open intervals on which oscillator
phases, frequencies, accelerations, and jerks preserve nondecreasing orderings, explicit first- and
second-order interval derivatives of the sorted convex-combination diameters $Q$, $F$, $A$, $B$ and
hypocoercive energies $\mathcal{E}_1$, $\mathcal{E}_2$, and right-derivative Grönwall comparison
estimates.

## Main declarations

- **Global Lipschitz flow and real-analyticity**: `kuramotoVectorField`, `kuramotoLipschitzConst`,
  `lipschitzWith_kuramotoVectorField`, `exists_lipschitz_kuramotoVectorField`,
  `analyticOnNhd_kuramotoVectorField`, `kuramotoGlobalOrbit`, `exists_global_inertialKuramotoSol`,
  `eq_on_Ici_of_isInertialKuramotoSol`, `analyticOnNhd_kuramotoGlobalOrbit`,
  `exists_analyticOnNhd_extensions_of_isInertialKuramotoSol`.
- **Analytic finite-crossings and piecewise-monotone time partition**: `finite_crossings_Icc`,
  `orderCrossingSet`, `orderSplitSeq`, `orderInterval`, `strictMono_orderSplitSeq`,
  `tendsto_orderSplitSeq_atTop`, `iUnion_orderInterval`, `orderInterval_subset_Ici`,
  `exists_monotone_perms_on_orderInterval`, `ae_mem_interior_orderInterval`.
- **Interval derivatives and ODE balance identities**:
  `hasDerivWithinAt_phaseConvDiam_on_orderInterval`,
  `hasDerivWithinAt_derivWithin_phaseConvDiam_on_orderInterval`,
  `abs_secondDerivWithin_phaseConvDiam_le_accelConvDiam`,
  `mul_secondDerivWithin_add_derivWithin_phaseConvDiam_eq`,
  `hasDerivWithinAt_freqConvDiam_on_orderInterval`,
  `hasDerivWithinAt_derivWithin_freqConvDiam_on_orderInterval`,
  `abs_secondDerivWithin_freqConvDiam_le_jerkConvDiam`, `mul_derivWithin_add_freqConvDiam_eq`,
  `mul_secondDerivWithin_add_derivWithin_freqConvDiam_eq`,
  `hasDerivWithinAt_accelConvDiam_on_orderInterval`, `mul_derivWithin_add_accelConvDiam_eq`,
  `hasDerivWithinAt_jerkConvDiam_on_orderInterval`, `mul_derivWithin_add_jerkConvDiam_eq`,
  `hasDerivWithinAt_phaseEnergy_on_orderInterval`, `hasDerivWithinAt_freqEnergy_on_orderInterval`,
  `differentiableAt_phaseEnergy_of_mem_Ioo`, `deriv_phaseEnergy_eq_derivWithin_of_mem_Ioo`,
  `differentiableAt_freqEnergy_of_mem_Ioo`, `deriv_freqEnergy_eq_derivWithin_of_mem_Ioo`.
- **Right-derivative Grönwall comparison**: `le_affine_exp_of_right_deriv_Ico`,
  `le_max_of_right_deriv_Ico`, `le_affine_exp_of_right_deriv_Ici`, `le_max_of_right_deriv_Ici`,
  `le_mul_exp_of_right_deriv_neg_mul_Ici`, `le_of_right_deriv_affine_after_time`.

## Source correspondence

Sections 1–4 (`\label{sec:1}`–`\label{sec:4}`) of `arXiv:2404.18488v1`:
- Section 1 and Section 2: global existence, uniqueness, and real-analyticity of trajectories
  (`kuramotoVectorField`, `exists_global_inertialKuramotoSol`, `eq_on_Ici_of_isInertialKuramotoSol`,
  `exists_analyticOnNhd_extensions_of_isInertialKuramotoSol`).
- Section 3 and Section 4: countable half-open time
  partitions $I_l = [t_{l-1}, t_l)$ and $J_l = [s_{l-1}, s_l)$ preserving oscillator orderings
  (`finite_crossings_Icc`, `orderSplitSeq`, `orderInterval`, `iUnion_orderInterval`,
  `exists_monotone_perms_on_orderInterval`, `ae_mem_interior_orderInterval`).
- Section 3 (`\label{Q_definition}`, `\label{M-4}`–`\label{M-6}`) and Section 4:
  interval differentiation identities for $Q$, $F$, $A$, $B$, $\mathcal{E}_1$, $\mathcal{E}_2$ and
  right-derivative Grönwall inequalities (`mul_secondDerivWithin_add_derivWithin_phaseConvDiam_eq`,
  `mul_derivWithin_add_accelConvDiam_eq`, `mul_derivWithin_add_freqConvDiam_eq`,
  `mul_secondDerivWithin_add_derivWithin_freqConvDiam_eq`, `mul_derivWithin_add_jerkConvDiam_eq`,
  `le_affine_exp_of_right_deriv_Ico`, `le_max_of_right_deriv_Ico`,
  `le_affine_exp_of_right_deriv_Ici`, `le_max_of_right_deriv_Ici`,
  `le_of_right_deriv_affine_after_time`, `le_mul_exp_of_right_deriv_neg_mul_Ici`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal Topology

namespace Papers.arxiv_2404_18488

/-! ### 1. Global existence, uniqueness, and real-analyticity of Kuramoto trajectories -/

section GlobalAnalyticFlow

variable {N : ℕ}

/-- Autonomous phase-space vector field `(θ, ω) ↦ (ω, kuramotoFreqRHS Ψ Ω m K α θ ω)` of the
inertial Kuramoto system with frustration on `(Fin N → ℝ) × (Fin N → ℝ)`. -/
noncomputable def kuramotoVectorField (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (z : (Fin N → ℝ) × (Fin N → ℝ)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (z.2, kuramotoFreqRHS Ψ Ω m K α z.1 z.2)

theorem kuramotoVectorField_def (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (z : (Fin N → ℝ) × (Fin N → ℝ)) :
    kuramotoVectorField Ψ Ω m K α z = (z.2, kuramotoFreqRHS Ψ Ω m K α z.1 z.2) := rfl

@[simp]
theorem kuramotoVectorField_fst (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (z : (Fin N → ℝ) × (Fin N → ℝ)) :
    (kuramotoVectorField Ψ Ω m K α z).1 = z.2 := rfl

@[simp]
theorem kuramotoVectorField_snd (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (z : (Fin N → ℝ) × (Fin N → ℝ)) :
    (kuramotoVectorField Ψ Ω m K α z).2 = kuramotoFreqRHS Ψ Ω m K α z.1 z.2 := rfl

/-- Explicit global Lipschitz constant for `kuramotoVectorField Ψ Ω m K α` in the $\ell^\infty$
product norm on `(Fin N → ℝ) × (Fin N → ℝ)`. -/
noncomputable def kuramotoLipschitzConst (Ψ : Matrix (Fin N) (Fin N) ℝ) (m K : ℝ) : ℝ≥0 :=
  ⟨1 + |m⁻¹| * (1 + |K / (N : ℝ)| * (2 * ∑ u : Fin N, ∑ j : Fin N, |Ψ u j|)),
    add_nonneg zero_le_one (mul_nonneg (abs_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg (abs_nonneg _)
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))))⟩

theorem kuramotoLipschitzConst_def (Ψ : Matrix (Fin N) (Fin N) ℝ) (m K : ℝ) :
    (kuramotoLipschitzConst Ψ m K : ℝ) =
      1 + |m⁻¹| * (1 + |K / (N : ℝ)| * (2 * ∑ u : Fin N, ∑ j : Fin N, |Ψ u j|)) := rfl

/-- `kuramotoLipschitzConst Ψ m K` is strictly positive. -/
theorem kuramotoLipschitzConst_pos (Ψ : Matrix (Fin N) (Fin N) ℝ) (m K : ℝ) :
    0 < (kuramotoLipschitzConst Ψ m K : ℝ) := by
  rw [kuramotoLipschitzConst_def]
  have hnn : 0 ≤ |m⁻¹| * (1 + |K / (N : ℝ)| * (2 * ∑ u : Fin N, ∑ j : Fin N, |Ψ u j|)) :=
    mul_nonneg (abs_nonneg _) (add_nonneg zero_le_one (mul_nonneg (abs_nonneg _)
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))))
  linarith

/-- The phase-space vector field `kuramotoVectorField Ψ Ω m K α` is globally Lipschitz with constant
`kuramotoLipschitzConst Ψ m K`. -/
theorem lipschitzWith_kuramotoVectorField (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) :
    LipschitzWith (kuramotoLipschitzConst Ψ m K) (kuramotoVectorField Ψ Ω m K α) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, kuramotoLipschitzConst_def]
  let S : ℝ := ∑ u : Fin N, ∑ j : Fin N, |Ψ u j|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C₂ : ℝ := |m⁻¹| * (1 + |K / (N : ℝ)| * (2 * S))
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hL_nn : 0 ≤ (1 + C₂) * ‖y - z‖ := mul_nonneg (by linarith) (norm_nonneg _)
  rw [Prod.norm_def, max_le_iff]
  refine ⟨(norm_snd_le (y - z)).trans (by nlinarith [norm_nonneg (y - z)]), ?_⟩
  refine (pi_norm_le_iff_of_nonneg hL_nn).mpr fun i ↦ ?_
  change |kuramotoFreqRHS Ψ Ω m K α y.1 y.2 i - kuramotoFreqRHS Ψ Ω m K α z.1 z.2 i| ≤ _
  rw [kuramotoFreqRHS_def, kuramotoFreqRHS_def, ← mul_sub, abs_mul]
  have hrow : ∑ j : Fin N, |Ψ i j| ≤ S :=
    Finset.single_le_sum (f := fun u : Fin N ↦ ∑ j : Fin N, |Ψ u j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hω : |y.2 i - z.2 i| ≤ ‖y - z‖ :=
    (norm_le_pi_norm (y.2 - z.2) i).trans (norm_snd_le (y - z))
  have hsin_sum : |∑ j : Fin N, (Ψ i j * Real.sin (y.1 j - y.1 i + α) -
        Ψ i j * Real.sin (z.1 j - z.1 i + α))| ≤ (2 * S) * ‖y - z‖ := by
    have hterm : ∀ j : Fin N,
        |Ψ i j * Real.sin (y.1 j - y.1 i + α) - Ψ i j * Real.sin (z.1 j - z.1 i + α)| ≤
          |Ψ i j| * (2 * ‖y - z‖) := fun j ↦ by
      rw [← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Real.abs_sin_sub_sin_le _ _).trans ?_) (abs_nonneg _)
      have h1 : |y.1 j - z.1 j| ≤ ‖y - z‖ :=
        (norm_le_pi_norm (y.1 - z.1) j).trans (norm_fst_le (y - z))
      have h2 : |y.1 i - z.1 i| ≤ ‖y - z‖ :=
        (norm_le_pi_norm (y.1 - z.1) i).trans (norm_fst_le (y - z))
      rw [show y.1 j - y.1 i + α - (z.1 j - z.1 i + α) =
        (y.1 j - z.1 j) - (y.1 i - z.1 i) by ring]
      exact (abs_sub _ _).trans (by linarith)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_)
    rw [← Finset.sum_mul]; nlinarith [norm_nonneg (y - z)]
  have hinner :
      |(-y.2 i + Ω i + (K / (N : ℝ)) * ∑ j : Fin N, Ψ i j * Real.sin (y.1 j - y.1 i + α)) -
        (-z.2 i + Ω i + (K / (N : ℝ)) * ∑ j : Fin N, Ψ i j * Real.sin (z.1 j - z.1 i + α))| ≤
      (1 + |K / (N : ℝ)| * (2 * S)) * ‖y - z‖ := by
    have hsum_sub : (∑ j : Fin N, Ψ i j * Real.sin (y.1 j - y.1 i + α)) -
        (∑ j : Fin N, Ψ i j * Real.sin (z.1 j - z.1 i + α)) =
        ∑ j : Fin N, (Ψ i j * Real.sin (y.1 j - y.1 i + α) -
          Ψ i j * Real.sin (z.1 j - z.1 i + α)) := (Finset.sum_sub_distrib _ _).symm
    have heq : (-y.2 i + Ω i +
          (K / (N : ℝ)) * ∑ j : Fin N, Ψ i j * Real.sin (y.1 j - y.1 i + α)) -
        (-z.2 i + Ω i + (K / (N : ℝ)) * ∑ j : Fin N, Ψ i j * Real.sin (z.1 j - z.1 i + α)) =
        -(y.2 i - z.2 i) + (K / (N : ℝ)) * ∑ j : Fin N,
          (Ψ i j * Real.sin (y.1 j - y.1 i + α) - Ψ i j * Real.sin (z.1 j - z.1 i + α)) := by
      rw [← hsum_sub]; ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul]
    have hmul := mul_le_mul_of_nonneg_left hsin_sum (abs_nonneg (K / (N : ℝ)))
    nlinarith
  have hprod := mul_le_mul_of_nonneg_left hinner (abs_nonneg m⁻¹)
  nlinarith [norm_nonneg (y - z)]

/-- Global Lipschitz bound `∃ L > 0, ∀ y z, ‖v y - v z‖ ≤ L * ‖y - z‖` for
`kuramotoVectorField Ψ Ω m K α`. -/
theorem exists_lipschitz_kuramotoVectorField (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) :
    ∃ L > 0, ∀ y z : (Fin N → ℝ) × (Fin N → ℝ),
      ‖kuramotoVectorField Ψ Ω m K α y - kuramotoVectorField Ψ Ω m K α z‖ ≤ L * ‖y - z‖ :=
  ⟨kuramotoLipschitzConst Ψ m K, kuramotoLipschitzConst_pos Ψ m K, fun y z ↦ by
    simpa [dist_eq_norm] using (lipschitzWith_kuramotoVectorField Ψ Ω m K α).dist_le_mul y z⟩

private lemma analyticAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ j ∈ s, AnalyticAt ℝ (f j) x) :
    AnalyticAt ℝ (fun y ↦ ∑ j ∈ s, f j y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticAt_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert ha] using h1.fun_add h2

/-- The phase-space vector field `kuramotoVectorField Ψ Ω m K α` is real-analytic on all of
`(Fin N → ℝ) × (Fin N → ℝ)`. -/
theorem analyticOnNhd_kuramotoVectorField (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) :
    AnalyticOnNhd ℝ (kuramotoVectorField Ψ Ω m K α) Set.univ := by
  intro z₀ _
  have hfst : ∀ j : Fin N, AnalyticAt ℝ (fun z : (Fin N → ℝ) × (Fin N → ℝ) ↦ z.1 j) z₀ :=
    fun j ↦ ((ContinuousLinearMap.proj (R := ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))).analyticAt z₀
  have hsnd : ∀ i : Fin N, AnalyticAt ℝ (fun z : (Fin N → ℝ) × (Fin N → ℝ) ↦ z.2 i) z₀ :=
    fun i ↦ ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))).analyticAt z₀
  have hcoord : ∀ i : Fin N, AnalyticAt ℝ
      (fun z : (Fin N → ℝ) × (Fin N → ℝ) ↦ kuramotoFreqRHS Ψ Ω m K α z.1 z.2 i) z₀ := fun i ↦ by
    have hsum : AnalyticAt ℝ (fun z : (Fin N → ℝ) × (Fin N → ℝ) ↦
        ∑ j : Fin N, Ψ i j * Real.sin (z.1 j - z.1 i + α)) z₀ :=
      analyticAt_finset_sum Finset.univ fun j _ ↦
        analyticAt_const.fun_mul
          (Real.analyticAt_sin.comp (((hfst j).fun_sub (hfst i)).fun_add analyticAt_const))
    have hrhs : AnalyticAt ℝ (fun z : (Fin N → ℝ) × (Fin N → ℝ) ↦
        m⁻¹ * (-z.2 i + Ω i + (K / (N : ℝ)) *
          ∑ j : Fin N, Ψ i j * Real.sin (z.1 j - z.1 i + α))) z₀ :=
      analyticAt_const.fun_mul
        (((hsnd i).fun_neg.fun_add analyticAt_const).fun_add (analyticAt_const.fun_mul hsum))
    exact hrhs.congr (Filter.Eventually.of_forall fun z ↦
      (kuramotoFreqRHS_def Ψ Ω m K α z.1 z.2 i).symm)
  exact ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).analyticAt z₀).prod
    (AnalyticAt.pi hcoord)

/-- Canonical global trajectory `ℝ → (Fin N → ℝ) × (Fin N → ℝ)` of `kuramotoVectorField Ψ Ω m K α`
starting from `z₀` at `t = 0`. -/
noncomputable def kuramotoGlobalOrbit (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (z₀ : (Fin N → ℝ) × (Fin N → ℝ)) : ℝ → (Fin N → ℝ) × (Fin N → ℝ) :=
  ODE.globalSolution (kuramotoVectorField Ψ Ω m K α)
    (lipschitzWith_kuramotoVectorField Ψ Ω m K α) z₀

theorem kuramotoGlobalOrbit_def (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (z₀ : (Fin N → ℝ) × (Fin N → ℝ)) :
    kuramotoGlobalOrbit Ψ Ω m K α z₀ = ODE.globalSolution (kuramotoVectorField Ψ Ω m K α)
      (lipschitzWith_kuramotoVectorField Ψ Ω m K α) z₀ := rfl

@[simp]
theorem kuramotoGlobalOrbit_zero (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (z₀ : (Fin N → ℝ) × (Fin N → ℝ)) :
    kuramotoGlobalOrbit Ψ Ω m K α z₀ 0 = z₀ :=
  ODE.globalSolution_zero _ _ z₀

/-- The canonical global trajectory `kuramotoGlobalOrbit` solves `γ' = kuramotoVectorField ∘ γ`
everywhere on `ℝ`. -/
theorem hasDerivAt_kuramotoGlobalOrbit (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (z₀ : (Fin N → ℝ) × (Fin N → ℝ)) (t : ℝ) :
    HasDerivAt (kuramotoGlobalOrbit Ψ Ω m K α z₀)
      (kuramotoVectorField Ψ Ω m K α (kuramotoGlobalOrbit Ψ Ω m K α z₀ t)) t :=
  ODE.hasDerivAt_globalSolution _ _ z₀ t

private lemma isInertialKuramotoSol_of_hasDerivAt_vectorField
    {Ψ : Matrix (Fin N) (Fin N) ℝ} {Ω : Fin N → ℝ} {m K α : ℝ} {Θ W : ℝ → Fin N → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ (Θ s, W s))
      (kuramotoVectorField Ψ Ω m K α (Θ t, W t)) t) :
    IsInertialKuramotoSol Ψ Ω m K α Θ W := by
  rw [isInertialKuramotoSol_iff]
  refine ⟨fun t _ i ↦ ?_, fun t _ i ↦ ?_⟩
  · have hfst : HasDerivAt Θ (W t) t :=
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).hasFDerivAt.comp_hasDerivAt t (hderiv t)
    exact (hasDerivAt_pi.mp hfst i).hasDerivWithinAt
  · have hsnd : HasDerivAt W (kuramotoFreqRHS Ψ Ω m K α (Θ t) (W t)) t :=
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).hasFDerivAt.comp_hasDerivAt t (hderiv t)
    exact (hasDerivAt_pi.mp hsnd i).hasDerivWithinAt

/-- Global Cauchy existence for the frustrated inertial Kuramoto system: for any initial state
`(θ₀, ω₀)`, there exist global trajectories `Θ, W : ℝ → Fin N → ℝ` starting at `(θ₀, ω₀)` that solve
the phase-space ODE everywhere on `ℝ` and satisfy `IsInertialKuramotoSol` on `[0, ∞)`. -/
theorem exists_global_inertialKuramotoSol (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (θ₀ ω₀ : Fin N → ℝ) :
    ∃ Θ W : ℝ → Fin N → ℝ, (Θ 0, W 0) = (θ₀, ω₀) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ (Θ s, W s))
        (kuramotoVectorField Ψ Ω m K α (Θ t, W t)) t) ∧
      IsInertialKuramotoSol Ψ Ω m K α Θ W := by
  let γ := kuramotoGlobalOrbit Ψ Ω m K α (θ₀, ω₀)
  have h0 : ((fun t ↦ (γ t).1) 0, (fun t ↦ (γ t).2) 0) = (θ₀, ω₀) :=
    kuramotoGlobalOrbit_zero Ψ Ω m K α (θ₀, ω₀)
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ ((γ s).1, (γ s).2))
      (kuramotoVectorField Ψ Ω m K α ((γ t).1, (γ t).2)) t :=
    hasDerivAt_kuramotoGlobalOrbit Ψ Ω m K α (θ₀, ω₀)
  exact ⟨fun t ↦ (γ t).1, fun t ↦ (γ t).2, h0, hd,
    isInertialKuramotoSol_of_hasDerivAt_vectorField hd⟩

/-- Forward uniqueness on `[0, ∞)` for solutions of the frustrated inertial Kuramoto system sharing
the same initial configuration at `t = 0`. -/
theorem eq_on_Ici_of_isInertialKuramotoSol {Ψ : Matrix (Fin N) (Fin N) ℝ} {Ω : Fin N → ℝ}
    {m K α : ℝ} {θ₁ ω₁ θ₂ ω₂ : ℝ → Fin N → ℝ}
    (hsol₁ : IsInertialKuramotoSol Ψ Ω m K α θ₁ ω₁)
    (hsol₂ : IsInertialKuramotoSol Ψ Ω m K α θ₂ ω₂)
    (hθ₀ : θ₁ 0 = θ₂ 0) (hω₀ : ω₁ 0 = ω₂ 0) :
    ∀ t ∈ Set.Ici (0 : ℝ), θ₁ t = θ₂ t ∧ ω₁ t = ω₂ t := by
  intro t ht
  have hsub : Set.Icc 0 t ⊆ Set.Ici (0 : ℝ) := fun s hs ↦ hs.1
  have hcont₁ : ContinuousOn (fun s ↦ (θ₁ s, ω₁ s)) (Set.Icc 0 t) :=
    ((continuousOn_theta hsol₁).prodMk (continuousOn_omega hsol₁)).mono hsub
  have hcont₂ : ContinuousOn (fun s ↦ (θ₂ s, ω₂ s)) (Set.Icc 0 t) :=
    ((continuousOn_theta hsol₂).prodMk (continuousOn_omega hsol₂)).mono hsub
  have hd₁ : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt (fun u ↦ (θ₁ u, ω₁ u))
      (kuramotoVectorField Ψ Ω m K α (θ₁ s, ω₁ s)) (Set.Ici s) s := fun s hs ↦ by
    have hθ := hasDerivWithinAt_pi.mpr fun i ↦ (isInertialKuramotoSol_iff.mp hsol₁).1 s hs.1 i
    have hω := hasDerivWithinAt_pi.mpr fun i ↦ (isInertialKuramotoSol_iff.mp hsol₁).2 s hs.1 i
    exact (hθ.prodMk hω).mono (Set.Ici_subset_Ici.mpr hs.1)
  have hd₂ : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt (fun u ↦ (θ₂ u, ω₂ u))
      (kuramotoVectorField Ψ Ω m K α (θ₂ s, ω₂ s)) (Set.Ici s) s := fun s hs ↦ by
    have hθ := hasDerivWithinAt_pi.mpr fun i ↦ (isInertialKuramotoSol_iff.mp hsol₂).1 s hs.1 i
    have hω := hasDerivWithinAt_pi.mpr fun i ↦ (isInertialKuramotoSol_iff.mp hsol₂).2 s hs.1 i
    exact (hθ.prodMk hω).mono (Set.Ici_subset_Ici.mpr hs.1)
  exact Prod.mk.inj <| ODE_solution_unique (v := fun _ ↦ kuramotoVectorField Ψ Ω m K α)
    (fun _ ↦ lipschitzWith_kuramotoVectorField Ψ Ω m K α)
    hcont₁ hd₁ hcont₂ hd₂ (Prod.ext hθ₀ hω₀) ⟨ht, le_rfl⟩

/-- The canonical global trajectory `kuramotoGlobalOrbit` is real-analytic everywhere on `ℝ`. -/
theorem analyticOnNhd_kuramotoGlobalOrbit (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (z₀ : (Fin N → ℝ) × (Fin N → ℝ)) :
    AnalyticOnNhd ℝ (kuramotoGlobalOrbit Ψ Ω m K α z₀) Set.univ := fun t _ ↦
  ODE.analyticOnNhd_Ioo_of_hasDerivWithinAt_Icc (a := t - 1) (b := t + 1)
    (fun s _ ↦ (hasDerivAt_kuramotoGlobalOrbit Ψ Ω m K α z₀ s).hasDerivWithinAt)
    (fun _ _ ↦ analyticOnNhd_kuramotoVectorField Ψ Ω m K α _ trivial)
    t ⟨by linarith, by linarith⟩

private lemma analyticOnNhd_orbit_components (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (z₀ : (Fin N → ℝ) × (Fin N → ℝ)) :
    let γ := kuramotoGlobalOrbit Ψ Ω m K α z₀
    let Θ : ℝ → Fin N → ℝ := fun t ↦ (γ t).1
    let W : ℝ → Fin N → ℝ := fun t ↦ (γ t).2
    (∀ i : Fin N, AnalyticOnNhd ℝ (fun t ↦ Θ t i) Set.univ) ∧
      (∀ i : Fin N, AnalyticOnNhd ℝ (fun t ↦ W t i) Set.univ) ∧
      (∀ i : Fin N, AnalyticOnNhd ℝ (fun t ↦ kuramotoAccel Ψ Ω m K α Θ W t i) Set.univ) ∧
      (∀ i : Fin N, AnalyticOnNhd ℝ (fun t ↦ kuramotoJerk Ψ Ω m K α Θ W t i) Set.univ) := by
  intro γ Θ W
  have hγ := analyticOnNhd_kuramotoGlobalOrbit Ψ Ω m K α z₀
  have hΘ : ∀ i : Fin N, AnalyticOnNhd ℝ (fun t ↦ Θ t i) Set.univ := fun i t ht ↦
    (((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))).analyticAt (γ t)).comp (hγ t ht)
  have hW : ∀ i : Fin N, AnalyticOnNhd ℝ (fun t ↦ W t i) Set.univ := fun i t ht ↦
    (((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))).analyticAt (γ t)).comp (hγ t ht)
  have hA : ∀ i : Fin N, AnalyticOnNhd ℝ (fun t ↦ kuramotoAccel Ψ Ω m K α Θ W t i) Set.univ :=
    fun i t ht ↦ by
      have hv := (analyticOnNhd_kuramotoVectorField Ψ Ω m K α (γ t) trivial).comp (hγ t ht)
      have hsnd := (((ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))).analyticAt _).comp hv
      exact hsnd.congr (Filter.Eventually.of_forall fun s ↦ by simp [kuramotoAccel_def, Θ, W])
  have hB : ∀ i : Fin N, AnalyticOnNhd ℝ (fun t ↦ kuramotoJerk Ψ Ω m K α Θ W t i) Set.univ :=
    fun i t ht ↦ by
      have hsum : AnalyticAt ℝ (fun s ↦ ∑ j : Fin N,
          Ψ i j * Real.cos (Θ s j - Θ s i + α) * (W s j - W s i)) t :=
        analyticAt_finset_sum Finset.univ fun j _ ↦ by
          have harg : AnalyticAt ℝ (fun s ↦ Θ s j - Θ s i + α) t :=
            ((hΘ j t ht).fun_sub (hΘ i t ht)).fun_add analyticAt_const
          exact (analyticAt_const.fun_mul (Real.analyticAt_cos.comp harg)).fun_mul
            ((hW j t ht).fun_sub (hW i t ht))
      have hrhs : AnalyticAt ℝ (fun s ↦ m⁻¹ * (-kuramotoAccel Ψ Ω m K α Θ W s i +
          (K / (N : ℝ)) * ∑ j : Fin N, Ψ i j * Real.cos (Θ s j - Θ s i + α) *
            (W s j - W s i))) t :=
        analyticAt_const.fun_mul ((hA i t ht).fun_neg.fun_add (analyticAt_const.fun_mul hsum))
      exact hrhs.congr (Filter.Eventually.of_forall fun s ↦
        (kuramotoJerk_def Ψ Ω m K α Θ W s i).symm)
  exact ⟨hΘ, hW, hA, hB⟩

/-- Every solution `(θ, ω)` of `IsInertialKuramotoSol` on `[0, ∞)` admits global real-analytic
extensions `Θ, W, A_ext, B_ext : ℝ → Fin N → ℝ` on `ℝ` agreeing with `θ`, `ω`, `kuramotoAccel`,
and `kuramotoJerk` at all times `t ≥ 0`. -/
theorem exists_analyticOnNhd_extensions_of_isInertialKuramotoSol
    {Ψ : Matrix (Fin N) (Fin N) ℝ} {Ω : Fin N → ℝ} {m K α : ℝ} {θ ω : ℝ → Fin N → ℝ}
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) :
    ∃ Θ W A_ext B_ext : ℝ → Fin N → ℝ,
      (∀ i : Fin N, AnalyticOnNhd ℝ (fun t ↦ Θ t i) Set.univ) ∧
      (∀ i : Fin N, AnalyticOnNhd ℝ (fun t ↦ W t i) Set.univ) ∧
      (∀ i : Fin N, AnalyticOnNhd ℝ (fun t ↦ A_ext t i) Set.univ) ∧
      (∀ i : Fin N, AnalyticOnNhd ℝ (fun t ↦ B_ext t i) Set.univ) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), Θ t = θ t ∧ W t = ω t ∧
        A_ext t = kuramotoAccel Ψ Ω m K α θ ω t ∧
        B_ext t = kuramotoJerk Ψ Ω m K α θ ω t := by
  let γ := kuramotoGlobalOrbit Ψ Ω m K α (θ 0, ω 0)
  let Θ : ℝ → Fin N → ℝ := fun t ↦ (γ t).1
  let W : ℝ → Fin N → ℝ := fun t ↦ (γ t).2
  have han := analyticOnNhd_orbit_components Ψ Ω m K α (θ 0, ω 0)
  have hsol_ext : IsInertialKuramotoSol Ψ Ω m K α Θ W :=
    isInertialKuramotoSol_of_hasDerivAt_vectorField
      (hasDerivAt_kuramotoGlobalOrbit Ψ Ω m K α (θ 0, ω 0))
  have h0 : γ 0 = (θ 0, ω 0) := kuramotoGlobalOrbit_zero Ψ Ω m K α (θ 0, ω 0)
  have heq := eq_on_Ici_of_isInertialKuramotoSol hsol_ext hsol
    (congrArg Prod.fst h0) (congrArg Prod.snd h0)
  refine ⟨Θ, W, kuramotoAccel Ψ Ω m K α Θ W, kuramotoJerk Ψ Ω m K α Θ W,
    han.1, han.2.1, han.2.2.1, han.2.2.2, fun t ht ↦ ?_⟩
  obtain ⟨hΘt, hWt⟩ := heq t ht
  have hAt : kuramotoAccel Ψ Ω m K α Θ W t = kuramotoAccel Ψ Ω m K α θ ω t :=
    funext fun i ↦ by simp only [kuramotoAccel_def, hΘt, hWt]
  have hBt : kuramotoJerk Ψ Ω m K α Θ W t = kuramotoJerk Ψ Ω m K α θ ω t :=
    funext fun i ↦ by simp only [kuramotoJerk_def, hAt, hΘt, hWt]
  exact ⟨hΘt, hWt, hAt, hBt⟩

end GlobalAnalyticFlow

/-! ### 2. Countable piecewise-monotone time partition -/

section OrderPartition

private lemma finite_eq_Icc_of_analyticOnNhd {f₁ f₂ : ℝ → ℝ}
    (hf₁ : AnalyticOnNhd ℝ f₁ Set.univ) (hf₂ : AnalyticOnNhd ℝ f₂ Set.univ)
    (hne : ¬ ∀ s : ℝ, f₁ s = f₂ s) (a b : ℝ) :
    {t ∈ Set.Icc a b | f₁ t = f₂ t}.Finite := by
  let V : ℝ → Set ℝ := fun x ↦ {z : ℝ | z ≠ x → f₁ z ≠ f₂ z}
  have hnhds : ∀ x ∈ Set.Icc a b, V x ∈ 𝓝 x := fun x _ ↦ by
    have hnot_freq : ¬ (∃ᶠ z in 𝓝[≠] x, f₁ z = f₂ z) := fun hfreq ↦
      hne (congrFun (hf₁.eq_of_frequently_eq hf₂ hfreq))
    rw [Filter.not_frequently] at hnot_freq
    rwa [eventually_nhdsWithin_iff] at hnot_freq
  obtain ⟨F, _, hcov⟩ := isCompact_Icc.elim_nhds_subcover V hnhds
  refine F.finite_toSet.subset fun t ⟨ht_Icc, hteq⟩ ↦ ?_
  obtain ⟨x, hxF, htx⟩ := Set.mem_iUnion₂.mp (hcov ht_Icc)
  exact if hne_tx : t = x then hne_tx ▸ hxF else (htx hne_tx hteq).elim

/-- Any finite family of globally real-analytic scalar functions on `ℝ` has only finitely many
non-identical pairwise crossings inside any compact interval `[a, b]`. -/
theorem finite_crossings_Icc {ι : Type*} [Finite ι] (g : ι → ℝ → ℝ)
    (hg : ∀ k : ι, AnalyticOnNhd ℝ (g k) Set.univ) (a b : ℝ) :
    {t ∈ Set.Icc a b | ∃ k₁ k₂ : ι, (¬ ∀ s, g k₁ s = g k₂ s) ∧ g k₁ t = g k₂ t}.Finite := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let P : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ ¬ ∀ s, g p.1 s = g p.2 s
  have hsub : {t ∈ Set.Icc a b | ∃ k₁ k₂ : ι, (¬ ∀ s, g k₁ s = g k₂ s) ∧ g k₁ t = g k₂ t} ⊆
      ⋃ p ∈ P, {t ∈ Set.Icc a b | g p.1 t = g p.2 t} := by
    rintro t ⟨ht, k₁, k₂, hne, heq⟩
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (k₁, k₂), hne⟩) ⟨ht, heq⟩
  exact (P.finite_toSet.biUnion fun p hp ↦
    finite_eq_Icc_of_analyticOnNhd (hg p.1) (hg p.2) (Finset.mem_filter.mp hp).2 a b).subset hsub

variable {N : ℕ}

/-- Set of non-identical pairwise crossing times across the global analytic phase, frequency,
acceleration, and jerk coordinates associated with `(θ 0, ω 0)`. -/
noncomputable def orderCrossingSet (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (θ ω : ℝ → Fin N → ℝ) : Set ℝ :=
  let γ := kuramotoGlobalOrbit Ψ Ω m K α (θ 0, ω 0)
  let Θ : ℝ → Fin N → ℝ := fun s ↦ (γ s).1
  let W : ℝ → Fin N → ℝ := fun s ↦ (γ s).2
  let A_ext := kuramotoAccel Ψ Ω m K α Θ W
  let B_ext := kuramotoJerk Ψ Ω m K α Θ W
  {t : ℝ | (∃ i j : Fin N, (¬ ∀ s, Θ s i = Θ s j) ∧ Θ t i = Θ t j) ∨
    (∃ i j : Fin N, (¬ ∀ s, W s i = W s j) ∧ W t i = W t j) ∨
    (∃ i j : Fin N, (¬ ∀ s, A_ext s i = A_ext s j) ∧ A_ext t i = A_ext t j) ∨
    (∃ i j : Fin N, (¬ ∀ s, B_ext s i = B_ext s j) ∧ B_ext t i = B_ext t j)}

theorem orderCrossingSet_def (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (θ ω : ℝ → Fin N → ℝ) :
    orderCrossingSet Ψ Ω m K α θ ω =
      let γ := kuramotoGlobalOrbit Ψ Ω m K α (θ 0, ω 0)
      let Θ : ℝ → Fin N → ℝ := fun s ↦ (γ s).1
      let W : ℝ → Fin N → ℝ := fun s ↦ (γ s).2
      let A_ext := kuramotoAccel Ψ Ω m K α Θ W
      let B_ext := kuramotoJerk Ψ Ω m K α Θ W
      {t : ℝ | (∃ i j : Fin N, (¬ ∀ s, Θ s i = Θ s j) ∧ Θ t i = Θ t j) ∨
        (∃ i j : Fin N, (¬ ∀ s, W s i = W s j) ∧ W t i = W t j) ∨
        (∃ i j : Fin N, (¬ ∀ s, A_ext s i = A_ext s j) ∧ A_ext t i = A_ext t j) ∨
        (∃ i j : Fin N, (¬ ∀ s, B_ext s i = B_ext s j) ∧ B_ext t i = B_ext t j)} := rfl

private lemma finite_orderCrossingSet_inter_Icc (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (θ ω : ℝ → Fin N → ℝ) (a b : ℝ) :
    (orderCrossingSet Ψ Ω m K α θ ω ∩ Set.Icc a b).Finite := by
  obtain ⟨hΘ, hW, hA, hB⟩ := analyticOnNhd_orbit_components Ψ Ω m K α (θ 0, ω 0)
  have h1 := finite_crossings_Icc
    (fun i s ↦ (kuramotoGlobalOrbit Ψ Ω m K α (θ 0, ω 0) s).1 i) hΘ a b
  have h2 := finite_crossings_Icc
    (fun i s ↦ (kuramotoGlobalOrbit Ψ Ω m K α (θ 0, ω 0) s).2 i) hW a b
  have h3 := finite_crossings_Icc (fun i s ↦ kuramotoAccel Ψ Ω m K α
    (fun u ↦ (kuramotoGlobalOrbit Ψ Ω m K α (θ 0, ω 0) u).1)
    (fun u ↦ (kuramotoGlobalOrbit Ψ Ω m K α (θ 0, ω 0) u).2) s i) hA a b
  have h4 := finite_crossings_Icc (fun i s ↦ kuramotoJerk Ψ Ω m K α
    (fun u ↦ (kuramotoGlobalOrbit Ψ Ω m K α (θ 0, ω 0) u).1)
    (fun u ↦ (kuramotoGlobalOrbit Ψ Ω m K α (θ 0, ω 0) u).2) s i) hB a b
  refine ((h1.union h2).union (h3.union h4)).subset ?_
  rintro t ⟨htC, htI⟩
  rcases htC with h | h | h | h
  · exact Or.inl (Or.inl ⟨htI, h⟩)
  · exact Or.inl (Or.inr ⟨htI, h⟩)
  · exact Or.inr (Or.inl ⟨htI, h⟩)
  · exact Or.inr (Or.inr ⟨htI, h⟩)

/-- Increasing sequence of partition times starting at `t₀` between successive crossings of the
analytic phase, frequency, acceleration, and jerk trajectories (capped at unit step length). -/
noncomputable def orderSplitSeq (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (θ ω : ℝ → Fin N → ℝ) (t₀ : ℝ) : ℕ → ℝ
  | 0 => t₀
  | l + 1 =>
    let x := orderSplitSeq Ψ Ω m K α θ ω t₀ l
    sInf ((orderCrossingSet Ψ Ω m K α θ ω ∩ Set.Ioc x (x + 1)) ∪ {x + 1})

theorem orderSplitSeq_def (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (θ ω : ℝ → Fin N → ℝ) (t₀ : ℝ) (l : ℕ) :
    orderSplitSeq Ψ Ω m K α θ ω t₀ l =
      Nat.rec t₀ (fun _ x ↦ sInf ((orderCrossingSet Ψ Ω m K α θ ω ∩ Set.Ioc x (x + 1)) ∪ {x + 1}))
        l := by
  induction l with
  | zero => rfl
  | succ l ih => simp [orderSplitSeq, ih]

/-- The initial partition point `orderSplitSeq ... t₀ 0` equals `t₀`. -/
@[simp]
theorem orderSplitSeq_zero (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (θ ω : ℝ → Fin N → ℝ) (t₀ : ℝ) :
    orderSplitSeq Ψ Ω m K α θ ω t₀ 0 = t₀ := rfl

/-- Half-open partition interval `[t_l, t_{l+1})` on which oscillator phase, frequency,
acceleration, and jerk orderings remain invariant. -/
noncomputable def orderInterval (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (θ ω : ℝ → Fin N → ℝ) (t₀ : ℝ) (l : ℕ) : Set ℝ :=
  Set.Ico (orderSplitSeq Ψ Ω m K α θ ω t₀ l) (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1))

theorem orderInterval_def (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (θ ω : ℝ → Fin N → ℝ) (t₀ : ℝ) (l : ℕ) :
    orderInterval Ψ Ω m K α θ ω t₀ l =
      Set.Ico (orderSplitSeq Ψ Ω m K α θ ω t₀ l) (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1)) := rfl

private lemma orderSplitSeq_succ_props (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (θ ω : ℝ → Fin N → ℝ) (t₀ : ℝ) (l : ℕ) :
    let s := orderSplitSeq Ψ Ω m K α θ ω t₀
    s l < s (l + 1) ∧ s (l + 1) ≤ s l + 1 ∧
      (s (l + 1) < s l + 1 → s (l + 1) ∈ orderCrossingSet Ψ Ω m K α θ ω) ∧
      (∀ t ∈ Set.Ioo (s l) (s (l + 1)), t ∉ orderCrossingSet Ψ Ω m K α θ ω) := by
  intro s
  let x := s l
  let S : Set ℝ := (orderCrossingSet Ψ Ω m K α θ ω ∩ Set.Ioc x (x + 1)) ∪ {x + 1}
  have hsub : orderCrossingSet Ψ Ω m K α θ ω ∩ Set.Ioc x (x + 1) ⊆
      orderCrossingSet Ψ Ω m K α θ ω ∩ Set.Icc x (x + 1) :=
    fun _ ht ↦ ⟨ht.1, Set.Ioc_subset_Icc_self ht.2⟩
  have hfin : S.Finite :=
    ((finite_orderCrossingSet_inter_Icc Ψ Ω m K α θ ω x (x + 1)).subset hsub).union
      (Set.finite_singleton _)
  have hmem : sInf S ∈ S := hfin.isCompact.sInf_mem ⟨x + 1, Or.inr rfl⟩
  have hs_eq : s (l + 1) = sInf S := rfl
  rw [hs_eq]
  refine ⟨?_, csInf_le hfin.bddBelow (Or.inr rfl), ?_, ?_⟩
  · rcases hmem with ⟨_, ht⟩ | heq
    · exact ht.1
    · linarith [Set.mem_singleton_iff.mp heq]
  · intro hlt
    rcases hmem with ⟨htC, _⟩ | heq
    · exact htC
    · exact absurd (Set.mem_singleton_iff.mp heq) hlt.ne
  · intro t ht htC
    have hle : sInf S ≤ x + 1 := csInf_le hfin.bddBelow (Or.inr rfl)
    exact not_le_of_gt ht.2 (csInf_le hfin.bddBelow (Or.inl ⟨htC, ⟨ht.1, ht.2.le.trans hle⟩⟩))

/-- The partition sequence `orderSplitSeq Ψ Ω m K α θ ω t₀` is strictly increasing. -/
theorem strictMono_orderSplitSeq (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (θ ω : ℝ → Fin N → ℝ) (t₀ : ℝ) :
    StrictMono (orderSplitSeq Ψ Ω m K α θ ω t₀) :=
  strictMono_nat_of_lt_succ fun l ↦ (orderSplitSeq_succ_props Ψ Ω m K α θ ω t₀ l).1

/-- The partition sequence `orderSplitSeq Ψ Ω m K α θ ω t₀` diverges to `+∞`. -/
theorem tendsto_orderSplitSeq_atTop (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (θ ω : ℝ → Fin N → ℝ) (t₀ : ℝ) :
    Filter.Tendsto (orderSplitSeq Ψ Ω m K α θ ω t₀) Filter.atTop Filter.atTop := by
  classical
  let s := orderSplitSeq Ψ Ω m K α θ ω t₀
  have hmono : StrictMono s := strictMono_orderSplitSeq Ψ Ω m K α θ ω t₀
  have hex : ∀ M : ℝ, ∃ n : ℕ, M ≤ s n := fun M ↦ by
    by_contra! hlt
    have ht₀_le : ∀ l, t₀ ≤ s l := fun l ↦ by simpa [s] using hmono.monotone (Nat.zero_le l)
    have hfin := finite_orderCrossingSet_inter_Icc Ψ Ω m K α θ ω t₀ M
    let F := hfin.toFinset
    let k : ℕ := Nat.ceil (M - t₀) + 1
    let n : ℕ := F.card + k
    let A := (Finset.range n).filter fun l ↦ s (l + 1) < s l + 1
    let B := (Finset.range n).filter fun l ↦ ¬ (s (l + 1) < s l + 1)
    have hcard_sum : A.card + B.card = n := by
      have h1 := Finset.sum_filter_add_sum_filter_not (Finset.range n)
        (fun l ↦ s (l + 1) < s l + 1) (fun _ ↦ (1 : ℕ))
      simpa [A, B] using h1
    have hA_le : A.card ≤ F.card := by
      refine Finset.card_le_card_of_injOn (fun l ↦ s (l + 1)) (fun l hl ↦ ?_)
        (fun _ _ _ _ heq ↦ Nat.succ.inj (hmono.injective heq))
      have hp := orderSplitSeq_succ_props Ψ Ω m K α θ ω t₀ l
      have hlt_step : s (l + 1) < s l + 1 := (Finset.mem_filter.mp hl).2
      exact hfin.mem_toFinset.mpr ⟨hp.2.2.1 hlt_step, ht₀_le (l + 1), (hlt (l + 1)).le⟩
    have hk_le_B : k ≤ B.card := by omega
    have htel : s n - t₀ = ∑ l ∈ Finset.range n, (s (l + 1) - s l) := by
      simpa [s] using (Finset.sum_range_sub s n).symm
    have hsplit : ∑ l ∈ Finset.range n, (s (l + 1) - s l) =
        (∑ l ∈ A, (s (l + 1) - s l)) + ∑ l ∈ B, (s (l + 1) - s l) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun l ↦ s (l + 1) < s l + 1) _).symm
    have hA_nn : 0 ≤ ∑ l ∈ A, (s (l + 1) - s l) :=
      Finset.sum_nonneg fun l _ ↦ sub_nonneg.mpr (hmono (Nat.lt_succ_self l)).le
    have hB_eq : ∑ l ∈ B, (s (l + 1) - s l) = (B.card : ℝ) := by
      have h1 : ∀ l ∈ B, s (l + 1) - s l = 1 := fun l hl ↦ by
        have hle := (orderSplitSeq_succ_props Ψ Ω m K α θ ω t₀ l).2.1
        have hge : s l + 1 ≤ s (l + 1) := not_lt.mp (Finset.mem_filter.mp hl).2
        linarith
      rw [Finset.sum_congr rfl h1]; simp
    have hceil : M - t₀ ≤ (Nat.ceil (M - t₀) : ℝ) := Nat.le_ceil (M - t₀)
    have hk_cast : (k : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hk_le_B
    have hk_val : (k : ℝ) = (Nat.ceil (M - t₀) : ℝ) + 1 := by simp [k]
    linarith [hlt n]
  exact Filter.tendsto_atTop_atTop.mpr fun M ↦
    let ⟨n, hn⟩ := hex M
    ⟨n, fun m hm ↦ hn.trans (hmono.monotone hm)⟩

/-- Every partition interval `orderInterval Ψ Ω m K α θ ω t₀ l` is contained in `[t₀, ∞)`. -/
theorem orderInterval_subset_Ici (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (θ ω : ℝ → Fin N → ℝ) (t₀ : ℝ) (l : ℕ) :
    orderInterval Ψ Ω m K α θ ω t₀ l ⊆ Set.Ici t₀ := fun t ht ↦ by
  have h0 : t₀ ≤ orderSplitSeq Ψ Ω m K α θ ω t₀ l := by
    simpa using (strictMono_orderSplitSeq Ψ Ω m K α θ ω t₀).monotone (Nat.zero_le l)
  exact h0.trans ht.1

/-- Every partition interval `orderInterval Ψ Ω m K α θ ω t₀ l` is contained in `[t_l, t_{l+1}]`. -/
theorem orderInterval_subset_Icc (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (θ ω : ℝ → Fin N → ℝ) (t₀ : ℝ) (l : ℕ) :
    orderInterval Ψ Ω m K α θ ω t₀ l ⊆
      Set.Icc (orderSplitSeq Ψ Ω m K α θ ω t₀ l) (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1)) :=
  Set.Ico_subset_Icc_self

/-- The countable union of the half-open intervals `orderInterval Ψ Ω m K α θ ω t₀ l` equals the
ray `[t₀, ∞)`. -/
theorem iUnion_orderInterval (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (θ ω : ℝ → Fin N → ℝ) (t₀ : ℝ) :
    (⋃ l : ℕ, orderInterval Ψ Ω m K α θ ω t₀ l) = Set.Ici t₀ := by
  classical
  refine Set.Subset.antisymm (Set.iUnion_subset (orderInterval_subset_Ici Ψ Ω m K α θ ω t₀)) ?_
  intro t ht
  let s := orderSplitSeq Ψ Ω m K α θ ω t₀
  obtain ⟨K_idx, hK⟩ := Filter.tendsto_atTop_atTop.mp
    (tendsto_orderSplitSeq_atTop Ψ Ω m K α θ ω t₀) (t + 1)
  have hex : ∃ k : ℕ, t < s k := ⟨K_idx, by linarith [hK K_idx le_rfl]⟩
  let m_idx := Nat.find hex
  have hm_gt : t < s m_idx := Nat.find_spec hex
  have hm_ne : m_idx ≠ 0 := fun h0 ↦ by
    rw [h0] at hm_gt; change t < t₀ at hm_gt; linarith [Set.mem_Ici.mp ht]
  let l := m_idx - 1
  have hl_succ : l + 1 = m_idx := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne)
  exact Set.mem_iUnion.mpr ⟨l, not_lt.mp (Nat.find_min hex (by omega)), hl_succ ▸ hm_gt⟩

private lemma exists_perm_monotone_Icc_of_no_crossings {F : ℝ → Fin N → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ∀ i : Fin N, Continuous (fun s ↦ F s i))
    (hno_cross : ∀ t ∈ Set.Ioo a b,
      ¬ ∃ i j : Fin N, (¬ ∀ s, F s i = F s j) ∧ F t i = F t j) :
    ∃ σ : Equiv.Perm (Fin N), ∀ t ∈ Set.Icc a b, Monotone (F t ∘ σ) := by
  let t_mid : ℝ := (a + b) / 2
  have hmid : t_mid ∈ Set.Ioo a b := ⟨by dsimp [t_mid]; linarith, by dsimp [t_mid]; linarith⟩
  let σ : Equiv.Perm (Fin N) := Tuple.sort (F t_mid)
  have hσ_mid : Monotone (F t_mid ∘ σ) := Tuple.monotone_sort (F t_mid)
  refine ⟨σ, fun t ht u v huv ↦ ?_⟩
  let i := σ u; let j := σ v
  have hmid_le : F t_mid i ≤ F t_mid j := hσ_mid huv
  by_cases hid : ∀ s : ℝ, F s i = F s j
  · exact (hid t).le
  · have hmid_lt : F t_mid i < F t_mid j :=
      lt_of_le_of_ne hmid_le (fun heq ↦ hno_cross t_mid hmid ⟨i, j, hid, heq⟩)
    have hIoo_le : Set.Ioo a b ⊆ {s : ℝ | F s i ≤ F s j} := fun s hs ↦ by
      change F s i ≤ F s j
      by_contra! hgt
      have hdiff_cont : ContinuousOn (fun r ↦ F r i - F r j) (Set.uIcc t_mid s) :=
        ((hcont i).sub (hcont j)).continuousOn
      have h0_mem : (0 : ℝ) ∈ Set.uIcc (F t_mid i - F t_mid j) (F s i - F s j) :=
        Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)
      obtain ⟨r, hr_uIcc, hr_eq⟩ := intermediate_value_uIcc hdiff_cont h0_mem
      have hr_Ioo : r ∈ Set.Ioo a b :=
        ⟨lt_of_lt_of_le (lt_min hmid.1 hs.1) hr_uIcc.1,
          lt_of_le_of_lt hr_uIcc.2 (max_lt hmid.2 hs.2)⟩
      exact hno_cross r hr_Ioo ⟨i, j, hid, sub_eq_zero.mp hr_eq⟩
    rw [← closure_Ioo hab.ne] at ht
    exact closure_minimal hIoo_le (isClosed_le (hcont i) (hcont j)) ht

/-- Along any solution `IsInertialKuramotoSol` and for any starting time `t₀ ≥ 0` and interval index
`l`, there exist permutations `σ_θ, σ_ω, σ_a, σ_b` of `Fin N` that simultaneously sort `θ t`, `ω t`,
`kuramotoAccel ... t`, and `kuramotoJerk ... t` in nondecreasing order on `[t_l, t_{l+1}]`. -/
theorem exists_monotone_perms_on_orderInterval {Ψ : Matrix (Fin N) (Fin N) ℝ} {Ω : Fin N → ℝ}
    {m K α : ℝ} {θ ω : ℝ → Fin N → ℝ} (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (l : ℕ) :
    ∃ σ_θ σ_ω σ_a σ_b : Equiv.Perm (Fin N),
      ∀ t ∈ Set.Icc (orderSplitSeq Ψ Ω m K α θ ω t₀ l)
        (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1)),
        Monotone (θ t ∘ σ_θ) ∧ Monotone (ω t ∘ σ_ω) ∧
          Monotone (kuramotoAccel Ψ Ω m K α θ ω t ∘ σ_a) ∧
          Monotone (kuramotoJerk Ψ Ω m K α θ ω t ∘ σ_b) := by
  let a := orderSplitSeq Ψ Ω m K α θ ω t₀ l
  let b := orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1)
  have hprops := orderSplitSeq_succ_props Ψ Ω m K α θ ω t₀ l
  let γ := kuramotoGlobalOrbit Ψ Ω m K α (θ 0, ω 0)
  let Θ : ℝ → Fin N → ℝ := fun s ↦ (γ s).1
  let W : ℝ → Fin N → ℝ := fun s ↦ (γ s).2
  obtain ⟨hΘ_an, hW_an, hA_an, hB_an⟩ := analyticOnNhd_orbit_components Ψ Ω m K α (θ 0, ω 0)
  have hcont_of_an : ∀ {G : ℝ → Fin N → ℝ},
      (∀ i, AnalyticOnNhd ℝ (fun s ↦ G s i) Set.univ) → ∀ i, Continuous (fun s ↦ G s i) :=
    fun hG i ↦ continuous_iff_continuousAt.mpr fun s ↦ (hG i s trivial).continuousAt
  obtain ⟨σ_θ, hσ_θ⟩ := exists_perm_monotone_Icc_of_no_crossings hprops.1 (hcont_of_an hΘ_an)
    (fun t ht hex ↦ hprops.2.2.2 t ht (Or.inl hex))
  obtain ⟨σ_ω, hσ_ω⟩ := exists_perm_monotone_Icc_of_no_crossings hprops.1 (hcont_of_an hW_an)
    (fun t ht hex ↦ hprops.2.2.2 t ht (Or.inr (Or.inl hex)))
  obtain ⟨σ_a, hσ_a⟩ := exists_perm_monotone_Icc_of_no_crossings hprops.1 (hcont_of_an hA_an)
    (fun t ht hex ↦ hprops.2.2.2 t ht (Or.inr (Or.inr (Or.inl hex))))
  obtain ⟨σ_b, hσ_b⟩ := exists_perm_monotone_Icc_of_no_crossings hprops.1 (hcont_of_an hB_an)
    (fun t ht hex ↦ hprops.2.2.2 t ht (Or.inr (Or.inr (Or.inr hex))))
  have hsol_ext : IsInertialKuramotoSol Ψ Ω m K α Θ W :=
    isInertialKuramotoSol_of_hasDerivAt_vectorField
      (hasDerivAt_kuramotoGlobalOrbit Ψ Ω m K α (θ 0, ω 0))
  have h0 : γ 0 = (θ 0, ω 0) := kuramotoGlobalOrbit_zero Ψ Ω m K α (θ 0, ω 0)
  have heq := eq_on_Ici_of_isInertialKuramotoSol hsol_ext hsol
    (congrArg Prod.fst h0) (congrArg Prod.snd h0)
  refine ⟨σ_θ, σ_ω, σ_a, σ_b, fun t ht ↦ ?_⟩
  have ha_ge : t₀ ≤ a := by
    simpa [a] using (strictMono_orderSplitSeq Ψ Ω m K α θ ω t₀).monotone (Nat.zero_le l)
  obtain ⟨hΘt, hWt⟩ := heq t (ht₀.trans (ha_ge.trans ht.1))
  have hAt : kuramotoAccel Ψ Ω m K α Θ W t = kuramotoAccel Ψ Ω m K α θ ω t :=
    funext fun i ↦ by simp only [kuramotoAccel_def, hΘt, hWt]
  have hBt : kuramotoJerk Ψ Ω m K α Θ W t = kuramotoJerk Ψ Ω m K α θ ω t :=
    funext fun i ↦ by simp only [kuramotoJerk_def, hAt, hΘt, hWt]
  exact ⟨hΘt ▸ hσ_θ t ht, hWt ▸ hσ_ω t ht, hAt ▸ hσ_a t ht, hBt ▸ hσ_b t ht⟩

/-- Lebesgue-almost-every `t ≥ t₀` lies strictly in the open interior `(t_l, t_{l+1})` of some
partition interval. -/
theorem ae_mem_interior_orderInterval (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (θ ω : ℝ → Fin N → ℝ) (t₀ : ℝ) :
    ∀ᵐ t ∂MeasureTheory.volume, t₀ ≤ t →
      ∃ l : ℕ, t ∈ Set.Ioo (orderSplitSeq Ψ Ω m K α θ ω t₀ l)
        (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1)) := by
  let s := orderSplitSeq Ψ Ω m K α θ ω t₀
  have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∉ Set.range s :=
    MeasureTheory.compl_mem_ae_iff.mpr (by simpa using (Set.countable_range s).measure_zero _)
  filter_upwards [hae] with t hnot_mem ht₀
  have hmem : t ∈ ⋃ l : ℕ, orderInterval Ψ Ω m K α θ ω t₀ l := by
    rw [iUnion_orderInterval]; exact ht₀
  obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hmem
  exact ⟨l, lt_of_le_of_ne hl.1 (fun heq ↦ hnot_mem ⟨l, heq⟩), hl.2⟩

end OrderPartition

/-! ### 3. Interval differentiation, ODE combinations, and interior classical derivatives -/

section IntervalDerivatives

variable {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) ℝ} {Ω : Fin N → ℝ} {m K α : ℝ}
  {θ ω : ℝ → Fin N → ℝ} {t₀ : ℝ} {l : ℕ} {t : ℝ}

/-- Every point of `orderInterval Ψ Ω m K α θ ω t₀ l` has unique differential within that interval.
-/
theorem uniqueDiffWithinAt_orderInterval (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    UniqueDiffWithinAt ℝ (orderInterval Ψ Ω m K α θ ω t₀ l) t :=
  uniqueDiffOn_Ico _ _ t ht

/-- For any `t ∈ orderInterval Ψ Ω m K α θ ω t₀ l`, the interval is a right-hand neighborhood of
`t`. -/
theorem orderInterval_mem_nhdsGE (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    orderInterval Ψ Ω m K α θ ω t₀ l ∈ 𝓝[≥] t :=
  Filter.mem_of_superset (Ico_mem_nhdsGE ht.2) (Set.Ico_subset_Ico_left ht.1)

/-- Any `HasDerivWithinAt` on `orderInterval Ψ Ω m K α θ ω t₀ l` restricts to a right-hand
derivative on `Set.Ici t` and identifies `derivWithin` on `Set.Ici t`. -/
theorem hasDerivWithinAt_Ici_of_orderInterval {f : ℝ → ℝ} {f' : ℝ}
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l)
    (hf : HasDerivWithinAt f f' (orderInterval Ψ Ω m K α θ ω t₀ l) t) :
    HasDerivWithinAt f f' (Set.Ici t) t ∧ derivWithin f (Set.Ici t) t = f' := by
  have hright : HasDerivWithinAt f f' (Set.Ici t) t :=
    hf.mono_of_mem_nhdsWithin (orderInterval_mem_nhdsGE ht)
  exact ⟨hright, hright.derivWithin (uniqueDiffOn_Ici t t le_rfl)⟩

private lemma hasDerivWithinAt_convexCombDiam_of_monotone {S : Set ℝ} (c : ℝ)
    {g g' : ℝ → Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ s ∈ S, Monotone (g s ∘ σ)) (ht : t ∈ S)
    (hg : ∀ i : Fin N, HasDerivWithinAt (fun s ↦ g s i) (g' t i) S t) :
    HasDerivWithinAt (fun s ↦ convexCombDiam c (g s))
      ((geomWeightSum N c)⁻¹ * ∑ i : Fin N, (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) * g' t (σ i))
      S t :=
  ((HasDerivWithinAt.fun_sum fun i _ ↦ (hg (σ i)).const_mul _).const_mul _).congr
    (fun s hs ↦ convexCombDiam_eq_of_monotone c (hσ s hs))
    (convexCombDiam_eq_of_monotone c (hσ t ht))

private lemma hasDerivWithinAt_second_convexCombDiam_of_monotone {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (c : ℝ) {g g' g'' : ℝ → Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ s ∈ S, Monotone (g s ∘ σ)) (ht : t ∈ S)
    (hg : ∀ s ∈ S, ∀ i : Fin N, HasDerivWithinAt (fun u ↦ g u i) (g' s i) S s)
    (hg' : ∀ i : Fin N, HasDerivWithinAt (fun u ↦ g' u i) (g'' t i) S t) :
    HasDerivWithinAt (derivWithin (fun s ↦ convexCombDiam c (g s)) S)
      ((geomWeightSum N c)⁻¹ * ∑ i : Fin N, (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) * g'' t (σ i))
      S t := by
  have h1 : ∀ s ∈ S, derivWithin (fun u ↦ convexCombDiam c (g u)) S s =
      (geomWeightSum N c)⁻¹ * ∑ i : Fin N, (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) * g' s (σ i) :=
    fun s hs ↦ (hasDerivWithinAt_convexCombDiam_of_monotone c hσ hs (hg s hs)).derivWithin (hS s hs)
  exact ((HasDerivWithinAt.fun_sum fun i _ ↦ (hg' (σ i)).const_mul _).const_mul _).congr
    h1 (h1 t ht)

private lemma orderInterval_subset_Ici_zero (Ψ : Matrix (Fin N) (Fin N) ℝ) (Ω : Fin N → ℝ)
    (m K α : ℝ) (θ ω : ℝ → Fin N → ℝ) (ht₀ : 0 ≤ t₀) (l : ℕ) :
    orderInterval Ψ Ω m K α θ ω t₀ l ⊆ Set.Ici (0 : ℝ) :=
  (orderInterval_subset_Ici Ψ Ω m K α θ ω t₀ l).trans (Set.Ici_subset_Ici.mpr ht₀)

/-- First interval derivative of the phase convex-combination diameter $Q(t)$ on `orderInterval`. -/
theorem hasDerivWithinAt_phaseConvDiam_on_orderInterval (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀) {σ_θ : Equiv.Perm (Fin N)}
    (hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l, Monotone (θ s ∘ σ_θ))
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    HasDerivWithinAt (phaseConvDiam c θ)
      ((geomWeightSum N c)⁻¹ * ∑ i : Fin N, (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) * ω t (σ_θ i))
      (orderInterval Ψ Ω m K α θ ω t₀ l) t := by
  have hsub := orderInterval_subset_Ici_zero Ψ Ω m K α θ ω ht₀ l
  exact (hasDerivWithinAt_convexCombDiam_of_monotone c hσ ht
    fun i ↦ ((isInertialKuramotoSol_iff.mp hsol).1 t (hsub ht) i).mono hsub).congr
    (fun s _ ↦ phaseConvDiam_def c θ s) (phaseConvDiam_def c θ t)

/-- Explicit formula for `derivWithin (phaseConvDiam c θ)` on `orderInterval`. -/
theorem derivWithin_phaseConvDiam_on_orderInterval (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀) {σ_θ : Equiv.Perm (Fin N)}
    (hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l, Monotone (θ s ∘ σ_θ))
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    derivWithin (phaseConvDiam c θ) (orderInterval Ψ Ω m K α θ ω t₀ l) t =
      (geomWeightSum N c)⁻¹ * ∑ i : Fin N, (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) * ω t (σ_θ i) :=
  (hasDerivWithinAt_phaseConvDiam_on_orderInterval c hsol ht₀ hσ ht).derivWithin
    (uniqueDiffWithinAt_orderInterval ht)

/-- Second interval derivative of the phase convex-combination diameter $Q(t)$ on
`orderInterval`. -/
theorem hasDerivWithinAt_derivWithin_phaseConvDiam_on_orderInterval (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀) {σ_θ : Equiv.Perm (Fin N)}
    (hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l, Monotone (θ s ∘ σ_θ))
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    HasDerivWithinAt (derivWithin (phaseConvDiam c θ) (orderInterval Ψ Ω m K α θ ω t₀ l))
      ((geomWeightSum N c)⁻¹ * ∑ i : Fin N,
        (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) * kuramotoAccel Ψ Ω m K α θ ω t (σ_θ i))
      (orderInterval Ψ Ω m K α θ ω t₀ l) t := by
  have hsub := orderInterval_subset_Ici_zero Ψ Ω m K α θ ω ht₀ l
  rw [show phaseConvDiam c θ = fun s ↦ convexCombDiam c (θ s) from
    funext fun s ↦ phaseConvDiam_def c θ s]
  exact hasDerivWithinAt_second_convexCombDiam_of_monotone (uniqueDiffOn_Ico _ _) c hσ ht
    (fun s hs i ↦ ((isInertialKuramotoSol_iff.mp hsol).1 s (hsub hs) i).mono hsub)
    (fun i ↦ ((isInertialKuramotoSol_iff.mp hsol).2 t (hsub ht) i).mono hsub)

/-- Rearrangement bound $|\ddot{Q}(t)| \le A(t)$ for $c \ge 1$ on any partition interval. -/
theorem abs_secondDerivWithin_phaseConvDiam_le_accelConvDiam {c : ℝ}
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀) (hc : 1 ≤ c)
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    |derivWithin (derivWithin (phaseConvDiam c θ) (orderInterval Ψ Ω m K α θ ω t₀ l))
        (orderInterval Ψ Ω m K α θ ω t₀ l) t| ≤
      accelConvDiam Ψ Ω m K α c θ ω t := by
  obtain ⟨σ_θ, _, _, _, hperms⟩ := exists_monotone_perms_on_orderInterval hsol ht₀ l
  have hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l, Monotone (θ s ∘ σ_θ) :=
    fun s hs ↦ (hperms s (Set.Ico_subset_Icc_self hs)).1
  rw [(hasDerivWithinAt_derivWithin_phaseConvDiam_on_orderInterval c hsol ht₀ hσ ht).derivWithin
    (uniqueDiffWithinAt_orderInterval ht), accelConvDiam_def]
  exact abs_weighted_diff_le_convexCombDiam hc σ_θ (kuramotoAccel Ψ Ω m K α θ ω t)

/-- Decomposed second-order ODE identity for $m \ddot{Q}(t) + \dot{Q}(t)$ on `orderInterval`
separating upper and lower geometric convex combinations. -/
theorem mul_secondDerivWithin_add_derivWithin_phaseConvDiam_eq (c : ℝ) (hm : m ≠ 0)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀) {σ_θ : Equiv.Perm (Fin N)}
    (hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l, Monotone (θ s ∘ σ_θ))
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    m * derivWithin (derivWithin (phaseConvDiam c θ) (orderInterval Ψ Ω m K α θ ω t₀ l))
        (orderInterval Ψ Ω m K α θ ω t₀ l) t +
      derivWithin (phaseConvDiam c θ) (orderInterval Ψ Ω m K α θ ω t₀ l) t =
      (geomWeightSum N c)⁻¹ * ∑ i : Fin N, c ^ (i : ℕ) *
          (Ω (σ_θ i) + (K / (N : ℝ)) * ∑ j : Fin N, Ψ (σ_θ i) j *
            Real.sin (θ t j - θ t (σ_θ i) + α)) -
        (geomWeightSum N c)⁻¹ * ∑ i : Fin N, c ^ (N - 1 - (i : ℕ)) *
          (Ω (σ_θ i) + (K / (N : ℝ)) * ∑ j : Fin N, Ψ (σ_θ i) j *
            Real.sin (θ t j - θ t (σ_θ i) + α)) := by
  have hd1 := derivWithin_phaseConvDiam_on_orderInterval c hsol ht₀ hσ ht
  have hd2 :=
    (hasDerivWithinAt_derivWithin_phaseConvDiam_on_orderInterval c hsol ht₀ hσ ht).derivWithin
      (uniqueDiffWithinAt_orderInterval ht)
  rw [hd1, hd2, ← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm m, Finset.mul_sum,
    ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← mul_accel_add_freq_eq Ψ Ω hm K α θ ω t (σ_θ i)]; ring

/-- First interval derivative of the frequency convex-combination diameter $F(t)$ on
`orderInterval`. -/
theorem hasDerivWithinAt_freqConvDiam_on_orderInterval (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀) {σ_ω : Equiv.Perm (Fin N)}
    (hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l, Monotone (ω s ∘ σ_ω))
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    HasDerivWithinAt (freqConvDiam c ω)
      ((geomWeightSum N c)⁻¹ * ∑ i : Fin N,
        (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) * kuramotoAccel Ψ Ω m K α θ ω t (σ_ω i))
      (orderInterval Ψ Ω m K α θ ω t₀ l) t := by
  have hsub := orderInterval_subset_Ici_zero Ψ Ω m K α θ ω ht₀ l
  exact (hasDerivWithinAt_convexCombDiam_of_monotone c hσ ht
    fun i ↦ ((isInertialKuramotoSol_iff.mp hsol).2 t (hsub ht) i).mono hsub).congr
    (fun s _ ↦ freqConvDiam_def c ω s) (freqConvDiam_def c ω t)

/-- Explicit formula for `derivWithin (freqConvDiam c ω)` on `orderInterval`. -/
theorem derivWithin_freqConvDiam_on_orderInterval (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀) {σ_ω : Equiv.Perm (Fin N)}
    (hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l, Monotone (ω s ∘ σ_ω))
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    derivWithin (freqConvDiam c ω) (orderInterval Ψ Ω m K α θ ω t₀ l) t =
      (geomWeightSum N c)⁻¹ * ∑ i : Fin N,
        (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) * kuramotoAccel Ψ Ω m K α θ ω t (σ_ω i) :=
  (hasDerivWithinAt_freqConvDiam_on_orderInterval c hsol ht₀ hσ ht).derivWithin
    (uniqueDiffWithinAt_orderInterval ht)

/-- Second interval derivative of the frequency convex-combination diameter $F(t)$ on
`orderInterval`. -/
theorem hasDerivWithinAt_derivWithin_freqConvDiam_on_orderInterval (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀) {σ_ω : Equiv.Perm (Fin N)}
    (hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l, Monotone (ω s ∘ σ_ω))
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    HasDerivWithinAt (derivWithin (freqConvDiam c ω) (orderInterval Ψ Ω m K α θ ω t₀ l))
      ((geomWeightSum N c)⁻¹ * ∑ i : Fin N,
        (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) * kuramotoJerk Ψ Ω m K α θ ω t (σ_ω i))
      (orderInterval Ψ Ω m K α θ ω t₀ l) t := by
  have hsub := orderInterval_subset_Ici_zero Ψ Ω m K α θ ω ht₀ l
  rw [show freqConvDiam c ω = fun s ↦ convexCombDiam c (ω s) from
    funext fun s ↦ freqConvDiam_def c ω s]
  exact hasDerivWithinAt_second_convexCombDiam_of_monotone (uniqueDiffOn_Ico _ _) c hσ ht
    (fun s hs i ↦ ((isInertialKuramotoSol_iff.mp hsol).2 s (hsub hs) i).mono hsub)
    (fun i ↦ (hasDerivWithinAt_kuramotoAccel hsol (hsub ht) i).mono hsub)

/-- Rearrangement bound $|\ddot{F}(t)| \le B(t)$ for $c \ge 1$ on any partition interval. -/
theorem abs_secondDerivWithin_freqConvDiam_le_jerkConvDiam {c : ℝ}
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀) (hc : 1 ≤ c)
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    |derivWithin (derivWithin (freqConvDiam c ω) (orderInterval Ψ Ω m K α θ ω t₀ l))
        (orderInterval Ψ Ω m K α θ ω t₀ l) t| ≤
      jerkConvDiam Ψ Ω m K α c θ ω t := by
  obtain ⟨_, σ_ω, _, _, hperms⟩ := exists_monotone_perms_on_orderInterval hsol ht₀ l
  have hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l, Monotone (ω s ∘ σ_ω) :=
    fun s hs ↦ (hperms s (Set.Ico_subset_Icc_self hs)).2.1
  rw [(hasDerivWithinAt_derivWithin_freqConvDiam_on_orderInterval c hsol ht₀ hσ ht).derivWithin
    (uniqueDiffWithinAt_orderInterval ht), jerkConvDiam_def]
  exact abs_weighted_diff_le_convexCombDiam hc σ_ω (kuramotoJerk Ψ Ω m K α θ ω t)

/-- First-order ODE balance identity for $m \dot{F}(t) + F(t)$ on `orderInterval`. -/
theorem mul_derivWithin_add_freqConvDiam_eq (c : ℝ) (hm : m ≠ 0)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀) {σ_ω : Equiv.Perm (Fin N)}
    (hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l, Monotone (ω s ∘ σ_ω))
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    m * derivWithin (freqConvDiam c ω) (orderInterval Ψ Ω m K α θ ω t₀ l) t +
      freqConvDiam c ω t =
      (geomWeightSum N c)⁻¹ * ∑ i : Fin N, (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) *
        (Ω (σ_ω i) + (K / (N : ℝ)) * ∑ j : Fin N, Ψ (σ_ω i) j *
          Real.sin (θ t j - θ t (σ_ω i) + α)) := by
  rw [derivWithin_freqConvDiam_on_orderInterval c hsol ht₀ hσ ht, freqConvDiam_def,
    convexCombDiam_eq_of_monotone c (hσ t ht), mul_left_comm m, Finset.mul_sum, ← mul_add,
    ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← mul_accel_add_freq_eq Ψ Ω hm K α θ ω t (σ_ω i)]; ring

/-- Second-order ODE balance identity for $m \ddot{F}(t) + \dot{F}(t)$ on `orderInterval`. -/
theorem mul_secondDerivWithin_add_derivWithin_freqConvDiam_eq (c : ℝ) (hm : m ≠ 0)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀) {σ_ω : Equiv.Perm (Fin N)}
    (hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l, Monotone (ω s ∘ σ_ω))
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    m * derivWithin (derivWithin (freqConvDiam c ω) (orderInterval Ψ Ω m K α θ ω t₀ l))
        (orderInterval Ψ Ω m K α θ ω t₀ l) t +
      derivWithin (freqConvDiam c ω) (orderInterval Ψ Ω m K α θ ω t₀ l) t =
      (geomWeightSum N c)⁻¹ * ∑ i : Fin N, (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) *
        ((K / (N : ℝ)) * ∑ j : Fin N, Ψ (σ_ω i) j *
          Real.cos (θ t j - θ t (σ_ω i) + α) * (ω t j - ω t (σ_ω i))) := by
  have hd1 := derivWithin_freqConvDiam_on_orderInterval c hsol ht₀ hσ ht
  have hd2 :=
    (hasDerivWithinAt_derivWithin_freqConvDiam_on_orderInterval c hsol ht₀ hσ ht).derivWithin
      (uniqueDiffWithinAt_orderInterval ht)
  rw [hd1, hd2, mul_left_comm m, Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← mul_jerk_add_accel_eq Ψ Ω hm K α θ ω t (σ_ω i)]; ring

/-- First interval derivative of the acceleration convex-combination diameter $A(t)$ on
`orderInterval`. -/
theorem hasDerivWithinAt_accelConvDiam_on_orderInterval (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀) {σ_a : Equiv.Perm (Fin N)}
    (hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l,
      Monotone (kuramotoAccel Ψ Ω m K α θ ω s ∘ σ_a))
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    HasDerivWithinAt (accelConvDiam Ψ Ω m K α c θ ω)
      ((geomWeightSum N c)⁻¹ * ∑ i : Fin N,
        (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) * kuramotoJerk Ψ Ω m K α θ ω t (σ_a i))
      (orderInterval Ψ Ω m K α θ ω t₀ l) t := by
  have hsub := orderInterval_subset_Ici_zero Ψ Ω m K α θ ω ht₀ l
  exact (hasDerivWithinAt_convexCombDiam_of_monotone c hσ ht
    fun i ↦ (hasDerivWithinAt_kuramotoAccel hsol (hsub ht) i).mono hsub).congr
    (fun s _ ↦ accelConvDiam_def Ψ Ω m K α c θ ω s) (accelConvDiam_def Ψ Ω m K α c θ ω t)

/-- Explicit formula for `derivWithin (accelConvDiam Ψ Ω m K α c θ ω)` on `orderInterval`. -/
theorem derivWithin_accelConvDiam_on_orderInterval (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀) {σ_a : Equiv.Perm (Fin N)}
    (hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l,
      Monotone (kuramotoAccel Ψ Ω m K α θ ω s ∘ σ_a))
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    derivWithin (accelConvDiam Ψ Ω m K α c θ ω) (orderInterval Ψ Ω m K α θ ω t₀ l) t =
      (geomWeightSum N c)⁻¹ * ∑ i : Fin N,
        (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) * kuramotoJerk Ψ Ω m K α θ ω t (σ_a i) :=
  (hasDerivWithinAt_accelConvDiam_on_orderInterval c hsol ht₀ hσ ht).derivWithin
    (uniqueDiffWithinAt_orderInterval ht)

/-- First-order ODE balance identity for $m \dot{A}(t) + A(t)$ on `orderInterval`. -/
theorem mul_derivWithin_add_accelConvDiam_eq (c : ℝ) (hm : m ≠ 0)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀) {σ_a : Equiv.Perm (Fin N)}
    (hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l,
      Monotone (kuramotoAccel Ψ Ω m K α θ ω s ∘ σ_a))
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    m * derivWithin (accelConvDiam Ψ Ω m K α c θ ω) (orderInterval Ψ Ω m K α θ ω t₀ l) t +
      accelConvDiam Ψ Ω m K α c θ ω t =
      (geomWeightSum N c)⁻¹ * ∑ i : Fin N, (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) *
        ((K / (N : ℝ)) * ∑ j : Fin N, Ψ (σ_a i) j *
          Real.cos (θ t j - θ t (σ_a i) + α) * (ω t j - ω t (σ_a i))) := by
  rw [derivWithin_accelConvDiam_on_orderInterval c hsol ht₀ hσ ht, accelConvDiam_def,
    convexCombDiam_eq_of_monotone c (hσ t ht), mul_left_comm m, Finset.mul_sum, ← mul_add,
    ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← mul_jerk_add_accel_eq Ψ Ω hm K α θ ω t (σ_a i)]; ring

/-- First interval derivative of the jerk convex-combination diameter $B(t)$ on `orderInterval`. -/
theorem hasDerivWithinAt_jerkConvDiam_on_orderInterval (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀) {σ_b : Equiv.Perm (Fin N)}
    (hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l,
      Monotone (kuramotoJerk Ψ Ω m K α θ ω s ∘ σ_b))
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    HasDerivWithinAt (jerkConvDiam Ψ Ω m K α c θ ω)
      ((geomWeightSum N c)⁻¹ * ∑ i : Fin N,
        (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) * kuramotoSnap Ψ Ω m K α θ ω t (σ_b i))
      (orderInterval Ψ Ω m K α θ ω t₀ l) t := by
  have hsub := orderInterval_subset_Ici_zero Ψ Ω m K α θ ω ht₀ l
  exact (hasDerivWithinAt_convexCombDiam_of_monotone c hσ ht
    fun i ↦ (hasDerivWithinAt_kuramotoJerk hsol (hsub ht) i).mono hsub).congr
    (fun s _ ↦ jerkConvDiam_def Ψ Ω m K α c θ ω s) (jerkConvDiam_def Ψ Ω m K α c θ ω t)

/-- Explicit formula for `derivWithin (jerkConvDiam Ψ Ω m K α c θ ω)` on `orderInterval`. -/
theorem derivWithin_jerkConvDiam_on_orderInterval (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀) {σ_b : Equiv.Perm (Fin N)}
    (hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l,
      Monotone (kuramotoJerk Ψ Ω m K α θ ω s ∘ σ_b))
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    derivWithin (jerkConvDiam Ψ Ω m K α c θ ω) (orderInterval Ψ Ω m K α θ ω t₀ l) t =
      (geomWeightSum N c)⁻¹ * ∑ i : Fin N,
        (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) * kuramotoSnap Ψ Ω m K α θ ω t (σ_b i) :=
  (hasDerivWithinAt_jerkConvDiam_on_orderInterval c hsol ht₀ hσ ht).derivWithin
    (uniqueDiffWithinAt_orderInterval ht)

/-- First-order ODE balance identity for $m \dot{B}(t) + B(t)$ on `orderInterval`. -/
theorem mul_derivWithin_add_jerkConvDiam_eq (c : ℝ) (hm : m ≠ 0)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀) {σ_b : Equiv.Perm (Fin N)}
    (hσ : ∀ s ∈ orderInterval Ψ Ω m K α θ ω t₀ l,
      Monotone (kuramotoJerk Ψ Ω m K α θ ω s ∘ σ_b))
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    m * derivWithin (jerkConvDiam Ψ Ω m K α c θ ω) (orderInterval Ψ Ω m K α θ ω t₀ l) t +
      jerkConvDiam Ψ Ω m K α c θ ω t =
      (geomWeightSum N c)⁻¹ * ∑ i : Fin N, (c ^ (i : ℕ) - c ^ (N - 1 - (i : ℕ))) *
        ((K / (N : ℝ)) * ∑ j : Fin N, Ψ (σ_b i) j *
          (Real.cos (θ t j - θ t (σ_b i) + α) *
              (kuramotoAccel Ψ Ω m K α θ ω t j - kuramotoAccel Ψ Ω m K α θ ω t (σ_b i)) -
            Real.sin (θ t j - θ t (σ_b i) + α) * (ω t j - ω t (σ_b i)) ^ 2)) := by
  rw [derivWithin_jerkConvDiam_on_orderInterval c hsol ht₀ hσ ht, jerkConvDiam_def,
    convexCombDiam_eq_of_monotone c (hσ t ht), mul_left_comm m, Finset.mul_sum, ← mul_add,
    ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← mul_snap_add_jerk_eq Ψ Ω hm K α θ ω t (σ_b i)]; ring

/-- Along any solution `IsInertialKuramotoSol` and on any `orderInterval` with `t₀ ≥ 0`,
`phaseEnergy` has interval derivative equal to the linear combination of `derivWithin` of `Q`, `F`,
and `A`. -/
theorem hasDerivWithinAt_phaseEnergy_on_orderInterval (c γ : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀)
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    let I := orderInterval Ψ Ω m K α θ ω t₀ l
    HasDerivWithinAt (phaseEnergy Ψ Ω m K α c γ θ ω)
      (derivWithin (phaseConvDiam c θ) I t +
        (combRatio c * minEdgeWeight Ψ * Real.sin γ /
          (2 * (N : ℝ) * maxEdgeWeight Ψ * geomWeightSum N c * γ)) * m *
          derivWithin (freqConvDiam c ω) I t +
        2 * m ^ 2 * derivWithin (accelConvDiam Ψ Ω m K α c θ ω) I t) I t := by
  intro I
  obtain ⟨σ_θ, σ_ω, σ_a, _, hperms⟩ := exists_monotone_perms_on_orderInterval hsol ht₀ l
  have hQ := hasDerivWithinAt_phaseConvDiam_on_orderInterval c hsol ht₀
    (fun s hs ↦ (hperms s (Set.Ico_subset_Icc_self hs)).1) ht
  have hF := hasDerivWithinAt_freqConvDiam_on_orderInterval c hsol ht₀
    (fun s hs ↦ (hperms s (Set.Ico_subset_Icc_self hs)).2.1) ht
  have hA := hasDerivWithinAt_accelConvDiam_on_orderInterval c hsol ht₀
    (fun s hs ↦ (hperms s (Set.Ico_subset_Icc_self hs)).2.2.1) ht
  have hu := uniqueDiffWithinAt_orderInterval ht
  rw [hQ.derivWithin hu, hF.derivWithin hu, hA.derivWithin hu]
  exact ((hQ.add (hF.const_mul _)).add (hA.const_mul _)).congr
    (fun s _ ↦ phaseEnergy_def Ψ Ω m K α c γ θ ω s) (phaseEnergy_def Ψ Ω m K α c γ θ ω t)

/-- Along any solution `IsInertialKuramotoSol` and on any `orderInterval` with `t₀ ≥ 0`,
`freqEnergy` has interval derivative equal to the linear combination of `derivWithin` of `F`, `A`,
and `B`. -/
theorem hasDerivWithinAt_freqEnergy_on_orderInterval (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀)
    (ht : t ∈ orderInterval Ψ Ω m K α θ ω t₀ l) :
    let I := orderInterval Ψ Ω m K α θ ω t₀ l
    HasDerivWithinAt (freqEnergy Ψ Ω m K α c θ ω)
      (derivWithin (freqConvDiam c ω) I t +
        (combRatio c * minEdgeWeight Ψ /
          (2 * (N : ℝ) * maxEdgeWeight Ψ * geomWeightSum N c)) * m *
          derivWithin (accelConvDiam Ψ Ω m K α c θ ω) I t +
        2 * m ^ 2 * derivWithin (jerkConvDiam Ψ Ω m K α c θ ω) I t) I t := by
  intro I
  obtain ⟨_, σ_ω, σ_a, σ_b, hperms⟩ := exists_monotone_perms_on_orderInterval hsol ht₀ l
  have hF := hasDerivWithinAt_freqConvDiam_on_orderInterval c hsol ht₀
    (fun s hs ↦ (hperms s (Set.Ico_subset_Icc_self hs)).2.1) ht
  have hA := hasDerivWithinAt_accelConvDiam_on_orderInterval c hsol ht₀
    (fun s hs ↦ (hperms s (Set.Ico_subset_Icc_self hs)).2.2.1) ht
  have hB := hasDerivWithinAt_jerkConvDiam_on_orderInterval c hsol ht₀
    (fun s hs ↦ (hperms s (Set.Ico_subset_Icc_self hs)).2.2.2) ht
  have hu := uniqueDiffWithinAt_orderInterval ht
  rw [hF.derivWithin hu, hA.derivWithin hu, hB.derivWithin hu]
  exact ((hF.add (hA.const_mul _)).add (hB.const_mul _)).congr
    (fun s _ ↦ freqEnergy_def Ψ Ω m K α c θ ω s) (freqEnergy_def Ψ Ω m K α c θ ω t)

private lemma differentiableAt_and_deriv_eq_of_mem_Ioo {f : ℝ → ℝ} {f' : ℝ}
    (ht : t ∈ Set.Ioo (orderSplitSeq Ψ Ω m K α θ ω t₀ l)
      (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1)))
    (hf : HasDerivWithinAt f f' (orderInterval Ψ Ω m K α θ ω t₀ l) t) :
    DifferentiableAt ℝ f t ∧ deriv f t = derivWithin f (orderInterval Ψ Ω m K α θ ω t₀ l) t := by
  have hda : HasDerivAt f f' t :=
    hf.hasDerivAt (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Set.Ioo_subset_Ico_self)
  have hu := uniqueDiffWithinAt_orderInterval (Set.Ioo_subset_Ico_self ht)
  exact ⟨hda.differentiableAt, hda.deriv.trans (hf.derivWithin hu).symm⟩

/-- On `(t_l, t_{l+1})`, `phaseConvDiam c θ` is classically differentiable. -/
theorem differentiableAt_phaseConvDiam_of_mem_Ioo (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀)
    (ht : t ∈ Set.Ioo (orderSplitSeq Ψ Ω m K α θ ω t₀ l)
      (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1))) :
    DifferentiableAt ℝ (phaseConvDiam c θ) t := by
  obtain ⟨σ_θ, _, _, _, hp⟩ := exists_monotone_perms_on_orderInterval hsol ht₀ l
  exact (differentiableAt_and_deriv_eq_of_mem_Ioo ht
    (hasDerivWithinAt_phaseConvDiam_on_orderInterval c hsol ht₀
      (fun s hs ↦ (hp s (Set.Ico_subset_Icc_self hs)).1) (Set.Ioo_subset_Ico_self ht))).1

/-- On `(t_l, t_{l+1})`, `deriv (phaseConvDiam c θ) t` agrees with `derivWithin` on
`orderInterval`. -/
theorem deriv_phaseConvDiam_eq_derivWithin_of_mem_Ioo (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀)
    (ht : t ∈ Set.Ioo (orderSplitSeq Ψ Ω m K α θ ω t₀ l)
      (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1))) :
    deriv (phaseConvDiam c θ) t =
      derivWithin (phaseConvDiam c θ) (orderInterval Ψ Ω m K α θ ω t₀ l) t := by
  obtain ⟨σ_θ, _, _, _, hp⟩ := exists_monotone_perms_on_orderInterval hsol ht₀ l
  exact (differentiableAt_and_deriv_eq_of_mem_Ioo ht
    (hasDerivWithinAt_phaseConvDiam_on_orderInterval c hsol ht₀
      (fun s hs ↦ (hp s (Set.Ico_subset_Icc_self hs)).1) (Set.Ioo_subset_Ico_self ht))).2

/-- On `(t_l, t_{l+1})`, `freqConvDiam c ω` is classically differentiable. -/
theorem differentiableAt_freqConvDiam_of_mem_Ioo (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀)
    (ht : t ∈ Set.Ioo (orderSplitSeq Ψ Ω m K α θ ω t₀ l)
      (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1))) :
    DifferentiableAt ℝ (freqConvDiam c ω) t := by
  obtain ⟨_, σ_ω, _, _, hp⟩ := exists_monotone_perms_on_orderInterval hsol ht₀ l
  exact (differentiableAt_and_deriv_eq_of_mem_Ioo ht
    (hasDerivWithinAt_freqConvDiam_on_orderInterval c hsol ht₀
      (fun s hs ↦ (hp s (Set.Ico_subset_Icc_self hs)).2.1) (Set.Ioo_subset_Ico_self ht))).1

/-- On `(t_l, t_{l+1})`, `deriv (freqConvDiam c ω) t` agrees with `derivWithin` on
`orderInterval`. -/
theorem deriv_freqConvDiam_eq_derivWithin_of_mem_Ioo (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀)
    (ht : t ∈ Set.Ioo (orderSplitSeq Ψ Ω m K α θ ω t₀ l)
      (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1))) :
    deriv (freqConvDiam c ω) t =
      derivWithin (freqConvDiam c ω) (orderInterval Ψ Ω m K α θ ω t₀ l) t := by
  obtain ⟨_, σ_ω, _, _, hp⟩ := exists_monotone_perms_on_orderInterval hsol ht₀ l
  exact (differentiableAt_and_deriv_eq_of_mem_Ioo ht
    (hasDerivWithinAt_freqConvDiam_on_orderInterval c hsol ht₀
      (fun s hs ↦ (hp s (Set.Ico_subset_Icc_self hs)).2.1) (Set.Ioo_subset_Ico_self ht))).2

/-- On `(t_l, t_{l+1})`, `accelConvDiam` is classically differentiable. -/
theorem differentiableAt_accelConvDiam_of_mem_Ioo (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀)
    (ht : t ∈ Set.Ioo (orderSplitSeq Ψ Ω m K α θ ω t₀ l)
      (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1))) :
    DifferentiableAt ℝ (accelConvDiam Ψ Ω m K α c θ ω) t := by
  obtain ⟨_, _, σ_a, _, hp⟩ := exists_monotone_perms_on_orderInterval hsol ht₀ l
  exact (differentiableAt_and_deriv_eq_of_mem_Ioo ht
    (hasDerivWithinAt_accelConvDiam_on_orderInterval c hsol ht₀
      (fun s hs ↦ (hp s (Set.Ico_subset_Icc_self hs)).2.2.1) (Set.Ioo_subset_Ico_self ht))).1

/-- On `(t_l, t_{l+1})`, `deriv (accelConvDiam ...) t` agrees with `derivWithin` on
`orderInterval`. -/
theorem deriv_accelConvDiam_eq_derivWithin_of_mem_Ioo (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀)
    (ht : t ∈ Set.Ioo (orderSplitSeq Ψ Ω m K α θ ω t₀ l)
      (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1))) :
    deriv (accelConvDiam Ψ Ω m K α c θ ω) t =
      derivWithin (accelConvDiam Ψ Ω m K α c θ ω) (orderInterval Ψ Ω m K α θ ω t₀ l) t := by
  obtain ⟨_, _, σ_a, _, hp⟩ := exists_monotone_perms_on_orderInterval hsol ht₀ l
  exact (differentiableAt_and_deriv_eq_of_mem_Ioo ht
    (hasDerivWithinAt_accelConvDiam_on_orderInterval c hsol ht₀
      (fun s hs ↦ (hp s (Set.Ico_subset_Icc_self hs)).2.2.1) (Set.Ioo_subset_Ico_self ht))).2

/-- On `(t_l, t_{l+1})`, `jerkConvDiam` is classically differentiable. -/
theorem differentiableAt_jerkConvDiam_of_mem_Ioo (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀)
    (ht : t ∈ Set.Ioo (orderSplitSeq Ψ Ω m K α θ ω t₀ l)
      (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1))) :
    DifferentiableAt ℝ (jerkConvDiam Ψ Ω m K α c θ ω) t := by
  obtain ⟨_, _, _, σ_b, hp⟩ := exists_monotone_perms_on_orderInterval hsol ht₀ l
  exact (differentiableAt_and_deriv_eq_of_mem_Ioo ht
    (hasDerivWithinAt_jerkConvDiam_on_orderInterval c hsol ht₀
      (fun s hs ↦ (hp s (Set.Ico_subset_Icc_self hs)).2.2.2) (Set.Ioo_subset_Ico_self ht))).1

/-- On `(t_l, t_{l+1})`, `deriv (jerkConvDiam ...) t` agrees with `derivWithin` on
`orderInterval`. -/
theorem deriv_jerkConvDiam_eq_derivWithin_of_mem_Ioo (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀)
    (ht : t ∈ Set.Ioo (orderSplitSeq Ψ Ω m K α θ ω t₀ l)
      (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1))) :
    deriv (jerkConvDiam Ψ Ω m K α c θ ω) t =
      derivWithin (jerkConvDiam Ψ Ω m K α c θ ω) (orderInterval Ψ Ω m K α θ ω t₀ l) t := by
  obtain ⟨_, _, _, σ_b, hp⟩ := exists_monotone_perms_on_orderInterval hsol ht₀ l
  exact (differentiableAt_and_deriv_eq_of_mem_Ioo ht
    (hasDerivWithinAt_jerkConvDiam_on_orderInterval c hsol ht₀
      (fun s hs ↦ (hp s (Set.Ico_subset_Icc_self hs)).2.2.2) (Set.Ioo_subset_Ico_self ht))).2

/-- On `(t_l, t_{l+1})`, `phaseEnergy` is classically differentiable. -/
theorem differentiableAt_phaseEnergy_of_mem_Ioo (c γ : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀)
    (ht : t ∈ Set.Ioo (orderSplitSeq Ψ Ω m K α θ ω t₀ l)
      (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1))) :
    DifferentiableAt ℝ (phaseEnergy Ψ Ω m K α c γ θ ω) t :=
  (differentiableAt_and_deriv_eq_of_mem_Ioo ht
    (hasDerivWithinAt_phaseEnergy_on_orderInterval c γ hsol ht₀ (Set.Ioo_subset_Ico_self ht))).1

/-- On `(t_l, t_{l+1})`, `deriv (phaseEnergy ...) t` agrees with `derivWithin` on
`orderInterval`. -/
theorem deriv_phaseEnergy_eq_derivWithin_of_mem_Ioo (c γ : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀)
    (ht : t ∈ Set.Ioo (orderSplitSeq Ψ Ω m K α θ ω t₀ l)
      (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1))) :
    deriv (phaseEnergy Ψ Ω m K α c γ θ ω) t =
      derivWithin (phaseEnergy Ψ Ω m K α c γ θ ω) (orderInterval Ψ Ω m K α θ ω t₀ l) t :=
  (differentiableAt_and_deriv_eq_of_mem_Ioo ht
    (hasDerivWithinAt_phaseEnergy_on_orderInterval c γ hsol ht₀ (Set.Ioo_subset_Ico_self ht))).2

/-- On `(t_l, t_{l+1})`, `freqEnergy` is classically differentiable. -/
theorem differentiableAt_freqEnergy_of_mem_Ioo (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀)
    (ht : t ∈ Set.Ioo (orderSplitSeq Ψ Ω m K α θ ω t₀ l)
      (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1))) :
    DifferentiableAt ℝ (freqEnergy Ψ Ω m K α c θ ω) t :=
  (differentiableAt_and_deriv_eq_of_mem_Ioo ht
    (hasDerivWithinAt_freqEnergy_on_orderInterval c hsol ht₀ (Set.Ioo_subset_Ico_self ht))).1

/-- On `(t_l, t_{l+1})`, `deriv (freqEnergy ...) t` agrees with `derivWithin` on
`orderInterval`. -/
theorem deriv_freqEnergy_eq_derivWithin_of_mem_Ioo (c : ℝ)
    (hsol : IsInertialKuramotoSol Ψ Ω m K α θ ω) (ht₀ : 0 ≤ t₀)
    (ht : t ∈ Set.Ioo (orderSplitSeq Ψ Ω m K α θ ω t₀ l)
      (orderSplitSeq Ψ Ω m K α θ ω t₀ (l + 1))) :
    deriv (freqEnergy Ψ Ω m K α c θ ω) t =
      derivWithin (freqEnergy Ψ Ω m K α c θ ω) (orderInterval Ψ Ω m K α θ ω t₀ l) t :=
  (differentiableAt_and_deriv_eq_of_mem_Ioo ht
    (hasDerivWithinAt_freqEnergy_on_orderInterval c hsol ht₀ (Set.Ioo_subset_Ico_self ht))).2

end IntervalDerivatives

/-! ### 4. Right-derivative Grönwall comparison estimates -/

section GronwallComparison

/-- Right-derivative dissipative Grönwall estimate on `[a, T)`: if `0 < μ`, `V` is continuous on
`[a, T)`, and `V` has right derivative `V' ≤ R - μ * V t` everywhere on `[a, T)`, then
`V t ≤ V a * exp (-μ * (t - a)) + (R / μ) * (1 - exp (-μ * (t - a)))` on `[a, T)`. -/
theorem le_affine_exp_of_right_deriv_Ico {V : ℝ → ℝ} {a T R μ : ℝ} (hμ : 0 < μ)
    (hcont : ContinuousOn V (Set.Ico a T))
    (hderiv : ∀ t ∈ Set.Ico a T, ∃ V', HasDerivWithinAt V V' (Set.Ici t) t ∧ V' ≤ R - μ * V t) :
    ∀ t ∈ Set.Ico a T,
      V t ≤ V a * Real.exp (-μ * (t - a)) + (R / μ) * (1 - Real.exp (-μ * (t - a))) := by
  intro t ht
  have hsub : Set.Icc a t ⊆ Set.Ico a T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hall : ∀ s : ℝ, ∃ V' : ℝ,
      s ∈ Set.Ico a t → HasDerivWithinAt V V' (Set.Ici s) s ∧ V' ≤ (-μ) * V s + R := fun s ↦ by
    by_cases hs : s ∈ Set.Ico a t
    · obtain ⟨V', h1, h2⟩ := hderiv s ⟨hs.1, hs.2.trans ht.2⟩
      exact ⟨V', fun _ ↦ ⟨h1, by linarith⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose f' hf' using hall
  have hle := le_gronwallBound_of_liminf_deriv_right_le (hcont.mono hsub)
    (fun s hs _ hr ↦ (hf' s hs).1.liminf_right_slope_le hr) le_rfl
    (fun s hs ↦ (hf' s hs).2) t ⟨ht.1, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hμ.ne')] at hle
  refine hle.trans_eq ?_
  field_simp [hμ.ne']; ring

/-- Uniform upper bound `V t ≤ max (V a) (R / μ)` on `[a, T)` under `V' ≤ R - μ * V t` (`μ > 0`). -/
theorem le_max_of_right_deriv_Ico {V : ℝ → ℝ} {a T R μ : ℝ} (hμ : 0 < μ)
    (hcont : ContinuousOn V (Set.Ico a T))
    (hderiv : ∀ t ∈ Set.Ico a T, ∃ V', HasDerivWithinAt V V' (Set.Ici t) t ∧ V' ≤ R - μ * V t) :
    ∀ t ∈ Set.Ico a T, V t ≤ max (V a) (R / μ) := by
  intro t ht
  have haff := le_affine_exp_of_right_deriv_Ico hμ hcont hderiv t ht
  have hexp_pos : 0 < Real.exp (-μ * (t - a)) := Real.exp_pos _
  have hexp_le : Real.exp (-μ * (t - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_right (le_max_left (V a) (R / μ)) hexp_pos.le
  have h2 := mul_le_mul_of_nonneg_right (le_max_right (V a) (R / μ)) (sub_nonneg.mpr hexp_le)
  linarith

/-- Right-derivative dissipative Grönwall estimate on `[a, ∞)`: if `0 < μ`, `V` is continuous on
`[a, ∞)`, and `V` has right derivative `V' ≤ R - μ * V t` everywhere on `[a, ∞)`, then
`V t ≤ V a * exp (-μ * (t - a)) + (R / μ) * (1 - exp (-μ * (t - a)))` for all `t ≥ a`. -/
theorem le_affine_exp_of_right_deriv_Ici {V : ℝ → ℝ} {a R μ : ℝ} (hμ : 0 < μ)
    (hcont : ContinuousOn V (Set.Ici a))
    (hderiv : ∀ t ∈ Set.Ici a, ∃ V', HasDerivWithinAt V V' (Set.Ici t) t ∧ V' ≤ R - μ * V t) :
    ∀ t ∈ Set.Ici a,
      V t ≤ V a * Real.exp (-μ * (t - a)) + (R / μ) * (1 - Real.exp (-μ * (t - a))) := fun t ht ↦
  le_affine_exp_of_right_deriv_Ico (T := t + 1) hμ (hcont.mono fun _ hs ↦ hs.1)
    (fun s hs ↦ hderiv s hs.1) t ⟨ht, by linarith⟩

/-- Uniform upper bound `V t ≤ max (V a) (R / μ)` on `[a, ∞)` under `V' ≤ R - μ * V t` (`μ > 0`).
-/
theorem le_max_of_right_deriv_Ici {V : ℝ → ℝ} {a R μ : ℝ} (hμ : 0 < μ)
    (hcont : ContinuousOn V (Set.Ici a))
    (hderiv : ∀ t ∈ Set.Ici a, ∃ V', HasDerivWithinAt V V' (Set.Ici t) t ∧ V' ≤ R - μ * V t) :
    ∀ t ∈ Set.Ici a, V t ≤ max (V a) (R / μ) := fun t ht ↦
  le_max_of_right_deriv_Ico (T := t + 1) hμ (hcont.mono fun _ hs ↦ hs.1)
    (fun s hs ↦ hderiv s hs.1) t ⟨ht, by linarith⟩

/-- Homogeneous right-derivative Grönwall decay on `[a, ∞)`: if `V` is continuous on `[a, ∞)` and
has right derivative `V' ≤ -μ * V t` everywhere on `[a, ∞)`, then
`V t ≤ V a * exp (-μ * (t - a))` for all `t ≥ a`. -/
theorem le_mul_exp_of_right_deriv_neg_mul_Ici {V : ℝ → ℝ} {a μ : ℝ}
    (hcont : ContinuousOn V (Set.Ici a))
    (hderiv : ∀ t ∈ Set.Ici a, ∃ V', HasDerivWithinAt V V' (Set.Ici t) t ∧ V' ≤ -μ * V t) :
    ∀ t ∈ Set.Ici a, V t ≤ V a * Real.exp (-μ * (t - a)) := by
  intro t ht
  have hall : ∀ s : ℝ, ∃ V' : ℝ,
      s ∈ Set.Ico a t → HasDerivWithinAt V V' (Set.Ici s) s ∧ V' ≤ (-μ) * V s + 0 := fun s ↦ by
    by_cases hs : s ∈ Set.Ico a t
    · obtain ⟨V', h1, h2⟩ := hderiv s hs.1
      exact ⟨V', fun _ ↦ ⟨h1, by linarith⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose f' hf' using hall
  have hle := le_gronwallBound_of_liminf_deriv_right_le (hcont.mono fun _ hs ↦ hs.1)
    (fun s hs _ hr ↦ (hf' s hs).1.liminf_right_slope_le hr) le_rfl
    (fun s hs ↦ (hf' s hs).2) t ⟨ht, le_rfl⟩
  rwa [gronwallBound_ε0] at hle

/-- Finite-time entrance estimate on `[0, ∞)`: if `0 < μ`, `0 < R`, `V` is continuous on `[0, ∞)`,
and `V` has right derivative `V' ≤ 2 * R - μ * V t` everywhere on `[0, ∞)`, then
`V t ≤ 4 * R / μ` for all `t ≥ max 0 ((V 0 - 4 * R / μ) / (2 * R))`. -/
theorem le_of_right_deriv_affine_after_time {V : ℝ → ℝ} {R μ : ℝ} (hμ : 0 < μ) (hR : 0 < R)
    (hcont : ContinuousOn V (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      ∃ V', HasDerivWithinAt V V' (Set.Ici t) t ∧ V' ≤ 2 * R - μ * V t) :
    ∀ t : ℝ, max 0 ((V 0 - 4 * R / μ) / (2 * R)) ≤ t → V t ≤ 4 * R / μ := by
  intro t ht
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have ht_lin : (V 0 - 4 * R / μ) / (2 * R) ≤ t := (le_max_right _ _).trans ht
  have haff := le_affine_exp_of_right_deriv_Ici hμ hcont hderiv t ht0
  rw [sub_zero] at haff
  have h2R_pos : 0 < 2 * R := by linarith
  have h1 : V 0 - 4 * R / μ ≤ t * (2 * R) := (div_le_iff₀ h2R_pos).mp ht_lin
  have h2 : (2 * R / μ) * (μ * t + 1) = t * (2 * R) + 2 * R / μ := by field_simp [hμ.ne']
  have h4 : 4 * R / μ = 2 * (2 * R / μ) := by ring
  have h3 : V 0 - 2 * R / μ ≤ (2 * R / μ) * Real.exp (μ * t) := by
    have hexp_ge := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (μ * t))
      (show 0 ≤ 2 * R / μ by positivity)
    linarith
  have h5 : (V 0 - 2 * R / μ) * Real.exp (-μ * t) ≤ 2 * R / μ := by
    have hmul := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-μ * t)).le
    have hcancel : Real.exp (μ * t) * Real.exp (-μ * t) = 1 := by rw [← Real.exp_add]; simp
    rw [mul_assoc, hcancel, mul_one] at hmul
    exact hmul
  have h6 : V 0 * Real.exp (-μ * t) + 2 * R / μ * (1 - Real.exp (-μ * t)) =
      2 * R / μ + (V 0 - 2 * R / μ) * Real.exp (-μ * t) := by ring
  linarith

end GronwallComparison

end Papers.arxiv_2404_18488
