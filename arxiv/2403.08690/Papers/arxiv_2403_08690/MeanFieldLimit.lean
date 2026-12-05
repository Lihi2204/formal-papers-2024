module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Chiara Segala, and Giuseppe
Visconti, "Controllability of continuous networks and a kernel-based learning approximation",
arXiv:2403.08690 (v1), https://arxiv.org/abs/2403.08690v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2403_08690/README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2403_08690.Preliminaries
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical

import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Mean-Field Neural Networks, Characteristic Flows, and `W₁` Stability

Formalizes Subsection 2.2 of Michael Herty, Chiara Segala, and Giuseppe Visconti,
*Controllability of continuous networks and a kernel-based learning approximation*
(`arXiv:2403.08690v1`, `Sections/Preliminaries.tex`, lines 54–81), in Lean with standard axioms:

- **Mean-field loss and empirical consistency**: `Dynamics.meanFieldPotentialLoss` and
  `Dynamics.meanFieldLoss` with exact single-target empirical consistency
  (`Dynamics.meanFieldLoss_dirac_empiricalMeasureOfFintype`,
  `Dynamics.meanFieldLoss_empiricalMeasureOfFintype_const`,
  `Dynamics.meanFieldLoss_dirac_smul_sum_dirac`).
- **Characteristic flow, uniqueness, and distributional transport PDE**:
  `Dynamics.neuralCharFlow` constructed via `Set.IccExtend` and `ODE.nonautonomousFlow`, Cauchy
  uniqueness `Dynamics.IsNeuralODESolOn.eq_neuralCharFlow` on `[0, T]`, spatial Lipschitz bound
  `Dynamics.lipschitzWith_neuralCharFlow`, and distributional continuity-equation satisfaction
  `Dynamics.isContinuityEquation_map_neuralCharFlow` (`TauCeti.IsContinuityEquation`).
- **`1`-Wasserstein stability and `M → ∞` mean-field limit**: continuous dependence on `(w, b)`
  and `μ₀` (`Dynamics.wassersteinEDist_one_map_neuralCharFlow_param_perturbation_le`),
  quantitative empirical-measure `W₁` stability
  (`Dynamics.wassersteinEDist_one_empiricalMeasure_neuralODESol_le`),
  deterministic and almost-sure i.i.d. `W₁` convergence
  (`Dynamics.tendsto_wassersteinEDist_one_empiricalMeasure_neuralODESol`,
  `Dynamics.tendsto_wassersteinEDist_one_empiricalMeasure_neuralCharFlow_ae`), and a concrete
  two-dimensional two-particle sanity check
  (`Dynamics.sigmoid_twoDim_meanField_continuityEquation_witness`).

## Main declarations

- `Dynamics.meanFieldPotentialLoss`, `Dynamics.meanFieldLoss`,
  `Dynamics.meanFieldLoss_dirac_empiricalMeasureOfFintype`,
  `Dynamics.meanFieldLoss_empiricalMeasureOfFintype_const`,
  `Dynamics.meanFieldLoss_dirac_smul_sum_dirac`.
- `Dynamics.weightOpNormSup`, `Dynamics.biasActNormSup`, `Dynamics.neuralCharFlow`,
  `Dynamics.neuralCharFlow_eq_nonautonomousFlow`, `Dynamics.hasDerivAt_neuralCharFlow_of_mem_Ioo`,
  `Dynamics.isNeuralODESolOn_neuralCharFlow`, `Dynamics.IsNeuralODESolOn.eq_neuralCharFlow`,
  `Dynamics.lipschitzWith_neuralCharFlow`, `Dynamics.isProbabilityMeasure_map_neuralCharFlow`,
  `Dynamics.integrable_norm_map_neuralCharFlow`,
  `Dynamics.isContinuityEquation_map_neuralCharFlow`.
- `Dynamics.wassersteinEDist_one_map_neuralCharFlow_le`,
  `Dynamics.wassersteinEDist_one_map_neuralCharFlow_perturbation_le`,
  `Dynamics.wassersteinEDist_one_map_neuralCharFlow_param_perturbation_le`,
  `Dynamics.empiricalMeasure_neuralODESol_eq_map_neuralCharFlow`,
  `Dynamics.wassersteinEDist_one_empiricalMeasure_neuralODESol_le`,
  `Dynamics.tendsto_wassersteinEDist_one_empiricalMeasure_neuralODESol`,
  `Dynamics.tendsto_wassersteinEDist_one_empiricalMeasure_neuralCharFlow_ae`,
  `Dynamics.sigmoid_twoDim_meanField_continuityEquation_witness`.

## Source correspondence

- `Sections/Preliminaries.tex`:
  - `\label{subsec:mf_nn}`, `\eqref{eq:meso}`, `(A1)`, `(A2)`, `\eqref{eq:lossMeso}`,
    `\eqref{eq:lossMF}` (and single-target specialization in `Sections/Results.tex`):
    `Dynamics.meanFieldPotentialLoss`, `Dynamics.meanFieldLoss`,
    `Dynamics.meanFieldLoss_dirac_empiricalMeasureOfFintype`, `Dynamics.neuralCharFlow`,
    `Dynamics.isContinuityEquation_map_neuralCharFlow`,
    `Dynamics.wassersteinEDist_one_map_neuralCharFlow_param_perturbation_le`,
    `Dynamics.wassersteinEDist_one_empiricalMeasure_neuralODESol_le`.

## Formalization notes

- **Formalization note on `(A1)`–`(A2)` (`Preliminaries.tex`, lines 63–67)**:
  Assumptions `(A1)`–`(A2)` write `σ ∈ C^{0,1}(ℝ^d)` and `|σ(x)| ≤ C` on `ℝ^d` by identifying the
  scalar activation `σ : ℝ → ℝ` with `Dynamics.coordActivation σ`. Global characteristic flow
  existence, distributional transport `TauCeti.IsContinuityEquation`, and `W₁` stability on
  `𝒫₁(ℝ^d)` hold under scalar Lipschitz continuity of `σ` and continuity of `(w, b)` on `[0, T]`,
  without requiring `(A2)` or Lipschitz regularity in time.
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_08690

namespace Dynamics

/-! ### Mean-Field Neural Networks, Characteristic Flow & `W₁` Stability -/

section MeanFieldLoss

variable {d : ℕ}

/-- Mean-field potential loss `x ↦ ∫ y, ℓ (x - y) ∂ν` against a target distribution `ν` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def meanFieldPotentialLoss (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, ℓ (x - y) ∂ν

/-- Definitional unfolding of `Dynamics.meanFieldPotentialLoss`. -/
theorem meanFieldPotentialLoss_def (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    meanFieldPotentialLoss ℓ ν x = ∫ y, ℓ (x - y) ∂ν := by rfl

@[simp, grind =]
theorem meanFieldPotentialLoss_dirac (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y₀ x : EuclideanSpace ℝ (Fin d)) :
    meanFieldPotentialLoss ℓ (Measure.dirac y₀) x = ℓ (x - y₀) := by simp [meanFieldPotentialLoss]

/-- Nonnegativity of `Dynamics.meanFieldPotentialLoss` when `ℓ` is pointwise nonnegative. -/
theorem meanFieldPotentialLoss_nonneg {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : ∀ z, 0 ≤ ℓ z)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ meanFieldPotentialLoss ℓ ν x := integral_nonneg fun y ↦ hℓ (x - y)

/-- Mean-field terminal training objective `∫ x, meanFieldPotentialLoss ℓ ν x ∂μT`. -/
noncomputable def meanFieldLoss (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν μT : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ x, meanFieldPotentialLoss ℓ ν x ∂μT

/-- Definitional unfolding of `Dynamics.meanFieldLoss`. -/
theorem meanFieldLoss_def (ℓ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν μT : Measure (EuclideanSpace ℝ (Fin d))) :
    meanFieldLoss ℓ ν μT = ∫ x, meanFieldPotentialLoss ℓ ν x ∂μT := by rfl

/-- Nonnegativity of `Dynamics.meanFieldLoss` when `ℓ` is pointwise nonnegative. -/
theorem meanFieldLoss_nonneg {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : ∀ z, 0 ≤ ℓ z)
    (ν μT : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ meanFieldLoss ℓ ν μT := integral_nonneg fun x ↦ meanFieldPotentialLoss_nonneg hℓ ν x

/-- **Microscopic-to-mean-field loss consistency (Dirac target & `empiricalMeasureOfFintype`)**:
when all `M` targets coincide at `y₀` and `μT` is the empirical measure
`TauCeti.Probability.empiricalMeasureOfFintype xT`, `Dynamics.meanFieldLoss` equals
`Dynamics.microTrainingLoss`. -/
theorem meanFieldLoss_dirac_empiricalMeasureOfFintype {M : ℕ} [NeZero M]
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (xT : Fin M → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    meanFieldLoss ℓ (Measure.dirac y₀)
      (TauCeti.Probability.empiricalMeasureOfFintype xT : Measure (EuclideanSpace ℝ (Fin d))) =
      microTrainingLoss ℓ xT (fun _ ↦ y₀) := by
  rw [meanFieldLoss_def]; simp only [meanFieldPotentialLoss_dirac]
  rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp [microTrainingLoss_def]

/-- **Microscopic-to-mean-field loss consistency (constant empirical target)**:
when both the target distribution and the terminal particle distribution are given by
`TauCeti.Probability.empiricalMeasureOfFintype` with constant target `fun _ ↦ y₀`,
`Dynamics.meanFieldLoss` equals `Dynamics.microTrainingLoss`. -/
theorem meanFieldLoss_empiricalMeasureOfFintype_const {M : ℕ} [NeZero M]
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (xT : Fin M → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    meanFieldLoss ℓ
      (TauCeti.Probability.empiricalMeasureOfFintype (fun _ : Fin M ↦ y₀) :
        Measure (EuclideanSpace ℝ (Fin d)))
      (TauCeti.Probability.empiricalMeasureOfFintype xT : Measure (EuclideanSpace ℝ (Fin d))) =
      microTrainingLoss ℓ xT (fun _ ↦ y₀) := by
  have hconst : (TauCeti.Probability.empiricalMeasureOfFintype (fun _ : Fin M ↦ y₀) :
      Measure (EuclideanSpace ℝ (Fin d))) = Measure.dirac y₀ := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne M)) (ENNReal.natCast_ne_top M),
      one_smul]
  rw [hconst, meanFieldLoss_dirac_empiricalMeasureOfFintype]

/-- **Microscopic-to-mean-field loss consistency (explicit normalized Dirac sum)**:
`Dynamics.meanFieldLoss` against `Measure.dirac y₀` and `(M : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (xT i)`
equals `Dynamics.microTrainingLoss`. -/
theorem meanFieldLoss_dirac_smul_sum_dirac {M : ℕ} [NeZero M]
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (xT : Fin M → EuclideanSpace ℝ (Fin d))
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    meanFieldLoss ℓ (Measure.dirac y₀) ((M : ℝ≥0∞)⁻¹ • ∑ i : Fin M, Measure.dirac (xT i)) =
      microTrainingLoss ℓ xT (fun _ ↦ y₀) := by
  have hsum : ((M : ℝ≥0∞)⁻¹ • ∑ i : Fin M, Measure.dirac (xT i)) =
      (TauCeti.Probability.empiricalMeasureOfFintype xT : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin, Finset.smul_sum]
  rw [hsum, meanFieldLoss_dirac_empiricalMeasureOfFintype]

end MeanFieldLoss

section CharacteristicFlow

private theorem continuous_toEuclideanCLM {d : ℕ} :
    Continuous (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) := by
  have heq :
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) :
        Matrix (Fin d) (Fin d) ℝ →
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin d)).trans
        LinearMap.toContinuousLinearMap).toContinuousLinearEquiv := rfl
  rw [heq]
  exact ContinuousLinearEquiv.continuous _

private theorem iccExtend_domRestrict_of_mem {α : Type*} {T : ℝ} (hT : 0 ≤ T) (f : ℝ → α)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Set.IccExtend hT ((Set.Icc 0 T).domRestrict f) t = f t := by
  rw [Set.IccExtend_of_mem hT _ ht, Set.domRestrict_apply]

section NormBounds

variable {σ : ℝ → ℝ} {Lσ : ℝ≥0} {d : ℕ} {w : ℝ → Matrix (Fin d) (Fin d) ℝ}
  {b : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}

/-- Supremum on `[0, T]` (`0 ≤ T`) of the Euclidean operator norm of `w(t)`, governing spatial
Lipschitz and Grönwall stability bounds of `Dynamics.neuralCharFlow`. -/
noncomputable def weightOpNormSup (_hT : 0 ≤ T) (_hw : ContinuousOn w (Set.Icc 0 T)) : ℝ≥0 :=
  sSup ((fun s ↦ ‖(Matrix.toEuclideanLin (w s)).toContinuousLinearMap‖₊) '' Set.Icc 0 T)

/-- Definitional unfolding of `Dynamics.weightOpNormSup`. -/
theorem weightOpNormSup_def (hT : 0 ≤ T) (hw : ContinuousOn w (Set.Icc 0 T)) :
    weightOpNormSup hT hw =
      sSup ((fun s ↦ ‖(Matrix.toEuclideanLin (w s)).toContinuousLinearMap‖₊) '' Set.Icc 0 T) := by
  rfl

private theorem bddAbove_image_opNNNorm (hw : ContinuousOn w (Set.Icc 0 T)) :
    BddAbove ((fun s ↦ ‖(Matrix.toEuclideanLin (w s)).toContinuousLinearMap‖₊) '' Set.Icc 0 T) :=
  (isCompact_Icc.image_of_continuousOn
    (continuous_nnNorm.comp_continuousOn (continuous_toEuclideanCLM.comp_continuousOn hw))).bddAbove

/-- At every `t ∈ [0, T]`, the Euclidean operator norm of `w t` is bounded by
`Dynamics.weightOpNormSup`. -/
theorem le_weightOpNormSup (hT : 0 ≤ T) (hw : ContinuousOn w (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖(Matrix.toEuclideanLin (w t)).toContinuousLinearMap‖₊ ≤ weightOpNormSup hT hw :=
  le_csSup (bddAbove_image_opNNNorm hw) ⟨t, ht, rfl⟩

/-- Least-upper-bound property of `Dynamics.weightOpNormSup`. -/
theorem weightOpNormSup_le (hT : 0 ≤ T) (hw : ContinuousOn w (Set.Icc 0 T)) {C : ℝ≥0}
    (hC : ∀ t ∈ Set.Icc 0 T, ‖(Matrix.toEuclideanLin (w t)).toContinuousLinearMap‖₊ ≤ C) :
    weightOpNormSup hT hw ≤ C :=
  csSup_le ((Set.nonempty_Icc.mpr hT).image _) <| by rintro _ ⟨t, ht, rfl⟩; exact hC t ht

/-- Supremum on `[0, T]` (`0 ≤ T`) of `‖coordActivation σ (b s)‖₊`, bounding the velocity field
along the origin for `Dynamics.neuralCharFlow`. -/
noncomputable def biasActNormSup (_hσ : LipschitzWith Lσ σ) (_hT : 0 ≤ T)
    (_hb : ContinuousOn b (Set.Icc 0 T)) : ℝ≥0 :=
  sSup ((fun s ↦ ‖coordActivation σ (b s)‖₊) '' Set.Icc 0 T)

/-- Definitional unfolding of `Dynamics.biasActNormSup`. -/
theorem biasActNormSup_def (hσ : LipschitzWith Lσ σ) (hT : 0 ≤ T)
    (hb : ContinuousOn b (Set.Icc 0 T)) :
    biasActNormSup hσ hT hb = sSup ((fun s ↦ ‖coordActivation σ (b s)‖₊) '' Set.Icc 0 T) := by rfl

private theorem bddAbove_image_biasActNNNorm (hσ : LipschitzWith Lσ σ)
    (hb : ContinuousOn b (Set.Icc 0 T)) :
    BddAbove ((fun s ↦ ‖coordActivation σ (b s)‖₊) '' Set.Icc 0 T) :=
  (isCompact_Icc.image_of_continuousOn (continuous_nnNorm.comp_continuousOn
    ((continuous_coordActivation hσ.continuous).comp_continuousOn hb))).bddAbove

/-- At every `t ∈ [0, T]`, `‖coordActivation σ (b t)‖₊` is bounded by `Dynamics.biasActNormSup`. -/
theorem le_biasActNormSup (hσ : LipschitzWith Lσ σ) (hT : 0 ≤ T)
    (hb : ContinuousOn b (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖coordActivation σ (b t)‖₊ ≤ biasActNormSup hσ hT hb :=
  le_csSup (bddAbove_image_biasActNNNorm hσ hb) ⟨t, ht, rfl⟩

/-- Least-upper-bound property of `Dynamics.biasActNormSup`. -/
theorem biasActNormSup_le (hσ : LipschitzWith Lσ σ) (hT : 0 ≤ T)
    (hb : ContinuousOn b (Set.Icc 0 T)) {C : ℝ≥0}
    (hC : ∀ t ∈ Set.Icc 0 T, ‖coordActivation σ (b t)‖₊ ≤ C) :
    biasActNormSup hσ hT hb ≤ C :=
  csSup_le ((Set.nonempty_Icc.mpr hT).image _) <| by rintro _ ⟨t, ht, rfl⟩; exact hC t ht

private theorem continuous_uncurry_neuralODEField_iccExtend (hσ : LipschitzWith Lσ σ) (hT : 0 ≤ T)
    (hw : ContinuousOn w (Set.Icc 0 T)) (hb : ContinuousOn b (Set.Icc 0 T)) :
    Continuous (uncurry (neuralODEField σ (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w))
      (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b)))) := by
  have hw_ext := (continuousOn_iff_continuous_domRestrict.mp hw).Icc_extend' (h := hT)
  have hb_ext := (continuousOn_iff_continuous_domRestrict.mp hb).Icc_extend' (h := hT)
  have hlin : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Matrix.toEuclideanLin (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w) p.1) p.2 :=
    (Matrix.continuous_uncurry_toEuclideanCLM.comp (hw_ext.prodMap continuous_id)).congr fun _ ↦ rfl
  exact ((continuous_coordActivation hσ.continuous).comp
    (hlin.add (hb_ext.comp continuous_fst))).congr fun _ ↦ (neuralODEField_def _ _ _ _ _).symm

private theorem lipschitzWith_neuralODEField_iccExtend (hσ : LipschitzWith Lσ σ) (hT : 0 ≤ T)
    (hw : ContinuousOn w (Set.Icc 0 T)) (b_ext : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    LipschitzWith (Lσ * weightOpNormSup hT hw)
      (neuralODEField σ (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w)) b_ext t) := by
  rw [show neuralODEField σ (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w)) b_ext t =
    fun x ↦ coordActivation σ
      (Matrix.toEuclideanLin (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w) t) x + b_ext t) from
    funext fun x ↦ neuralODEField_def _ _ _ _ x]
  refine (lipschitzWith_coordActivation hσ).comp (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
  have hle : ‖(Matrix.toEuclideanLin
      (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w) t)).toContinuousLinearMap‖ ≤
      (weightOpNormSup hT hw : ℝ) := by
    exact_mod_cast le_weightOpNormSup hT hw (Set.projIcc 0 T hT t).2
  exact ((Matrix.toEuclideanLin
    (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w) t)).toContinuousLinearMap.le_opNorm
    (x - y)).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

private theorem norm_zero_neuralODEField_iccExtend_le (hσ : LipschitzWith Lσ σ) (hT : 0 ≤ T)
    (w_ext : ℝ → Matrix (Fin d) (Fin d) ℝ) (hb : ContinuousOn b (Set.Icc 0 T)) (t : ℝ) :
    ‖neuralODEField σ w_ext (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b)) t 0‖ ≤
      (biasActNormSup hσ hT hb : ℝ) := by
  have h0 : neuralODEField σ w_ext (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b)) t 0 =
      coordActivation σ (b (Set.projIcc 0 T hT t)) := by
    simp [neuralODEField_def, Set.IccExtend]
  rw [h0]; exact_mod_cast le_biasActNormSup hσ hT hb (Set.projIcc 0 T hT t).2

private theorem exists_norm_zero_neuralODEField_iccExtend (hσ : LipschitzWith Lσ σ) (hT : 0 ≤ T)
    (w_ext : ℝ → Matrix (Fin d) (Fin d) ℝ) (hb : ContinuousOn b (Set.Icc 0 T)) :
    ∃ M, ∀ t, ‖neuralODEField σ w_ext (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b)) t 0‖ ≤ M :=
  ⟨biasActNormSup hσ hT hb, norm_zero_neuralODEField_iccExtend_le hσ hT w_ext hb⟩

end NormBounds

section SingleFlow

variable {σ : ℝ → ℝ} {Lσ : ℝ≥0} {d : ℕ} {w : ℝ → Matrix (Fin d) (Fin d) ℝ}
  {b : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}

/-- **Characteristic flow of the neural ODE / mean-field transport equation on `[0, T]`**:
constructed via `Set.IccExtend` and `ODE.nonautonomousFlow` under scalar Lipschitz continuity of
`σ` and continuity of `(w, b)` on `[0, T]`. -/
noncomputable def neuralCharFlow (hσ : LipschitzWith Lσ σ) (hT : 0 ≤ T)
    (hw : ContinuousOn w (Set.Icc 0 T)) (hb : ContinuousOn b (Set.Icc 0 T))
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  ODE.nonautonomousFlow
    (neuralODEField σ (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w))
      (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b)))
    (continuous_uncurry_neuralODEField_iccExtend hσ hT hw hb)
    (lipschitzWith_neuralODEField_iccExtend hσ hT hw _)
    (exists_norm_zero_neuralODEField_iccExtend hσ hT _ hb) 0 t x₀

section FixedFlow

variable (hσ : LipschitzWith Lσ σ) (hT : 0 ≤ T)
  (hw : ContinuousOn w (Set.Icc 0 T)) (hb : ContinuousOn b (Set.Icc 0 T))

/-- Agreement of `Dynamics.neuralCharFlow` with `ODE.nonautonomousFlow` for any valid regularity
and boundedness witnesses on the `Set.IccExtend`-ed velocity field. -/
theorem neuralCharFlow_eq_nonautonomousFlow {L' : ℝ≥0}
    (hv_cont : Continuous (uncurry (neuralODEField σ
      (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w))
      (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b)))))
    (hv_lip : ∀ t, LipschitzWith L' (neuralODEField σ
      (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w))
      (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b)) t))
    (hv_bound : ∃ M, ∀ t, ‖neuralODEField σ
      (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w))
      (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b)) t 0‖ ≤ M)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    neuralCharFlow hσ hT hw hb x₀ t =
      ODE.nonautonomousFlow _ hv_cont hv_lip hv_bound 0 t x₀ := by
  unfold neuralCharFlow
  rw [ODE.nonautonomousFlow_congr _ _ _ _ hv_cont hv_lip hv_bound]

private theorem neuralCharFlow_time_eq (t : ℝ) :
    (fun x ↦ neuralCharFlow hσ hT hw hb x t) =
      ODE.nonautonomousFlow
        (neuralODEField σ
          (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w))
          (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b)))
        (continuous_uncurry_neuralODEField_iccExtend hσ hT hw hb)
        (lipschitzWith_neuralODEField_iccExtend hσ hT hw _)
        (exists_norm_zero_neuralODEField_iccExtend hσ hT _ hb) 0 t := rfl

/-- Integral equation satisfied by `Dynamics.neuralCharFlow` for all `t : ℝ`. -/
theorem neuralCharFlow_eq_integral (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    neuralCharFlow hσ hT hw hb x₀ t =
      x₀ + ∫ s in (0 : ℝ)..t,
        neuralODEField σ
          (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w))
          (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b))
          s (neuralCharFlow hσ hT hw hb x₀ s) :=
  ODE.nonautonomousFlow_eq_integral _ _ _ _ 0 t x₀

@[simp, grind =]
theorem neuralCharFlow_zero (x₀ : EuclideanSpace ℝ (Fin d)) :
    neuralCharFlow hσ hT hw hb x₀ 0 = x₀ := by
  unfold neuralCharFlow
  exact ODE.nonautonomousFlow_self _ _ _ _ 0 x₀

/-- Joint continuity of `Dynamics.neuralCharFlow` in `(x₀, t)`. -/
theorem continuous_uncurry_neuralCharFlow :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ neuralCharFlow hσ hT hw hb p.1 p.2 :=
  (ODE.continuous_nonautonomousFlow _ _ _ _).comp
    ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)

/-- Continuity in time `t` of `Dynamics.neuralCharFlow`. -/
theorem continuous_neuralCharFlow_right (x₀ : EuclideanSpace ℝ (Fin d)) :
    Continuous (neuralCharFlow hσ hT hw hb x₀) :=
  ODE.continuous_nonautonomousFlow_right _ _ _ _ 0 x₀

/-- At every time `t : ℝ`, `Dynamics.neuralCharFlow` has derivative given by the
`Set.IccExtend`-ed velocity field. -/
theorem hasDerivAt_neuralCharFlow_iccExtend (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (neuralCharFlow hσ hT hw hb x₀)
      (neuralODEField σ
        (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w))
        (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b))
        t (neuralCharFlow hσ hT hw hb x₀ t)) t :=
  ODE.hasDerivAt_nonautonomousFlow _ _ _ _ 0 t x₀

/-- At every `t ∈ [0, T]`, `Dynamics.neuralCharFlow` satisfies `HasDerivAt` with velocity
`neuralODEField σ w b t`. -/
theorem hasDerivAt_neuralCharFlow_of_mem_Icc (x₀ : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (neuralCharFlow hσ hT hw hb x₀)
      (neuralODEField σ w b t (neuralCharFlow hσ hT hw hb x₀ t)) t := by
  simpa only [neuralODEField_def, iccExtend_domRestrict_of_mem hT w ht,
    iccExtend_domRestrict_of_mem hT b ht] using
    hasDerivAt_neuralCharFlow_iccExtend hσ hT hw hb x₀ t

/-- At every interior time `t ∈ (0, T)`, `Dynamics.neuralCharFlow` satisfies `HasDerivAt` with
velocity `neuralODEField σ w b t`. -/
theorem hasDerivAt_neuralCharFlow_of_mem_Ioo (x₀ : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (neuralCharFlow hσ hT hw hb x₀)
      (neuralODEField σ w b t (neuralCharFlow hσ hT hw hb x₀ t)) t :=
  hasDerivAt_neuralCharFlow_of_mem_Icc hσ hT hw hb x₀ (Set.Ioo_subset_Icc_self ht)

/-- Every trajectory `t ↦ neuralCharFlow hσ hT hw hb x₀ t` solves `Dynamics.IsNeuralODESolOn` on
`[0, T]`. -/
theorem isNeuralODESolOn_neuralCharFlow (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsNeuralODESolOn σ w b 0 T x₀ (neuralCharFlow hσ hT hw hb x₀) := by
  rw [isNeuralODESolOn_iff]
  have hv_cont : Continuous fun s ↦
      neuralODEField σ
        (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w))
        (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b))
        s (neuralCharFlow hσ hT hw hb x₀ s) :=
    ((continuous_uncurry_neuralODEField_iccExtend hσ hT hw hb).comp
      (continuous_id.prodMk (continuous_neuralCharFlow_right hσ hT hw hb x₀))).congr
      fun _ ↦ rfl
  have hf_contOn : ContinuousOn
      (fun s ↦ neuralODEField σ w b s (neuralCharFlow hσ hT hw hb x₀ s)) (Set.Icc 0 T) :=
    hv_cont.continuousOn.congr fun s hs ↦ by
      simp only [neuralODEField_def, iccExtend_domRestrict_of_mem hT w hs,
        iccExtend_domRestrict_of_mem hT b hs]
  refine ⟨(continuous_neuralCharFlow_right hσ hT hw hb x₀).continuousOn,
    hf_contOn.integrableOn_Icc, fun t ht ↦ ?_⟩
  rw [neuralCharFlow_eq_integral hσ hT hw hb x₀ t]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  simp only [neuralODEField_def, iccExtend_domRestrict_of_mem hT w hsT,
    iccExtend_domRestrict_of_mem hT b hsT]

/-- **Uniqueness of Carathéodory / integral neural ODE solutions on `[0, T]`**: every solution
satisfying `Dynamics.IsNeuralODESolOn σ w b 0 T x₀ x` agrees with `Dynamics.neuralCharFlow` on
`[0, T]`. -/
theorem IsNeuralODESolOn.eq_neuralCharFlow
    {x₀ : EuclideanSpace ℝ (Fin d)} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsNeuralODESolOn σ w b 0 T x₀ x) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    x t = neuralCharFlow hσ hT hw hb x₀ t := by
  rcases eq_or_lt_of_le hT with rfl | _hTpos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    rw [hx.init le_rfl, neuralCharFlow_zero]
  · let v := neuralODEField σ
      (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w))
      (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b))
    let x_ext := Set.IccExtend hT ((Set.Icc 0 T).domRestrict x)
    have hx_ext_cont : Continuous x_ext :=
      (continuousOn_iff_continuous_domRestrict.mp hx.continuousOn).Icc_extend'
    let F : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ v s (x_ext s)
    have hF_cont : Continuous F :=
      ((continuous_uncurry_neuralODEField_iccExtend hσ hT hw hb).comp
        (continuous_id.prodMk hx_ext_cont)).congr fun _ ↦ rfl
    let g : ℝ → EuclideanSpace ℝ (Fin d) := fun u ↦ x₀ + ∫ s in (0 : ℝ)..u, F s
    have hg_eq : Set.EqOn x g (Set.Icc 0 T) := fun u hu ↦ by
      rw [hx.eq_add_integral hu]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hu.1] at hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans hu.2⟩
      have hx_s : x_ext s = x s := iccExtend_domRestrict_of_mem hT x hsT
      simp only [F, v, neuralODEField_def, iccExtend_domRestrict_of_mem hT w hsT,
        iccExtend_domRestrict_of_mem hT b hsT, hx_s]
    have hg_deriv (u : ℝ) : HasDerivAt g (F u) u :=
      (intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 u)
        (hF_cont.stronglyMeasurableAtFilter _ _) hF_cont.continuousAt).const_add x₀
    have hx_deriv : ∀ u ∈ Set.Ico 0 T, HasDerivWithinAt x (v u (x u)) (Set.Ici u) u := by
      intro u hu
      have hu_mem : u ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self hu
      have hev : x =ᶠ[𝓝[≥] u] g := by
        filter_upwards [Icc_mem_nhdsGE hu.2] with r hr
        exact hg_eq ⟨hu.1.trans hr.1, hr.2⟩
      have hFu : F u = v u (x u) := congrArg (v u) (iccExtend_domRestrict_of_mem hT x hu_mem)
      exact ((hg_deriv u).hasDerivWithinAt.congr_of_eventuallyEq hev (hg_eq hu_mem)).congr_deriv hFu
    have hzero := dist_le_of_trajectories_ODE (v := v) (K := Lσ * weightOpNormSup hT hw)
      (a := 0) (b := T) (f := x) (g := neuralCharFlow hσ hT hw hb x₀) (δ := 0)
      (lipschitzWith_neuralODEField_iccExtend hσ hT hw _) hx.continuousOn hx_deriv
      (continuous_neuralCharFlow_right hσ hT hw hb x₀).continuousOn
      (fun u _ ↦ (hasDerivAt_neuralCharFlow_iccExtend hσ hT hw hb x₀ u).hasDerivWithinAt)
      (by rw [hx.init hT, neuralCharFlow_zero, dist_self]) t ht
    rwa [zero_mul, dist_le_zero] at hzero

/-- **Spatial Lipschitz continuity of `Dynamics.neuralCharFlow`**: for every `t : ℝ`, the state-map
`x ↦ neuralCharFlow hσ hT hw hb x t` is `exp((Lσ * weightOpNormSup hT hw) * |t|)`-Lipschitz. -/
theorem lipschitzWith_neuralCharFlow (t : ℝ) :
    LipschitzWith
      ⟨Real.exp (((Lσ * weightOpNormSup hT hw : ℝ≥0) : ℝ) * |t|), (Real.exp_pos _).le⟩
      (fun x ↦ neuralCharFlow hσ hT hw hb x t) := by
  rw [neuralCharFlow_time_eq hσ hT hw hb t]
  have h := ODE.lipschitzWith_nonautonomousFlow _
    (continuous_uncurry_neuralODEField_iccExtend hσ hT hw hb)
    (lipschitzWith_neuralODEField_iccExtend hσ hT hw _)
    (exists_norm_zero_neuralODEField_iccExtend hσ hT _ hb) 0 t
  rwa [sub_zero] at h

/-- Pointwise spatial Lipschitz distance bound for `Dynamics.neuralCharFlow`. -/
theorem dist_neuralCharFlow_le (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    dist (neuralCharFlow hσ hT hw hb x t) (neuralCharFlow hσ hT hw hb y t) ≤
      Real.exp (((Lσ * weightOpNormSup hT hw : ℝ≥0) : ℝ) * |t|) * dist x y :=
  (lipschitzWith_neuralCharFlow hσ hT hw hb t).dist_le_mul x y

/-- Under bounded-activation assumption `(A2)` (`∀ r, |σ r| ≤ C` with `0 ≤ C`), every trajectory
`Dynamics.neuralCharFlow` has displacement at most `|t| * (√d * C)`. -/
theorem dist_neuralCharFlow_self_le_of_abs_le {C : ℝ}
    (hσ_bdd : ∀ r, |σ r| ≤ C) (hC : 0 ≤ C) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    dist (neuralCharFlow hσ hT hw hb x t) x ≤ |t| * (Real.sqrt d * C) := by
  unfold neuralCharFlow
  have h := ODE.dist_nonautonomousFlow_self_le _
    (continuous_uncurry_neuralODEField_iccExtend hσ hT hw hb)
    (lipschitzWith_neuralODEField_iccExtend hσ hT hw _)
    (exists_norm_zero_neuralODEField_iccExtend hσ hT _ hb)
    (fun _s _z ↦ by
      rw [neuralODEField_def]
      exact norm_coordActivation_le_of_abs_le hσ_bdd hC _) 0 t x
  rwa [sub_zero] at h

end FixedFlow

private theorem gronwallBound_zero_le_mul_exp {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (x : ℝ) :
    gronwallBound 0 K ε x ≤ ε * x * Real.exp (K * x) := by
  by_cases hK0 : K = 0
  · subst hK0; rw [congrFun (gronwallBound_K0 0 ε) x]; simp
  · rw [congrFun (gronwallBound_of_K_ne_0 hK0) x, zero_mul, zero_add]
    have hexp_bound : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have h1 := Real.add_one_le_exp (-(K * x))
      rw [Real.exp_neg] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * x)).le
      rw [inv_mul_cancel₀ (Real.exp_pos (K * x)).ne'] at h2
      linarith
    calc
      ε / K * (Real.exp (K * x) - 1)
          ≤ ε / K * (K * x * Real.exp (K * x)) :=
            mul_le_mul_of_nonneg_left hexp_bound (div_nonneg hε hK)
      _ = ε * x * Real.exp (K * x) := by field_simp

section MeasureAndEmpirical

variable (hσ : LipschitzWith Lσ σ) (hT : 0 ≤ T)
  (hw : ContinuousOn w (Set.Icc 0 T)) (hb : ContinuousOn b (Set.Icc 0 T))

private theorem norm_neuralCharFlow_le (x : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    ‖neuralCharFlow hσ hT hw hb x s‖ ≤
      Real.exp (((Lσ * weightOpNormSup hT hw : ℝ≥0) : ℝ) * T) *
        (‖x‖ + (biasActNormSup hσ hT hb : ℝ) * T) := by
  set L : ℝ := ((Lσ * weightOpNormSup hT hw : ℝ≥0) : ℝ)
  have hL : 0 ≤ L := NNReal.coe_nonneg _
  let v := neuralODEField σ
    (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w))
    (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b))
  have happrox := dist_le_of_approx_trajectories_ODE (v := v)
    (K := Lσ * weightOpNormSup hT hw) (a := 0) (b := T)
    (f := neuralCharFlow hσ hT hw hb x) (g := fun _ ↦ 0)
    (f' := fun r ↦ v r (neuralCharFlow hσ hT hw hb x r)) (g' := fun _ ↦ 0)
    (εf := 0) (εg := biasActNormSup hσ hT hb) (δ := ‖x‖)
    (lipschitzWith_neuralODEField_iccExtend hσ hT hw _)
    (continuous_neuralCharFlow_right hσ hT hw hb x).continuousOn
    (fun r _ ↦ (hasDerivAt_neuralCharFlow_iccExtend hσ hT hw hb x r).hasDerivWithinAt)
    (fun _ _ ↦ by simp) continuousOn_const (fun r _ ↦ hasDerivWithinAt_const r _ 0)
    (fun r _ ↦ by
      simpa only [dist_zero_left] using norm_zero_neuralODEField_iccExtend_le hσ hT _ hb r)
    (by simp) s hs
  rw [dist_zero_right, zero_add, sub_zero] at happrox
  have hmono : gronwallBound ‖x‖ L (biasActNormSup hσ hT hb) s ≤
      gronwallBound ‖x‖ L (biasActNormSup hσ hT hb) T :=
    gronwallBound_mono (norm_nonneg x) (NNReal.coe_nonneg _) hL hs.2
  have hsplit : gronwallBound ‖x‖ L (biasActNormSup hσ hT hb) T =
      ‖x‖ * Real.exp (L * T) + gronwallBound 0 L (biasActNormSup hσ hT hb) T := by
    by_cases hL0 : L = 0
    · rw [hL0, congrFun (gronwallBound_K0 ‖x‖ _) T, congrFun (gronwallBound_K0 0 _) T]; simp
    · rw [congrFun (gronwallBound_of_K_ne_0 hL0) T, congrFun (gronwallBound_of_K_ne_0 hL0) T]; ring
  have hgb := gronwallBound_zero_le_mul_exp hL (NNReal.coe_nonneg (biasActNormSup hσ hT hb)) T
  linarith

/-- Pushing forward a probability measure `μ₀` along `Dynamics.neuralCharFlow` preserves
`IsProbabilityMeasure`. -/
theorem isProbabilityMeasure_map_neuralCharFlow
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀] (t : ℝ) :
    IsProbabilityMeasure (μ₀.map (fun x ↦ neuralCharFlow hσ hT hw hb x t)) :=
  (Measure.isProbabilityMeasure_map_iff
    (lipschitzWith_neuralCharFlow hσ hT hw hb t).continuous.aemeasurable).mpr inferInstance

/-- Pushing forward a finite measure `μ₀` with finite first moment (`Integrable norm μ₀`, in
particular any `μ₀ ∈ 𝒫₁(ℝ^d)`) along `Dynamics.neuralCharFlow` preserves finite first moment. -/
theorem integrable_norm_map_neuralCharFlow
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀]
    (hμ₀ : Integrable norm μ₀) (t : ℝ) :
    Integrable norm (μ₀.map (fun x ↦ neuralCharFlow hσ hT hw hb x t)) := by
  have hmeas : Measurable fun x ↦ neuralCharFlow hσ hT hw hb x t :=
    (lipschitzWith_neuralCharFlow hσ hT hw hb t).continuous.measurable
  rw [integrable_map_measure continuous_norm.aestronglyMeasurable hmeas.aemeasurable]
  set K : ℝ := Real.exp (((Lσ * weightOpNormSup hT hw : ℝ≥0) : ℝ) * |t|)
  set C : ℝ := ‖neuralCharFlow hσ hT hw hb 0 t‖
  refine ((hμ₀.const_mul K).add (integrable_const C)).mono'
    ((continuous_norm.comp
      (lipschitzWith_neuralCharFlow hσ hT hw hb t).continuous).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  have hd : ‖neuralCharFlow hσ hT hw hb x t - neuralCharFlow hσ hT hw hb 0 t‖ ≤ K * ‖x‖ := by
    have h0 := dist_neuralCharFlow_le hσ hT hw hb x 0 t
    rwa [dist_eq_norm, dist_zero_right] at h0
  simp only [Function.comp_apply, Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _)]
  linarith [norm_le_norm_add_norm_sub' (neuralCharFlow hσ hT hw hb x t)
    (neuralCharFlow hσ hT hw hb 0 t)]

/-- **Distributional mean-field continuity equation (`\eqref{eq:meso}`)**: for any finite measure
`μ₀` on `EuclideanSpace ℝ (Fin d)` with finite first moment (`Integrable norm μ₀`), the pushforward
family `t ↦ μ₀.map (fun x ↦ neuralCharFlow hσ hT hw hb x t)` solves `TauCeti.IsContinuityEquation`
on `(0, T)` with velocity field
`neuralODEField σ (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w))
  (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b))`. -/
theorem isContinuityEquation_map_neuralCharFlow
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ₀]
    (hμ₀ : Integrable norm μ₀) :
    TauCeti.IsContinuityEquation
      (fun t ↦ μ₀.map (fun x ↦ neuralCharFlow hσ hT hw hb x t))
      (neuralODEField σ
        (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w))
        (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b))) 0 T := by
  let v := neuralODEField σ
    (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w))
    (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b))
  let γ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) := neuralCharFlow hσ hT hw hb
  set L : ℝ := ((Lσ * weightOpNormSup hT hw : ℝ≥0) : ℝ)
  set B₀ : ℝ := (biasActNormSup hσ hT hb : ℝ)
  have hL_nonneg : 0 ≤ L := NNReal.coe_nonneg _
  set A : ℝ := L * Real.exp (L * T)
  set B : ℝ := B₀ + L * Real.exp (L * T) * (B₀ * T)
  have hv_along (x : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
      ‖v t (γ x t)‖ ≤ A * ‖x‖ + B := by
    have hvz : ‖v t (γ x t)‖ ≤ B₀ + L * ‖γ x t‖ := by
      have h0 : ‖v t 0‖ ≤ B₀ := norm_zero_neuralODEField_iccExtend_le hσ hT _ hb t
      have hlip : ‖v t (γ x t) - v t 0‖ ≤ L * ‖γ x t‖ := by
        have h0 := (lipschitzWith_neuralODEField_iccExtend hσ hT hw
          (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b)) t).dist_le_mul (γ x t) 0
        rwa [dist_eq_norm, dist_zero_right] at h0
      linarith [norm_sub_norm_le (v t (γ x t)) (v t 0)]
    nlinarith [mul_le_mul_of_nonneg_left (norm_neuralCharFlow_le hσ hT hw hb x ht) hL_nonneg]
  have hac (x : EuclideanSpace ℝ (Fin d)) : AbsolutelyContinuousOnInterval (γ x) 0 T := by
    set Cx : ℝ≥0 := ⟨A * ‖x‖ + B, by positivity⟩
    have hlip_on : LipschitzOnWith Cx (γ x) (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT]
      refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc 0 T)
        (fun t _ ↦ (hasDerivAt_neuralCharFlow_iccExtend hσ hT hw hb x t).hasDerivWithinAt)
        fun t ht ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hv_along x ht
    exact hlip_on.absolutelyContinuousOnInterval
  have hint : ∫⁻ x, (∫⁻ t in Set.Ioo 0 T, ‖v t (γ x t)‖ₑ) ∂μ₀ < ∞ := by
    have hpt (x : EuclideanSpace ℝ (Fin d)) :
        (∫⁻ t in Set.Ioo 0 T, ‖v t (γ x t)‖ₑ) ≤
          ENNReal.ofReal T * ENNReal.ofReal (A * ‖x‖ + B) := by
      calc
        (∫⁻ t in Set.Ioo 0 T, ‖v t (γ x t)‖ₑ)
            ≤ ∫⁻ _t in Set.Ioo 0 T, ENNReal.ofReal (A * ‖x‖ + B) :=
              setLIntegral_mono measurable_const fun t ht ↦ by
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hv_along x (Set.Ioo_subset_Icc_self ht))
        _ = ENNReal.ofReal (A * ‖x‖ + B) * volume (Set.Ioo 0 T) := setLIntegral_const _ _
        _ = ENNReal.ofReal T * ENNReal.ofReal (A * ‖x‖ + B) := by
          rw [Real.volume_Ioo, sub_zero, mul_comm]
    have hfin : ∫⁻ x, ENNReal.ofReal (A * ‖x‖ + B) ∂μ₀ < ∞ :=
      (lintegral_mono fun x ↦ (Real.eNorm_eq_ofReal (by positivity)).symm.le).trans_lt
        ((hμ₀.const_mul A).add (integrable_const B)).2
    calc
      ∫⁻ x, (∫⁻ t in Set.Ioo 0 T, ‖v t (γ x t)‖ₑ) ∂μ₀
          ≤ ∫⁻ x, ENNReal.ofReal T * ENNReal.ofReal (A * ‖x‖ + B) ∂μ₀ := lintegral_mono hpt
      _ = ENNReal.ofReal T * ∫⁻ x, ENNReal.ofReal (A * ‖x‖ + B) ∂μ₀ :=
        lintegral_const_mul _
          (((continuous_norm.const_mul A).add continuous_const).measurable.ennreal_ofReal)
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  exact TauCeti.isContinuityEquation_map μ₀
    (continuous_uncurry_neuralCharFlow hσ hT hw hb).measurable
    (continuous_uncurry_neuralODEField_iccExtend hσ hT hw hb).measurable
    (ae_of_all _ hac)
    (ae_of_all _ fun x ↦ ae_of_all _ fun t _ ↦
      hasDerivAt_neuralCharFlow_iccExtend hσ hT hw hb x t) hint

/-- **Spatial `1`-Wasserstein stability** of `Dynamics.neuralCharFlow` with respect to the initial
measure `μ₀`: pushing forward two measures `μ₀, ν₀` contracts/expands `W₁` by at most
`exp((Lσ * weightOpNormSup hT hw) * |t|)`. -/
theorem wassersteinEDist_one_map_neuralCharFlow_le
    (μ₀ ν₀ : Measure (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    TauCeti.wassersteinEDist 1
        (μ₀.map (fun x ↦ neuralCharFlow hσ hT hw hb x t))
        (ν₀.map (fun x ↦ neuralCharFlow hσ hT hw hb x t)) ≤
      ENNReal.ofReal (Real.exp (((Lσ * weightOpNormSup hT hw : ℝ≥0) : ℝ) * |t|)) *
        TauCeti.wassersteinEDist 1 μ₀ ν₀ := by
  rw [neuralCharFlow_time_eq hσ hT hw hb t]
  have h := TauCeti.wassersteinEDist_map_nonautonomousFlow_le _
    (continuous_uncurry_neuralODEField_iccExtend hσ hT hw hb)
    (lipschitzWith_neuralODEField_iccExtend hσ hT hw _)
    (exists_norm_zero_neuralODEField_iccExtend hσ hT _ hb) 1 μ₀ ν₀ 0 t
  rwa [sub_zero] at h

/-- **Empirical-measure pushforward identity for microscopic neural ODEs (`\eqref{eq:micro}`)**:
for any `M` trajectories `x i` solving `Dynamics.IsNeuralODESolOn σ w b 0 T (x₀ i) (x i)`, the
empirical measure of `fun i ↦ x i t` at `t ∈ [0, T]` coincides with the pushforward of the initial
empirical measure `TauCeti.Probability.empiricalMeasureOfFintype x₀` along
`Dynamics.neuralCharFlow`. -/
theorem empiricalMeasure_neuralODESol_eq_map_neuralCharFlow {M : ℕ} [NeZero M]
    {x₀ : Fin M → EuclideanSpace ℝ (Fin d)} {x : Fin M → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin M, IsNeuralODESolOn σ w b 0 T (x₀ i) (x i)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ x i t) :
        Measure (EuclideanSpace ℝ (Fin d))) =
      (TauCeti.Probability.empiricalMeasureOfFintype x₀ : Measure (EuclideanSpace ℝ (Fin d))).map
        (fun z ↦ neuralCharFlow hσ hT hw hb z t) := by
  have hxt : (fun i ↦ x i t) = (fun z ↦ neuralCharFlow hσ hT hw hb z t) ∘ x₀ :=
    funext fun i ↦ (hx i).eq_neuralCharFlow hσ hT hw hb ht
  have hmeas := (lipschitzWith_neuralCharFlow hσ hT hw hb t).continuous.measurable
  rw [hxt, ← TauCeti.Probability.map_empiricalMeasureOfFintype hmeas,
    ProbabilityMeasure.toMeasure_map]

/-- **Quantitative `1`-Wasserstein stability between the microscopic empirical measure and the
mean-field solution (`\eqref{eq:micro}` vs. `\eqref{eq:meso}`)**: at every `t ∈ [0, T]`,
`W₁(μ^M_t, Φ_t # μ₀) ≤ exp((Lσ * weightOpNormSup hT hw) * t) * W₁(μ^M_0, μ₀)`. -/
theorem wassersteinEDist_one_empiricalMeasure_neuralODESol_le {M : ℕ} [NeZero M]
    {x₀ : Fin M → EuclideanSpace ℝ (Fin d)} {x : Fin M → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin M, IsNeuralODESolOn σ w b 0 T (x₀ i) (x i))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    TauCeti.wassersteinEDist 1
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ x i t) :
          Measure (EuclideanSpace ℝ (Fin d)))
        (μ₀.map (fun z ↦ neuralCharFlow hσ hT hw hb z t)) ≤
      ENNReal.ofReal (Real.exp (((Lσ * weightOpNormSup hT hw : ℝ≥0) : ℝ) * t)) *
        TauCeti.wassersteinEDist 1
          (TauCeti.Probability.empiricalMeasureOfFintype x₀ :
            Measure (EuclideanSpace ℝ (Fin d))) μ₀ := by
  rw [empiricalMeasure_neuralODESol_eq_map_neuralCharFlow hσ hT hw hb hx ht]
  have h := wassersteinEDist_one_map_neuralCharFlow_le hσ hT hw hb
    (TauCeti.Probability.empiricalMeasureOfFintype x₀ : Measure (EuclideanSpace ℝ (Fin d))) μ₀ t
  rwa [abs_of_nonneg ht.1] at h

/-- **Deterministic `1`-Wasserstein mean-field limit (`M → ∞`)**: whenever the initial empirical
measures of microscopic particle configurations `x₀ M` converge in `W₁` to `μ₀`, the empirical
measures of the corresponding neural ODE solutions `x M` converge in `W₁` to
`μ₀.map (fun z ↦ neuralCharFlow hσ hT hw hb z t)` at every `t ∈ [0, T]`. -/
theorem tendsto_wassersteinEDist_one_empiricalMeasure_neuralODESol
    {x₀ : ∀ M : ℕ, Fin (M + 1) → EuclideanSpace ℝ (Fin d)}
    {x : ∀ M : ℕ, Fin (M + 1) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ (M : ℕ) (i : Fin (M + 1)), IsNeuralODESolOn σ w b 0 T (x₀ M i) (x M i))
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))}
    (hinit : Tendsto (fun M : ℕ ↦ TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype (x₀ M) :
        Measure (EuclideanSpace ℝ (Fin d))) μ₀) atTop (𝓝 0))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Tendsto (fun M : ℕ ↦ TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i ↦ x M i t) :
        Measure (EuclideanSpace ℝ (Fin d)))
      (μ₀.map (fun z ↦ neuralCharFlow hσ hT hw hb z t))) atTop (𝓝 0) := by
  set K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (((Lσ * weightOpNormSup hT hw : ℝ≥0) : ℝ) * t))
  have hlim : Tendsto (fun M : ℕ ↦ K * TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype (x₀ M) :
        Measure (EuclideanSpace ℝ (Fin d))) μ₀) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hinit (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    (fun M ↦ wassersteinEDist_one_empiricalMeasure_neuralODESol_le hσ hT hw hb (hx M) μ₀ ht)

private theorem empiricalMeasure_eq_empiricalMeasureOfFintype {α : Type*} [MeasurableSpace α]
    (f : ℕ → α) (M : ℕ) :
    (TauCeti.Probability.empiricalMeasure f M : Measure α) =
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (M + 1) ↦ f i) : Measure α) := by
  rw [TauCeti.Probability.empiricalMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range
    (fun i ↦ ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (f i)) (M + 1)).symm

/-- **Almost-sure `1`-Wasserstein mean-field convergence for i.i.d. initial data in `𝒫₁(ℝ^d)`**:
for independent initial particles `X₀ i` with common law `μ₀` of finite first moment, `P`-almost
surely the empirical measure of the evolved particles `i ↦ neuralCharFlow ... (X₀ i ω) t` converges
in `W₁` to `(μ₀ : Measure _).map (fun z ↦ neuralCharFlow ... z t)` simultaneously for all
`t ∈ [0, T]`. -/
theorem tendsto_wassersteinEDist_one_empiricalMeasure_neuralCharFlow_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X₀ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ₀ : TauCeti.HasFiniteMoment 1 (μ₀ : Measure (EuclideanSpace ℝ (Fin d))))
    (hindep : iIndepFun X₀ P)
    (hlaw : ∀ i, HasLaw (X₀ i) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) P) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, Tendsto (fun M : ℕ ↦ TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasure
        (fun i ↦ neuralCharFlow hσ hT hw hb (X₀ i ω) t) M : Measure (EuclideanSpace ℝ (Fin d)))
      ((μ₀ : Measure (EuclideanSpace ℝ (Fin d))).map
        (fun z ↦ neuralCharFlow hσ hT hw hb z t))) atTop (𝓝 0) := by
  have hae := TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae (p := 1)
    one_ne_zero ENNReal.one_ne_top hμ₀ hindep hlaw
  filter_upwards [hae] with ω hω t ht
  have hω' : Tendsto (fun M : ℕ ↦ TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (M + 1) ↦ X₀ i ω) :
        Measure (EuclideanSpace ℝ (Fin d))) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))))
      atTop (𝓝 0) := by simpa only [empiricalMeasure_eq_empiricalMeasureOfFintype] using hω
  have hres := tendsto_wassersteinEDist_one_empiricalMeasure_neuralODESol hσ hT hw hb
    (x₀ := fun _M i ↦ X₀ i ω) (x := fun _M i s ↦ neuralCharFlow hσ hT hw hb (X₀ i ω) s)
    (fun _M i ↦ isNeuralODESolOn_neuralCharFlow hσ hT hw hb (X₀ i ω)) hω' ht
  simpa only [empiricalMeasure_eq_empiricalMeasureOfFintype] using hres

end MeasureAndEmpirical

end SingleFlow

section Perturbation

variable {σ : ℝ → ℝ} {Lσ : ℝ≥0} {d : ℕ}
  {w₁ w₂ : ℝ → Matrix (Fin d) (Fin d) ℝ} {b₁ b₂ : ℝ → EuclideanSpace ℝ (Fin d)} {T : ℝ}

/-- **Sharp uniform-perturbation `1`-Wasserstein Grönwall bound** between two neural characteristic
flows `(w₁, b₁)` and `(w₂, b₂)` whose velocity fields differ uniformly by at most `D` on
`[0, T] × ℝ^d` (for instance under bias perturbations `w₁ = w₂`). -/
theorem wassersteinEDist_one_map_neuralCharFlow_perturbation_le {D : ℝ}
    (hσ : LipschitzWith Lσ σ) (hT : 0 ≤ T)
    (hw₁ : ContinuousOn w₁ (Set.Icc 0 T)) (hb₁ : ContinuousOn b₁ (Set.Icc 0 T))
    (hw₂ : ContinuousOn w₂ (Set.Icc 0 T)) (hb₂ : ContinuousOn b₂ (Set.Icc 0 T))
    (hD : ∀ s ∈ Set.Icc 0 T, ∀ z : EuclideanSpace ℝ (Fin d),
      ‖neuralODEField σ w₁ b₁ s z - neuralODEField σ w₂ b₂ s z‖ ≤ D)
    {μ₀ ν₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀]
    (hmass : μ₀ Set.univ = ν₀ Set.univ) (t : ℝ) :
    TauCeti.wassersteinEDist 1
        (μ₀.map (fun x ↦ neuralCharFlow hσ hT hw₁ hb₁ x t))
        (ν₀.map (fun x ↦ neuralCharFlow hσ hT hw₂ hb₂ x t)) ≤
      ENNReal.ofReal (Real.exp (((Lσ * weightOpNormSup hT hw₁ : ℝ≥0) : ℝ) * |t|)) *
        TauCeti.wassersteinEDist 1 μ₀ ν₀ +
        ENNReal.ofReal (gronwallBound 0 (Lσ * weightOpNormSup hT hw₁) D |t|) *
          μ₀ Set.univ := by
  have hD_ext : ∀ u z,
      ‖neuralODEField σ
          (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w₁))
          (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b₁)) u z -
        neuralODEField σ
          (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w₂))
          (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b₂)) u z‖ ≤ D := fun u z ↦ by
    simpa only [neuralODEField_def, Set.IccExtend, Function.comp_apply, Set.domRestrict_apply] using
      hD (Set.projIcc 0 T hT u) (Set.projIcc 0 T hT u).2 z
  rw [neuralCharFlow_time_eq hσ hT hw₁ hb₁ t, neuralCharFlow_time_eq hσ hT hw₂ hb₂ t]
  have h := TauCeti.wassersteinEDist_map_nonautonomousFlow_perturbation_le _ _
    (continuous_uncurry_neuralODEField_iccExtend hσ hT hw₁ hb₁)
    (lipschitzWith_neuralODEField_iccExtend hσ hT hw₁ _)
    (exists_norm_zero_neuralODEField_iccExtend hσ hT _ hb₁)
    (continuous_uncurry_neuralODEField_iccExtend hσ hT hw₂ hb₂)
    (lipschitzWith_neuralODEField_iccExtend hσ hT hw₂ _)
    (exists_norm_zero_neuralODEField_iccExtend hσ hT _ hb₂)
    hD_ext (p := 1) le_rfl ENNReal.one_ne_top hmass 0 t
  rw [sub_zero, ENNReal.toReal_one, inv_one, ENNReal.rpow_one, NNReal.coe_mul] at h
  exact h

private theorem wassersteinEDist_one_map_same_le_lintegral {E : Type*}
    [SeminormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) {f g : E → E} (hf : Measurable f) (hg : Measurable g) :
    TauCeti.wassersteinEDist 1 (μ.map f) (μ.map g) ≤ ∫⁻ x, edist (f x) (g x) ∂μ := by
  have hcoupl : TauCeti.IsCoupling (TauCeti.graphPlan id μ) μ μ := by
    simpa only [Measure.map_id] using TauCeti.isCoupling_graphPlan_map (aemeasurable_id (μ := μ))
  refine (TauCeti.wassersteinEDist_map_le_eLpNorm (p := 1) hcoupl
    hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_eq ?_
  have hd : Measurable fun q : E × E ↦ edist (f q.1) (g q.2) :=
    (hf.comp measurable_fst).edist (hg.comp measurable_snd)
  rw [eLpNorm_one_eq_lintegral_eNorm hd.aestronglyMeasurable, TauCeti.graphPlan_def,
    lintegral_map hd.eNorm (by fun_prop)]
  exact lintegral_congr fun x ↦ by simp

/-- **Joint `1`-Wasserstein continuous dependence on `(w, b)` and `μ₀` in `𝒫₁(ℝ^d)`**:
for any two parameter pairs `(w₁, b₁)` and `(w₂, b₂)` on `[0, T]` with operator-norm difference
at most `Δw` and bias difference at most `Δb`, and any measures `μ₀, ν₀` with `μ₀` finite and
`Integrable norm μ₀`, `W₁(Φ¹_t # μ₀, Φ²_t # ν₀)` is explicitly bounded in terms of `W₁(μ₀, ν₀)`,
`Δw`, `Δb`, and `∫ x, ‖x‖ ∂μ₀`, without requiring bounded activation `(A2)` or compact support. -/
theorem wassersteinEDist_one_map_neuralCharFlow_param_perturbation_le {Δw Δb : ℝ}
    (hσ : LipschitzWith Lσ σ) (hT : 0 ≤ T)
    (hw₁ : ContinuousOn w₁ (Set.Icc 0 T)) (hb₁ : ContinuousOn b₁ (Set.Icc 0 T))
    (hw₂ : ContinuousOn w₂ (Set.Icc 0 T)) (hb₂ : ContinuousOn b₂ (Set.Icc 0 T))
    (hΔw : ∀ s ∈ Set.Icc 0 T,
      ‖(Matrix.toEuclideanLin (w₁ s - w₂ s)).toContinuousLinearMap‖ ≤ Δw)
    (hΔb : ∀ s ∈ Set.Icc 0 T, ‖b₁ s - b₂ s‖ ≤ Δb)
    {μ₀ ν₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ₀]
    (hμ₀ : Integrable norm μ₀) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    TauCeti.wassersteinEDist 1
        (μ₀.map (fun x ↦ neuralCharFlow hσ hT hw₁ hb₁ x t))
        (ν₀.map (fun x ↦ neuralCharFlow hσ hT hw₂ hb₂ x t)) ≤
      ENNReal.ofReal (Real.exp (((Lσ * weightOpNormSup hT hw₂ : ℝ≥0) : ℝ) * t)) *
        TauCeti.wassersteinEDist 1 μ₀ ν₀ +
      ENNReal.ofReal
        (t * Real.exp (((Lσ * weightOpNormSup hT hw₁ : ℝ≥0) : ℝ) * t) * (Lσ : ℝ) *
          (Δw * Real.exp (((Lσ * weightOpNormSup hT hw₂ : ℝ≥0) : ℝ) * T) *
              ((∫ x, ‖x‖ ∂μ₀) + (biasActNormSup hσ hT hb₂ : ℝ) * T * μ₀.real Set.univ) +
            Δb * μ₀.real Set.univ)) := by
  have hΔw0 : 0 ≤ Δw := (norm_nonneg _).trans (hΔw 0 ⟨le_rfl, hT⟩)
  have hΔb0 : 0 ≤ Δb := (norm_nonneg _).trans (hΔb 0 ⟨le_rfl, hT⟩)
  let Φ₁ := fun x ↦ neuralCharFlow hσ hT hw₁ hb₁ x t
  let Φ₂ := fun x ↦ neuralCharFlow hσ hT hw₂ hb₂ x t
  have hΦ₁_meas : Measurable Φ₁ :=
    (lipschitzWith_neuralCharFlow hσ hT hw₁ hb₁ t).continuous.measurable
  have hΦ₂_meas : Measurable Φ₂ :=
    (lipschitzWith_neuralCharFlow hσ hT hw₂ hb₂ t).continuous.measurable
  have htri :
      TauCeti.wassersteinEDist 1 (μ₀.map Φ₁) (ν₀.map Φ₂) ≤
        TauCeti.wassersteinEDist 1 (μ₀.map Φ₁) (μ₀.map Φ₂) +
          TauCeti.wassersteinEDist 1 (μ₀.map Φ₂) (ν₀.map Φ₂) :=
    TauCeti.wassersteinEDist_triangle measurable_edist le_rfl _ _ _
  have hinit :
      TauCeti.wassersteinEDist 1 (μ₀.map Φ₂) (ν₀.map Φ₂) ≤
        ENNReal.ofReal (Real.exp (((Lσ * weightOpNormSup hT hw₂ : ℝ≥0) : ℝ) * t)) *
          TauCeti.wassersteinEDist 1 μ₀ ν₀ := by
    have h := wassersteinEDist_one_map_neuralCharFlow_le hσ hT hw₂ hb₂ μ₀ ν₀ t
    rwa [abs_of_nonneg ht.1] at h
  set L₁ : ℝ := ((Lσ * weightOpNormSup hT hw₁ : ℝ≥0) : ℝ)
  set L₂ : ℝ := ((Lσ * weightOpNormSup hT hw₂ : ℝ≥0) : ℝ)
  set B₂ : ℝ := (biasActNormSup hσ hT hb₂ : ℝ)
  have hL₁ : 0 ≤ L₁ := NNReal.coe_nonneg _
  have hpt_dist (x : EuclideanSpace ℝ (Fin d)) :
      dist (Φ₁ x) (Φ₂ x) ≤
        t * Real.exp (L₁ * t) * (Lσ : ℝ) *
          (Δw * Real.exp (L₂ * T) * (‖x‖ + B₂ * T) + Δb) := by
    let v₁ := neuralODEField σ
      (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w₁))
      (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b₁))
    let v₂ := neuralODEField σ
      (Set.IccExtend hT ((Set.Icc 0 T).domRestrict w₂))
      (Set.IccExtend hT ((Set.Icc 0 T).domRestrict b₂))
    let Dx : ℝ := (Lσ : ℝ) * (Δw * Real.exp (L₂ * T) * (‖x‖ + B₂ * T) + Δb)
    have hDx0 : 0 ≤ Dx := by positivity
    have happrox := dist_le_of_approx_trajectories_ODE (v := v₁)
      (K := Lσ * weightOpNormSup hT hw₁) (a := 0) (b := t)
      (f := neuralCharFlow hσ hT hw₁ hb₁ x) (g := neuralCharFlow hσ hT hw₂ hb₂ x)
      (f' := fun s ↦ v₁ s (neuralCharFlow hσ hT hw₁ hb₁ x s))
      (g' := fun s ↦ v₂ s (neuralCharFlow hσ hT hw₂ hb₂ x s))
      (εf := 0) (εg := Dx) (δ := 0)
      (lipschitzWith_neuralODEField_iccExtend hσ hT hw₁ _)
      (continuous_neuralCharFlow_right hσ hT hw₁ hb₁ x).continuousOn
      (fun s _ ↦ (hasDerivAt_neuralCharFlow_iccExtend hσ hT hw₁ hb₁ x s).hasDerivWithinAt)
      (fun _ _ ↦ by simp)
      (continuous_neuralCharFlow_right hσ hT hw₂ hb₂ x).continuousOn
      (fun s _ ↦ (hasDerivAt_neuralCharFlow_iccExtend hσ hT hw₂ hb₂ x s).hasDerivWithinAt)
      (fun s hs ↦ ?_) (by simp) t ⟨ht.1, le_rfl⟩
    · rw [zero_add, sub_zero] at happrox
      exact (happrox.trans (gronwallBound_zero_le_mul_exp hL₁ hDx0 t)).trans_eq (by
        dsimp only [Dx]; ring)
    · have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
      set z := neuralCharFlow hσ hT hw₂ hb₂ x s
      have hz : ‖z‖ ≤ Real.exp (L₂ * T) * (‖x‖ + B₂ * T) :=
        norm_neuralCharFlow_le hσ hT hw₂ hb₂ x hsT
      have hv_eq : dist (v₂ s z) (v₁ s z) =
          dist (coordActivation σ (Matrix.toEuclideanLin (w₁ s) z + b₁ s))
            (coordActivation σ (Matrix.toEuclideanLin (w₂ s) z + b₂ s)) := by
        rw [dist_comm]
        simp only [v₁, v₂, neuralODEField_def, iccExtend_domRestrict_of_mem hT w₁ hsT,
          iccExtend_domRestrict_of_mem hT b₁ hsT, iccExtend_domRestrict_of_mem hT w₂ hsT,
          iccExtend_domRestrict_of_mem hT b₂ hsT]
      rw [hv_eq]
      refine ((lipschitzWith_coordActivation hσ).dist_le_mul _ _).trans ?_
      dsimp only [Dx]
      gcongr
      rw [dist_eq_norm,
        show (Matrix.toEuclideanLin (w₁ s) z + b₁ s) - (Matrix.toEuclideanLin (w₂ s) z + b₂ s) =
          (Matrix.toEuclideanLin (w₁ s - w₂ s)).toContinuousLinearMap z + (b₁ s - b₂ s) by
          simp [map_sub, add_sub_add_comm]]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hΔb s hsT))
      exact ((Matrix.toEuclideanLin (w₁ s - w₂ s)).toContinuousLinearMap.le_opNorm z).trans <|
        (mul_le_mul_of_nonneg_right (hΔw s hsT) (norm_nonneg z)).trans <| by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hz hΔw0
  have hparam : TauCeti.wassersteinEDist 1 (μ₀.map Φ₁) (μ₀.map Φ₂) ≤
      ENNReal.ofReal (t * Real.exp (L₁ * t) * (Lσ : ℝ) *
        (Δw * Real.exp (L₂ * T) * ((∫ x, ‖x‖ ∂μ₀) + B₂ * T * μ₀.real Set.univ) +
          Δb * μ₀.real Set.univ)) := by
    set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      t * Real.exp (L₁ * t) * (Lσ : ℝ) * (Δw * Real.exp (L₂ * T) * (‖x‖ + B₂ * T) + Δb)
    have hg_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ g x := by
      dsimp only [g]; have := ht.1; positivity
    have hinner_int : Integrable (fun x ↦ Δw * Real.exp (L₂ * T) * (‖x‖ + B₂ * T)) μ₀ :=
      (hμ₀.fun_add (integrable_const (B₂ * T))).const_mul (Δw * Real.exp (L₂ * T))
    have hg_int : Integrable g μ₀ :=
      (hinner_int.fun_add (integrable_const Δb)).const_mul (t * Real.exp (L₁ * t) * (Lσ : ℝ))
    have hg_eval : ∫ x, g x ∂μ₀ = t * Real.exp (L₁ * t) * (Lσ : ℝ) *
        (Δw * Real.exp (L₂ * T) * ((∫ x, ‖x‖ ∂μ₀) + B₂ * T * μ₀.real Set.univ) +
          Δb * μ₀.real Set.univ) := by
      dsimp only [g]
      rw [integral_const_mul, integral_add hinner_int (integrable_const Δb), integral_const_mul,
        integral_add hμ₀ (integrable_const (B₂ * T)), integral_const, integral_const, smul_eq_mul,
        smul_eq_mul]
      ring
    calc
      TauCeti.wassersteinEDist 1 (μ₀.map Φ₁) (μ₀.map Φ₂)
          ≤ ∫⁻ x, edist (Φ₁ x) (Φ₂ x) ∂μ₀ :=
            wassersteinEDist_one_map_same_le_lintegral μ₀ hΦ₁_meas hΦ₂_meas
      _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ₀ :=
        lintegral_mono fun x ↦ edist_dist (Φ₁ x) (Φ₂ x) ▸ ENNReal.ofReal_le_ofReal (hpt_dist x)
      _ = ENNReal.ofReal (∫ x, g x ∂μ₀) :=
        (ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nonneg)).symm
      _ = _ := by rw [hg_eval]
  calc
    TauCeti.wassersteinEDist 1 (μ₀.map Φ₁) (ν₀.map Φ₂)
        ≤ TauCeti.wassersteinEDist 1 (μ₀.map Φ₂) (ν₀.map Φ₂) +
            TauCeti.wassersteinEDist 1 (μ₀.map Φ₁) (μ₀.map Φ₂) :=
          htri.trans_eq (add_comm _ _)
    _ ≤ _ := add_le_add hinit hparam

end Perturbation

/-- **Non-degenerate intended-domain witness (`d = 2`, `M = 2`, `σ = sigmoidActivation`, `T = 1`)**:
concrete two-dimensional time-dependent weights `w`, bias `b`, and distinct two-particle initial
data `x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)` simultaneously satisfying all hypotheses and
conclusions of `Dynamics.isContinuityEquation_map_neuralCharFlow` and
`Dynamics.isNeuralODESolOn_neuralCharFlow`. -/
theorem sigmoid_twoDim_meanField_continuityEquation_witness :
    ∃ (w : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (b : ℝ → EuclideanSpace ℝ (Fin 2))
      (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (hw : ContinuousOn w (Set.Icc 0 1))
      (hb : ContinuousOn b (Set.Icc 0 1)),
      x₀ 0 ≠ x₀ 1 ∧
      IsProbabilityMeasure
        (TauCeti.Probability.empiricalMeasureOfFintype x₀ :
          Measure (EuclideanSpace ℝ (Fin 2))) ∧
      Integrable norm
        (TauCeti.Probability.empiricalMeasureOfFintype x₀ :
          Measure (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ i : Fin 2,
        IsNeuralODESolOn sigmoidActivation w b 0 1 (x₀ i)
          (neuralCharFlow lipschitzWith_sigmoidActivation zero_le_one hw hb (x₀ i))) ∧
      TauCeti.IsContinuityEquation
        (fun t ↦
          (TauCeti.Probability.empiricalMeasureOfFintype x₀ :
              Measure (EuclideanSpace ℝ (Fin 2))).map
            (fun x ↦ neuralCharFlow lipschitzWith_sigmoidActivation zero_le_one hw hb x t))
        (neuralODEField sigmoidActivation
          (Set.IccExtend zero_le_one ((Set.Icc 0 1).domRestrict w))
          (Set.IccExtend zero_le_one ((Set.Icc 0 1).domRestrict b)))
        0 1 := by
  let w : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ Matrix.of fun i j : Fin 2 ↦ if i = j then t else -t
  let b : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ (j.val : ℝ) + t)
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ WithLp.toLp 2 (fun j : Fin 2 ↦ (i.val : ℝ) - (j.val : ℝ))
  have hw_cont : Continuous w := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [w, Matrix.of_apply]
    split_ifs <;> fun_prop
  have hb_cont : Continuous b :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _j ↦ continuous_const.add continuous_id)
  have hw : ContinuousOn w (Set.Icc 0 1) := hw_cont.continuousOn
  have hb : ContinuousOn b (Set.Icc 0 1) := hb_cont.continuousOn
  have hx₀_ne : x₀ 0 ≠ x₀ 1 := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    simp [x₀] at h0
  set μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (TauCeti.Probability.empiricalMeasureOfFintype x₀ : Measure (EuclideanSpace ℝ (Fin 2)))
  have hμ₀_int : Integrable norm μ₀ := by
    dsimp only [μ₀]
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, integrable_finsetSum_measure]
    intro i _
    exact (integrable_dirac (by simp)).smul_measure (by simp)
  exact ⟨w, b, x₀, hw, hb, hx₀_ne, inferInstance, hμ₀_int,
    fun i ↦ isNeuralODESolOn_neuralCharFlow lipschitzWith_sigmoidActivation zero_le_one hw hb
      (x₀ i),
    isContinuityEquation_map_neuralCharFlow lipschitzWith_sigmoidActivation zero_le_one hw hb
      μ₀ hμ₀_int⟩

end CharacteristicFlow

end Papers.arxiv_2403_08690.Dynamics

end
