module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: CH Ramanjaneyulu, Dinesh Nayak, D K K
   Vamsi, "A Study of Quantitative Correlations Between Crucial Bio-markers and the Optimal Drug
   Regimen of Type-I Lepra Reaction", arXiv:2405.07183 (v1), https://arxiv.org/abs/2405.07183v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07183.Subsystems

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global 11-Compartment Carathéodory Well-Posedness (`arXiv:2405.07183v1`)

Completing the lower-triangular subsystem cascade with the 6-compartment cytokine linear-affine
system, this module proves global Carathéodory existence, uniqueness, core-compartment
nonnegativity, and uniform control-independent norm bounds on `[0, T]` for both the single-dosage
11-compartment delay-differential system and the Section 5 two-dosage delayed-administration
system.

## Main declarations

* `Papers.arxiv_2405_07183.cytRHS`, `Papers.arxiv_2405_07183.cytLipConst`,
  `Papers.arxiv_2405_07183.cytZeroBound`, `Papers.arxiv_2405_07183.norm_cytRHS_inf_sub_le`,
  `Papers.arxiv_2405_07183.isCaratheodoryLipschitzOn_cytRHS`,
  `Papers.arxiv_2405_07183.existsUnique_cyt_sol`:
  6-compartment cytokine linear-affine ODE well-posedness and exponential norm bound.
* `Papers.arxiv_2405_07183.projPkCLM`, `Papers.arxiv_2405_07183.projSibCLM`,
  `Papers.arxiv_2405_07183.projCytCLM`, `Papers.arxiv_2405_07183.assembleCompartmentVec`,
  `Papers.arxiv_2405_07183.assembleCompartmentVec_proj`,
  `Papers.arxiv_2405_07183.norm_compartmentVec_le_blocks`,
  `Papers.arxiv_2405_07183.compartmentNormBound`,
  `Papers.arxiv_2405_07183.projPk_coreCompartmentRHS`,
  `Papers.arxiv_2405_07183.projSib_coreCompartmentRHS`,
  `Papers.arxiv_2405_07183.projCyt_coreCompartmentRHS`,
  `Papers.arxiv_2405_07183.integrableOn_coreCompartmentRHS`:
  continuous linear block projections, block assembly, and uniform 11-compartment norm bound.
* `Papers.arxiv_2405_07183.effectiveDelayControl`,
  `Papers.arxiv_2405_07183.isAdmissibleControlOn_effectiveDelayControl`:
  effective 6-drug rate vector for the two-dosage delay system and its admissibility.
* `Papers.arxiv_2405_07183.existsUnique_singleDosageTrajectory`:
  global well-posedness, positivity, and boundedness for the single-dosage 11-compartment system.
* `Papers.arxiv_2405_07183.existsUnique_delayDosageTrajectory`:
  global well-posedness, positivity, and boundedness for the Section 5 two-dosage delay system.

## Source correspondence

Read against `main.tex` (`arXiv:2405.07183v1`):

* Section 2.1 (`\label{sec2equ1}`–`\label{sec2equ11}`) & Section 3 (`\label{th1}`, conditions
  `F1` and `F3` at `main.tex:369, 392`): `existsUnique_singleDosageTrajectory`,
  `compartmentNormBound`.
* Section 5.1 (`\label{sec5equ1}`–`\label{sec5equ11}`, `main.tex:1330-1351`):
  `effectiveDelayControl`, `existsUnique_delayDosageTrajectory`.

## Formalization Notes

None in this module (using the repaired `delayDosageRHS` from `Defs`).
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2405_07183

/-! ### 1. Six-Compartment Cytokine Linear-Affine Subsystem -/

/-- Six-compartment cytokine velocity field
$(I_\gamma', T_\alpha', I_{10}', I_{12}', I_{15}', I_{17}')$. -/
noncomputable def cytRHS (K : LepraReactionKinetics) (infVal : ℝ) (z : CytVec) : CytVec :=
  (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![
    K.alphaIfn * infVal -
      (K.deltaTnfIfn * z.ofLp 1 + K.deltaIl12Ifn * z.ofLp 3 +
        K.deltaIl15Ifn * z.ofLp 4 + K.deltaIl17Ifn * z.ofLp 5) * infVal -
      K.muIfn * (z.ofLp 0 - K.qIfn),
    K.betaTnf * z.ofLp 0 * infVal - K.muTnf * (z.ofLp 1 - K.qTnf),
    K.alphaIl10 * infVal - K.deltaIfnIl10 * z.ofLp 0 - K.muIl10 * (z.ofLp 2 - K.qIl10),
    K.betaIl12 * z.ofLp 0 * infVal - K.muIl12 * (z.ofLp 3 - K.qIl12),
    K.betaIl15 * z.ofLp 0 * infVal - K.muIl15 * (z.ofLp 4 - K.qIl15),
    K.betaIl17 * z.ofLp 0 * infVal - K.muIl17 * (z.ofLp 5 - K.qIl17)
  ]

/-- Lipschitz constant of `cytRHS` when $|I(t)| \le m_{SI}$. -/
def cytLipConst (K : LepraReactionKinetics) (mSI : ℝ) : ℝ :=
  (|K.deltaTnfIfn| + |K.deltaIl12Ifn| + |K.deltaIl15Ifn| + |K.deltaIl17Ifn| +
    |K.betaTnf| + |K.betaIl12| + |K.betaIl15| + |K.betaIl17|) * mSI +
  (|K.muIfn| + |K.muTnf| + |K.deltaIfnIl10| + |K.muIl10| + |K.muIl12| + |K.muIl15| + |K.muIl17|)

theorem cytLipConst_def (K : LepraReactionKinetics) (mSI : ℝ) :
    cytLipConst K mSI =
      (|K.deltaTnfIfn| + |K.deltaIl12Ifn| + |K.deltaIl15Ifn| + |K.deltaIl17Ifn| +
        |K.betaTnf| + |K.betaIl12| + |K.betaIl15| + |K.betaIl17|) * mSI +
      (|K.muIfn| + |K.muTnf| + |K.deltaIfnIl10| + |K.muIl10| + |K.muIl12| +
        |K.muIl15| + |K.muIl17|) := by rfl

/-- Uniform bound on `‖cytRHS K (I t) 0‖` when $|I(t)| \le m_{SI}$. -/
def cytZeroBound (K : LepraReactionKinetics) (mSI : ℝ) : ℝ :=
  (|K.alphaIfn| + |K.alphaIl10|) * mSI +
  (|K.muIfn * K.qIfn| + |K.muTnf * K.qTnf| + |K.muIl10 * K.qIl10| +
    |K.muIl12 * K.qIl12| + |K.muIl15 * K.qIl15| + |K.muIl17 * K.qIl17|)

/-- Sensitivity of `cytRHS` with respect to infected-cell scalar `infVal` at fixed `z`. -/
theorem norm_cytRHS_inf_sub_le (K : LepraReactionKinetics) (i₁ i₂ : ℝ) (z : CytVec) :
    ‖cytRHS K i₁ z - cytRHS K i₂ z‖ ≤
      (|K.alphaIfn| + |K.alphaIl10| +
        (|K.deltaTnfIfn| + |K.deltaIl12Ifn| + |K.deltaIl15Ifn| + |K.deltaIl17Ifn| +
          |K.betaTnf| + |K.betaIl12| + |K.betaIl15| + |K.betaIl17|) * ‖z‖) * |i₁ - i₂| := by
  have hsub_eq : cytRHS K i₁ z - cytRHS K i₂ z =
      (WithLp.equiv 2 (Fin 6 → ℝ)).symm fun j ↦
        (cytRHS K i₁ z).ofLp j - (cytRHS K i₂ z).ofLp j := by ext j; rfl
  rw [hsub_eq]
  refine (norm_symm_le_sum _).trans ?_
  rw [Fin.sum_univ_six]
  have hz (j : Fin 6) : |z.ofLp j| ≤ ‖z‖ := abs_ofLp_le_norm z j
  have hj0 : |(cytRHS K i₁ z).ofLp 0 - (cytRHS K i₂ z).ofLp 0| ≤
      (|K.alphaIfn| + (|K.deltaTnfIfn| + |K.deltaIl12Ifn| + |K.deltaIl15Ifn| +
        |K.deltaIl17Ifn|) * ‖z‖) * |i₁ - i₂| := by
    have hid : (cytRHS K i₁ z).ofLp 0 - (cytRHS K i₂ z).ofLp 0 =
        (K.alphaIfn - (K.deltaTnfIfn * z.ofLp 1 + K.deltaIl12Ifn * z.ofLp 3 +
          K.deltaIl15Ifn * z.ofLp 4 + K.deltaIl17Ifn * z.ofLp 5)) * (i₁ - i₂) := by
      simp only [cytRHS]; simp; ring
    rw [hid, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h4 : |K.deltaTnfIfn * z.ofLp 1 + K.deltaIl12Ifn * z.ofLp 3 +
        K.deltaIl15Ifn * z.ofLp 4 + K.deltaIl17Ifn * z.ofLp 5| ≤
        (|K.deltaTnfIfn| + |K.deltaIl12Ifn| + |K.deltaIl15Ifn| + |K.deltaIl17Ifn|) * ‖z‖ := by
      calc |K.deltaTnfIfn * z.ofLp 1 + K.deltaIl12Ifn * z.ofLp 3 +
              K.deltaIl15Ifn * z.ofLp 4 + K.deltaIl17Ifn * z.ofLp 5|
          ≤ |K.deltaTnfIfn * z.ofLp 1 + K.deltaIl12Ifn * z.ofLp 3 +
              K.deltaIl15Ifn * z.ofLp 4| + |K.deltaIl17Ifn * z.ofLp 5| := abs_add_le _ _
        _ ≤ (|K.deltaTnfIfn * z.ofLp 1 + K.deltaIl12Ifn * z.ofLp 3| +
              |K.deltaIl15Ifn * z.ofLp 4|) + |K.deltaIl17Ifn * z.ofLp 5| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ ((|K.deltaTnfIfn| * |z.ofLp 1| + |K.deltaIl12Ifn| * |z.ofLp 3|) +
              |K.deltaIl15Ifn| * |z.ofLp 4|) + |K.deltaIl17Ifn| * |z.ofLp 5| := by
            gcongr
            · exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
            · rw [abs_mul]
            · rw [abs_mul]
        _ ≤ ((|K.deltaTnfIfn| * ‖z‖ + |K.deltaIl12Ifn| * ‖z‖) +
              |K.deltaIl15Ifn| * ‖z‖) + |K.deltaIl17Ifn| * ‖z‖ := by
            gcongr
            · exact hz 1
            · exact hz 3
            · exact hz 4
            · exact hz 5
        _ = (|K.deltaTnfIfn| + |K.deltaIl12Ifn| + |K.deltaIl15Ifn| + |K.deltaIl17Ifn|) * ‖z‖ := by
            ring
    exact (abs_sub _ _).trans (add_le_add le_rfl h4)
  have hj_b (bcoef mcoef q : ℝ) (idx : Fin 6) :
      |(bcoef * z.ofLp 0 * i₁ - mcoef * (z.ofLp idx - q)) -
        (bcoef * z.ofLp 0 * i₂ - mcoef * (z.ofLp idx - q))| ≤
        |bcoef| * ‖z‖ * |i₁ - i₂| := by
    have hid : (bcoef * z.ofLp 0 * i₁ - mcoef * (z.ofLp idx - q)) -
        (bcoef * z.ofLp 0 * i₂ - mcoef * (z.ofLp idx - q)) =
        bcoef * z.ofLp 0 * (i₁ - i₂) := by ring
    rw [hid, abs_mul, abs_mul]
    gcongr
    exact hz 0
  have hj1 : |(cytRHS K i₁ z).ofLp 1 - (cytRHS K i₂ z).ofLp 1| ≤
      |K.betaTnf| * ‖z‖ * |i₁ - i₂| := hj_b K.betaTnf K.muTnf K.qTnf 1
  have hj3 : |(cytRHS K i₁ z).ofLp 3 - (cytRHS K i₂ z).ofLp 3| ≤
      |K.betaIl12| * ‖z‖ * |i₁ - i₂| := hj_b K.betaIl12 K.muIl12 K.qIl12 3
  have hj4 : |(cytRHS K i₁ z).ofLp 4 - (cytRHS K i₂ z).ofLp 4| ≤
      |K.betaIl15| * ‖z‖ * |i₁ - i₂| := hj_b K.betaIl15 K.muIl15 K.qIl15 4
  have hj5 : |(cytRHS K i₁ z).ofLp 5 - (cytRHS K i₂ z).ofLp 5| ≤
      |K.betaIl17| * ‖z‖ * |i₁ - i₂| := hj_b K.betaIl17 K.muIl17 K.qIl17 5
  have hj2 : |(cytRHS K i₁ z).ofLp 2 - (cytRHS K i₂ z).ofLp 2| ≤ |K.alphaIl10| * |i₁ - i₂| := by
    have hid : (cytRHS K i₁ z).ofLp 2 - (cytRHS K i₂ z).ofLp 2 =
        K.alphaIl10 * (i₁ - i₂) := by simp only [cytRHS]; simp; ring
    rw [hid, abs_mul]
  linarith [hj1, hj3, hj4, hj5]

/-- Global Carathéodory-Lipschitz property of `cytRHS` on `[0, T]`. -/
theorem isCaratheodoryLipschitzOn_cytRHS (K : LepraReactionKinetics) {T mSI : ℝ}
    (hT : 0 ≤ T) (hmSI : 0 ≤ mSI) {infCurve : ℝ → ℝ}
    (hI_cont : ContinuousOn infCurve (Icc 0 T))
    (hI_b : ∀ t ∈ Icc 0 T, |infCurve t| ≤ mSI) :
    ODE.IsCaratheodoryLipschitzOn (fun t z ↦ cytRHS K (infCurve t) z)
      0 T (fun _ ↦ cytLipConst K mSI) := by
  have hL0 : 0 ≤ cytLipConst K mSI := by dsimp only [cytLipConst]; positivity
  have hI_m : AEStronglyMeasurable infCurve (volume.restrict (Icc 0 T)) :=
    hI_cont.aestronglyMeasurable measurableSet_Icc
  have hm_all : ∀ z : CytVec,
      AEStronglyMeasurable (fun t ↦ cytRHS K (infCurve t) z) (volume.restrict (Icc 0 T)) :=
    fun z ↦ by
      refine aestronglyMeasurable_symm fun j ↦ ?_
      fin_cases j
      · change AEStronglyMeasurable (fun t ↦ K.alphaIfn * infCurve t -
            _ * infCurve t - K.muIfn * (z.ofLp 0 - K.qIfn)) _
        exact ((hI_m.const_mul K.alphaIfn).sub (hI_m.const_mul _)).sub aestronglyMeasurable_const
      · change AEStronglyMeasurable (fun t ↦ K.betaTnf * z.ofLp 0 * infCurve t - _) _
        exact (hI_m.const_mul _).sub aestronglyMeasurable_const
      · change AEStronglyMeasurable (fun t ↦ K.alphaIl10 * infCurve t - _ - _) _
        exact ((hI_m.const_mul K.alphaIl10).sub aestronglyMeasurable_const).sub
          aestronglyMeasurable_const
      · change AEStronglyMeasurable (fun t ↦ K.betaIl12 * z.ofLp 0 * infCurve t - _) _
        exact (hI_m.const_mul _).sub aestronglyMeasurable_const
      · change AEStronglyMeasurable (fun t ↦ K.betaIl15 * z.ofLp 0 * infCurve t - _) _
        exact (hI_m.const_mul _).sub aestronglyMeasurable_const
      · change AEStronglyMeasurable (fun t ↦ K.betaIl17 * z.ofLp 0 * infCurve t - _) _
        exact (hI_m.const_mul _).sub aestronglyMeasurable_const
  refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hL0, hm_all, ?_, ?_⟩
  · refine (integrableOn_const (C := cytZeroBound K mSI)
      (hs := measure_Icc_lt_top.ne)).mono' (hm_all 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hIt := hI_b t ht
    refine (norm_symm_le_sum _).trans ?_
    iterate 4 rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, PiLp.zero_apply,
      mul_zero, add_zero, zero_add, zero_mul, sub_zero, zero_sub, mul_neg, sub_neg_eq_add]
    have h0 : |K.alphaIfn * infCurve t + K.muIfn * K.qIfn| ≤
        |K.alphaIfn| * mSI + |K.muIfn * K.qIfn| :=
      (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; gcongr) le_rfl)
    have h2 : |K.alphaIl10 * infCurve t + K.muIl10 * K.qIl10| ≤
        |K.alphaIl10| * mSI + |K.muIl10 * K.qIl10| :=
      (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; gcongr) le_rfl)
    dsimp only [cytZeroBound]
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x y
    have hIt := hI_b t ht
    have hsub_eq : cytRHS K (infCurve t) x - cytRHS K (infCurve t) y =
        (WithLp.equiv 2 (Fin 6 → ℝ)).symm fun j ↦
          (cytRHS K (infCurve t) x).ofLp j - (cytRHS K (infCurve t) y).ofLp j := by ext j; rfl
    rw [hsub_eq]
    refine (norm_symm_le_sum _).trans ?_
    rw [Fin.sum_univ_six]
    have hd (j : Fin 6) : |x.ofLp j - y.ofLp j| ≤ ‖x - y‖ := abs_sub_ofLp_le_norm x y j
    have hj0 : |(cytRHS K (infCurve t) x).ofLp 0 - (cytRHS K (infCurve t) y).ofLp 0| ≤
        ((|K.deltaTnfIfn| + |K.deltaIl12Ifn| + |K.deltaIl15Ifn| + |K.deltaIl17Ifn|) * mSI +
          |K.muIfn|) * ‖x - y‖ := by
      have hid : (cytRHS K (infCurve t) x).ofLp 0 - (cytRHS K (infCurve t) y).ofLp 0 =
          -((K.deltaTnfIfn * (x.ofLp 1 - y.ofLp 1) + K.deltaIl12Ifn * (x.ofLp 3 - y.ofLp 3) +
              K.deltaIl15Ifn * (x.ofLp 4 - y.ofLp 4) + K.deltaIl17Ifn * (x.ofLp 5 - y.ofLp 5)) *
            infCurve t) - K.muIfn * (x.ofLp 0 - y.ofLp 0) := by
        simp only [cytRHS]; simp; ring
      rw [hid]
      have hsum4 : |K.deltaTnfIfn * (x.ofLp 1 - y.ofLp 1) +
          K.deltaIl12Ifn * (x.ofLp 3 - y.ofLp 3) +
          K.deltaIl15Ifn * (x.ofLp 4 - y.ofLp 4) +
          K.deltaIl17Ifn * (x.ofLp 5 - y.ofLp 5)| ≤
          (|K.deltaTnfIfn| + |K.deltaIl12Ifn| + |K.deltaIl15Ifn| +
            |K.deltaIl17Ifn|) * ‖x - y‖ := by
        calc |K.deltaTnfIfn * (x.ofLp 1 - y.ofLp 1) + K.deltaIl12Ifn * (x.ofLp 3 - y.ofLp 3) +
                K.deltaIl15Ifn * (x.ofLp 4 - y.ofLp 4) + K.deltaIl17Ifn * (x.ofLp 5 - y.ofLp 5)|
            ≤ |K.deltaTnfIfn * (x.ofLp 1 - y.ofLp 1) + K.deltaIl12Ifn * (x.ofLp 3 - y.ofLp 3) +
                K.deltaIl15Ifn * (x.ofLp 4 - y.ofLp 4)| +
              |K.deltaIl17Ifn * (x.ofLp 5 - y.ofLp 5)| := abs_add_le _ _
          _ ≤ (|K.deltaTnfIfn * (x.ofLp 1 - y.ofLp 1) + K.deltaIl12Ifn * (x.ofLp 3 - y.ofLp 3)| +
                |K.deltaIl15Ifn * (x.ofLp 4 - y.ofLp 4)|) +
              |K.deltaIl17Ifn * (x.ofLp 5 - y.ofLp 5)| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ ((|K.deltaTnfIfn| * |x.ofLp 1 - y.ofLp 1| +
                  |K.deltaIl12Ifn| * |x.ofLp 3 - y.ofLp 3|) +
                |K.deltaIl15Ifn| * |x.ofLp 4 - y.ofLp 4|) +
              |K.deltaIl17Ifn| * |x.ofLp 5 - y.ofLp 5| := by
              gcongr
              · exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
              · rw [abs_mul]
              · rw [abs_mul]
          _ ≤ ((|K.deltaTnfIfn| * ‖x - y‖ + |K.deltaIl12Ifn| * ‖x - y‖) +
                |K.deltaIl15Ifn| * ‖x - y‖) + |K.deltaIl17Ifn| * ‖x - y‖ := by
              gcongr
              · exact hd 1
              · exact hd 3
              · exact hd 4
              · exact hd 5
          _ = (|K.deltaTnfIfn| + |K.deltaIl12Ifn| + |K.deltaIl15Ifn| +
                |K.deltaIl17Ifn|) * ‖x - y‖ := by ring
      calc |-((K.deltaTnfIfn * (x.ofLp 1 - y.ofLp 1) + K.deltaIl12Ifn * (x.ofLp 3 - y.ofLp 3) +
              K.deltaIl15Ifn * (x.ofLp 4 - y.ofLp 4) + K.deltaIl17Ifn * (x.ofLp 5 - y.ofLp 5)) *
            infCurve t) - K.muIfn * (x.ofLp 0 - y.ofLp 0)|
          ≤ |K.deltaTnfIfn * (x.ofLp 1 - y.ofLp 1) + K.deltaIl12Ifn * (x.ofLp 3 - y.ofLp 3) +
              K.deltaIl15Ifn * (x.ofLp 4 - y.ofLp 4) + K.deltaIl17Ifn * (x.ofLp 5 - y.ofLp 5)| *
            |infCurve t| + |K.muIfn| * |x.ofLp 0 - y.ofLp 0| :=
            (abs_sub _ _).trans (by rw [abs_neg, abs_mul, abs_mul])
        _ ≤ ((|K.deltaTnfIfn| + |K.deltaIl12Ifn| + |K.deltaIl15Ifn| +
              |K.deltaIl17Ifn|) * ‖x - y‖) * mSI + |K.muIfn| * ‖x - y‖ := by
            gcongr; exact hd 0
        _ = ((|K.deltaTnfIfn| + |K.deltaIl12Ifn| + |K.deltaIl15Ifn| + |K.deltaIl17Ifn|) * mSI +
              |K.muIfn|) * ‖x - y‖ := by ring
    have hj_b (bcoef mcoef q : ℝ) (idx : Fin 6) :
        |(bcoef * x.ofLp 0 * infCurve t - mcoef * (x.ofLp idx - q)) -
          (bcoef * y.ofLp 0 * infCurve t - mcoef * (y.ofLp idx - q))| ≤
          (|bcoef| * mSI + |mcoef|) * ‖x - y‖ := by
      have hid : (bcoef * x.ofLp 0 * infCurve t - mcoef * (x.ofLp idx - q)) -
          (bcoef * y.ofLp 0 * infCurve t - mcoef * (y.ofLp idx - q)) =
          bcoef * infCurve t * (x.ofLp 0 - y.ofLp 0) - mcoef * (x.ofLp idx - y.ofLp idx) := by
        ring
      rw [hid]
      calc |bcoef * infCurve t * (x.ofLp 0 - y.ofLp 0) - mcoef * (x.ofLp idx - y.ofLp idx)|
          ≤ |bcoef| * |infCurve t| * |x.ofLp 0 - y.ofLp 0| +
              |mcoef| * |x.ofLp idx - y.ofLp idx| :=
            (abs_sub _ _).trans (by rw [abs_mul, abs_mul, abs_mul])
        _ ≤ |bcoef| * mSI * ‖x - y‖ + |mcoef| * ‖x - y‖ := by
            gcongr
            · exact hd 0
            · exact hd idx
        _ = (|bcoef| * mSI + |mcoef|) * ‖x - y‖ := by ring
    have hj1 : |(cytRHS K (infCurve t) x).ofLp 1 - (cytRHS K (infCurve t) y).ofLp 1| ≤
        (|K.betaTnf| * mSI + |K.muTnf|) * ‖x - y‖ := hj_b K.betaTnf K.muTnf K.qTnf 1
    have hj3 : |(cytRHS K (infCurve t) x).ofLp 3 - (cytRHS K (infCurve t) y).ofLp 3| ≤
        (|K.betaIl12| * mSI + |K.muIl12|) * ‖x - y‖ := hj_b K.betaIl12 K.muIl12 K.qIl12 3
    have hj4 : |(cytRHS K (infCurve t) x).ofLp 4 - (cytRHS K (infCurve t) y).ofLp 4| ≤
        (|K.betaIl15| * mSI + |K.muIl15|) * ‖x - y‖ := hj_b K.betaIl15 K.muIl15 K.qIl15 4
    have hj5 : |(cytRHS K (infCurve t) x).ofLp 5 - (cytRHS K (infCurve t) y).ofLp 5| ≤
        (|K.betaIl17| * mSI + |K.muIl17|) * ‖x - y‖ := hj_b K.betaIl17 K.muIl17 K.qIl17 5
    have hj2 : |(cytRHS K (infCurve t) x).ofLp 2 - (cytRHS K (infCurve t) y).ofLp 2| ≤
        (|K.deltaIfnIl10| + |K.muIl10|) * ‖x - y‖ := by
      have hid : (cytRHS K (infCurve t) x).ofLp 2 - (cytRHS K (infCurve t) y).ofLp 2 =
          -(K.deltaIfnIl10 * (x.ofLp 0 - y.ofLp 0)) - K.muIl10 * (x.ofLp 2 - y.ofLp 2) := by
        simp only [cytRHS]; simp; ring
      rw [hid]
      calc |-(K.deltaIfnIl10 * (x.ofLp 0 - y.ofLp 0)) - K.muIl10 * (x.ofLp 2 - y.ofLp 2)|
          ≤ |K.deltaIfnIl10| * |x.ofLp 0 - y.ofLp 0| + |K.muIl10| * |x.ofLp 2 - y.ofLp 2| :=
            (abs_sub _ _).trans (by rw [abs_neg, abs_mul, abs_mul])
        _ ≤ |K.deltaIfnIl10| * ‖x - y‖ + |K.muIl10| * ‖x - y‖ := by
            gcongr
            · exact hd 0
            · exact hd 2
        _ = (|K.deltaIfnIl10| + |K.muIl10|) * ‖x - y‖ := by ring
    dsimp only [cytLipConst]
    linarith [hj1, hj3, hj4, hj5]

/-- Global existence, uniqueness, and explicit exponential norm bound for the 6-compartment
cytokine ODE on `[0, T]`. -/
theorem existsUnique_cyt_sol (K : LepraReactionKinetics) {T mSI : ℝ}
    (hT : 0 ≤ T) (hmSI : 0 ≤ mSI) {infCurve : ℝ → ℝ}
    (hI_cont : ContinuousOn infCurve (Icc 0 T))
    (hI_b : ∀ t ∈ Icc 0 T, |infCurve t| ≤ mSI) (z₀ : CytVec) :
    let mCyt := (‖z₀‖ + cytZeroBound K mSI * T) * Real.exp (cytLipConst K mSI * T)
    ∃ z : ℝ → CytVec,
      AbsolutelyContinuousOnInterval z 0 T ∧
      (∀ t ∈ Icc 0 T, z t = z₀ + ∫ s in (0 : ℝ)..t, cytRHS K (infCurve s) (z s)) ∧
      (∀ t ∈ Icc 0 T, ‖z t‖ ≤ mCyt) ∧
      ∀ z' : ℝ → CytVec, ContinuousOn z' (Icc 0 T) →
        (∀ t ∈ Icc 0 T, z' t = z₀ + ∫ s in (0 : ℝ)..t, cytRHS K (infCurve s) (z' s)) →
        EqOn z' z (Icc 0 T) := by
  intro mCyt
  have hCara := isCaratheodoryLipschitzOn_cytRHS K hT hmSI hI_cont hI_b
  let z := hCara.forwardSol z₀
  have hz_cont : ContinuousOn z (Icc 0 T) := hCara.continuousOn_forwardSol z₀
  have hz_ac : AbsolutelyContinuousOnInterval z 0 T :=
    hCara.absolutelyContinuousOnInterval_forwardSol z₀
  have hz_sol : ∀ t ∈ Icc 0 T, z t = z₀ + ∫ s in (0 : ℝ)..t, cytRHS K (infCurve s) (z s) :=
    hCara.forwardSol_eq_add_intervalIntegral z₀
  have hz_init : z 0 = z₀ := hCara.forwardSol_initial z₀
  have h0_norm : ∀ s ∈ Icc 0 T, ‖cytRHS K (infCurve s) 0‖ ≤ cytZeroBound K mSI := fun s hs ↦ by
    have hIs := hI_b s hs
    refine (norm_symm_le_sum _).trans ?_
    iterate 4 rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
      PiLp.zero_apply, mul_zero, add_zero, zero_add, zero_mul, sub_zero, zero_sub, mul_neg,
      sub_neg_eq_add]
    have h0 : |K.alphaIfn * infCurve s + K.muIfn * K.qIfn| ≤
        |K.alphaIfn| * mSI + |K.muIfn * K.qIfn| :=
      (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; gcongr) le_rfl)
    have h2 : |K.alphaIl10 * infCurve s + K.muIl10 * K.qIl10| ≤
        |K.alphaIl10| * mSI + |K.muIl10 * K.qIl10| :=
      (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; gcongr) le_rfl)
    dsimp only [cytZeroBound]
    linarith
  have hz_bound : ∀ t ∈ Icc 0 T, ‖z t‖ ≤ mCyt := fun t ht ↦ by
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₂ := fun _ _ ↦ (0 : CytVec)) (x₂ := fun _ ↦ (0 : CytVec))
      hCara hz_cont continuousOn_const integrableOn_zero
      (fun r hr ↦ by rw [hz_init]; exact hz_sol r hr)
      (fun _ _ ↦ by simp) t ht
    simp only [hz_init, sub_zero] at hgr
    have hi_norm : IntervalIntegrable (fun s ↦ ‖cytRHS K (infCurve s) 0‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hCara.integrableOn_zero.mono_set (Icc_subset_Icc_right ht.2)).norm
    have hint_le : (∫ s in (0 : ℝ)..t, ‖cytRHS K (infCurve s) 0‖) ≤ cytZeroBound K mSI * T := by
      have h1 : (∫ s in (0 : ℝ)..t, ‖cytRHS K (infCurve s) 0‖) ≤
          ∫ _ in (0 : ℝ)..t, cytZeroBound K mSI :=
        intervalIntegral.integral_mono_on ht.1 hi_norm intervalIntegrable_const
          fun s hs ↦ h0_norm s ⟨hs.1, hs.2.trans ht.2⟩
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      have hZ0 : 0 ≤ cytZeroBound K mSI := by dsimp only [cytZeroBound]; positivity
      nlinarith [ht.2]
    have hexp_le : Real.exp (∫ _ in (0 : ℝ)..t, cytLipConst K mSI) ≤
        Real.exp (cytLipConst K mSI * T) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hL0 : 0 ≤ cytLipConst K mSI := by dsimp only [cytLipConst]; positivity
      exact Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have hbase_nn : 0 ≤ ‖z₀‖ + ∫ s in (0 : ℝ)..t, ‖cytRHS K (infCurve s) 0‖ :=
      add_nonneg (norm_nonneg _)
        (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _)
    calc ‖z t‖
        ≤ (‖z₀‖ + ∫ s in (0 : ℝ)..t, ‖cytRHS K (infCurve s) 0‖) *
            Real.exp (∫ _ in (0 : ℝ)..t, cytLipConst K mSI) := hgr
      _ ≤ (‖z₀‖ + cytZeroBound K mSI * T) * Real.exp (cytLipConst K mSI * T) :=
          mul_le_mul (add_le_add le_rfl hint_le) hexp_le (Real.exp_nonneg _)
            (hbase_nn.trans (add_le_add le_rfl hint_le))
  exact ⟨z, hz_ac, hz_sol, hz_bound,
    fun z' hz'_cont hz'_sol ↦ hCara.eqOn_forwardSol_of_eq_add_intervalIntegral hz'_cont hz'_sol⟩

/-! ### 2. Block Projections, Block Assembly, and Uniform 11-Compartment Bound -/

/-- Continuous linear block projection onto the 2 pharmacokinetic coordinates $(c_1, c_2)$. -/
noncomputable def projPkCLM : CompartmentVec →L[ℝ] PkVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![concPlasma x, concAction x]
      map_add' := fun x y ↦ by ext j; fin_cases j <;> simp [concPlasma_def, concAction_def]
      map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp [concPlasma_def, concAction_def] }

@[simp]
theorem projPkCLM_apply_zero (x : CompartmentVec) :
    (projPkCLM x).ofLp 0 = concPlasma x := by rfl

@[simp]
theorem projPkCLM_apply_one (x : CompartmentVec) :
    (projPkCLM x).ofLp 1 = concAction x := by rfl

/-- Continuous linear block projection onto the 3 cellular-bacterial coordinates $(S, I, B)$. -/
noncomputable def projSibCLM : CompartmentVec →L[ℝ] SibVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![susceptible x, infected x, bacteria x]
      map_add' := fun x y ↦ by
        ext j; fin_cases j <;> simp [susceptible_def, infected_def, bacteria_def]
      map_smul' := fun c x ↦ by
        ext j; fin_cases j <;> simp [susceptible_def, infected_def, bacteria_def] }

@[simp]
theorem projSibCLM_apply_zero (x : CompartmentVec) :
    (projSibCLM x).ofLp 0 = susceptible x := by rfl

@[simp]
theorem projSibCLM_apply_one (x : CompartmentVec) :
    (projSibCLM x).ofLp 1 = infected x := by rfl

@[simp]
theorem projSibCLM_apply_two (x : CompartmentVec) :
    (projSibCLM x).ofLp 2 = bacteria x := by rfl

/-- Continuous linear block projection onto the 6 cytokine coordinates
$(I_\gamma, T_\alpha, I_{10}, I_{12}, I_{15}, I_{17})$. -/
noncomputable def projCytCLM : CompartmentVec →L[ℝ] CytVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (WithLp.equiv 2 (Fin 6 → ℝ)).symm fun j ↦ x.ofLp ⟨j.val + 5, by omega⟩
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl }

theorem projCytCLM_ofLp (x : CompartmentVec) (j : Fin 6) :
    (projCytCLM x).ofLp j = x.ofLp ⟨j.val + 5, by omega⟩ := by rfl

private noncomputable def inclPkCLM : PkVec →L[ℝ] CompartmentVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ mkCompartmentVec ![z.ofLp 0, z.ofLp 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      map_add' := fun x y ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun c x ↦ by ext k; fin_cases k <;> simp }

private noncomputable def inclSibCLM : SibVec →L[ℝ] CompartmentVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ mkCompartmentVec ![0, 0, z.ofLp 0, z.ofLp 1, z.ofLp 2, 0, 0, 0, 0, 0, 0]
      map_add' := fun x y ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun c x ↦ by ext k; fin_cases k <;> simp }

private noncomputable def inclCytCLM : CytVec →L[ℝ] CompartmentVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ mkCompartmentVec
        ![0, 0, 0, 0, 0, z.ofLp 0, z.ofLp 1, z.ofLp 2, z.ofLp 3, z.ofLp 4, z.ofLp 5]
      map_add' := fun x y ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun c x ↦ by ext k; fin_cases k <;> simp }

/-- Assembly of pharmacokinetic, cellular-bacterial, and cytokine block vectors into `ℝ¹¹`. -/
noncomputable def assembleCompartmentVec (zPk : PkVec) (zSib : SibVec)
    (zCyt : CytVec) : CompartmentVec :=
  mkCompartmentVec ![
    zPk.ofLp 0, zPk.ofLp 1,
    zSib.ofLp 0, zSib.ofLp 1, zSib.ofLp 2,
    zCyt.ofLp 0, zCyt.ofLp 1, zCyt.ofLp 2, zCyt.ofLp 3, zCyt.ofLp 4, zCyt.ofLp 5
  ]

private lemma assembleCompartmentVec_eq_add (zPk : PkVec) (zSib : SibVec) (zCyt : CytVec) :
    assembleCompartmentVec zPk zSib zCyt =
      inclPkCLM zPk + inclSibCLM zSib + inclCytCLM zCyt := by
  ext k
  fin_cases k <;> simp [assembleCompartmentVec, inclPkCLM, inclSibCLM, inclCytCLM]

theorem assembleCompartmentVec_proj (x : CompartmentVec) :
    assembleCompartmentVec (projPkCLM x) (projSibCLM x) (projCytCLM x) = x := by
  ext k
  fin_cases k <;>
    simp [assembleCompartmentVec, concPlasma_def, concAction_def, susceptible_def,
      infected_def, bacteria_def, projCytCLM_ofLp]

theorem norm_compartmentVec_le_blocks (x : CompartmentVec) :
    ‖x‖ ≤ ‖projPkCLM x‖ + ‖projSibCLM x‖ + ‖projCytCLM x‖ := by
  have h11 : ‖x‖ ^ 2 = ‖projPkCLM x‖ ^ 2 + ‖projSibCLM x‖ ^ 2 + ‖projCytCLM x‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2]
    iterate 9 rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_six]
    have i1 : (0 : Fin 10).succ = 1 := rfl
    have i2 : (0 : Fin 9).succ.succ = 2 := rfl
    have i3 : (0 : Fin 8).succ.succ.succ = 3 := rfl
    have i4 : (0 : Fin 7).succ.succ.succ.succ = 4 := rfl
    have i5 : (0 : Fin 6).succ.succ.succ.succ.succ = 5 := rfl
    have i6 : (0 : Fin 5).succ.succ.succ.succ.succ.succ = 6 := rfl
    have i7 : (0 : Fin 4).succ.succ.succ.succ.succ.succ.succ = 7 := rfl
    have i8 : (0 : Fin 3).succ.succ.succ.succ.succ.succ.succ.succ = 8 := rfl
    have i9 : (0 : Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ = 9 := rfl
    have i10 : (1 : Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ = 10 := rfl
    have c0 : (projCytCLM x).ofLp 0 = x.ofLp 5 := rfl
    have c1 : (projCytCLM x).ofLp 1 = x.ofLp 6 := rfl
    have c2 : (projCytCLM x).ofLp 2 = x.ofLp 7 := rfl
    have c3 : (projCytCLM x).ofLp 3 = x.ofLp 8 := rfl
    have c4 : (projCytCLM x).ofLp 4 = x.ofLp 9 := rfl
    have c5 : (projCytCLM x).ofLp 5 = x.ofLp 10 := rfl
    simp only [i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, c0, c1, c2, c3, c4, c5,
      projPkCLM_apply_zero, projPkCLM_apply_one, projSibCLM_apply_zero,
      projSibCLM_apply_one, projSibCLM_apply_two, concPlasma_def, concAction_def,
      susceptible_def, infected_def, bacteria_def]
    ring
  have hnn : 0 ≤ ‖projPkCLM x‖ + ‖projSibCLM x‖ + ‖projCytCLM x‖ := by positivity
  have hsq : ‖x‖ ^ 2 ≤ (‖projPkCLM x‖ + ‖projSibCLM x‖ + ‖projCytCLM x‖) ^ 2 := by
    rw [h11]
    nlinarith [norm_nonneg (projPkCLM x), norm_nonneg (projSibCLM x), norm_nonneg (projCytCLM x)]
  nlinarith [norm_nonneg x]

/-- Explicit control-independent upper bound on `‖x t‖` on `[0, T]` given maximal total drug input
rate `mDrug`. -/
noncomputable def compartmentNormBound (K : LepraReactionKinetics) (T mDrug : ℝ)
    (x₀ : CompartmentVec) : ℝ :=
  let mC1 := concPlasma x₀ + (mDrug / K.vPlasma) * T
  let mC2 := concAction x₀ + K.k12 * (K.vPlasma / K.vAction) * mC1 * T
  let mSI := susceptible x₀ + infected x₀ + K.omega * T
  let mB := bacteria x₀ + K.alpha * mSI * T
  let mCyt := (‖projCytCLM x₀‖ + cytZeroBound K mSI * T) * Real.exp (cytLipConst K mSI * T)
  (mC1 + mC2) + (mSI + mB) + mCyt

theorem projPk_coreCompartmentRHS (K : LepraReactionKinetics) (drugSum c1Tox : ℝ)
    (x : CompartmentVec) :
    projPkCLM (coreCompartmentRHS K drugSum c1Tox x) =
      pkDrift K (projPkCLM x) +
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![drugSum / K.vPlasma, 0] := by
  ext j
  fin_cases j
  · simp [pkDrift_def]; ring
  · simp [pkDrift_def]

theorem projSib_coreCompartmentRHS (K : LepraReactionKinetics) (drugSum c1Tox : ℝ)
    (x : CompartmentVec) :
    projSibCLM (coreCompartmentRHS K drugSum c1Tox x) =
      sibRHS K c1Tox (concAction x) (projSibCLM x) := by
  ext j
  fin_cases j <;> simp [sibRHS_def]

theorem projCyt_coreCompartmentRHS (K : LepraReactionKinetics) (drugSum c1Tox : ℝ)
    (x : CompartmentVec) :
    projCytCLM (coreCompartmentRHS K drugSum c1Tox x) =
      cytRHS K (infected x) (projCytCLM x) := by
  ext j
  fin_cases j <;>
    simp [projCytCLM_ofLp, cytRHS, coreCompartmentRHS_def, ifnGamma_def, tnfAlpha_def,
      il10_def, il12_def, il15_def, il17_def]

theorem integrableOn_coreCompartmentRHS {K : LepraReactionKinetics}
    (hK : NonnegKinetics K) {T mDrug mTox : ℝ}
    {drugSum c1Tox : ℝ → ℝ}
    (hDrug_m : AEStronglyMeasurable drugSum (volume.restrict (Icc 0 T)))
    (hTox_m : AEStronglyMeasurable c1Tox (volume.restrict (Icc 0 T)))
    (hDrug_b : ∀ t ∈ Icc 0 T, |drugSum t| ≤ mDrug)
    (hTox_b : ∀ t ∈ Icc 0 T, |c1Tox t| ≤ mTox)
    {y : ℝ → CompartmentVec} (hy : ContinuousOn y (Icc 0 T)) :
    IntegrableOn (fun s ↦ coreCompartmentRHS K (drugSum s) (c1Tox s) (y s)) (Icc 0 T) := by
  rcases isEmpty_or_nonempty (Icc (0 : ℝ) T) with hemp | hne
  · rw [Set.isEmpty_coe_sort.mp hemp]; exact integrableOn_empty
  have hT : 0 ≤ T := let ⟨_, hs⟩ := hne; hs.1.trans hs.2
  have hc2_cont : ContinuousOn (fun s ↦ concAction (y s)) (Icc 0 T) := by
    simp_rw [concAction_def]; exact (PiLp.continuous_apply 2 _ 1).comp_continuousOn hy
  obtain ⟨M_eff, hM_eff⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_thresholdExcess K.cMin).comp_continuousOn hc2_cont)
  have heff_b : ∀ s ∈ Icc 0 T, thresholdExcess (concAction (y s)) K.cMin ≤ max M_eff 0 :=
    fun s hs ↦ (le_abs_self _).trans ((hM_eff s hs).trans (le_max_left _ _))
  have hI_cont : ContinuousOn (fun s ↦ infected (y s)) (Icc 0 T) := by
    simp_rw [infected_def]; exact (PiLp.continuous_apply 2 _ 3).comp_continuousOn hy
  obtain ⟨M_I, hM_I⟩ := isCompact_Icc.exists_bound_of_continuousOn hI_cont
  have hI_b : ∀ s ∈ Icc 0 T, |infected (y s)| ≤ max M_I 0 := fun s hs ↦
    (hM_I s hs).trans (le_max_left _ _)
  have hpk_int : IntegrableOn
      (fun s ↦ projPkCLM (coreCompartmentRHS K (drugSum s) (c1Tox s) (y s))) (Icc 0 T) := by
    have hdrift : IntegrableOn (fun s ↦ pkDrift K (projPkCLM (y s))) (Icc 0 T) := by
      obtain ⟨_, hL⟩ := lipschitzWith_pkDrift K
      exact (hL.continuous.comp_continuousOn (projPkCLM.continuous.comp_continuousOn hy)
        ).integrableOn_Icc
    let e1 : PkVec := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    have hin : IntegrableOn (fun s ↦ (drugSum s / K.vPlasma) • e1) (Icc 0 T) := by
      have hm_in : AEStronglyMeasurable (fun s ↦ (drugSum s / K.vPlasma) • e1)
          (volume.restrict (Icc 0 T)) := by
        simpa only [div_eq_mul_inv] using (hDrug_m.mul_const K.vPlasma⁻¹).smul_const e1
      refine (integrableOn_const (C := (max mDrug 0 / K.vPlasma) * ‖e1‖)
        (hs := measure_Icc_lt_top.ne)).mono' hm_in ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hV1 := ((nonnegKinetics_iff K).mp hK).1
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hV1]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right ((hDrug_b s hs).trans (le_max_left _ _)) hV1.le)
        (norm_nonneg _)
    refine (hdrift.add hin).congr_fun (fun s _ ↦ ?_) measurableSet_Icc
    rw [projPk_coreCompartmentRHS]
    ext j; fin_cases j <;> simp [e1, div_eq_mul_inv]
  have hsib_int : IntegrableOn
      (fun s ↦ projSibCLM (coreCompartmentRHS K (drugSum s) (c1Tox s) (y s))) (Icc 0 T) := by
    refine (integrableOn_sibRHS_of_continuousOn hK hTox_m
      (hc2_cont.aestronglyMeasurable measurableSet_Icc) hTox_b heff_b
      (projSibCLM.continuous.comp_continuousOn hy)).congr_fun
      (fun s _ ↦ (projSib_coreCompartmentRHS K _ _ _).symm) measurableSet_Icc
  have hcyt_int : IntegrableOn
      (fun s ↦ projCytCLM (coreCompartmentRHS K (drugSum s) (c1Tox s) (y s))) (Icc 0 T) := by
    have hCara := isCaratheodoryLipschitzOn_cytRHS K hT (le_max_right M_I 0) hI_cont hI_b
    exact (hCara.integrableOn_comp (projCytCLM.continuous.comp_continuousOn hy)).congr_fun
      (fun s _ ↦ (projCyt_coreCompartmentRHS K _ _ _).symm) measurableSet_Icc
  have hsum_int : IntegrableOn
      (fun s ↦ inclPkCLM (projPkCLM (coreCompartmentRHS K (drugSum s) (c1Tox s) (y s))) +
        inclSibCLM (projSibCLM (coreCompartmentRHS K (drugSum s) (c1Tox s) (y s))) +
        inclCytCLM (projCytCLM (coreCompartmentRHS K (drugSum s) (c1Tox s) (y s))))
      (Icc 0 T) :=
    ((inclPkCLM.integrableOn_comp hpk_int).add (inclSibCLM.integrableOn_comp hsib_int)).add
      (inclCytCLM.integrableOn_comp hcyt_int)
  refine hsum_int.congr_fun (fun s _ ↦ ?_) measurableSet_Icc
  dsimp only
  rw [← assembleCompartmentVec_eq_add, assembleCompartmentVec_proj]

/-! ### 3. Core Cascade Well-Posedness and Single/Delay Specializations -/

private lemma exists_downstream_and_assemble {K : LepraReactionKinetics} (hK : NonnegKinetics K)
    {T Δ mDrug mTox : ℝ} (hT : 0 ≤ T) (hmTox : 0 ≤ mTox)
    {x₀ : CompartmentVec} (hx₀ : NonnegCoreCompartments x₀)
    {φ : ℝ → ℝ} (hφ0 : φ 0 = concPlasma x₀)
    {drugSum : ℝ → ℝ} (hDrug_m : AEStronglyMeasurable drugSum (volume.restrict (Icc 0 T)))
    (hDrug_b : ∀ s ∈ Icc 0 T, 0 ≤ drugSum s ∧ drugSum s ≤ mDrug)
    {zPk : ℝ → PkVec} (hzPk_ac : AbsolutelyContinuousOnInterval zPk 0 T)
    (hzPk_sol : ∀ t ∈ Icc 0 T, zPk t = projPkCLM x₀ + ∫ s in (0 : ℝ)..t,
      (pkDrift K (zPk s) + (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![drugSum s / K.vPlasma, 0]))
    (hzPk_b : ∀ t ∈ Icc 0 T,
      0 ≤ (zPk t).ofLp 0 ∧ (zPk t).ofLp 0 ≤ concPlasma x₀ + (mDrug / K.vPlasma) * T ∧
      0 ≤ (zPk t).ofLp 1 ∧
      (zPk t).ofLp 1 ≤ concAction x₀ +
        K.k12 * (K.vPlasma / K.vAction) * (concPlasma x₀ + (mDrug / K.vPlasma) * T) * T)
    (hzPk_uniq : ∀ w : ℝ → PkVec, ContinuousOn w (Icc 0 T) →
      (∀ t ∈ Icc 0 T, w t = projPkCLM x₀ + ∫ s in (0 : ℝ)..t,
        (pkDrift K (w s) + (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![drugSum s / K.vPlasma, 0])) →
      EqOn w zPk (Icc 0 T))
    {c1Tox : ℝ → ℝ} (hc1Tox_cont : ContinuousOn c1Tox (Icc 0 T))
    (hc1Tox_b : ∀ s ∈ Icc 0 T, 0 ≤ c1Tox s ∧ c1Tox s ≤ mTox) :
    ∃ x : ℝ → CompartmentVec,
      (∀ s ∈ Icc (-Δ) 0, concPlasma (x s) = φ s) ∧
      (∀ r : ℝ, concPlasma (x r) = if r < 0 then φ r else (zPk r).ofLp 0) ∧
      AbsolutelyContinuousOnInterval x 0 T ∧
      (∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t,
        coreCompartmentRHS K (drugSum s) (c1Tox s) (x s)) ∧
      (∀ t ∈ Icc 0 T, NonnegCoreCompartments (x t)) ∧
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ compartmentNormBound K T mDrug x₀) ∧
      ∀ (y : ℝ → CompartmentVec) (yTox : ℝ → ℝ),
        ContinuousOn y (Icc 0 T) → ContinuousOn yTox (Icc 0 T) →
        (∀ t ∈ Icc 0 T, y t = x₀ + ∫ s in (0 : ℝ)..t,
          coreCompartmentRHS K (drugSum s) (yTox s) (y s)) →
        (EqOn (fun t ↦ projPkCLM (y t)) zPk (Icc 0 T) → EqOn yTox c1Tox (Icc 0 T)) →
        EqOn y x (Icc 0 T) := by
  rcases (nonnegCoreCompartments_iff x₀).mp hx₀ with ⟨-, -, hS₀, hI₀, hB₀⟩
  have hzPk_cont : ContinuousOn zPk (Icc 0 T) := uIcc_of_le hT ▸ hzPk_ac.continuousOn
  have hzPk0 : zPk 0 = projPkCLM x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hzPk_sol 0 (left_mem_Icc.mpr hT)
  set mC1 : ℝ := concPlasma x₀ + (mDrug / K.vPlasma) * T
  set mC2 : ℝ := concAction x₀ + K.k12 * (K.vPlasma / K.vAction) * mC1 * T
  set mEff : ℝ := max (mC2 - K.cMin) 0
  have hc2_eff : ∀ s ∈ Icc 0 T, thresholdExcess ((zPk s).ofLp 1) K.cMin ≤ mEff := fun s hs ↦ by
    rw [thresholdExcess_eq_max]
    exact max_le_max_right 0 (sub_le_sub_right (hzPk_b s hs).2.2.2 K.cMin)
  obtain ⟨zSib, hzSib_ac, hzSib_sol, hzSib_b, hzSib_uniq⟩ :=
    existsUnique_sib_sol hK hT hmTox (le_max_right (mC2 - K.cMin) 0)
      (hc1Tox_cont.aestronglyMeasurable measurableSet_Icc)
      (show ContinuousOn (fun s ↦ (zPk s).ofLp 1) (Icc 0 T) from
        (PiLp.continuous_apply 2 _ 1).comp_continuousOn hzPk_cont)
      hc1Tox_b hc2_eff (w₀ := projSibCLM x₀)
      (by simp [hS₀]) (by simp [hI₀]) (by simp [hB₀])
  have hzSib_cont : ContinuousOn zSib (Icc 0 T) := uIcc_of_le hT ▸ hzSib_ac.continuousOn
  set mSI : ℝ := susceptible x₀ + infected x₀ + K.omega * T
  set mB : ℝ := bacteria x₀ + K.alpha * mSI * T
  have hmSI_nn : 0 ≤ mSI := by
    have hω := ((nonnegKinetics_iff K).mp hK).2.2.2.2.2.1
    dsimp only [mSI]; positivity
  have hI_abs : ∀ s ∈ Icc 0 T, |(zSib s).ofLp 1| ≤ mSI := fun s hs ↦ by
    have hb := hzSib_b s hs
    simp only [projSibCLM_apply_zero, projSibCLM_apply_one] at hb
    rw [abs_of_nonneg hb.2.1]; linarith [hb.1, hb.2.2.2.1]
  obtain ⟨zCyt, hzCyt_ac, hzCyt_sol, hzCyt_b, hzCyt_uniq⟩ :=
    existsUnique_cyt_sol K hT hmSI_nn
      (show ContinuousOn (fun s ↦ (zSib s).ofLp 1) (Icc 0 T) from
        (PiLp.continuous_apply 2 _ 1).comp_continuousOn hzSib_cont)
      hI_abs (projCytCLM x₀)
  have hzCyt_cont : ContinuousOn zCyt (Icc 0 T) := uIcc_of_le hT ▸ hzCyt_ac.continuousOn
  let x : ℝ → CompartmentVec := fun t ↦
    if t < 0 then mkCompartmentVec ![φ t, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    else assembleCompartmentVec (zPk t) (zSib t) (zCyt t)
  have hx_hist : ∀ s ∈ Icc (-Δ) 0, concPlasma (x s) = φ s := fun s hs ↦ by
    by_cases hlt : s < 0
    · simp [x, hlt]
    · have hs0 : s = 0 := le_antisymm hs.2 (not_lt.mp hlt)
      subst hs0; simp [x, assembleCompartmentVec, hzPk0, hφ0]
  have hx_c1Ext : ∀ r : ℝ, concPlasma (x r) = if r < 0 then φ r else (zPk r).ofLp 0 := fun r ↦ by
    by_cases hlt : r < 0 <;> simp [x, hlt, assembleCompartmentVec]
  have hx_on_Icc : ∀ t ∈ Icc 0 T, x t = assembleCompartmentVec (zPk t) (zSib t) (zCyt t) :=
    fun t ht ↦ by simp [x, not_lt.mpr ht.1]
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    have hasm_cont : ContinuousOn
        (fun t ↦ assembleCompartmentVec (zPk t) (zSib t) (zCyt t)) (Icc 0 T) := by
      simp_rw [assembleCompartmentVec_eq_add]
      exact ((inclPkCLM.continuous.comp_continuousOn hzPk_cont).add
        (inclSibCLM.continuous.comp_continuousOn hzSib_cont)).add
        (inclCytCLM.continuous.comp_continuousOn hzCyt_cont)
    exact hasm_cont.congr hx_on_Icc
  have hDrug_abs : ∀ s ∈ Icc 0 T, |drugSum s| ≤ mDrug := fun s hs ↦ by
    rw [abs_of_nonneg (hDrug_b s hs).1]; exact (hDrug_b s hs).2
  have hc1Tox_abs : ∀ s ∈ Icc 0 T, |c1Tox s| ≤ mTox := fun s hs ↦ by
    rw [abs_of_nonneg (hc1Tox_b s hs).1]; exact (hc1Tox_b s hs).2
  have hvel_int : IntegrableOn
      (fun s ↦ coreCompartmentRHS K (drugSum s) (c1Tox s) (x s)) (Icc 0 T) :=
    integrableOn_coreCompartmentRHS hK hDrug_m
      (hc1Tox_cont.aestronglyMeasurable measurableSet_Icc) hDrug_abs hc1Tox_abs hx_cont
  have hx_sol : ∀ t ∈ Icc 0 T,
      x t = x₀ + ∫ s in (0 : ℝ)..t, coreCompartmentRHS K (drugSum s) (c1Tox s) (x s) := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hvi : IntervalIntegrable
        (fun s ↦ coreCompartmentRHS K (drugSum s) (c1Tox s) (x s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hvel_int.mono_set hsub)
    have hpk_comm : projPkCLM (x₀ + ∫ s in (0 : ℝ)..t,
        coreCompartmentRHS K (drugSum s) (c1Tox s) (x s)) = zPk t := by
      rw [map_add, ← projPkCLM.intervalIntegral_comp_comm hvi, hzPk_sol t ht]
      congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [projPk_coreCompartmentRHS, hx_on_Icc s (hsub (uIcc_of_le ht.1 ▸ hs))]
      congr 2; ext j; fin_cases j <;> simp [assembleCompartmentVec]
    have hsib_comm : projSibCLM (x₀ + ∫ s in (0 : ℝ)..t,
        coreCompartmentRHS K (drugSum s) (c1Tox s) (x s)) = zSib t := by
      rw [map_add, ← projSibCLM.intervalIntegral_comp_comm hvi, hzSib_sol t ht]
      congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [projSib_coreCompartmentRHS, hx_on_Icc s (hsub (uIcc_of_le ht.1 ▸ hs))]
      congr 1; ext j; fin_cases j <;> simp [assembleCompartmentVec]
    have hcyt_comm : projCytCLM (x₀ + ∫ s in (0 : ℝ)..t,
        coreCompartmentRHS K (drugSum s) (c1Tox s) (x s)) = zCyt t := by
      rw [map_add, ← projCytCLM.intervalIntegral_comp_comm hvi, hzCyt_sol t ht]
      congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [projCyt_coreCompartmentRHS, hx_on_Icc s (hsub (uIcc_of_le ht.1 ▸ hs))]
      congr 1; ext j; fin_cases j <;> simp [projCytCLM_ofLp, assembleCompartmentVec]
    rw [hx_on_Icc t ht, ← hpk_comm, ← hsib_comm, ← hcyt_comm, assembleCompartmentVec_proj]
  have hx0 : x 0 = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hx_sol 0 (left_mem_Icc.mpr hT)
  have hx_ac : AbsolutelyContinuousOnInterval x 0 T :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
      hvel_int).mpr fun t ht ↦ by rw [hx0]; exact hx_sol t ht).1
  have hx_nn : ∀ t ∈ Icc 0 T, NonnegCoreCompartments (x t) := fun t ht ↦ by
    rw [nonnegCoreCompartments_iff, hx_on_Icc t ht]
    have hpk := hzPk_b t ht
    have hsib := hzSib_b t ht
    simp only [assembleCompartmentVec, concPlasma_mk, concAction_mk, susceptible_mk,
      infected_mk, bacteria_mk]
    exact ⟨hpk.1, hpk.2.2.1, hsib.1, hsib.2.1, hsib.2.2.1⟩
  have hx_norm : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ compartmentNormBound K T mDrug x₀ := fun t ht ↦ by
    have h1 := norm_compartmentVec_le_blocks (x t)
    have hpk_eq : projPkCLM (x t) = zPk t := by
      rw [hx_on_Icc t ht]; ext j; fin_cases j <;> simp [assembleCompartmentVec]
    have hsib_eq : projSibCLM (x t) = zSib t := by
      rw [hx_on_Icc t ht]; ext j; fin_cases j <;> simp [assembleCompartmentVec]
    have hcyt_eq : projCytCLM (x t) = zCyt t := by
      rw [hx_on_Icc t ht]
      ext j; fin_cases j <;> simp [projCytCLM_ofLp, assembleCompartmentVec]
    rw [hpk_eq, hsib_eq, hcyt_eq] at h1
    have hpk_n : ‖zPk t‖ ≤ mC1 + mC2 := by
      have hb := hzPk_b t ht
      calc ‖zPk t‖
          ≤ ∑ j : Fin 2, |(zPk t).ofLp j| := by
            simpa only [WithLp.equiv_symm_apply] using norm_symm_le_sum (zPk t).ofLp
        _ = |(zPk t).ofLp 0| + |(zPk t).ofLp 1| := Fin.sum_univ_two _
        _ ≤ mC1 + mC2 := by
            rw [abs_of_nonneg hb.1, abs_of_nonneg hb.2.2.1]; exact add_le_add hb.2.1 hb.2.2.2
    have hsib_n : ‖zSib t‖ ≤ mSI + mB := by
      have hb := hzSib_b t ht
      simp only [projSibCLM_apply_zero, projSibCLM_apply_one, projSibCLM_apply_two] at hb
      calc ‖zSib t‖
          ≤ ∑ j : Fin 3, |(zSib t).ofLp j| := by
            simpa only [WithLp.equiv_symm_apply] using norm_symm_le_sum (zSib t).ofLp
        _ = |(zSib t).ofLp 0| + |(zSib t).ofLp 1| + |(zSib t).ofLp 2| := Fin.sum_univ_three _
        _ ≤ mSI + mB := by
            rw [abs_of_nonneg hb.1, abs_of_nonneg hb.2.1, abs_of_nonneg hb.2.2.1]
            linarith [hb.2.2.2.1, hb.2.2.2.2]
    have hcyt_n := hzCyt_b t ht
    dsimp only [compartmentNormBound]
    linarith
  refine ⟨x, hx_hist, hx_c1Ext, hx_ac, hx_sol, hx_nn, hx_norm, ?_⟩
  intro y yTox hy_cont hyTox_cont hy_sol htox_from_pk
  obtain ⟨M_yTox, hM_yTox⟩ := isCompact_Icc.exists_bound_of_continuousOn hyTox_cont
  have hy_vel_int := integrableOn_coreCompartmentRHS hK hDrug_m
    (hyTox_cont.aestronglyMeasurable measurableSet_Icc) hDrug_abs hM_yTox hy_cont
  have hy_pk_eq : EqOn (fun t ↦ projPkCLM (y t)) zPk (Icc 0 T) := by
    refine hzPk_uniq _ (projPkCLM.continuous.comp_continuousOn hy_cont) fun t ht ↦ ?_
    have hvi : IntervalIntegrable
        (fun s ↦ coreCompartmentRHS K (drugSum s) (yTox s) (y s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hy_vel_int.mono_set (Icc_subset_Icc_right ht.2))
    rw [hy_sol t ht, map_add, ← projPkCLM.intervalIntegral_comp_comm hvi]
    congr 1; refine intervalIntegral.integral_congr fun _ _ ↦ projPk_coreCompartmentRHS K _ _ _
  have hyTox_eq : EqOn yTox c1Tox (Icc 0 T) := htox_from_pk hy_pk_eq
  have hy_sib_eq : EqOn (fun t ↦ projSibCLM (y t)) zSib (Icc 0 T) := by
    refine hzSib_uniq _ (projSibCLM.continuous.comp_continuousOn hy_cont) fun t ht ↦ ?_
    have hvi : IntervalIntegrable
        (fun s ↦ coreCompartmentRHS K (drugSum s) (yTox s) (y s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hy_vel_int.mono_set (Icc_subset_Icc_right ht.2))
    rw [hy_sol t ht, map_add, ← projSibCLM.intervalIntegral_comp_comm hvi]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsT : s ∈ Icc 0 T := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
    have h1 := congrArg (fun v : PkVec ↦ v.ofLp 1) (hy_pk_eq hsT)
    simp only [projPkCLM_apply_one] at h1
    rw [projSib_coreCompartmentRHS, hyTox_eq hsT, h1]
  have hy_cyt_eq : EqOn (fun t ↦ projCytCLM (y t)) zCyt (Icc 0 T) := by
    refine hzCyt_uniq _ (projCytCLM.continuous.comp_continuousOn hy_cont) fun t ht ↦ ?_
    have hvi : IntervalIntegrable
        (fun s ↦ coreCompartmentRHS K (drugSum s) (yTox s) (y s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hy_vel_int.mono_set (Icc_subset_Icc_right ht.2))
    rw [hy_sol t ht, map_add, ← projCytCLM.intervalIntegral_comp_comm hvi]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsT : s ∈ Icc 0 T := ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩
    have hI := congrArg (fun v : SibVec ↦ v.ofLp 1) (hy_sib_eq hsT)
    simp only [projSibCLM_apply_one] at hI
    rw [projCyt_coreCompartmentRHS, hI]
  intro t ht
  have e1 : projPkCLM (y t) = zPk t := hy_pk_eq ht
  have e2 : projSibCLM (y t) = zSib t := hy_sib_eq ht
  have e3 : projCytCLM (y t) = zCyt t := hy_cyt_eq ht
  rw [← assembleCompartmentVec_proj (y t), e1, e2, e3, hx_on_Icc t ht]

/-- Effective 6-drug control vector at time `t` combining delayed first-dosage rates
`(u (t - tau))_{0,1,2}` and instantaneous second-dosage rates `(u t)_{3,4,5}`. -/
noncomputable def effectiveDelayControl (tau : ℝ) (u : ℝ → DelayControlVec) (t : ℝ) :
    DelayControlVec :=
  (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![
    (u (t - tau)).ofLp 0, (u (t - tau)).ofLp 1, (u (t - tau)).ofLp 2,
    (u t).ofLp 3, (u t).ofLp 4, (u t).ofLp 5
  ]

theorem effectiveDelayControl_def (tau : ℝ) (u : ℝ → DelayControlVec) (t : ℝ) :
    effectiveDelayControl tau u t =
      (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![
        (u (t - tau)).ofLp 0, (u (t - tau)).ofLp 1, (u (t - tau)).ofLp 2,
        (u t).ofLp 3, (u t).ofLp 4, (u t).ofLp 5
      ] := by rfl

theorem delayDosageRHS_eq_effectiveDelayControl (K : LepraReactionKinetics)
    (c1DelBoth c1DelTox : ℝ) (x : CompartmentVec) (tau : ℝ) (u : ℝ → DelayControlVec) (t : ℝ) :
    delayDosageRHS K c1DelBoth c1DelTox x (u (t - tau)) (u t) =
      coreCompartmentRHS K
        (((effectiveDelayControl tau u t).ofLp 0 + (effectiveDelayControl tau u t).ofLp 1 +
          (effectiveDelayControl tau u t).ofLp 2) +
          ((effectiveDelayControl tau u t).ofLp 3 + (effectiveDelayControl tau u t).ofLp 4 +
            (effectiveDelayControl tau u t).ofLp 5))
        (c1DelBoth + c1DelTox) x := by rfl

theorem delayDosageLagrangian_eq_effectiveDelayControl (P Q R tau : ℝ) (x : CompartmentVec)
    (u : ℝ → DelayControlVec) (t : ℝ) :
    delayDosageLagrangian P Q R x (u (t - tau)) (u t) =
      delayDosageLagrangian P Q R x (effectiveDelayControl tau u t)
        (effectiveDelayControl tau u t) := by rfl

/-- Admissibility of `effectiveDelayControl tau u` on `[0, T]` when `u` is admissible on `[0, T]`
and agrees on `Ico (-tau) 0` with an admissible pre-initial history `ψ`. -/
theorem isAdmissibleControlOn_effectiveDelayControl {T tau : ℝ} (htau : 0 ≤ tau)
    {dMax : Fin 6 → ℝ} {ψ u : ℝ → DelayControlVec}
    (hψ : ODE.IsAdmissibleControlOn (delayControlBox dMax) (-tau) 0 ψ)
    (hu : ODE.IsAdmissibleControlOn (delayControlBox dMax) 0 T u)
    (hu_hist : ∀ s ∈ Ico (-tau) 0, u s = ψ s) :
    ODE.IsAdmissibleControlOn (delayControlBox dMax) 0 T (effectiveDelayControl tau u) := by
  obtain ⟨ψ_m, hψ_meas, _, hψ_ae⟩ := hψ.exists_measurable_ae_eq
  obtain ⟨u_m, hu_meas, _, hu_ae⟩ := hu.exists_measurable_ae_eq
  let paste_m : ℝ → DelayControlVec := fun r ↦ if r < 0 then ψ_m r else u_m r
  have hpaste_meas : Measurable paste_m := Measurable.ite measurableSet_Iio hψ_meas hu_meas
  let eff_m : ℝ → DelayControlVec := fun t ↦
    (WithLp.equiv 2 (Fin 6 → ℝ)).symm ![
      (paste_m (t - tau)).ofLp 0, (paste_m (t - tau)).ofLp 1, (paste_m (t - tau)).ofLp 2,
      (u_m t).ofLp 3, (u_m t).ofLp 4, (u_m t).ofLp 5
    ]
  have heff_meas : Measurable eff_m := by
    have hshift : Measurable (fun t ↦ paste_m (t - tau)) :=
      hpaste_meas.comp (measurable_id.sub_const tau)
    refine (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun j ↦ ?_)
    fin_cases j
    · exact (PiLp.continuous_apply 2 _ 0).measurable.comp hshift
    · exact (PiLp.continuous_apply 2 _ 1).measurable.comp hshift
    · exact (PiLp.continuous_apply 2 _ 2).measurable.comp hshift
    · exact (PiLp.continuous_apply 2 _ 3).measurable.comp hu_meas
    · exact (PiLp.continuous_apply 2 _ 4).measurable.comp hu_meas
    · exact (PiLp.continuous_apply 2 _ 5).measurable.comp hu_meas
  let E₁ : Set ℝ := {r ∈ Icc (-tau) 0 | ψ_m r ≠ ψ r}
  let E₂ : Set ℝ := {r ∈ Icc 0 T | u_m r ≠ u r}
  have hE₁_null : volume E₁ = 0 := by
    have h0 : volume.restrict (Icc (-tau) 0) {r | ψ_m r ≠ ψ r} = 0 := ae_iff.mp hψ_ae
    rwa [Measure.restrict_apply' measurableSet_Icc, Set.inter_comm] at h0
  have hE₂_null : volume E₂ = 0 := by
    have h0 : volume.restrict (Icc 0 T) {r | u_m r ≠ u r} = 0 := ae_iff.mp hu_ae
    rwa [Measure.restrict_apply' measurableSet_Icc, Set.inter_comm] at h0
  have hshift_null : volume ((fun t : ℝ ↦ t + -tau) ⁻¹' (E₁ ∪ E₂)) = 0 :=
    (measurePreserving_add_right (volume : Measure ℝ) (-tau)
      ).quasiMeasurePreserving.preimage_null (measure_union_null hE₁_null hE₂_null)
  have hshift_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T), t + -tau ∉ E₁ ∪ E₂ := by
    rw [ae_iff]
    exact measure_mono_null (fun _ ht ↦ of_not_not ht)
      (nonpos_iff_eq_zero.mp
        ((Measure.restrict_le_self (μ := volume) (s := Icc 0 T) _).trans_eq hshift_null))
  have hae : effectiveDelayControl tau u =ᵐ[volume.restrict (Icc 0 T)] eff_m := by
    filter_upwards [hshift_ae, hu_ae, ae_restrict_mem measurableSet_Icc] with t hnot hu_eq htI
    have hp_eq : u (t - tau) = paste_m (t - tau) := by
      dsimp only [paste_m]
      split_ifs with hlt
      · have hmem_Ico : t - tau ∈ Ico (-tau) 0 := ⟨by linarith [htI.1], hlt⟩
        have hψ_eq : ψ_m (t - tau) = ψ (t - tau) := by
          by_contra hne
          exact hnot (Or.inl ⟨Ico_subset_Icc_self hmem_Ico,
            by simpa only [sub_eq_add_neg] using hne⟩)
        rw [hu_hist _ hmem_Ico, hψ_eq]
      · have hmem_Icc : t - tau ∈ Icc 0 T := ⟨not_lt.mp hlt, by linarith [htI.2]⟩
        have hum_eq : u_m (t - tau) = u (t - tau) := by
          by_contra hne
          exact hnot (Or.inr ⟨hmem_Icc, by simpa only [sub_eq_add_neg] using hne⟩)
        exact hum_eq.symm
    simp only [effectiveDelayControl, eff_m, hp_eq, hu_eq]
  refine ⟨⟨eff_m, heff_meas, hae⟩, fun t ht ↦ ?_⟩
  rw [mem_delayControlBox_iff]
  have h_del : u (t - tau) ∈ delayControlBox dMax := by
    by_cases hlt : t - tau < 0
    · have hmem : t - tau ∈ Ico (-tau) 0 := ⟨by linarith [ht.1], hlt⟩
      rw [hu_hist _ hmem]
      exact hψ.2 _ (Ico_subset_Icc_self hmem)
    · exact hu.2 _ ⟨not_lt.mp hlt, by linarith [ht.2]⟩
  have h_now : u t ∈ delayControlBox dMax := hu.2 t ht
  intro j
  fin_cases j
  · exact (mem_delayControlBox_iff.mp h_del) 0
  · exact (mem_delayControlBox_iff.mp h_del) 1
  · exact (mem_delayControlBox_iff.mp h_del) 2
  · exact (mem_delayControlBox_iff.mp h_now) 3
  · exact (mem_delayControlBox_iff.mp h_now) 4
  · exact (mem_delayControlBox_iff.mp h_now) 5

/-- Continuity of `s ↦ f (s - Δ)` on `Icc c d` from continuity of `f` on `Icc a b`. -/
theorem continuousOn_comp_sub_const {α : Type*} [TopologicalSpace α] {f : ℝ → α}
    {a b c d Δ : ℝ} (hf : ContinuousOn f (Icc a b)) (hlo : a ≤ c - Δ) (hhi : d - Δ ≤ b) :
    ContinuousOn (fun s ↦ f (s - Δ)) (Icc c d) :=
  hf.comp (continuous_id'.sub continuous_const : Continuous fun s : ℝ ↦ s - Δ).continuousOn
    fun _ hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Continuity of shifted plasma concentration `s ↦ concPlasma (y (s - Δ))` on `[0, T]` when `y`
is continuous on `[0, T]` with `y 0 = x₀` and agrees with continuous history `φ` on
`[-Δ_max, 0]` (`0 ≤ Δ ≤ Δ_max`). -/
theorem continuousOn_shifted_concPlasma {T Δ Δ_max : ℝ}
    (hΔ0 : 0 ≤ Δ) (hΔ_le : Δ ≤ Δ_max)
    {x₀ : CompartmentVec} {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Icc (-Δ_max) 0)) (hφ0 : φ 0 = concPlasma x₀)
    {y : ℝ → CompartmentVec} (hy_cont : ContinuousOn y (Icc 0 T)) (hy0 : y 0 = x₀)
    (hy_hist : ∀ r ∈ Icc (-Δ_max) 0, concPlasma (y r) = φ r) :
    ContinuousOn (fun s ↦ concPlasma (y (s - Δ))) (Icc 0 T) := by
  have hy_c1_cont : ContinuousOn (fun r ↦ concPlasma (y r)) (Icc 0 T) := by
    simp_rw [concPlasma_def]; exact (PiLp.continuous_apply 2 _ 0).comp_continuousOn hy_cont
  have hy_ext := continuousOn_paste_zero hφ_cont hy_c1_cont (by rw [hy0, hφ0])
  refine (continuousOn_comp_sub_const (Δ := Δ) hy_ext
    (by linarith) (by linarith)).congr fun s hs ↦ ?_
  dsimp only
  split_ifs with hlt
  · exact hy_hist (s - Δ) ⟨by linarith [hs.1], hlt.le⟩
  · rfl

/-- **Global Carathéodory Well-Posedness, Positivity, and Boundedness (Single-Dosage Model).** -/
theorem existsUnique_singleDosageTrajectory {K : LepraReactionKinetics} (hK : NonnegKinetics K)
    {T tauD : ℝ} (hT : 0 ≤ T) (htauD : 0 ≤ tauD)
    {dMax : Fin 3 → ℝ} (hdMax : ∀ i : Fin 3, 0 ≤ dMax i)
    {x₀ : CompartmentVec} (hx₀ : NonnegCoreCompartments x₀)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc (-tauD) 0))
    (hφ0 : φ 0 = concPlasma x₀) (hφ_nn : ∀ s ∈ Icc (-tauD) 0, 0 ≤ φ s)
    {u : ℝ → SingleControlVec} (hu : ODE.IsAdmissibleControlOn (singleControlBox dMax) 0 T u) :
    let mDrug := dMax 0 + dMax 1 + dMax 2
    ∃ x : ℝ → CompartmentVec,
      IsSingleDosageTrajectory K T tauD x₀ φ u x ∧
      (∀ t ∈ Icc 0 T, NonnegCoreCompartments (x t)) ∧
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ compartmentNormBound K T mDrug x₀) ∧
      ∀ y : ℝ → CompartmentVec, IsSingleDosageTrajectory K T tauD x₀ φ u y →
        EqOn y x (Icc 0 T) := by
  intro mDrug
  have hmDrug : 0 ≤ mDrug := add_nonneg (add_nonneg (hdMax 0) (hdMax 1)) (hdMax 2)
  rcases (nonnegCoreCompartments_iff x₀).mp hx₀ with ⟨hc1₀, hc2₀, -⟩
  let drugSum : ℝ → ℝ := fun s ↦ (u s).ofLp 0 + (u s).ofLp 1 + (u s).ofLp 2
  have hDrug_m : AEStronglyMeasurable drugSum (volume.restrict (Icc 0 T)) := by
    have hm := hu.aestronglyMeasurable
    exact (((PiLp.continuous_apply 2 _ 0).comp_aestronglyMeasurable hm).add
      ((PiLp.continuous_apply 2 _ 1).comp_aestronglyMeasurable hm)).add
      ((PiLp.continuous_apply 2 _ 2).comp_aestronglyMeasurable hm)
  have hDrug_b : ∀ s ∈ Icc 0 T, 0 ≤ drugSum s ∧ drugSum s ≤ mDrug := fun s hs ↦ by
    have hbox := mem_singleControlBox_iff.mp (hu.2 s hs)
    exact ⟨add_nonneg (add_nonneg (hbox 0).1 (hbox 1).1) (hbox 2).1,
      add_le_add (add_le_add (hbox 0).2 (hbox 1).2) (hbox 2).2⟩
  obtain ⟨zPk, hzPk_ac, hzPk_sol, hzPk_b, hzPk_uniq⟩ :=
    existsUnique_pk_sol hK hT hmDrug hDrug_m hDrug_b
      (z₀ := projPkCLM x₀) (by simp [hc1₀]) (by simp [hc2₀])
  have hzPk_cont : ContinuousOn zPk (Icc 0 T) := uIcc_of_le hT ▸ hzPk_ac.continuousOn
  have hzPk0 : zPk 0 = projPkCLM x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hzPk_sol 0 (left_mem_Icc.mpr hT)
  let c1Ext : ℝ → ℝ := fun r ↦ if r < 0 then φ r else (zPk r).ofLp 0
  have hc1Ext_cont : ContinuousOn c1Ext (Icc (-tauD) T) :=
    continuousOn_paste_zero hφ_cont ((PiLp.continuous_apply 2 _ 0).comp_continuousOn hzPk_cont)
      (by rw [hφ0, hzPk0, projPkCLM_apply_zero])
  let c1Tox : ℝ → ℝ := fun s ↦ c1Ext (s - tauD)
  have hc1Tox_cont : ContinuousOn c1Tox (Icc 0 T) :=
    continuousOn_comp_sub_const hc1Ext_cont (by linarith) (by linarith)
  obtain ⟨M_φ, hM_φ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  set mC1 : ℝ := concPlasma x₀ + (mDrug / K.vPlasma) * T
  have hmC1_nn : 0 ≤ mC1 := by
    have hV1 := ((nonnegKinetics_iff K).mp hK).1
    dsimp only [mC1]; positivity
  set mTox : ℝ := max M_φ mC1
  have hc1Tox_b : ∀ s ∈ Icc 0 T, 0 ≤ c1Tox s ∧ c1Tox s ≤ mTox := fun s hs ↦ by
    dsimp only [c1Tox, c1Ext]
    split_ifs with hlt
    · have hmem : s - tauD ∈ Icc (-tauD) 0 := ⟨by linarith [hs.1], hlt.le⟩
      exact ⟨hφ_nn _ hmem,
        (le_abs_self _).trans ((hM_φ _ hmem).trans (le_max_left _ _))⟩
    · have hmem : s - tauD ∈ Icc 0 T := ⟨not_lt.mp hlt, by linarith [hs.2]⟩
      have hb := hzPk_b _ hmem
      simp only [projPkCLM_apply_zero] at hb
      exact ⟨hb.1, hb.2.1.trans (le_max_right _ _)⟩
  obtain ⟨x, hx_hist, hx_c1Ext, hx_ac, hx_sol_core, hx_nn, hx_norm, hx_uniq⟩ :=
    exists_downstream_and_assemble (Δ := tauD) hK hT (hmC1_nn.trans (le_max_right M_φ mC1)) hx₀ hφ0
      hDrug_m hDrug_b hzPk_ac hzPk_sol
      (by simpa only [projPkCLM_apply_zero, projPkCLM_apply_one] using hzPk_b)
      hzPk_uniq hc1Tox_cont hc1Tox_b
  have hx_sol : ∀ t ∈ Icc 0 T,
      x t = x₀ + ∫ s in (0 : ℝ)..t, singleDosageRHS K (concPlasma (x (s - tauD))) (x s) (u s) := by
    intro t ht
    rw [hx_sol_core t ht]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [singleDosageRHS_def, hx_c1Ext]
  refine ⟨x, ⟨hx_hist, hx_ac, hx_sol⟩, hx_nn, hx_norm, ?_⟩
  rintro y ⟨hy_hist, hy_ac, hy_sol⟩
  have hy_cont : ContinuousOn y (Icc 0 T) := uIcc_of_le hT ▸ hy_ac.continuousOn
  have hy0 : y 0 = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hy_sol 0 (left_mem_Icc.mpr hT)
  have hyTox_cont : ContinuousOn (fun s ↦ concPlasma (y (s - tauD))) (Icc 0 T) :=
    continuousOn_shifted_concPlasma htauD le_rfl hφ_cont hφ0 hy_cont hy0 hy_hist
  refine hx_uniq y (fun s ↦ concPlasma (y (s - tauD))) hy_cont hyTox_cont hy_sol fun hpk s hs ↦ ?_
  dsimp only [c1Tox, c1Ext]
  split_ifs with hlt
  · exact hy_hist _ ⟨by linarith [hs.1], hlt.le⟩
  · have hmem : s - tauD ∈ Icc 0 T := ⟨not_lt.mp hlt, by linarith [hs.2]⟩
    have h0 := congrArg (fun v : PkVec ↦ v.ofLp 0) (hpk hmem)
    simpa only [projPkCLM_apply_zero] using h0

/-- **Global Carathéodory Well-Posedness, Positivity, and Boundedness (Two-Dosage Delay Model).** -/
theorem existsUnique_delayDosageTrajectory {K : LepraReactionKinetics} (hK : NonnegKinetics K)
    {T tau tauD : ℝ} (hT : 0 ≤ T) (htau : 0 ≤ tau) (htauD : 0 ≤ tauD)
    {dMax : Fin 6 → ℝ} (hdMax : ∀ j : Fin 6, 0 ≤ dMax j)
    {x₀ : CompartmentVec} (hx₀ : NonnegCoreCompartments x₀)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Icc (-(tau + tauD)) 0))
    (hφ0 : φ 0 = concPlasma x₀) (hφ_nn : ∀ s ∈ Icc (-(tau + tauD)) 0, 0 ≤ φ s)
    {ψ u : ℝ → DelayControlVec}
    (hψ : ODE.IsAdmissibleControlOn (delayControlBox dMax) (-tau) 0 ψ)
    (hu : ODE.IsAdmissibleControlOn (delayControlBox dMax) 0 T u)
    (hu_hist : ∀ s ∈ Ico (-tau) 0, u s = ψ s) :
    let mDrug := (dMax 0 + dMax 1 + dMax 2) + (dMax 3 + dMax 4 + dMax 5)
    ∃ x : ℝ → CompartmentVec,
      IsDelayDosageTrajectory K T tau tauD x₀ φ ψ u x ∧
      (∀ t ∈ Icc 0 T, NonnegCoreCompartments (x t)) ∧
      (∀ t ∈ Icc 0 T, ‖x t‖ ≤ compartmentNormBound K T mDrug x₀) ∧
      ∀ y : ℝ → CompartmentVec, IsDelayDosageTrajectory K T tau tauD x₀ φ ψ u y →
        EqOn y x (Icc 0 T) := by
  intro mDrug
  have hmDrug : 0 ≤ mDrug := add_nonneg
    (add_nonneg (add_nonneg (hdMax 0) (hdMax 1)) (hdMax 2))
    (add_nonneg (add_nonneg (hdMax 3) (hdMax 4)) (hdMax 5))
  rcases (nonnegCoreCompartments_iff x₀).mp hx₀ with ⟨hc1₀, hc2₀, -⟩
  have heff_adm := isAdmissibleControlOn_effectiveDelayControl htau hψ hu hu_hist
  let wEff := effectiveDelayControl tau u
  let drugSum : ℝ → ℝ := fun s ↦
    ((wEff s).ofLp 0 + (wEff s).ofLp 1 + (wEff s).ofLp 2) +
      ((wEff s).ofLp 3 + (wEff s).ofLp 4 + (wEff s).ofLp 5)
  have hDrug_m : AEStronglyMeasurable drugSum (volume.restrict (Icc 0 T)) := by
    have hm := heff_adm.aestronglyMeasurable
    exact ((((PiLp.continuous_apply 2 _ 0).comp_aestronglyMeasurable hm).add
      ((PiLp.continuous_apply 2 _ 1).comp_aestronglyMeasurable hm)).add
      ((PiLp.continuous_apply 2 _ 2).comp_aestronglyMeasurable hm)).add
      ((((PiLp.continuous_apply 2 _ 3).comp_aestronglyMeasurable hm).add
        ((PiLp.continuous_apply 2 _ 4).comp_aestronglyMeasurable hm)).add
        ((PiLp.continuous_apply 2 _ 5).comp_aestronglyMeasurable hm))
  have hDrug_b : ∀ s ∈ Icc 0 T, 0 ≤ drugSum s ∧ drugSum s ≤ mDrug := fun s hs ↦ by
    have hbox := mem_delayControlBox_iff.mp (heff_adm.2 s hs)
    refine ⟨add_nonneg (add_nonneg (add_nonneg (hbox 0).1 (hbox 1).1) (hbox 2).1)
      (add_nonneg (add_nonneg (hbox 3).1 (hbox 4).1) (hbox 5).1), ?_⟩
    exact add_le_add (add_le_add (add_le_add (hbox 0).2 (hbox 1).2) (hbox 2).2)
      (add_le_add (add_le_add (hbox 3).2 (hbox 4).2) (hbox 5).2)
  obtain ⟨zPk, hzPk_ac, hzPk_sol, hzPk_b, hzPk_uniq⟩ :=
    existsUnique_pk_sol hK hT hmDrug hDrug_m hDrug_b
      (z₀ := projPkCLM x₀) (by simp [hc1₀]) (by simp [hc2₀])
  have hzPk_cont : ContinuousOn zPk (Icc 0 T) := uIcc_of_le hT ▸ hzPk_ac.continuousOn
  have hzPk0 : zPk 0 = projPkCLM x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hzPk_sol 0 (left_mem_Icc.mpr hT)
  let c1Ext : ℝ → ℝ := fun r ↦ if r < 0 then φ r else (zPk r).ofLp 0
  have hc1Ext_cont : ContinuousOn c1Ext (Icc (-(tau + tauD)) T) :=
    continuousOn_paste_zero hφ_cont ((PiLp.continuous_apply 2 _ 0).comp_continuousOn hzPk_cont)
      (by rw [hφ0, hzPk0, projPkCLM_apply_zero])
  let c1Tox : ℝ → ℝ := fun s ↦ c1Ext (s - tau - tauD) + c1Ext (s - tauD)
  have hc1Tox_cont : ContinuousOn c1Tox (Icc 0 T) := by
    have h1 : ContinuousOn (fun s ↦ c1Ext (s - tau - tauD)) (Icc 0 T) :=
      (continuousOn_comp_sub_const hc1Ext_cont (Δ := tau + tauD)
        (by linarith) (by linarith)).congr fun s _ ↦ by dsimp; rw [sub_sub]
    have h2 : ContinuousOn (fun s ↦ c1Ext (s - tauD)) (Icc 0 T) :=
      continuousOn_comp_sub_const hc1Ext_cont (Δ := tauD) (by linarith) (by linarith)
    exact h1.add h2
  obtain ⟨M_φ, hM_φ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  set mC1 : ℝ := concPlasma x₀ + (mDrug / K.vPlasma) * T
  have hmC1_nn : 0 ≤ mC1 := by
    have hV1 := ((nonnegKinetics_iff K).mp hK).1
    dsimp only [mC1]; positivity
  set mSingle : ℝ := max M_φ mC1
  have hc1Ext_b : ∀ r ∈ Icc (-(tau + tauD)) T, 0 ≤ c1Ext r ∧ c1Ext r ≤ mSingle := fun r hr ↦ by
    dsimp only [c1Ext]
    split_ifs with hlt
    · have hmem : r ∈ Icc (-(tau + tauD)) 0 := ⟨hr.1, hlt.le⟩
      exact ⟨hφ_nn _ hmem,
        (le_abs_self _).trans ((hM_φ _ hmem).trans (le_max_left _ _))⟩
    · have hmem : r ∈ Icc 0 T := ⟨not_lt.mp hlt, hr.2⟩
      have hb := hzPk_b _ hmem
      simp only [projPkCLM_apply_zero] at hb
      exact ⟨hb.1, hb.2.1.trans (le_max_right _ _)⟩
  set mTox : ℝ := 2 * mSingle
  have hmTox_nn : 0 ≤ mTox := by
    have h := hmC1_nn.trans (le_max_right M_φ mC1)
    dsimp only [mTox]; linarith
  have hc1Tox_b : ∀ s ∈ Icc 0 T, 0 ≤ c1Tox s ∧ c1Tox s ≤ mTox := fun s hs ↦ by
    have hb1 := hc1Ext_b (s - tau - tauD) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hb2 := hc1Ext_b (s - tauD) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨add_nonneg hb1.1 hb2.1, by dsimp [c1Tox, mTox]; linarith [hb1.2, hb2.2]⟩
  obtain ⟨x, hx_hist, hx_c1Ext, hx_ac, hx_sol_core, hx_nn, hx_norm, hx_uniq⟩ :=
    exists_downstream_and_assemble (Δ := tau + tauD) hK hT hmTox_nn hx₀ hφ0
      hDrug_m hDrug_b hzPk_ac hzPk_sol
      (by simpa only [projPkCLM_apply_zero, projPkCLM_apply_one] using hzPk_b)
      hzPk_uniq hc1Tox_cont hc1Tox_b
  have hx_sol : ∀ t ∈ Icc 0 T,
      x t = x₀ + ∫ s in (0 : ℝ)..t,
        delayDosageRHS K (concPlasma (x (s - tau - tauD))) (concPlasma (x (s - tauD)))
          (x s) (u (s - tau)) (u s) := by
    intro t ht
    rw [hx_sol_core t ht]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [delayDosageRHS_eq_effectiveDelayControl, hx_c1Ext, hx_c1Ext]
  refine ⟨x, ⟨hx_hist, hu_hist, hx_ac, hx_sol⟩, hx_nn, hx_norm, ?_⟩
  rintro y ⟨hy_hist, -, hy_ac, hy_sol⟩
  have hy_cont : ContinuousOn y (Icc 0 T) := uIcc_of_le hT ▸ hy_ac.continuousOn
  have hy0 : y 0 = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hy_sol 0 (left_mem_Icc.mpr hT)
  let yTox : ℝ → ℝ := fun s ↦ concPlasma (y (s - tau - tauD)) + concPlasma (y (s - tauD))
  have hyTox_cont : ContinuousOn yTox (Icc 0 T) := by
    have h1 : ContinuousOn (fun s ↦ concPlasma (y (s - tau - tauD))) (Icc 0 T) :=
      (continuousOn_shifted_concPlasma (add_nonneg htau htauD) le_rfl hφ_cont hφ0
        hy_cont hy0 hy_hist).congr fun s _ ↦ by dsimp; rw [sub_sub]
    have h2 : ContinuousOn (fun s ↦ concPlasma (y (s - tauD))) (Icc 0 T) :=
      continuousOn_shifted_concPlasma htauD (by linarith) hφ_cont hφ0 hy_cont hy0 hy_hist
    exact h1.add h2
  refine hx_uniq y yTox hy_cont hyTox_cont hy_sol fun hpk s hs ↦ ?_
  have hy_c1_eq : ∀ r ∈ Icc (-(tau + tauD)) T, concPlasma (y r) = c1Ext r := fun r hr ↦ by
    dsimp only [c1Ext]
    split_ifs with hlt
    · exact hy_hist _ ⟨hr.1, hlt.le⟩
    · have hmem : r ∈ Icc 0 T := ⟨not_lt.mp hlt, hr.2⟩
      have h0 := congrArg (fun v : PkVec ↦ v.ofLp 0) (hpk hmem)
      simpa only [projPkCLM_apply_zero] using h0
  dsimp only [yTox, c1Tox]
  rw [hy_c1_eq (s - tau - tauD) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    hy_c1_eq (s - tauD) ⟨by linarith [hs.1], by linarith [hs.2]⟩]

end Papers.arxiv_2405_07183
