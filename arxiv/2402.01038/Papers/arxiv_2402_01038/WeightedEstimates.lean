/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Helena J. Nussenzveig Lopes, "Improved regularity and analyticity of Cannone-Karch solutions
   of the three-dimensional Navier-Stokes equations on the torus", arXiv:2402.01038,
   https://arxiv.org/abs/2402.01038, DOI: https://doi.org/10.1007/s00605-024-02012-7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01038.WeightedHeat

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponentially Weighted Duhamel Bilinear Operators on $X$

Formalization under standard Lean axioms of Subsection 4.2 of David M. Ambrose,
Milton C. Lopes Filho, and Helena J. Nussenzveig Lopes, *Improved regularity and analyticity of
Cannone-Karch solutions of the three-dimensional Navier-Stokes equations on the torus*
(`arXiv:2402.01038v1`, `improved-regularity-ns-pm_-_Lopes2.tex`).

## Main declarations

* `Papers.arxiv_2402_01038.weightedBilinearConstSqrt`,
  `Papers.arxiv_2402_01038.weightedBilinearConstSqrt_def`,
  `Papers.arxiv_2402_01038.weightedBilinearConstLinear`,
  `Papers.arxiv_2402_01038.weightedBilinearConstLinear_def`,
  `Papers.arxiv_2402_01038.weightedBilinearSqrt`,
  `Papers.arxiv_2402_01038.weightedBilinearLinear`,
  `Papers.arxiv_2402_01038.norm_weightedBilinearSqrt_le`,
  `Papers.arxiv_2402_01038.norm_weightedBilinearLinear_le`,
  `Papers.arxiv_2402_01038.backwardExpSqrt_weightedBilinearSqrt`,
  `Papers.arxiv_2402_01038.backwardExpLinear_weightedBilinearLinear`: exponentially weighted
  Duhamel bilinear operators $B_b(F, G)$ on $X \times X$ and intertwining with
  `navierStokesBilinear`.
  (The weighted fixed points and Theorem 2 continue in `Papers.arxiv_2402_01038.Analyticity`.)

## Source correspondence

Anchored to `improved-regularity-ns-pm_-_Lopes2.tex`
(`arXiv:2402.01038v1`):
* Equations (`\label{bilinform weighted}`, lines 428–430; `\label{BweightedHat}`, lines 435–441;
  `\label{absvalBweightedHat}`, lines 444–451; `\label{expestforcpmtwo}`, lines 542–545;
  `\label{Bnewcpmtwo}`, lines 560–562; `\label{Bestczfouranalyticitysqrtt}`, lines 578–600;
  `\label{Bestczfouranalyticityalphat}`, lines 603–625; `\label{Bnewczfour}`, lines 628–630;
  `\label{nonlinpartanalyticity}`, lines 633–635): `Papers.arxiv_2402_01038.weightedBilinearSqrt`,
  `Papers.arxiv_2402_01038.weightedBilinearLinear`,
  `Papers.arxiv_2402_01038.norm_weightedBilinearSqrt_le`,
  `Papers.arxiv_2402_01038.norm_weightedBilinearLinear_le`.

## Formalization Notes

* Equation (17) (`\label{bilinform weighted}`, lines 428–430 of `arXiv:2402.01038v1`) omits the
  leading minus sign on the right-hand side, writing $+\int_0^t \dots$ instead of
  $-\int_0^t \dots$, whereas Equation (16) (`\label{Duhamelweighted}`, line 422) and Equation (18)
  (`\label{BweightedHat}`, line 438) both carry the minus sign required for
  $V = e^{\mu b(t)|D|} v$ to satisfy the weighted Duhamel equation.
-/

public section
noncomputable section
open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal

namespace Papers.arxiv_2402_01038

private theorem real_exp_neg_triple_le_one {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.exp (-a * b * c) ≤ 1 := by
  have hmul : 0 ≤ a * b * c := mul_nonneg (mul_nonneg ha hb) hc
  exact Real.exp_le_one_iff.2 (by linarith)

/-! ### 1. Weighted Duhamel Bilinear Forms on $X = \mathcal{PM}^2 \cap \mathcal{Z}^4$ -/

private def weightedDuhamelIntegrand (μ : ℝ) (b : ℝ → ℝ) (Eb : SolutionSpaceX →L[ℂ] SolutionSpaceX)
    (F G : SolutionSpaceX) (t s : ℝ) (k : Fin 3 → ℤ) : Vec3C :=
  Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) •
    Fourier.fourierCoeffDist
      (Fourier.pmTwoConvectiveLeray ((Eb F).toSpaceTimePM.slice (Real.toNNReal s))
        ((Eb G).toSpaceTimePM.slice (Real.toNNReal s))) k

private def weightedDuhamelModeHat (μ : ℝ) (b : ℝ → ℝ) (Eb : SolutionSpaceX →L[ℂ] SolutionSpaceX)
    (F G : SolutionSpaceX) (t : NNReal) (k : Fin 3 → ℤ) : Vec3C :=
  - ∫ s in Ioc (0 : ℝ) (t : ℝ), weightedDuhamelIntegrand μ b Eb F G (t : ℝ) s k

private theorem norm_weightedDuhamelIntegrand_le {μ C γ : ℝ} (hμ : 0 ≤ μ) (_hC : 0 < C)
    (b : ℝ → ℝ) (hb_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ b s)
    (Eb : SolutionSpaceX →L[ℂ] SolutionSpaceX)
    (hEb_coeff : ∀ (H : SolutionSpaceX) (s : NNReal) (m : Fin 3 → ℤ),
      Fourier.fourierCoeffDist (Eb H s) m =
        Real.exp (-μ * b (s : ℝ) * ‖Fourier.intVec m‖) • Fourier.fourierCoeffDist (H s) m)
    (hdecay : ∀ (t s : ℝ) (k : Fin 3 → ℤ), 0 ≤ s → s ≤ t → k ≠ 0 →
      Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * b s * ‖Fourier.intVec k‖ -
        μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) ≤
        C * Real.exp (-γ * (t - s) * ‖Fourier.intVec k‖ ^ 2))
    (F G : SolutionSpaceX) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (k : Fin 3 → ℤ) :
    ‖weightedDuhamelIntegrand μ b Eb F G t s k‖ ≤
      2 * C * ‖Fourier.intVec k‖ * Real.exp (-γ * (t - s) * ‖Fourier.intVec k‖ ^ 2) *
        convectiveModeSum F G s k := by
  by_cases hk : k = 0
  · subst hk; simp [weightedDuhamelIntegrand]
  dsimp [weightedDuhamelIntegrand]
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hleray := Fourier.norm_fourierCoeffDist_pmTwoConvectiveLeray_le
    ((Eb F).toSpaceTimePM.slice (Real.toNNReal s))
    ((Eb G).toSpaceTimePM.slice (Real.toNNReal s)) k
  have hconv_le :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
        ‖(Fourier.fourierCoeffDist (((Eb F).toSpaceTimePM.slice (Real.toNNReal s)).toDist)
            ℓ.1).ofLp i‖ *
          ‖(Fourier.fourierCoeffDist (((Eb G).toSpaceTimePM.slice (Real.toNNReal s)).toDist)
            (k - ℓ.1)).ofLp j‖) ≤
      Real.exp (-μ * b s * ‖Fourier.intVec k‖) * convectiveModeSum F G s k := by
    rw [convectiveModeSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun ℓ ↦ ?_)
      (by simpa [Fourier.SpaceTimePM.toDist_slice, Fourier.SpaceTimePMZ.coe_toSpaceTimePM] using
        summable_convectiveModeTerm (Eb F) (Eb G) s i j k)
      ((summable_convectiveModeTerm F G s i j k).mul_left _)
    simp only [Fourier.SpaceTimePM.toDist_slice, Fourier.SpaceTimePMZ.coe_toSpaceTimePM,
      hEb_coeff, PiLp.smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.coe_toNNReal s hs]
    have htri : ‖Fourier.intVec k‖ ≤ ‖Fourier.intVec ℓ.1‖ + ‖Fourier.intVec (k - ℓ.1)‖ :=
      (norm_le_norm_sub_add (Fourier.intVec k) (Fourier.intVec ℓ.1)).trans_eq
        (by rw [← Fourier.intVec_sub, add_comm])
    have hexp_tri :
        Real.exp (-μ * b s * ‖Fourier.intVec ℓ.1‖) *
          Real.exp (-μ * b s * ‖Fourier.intVec (k - ℓ.1)‖) ≤
        Real.exp (-μ * b s * ‖Fourier.intVec k‖) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have hmb : 0 ≤ μ * b s := mul_nonneg hμ (hb_nonneg s hs)
      nlinarith
    calc (Real.exp (-μ * b s * ‖Fourier.intVec ℓ.1‖) *
            ‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ.1).ofLp i‖) *
          (Real.exp (-μ * b s * ‖Fourier.intVec (k - ℓ.1)‖) *
            ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ.1)).ofLp j‖)
        = (Real.exp (-μ * b s * ‖Fourier.intVec ℓ.1‖) *
            Real.exp (-μ * b s * ‖Fourier.intVec (k - ℓ.1)‖)) *
            (‖(Fourier.fourierCoeffDist (F (Real.toNNReal s)) ℓ.1).ofLp i‖ *
              ‖(Fourier.fourierCoeffDist (G (Real.toNNReal s)) (k - ℓ.1)).ofLp j‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hexp_tri (by positivity)
  have hcombine :
      Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) *
        Real.exp (-μ * b s * ‖Fourier.intVec k‖) ≤
      C * Real.exp (-γ * (t - s) * ‖Fourier.intVec k‖ ^ 2) := by
    rw [← Real.exp_add, show μ * b t * ‖Fourier.intVec k‖ - μ * (t - s) * ‖Fourier.intVec k‖ ^ 2 +
      -μ * b s * ‖Fourier.intVec k‖ =
      μ * b t * ‖Fourier.intVec k‖ - μ * b s * ‖Fourier.intVec k‖ -
        μ * (t - s) * ‖Fourier.intVec k‖ ^ 2 by ring]
    exact hdecay t s k hs hst hk
  calc Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) *
        ‖Fourier.fourierCoeffDist
          (Fourier.pmTwoConvectiveLeray ((Eb F).toSpaceTimePM.slice (Real.toNNReal s))
            ((Eb G).toSpaceTimePM.slice (Real.toNNReal s))) k‖
      ≤ Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) *
          (2 * ‖Fourier.intVec k‖ *
            (Real.exp (-μ * b s * ‖Fourier.intVec k‖) * convectiveModeSum F G s k)) :=
        mul_le_mul_of_nonneg_left
          (hleray.trans (mul_le_mul_of_nonneg_left hconv_le (by positivity))) (Real.exp_pos _).le
    _ = 2 * ‖Fourier.intVec k‖ *
          (Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) *
            Real.exp (-μ * b s * ‖Fourier.intVec k‖)) * convectiveModeSum F G s k := by ring
    _ ≤ 2 * ‖Fourier.intVec k‖ * (C * Real.exp (-γ * (t - s) * ‖Fourier.intVec k‖ ^ 2)) *
          convectiveModeSum F G s k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcombine (by positivity))
          (convectiveModeSum_nonneg F G s k)
    _ = _ := by ring

private theorem aestronglyMeasurable_weightedConvectiveLeray_mode
    (Eb : SolutionSpaceX →L[ℂ] SolutionSpaceX) (F G : SolutionSpaceX) (k : Fin 3 → ℤ) :
    AEStronglyMeasurable
      (fun s : ℝ ↦ Fourier.fourierCoeffDist
        (Fourier.pmTwoConvectiveLeray ((Eb F).toSpaceTimePM.slice (Real.toNNReal s))
          ((Eb G).toSpaceTimePM.slice (Real.toNNReal s))) k)
      (volume.restrict (Ioi 0)) := by
  by_cases hk : k = 0
  · subst hk
    simpa using (aestronglyMeasurable_const :
      AEStronglyMeasurable (fun _ : ℝ ↦ (0 : Vec3C)) (volume.restrict (Ioi 0)))
  · have hmeas_prod (i j : Fin 3) :
        AEStronglyMeasurable
          (fun s : ℝ ↦ Fourier.fourierCoeffDist
            (Fourier.pmTwoProductDist
              (Fourier.zeroMeanPMCoord i ((Eb F).toSpaceTimePM.slice (Real.toNNReal s)))
              (Fourier.zeroMeanPMCoord j ((Eb G).toSpaceTimePM.slice (Real.toNNReal s)))) k)
          (volume.restrict (Ioi 0)) := by
      have tendsto_cube : Tendsto Fourier.intCubeThree atTop atTop :=
        tendsto_atTop_atTop.2 fun A ↦ ⟨A.sup fun m ↦ ⌈‖m‖⌉₊, fun _ hn m hm ↦
          Fourier.mem_intCubeThree.2 <|
            (Nat.le_ceil ‖m‖).trans
              (Nat.cast_le.2 ((Finset.le_sup (f := fun r ↦ ⌈‖r‖⌉₊) hm).trans hn))⟩
      have hmeas_n (n : ℕ) :
          AEStronglyMeasurable
            (fun s : ℝ ↦ ∑ ℓ ∈ Fourier.intCubeThree n,
              (Fourier.fourierCoeffDist (Eb F (Real.toNNReal s)) ℓ).ofLp i *
                (Fourier.fourierCoeffDist (Eb G (Real.toNNReal s)) (k - ℓ)).ofLp j)
            (volume.restrict (Ioi 0)) :=
        Finset.aestronglyMeasurable_fun_sum (Fourier.intCubeThree n) fun ℓ _ ↦
          ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
            ((Eb F).toSpaceTimePM.aestronglyMeasurable_fourierCoeffDist ℓ)).mul
            ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable
              ((Eb G).toSpaceTimePM.aestronglyMeasurable_fourierCoeffDist (k - ℓ)))
      refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_n (Eventually.of_forall fun s ↦ ?_)
      rw [Fourier.fourierCoeffDist_pmTwoProductDist]
      have hsum := ((Fourier.zeroMeanPMCoord i
        ((Eb F).toSpaceTimePM.slice
          (Real.toNNReal s))).toPseudomeasure.summable_fourierCoeffDist_mul_sub
        (Fourier.zeroMeanPMCoord j
          ((Eb G).toSpaceTimePM.slice (Real.toNNReal s))).toPseudomeasure k).hasSum
      exact (hsum.comp tendsto_cube).congr fun n ↦
        Finset.sum_congr rfl fun ℓ _ ↦ by
          simp [Fourier.ZeroMeanPM.toDist_toPseudomeasure, Fourier.SpaceTimePM.toDist_slice]
    have hfun_eq :
        (fun s : ℝ ↦ Fourier.fourierCoeffDist
          (Fourier.pmTwoConvectiveLeray ((Eb F).toSpaceTimePM.slice (Real.toNNReal s))
            ((Eb G).toSpaceTimePM.slice (Real.toNNReal s))) k) =
          fun s : ℝ ↦ ∑ m : Fin 3,
            (I * ((∑ j : Fin 3, (k j : ℂ) * Fourier.fourierCoeffDist
                (Fourier.pmTwoProductDist (Fourier.zeroMeanPMCoord m
                    ((Eb F).toSpaceTimePM.slice (Real.toNNReal s)))
                  (Fourier.zeroMeanPMCoord j ((Eb G).toSpaceTimePM.slice (Real.toNNReal s)))) k) -
              ∑ i : Fin 3, ∑ j : Fin 3,
                ((k m : ℂ) * (k i : ℂ) * (k j : ℂ) / (‖Fourier.intVec k‖ ^ 2 : ℂ)) *
                  Fourier.fourierCoeffDist (Fourier.pmTwoProductDist
                    (Fourier.zeroMeanPMCoord i ((Eb F).toSpaceTimePM.slice (Real.toNNReal s)))
                    (Fourier.zeroMeanPMCoord j
                      ((Eb G).toSpaceTimePM.slice (Real.toNNReal s)))) k)) •
              (EuclideanSpace.single m (1 : ℂ) : Vec3C) := by
      funext s; ext r
      have hvec :
          Fourier.fourierCoeffDist
            (Fourier.pmTwoConvectiveLeray ((Eb F).toSpaceTimePM.slice (Real.toNNReal s))
              ((Eb G).toSpaceTimePM.slice (Real.toNNReal s))) k =
            ∑ m : Fin 3,
              ((Fourier.fourierCoeffDist
                (Fourier.pmTwoConvectiveLeray ((Eb F).toSpaceTimePM.slice (Real.toNNReal s))
                  ((Eb G).toSpaceTimePM.slice (Real.toNNReal s))) k).ofLp m) •
                (EuclideanSpace.single m (1 : ℂ) : Vec3C) := by
        ext q
        let v := Fourier.fourierCoeffDist (Fourier.pmTwoConvectiveLeray
          ((Eb F).toSpaceTimePM.slice (Real.toNNReal s))
          ((Eb G).toSpaceTimePM.slice (Real.toNNReal s))) k
        change v.ofLp q = (∑ m : Fin 3, v.ofLp m • (EuclideanSpace.single m (1 : ℂ) : Vec3C)).ofLp q
        rw [show (∑ m : Fin 3, v.ofLp m • (EuclideanSpace.single m (1 : ℂ) : Vec3C)).ofLp q =
            (EuclideanSpace.proj q) (∑ m : Fin 3, v.ofLp m •
              (EuclideanSpace.single m (1 : ℂ) : Vec3C)) from rfl,
          map_sum, Fin.sum_univ_three]
        fin_cases q <;> simp
      rw [hvec]
      refine congrArg (fun z : Vec3C ↦ z.ofLp r) (Finset.sum_congr rfl fun m _ ↦ ?_)
      rw [Fourier.fourierCoeffDist_pmTwoConvectiveLeray_apply_of_ne_zero _ _ hk]
    rw [hfun_eq]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦ ?_
    let emb : ℂ →L[ℂ] Vec3C :=
      (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single m (1 : ℂ))
    change AEStronglyMeasurable (fun s : ℝ ↦ emb _) (volume.restrict (Ioi 0))
    refine emb.continuous.comp_aestronglyMeasurable (AEStronglyMeasurable.const_mul ?_ I)
    refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (hmeas_prod m j).const_mul _).sub ?_
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (hmeas_prod i j).const_mul _

private theorem integrableOn_weightedDuhamelIntegrand {μ C γ : ℝ} (hμ : 0 ≤ μ) (hC : 0 < C)
    (hγ : 0 ≤ γ) (b : ℝ → ℝ) (hb_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ b s)
    (Eb : SolutionSpaceX →L[ℂ] SolutionSpaceX)
    (hEb_coeff : ∀ (H : SolutionSpaceX) (s : NNReal) (m : Fin 3 → ℤ),
      Fourier.fourierCoeffDist (Eb H s) m =
        Real.exp (-μ * b (s : ℝ) * ‖Fourier.intVec m‖) • Fourier.fourierCoeffDist (H s) m)
    (hdecay : ∀ (t s : ℝ) (k : Fin 3 → ℤ), 0 ≤ s → s ≤ t → k ≠ 0 →
      Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * b s * ‖Fourier.intVec k‖ -
        μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) ≤
        C * Real.exp (-γ * (t - s) * ‖Fourier.intVec k‖ ^ 2))
    (F G : SolutionSpaceX) (t : ℝ) (k : Fin 3 → ℤ) :
    IntegrableOn (fun s ↦ weightedDuhamelIntegrand μ b Eb F G t s k) (Ioc 0 t) volume := by
  by_cases hk : k = 0
  · subst hk
    have hzero : (fun s ↦ weightedDuhamelIntegrand μ b Eb F G t s 0) = 0 := funext fun s ↦ by
      simp [weightedDuhamelIntegrand]
    rw [hzero]; exact integrableOn_zero
  · have hexp : Continuous fun s : ℝ ↦
        Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) := by
      fun_prop
    have hmeas : AEStronglyMeasurable (fun s ↦ weightedDuhamelIntegrand μ b Eb F G t s k)
        (volume.restrict (Ioc 0 t)) :=
      (hexp.aestronglyMeasurable.smul
        (aestronglyMeasurable_weightedConvectiveLeray_mode Eb F G k)).mono_measure
        (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
    refine Integrable.mono' (g := fun s ↦ 2 * C * ‖Fourier.intVec k‖ * convectiveModeSum F G s k)
      (((integrableOn_convectiveModeSum F G hk).const_mul (2 * C * ‖Fourier.intVec k‖)).mono_measure
        (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hpt := norm_weightedDuhamelIntegrand_le hμ hC b hb_nonneg Eb hEb_coeff hdecay F G
      hs.1.le hs.2 k
    exact hpt.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (real_exp_neg_triple_le_one hγ (sub_nonneg.2 hs.2) (sq_nonneg _)))
      (convectiveModeSum_nonneg F G s k))

private theorem continuous_weightedDuhamelModeHat_real {μ C γ : ℝ} (hμ : 0 ≤ μ) (hC : 0 < C)
    (hγ : 0 ≤ γ) (b : ℝ → ℝ) (hb_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ b s) (hb_cont : Continuous b)
    (Eb : SolutionSpaceX →L[ℂ] SolutionSpaceX)
    (hEb_coeff : ∀ (H : SolutionSpaceX) (s : NNReal) (m : Fin 3 → ℤ),
      Fourier.fourierCoeffDist (Eb H s) m =
        Real.exp (-μ * b (s : ℝ) * ‖Fourier.intVec m‖) • Fourier.fourierCoeffDist (H s) m)
    (hdecay : ∀ (t s : ℝ) (k : Fin 3 → ℤ), 0 ≤ s → s ≤ t → k ≠ 0 →
      Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * b s * ‖Fourier.intVec k‖ -
        μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) ≤
        C * Real.exp (-γ * (t - s) * ‖Fourier.intVec k‖ ^ 2))
    (F G : SolutionSpaceX) (k : Fin 3 → ℤ) :
    Continuous fun t : ℝ ↦ - ∫ s in Ioc (0 : ℝ) t, weightedDuhamelIntegrand μ b Eb F G t s k := by
  by_cases hk : k = 0
  · subst hk
    have hzero : (fun t : ℝ ↦ - ∫ s in Ioc (0 : ℝ) t, weightedDuhamelIntegrand μ b Eb F G t s 0) =
        0 := funext fun t ↦ by simp [weightedDuhamelIntegrand]
    rw [hzero]; exact continuous_const
  · set μ₀ : Measure ℝ := volume.restrict (Ioi 0)
    let Φ (t s : ℝ) : Vec3C :=
      (Iic t).indicator (fun r ↦ weightedDuhamelIntegrand μ b Eb F G t r k) s
    have h_eq (t : ℝ) :
        (∫ s in Ioc (0 : ℝ) t, weightedDuhamelIntegrand μ b Eb F G t s k) = ∫ s, Φ t s ∂μ₀ := by
      have hset : Ioc (0 : ℝ) t = Iic t ∩ Ioi 0 := by ext s; simp [and_comm]
      rw [hset, ← Measure.restrict_restrict measurableSet_Iic,
        ← integral_indicator measurableSet_Iic]
    simp_rw [h_eq]
    refine Continuous.neg (continuous_iff_continuousAt.2 fun t₀ ↦ ?_)
    have hΦ_meas (t : ℝ) : AEStronglyMeasurable (Φ t) μ₀ := by
      have hexp : Continuous fun r : ℝ ↦
          Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * (t - r) * ‖Fourier.intVec k‖ ^ 2) := by
        fun_prop
      exact (hexp.aestronglyMeasurable.smul
        (aestronglyMeasurable_weightedConvectiveLeray_mode Eb F G k)).indicator measurableSet_Iic
    have hΦ_bound (t : ℝ) :
        ∀ᵐ s ∂μ₀, ‖Φ t s‖ ≤ 2 * C * ‖Fourier.intVec k‖ * convectiveModeSum F G s k := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      dsimp [Φ]
      by_cases hst : s ≤ t
      · rw [indicator_of_mem (mem_Iic.2 hst)]
        have hpt := norm_weightedDuhamelIntegrand_le hμ hC b hb_nonneg Eb hEb_coeff hdecay F G
          (mem_Ioi.1 hs).le hst k
        exact hpt.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
          (real_exp_neg_triple_le_one hγ (sub_nonneg.2 hst) (sq_nonneg _)))
          (convectiveModeSum_nonneg F G s k))
      · rw [indicator_of_notMem (by simpa using hst), norm_zero]
        exact mul_nonneg (by positivity) (convectiveModeSum_nonneg F G s k)
    have hne : ∀ᵐ s ∂μ₀, s ≠ t₀ :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 (MeasureTheory.measure_singleton t₀))
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall hΦ_meas) (Eventually.of_forall hΦ_bound)
      ((integrableOn_convectiveModeSum F G hk).const_mul _) (hne.mono fun s hs ↦ ?_)
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · have hcont : Continuous fun t : ℝ ↦ weightedDuhamelIntegrand μ b Eb F G t s k := by
        dsimp [weightedDuhamelIntegrand]; fun_prop
      have h_ev : ∀ᶠ t in 𝓝 t₀, Φ t s = weightedDuhamelIntegrand μ b Eb F G t s k := by
        filter_upwards [Ioi_mem_nhds hlt] with t ht
        dsimp [Φ]; rw [indicator_of_mem (mem_Iic.2 (mem_Ioi.1 ht).le)]
      have h_at : Φ t₀ s = weightedDuhamelIntegrand μ b Eb F G t₀ s k := by
        dsimp [Φ]; rw [indicator_of_mem (mem_Iic.2 hlt.le)]
      rw [h_at]
      exact (hcont.tendsto t₀).congr' (h_ev.mono fun _ h ↦ h.symm)
    · have hnot : s ∉ Iic t₀ := by simpa using hgt
      have h_at : Φ t₀ s = 0 := by dsimp [Φ]; rw [indicator_of_notMem hnot]
      rw [h_at]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Iio_mem_nhds hgt] with t ht
      have hnot_t : s ∉ Iic t := by simpa using mem_Iio.1 ht
      dsimp [Φ]; rw [indicator_of_notMem hnot_t]

private theorem weightedDuhamelModeHat_pm_bound {μ C γ : ℝ} (hμ : 0 ≤ μ) (hC : 0 < C)
    (hγ : 0 ≤ γ) (b : ℝ → ℝ) (hb_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ b s)
    (Eb : SolutionSpaceX →L[ℂ] SolutionSpaceX)
    (hEb_coeff : ∀ (H : SolutionSpaceX) (s : NNReal) (m : Fin 3 → ℤ),
      Fourier.fourierCoeffDist (Eb H s) m =
        Real.exp (-μ * b (s : ℝ) * ‖Fourier.intVec m‖) • Fourier.fourierCoeffDist (H s) m)
    (hdecay : ∀ (t s : ℝ) (k : Fin 3 → ℤ), 0 ≤ s → s ≤ t → k ≠ 0 →
      Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * b s * ‖Fourier.intVec k‖ -
        μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) ≤
        C * Real.exp (-γ * (t - s) * ‖Fourier.intVec k‖ ^ 2))
    (F G : SolutionSpaceX) {k : Fin 3 → ℤ} (hk : k ≠ 0) (t : NNReal) :
    ‖Fourier.intVec k‖ ^ (2 : ℝ) * ‖weightedDuhamelModeHat μ b Eb F G t k‖ ≤
      36 * Fourier.latticeConvThreeConst * C * ‖F‖ * ‖G‖ := by
  rw [Real.rpow_two]; dsimp [weightedDuhamelModeHat]; rw [norm_neg]
  have hint_dom : IntegrableOn (fun s ↦ 2 * C * ‖Fourier.intVec k‖ * convectiveModeSum F G s k)
      (Ioc 0 (t : ℝ)) volume :=
    ((integrableOn_convectiveModeSum F G hk).const_mul _).mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
  have h1 : ‖∫ s in Ioc (0 : ℝ) (t : ℝ), weightedDuhamelIntegrand μ b Eb F G (t : ℝ) s k‖ ≤
      ∫ s in Ioc (0 : ℝ) (t : ℝ), (2 * C * ‖Fourier.intVec k‖ * convectiveModeSum F G s k) :=
    (norm_integral_le_integral_norm _).trans <|
      integral_mono_ae
        (integrableOn_weightedDuhamelIntegrand hμ hC hγ b hb_nonneg Eb hEb_coeff hdecay F G
          (t : ℝ) k).norm
        hint_dom <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hpt := norm_weightedDuhamelIntegrand_le hμ hC b hb_nonneg Eb hEb_coeff hdecay F G
            hs.1.le hs.2 k
          exact hpt.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
            (real_exp_neg_triple_le_one hγ (sub_nonneg.2 hs.2) (sq_nonneg _)))
            (convectiveModeSum_nonneg F G s k))
  calc ‖Fourier.intVec k‖ ^ 2 *
        ‖∫ s in Ioc (0 : ℝ) (t : ℝ), weightedDuhamelIntegrand μ b Eb F G (t : ℝ) s k‖
      ≤ ‖Fourier.intVec k‖ ^ 2 *
          ∫ s in Ioc (0 : ℝ) (t : ℝ), (2 * C * ‖Fourier.intVec k‖ * convectiveModeSum F G s k) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = 2 * C * ∫ s in Ioc (0 : ℝ) (t : ℝ), ‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k := by
        rw [← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
        ring
    _ ≤ 2 * C * ∫ s in Ioi (0 : ℝ), ‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set (integrableOn_norm_cubed_mul_convectiveModeSum F G k)
            (Eventually.of_forall fun s ↦ mul_nonneg (by positivity)
              (convectiveModeSum_nonneg F G s k))
            (Eventually.of_forall fun _ hs ↦ Ioc_subset_Ioi_self hs)) (by positivity)
    _ ≤ 2 * C * (18 * Fourier.latticeConvThreeConst * ‖F‖ * ‖G‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_cubed_mul_convectiveModeSum_le_mul_norm F G k)
          (by positivity)
    _ = _ := by ring

private theorem lintegral_weightedHeatKernel_Ioi {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ)
    {k : Fin 3 → ℤ} (hk : k ≠ 0) {s : ℝ} (hs : 0 < s) :
    (∫⁻ t in Ioi (0 : ℝ),
      ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator
        (fun p ↦ ENNReal.ofReal
          (2 * C * ‖Fourier.intVec k‖ ^ 2 * Real.exp (-γ * (p.1 - p.2) * ‖Fourier.intVec k‖ ^ 2)))
        (t, s))) = ENNReal.ofReal (2 * C / γ) := by
  set lam : ℝ := γ * ‖Fourier.intVec k‖ ^ 2
  have hk_pos : 0 < ‖Fourier.intVec k‖ := Fourier.norm_intVec_pos_of_ne_zero hk
  have hk_sq : 0 < ‖Fourier.intVec k‖ ^ 2 := sq_pos_of_pos hk_pos
  have hneg : -lam < 0 := neg_neg_of_pos (mul_pos hγ hk_sq)
  have hind_eq :
      (fun t : ℝ ↦ {p : ℝ × ℝ | p.2 ≤ p.1}.indicator
        (fun p ↦ ENNReal.ofReal
          (2 * C * ‖Fourier.intVec k‖ ^ 2 * Real.exp (-γ * (p.1 - p.2) * ‖Fourier.intVec k‖ ^ 2)))
        (t, s)) =
      (Ici s).indicator (fun t ↦ ENNReal.ofReal
        ((2 * C * ‖Fourier.intVec k‖ ^ 2 * Real.exp (lam * s)) * Real.exp (-lam * t))) := by
    funext t; by_cases hst : s ≤ t
    · simp only [Set.indicator_of_mem (show (t, s) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from hst),
        Set.indicator_of_mem (mem_Ici.2 hst)]
      congr 1; rw [mul_assoc (2 * C * ‖Fourier.intVec k‖ ^ 2), ← Real.exp_add]
      congr 2; dsimp [lam]; ring
    · simp [Set.indicator_of_notMem (show (t, s) ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from hst),
        Set.indicator_of_notMem (show t ∉ Ici s from hst)]
  rw [hind_eq, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    show Ici s ∩ Ioi (0 : ℝ) = Ici s from inter_eq_left.2 (Ici_subset_Ioi.2 hs),
    ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hint_exp : IntegrableOn
      (fun t : ℝ ↦ (2 * C * ‖Fourier.intVec k‖ ^ 2 * Real.exp (lam * s)) * Real.exp (-lam * t))
      (Ioi s) volume := (integrableOn_exp_mul_Ioi hneg s).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (Eventually.of_forall fun _ ↦ by positivity),
    integral_const_mul, integral_exp_mul_Ioi hneg s]
  congr 1; dsimp [lam]
  have hexp_ne : Real.exp (γ * ‖Fourier.intVec k‖ ^ 2 * s) ≠ 0 := (Real.exp_pos _).ne'
  rw [show -(γ * ‖Fourier.intVec k‖ ^ 2) * s = -(γ * ‖Fourier.intVec k‖ ^ 2 * s) by ring,
    Real.exp_neg, neg_div_neg_eq, mul_div_assoc', mul_assoc (2 * C * ‖Fourier.intVec k‖ ^ 2),
    mul_inv_cancel₀ hexp_ne, mul_one, mul_div_mul_right _ _ hk_sq.ne']

private theorem weightedDuhamelModeHat_z4_lintegral_bound {μ C γ : ℝ} (hμ : 0 ≤ μ) (hC : 0 < C)
    (hγ : 0 < γ) (b : ℝ → ℝ) (hb_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ b s)
    (Eb : SolutionSpaceX →L[ℂ] SolutionSpaceX)
    (hEb_coeff : ∀ (H : SolutionSpaceX) (s : NNReal) (m : Fin 3 → ℤ),
      Fourier.fourierCoeffDist (Eb H s) m =
        Real.exp (-μ * b (s : ℝ) * ‖Fourier.intVec m‖) • Fourier.fourierCoeffDist (H s) m)
    (hdecay : ∀ (t s : ℝ) (k : Fin 3 → ℤ), 0 ≤ s → s ≤ t → k ≠ 0 →
      Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * b s * ‖Fourier.intVec k‖ -
        μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) ≤
        C * Real.exp (-γ * (t - s) * ‖Fourier.intVec k‖ ^ 2))
    (F G : SolutionSpaceX) {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
      (‖Fourier.intVec k‖ ^ (4 : ℝ) * ‖weightedDuhamelModeHat μ b Eb F G (Real.toNNReal t) k‖) ≤
      Real.toNNReal ((36 * Fourier.latticeConvThreeConst * C / γ) * ‖F‖ * ‖G‖) := by
  set μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦
    ENNReal.ofReal
      (2 * C * ‖Fourier.intVec k‖ ^ 2 * Real.exp (-γ * (p.1 - p.2) * ‖Fourier.intVec k‖ ^ 2))
  let H : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G p.2 k)
  have hK_meas : Measurable K :=
    Measurable.indicator ((Continuous.measurable (by fun_prop)).ennreal_ofReal)
      (isClosed_le continuous_snd continuous_fst).measurableSet
  have hH_s_meas : AEMeasurable
      (fun s : ℝ ↦ ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k)) μ₀ :=
    ((integrableOn_norm_cubed_mul_convectiveModeSum F G k).aestronglyMeasurable.aemeasurable
      ).ennreal_ofReal
  have hKH_meas : AEMeasurable (fun p ↦ K p * H p) (μ₀.prod μ₀) :=
    hK_meas.aemeasurable.mul
      (hH_s_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hpt_t : ∀ᵐ t ∂μ₀, ENNReal.ofReal
      (‖Fourier.intVec k‖ ^ (4 : ℝ) * ‖weightedDuhamelModeHat μ b Eb F G (Real.toNNReal t) k‖) ≤
      ∫⁻ s, K (t, s) * H (t, s) ∂μ₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := mem_Ioi.1 ht
    have hr4 : ‖Fourier.intVec k‖ ^ (4 : ℝ) = ‖Fourier.intVec k‖ ^ 4 := by
      rw [← Real.rpow_natCast]; norm_num
    rw [hr4]; dsimp [weightedDuhamelModeHat]; rw [norm_neg, max_eq_left ht_pos.le]
    let g (s : ℝ) : ℝ :=
      (2 * C * ‖Fourier.intVec k‖ ^ 2 * Real.exp (-γ * (t - s) * ‖Fourier.intVec k‖ ^ 2)) *
        (‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k)
    have hg_cont : Continuous fun s : ℝ ↦
        2 * C * ‖Fourier.intVec k‖ ^ 2 * Real.exp (-γ * (t - s) * ‖Fourier.intVec k‖ ^ 2) := by
      fun_prop
    have hg_int : IntegrableOn g (Ioc 0 t) volume := by
      refine Integrable.bdd_mul (c := 2 * C * ‖Fourier.intVec k‖ ^ 2)
        ((integrableOn_norm_cubed_mul_convectiveModeSum F G k).mono_set Ioc_subset_Ioi_self)
        hg_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity)
        (real_exp_neg_triple_le_one hγ.le (sub_nonneg.2 hs.2) (sq_nonneg _))
    have hle_int :
        ‖Fourier.intVec k‖ ^ 4 * ‖∫ s in Ioc (0 : ℝ) t, weightedDuhamelIntegrand μ b Eb F G t s k‖ ≤
          ∫ s in Ioc (0 : ℝ) t, g s := by
      refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans ?_
      rw [← integral_const_mul]
      refine integral_mono_ae
        (((integrableOn_weightedDuhamelIntegrand hμ hC hγ.le b hb_nonneg Eb hEb_coeff hdecay F G
          t k).norm).const_mul _) hg_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hpt := norm_weightedDuhamelIntegrand_le hμ hC b hb_nonneg Eb hEb_coeff hdecay F G
        hs.1.le hs.2 k
      exact (mul_le_mul_of_nonneg_left hpt (by positivity)).trans_eq (by dsimp [g]; ring)
    refine (ENNReal.ofReal_le_ofReal hle_int).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun s ↦
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (convectiveModeSum_nonneg F G s k)))]
    have hset : Ioc (0 : ℝ) t = Iic t ∩ Ioi 0 := by ext s; simp [and_comm]
    rw [hset, ← Measure.restrict_restrict measurableSet_Iic,
      ← lintegral_indicator measurableSet_Iic]
    refine le_of_eq (lintegral_congr fun s ↦ ?_)
    by_cases hst : s ≤ t
    · rw [indicator_of_mem (mem_Iic.2 hst)]; dsimp [K, H, g]
      rw [indicator_of_mem (show (t, s) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from hst),
        ENNReal.ofReal_mul (by positivity)]
    · rw [indicator_of_notMem (by simpa using hst)]; dsimp [K, H]
      rw [indicator_of_notMem (show (t, s) ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from hst), zero_mul]
  rw [← ENNReal.ofReal_coe_nnreal]
  calc ∫⁻ t, ENNReal.ofReal
        (‖Fourier.intVec k‖ ^ (4 : ℝ) * ‖weightedDuhamelModeHat μ b Eb F G (Real.toNNReal t) k‖)
        ∂μ₀
      ≤ ∫⁻ t, ∫⁻ s, K (t, s) * H (t, s) ∂μ₀ ∂μ₀ := lintegral_mono_ae hpt_t
    _ = ∫⁻ s, ∫⁻ t, K (t, s) * H (t, s) ∂μ₀ ∂μ₀ :=
        (lintegral_prod _ hKH_meas).symm.trans (lintegral_prod_symm _ hKH_meas)
    _ = ENNReal.ofReal (2 * C / γ) *
          ∫⁻ s, ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k) ∂μ₀ := by
        rw [← lintegral_const_mul'' _ hH_s_meas]; refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        dsimp [H]
        rw [show (fun t ↦ K (t, s) * ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 *
            convectiveModeSum F G s k)) =
            (fun t ↦ (K ∘ fun x ↦ (x, s)) t *
              ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k)) from rfl,
          lintegral_mul_const (ENNReal.ofReal (‖Fourier.intVec k‖ ^ 3 * convectiveModeSum F G s k))
            (hK_meas.comp measurable_prodMk_right)]
        exact congrArg (· * _) (lintegral_weightedHeatKernel_Ioi hC hγ hk (mem_Ioi.1 hs))
    _ ≤ ENNReal.ofReal (2 * C / γ) *
          ENNReal.ofReal (18 * Fourier.latticeConvThreeConst * ‖F‖ * ‖G‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrableOn_norm_cubed_mul_convectiveModeSum F G k)
          (Eventually.of_forall fun s ↦ mul_nonneg (by positivity)
            (convectiveModeSum_nonneg F G s k))]
        exact ENNReal.ofReal_le_ofReal (integral_norm_cubed_mul_convectiveModeSum_le_mul_norm F G k)
    _ = ENNReal.ofReal ((36 * Fourier.latticeConvThreeConst * C / γ) * ‖F‖ * ‖G‖) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal (Real.toNNReal ((36 * Fourier.latticeConvThreeConst * C / γ) * ‖F‖ * ‖G‖)) :=
        ENNReal.ofReal_le_ofReal (Real.le_coe_toNNReal _)

private theorem fourierCoeffDist_pmTwoConvectiveLeray_smul_left' (c : ℂ)
    (u v : ZeroMeanVecPM3 2) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (Fourier.pmTwoConvectiveLeray (c • u) v) k =
      c • Fourier.fourierCoeffDist (Fourier.pmTwoConvectiveLeray u v) k := by
  by_cases hk : k = 0
  · subst hk; simp
  · ext m
    rw [PiLp.smul_apply, smul_eq_mul,
      Fourier.fourierCoeffDist_pmTwoConvectiveLeray_apply_of_ne_zero _ _ hk,
      Fourier.fourierCoeffDist_pmTwoConvectiveLeray_apply_of_ne_zero _ _ hk]
    have hprod (i j : Fin 3) :
        Fourier.fourierCoeffDist (Fourier.pmTwoProductDist (Fourier.zeroMeanPMCoord i (c • u))
          (Fourier.zeroMeanPMCoord j v)) k =
          c * Fourier.fourierCoeffDist (Fourier.pmTwoProductDist (Fourier.zeroMeanPMCoord i u)
            (Fourier.zeroMeanPMCoord j v)) k := by
      simp only [Fourier.fourierCoeffDist_pmTwoProductDist,
        Fourier.fourierCoeffDist_zeroMeanPMCoord, Fourier.ZeroMeanPM.toDist_smul,
        Fourier.fourierCoeffDist_smul, PiLp.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
    simp only [hprod, Fin.sum_univ_three]; ring

private theorem fourierCoeffDist_pmTwoConvectiveLeray_smul_right' (c : ℂ)
    (u v : ZeroMeanVecPM3 2) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (Fourier.pmTwoConvectiveLeray u (c • v)) k =
      c • Fourier.fourierCoeffDist (Fourier.pmTwoConvectiveLeray u v) k := by
  by_cases hk : k = 0
  · subst hk; simp
  · ext m
    rw [PiLp.smul_apply, smul_eq_mul,
      Fourier.fourierCoeffDist_pmTwoConvectiveLeray_apply_of_ne_zero _ _ hk,
      Fourier.fourierCoeffDist_pmTwoConvectiveLeray_apply_of_ne_zero _ _ hk]
    have hprod (i j : Fin 3) :
        Fourier.fourierCoeffDist (Fourier.pmTwoProductDist (Fourier.zeroMeanPMCoord i u)
          (Fourier.zeroMeanPMCoord j (c • v))) k =
          c * Fourier.fourierCoeffDist (Fourier.pmTwoProductDist (Fourier.zeroMeanPMCoord i u)
            (Fourier.zeroMeanPMCoord j v)) k := by
      simp only [Fourier.fourierCoeffDist_pmTwoProductDist,
        Fourier.fourierCoeffDist_zeroMeanPMCoord, Fourier.ZeroMeanPM.toDist_smul,
        Fourier.fourierCoeffDist_smul, PiLp.smul_apply, smul_eq_mul, mul_left_comm _ c,
        tsum_mul_left]
    simp only [hprod, Fin.sum_univ_three]; ring

private def weightedBilinearRaw {μ C γ : ℝ} (hμ : 0 < μ) (hC : 0 < C) (hγ : 0 < γ)
    (b : ℝ → ℝ) (hb_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ b s) (hb_cont : Continuous b)
    (Eb : SolutionSpaceX →L[ℂ] SolutionSpaceX)
    (hEb_coeff : ∀ (H : SolutionSpaceX) (s : NNReal) (m : Fin 3 → ℤ),
      Fourier.fourierCoeffDist (Eb H s) m =
        Real.exp (-μ * b (s : ℝ) * ‖Fourier.intVec m‖) • Fourier.fourierCoeffDist (H s) m)
    (hdecay : ∀ (t s : ℝ) (k : Fin 3 → ℤ), 0 ≤ s → s ≤ t → k ≠ 0 →
      Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * b s * ‖Fourier.intVec k‖ -
        μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) ≤
        C * Real.exp (-γ * (t - s) * ‖Fourier.intVec k‖ ^ 2))
    (F G : SolutionSpaceX) : SolutionSpaceX :=
  Fourier.SpaceTimePMZ.ofModeTraj (by positivity : (0 : ℝ) ≤ 2)
    (weightedDuhamelModeHat μ b Eb F G)
    (fun t ↦ by simp [weightedDuhamelModeHat, weightedDuhamelIntegrand])
    (fun k ↦ ((continuous_weightedDuhamelModeHat_real hμ.le hC hγ.le b hb_nonneg hb_cont
      Eb hEb_coeff hdecay F G k).comp
      (NNReal.continuous_coe.comp continuous_real_toNNReal)).aestronglyMeasurable)
    ⟨36 * Fourier.latticeConvThreeConst * C * ‖F‖ * ‖G‖,
      fun _ hk t ↦ weightedDuhamelModeHat_pm_bound hμ.le hC hγ.le b hb_nonneg Eb hEb_coeff
        hdecay F G hk t⟩
    ⟨Real.toNNReal ((36 * Fourier.latticeConvThreeConst * C / γ) * ‖F‖ * ‖G‖),
      fun _ hk ↦ weightedDuhamelModeHat_z4_lintegral_bound hμ.le hC hγ b hb_nonneg Eb
        hEb_coeff hdecay F G hk⟩

private theorem fourierCoeffDist_weightedBilinearRaw {μ C γ : ℝ} (hμ : 0 < μ) (hC : 0 < C)
    (hγ : 0 < γ) (b : ℝ → ℝ) (hb_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ b s) (hb_cont : Continuous b)
    (Eb : SolutionSpaceX →L[ℂ] SolutionSpaceX)
    (hEb_coeff : ∀ (H : SolutionSpaceX) (s : NNReal) (m : Fin 3 → ℤ),
      Fourier.fourierCoeffDist (Eb H s) m =
        Real.exp (-μ * b (s : ℝ) * ‖Fourier.intVec m‖) • Fourier.fourierCoeffDist (H s) m)
    (hdecay : ∀ (t s : ℝ) (k : Fin 3 → ℤ), 0 ≤ s → s ≤ t → k ≠ 0 →
      Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * b s * ‖Fourier.intVec k‖ -
        μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) ≤
        C * Real.exp (-γ * (t - s) * ‖Fourier.intVec k‖ ^ 2))
    (F G : SolutionSpaceX) (t : NNReal) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist
      (weightedBilinearRaw hμ hC hγ b hb_nonneg hb_cont Eb hEb_coeff hdecay F G t) k =
      weightedDuhamelModeHat μ b Eb F G t k :=
  Fourier.SpaceTimePMZ.fourierCoeffDist_ofModeTraj _ _ _ _ _ _ t k

private theorem norm_weightedBilinearRaw_le {μ C γ : ℝ} (hμ : 0 < μ) (hC : 0 < C) (hγ : 0 < γ)
    (b : ℝ → ℝ) (hb_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ b s) (hb_cont : Continuous b)
    (Eb : SolutionSpaceX →L[ℂ] SolutionSpaceX)
    (hEb_coeff : ∀ (H : SolutionSpaceX) (s : NNReal) (m : Fin 3 → ℤ),
      Fourier.fourierCoeffDist (Eb H s) m =
        Real.exp (-μ * b (s : ℝ) * ‖Fourier.intVec m‖) • Fourier.fourierCoeffDist (H s) m)
    (hdecay : ∀ (t s : ℝ) (k : Fin 3 → ℤ), 0 ≤ s → s ≤ t → k ≠ 0 →
      Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * b s * ‖Fourier.intVec k‖ -
        μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) ≤
        C * Real.exp (-γ * (t - s) * ‖Fourier.intVec k‖ ^ 2))
    (F G : SolutionSpaceX) :
    ‖weightedBilinearRaw hμ hC hγ b hb_nonneg hb_cont Eb hEb_coeff hdecay F G‖ ≤
      (36 * Fourier.latticeConvThreeConst * C * (1 + γ⁻¹)) * ‖F‖ * ‖G‖ := by
  refine (Fourier.SpaceTimePMZ.norm_ofModeTraj_le
    (M₁ := 36 * Fourier.latticeConvThreeConst * C * ‖F‖ * ‖G‖)
    (M₂ := Real.toNNReal ((36 * Fourier.latticeConvThreeConst * C / γ) * ‖F‖ * ‖G‖))
    (fun _ hk t ↦ weightedDuhamelModeHat_pm_bound hμ.le hC hγ.le b hb_nonneg Eb hEb_coeff
      hdecay F G hk t)
    (fun _ hk ↦ weightedDuhamelModeHat_z4_lintegral_bound hμ.le hC hγ b hb_nonneg Eb
      hEb_coeff hdecay F G hk)).trans ?_
  have hM₁_nn : 0 ≤ 36 * Fourier.latticeConvThreeConst * C * ‖F‖ * ‖G‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      Fourier.latticeConvThreeConst_pos.le) hC.le) (norm_nonneg F)) (norm_nonneg G)
  have hM₂_nn : 0 ≤ (36 * Fourier.latticeConvThreeConst * C / γ) * ‖F‖ * ‖G‖ :=
    mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity)
      Fourier.latticeConvThreeConst_pos.le) hC.le) hγ.le) (norm_nonneg F)) (norm_nonneg G)
  rw [max_eq_right hM₁_nn, Real.coe_toNNReal _ hM₂_nn, div_eq_mul_inv]
  linarith [show 36 * Fourier.latticeConvThreeConst * C * ‖F‖ * ‖G‖ +
    36 * Fourier.latticeConvThreeConst * C * γ⁻¹ * ‖F‖ * ‖G‖ =
    36 * Fourier.latticeConvThreeConst * C * (1 + γ⁻¹) * ‖F‖ * ‖G‖ by ring]

private def weightedBilinearCLMOfDecay {μ C γ : ℝ} (hμ : 0 < μ) (hC : 0 < C) (hγ : 0 < γ)
    (b : ℝ → ℝ) (hb_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ b s) (hb_cont : Continuous b)
    (Eb : SolutionSpaceX →L[ℂ] SolutionSpaceX)
    (hEb_coeff : ∀ (H : SolutionSpaceX) (s : NNReal) (m : Fin 3 → ℤ),
      Fourier.fourierCoeffDist (Eb H s) m =
        Real.exp (-μ * b (s : ℝ) * ‖Fourier.intVec m‖) • Fourier.fourierCoeffDist (H s) m)
    (hdecay : ∀ (t s : ℝ) (k : Fin 3 → ℤ), 0 ≤ s → s ≤ t → k ≠ 0 →
      Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * b s * ‖Fourier.intVec k‖ -
        μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) ≤
        C * Real.exp (-γ * (t - s) * ‖Fourier.intVec k‖ ^ 2)) :
    SolutionSpaceX →L[ℂ] SolutionSpaceX →L[ℂ] SolutionSpaceX :=
  LinearMap.mkContinuous₂
    { toFun := fun F ↦
        { toFun := fun G ↦ weightedBilinearRaw hμ hC hγ b hb_nonneg hb_cont Eb hEb_coeff hdecay F G
          map_add' := fun G₁ G₂ ↦ Fourier.SpaceTimePMZ.ext <| funext fun t ↦
            Fourier.PeriodicDist.ext_fourierCoeff fun k ↦ by
              change Fourier.fourierCoeffDist
                (weightedBilinearRaw hμ hC hγ b hb_nonneg hb_cont Eb hEb_coeff hdecay
                  F (G₁ + G₂) t) k =
                Fourier.fourierCoeffDist
                  ((weightedBilinearRaw hμ hC hγ b hb_nonneg hb_cont Eb hEb_coeff hdecay F G₁ +
                    weightedBilinearRaw hμ hC hγ b hb_nonneg hb_cont Eb hEb_coeff hdecay F G₂)
                    t) k
              rw [Fourier.SpaceTimePMZ.add_apply, Fourier.fourierCoeffDist_add,
                fourierCoeffDist_weightedBilinearRaw, fourierCoeffDist_weightedBilinearRaw,
                fourierCoeffDist_weightedBilinearRaw]
              dsimp [weightedDuhamelModeHat]; rw [← neg_add, ← integral_add
                (integrableOn_weightedDuhamelIntegrand hμ.le hC hγ.le b hb_nonneg Eb hEb_coeff
                  hdecay F G₁ (t : ℝ) k)
                (integrableOn_weightedDuhamelIntegrand hμ.le hC hγ.le b hb_nonneg Eb hEb_coeff
                  hdecay F G₂ (t : ℝ) k)]
              exact congrArg Neg.neg (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
                simp [weightedDuhamelIntegrand, map_add, Fourier.pmTwoConvectiveLeray_add_right,
                  smul_add])
          map_smul' := fun c G ↦ Fourier.SpaceTimePMZ.ext <| funext fun t ↦
            Fourier.PeriodicDist.ext_fourierCoeff fun k ↦ by
              change Fourier.fourierCoeffDist
                (weightedBilinearRaw hμ hC hγ b hb_nonneg hb_cont Eb hEb_coeff hdecay
                  F (c • G) t) k =
                Fourier.fourierCoeffDist
                  ((c • weightedBilinearRaw hμ hC hγ b hb_nonneg hb_cont Eb hEb_coeff hdecay F G)
                    t) k
              rw [Fourier.SpaceTimePMZ.smul_apply, Fourier.fourierCoeffDist_smul,
                fourierCoeffDist_weightedBilinearRaw, fourierCoeffDist_weightedBilinearRaw]
              dsimp [weightedDuhamelModeHat]
              have hint : (∫ s in Ioc (0 : ℝ) (t : ℝ),
                  weightedDuhamelIntegrand μ b Eb F (c • G) (t : ℝ) s k) =
                  c • ∫ s in Ioc (0 : ℝ) (t : ℝ),
                    weightedDuhamelIntegrand μ b Eb F G (t : ℝ) s k := by
                rw [← integral_smul]
                refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
                dsimp [weightedDuhamelIntegrand]
                rw [map_smul, show (c • Eb G).toSpaceTimePM = c • (Eb G).toSpaceTimePM from rfl,
                  Fourier.SpaceTimePM.slice_smul,
                  fourierCoeffDist_pmTwoConvectiveLeray_smul_right', smul_comm]
              rw [hint, smul_neg] }
      map_add' := fun F₁ F₂ ↦ by
        ext G : 1; ext1; funext t; refine Fourier.PeriodicDist.ext_fourierCoeff fun k ↦ ?_
        change Fourier.fourierCoeffDist
          (weightedBilinearRaw hμ hC hγ b hb_nonneg hb_cont Eb hEb_coeff hdecay
            (F₁ + F₂) G t) k =
          Fourier.fourierCoeffDist
            ((weightedBilinearRaw hμ hC hγ b hb_nonneg hb_cont Eb hEb_coeff hdecay F₁ G +
              weightedBilinearRaw hμ hC hγ b hb_nonneg hb_cont Eb hEb_coeff hdecay F₂ G) t) k
        rw [Fourier.SpaceTimePMZ.add_apply, Fourier.fourierCoeffDist_add,
          fourierCoeffDist_weightedBilinearRaw, fourierCoeffDist_weightedBilinearRaw,
          fourierCoeffDist_weightedBilinearRaw]
        dsimp [weightedDuhamelModeHat]; rw [← neg_add, ← integral_add
          (integrableOn_weightedDuhamelIntegrand hμ.le hC hγ.le b hb_nonneg Eb hEb_coeff
            hdecay F₁ G (t : ℝ) k)
          (integrableOn_weightedDuhamelIntegrand hμ.le hC hγ.le b hb_nonneg Eb hEb_coeff
            hdecay F₂ G (t : ℝ) k)]
        exact congrArg Neg.neg (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
          simp [weightedDuhamelIntegrand, map_add, Fourier.pmTwoConvectiveLeray_add_left,
            smul_add])
      map_smul' := fun c F ↦ by
        ext G : 1; ext1; funext t; refine Fourier.PeriodicDist.ext_fourierCoeff fun k ↦ ?_
        change Fourier.fourierCoeffDist
          (weightedBilinearRaw hμ hC hγ b hb_nonneg hb_cont Eb hEb_coeff hdecay
            (c • F) G t) k =
          Fourier.fourierCoeffDist
            ((c • weightedBilinearRaw hμ hC hγ b hb_nonneg hb_cont Eb hEb_coeff hdecay F G) t) k
        rw [Fourier.SpaceTimePMZ.smul_apply, Fourier.fourierCoeffDist_smul,
          fourierCoeffDist_weightedBilinearRaw, fourierCoeffDist_weightedBilinearRaw]
        dsimp [weightedDuhamelModeHat]
        have hint : (∫ s in Ioc (0 : ℝ) (t : ℝ),
            weightedDuhamelIntegrand μ b Eb (c • F) G (t : ℝ) s k) =
            c • ∫ s in Ioc (0 : ℝ) (t : ℝ),
              weightedDuhamelIntegrand μ b Eb F G (t : ℝ) s k := by
          rw [← integral_smul]
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
          dsimp [weightedDuhamelIntegrand]
          rw [map_smul, show (c • Eb F).toSpaceTimePM = c • (Eb F).toSpaceTimePM from rfl,
            Fourier.SpaceTimePM.slice_smul,
            fourierCoeffDist_pmTwoConvectiveLeray_smul_left', smul_comm]
        rw [hint, smul_neg] }
    (36 * Fourier.latticeConvThreeConst * C * (1 + γ⁻¹))
    (norm_weightedBilinearRaw_le hμ hC hγ b hb_nonneg hb_cont Eb hEb_coeff hdecay)

/-- Bilinear norm constant $36\,c_{\mathrm{conv}}\,e^{\mu / 2}(1 + 2\mu^{-1})$ for the
$\sqrt{t}$-weighted Duhamel bilinear form on `SolutionSpaceX`. -/
@[expose] def weightedBilinearConstSqrt (μ : ℝ) : ℝ :=
  36 * Fourier.latticeConvThreeConst * Real.exp (μ / 2) * (1 + (μ / 2)⁻¹)

/-- Unfolding formula for `weightedBilinearConstSqrt`. -/
theorem weightedBilinearConstSqrt_def (μ : ℝ) :
    weightedBilinearConstSqrt μ =
      36 * Fourier.latticeConvThreeConst * Real.exp (μ / 2) * (1 + (μ / 2)⁻¹) := rfl

/-- Positivity of `weightedBilinearConstSqrt μ` for $\mu > 0$. -/
theorem weightedBilinearConstSqrt_pos {μ : ℝ} (hμ : 0 < μ) :
    0 < weightedBilinearConstSqrt μ := by
  rw [weightedBilinearConstSqrt_def]
  exact mul_pos (mul_pos (mul_pos (by positivity) Fourier.latticeConvThreeConst_pos)
    (Real.exp_pos _)) (by positivity)

/-- The $\sqrt{t}$-weighted Duhamel bilinear operator
$B_{\sqrt{\cdot}}(F, G)(t) = -\int_0^t e^{\mu \sqrt{t} |D|} e^{\mu(t - s)\Delta}
\mathbb{P}\,\mathrm{div}(e^{-\mu \sqrt{s} |D|} F(s) \otimes
e^{-\mu \sqrt{s} |D|} G(s))\,\mathrm{d}s$ on `SolutionSpaceX`. -/
def weightedBilinearSqrt {μ : ℝ} (hμ : 0 < μ) :
    SolutionSpaceX →L[ℂ] SolutionSpaceX →L[ℂ] SolutionSpaceX :=
  weightedBilinearCLMOfDecay hμ (Real.exp_pos _) (half_pos hμ) Real.sqrt
    (fun _ _ ↦ Real.sqrt_nonneg _) Real.continuous_sqrt (backwardExpSqrt hμ.le)
    (fun H s m ↦ by simp [neg_mul])
    (fun t s k hs hst _ ↦ (claim_two_sqrt hμ.le hs hst k).trans_eq (by ring_nf))

/-- Fourier coefficient formula for `weightedBilinearSqrt`. -/
@[simp, grind =]
theorem fourierCoeffDist_weightedBilinearSqrt {μ : ℝ} (hμ : 0 < μ) (F G : SolutionSpaceX)
    (t : NNReal) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (weightedBilinearSqrt hμ F G t) k =
      - ∫ s in Ioc (0 : ℝ) (t : ℝ),
        Real.exp (μ * Real.sqrt (t : ℝ) * ‖Fourier.intVec k‖ -
            μ * ((t : ℝ) - s) * ‖Fourier.intVec k‖ ^ 2) •
          Fourier.fourierCoeffDist
            (Fourier.pmTwoConvectiveLeray
              ((backwardExpSqrt hμ.le F).toSpaceTimePM.slice (Real.toNNReal s))
              ((backwardExpSqrt hμ.le G).toSpaceTimePM.slice (Real.toNNReal s))) k := by
  unfold weightedBilinearSqrt weightedBilinearCLMOfDecay
  simp only [LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact fourierCoeffDist_weightedBilinearRaw _ _ _ _ _ _ _ _ _ F G t k

/-- Combined $X$-norm continuity bound for `weightedBilinearSqrt`. -/
theorem norm_weightedBilinearSqrt_le {μ : ℝ} (hμ : 0 < μ) (F G : SolutionSpaceX) :
    ‖weightedBilinearSqrt hμ F G‖ ≤ weightedBilinearConstSqrt μ * ‖F‖ * ‖G‖ := by
  unfold weightedBilinearSqrt weightedBilinearCLMOfDecay
  simp only [LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [weightedBilinearConstSqrt_def]
  exact norm_weightedBilinearRaw_le hμ (Real.exp_pos (μ / 2)) (half_pos hμ) Real.sqrt
    (fun _ _ ↦ Real.sqrt_nonneg _) Real.continuous_sqrt (backwardExpSqrt hμ.le)
    (fun H s m ↦ by simp [neg_mul])
    (fun t s k hs hst _ ↦ (claim_two_sqrt hμ.le hs hst k).trans_eq (by ring_nf)) F G

/-- Operator-norm bound `‖weightedBilinearSqrt hμ‖ ≤ weightedBilinearConstSqrt μ`. -/
theorem opNorm_weightedBilinearSqrt_le {μ : ℝ} (hμ : 0 < μ) :
    ‖weightedBilinearSqrt hμ‖ ≤ weightedBilinearConstSqrt μ :=
  (weightedBilinearSqrt hμ).opNorm_le_of_bilinear_bound
    (weightedBilinearConstSqrt_pos hμ).le (norm_weightedBilinearSqrt_le hμ)

/-- Intertwining of `weightedBilinearSqrt` with `navierStokesBilinear` under
`backwardExpSqrt`. -/
theorem backwardExpSqrt_weightedBilinearSqrt {μ : ℝ} (hμ : 0 < μ) (F G : SolutionSpaceX) :
    backwardExpSqrt hμ.le (weightedBilinearSqrt hμ F G) =
      navierStokesBilinear hμ (backwardExpSqrt hμ.le F) (backwardExpSqrt hμ.le G) :=
  Fourier.SpaceTimePMZ.ext <| funext fun t ↦ Fourier.PeriodicDist.ext_fourierCoeff fun k ↦ by
    change Fourier.fourierCoeffDist (backwardExpSqrt hμ.le (weightedBilinearSqrt hμ F G) t) k =
      Fourier.fourierCoeffDist
        (navierStokesBilinear hμ (backwardExpSqrt hμ.le F) (backwardExpSqrt hμ.le G) t) k
    rw [fourierCoeffDist_backwardExpSqrt, fourierCoeffDist_weightedBilinearSqrt,
      fourierCoeffDist_navierStokesBilinear, smul_neg]
    congr 1
    let L : Vec3C →L[ℂ] Vec3C :=
      (Real.exp (-(μ * Real.sqrt (t : ℝ)) * ‖Fourier.intVec k‖) : ℝ) •
        ContinuousLinearMap.id ℂ Vec3C
    have hL_apply (v : Vec3C) :
        L v = Real.exp (-(μ * Real.sqrt (t : ℝ)) * ‖Fourier.intVec k‖) • v := rfl
    change L (∫ s in Ioc (0 : ℝ) (t : ℝ),
      weightedDuhamelIntegrand μ Real.sqrt (backwardExpSqrt hμ.le) F G (t : ℝ) s k) = _
    rw [← L.integral_comp_comm
      (integrableOn_weightedDuhamelIntegrand hμ.le (Real.exp_pos _) (half_pos hμ).le Real.sqrt
        (fun _ _ ↦ Real.sqrt_nonneg _) (backwardExpSqrt hμ.le)
        (fun H s m ↦ by simp [neg_mul])
        (fun a b k hs hab _ ↦ (claim_two_sqrt hμ.le hs hab k).trans_eq (by ring_nf))
        F G (t : ℝ) k)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [hL_apply]
    dsimp [weightedDuhamelIntegrand]
    rw [smul_smul, ← Real.exp_add]
    congr 2; ring

/-- Bilinear norm constant $36\,c_{\mathrm{conv}}\,(1 + ((1 - \alpha)\mu)^{-1})$ for the
$\alpha t$-weighted Duhamel bilinear form on `SolutionSpaceX`. -/
@[expose] def weightedBilinearConstLinear (μ α : ℝ) : ℝ :=
  36 * Fourier.latticeConvThreeConst * (1 + ((1 - α) * μ)⁻¹)

/-- Unfolding formula for `weightedBilinearConstLinear`. -/
theorem weightedBilinearConstLinear_def (μ α : ℝ) :
    weightedBilinearConstLinear μ α =
      36 * Fourier.latticeConvThreeConst * (1 + ((1 - α) * μ)⁻¹) := rfl

/-- Positivity of `weightedBilinearConstLinear μ α` for $\mu > 0$ and $\alpha < 1$. -/
theorem weightedBilinearConstLinear_pos {μ α : ℝ} (hμ : 0 < μ) (hα1 : α < 1) :
    0 < weightedBilinearConstLinear μ α := by
  rw [weightedBilinearConstLinear_def]
  have : 0 < (1 - α) * μ := mul_pos (sub_pos.2 hα1) hμ
  exact mul_pos (mul_pos (by positivity) Fourier.latticeConvThreeConst_pos) (by positivity)

/-- The $\alpha t$-weighted Duhamel bilinear operator
$B_{\alpha\cdot}(F, G)(t) = -\int_0^t e^{\mu \alpha t |D|} e^{\mu(t - s)\Delta}
\mathbb{P}\,\mathrm{div}(e^{-\mu \alpha s |D|} F(s) \otimes
e^{-\mu \alpha s |D|} G(s))\,\mathrm{d}s$ on `SolutionSpaceX`. -/
def weightedBilinearLinear {μ α : ℝ} (hμ : 0 < μ) (hα0 : 0 < α) (hα1 : α < 1) :
    SolutionSpaceX →L[ℂ] SolutionSpaceX →L[ℂ] SolutionSpaceX :=
  weightedBilinearCLMOfDecay hμ zero_lt_one (mul_pos (sub_pos.2 hα1) hμ)
    (fun t ↦ α * t) (fun _ ht ↦ mul_nonneg hα0.le ht) (by fun_prop)
    (backwardExpLinear hμ.le hα0.le)
    (fun H s m ↦ by simp [neg_mul])
    (fun t s k _ hst _ ↦ (claim_two_linear hα0.le hμ.le hst k).trans_eq (by ring_nf))

/-- Fourier coefficient formula for `weightedBilinearLinear`. -/
@[simp, grind =]
theorem fourierCoeffDist_weightedBilinearLinear {μ α : ℝ} (hμ : 0 < μ) (hα0 : 0 < α)
    (hα1 : α < 1) (F G : SolutionSpaceX) (t : NNReal) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (weightedBilinearLinear hμ hα0 hα1 F G t) k =
      - ∫ s in Ioc (0 : ℝ) (t : ℝ),
        Real.exp (μ * (α * (t : ℝ)) * ‖Fourier.intVec k‖ -
            μ * ((t : ℝ) - s) * ‖Fourier.intVec k‖ ^ 2) •
          Fourier.fourierCoeffDist
            (Fourier.pmTwoConvectiveLeray
              ((backwardExpLinear hμ.le hα0.le F).toSpaceTimePM.slice (Real.toNNReal s))
              ((backwardExpLinear hμ.le hα0.le G).toSpaceTimePM.slice (Real.toNNReal s))) k := by
  unfold weightedBilinearLinear weightedBilinearCLMOfDecay
  simp only [LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact fourierCoeffDist_weightedBilinearRaw _ _ _ _ _ _ _ _ _ F G t k

/-- Combined $X$-norm continuity bound for `weightedBilinearLinear`. -/
theorem norm_weightedBilinearLinear_le {μ α : ℝ} (hμ : 0 < μ) (hα0 : 0 < α) (hα1 : α < 1)
    (F G : SolutionSpaceX) :
    ‖weightedBilinearLinear hμ hα0 hα1 F G‖ ≤ weightedBilinearConstLinear μ α * ‖F‖ * ‖G‖ := by
  unfold weightedBilinearLinear weightedBilinearCLMOfDecay
  simp only [LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [weightedBilinearConstLinear_def]
  exact (norm_weightedBilinearRaw_le _ _ _ _ _ _ _ _ _ F G).trans_eq (by ring)

/-- Operator-norm bound `‖weightedBilinearLinear hμ hα0 hα1‖ ≤ weightedBilinearConstLinear μ α`. -/
theorem opNorm_weightedBilinearLinear_le {μ α : ℝ} (hμ : 0 < μ) (hα0 : 0 < α) (hα1 : α < 1) :
    ‖weightedBilinearLinear hμ hα0 hα1‖ ≤ weightedBilinearConstLinear μ α :=
  (weightedBilinearLinear hμ hα0 hα1).opNorm_le_of_bilinear_bound
    (weightedBilinearConstLinear_pos hμ hα1).le (norm_weightedBilinearLinear_le hμ hα0 hα1)

/-- Intertwining of `weightedBilinearLinear` with `navierStokesBilinear` under
`backwardExpLinear`. -/
theorem backwardExpLinear_weightedBilinearLinear {μ α : ℝ} (hμ : 0 < μ) (hα0 : 0 < α)
    (hα1 : α < 1) (F G : SolutionSpaceX) :
    backwardExpLinear hμ.le hα0.le (weightedBilinearLinear hμ hα0 hα1 F G) =
      navierStokesBilinear hμ (backwardExpLinear hμ.le hα0.le F)
        (backwardExpLinear hμ.le hα0.le G) :=
  Fourier.SpaceTimePMZ.ext <| funext fun t ↦ Fourier.PeriodicDist.ext_fourierCoeff fun k ↦ by
    change Fourier.fourierCoeffDist
      (backwardExpLinear hμ.le hα0.le (weightedBilinearLinear hμ hα0 hα1 F G) t) k =
      Fourier.fourierCoeffDist
        (navierStokesBilinear hμ (backwardExpLinear hμ.le hα0.le F)
          (backwardExpLinear hμ.le hα0.le G) t) k
    rw [fourierCoeffDist_backwardExpLinear, fourierCoeffDist_weightedBilinearLinear,
      fourierCoeffDist_navierStokesBilinear, smul_neg]
    congr 1
    let L : Vec3C →L[ℂ] Vec3C :=
      (Real.exp (-(μ * (α * (t : ℝ))) * ‖Fourier.intVec k‖) : ℝ) •
        ContinuousLinearMap.id ℂ Vec3C
    have hL_apply (v : Vec3C) :
        L v = Real.exp (-(μ * (α * (t : ℝ))) * ‖Fourier.intVec k‖) • v := rfl
    change L (∫ s in Ioc (0 : ℝ) (t : ℝ),
      weightedDuhamelIntegrand μ (fun t ↦ α * t)
        (backwardExpLinear hμ.le hα0.le) F G (t : ℝ) s k) = _
    rw [← L.integral_comp_comm
      (integrableOn_weightedDuhamelIntegrand hμ.le zero_lt_one (mul_pos (sub_pos.2 hα1) hμ).le
        (fun t ↦ α * t) (fun _ ht ↦ mul_nonneg hα0.le ht) (backwardExpLinear hμ.le hα0.le)
        (fun H s m ↦ by simp [neg_mul])
        (fun a b k _ hab _ ↦ (claim_two_linear hα0.le hμ.le hab k).trans_eq (by ring_nf))
        F G (t : ℝ) k)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [hL_apply]
    dsimp [weightedDuhamelIntegrand]
    rw [smul_smul, ← Real.exp_add]
    congr 2; ring

end Papers.arxiv_2402_01038
