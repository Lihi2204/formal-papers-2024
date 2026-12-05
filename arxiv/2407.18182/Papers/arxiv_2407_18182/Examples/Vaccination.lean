module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olena Melnikov, Johannes Milz, "Convergence
   Rates for Ensemble-Based Solutions to Optimal Control of Uncertain Dynamical Systems",
   arXiv:2407.18182 (v2), https://arxiv.org/abs/2407.18182v2, DOI:
   https://doi.org/10.1137/24m1693076.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18182.Examples.VaccinationRescaling
public import Papers.arxiv_2407_18182.StateAdjoint

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# SEIR Dynamics, R-Decoupling, Mayer Augmentation, and Walter Invariance (Section 8.2, Part II)

Formalizes the 5-state SEIR ODE `(S, E, I, R, M)` on `[0, 20]` (Miller--Neilan eqs. (4.1)--(4.5)),
its equivalence with the `R`-decoupled 4-state system, time-rescaling and Mayer state augmentation
onto `[0, 1]` (`vaccinationAugF0`, `vaccinationAugF1`, `vaccinationAugCost`) together with exact
solution and objective equivalences, and Walter-style positivity and compact invariant-tube
bounds (`seirMMax`, `seirInvRadius`) across all feasible vaccination controls and uncertainty
parameters in `VaccinationXi`, under standard Lean axioms. Publicly re-exports
`Papers.arxiv_2407_18182.Examples.VaccinationRescaling`.

## Main declarations

- SEIR ODE & decoupling: `seirHorizonRHS`, `IsSEIRHorizonSolution`, `seir4HorizonRHS`,
  `IsSEIR4HorizonSolution`, `isSEIRHorizonSolution_iff_fourState`.
- Rescaled Mayer augmentation: `vaccinationAugF0`, `vaccinationAugF1`, `vaccinationAugX0`,
  `vaccinationAugCost`, `isSEIR4HorizonSolution_iff_isStateSolution_augmented`,
  `vaccinationHorizonObj_eq_augmentedCompositeObj`.
- Walter positivity & invariant region: `seirMMax`, `seirMMax_pos`, `seirSum_eq_M`,
  `seir_positivity_and_upper_bound`, `seirInvRadius`, `seirInvRadius_pos`,
  `norm_augmented_le_seirInvRadius`.

## Source correspondence

Anchored to `EnsembleControl-arXiv-v2.tex` (`arXiv:2407.18182v2`),
Section 8.2 (`\label{subsec:vaccination}`, lines 1405–1503).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2407_18182

/-! ### 1. SEIR Horizon ODE, R-Decoupling, and Mayer State Augmentation -/

section SEIRDynamicsAndAugmentation

/-- 5-state SEIR right-hand side `(S, E, I, R, M)` from Miller--Neilan (4.1)--(4.5). -/
noncomputable def seirHorizonRHS (ξ : VaccinationXi) (x : StateSpace 5) (v : ℝ) : StateSpace 5 :=
  WithLp.toLp 2 ![
    seirB ξ * x 4 - seirD ξ * x 0 - seirC ξ * x 0 * x 2 - v * x 0,
    seirC ξ * x 0 * x 2 - (seirE ξ + seirD ξ) * x 1,
    seirE ξ * x 1 - (seirG ξ + seirA ξ + seirD ξ) * x 2,
    seirG ξ * x 2 - seirD ξ * x 3 + v * x 0,
    (seirB ξ - seirD ξ) * x 4 - seirA ξ * x 2
  ]

theorem seirHorizonRHS_def (ξ : VaccinationXi) (x : StateSpace 5) (v : ℝ) :
    seirHorizonRHS ξ x v = WithLp.toLp 2 ![
      seirB ξ * x 4 - seirD ξ * x 0 - seirC ξ * x 0 * x 2 - v * x 0,
      seirC ξ * x 0 * x 2 - (seirE ξ + seirD ξ) * x 1,
      seirE ξ * x 1 - (seirG ξ + seirA ξ + seirD ξ) * x 2,
      seirG ξ * x 2 - seirD ξ * x 3 + v * x 0,
      (seirB ξ - seirD ξ) * x 4 - seirA ξ * x 2
    ] := by rfl

/-- Carathéodory integral solution on `[0, 20]` to the 5-state SEIR ODE. -/
def IsSEIRHorizonSolution (ξ : VaccinationXi) (u : VaccinationHorizonControl)
    (x : ℝ → StateSpace 5) : Prop :=
  ContinuousOn x (Set.Icc 0 vaccinationTf) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) vaccinationTf,
      x t = seirInitialState + ∫ s in (0 : ℝ)..t, seirHorizonRHS ξ (x s) (u s)

@[simp, grind =]
theorem isSEIRHorizonSolution_iff (ξ : VaccinationXi) (u : VaccinationHorizonControl)
    (x : ℝ → StateSpace 5) :
    IsSEIRHorizonSolution ξ u x ↔ ContinuousOn x (Set.Icc 0 vaccinationTf) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) vaccinationTf,
        x t = seirInitialState + ∫ s in (0 : ℝ)..t, seirHorizonRHS ξ (x s) (u s) := Iff.rfl

/-- 4-state `R`-decoupled SEIR right-hand side `(S, E, I, M)`. -/
noncomputable def seir4HorizonRHS (ξ : VaccinationXi) (x : StateSpace 4) (v : ℝ) : StateSpace 4 :=
  WithLp.toLp 2 ![
    seirB ξ * x 3 - seirD ξ * x 0 - seirC ξ * x 0 * x 2 - v * x 0,
    seirC ξ * x 0 * x 2 - (seirE ξ + seirD ξ) * x 1,
    seirE ξ * x 1 - (seirG ξ + seirA ξ + seirD ξ) * x 2,
    (seirB ξ - seirD ξ) * x 3 - seirA ξ * x 2
  ]

theorem seir4HorizonRHS_def (ξ : VaccinationXi) (x : StateSpace 4) (v : ℝ) :
    seir4HorizonRHS ξ x v = WithLp.toLp 2 ![
      seirB ξ * x 3 - seirD ξ * x 0 - seirC ξ * x 0 * x 2 - v * x 0,
      seirC ξ * x 0 * x 2 - (seirE ξ + seirD ξ) * x 1,
      seirE ξ * x 1 - (seirG ξ + seirA ξ + seirD ξ) * x 2,
      (seirB ξ - seirD ξ) * x 3 - seirA ξ * x 2
    ] := by rfl

/-- Carathéodory integral solution on `[0, 20]` to the 4-state `R`-decoupled SEIR ODE. -/
def IsSEIR4HorizonSolution (ξ : VaccinationXi) (u : VaccinationHorizonControl)
    (x : ℝ → StateSpace 4) : Prop :=
  ContinuousOn x (Set.Icc 0 vaccinationTf) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) vaccinationTf,
      x t = seir4InitialState + ∫ s in (0 : ℝ)..t, seir4HorizonRHS ξ (x s) (u s)

@[simp, grind =]
theorem isSEIR4HorizonSolution_iff (ξ : VaccinationXi) (u : VaccinationHorizonControl)
    (x : ℝ → StateSpace 4) :
    IsSEIR4HorizonSolution ξ u x ↔ ContinuousOn x (Set.Icc 0 vaccinationTf) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) vaccinationTf,
        x t = seir4InitialState + ∫ s in (0 : ℝ)..t, seir4HorizonRHS ξ (x s) (u s) := Iff.rfl

private lemma seirHorizonRHS_0 (ξ : VaccinationXi) (x : StateSpace 5) (v : ℝ) :
    seirHorizonRHS ξ x v 0 = seirB ξ * x 4 - seirD ξ * x 0 - seirC ξ * x 0 * x 2 - v * x 0 := rfl
private lemma seirHorizonRHS_1 (ξ : VaccinationXi) (x : StateSpace 5) (v : ℝ) :
    seirHorizonRHS ξ x v 1 = seirC ξ * x 0 * x 2 - (seirE ξ + seirD ξ) * x 1 := rfl
private lemma seirHorizonRHS_2 (ξ : VaccinationXi) (x : StateSpace 5) (v : ℝ) :
    seirHorizonRHS ξ x v 2 = seirE ξ * x 1 - (seirG ξ + seirA ξ + seirD ξ) * x 2 := rfl
private lemma seirHorizonRHS_3 (ξ : VaccinationXi) (x : StateSpace 5) (v : ℝ) :
    seirHorizonRHS ξ x v 3 = seirG ξ * x 2 - seirD ξ * x 3 + v * x 0 := rfl
private lemma seirHorizonRHS_4 (ξ : VaccinationXi) (x : StateSpace 5) (v : ℝ) :
    seirHorizonRHS ξ x v 4 = (seirB ξ - seirD ξ) * x 4 - seirA ξ * x 2 := rfl
private lemma seirInitialState_4 : seirInitialState 4 = 1165 := by
  rw [seirInitialState_def]; rfl
private lemma seir4HorizonRHS_0 (ξ : VaccinationXi) (x : StateSpace 4) (v : ℝ) :
    seir4HorizonRHS ξ x v 0 = seirB ξ * x 3 - seirD ξ * x 0 - seirC ξ * x 0 * x 2 - v * x 0 := rfl

private lemma restrict_Ioo_eq_restrict_Icc_tf :
    volume.restrict (Ioo (0 : ℝ) vaccinationTf) = volume.restrict (Icc (0 : ℝ) vaccinationTf) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

private lemma continuousOn_toState {k : ℕ} {f : ℝ → Fin k → ℝ} {s : Set ℝ}
    (hf : ∀ i : Fin k, ContinuousOn (fun t ↦ f t i) s) :
    ContinuousOn (fun t ↦ WithLp.toLp 2 (f t)) s :=
  (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toContinuousLinearEquiv.continuous.comp_continuousOn
    (continuousOn_pi.mpr hf)

private lemma integrableOn_toState {k : ℕ} {f : ℝ → Fin k → ℝ} {s : Set ℝ}
    (hf : ∀ i : Fin k, IntegrableOn (fun t ↦ f t i) s) :
    IntegrableOn (fun t ↦ WithLp.toLp 2 (f t)) s := by
  have hsum : (fun t ↦ WithLp.toLp 2 (f t)) =
      fun t ↦ ∑ i : Fin k, f t i • WithLp.toLp 2 (Pi.single i (1 : ℝ)) := by
    funext t; ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  suffices h : ∀ S : Finset (Fin k),
      IntegrableOn (fun t ↦ ∑ i ∈ S, f t i • WithLp.toLp 2 (Pi.single i (1 : ℝ))) s from
    h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrableOn_zero
  | @insert a S haS ih =>
    simp only [Finset.sum_insert haS]
    exact ((hf a).smul_const _).add ih

private lemma integrableOn_horizon_control (u : VaccinationHorizonControl) :
    IntegrableOn u (Icc (0 : ℝ) vaccinationTf) := by
  have hfin : volume (Ioo (0 : ℝ) vaccinationTf) < ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have : Fact (volume (Ioo (0 : ℝ) vaccinationTf) < ⊤) := ⟨hfin⟩
  have hu_int : IntegrableOn u (Ioo (0 : ℝ) vaccinationTf) := (Lp.memLp u).integrable one_le_two
  exact hu_int.congr_set_ae Ioo_ae_eq_Icc.symm

private lemma to_intervalIntegrable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (h : IntegrableOn f (Icc a b)) : IntervalIntegrable f volume a b := by
  have h' : IntegrableOn f (Set.uIcc a b) := by rwa [uIcc_of_le hab]
  exact h'.intervalIntegrable

private lemma coord_integral_eq {k : ℕ} {a b : StateSpace k} {g : ℝ → StateSpace k} {t : ℝ}
    (hint : IntervalIntegrable g volume 0 t) (h : a = b + ∫ s in (0 : ℝ)..t, g s) (i : Fin k) :
    a i = b i + ∫ s in (0 : ℝ)..t, g s i := by
  have hc := congrArg (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin k ↦ ℝ) i) h
  rw [map_add, ← (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin k ↦ ℝ) i).intervalIntegral_comp_comm hint] at hc
  simpa [PiLp.proj_apply] using hc

private lemma proj_add_integral_eq {k : ℕ} (b : StateSpace k) (g : ℝ → StateSpace k) {t : ℝ}
    (hint : IntervalIntegrable g volume 0 t) (i : Fin k) :
    (b + ∫ s in (0 : ℝ)..t, g s) i = b i + ∫ s in (0 : ℝ)..t, g s i :=
  coord_integral_eq hint rfl i

private lemma integrableOn_mul_continuousOn {f g : ℝ → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : IntegrableOn g (Icc 0 T)) :
    IntegrableOn (fun s ↦ f s * g s) (Icc 0 T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine hg.norm.const_mul C |>.mono'
    ((hf.aestronglyMeasurable measurableSet_Icc).mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC s hs) (norm_nonneg _)

private lemma integrableOn_seirHorizonRHS_on {ξ : VaccinationXi} {u : VaccinationHorizonControl}
    {x : ℝ → StateSpace 5} {T : ℝ} (hT : T ≤ vaccinationTf) (hx : ContinuousOn x (Icc 0 T)) :
    IntegrableOn (fun s ↦ seirHorizonRHS ξ (x s) (u s)) (Icc 0 T) := by
  have hu := (integrableOn_horizon_control u).mono_set (Icc_subset_Icc_right hT)
  have hc : ∀ i : Fin 5, ContinuousOn (fun s ↦ x s i) (Icc 0 T) :=
    fun i ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) i).continuous.comp_continuousOn hx
  have hu0 : IntegrableOn (fun s ↦ u s * x s 0) (Icc 0 T) := by
    simpa [mul_comm] using integrableOn_mul_continuousOn (hc 0) hu
  simp only [seirHorizonRHS_def]
  refine integrableOn_toState fun i ↦ ?_
  fin_cases i <;> dsimp only
  · exact ((((((hc 4).const_mul (seirB ξ)).sub ((hc 0).const_mul (seirD ξ))).sub
      (((hc 0).mul (hc 2)).const_mul (seirC ξ))).integrableOn_Icc).sub hu0).congr_fun
      (fun _ _ ↦ by dsimp; ring) measurableSet_Icc
  · exact (((((hc 0).mul (hc 2)).const_mul (seirC ξ)).sub
      ((hc 1).const_mul (seirE ξ + seirD ξ))).integrableOn_Icc).congr_fun
      (fun _ _ ↦ by dsimp; ring) measurableSet_Icc
  · exact ((((hc 1).const_mul (seirE ξ)).sub
      ((hc 2).const_mul (seirG ξ + seirA ξ + seirD ξ))).integrableOn_Icc).congr_fun
      (fun _ _ ↦ by dsimp) measurableSet_Icc
  · exact (((((hc 2).const_mul (seirG ξ)).sub
      ((hc 3).const_mul (seirD ξ))).integrableOn_Icc).add hu0).congr_fun
      (fun _ _ ↦ by dsimp) measurableSet_Icc
  · exact ((((hc 4).const_mul (seirB ξ - seirD ξ)).sub
      ((hc 2).const_mul (seirA ξ))).integrableOn_Icc).congr_fun
      (fun _ _ ↦ by dsimp) measurableSet_Icc

private lemma integrableOn_seir4HorizonRHS_on {ξ : VaccinationXi} {u : VaccinationHorizonControl}
    {x : ℝ → StateSpace 4} {T : ℝ} (hT : T ≤ vaccinationTf) (hx : ContinuousOn x (Icc 0 T)) :
    IntegrableOn (fun s ↦ seir4HorizonRHS ξ (x s) (u s)) (Icc 0 T) := by
  have hu := (integrableOn_horizon_control u).mono_set (Icc_subset_Icc_right hT)
  have hc : ∀ i : Fin 4, ContinuousOn (fun s ↦ x s i) (Icc 0 T) :=
    fun i ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) i).continuous.comp_continuousOn hx
  have hu0 : IntegrableOn (fun s ↦ u s * x s 0) (Icc 0 T) := by
    simpa [mul_comm] using integrableOn_mul_continuousOn (hc 0) hu
  simp only [seir4HorizonRHS_def]
  refine integrableOn_toState fun i ↦ ?_
  fin_cases i <;> dsimp only
  · exact ((((((hc 3).const_mul (seirB ξ)).sub ((hc 0).const_mul (seirD ξ))).sub
      (((hc 0).mul (hc 2)).const_mul (seirC ξ))).integrableOn_Icc).sub hu0).congr_fun
      (fun _ _ ↦ by dsimp; ring) measurableSet_Icc
  · exact (((((hc 0).mul (hc 2)).const_mul (seirC ξ)).sub
      ((hc 1).const_mul (seirE ξ + seirD ξ))).integrableOn_Icc).congr_fun
      (fun _ _ ↦ by dsimp; ring) measurableSet_Icc
  · exact ((((hc 1).const_mul (seirE ξ)).sub
      ((hc 2).const_mul (seirG ξ + seirA ξ + seirD ξ))).integrableOn_Icc).congr_fun
      (fun _ _ ↦ by dsimp) measurableSet_Icc
  · exact ((((hc 3).const_mul (seirB ξ - seirD ξ)).sub
      ((hc 2).const_mul (seirA ξ))).integrableOn_Icc).congr_fun
      (fun _ _ ↦ by dsimp) measurableSet_Icc

private noncomputable def seirProj4CLM : StateSpace 5 →L[ℝ] StateSpace 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1, x 2, x 4]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl }

private lemma seirProj4CLM_apply (x : StateSpace 5) :
    seirProj4CLM x = WithLp.toLp 2 ![x 0, x 1, x 2, x 4] := by rfl

private lemma seir4_to_seir5_on {ξ : VaccinationXi} {u : VaccinationHorizonControl}
    {x₄ : ℝ → StateSpace 4} {T : ℝ} (hT : T ∈ Icc (0 : ℝ) vaccinationTf)
    (hx₄_cont : ContinuousOn x₄ (Icc 0 T))
    (hx₄_sol : ∀ t ∈ Icc (0 : ℝ) T,
      x₄ t = seir4InitialState + ∫ s in (0 : ℝ)..t, seir4HorizonRHS ξ (x₄ s) (u s)) :
    ∃ x₅ : ℝ → StateSpace 5, ContinuousOn x₅ (Icc 0 T) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        x₅ t = seirInitialState + ∫ s in (0 : ℝ)..t, seirHorizonRHS ξ (x₅ s) (u s)) ∧
      ∀ t ∈ Icc (0 : ℝ) T, x₄ t = WithLp.toLp 2 ![x₅ t 0, x₅ t 1, x₅ t 2, x₅ t 4] := by
  have hc : ∀ i : Fin 4, ContinuousOn (fun s ↦ x₄ s i) (Icc 0 T) :=
    fun i ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) i).continuous.comp_continuousOn hx₄_cont
  have hu : IntegrableOn u (Icc 0 T) :=
    (integrableOn_horizon_control u).mono_set (Icc_subset_Icc_right hT.2)
  have hf_int : IntegrableOn (fun s ↦ seirG ξ * x₄ s 2 + u s * x₄ s 0) (Icc 0 T) :=
    (hc 2 |>.const_mul (seirG ξ)).integrableOn_Icc.add
      (by simpa [mul_comm] using integrableOn_mul_continuousOn (hc 0) hu)
  let fR : ℝ → ℝ → ℝ := fun s r ↦ -(seirD ξ) * r + (seirG ξ * x₄ s 2 + u s * x₄ s 0)
  have hlipR : ODE.IsCaratheodoryLipschitzOn fR 0 T (fun _ ↦ seirD ξ) := by
    refine ⟨hT.1, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ (seirD_pos ξ).le,
      fun _ ↦ aestronglyMeasurable_const.add hf_int.aestronglyMeasurable,
      by simpa only [fR, mul_zero, neg_zero, zero_add] using hf_int,
      Eventually.of_forall fun s r₁ r₂ ↦ by
        dsimp only [fR]
        rw [show -(seirD ξ) * r₁ + (seirG ξ * x₄ s 2 + u s * x₄ s 0) -
            (-(seirD ξ) * r₂ + (seirG ξ * x₄ s 2 + u s * x₄ s 0)) = -(seirD ξ) * (r₁ - r₂) by ring,
          norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos (seirD_pos ξ)]⟩
  let R : ℝ → ℝ := hlipR.forwardSol 15
  let x₅ : ℝ → StateSpace 5 := fun t ↦ WithLp.toLp 2 ![x₄ t 0, x₄ t 1, x₄ t 2, R t, x₄ t 3]
  have hx₅_cont : ContinuousOn x₅ (Icc 0 T) :=
    continuousOn_toState fun i ↦ by
      fin_cases i
      · exact hc 0
      · exact hc 1
      · exact hc 2
      · exact hlipR.continuousOn_forwardSol 15
      · exact hc 3
  have hint4_all := integrableOn_seir4HorizonRHS_on (ξ := ξ) (u := u) hT.2 hx₄_cont
  have hint5_all := integrableOn_seirHorizonRHS_on (ξ := ξ) (u := u) hT.2 hx₅_cont
  refine ⟨x₅, hx₅_cont, fun t ht ↦ ?_, fun t _ ↦ by ext i; fin_cases i <;> simp [x₅]⟩
  have hint4 := to_intervalIntegrable ht.1 (hint4_all.mono_set (Icc_subset_Icc_right ht.2))
  have hint5 := to_intervalIntegrable ht.1 (hint5_all.mono_set (Icc_subset_Icc_right ht.2))
  have h4 := hx₄_sol t ht
  have hR_t := hlipR.forwardSol_eq_add_intervalIntegral 15 t ht
  ext i
  rw [coord_integral_eq hint5 rfl i]
  fin_cases i
  · simpa [x₅, seirInitialState_def, seir4InitialState_def, seirHorizonRHS_def,
      seir4HorizonRHS_def] using coord_integral_eq hint4 h4 0
  · simpa [x₅, seirInitialState_def, seir4InitialState_def, seirHorizonRHS_def,
      seir4HorizonRHS_def] using coord_integral_eq hint4 h4 1
  · simpa [x₅, seirInitialState_def, seir4InitialState_def, seirHorizonRHS_def,
      seir4HorizonRHS_def] using coord_integral_eq hint4 h4 2
  · have hR_eq : (∫ s in (0 : ℝ)..t, fR s (hlipR.forwardSol 15 s)) =
        ∫ s in (0 : ℝ)..t, (seirHorizonRHS ξ (x₅ s) (u s)) 3 :=
      intervalIntegral.integral_congr fun s _ ↦ by
        simp [fR, R, x₅, seirHorizonRHS_def]; ring
    rw [hR_eq] at hR_t
    simpa [x₅, R, seirInitialState_def] using hR_t
  · simpa [x₅, seirInitialState_def, seir4InitialState_def, seirHorizonRHS_def,
      seir4HorizonRHS_def] using coord_integral_eq hint4 h4 3

/-- Exact equivalence between the 5-state SEIR ODE `(S, E, I, R, M)` and the `R`-decoupled
4-state system `(S, E, I, M)` on `[0, 20]`. -/
theorem isSEIRHorizonSolution_iff_fourState (ξ : VaccinationXi) (u : VaccinationHorizonControl)
    (x₄ : ℝ → StateSpace 4) :
    IsSEIR4HorizonSolution ξ u x₄ ↔
      ∃ x₅ : ℝ → StateSpace 5, IsSEIRHorizonSolution ξ u x₅ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) vaccinationTf,
          x₄ t = WithLp.toLp 2 ![x₅ t 0, x₅ t 1, x₅ t 2, x₅ t 4] := by
  have hTf : vaccinationTf ∈ Icc (0 : ℝ) vaccinationTf :=
    right_mem_Icc.mpr (by rw [vaccinationTf_def]; norm_num)
  constructor
  · intro hx₄
    rw [isSEIR4HorizonSolution_iff] at hx₄
    obtain ⟨x₅, hc, hs, hp⟩ := seir4_to_seir5_on hTf hx₄.1 hx₄.2
    exact ⟨x₅, (isSEIRHorizonSolution_iff _ _ _).mpr ⟨hc, hs⟩, hp⟩
  · rintro ⟨x₅, hx₅, hproj⟩
    rw [isSEIRHorizonSolution_iff] at hx₅
    rw [isSEIR4HorizonSolution_iff]
    refine ⟨(seirProj4CLM.continuous.comp_continuousOn hx₅.1).congr fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hproj t ht]; rfl
    · have hint5 := to_intervalIntegrable ht.1
        ((integrableOn_seirHorizonRHS_on (ξ := ξ) (u := u) le_rfl hx₅.1).mono_set
          (Icc_subset_Icc_right ht.2))
      rw [hproj t ht, ← seirProj4CLM_apply, hx₅.2 t ht, map_add,
        ← seirProj4CLM.intervalIntegral_comp_comm hint5]
      have hinit : seirProj4CLM seirInitialState = seir4InitialState := by
        ext i; fin_cases i <;>
          simp [seirProj4CLM_apply, seirInitialState_def, seir4InitialState_def]
      rw [hinit]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hsIcc : s ∈ Icc (0 : ℝ) vaccinationTf := by
        rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
      rw [hproj s hsIcc]
      ext i; fin_cases i <;>
        simp [seirProj4CLM_apply, seirHorizonRHS_def, seir4HorizonRHS_def]

/-- Rescaled 5-state drift vector field `(S̃, Ẽ, Ĩ, M̃, z)` on `[0, 1]`. -/
noncomputable def vaccinationAugF0 (y : StateSpace 5) (ξ : VaccinationXi) : StateSpace 5 :=
  WithLp.toLp 2 ![
    vaccinationTf * (seirB ξ * y 3 - seirD ξ * y 0 - seirC ξ * y 0 * y 2),
    vaccinationTf * (seirC ξ * y 0 * y 2 - (seirE ξ + seirD ξ) * y 1),
    vaccinationTf * (seirE ξ * y 1 - (seirG ξ + seirA ξ + seirD ξ) * y 2),
    vaccinationTf * ((seirB ξ - seirD ξ) * y 3 - seirA ξ * y 2),
    2 * y 2
  ]

theorem vaccinationAugF0_def (y : StateSpace 5) (ξ : VaccinationXi) :
    vaccinationAugF0 y ξ = WithLp.toLp 2 ![
      vaccinationTf * (seirB ξ * y 3 - seirD ξ * y 0 - seirC ξ * y 0 * y 2),
      vaccinationTf * (seirC ξ * y 0 * y 2 - (seirE ξ + seirD ξ) * y 1),
      vaccinationTf * (seirE ξ * y 1 - (seirG ξ + seirA ξ + seirD ξ) * y 2),
      vaccinationTf * ((seirB ξ - seirD ξ) * y 3 - seirA ξ * y 2),
      2 * y 2
    ] := by rfl

/-- Rescaled 5-state control matrix `f₁(y, ξ) : ℝ¹ →L[ℝ] ℝ⁵`. -/
noncomputable def vaccinationAugF1 (y : StateSpace 5) (_ : VaccinationXi) : ControlMatrix 5 1 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v : EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 ![-vaccinationTf * y 0 * v 0, 0, 0, 0, 0]
      map_add' := fun v₁ v₂ ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp; ring }

theorem vaccinationAugF1_apply (y : StateSpace 5) (ξ : VaccinationXi)
    (v : EuclideanSpace ℝ (Fin 1)) :
    vaccinationAugF1 y ξ v = WithLp.toLp 2 ![-vaccinationTf * y 0 * v 0, 0, 0, 0, 0] := by rfl

/-- Rescaled 5-state initial condition `(S₀, E₀, I₀, M₀, 0)`. -/
noncomputable def vaccinationAugX0 : StateSpace 5 :=
  WithLp.toLp 2 ![1000, 100, 50, 1165, 0]

theorem vaccinationAugX0_def :
    vaccinationAugX0 = WithLp.toLp 2 ![1000, 100, 50, 1165, 0] := by rfl

/-- Unshifted Mayer terminal cost `F(y, ξ) = y_4 = (1 / 10) ∫₀^{20} I(t)\,dt`. -/
def vaccinationAugCost (y : StateSpace 5) (_ : VaccinationXi) : ℝ := y 4

@[simp, grind =]
theorem vaccinationAugCost_apply (y : StateSpace 5) (ξ : VaccinationXi) :
    vaccinationAugCost y ξ = y 4 := by rfl

private noncomputable def augProj4CLM : StateSpace 5 →L[ℝ] StateSpace 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 ![y 0, y 1, y 2, y 3]
      map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c y ↦ by ext i; fin_cases i <;> rfl }

private lemma augProj4CLM_apply (y : StateSpace 5) :
    augProj4CLM y = WithLp.toLp 2 ![y 0, y 1, y 2, y 3] := by rfl

private lemma integrableOn_rescaled_control (w : ControlSpace 1) :
    IntegrableOn (fun s ↦ w s 0) (Icc (0 : ℝ) 1) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).integrable_comp (integrableOn_Icc_of_control w).1

private lemma integrableOn_vaccinationAugRHS_on {ξ : VaccinationXi} {w : ControlSpace 1}
    {y : ℝ → StateSpace 5} {τ₁ : ℝ} (hτ₁ : τ₁ ≤ 1) (hy : ContinuousOn y (Icc 0 τ₁)) :
    IntegrableOn (fun s ↦ affineControlRHS vaccinationAugF0 vaccinationAugF1 (y s) (w s) ξ)
      (Icc 0 τ₁) := by
  have hw0 := (integrableOn_rescaled_control w).mono_set (Icc_subset_Icc_right hτ₁)
  have hc : ∀ i : Fin 5, ContinuousOn (fun s ↦ y s i) (Icc 0 τ₁) :=
    fun i ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) i).continuous.comp_continuousOn hy
  have hp : ∀ i j : Fin 5, IntegrableOn (fun s ↦ y s i * y s j) (Icc 0 τ₁) :=
    fun i j ↦ ((hc i).mul (hc j)).integrableOn_Icc
  have hw0y : IntegrableOn (fun s ↦ w s 0 * y s 0) (Icc 0 τ₁) := by
    simpa [mul_comm] using integrableOn_mul_continuousOn (hc 0) hw0
  have hf0 : IntegrableOn (fun s ↦ vaccinationAugF0 (y s) ξ) (Icc 0 τ₁) := by
    simp only [vaccinationAugF0_def]
    refine integrableOn_toState fun i ↦ ?_
    fin_cases i <;> dsimp only
    · exact ((((((hc 3).const_mul (seirB ξ)).sub ((hc 0).const_mul (seirD ξ))).sub
        (((hc 0).mul (hc 2)).const_mul (seirC ξ))).const_mul
        vaccinationTf).integrableOn_Icc).congr_fun
        (fun _ _ ↦ by dsimp; ring) measurableSet_Icc
    · exact (((((hc 0).mul (hc 2)).const_mul (seirC ξ)).sub
        ((hc 1).const_mul (seirE ξ + seirD ξ))).const_mul
        vaccinationTf).integrableOn_Icc.congr_fun (fun _ _ ↦ by dsimp; ring) measurableSet_Icc
    · exact (((((hc 1).const_mul (seirE ξ)).sub
        ((hc 2).const_mul (seirG ξ + seirA ξ + seirD ξ))).const_mul
        vaccinationTf).integrableOn_Icc).congr_fun (fun _ _ ↦ by dsimp) measurableSet_Icc
    · exact (((((hc 3).const_mul (seirB ξ - seirD ξ)).sub
        ((hc 2).const_mul (seirA ξ))).const_mul vaccinationTf).integrableOn_Icc).congr_fun
        (fun _ _ ↦ by dsimp) measurableSet_Icc
    · exact ((hc 2).const_mul 2).integrableOn_Icc.congr_fun
        (fun _ _ ↦ by dsimp) measurableSet_Icc
  have hf1 : IntegrableOn (fun s ↦ vaccinationAugF1 (y s) ξ (w s)) (Icc 0 τ₁) := by
    simp only [vaccinationAugF1_apply]
    refine integrableOn_toState fun i ↦ ?_
    fin_cases i <;> dsimp only
    · have h0 : IntegrableOn (fun s ↦ -vaccinationTf * (w s 0 * y s 0)) (Icc 0 τ₁) :=
        hw0y.const_mul (-vaccinationTf)
      exact h0.congr_fun (fun _ _ ↦ by dsimp; ring) measurableSet_Icc
    · exact integrableOn_zero
    · exact integrableOn_zero
    · exact integrableOn_zero
    · exact integrableOn_zero
  exact (hf0.add hf1).congr_fun (fun _ _ ↦ by simp [affineControlRHS_apply]) measurableSet_Icc

private lemma rescale_integral_eq (u : VaccinationHorizonControl)
    {g : ℝ → ℝ} {τ τ₁ : ℝ} (hτ₁ : τ₁ ≤ 1) (hτ : τ ∈ Icc (0 : ℝ) τ₁) :
    vaccinationTf * ∫ s in (0 : ℝ)..τ,
        (rescaleVaccinationControl u : ControlSpace 1) s 0 * g s =
      ∫ t in (0 : ℝ)..(vaccinationTf * τ), u t * g (vaccinationTf⁻¹ * t) := by
  have htf_pos : (0 : ℝ) < vaccinationTf := by rw [vaccinationTf_def]; norm_num
  have h1 : ∀ᵐ s ∂volume.restrict (Set.uIoc 0 τ),
      (rescaleVaccinationControl u : ControlSpace 1) s 0 * g s =
        u (vaccinationTf * s) * g s := by
    rw [uIoc_of_le hτ.1]
    have hae' : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
        (rescaleVaccinationControl u : ControlSpace 1) s 0 = u (vaccinationTf * s) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact rescaleVaccinationControl_ae u
    have hm := ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (hτ.2.trans hτ₁))) hae'
    filter_upwards [hm] with s hs; rw [hs]
  rw [intervalIntegral.integral_congr_ae_restrict h1]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun t ↦ u t * g (vaccinationTf⁻¹ * t)) (a := 0) (b := τ) htf_pos.ne'
  have heq : (fun s : ℝ ↦ u (vaccinationTf * s) * g s) =
      fun s ↦ u (vaccinationTf * s) * g (vaccinationTf⁻¹ * (vaccinationTf * s)) := by
    ext s; simp [htf_pos.ne']
  rw [heq, hcomp, mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ htf_pos.ne', one_mul]

private lemma aug_scale_integral {f : ℝ → ℝ} {τ : ℝ} :
    vaccinationTf * ∫ s in (0 : ℝ)..τ, f s =
      ∫ r in (0 : ℝ)..(vaccinationTf * τ), f (vaccinationTf⁻¹ * r) := by
  have htf_pos : (0 : ℝ) < vaccinationTf := by rw [vaccinationTf_def]; norm_num
  have hc := intervalIntegral.integral_comp_mul_left
    (f := fun r ↦ f (vaccinationTf⁻¹ * r)) (a := 0) (b := τ) htf_pos.ne'
  have heq : (fun s ↦ f (vaccinationTf⁻¹ * (vaccinationTf * s))) = f := by
    ext s; simp [htf_pos.ne']
  rw [heq] at hc
  rw [hc, mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ htf_pos.ne', one_mul]

private lemma aug_rhs_integral_eq_seir4 {ξ : VaccinationXi} {u : VaccinationHorizonControl}
    {y : ℝ → StateSpace 5} {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Icc (0 : ℝ) 1)
    (hy_cont : ContinuousOn y (Icc 0 τ₁)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) τ₁) (i : Fin 4) :
    ∫ s in (0 : ℝ)..τ,
        affineControlRHS vaccinationAugF0 vaccinationAugF1 (y s)
          (rescaleVaccinationControl u s) ξ i.castSucc =
      ∫ r in (0 : ℝ)..(vaccinationTf * τ),
        seir4HorizonRHS ξ (augProj4CLM (y (vaccinationTf⁻¹ * r))) (u r) i := by
  have htf_pos : (0 : ℝ) < vaccinationTf := by rw [vaccinationTf_def]; norm_num
  have hc : ∀ k : Fin 5, ContinuousOn (fun s ↦ y s k) (Icc 0 τ₁) :=
    fun k ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) k).continuous.comp_continuousOn hy_cont
  have hcomp : ∀ k : Fin 5, ContinuousOn (fun r ↦ y (vaccinationTf⁻¹ * r) k)
      (Icc 0 (vaccinationTf * τ)) := fun k ↦ (hc k).comp
    (continuous_const.mul continuous_id).continuousOn fun r hr ↦
      ⟨mul_nonneg (inv_nonneg.mpr htf_pos.le) hr.1, by
        rw [inv_mul_le_iff₀ htf_pos]
        exact hr.2.trans (mul_le_mul_of_nonneg_left hτ.2 htf_pos.le)⟩
  fin_cases i
  · have ha : IntervalIntegrable
        (fun s ↦ vaccinationTf * (seirB ξ * y s 3 - seirD ξ * y s 0 - seirC ξ * y s 0 * y s 2))
        volume 0 τ :=
      to_intervalIntegrable hτ.1
        (((((((hc 3).const_mul (seirB ξ)).sub ((hc 0).const_mul (seirD ξ))).sub
          (((hc 0).mul (hc 2)).const_mul (seirC ξ))).const_mul vaccinationTf).mono
          (Icc_subset_Icc_right hτ.2)).integrableOn_Icc.congr_fun
          (fun _ _ ↦ by dsimp; ring) measurableSet_Icc)
    have hb : IntervalIntegrable
        (fun s ↦ -(vaccinationTf * (rescaleVaccinationControl u s 0 * y s 0))) volume 0 τ := by
      have hw := (integrableOn_rescaled_control (rescaleVaccinationControl u)).mono_set
        (Icc_subset_Icc_right (hτ.2.trans hτ₁.2))
      have hbw := integrableOn_mul_continuousOn ((hc 0).mono (Icc_subset_Icc_right hτ.2)) hw
      have hbw' : IntegrableOn
          (fun s ↦ -vaccinationTf * (y s 0 * rescaleVaccinationControl u s 0)) (Icc 0 τ) :=
        hbw.const_mul (-vaccinationTf)
      exact to_intervalIntegrable hτ.1 (hbw'.congr_fun
        (fun _ _ ↦ by dsimp; ring) measurableSet_Icc)
    have hu0 := rescale_integral_eq u (g := fun s ↦ y s 0) hτ₁.2 hτ
    have hd1 : IntervalIntegrable (fun r ↦ seirB ξ * y (vaccinationTf⁻¹ * r) 3 -
        seirD ξ * y (vaccinationTf⁻¹ * r) 0 -
        seirC ξ * y (vaccinationTf⁻¹ * r) 0 * y (vaccinationTf⁻¹ * r) 2)
        volume 0 (vaccinationTf * τ) :=
      to_intervalIntegrable (mul_nonneg htf_pos.le hτ.1)
        ((((((hcomp 3).const_mul (seirB ξ)).sub ((hcomp 0).const_mul (seirD ξ))).sub
          (((hcomp 0).mul (hcomp 2)).const_mul (seirC ξ))).integrableOn_Icc).congr_fun
          (fun _ _ ↦ by dsimp; ring) measurableSet_Icc)
    have hd2 : IntervalIntegrable (fun r ↦ u r * y (vaccinationTf⁻¹ * r) 0)
        volume 0 (vaccinationTf * τ) := by
      have hle : vaccinationTf * τ ≤ vaccinationTf := by
        rw [vaccinationTf_def]; nlinarith [hτ.2, hτ₁.2]
      have huT : IntegrableOn u (Icc 0 (vaccinationTf * τ)) :=
        (integrableOn_horizon_control u).mono_set (Icc_subset_Icc_right hle)
      exact to_intervalIntegrable (mul_nonneg htf_pos.le hτ.1)
        ((integrableOn_mul_continuousOn (hcomp 0) huT).congr_fun
          (fun _ _ ↦ by dsimp; ring) measurableSet_Icc)
    have hlhs : (fun s ↦ affineControlRHS vaccinationAugF0 vaccinationAugF1 (y s)
        (rescaleVaccinationControl u s) ξ (0 : Fin 4).castSucc) = fun s ↦
        vaccinationTf * (seirB ξ * y s 3 - seirD ξ * y s 0 - seirC ξ * y s 0 * y s 2) +
          -(vaccinationTf * (rescaleVaccinationControl u s 0 * y s 0)) := by
      funext s
      simp only [Fin.castSucc_zero, affineControlRHS_apply, PiLp.add_apply,
        vaccinationAugF0_def, vaccinationAugF1_apply, Matrix.cons_val_zero]
      ring
    have hrhs : (fun r ↦ seir4HorizonRHS ξ (augProj4CLM (y (vaccinationTf⁻¹ * r))) (u r)
        (0 : Fin 4)) = fun r ↦
        (seirB ξ * y (vaccinationTf⁻¹ * r) 3 - seirD ξ * y (vaccinationTf⁻¹ * r) 0 -
          seirC ξ * y (vaccinationTf⁻¹ * r) 0 * y (vaccinationTf⁻¹ * r) 2) -
          u r * y (vaccinationTf⁻¹ * r) 0 := by
      funext r
      rw [seir4HorizonRHS_0]
      rfl
    change ∫ s in (0 : ℝ)..τ, affineControlRHS vaccinationAugF0 vaccinationAugF1 (y s)
        (rescaleVaccinationControl u s) ξ (0 : Fin 4).castSucc =
      ∫ r in (0 : ℝ)..(vaccinationTf * τ),
        seir4HorizonRHS ξ (augProj4CLM (y (vaccinationTf⁻¹ * r))) (u r) (0 : Fin 4)
    rw [hlhs, hrhs, intervalIntegral.integral_add ha hb, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      aug_scale_integral, hu0, ← sub_eq_add_neg, ← intervalIntegral.integral_sub hd1 hd2]
  · simp [affineControlRHS_apply, vaccinationAugF0_def, vaccinationAugF1_apply,
      seir4HorizonRHS_def, augProj4CLM_apply, intervalIntegral.integral_const_mul,
      aug_scale_integral]
  · simp [affineControlRHS_apply, vaccinationAugF0_def, vaccinationAugF1_apply,
      seir4HorizonRHS_def, augProj4CLM_apply, intervalIntegral.integral_const_mul,
      aug_scale_integral]
  · simp [affineControlRHS_apply, vaccinationAugF0_def, vaccinationAugF1_apply,
      seir4HorizonRHS_def, augProj4CLM_apply, intervalIntegral.integral_const_mul,
      aug_scale_integral]

private lemma aug_to_seir4_on {ξ : VaccinationXi} {u : VaccinationHorizonControl}
    {y : ℝ → StateSpace 5} {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Icc (0 : ℝ) 1)
    (hy_cont : ContinuousOn y (Icc 0 τ₁))
    (hy_sol : ∀ τ ∈ Icc (0 : ℝ) τ₁, y τ = vaccinationAugX0 + ∫ s in (0 : ℝ)..τ,
      affineControlRHS vaccinationAugF0 vaccinationAugF1 (y s)
        (rescaleVaccinationControl u s) ξ) :
    ContinuousOn (fun t ↦ augProj4CLM (y (vaccinationTf⁻¹ * t))) (Icc 0 (vaccinationTf * τ₁)) ∧
      (∀ t ∈ Icc (0 : ℝ) (vaccinationTf * τ₁),
        augProj4CLM (y (vaccinationTf⁻¹ * t)) = seir4InitialState + ∫ r in (0 : ℝ)..t,
          seir4HorizonRHS ξ (augProj4CLM (y (vaccinationTf⁻¹ * r))) (u r)) ∧
      (∀ τ ∈ Icc (0 : ℝ) τ₁, y τ 4 = 2 * ∫ s in (0 : ℝ)..τ, y s 2) := by
  have htf_pos : (0 : ℝ) < vaccinationTf := by rw [vaccinationTf_def]; norm_num
  have h4_cont : ContinuousOn (fun t ↦ augProj4CLM (y (vaccinationTf⁻¹ * t)))
      (Icc 0 (vaccinationTf * τ₁)) :=
    (augProj4CLM.continuous.comp_continuousOn hy_cont).comp
      (continuous_const.mul continuous_id).continuousOn fun t ht ↦
        ⟨mul_nonneg (inv_nonneg.mpr htf_pos.le) ht.1, by
          rw [inv_mul_le_iff₀ htf_pos]; exact ht.2⟩
  have hint_y := integrableOn_vaccinationAugRHS_on (ξ := ξ) (w := rescaleVaccinationControl u)
    hτ₁.2 hy_cont
  have hint_4 := integrableOn_seir4HorizonRHS_on (ξ := ξ) (u := u)
    (by rw [vaccinationTf_def]; nlinarith [hτ₁.2]) h4_cont
  refine ⟨h4_cont, fun t ht ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hτ : vaccinationTf⁻¹ * t ∈ Icc 0 τ₁ :=
      ⟨mul_nonneg (inv_nonneg.mpr htf_pos.le) ht.1, by rw [inv_mul_le_iff₀ htf_pos]; exact ht.2⟩
    have hint_yt := to_intervalIntegrable hτ.1 (hint_y.mono_set (Icc_subset_Icc_right hτ.2))
    have hint_4t := to_intervalIntegrable ht.1 (hint_4.mono_set (Icc_subset_Icc_right ht.2))
    ext i
    have hy_i := coord_integral_eq hint_yt (hy_sol (vaccinationTf⁻¹ * t) hτ) i.castSucc
    have h4_i := proj_add_integral_eq seir4InitialState
      (fun r ↦ seir4HorizonRHS ξ (augProj4CLM (y (vaccinationTf⁻¹ * r))) (u r)) hint_4t i
    have heq := aug_rhs_integral_eq_seir4 (ξ := ξ) (u := u) hτ₁ hy_cont hτ i
    rw [mul_inv_cancel_left₀ htf_pos.ne'] at heq
    rw [augProj4CLM_apply, h4_i]
    fin_cases i <;>
      simpa [augProj4CLM_apply, vaccinationAugX0_def, seir4InitialState_def] using hy_i.trans
        (by rw [heq]; rfl)
  · have hint_yτ := to_intervalIntegrable hτ.1 (hint_y.mono_set (Icc_subset_Icc_right hτ.2))
    simpa [vaccinationAugX0_def, affineControlRHS_apply, vaccinationAugF0_def,
      vaccinationAugF1_apply, intervalIntegral.integral_const_mul] using
      coord_integral_eq hint_yτ (hy_sol τ hτ) 4

/-- Exact equivalence between the `R`-decoupled 4-state SEIR ODE on `[0, 20]` and the
time-rescaled, Mayer-augmented 5-state affine-control ODE on `[0, 1]`. -/
theorem isSEIR4HorizonSolution_iff_isStateSolution_augmented (ξ : VaccinationXi)
    (u : VaccinationHorizonControl) (y : ℝ → StateSpace 5) :
    IsStateSolution vaccinationAugF0 vaccinationAugF1 (fun _ ↦ vaccinationAugX0)
        (rescaleVaccinationControl u) ξ y ↔
      IsSEIR4HorizonSolution ξ u
          (fun t ↦ WithLp.toLp 2 ![y (vaccinationTf⁻¹ * t) 0, y (vaccinationTf⁻¹ * t) 1,
            y (vaccinationTf⁻¹ * t) 2, y (vaccinationTf⁻¹ * t) 3]) ∧
        ∀ τ ∈ Set.Icc (0 : ℝ) 1, y τ 4 = 2 * ∫ s in (0 : ℝ)..τ, y s 2 := by
  have htf_pos : (0 : ℝ) < vaccinationTf := by rw [vaccinationTf_def]; norm_num
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hproj_fun : (fun t ↦ augProj4CLM (y (vaccinationTf⁻¹ * t))) =
      fun t ↦ WithLp.toLp 2 ![y (vaccinationTf⁻¹ * t) 0, y (vaccinationTf⁻¹ * t) 1,
        y (vaccinationTf⁻¹ * t) 2, y (vaccinationTf⁻¹ * t) 3] := rfl
  constructor
  · intro hy
    rw [isStateSolution_iff] at hy
    obtain ⟨hc4, hs4, hy4⟩ := aug_to_seir4_on h1 hy.1 hy.2
    rw [mul_one] at hc4 hs4
    exact ⟨(isSEIR4HorizonSolution_iff _ _ _).mpr ⟨hc4, hs4⟩, hy4⟩
  · rintro ⟨hx4, hy4⟩
    rw [isSEIR4HorizonSolution_iff] at hx4
    rw [← hproj_fun] at hx4
    have hy01 : ContinuousOn (fun τ ↦ augProj4CLM (y τ)) (Icc 0 1) := by
      have hcomp : ContinuousOn (fun τ ↦ augProj4CLM (y (vaccinationTf⁻¹ * (vaccinationTf * τ))))
          (Icc 0 1) :=
        hx4.1.comp ((continuous_const.mul continuous_id).continuousOn (s := Icc 0 1))
          fun τ hτ ↦ ⟨mul_nonneg htf_pos.le hτ.1, by rw [vaccinationTf_def]; linarith [hτ.2]⟩
      exact hcomp.congr fun τ _ ↦ by simp [htf_pos.ne']
    have hc4 : ∀ i : Fin 4, ContinuousOn (fun τ ↦ y τ i.castSucc) (Icc 0 1) := fun i ↦ by
      have hpi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) i).continuous.comp_continuousOn hy01
      exact hpi.congr fun τ _ ↦ by fin_cases i <;> rfl
    have hint_c2 : IntervalIntegrable (fun s ↦ y s 2) volume 0 1 :=
      to_intervalIntegrable zero_le_one (hc4 2).integrableOn_Icc
    have hy4_cont : ContinuousOn (fun τ ↦ y τ 4) (Icc 0 1) :=
      (continuousOn_const.mul ((intervalIntegral.continuousOn_primitive_interval' (a := 0)
        hint_c2 left_mem_uIcc).mono Icc_subset_uIcc)).congr fun τ hτ ↦ hy4 τ hτ
    have hy_cont : ContinuousOn y (Icc 0 1) := continuousOn_toState fun i ↦ by
      fin_cases i
      · exact hc4 0
      · exact hc4 1
      · exact hc4 2
      · exact hc4 3
      · exact hy4_cont
    have hint_y := integrableOn_vaccinationAugRHS_on (ξ := ξ) (w := rescaleVaccinationControl u)
      le_rfl hy_cont
    have hint_4 := integrableOn_seir4HorizonRHS_on (ξ := ξ) (u := u) le_rfl hx4.1
    refine (isStateSolution_iff _ _ _ _ _ _).mpr ⟨hy_cont, fun τ hτ ↦ ?_⟩
    have htf_τ : vaccinationTf * τ ∈ Icc (0 : ℝ) vaccinationTf :=
      ⟨mul_nonneg htf_pos.le hτ.1, by rw [vaccinationTf_def]; linarith [hτ.2]⟩
    have hint_yt := to_intervalIntegrable hτ.1 (hint_y.mono_set (Icc_subset_Icc_right hτ.2))
    have hint_4t := to_intervalIntegrable htf_τ.1
      (hint_4.mono_set (Icc_subset_Icc_right htf_τ.2))
    have hx4_t := hx4.2 (vaccinationTf * τ) htf_τ
    ext i
    rw [proj_add_integral_eq vaccinationAugX0
      (fun s ↦ affineControlRHS vaccinationAugF0 vaccinationAugF1 (y s)
        (rescaleVaccinationControl u s) ξ) hint_yt i]
    fin_cases i
    · have heq := aug_rhs_integral_eq_seir4 (ξ := ξ) (u := u) h1 hy_cont hτ 0
      change (y τ) (0 : Fin 4).castSucc = vaccinationAugX0 (0 : Fin 4).castSucc +
        ∫ s in (0 : ℝ)..τ, (affineControlRHS vaccinationAugF0 vaccinationAugF1 (y s)
          (rescaleVaccinationControl u s) ξ).ofLp (0 : Fin 4).castSucc
      rw [heq]
      simpa [augProj4CLM_apply, htf_pos.ne', vaccinationAugX0_def, seir4InitialState_def]
        using coord_integral_eq hint_4t hx4_t 0
    · have heq := aug_rhs_integral_eq_seir4 (ξ := ξ) (u := u) h1 hy_cont hτ 1
      change (y τ) (1 : Fin 4).castSucc = vaccinationAugX0 (1 : Fin 4).castSucc +
        ∫ s in (0 : ℝ)..τ, (affineControlRHS vaccinationAugF0 vaccinationAugF1 (y s)
          (rescaleVaccinationControl u s) ξ).ofLp (1 : Fin 4).castSucc
      rw [heq]
      simpa [augProj4CLM_apply, htf_pos.ne', vaccinationAugX0_def, seir4InitialState_def]
        using coord_integral_eq hint_4t hx4_t 1
    · have heq := aug_rhs_integral_eq_seir4 (ξ := ξ) (u := u) h1 hy_cont hτ 2
      change (y τ) (2 : Fin 4).castSucc = vaccinationAugX0 (2 : Fin 4).castSucc +
        ∫ s in (0 : ℝ)..τ, (affineControlRHS vaccinationAugF0 vaccinationAugF1 (y s)
          (rescaleVaccinationControl u s) ξ).ofLp (2 : Fin 4).castSucc
      rw [heq]
      simpa [augProj4CLM_apply, htf_pos.ne', vaccinationAugX0_def, seir4InitialState_def]
        using coord_integral_eq hint_4t hx4_t 2
    · have heq := aug_rhs_integral_eq_seir4 (ξ := ξ) (u := u) h1 hy_cont hτ 3
      change (y τ) (3 : Fin 4).castSucc = vaccinationAugX0 (3 : Fin 4).castSucc +
        ∫ s in (0 : ℝ)..τ, (affineControlRHS vaccinationAugF0 vaccinationAugF1 (y s)
          (rescaleVaccinationControl u s) ξ).ofLp (3 : Fin 4).castSucc
      rw [heq]
      simpa [augProj4CLM_apply, htf_pos.ne', vaccinationAugX0_def, seir4InitialState_def]
        using coord_integral_eq hint_4t hx4_t 3
    · simpa [vaccinationAugX0_def, affineControlRHS_apply, vaccinationAugF0_def,
        vaccinationAugF1_apply, intervalIntegral.integral_const_mul] using hy4 τ hτ

/-- Objective equivalence between the original `[0, 20]` SEIR objective and the time-rescaled,
Mayer-augmented `[0, 1]` composite objective. -/
theorem vaccinationHorizonObj_eq_augmentedCompositeObj (ξ : VaccinationXi)
    (u : VaccinationHorizonControl) (x₅ : ℝ → StateSpace 5) (y : ℝ → StateSpace 5)
    (hy : IsStateSolution vaccinationAugF0 vaccinationAugF1 (fun _ ↦ vaccinationAugX0)
      (rescaleVaccinationControl u) ξ y)
    (hmatch : ∀ t ∈ Set.Icc (0 : ℝ) vaccinationTf, x₅ t 2 = y (vaccinationTf⁻¹ * t) 2) :
    (((1 / 10 : ℝ) * ∫ t in (0 : ℝ)..vaccinationTf, x₅ t 2 : ℝ) : EReal) +
        vaccinationHorizonPsi u =
      ((vaccinationAugCost (y 1) ξ : ℝ) : EReal) +
        vaccinationPsi (rescaleVaccinationControl u) := by
  have htf_pos : (0 : ℝ) < vaccinationTf := by rw [vaccinationTf_def]; norm_num
  have hiff := (isSEIR4HorizonSolution_iff_isStateSolution_augmented ξ u y).mp hy
  have hy14 : y 1 4 = 2 * ∫ s in (0 : ℝ)..1, y s 2 := hiff.2 1 (right_mem_Icc.mpr zero_le_one)
  have hscale : vaccinationTf * ∫ s in (0 : ℝ)..1, y s 2 =
      ∫ t in (0 : ℝ)..vaccinationTf, y (vaccinationTf⁻¹ * t) 2 := by
    simpa using aug_scale_integral (f := fun s ↦ y s 2) (τ := 1)
  have hint_eq : ∫ t in (0 : ℝ)..vaccinationTf, x₅ t 2 =
      ∫ t in (0 : ℝ)..vaccinationTf, y (vaccinationTf⁻¹ * t) 2 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le htf_pos.le] at ht
    exact hmatch t ht
  rw [vaccinationHorizonPsi_eq_vaccinationPsi_rescale u, vaccinationAugCost_apply, hy14, hint_eq,
    ← hscale, vaccinationTf_def]
  congr 1; congr 1; ring

end SEIRDynamicsAndAugmentation

/-! ### 2. Walter Positivity and Compact Invariant Region for Feasible SEIR Controls -/

section WalterInvariance

/-- Uniform population upper bound $M_{\max} = M_0 \exp((1.15 \cdot 0.525 - 0.85 \cdot 0.5)
\cdot 20)$ across all $\xi \in \Xi$ and $t \in [0, 20]$. -/
noncomputable def seirMMax : ℝ :=
  seirM0 * Real.exp ((1.15 * 0.525 - 0.85 * 0.5) * vaccinationTf)

theorem seirMMax_def :
    seirMMax = seirM0 * Real.exp ((1.15 * 0.525 - 0.85 * 0.5) * vaccinationTf) := by rfl

theorem seirMMax_pos : 0 < seirMMax := by
  rw [seirMMax_def, seirM0_def]; positivity

private lemma seirM0_le_seirMMax : seirM0 ≤ seirMMax := by
  rw [seirMMax_def]
  refine le_mul_of_one_le_right (by rw [seirM0_def]; norm_num) (Real.one_le_exp ?_)
  rw [vaccinationTf_def]; norm_num

private lemma linear_ode_pos_of_nonneg_forcing {y rhs : ℝ → ℝ} {T : ℝ} (K : ℝ)
    (hT : 0 ≤ T) (hy_cont : ContinuousOn y (Icc 0 T)) (hy0 : 0 < y 0)
    (hrhs_int : IntegrableOn rhs (Icc 0 T))
    (hsol : ∀ t ∈ Icc (0 : ℝ) T, y t = y 0 + ∫ s in (0 : ℝ)..t, rhs s)
    (hineq : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), -K * y s ≤ rhs s) :
    0 < y T := by
  have hy_ac : AbsolutelyContinuousOnInterval y 0 T ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 T), HasDerivAt y (rhs s) s :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT hrhs_int).mpr fun t ht ↦ by rw [hsol t ht]
  let e : ℝ → ℝ := fun t ↦ Real.exp (K * t)
  have he_diff : ∀ t, HasDerivAt e (K * e t) t := fun t ↦ by
    simpa [e, mul_comm] using ((hasDerivAt_id t).const_mul K).exp
  have he_ac : AbsolutelyContinuousOnInterval e 0 T :=
    (ContDiff.contDiffOn (contDiff_const.mul contDiff_id).exp).absolutelyContinuousOnInterval
  have hz_ac : AbsolutelyContinuousOnInterval (fun t ↦ e t * y t) 0 T := he_ac.mul hy_ac.1
  have hz_int : IntegrableOn (fun s ↦ e s * (rhs s + K * y s)) (Icc 0 T) :=
    integrableOn_mul_continuousOn (Real.continuous_exp.comp (continuous_const.mul
      continuous_id)).continuousOn (hrhs_int.add (hy_cont.const_mul K).integrableOn_Icc)
  have hz_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun t ↦ e t * y t) (e s * (rhs s + K * y s)) s := by
    filter_upwards [hy_ac.2] with s hs
    convert (he_diff s).mul hs using 1; ring
  have hz_sol := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hz_int).mp ⟨hz_ac, hz_deriv⟩ T (right_mem_Icc.mpr hT)
  have hint_nonneg : 0 ≤ ∫ s in (0 : ℝ)..T, e s * (rhs s + K * y s) := by
    rw [intervalIntegral.integral_of_le hT]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hineq] with s hs
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hz0 : e 0 * y 0 = y 0 := by simp [e]
  have hzT : 0 < e T * y T := by linarith
  exact pos_of_mul_pos_right hzT (Real.exp_pos _).le

private lemma seirSum_eq_M_on {ξ : VaccinationXi} {u : VaccinationHorizonControl}
    {x : ℝ → StateSpace 5} {T : ℝ} (hT : T ∈ Icc (0 : ℝ) vaccinationTf)
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_sol : ∀ t ∈ Icc (0 : ℝ) T,
      x t = seirInitialState + ∫ s in (0 : ℝ)..t, seirHorizonRHS ξ (x s) (u s)) :
    ∀ t ∈ Icc (0 : ℝ) T, x t 0 + x t 1 + x t 2 + x t 3 = x t 4 := by
  let p : Fin 5 → StateSpace 5 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ)
  let sumL : StateSpace 5 →L[ℝ] ℝ := p 0 + p 1 + p 2 + p 3 - p 4
  let W : ℝ → ℝ := fun t ↦ sumL (x t)
  have hW_cont : ContinuousOn W (Icc 0 T) := sumL.continuous.comp_continuousOn hx_cont
  have hint_rhs := integrableOn_seirHorizonRHS_on (ξ := ξ) (u := u) hT.2 hx_cont
  have hW_bound : ∀ t ∈ Icc (0 : ℝ) T, ‖W t‖ ≤ 0 + ∫ s in (0 : ℝ)..t, seirD ξ * ‖W s‖ := by
    intro t ht
    have hint_t := to_intervalIntegrable ht.1 (hint_rhs.mono_set (Icc_subset_Icc_right ht.2))
    have hWt : W t = ∫ s in (0 : ℝ)..t, -(seirD ξ) * W s := by
      change sumL (x t) = _
      rw [hx_sol t ht, map_add, ← sumL.intervalIntegral_comp_comm hint_t]
      have h0 : sumL seirInitialState = 0 := by
        simp [sumL, p, seirInitialState_def]; norm_num
      rw [h0, zero_add]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp [sumL, p, seirHorizonRHS_def, W]; ring
    rw [hWt, zero_add]
    have hint_W : IntervalIntegrable (fun s ↦ seirD ξ * ‖W s‖) volume 0 t :=
      to_intervalIntegrable ht.1 ((hW_cont.norm.const_mul (seirD ξ)).mono
        (Icc_subset_Icc_right ht.2)).integrableOn_Icc
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hint_W
    filter_upwards with s _
    rw [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos (seirD_pos ξ)]
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hW_cont.norm
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ (seirD_pos ξ).le) hW_bound
  intro t ht
  have h0 : W t = 0 := norm_le_zero_iff.mp (by simpa using hgron t ht)
  simpa [W, sumL, p, sub_eq_zero] using h0

private lemma seir_positivity_and_upper_bound_on {ξ : VaccinationXi}
    {u : VaccinationHorizonControl} (hu : u ∈ vaccinationHorizonAdmissible)
    {x : ℝ → StateSpace 5} {T : ℝ} (hT : T ∈ Icc (0 : ℝ) vaccinationTf)
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_sol : ∀ t ∈ Icc (0 : ℝ) T,
      x t = seirInitialState + ∫ s in (0 : ℝ)..t, seirHorizonRHS ξ (x s) (u s)) :
    ∀ t ∈ Icc (0 : ℝ) T,
      0 < x t 0 ∧ 0 < x t 1 ∧ 0 < x t 2 ∧ 0 < x t 3 ∧ 0 < x t 4 ∧ x t 4 ≤ seirMMax := by
  have hu_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 ≤ u s ∧ u s ≤ 0.9 :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hT.2)
      (by rw [← restrict_Ioo_eq_restrict_Icc_tf]; exact mem_vaccinationHorizonAdmissible_iff.mp hu)
  have hc : ∀ i : Fin 5, ContinuousOn (fun s ↦ x s i) (Icc 0 T) :=
    fun i ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) i).continuous.comp_continuousOn hx_cont
  have hx0 : x 0 = seirInitialState := by
    rw [hx_sol 0 (left_mem_Icc.mpr hT.1), intervalIntegral.integral_same, add_zero]
  have hint_all := integrableOn_seirHorizonRHS_on (ξ := ξ) (u := u) hT.2 hx_cont
  have hpos : ∀ t ∈ Icc (0 : ℝ) T, 0 < x t 0 ∧ 0 < x t 1 ∧ 0 < x t 2 ∧ 0 < x t 3 ∧ 0 < x t 4 := by
    by_contra hnot; push Not at hnot
    let B : Set ℝ :=
      {t ∈ Icc (0 : ℝ) T | x t 0 ≤ 0} ∪ {t ∈ Icc (0 : ℝ) T | x t 1 ≤ 0} ∪
        {t ∈ Icc (0 : ℝ) T | x t 2 ≤ 0} ∪ {t ∈ Icc (0 : ℝ) T | x t 3 ≤ 0} ∪
        {t ∈ Icc (0 : ℝ) T | x t 4 ≤ 0}
    have hB_closed : IsClosed B := by
      have hc0 : ∀ i : Fin 5, IsClosed {t ∈ Icc (0 : ℝ) T | x t i ≤ 0} := fun i ↦
        (hc i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      exact ((((hc0 0).union (hc0 1)).union (hc0 2)).union (hc0 3)).union (hc0 4)
    have hB_ne : B.Nonempty := by
      obtain ⟨t, ht, htnot⟩ := hnot
      by_cases h0 : x t 0 ≤ 0; · exact ⟨t, Or.inl (Or.inl (Or.inl (Or.inl ⟨ht, h0⟩)))⟩
      by_cases h1 : x t 1 ≤ 0; · exact ⟨t, Or.inl (Or.inl (Or.inl (Or.inr ⟨ht, h1⟩)))⟩
      by_cases h2 : x t 2 ≤ 0; · exact ⟨t, Or.inl (Or.inl (Or.inr ⟨ht, h2⟩))⟩
      by_cases h3 : x t 3 ≤ 0; · exact ⟨t, Or.inl (Or.inr ⟨ht, h3⟩)⟩
      exact ⟨t, Or.inr ⟨ht, htnot (lt_of_not_ge h0) (lt_of_not_ge h1)
        (lt_of_not_ge h2) (lt_of_not_ge h3)⟩⟩
    have hB_bdd : BddBelow B := ⟨0, fun _ h ↦ by
      rcases h with (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h.1⟩
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ : ∃ t₀ ∈ B, ∀ t ∈ B, t₀ ≤ t :=
      ⟨sInf B, hB_closed.csInf_mem hB_ne hB_bdd, fun _ ht ↦ csInf_le hB_bdd ht⟩
    have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) T := by
      rcases ht₀_mem with (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
    have hnotB_lt : ∀ s ∈ Ico (0 : ℝ) t₀,
        0 < x s 0 ∧ 0 < x s 1 ∧ 0 < x s 2 ∧ 0 < x s 3 ∧ 0 < x s 4 := fun s hs ↦ by
      have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le.trans ht₀_Icc.2⟩
      have h0 : x s 0 ≤ 0 → False := fun h ↦
        (not_le_of_gt hs.2) (ht₀_min s (Or.inl (Or.inl (Or.inl (Or.inl ⟨hsI, h⟩)))))
      exact ⟨by_contra fun h ↦ h0 (not_lt.mp h),
        by_contra fun h ↦ absurd (ht₀_min s (Or.inl (Or.inl (Or.inl (Or.inr ⟨hsI, not_lt.mp h⟩)))))
          (not_le_of_gt hs.2),
        by_contra fun h ↦ absurd (ht₀_min s (Or.inl (Or.inl (Or.inr ⟨hsI, not_lt.mp h⟩))))
          (not_le_of_gt hs.2),
        by_contra fun h ↦ absurd (ht₀_min s (Or.inl (Or.inr ⟨hsI, not_lt.mp h⟩)))
          (not_le_of_gt hs.2),
        by_contra fun h ↦ absurd (ht₀_min s (Or.inr ⟨hsI, not_lt.mp h⟩)) (not_le_of_gt hs.2)⟩
    have ht₀_pos : 0 < t₀ := by
      refine lt_of_le_of_ne ht₀_Icc.1 fun h0 ↦ ?_
      have hxs : ∀ i : Fin 5, 0 < x 0 i := fun i ↦ by
        fin_cases i <;> simp [hx0, seirInitialState_def]
      rcases h0 ▸ ht₀_mem with (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩ <;>
        exact absurd (hxs _) (not_lt_of_ge h)
    have hnonneg_t₀ : ∀ s ∈ Icc (0 : ℝ) t₀,
        0 ≤ x s 0 ∧ 0 ≤ x s 1 ∧ 0 ≤ x s 2 ∧ 0 ≤ x s 3 ∧ 0 ≤ x s 4 := by
      intro s hs
      by_cases hst : s = t₀
      · have hseq : Filter.Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 1)⁻¹) * t₀) atTop (𝓝 t₀) := by
          have htinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub htinv).mul_const t₀
        have hlt_s : ∀ k : ℕ, (1 - ((k : ℝ) + 1)⁻¹) * t₀ ∈ Ico 0 t₀ := fun k ↦ by
          have hk1 : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
          have hk2 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          exact ⟨mul_nonneg (by linarith) ht₀_pos.le, by nlinarith⟩
        have hmem_Icc : ∀ k : ℕ, (1 - ((k : ℝ) + 1)⁻¹) * t₀ ∈ Icc 0 T :=
          fun k ↦ ⟨(hlt_s k).1, (hlt_s k).2.le.trans ht₀_Icc.2⟩
        have htend : Filter.Tendsto (fun k : ℕ ↦ x ((1 - ((k : ℝ) + 1)⁻¹) * t₀)) atTop
            (𝓝 (x t₀)) :=
          (hx_cont t₀ ht₀_Icc).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
              (Eventually.of_forall hmem_Icc))
        rw [hst]
        refine ⟨ge_of_tendsto
            (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 0).continuous.tendsto _).comp htend)
            (Eventually.of_forall fun k ↦ (hnotB_lt _ (hlt_s k)).1.le),
          ge_of_tendsto
            (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 1).continuous.tendsto _).comp htend)
            (Eventually.of_forall fun k ↦ (hnotB_lt _ (hlt_s k)).2.1.le),
          ge_of_tendsto
            (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 2).continuous.tendsto _).comp htend)
            (Eventually.of_forall fun k ↦ (hnotB_lt _ (hlt_s k)).2.2.1.le),
          ge_of_tendsto
            (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 3).continuous.tendsto _).comp htend)
            (Eventually.of_forall fun k ↦ (hnotB_lt _ (hlt_s k)).2.2.2.1.le),
          ge_of_tendsto
            (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 4).continuous.tendsto _).comp htend)
            (Eventually.of_forall fun k ↦ (hnotB_lt _ (hlt_s k)).2.2.2.2.le)⟩
      · have hp := hnotB_lt s ⟨hs.1, lt_of_le_of_ne hs.2 hst⟩
        exact ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.1.le, hp.2.2.2.2.le⟩
    have hsub_t₀ : Icc (0 : ℝ) t₀ ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht₀_Icc.2
    have hu_t₀ := ae_restrict_of_ae_restrict_of_subset hsub_t₀ hu_ae
    have hc_t₀ : ∀ i : Fin 5, ContinuousOn (fun s ↦ x s i) (Icc 0 t₀) :=
      fun i ↦ (hc i).mono hsub_t₀
    have hint_coord : ∀ i : Fin 5,
        IntegrableOn (fun s ↦ seirHorizonRHS ξ (x s) (u s) i) (Icc 0 t₀) := fun i ↦
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) i).integrable_comp (hint_all.mono_set hsub_t₀)
    have hsol_coord : ∀ (i : Fin 5), ∀ t ∈ Icc (0 : ℝ) t₀,
        x t i = x 0 i + ∫ s in (0 : ℝ)..t, seirHorizonRHS ξ (x s) (u s) i := fun i t ht ↦ by
      have hint_it := to_intervalIntegrable ht.1
        (hint_all.mono_set (Icc_subset_Icc_right (ht.2.trans ht₀_Icc.2)))
      simpa [hx0] using coord_integral_eq hint_it (hx_sol t (hsub_t₀ ht)) i
    obtain ⟨MI, hMI⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc_t₀ 2)
    let K0 : ℝ := seirD ξ + seirC ξ * MI + 0.9
    have hS_pos : 0 < x t₀ 0 := by
      refine linear_ode_pos_of_nonneg_forcing K0 ht₀_pos.le (hc_t₀ 0)
        (by simp [hx0, seirInitialState_def]) (hint_coord 0) (hsol_coord 0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hu_t₀] with s hs hus
      have hnn := hnonneg_t₀ s hs
      have hI_le : x s 2 ≤ MI := (le_abs_self _).trans (hMI s hs)
      rw [seirHorizonRHS_0]
      have hc0 : 0 ≤ seirB ξ * x s 4 := mul_nonneg (seirB_pos ξ).le hnn.2.2.2.2
      have hdiff : 0 ≤ (K0 - seirD ξ - seirC ξ * x s 2 - u s) * x s 0 :=
        mul_nonneg (by dsimp only [K0]; linarith [mul_le_mul_of_nonneg_left hI_le (seirC_pos ξ).le,
          hus.2]) hnn.1
      linarith
    have hE_pos : 0 < x t₀ 1 := by
      refine linear_ode_pos_of_nonneg_forcing (seirE ξ + seirD ξ) ht₀_pos.le (hc_t₀ 1)
        (by simp [hx0, seirInitialState_def]) (hint_coord 1) (hsol_coord 1) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hnn := hnonneg_t₀ s hs
      rw [seirHorizonRHS_1]
      linarith [mul_nonneg (mul_nonneg (seirC_pos ξ).le hnn.1) hnn.2.2.1]
    have hI_pos : 0 < x t₀ 2 := by
      refine linear_ode_pos_of_nonneg_forcing (seirG ξ + seirA ξ + seirD ξ) ht₀_pos.le (hc_t₀ 2)
        (by simp [hx0, seirInitialState_def]) (hint_coord 2) (hsol_coord 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hnn := hnonneg_t₀ s hs
      rw [seirHorizonRHS_2]
      linarith [mul_nonneg (seirE_pos ξ).le hnn.2.1]
    have hR_pos : 0 < x t₀ 3 := by
      refine linear_ode_pos_of_nonneg_forcing (seirD ξ) ht₀_pos.le (hc_t₀ 3)
        (by simp [hx0, seirInitialState_def]) (hint_coord 3) (hsol_coord 3) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hu_t₀] with s hs hus
      have hnn := hnonneg_t₀ s hs
      rw [seirHorizonRHS_3]
      linarith [mul_nonneg (seirG_pos ξ).le hnn.2.2.1, mul_nonneg hus.1 hnn.1]
    have hsum := seirSum_eq_M_on hT hx_cont hx_sol t₀ ht₀_Icc
    have hM_pos : 0 < x t₀ 4 := by linarith
    rcases ht₀_mem with (((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩ <;> linarith
  have hM_le : ∀ t ∈ Icc (0 : ℝ) T, x t 4 ≤ seirMMax := by
    let c₀ : ℝ := 1.15 * 0.525 - 0.85 * 0.5
    have hc₀_pos : 0 ≤ c₀ := by norm_num [c₀]
    have hbd_M : ∀ t ∈ Icc (0 : ℝ) T, x t 4 ≤ seirM0 + ∫ s in (0 : ℝ)..t, c₀ * x s 4 := by
      intro t ht
      have hint_it := to_intervalIntegrable ht.1 (hint_all.mono_set (Icc_subset_Icc_right ht.2))
      have hsol_t := coord_integral_eq hint_it (hx_sol t ht) 4
      have hsol_t' : x t 4 = 1165 + ∫ s in (0 : ℝ)..t,
          ((seirB ξ - seirD ξ) * x s 4 - seirA ξ * x s 2) := by
        rw [hsol_t, seirInitialState_4]
        congr 1
      rw [hsol_t', seirM0_def]
      refine add_le_add le_rfl (intervalIntegral.integral_mono_on ht.1 ?_ ?_ fun s hs ↦ ?_)
      · exact to_intervalIntegrable ht.1 (((((hc 4).const_mul (seirB ξ - seirD ξ)).sub
          ((hc 2).const_mul (seirA ξ))).mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc.congr_fun
          (fun _ _ ↦ by dsimp) measurableSet_Icc)
      · exact to_intervalIntegrable ht.1
          (((hc 4).const_mul c₀).mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc
      · have hps := hpos s ⟨hs.1, hs.2.trans ht.2⟩
        dsimp only [c₀]
        nlinarith [mul_nonneg (seirA_pos ξ).le hps.2.2.1.le,
          mul_le_mul_of_nonneg_right (seirB_sub_seirD_le ξ) hps.2.2.2.2.le]
    have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (hc 4)
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hc₀_pos) hbd_M
    intro t ht
    have hgt := hgron t ht
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t c₀] at hgt
    exact hgt.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (ht.2.trans hT.2) hc₀_pos)) (by rw [seirM0_def]; norm_num))
  intro t ht; have hp := hpos t ht
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, hM_le t ht⟩

/-- **Walter conservation**: $S + E + I + R = M$ identically on `[0, 20]` for any solution of the
5-state SEIR ODE. -/
theorem seirSum_eq_M (ξ : VaccinationXi) (u : VaccinationHorizonControl) (x : ℝ → StateSpace 5)
    (hx : IsSEIRHorizonSolution ξ u x) :
    ∀ t ∈ Set.Icc (0 : ℝ) vaccinationTf, x t 0 + x t 1 + x t 2 + x t 3 = x t 4 :=
  seirSum_eq_M_on (right_mem_Icc.mpr (by rw [vaccinationTf_def]; norm_num)) hx.1 hx.2

/-- **Walter positivity & invariant upper bound**: for any parameter $\xi \in \Xi$ and any
admissible vaccination schedule $0 \le u(t) \le 0.9$, every state component of a 5-state SEIR
solution remains strictly positive and bounded above by `seirMMax`. -/
theorem seir_positivity_and_upper_bound (ξ : VaccinationXi) {u : VaccinationHorizonControl}
    (hu : u ∈ vaccinationHorizonAdmissible) {x : ℝ → StateSpace 5}
    (hx : IsSEIRHorizonSolution ξ u x) :
    ∀ t ∈ Set.Icc (0 : ℝ) vaccinationTf,
      0 < x t 0 ∧ 0 < x t 1 ∧ 0 < x t 2 ∧ 0 < x t 3 ∧ 0 < x t 4 ∧ x t 4 ≤ seirMMax :=
  seir_positivity_and_upper_bound_on hu
    (right_mem_Icc.mpr (by rw [vaccinationTf_def]; norm_num)) hx.1 hx.2

/-- Strict Euclidean invariant radius $R_{\mathrm{inv}} := \sqrt{8}\,M_{\max} + 1$ containing all
feasible rescaled augmented SEIR trajectories. -/
noncomputable def seirInvRadius : ℝ := Real.sqrt 8 * seirMMax + 1

theorem seirInvRadius_def : seirInvRadius = Real.sqrt 8 * seirMMax + 1 := by rfl

theorem seirInvRadius_pos : 0 < seirInvRadius := by
  rw [seirInvRadius_def]; have := seirMMax_pos; positivity

/-- Initial augmented state `vaccinationAugX0` lies strictly inside `seirInvRadius`. -/
theorem norm_augX0_lt_seirInvRadius : ‖vaccinationAugX0‖ < seirInvRadius := by
  have hsq : ‖vaccinationAugX0‖ ^ 2 ≤ (Real.sqrt 8 * seirMMax) ^ 2 := by
    have hnorm : ‖vaccinationAugX0‖ ^ 2 = (2369725 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [vaccinationAugX0_def, Fin.sum_univ_five]
      norm_num
    have h8 : (Real.sqrt 8 * seirMMax) ^ 2 = 8 * seirMMax ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hm : (1165 : ℝ) ≤ seirMMax := by simpa [seirM0_def] using seirM0_le_seirMMax
    rw [hnorm, h8]; nlinarith
  have hle : ‖vaccinationAugX0‖ ≤ Real.sqrt 8 * seirMMax :=
    le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) seirMMax_pos.le)
  rw [seirInvRadius_def]; linarith

/-- Sub-horizon Walter norm bound `‖y τ‖ ≤ √8 * seirMMax` on `[0, τ₁]` for any feasible
unmodified augmented SEIR trajectory. -/
theorem norm_augmented_le_of_sub_horizon {ξ : VaccinationXi}
    {u : VaccinationHorizonControl} (hu : u ∈ vaccinationHorizonAdmissible)
    {y : ℝ → StateSpace 5} {τ₁ : ℝ} (hτ₁ : τ₁ ∈ Icc (0 : ℝ) 1)
    (hy_cont : ContinuousOn y (Icc 0 τ₁))
    (hy_sol : ∀ τ ∈ Icc (0 : ℝ) τ₁, y τ = vaccinationAugX0 + ∫ s in (0 : ℝ)..τ,
      affineControlRHS vaccinationAugF0 vaccinationAugF1 (y s)
        (rescaleVaccinationControl u s) ξ) :
    ∀ τ ∈ Icc (0 : ℝ) τ₁, ‖y τ‖ ≤ Real.sqrt 8 * seirMMax := by
  have htf_pos : (0 : ℝ) < vaccinationTf := by rw [vaccinationTf_def]; norm_num
  have hT : vaccinationTf * τ₁ ∈ Icc (0 : ℝ) vaccinationTf :=
    ⟨mul_nonneg htf_pos.le hτ₁.1, by rw [vaccinationTf_def]; nlinarith [hτ₁.2]⟩
  obtain ⟨h4_cont, h4_sol, hy4⟩ := aug_to_seir4_on hτ₁ hy_cont hy_sol
  obtain ⟨x₅, hx₅_cont, hx₅_sol, hproj⟩ := seir4_to_seir5_on hT h4_cont h4_sol
  have hbd := seir_positivity_and_upper_bound_on hu hT hx₅_cont hx₅_sol
  have hsum := seirSum_eq_M_on hT hx₅_cont hx₅_sol
  intro τ hτ
  have ht : vaccinationTf * τ ∈ Icc (0 : ℝ) (vaccinationTf * τ₁) :=
    ⟨mul_nonneg htf_pos.le hτ.1, mul_le_mul_of_nonneg_left hτ.2 htf_pos.le⟩
  have hbt := hbd (vaccinationTf * τ) ht
  have hst := hsum (vaccinationTf * τ) ht
  have hpt := hproj (vaccinationTf * τ) ht
  have hc0 : y τ 0 = x₅ (vaccinationTf * τ) 0 := by
    have hi := congrArg (fun z : StateSpace 4 ↦ z 0) hpt
    simpa [augProj4CLM_apply, htf_pos.ne'] using hi
  have hc1 : y τ 1 = x₅ (vaccinationTf * τ) 1 := by
    have hi := congrArg (fun z : StateSpace 4 ↦ z 1) hpt
    simpa [augProj4CLM_apply, htf_pos.ne'] using hi
  have hc2 : y τ 2 = x₅ (vaccinationTf * τ) 2 := by
    have hi := congrArg (fun z : StateSpace 4 ↦ z 2) hpt
    simpa [augProj4CLM_apply, htf_pos.ne'] using hi
  have hc3 : y τ 3 = x₅ (vaccinationTf * τ) 4 := by
    have hi := congrArg (fun z : StateSpace 4 ↦ z 3) hpt
    simpa [augProj4CLM_apply, htf_pos.ne'] using hi
  have h0_le : 0 ≤ y τ 0 ∧ y τ 0 ≤ seirMMax := by rw [hc0]; exact ⟨hbt.1.le, by linarith⟩
  have h1_le : 0 ≤ y τ 1 ∧ y τ 1 ≤ seirMMax := by rw [hc1]; exact ⟨hbt.2.1.le, by linarith⟩
  have h2_le : 0 ≤ y τ 2 ∧ y τ 2 ≤ seirMMax := by rw [hc2]; exact ⟨hbt.2.2.1.le, by linarith⟩
  have h3_le : 0 ≤ y τ 3 ∧ y τ 3 ≤ seirMMax := by rw [hc3]; exact ⟨hbt.2.2.2.2.1.le, hbt.2.2.2.2.2⟩
  have h4_le : 0 ≤ y τ 4 ∧ y τ 4 ≤ 2 * seirMMax := by
    rw [hy4 τ hτ]
    have hc2_on : ContinuousOn (fun s ↦ y s 2) (Icc 0 τ₁) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) 2).continuous.comp_continuousOn hy_cont
    have hint_y2 : IntervalIntegrable (fun s ↦ y s 2) volume 0 τ :=
      to_intervalIntegrable hτ.1 ((hc2_on.mono (Icc_subset_Icc_right hτ.2)).integrableOn_Icc)
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..τ, y s 2 := by
      rw [intervalIntegral.integral_of_le hτ.1]
      refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
      have hss : s ∈ Icc 0 τ₁ := ⟨hs.1.le, hs.2.trans hτ.2⟩
      have hts := hbd (vaccinationTf * s)
        ⟨mul_nonneg htf_pos.le hss.1, mul_le_mul_of_nonneg_left hss.2 htf_pos.le⟩
      have hcs := congrArg (fun z : StateSpace 4 ↦ z 2) (hproj (vaccinationTf * s)
        ⟨mul_nonneg htf_pos.le hss.1, mul_le_mul_of_nonneg_left hss.2 htf_pos.le⟩)
      rw [inv_mul_cancel_left₀ htf_pos.ne'] at hcs
      simp [augProj4CLM_apply] at hcs
      linarith [hts.2.2.1]
    have hup : ∫ s in (0 : ℝ)..τ, y s 2 ≤ ∫ _ in (0 : ℝ)..τ, seirMMax := by
      refine intervalIntegral.integral_mono_on hτ.1 hint_y2 intervalIntegrable_const fun s hs ↦ ?_
      have hss : s ∈ Icc 0 τ₁ := ⟨hs.1, hs.2.trans hτ.2⟩
      have hst_s := hsum (vaccinationTf * s)
        ⟨mul_nonneg htf_pos.le hss.1, mul_le_mul_of_nonneg_left hss.2 htf_pos.le⟩
      have hbd_s := hbd (vaccinationTf * s)
        ⟨mul_nonneg htf_pos.le hss.1, mul_le_mul_of_nonneg_left hss.2 htf_pos.le⟩
      have hcs := congrArg (fun z : StateSpace 4 ↦ z 2) (hproj (vaccinationTf * s)
        ⟨mul_nonneg htf_pos.le hss.1, mul_le_mul_of_nonneg_left hss.2 htf_pos.le⟩)
      rw [inv_mul_cancel_left₀ htf_pos.ne'] at hcs
      simp [augProj4CLM_apply] at hcs
      linarith [hbd_s.1, hbd_s.2.1, hbd_s.2.2.2.1, hbd_s.2.2.2.2.2]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hup
    exact ⟨by linarith, by nlinarith [hτ.2, hτ₁.2, seirMMax_pos]⟩
  have hsq : ‖y τ‖ ^ 2 ≤ (Real.sqrt 8 * seirMMax) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five, mul_pow, Real.sq_sqrt (by norm_num)]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_le_sq' (by linarith [seirMMax_pos]) h0_le.2,
      sq_le_sq' (by linarith [seirMMax_pos]) h1_le.2,
      sq_le_sq' (by linarith [seirMMax_pos]) h2_le.2,
      sq_le_sq' (by linarith [seirMMax_pos]) h3_le.2,
      sq_le_sq' (by linarith [seirMMax_pos]) h4_le.2]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) seirMMax_pos.le)

/-- Every feasible trajectory of the unmodified augmented SEIR ODE on `[0, 1]` remains strictly
within the invariant ball of radius `seirInvRadius`. -/
theorem norm_augmented_le_seirInvRadius (ξ : VaccinationXi) {u : VaccinationHorizonControl}
    (hu : u ∈ vaccinationHorizonAdmissible) {y : ℝ → StateSpace 5}
    (hy : IsStateSolution vaccinationAugF0 vaccinationAugF1 (fun _ ↦ vaccinationAugX0)
      (rescaleVaccinationControl u) ξ y) :
    ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖y τ‖ ≤ seirInvRadius := by
  rw [isStateSolution_iff] at hy
  have hle := norm_augmented_le_of_sub_horizon hu (right_mem_Icc.mpr zero_le_one) hy.1 hy.2
  intro τ hτ; exact (hle τ hτ).trans (by rw [seirInvRadius_def]; linarith)

end WalterInvariance

end Papers.arxiv_2407_18182
