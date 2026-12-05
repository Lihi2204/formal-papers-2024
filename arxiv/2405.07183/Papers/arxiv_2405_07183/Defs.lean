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

public import PaperLib.Optimization.Control.FilippovCesari
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Topology.Compactness.Compact

/-!
# Compartmental Dynamics, Control Sets, and Cost Functionals (`arXiv:2405.07183v1`)

This module defines the 11-compartment Type-I Lepra reaction pharmacokinetic-immunological
differential system, admissible multidrug therapy (MDT) control sets, and quadratic-linear cost
functionals for both the single-dosage formulation and the two-dosage delayed-administration
formulation.

## Main declarations

* `Papers.arxiv_2405_07183.LepraReactionKinetics`,
  `Papers.arxiv_2405_07183.NonnegKinetics`,
  `Papers.arxiv_2405_07183.clinicalLepraKinetics`:
  pharmacokinetic, cellular, bacterial, and cytokine rate constants and their clinical benchmark
  instantiation.
* `Papers.arxiv_2405_07183.heavisideStep`,
  `Papers.arxiv_2405_07183.thresholdExcess`:
  Heaviside step function and above-threshold drug action $(c_2 - C_{\min}) H(c_2 - C_{\min})$.
* `Papers.arxiv_2405_07183.CompartmentVec`,
  `Papers.arxiv_2405_07183.SingleControlVec`,
  `Papers.arxiv_2405_07183.DelayControlVec`,
  `Papers.arxiv_2405_07183.clinicalInitialVec`:
  Euclidean state and control spaces (`EuclideanSpace ℝ (Fin 11)`, `Fin 3`, `Fin 6`), compartment
  projections, and initial conditions.
* `Papers.arxiv_2405_07183.singleControlBox`,
  `Papers.arxiv_2405_07183.delayControlBox`,
  `Papers.arxiv_2405_07183.singleDosageRHS`,
  `Papers.arxiv_2405_07183.delayDosageRHS`,
  `Papers.arxiv_2405_07183.IsSingleDosageTrajectory`,
  `Papers.arxiv_2405_07183.IsDelayDosageTrajectory`:
  admissible control boxes, 11-compartment vector fields, and Carathéodory trajectory predicates.
* `Papers.arxiv_2405_07183.singleDosageLagrangian`,
  `Papers.arxiv_2405_07183.singleDosageCost`,
  `Papers.arxiv_2405_07183.delayDosageLagrangian`,
  `Papers.arxiv_2405_07183.delayDosageCost`:
  running Lagrangians and Bolza/Lagrange cost functionals.

## Source correspondence

Read against `main.tex` (`arXiv:2405.07183v1`):

* Section 2.1 (`\label{sec2a}`, `\label{sec2equ1}`–`\label{sec2equ11}`):
  `LepraReactionKinetics`, `singleControlBox`, `singleDosageRHS`,
  `IsSingleDosageTrajectory`.
* Section 3: `singleDosageLagrangian`,
  `singleDosageCost`, `singleAdmissibleSolutions`.
* Section 4.2:
  `clinicalLepraKinetics`, `clinicalInitialVec`.
* Section 5.1 (`\label{sec5a}`, `\label{sec5equ1}`–`\label{sec5equ11}`): `delayControlBox`,
  `delayDosageRHS`, `IsDelayDosageTrajectory`,
  `delayDosageLagrangian`, `delayDosageCost`, `delayAdmissibleSolutions` (with the typographical
  slip $D_2(t) + D_3(t)$ at `main.tex:1330` repaired to $D_{22}(t) + D_{32}(t)$).

## Formalization Notes

At `main.tex:1330`, the second-dosage plasma input is printed as
$(D_{12}(t) + D_2(t) + D_3(t)) / V_1$; consistent with `main.tex:1319, 1324-1325, 1400-1403`,
`delayDosageRHS` uses $(D_{12}(t) + D_{22}(t) + D_{32}(t)) / V_1$. See
`README.md#formalization-notes`.
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2405_07183

/-! ### 1. Kinetic Constants and Clinical Benchmark Instantiation -/

/-- Pharmacokinetic, cellular, bacterial, and cytokine rate constants for the 11-compartment
Type-I Lepra reaction model. -/
@[ext]
structure LepraReactionKinetics where
  /-- Volume $V_1$ of the plasma compartment. -/
  vPlasma : ℝ
  /-- Exchange rate $k_{12}$ of drugs from plasma to the site of action. -/
  k12 : ℝ
  /-- Elimination rate $k_1$ of drugs from the plasma compartment. -/
  k1 : ℝ
  /-- Volume $V_2$ of the site-of-action compartment. -/
  vAction : ℝ
  /-- Elimination rate $k_2$ of drugs from the site-of-action compartment. -/
  k2 : ℝ
  /-- Natural birth rate $\omega$ of susceptible Schwann cells. -/
  omega : ℝ
  /-- Infection rate $\beta$ of susceptible Schwann cells by bacteria. -/
  beta : ℝ
  /-- Cytokine-induced death rate $\gamma$ of susceptible Schwann cells. -/
  gamma : ℝ
  /-- Natural death rate $\mu_1$ of susceptible and infected Schwann cells. -/
  mu1 : ℝ
  /-- Cytokine-induced death rate $\delta$ of infected Schwann cells. -/
  delta : ℝ
  /-- Delayed plasma toxicity coefficient $\mu_{d_1}$ of rifampin. -/
  muD1 : ℝ
  /-- Delayed plasma toxicity coefficient $\mu_{d_2}$ of dapsone. -/
  muD2 : ℝ
  /-- Delayed plasma toxicity coefficient $\mu_{d_3}$ of clofazimine. -/
  muD3 : ℝ
  /-- Dimensionless bacteria-to-infected-cell ratio $\eta$. -/
  eta : ℝ
  /-- Bactericidal/clearance hazard coefficient $k_{d_1}$ of rifampin. -/
  kD1 : ℝ
  /-- Bactericidal/clearance hazard coefficient $k_{d_2}$ of dapsone. -/
  kD2 : ℝ
  /-- Bactericidal/clearance hazard coefficient $k_{d_3}$ of clofazimine. -/
  kD3 : ℝ
  /-- Minimum effective action-site drug concentration threshold $C_{\min}$. -/
  cMin : ℝ
  /-- Bacterial burst release rate $\alpha$ from infected Schwann cells. -/
  alpha : ℝ
  /-- Cytokine-mediated bacterial clearance rate $y$. -/
  yClear : ℝ
  /-- Natural bacterial death rate $\mu_2$. -/
  mu2 : ℝ
  /-- Production rate $\alpha_{I_\gamma}$ of $\mathrm{IFN}\text{-}\gamma$. -/
  alphaIfn : ℝ
  /-- Inhibition rate $\delta_{T_\alpha}^{I_\gamma}$ of $\mathrm{IFN}\text{-}\gamma$ by
  $\mathrm{TNF}\text{-}\alpha$. -/
  deltaTnfIfn : ℝ
  /-- Inhibition rate $\delta_{I_{12}}^{I_\gamma}$ of $\mathrm{IFN}\text{-}\gamma$ by
  $\mathrm{IL}\text{-}12$. -/
  deltaIl12Ifn : ℝ
  /-- Inhibition rate $\delta_{I_{15}}^{I_\gamma}$ of $\mathrm{IFN}\text{-}\gamma$ by
  $\mathrm{IL}\text{-}15$. -/
  deltaIl15Ifn : ℝ
  /-- Inhibition rate $\delta_{I_{17}}^{I_\gamma}$ of $\mathrm{IFN}\text{-}\gamma$ by
  $\mathrm{IL}\text{-}17$. -/
  deltaIl17Ifn : ℝ
  /-- Decay rate $\mu_{I_\gamma}$ of $\mathrm{IFN}\text{-}\gamma$. -/
  muIfn : ℝ
  /-- Production rate $\beta_{T_\alpha}$ of $\mathrm{TNF}\text{-}\alpha$. -/
  betaTnf : ℝ
  /-- Decay rate $\mu_{T_\alpha}$ of $\mathrm{TNF}\text{-}\alpha$. -/
  muTnf : ℝ
  /-- Production rate $\alpha_{I_{10}}$ of $\mathrm{IL}\text{-}10$. -/
  alphaIl10 : ℝ
  /-- Inhibition rate $\delta_{I_\gamma}^{I_{10}}$ of $\mathrm{IL}\text{-}10$ by
  $\mathrm{IFN}\text{-}\gamma$. -/
  deltaIfnIl10 : ℝ
  /-- Decay rate $\mu_{I_{10}}$ of $\mathrm{IL}\text{-}10$. -/
  muIl10 : ℝ
  /-- Production rate $\beta_{I_{12}}$ of $\mathrm{IL}\text{-}12$. -/
  betaIl12 : ℝ
  /-- Decay rate $\mu_{I_{12}}$ of $\mathrm{IL}\text{-}12$. -/
  muIl12 : ℝ
  /-- Production rate $\beta_{I_{15}}$ of $\mathrm{IL}\text{-}15$. -/
  betaIl15 : ℝ
  /-- Decay rate $\mu_{I_{15}}$ of $\mathrm{IL}\text{-}15$. -/
  muIl15 : ℝ
  /-- Production rate $\beta_{I_{17}}$ of $\mathrm{IL}\text{-}17$. -/
  betaIl17 : ℝ
  /-- Decay rate $\mu_{I_{17}}$ of $\mathrm{IL}\text{-}17$. -/
  muIl17 : ℝ
  /-- Pre-infection baseline concentration $Q_{I_\gamma}$ of $\mathrm{IFN}\text{-}\gamma$. -/
  qIfn : ℝ
  /-- Pre-infection baseline concentration $Q_{T_\alpha}$ of $\mathrm{TNF}\text{-}\alpha$. -/
  qTnf : ℝ
  /-- Pre-infection baseline concentration $Q_{I_{10}}$ of $\mathrm{IL}\text{-}10$. -/
  qIl10 : ℝ
  /-- Pre-infection baseline concentration $Q_{I_{12}}$ of $\mathrm{IL}\text{-}12$. -/
  qIl12 : ℝ
  /-- Pre-infection baseline concentration $Q_{I_{15}}$ of $\mathrm{IL}\text{-}15$. -/
  qIl15 : ℝ
  /-- Pre-infection baseline concentration $Q_{I_{17}}$ of $\mathrm{IL}\text{-}17$. -/
  qIl17 : ℝ

/-- Total delayed plasma drug toxicity coefficient $\mu_{d_1} + \mu_{d_2} + \mu_{d_3}$. -/
def LepraReactionKinetics.totalToxicity (K : LepraReactionKinetics) : ℝ :=
  K.muD1 + K.muD2 + K.muD3

theorem LepraReactionKinetics.totalToxicity_def (K : LepraReactionKinetics) :
    K.totalToxicity = K.muD1 + K.muD2 + K.muD3 := by rfl

/-- Total bactericidal drug clearance coefficient $k_{d_1} + k_{d_2} + k_{d_3}$. -/
def LepraReactionKinetics.totalClearance (K : LepraReactionKinetics) : ℝ :=
  K.kD1 + K.kD2 + K.kD3

theorem LepraReactionKinetics.totalClearance_def (K : LepraReactionKinetics) :
    K.totalClearance = K.kD1 + K.kD2 + K.kD3 := by rfl

/-- Biological sign conditions on pharmacokinetic volumes and core cellular/bacterial rates:
strictly positive compartment volumes $V_1, V_2 > 0$ and nonnegative pharmacokinetic, Schwann-cell,
and bacterial rate constants. (No sign restrictions are needed on `cMin` or the six linear-affine
cytokine subsystem parameters.) -/
def NonnegKinetics (K : LepraReactionKinetics) : Prop :=
  0 < K.vPlasma ∧ 0 < K.vAction ∧
  0 ≤ K.k12 ∧ 0 ≤ K.k1 ∧ 0 ≤ K.k2 ∧
  0 ≤ K.omega ∧ 0 ≤ K.beta ∧ 0 ≤ K.gamma ∧ 0 ≤ K.mu1 ∧ 0 ≤ K.delta ∧
  0 ≤ K.muD1 ∧ 0 ≤ K.muD2 ∧ 0 ≤ K.muD3 ∧
  0 ≤ K.eta ∧ 0 ≤ K.kD1 ∧ 0 ≤ K.kD2 ∧ 0 ≤ K.kD3 ∧
  0 ≤ K.alpha ∧ 0 ≤ K.yClear ∧ 0 ≤ K.mu2

theorem nonnegKinetics_def (K : LepraReactionKinetics) :
    NonnegKinetics K =
      (0 < K.vPlasma ∧ 0 < K.vAction ∧
        0 ≤ K.k12 ∧ 0 ≤ K.k1 ∧ 0 ≤ K.k2 ∧
        0 ≤ K.omega ∧ 0 ≤ K.beta ∧ 0 ≤ K.gamma ∧ 0 ≤ K.mu1 ∧ 0 ≤ K.delta ∧
        0 ≤ K.muD1 ∧ 0 ≤ K.muD2 ∧ 0 ≤ K.muD3 ∧
        0 ≤ K.eta ∧ 0 ≤ K.kD1 ∧ 0 ≤ K.kD2 ∧ 0 ≤ K.kD3 ∧
        0 ≤ K.alpha ∧ 0 ≤ K.yClear ∧ 0 ≤ K.mu2) := by rfl

@[simp]
theorem nonnegKinetics_iff (K : LepraReactionKinetics) :
    NonnegKinetics K ↔
      0 < K.vPlasma ∧ 0 < K.vAction ∧
        0 ≤ K.k12 ∧ 0 ≤ K.k1 ∧ 0 ≤ K.k2 ∧
        0 ≤ K.omega ∧ 0 ≤ K.beta ∧ 0 ≤ K.gamma ∧ 0 ≤ K.mu1 ∧ 0 ≤ K.delta ∧
        0 ≤ K.muD1 ∧ 0 ≤ K.muD2 ∧ 0 ≤ K.muD3 ∧
        0 ≤ K.eta ∧ 0 ≤ K.kD1 ∧ 0 ≤ K.kD2 ∧ 0 ≤ K.kD3 ∧
        0 ≤ K.alpha ∧ 0 ≤ K.yClear ∧ 0 ≤ K.mu2 := by rfl

theorem NonnegKinetics.totalToxicity_nonneg {K : LepraReactionKinetics} (hK : NonnegKinetics K) :
    0 ≤ K.totalToxicity := by
  rcases hK with ⟨-, -, -, -, -, -, -, -, -, -, h1, h2, h3, -⟩
  rw [LepraReactionKinetics.totalToxicity_def]
  linarith

theorem NonnegKinetics.totalClearance_nonneg {K : LepraReactionKinetics} (hK : NonnegKinetics K) :
    0 ≤ K.totalClearance := by
  rcases hK with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, h3, -⟩
  rw [LepraReactionKinetics.totalClearance_def]
  linarith

/-- Clinical numerical rate constants used in the 30-day and 60-day MDT simulations. -/
noncomputable def clinicalLepraKinetics : LepraReactionKinetics :=
  { vPlasma := 1200
    k12 := 4 / 10
    k1 := 16 / 10
    vAction := 500
    k2 := 8 / 10
    omega := 209 / 10
    beta := 3 / 100000
    gamma := 1795 / 100000
    mu1 := 18 / 100000
    delta := 2681 / 10000
    muD1 := 1
    muD2 := 381 / 100
    muD3 := 71 / 10
    eta := 1 / 100
    kD1 := 26 / 100
    kD2 := 99 / 100
    kD3 := 185 / 100
    cMin := 0
    alpha := 2 / 10
    yClear := 3 / 100
    mu2 := 57 / 100
    alphaIfn := 3 / 10000
    deltaTnfIfn := 554 / 100000
    deltaIl12Ifn := 903 / 100000
    deltaIl15Ifn := 625 / 100000
    deltaIl17Ifn := 499 / 100000
    muIfn := 216 / 100
    betaTnf := 4 / 1000
    muTnf := 1112 / 1000
    alphaIl10 := 5282 / 10000
    deltaIfnIl10 := 146 / 100000
    muIl10 := 16
    betaIl12 := 11 / 1000
    muIl12 := 188 / 100
    betaIl15 := 25 / 1000
    muIl15 := 216 / 100
    betaIl17 := 29 / 1000
    muIl17 := 234 / 100
    qIfn := 1 / 10
    qTnf := 14 / 100
    qIl10 := 15 / 100
    qIl12 := 111 / 100
    qIl15 := 2 / 10
    qIl17 := 317 / 1000 }

/-- The clinical simulation rate constants satisfy `NonnegKinetics`. -/
theorem nonnegKinetics_clinicalLepraKinetics : NonnegKinetics clinicalLepraKinetics := by
  simp only [nonnegKinetics_iff, clinicalLepraKinetics]
  norm_num

/-! ### 2. Heaviside Step Function and Effective Threshold Drug Action -/

/-- The scalar Heaviside step function $H : \mathbb{R} \to \mathbb{R}$ equal to $1$ on $(0, \infty)$
and $0$ on $(-\infty, 0]$. -/
noncomputable def heavisideStep (u : ℝ) : ℝ :=
  if 0 < u then 1 else 0

theorem heavisideStep_def (u : ℝ) : heavisideStep u = if 0 < u then 1 else 0 := by rfl

@[simp]
theorem heavisideStep_of_pos {u : ℝ} (hu : 0 < u) : heavisideStep u = 1 := by
  rw [heavisideStep_def]
  split_ifs
  rfl

@[simp]
theorem heavisideStep_of_nonpos {u : ℝ} (hu : u ≤ 0) : heavisideStep u = 0 := by
  rw [heavisideStep_def]
  split_ifs with h
  · linarith
  · rfl

theorem heavisideStep_nonneg (u : ℝ) : 0 ≤ heavisideStep u := by
  rw [heavisideStep_def]
  split_ifs <;> norm_num

/-- Effective above-threshold action concentration $(c_2 - C_{\min}) H(c_2 - C_{\min})$. -/
noncomputable def thresholdExcess (c2 cMin : ℝ) : ℝ :=
  (c2 - cMin) * heavisideStep (c2 - cMin)

theorem thresholdExcess_def (c2 cMin : ℝ) :
    thresholdExcess c2 cMin = (c2 - cMin) * heavisideStep (c2 - cMin) := by rfl

/-- The product $(c_2 - C_{\min}) H(c_2 - C_{\min})$ equals the positive part
$\max(c_2 - C_{\min}, 0)$. -/
@[simp]
theorem thresholdExcess_eq_max (c2 cMin : ℝ) :
    thresholdExcess c2 cMin = max (c2 - cMin) 0 := by
  rw [thresholdExcess_def, heavisideStep_def]
  split_ifs with h
  · rw [mul_one, max_eq_left h.le]
  · rw [mul_zero, max_eq_right (not_lt.mp h)]

/-- Regardless of the value $h_0 \in \mathbb{R}$ assigned to a step function $H$ at $0$, if
$H(u) = 0$ for $u < 0$ and $H(u) = 1$ for $u > 0$, then $(c_2 - C_{\min}) H(c_2 - C_{\min})$
coincides with `thresholdExcess c2 cMin`. -/
theorem sub_mul_step_eq_thresholdExcess {H : ℝ → ℝ}
    (hneg : ∀ u < 0, H u = 0) (hpos : ∀ u > 0, H u = 1) (c2 cMin : ℝ) :
    (c2 - cMin) * H (c2 - cMin) = thresholdExcess c2 cMin := by
  rw [thresholdExcess_eq_max]
  rcases lt_trichotomy (c2 - cMin) 0 with hlt | heq | hgt
  · rw [hneg _ hlt, mul_zero, max_eq_right hlt.le]
  · rw [heq, zero_mul, max_self]
  · rw [hpos _ hgt, mul_one, max_eq_left hgt.le]

theorem thresholdExcess_nonneg (c2 cMin : ℝ) : 0 ≤ thresholdExcess c2 cMin := by
  rw [thresholdExcess_eq_max]
  exact le_max_right _ _

theorem lipschitzWith_thresholdExcess (cMin : ℝ) :
    LipschitzWith 1 (fun c2 ↦ thresholdExcess c2 cMin) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [thresholdExcess_eq_max, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total (x - cMin) 0 with hx | hx <;> rcases le_total (y - cMin) 0 with hy | hy
  · rw [max_eq_right hx, max_eq_right hy, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy, abs_sub_comm]
    exact (by linarith : y - cMin ≤ y - x).trans (le_abs_self _)
  · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
    exact (by linarith : x - cMin ≤ x - y).trans (le_abs_self _)
  · rw [max_eq_left hx, max_eq_left hy]
    exact le_of_eq (congrArg abs (by ring))

theorem continuous_thresholdExcess (cMin : ℝ) :
    Continuous (fun c2 ↦ thresholdExcess c2 cMin) :=
  (lipschitzWith_thresholdExcess cMin).continuous

/-- Away from the threshold $c_2 = C_{\min}$, `thresholdExcess · cMin` is differentiable with
derivative `heavisideStep (c2 - cMin)`. -/
theorem hasDerivAt_thresholdExcess {c2 cMin : ℝ} (hne : c2 ≠ cMin) :
    HasDerivAt (fun z ↦ thresholdExcess z cMin) (heavisideStep (c2 - cMin)) c2 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : c2 - cMin < 0 := sub_lt_zero.mpr hlt
    rw [heavisideStep_of_nonpos hsub.le]
    have hev : (fun z ↦ thresholdExcess z cMin) =ᶠ[𝓝 c2] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with z (hz : z < cMin)
      rw [thresholdExcess_eq_max, max_eq_right (sub_nonpos.mpr hz.le)]
    exact (hasDerivAt_const c2 (0 : ℝ)).congr_of_eventuallyEq hev
  · have hsub : 0 < c2 - cMin := sub_pos.mpr hgt
    rw [heavisideStep_of_pos hsub]
    have hev : (fun z ↦ thresholdExcess z cMin) =ᶠ[𝓝 c2] fun z ↦ z - cMin := by
      filter_upwards [Ioi_mem_nhds hgt] with z (hz : cMin < z)
      rw [thresholdExcess_eq_max, max_eq_left (sub_nonneg.mpr hz.le)]
    exact ((hasDerivAt_id c2).sub_const cMin).congr_of_eventuallyEq hev

/-! ### 3. State and Control Spaces, Compartment Accessors, and Initial Data -/

/-- State space $\mathbb{R}^{11}$ of the 11-compartment model endowed with the Euclidean $L^2$
structure. -/
abbrev CompartmentVec : Type := EuclideanSpace ℝ (Fin 11)

/-- Control space $\mathbb{R}^3$ for the single-dosage MDT controls $(D_1, D_2, D_3)$. -/
abbrev SingleControlVec : Type := EuclideanSpace ℝ (Fin 3)

/-- Control space $\mathbb{R}^6$ for the two-dosage delayed MDT controls
$(D_{11}, D_{21}, D_{31}, D_{12}, D_{22}, D_{32})$. -/
abbrev DelayControlVec : Type := EuclideanSpace ℝ (Fin 6)

/-- Construct an 11-compartment vector from a coordinate function `Fin 11 → ℝ`. -/
noncomputable def mkCompartmentVec (f : Fin 11 → ℝ) : CompartmentVec :=
  (WithLp.equiv 2 (Fin 11 → ℝ)).symm f

@[simp]
theorem mkCompartmentVec_apply (f : Fin 11 → ℝ) (i : Fin 11) :
    (mkCompartmentVec f).ofLp i = f i := by rfl

/-- Plasma drug concentration $c_1$ (compartment 0). -/
def concPlasma (x : CompartmentVec) : ℝ := x.ofLp 0
/-- Site-of-action drug concentration $c_2$ (compartment 1). -/
def concAction (x : CompartmentVec) : ℝ := x.ofLp 1
/-- Susceptible Schwann cells $S$ (compartment 2). -/
def susceptible (x : CompartmentVec) : ℝ := x.ofLp 2
/-- Infected Schwann cells $I$ (compartment 3). -/
def infected (x : CompartmentVec) : ℝ := x.ofLp 3
/-- Bacterial load $B$ (compartment 4). -/
def bacteria (x : CompartmentVec) : ℝ := x.ofLp 4
/-- Concentration $I_\gamma$ of $\mathrm{IFN}\text{-}\gamma$ (compartment 5). -/
def ifnGamma (x : CompartmentVec) : ℝ := x.ofLp 5
/-- Concentration $T_\alpha$ of $\mathrm{TNF}\text{-}\alpha$ (compartment 6). -/
def tnfAlpha (x : CompartmentVec) : ℝ := x.ofLp 6
/-- Concentration $I_{10}$ of $\mathrm{IL}\text{-}10$ (compartment 7). -/
def il10 (x : CompartmentVec) : ℝ := x.ofLp 7
/-- Concentration $I_{12}$ of $\mathrm{IL}\text{-}12$ (compartment 8). -/
def il12 (x : CompartmentVec) : ℝ := x.ofLp 8
/-- Concentration $I_{15}$ of $\mathrm{IL}\text{-}15$ (compartment 9). -/
def il15 (x : CompartmentVec) : ℝ := x.ofLp 9
/-- Concentration $I_{17}$ of $\mathrm{IL}\text{-}17$ (compartment 10). -/
def il17 (x : CompartmentVec) : ℝ := x.ofLp 10

theorem concPlasma_def (x : CompartmentVec) : concPlasma x = x.ofLp 0 := by rfl
theorem concAction_def (x : CompartmentVec) : concAction x = x.ofLp 1 := by rfl
theorem susceptible_def (x : CompartmentVec) : susceptible x = x.ofLp 2 := by rfl
theorem infected_def (x : CompartmentVec) : infected x = x.ofLp 3 := by rfl
theorem bacteria_def (x : CompartmentVec) : bacteria x = x.ofLp 4 := by rfl
theorem ifnGamma_def (x : CompartmentVec) : ifnGamma x = x.ofLp 5 := by rfl
theorem tnfAlpha_def (x : CompartmentVec) : tnfAlpha x = x.ofLp 6 := by rfl
theorem il10_def (x : CompartmentVec) : il10 x = x.ofLp 7 := by rfl
theorem il12_def (x : CompartmentVec) : il12 x = x.ofLp 8 := by rfl
theorem il15_def (x : CompartmentVec) : il15 x = x.ofLp 9 := by rfl
theorem il17_def (x : CompartmentVec) : il17 x = x.ofLp 10 := by rfl

@[simp] theorem concPlasma_mk (f : Fin 11 → ℝ) : concPlasma (mkCompartmentVec f) = f 0 := by rfl
@[simp] theorem concAction_mk (f : Fin 11 → ℝ) : concAction (mkCompartmentVec f) = f 1 := by rfl
@[simp] theorem susceptible_mk (f : Fin 11 → ℝ) : susceptible (mkCompartmentVec f) = f 2 := by rfl
@[simp] theorem infected_mk (f : Fin 11 → ℝ) : infected (mkCompartmentVec f) = f 3 := by rfl
@[simp] theorem bacteria_mk (f : Fin 11 → ℝ) : bacteria (mkCompartmentVec f) = f 4 := by rfl
@[simp] theorem ifnGamma_mk (f : Fin 11 → ℝ) : ifnGamma (mkCompartmentVec f) = f 5 := by rfl
@[simp] theorem tnfAlpha_mk (f : Fin 11 → ℝ) : tnfAlpha (mkCompartmentVec f) = f 6 := by rfl
@[simp] theorem il10_mk (f : Fin 11 → ℝ) : il10 (mkCompartmentVec f) = f 7 := by rfl
@[simp] theorem il12_mk (f : Fin 11 → ℝ) : il12 (mkCompartmentVec f) = f 8 := by rfl
@[simp] theorem il15_mk (f : Fin 11 → ℝ) : il15 (mkCompartmentVec f) = f 9 := by rfl
@[simp] theorem il17_mk (f : Fin 11 → ℝ) : il17 (mkCompartmentVec f) = f 10 := by rfl

/-- Nonnegativity of the five core pharmacokinetic, cellular, and bacterial compartments
$(c_1, c_2, S, I, B)$. -/
def NonnegCoreCompartments (x : CompartmentVec) : Prop :=
  0 ≤ concPlasma x ∧ 0 ≤ concAction x ∧ 0 ≤ susceptible x ∧ 0 ≤ infected x ∧ 0 ≤ bacteria x

theorem nonnegCoreCompartments_def (x : CompartmentVec) :
    NonnegCoreCompartments x =
      (0 ≤ concPlasma x ∧ 0 ≤ concAction x ∧ 0 ≤ susceptible x ∧
        0 ≤ infected x ∧ 0 ≤ bacteria x) := by rfl

@[simp]
theorem nonnegCoreCompartments_iff (x : CompartmentVec) :
    NonnegCoreCompartments x ↔
      0 ≤ concPlasma x ∧ 0 ≤ concAction x ∧ 0 ≤ susceptible x ∧
        0 ≤ infected x ∧ 0 ≤ bacteria x := by rfl

/-- Clinical initial state vector
$(c_1(0), c_2(0), S(0), I(0), B(0), I_\gamma(0), T_\alpha(0), I_{10}(0), I_{12}(0), I_{15}(0),
I_{17}(0)) = (0, 0, 520, 250, 2500, 50, 50, 75, 125, 125, 100)$. -/
noncomputable def clinicalInitialVec : CompartmentVec :=
  mkCompartmentVec ![0, 0, 520, 250, 2500, 50, 50, 75, 125, 125, 100]

theorem clinicalInitialVec_def :
    clinicalInitialVec =
      mkCompartmentVec ![0, 0, 520, 250, 2500, 50, 50, 75, 125, 125, 100] := by rfl

theorem nonnegCoreCompartments_clinicalInitialVec :
    NonnegCoreCompartments clinicalInitialVec := by
  simp only [nonnegCoreCompartments_iff, clinicalInitialVec, concPlasma_mk, concAction_mk,
    susceptible_mk, infected_mk, bacteria_mk]
  norm_num

@[simp]
theorem concPlasma_clinicalInitialVec : concPlasma clinicalInitialVec = 0 := by rfl

/-! ### 4. Admissible Control Boxes -/

/-- Compact hyperrectangle $\prod_{i=0}^2 [0, D_{i,\max}] \subseteq \mathbb{R}^3$ of single-dosage
drug values. -/
def singleControlBox (dMax : Fin 3 → ℝ) : Set SingleControlVec :=
  {u | ∀ i : Fin 3, u.ofLp i ∈ Icc 0 (dMax i)}

theorem singleControlBox_def (dMax : Fin 3 → ℝ) :
    singleControlBox dMax = {u | ∀ i : Fin 3, u.ofLp i ∈ Icc 0 (dMax i)} := by rfl

@[simp]
theorem mem_singleControlBox_iff {dMax : Fin 3 → ℝ} {u : SingleControlVec} :
    u ∈ singleControlBox dMax ↔ ∀ i : Fin 3, 0 ≤ u.ofLp i ∧ u.ofLp i ≤ dMax i := by rfl

theorem zero_mem_singleControlBox {dMax : Fin 3 → ℝ} (hd : ∀ i, 0 ≤ dMax i) :
    (0 : SingleControlVec) ∈ singleControlBox dMax :=
  fun i ↦ ⟨le_rfl, hd i⟩

theorem singleControlBox_nonempty {dMax : Fin 3 → ℝ} (hd : ∀ i, 0 ≤ dMax i) :
    (singleControlBox dMax).Nonempty :=
  ⟨0, zero_mem_singleControlBox hd⟩

theorem isClosed_singleControlBox (dMax : Fin 3 → ℝ) :
    IsClosed (singleControlBox dMax) := by
  have heq : singleControlBox dMax =
      ⋂ i : Fin 3, (fun u : SingleControlVec ↦ u.ofLp i) ⁻¹' Icc 0 (dMax i) := by
    ext u; simp [singleControlBox]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

theorem convex_singleControlBox (dMax : Fin 3 → ℝ) :
    Convex ℝ (singleControlBox dMax) := by
  intro u hu v hv a b ha hb hab i
  exact convex_Icc (0 : ℝ) (dMax i) (hu i) (hv i) ha hb hab

theorem isBounded_singleControlBox (dMax : Fin 3 → ℝ) :
    IsBounded (singleControlBox dMax) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨∑ i : Fin 3, |dMax i|, fun u hu ↦ ?_⟩
  rw [PiLp.norm_eq_of_L2]
  have hsq : ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2 ≤ (∑ i : Fin 3, |dMax i|) ^ 2 := by
    have hsum_nonneg : 0 ≤ ∑ i : Fin 3, |dMax i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have hcoord : ∀ i : Fin 3, ‖u.ofLp i‖ ≤ |dMax i| := fun i ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu i).1]
      exact (hu i).2.trans (le_abs_self _)
    calc ∑ i : Fin 3, ‖u.ofLp i‖ ^ 2
        ≤ ∑ i : Fin 3, ‖u.ofLp i‖ * (∑ j : Fin 3, |dMax j|) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            ((hcoord i).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (dMax j))
              (Finset.mem_univ i)))
            (norm_nonneg _)
      _ = (∑ i : Fin 3, ‖u.ofLp i‖) * (∑ j : Fin 3, |dMax j|) := by rw [Finset.sum_mul]
      _ ≤ (∑ i : Fin 3, |dMax i|) * (∑ j : Fin 3, |dMax j|) :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hcoord i) hsum_nonneg
      _ = (∑ i : Fin 3, |dMax i|) ^ 2 := by ring
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ abs_nonneg _, hsq⟩

theorem isCompact_singleControlBox (dMax : Fin 3 → ℝ) :
    IsCompact (singleControlBox dMax) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_singleControlBox dMax)
    (isBounded_singleControlBox dMax)

/-- Compact hyperrectangle $\prod_{k=0}^5 [0, D_{k,\max}] \subseteq \mathbb{R}^6$ of two-dosage
delay-model drug values $(D_{11}, D_{21}, D_{31}, D_{12}, D_{22}, D_{32})$. -/
def delayControlBox (dMax : Fin 6 → ℝ) : Set DelayControlVec :=
  {u | ∀ i : Fin 6, u.ofLp i ∈ Icc 0 (dMax i)}

theorem delayControlBox_def (dMax : Fin 6 → ℝ) :
    delayControlBox dMax = {u | ∀ i : Fin 6, u.ofLp i ∈ Icc 0 (dMax i)} := by rfl

@[simp]
theorem mem_delayControlBox_iff {dMax : Fin 6 → ℝ} {u : DelayControlVec} :
    u ∈ delayControlBox dMax ↔ ∀ i : Fin 6, 0 ≤ u.ofLp i ∧ u.ofLp i ≤ dMax i := by rfl

theorem zero_mem_delayControlBox {dMax : Fin 6 → ℝ} (hd : ∀ i, 0 ≤ dMax i) :
    (0 : DelayControlVec) ∈ delayControlBox dMax :=
  fun i ↦ ⟨le_rfl, hd i⟩

theorem delayControlBox_nonempty {dMax : Fin 6 → ℝ} (hd : ∀ i, 0 ≤ dMax i) :
    (delayControlBox dMax).Nonempty :=
  ⟨0, zero_mem_delayControlBox hd⟩

theorem isClosed_delayControlBox (dMax : Fin 6 → ℝ) :
    IsClosed (delayControlBox dMax) := by
  have heq : delayControlBox dMax =
      ⋂ i : Fin 6, (fun u : DelayControlVec ↦ u.ofLp i) ⁻¹' Icc 0 (dMax i) := by
    ext u; simp [delayControlBox]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

theorem convex_delayControlBox (dMax : Fin 6 → ℝ) :
    Convex ℝ (delayControlBox dMax) := by
  intro u hu v hv a b ha hb hab i
  exact convex_Icc (0 : ℝ) (dMax i) (hu i) (hv i) ha hb hab

theorem isBounded_delayControlBox (dMax : Fin 6 → ℝ) :
    IsBounded (delayControlBox dMax) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨∑ i : Fin 6, |dMax i|, fun u hu ↦ ?_⟩
  rw [PiLp.norm_eq_of_L2]
  have hsum_nonneg : 0 ≤ ∑ i : Fin 6, |dMax i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hcoord : ∀ i : Fin 6, ‖u.ofLp i‖ ≤ |dMax i| := fun i ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu i).1]
    exact (hu i).2.trans (le_abs_self _)
  have hsq : ∑ i : Fin 6, ‖u.ofLp i‖ ^ 2 ≤ (∑ i : Fin 6, |dMax i|) ^ 2 := by
    calc ∑ i : Fin 6, ‖u.ofLp i‖ ^ 2
        ≤ ∑ i : Fin 6, ‖u.ofLp i‖ * (∑ j : Fin 6, |dMax j|) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            ((hcoord i).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (dMax j))
              (Finset.mem_univ i)))
            (norm_nonneg _)
      _ = (∑ i : Fin 6, ‖u.ofLp i‖) * (∑ j : Fin 6, |dMax j|) := by rw [Finset.sum_mul]
      _ ≤ (∑ i : Fin 6, |dMax i|) * (∑ j : Fin 6, |dMax j|) :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hcoord i) hsum_nonneg
      _ = (∑ i : Fin 6, |dMax i|) ^ 2 := by ring
  exact Real.sqrt_le_iff.mpr ⟨hsum_nonneg, hsq⟩

theorem isCompact_delayControlBox (dMax : Fin 6 → ℝ) :
    IsCompact (delayControlBox dMax) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_delayControlBox dMax)
    (isBounded_delayControlBox dMax)

/-! ### 5. Eleven-Compartment Vector Fields, Trajectories, and Cost Functionals -/

/-- Core 11-compartment velocity vector driven by total drug administration rate `drugSum`
(entering $c_1' / V_1$) and effective delayed plasma toxicity concentration `c1Tox`
(multiplying $(\mu_{d_1} + \mu_{d_2} + \mu_{d_3}) S$ in $S'$). Both the single-dosage and
two-dosage delay systems are specializations of this core field. -/
noncomputable def coreCompartmentRHS (K : LepraReactionKinetics) (drugSum c1Tox : ℝ)
    (x : CompartmentVec) : CompartmentVec :=
  let c1 := concPlasma x
  let c2 := concAction x
  let s := susceptible x
  let i := infected x
  let b := bacteria x
  let ig := ifnGamma x
  let ta := tnfAlpha x
  let i10 := il10 x
  let i12 := il12 x
  let i15 := il15 x
  let i17 := il17 x
  let eff := thresholdExcess c2 K.cMin
  mkCompartmentVec ![
    drugSum / K.vPlasma - (K.k12 + K.k1) * c1,
    K.k12 * (K.vPlasma / K.vAction) * c1 - K.k2 * c2,
    K.omega - K.beta * s * b - K.gamma * s - K.mu1 * s - K.totalToxicity * c1Tox * s,
    K.beta * s * b - K.delta * i - K.mu1 * i - K.eta * K.totalClearance * eff * i,
    K.alpha * i - K.yClear * b - K.mu2 * b - K.totalClearance * eff * b,
    K.alphaIfn * i -
      (K.deltaTnfIfn * ta + K.deltaIl12Ifn * i12 + K.deltaIl15Ifn * i15 +
        K.deltaIl17Ifn * i17) * i - K.muIfn * (ig - K.qIfn),
    K.betaTnf * ig * i - K.muTnf * (ta - K.qTnf),
    K.alphaIl10 * i - K.deltaIfnIl10 * ig - K.muIl10 * (i10 - K.qIl10),
    K.betaIl12 * ig * i - K.muIl12 * (i12 - K.qIl12),
    K.betaIl15 * ig * i - K.muIl15 * (i15 - K.qIl15),
    K.betaIl17 * ig * i - K.muIl17 * (i17 - K.qIl17)
  ]

theorem coreCompartmentRHS_def (K : LepraReactionKinetics) (drugSum c1Tox : ℝ)
    (x : CompartmentVec) :
    coreCompartmentRHS K drugSum c1Tox x =
      mkCompartmentVec ![
        drugSum / K.vPlasma - (K.k12 + K.k1) * concPlasma x,
        K.k12 * (K.vPlasma / K.vAction) * concPlasma x - K.k2 * concAction x,
        K.omega - K.beta * susceptible x * bacteria x - K.gamma * susceptible x -
          K.mu1 * susceptible x - K.totalToxicity * c1Tox * susceptible x,
        K.beta * susceptible x * bacteria x - K.delta * infected x - K.mu1 * infected x -
          K.eta * K.totalClearance * thresholdExcess (concAction x) K.cMin * infected x,
        K.alpha * infected x - K.yClear * bacteria x - K.mu2 * bacteria x -
          K.totalClearance * thresholdExcess (concAction x) K.cMin * bacteria x,
        K.alphaIfn * infected x -
          (K.deltaTnfIfn * tnfAlpha x + K.deltaIl12Ifn * il12 x +
            K.deltaIl15Ifn * il15 x + K.deltaIl17Ifn * il17 x) * infected x -
          K.muIfn * (ifnGamma x - K.qIfn),
        K.betaTnf * ifnGamma x * infected x - K.muTnf * (tnfAlpha x - K.qTnf),
        K.alphaIl10 * infected x - K.deltaIfnIl10 * ifnGamma x -
          K.muIl10 * (il10 x - K.qIl10),
        K.betaIl12 * ifnGamma x * infected x - K.muIl12 * (il12 x - K.qIl12),
        K.betaIl15 * ifnGamma x * infected x - K.muIl15 * (il15 x - K.qIl15),
        K.betaIl17 * ifnGamma x * infected x - K.muIl17 * (il17 x - K.qIl17)
      ] := by rfl

@[simp]
theorem concPlasma_coreCompartmentRHS (K : LepraReactionKinetics) (drugSum c1Tox : ℝ)
    (x : CompartmentVec) :
    concPlasma (coreCompartmentRHS K drugSum c1Tox x) =
      drugSum / K.vPlasma - (K.k12 + K.k1) * concPlasma x := by rfl

@[simp]
theorem concAction_coreCompartmentRHS (K : LepraReactionKinetics) (drugSum c1Tox : ℝ)
    (x : CompartmentVec) :
    concAction (coreCompartmentRHS K drugSum c1Tox x) =
      K.k12 * (K.vPlasma / K.vAction) * concPlasma x - K.k2 * concAction x := by rfl

@[simp]
theorem susceptible_coreCompartmentRHS (K : LepraReactionKinetics) (drugSum c1Tox : ℝ)
    (x : CompartmentVec) :
    susceptible (coreCompartmentRHS K drugSum c1Tox x) =
      K.omega - K.beta * susceptible x * bacteria x - K.gamma * susceptible x -
        K.mu1 * susceptible x - K.totalToxicity * c1Tox * susceptible x := by rfl

@[simp]
theorem infected_coreCompartmentRHS (K : LepraReactionKinetics) (drugSum c1Tox : ℝ)
    (x : CompartmentVec) :
    infected (coreCompartmentRHS K drugSum c1Tox x) =
      K.beta * susceptible x * bacteria x - K.delta * infected x - K.mu1 * infected x -
        K.eta * K.totalClearance * thresholdExcess (concAction x) K.cMin * infected x := by rfl

@[simp]
theorem bacteria_coreCompartmentRHS (K : LepraReactionKinetics) (drugSum c1Tox : ℝ)
    (x : CompartmentVec) :
    bacteria (coreCompartmentRHS K drugSum c1Tox x) =
      K.alpha * infected x - K.yClear * bacteria x - K.mu2 * bacteria x -
        K.totalClearance * thresholdExcess (concAction x) K.cMin * bacteria x := by rfl

@[simp]
theorem ifnGamma_coreCompartmentRHS (K : LepraReactionKinetics) (drugSum c1Tox : ℝ)
    (x : CompartmentVec) :
    ifnGamma (coreCompartmentRHS K drugSum c1Tox x) =
      K.alphaIfn * infected x -
        (K.deltaTnfIfn * tnfAlpha x + K.deltaIl12Ifn * il12 x +
          K.deltaIl15Ifn * il15 x + K.deltaIl17Ifn * il17 x) * infected x -
        K.muIfn * (ifnGamma x - K.qIfn) := by rfl

@[simp]
theorem tnfAlpha_coreCompartmentRHS (K : LepraReactionKinetics) (drugSum c1Tox : ℝ)
    (x : CompartmentVec) :
    tnfAlpha (coreCompartmentRHS K drugSum c1Tox x) =
      K.betaTnf * ifnGamma x * infected x - K.muTnf * (tnfAlpha x - K.qTnf) := by rfl

@[simp]
theorem il10_coreCompartmentRHS (K : LepraReactionKinetics) (drugSum c1Tox : ℝ)
    (x : CompartmentVec) :
    il10 (coreCompartmentRHS K drugSum c1Tox x) =
      K.alphaIl10 * infected x - K.deltaIfnIl10 * ifnGamma x -
        K.muIl10 * (il10 x - K.qIl10) := by rfl

@[simp]
theorem il12_coreCompartmentRHS (K : LepraReactionKinetics) (drugSum c1Tox : ℝ)
    (x : CompartmentVec) :
    il12 (coreCompartmentRHS K drugSum c1Tox x) =
      K.betaIl12 * ifnGamma x * infected x - K.muIl12 * (il12 x - K.qIl12) := by rfl

@[simp]
theorem il15_coreCompartmentRHS (K : LepraReactionKinetics) (drugSum c1Tox : ℝ)
    (x : CompartmentVec) :
    il15 (coreCompartmentRHS K drugSum c1Tox x) =
      K.betaIl15 * ifnGamma x * infected x - K.muIl15 * (il15 x - K.qIl15) := by rfl

@[simp]
theorem il17_coreCompartmentRHS (K : LepraReactionKinetics) (drugSum c1Tox : ℝ)
    (x : CompartmentVec) :
    il17 (coreCompartmentRHS K drugSum c1Tox x) =
      K.betaIl17 * ifnGamma x * infected x - K.muIl17 * (il17 x - K.qIl17) := by rfl

/-- Single-dosage 11-compartment right-hand side vector field evaluated at instantaneous state
`x`, delayed plasma concentration `c1Delayed = c_1(t - \tau_d)`, and 3-drug control `u`. -/
noncomputable def singleDosageRHS (K : LepraReactionKinetics) (c1Delayed : ℝ)
    (x : CompartmentVec) (u : SingleControlVec) : CompartmentVec :=
  coreCompartmentRHS K (u.ofLp 0 + u.ofLp 1 + u.ofLp 2) c1Delayed x

theorem singleDosageRHS_def (K : LepraReactionKinetics) (c1Delayed : ℝ)
    (x : CompartmentVec) (u : SingleControlVec) :
    singleDosageRHS K c1Delayed x u =
      coreCompartmentRHS K (u.ofLp 0 + u.ofLp 1 + u.ofLp 2) c1Delayed x := by rfl

/-- Two-dosage delay-model 11-compartment right-hand side vector field evaluated at instantaneous
state `x`, delayed plasma concentrations `c1DelBoth = c_1(t - \tau - \tau_d)` and
`c1DelTox = c_1(t - \tau_d)`, first-dosage delayed control vector `uDelayed = u(t - \tau)`, and
second-dosage instantaneous control vector `uNow = u(t)`. -/
noncomputable def delayDosageRHS (K : LepraReactionKinetics) (c1DelBoth c1DelTox : ℝ)
    (x : CompartmentVec) (uDelayed uNow : DelayControlVec) : CompartmentVec :=
  coreCompartmentRHS K
    ((uDelayed.ofLp 0 + uDelayed.ofLp 1 + uDelayed.ofLp 2) +
      (uNow.ofLp 3 + uNow.ofLp 4 + uNow.ofLp 5))
    (c1DelBoth + c1DelTox) x

theorem delayDosageRHS_def (K : LepraReactionKinetics) (c1DelBoth c1DelTox : ℝ)
    (x : CompartmentVec) (uDelayed uNow : DelayControlVec) :
    delayDosageRHS K c1DelBoth c1DelTox x uDelayed uNow =
      coreCompartmentRHS K
        ((uDelayed.ofLp 0 + uDelayed.ofLp 1 + uDelayed.ofLp 2) +
          (uNow.ofLp 3 + uNow.ofLp 4 + uNow.ofLp 5))
        (c1DelBoth + c1DelTox) x := by rfl

/-- A curve `x : ℝ → CompartmentVec` is a Carathéodory trajectory of the single-dosage
delay-differential system on `[0, T]` with initial state `x₀`, toxicity delay `tauD`, pre-initial
plasma history `φ` on `[-tauD, 0]`, and control `u` if its plasma coordinate matches `φ` on
`Icc (-tauD) 0`, `x` is absolutely continuous on `[0, T]` starting at `x₀`, and `x` satisfies the
integral form of the 11-compartment equations on `Icc 0 T`. -/
def IsSingleDosageTrajectory (K : LepraReactionKinetics) (T tauD : ℝ) (x₀ : CompartmentVec)
    (φ : ℝ → ℝ) (u : ℝ → SingleControlVec) (x : ℝ → CompartmentVec) : Prop :=
  (∀ s ∈ Icc (-tauD) 0, concPlasma (x s) = φ s) ∧
  AbsolutelyContinuousOnInterval x 0 T ∧
  (∀ t ∈ Icc 0 T,
    x t = x₀ + ∫ s in (0 : ℝ)..t, singleDosageRHS K (concPlasma (x (s - tauD))) (x s) (u s))

theorem isSingleDosageTrajectory_def (K : LepraReactionKinetics) (T tauD : ℝ)
    (x₀ : CompartmentVec) (φ : ℝ → ℝ) (u : ℝ → SingleControlVec) (x : ℝ → CompartmentVec) :
    IsSingleDosageTrajectory K T tauD x₀ φ u x =
      ((∀ s ∈ Icc (-tauD) 0, concPlasma (x s) = φ s) ∧
        AbsolutelyContinuousOnInterval x 0 T ∧
        (∀ t ∈ Icc 0 T,
          x t = x₀ + ∫ s in (0 : ℝ)..t,
            singleDosageRHS K (concPlasma (x (s - tauD))) (x s) (u s))) := by rfl

@[simp]
theorem isSingleDosageTrajectory_iff {K : LepraReactionKinetics} {T tauD : ℝ}
    {x₀ : CompartmentVec} {φ : ℝ → ℝ} {u : ℝ → SingleControlVec} {x : ℝ → CompartmentVec} :
    IsSingleDosageTrajectory K T tauD x₀ φ u x ↔
      (∀ s ∈ Icc (-tauD) 0, concPlasma (x s) = φ s) ∧
        AbsolutelyContinuousOnInterval x 0 T ∧
        (∀ t ∈ Icc 0 T,
          x t = x₀ + ∫ s in (0 : ℝ)..t,
            singleDosageRHS K (concPlasma (x (s - tauD))) (x s) (u s)) := by rfl

/-- Running Lagrangian $L(I, B, D_1, D_2, D_3) = I + B + P D_1^2 + Q D_2^2 + R D_3^2$ of the
single-dosage optimal control problem. -/
def singleDosageLagrangian (P Q R : ℝ) (x : CompartmentVec) (u : SingleControlVec) : ℝ :=
  infected x + bacteria x + P * u.ofLp 0 ^ 2 + Q * u.ofLp 1 ^ 2 + R * u.ofLp 2 ^ 2

theorem singleDosageLagrangian_def (P Q R : ℝ) (x : CompartmentVec) (u : SingleControlVec) :
    singleDosageLagrangian P Q R x u =
      infected x + bacteria x + P * u.ofLp 0 ^ 2 + Q * u.ofLp 1 ^ 2 + R * u.ofLp 2 ^ 2 := by rfl

/-- Total single-dosage cost functional
$\mathcal{J}_{\min}(I, B, D_1, D_2, D_3) = \int_0^T L(x(t), u(t))\,dt$. -/
noncomputable def singleDosageCost (P Q R T : ℝ) (x : ℝ → CompartmentVec)
    (u : ℝ → SingleControlVec) : ℝ :=
  ∫ t in (0 : ℝ)..T, singleDosageLagrangian P Q R (x t) (u t)

theorem singleDosageCost_def (P Q R T : ℝ) (x : ℝ → CompartmentVec)
    (u : ℝ → SingleControlVec) :
    singleDosageCost P Q R T x u =
      ∫ t in (0 : ℝ)..T, singleDosageLagrangian P Q R (x t) (u t) := by rfl

/-- Admissible state-control pairs $\Omega$ for the single-dosage optimal control problem. -/
def singleAdmissibleSolutions (K : LepraReactionKinetics) (T tauD : ℝ) (dMax : Fin 3 → ℝ)
    (x₀ : CompartmentVec) (φ : ℝ → ℝ) : Set ((ℝ → CompartmentVec) × (ℝ → SingleControlVec)) :=
  {pair | ODE.IsAdmissibleControlOn (singleControlBox dMax) 0 T pair.2 ∧
    IsSingleDosageTrajectory K T tauD x₀ φ pair.2 pair.1}

@[simp]
theorem mem_singleAdmissibleSolutions_iff {K : LepraReactionKinetics} {T tauD : ℝ}
    {dMax : Fin 3 → ℝ} {x₀ : CompartmentVec} {φ : ℝ → ℝ}
    {pair : (ℝ → CompartmentVec) × (ℝ → SingleControlVec)} :
    pair ∈ singleAdmissibleSolutions K T tauD dMax x₀ φ ↔
      ODE.IsAdmissibleControlOn (singleControlBox dMax) 0 T pair.2 ∧
        IsSingleDosageTrajectory K T tauD x₀ φ pair.2 pair.1 := by rfl

/-- Carathéodory trajectory predicate for the Section 5 two-dosage delay-differential system on
`[0, T]` with dosage delay `tau`, toxicity delay `tauD`, initial state `x₀`, pre-initial plasma
history `φ` on `[-(tau + tauD), 0]`, and pre-initial first-dosage control history `ψ` on
`[-tau, 0)` (with `ψ = 0` when no drug is administered before $t = 0$). -/
def IsDelayDosageTrajectory (K : LepraReactionKinetics) (T tau tauD : ℝ) (x₀ : CompartmentVec)
    (φ : ℝ → ℝ) (ψ : ℝ → DelayControlVec) (u : ℝ → DelayControlVec)
    (x : ℝ → CompartmentVec) : Prop :=
  (∀ s ∈ Icc (-(tau + tauD)) 0, concPlasma (x s) = φ s) ∧
  (∀ s ∈ Ico (-tau) 0, u s = ψ s) ∧
  AbsolutelyContinuousOnInterval x 0 T ∧
  (∀ t ∈ Icc 0 T,
    x t = x₀ + ∫ s in (0 : ℝ)..t,
      delayDosageRHS K (concPlasma (x (s - tau - tauD))) (concPlasma (x (s - tauD)))
        (x s) (u (s - tau)) (u s))

theorem isDelayDosageTrajectory_def (K : LepraReactionKinetics) (T tau tauD : ℝ)
    (x₀ : CompartmentVec) (φ : ℝ → ℝ) (ψ u : ℝ → DelayControlVec) (x : ℝ → CompartmentVec) :
    IsDelayDosageTrajectory K T tau tauD x₀ φ ψ u x =
      ((∀ s ∈ Icc (-(tau + tauD)) 0, concPlasma (x s) = φ s) ∧
        (∀ s ∈ Ico (-tau) 0, u s = ψ s) ∧
        AbsolutelyContinuousOnInterval x 0 T ∧
        (∀ t ∈ Icc 0 T,
          x t = x₀ + ∫ s in (0 : ℝ)..t,
            delayDosageRHS K (concPlasma (x (s - tau - tauD))) (concPlasma (x (s - tauD)))
              (x s) (u (s - tau)) (u s))) := by rfl

@[simp]
theorem isDelayDosageTrajectory_iff {K : LepraReactionKinetics} {T tau tauD : ℝ}
    {x₀ : CompartmentVec} {φ : ℝ → ℝ} {ψ u : ℝ → DelayControlVec} {x : ℝ → CompartmentVec} :
    IsDelayDosageTrajectory K T tau tauD x₀ φ ψ u x ↔
      (∀ s ∈ Icc (-(tau + tauD)) 0, concPlasma (x s) = φ s) ∧
        (∀ s ∈ Ico (-tau) 0, u s = ψ s) ∧
        AbsolutelyContinuousOnInterval x 0 T ∧
        (∀ t ∈ Icc 0 T,
          x t = x₀ + ∫ s in (0 : ℝ)..t,
            delayDosageRHS K (concPlasma (x (s - tau - tauD))) (concPlasma (x (s - tauD)))
              (x s) (u (s - tau)) (u s)) := by rfl

/-- Running Lagrangian of the two-dosage delay optimal control problem:
$I(t) + B(t) + P(D_{11}^2(t-\tau) + D_{12}^2(t)) + Q(D_{21}^2(t-\tau) + D_{22}^2(t)) +
R(D_{31}^2(t-\tau) + D_{32}^2(t))$. -/
def delayDosageLagrangian (P Q R : ℝ) (x : CompartmentVec)
    (uDelayed uNow : DelayControlVec) : ℝ :=
  infected x + bacteria x +
    P * (uDelayed.ofLp 0 ^ 2 + uNow.ofLp 3 ^ 2) +
    Q * (uDelayed.ofLp 1 ^ 2 + uNow.ofLp 4 ^ 2) +
    R * (uDelayed.ofLp 2 ^ 2 + uNow.ofLp 5 ^ 2)

theorem delayDosageLagrangian_def (P Q R : ℝ) (x : CompartmentVec)
    (uDelayed uNow : DelayControlVec) :
    delayDosageLagrangian P Q R x uDelayed uNow =
      infected x + bacteria x +
        P * (uDelayed.ofLp 0 ^ 2 + uNow.ofLp 3 ^ 2) +
        Q * (uDelayed.ofLp 1 ^ 2 + uNow.ofLp 4 ^ 2) +
        R * (uDelayed.ofLp 2 ^ 2 + uNow.ofLp 5 ^ 2) := by rfl

/-- Total cost functional $\mathcal{J}_{\min}$ of the two-dosage delay optimal control problem on
`[0, T]`. -/
noncomputable def delayDosageCost (P Q R T tau : ℝ) (x : ℝ → CompartmentVec)
    (u : ℝ → DelayControlVec) : ℝ :=
  ∫ t in (0 : ℝ)..T, delayDosageLagrangian P Q R (x t) (u (t - tau)) (u t)

theorem delayDosageCost_def (P Q R T tau : ℝ) (x : ℝ → CompartmentVec)
    (u : ℝ → DelayControlVec) :
    delayDosageCost P Q R T tau x u =
      ∫ t in (0 : ℝ)..T, delayDosageLagrangian P Q R (x t) (u (t - tau)) (u t) := by rfl

/-- Admissible state-control pairs $\Omega$ for the two-dosage delay optimal control problem. -/
def delayAdmissibleSolutions (K : LepraReactionKinetics) (T tau tauD : ℝ) (dMax : Fin 6 → ℝ)
    (x₀ : CompartmentVec) (φ : ℝ → ℝ) (ψ : ℝ → DelayControlVec) :
    Set ((ℝ → CompartmentVec) × (ℝ → DelayControlVec)) :=
  {pair | ODE.IsAdmissibleControlOn (delayControlBox dMax) 0 T pair.2 ∧
    IsDelayDosageTrajectory K T tau tauD x₀ φ ψ pair.2 pair.1}

@[simp]
theorem mem_delayAdmissibleSolutions_iff {K : LepraReactionKinetics} {T tau tauD : ℝ}
    {dMax : Fin 6 → ℝ} {x₀ : CompartmentVec} {φ : ℝ → ℝ} {ψ : ℝ → DelayControlVec}
    {pair : (ℝ → CompartmentVec) × (ℝ → DelayControlVec)} :
    pair ∈ delayAdmissibleSolutions K T tau tauD dMax x₀ φ ψ ↔
      ODE.IsAdmissibleControlOn (delayControlBox dMax) 0 T pair.2 ∧
        IsDelayDosageTrajectory K T tau tauD x₀ φ ψ pair.2 pair.1 := by rfl

end Papers.arxiv_2405_07183
