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

public import Papers.arxiv_2405_07183.DelayOptimalControl
public import PaperLib.Optimization.Control.CaratheodoryPontryagin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Pontryagin Hamiltonians, Repaired Co-State Systems, and Adjoint Well-Posedness

This module formalizes the normal Pontryagin control Hamiltonians for both the single-dosage and
two-dosage delay systems of `arXiv:2405.07183v1`, defines the repaired canonical 11-compartment
co-state (adjoint) vector fields, proves the exact coordinate partial-derivative identities
$-\partial \mathcal{H} / \partial x_j = (\dot\lambda)_j$ across all 11 compartments, and
establishes global backward Carathéodory existence and uniqueness for the terminal-value co-state
problem $\lambda(T) = 0$.

## Main declarations

* `Papers.arxiv_2405_07183.updCoord`:
  coordinate perturbation helper `x + (s - x_j) e_j` on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2405_07183.singleDosageHamiltonian`,
  `Papers.arxiv_2405_07183.delayDosageHamiltonian`:
  normal Pontryagin control Hamiltonians for the single-dosage and two-dosage delay problems.
* `Papers.arxiv_2405_07183.coreCostateRHS`,
  `Papers.arxiv_2405_07183.singleDosageInstantaneousCostateRHS`,
  `Papers.arxiv_2405_07183.singleDosageZeroDelayCostateRHS`,
  `Papers.arxiv_2405_07183.singleDosageAdvancedCostateRHS`,
  `Papers.arxiv_2405_07183.delayDosageInstantaneousCostateRHS`,
  `Papers.arxiv_2405_07183.delayDosageZeroDelayCostateRHS`:
  repaired 11-compartment co-state vector fields (instantaneous, zero-delay, and advanced delay).
* `Papers.arxiv_2405_07183.hasDerivAt_singleDosageHamiltonian_state`,
  `Papers.arxiv_2405_07183.hasDerivAt_singleDosageHamiltonian_zeroDelay_state`,
  `Papers.arxiv_2405_07183.hasDerivAt_delayDosageHamiltonian_state`:
  exact canonical partial-derivative identities across all 11 compartments.
* `Papers.arxiv_2405_07183.existsUnique_coreCostate`:
  global backward Carathéodory existence and uniqueness on `[0, T]` with $\lambda(T) = 0$.

## Source correspondence

Read against `main.tex` (`arXiv:2405.07183v1`):

* Section 4.1 (`main.tex:415-451`, Eq. `\label{co}`):
  `singleDosageHamiltonian`, `singleDosageInstantaneousCostateRHS`,
  `singleDosageZeroDelayCostateRHS`, `singleDosageAdvancedCostateRHS`,
  `hasDerivAt_singleDosageHamiltonian_state`,
  `hasDerivAt_singleDosageHamiltonian_zeroDelay_state`, `existsUnique_coreCostate`.
* Section 5.1 (`main.tex:1353-1385`, Eq. `\label{co-stdly}`):
  `delayDosageHamiltonian`, `delayDosageInstantaneousCostateRHS`,
  `delayDosageZeroDelayCostateRHS`, `hasDerivAt_delayDosageHamiltonian_state`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2405_07183/Pontryagin.lean` for minor
typographical discrepancies in the printed co-state displays (`main.tex:435, 440, 443, 1369, 1374,
1377`) repaired in `coreCostateRHS`.
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2405_07183

/-! ### 1. Pontryagin Hamiltonians and Coordinate Perturbations -/

/-- Coordinate perturbation `x + (s - x_j) e_j` replacing coordinate `j` of `x` by `s`. -/
noncomputable def updCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) (s : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  x + (s - x.ofLp j) • EuclideanSpace.single j (1 : ℝ)

theorem updCoord_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) (s : ℝ) :
    updCoord x j s = x + (s - x.ofLp j) • EuclideanSpace.single j (1 : ℝ) := by rfl

@[simp]
theorem updCoord_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    updCoord x j (x.ofLp j) = x := by
  simp [updCoord]

@[simp]
theorem updCoord_apply_same {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) (s : ℝ) :
    (updCoord x j s).ofLp j = s := by
  simp [updCoord, EuclideanSpace.single]

theorem updCoord_apply_ne {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {j k : Fin n} (s : ℝ)
    (hkj : k ≠ j) :
    (updCoord x j s).ofLp k = x.ofLp k := by
  simp [updCoord, EuclideanSpace.single, hkj]

theorem updCoord_ofLp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j k : Fin n) (s : ℝ) :
    (updCoord x j s).ofLp k = if k = j then s else x.ofLp k := by
  by_cases h : k = j
  · subst h; simp
  · simp [h, updCoord_apply_ne x s h]

theorem hasDerivAt_updCoord {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ updCoord x j s) (EuclideanSpace.single j (1 : ℝ)) s₀ := by
  have hd : HasDerivAt (fun s : ℝ ↦ s - x.ofLp j) 1 s₀ :=
    ((hasDerivAt_id s₀).sub_const (x.ofLp j)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hraw := (hd.smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
  simpa only [updCoord, one_smul] using hraw

/-- Normal Pontryagin control Hamiltonian (`main.tex:419-422`) of the single-dosage 11-compartment
control problem. -/
noncomputable def singleDosageHamiltonian (K : LepraReactionKinetics) (P Q R c1Delayed : ℝ)
    (x p : CompartmentVec) (u : SingleControlVec) : ℝ :=
  Dynamics.pontryaginHamiltonian
    (fun _ y w ↦ singleDosageRHS K c1Delayed y w)
    (fun _ y w ↦ singleDosageLagrangian P Q R y w) 0 x p u

theorem singleDosageHamiltonian_def (K : LepraReactionKinetics) (P Q R c1Delayed : ℝ)
    (x p : CompartmentVec) (u : SingleControlVec) :
    singleDosageHamiltonian K P Q R c1Delayed x p u =
      Dynamics.pontryaginHamiltonian
        (fun _ y w ↦ singleDosageRHS K c1Delayed y w)
        (fun _ y w ↦ singleDosageLagrangian P Q R y w) 0 x p u := by rfl

theorem singleDosageHamiltonian_eq (K : LepraReactionKinetics) (P Q R c1Delayed : ℝ)
    (x p : CompartmentVec) (u : SingleControlVec) :
    singleDosageHamiltonian K P Q R c1Delayed x p u =
      singleDosageLagrangian P Q R x u +
        ∑ k : Fin 11, p.ofLp k * (singleDosageRHS K c1Delayed x u).ofLp k := by
  simp only [singleDosageHamiltonian, Dynamics.pontryaginHamiltonian_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Normal Pontryagin control Hamiltonian (`main.tex:1355-1357`) of the Section 5.1 two-dosage
delay control problem, parameterized by delayed control `uDelayed = u(t - \tau)` and instantaneous
control `uNow = u(t)`. -/
noncomputable def delayDosageHamiltonian (K : LepraReactionKinetics)
    (P Q R c1DelBoth c1DelTox : ℝ) (x p : CompartmentVec)
    (uDelayed uNow : DelayControlVec) : ℝ :=
  Dynamics.pontryaginHamiltonian
    (fun _ y (pair : DelayControlVec × DelayControlVec) ↦
      delayDosageRHS K c1DelBoth c1DelTox y pair.1 pair.2)
    (fun _ y (pair : DelayControlVec × DelayControlVec) ↦
      delayDosageLagrangian P Q R y pair.1 pair.2)
    0 x p (uDelayed, uNow)

theorem delayDosageHamiltonian_def (K : LepraReactionKinetics)
    (P Q R c1DelBoth c1DelTox : ℝ) (x p : CompartmentVec)
    (uDelayed uNow : DelayControlVec) :
    delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p uDelayed uNow =
      Dynamics.pontryaginHamiltonian
        (fun _ y (pair : DelayControlVec × DelayControlVec) ↦
          delayDosageRHS K c1DelBoth c1DelTox y pair.1 pair.2)
        (fun _ y (pair : DelayControlVec × DelayControlVec) ↦
          delayDosageLagrangian P Q R y pair.1 pair.2)
        0 x p (uDelayed, uNow) := by rfl

theorem delayDosageHamiltonian_eq (K : LepraReactionKinetics)
    (P Q R c1DelBoth c1DelTox : ℝ) (x p : CompartmentVec)
    (uDelayed uNow : DelayControlVec) :
    delayDosageHamiltonian K P Q R c1DelBoth c1DelTox x p uDelayed uNow =
      delayDosageLagrangian P Q R x uDelayed uNow +
        ∑ k : Fin 11, p.ofLp k *
          (delayDosageRHS K c1DelBoth c1DelTox x uDelayed uNow).ofLp k := by
  simp only [delayDosageHamiltonian, Dynamics.pontryaginHamiltonian_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-! ### 2. Repaired Co-State Equations and Backward Adjoint Well-Posedness -/

/-- Unified repaired 11-compartment co-state velocity vector $-\partial \mathcal{H} / \partial x$.
Here `mInst` counts the instantaneous plasma-toxicity multiplicity (`mInst = 0` when delayed plasma
concentration `c1Tox` is independent of $c_1(t)$; `mInst = 1` at $\tau_d = 0$ in Section 4.1;
`mInst = 2` at $\tau = \tau_d = 0$ in Section 5.1). -/
noncomputable def coreCostateRHS (K : LepraReactionKinetics) (mInst c1Tox : ℝ)
    (x p : CompartmentVec) : CompartmentVec :=
  let c2 := concAction x
  let s := susceptible x
  let i := infected x
  let b := bacteria x
  let ig := ifnGamma x
  let ta := tnfAlpha x
  let i12 := il12 x
  let i15 := il15 x
  let i17 := il17 x
  let step := heavisideStep (c2 - K.cMin)
  let eff := thresholdExcess c2 K.cMin
  mkCompartmentVec ![
    (K.k12 + K.k1) * p.ofLp 0 - K.k12 * (K.vPlasma / K.vAction) * p.ofLp 1 +
      mInst * K.totalToxicity * s * p.ofLp 2,
    K.k2 * p.ofLp 1 + K.eta * K.totalClearance * step * i * p.ofLp 3 +
      K.totalClearance * step * b * p.ofLp 4,
    (K.beta * b + K.mu1 + K.gamma + K.totalToxicity * c1Tox) * p.ofLp 2 -
      K.beta * b * p.ofLp 3,
    (K.delta + K.mu1 + K.eta * K.totalClearance * eff) * p.ofLp 3 -
      K.alpha * p.ofLp 4 - K.alphaIfn * p.ofLp 5 +
      (K.deltaTnfIfn * ta + K.deltaIl12Ifn * i12 + K.deltaIl15Ifn * i15 +
        K.deltaIl17Ifn * i17) * p.ofLp 5 -
      K.betaTnf * ig * p.ofLp 6 - K.alphaIl10 * p.ofLp 7 -
      K.betaIl12 * ig * p.ofLp 8 - K.betaIl15 * ig * p.ofLp 9 -
      K.betaIl17 * ig * p.ofLp 10 - 1,
    K.beta * s * p.ofLp 2 - K.beta * s * p.ofLp 3 +
      (K.yClear + K.mu2 + K.totalClearance * eff) * p.ofLp 4 - 1,
    K.muIfn * p.ofLp 5 - K.betaTnf * i * p.ofLp 6 + K.deltaIfnIl10 * p.ofLp 7 -
      K.betaIl12 * i * p.ofLp 8 - K.betaIl15 * i * p.ofLp 9 - K.betaIl17 * i * p.ofLp 10,
    K.deltaTnfIfn * i * p.ofLp 5 + K.muTnf * p.ofLp 6,
    K.muIl10 * p.ofLp 7,
    K.deltaIl12Ifn * i * p.ofLp 5 + K.muIl12 * p.ofLp 8,
    K.deltaIl15Ifn * i * p.ofLp 5 + K.muIl15 * p.ofLp 9,
    K.deltaIl17Ifn * i * p.ofLp 5 + K.muIl17 * p.ofLp 10
  ]

theorem coreCostateRHS_def (K : LepraReactionKinetics) (mInst c1Tox : ℝ)
    (x p : CompartmentVec) :
    coreCostateRHS K mInst c1Tox x p =
      let c2 := concAction x
      let s := susceptible x
      let i := infected x
      let b := bacteria x
      let ig := ifnGamma x
      let ta := tnfAlpha x
      let i12 := il12 x
      let i15 := il15 x
      let i17 := il17 x
      let step := heavisideStep (c2 - K.cMin)
      let eff := thresholdExcess c2 K.cMin
      mkCompartmentVec ![
        (K.k12 + K.k1) * p.ofLp 0 - K.k12 * (K.vPlasma / K.vAction) * p.ofLp 1 +
          mInst * K.totalToxicity * s * p.ofLp 2,
        K.k2 * p.ofLp 1 + K.eta * K.totalClearance * step * i * p.ofLp 3 +
          K.totalClearance * step * b * p.ofLp 4,
        (K.beta * b + K.mu1 + K.gamma + K.totalToxicity * c1Tox) * p.ofLp 2 -
          K.beta * b * p.ofLp 3,
        (K.delta + K.mu1 + K.eta * K.totalClearance * eff) * p.ofLp 3 -
          K.alpha * p.ofLp 4 - K.alphaIfn * p.ofLp 5 +
          (K.deltaTnfIfn * ta + K.deltaIl12Ifn * i12 + K.deltaIl15Ifn * i15 +
            K.deltaIl17Ifn * i17) * p.ofLp 5 -
          K.betaTnf * ig * p.ofLp 6 - K.alphaIl10 * p.ofLp 7 -
          K.betaIl12 * ig * p.ofLp 8 - K.betaIl15 * ig * p.ofLp 9 -
          K.betaIl17 * ig * p.ofLp 10 - 1,
        K.beta * s * p.ofLp 2 - K.beta * s * p.ofLp 3 +
          (K.yClear + K.mu2 + K.totalClearance * eff) * p.ofLp 4 - 1,
        K.muIfn * p.ofLp 5 - K.betaTnf * i * p.ofLp 6 + K.deltaIfnIl10 * p.ofLp 7 -
          K.betaIl12 * i * p.ofLp 8 - K.betaIl15 * i * p.ofLp 9 - K.betaIl17 * i * p.ofLp 10,
        K.deltaTnfIfn * i * p.ofLp 5 + K.muTnf * p.ofLp 6,
        K.muIl10 * p.ofLp 7,
        K.deltaIl12Ifn * i * p.ofLp 5 + K.muIl12 * p.ofLp 8,
        K.deltaIl15Ifn * i * p.ofLp 5 + K.muIl15 * p.ofLp 9,
        K.deltaIl17Ifn * i * p.ofLp 5 + K.muIl17 * p.ofLp 10
      ] := by rfl

/-- Instantaneous partial-derivative co-state vector $-\partial \mathcal{H}/\partial x$ of the
single-dosage model when delayed plasma concentration `c1Delayed` is held independent of
$c_1(t)$. -/
noncomputable def singleDosageInstantaneousCostateRHS (K : LepraReactionKinetics) (c1Delayed : ℝ)
    (x p : CompartmentVec) : CompartmentVec :=
  coreCostateRHS K 0 c1Delayed x p

theorem singleDosageInstantaneousCostateRHS_def (K : LepraReactionKinetics) (c1Delayed : ℝ)
    (x p : CompartmentVec) :
    singleDosageInstantaneousCostateRHS K c1Delayed x p =
      coreCostateRHS K 0 c1Delayed x p := by rfl

/-- Repaired zero-delay ($\tau_d = 0$) single-dosage co-state vector field (`main.tex:435-448`
repaired). -/
noncomputable def singleDosageZeroDelayCostateRHS (K : LepraReactionKinetics)
    (x p : CompartmentVec) : CompartmentVec :=
  coreCostateRHS K 1 (concPlasma x) x p

theorem singleDosageZeroDelayCostateRHS_def (K : LepraReactionKinetics)
    (x p : CompartmentVec) :
    singleDosageZeroDelayCostateRHS K x p = coreCostateRHS K 1 (concPlasma x) x p := by rfl

/-- Exact time-delay adjoint right-hand side on `[0, T]` for $\tau_d > 0$, augmenting
`singleDosageInstantaneousCostateRHS` with the advanced term
$\mathbf{1}_{[0, T-\tau_d]}(t)(\mu_{d_1}+\mu_{d_2}+\mu_{d_3}) S(t+\tau_d)\lambda_3(t+\tau_d)$ in
compartment 0. -/
noncomputable def singleDosageAdvancedCostateRHS (K : LepraReactionKinetics) (T tauD : ℝ)
    (x p : ℝ → CompartmentVec) (t : ℝ) : CompartmentVec :=
  singleDosageInstantaneousCostateRHS K (concPlasma (x (t - tauD))) (x t) (p t) +
    (if t ≤ T - tauD then
      K.totalToxicity * susceptible (x (t + tauD)) * (p (t + tauD)).ofLp 2
     else 0) • EuclideanSpace.single 0 (1 : ℝ)

/-- Instantaneous partial-derivative co-state vector $-\partial \mathcal{H}/\partial x$ of the
Section 5.1 two-dosage delay model. -/
noncomputable def delayDosageInstantaneousCostateRHS (K : LepraReactionKinetics)
    (c1DelBoth c1DelTox : ℝ) (x p : CompartmentVec) : CompartmentVec :=
  coreCostateRHS K 0 (c1DelBoth + c1DelTox) x p

theorem delayDosageInstantaneousCostateRHS_def (K : LepraReactionKinetics)
    (c1DelBoth c1DelTox : ℝ) (x p : CompartmentVec) :
    delayDosageInstantaneousCostateRHS K c1DelBoth c1DelTox x p =
      coreCostateRHS K 0 (c1DelBoth + c1DelTox) x p := by rfl

/-- Repaired zero-delay ($\tau = \tau_d = 0$) two-dosage co-state vector field (`main.tex:1369-1382`
repaired). -/
noncomputable def delayDosageZeroDelayCostateRHS (K : LepraReactionKinetics)
    (x p : CompartmentVec) : CompartmentVec :=
  coreCostateRHS K 2 (2 * concPlasma x) x p

theorem delayDosageZeroDelayCostateRHS_def (K : LepraReactionKinetics)
    (x p : CompartmentVec) :
    delayDosageZeroDelayCostateRHS K x p = coreCostateRHS K 2 (2 * concPlasma x) x p := by rfl

private lemma sum_fin11 (f : Fin 11 → ℝ) :
    (∑ k : Fin 11, f k) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  iterate 9 rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_two]
  have h1 : (0 : Fin 10).succ = 1 := rfl
  have h2 : (0 : Fin 9).succ.succ = 2 := rfl
  have h3 : (0 : Fin 8).succ.succ.succ = 3 := rfl
  have h4 : (0 : Fin 7).succ.succ.succ.succ = 4 := rfl
  have h5 : (0 : Fin 6).succ.succ.succ.succ.succ = 5 := rfl
  have h6 : (0 : Fin 5).succ.succ.succ.succ.succ.succ = 6 := rfl
  have h7 : (0 : Fin 4).succ.succ.succ.succ.succ.succ.succ = 7 := rfl
  have h8 : (0 : Fin 3).succ.succ.succ.succ.succ.succ.succ.succ = 8 := rfl
  have h9 : (0 : Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ = 9 := rfl
  have h10 : (1 : Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ = 10 := rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  ring

private noncomputable def coreHamiltonianVal (K : LepraReactionKinetics)
    (drugSum mInst c1ToxBase pen : ℝ) (p y : CompartmentVec) : ℝ :=
  let tox := c1ToxBase + mInst * concPlasma y
  infected y + bacteria y + pen +
    ∑ k : Fin 11, p.ofLp k * (coreCompartmentRHS K drugSum tox y).ofLp k

private lemma coreHamiltonianVal_eq (K : LepraReactionKinetics)
    (drugSum mInst c1ToxBase pen : ℝ) (p y : CompartmentVec) :
    coreHamiltonianVal K drugSum mInst c1ToxBase pen p y =
      y.ofLp 3 + y.ofLp 4 + pen +
      (p.ofLp 0 * (drugSum / K.vPlasma - (K.k12 + K.k1) * y.ofLp 0) +
       p.ofLp 1 * (K.k12 * (K.vPlasma / K.vAction) * y.ofLp 0 - K.k2 * y.ofLp 1) +
       p.ofLp 2 * (K.omega - K.beta * y.ofLp 2 * y.ofLp 4 - K.gamma * y.ofLp 2 -
         K.mu1 * y.ofLp 2 - K.totalToxicity * (c1ToxBase + mInst * y.ofLp 0) * y.ofLp 2) +
       p.ofLp 3 * (K.beta * y.ofLp 2 * y.ofLp 4 - K.delta * y.ofLp 3 -
         K.mu1 * y.ofLp 3 - K.eta * K.totalClearance *
           thresholdExcess (y.ofLp 1) K.cMin * y.ofLp 3) +
       p.ofLp 4 * (K.alpha * y.ofLp 3 - K.yClear * y.ofLp 4 - K.mu2 * y.ofLp 4 -
         K.totalClearance * thresholdExcess (y.ofLp 1) K.cMin * y.ofLp 4) +
       p.ofLp 5 * (K.alphaIfn * y.ofLp 3 -
         (K.deltaTnfIfn * y.ofLp 6 + K.deltaIl12Ifn * y.ofLp 8 +
           K.deltaIl15Ifn * y.ofLp 9 + K.deltaIl17Ifn * y.ofLp 10) * y.ofLp 3 -
         K.muIfn * (y.ofLp 5 - K.qIfn)) +
       p.ofLp 6 * (K.betaTnf * y.ofLp 5 * y.ofLp 3 - K.muTnf * (y.ofLp 6 - K.qTnf)) +
       p.ofLp 7 * (K.alphaIl10 * y.ofLp 3 - K.deltaIfnIl10 * y.ofLp 5 -
         K.muIl10 * (y.ofLp 7 - K.qIl10)) +
       p.ofLp 8 * (K.betaIl12 * y.ofLp 5 * y.ofLp 3 - K.muIl12 * (y.ofLp 8 - K.qIl12)) +
       p.ofLp 9 * (K.betaIl15 * y.ofLp 5 * y.ofLp 3 - K.muIl15 * (y.ofLp 9 - K.qIl15)) +
       p.ofLp 10 * (K.betaIl17 * y.ofLp 5 * y.ofLp 3 - K.muIl17 * (y.ofLp 10 - K.qIl17))) := by
  dsimp only [coreHamiltonianVal]
  iterate 9 rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_two]
  simp only [coreCompartmentRHS_def, mkCompartmentVec_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_succ, concPlasma_def, concAction_def, susceptible_def,
    infected_def, bacteria_def, ifnGamma_def, tnfAlpha_def, il10_def, il12_def, il15_def, il17_def]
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
  rw [i1, i2, i3, i4, i5, i6, i7, i8, i9, i10]
  ring

theorem coreCostateRHS_ofLp_0 (K : LepraReactionKinetics) (mInst c1Tox : ℝ)
    (x p : CompartmentVec) :
    (coreCostateRHS K mInst c1Tox x p).ofLp 0 =
      (K.k12 + K.k1) * p.ofLp 0 - K.k12 * (K.vPlasma / K.vAction) * p.ofLp 1 +
        mInst * K.totalToxicity * x.ofLp 2 * p.ofLp 2 := rfl

theorem coreCostateRHS_ofLp_1 (K : LepraReactionKinetics) (mInst c1Tox : ℝ)
    (x p : CompartmentVec) :
    (coreCostateRHS K mInst c1Tox x p).ofLp 1 =
      K.k2 * p.ofLp 1 +
        K.eta * K.totalClearance * heavisideStep (x.ofLp 1 - K.cMin) * x.ofLp 3 * p.ofLp 3 +
        K.totalClearance * heavisideStep (x.ofLp 1 - K.cMin) * x.ofLp 4 * p.ofLp 4 := rfl

theorem coreCostateRHS_ofLp_2 (K : LepraReactionKinetics) (mInst c1Tox : ℝ)
    (x p : CompartmentVec) :
    (coreCostateRHS K mInst c1Tox x p).ofLp 2 =
      (K.beta * x.ofLp 4 + K.mu1 + K.gamma + K.totalToxicity * c1Tox) * p.ofLp 2 -
        K.beta * x.ofLp 4 * p.ofLp 3 := rfl

theorem coreCostateRHS_ofLp_3 (K : LepraReactionKinetics) (mInst c1Tox : ℝ)
    (x p : CompartmentVec) :
    (coreCostateRHS K mInst c1Tox x p).ofLp 3 =
      (K.delta + K.mu1 + K.eta * K.totalClearance * thresholdExcess (x.ofLp 1) K.cMin) *
          p.ofLp 3 - K.alpha * p.ofLp 4 - K.alphaIfn * p.ofLp 5 +
        (K.deltaTnfIfn * x.ofLp 6 + K.deltaIl12Ifn * x.ofLp 8 +
          K.deltaIl15Ifn * x.ofLp 9 + K.deltaIl17Ifn * x.ofLp 10) * p.ofLp 5 -
        K.betaTnf * x.ofLp 5 * p.ofLp 6 - K.alphaIl10 * p.ofLp 7 -
        K.betaIl12 * x.ofLp 5 * p.ofLp 8 - K.betaIl15 * x.ofLp 5 * p.ofLp 9 -
        K.betaIl17 * x.ofLp 5 * p.ofLp 10 - 1 := rfl

theorem coreCostateRHS_ofLp_4 (K : LepraReactionKinetics) (mInst c1Tox : ℝ)
    (x p : CompartmentVec) :
    (coreCostateRHS K mInst c1Tox x p).ofLp 4 =
      K.beta * x.ofLp 2 * p.ofLp 2 - K.beta * x.ofLp 2 * p.ofLp 3 +
        (K.yClear + K.mu2 + K.totalClearance * thresholdExcess (x.ofLp 1) K.cMin) *
          p.ofLp 4 - 1 := rfl

theorem coreCostateRHS_ofLp_5 (K : LepraReactionKinetics) (mInst c1Tox : ℝ)
    (x p : CompartmentVec) :
    (coreCostateRHS K mInst c1Tox x p).ofLp 5 =
      K.muIfn * p.ofLp 5 - K.betaTnf * x.ofLp 3 * p.ofLp 6 + K.deltaIfnIl10 * p.ofLp 7 -
        K.betaIl12 * x.ofLp 3 * p.ofLp 8 - K.betaIl15 * x.ofLp 3 * p.ofLp 9 -
        K.betaIl17 * x.ofLp 3 * p.ofLp 10 := rfl

theorem coreCostateRHS_ofLp_6 (K : LepraReactionKinetics) (mInst c1Tox : ℝ)
    (x p : CompartmentVec) :
    (coreCostateRHS K mInst c1Tox x p).ofLp 6 =
      K.deltaTnfIfn * x.ofLp 3 * p.ofLp 5 + K.muTnf * p.ofLp 6 := rfl

theorem coreCostateRHS_ofLp_7 (K : LepraReactionKinetics) (mInst c1Tox : ℝ)
    (x p : CompartmentVec) :
    (coreCostateRHS K mInst c1Tox x p).ofLp 7 = K.muIl10 * p.ofLp 7 := rfl

theorem coreCostateRHS_ofLp_8 (K : LepraReactionKinetics) (mInst c1Tox : ℝ)
    (x p : CompartmentVec) :
    (coreCostateRHS K mInst c1Tox x p).ofLp 8 =
      K.deltaIl12Ifn * x.ofLp 3 * p.ofLp 5 + K.muIl12 * p.ofLp 8 := rfl

theorem coreCostateRHS_ofLp_9 (K : LepraReactionKinetics) (mInst c1Tox : ℝ)
    (x p : CompartmentVec) :
    (coreCostateRHS K mInst c1Tox x p).ofLp 9 =
      K.deltaIl15Ifn * x.ofLp 3 * p.ofLp 5 + K.muIl15 * p.ofLp 9 := rfl

theorem coreCostateRHS_ofLp_10 (K : LepraReactionKinetics) (mInst c1Tox : ℝ)
    (x p : CompartmentVec) :
    (coreCostateRHS K mInst c1Tox x p).ofLp 10 =
      K.deltaIl17Ifn * x.ofLp 3 * p.ofLp 5 + K.muIl17 * p.ofLp 10 := rfl

private lemma hasDerivAt_affine_zero {f : ℝ → ℝ} {a s₀ : ℝ}
    (heq : ∀ s, f s = a * s + f 0) :
    HasDerivAt f a s₀ := by
  have hd_id : HasDerivAt (fun s : ℝ ↦ s) 1 s₀ :=
    (hasDerivAt_id s₀).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd : HasDerivAt (fun s : ℝ ↦ a * s + f 0) (a * 1) s₀ :=
    (hd_id.const_mul a).add_const (f 0)
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall heq)).congr_deriv (mul_one a)

private lemma hasDerivAt_coreHamiltonian_one (K : LepraReactionKinetics)
    (drugSum mInst c1ToxBase pen : ℝ) (x p : CompartmentVec)
    (hne : concAction x ≠ K.cMin) :
    HasDerivAt
      (fun s ↦ coreHamiltonianVal K drugSum mInst c1ToxBase pen p (updCoord x 1 s))
      (-(coreCostateRHS K mInst (c1ToxBase + mInst * concPlasma x) x p).ofLp 1)
      (x.ofLp 1) := by
  have heff_d : HasDerivAt (fun s ↦ thresholdExcess s K.cMin)
      (heavisideStep (concAction x - K.cMin)) (x.ofLp 1) := by
    rw [← concAction_def]; exact hasDerivAt_thresholdExcess hne
  let c0 : ℝ := coreHamiltonianVal K drugSum mInst c1ToxBase pen p (updCoord x 1 0) +
    (K.eta * K.totalClearance * x.ofLp 3 * p.ofLp 3 +
      K.totalClearance * x.ofLp 4 * p.ofLp 4) * thresholdExcess 0 K.cMin
  have heq : ∀ s,
      coreHamiltonianVal K drugSum mInst c1ToxBase pen p (updCoord x 1 s) =
        (-(K.k2 * p.ofLp 1)) * s +
        (-(K.eta * K.totalClearance * x.ofLp 3 * p.ofLp 3 +
            K.totalClearance * x.ofLp 4 * p.ofLp 4)) * thresholdExcess s K.cMin + c0 := by
    intro s; dsimp only [c0]
    rw [coreHamiltonianVal_eq, coreHamiltonianVal_eq]
    simp [updCoord_ofLp]; ring
  have hd_id : HasDerivAt (fun s : ℝ ↦ s) 1 (x.ofLp 1) :=
    (hasDerivAt_id (x.ofLp 1)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hd1 := hd_id.const_mul (-(K.k2 * p.ofLp 1))
  have hd2 := heff_d.const_mul
    (-(K.eta * K.totalClearance * x.ofLp 3 * p.ofLp 3 +
      K.totalClearance * x.ofLp 4 * p.ofLp 4))
  have hd12 := ((hd1.add hd2).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).add_const c0
  refine (hd12.congr_of_eventuallyEq (Eventually.of_forall heq)).congr_deriv ?_
  rw [coreCostateRHS_ofLp_1, concAction_def]
  ring

private lemma hasDerivAt_coreHamiltonian_low (K : LepraReactionKinetics)
    (drugSum mInst c1ToxBase pen : ℝ) (x p : CompartmentVec) {j : Fin 11}
    (hj : j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) :
    HasDerivAt
      (fun s ↦ coreHamiltonianVal K drugSum mInst c1ToxBase pen p (updCoord x j s))
      (-(coreCostateRHS K mInst (c1ToxBase + mInst * concPlasma x) x p).ofLp j)
      (x.ofLp j) := by
  refine hasDerivAt_affine_zero fun s ↦ ?_
  rw [coreHamiltonianVal_eq, coreHamiltonianVal_eq, concPlasma_def]
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · rw [coreCostateRHS_ofLp_0]; simp [updCoord_ofLp]; ring
  · rw [coreCostateRHS_ofLp_2]; simp [updCoord_ofLp]; ring
  · rw [coreCostateRHS_ofLp_3]; simp [updCoord_ofLp]; ring
  · rw [coreCostateRHS_ofLp_4]; simp [updCoord_ofLp]; ring
  · rw [coreCostateRHS_ofLp_5]; simp [updCoord_ofLp]; ring

private lemma hasDerivAt_coreHamiltonian_high (K : LepraReactionKinetics)
    (drugSum mInst c1ToxBase pen : ℝ) (x p : CompartmentVec) {j : Fin 11}
    (hj : j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10) :
    HasDerivAt
      (fun s ↦ coreHamiltonianVal K drugSum mInst c1ToxBase pen p (updCoord x j s))
      (-(coreCostateRHS K mInst (c1ToxBase + mInst * concPlasma x) x p).ofLp j)
      (x.ofLp j) := by
  refine hasDerivAt_affine_zero fun s ↦ ?_
  rw [coreHamiltonianVal_eq, coreHamiltonianVal_eq]
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · rw [coreCostateRHS_ofLp_6]; simp [updCoord_ofLp]; ring
  · rw [coreCostateRHS_ofLp_7]; simp [updCoord_ofLp]; ring
  · rw [coreCostateRHS_ofLp_8]; simp [updCoord_ofLp]; ring
  · rw [coreCostateRHS_ofLp_9]; simp [updCoord_ofLp]; ring
  · rw [coreCostateRHS_ofLp_10]; simp [updCoord_ofLp]; ring

private lemma hasDerivAt_coreHamiltonian_state (K : LepraReactionKinetics)
    (drugSum mInst c1ToxBase pen : ℝ) (x p : CompartmentVec) (j : Fin 11)
    (hc2_ne : j = 1 → concAction x ≠ K.cMin) :
    HasDerivAt
      (fun s ↦ coreHamiltonianVal K drugSum mInst c1ToxBase pen p (updCoord x j s))
      (-(coreCostateRHS K mInst (c1ToxBase + mInst * concPlasma x) x p).ofLp j) (x.ofLp j) := by
  have hj : j = 0 ∨ j = 1 ∨ (j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) ∨
      (j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10) := by
    fin_cases j <;> simp
  rcases hj with rfl | rfl | hlow | hhigh
  · exact hasDerivAt_coreHamiltonian_low K drugSum mInst c1ToxBase pen x p (Or.inl rfl)
  · exact hasDerivAt_coreHamiltonian_one K drugSum mInst c1ToxBase pen x p (hc2_ne rfl)
  · exact hasDerivAt_coreHamiltonian_low K drugSum mInst c1ToxBase pen x p (Or.inr hlow)
  · exact hasDerivAt_coreHamiltonian_high K drugSum mInst c1ToxBase pen x p hhigh

/-- **Canonical Co-State Partial-Derivative Identity (Single-Dosage, Instantaneous Form).**
For every compartment $j \in \mathrm{Fin}\,11$ (with $c_2 \ne C_{\min}$ when $j = 1$),
$\frac{\partial \mathcal{H}}{\partial x_j} = -(\text{singleDosageInstantaneousCostateRHS})_j$. -/
theorem hasDerivAt_singleDosageHamiltonian_state (K : LepraReactionKinetics)
    (P Q R c1Delayed : ℝ) (x p : CompartmentVec) (u : SingleControlVec) (j : Fin 11)
    (hc2_ne : j = 1 → concAction x ≠ K.cMin) :
    HasDerivAt (fun s ↦ singleDosageHamiltonian K P Q R c1Delayed (updCoord x j s) p u)
      (-(singleDosageInstantaneousCostateRHS K c1Delayed x p).ofLp j) (x.ofLp j) := by
  have hd := hasDerivAt_coreHamiltonian_state K (u.ofLp 0 + u.ofLp 1 + u.ofLp 2) 0 c1Delayed
    (singleControlPenalty P Q R u) x p j hc2_ne
  simp only [zero_mul, add_zero] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  dsimp only [coreHamiltonianVal]
  rw [singleDosageHamiltonian_eq, singleDosageLagrangian_eq_add_penalty, singleDosageRHS_def]
  simp only [zero_mul, add_zero, add_assoc]

/-- **Canonical Co-State Partial-Derivative Identity (Single-Dosage, Zero-Delay $\tau_d = 0$).** -/
theorem hasDerivAt_singleDosageHamiltonian_zeroDelay_state (K : LepraReactionKinetics)
    (P Q R : ℝ) (x p : CompartmentVec) (u : SingleControlVec) (j : Fin 11)
    (hc2_ne : j = 1 → concAction x ≠ K.cMin) :
    HasDerivAt
      (fun s ↦ singleDosageHamiltonian K P Q R (concPlasma (updCoord x j s)) (updCoord x j s) p u)
      (-(singleDosageZeroDelayCostateRHS K x p).ofLp j) (x.ofLp j) := by
  have hd := hasDerivAt_coreHamiltonian_state K (u.ofLp 0 + u.ofLp 1 + u.ofLp 2) 1 0
    (singleControlPenalty P Q R u) x p j hc2_ne
  simp only [one_mul, zero_add] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  dsimp only [coreHamiltonianVal]
  rw [singleDosageHamiltonian_eq, singleDosageLagrangian_eq_add_penalty, singleDosageRHS_def]
  simp only [one_mul, zero_add, add_assoc]

/-- **Canonical Co-State Partial-Derivative Identity (Two-Dosage Delay Model).** -/
theorem hasDerivAt_delayDosageHamiltonian_state (K : LepraReactionKinetics)
    (P Q R c1DelBoth c1DelTox : ℝ) (x p : CompartmentVec)
    (uDelayed uNow : DelayControlVec) (j : Fin 11)
    (hc2_ne : j = 1 → concAction x ≠ K.cMin) :
    HasDerivAt
      (fun s ↦ delayDosageHamiltonian K P Q R c1DelBoth c1DelTox (updCoord x j s) p
        uDelayed uNow)
      (-(delayDosageInstantaneousCostateRHS K c1DelBoth c1DelTox x p).ofLp j) (x.ofLp j) := by
  have hd := hasDerivAt_coreHamiltonian_state K
    ((uDelayed.ofLp 0 + uDelayed.ofLp 1 + uDelayed.ofLp 2) +
      (uNow.ofLp 3 + uNow.ofLp 4 + uNow.ofLp 5))
    0 (c1DelBoth + c1DelTox)
    (P * (uDelayed.ofLp 0 ^ 2 + uNow.ofLp 3 ^ 2) +
      Q * (uDelayed.ofLp 1 ^ 2 + uNow.ofLp 4 ^ 2) +
      R * (uDelayed.ofLp 2 ^ 2 + uNow.ofLp 5 ^ 2))
    x p j hc2_ne
  simp only [zero_mul, add_zero] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  dsimp only [coreHamiltonianVal]
  rw [delayDosageHamiltonian_eq, delayDosageLagrangian_def, delayDosageRHS_def]
  simp only [zero_mul, add_zero]
  ring

private noncomputable def coreCostateLipConst (K : LepraReactionKinetics)
    (mInst B mT mEff : ℝ) : ℝ :=
  (|K.k12 + K.k1| + |K.k12 * (K.vPlasma / K.vAction)| + |mInst * K.totalToxicity| * B) +
  (|K.k2| + |K.eta * K.totalClearance| * B + |K.totalClearance| * B) +
  (2 * |K.beta| * B + |K.mu1| + |K.gamma| + |K.totalToxicity| * mT) +
  (|K.delta| + |K.mu1| + |K.eta * K.totalClearance| * mEff + |K.alpha| + |K.alphaIfn| +
    (|K.deltaTnfIfn| + |K.deltaIl12Ifn| + |K.deltaIl15Ifn| + |K.deltaIl17Ifn|) * B +
    (|K.betaTnf| + |K.betaIl12| + |K.betaIl15| + |K.betaIl17|) * B + |K.alphaIl10|) +
  (2 * |K.beta| * B + |K.yClear| + |K.mu2| + |K.totalClearance| * mEff) +
  (|K.muIfn| + (|K.betaTnf| + |K.betaIl12| + |K.betaIl15| + |K.betaIl17|) * B +
    |K.deltaIfnIl10|) +
  ((|K.deltaTnfIfn| + |K.deltaIl12Ifn| + |K.deltaIl15Ifn| + |K.deltaIl17Ifn|) * B +
    |K.muTnf| + |K.muIl10| + |K.muIl12| + |K.muIl15| + |K.muIl17|)

private lemma coreCostateLipConst_nonneg (K : LepraReactionKinetics) (mInst : ℝ)
    {B mT mEff : ℝ} (hB : 0 ≤ B) (hmT : 0 ≤ mT) (hmEff : 0 ≤ mEff) :
    0 ≤ coreCostateLipConst K mInst B mT mEff := by
  dsimp only [coreCostateLipConst]; positivity

private lemma coreCostateRHS_zero (K : LepraReactionKinetics) (mInst c1Tox : ℝ)
    (x : CompartmentVec) :
    coreCostateRHS K mInst c1Tox x 0 = coreCostateRHS K 0 0 0 0 := by
  ext k
  have hz (j : Fin 11) : (0 : CompartmentVec).ofLp j = 0 := rfl
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [coreCostateRHS_ofLp_0, coreCostateRHS_ofLp_0, hz, hz, hz]; ring
  · rw [coreCostateRHS_ofLp_1, coreCostateRHS_ofLp_1, hz, hz, hz]; ring
  · rw [coreCostateRHS_ofLp_2, coreCostateRHS_ofLp_2, hz, hz]; ring
  · rw [coreCostateRHS_ofLp_3, coreCostateRHS_ofLp_3, hz, hz, hz, hz, hz, hz, hz, hz]; ring
  · rw [coreCostateRHS_ofLp_4, coreCostateRHS_ofLp_4, hz, hz, hz]; ring
  · rw [coreCostateRHS_ofLp_5, coreCostateRHS_ofLp_5, hz, hz, hz, hz, hz, hz]; ring
  · rw [coreCostateRHS_ofLp_6, coreCostateRHS_ofLp_6, hz, hz]; ring
  · rw [coreCostateRHS_ofLp_7, coreCostateRHS_ofLp_7, hz]
  · rw [coreCostateRHS_ofLp_8, coreCostateRHS_ofLp_8, hz, hz]; ring
  · rw [coreCostateRHS_ofLp_9, coreCostateRHS_ofLp_9, hz, hz]; ring
  · rw [coreCostateRHS_ofLp_10, coreCostateRHS_ofLp_10, hz, hz]; ring

private lemma aestronglyMeasurable_coreCostateRHS (K : LepraReactionKinetics)
    (mInst : ℝ) {T : ℝ} {c1Tox : ℝ → ℝ}
    (hTox_m : AEStronglyMeasurable c1Tox (volume.restrict (Icc 0 T)))
    {x : ℝ → CompartmentVec} (hx_cont : ContinuousOn x (Icc 0 T)) (p : CompartmentVec) :
    AEStronglyMeasurable (fun t ↦ coreCostateRHS K mInst (c1Tox t) (x t) p)
      (volume.restrict (Icc 0 T)) := by
  let μ := volume.restrict (Icc 0 T)
  have hx_coord_m (k : Fin 11) : AEStronglyMeasurable (fun t ↦ (x t).ofLp k) μ :=
    ((PiLp.continuous_apply 2 _ k).comp_continuousOn hx_cont).aestronglyMeasurable
      measurableSet_Icc
  have hstep_m : AEStronglyMeasurable (fun t ↦ heavisideStep ((x t).ofLp 1 - K.cMin)) μ := by
    have hstep_meas : Measurable heavisideStep :=
      Measurable.ite measurableSet_Ioi measurable_const measurable_const
    exact hstep_meas.aestronglyMeasurable.comp_aemeasurable
      ((hx_coord_m 1).sub aestronglyMeasurable_const).aemeasurable
  have heff_m : AEStronglyMeasurable (fun t ↦ thresholdExcess ((x t).ofLp 1) K.cMin) μ :=
    (continuous_thresholdExcess K.cMin).comp_aestronglyMeasurable (hx_coord_m 1)
  refine aestronglyMeasurable_symm
    (F := fun t k ↦ (coreCostateRHS K mInst (c1Tox t) (x t) p).ofLp k) fun k ↦ ?_
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp_rw [coreCostateRHS_ofLp_0]
    exact aestronglyMeasurable_const.add
      (((hx_coord_m 2).const_mul (mInst * K.totalToxicity)).mul_const (p.ofLp 2))
  · simp_rw [coreCostateRHS_ofLp_1]
    exact (aestronglyMeasurable_const.add
      (((hstep_m.const_mul _).mul (hx_coord_m 3)).mul_const _)).add
      (((hstep_m.const_mul _).mul (hx_coord_m 4)).mul_const _)
  · simp_rw [coreCostateRHS_ofLp_2]
    exact ((((((hx_coord_m 4).const_mul K.beta).add aestronglyMeasurable_const).add
      aestronglyMeasurable_const).add (hTox_m.const_mul K.totalToxicity)).mul_const _).sub
      (((hx_coord_m 4).const_mul K.beta).mul_const _)
  · simp_rw [coreCostateRHS_ofLp_3]
    exact ((((((((((aestronglyMeasurable_const.add
      (heff_m.const_mul _)).mul_const (p.ofLp 3)).sub
      aestronglyMeasurable_const).sub aestronglyMeasurable_const).add
      ((((((hx_coord_m 6).const_mul _).add ((hx_coord_m 8).const_mul _)).add
        ((hx_coord_m 9).const_mul _)).add ((hx_coord_m 10).const_mul _)).mul_const
        (p.ofLp 5))).sub (((hx_coord_m 5).const_mul _).mul_const _)).sub
      aestronglyMeasurable_const).sub (((hx_coord_m 5).const_mul _).mul_const _)).sub
      (((hx_coord_m 5).const_mul _).mul_const _)).sub
      (((hx_coord_m 5).const_mul _).mul_const _)).sub aestronglyMeasurable_const
  · simp_rw [coreCostateRHS_ofLp_4]
    exact (((((hx_coord_m 2).const_mul K.beta).mul_const _).sub
      (((hx_coord_m 2).const_mul K.beta).mul_const _)).add
      ((aestronglyMeasurable_const.add (heff_m.const_mul _)).mul_const _)).sub
      aestronglyMeasurable_const
  · simp_rw [coreCostateRHS_ofLp_5]
    exact (((((aestronglyMeasurable_const.sub (((hx_coord_m 3).const_mul _).mul_const _)).add
      aestronglyMeasurable_const).sub (((hx_coord_m 3).const_mul _).mul_const _)).sub
      (((hx_coord_m 3).const_mul _).mul_const _)).sub
      (((hx_coord_m 3).const_mul _).mul_const _))
  · simp_rw [coreCostateRHS_ofLp_6]
    exact (((hx_coord_m 3).const_mul _).mul_const _).add aestronglyMeasurable_const
  · simp_rw [coreCostateRHS_ofLp_7]
    exact aestronglyMeasurable_const
  · simp_rw [coreCostateRHS_ofLp_8]
    exact (((hx_coord_m 3).const_mul _).mul_const _).add aestronglyMeasurable_const
  · simp_rw [coreCostateRHS_ofLp_9]
    exact (((hx_coord_m 3).const_mul _).mul_const _).add aestronglyMeasurable_const
  · simp_rw [coreCostateRHS_ofLp_10]
    exact (((hx_coord_m 3).const_mul _).mul_const _).add aestronglyMeasurable_const

private lemma norm_coreCostateRHS_sub_le (K : LepraReactionKinetics) (mInst c1Tox : ℝ)
    {B mT mEff : ℝ} {x : CompartmentVec} (hx : ‖x‖ ≤ B) (htox : |c1Tox| ≤ mT)
    (heff : |thresholdExcess (x.ofLp 1) K.cMin| ≤ mEff) (p q : CompartmentVec) :
    ‖coreCostateRHS K mInst c1Tox x p - coreCostateRHS K mInst c1Tox x q‖ ≤
      coreCostateLipConst K mInst B mT mEff * ‖p - q‖ := by
  have hB : 0 ≤ B := (norm_nonneg x).trans hx
  set r₁ := coreCostateRHS K mInst c1Tox x p
  set r₂ := coreCostateRHS K mInst c1Tox x q
  set d := p - q
  have hd (k : Fin 11) : |d.ofLp k| ≤ ‖d‖ := abs_ofLp_le_norm d k
  have hdf (k : Fin 11) : p.ofLp k - q.ofLp k = d.ofLp k := rfl
  have hxk (k : Fin 11) : |x.ofLp k| ≤ B := (abs_ofLp_le_norm x k).trans hx
  have hst_le : |heavisideStep (x.ofLp 1 - K.cMin)| ≤ 1 := by
    rw [heavisideStep_def]; split_ifs <;> norm_num
  have hsub_eq : r₁ - r₂ =
      (WithLp.equiv 2 (Fin 11 → ℝ)).symm fun k ↦ r₁.ofLp k - r₂.ofLp k := by ext k; rfl
  rw [hsub_eq]
  refine (norm_symm_le_sum _).trans ?_
  rw [sum_fin11]
  have b_lin2 (c1 c2 : ℝ) (i1 i2 : Fin 11) :
      |c1 * d.ofLp i1 + c2 * d.ofLp i2| ≤ (|c1| + |c2|) * ‖d‖ := by
    calc |c1 * d.ofLp i1 + c2 * d.ofLp i2|
        ≤ |c1| * |d.ofLp i1| + |c2| * |d.ofLp i2| :=
          (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ |c1| * ‖d‖ + |c2| * ‖d‖ := add_le_add
          (mul_le_mul_of_nonneg_left (hd i1) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hd i2) (abs_nonneg _))
      _ = (|c1| + |c2|) * ‖d‖ := by ring
  have tb (c : ℝ) (k : Fin 11) : |c * d.ofLp k| ≤ |c| * ‖d‖ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd k) (abs_nonneg _)
  have txb (c : ℝ) (ix ik : Fin 11) : |c * x.ofLp ix * d.ofLp ik| ≤ |c| * B * ‖d‖ := by
    rw [abs_mul, abs_mul]
    gcongr
    · exact hxk ix
    · exact hd ik
  have hk0 : |r₁.ofLp 0 - r₂.ofLp 0| ≤
      (|K.k12 + K.k1| + |K.k12 * (K.vPlasma / K.vAction)| +
        |mInst * K.totalToxicity| * B) * ‖d‖ := by
    have he0 : r₁.ofLp 0 - r₂.ofLp 0 =
        ((K.k12 + K.k1) * d.ofLp 0 + (-(K.k12 * (K.vPlasma / K.vAction))) * d.ofLp 1) +
          (mInst * K.totalToxicity * x.ofLp 2) * d.ofLp 2 := by
      dsimp only [r₁, r₂]
      rw [coreCostateRHS_ofLp_0, coreCostateRHS_ofLp_0, ← hdf 0, ← hdf 1, ← hdf 2]; ring
    rw [he0]
    have h12 := b_lin2 (K.k12 + K.k1) (-(K.k12 * (K.vPlasma / K.vAction))) 0 1
    rw [abs_neg] at h12
    have h3 := txb (mInst * K.totalToxicity) 2 2
    linarith [abs_add_le
      ((K.k12 + K.k1) * d.ofLp 0 + (-(K.k12 * (K.vPlasma / K.vAction))) * d.ofLp 1)
      ((mInst * K.totalToxicity * x.ofLp 2) * d.ofLp 2)]
  have hk1 : |r₁.ofLp 1 - r₂.ofLp 1| ≤
      (|K.k2| + |K.eta * K.totalClearance| * B + |K.totalClearance| * B) * ‖d‖ := by
    have he1 : r₁.ofLp 1 - r₂.ofLp 1 =
        K.k2 * d.ofLp 1 +
        ((K.eta * K.totalClearance) * heavisideStep (x.ofLp 1 - K.cMin) *
          x.ofLp 3 * d.ofLp 3 +
          K.totalClearance * heavisideStep (x.ofLp 1 - K.cMin) *
            x.ofLp 4 * d.ofLp 4) := by
      dsimp only [r₁, r₂]
      rw [coreCostateRHS_ofLp_1, coreCostateRHS_ofLp_1, ← hdf 1, ← hdf 3, ← hdf 4]; ring
    rw [he1]
    have p1 := tb K.k2 1
    have p2 : |(K.eta * K.totalClearance) * heavisideStep (x.ofLp 1 - K.cMin) *
        x.ofLp 3 * d.ofLp 3| ≤ |K.eta * K.totalClearance| * B * ‖d‖ := by
      rw [abs_mul, abs_mul, abs_mul]
      calc |K.eta * K.totalClearance| * |heavisideStep (x.ofLp 1 - K.cMin)| *
            |x.ofLp 3| * |d.ofLp 3|
          ≤ |K.eta * K.totalClearance| * 1 * B * ‖d‖ := by
            gcongr
            · exact hxk 3
            · exact hd 3
        _ = |K.eta * K.totalClearance| * B * ‖d‖ := by ring
    have p3 : |K.totalClearance * heavisideStep (x.ofLp 1 - K.cMin) *
        x.ofLp 4 * d.ofLp 4| ≤ |K.totalClearance| * B * ‖d‖ := by
      rw [abs_mul, abs_mul, abs_mul]
      calc |K.totalClearance| * |heavisideStep (x.ofLp 1 - K.cMin)| *
            |x.ofLp 4| * |d.ofLp 4|
          ≤ |K.totalClearance| * 1 * B * ‖d‖ := by
            gcongr
            · exact hxk 4
            · exact hd 4
        _ = |K.totalClearance| * B * ‖d‖ := by ring
    linarith [abs_add_le (K.k2 * d.ofLp 1)
      ((K.eta * K.totalClearance) * heavisideStep (x.ofLp 1 - K.cMin) *
        x.ofLp 3 * d.ofLp 3 +
        K.totalClearance * heavisideStep (x.ofLp 1 - K.cMin) * x.ofLp 4 * d.ofLp 4),
      abs_add_le
        ((K.eta * K.totalClearance) * heavisideStep (x.ofLp 1 - K.cMin) *
          x.ofLp 3 * d.ofLp 3)
        (K.totalClearance * heavisideStep (x.ofLp 1 - K.cMin) * x.ofLp 4 * d.ofLp 4)]
  have hk2 : |r₁.ofLp 2 - r₂.ofLp 2| ≤
      (2 * |K.beta| * B + |K.mu1| + |K.gamma| + |K.totalToxicity| * mT) * ‖d‖ := by
    have he2 : r₁.ofLp 2 - r₂.ofLp 2 =
        (K.beta * x.ofLp 4 + K.mu1 + K.gamma + K.totalToxicity * c1Tox) * d.ofLp 2 +
        (-(K.beta * x.ofLp 4)) * d.ofLp 3 := by
      dsimp only [r₁, r₂]
      rw [coreCostateRHS_ofLp_2, coreCostateRHS_ofLp_2, ← hdf 2, ← hdf 3]; ring
    rw [he2]
    have h12 := b_lin2 (K.beta * x.ofLp 4 + K.mu1 + K.gamma + K.totalToxicity * c1Tox)
      (-(K.beta * x.ofLp 4)) 2 3
    rw [abs_neg, abs_mul] at h12
    have hc_abs : |K.beta * x.ofLp 4 + K.mu1 + K.gamma + K.totalToxicity * c1Tox| ≤
        |K.beta| * B + |K.mu1| + |K.gamma| + |K.totalToxicity| * mT := by
      have s1 := abs_add_le (K.beta * x.ofLp 4 + K.mu1 + K.gamma) (K.totalToxicity * c1Tox)
      have s2 := abs_add_le (K.beta * x.ofLp 4 + K.mu1) K.gamma
      have s3 := abs_add_le (K.beta * x.ofLp 4) K.mu1
      rw [abs_mul] at s1 s3
      linarith [mul_le_mul_of_nonneg_left (hxk 4) (abs_nonneg K.beta),
        mul_le_mul_of_nonneg_left htox (abs_nonneg K.totalToxicity)]
    have hb_abs : |K.beta| * |x.ofLp 4| ≤ |K.beta| * B :=
      mul_le_mul_of_nonneg_left (hxk 4) (abs_nonneg _)
    exact h12.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hk3 : |r₁.ofLp 3 - r₂.ofLp 3| ≤
      (|K.delta| + |K.mu1| + |K.eta * K.totalClearance| * mEff + |K.alpha| + |K.alphaIfn| +
        (|K.deltaTnfIfn| + |K.deltaIl12Ifn| + |K.deltaIl15Ifn| + |K.deltaIl17Ifn|) * B +
        (|K.betaTnf| + |K.betaIl12| + |K.betaIl15| + |K.betaIl17|) * B +
        |K.alphaIl10|) * ‖d‖ := by
    have he3 : r₁.ofLp 3 - r₂.ofLp 3 =
        (K.delta + K.mu1 +
          (K.eta * K.totalClearance) * thresholdExcess (x.ofLp 1) K.cMin) * d.ofLp 3 +
        (-K.alpha * d.ofLp 4) + (-K.alphaIfn * d.ofLp 5) +
        (K.deltaTnfIfn * x.ofLp 6 + K.deltaIl12Ifn * x.ofLp 8 +
          K.deltaIl15Ifn * x.ofLp 9 + K.deltaIl17Ifn * x.ofLp 10) * d.ofLp 5 +
        (-K.betaTnf * x.ofLp 5 * d.ofLp 6) + (-K.alphaIl10 * d.ofLp 7) +
        (-K.betaIl12 * x.ofLp 5 * d.ofLp 8) + (-K.betaIl15 * x.ofLp 5 * d.ofLp 9) +
        (-K.betaIl17 * x.ofLp 5 * d.ofLp 10) := by
      dsimp only [r₁, r₂]
      rw [coreCostateRHS_ofLp_3, coreCostateRHS_ofLp_3, ← hdf 3, ← hdf 4, ← hdf 5, ← hdf 6,
        ← hdf 7, ← hdf 8, ← hdf 9, ← hdf 10]; ring
    rw [he3]
    have t1 : |(K.delta + K.mu1 +
        (K.eta * K.totalClearance) * thresholdExcess (x.ofLp 1) K.cMin) * d.ofLp 3| ≤
        (|K.delta| + |K.mu1| + |K.eta * K.totalClearance| * mEff) * ‖d‖ := by
      refine (tb _ 3).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have s1 := abs_add_le (K.delta + K.mu1)
        ((K.eta * K.totalClearance) * thresholdExcess (x.ofLp 1) K.cMin)
      have s2 := abs_add_le K.delta K.mu1
      rw [abs_mul] at s1
      linarith [mul_le_mul_of_nonneg_left heff (abs_nonneg (K.eta * K.totalClearance))]
    have t4 : |(K.deltaTnfIfn * x.ofLp 6 + K.deltaIl12Ifn * x.ofLp 8 +
        K.deltaIl15Ifn * x.ofLp 9 + K.deltaIl17Ifn * x.ofLp 10) * d.ofLp 5| ≤
        (|K.deltaTnfIfn| + |K.deltaIl12Ifn| + |K.deltaIl15Ifn| + |K.deltaIl17Ifn|) * B * ‖d‖ := by
      refine (tb _ 5).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have s1 := abs_add_le
        (K.deltaTnfIfn * x.ofLp 6 + K.deltaIl12Ifn * x.ofLp 8 + K.deltaIl15Ifn * x.ofLp 9)
        (K.deltaIl17Ifn * x.ofLp 10)
      have s2 := abs_add_le (K.deltaTnfIfn * x.ofLp 6 + K.deltaIl12Ifn * x.ofLp 8)
        (K.deltaIl15Ifn * x.ofLp 9)
      have s3 := abs_add_le (K.deltaTnfIfn * x.ofLp 6) (K.deltaIl12Ifn * x.ofLp 8)
      rw [abs_mul] at s1 s2; rw [abs_mul, abs_mul] at s3
      linarith [mul_le_mul_of_nonneg_left (hxk 6) (abs_nonneg K.deltaTnfIfn),
        mul_le_mul_of_nonneg_left (hxk 8) (abs_nonneg K.deltaIl12Ifn),
        mul_le_mul_of_nonneg_left (hxk 9) (abs_nonneg K.deltaIl15Ifn),
        mul_le_mul_of_nonneg_left (hxk 10) (abs_nonneg K.deltaIl17Ifn)]
    have t2 := tb (-K.alpha) 4; rw [abs_neg] at t2
    have t3 := tb (-K.alphaIfn) 5; rw [abs_neg] at t3
    have t5 := txb (-K.betaTnf) 5 6; rw [abs_neg] at t5
    have t6 := tb (-K.alphaIl10) 7; rw [abs_neg] at t6
    have t7 := txb (-K.betaIl12) 5 8; rw [abs_neg] at t7
    have t8 := txb (-K.betaIl15) 5 9; rw [abs_neg] at t8
    have t9 := txb (-K.betaIl17) 5 10; rw [abs_neg] at t9
    set u1 := (K.delta + K.mu1 +
      (K.eta * K.totalClearance) * thresholdExcess (x.ofLp 1) K.cMin) * d.ofLp 3
    set u2 := -K.alpha * d.ofLp 4
    set u3 := -K.alphaIfn * d.ofLp 5
    set u4 := (K.deltaTnfIfn * x.ofLp 6 + K.deltaIl12Ifn * x.ofLp 8 +
      K.deltaIl15Ifn * x.ofLp 9 + K.deltaIl17Ifn * x.ofLp 10) * d.ofLp 5
    set u5 := -K.betaTnf * x.ofLp 5 * d.ofLp 6
    set u6 := -K.alphaIl10 * d.ofLp 7
    set u7 := -K.betaIl12 * x.ofLp 5 * d.ofLp 8
    set u8 := -K.betaIl15 * x.ofLp 5 * d.ofLp 9
    set u9 := -K.betaIl17 * x.ofLp 5 * d.ofLp 10
    linarith [abs_add_le (u1 + u2 + u3 + u4 + u5 + u6 + u7 + u8) u9,
      abs_add_le (u1 + u2 + u3 + u4 + u5 + u6 + u7) u8,
      abs_add_le (u1 + u2 + u3 + u4 + u5 + u6) u7,
      abs_add_le (u1 + u2 + u3 + u4 + u5) u6,
      abs_add_le (u1 + u2 + u3 + u4) u5,
      abs_add_le (u1 + u2 + u3) u4,
      abs_add_le (u1 + u2) u3, abs_add_le u1 u2]
  have hk4 : |r₁.ofLp 4 - r₂.ofLp 4| ≤
      (2 * |K.beta| * B + |K.yClear| + |K.mu2| + |K.totalClearance| * mEff) * ‖d‖ := by
    have he4 : r₁.ofLp 4 - r₂.ofLp 4 =
        (K.beta * x.ofLp 2 * d.ofLp 2 + (-(K.beta * x.ofLp 2)) * d.ofLp 3) +
        (K.yClear + K.mu2 + K.totalClearance * thresholdExcess (x.ofLp 1) K.cMin) *
          d.ofLp 4 := by
      dsimp only [r₁, r₂]
      rw [coreCostateRHS_ofLp_4, coreCostateRHS_ofLp_4, ← hdf 2, ← hdf 3, ← hdf 4]; ring
    rw [he4]
    have h12 := b_lin2 (K.beta * x.ofLp 2) (-(K.beta * x.ofLp 2)) 2 3
    rw [abs_neg, abs_mul] at h12
    have hb2 : |K.beta| * |x.ofLp 2| ≤ |K.beta| * B :=
      mul_le_mul_of_nonneg_left (hxk 2) (abs_nonneg _)
    have h3 : |(K.yClear + K.mu2 +
        K.totalClearance * thresholdExcess (x.ofLp 1) K.cMin) * d.ofLp 4| ≤
        (|K.yClear| + |K.mu2| + |K.totalClearance| * mEff) * ‖d‖ := by
      refine (tb _ 4).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have s1 := abs_add_le (K.yClear + K.mu2)
        (K.totalClearance * thresholdExcess (x.ofLp 1) K.cMin)
      have s2 := abs_add_le K.yClear K.mu2
      rw [abs_mul] at s1
      linarith [mul_le_mul_of_nonneg_left heff (abs_nonneg K.totalClearance)]
    have h12' : |K.beta * x.ofLp 2 * d.ofLp 2 + (-(K.beta * x.ofLp 2)) * d.ofLp 3| ≤
        2 * |K.beta| * B * ‖d‖ :=
      h12.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    linarith [abs_add_le
      (K.beta * x.ofLp 2 * d.ofLp 2 + (-(K.beta * x.ofLp 2)) * d.ofLp 3)
      ((K.yClear + K.mu2 + K.totalClearance * thresholdExcess (x.ofLp 1) K.cMin) * d.ofLp 4)]
  have hk5 : |r₁.ofLp 5 - r₂.ofLp 5| ≤
      (|K.muIfn| + (|K.betaTnf| + |K.betaIl12| + |K.betaIl15| + |K.betaIl17|) * B +
        |K.deltaIfnIl10|) * ‖d‖ := by
    have he5 : r₁.ofLp 5 - r₂.ofLp 5 =
        K.muIfn * d.ofLp 5 + (-K.betaTnf * x.ofLp 3 * d.ofLp 6) +
        K.deltaIfnIl10 * d.ofLp 7 + (-K.betaIl12 * x.ofLp 3 * d.ofLp 8) +
        (-K.betaIl15 * x.ofLp 3 * d.ofLp 9) + (-K.betaIl17 * x.ofLp 3 * d.ofLp 10) := by
      dsimp only [r₁, r₂]
      rw [coreCostateRHS_ofLp_5, coreCostateRHS_ofLp_5, ← hdf 5, ← hdf 6, ← hdf 7, ← hdf 8,
        ← hdf 9, ← hdf 10]; ring
    rw [he5]
    have q1 := tb K.muIfn 5
    have q2 := txb (-K.betaTnf) 3 6; rw [abs_neg] at q2
    have q3 := tb K.deltaIfnIl10 7
    have q4 := txb (-K.betaIl12) 3 8; rw [abs_neg] at q4
    have q5 := txb (-K.betaIl15) 3 9; rw [abs_neg] at q5
    have q6 := txb (-K.betaIl17) 3 10; rw [abs_neg] at q6
    set v1 := K.muIfn * d.ofLp 5
    set v2 := -K.betaTnf * x.ofLp 3 * d.ofLp 6
    set v3 := K.deltaIfnIl10 * d.ofLp 7
    set v4 := -K.betaIl12 * x.ofLp 3 * d.ofLp 8
    set v5 := -K.betaIl15 * x.ofLp 3 * d.ofLp 9
    set v6 := -K.betaIl17 * x.ofLp 3 * d.ofLp 10
    linarith [abs_add_le (v1 + v2 + v3 + v4 + v5) v6,
      abs_add_le (v1 + v2 + v3 + v4) v5, abs_add_le (v1 + v2 + v3) v4,
      abs_add_le (v1 + v2) v3, abs_add_le v1 v2]
  have hk_cyt (c_del c_mu : ℝ) (idx : Fin 11) :
      |c_del * x.ofLp 3 * d.ofLp 5 + c_mu * d.ofLp idx| ≤ (|c_del| * B + |c_mu|) * ‖d‖ := by
    have p1 := txb c_del 3 5
    have p2 := tb c_mu idx
    linarith [abs_add_le (c_del * x.ofLp 3 * d.ofLp 5) (c_mu * d.ofLp idx)]
  have hk6 : |r₁.ofLp 6 - r₂.ofLp 6| ≤ (|K.deltaTnfIfn| * B + |K.muTnf|) * ‖d‖ := by
    have he : r₁.ofLp 6 - r₂.ofLp 6 = K.deltaTnfIfn * x.ofLp 3 * d.ofLp 5 + K.muTnf * d.ofLp 6 := by
      dsimp only [r₁, r₂]; rw [coreCostateRHS_ofLp_6, coreCostateRHS_ofLp_6, ← hdf 5, ← hdf 6]; ring
    rw [he]; exact hk_cyt _ _ 6
  have hk7 : |r₁.ofLp 7 - r₂.ofLp 7| ≤ |K.muIl10| * ‖d‖ := by
    have he : r₁.ofLp 7 - r₂.ofLp 7 = K.muIl10 * d.ofLp 7 := by
      dsimp only [r₁, r₂]; rw [coreCostateRHS_ofLp_7, coreCostateRHS_ofLp_7, ← hdf 7]; ring
    rw [he]; exact tb K.muIl10 7
  have hk8 : |r₁.ofLp 8 - r₂.ofLp 8| ≤ (|K.deltaIl12Ifn| * B + |K.muIl12|) * ‖d‖ := by
    have he : r₁.ofLp 8 - r₂.ofLp 8 =
        K.deltaIl12Ifn * x.ofLp 3 * d.ofLp 5 + K.muIl12 * d.ofLp 8 := by
      dsimp only [r₁, r₂]; rw [coreCostateRHS_ofLp_8, coreCostateRHS_ofLp_8, ← hdf 5, ← hdf 8]; ring
    rw [he]; exact hk_cyt _ _ 8
  have hk9 : |r₁.ofLp 9 - r₂.ofLp 9| ≤ (|K.deltaIl15Ifn| * B + |K.muIl15|) * ‖d‖ := by
    have he : r₁.ofLp 9 - r₂.ofLp 9 =
        K.deltaIl15Ifn * x.ofLp 3 * d.ofLp 5 + K.muIl15 * d.ofLp 9 := by
      dsimp only [r₁, r₂]; rw [coreCostateRHS_ofLp_9, coreCostateRHS_ofLp_9, ← hdf 5, ← hdf 9]; ring
    rw [he]; exact hk_cyt _ _ 9
  have hk10 : |r₁.ofLp 10 - r₂.ofLp 10| ≤ (|K.deltaIl17Ifn| * B + |K.muIl17|) * ‖d‖ := by
    have he : r₁.ofLp 10 - r₂.ofLp 10 =
        K.deltaIl17Ifn * x.ofLp 3 * d.ofLp 5 + K.muIl17 * d.ofLp 10 := by
      dsimp only [r₁, r₂]
      rw [coreCostateRHS_ofLp_10, coreCostateRHS_ofLp_10, ← hdf 5, ← hdf 10]; ring
    rw [he]; exact hk_cyt _ _ 10
  dsimp only [coreCostateLipConst]
  linarith

/-- **Global Backward Existence and Uniqueness for the 11-Compartment Co-State System.**
Along any continuous state trajectory `x` on `[0, T]` ($T \ge 0$) and bounded measurable effective
toxicity curve `c1Tox`, there exists a unique continuous (in fact, absolutely continuous) co-state
trajectory $\lambda : \mathbb{R} \to \text{CompartmentVec}$ on `[0, T]` satisfying the terminal
transversality condition $\lambda(T) = 0$ (`main.tex:450, 1384`) and the backward integral/a.e.
differential form of `coreCostateRHS`. -/
theorem existsUnique_coreCostate (K : LepraReactionKinetics) (mInst : ℝ) {T mTox : ℝ}
    (hT : 0 ≤ T) {c1Tox : ℝ → ℝ}
    (hTox_m : AEStronglyMeasurable c1Tox (volume.restrict (Icc 0 T)))
    (hTox_b : ∀ t ∈ Icc 0 T, |c1Tox t| ≤ mTox)
    {x : ℝ → CompartmentVec} (hx_cont : ContinuousOn x (Icc 0 T)) :
    ∃ p : ℝ → CompartmentVec,
      AbsolutelyContinuousOnInterval p 0 T ∧
      p T = 0 ∧
      (∀ t ∈ Icc 0 T, p t = -∫ s in t..T, coreCostateRHS K mInst (c1Tox s) (x s) (p s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt p (coreCostateRHS K mInst (c1Tox t) (x t) (p t)) t) ∧
      ∀ q : ℝ → CompartmentVec, ContinuousOn q (Icc 0 T) →
        (∀ t ∈ Icc 0 T, q t = -∫ s in t..T, coreCostateRHS K mInst (c1Tox s) (x s) (q s)) →
        EqOn q p (Icc 0 T) := by
  obtain ⟨M_x, hM_x⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  set B : ℝ := max M_x 0
  have hB : 0 ≤ B := le_max_right _ _
  have hx_B : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ B := fun t ht ↦ (hM_x t ht).trans (le_max_left _ _)
  set mT : ℝ := max mTox 0
  have hmT : 0 ≤ mT := le_max_right _ _
  set mEff : ℝ := B + |K.cMin|
  have hmEff : 0 ≤ mEff := by dsimp only [mEff]; positivity
  have heff_le : ∀ t ∈ Icc 0 T, |thresholdExcess ((x t).ofLp 1) K.cMin| ≤ mEff := fun t ht ↦ by
    rw [abs_of_nonneg (thresholdExcess_nonneg _ _), thresholdExcess_eq_max]
    have hc2 : |(x t).ofLp 1| ≤ B := (abs_ofLp_le_norm (x t) 1).trans (hx_B t ht)
    exact max_le (by linarith [le_abs_self ((x t).ofLp 1), neg_abs_le K.cMin]) (by positivity)
  set L_co := coreCostateLipConst K mInst B mT mEff
  have hL_co0 : 0 ≤ L_co := coreCostateLipConst_nonneg K mInst hB hmT hmEff
  have hCara : ODE.IsCaratheodoryLipschitzOn
      (fun t p ↦ coreCostateRHS K mInst (c1Tox t) (x t) p) 0 T (fun _ ↦ L_co) := by
    refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hL_co0,
      aestronglyMeasurable_coreCostateRHS K mInst hTox_m hx_cont, ?_, ?_⟩
    · refine (integrableOn_const (C := ‖coreCostateRHS K 0 0 0 0‖)
        (hs := measure_Icc_lt_top.ne)).mono'
        (aestronglyMeasurable_coreCostateRHS K mInst hTox_m hx_cont 0) ?_
      filter_upwards with t; rw [coreCostateRHS_zero]
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht p q
      exact norm_coreCostateRHS_sub_le K mInst (c1Tox t) (hx_B t ht)
        ((hTox_b t ht).trans (le_max_left _ _)) (heff_le t ht) p q
  refine ⟨hCara.backwardSol 0, hCara.absolutelyContinuousOnInterval_backwardSol 0,
    hCara.backwardSol_terminal 0,
    fun t ht ↦ by simpa only [zero_sub] using hCara.backwardSol_eq_sub_intervalIntegral 0 t ht,
    hCara.ae_hasDerivAt_backwardSol 0,
    fun q hqc hqs ↦ hCara.eqOn_backwardSol_of_eq_sub_intervalIntegral hqc
      fun t ht ↦ by simpa only [zero_sub] using hqs t ht⟩

end Papers.arxiv_2405_07183
