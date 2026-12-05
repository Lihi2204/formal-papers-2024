module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bahia Hadj Ali, Ania Adil, Fazia Bedouhene,
   "Modulating function-based fast convergent observer for the Coupled Tanks system",
   arXiv:2412.18471 (v1), https://arxiv.org/abs/2412.18471. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_18471.Preliminaries
public import Papers.arxiv_2412_18471.Transformation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Coupled Tanks Model, Activation Threshold, and Unknown-Nonlinearity Observer

This module formalizes the physical coupled-tanks dynamical model, second-order exponential
modulating transformation, determinant activation threshold, and unknown-nonlinearity observer from
Section 4 (`Example and Simulation study`) of Bahia Hadj Ali, Ania Adil, and Fazia Bedouhene,
*"Modulating function-based fast convergent observer for the Coupled Tanks system"*
(`arXiv:2412.18471v1`), under standard Lean axioms.

## Main declarations

* **Physical Coupled Tanks model**:
  `CoupledTanks`, `coupledTanksBenchmark`, `coupledTanksPhysicalDomain`,
  `coupledTanksPhi`, `coupledTanksDrift`, `coupledTanksInputCoeff`, `coupledTanksPhi_eq_affine`,
  `IsCoupledTanksTrajectory`, `IsCoupledTanksTrajectory.mem_physicalDomain`,
  `IsCoupledTanksTrajectory.isBrunovskySystemTrajectory`, `isCoupledTanksTrajectory_iff_coords`,
  and `isCoupledTanksTrajectory_iff_system`.
* **Second-order modulating function and sharp `det > 0.01` activation threshold**:
  `coupledTanksMu`, `coupledTanksMu_deriv1`, `coupledTanksMu_deriv2`,
  `isModulatingFunction_coupledTanksMu`, `det_modulatingMatrix_coupledTanksMu`,
  `coupledTanks_det_gt_iff`, and `coupledTanks_det_gt_of_ge_038014`.
* **Transformed dynamics and unknown-`φ` observer**:
  `coupledTanksTransformedState`, `hasDerivAt_coupledTanksTransformedState`,
  `hasDerivAt_coupledTanksTransformedState_of_gt`, `IsCoupledTanksObserver`,
  `coupledTanksEstimate`, `hasDerivWithinAt_coupledTanks_error`, and
  `hasDerivWithinAt_coupledTanks_error_lp`.

## Source correspondence

Corresponds to `moad.tex`, Section `\label{sec_sim}`:
* Coupled Tanks canonical model `\eqref{eq:sys coupled tanks}`: `CoupledTanks`,
  `coupledTanksPhysicalDomain`, `coupledTanksPhi`, `coupledTanksDrift`, `coupledTanksInputCoeff`,
  `IsCoupledTanksTrajectory`.
* Second-order modulating function $\mu(t) = (1 - e^{-t})^2$ and threshold
  $\det T_2(\mu(t)) > 0.01$: `coupledTanksMu`, `det_modulatingMatrix_coupledTanksMu`,
  `coupledTanks_det_gt_iff`, `coupledTanks_det_gt_of_ge_038014`.
* Transformed state $\xi = T_2(\mu)\cdot z$ and unknown-$\varphi$ observer:
  `coupledTanksTransformedState`, `hasDerivAt_coupledTanksTransformedState`,
  `IsCoupledTanksObserver`, `coupledTanksEstimate`, `hasDerivWithinAt_coupledTanks_error`.

## Formalization Notes note

In Section 4 of `arXiv:2412.18471v1`:
1. The stated condition $t_a > 0.38$ (and simulation setting $t_a = 0.38013$) is slightly below
   the exact threshold $-\ln(1 - 0.01^{1/4}) \approx 0.38013046$ for $\det T_2(\mu(t)) > 0.01$;
   `coupledTanks_det_gt_iff` characterizes the exact threshold and
   `coupledTanks_det_gt_of_ge_038014` certifies $t \ge 0.38014$.
2. The second row of the transformed system has $-\mu^{(2)}(t) y(t)$ rather than
   $+\mu^{(2)}(t) y(t)$, matching the observer equation; the shorthand $\varphi(\xi(t))$ in the
   displayed transformed equation stands for $\varphi(z(t), u(t))$.
-/

public section

open Filter Matrix Set
open scoped Matrix Topology

namespace Papers.arxiv_2412_18471

/-! ### Physical Coupled Tanks Model -/

section CoupledTanksModel

/-- Positive physical configuration of the two-tank coupled tanks apparatus: tank cross-sectional
areas `At1, At2`, orifice areas `Ao1, Ao2`, pump gain `Kp`, and gravitational acceleration `g`. -/
@[ext]
structure CoupledTanks where
  /-- Cross-sectional area of tank 1. -/
  At1 : ℝ
  /-- Cross-sectional area of tank 2. -/
  At2 : ℝ
  /-- Outflow orifice area of tank 1. -/
  Ao1 : ℝ
  /-- Outflow orifice area of tank 2. -/
  Ao2 : ℝ
  /-- Pump flow constant. -/
  Kp : ℝ
  /-- Gravitational acceleration. -/
  g : ℝ
  /-- Positivity of `At1`. -/
  At1_pos : 0 < At1
  /-- Positivity of `At2`. -/
  At2_pos : 0 < At2
  /-- Positivity of `Ao1`. -/
  Ao1_pos : 0 < Ao1
  /-- Positivity of `Ao2`. -/
  Ao2_pos : 0 < Ao2
  /-- Positivity of `Kp`. -/
  Kp_pos : 0 < Kp
  /-- Positivity of `g`. -/
  g_pos : 0 < g

/-- Standard physical benchmark coupled-tanks apparatus in cgs units
(`At1 = At2 = 15.5179`, `Ao1 = Ao2 = 0.1781`, `Kp = 3.3`, `g = 981`). -/
noncomputable def coupledTanksBenchmark : CoupledTanks where
  At1 := 155179 / 10000
  At2 := 155179 / 10000
  Ao1 := 1781 / 10000
  Ao2 := 1781 / 10000
  Kp := 33 / 10
  g := 981
  At1_pos := by norm_num
  At2_pos := by norm_num
  Ao1_pos := by norm_num
  Ao2_pos := by norm_num
  Kp_pos := by norm_num
  g_pos := by norm_num

/-- Tank 1 cross-sectional area for `coupledTanksBenchmark`. -/
@[simp, grind =]
theorem coupledTanksBenchmark_At1 : coupledTanksBenchmark.At1 = 155179 / 10000 := by rfl

/-- Tank 2 cross-sectional area for `coupledTanksBenchmark`. -/
@[simp, grind =]
theorem coupledTanksBenchmark_At2 : coupledTanksBenchmark.At2 = 155179 / 10000 := by rfl

/-- Tank 1 orifice area for `coupledTanksBenchmark`. -/
@[simp, grind =]
theorem coupledTanksBenchmark_Ao1 : coupledTanksBenchmark.Ao1 = 1781 / 10000 := by rfl

/-- Tank 2 orifice area for `coupledTanksBenchmark`. -/
@[simp, grind =]
theorem coupledTanksBenchmark_Ao2 : coupledTanksBenchmark.Ao2 = 1781 / 10000 := by rfl

/-- Pump gain constant for `coupledTanksBenchmark`. -/
@[simp, grind =]
theorem coupledTanksBenchmark_Kp : coupledTanksBenchmark.Kp = 33 / 10 := by rfl

/-- Gravitational acceleration for `coupledTanksBenchmark`. -/
@[simp, grind =]
theorem coupledTanksBenchmark_g : coupledTanksBenchmark.g = 981 := by rfl

/-- Physical operating domain where the tank water level `z 0` and orifice-flow denominator
`p.At2 * z 1 + p.Ao2 * √(2 * p.g * z 0)` are strictly positive. -/
def coupledTanksPhysicalDomain (p : CoupledTanks) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 0 < z 0 ∧ 0 < p.At2 * z 1 + p.Ao2 * Real.sqrt (2 * p.g * z 0)}

/-- Definitional unfolding of `coupledTanksPhysicalDomain`. -/
theorem coupledTanksPhysicalDomain_def (p : CoupledTanks) :
    coupledTanksPhysicalDomain p =
      {z | 0 < z 0 ∧ 0 < p.At2 * z 1 + p.Ao2 * Real.sqrt (2 * p.g * z 0)} := by rfl

/-- Membership characterization for `coupledTanksPhysicalDomain`. -/
@[simp, grind =]
theorem mem_coupledTanksPhysicalDomain_iff {p : CoupledTanks}
    {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ coupledTanksPhysicalDomain p ↔
      0 < z 0 ∧ 0 < p.At2 * z 1 + p.Ao2 * Real.sqrt (2 * p.g * z 0) := by rfl

/-- Strict positivity of `√(2 * p.g * z 0)` on `coupledTanksPhysicalDomain p`. -/
theorem coupledTanks_sqrt_pos {p : CoupledTanks} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ coupledTanksPhysicalDomain p) :
    0 < Real.sqrt (2 * p.g * z 0) :=
  Real.sqrt_pos.2 (mul_pos (mul_pos two_pos p.g_pos) (mem_coupledTanksPhysicalDomain_iff.1 hz).1)

/-- Nonvanishing of `√(2 * p.g * z 0)` on `coupledTanksPhysicalDomain p`. -/
theorem coupledTanks_sqrt_ne_zero {p : CoupledTanks} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ coupledTanksPhysicalDomain p) :
    Real.sqrt (2 * p.g * z 0) ≠ 0 :=
  (coupledTanks_sqrt_pos hz).ne'

/-- Strict positivity of the affine input denominator on `coupledTanksPhysicalDomain p`. -/
theorem coupledTanks_denom_pos {p : CoupledTanks} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ coupledTanksPhysicalDomain p) :
    0 < p.At2 * z 1 + p.Ao2 * Real.sqrt (2 * p.g * z 0) :=
  (mem_coupledTanksPhysicalDomain_iff.1 hz).2

/-- Nonvanishing of the affine input denominator on `coupledTanksPhysicalDomain p`. -/
theorem coupledTanks_denom_ne_zero {p : CoupledTanks} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ coupledTanksPhysicalDomain p) :
    p.At2 * z 1 + p.Ao2 * Real.sqrt (2 * p.g * z 0) ≠ 0 :=
  (coupledTanks_denom_pos hz).ne'

/-- Full nonlinear second-coordinate acceleration `φ(z, Vp)` of the coupled-tanks model in
observable canonical coordinates. -/
noncomputable def coupledTanksPhi (p : CoupledTanks) (z : EuclideanSpace ℝ (Fin 2))
    (Vp : ℝ) : ℝ :=
  -(p.Ao1 ^ 2 * p.g) / (p.At1 * p.At2) *
      (1 + p.Kp * Vp / (p.At2 * z 1 + p.Ao2 * Real.sqrt (2 * p.g * z 0))) -
    (p.Ao2 * p.g / p.At2) * (z 1 / Real.sqrt (2 * p.g * z 0))

/-- Definitional unfolding of `coupledTanksPhi`. -/
theorem coupledTanksPhi_def (p : CoupledTanks) (z : EuclideanSpace ℝ (Fin 2))
    (Vp : ℝ) :
    coupledTanksPhi p z Vp =
      -(p.Ao1 ^ 2 * p.g) / (p.At1 * p.At2) *
          (1 + p.Kp * Vp / (p.At2 * z 1 + p.Ao2 * Real.sqrt (2 * p.g * z 0))) -
        (p.Ao2 * p.g / p.At2) * (z 1 / Real.sqrt (2 * p.g * z 0)) := by rfl

/-- Evaluation lemma for `coupledTanksPhi`. -/
@[simp, grind =]
theorem coupledTanksPhi_apply (p : CoupledTanks) (z : EuclideanSpace ℝ (Fin 2))
    (Vp : ℝ) :
    coupledTanksPhi p z Vp =
      -(p.Ao1 ^ 2 * p.g) / (p.At1 * p.At2) *
          (1 + p.Kp * Vp / (p.At2 * z 1 + p.Ao2 * Real.sqrt (2 * p.g * z 0))) -
        (p.Ao2 * p.g / p.At2) * (z 1 / Real.sqrt (2 * p.g * z 0)) := by rfl

/-- State-dependent drift term `f(z)` in the input-affine decomposition of `coupledTanksPhi`. -/
noncomputable def coupledTanksDrift (p : CoupledTanks)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(p.Ao1 ^ 2 * p.g) / (p.At1 * p.At2) -
    (p.Ao2 * p.g / p.At2) * (z 1 / Real.sqrt (2 * p.g * z 0))

/-- Definitional unfolding of `coupledTanksDrift`. -/
theorem coupledTanksDrift_def (p : CoupledTanks) (z : EuclideanSpace ℝ (Fin 2)) :
    coupledTanksDrift p z =
      -(p.Ao1 ^ 2 * p.g) / (p.At1 * p.At2) -
        (p.Ao2 * p.g / p.At2) * (z 1 / Real.sqrt (2 * p.g * z 0)) := by rfl

/-- Evaluation lemma for `coupledTanksDrift`. -/
@[simp, grind =]
theorem coupledTanksDrift_apply (p : CoupledTanks) (z : EuclideanSpace ℝ (Fin 2)) :
    coupledTanksDrift p z =
      -(p.Ao1 ^ 2 * p.g) / (p.At1 * p.At2) -
        (p.Ao2 * p.g / p.At2) * (z 1 / Real.sqrt (2 * p.g * z 0)) := by rfl

/-- State-dependent input coefficient `g(z)` in the input-affine decomposition of
`coupledTanksPhi`. -/
noncomputable def coupledTanksInputCoeff (p : CoupledTanks)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(p.Ao1 ^ 2 * p.g * p.Kp) /
    (p.At1 * p.At2 * (p.At2 * z 1 + p.Ao2 * Real.sqrt (2 * p.g * z 0)))

/-- Definitional unfolding of `coupledTanksInputCoeff`. -/
theorem coupledTanksInputCoeff_def (p : CoupledTanks) (z : EuclideanSpace ℝ (Fin 2)) :
    coupledTanksInputCoeff p z =
      -(p.Ao1 ^ 2 * p.g * p.Kp) /
        (p.At1 * p.At2 * (p.At2 * z 1 + p.Ao2 * Real.sqrt (2 * p.g * z 0))) := by rfl

/-- Evaluation lemma for `coupledTanksInputCoeff`. -/
@[simp, grind =]
theorem coupledTanksInputCoeff_apply (p : CoupledTanks) (z : EuclideanSpace ℝ (Fin 2)) :
    coupledTanksInputCoeff p z =
      -(p.Ao1 ^ 2 * p.g * p.Kp) /
        (p.At1 * p.At2 * (p.At2 * z 1 + p.Ao2 * Real.sqrt (2 * p.g * z 0))) := by rfl

/-- On the physical domain, `coupledTanksInputCoeff p z` is strictly negative (hence nonzero). -/
theorem coupledTanksInputCoeff_neg_of_mem_domain {p : CoupledTanks}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ coupledTanksPhysicalDomain p) :
    coupledTanksInputCoeff p z < 0 := by
  rw [coupledTanksInputCoeff_apply]
  have hnum : 0 < p.Ao1 ^ 2 * p.g * p.Kp :=
    mul_pos (mul_pos (sq_pos_of_pos p.Ao1_pos) p.g_pos) p.Kp_pos
  have hden : 0 < p.At1 * p.At2 * (p.At2 * z 1 + p.Ao2 * Real.sqrt (2 * p.g * z 0)) :=
    mul_pos (mul_pos p.At1_pos p.At2_pos) (coupledTanks_denom_pos hz)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) hden

/-- Input-affine decomposition `coupledTanksPhi p z Vp = f(z) + g(z) * Vp`; on
`coupledTanksPhysicalDomain p`, all square-root radicands and denominators are strictly
positive. -/
theorem coupledTanksPhi_eq_affine (p : CoupledTanks) (z : EuclideanSpace ℝ (Fin 2))
    (Vp : ℝ) :
    coupledTanksPhi p z Vp = coupledTanksDrift p z + coupledTanksInputCoeff p z * Vp := by
  rw [coupledTanksPhi_apply, coupledTanksDrift_apply, coupledTanksInputCoeff_apply]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- A physical trajectory of the coupled-tanks canonical ODE on `[t₀, ∞)`, staying inside
`coupledTanksPhysicalDomain p` (so all square-root radicands and denominators in `coupledTanksPhi`
are strictly positive) and satisfying the input-affine Brunovsky ODE. -/
def IsCoupledTanksTrajectory (p : CoupledTanks) (t₀ : ℝ) (Vp : ℝ → ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ t ≥ t₀, z t ∈ coupledTanksPhysicalDomain p) ∧
    IsBrunovskySystemTrajectory 2 t₀ (coupledTanksDrift p) (coupledTanksInputCoeff p) Vp z

/-- Definitional unfolding of `IsCoupledTanksTrajectory`. -/
theorem isCoupledTanksTrajectory_def (p : CoupledTanks) (t₀ : ℝ) (Vp : ℝ → ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsCoupledTanksTrajectory p t₀ Vp z =
      ((∀ t ≥ t₀, z t ∈ coupledTanksPhysicalDomain p) ∧
        IsBrunovskySystemTrajectory 2 t₀ (coupledTanksDrift p)
          (coupledTanksInputCoeff p) Vp z) := by
  rfl

/-- Characterization of `IsCoupledTanksTrajectory`. -/
@[simp, grind =]
theorem isCoupledTanksTrajectory_iff (p : CoupledTanks) (t₀ : ℝ) (Vp : ℝ → ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsCoupledTanksTrajectory p t₀ Vp z ↔
      (∀ t ≥ t₀, z t ∈ coupledTanksPhysicalDomain p) ∧
        IsBrunovskySystemTrajectory 2 t₀ (coupledTanksDrift p)
          (coupledTanksInputCoeff p) Vp z := by
  rfl

/-- Extracting physical-domain membership at `t ≥ t₀` from `IsCoupledTanksTrajectory`. -/
theorem IsCoupledTanksTrajectory.mem_physicalDomain {p : CoupledTanks} {t₀ : ℝ}
    {Vp : ℝ → ℝ} {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : IsCoupledTanksTrajectory p t₀ Vp z) {t : ℝ} (ht : t₀ ≤ t) :
    z t ∈ coupledTanksPhysicalDomain p :=
  (isCoupledTanksTrajectory_iff p t₀ Vp z |>.1 hz).1 t ht

/-- Extracting the underlying `IsBrunovskySystemTrajectory` from `IsCoupledTanksTrajectory`. -/
theorem IsCoupledTanksTrajectory.isBrunovskySystemTrajectory {p : CoupledTanks} {t₀ : ℝ}
    {Vp : ℝ → ℝ} {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : IsCoupledTanksTrajectory p t₀ Vp z) :
    IsBrunovskySystemTrajectory 2 t₀ (coupledTanksDrift p) (coupledTanksInputCoeff p) Vp z :=
  (isCoupledTanksTrajectory_iff p t₀ Vp z |>.1 hz).2

/-- Extracting the vector derivative identity at `t ≥ t₀` from `IsCoupledTanksTrajectory`. -/
theorem IsCoupledTanksTrajectory.hasDerivAt {p : CoupledTanks} {t₀ : ℝ}
    {Vp : ℝ → ℝ} {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : IsCoupledTanksTrajectory p t₀ Vp z) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivAt (fun s ↦ (z s).ofLp)
      (brunovskyA 2 *ᵥ (z t).ofLp +
        psiVec 2 (coupledTanksDrift p) (coupledTanksInputCoeff p) (z t) (Vp t)) t :=
  hz.isBrunovskySystemTrajectory.hasDerivAt ht

/-- Coordinate characterization of `IsCoupledTanksTrajectory` for arbitrary `t₀`:
`z(t) ∈ coupledTanksPhysicalDomain p`, `ż₁ = z₂`, and `ż₂ = φ(z, Vp)` for all `t ≥ t₀`. -/
theorem isCoupledTanksTrajectory_iff_coords (p : CoupledTanks) (t₀ : ℝ) (Vp : ℝ → ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsCoupledTanksTrajectory p t₀ Vp z ↔
      (∀ t ≥ t₀, z t ∈ coupledTanksPhysicalDomain p) ∧
        ∀ t ≥ t₀, HasDerivAt (fun s ↦ z s 0) (z t 1) t ∧
          HasDerivAt (fun s ↦ z s 1) (coupledTanksPhi p (z t) (Vp t)) t := by
  rw [isCoupledTanksTrajectory_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [isBrunovskySystemTrajectory_iff]
  constructor
  · intro hz t ht
    have h := isBrunovskySystemTrajectory_iff.2 hz
    refine ⟨?_, ?_⟩
    · simpa using h.hasDerivAt_castSucc ht 0
    · have h1 := h.hasDerivAt_last (d := 1) ht
      rw [coupledTanksPhi_eq_affine]
      simpa [Fin.last] using h1
  · intro h t ht
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h0 := (h t ht).1
      have hrhs : (brunovskyA 2 *ᵥ (z t).ofLp +
          psiVec 2 (coupledTanksDrift p) (coupledTanksInputCoeff p) (z t) (Vp t)) 0 =
          z t 1 := by
        have hA := brunovskyA_mulVec_castSucc (d := 1) (z t).ofLp 0
        have hP := psiVec_castSucc (d := 1) (coupledTanksDrift p) (coupledTanksInputCoeff p)
          (z t) (Vp t) 0
        change (brunovskyA 2 *ᵥ (z t).ofLp) (0 : Fin 1).castSucc +
            psiVec 2 (coupledTanksDrift p) (coupledTanksInputCoeff p) (z t) (Vp t)
              (0 : Fin 1).castSucc = z t 1
        rw [hA, hP, add_zero]
        rfl
      change HasDerivAt (fun s ↦ z s 0)
        ((brunovskyA 2 *ᵥ (z t).ofLp +
          psiVec 2 (coupledTanksDrift p) (coupledTanksInputCoeff p) (z t) (Vp t)) 0) t
      rw [hrhs]
      exact h0
    · have h1 := (h t ht).2
      have hrhs : (brunovskyA 2 *ᵥ (z t).ofLp +
          psiVec 2 (coupledTanksDrift p) (coupledTanksInputCoeff p) (z t) (Vp t)) 1 =
          coupledTanksPhi p (z t) (Vp t) := by
        have hA := brunovskyA_mulVec_last (d := 1) (z t).ofLp
        have hP := psiVec_last (d := 1) (coupledTanksDrift p) (coupledTanksInputCoeff p)
          (z t) (Vp t)
        change (brunovskyA 2 *ᵥ (z t).ofLp) (Fin.last 1) +
            psiVec 2 (coupledTanksDrift p) (coupledTanksInputCoeff p) (z t) (Vp t)
              (Fin.last 1) = coupledTanksPhi p (z t) (Vp t)
        rw [hA, hP, zero_add, coupledTanksPhi_eq_affine]
      change HasDerivAt (fun s ↦ z s 1)
        ((brunovskyA 2 *ᵥ (z t).ofLp +
          psiVec 2 (coupledTanksDrift p) (coupledTanksInputCoeff p) (z t) (Vp t)) 1) t
      rw [hrhs]
      exact h1

/-- Equivalence between `IsCoupledTanksTrajectory p 0 Vp z` and physical-domain membership together
with the componentwise coupled-tanks ODE `ż₁ = z₂`, `ż₂ = coupledTanksPhi p z Vp` for `t ≥ 0`. -/
theorem isCoupledTanksTrajectory_iff_system (p : CoupledTanks) (Vp : ℝ → ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsCoupledTanksTrajectory p 0 Vp z ↔
      (∀ t ≥ 0, z t ∈ coupledTanksPhysicalDomain p) ∧
        ∀ t ≥ 0, HasDerivAt (fun s ↦ z s 0) (z t 1) t ∧
          HasDerivAt (fun s ↦ z s 1) (coupledTanksPhi p (z t) (Vp t)) t :=
  isCoupledTanksTrajectory_iff_coords p 0 Vp z

end CoupledTanksModel

/-! ### Second-Order Modulating Function and Sharp Activation Threshold -/

section ModulatingFunctionTwo

/-- The second-order exponential modulating function `μ(t) = (1 - exp(-t)) ^ 2` starting at
`t₀ = 0`. -/
noncomputable def coupledTanksMu : ℝ → ℝ :=
  expModulating 2 0

/-- Definitional unfolding of `coupledTanksMu`. -/
theorem coupledTanksMu_def : coupledTanksMu = expModulating 2 0 := by rfl

/-- Pointwise evaluation `coupledTanksMu t = (1 - Real.exp (-t)) ^ 2`. -/
@[simp, grind =]
theorem coupledTanksMu_apply (t : ℝ) : coupledTanksMu t = (1 - Real.exp (-t)) ^ 2 := by
  simp [coupledTanksMu_def, expModulating_apply]

/-- Initial vanishing `coupledTanksMu 0 = 0`. -/
theorem coupledTanksMu_zero : coupledTanksMu 0 = 0 := by
  simp

/-- Positivity of `coupledTanksMu t` for `t > 0`. -/
theorem coupledTanksMu_pos {t : ℝ} (ht : 0 < t) : 0 < coupledTanksMu t := by
  rw [coupledTanksMu_def]
  exact expModulating_pos_of_gt 2 ht

/-- Nonvanishing of `coupledTanksMu t` for `t > 0`. -/
theorem coupledTanksMu_ne_zero {t : ℝ} (ht : 0 < t) : coupledTanksMu t ≠ 0 :=
  (coupledTanksMu_pos ht).ne'

/-- Nonnegativity of `coupledTanksMu t` for `t ≥ 0`. -/
theorem coupledTanksMu_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ coupledTanksMu t := by
  rw [coupledTanksMu_def]
  exact expModulating_nonneg 2 ht

/-- Upper bound `coupledTanksMu t ≤ 1` for `t ≥ 0`. -/
theorem coupledTanksMu_le_one {t : ℝ} (ht : 0 ≤ t) : coupledTanksMu t ≤ 1 := by
  rw [coupledTanksMu_def]
  exact expModulating_le_one 2 ht

/-- Absolute bound `|coupledTanksMu t| ≤ 1` for `t ≥ 0`. -/
theorem abs_coupledTanksMu_le_one {t : ℝ} (ht : 0 ≤ t) : |coupledTanksMu t| ≤ 1 := by
  rw [coupledTanksMu_def]
  exact abs_expModulating_le_one 2 ht

/-- Monotonicity of `coupledTanksMu` on `[0, ∞)`. -/
theorem coupledTanksMu_le_of_le {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    coupledTanksMu t₁ ≤ coupledTanksMu t₂ := by
  rw [coupledTanksMu_apply, coupledTanksMu_apply]
  have h1 : Real.exp (-t₂) ≤ Real.exp (-t₁) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-t₁) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  exact pow_le_pow_left₀ (sub_nonneg.2 h2) (by linarith) 2

/-- Closed form for the first derivative `μ'(t) = 2 e^{-t} (1 - e^{-t})`. -/
theorem coupledTanksMu_deriv1 (t : ℝ) :
    iteratedDeriv 1 coupledTanksMu t = 2 * Real.exp (-t) * (1 - Real.exp (-t)) := by
  rw [coupledTanksMu_def, iteratedDeriv_expModulating_eq_sum 2 1 0 t, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hexp2 : Real.exp (-(2 * t)) = Real.exp (-t) ^ 2 := by
    rw [show -(2 * t) = -t + -t by ring, Real.exp_add, sq]
  norm_num [Nat.choose]
  rw [hexp2]
  ring

/-- Closed form for the second derivative `μ''(t) = 2 e^{-t} (2 e^{-t} - 1)`. -/
theorem coupledTanksMu_deriv2 (t : ℝ) :
    iteratedDeriv 2 coupledTanksMu t = 2 * Real.exp (-t) * (2 * Real.exp (-t) - 1) := by
  rw [coupledTanksMu_def, iteratedDeriv_expModulating_eq_sum 2 2 0 t, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hexp2 : Real.exp (-(2 * t)) = Real.exp (-t) ^ 2 := by
    rw [show -(2 * t) = -t + -t by ring, Real.exp_add, sq]
  norm_num [Nat.choose]
  rw [hexp2]
  ring

/-- Initial vanishing of the first derivative of `coupledTanksMu` at `t = 0`. -/
theorem coupledTanksMu_deriv1_zero : iteratedDeriv 1 coupledTanksMu 0 = 0 := by
  rw [coupledTanksMu_deriv1]
  simp

/-- Global `C^∞` smoothness of `coupledTanksMu`. -/
theorem contDiff_coupledTanksMu : ContDiff ℝ ⊤ coupledTanksMu := by
  rw [coupledTanksMu_def]
  exact contDiff_expModulating 2 0

/-- Derivative step relation `HasDerivAt` for every iterated derivative of `coupledTanksMu`. -/
theorem hasDerivAt_iteratedDeriv_coupledTanksMu (k : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv k coupledTanksMu) (iteratedDeriv (k + 1) coupledTanksMu t) t := by
  have hdiff : DifferentiableAt ℝ (iteratedDeriv k coupledTanksMu) t :=
    (contDiff_coupledTanksMu.differentiable_iteratedDeriv k (by simp)).differentiableAt
  rw [iteratedDeriv_succ]
  exact hdiff.hasDerivAt

/-- Agreement of `iteratedDerivWithin` on `[0, ∞)` with `iteratedDeriv` for `coupledTanksMu`. -/
theorem iteratedDerivWithin_coupledTanksMu_eq {j : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    iteratedDerivWithin j coupledTanksMu (Set.Ici 0) t = iteratedDeriv j coupledTanksMu t :=
  iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
    (contDiff_coupledTanksMu.contDiffAt.of_le le_top) ht

/-- `coupledTanksMu` is a valid second-order modulating function on `[0, ∞)` with tight derivative
bounds `expModulatingTightBound 2`. -/
theorem isModulatingFunction_coupledTanksMu :
    IsModulatingFunction 2 0 coupledTanksMu (expModulatingTightBound 2) := by
  rw [coupledTanksMu_def]
  exact isModulatingFunction_expModulating_tight (by omega : 1 ≤ 2) 0

/-- Determinant of the `2 × 2` modulating transformation matrix `T₂(μ(t))` equals
`(1 - e^{-t}) ^ 4`. -/
theorem det_modulatingMatrix_coupledTanksMu (t : ℝ) :
    (modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t)).det =
      (1 - Real.exp (-t)) ^ 4 := by
  rw [det_modulatingMatrix_two, iteratedDeriv_zero, coupledTanksMu_apply]
  ring

/-- Invertibility of `T₂(μ(t))` for every `t > 0`. -/
theorem isUnit_modulatingMatrix_coupledTanksMu {t : ℝ} (ht : 0 < t) :
    IsUnit (modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t)) := by
  rw [isUnit_modulatingMatrix_iff (by omega : 1 ≤ 2), iteratedDeriv_zero]
  exact coupledTanksMu_ne_zero ht

/-- Sharp activation-time characterization for `det T₂(μ(t)) > 0.01` on `t ≥ 0`:
`(1 / 100) < det T₂(μ(t))` if and only if `-log(1 - (1 / 100) ^ (1 / 4)) < t`. -/
theorem coupledTanks_det_gt_iff {t : ℝ} (ht : 0 ≤ t) :
    (1 / 100 : ℝ) < (modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t)).det ↔
      -Real.log (1 - (1 / 100 : ℝ) ^ (1 / 4 : ℝ)) < t := by
  rw [det_modulatingMatrix_coupledTanksMu]
  set r : ℝ := (1 / 100 : ℝ) ^ (1 / 4 : ℝ)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr_lt_one : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hr_pow : r ^ 4 = (1 / 100 : ℝ) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsub_nonneg : 0 ≤ 1 - Real.exp (-t) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hc_pos : 0 < 1 - r := sub_pos.2 hr_lt_one
  calc
    (1 / 100 : ℝ) < (1 - Real.exp (-t)) ^ 4
        ↔ r ^ 4 < (1 - Real.exp (-t)) ^ 4 := by rw [hr_pow]
    _ ↔ r < 1 - Real.exp (-t) := by
        constructor
        · intro h
          by_contra hle
          push Not at hle
          exact absurd (pow_le_pow_left₀ hsub_nonneg hle 4) h.not_ge
        · intro h
          exact pow_lt_pow_left₀ h hr_nonneg (by norm_num)
    _ ↔ Real.exp (-t) < 1 - r := by constructor <;> intro h <;> linarith
    _ ↔ Real.exp (-t) < Real.exp (Real.log (1 - r)) := by rw [Real.exp_log hc_pos]
    _ ↔ -t < Real.log (1 - r) := Real.exp_lt_exp
    _ ↔ -Real.log (1 - r) < t := by constructor <;> intro h <;> linarith

/-- Numerical bound showing `-log(1 - (1 / 100) ^ (1 / 4)) < 0.38014` via the 6-term Taylor
remainder `Real.exp_bound`. -/
theorem neg_log_one_sub_rpow_lt_038014 :
    -Real.log (1 - (1 / 100 : ℝ) ^ (1 / 4 : ℝ)) < 38014 / 100000 := by
  set x : ℝ := -38014 / 100000
  have hx_abs : |x| ≤ 1 := by
    dsimp [x]
    norm_num
  have hexp_b := Real.exp_bound hx_abs (n := 6) (by decide)
  have hexp_upper : Real.exp x ≤
      (∑ m ∈ Finset.range 6, x ^ m / m.factorial) +
        |x| ^ 6 * ((7 : ℝ) / ((6 : ℕ).factorial * 6)) := by
    have hsub := (abs_sub_le_iff.1 hexp_b).1
    linarith
  have hexp_num : Real.exp (-38014 / 100000) < 683772 / 1000000 := by
    refine lt_of_le_of_lt hexp_upper ?_
    dsimp [x]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
  set r : ℝ := (1 / 100 : ℝ) ^ (1 / 4 : ℝ)
  have hr_pow : r ^ 4 = (1 / 100 : ℝ) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hr_lt : r < 316228 / 1000000 := by
    by_contra hle
    push Not at hle
    have hpow : (316228 / 1000000 : ℝ) ^ 4 ≤ r ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hle 4
    rw [hr_pow] at hpow
    norm_num at hpow
  have hc_pos : 0 < 1 - r := by linarith
  have hexp_lt_c : Real.exp (-38014 / 100000) < 1 - r := by linarith
  have hlog : -38014 / 100000 < Real.log (1 - r) := by
    rw [← Real.exp_lt_exp, Real.exp_log hc_pos]
    exact hexp_lt_c
  linarith

/-- Sufficient activation threshold `t ≥ 0.38014` guarantees `det T₂(μ(t)) > 0.01`. -/
theorem coupledTanks_det_gt_of_ge_038014 {t : ℝ} (ht : 38014 / 100000 ≤ t) :
    (1 / 100 : ℝ) < (modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t)).det :=
  (coupledTanks_det_gt_iff (by linarith)).2 (lt_of_lt_of_le neg_log_one_sub_rpow_lt_038014 ht)

end ModulatingFunctionTwo

/-! ### Transformed Coupled Tanks Dynamics and Unknown-`φ` Observer -/

section TransformedDynamicsAndObserver

/-- Transformed coupled-tanks state `ξ(t) = T₂(μ(t)) z(t)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def coupledTanksTransformedState (z : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t) *ᵥ (z t).ofLp)

/-- Definitional unfolding of `coupledTanksTransformedState`. -/
theorem coupledTanksTransformedState_def (z : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    coupledTanksTransformedState z t =
      WithLp.toLp 2 (modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t) *ᵥ
        (z t).ofLp) := by rfl

/-- Evaluation lemma for `coupledTanksTransformedState`. -/
@[simp, grind =]
theorem coupledTanksTransformedState_apply (z : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    coupledTanksTransformedState z t =
      WithLp.toLp 2 (modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t) *ᵥ
        (z t).ofLp) := by rfl

/-- Underlying coordinate vector of `coupledTanksTransformedState`. -/
theorem coupledTanksTransformedState_ofLp (z : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (coupledTanksTransformedState z t).ofLp =
      modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t) *ᵥ (z t).ofLp := by rfl

/-- At initial time `t = 0`, the transformed state vanishes identically: `ξ(0) = 0`. -/
theorem coupledTanksTransformedState_zero_time (z : ℝ → EuclideanSpace ℝ (Fin 2)) :
    coupledTanksTransformedState z 0 = 0 := by
  ext i
  have hm : modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu 0) = 0 := by
    apply modulatingMatrix_eq_zero_of_forall_lt
    intro k hk
    rw [coupledTanksMu_def]
    exact iteratedDeriv_expModulating_eq_zero_of_lt hk 0
  simp [coupledTanksTransformedState_apply, hm]

/-- First coordinate identity `ξ₁(t) = μ(t) y(t)` for every `t : ℝ`. -/
theorem coupledTanksTransformedState_coord_zero (z : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    coupledTanksTransformedState z t 0 = coupledTanksMu t * outputOf z t := by
  rw [coupledTanksTransformedState_apply]
  change (modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t) *ᵥ (z t).ofLp)
      ⟨0, by omega⟩ = coupledTanksMu t * outputOf z t
  rw [modulatingMatrix_mulVec_zero (by omega : 1 ≤ 2), iteratedDeriv_zero, outputOf_succ]
  rfl

/-- For `t ≥ 0`, `coupledTanksTransformedState` agrees with the `iteratedDerivWithin`
modulating-matrix transformation on `[0, ∞)`. -/
theorem coupledTanksTransformedState_eq_iteratedDerivWithin
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    (coupledTanksTransformedState z t).ofLp =
      modulatingMatrix 2 (fun k ↦ iteratedDerivWithin k coupledTanksMu (Set.Ici 0) t) *ᵥ
        (z t).ofLp := by
  rw [coupledTanksTransformedState_ofLp]
  congr 2
  ext k
  exact (iteratedDerivWithin_coupledTanksMu_eq ht).symm

private lemma coupledTanks_transformed_rhs_eq (p : CoupledTanks) (Vp : ℝ → ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    modulatingMatrix 2 (fun k ↦ iteratedDeriv (k + 1) coupledTanksMu t) *ᵥ (z t).ofLp +
      modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t) *ᵥ
        (brunovskyA 2 *ᵥ (z t).ofLp +
          psiVec 2 (coupledTanksDrift p) (coupledTanksInputCoeff p) (z t) (Vp t)) =
      ![coupledTanksTransformedState z t 1 +
          2 * iteratedDeriv 1 coupledTanksMu t * outputOf z t,
        coupledTanksMu t * coupledTanksPhi p (z t) (Vp t) -
          iteratedDeriv 2 coupledTanksMu t * outputOf z t] := by
  set w := brunovskyA 2 *ᵥ (z t).ofLp +
    psiVec 2 (coupledTanksDrift p) (coupledTanksInputCoeff p) (z t) (Vp t)
  have h1 : w 0 = z t 1 := by
    have hA := brunovskyA_mulVec_castSucc (d := 1) (z t).ofLp 0
    have hP := psiVec_castSucc (d := 1) (coupledTanksDrift p) (coupledTanksInputCoeff p)
      (z t) (Vp t) 0
    change (brunovskyA 2 *ᵥ (z t).ofLp) (0 : Fin 1).castSucc +
        psiVec 2 (coupledTanksDrift p) (coupledTanksInputCoeff p) (z t) (Vp t)
          (0 : Fin 1).castSucc = z t 1
    rw [hA, hP, add_zero]
    rfl
  have h2 : w 1 = coupledTanksPhi p (z t) (Vp t) := by
    have hA := brunovskyA_mulVec_last (d := 1) (z t).ofLp
    have hP := psiVec_last (d := 1) (coupledTanksDrift p) (coupledTanksInputCoeff p) (z t) (Vp t)
    change (brunovskyA 2 *ᵥ (z t).ofLp) (Fin.last 1) +
        psiVec 2 (coupledTanksDrift p) (coupledTanksInputCoeff p) (z t) (Vp t)
          (Fin.last 1) = coupledTanksPhi p (z t) (Vp t)
    rw [hA, hP, zero_add, coupledTanksPhi_eq_affine]
  have hξ1 : coupledTanksTransformedState z t 1 =
      -iteratedDeriv 1 coupledTanksMu t * z t 0 + coupledTanksMu t * z t 1 := by
    rw [coupledTanksTransformedState_apply]
    change (modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t) *ᵥ (z t).ofLp) 1 = _
    rw [modulatingMatrix_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [iteratedDeriv_zero]
  ext i
  fin_cases i
  · change (modulatingMatrix 2 (fun k ↦ iteratedDeriv (k + 1) coupledTanksMu t) *ᵥ (z t).ofLp +
        modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t) *ᵥ w) 0 =
      coupledTanksTransformedState z t 1 + 2 * iteratedDeriv 1 coupledTanksMu t * outputOf z t
    rw [hξ1, outputOf_succ]
    simp only [Pi.add_apply, modulatingMatrix_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      iteratedDeriv_zero, h1]
    ring
  · change (modulatingMatrix 2 (fun k ↦ iteratedDeriv (k + 1) coupledTanksMu t) *ᵥ (z t).ofLp +
        modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t) *ᵥ w) 1 =
      coupledTanksMu t * coupledTanksPhi p (z t) (Vp t) -
        iteratedDeriv 2 coupledTanksMu t * outputOf z t
    rw [outputOf_succ]
    simp only [Pi.add_apply, modulatingMatrix_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      iteratedDeriv_zero, h1, h2]
    ring

/-- Exact transformed coupled-tanks ODE for `ξ(t) = T₂(μ(t)) *ᵥ z(t)` at every `t ≥ 0`
(including `t = 0`). -/
theorem hasDerivAt_coupledTanksTransformedState {p : CoupledTanks} {Vp : ℝ → ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} (hz : IsCoupledTanksTrajectory p 0 Vp z)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ coupledTanksTransformedState z s 0)
        (coupledTanksTransformedState z t 1 +
          2 * iteratedDeriv 1 coupledTanksMu t * outputOf z t) t ∧
      HasDerivAt (fun s ↦ coupledTanksTransformedState z s 1)
        (coupledTanksMu t * coupledTanksPhi p (z t) (Vp t) -
          iteratedDeriv 2 coupledTanksMu t * outputOf z t) t := by
  have hvec := hasDerivAt_modulatingMatrix_mulVec_of_hasDerivAt 2
    (d := fun s k ↦ iteratedDeriv k coupledTanksMu s)
    (d' := fun k ↦ iteratedDeriv (k + 1) coupledTanksMu t)
    (fun k _ ↦ hasDerivAt_iteratedDeriv_coupledTanksMu k t) (hz.hasDerivAt ht)
  rw [coupledTanks_transformed_rhs_eq p Vp z t] at hvec
  have hpi := hasDerivAt_pi.1 hvec
  exact ⟨hpi 0, hpi 1⟩

/-- Derivation of the transformed coupled-tanks ODE on `(0, ∞)` directly via
`hasDerivAt_modulatingMatrix_mulVec` and the modulating generator decomposition. -/
theorem hasDerivAt_coupledTanksTransformedState_of_gt {p : CoupledTanks} {Vp : ℝ → ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} (hz : IsCoupledTanksTrajectory p 0 Vp z)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ coupledTanksTransformedState z s 0)
        (coupledTanksTransformedState z t 1 +
          2 * iteratedDeriv 1 coupledTanksMu t * outputOf z t) t ∧
      HasDerivAt (fun s ↦ coupledTanksTransformedState z s 1)
        (coupledTanksMu t * coupledTanksPhi p (z t) (Vp t) -
          iteratedDeriv 2 coupledTanksMu t * outputOf z t) t := by
  have hbase := hasDerivAt_modulatingMatrix_mulVec 2
    (isModulatingFunction_coupledTanksMu.contDiffOn) ht (hz.hasDerivAt ht.le)
  have hev : (fun s ↦ modulatingMatrix 2
      (fun k ↦ iteratedDerivWithin k coupledTanksMu (Set.Ici 0) s) *ᵥ (z s).ofLp) =ᶠ[𝓝 t]
      (fun s ↦ (coupledTanksTransformedState z s).ofLp) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (coupledTanksTransformedState_eq_iteratedDerivWithin z hs.le).symm
  have hcongr := hbase.congr_of_eventuallyEq hev.symm
  have hd_eq : (fun k ↦ iteratedDerivWithin (k + 1) coupledTanksMu (Set.Ici 0) t) =
      (fun k ↦ iteratedDeriv (k + 1) coupledTanksMu t) := by
    ext k
    exact iteratedDerivWithin_coupledTanksMu_eq ht.le
  have hd0_eq : (fun k ↦ iteratedDerivWithin k coupledTanksMu (Set.Ici 0) t) =
      (fun k ↦ iteratedDeriv k coupledTanksMu t) := by
    ext k
    exact iteratedDerivWithin_coupledTanksMu_eq ht.le
  rw [hd_eq, hd0_eq, coupledTanks_transformed_rhs_eq p Vp z t] at hcongr
  have hpi := hasDerivAt_pi.1 hcongr
  exact ⟨hpi 0, hpi 1⟩

/-- Modulating-function-based unknown-`φ` observer for the coupled-tanks system on `[0, ∞)`:
`ξ̂₁(0) = 0`, `ξ̂₁(t) = μ(t) ŷ(t)`, and `ξ̂` satisfies the `2`-dimensional observer ODE driven
only by the measured output `y(t)` and gain matrix `K`. -/
def IsCoupledTanksObserver (K : Matrix (Fin 2) (Fin 1) ℝ) (y : ℝ → ℝ)
    (ξHat : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ξHat 0 0 = 0 ∧
    ∃ yHat : ℝ → ℝ, ∀ t ≥ 0,
      ξHat t 0 = coupledTanksMu t * yHat t ∧
      HasDerivWithinAt (fun s ↦ ξHat s 0)
        (ξHat t 1 + 2 * iteratedDeriv 1 coupledTanksMu t * y t +
          K 0 0 * coupledTanksMu t * (y t - yHat t))
        (Set.Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ ξHat s 1)
        (-iteratedDeriv 2 coupledTanksMu t * y t +
          K 1 0 * coupledTanksMu t * (y t - yHat t))
        (Set.Ici 0) t

/-- Definitional unfolding of `IsCoupledTanksObserver`. -/
theorem isCoupledTanksObserver_def (K : Matrix (Fin 2) (Fin 1) ℝ) (y : ℝ → ℝ)
    (ξHat : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsCoupledTanksObserver K y ξHat =
      (ξHat 0 0 = 0 ∧
        ∃ yHat : ℝ → ℝ, ∀ t ≥ 0,
          ξHat t 0 = coupledTanksMu t * yHat t ∧
          HasDerivWithinAt (fun s ↦ ξHat s 0)
            (ξHat t 1 + 2 * iteratedDeriv 1 coupledTanksMu t * y t +
               K 0 0 * coupledTanksMu t * (y t - yHat t))
            (Set.Ici 0) t ∧
          HasDerivWithinAt (fun s ↦ ξHat s 1)
            (-iteratedDeriv 2 coupledTanksMu t * y t +
              K 1 0 * coupledTanksMu t * (y t - yHat t))
            (Set.Ici 0) t) := by rfl

/-- Equivalence eliminating the auxiliary output estimate `yHat` in favor of
`K i 0 * (coupledTanksMu t * y t - ξHat t 0)`. -/
@[simp, grind =]
theorem isCoupledTanksObserver_iff_eliminated {K : Matrix (Fin 2) (Fin 1) ℝ} {y : ℝ → ℝ}
    {ξHat : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsCoupledTanksObserver K y ξHat ↔
      ξHat 0 0 = 0 ∧
        ∀ t ≥ 0,
          HasDerivWithinAt (fun s ↦ ξHat s 0)
            (ξHat t 1 + 2 * iteratedDeriv 1 coupledTanksMu t * y t +
              K 0 0 * (coupledTanksMu t * y t - ξHat t 0))
            (Set.Ici 0) t ∧
          HasDerivWithinAt (fun s ↦ ξHat s 1)
            (-iteratedDeriv 2 coupledTanksMu t * y t +
              K 1 0 * (coupledTanksMu t * y t - ξHat t 0))
            (Set.Ici 0) t := by
  rw [isCoupledTanksObserver_def]
  constructor
  · rintro ⟨h0, yHat, hyHat⟩
    refine ⟨h0, fun t ht ↦ ?_⟩
    obtain ⟨hξ, hd0, hd1⟩ := hyHat t ht
    have hmul0 : K 0 0 * coupledTanksMu t * (y t - yHat t) =
        K 0 0 * (coupledTanksMu t * y t - ξHat t 0) := by
      rw [hξ]
      ring
    have hmul1 : K 1 0 * coupledTanksMu t * (y t - yHat t) =
        K 1 0 * (coupledTanksMu t * y t - ξHat t 0) := by
      rw [hξ]
      ring
    rw [hmul0] at hd0
    rw [hmul1] at hd1
    exact ⟨hd0, hd1⟩
  · rintro ⟨h0, hderiv⟩
    refine ⟨h0, fun t ↦ ξHat t 0 / coupledTanksMu t, fun t ht ↦ ?_⟩
    have hξ : ξHat t 0 = coupledTanksMu t * (ξHat t 0 / coupledTanksMu t) := by
      rcases lt_or_eq_of_le ht with hpos | rfl
      · exact (mul_div_cancel₀ _ (coupledTanksMu_ne_zero hpos)).symm
      · simp [h0]
    obtain ⟨hd0, hd1⟩ := hderiv t ht
    have hmul0 : K 0 0 * (coupledTanksMu t * y t - ξHat t 0) =
        K 0 0 * coupledTanksMu t * (y t - ξHat t 0 / coupledTanksMu t) := by
      conv_lhs => rw [hξ]
      ring
    have hmul1 : K 1 0 * (coupledTanksMu t * y t - ξHat t 0) =
        K 1 0 * coupledTanksMu t * (y t - ξHat t 0 / coupledTanksMu t) := by
      conv_lhs => rw [hξ]
      ring
    rw [hmul0] at hd0
    rw [hmul1] at hd1
    exact ⟨hξ, hd0, hd1⟩

/-- Coupled-tanks state estimate `ẑ(t)` obtained by delayed activation at time `tₐ`: zero for
`t < tₐ` and `T₂(μ(t))⁻¹ *ᵥ ξ̂(t)` for `t ≥ tₐ`. -/
noncomputable def coupledTanksEstimate (tₐ : ℝ) (ξHat : ℝ → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t < tₐ then 0
  else WithLp.toLp 2
    ((modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t))⁻¹ *ᵥ (ξHat t).ofLp)

/-- Definitional unfolding of `coupledTanksEstimate`. -/
theorem coupledTanksEstimate_def (tₐ : ℝ) (ξHat : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    coupledTanksEstimate tₐ ξHat t =
      if t < tₐ then 0
      else WithLp.toLp 2
        ((modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t))⁻¹ *ᵥ (ξHat t).ofLp) := by
  rfl

/-- Evaluation lemma for `coupledTanksEstimate`. -/
@[simp, grind =]
theorem coupledTanksEstimate_apply (tₐ : ℝ) (ξHat : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    coupledTanksEstimate tₐ ξHat t =
      if t < tₐ then 0
      else WithLp.toLp 2
        ((modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t))⁻¹ *ᵥ (ξHat t).ofLp) := by
  rfl

/-- Before activation (`t < tₐ`), `coupledTanksEstimate tₐ ξHat t = 0`. -/
theorem coupledTanksEstimate_of_lt {tₐ : ℝ} (ξHat : ℝ → EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : t < tₐ) :
    coupledTanksEstimate tₐ ξHat t = 0 := by
  rw [coupledTanksEstimate_apply]
  exact ite_eq_left_iff.2 fun h ↦ absurd ht h

/-- After activation (`tₐ ≤ t`), `coupledTanksEstimate tₐ ξHat t` equals
`T₂(μ(t))⁻¹ *ᵥ ξ̂(t)`. -/
theorem coupledTanksEstimate_of_ge {tₐ : ℝ} (ξHat : ℝ → EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : tₐ ≤ t) :
    coupledTanksEstimate tₐ ξHat t = WithLp.toLp 2
      ((modulatingMatrix 2 (fun k ↦ iteratedDeriv k coupledTanksMu t))⁻¹ *ᵥ (ξHat t).ofLp) := by
  rw [coupledTanksEstimate_apply]
  exact ite_eq_right_iff.2 fun h ↦ absurd h (not_lt.2 ht)

/-- Exact observer error ODE in transformed coordinates `ẽ(t) = ξ(t) - ξ̂(t)` for every
`t ≥ 0`. -/
theorem hasDerivWithinAt_coupledTanks_error {p : CoupledTanks}
    {K : Matrix (Fin 2) (Fin 1) ℝ} {Vp : ℝ → ℝ}
    {z ξHat : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : IsCoupledTanksTrajectory p 0 Vp z)
    (hobs : IsCoupledTanksObserver K (outputOf z) ξHat)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ (coupledTanksTransformedState z s - ξHat s).ofLp)
      ((brunovskyA 2 - K * brunovskyC 2) *ᵥ (coupledTanksTransformedState z t - ξHat t).ofLp +
        (coupledTanksMu t * coupledTanksPhi p (z t) (Vp t)) •
          fun i : Fin 2 ↦ if i = 1 then 1 else 0)
      (Set.Ici 0) t := by
  obtain ⟨_, hderiv⟩ := isCoupledTanksObserver_iff_eliminated.1 hobs
  obtain ⟨hξ0, hξ1⟩ := hasDerivAt_coupledTanksTransformedState hz ht
  obtain ⟨hη0, hη1⟩ := hderiv t ht
  rw [hasDerivWithinAt_pi]
  intro i
  have hsub0 : HasDerivWithinAt (fun s ↦ coupledTanksTransformedState z s 0 - ξHat s 0)
      ((coupledTanksTransformedState z t 1 +
          2 * iteratedDeriv 1 coupledTanksMu t * outputOf z t) -
        (ξHat t 1 + 2 * iteratedDeriv 1 coupledTanksMu t * outputOf z t +
          K 0 0 * (coupledTanksMu t * outputOf z t - ξHat t 0))) (Set.Ici 0) t :=
    hξ0.hasDerivWithinAt.sub hη0
  have hsub1 : HasDerivWithinAt (fun s ↦ coupledTanksTransformedState z s 1 - ξHat s 1)
      ((coupledTanksMu t * coupledTanksPhi p (z t) (Vp t) -
          iteratedDeriv 2 coupledTanksMu t * outputOf z t) -
        (-iteratedDeriv 2 coupledTanksMu t * outputOf z t +
          K 1 0 * (coupledTanksMu t * outputOf z t - ξHat t 0))) (Set.Ici 0) t :=
    hξ1.hasDerivWithinAt.sub hη1
  have hcoord0 : coupledTanksTransformedState z t 0 = coupledTanksMu t * outputOf z t :=
    coupledTanksTransformedState_coord_zero z t
  fin_cases i
  · have hrhs0 :
        ((brunovskyA 2 - K * brunovskyC 2) *ᵥ
            (coupledTanksTransformedState z t - ξHat t).ofLp +
          (coupledTanksMu t * coupledTanksPhi p (z t) (Vp t)) •
            fun j : Fin 2 ↦ if j = 1 then (1 : ℝ) else 0) 0 =
        (coupledTanksTransformedState z t 1 +
            2 * iteratedDeriv 1 coupledTanksMu t * outputOf z t) -
          (ξHat t 1 + 2 * iteratedDeriv 1 coupledTanksMu t * outputOf z t +
            K 0 0 * (coupledTanksMu t * outputOf z t - ξHat t 0)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, WithLp.ofLp_sub,
        Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
        Fin.sum_univ_one, brunovskyA_apply, brunovskyC_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Nat.reduceAdd, zero_ne_one, one_ne_zero, ↓reduceIte]
      rw [hcoord0]
      ring
    exact hrhs0 ▸ hsub0
  · have hrhs1 :
        ((brunovskyA 2 - K * brunovskyC 2) *ᵥ
            (coupledTanksTransformedState z t - ξHat t).ofLp +
          (coupledTanksMu t * coupledTanksPhi p (z t) (Vp t)) •
            fun j : Fin 2 ↦ if j = 1 then (1 : ℝ) else 0) 1 =
        (coupledTanksMu t * coupledTanksPhi p (z t) (Vp t) -
            iteratedDeriv 2 coupledTanksMu t * outputOf z t) -
          (-iteratedDeriv 2 coupledTanksMu t * outputOf z t +
            K 1 0 * (coupledTanksMu t * outputOf z t - ξHat t 0)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, WithLp.ofLp_sub,
        Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
        Fin.sum_univ_one, brunovskyA_apply, brunovskyC_apply, Fin.isValue, Fin.val_zero,
        Fin.val_one, Nat.reduceAdd, one_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
      rw [hcoord0]
      ring
    exact hrhs1 ▸ hsub1

/-- `EuclideanSpace ℝ (Fin 2)` version of `hasDerivWithinAt_coupledTanks_error`. -/
theorem hasDerivWithinAt_coupledTanks_error_lp {p : CoupledTanks}
    {K : Matrix (Fin 2) (Fin 1) ℝ} {Vp : ℝ → ℝ}
    {z ξHat : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : IsCoupledTanksTrajectory p 0 Vp z)
    (hobs : IsCoupledTanksObserver K (outputOf z) ξHat)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ coupledTanksTransformedState z s - ξHat s)
      (WithLp.toLp 2
        ((brunovskyA 2 - K * brunovskyC 2) *ᵥ (coupledTanksTransformedState z t - ξHat t).ofLp +
          (coupledTanksMu t * coupledTanksPhi p (z t) (Vp t)) •
            fun i : Fin 2 ↦ if i = 1 then 1 else 0))
      (Set.Ici 0) t := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  have hbase := hasDerivWithinAt_coupledTanks_error hz hobs ht
  have hcomp := e.symm.hasFDerivAt.comp_hasDerivWithinAt t hbase
  change HasDerivWithinAt (fun s ↦ e.symm (coupledTanksTransformedState z s - ξHat s).ofLp)
    (e.symm _) (Set.Ici 0) t at hcomp
  exact hcomp

end TransformedDynamicsAndObserver

end Papers.arxiv_2412_18471
