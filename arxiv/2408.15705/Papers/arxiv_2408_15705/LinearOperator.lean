module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Gonzalez Martinez, Juan Ricardo
   Muñoz, "Feedback boundary stabilization for the Hirota-Satsuma system with time-delay",
   arXiv:2408.15705, https://arxiv.org/abs/2408.15705. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalThirdOrder
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Papers.arxiv_2408_15705.GainMatrices
public import Papers.arxiv_2408_15705.StateSpace
public import TauCeti.Analysis.Semigroups.Dissipative.Basic

import PaperLib.Analysis.Sobolev.IntervalDirichletCalculus
import PaperLib.Analysis.Sobolev.IntervalSobolevLifts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Linear Semigroup Generator and Adjoint Operator for the Delayed Hirota–Satsuma System

This module formalizes the unbounded linear semigroup generator $A : D(A) \subset H \to H$, its
formal adjoint $A^* : D(A^*) \subset H \to H$, and their semigroup-generation properties in the
weighted Hilbert state space $H = [L^2(0, L)]^2 \times L^2(0, 1)$ for the boundary-delayed
Hirota–Satsuma system (`arXiv:2408.15705v2`, Section 2.1):

1. **Primal generator $A$ (`\label{eq:A}`)**: `hsGeneratorDomain L α β h`, unique Sobolev lift
   accessors `hsLiftU`, `hsLiftV`, `hsLiftZ`, and the unbounded linear operator
   `hsGenerator L α β h : HirotaSatsumaState L β h →ₗ.[ℝ] HirotaSatsumaState L β h` given by
   $A(u, v, z) = (\frac{1}{2} u_{xxx}, -v_{xxx}, -\frac{1}{h} z_\rho)$ on the domain with
   $u, v \in H^3(0, L) \cap H^1_0(0, L)$, $z \in H^1(0, 1)$, $u_x(0) = 0$, $z(0) = u_x(L)$, and
   $v_x(L) = \alpha u_x(L) + \beta z(1)$.
2. **Adjoint generator $A^*$ (`\label{eq:Aadj}`)**: `hsAdjointDomain L α β h`, unique Sobolev lift
   accessors `hsAdjLiftEta`, `hsAdjLiftOmega`, `hsAdjLiftTheta`, and
   `hsAdjointGenerator L α β h : HirotaSatsumaState L β h →ₗ.[ℝ] HirotaSatsumaState L β h` given by
   $A^*(\eta, \omega, \theta) = (-\frac{1}{2}\eta_{xxx}, \omega_{xxx}, \frac{1}{h}\theta_\rho)$ on
   the domain with $\eta, \omega \in H^3(0, L) \cap H^1_0(0, L)$, $\theta \in H^1(0, 1)$,
   $\omega_x(0) = 0$, $\theta(1) = \omega_x(L)$, and
   $\eta_x(L) = 2\alpha\omega_x(L) + 2\beta\theta(0)$.
3. **Density, closedness, formal adjointness, and dissipativity**: dense domains
   (`dense_hsGeneratorDomain`, `dense_hsAdjointDomain`), closedness of the graph of $A$
   (`isClosed_hsGenerator`), formal adjointness $\langle A^* W, U \rangle_H = \langle W, A U
   \rangle_H$ (`isFormalAdjoint_hsAdjointGenerator`), exact boundary quadratic-form identities for
   $\langle A U, U \rangle_H$ and $\langle A^* W, W \rangle_H$ (`inner_hsGenerator_self_eq`,
   `inner_hsAdjointGenerator_self_eq`), and dissipativity of both $A$ and $A^*$ under the
   admissibility condition `IsAdmissibleGain α β` (`isDissipative_hsGenerator`,
   `isDissipative_hsAdjointGenerator`).

## Main declarations

* `Papers.«arxiv-2408.15705».hsGeneratorDomain`, `Papers.«arxiv-2408.15705».hsLiftU`,
  `Papers.«arxiv-2408.15705».hsLiftV`, `Papers.«arxiv-2408.15705».hsLiftZ`,
  `Papers.«arxiv-2408.15705».hsGenerator`: primal generator $A$ and its domain $D(A)$.
* `Papers.«arxiv-2408.15705».hsAdjointDomain`, `Papers.«arxiv-2408.15705».hsAdjLiftEta`,
  `Papers.«arxiv-2408.15705».hsAdjLiftOmega`, `Papers.«arxiv-2408.15705».hsAdjLiftTheta`,
  `Papers.«arxiv-2408.15705».hsAdjointGenerator`: formal adjoint $A^*$ and its domain $D(A^*)$.
* `Papers.«arxiv-2408.15705».dense_hsGeneratorDomain`,
  `Papers.«arxiv-2408.15705».dense_hsAdjointDomain`: density of $D(A)$ and $D(A^*)$ in $H$.
* `Papers.«arxiv-2408.15705».isClosed_hsGenerator`: closedness of $A$ in $H \times H$.
* `Papers.«arxiv-2408.15705».isFormalAdjoint_hsAdjointGenerator`: formal adjoint relation
  `LinearPMap.IsFormalAdjoint (hsAdjointGenerator L α β h) (hsGenerator L α β h)`.
* `Papers.«arxiv-2408.15705».inner_hsGenerator_self_eq`,
  `Papers.«arxiv-2408.15705».isDissipative_hsGenerator`,
  `Papers.«arxiv-2408.15705».inner_hsAdjointGenerator_self_eq`,
  `Papers.«arxiv-2408.15705».isDissipative_hsAdjointGenerator`: boundary quadratic-form energy
  dissipation identities and dissipativity of $A$ and $A^*$.

## Source correspondence

* `main.tex` (`arXiv:2408.15705v2`):
  * `\label{eq:A}` (Section 2.1): `Papers.«arxiv-2408.15705».hsGeneratorDomain` and
    `Papers.«arxiv-2408.15705».hsGenerator`.
  * `\label{eq:Aadj}` (Section 2.1): `Papers.«arxiv-2408.15705».hsAdjointDomain` and
    `Papers.«arxiv-2408.15705».hsAdjointGenerator`.
  * Section 2.1 (Proposition 2.1): `Papers.«arxiv-2408.15705».dense_hsGeneratorDomain`,
    `Papers.«arxiv-2408.15705».dense_hsAdjointDomain`,
    `Papers.«arxiv-2408.15705».isClosed_hsGenerator`,
    `Papers.«arxiv-2408.15705».isFormalAdjoint_hsAdjointGenerator`,
    `Papers.«arxiv-2408.15705».inner_hsGenerator_self_eq`,
    `Papers.«arxiv-2408.15705».isDissipative_hsGenerator`,
    `Papers.«arxiv-2408.15705».inner_hsAdjointGenerator_self_eq`, and
    `Papers.«arxiv-2408.15705».isDissipative_hsAdjointGenerator`.

## Source notes

* In Section 2.1 of `arXiv:2408.15705v2`, expanding $(\alpha \omega_x(L) + \beta \theta(0))^2$ in
  $2\langle A^*(\eta, \omega, \theta), (\eta, \omega, \theta)\rangle_H$ yields off-diagonal entries
  $2\alpha\beta$ in $\tilde{\Phi}_{\alpha,\beta}$ rather than $\alpha\beta$.
  `Papers.«arxiv-2408.15705».inner_hsAdjointGenerator_self_eq` and
  `Papers.«arxiv-2408.15705».isDissipative_hsAdjointGenerator` establish the exact identity with
  `adjointBoundaryMatrix α β` (off-diagonal entry $2\alpha\beta$) and deduce dissipativity from
  `quadForm2_adjointBoundaryMatrix_nonpos`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Real Topology
open IntervalSobolev TauCeti

namespace Papers.arxiv_2408_15705

section PrimalAndAdjointGenerators

variable (L α β h : ℝ) [Fact (0 < L)]

private abbrev DelayH1 := W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2

private def HasPrimalLift (U : HirotaSatsumaState L β h) : Prop :=
  let hL : 0 < L := Fact.out
  ∃ (uHat : IntervalH3 0 L) (vHat : IntervalH3 0 L) (zHat : DelayH1),
    Wkp.value 3 uHat = U.u ∧
    Wkp.value 3 vHat = U.v ∧
    W1p.value zHat = U.z ∧
    Wkp.firstOrder 2 uHat ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 ∧
    Wkp.firstOrder 2 vHat ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 ∧
    derivRepH3L hL uHat ⟨0, left_mem_Icc.2 hL.le⟩ = 0 ∧
    W1p.intervalRepresentativeL zero_lt_one zHat ⟨0, left_mem_Icc.2 zero_le_one⟩ =
      derivRepH3L hL uHat ⟨L, right_mem_Icc.2 hL.le⟩ ∧
    derivRepH3L hL vHat ⟨L, right_mem_Icc.2 hL.le⟩ =
      α * derivRepH3L hL uHat ⟨L, right_mem_Icc.2 hL.le⟩ +
        β * W1p.intervalRepresentativeL zero_lt_one zHat ⟨1, right_mem_Icc.2 zero_le_one⟩

/-- Domain $D(A) \subset H$ of the primal delayed Hirota–Satsuma generator $A$. -/
def hsGeneratorDomain : Submodule ℝ (HirotaSatsumaState L β h) where
  carrier := {U | HasPrimalLift L α β h U}
  zero_mem' := by
    let hL : 0 < L := Fact.out
    have hfo0 : Wkp.firstOrder 2 (0 : IntervalH3 0 L) ∈
        w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
      rw [← Wkp.firstOrderL_apply 2, map_zero]
      exact (w1p0Submodule _ _ _).zero_mem
    refine ⟨0, 0, 0, ?_, ?_, ?_, hfo0, hfo0, ?_, ?_, ?_⟩
    · rw [← Wkp.valueL_apply, map_zero]; rfl
    · rw [← Wkp.valueL_apply, map_zero]; rfl
    · rw [← W1p.valueL_apply, map_zero]; rfl
    · rw [map_zero]; rfl
    · rw [map_zero, map_zero]; rfl
    · simp only [map_zero, ContinuousMap.zero_apply]; ring
  add_mem' := by
    intro U₁ U₂ hU₁ hU₂
    let hL : 0 < L := Fact.out
    obtain ⟨u₁, v₁, z₁, hu₁, hv₁, hz₁, hu₁0, hv₁0, hbc1₁, hbc2₁, hbc3₁⟩ := hU₁
    obtain ⟨u₂, v₂, z₂, hu₂, hv₂, hz₂, hu₂0, hv₂0, hbc1₂, hbc2₂, hbc3₂⟩ := hU₂
    rw [← Wkp.firstOrderL_apply 2] at hu₁0 hu₂0 hv₁0 hv₂0
    have hfou : Wkp.firstOrder 2 (u₁ + u₂) ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
      rw [← Wkp.firstOrderL_apply 2, map_add]
      exact (w1p0Submodule _ _ _).add_mem hu₁0 hu₂0
    have hfov : Wkp.firstOrder 2 (v₁ + v₂) ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
      rw [← Wkp.firstOrderL_apply 2, map_add]
      exact (w1p0Submodule _ _ _).add_mem hv₁0 hv₂0
    refine ⟨u₁ + u₂, v₁ + v₂, z₁ + z₂, ?_, ?_, ?_, hfou, hfov, ?_, ?_, ?_⟩
    · rw [Wkp.value_add, hu₁, hu₂]; rfl
    · rw [Wkp.value_add, hv₁, hv₂]; rfl
    · rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply, hz₁, hz₂]; rfl
    · simp only [map_add, ContinuousMap.add_apply, hbc1₁, hbc1₂, add_zero]
    · simp only [map_add, ContinuousMap.add_apply, hbc2₁, hbc2₂]
    · simp only [map_add, ContinuousMap.add_apply, hbc3₁, hbc3₂]
      ring
  smul_mem' := by
    intro c U hU
    let hL : 0 < L := Fact.out
    obtain ⟨u₁, v₁, z₁, hu₁, hv₁, hz₁, hu₁0, hv₁0, hbc1₁, hbc2₁, hbc3₁⟩ := hU
    rw [← Wkp.firstOrderL_apply 2] at hu₁0 hv₁0
    have hfou : Wkp.firstOrder 2 (c • u₁) ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
      rw [← Wkp.firstOrderL_apply 2, map_smul]
      exact (w1p0Submodule _ _ _).smul_mem c hu₁0
    have hfov : Wkp.firstOrder 2 (c • v₁) ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
      rw [← Wkp.firstOrderL_apply 2, map_smul]
      exact (w1p0Submodule _ _ _).smul_mem c hv₁0
    refine ⟨c • u₁, c • v₁, c • z₁, ?_, ?_, ?_, hfou, hfov, ?_, ?_, ?_⟩
    · rw [Wkp.value_smul, hu₁]; rfl
    · rw [Wkp.value_smul, hv₁]; rfl
    · rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply, hz₁]; rfl
    · simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, hbc1₁, mul_zero]
    · simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, hbc2₁]
    · simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, hbc3₁]
      ring

/-- Membership characterization for `hsGeneratorDomain L α β h`. -/
@[simp] theorem mem_hsGeneratorDomain_iff {U : HirotaSatsumaState L β h} :
    U ∈ hsGeneratorDomain L α β h ↔
      let hL : 0 < L := Fact.out
      ∃ (uHat : IntervalH3 0 L) (vHat : IntervalH3 0 L)
        (zHat : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2),
        Wkp.value 3 uHat = U.u ∧
        Wkp.value 3 vHat = U.v ∧
        W1p.value zHat = U.z ∧
        Wkp.firstOrder 2 uHat ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 ∧
        Wkp.firstOrder 2 vHat ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 ∧
        derivRepH3L hL uHat ⟨0, left_mem_Icc.2 hL.le⟩ = 0 ∧
        W1p.intervalRepresentativeL zero_lt_one zHat ⟨0, left_mem_Icc.2 zero_le_one⟩ =
          derivRepH3L hL uHat ⟨L, right_mem_Icc.2 hL.le⟩ ∧
        derivRepH3L hL vHat ⟨L, right_mem_Icc.2 hL.le⟩ =
          α * derivRepH3L hL uHat ⟨L, right_mem_Icc.2 hL.le⟩ +
            β * W1p.intervalRepresentativeL zero_lt_one zHat ⟨1, right_mem_Icc.2 zero_le_one⟩ :=
  Iff.rfl

variable {L α β h}

/-- Unique `H³(0, L)` lift of `U.u` for `U ∈ hsGeneratorDomain L α β h`. -/
def hsLiftU {U : HirotaSatsumaState L β h} (hU : U ∈ hsGeneratorDomain L α β h) :
    IntervalH3 0 L :=
  hU.choose

/-- Unique `H³(0, L)` lift of `U.v` for `U ∈ hsGeneratorDomain L α β h`. -/
def hsLiftV {U : HirotaSatsumaState L β h} (hU : U ∈ hsGeneratorDomain L α β h) :
    IntervalH3 0 L :=
  hU.choose_spec.choose

/-- Unique `H¹(0, 1)` lift of `U.z` for `U ∈ hsGeneratorDomain L α β h`. -/
def hsLiftZ {U : HirotaSatsumaState L β h} (hU : U ∈ hsGeneratorDomain L α β h) :
    TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  hU.choose_spec.choose_spec.choose

@[simp] theorem value_hsLiftU {U : HirotaSatsumaState L β h}
    (hU : U ∈ hsGeneratorDomain L α β h) : Wkp.value 3 (hsLiftU hU) = U.u :=
  hU.choose_spec.choose_spec.choose_spec.1

@[simp] theorem value_hsLiftV {U : HirotaSatsumaState L β h}
    (hU : U ∈ hsGeneratorDomain L α β h) : Wkp.value 3 (hsLiftV hU) = U.v :=
  hU.choose_spec.choose_spec.choose_spec.2.1

@[simp] theorem value_hsLiftZ {U : HirotaSatsumaState L β h}
    (hU : U ∈ hsGeneratorDomain L α β h) : W1p.value (hsLiftZ hU) = U.z :=
  hU.choose_spec.choose_spec.choose_spec.2.2.1

theorem firstOrder_hsLiftU_mem_w1p0 {U : HirotaSatsumaState L β h}
    (hU : U ∈ hsGeneratorDomain L α β h) :
    Wkp.firstOrder 2 (hsLiftU hU) ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 :=
  hU.choose_spec.choose_spec.choose_spec.2.2.2.1

theorem firstOrder_hsLiftV_mem_w1p0 {U : HirotaSatsumaState L β h}
    (hU : U ∈ hsGeneratorDomain L α β h) :
    Wkp.firstOrder 2 (hsLiftV hU) ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 :=
  hU.choose_spec.choose_spec.choose_spec.2.2.2.2.1

theorem derivRep_hsLiftU_left {U : HirotaSatsumaState L β h}
    (hU : U ∈ hsGeneratorDomain L α β h) :
    derivRepH3L (Fact.out : 0 < L) (hsLiftU hU) ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩ = 0 :=
  hU.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1

theorem intervalRepresentativeL_hsLiftZ_left {U : HirotaSatsumaState L β h}
    (hU : U ∈ hsGeneratorDomain L α β h) :
    W1p.intervalRepresentativeL zero_lt_one (hsLiftZ hU) ⟨0, left_mem_Icc.2 zero_le_one⟩ =
      derivRepH3L (Fact.out : 0 < L) (hsLiftU hU) ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩ :=
  hU.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1

theorem derivRep_hsLiftV_right {U : HirotaSatsumaState L β h}
    (hU : U ∈ hsGeneratorDomain L α β h) :
    derivRepH3L (Fact.out : 0 < L) (hsLiftV hU) ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩ =
      α * derivRepH3L (Fact.out : 0 < L) (hsLiftU hU)
          ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩ +
        β * W1p.intervalRepresentativeL zero_lt_one (hsLiftZ hU)
          ⟨1, right_mem_Icc.2 zero_le_one⟩ :=
  hU.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2

theorem hsLiftU_eq_of_value_eq {U : HirotaSatsumaState L β h}
    (hU : U ∈ hsGeneratorDomain L α β h) {uHat : IntervalH3 0 L}
    (hu : Wkp.value 3 uHat = U.u) : hsLiftU hU = uHat :=
  Wkp.ext 3 ((value_hsLiftU hU).trans hu.symm)

theorem hsLiftV_eq_of_value_eq {U : HirotaSatsumaState L β h}
    (hU : U ∈ hsGeneratorDomain L α β h) {vHat : IntervalH3 0 L}
    (hv : Wkp.value 3 vHat = U.v) : hsLiftV hU = vHat :=
  Wkp.ext 3 ((value_hsLiftV hU).trans hv.symm)

theorem hsLiftZ_eq_of_value_eq {U : HirotaSatsumaState L β h}
    (hU : U ∈ hsGeneratorDomain L α β h)
    {zHat : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hz : W1p.value zHat = U.z) : hsLiftZ hU = zHat :=
  W1p.ext_value ((value_hsLiftZ hU).trans hz.symm)

private lemma hsLiftU_add {U₁ U₂ : HirotaSatsumaState L β h}
    (hU₁ : U₁ ∈ hsGeneratorDomain L α β h) (hU₂ : U₂ ∈ hsGeneratorDomain L α β h) :
    hsLiftU ((hsGeneratorDomain L α β h).add_mem hU₁ hU₂) = hsLiftU hU₁ + hsLiftU hU₂ :=
  hsLiftU_eq_of_value_eq _ (by rw [Wkp.value_add, value_hsLiftU, value_hsLiftU]; rfl)

private lemma hsLiftV_add {U₁ U₂ : HirotaSatsumaState L β h}
    (hU₁ : U₁ ∈ hsGeneratorDomain L α β h) (hU₂ : U₂ ∈ hsGeneratorDomain L α β h) :
    hsLiftV ((hsGeneratorDomain L α β h).add_mem hU₁ hU₂) = hsLiftV hU₁ + hsLiftV hU₂ :=
  hsLiftV_eq_of_value_eq _ (by rw [Wkp.value_add, value_hsLiftV, value_hsLiftV]; rfl)

private lemma hsLiftZ_add {U₁ U₂ : HirotaSatsumaState L β h}
    (hU₁ : U₁ ∈ hsGeneratorDomain L α β h) (hU₂ : U₂ ∈ hsGeneratorDomain L α β h) :
    hsLiftZ ((hsGeneratorDomain L α β h).add_mem hU₁ hU₂) = hsLiftZ hU₁ + hsLiftZ hU₂ :=
  hsLiftZ_eq_of_value_eq _
    (by rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply,
      value_hsLiftZ, value_hsLiftZ]; rfl)

private lemma hsLiftU_smul (c : ℝ) {U : HirotaSatsumaState L β h}
    (hU : U ∈ hsGeneratorDomain L α β h) :
    hsLiftU ((hsGeneratorDomain L α β h).smul_mem c hU) = c • hsLiftU hU :=
  hsLiftU_eq_of_value_eq _ (by rw [Wkp.value_smul, value_hsLiftU]; rfl)

private lemma hsLiftV_smul (c : ℝ) {U : HirotaSatsumaState L β h}
    (hU : U ∈ hsGeneratorDomain L α β h) :
    hsLiftV ((hsGeneratorDomain L α β h).smul_mem c hU) = c • hsLiftV hU :=
  hsLiftV_eq_of_value_eq _ (by rw [Wkp.value_smul, value_hsLiftV]; rfl)

private lemma hsLiftZ_smul (c : ℝ) {U : HirotaSatsumaState L β h}
    (hU : U ∈ hsGeneratorDomain L α β h) :
    hsLiftZ ((hsGeneratorDomain L α β h).smul_mem c hU) = c • hsLiftZ hU :=
  hsLiftZ_eq_of_value_eq _
    (by rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply, value_hsLiftZ]; rfl)

variable (L α β h)

/-- Primal unbounded linear generator $A : D(A) \subset H \to H$,
$A(u, v, z) = (\frac{1}{2} u_{xxx}, -v_{xxx}, -\frac{1}{h} z_\rho)$. -/
@[expose] def hsGenerator : HirotaSatsumaState L β h →ₗ.[ℝ] HirotaSatsumaState L β h where
  domain := hsGeneratorDomain L α β h
  toFun :=
    { toFun := fun U ↦
        { u := (1 / 2 : ℝ) • thirdDerivLpL 0 L (hsLiftU U.2)
          v := -(thirdDerivLpL 0 L (hsLiftV U.2))
          z := -(1 / h) • W1p.gradient (hsLiftZ U.2) }
      map_add' := fun U₁ U₂ ↦ by
        ext1
        · rw [HirotaSatsumaState.u_add, hsLiftU_add U₁.2 U₂.2, map_add, smul_add]
        · rw [HirotaSatsumaState.v_add, hsLiftV_add U₁.2 U₂.2, map_add, neg_add]
        · rw [HirotaSatsumaState.z_add, hsLiftZ_add U₁.2 U₂.2, W1p.gradient_add, smul_add]
      map_smul' := fun c U ↦ by
        ext1
        · rw [HirotaSatsumaState.u_smul, RingHom.id_apply, hsLiftU_smul c U.2, map_smul,
            smul_comm]
        · rw [HirotaSatsumaState.v_smul, RingHom.id_apply, hsLiftV_smul c U.2, map_smul,
            smul_neg]
        · rw [HirotaSatsumaState.z_smul, RingHom.id_apply, hsLiftZ_smul c U.2,
            ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply, smul_comm] }

@[simp] theorem hsGenerator_domain :
    (hsGenerator L α β h).domain = hsGeneratorDomain L α β h := by rfl

@[simp] theorem hsGenerator_u (U : (hsGenerator L α β h).domain) :
    (hsGenerator L α β h U).u = (1 / 2 : ℝ) • thirdDerivLpL 0 L (hsLiftU U.2) := by rfl

@[simp] theorem hsGenerator_v (U : (hsGenerator L α β h).domain) :
    (hsGenerator L α β h U).v = -(thirdDerivLpL 0 L (hsLiftV U.2)) := by rfl

@[simp] theorem hsGenerator_z (U : (hsGenerator L α β h).domain) :
    (hsGenerator L α β h U).z = -(1 / h) • W1p.gradient (hsLiftZ U.2) := by rfl

/-! ### Formal adjoint operator $A^*$ and its domain $D(A^*)$ -/

private def HasAdjointLift (W : HirotaSatsumaState L β h) : Prop :=
  let hL : 0 < L := Fact.out
  ∃ (ηHat : IntervalH3 0 L) (ωHat : IntervalH3 0 L) (θHat : DelayH1),
    Wkp.value 3 ηHat = W.u ∧
    Wkp.value 3 ωHat = W.v ∧
    W1p.value θHat = W.z ∧
    Wkp.firstOrder 2 ηHat ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 ∧
    Wkp.firstOrder 2 ωHat ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 ∧
    derivRepH3L hL ωHat ⟨0, left_mem_Icc.2 hL.le⟩ = 0 ∧
    W1p.intervalRepresentativeL zero_lt_one θHat ⟨1, right_mem_Icc.2 zero_le_one⟩ =
      derivRepH3L hL ωHat ⟨L, right_mem_Icc.2 hL.le⟩ ∧
    derivRepH3L hL ηHat ⟨L, right_mem_Icc.2 hL.le⟩ =
      2 * α * derivRepH3L hL ωHat ⟨L, right_mem_Icc.2 hL.le⟩ +
        2 * β * W1p.intervalRepresentativeL zero_lt_one θHat ⟨0, left_mem_Icc.2 zero_le_one⟩

/-- Domain $D(A^*) \subset H$ of the formal adjoint operator $A^*$. -/
def hsAdjointDomain : Submodule ℝ (HirotaSatsumaState L β h) where
  carrier := {W | HasAdjointLift L α β h W}
  zero_mem' := by
    let hL : 0 < L := Fact.out
    have hfo0 : Wkp.firstOrder 2 (0 : IntervalH3 0 L) ∈
        w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
      rw [← Wkp.firstOrderL_apply 2, map_zero]
      exact (w1p0Submodule _ _ _).zero_mem
    refine ⟨0, 0, 0, ?_, ?_, ?_, hfo0, hfo0, ?_, ?_, ?_⟩
    · rw [← Wkp.valueL_apply, map_zero]; rfl
    · rw [← Wkp.valueL_apply, map_zero]; rfl
    · rw [← W1p.valueL_apply, map_zero]; rfl
    · rw [map_zero]; rfl
    · rw [map_zero, map_zero]; rfl
    · simp only [map_zero, ContinuousMap.zero_apply]; ring
  add_mem' := by
    intro W₁ W₂ hW₁ hW₂
    let hL : 0 < L := Fact.out
    obtain ⟨η₁, ω₁, θ₁, hη₁, hω₁, hθ₁, hη₁0, hω₁0, hbc1₁, hbc2₁, hbc3₁⟩ := hW₁
    obtain ⟨η₂, ω₂, θ₂, hη₂, hω₂, hθ₂, hη₂0, hω₂0, hbc1₂, hbc2₂, hbc3₂⟩ := hW₂
    rw [← Wkp.firstOrderL_apply 2] at hη₁0 hη₂0 hω₁0 hω₂0
    have hfoe : Wkp.firstOrder 2 (η₁ + η₂) ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
      rw [← Wkp.firstOrderL_apply 2, map_add]
      exact (w1p0Submodule _ _ _).add_mem hη₁0 hη₂0
    have hfoo : Wkp.firstOrder 2 (ω₁ + ω₂) ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
      rw [← Wkp.firstOrderL_apply 2, map_add]
      exact (w1p0Submodule _ _ _).add_mem hω₁0 hω₂0
    refine ⟨η₁ + η₂, ω₁ + ω₂, θ₁ + θ₂, ?_, ?_, ?_, hfoe, hfoo, ?_, ?_, ?_⟩
    · rw [Wkp.value_add, hη₁, hη₂]; rfl
    · rw [Wkp.value_add, hω₁, hω₂]; rfl
    · rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply, hθ₁, hθ₂]; rfl
    · simp only [map_add, ContinuousMap.add_apply, hbc1₁, hbc1₂, add_zero]
    · simp only [map_add, ContinuousMap.add_apply, hbc2₁, hbc2₂]
    · simp only [map_add, ContinuousMap.add_apply, hbc3₁, hbc3₂]
      ring
  smul_mem' := by
    intro c W hW
    let hL : 0 < L := Fact.out
    obtain ⟨η₁, ω₁, θ₁, hη₁, hω₁, hθ₁, hη₁0, hω₁0, hbc1₁, hbc2₁, hbc3₁⟩ := hW
    rw [← Wkp.firstOrderL_apply 2] at hη₁0 hω₁0
    have hfoe : Wkp.firstOrder 2 (c • η₁) ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
      rw [← Wkp.firstOrderL_apply 2, map_smul]
      exact (w1p0Submodule _ _ _).smul_mem c hη₁0
    have hfoo : Wkp.firstOrder 2 (c • ω₁) ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
      rw [← Wkp.firstOrderL_apply 2, map_smul]
      exact (w1p0Submodule _ _ _).smul_mem c hω₁0
    refine ⟨c • η₁, c • ω₁, c • θ₁, ?_, ?_, ?_, hfoe, hfoo, ?_, ?_, ?_⟩
    · rw [Wkp.value_smul, hη₁]; rfl
    · rw [Wkp.value_smul, hω₁]; rfl
    · rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply, hθ₁]; rfl
    · simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, hbc1₁, mul_zero]
    · simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, hbc2₁]
    · simp only [map_smul, ContinuousMap.smul_apply, smul_eq_mul, hbc3₁]
      ring

/-- Membership characterization for `hsAdjointDomain L α β h`. -/
@[simp] theorem mem_hsAdjointDomain_iff {W : HirotaSatsumaState L β h} :
    W ∈ hsAdjointDomain L α β h ↔
      let hL : 0 < L := Fact.out
      ∃ (ηHat : IntervalH3 0 L) (ωHat : IntervalH3 0 L)
        (θHat : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2),
        Wkp.value 3 ηHat = W.u ∧
        Wkp.value 3 ωHat = W.v ∧
        W1p.value θHat = W.z ∧
        Wkp.firstOrder 2 ηHat ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 ∧
        Wkp.firstOrder 2 ωHat ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 ∧
        derivRepH3L hL ωHat ⟨0, left_mem_Icc.2 hL.le⟩ = 0 ∧
        W1p.intervalRepresentativeL zero_lt_one θHat ⟨1, right_mem_Icc.2 zero_le_one⟩ =
          derivRepH3L hL ωHat ⟨L, right_mem_Icc.2 hL.le⟩ ∧
        derivRepH3L hL ηHat ⟨L, right_mem_Icc.2 hL.le⟩ =
          2 * α * derivRepH3L hL ωHat ⟨L, right_mem_Icc.2 hL.le⟩ +
            2 * β * W1p.intervalRepresentativeL zero_lt_one θHat ⟨0, left_mem_Icc.2 zero_le_one⟩ :=
  Iff.rfl

variable {L α β h}

/-- Unique `H³(0, L)` lift of `W.u` for `W ∈ hsAdjointDomain L α β h`. -/
def hsAdjLiftEta {W : HirotaSatsumaState L β h} (hW : W ∈ hsAdjointDomain L α β h) :
    IntervalH3 0 L :=
  hW.choose

/-- Unique `H³(0, L)` lift of `W.v` for `W ∈ hsAdjointDomain L α β h`. -/
def hsAdjLiftOmega {W : HirotaSatsumaState L β h} (hW : W ∈ hsAdjointDomain L α β h) :
    IntervalH3 0 L :=
  hW.choose_spec.choose

/-- Unique `H¹(0, 1)` lift of `W.z` for `W ∈ hsAdjointDomain L α β h`. -/
def hsAdjLiftTheta {W : HirotaSatsumaState L β h} (hW : W ∈ hsAdjointDomain L α β h) :
    TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  hW.choose_spec.choose_spec.choose

@[simp] theorem value_hsAdjLiftEta {W : HirotaSatsumaState L β h}
    (hW : W ∈ hsAdjointDomain L α β h) : Wkp.value 3 (hsAdjLiftEta hW) = W.u :=
  hW.choose_spec.choose_spec.choose_spec.1

@[simp] theorem value_hsAdjLiftOmega {W : HirotaSatsumaState L β h}
    (hW : W ∈ hsAdjointDomain L α β h) : Wkp.value 3 (hsAdjLiftOmega hW) = W.v :=
  hW.choose_spec.choose_spec.choose_spec.2.1

@[simp] theorem value_hsAdjLiftTheta {W : HirotaSatsumaState L β h}
    (hW : W ∈ hsAdjointDomain L α β h) : W1p.value (hsAdjLiftTheta hW) = W.z :=
  hW.choose_spec.choose_spec.choose_spec.2.2.1

theorem firstOrder_hsAdjLiftEta_mem_w1p0 {W : HirotaSatsumaState L β h}
    (hW : W ∈ hsAdjointDomain L α β h) :
    Wkp.firstOrder 2 (hsAdjLiftEta hW) ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 :=
  hW.choose_spec.choose_spec.choose_spec.2.2.2.1

theorem firstOrder_hsAdjLiftOmega_mem_w1p0 {W : HirotaSatsumaState L β h}
    (hW : W ∈ hsAdjointDomain L α β h) :
    Wkp.firstOrder 2 (hsAdjLiftOmega hW) ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 :=
  hW.choose_spec.choose_spec.choose_spec.2.2.2.2.1

theorem derivRep_hsAdjLiftOmega_left {W : HirotaSatsumaState L β h}
    (hW : W ∈ hsAdjointDomain L α β h) :
    derivRepH3L (Fact.out : 0 < L) (hsAdjLiftOmega hW) ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩ =
      0 :=
  hW.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1

theorem intervalRepresentativeL_hsAdjLiftTheta_right {W : HirotaSatsumaState L β h}
    (hW : W ∈ hsAdjointDomain L α β h) :
    W1p.intervalRepresentativeL zero_lt_one (hsAdjLiftTheta hW) ⟨1, right_mem_Icc.2 zero_le_one⟩ =
      derivRepH3L (Fact.out : 0 < L) (hsAdjLiftOmega hW)
        ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩ :=
  hW.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1

theorem derivRep_hsAdjLiftEta_right {W : HirotaSatsumaState L β h}
    (hW : W ∈ hsAdjointDomain L α β h) :
    derivRepH3L (Fact.out : 0 < L) (hsAdjLiftEta hW) ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩ =
      2 * α * derivRepH3L (Fact.out : 0 < L) (hsAdjLiftOmega hW)
          ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩ +
        2 * β * W1p.intervalRepresentativeL zero_lt_one (hsAdjLiftTheta hW)
          ⟨0, left_mem_Icc.2 zero_le_one⟩ :=
  hW.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2

theorem hsAdjLiftEta_eq_of_value_eq {W : HirotaSatsumaState L β h}
    (hW : W ∈ hsAdjointDomain L α β h) {ηHat : IntervalH3 0 L}
    (hη : Wkp.value 3 ηHat = W.u) : hsAdjLiftEta hW = ηHat :=
  Wkp.ext 3 ((value_hsAdjLiftEta hW).trans hη.symm)

theorem hsAdjLiftOmega_eq_of_value_eq {W : HirotaSatsumaState L β h}
    (hW : W ∈ hsAdjointDomain L α β h) {ωHat : IntervalH3 0 L}
    (hω : Wkp.value 3 ωHat = W.v) : hsAdjLiftOmega hW = ωHat :=
  Wkp.ext 3 ((value_hsAdjLiftOmega hW).trans hω.symm)

theorem hsAdjLiftTheta_eq_of_value_eq {W : HirotaSatsumaState L β h}
    (hW : W ∈ hsAdjointDomain L α β h)
    {θHat : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (hθ : W1p.value θHat = W.z) : hsAdjLiftTheta hW = θHat :=
  W1p.ext_value ((value_hsAdjLiftTheta hW).trans hθ.symm)

private lemma hsAdjLiftEta_add {W₁ W₂ : HirotaSatsumaState L β h}
    (hW₁ : W₁ ∈ hsAdjointDomain L α β h) (hW₂ : W₂ ∈ hsAdjointDomain L α β h) :
    hsAdjLiftEta ((hsAdjointDomain L α β h).add_mem hW₁ hW₂) =
      hsAdjLiftEta hW₁ + hsAdjLiftEta hW₂ :=
  hsAdjLiftEta_eq_of_value_eq _ (by rw [Wkp.value_add, value_hsAdjLiftEta, value_hsAdjLiftEta]; rfl)

private lemma hsAdjLiftOmega_add {W₁ W₂ : HirotaSatsumaState L β h}
    (hW₁ : W₁ ∈ hsAdjointDomain L α β h) (hW₂ : W₂ ∈ hsAdjointDomain L α β h) :
    hsAdjLiftOmega ((hsAdjointDomain L α β h).add_mem hW₁ hW₂) =
      hsAdjLiftOmega hW₁ + hsAdjLiftOmega hW₂ :=
  hsAdjLiftOmega_eq_of_value_eq _
    (by rw [Wkp.value_add, value_hsAdjLiftOmega, value_hsAdjLiftOmega]; rfl)

private lemma hsAdjLiftTheta_add {W₁ W₂ : HirotaSatsumaState L β h}
    (hW₁ : W₁ ∈ hsAdjointDomain L α β h) (hW₂ : W₂ ∈ hsAdjointDomain L α β h) :
    hsAdjLiftTheta ((hsAdjointDomain L α β h).add_mem hW₁ hW₂) =
      hsAdjLiftTheta hW₁ + hsAdjLiftTheta hW₂ :=
  hsAdjLiftTheta_eq_of_value_eq _
    (by rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply,
      value_hsAdjLiftTheta, value_hsAdjLiftTheta]; rfl)

private lemma hsAdjLiftEta_smul (c : ℝ) {W : HirotaSatsumaState L β h}
    (hW : W ∈ hsAdjointDomain L α β h) :
    hsAdjLiftEta ((hsAdjointDomain L α β h).smul_mem c hW) = c • hsAdjLiftEta hW :=
  hsAdjLiftEta_eq_of_value_eq _ (by rw [Wkp.value_smul, value_hsAdjLiftEta]; rfl)

private lemma hsAdjLiftOmega_smul (c : ℝ) {W : HirotaSatsumaState L β h}
    (hW : W ∈ hsAdjointDomain L α β h) :
    hsAdjLiftOmega ((hsAdjointDomain L α β h).smul_mem c hW) = c • hsAdjLiftOmega hW :=
  hsAdjLiftOmega_eq_of_value_eq _ (by rw [Wkp.value_smul, value_hsAdjLiftOmega]; rfl)

private lemma hsAdjLiftTheta_smul (c : ℝ) {W : HirotaSatsumaState L β h}
    (hW : W ∈ hsAdjointDomain L α β h) :
    hsAdjLiftTheta ((hsAdjointDomain L α β h).smul_mem c hW) = c • hsAdjLiftTheta hW :=
  hsAdjLiftTheta_eq_of_value_eq _
    (by rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply, value_hsAdjLiftTheta]; rfl)

variable (L α β h)

/-- Formal adjoint unbounded linear operator $A^* : D(A^*) \subset H \to H$,
$A^*(\eta, \omega, \theta) = (-\frac{1}{2}\eta_{xxx}, \omega_{xxx}, \frac{1}{h}\theta_\rho)$. -/
@[expose] def hsAdjointGenerator :
    HirotaSatsumaState L β h →ₗ.[ℝ] HirotaSatsumaState L β h where
  domain := hsAdjointDomain L α β h
  toFun :=
    { toFun := fun W ↦
        { u := -(1 / 2 : ℝ) • thirdDerivLpL 0 L (hsAdjLiftEta W.2)
          v := thirdDerivLpL 0 L (hsAdjLiftOmega W.2)
          z := (1 / h) • W1p.gradient (hsAdjLiftTheta W.2) }
      map_add' := fun W₁ W₂ ↦ by
        ext1
        · rw [HirotaSatsumaState.u_add, hsAdjLiftEta_add W₁.2 W₂.2, map_add, smul_add]
        · rw [HirotaSatsumaState.v_add, hsAdjLiftOmega_add W₁.2 W₂.2, map_add]
        · rw [HirotaSatsumaState.z_add, hsAdjLiftTheta_add W₁.2 W₂.2, W1p.gradient_add, smul_add]
      map_smul' := fun c W ↦ by
        ext1
        · rw [HirotaSatsumaState.u_smul, RingHom.id_apply, hsAdjLiftEta_smul c W.2, map_smul,
            smul_comm]
        · rw [HirotaSatsumaState.v_smul, RingHom.id_apply, hsAdjLiftOmega_smul c W.2, map_smul]
        · rw [HirotaSatsumaState.z_smul, RingHom.id_apply, hsAdjLiftTheta_smul c W.2,
            ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply, smul_comm] }

@[simp] theorem hsAdjointGenerator_domain :
    (hsAdjointGenerator L α β h).domain = hsAdjointDomain L α β h := by rfl

@[simp] theorem hsAdjointGenerator_u (W : (hsAdjointGenerator L α β h).domain) :
    (hsAdjointGenerator L α β h W).u = -(1 / 2 : ℝ) • thirdDerivLpL 0 L (hsAdjLiftEta W.2) := by
  rfl

@[simp] theorem hsAdjointGenerator_v (W : (hsAdjointGenerator L α β h).domain) :
    (hsAdjointGenerator L α β h W).v = thirdDerivLpL 0 L (hsAdjLiftOmega W.2) := by rfl

@[simp] theorem hsAdjointGenerator_z (W : (hsAdjointGenerator L α β h).domain) :
    (hsAdjointGenerator L α β h W).z = (1 / h) • W1p.gradient (hsAdjLiftTheta W.2) := by rfl

/-! ### Density of $D(A)$ and $D(A^*)$ in $H$ -/

private lemma l2_inner_eq_setIntegral {a b : ℝ}
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫_ℝ = ∫ x in Ioo a b, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma eq_zero_of_testFunction_inner_eq_zero {a b : ℝ}
    (f : Lp ℝ 2 (volume.restrict (Ioo a b)))
    (hf : ∀ φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ),
      ⟪W1p.value (W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 φ), f⟫_ℝ = 0) :
    f = 0 := by
  apply Lp.ext
  have hzero : ∀ᵐ x ∂volume.restrict (Ioo a b), f x = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (Lp.locallyIntegrableOn f (by simp)) fun g hg hgc hgs ↦ ?_
    let φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ) := ⟨g, hg, hgc, hgs⟩
    have hinner := hf φ
    rw [l2_inner_eq_setIntegral, W1p.value_ofTestFunctionₗ] at hinner
    calc
      ∫ x, g x • f x = ∫ x in Ioo a b, g x • f x := by
        rw [← integral_indicator measurableSet_Ioo]
        congr 1
        symm
        refine Set.indicator_eq_self.2 ?_
        exact (Function.support_smul_subset_left g fun x ↦ f x).trans
          ((subset_tsupport g).trans hgs)
      _ = 0 := by
        rw [← hinner]
        refine integral_congr_ae ?_
        filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
        rw [hx, smul_eq_mul]
        rfl
  filter_upwards [hzero, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with x hx1 hx2
  rw [hx1, hx2, Pi.zero_apply]

private lemma exists_testFunction_lift_eq_ofTestFunction {a b : ℝ} (hab : a < b)
    (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    ∃ uHat : IntervalH3 a b,
      Wkp.value 3 uHat = W1p.value (W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 φ) ∧
      Wkp.firstOrder 2 uHat ∈ w1p0Submodule volume ⟨Ioo a b, isOpen_Ioo⟩ 2 ∧
      derivRepH3L hab uHat ⟨a, left_mem_Icc.2 hab.le⟩ = 0 ∧
      derivRepH3L hab uHat ⟨b, right_mem_Icc.2 hab.le⟩ = 0 := by
  obtain ⟨uHat, hu_w1p0, h0, -, -, -, hd1a, hd1b, -, -⟩ :=
    exists_intervalH3_of_testFunction hab φ
  refine ⟨uHat, ?_, hu_w1p0, hd1a, hd1b⟩
  apply Lp.ext
  rw [W1p.value_ofTestFunctionₗ]
  filter_upwards [value_ae_eq_valRepH3L hab uHat, testFunctionLp_apply_ae (mu := volume) 2 φ,
    ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxI
  rw [hx1, projIcc_of_mem hab.le (Ioo_subset_Icc_self hxI),
    h0 ⟨x, Ioo_subset_Icc_self hxI⟩, hx2]

omit [Fact (0 < L)] in
private lemma dense_of_testFunction_components [Fact (0 < β)] [Fact (0 < h)]
    (D : Submodule ℝ (HirotaSatsumaState L β h))
    (hmem : ∀ (φu φv : 𝓓((⟨Ioo 0 L, isOpen_Ioo⟩ : Opens ℝ), ℝ))
      (φz : 𝓓((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ), ℝ)),
      (⟨W1p.value (W1p.ofTestFunctionₗ volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 φu),
        W1p.value (W1p.ofTestFunctionₗ volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 φv),
        W1p.value (W1p.ofTestFunctionₗ volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 φz)⟩ :
          HirotaSatsumaState L β h) ∈ D) :
    Dense (D : Set (HirotaSatsumaState L β h)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro W hW
  have hval0L : W1p.value (0 : TauCeti.W1p volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) = 0 := by
    rw [← W1p.valueL_apply, map_zero]
  have hval01 : W1p.value (0 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) = 0 := by
    rw [← W1p.valueL_apply, map_zero]
  have hu : W.u = 0 := eq_zero_of_testFunction_inner_eq_zero W.u fun φu ↦ by
    have h0 := hW _ (hmem φu 0 0)
    rw [HirotaSatsumaState.inner_def] at h0
    dsimp only at h0
    rw [map_zero, map_zero, hval0L, hval01, inner_zero_left, inner_zero_left,
      mul_zero, add_zero, add_zero] at h0
    exact h0
  have hv : W.v = 0 := eq_zero_of_testFunction_inner_eq_zero W.v fun φv ↦ by
    have h0 := hW _ (hmem 0 φv 0)
    rw [HirotaSatsumaState.inner_def] at h0
    dsimp only at h0
    rw [map_zero, map_zero, hval0L, hval01, inner_zero_left, inner_zero_left,
      mul_zero, zero_add, add_zero] at h0
    exact h0
  have hz : W.z = 0 := eq_zero_of_testFunction_inner_eq_zero W.z fun φz ↦ by
    have h0 := hW _ (hmem 0 0 φz)
    rw [HirotaSatsumaState.inner_def] at h0
    dsimp only at h0
    rw [map_zero, hval0L, inner_zero_left, inner_zero_left, zero_add, zero_add] at h0
    have hβh : β * h ≠ 0 := (mul_pos (Fact.out : 0 < β) (Fact.out : 0 < h)).ne'
    exact (mul_eq_zero.mp h0).resolve_left hβh
  ext1 <;> assumption

/-- The primal generator domain `hsGeneratorDomain L α β h` is dense in $H$. -/
theorem dense_hsGeneratorDomain [Fact (0 < β)] [Fact (0 < h)] :
    Dense (hsGeneratorDomain L α β h : Set (HirotaSatsumaState L β h)) := by
  let hL : 0 < L := Fact.out
  refine dense_of_testFunction_components L β h _ fun φu φv φz ↦ ?_
  obtain ⟨uHat, hu_eq, hu0, huda, hudb⟩ := exists_testFunction_lift_eq_ofTestFunction hL φu
  obtain ⟨vHat, hv_eq, hv0, -, hvdb⟩ := exists_testFunction_lift_eq_ofTestFunction hL φv
  let zHat : DelayH1 := W1p.ofTestFunctionₗ volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 φz
  have hz0 : zHat ∈ w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    W1p.ofTestFunctionₗ_mem_w1p0Submodule φz
  have hza : W1p.intervalRepresentativeL zero_lt_one zHat ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 :=
    intervalRepresentativeL_left_of_mem_w1p0Submodule zero_lt_one hz0
  have hzb : W1p.intervalRepresentativeL zero_lt_one zHat ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 :=
    intervalRepresentativeL_right_of_mem_w1p0Submodule zero_lt_one hz0
  refine ⟨uHat, vHat, zHat, hu_eq, hv_eq, rfl, hu0, hv0, huda, ?_, ?_⟩
  · rw [hza, hudb]
  · rw [hvdb, hudb, hzb]
    ring

/-- The adjoint generator domain `hsAdjointDomain L α β h` is dense in $H$. -/
theorem dense_hsAdjointDomain [Fact (0 < β)] [Fact (0 < h)] :
    Dense (hsAdjointDomain L α β h : Set (HirotaSatsumaState L β h)) := by
  let hL : 0 < L := Fact.out
  refine dense_of_testFunction_components L β h _ fun φη φω φθ ↦ ?_
  obtain ⟨ηHat, hη_eq, hη0, -, hηdb⟩ := exists_testFunction_lift_eq_ofTestFunction hL φη
  obtain ⟨ωHat, hω_eq, hω0, hωda, hωdb⟩ := exists_testFunction_lift_eq_ofTestFunction hL φω
  let θHat : DelayH1 := W1p.ofTestFunctionₗ volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 φθ
  have hθ0 : θHat ∈ w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    W1p.ofTestFunctionₗ_mem_w1p0Submodule φθ
  have hθa : W1p.intervalRepresentativeL zero_lt_one θHat ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 :=
    intervalRepresentativeL_left_of_mem_w1p0Submodule zero_lt_one hθ0
  have hθb : W1p.intervalRepresentativeL zero_lt_one θHat ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 :=
    intervalRepresentativeL_right_of_mem_w1p0Submodule zero_lt_one hθ0
  refine ⟨ηHat, ωHat, θHat, hη_eq, hω_eq, rfl, hη0, hω0, hωda, ?_, ?_⟩
  · rw [hθb, hωdb]
  · rw [hηdb, hωdb, hθa]
    ring

/-! ### Closedness of the primal generator $A$ -/

/-- The primal generator `hsGenerator L α β h` is a closed unbounded linear operator in $H$. -/
theorem isClosed_hsGenerator [Fact (0 < β)] [Fact (0 < h)] :
    (hsGenerator L α β h).IsClosed := by
  let hL : 0 < L := Fact.out
  have hh : 0 < h := Fact.out
  have hh0 : h ≠ 0 := hh.ne'
  refine IsSeqClosed.isClosed fun p q hp htend ↦ ?_
  choose xn hxn_eq hAp using fun n ↦ (LinearPMap.mem_graph_iff (hsGenerator L α β h)).mp (hp n)
  have hUn : ∀ n, (p n).1 ∈ hsGeneratorDomain L α β h := fun n ↦ hxn_eq n ▸ (xn n).2
  have hAp' : ∀ n, hsGenerator L α β h ⟨(p n).1, hUn n⟩ = (p n).2 := by
    intro n
    have hsub : (⟨(p n).1, hUn n⟩ : (hsGenerator L α β h).domain) = xn n :=
      Subtype.ext (hxn_eq n).symm
    rw [hsub]
    exact hAp n
  let uHat : ℕ → IntervalH3 0 L := fun n ↦ hsLiftU (hUn n)
  let vHat : ℕ → IntervalH3 0 L := fun n ↦ hsLiftV (hUn n)
  let zHat : ℕ → DelayH1 := fun n ↦ hsLiftZ (hUn n)
  have htend1 : Tendsto (fun n ↦ (p n).1) atTop (𝓝 q.1) :=
    continuous_fst.continuousAt.tendsto.comp htend
  have htend2 : Tendsto (fun n ↦ (p n).2) atTop (𝓝 q.2) :=
    continuous_snd.continuousAt.tendsto.comp htend
  have hu1_tend : Tendsto (fun n ↦ (p n).1.u) atTop (𝓝 q.1.u) := by
    simpa only [Function.comp_def, HirotaSatsumaState.uCLM_apply] using
      (HirotaSatsumaState.uCLM (L := L) (β := β) (h := h)).continuous.continuousAt.tendsto.comp
        htend1
  have hv1_tend : Tendsto (fun n ↦ (p n).1.v) atTop (𝓝 q.1.v) := by
    simpa only [Function.comp_def, HirotaSatsumaState.vCLM_apply] using
      (HirotaSatsumaState.vCLM (L := L) (β := β) (h := h)).continuous.continuousAt.tendsto.comp
        htend1
  have hz1_tend : Tendsto (fun n ↦ (p n).1.z) atTop (𝓝 q.1.z) := by
    simpa only [Function.comp_def, HirotaSatsumaState.zCLM_apply] using
      (HirotaSatsumaState.zCLM (L := L) (β := β) (h := h)).continuous.continuousAt.tendsto.comp
        htend1
  have hu2_tend : Tendsto (fun n ↦ (p n).2.u) atTop (𝓝 q.2.u) := by
    simpa only [Function.comp_def, HirotaSatsumaState.uCLM_apply] using
      (HirotaSatsumaState.uCLM (L := L) (β := β) (h := h)).continuous.continuousAt.tendsto.comp
        htend2
  have hv2_tend : Tendsto (fun n ↦ (p n).2.v) atTop (𝓝 q.2.v) := by
    simpa only [Function.comp_def, HirotaSatsumaState.vCLM_apply] using
      (HirotaSatsumaState.vCLM (L := L) (β := β) (h := h)).continuous.continuousAt.tendsto.comp
        htend2
  have hz2_tend : Tendsto (fun n ↦ (p n).2.z) atTop (𝓝 q.2.z) := by
    simpa only [Function.comp_def, HirotaSatsumaState.zCLM_apply] using
      (HirotaSatsumaState.zCLM (L := L) (β := β) (h := h)).continuous.continuousAt.tendsto.comp
        htend2
  obtain ⟨C, hC, hCbound⟩ := exists_norm_intervalH3_le_add_norm_thirdDerivLpL hL
  have hcauchy_u : CauchySeq uHat := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc1 := hu1_tend.cauchySeq
    have hc2 := hu2_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hc1 hc2
    obtain ⟨N₁, hN₁⟩ := hc1 (ε / (2 * C)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hc2 (ε / (4 * C)) (by positivity)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hval : Wkp.value 3 (uHat m - uHat n) = (p m).1.u - (p n).1.u := by
      rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
      simp only [uHat, value_hsLiftU]
    have hd3m : thirdDerivLpL 0 L (uHat m) = (2 : ℝ) • (p m).2.u := by
      have hAp_u : (1 / 2 : ℝ) • thirdDerivLpL 0 L (uHat m) = (p m).2.u :=
        congrArg HirotaSatsumaState.u (hAp' m)
      rw [← hAp_u, smul_smul]
      norm_num
    have hd3n : thirdDerivLpL 0 L (uHat n) = (2 : ℝ) • (p n).2.u := by
      have hAp_u : (1 / 2 : ℝ) • thirdDerivLpL 0 L (uHat n) = (p n).2.u :=
        congrArg HirotaSatsumaState.u (hAp' n)
      rw [← hAp_u, smul_smul]
      norm_num
    have hd3 : thirdDerivLpL 0 L (uHat m - uHat n) = (2 : ℝ) • ((p m).2.u - (p n).2.u) := by
      rw [map_sub, hd3m, hd3n, smul_sub]
    have hb := hCbound (uHat m - uHat n)
    rw [hval, hd3, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hb
    have h1 : ‖(p m).1.u - (p n).1.u‖ < ε / (2 * C) := by
      simpa only [dist_eq_norm] using hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have h2 : ‖(p m).2.u - (p n).2.u‖ < ε / (4 * C) := by
      simpa only [dist_eq_norm] using hN₂ m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    calc ‖uHat m - uHat n‖
        ≤ C * (‖(p m).1.u - (p n).1.u‖ + 2 * ‖(p m).2.u - (p n).2.u‖) := hb
      _ < C * (ε / (2 * C) + 2 * (ε / (4 * C))) := by gcongr
      _ = ε := by field_simp [hC.ne']; ring
  have hcauchy_v : CauchySeq vHat := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc1 := hv1_tend.cauchySeq
    have hc2 := hv2_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hc1 hc2
    obtain ⟨N₁, hN₁⟩ := hc1 (ε / (2 * C)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hc2 (ε / (2 * C)) (by positivity)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hval : Wkp.value 3 (vHat m - vHat n) = (p m).1.v - (p n).1.v := by
      rw [← Wkp.valueL_apply, map_sub, Wkp.valueL_apply, Wkp.valueL_apply]
      simp only [vHat, value_hsLiftV]
    have hd3m : thirdDerivLpL 0 L (vHat m) = -(p m).2.v := by
      have hAp_v : -(thirdDerivLpL 0 L (vHat m)) = (p m).2.v :=
        congrArg HirotaSatsumaState.v (hAp' m)
      rw [← hAp_v, neg_neg]
    have hd3n : thirdDerivLpL 0 L (vHat n) = -(p n).2.v := by
      have hAp_v : -(thirdDerivLpL 0 L (vHat n)) = (p n).2.v :=
        congrArg HirotaSatsumaState.v (hAp' n)
      rw [← hAp_v, neg_neg]
    have hd3 : thirdDerivLpL 0 L (vHat m - vHat n) = -((p m).2.v - (p n).2.v) := by
      rw [map_sub, hd3m, hd3n]; abel
    have hb := hCbound (vHat m - vHat n)
    rw [hval, hd3, norm_neg] at hb
    have h1 : ‖(p m).1.v - (p n).1.v‖ < ε / (2 * C) := by
      simpa only [dist_eq_norm] using hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have h2 : ‖(p m).2.v - (p n).2.v‖ < ε / (2 * C) := by
      simpa only [dist_eq_norm] using hN₂ m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    calc ‖vHat m - vHat n‖
        ≤ C * (‖(p m).1.v - (p n).1.v‖ + ‖(p m).2.v - (p n).2.v‖) := hb
      _ < C * (ε / (2 * C) + ε / (2 * C)) := by gcongr
      _ = ε := by field_simp [hC.ne']; ring
  have hcauchy_z : CauchySeq zHat := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc1 := hz1_tend.cauchySeq
    have hc2 := hz2_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hc1 hc2
    obtain ⟨N₁, hN₁⟩ := hc1 (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hc2 (ε / (2 * h)) (by positivity)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hval : W1p.value (zHat m - zHat n) = (p m).1.z - (p n).1.z := by
      rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
      simp only [zHat, value_hsLiftZ]
    have hgm : W1p.gradient (zHat m) = (-h) • (p m).2.z := by
      have hAp_z : -(1 / h) • W1p.gradient (zHat m) = (p m).2.z :=
        congrArg HirotaSatsumaState.z (hAp' m)
      rw [← hAp_z, smul_smul]
      have hmul : -h * -(1 / h) = 1 := by field_simp [hh0]
      rw [hmul, one_smul]
    have hgn : W1p.gradient (zHat n) = (-h) • (p n).2.z := by
      have hAp_z : -(1 / h) • W1p.gradient (zHat n) = (p n).2.z :=
        congrArg HirotaSatsumaState.z (hAp' n)
      rw [← hAp_z, smul_smul]
      have hmul : -h * -(1 / h) = 1 := by field_simp [hh0]
      rw [hmul, one_smul]
    have hg : W1p.gradient (zHat m - zHat n) = (-h) • ((p m).2.z - (p n).2.z) := by
      rw [W1p.gradient_sub, hgm, hgn, smul_sub]
    have hb := W1p.norm_le_norm_value_add_norm_gradient (zHat m - zHat n)
    rw [hval, hg, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hh] at hb
    have h1 : ‖(p m).1.z - (p n).1.z‖ < ε / 2 := by
      simpa only [dist_eq_norm] using hN₁ m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have h2 : ‖(p m).2.z - (p n).2.z‖ < ε / (2 * h) := by
      simpa only [dist_eq_norm] using hN₂ m (le_of_max_le_right hm) n (le_of_max_le_right hn)
    calc ‖zHat m - zHat n‖
        ≤ ‖(p m).1.z - (p n).1.z‖ + h * ‖(p m).2.z - (p n).2.z‖ := hb
      _ < ε / 2 + h * (ε / (2 * h)) := by gcongr
      _ = ε := by field_simp [hh0]; ring
  obtain ⟨uInf, huInf⟩ := cauchySeq_tendsto_of_complete hcauchy_u
  obtain ⟨vInf, hvInf⟩ := cauchySeq_tendsto_of_complete hcauchy_v
  obtain ⟨zInf, hzInf⟩ := cauchySeq_tendsto_of_complete hcauchy_z
  have huInf_val : Wkp.value 3 uInf = q.1.u := by
    have ht : Tendsto (fun n ↦ Wkp.value 3 (uHat n)) atTop (𝓝 (Wkp.value 3 uInf)) := by
      simp_rw [← Wkp.valueL_apply]
      exact (Wkp.valueL 3).continuous.continuousAt.tendsto.comp huInf
    refine tendsto_nhds_unique ht ?_
    simpa only [uHat, value_hsLiftU] using hu1_tend
  have hvInf_val : Wkp.value 3 vInf = q.1.v := by
    have ht : Tendsto (fun n ↦ Wkp.value 3 (vHat n)) atTop (𝓝 (Wkp.value 3 vInf)) := by
      simp_rw [← Wkp.valueL_apply]
      exact (Wkp.valueL 3).continuous.continuousAt.tendsto.comp hvInf
    refine tendsto_nhds_unique ht ?_
    simpa only [vHat, value_hsLiftV] using hv1_tend
  have hzInf_val : W1p.value zInf = q.1.z := by
    have ht : Tendsto (fun n ↦ W1p.value (zHat n)) atTop (𝓝 (W1p.value zInf)) := by
      simpa only [Function.comp_def, W1p.valueL_apply] using
        W1p.valueL.continuous.continuousAt.tendsto.comp hzInf
    refine tendsto_nhds_unique ht ?_
    simpa only [zHat, value_hsLiftZ] using hz1_tend
  have huInf_w1p0 : Wkp.firstOrder 2 uInf ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
    have ht : Tendsto (fun n ↦ Wkp.firstOrder 2 (uHat n)) atTop (𝓝 (Wkp.firstOrder 2 uInf)) := by
      simpa only [Function.comp_def, Wkp.firstOrderL_apply 2] using
        (Wkp.firstOrderL 2).continuous.continuousAt.tendsto.comp huInf
    exact (w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2).isClosed.mem_of_tendsto ht
      (Eventually.of_forall fun n ↦ firstOrder_hsLiftU_mem_w1p0 (hUn n))
  have hvInf_w1p0 : Wkp.firstOrder 2 vInf ∈ w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
    have ht : Tendsto (fun n ↦ Wkp.firstOrder 2 (vHat n)) atTop (𝓝 (Wkp.firstOrder 2 vInf)) := by
      simpa only [Function.comp_def, Wkp.firstOrderL_apply 2] using
        (Wkp.firstOrderL 2).continuous.continuousAt.tendsto.comp hvInf
    exact (w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2).isClosed.mem_of_tendsto ht
      (Eventually.of_forall fun n ↦ firstOrder_hsLiftV_mem_w1p0 (hUn n))
  have hder_u_tend : ∀ x : Icc 0 L,
      Tendsto (fun n ↦ derivRepH3L hL (uHat n) x) atTop (𝓝 (derivRepH3L hL uInf x)) := fun x ↦
    ((ContinuousMap.evalCLM ℝ x).continuous.comp
      (derivRepH3L hL).continuous).continuousAt.tendsto.comp huInf
  have hder_v_tend : ∀ x : Icc 0 L,
      Tendsto (fun n ↦ derivRepH3L hL (vHat n) x) atTop (𝓝 (derivRepH3L hL vInf x)) := fun x ↦
    ((ContinuousMap.evalCLM ℝ x).continuous.comp
      (derivRepH3L hL).continuous).continuousAt.tendsto.comp hvInf
  have hrep_z_tend : ∀ x : Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ W1p.intervalRepresentativeL zero_lt_one (zHat n) x) atTop
        (𝓝 (W1p.intervalRepresentativeL zero_lt_one zInf x)) := fun x ↦
    ((ContinuousMap.evalCLM ℝ x).continuous.comp
      (W1p.intervalRepresentativeL zero_lt_one).continuous).continuousAt.tendsto.comp hzInf
  have hbc1 : derivRepH3L hL uInf ⟨0, left_mem_Icc.2 hL.le⟩ = 0 := by
    refine tendsto_nhds_unique (hder_u_tend ⟨0, left_mem_Icc.2 hL.le⟩) ?_
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)).congr
      fun n ↦ (derivRep_hsLiftU_left (hUn n)).symm
  have hbc2 : W1p.intervalRepresentativeL zero_lt_one zInf ⟨0, left_mem_Icc.2 zero_le_one⟩ =
      derivRepH3L hL uInf ⟨L, right_mem_Icc.2 hL.le⟩ := by
    refine tendsto_nhds_unique (hrep_z_tend ⟨0, left_mem_Icc.2 zero_le_one⟩) ?_
    exact (hder_u_tend ⟨L, right_mem_Icc.2 hL.le⟩).congr
      fun n ↦ (intervalRepresentativeL_hsLiftZ_left (hUn n)).symm
  have hbc3 : derivRepH3L hL vInf ⟨L, right_mem_Icc.2 hL.le⟩ =
      α * derivRepH3L hL uInf ⟨L, right_mem_Icc.2 hL.le⟩ +
        β * W1p.intervalRepresentativeL zero_lt_one zInf ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
    refine tendsto_nhds_unique (hder_v_tend ⟨L, right_mem_Icc.2 hL.le⟩) ?_
    have hrhs := ((hder_u_tend ⟨L, right_mem_Icc.2 hL.le⟩).const_mul α).add
      ((hrep_z_tend ⟨1, right_mem_Icc.2 zero_le_one⟩).const_mul β)
    exact hrhs.congr fun n ↦ (derivRep_hsLiftV_right (hUn n)).symm
  have hq1 : q.1 ∈ hsGeneratorDomain L α β h :=
    ⟨uInf, vInf, zInf, huInf_val, hvInf_val, hzInf_val, huInf_w1p0, hvInf_w1p0, hbc1, hbc2, hbc3⟩
  change q ∈ (hsGenerator L α β h).graph
  rw [LinearPMap.mem_graph_iff]
  refine ⟨⟨q.1, hq1⟩, rfl, ?_⟩
  have hu_eq : hsLiftU hq1 = uInf := hsLiftU_eq_of_value_eq hq1 huInf_val
  have hv_eq : hsLiftV hq1 = vInf := hsLiftV_eq_of_value_eq hq1 hvInf_val
  have hz_eq : hsLiftZ hq1 = zInf := hsLiftZ_eq_of_value_eq hq1 hzInf_val
  ext1
  · rw [hsGenerator_u, hu_eq]
    refine tendsto_nhds_unique
      (((thirdDerivLpL 0 L).continuous.const_smul (1 / 2 : ℝ)).continuousAt.tendsto.comp huInf) ?_
    exact hu2_tend.congr'
      (Eventually.of_forall fun n ↦ (congrArg HirotaSatsumaState.u (hAp' n)).symm)
  · rw [hsGenerator_v, hv_eq]
    refine tendsto_nhds_unique
      ((thirdDerivLpL 0 L).continuous.neg.continuousAt.tendsto.comp hvInf) ?_
    exact hv2_tend.congr'
      (Eventually.of_forall fun n ↦ (congrArg HirotaSatsumaState.v (hAp' n)).symm)
  · rw [hsGenerator_z, hz_eq]
    have ht : Tendsto (fun n ↦ -(1 / h) • W1p.gradient (zHat n)) atTop
        (𝓝 (-(1 / h) • W1p.gradient zInf)) := by
      simp_rw [← W1p.gradientL_apply]
      exact (W1p.gradientL.continuous.const_smul (-(1 / h))).continuousAt.tendsto.comp hzInf
    refine tendsto_nhds_unique ht ?_
    exact hz2_tend.congr'
      (Eventually.of_forall fun n ↦ (congrArg HirotaSatsumaState.z (hAp' n)).symm)

/-! ### Formal adjointness and dissipativity of $A$ and $A^*$ -/

/-- Formal adjoint identity `⟪A* W, U⟫_H = ⟪W, A U⟫_H` for all `W ∈ D(A*)` and `U ∈ D(A)`. -/
theorem isFormalAdjoint_hsAdjointGenerator [Fact (0 < β)] [Fact (0 < h)] :
    (hsAdjointGenerator L α β h).IsFormalAdjoint (hsGenerator L α β h) := by
  intro W U
  let hL : 0 < L := Fact.out
  have hh0 : h ≠ 0 := (Fact.out : 0 < h).ne'
  let hW : (W : HirotaSatsumaState L β h) ∈ hsAdjointDomain L α β h := W.2
  let hU : (U : HirotaSatsumaState L β h) ∈ hsGeneratorDomain L α β h := U.2
  have hLHS : ⟪hsAdjointGenerator L α β h W, (U : HirotaSatsumaState L β h)⟫_ℝ =
      -(1 / 2 : ℝ) * (∫ x in Ioo 0 L, thirdDerivLpL 0 L (hsAdjLiftEta hW) x *
          Wkp.value 3 (hsLiftU hU) x) +
        (∫ x in Ioo 0 L, thirdDerivLpL 0 L (hsAdjLiftOmega hW) x *
          Wkp.value 3 (hsLiftV hU) x) +
        β * (∫ ρ in Ioo (0 : ℝ) 1, W1p.gradient (hsAdjLiftTheta hW) ρ *
          W1p.value (hsLiftZ hU) ρ) := by
    rw [HirotaSatsumaState.inner_def, hsAdjointGenerator_u, hsAdjointGenerator_v,
      hsAdjointGenerator_z, ← value_hsLiftU hU, ← value_hsLiftV hU, ← value_hsLiftZ hU,
      inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      l2_inner_eq_setIntegral, l2_inner_eq_setIntegral, l2_inner_eq_setIntegral]
    have hbh : β * h * ((1 / h) * ∫ ρ in Ioo (0 : ℝ) 1, W1p.gradient (hsAdjLiftTheta hW) ρ *
        W1p.value (hsLiftZ hU) ρ) =
        β * (∫ ρ in Ioo (0 : ℝ) 1, W1p.gradient (hsAdjLiftTheta hW) ρ *
          W1p.value (hsLiftZ hU) ρ) := by
      field_simp [hh0]
    rw [hbh]
  have hRHS : ⟪(W : HirotaSatsumaState L β h), hsGenerator L α β h U⟫_ℝ =
      (1 / 2 : ℝ) * (∫ x in Ioo 0 L, Wkp.value 3 (hsAdjLiftEta hW) x *
          thirdDerivLpL 0 L (hsLiftU hU) x) -
        (∫ x in Ioo 0 L, Wkp.value 3 (hsAdjLiftOmega hW) x *
          thirdDerivLpL 0 L (hsLiftV hU) x) -
        β * (∫ ρ in Ioo (0 : ℝ) 1, W1p.value (hsAdjLiftTheta hW) ρ *
          W1p.gradient (hsLiftZ hU) ρ) := by
    rw [HirotaSatsumaState.inner_def, hsGenerator_u, hsGenerator_v, hsGenerator_z,
      ← value_hsAdjLiftEta hW, ← value_hsAdjLiftOmega hW, ← value_hsAdjLiftTheta hW,
      inner_smul_right, inner_neg_right, inner_smul_right,
      l2_inner_eq_setIntegral, l2_inner_eq_setIntegral, l2_inner_eq_setIntegral]
    have hbh : β * h * (-(1 / h) * ∫ ρ in Ioo (0 : ℝ) 1, W1p.value (hsAdjLiftTheta hW) ρ *
        W1p.gradient (hsLiftZ hU) ρ) =
        -(β * (∫ ρ in Ioo (0 : ℝ) 1, W1p.value (hsAdjLiftTheta hW) ρ *
          W1p.gradient (hsLiftZ hU) ρ)) := by
      field_simp [hh0]
    rw [hbh]
    ring
  have hibp_u := setIntegral_thirdDerivLpL_mul_value hL (hsAdjLiftEta hW) (hsLiftU hU)
  rw [valRepH3L_left_of_mem_w1p0 hL (firstOrder_hsAdjLiftEta_mem_w1p0 hW),
    valRepH3L_right_of_mem_w1p0 hL (firstOrder_hsAdjLiftEta_mem_w1p0 hW),
    valRepH3L_left_of_mem_w1p0 hL (firstOrder_hsLiftU_mem_w1p0 hU),
    valRepH3L_right_of_mem_w1p0 hL (firstOrder_hsLiftU_mem_w1p0 hU),
    derivRep_hsLiftU_left hU] at hibp_u
  have hibp_v := setIntegral_thirdDerivLpL_mul_value hL (hsAdjLiftOmega hW) (hsLiftV hU)
  rw [valRepH3L_left_of_mem_w1p0 hL (firstOrder_hsAdjLiftOmega_mem_w1p0 hW),
    valRepH3L_right_of_mem_w1p0 hL (firstOrder_hsAdjLiftOmega_mem_w1p0 hW),
    valRepH3L_left_of_mem_w1p0 hL (firstOrder_hsLiftV_mem_w1p0 hU),
    valRepH3L_right_of_mem_w1p0 hL (firstOrder_hsLiftV_mem_w1p0 hU),
    derivRep_hsAdjLiftOmega_left hW] at hibp_v
  have hibp_z := setIntegral_value_mul_gradient_add_gradient_mul_value zero_lt_one
    (hsLiftZ hU) (hsAdjLiftTheta hW)
  have hz_rel : ∫ ρ in Ioo (0 : ℝ) 1,
        W1p.gradient (hsAdjLiftTheta hW) ρ * W1p.value (hsLiftZ hU) ρ =
      W1p.intervalRepresentativeL zero_lt_one (hsLiftZ hU) ⟨1, right_mem_Icc.2 zero_le_one⟩ *
          W1p.intervalRepresentativeL zero_lt_one (hsAdjLiftTheta hW)
            ⟨1, right_mem_Icc.2 zero_le_one⟩ -
        W1p.intervalRepresentativeL zero_lt_one (hsLiftZ hU) ⟨0, left_mem_Icc.2 zero_le_one⟩ *
          W1p.intervalRepresentativeL zero_lt_one (hsAdjLiftTheta hW)
            ⟨0, left_mem_Icc.2 zero_le_one⟩ -
        (∫ ρ in Ioo (0 : ℝ) 1,
          W1p.value (hsAdjLiftTheta hW) ρ * W1p.gradient (hsLiftZ hU) ρ) := by
    have hc1 : ∫ ρ in Ioo (0 : ℝ) 1,
          W1p.value (hsLiftZ hU) ρ * W1p.gradient (hsAdjLiftTheta hW) ρ =
        ∫ ρ in Ioo (0 : ℝ) 1,
          W1p.gradient (hsAdjLiftTheta hW) ρ * W1p.value (hsLiftZ hU) ρ :=
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
    have hc2 : ∫ ρ in Ioo (0 : ℝ) 1,
          W1p.gradient (hsLiftZ hU) ρ * W1p.value (hsAdjLiftTheta hW) ρ =
        ∫ ρ in Ioo (0 : ℝ) 1,
          W1p.value (hsAdjLiftTheta hW) ρ * W1p.gradient (hsLiftZ hU) ρ :=
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
    linarith [hibp_z, hc1, hc2]
  change ⟪hsAdjointGenerator L α β h W, (U : HirotaSatsumaState L β h)⟫_ℝ =
    ⟪(W : HirotaSatsumaState L β h), hsGenerator L α β h U⟫_ℝ
  have hbc_z0 := intervalRepresentativeL_hsLiftZ_left hU
  have hbc_vL := derivRep_hsLiftV_right hU
  have hbc_θ1 := intervalRepresentativeL_hsAdjLiftTheta_right hW
  have hbc_ηL := derivRep_hsAdjLiftEta_right hW
  rw [hLHS, hRHS, hibp_u, hibp_v, hz_rel, hbc_z0, hbc_vL, hbc_θ1, hbc_ηL]
  ring

/-- Exact boundary quadratic-form identity for the primal generator quadratic form
`⟪A U, U⟫_H` on `U ∈ D(A)`. -/
theorem inner_hsGenerator_self_eq [Fact (0 < β)] [Fact (0 < h)]
    (U : (hsGenerator L α β h).domain) :
    ⟪hsGenerator L α β h U, (U : HirotaSatsumaState L β h)⟫_ℝ =
      (1 / 2) * quadForm2 (boundaryMatrix α β)
          (derivRepH3L (Fact.out : 0 < L) (hsLiftU U.2)
            ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩)
          (W1p.intervalRepresentativeL zero_lt_one (hsLiftZ U.2)
            ⟨1, right_mem_Icc.2 zero_le_one⟩) -
        (1 / 2) * (derivRepH3L (Fact.out : 0 < L) (hsLiftV U.2)
          ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩) ^ 2 := by
  let hL : 0 < L := Fact.out
  have hh0 : h ≠ 0 := (Fact.out : 0 < h).ne'
  let hU : (U : HirotaSatsumaState L β h) ∈ hsGeneratorDomain L α β h := U.2
  rw [HirotaSatsumaState.inner_def, hsGenerator_u, hsGenerator_v, hsGenerator_z,
    ← value_hsLiftU hU, ← value_hsLiftV hU, ← value_hsLiftZ hU,
    inner_smul_left, inner_neg_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real,
    l2_inner_eq_setIntegral, l2_inner_eq_setIntegral, l2_inner_eq_setIntegral,
    setIntegral_thirdDerivLpL_mul_value_self_of_mem_w1p0 hL (firstOrder_hsLiftU_mem_w1p0 hU),
    setIntegral_thirdDerivLpL_mul_value_self_of_mem_w1p0 hL (firstOrder_hsLiftV_mem_w1p0 hU)]
  have hz_ibp : ∫ ρ in Ioo (0 : ℝ) 1, W1p.gradient (hsLiftZ hU) ρ * W1p.value (hsLiftZ hU) ρ =
      (1 / 2 : ℝ) *
        ((W1p.intervalRepresentativeL zero_lt_one (hsLiftZ hU)
            ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 -
          (W1p.intervalRepresentativeL zero_lt_one (hsLiftZ hU)
            ⟨0, left_mem_Icc.2 zero_le_one⟩) ^ 2) := by
    have hcomm : ∫ ρ in Ioo (0 : ℝ) 1, W1p.gradient (hsLiftZ hU) ρ * W1p.value (hsLiftZ hU) ρ =
        ∫ ρ in Ioo (0 : ℝ) 1, W1p.value (hsLiftZ hU) ρ * W1p.gradient (hsLiftZ hU) ρ :=
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [hcomm, setIntegral_value_mul_gradient_eq_half_sub_sq zero_lt_one (hsLiftZ hU)]
  rw [hz_ibp, derivRep_hsLiftU_left hU, intervalRepresentativeL_hsLiftZ_left hU,
    derivRep_hsLiftV_right hU]
  have hbh : β * h * (-(1 / h) * ((1 / 2 : ℝ) *
      ((W1p.intervalRepresentativeL zero_lt_one (hsLiftZ hU)
          ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 -
        (derivRepH3L hL (hsLiftU hU) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2))) =
      -(β / 2) * (W1p.intervalRepresentativeL zero_lt_one (hsLiftZ hU)
        ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 +
        (β / 2) * (derivRepH3L hL (hsLiftU hU) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2 := by
    field_simp [hh0]
    ring
  rw [hbh, ← boundary_dissipation_identity]
  ring

/-- Under `IsAdmissibleGain α β`, the primal generator `hsGenerator L α β h` is dissipative
in $H$. -/
theorem isDissipative_hsGenerator [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) :
    TauCeti.Semigroups.IsDissipative (hsGenerator L α β h) := by
  refine (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos _).2 fun U ↦ ?_
  rw [inner_hsGenerator_self_eq]
  have hqf := quadForm2_boundaryMatrix_nonpos (Fact.out : 0 < β) hcond
    (derivRepH3L (Fact.out : 0 < L) (hsLiftU U.2) ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩)
    (W1p.intervalRepresentativeL zero_lt_one (hsLiftZ U.2) ⟨1, right_mem_Icc.2 zero_le_one⟩)
  nlinarith [sq_nonneg (derivRepH3L (Fact.out : 0 < L) (hsLiftV U.2)
    ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩)]

/-- Exact boundary quadratic-form identity for the adjoint generator quadratic form
`⟪A* W, W⟫_H` on `W ∈ D(A*)`. -/
theorem inner_hsAdjointGenerator_self_eq [Fact (0 < β)] [Fact (0 < h)]
    (W : (hsAdjointGenerator L α β h).domain) :
    ⟪hsAdjointGenerator L α β h W, (W : HirotaSatsumaState L β h)⟫_ℝ =
      (1 / 2) * quadForm2 (adjointBoundaryMatrix α β)
          (derivRepH3L (Fact.out : 0 < L) (hsAdjLiftOmega W.2)
            ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩)
          (W1p.intervalRepresentativeL zero_lt_one (hsAdjLiftTheta W.2)
            ⟨0, left_mem_Icc.2 zero_le_one⟩) -
        (1 / 4) * (derivRepH3L (Fact.out : 0 < L) (hsAdjLiftEta W.2)
          ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩) ^ 2 := by
  let hL : 0 < L := Fact.out
  have hh0 : h ≠ 0 := (Fact.out : 0 < h).ne'
  let hW : (W : HirotaSatsumaState L β h) ∈ hsAdjointDomain L α β h := W.2
  rw [HirotaSatsumaState.inner_def, hsAdjointGenerator_u, hsAdjointGenerator_v,
    hsAdjointGenerator_z, ← value_hsAdjLiftEta hW, ← value_hsAdjLiftOmega hW,
    ← value_hsAdjLiftTheta hW, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real,
    l2_inner_eq_setIntegral, l2_inner_eq_setIntegral, l2_inner_eq_setIntegral,
    setIntegral_thirdDerivLpL_mul_value_self_of_mem_w1p0 hL
      (firstOrder_hsAdjLiftEta_mem_w1p0 hW),
    setIntegral_thirdDerivLpL_mul_value_self_of_mem_w1p0 hL
      (firstOrder_hsAdjLiftOmega_mem_w1p0 hW)]
  have hθ_ibp : ∫ ρ in Ioo (0 : ℝ) 1,
      W1p.gradient (hsAdjLiftTheta hW) ρ * W1p.value (hsAdjLiftTheta hW) ρ =
      (1 / 2 : ℝ) *
        ((W1p.intervalRepresentativeL zero_lt_one (hsAdjLiftTheta hW)
            ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 -
          (W1p.intervalRepresentativeL zero_lt_one (hsAdjLiftTheta hW)
            ⟨0, left_mem_Icc.2 zero_le_one⟩) ^ 2) := by
    have hcomm : ∫ ρ in Ioo (0 : ℝ) 1,
        W1p.gradient (hsAdjLiftTheta hW) ρ * W1p.value (hsAdjLiftTheta hW) ρ =
        ∫ ρ in Ioo (0 : ℝ) 1,
          W1p.value (hsAdjLiftTheta hW) ρ * W1p.gradient (hsAdjLiftTheta hW) ρ :=
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [hcomm, setIntegral_value_mul_gradient_eq_half_sub_sq zero_lt_one (hsAdjLiftTheta hW)]
  rw [hθ_ibp, derivRep_hsAdjLiftOmega_left hW, intervalRepresentativeL_hsAdjLiftTheta_right hW,
    derivRep_hsAdjLiftEta_right hW]
  have hbh : β * h * ((1 / h) * ((1 / 2 : ℝ) *
      ((derivRepH3L hL (hsAdjLiftOmega hW) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2 -
        (W1p.intervalRepresentativeL zero_lt_one (hsAdjLiftTheta hW)
          ⟨0, left_mem_Icc.2 zero_le_one⟩) ^ 2))) =
      (β / 2) * (derivRepH3L hL (hsAdjLiftOmega hW) ⟨L, right_mem_Icc.2 hL.le⟩) ^ 2 -
        (β / 2) * (W1p.intervalRepresentativeL zero_lt_one (hsAdjLiftTheta hW)
          ⟨0, left_mem_Icc.2 zero_le_one⟩) ^ 2 := by
    field_simp [hh0]
  rw [hbh, ← adjoint_dissipation_identity]
  ring

/-- Under `IsAdmissibleGain α β`, the adjoint operator `hsAdjointGenerator L α β h` is dissipative
in $H$. -/
theorem isDissipative_hsAdjointGenerator [Fact (0 < β)] [Fact (0 < h)]
    (hcond : IsAdmissibleGain α β) :
    TauCeti.Semigroups.IsDissipative (hsAdjointGenerator L α β h) := by
  refine (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos _).2 fun W ↦ ?_
  rw [inner_hsAdjointGenerator_self_eq]
  have hqf := quadForm2_adjointBoundaryMatrix_nonpos (Fact.out : 0 < β) hcond
    (derivRepH3L (Fact.out : 0 < L) (hsAdjLiftOmega W.2) ⟨L, right_mem_Icc.2 (Fact.out : 0 < L).le⟩)
    (W1p.intervalRepresentativeL zero_lt_one (hsAdjLiftTheta W.2) ⟨0, left_mem_Icc.2 zero_le_one⟩)
  nlinarith [sq_nonneg (derivRepH3L (Fact.out : 0 < L) (hsAdjLiftEta W.2)
    ⟨0, left_mem_Icc.2 (Fact.out : 0 < L).le⟩)]

end PrimalAndAdjointGenerators

end Papers.arxiv_2408_15705

end
