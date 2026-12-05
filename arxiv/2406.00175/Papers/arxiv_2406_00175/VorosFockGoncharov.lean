module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Del Monte, Pietro Longhi,
   "Monodromies of Second Order $q$-difference Equations from the WKB Approximation",
   arXiv:2406.00175 (v1), https://arxiv.org/abs/2406.00175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2406_00175.StokesData

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Voros Symbols, Fock–Goncharov Coordinates, and Equivariant Monodromy Traces

This module formalizes the theory of Voros symbols, WKB Fock–Goncharov cross-ratios, and
equivariant monodromy traces for second-order $q$-difference equations under standard Lean axioms:

1. The physical charge lattice $\Gamma = H_1(\widetilde{\Sigma}, \mathbb{Z}) / \ker Z$,
   the kernel-inclusion conjecture $\ker Z \subseteq \ker Z_\hbar$ as a `Prop` hypothesis,
   unconditional partial proofs for logarithmic-shift differences and flavor cycles, descent of
   the quantum central charge $Z_\hbar$ to $\Gamma$, formal Voros symbols
   $\mathcal{U}_\gamma = e^{Z_\gamma / \hbar} \exp(V_\gamma^{\mathrm{reg}})$ as multiplicative
   characters on $\Gamma$, and a concrete non-vacuous lattice witness.
2. Off-diagonal and diagonal $2 \times 2$ Voros parallel-transport matrices
   $U_{\mathfrak{b}\mathfrak{b}'}$ and $\tilde{U}_{\mathfrak{b}\mathfrak{b}'}$ over $\mathbb{C}$
   and over $\mathbb{C}[T, T^{-1}]$, together with their determinants, inverses, and branch-cut
   conjugation identities.
3. The two-dimensional Wronskian wedge product and Fock–Goncharov cross-ratio, together with exact
   evaluation theorems for Schrödinger equations, $q$-difference branch-point pairs of opposite
   signature (including logarithmic-cut jump invariance), and $q$-difference branch-point pairs of
   the same signature (showing the cross-ratio reduces to $-1$).
4. Equivariant monodromy traces on $M_2(\mathbb{C}[T, T^{-1}])$, gauge invariance under
   conjugation, the associated $\mathbb{Z} \times \mathbb{Z}$ infinite-dimensional block matrix
   representation, and Laurent-variable helpers.
-/

public section

namespace Papers.arxiv_2406_00175

open Complex Matrix
open scoped BigOperators

/-! ### 1. Physical Charge Lattice, Quantum Periods, Kernel Inclusion, and Voros Symbols -/

section ChargeLattice

variable {H : Type*} [AddCommGroup H]

/-- The physical charge lattice $\Gamma = H / \ker Z$ obtained by quotienting the homology of the
logarithmic cover by the kernel of the classical central charge $Z$. -/
abbrev PhysicalChargeLattice (Z : H →+ ℂ) := H ⧸ Z.ker

/-- The canonical quotient homomorphism $H \to \Gamma = H / \ker Z$. -/
def physicalChargeMk (Z : H →+ ℂ) : H →+ PhysicalChargeLattice Z :=
  QuotientAddGroup.mk' Z.ker

theorem physicalChargeMk_def (Z : H →+ ℂ) :
    physicalChargeMk Z = QuotientAddGroup.mk' Z.ker := by rfl

@[simp]
theorem physicalChargeMk_apply (Z : H →+ ℂ) (c : H) :
    physicalChargeMk Z c = (c : PhysicalChargeLattice Z) := by rfl

theorem physicalChargeMk_surjective (Z : H →+ ℂ) :
    Function.Surjective (physicalChargeMk Z) :=
  QuotientAddGroup.mk'_surjective Z.ker

theorem physicalChargeMk_eq_zero_iff (Z : H →+ ℂ) (c : H) :
    physicalChargeMk Z c = 0 ↔ Z c = 0 := by
  rw [physicalChargeMk_apply, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_ker]

/-- The classical central charge $Z : H \to \mathbb{C}$ descended to the physical charge lattice
$\Gamma = H / \ker Z$. -/
def classicalPeriodOnLattice (Z : H →+ ℂ) : PhysicalChargeLattice Z →+ ℂ :=
  QuotientAddGroup.lift Z.ker Z fun _ h ↦ h

theorem classicalPeriodOnLattice_def (Z : H →+ ℂ) :
    classicalPeriodOnLattice Z = QuotientAddGroup.lift Z.ker Z fun _ h ↦ h := by rfl

@[simp]
theorem classicalPeriodOnLattice_coe (Z : H →+ ℂ) (c : H) :
    classicalPeriodOnLattice Z (c : PhysicalChargeLattice Z) = Z c := by rfl

theorem classicalPeriodOnLattice_mk (Z : H →+ ℂ) (c : H) :
    classicalPeriodOnLattice Z (physicalChargeMk Z c) = Z c := by rfl

/-- The classical central charge is injective on the physical charge lattice $\Gamma$. -/
theorem classicalPeriodOnLattice_injective (Z : H →+ ℂ) :
    Function.Injective (classicalPeriodOnLattice Z) := by
  rw [injective_iff_map_eq_zero]
  intro γ hγ
  rcases physicalChargeMk_surjective Z γ with ⟨c, rfl⟩
  rw [classicalPeriodOnLattice_mk] at hγ
  exact (physicalChargeMk_eq_zero_iff Z c).2 hγ

/-- The kernel-inclusion conjecture $\ker Z \subseteq \ker Z_\hbar$ asserting that every
homology cycle with vanishing classical period also has vanishing WKB quantum period. -/
def KernelInclusionConjecture (Z : H →+ ℂ) (Zħ : H →+ PowerSeries ℂ) : Prop :=
  Z.ker ≤ Zħ.ker

theorem kernelInclusionConjecture_def (Z : H →+ ℂ) (Zħ : H →+ PowerSeries ℂ) :
    KernelInclusionConjecture Z Zħ ↔ Z.ker ≤ Zħ.ker := Iff.rfl

@[simp]
theorem kernelInclusionConjecture_iff (Z : H →+ ℂ) (Zħ : H →+ PowerSeries ℂ) :
    KernelInclusionConjecture Z Zħ ↔ ∀ c : H, Z c = 0 → Zħ c = 0 :=
  Iff.rfl

/-- Unconditional verification of kernel inclusion on differences of logarithmic lifts: if
$Z_\hbar(c_1) - Z_\hbar(c_2)$ receives no positive-order $\hbar$ corrections and
$c_1 - c_2 \in \ker Z$, then $c_1 - c_2 \in \ker Z_\hbar$. -/
theorem mem_ker_quantum_of_const_diff {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ} {c₁ c₂ : H}
    (hdiff : Zħ c₁ - Zħ c₂ = PowerSeries.C (Z c₁ - Z c₂)) (hker : c₁ - c₂ ∈ Z.ker) :
    c₁ - c₂ ∈ Zħ.ker := by
  rw [AddMonoidHom.mem_ker] at hker ⊢
  rw [map_sub, hdiff, ← map_sub, hker, map_zero]

/-- Unconditional verification of kernel inclusion on flavor-cycle pairs: if $c_1$ and $c_2$
receive no positive-order $\hbar$ corrections and $c_1 + c_2 \in \ker Z$, then
$c_1 + c_2 \in \ker Z_\hbar$. -/
theorem mem_ker_quantum_of_flavor_cycles {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ} {c₁ c₂ : H}
    (hc₁ : Zħ c₁ = PowerSeries.C (Z c₁)) (hc₂ : Zħ c₂ = PowerSeries.C (Z c₂))
    (hker : c₁ + c₂ ∈ Z.ker) : c₁ + c₂ ∈ Zħ.ker := by
  rw [AddMonoidHom.mem_ker] at hker ⊢
  rw [map_add, hc₁, hc₂, ← map_add, ← map_add, hker, map_zero]

/-- If $\ker Z$ is generated as an additive subgroup by a subset $S \subseteq \ker Z_\hbar$,
then the kernel-inclusion conjecture holds. -/
theorem kernelInclusionConjecture_of_generators {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ}
    {S : Set H} (hgen : Z.ker = AddSubgroup.closure S) (hS : ∀ s ∈ S, s ∈ Zħ.ker) :
    KernelInclusionConjecture Z Zħ := by
  rw [kernelInclusionConjecture_def, hgen, AddSubgroup.closure_le]
  exact hS

/-- Descent of the WKB quantum central charge $Z_\hbar : H \to \mathbb{C}[[\hbar]]$ to the
physical charge lattice $\Gamma = H / \ker Z$ assuming kernel inclusion. -/
def quantumPeriodOnLattice {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ}
    (hker : KernelInclusionConjecture Z Zħ) :
    PhysicalChargeLattice Z →+ PowerSeries ℂ :=
  QuotientAddGroup.lift Z.ker Zħ ((kernelInclusionConjecture_def Z Zħ).mp hker)

theorem quantumPeriodOnLattice_def {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ}
    (hker : KernelInclusionConjecture Z Zħ) :
    quantumPeriodOnLattice hker =
      QuotientAddGroup.lift Z.ker Zħ ((kernelInclusionConjecture_def Z Zħ).mp hker) := by rfl

@[simp]
theorem quantumPeriodOnLattice_coe {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ}
    (hker : KernelInclusionConjecture Z Zħ) (c : H) :
    quantumPeriodOnLattice hker (c : PhysicalChargeLattice Z) = Zħ c := by rfl

theorem quantumPeriodOnLattice_mk {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ}
    (hker : KernelInclusionConjecture Z Zħ) (c : H) :
    quantumPeriodOnLattice hker (physicalChargeMk Z c) = Zħ c := by rfl

/-- Formal exponential of an arbitrary power series $V \in \mathbb{C}[[\hbar]]$, defined by
factoring out the constant term $c_0 = V(0)$ as $e^{c_0} \exp(V - c_0)$. -/
noncomputable def formalExpSeries (V : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.C (Complex.exp (PowerSeries.constantCoeff V)) *
    (PowerSeries.exp ℂ).subst (V - PowerSeries.C (PowerSeries.constantCoeff V))

theorem formalExpSeries_def (V : PowerSeries ℂ) :
    formalExpSeries V =
      PowerSeries.C (Complex.exp (PowerSeries.constantCoeff V)) *
        (PowerSeries.exp ℂ).subst (V - PowerSeries.C (PowerSeries.constantCoeff V)) := by rfl

@[simp]
theorem constantCoeff_formalExpSeries (V : PowerSeries ℂ) :
    PowerSeries.constantCoeff (formalExpSeries V) =
      Complex.exp (PowerSeries.constantCoeff V) := by
  rw [formalExpSeries_def, map_mul, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_subst_exp (by simp), mul_one]

@[simp]
theorem formalExpSeries_zero : formalExpSeries 0 = 1 := by
  rw [formalExpSeries_def, map_zero, Complex.exp_zero, map_one, one_mul, map_zero, sub_zero]
  refine (PowerSeries.logOf_inj
    (PowerSeries.constantCoeff_subst_exp (by simp)) (by simp)).mp ?_
  rw [PowerSeries.logOf_subst_exp (by simp), PowerSeries.logOf_one]

theorem formalExpSeries_C (c : ℂ) :
    formalExpSeries (PowerSeries.C c) = PowerSeries.C (Complex.exp c) := by
  rw [formalExpSeries_def, PowerSeries.constantCoeff_C, sub_self]
  have h0 : (PowerSeries.exp ℂ).subst (0 : PowerSeries ℂ) = 1 := by
    refine (PowerSeries.logOf_inj
      (PowerSeries.constantCoeff_subst_exp (by simp)) (by simp)).mp ?_
    rw [PowerSeries.logOf_subst_exp (by simp), PowerSeries.logOf_one]
  rw [h0, mul_one]

/-- The formal exponential converts addition of power series into multiplication. -/
theorem formalExpSeries_add (V₁ V₂ : PowerSeries ℂ) :
    formalExpSeries (V₁ + V₂) = formalExpSeries V₁ * formalExpSeries V₂ := by
  set g₁ := V₁ - PowerSeries.C (PowerSeries.constantCoeff V₁)
  set g₂ := V₂ - PowerSeries.C (PowerSeries.constantCoeff V₂)
  have hg₁ : PowerSeries.constantCoeff g₁ = 0 := by simp [g₁]
  have hg₂ : PowerSeries.constantCoeff g₂ = 0 := by simp [g₂]
  have hg₁₂ : PowerSeries.constantCoeff (g₁ + g₂) = 0 := by simp [hg₁, hg₂]
  have hsub : (PowerSeries.exp ℂ).subst (g₁ + g₂) =
      (PowerSeries.exp ℂ).subst g₁ * (PowerSeries.exp ℂ).subst g₂ := by
    have h1 : PowerSeries.constantCoeff ((PowerSeries.exp ℂ).subst g₁) = 1 :=
      PowerSeries.constantCoeff_subst_exp hg₁
    have h2 : PowerSeries.constantCoeff ((PowerSeries.exp ℂ).subst g₂) = 1 :=
      PowerSeries.constantCoeff_subst_exp hg₂
    refine (PowerSeries.logOf_inj
      (PowerSeries.constantCoeff_subst_exp hg₁₂) (by rw [map_mul, h1, h2, mul_one])).mp ?_
    rw [PowerSeries.logOf_subst_exp hg₁₂, PowerSeries.logOf_mul h1 h2,
      PowerSeries.logOf_subst_exp hg₁, PowerSeries.logOf_subst_exp hg₂]
  have hsum : V₁ + V₂ - PowerSeries.C (PowerSeries.constantCoeff (V₁ + V₂)) = g₁ + g₂ := by
    simp only [g₁, g₂, map_add]
    ring
  rw [formalExpSeries_def, formalExpSeries_def, formalExpSeries_def, hsum, hsub, map_add,
    Complex.exp_add, map_mul]
  ring

theorem formalExpSeries_mul_neg (V : PowerSeries ℂ) :
    formalExpSeries V * formalExpSeries (-V) = 1 := by
  rw [← formalExpSeries_add, add_neg_cancel, formalExpSeries_zero]

/-- The regular ($\hbar^{\ge 0}$) part $V_\gamma^{\mathrm{reg}} \in \mathbb{C}[[\hbar]]$ of the
quantum period $V_\gamma = Z_\gamma / \hbar + V_\gamma^{\mathrm{reg}}$, obtained by shifting the
coefficients of $Z_\hbar$ down by one degree. -/
noncomputable def regularQuantumPeriod {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ}
    (hker : KernelInclusionConjecture Z Zħ) :
    PhysicalChargeLattice Z →+ PowerSeries ℂ where
  toFun γ := PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (quantumPeriodOnLattice hker γ)
  map_zero' := by
    ext n
    simp
  map_add' γ₁ γ₂ := by
    ext n
    simp

theorem regularQuantumPeriod_def {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ}
    (hker : KernelInclusionConjecture Z Zħ) (γ : PhysicalChargeLattice Z) :
    regularQuantumPeriod hker γ =
      PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (quantumPeriodOnLattice hker γ) := by rfl

@[simp]
theorem coeff_regularQuantumPeriod {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ}
    (hker : KernelInclusionConjecture Z Zħ) (γ : PhysicalChargeLattice Z) (n : ℕ) :
    PowerSeries.coeff n (regularQuantumPeriod hker γ) =
      PowerSeries.coeff (n + 1) (quantumPeriodOnLattice hker γ) := by
  rw [regularQuantumPeriod_def, PowerSeries.coeff_mk]

/-- Multiplying the regular quantum period by $\hbar$ recovers the positive-order part of the
quantum central charge $Z_\hbar$. -/
theorem X_mul_regularQuantumPeriod {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ}
    (hker : KernelInclusionConjecture Z Zħ) (γ : PhysicalChargeLattice Z) :
    PowerSeries.X * regularQuantumPeriod hker γ =
      quantumPeriodOnLattice hker γ -
        PowerSeries.C (PowerSeries.constantCoeff (quantumPeriodOnLattice hker γ)) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [PowerSeries.coeff_succ_X_mul]

/-- Decomposition $Z_{\hbar,\gamma} = Z_\gamma + \hbar V_\gamma^{\mathrm{reg}}$ when $Z_\hbar$
reduces to the classical central charge $Z$ at order $\hbar^0$. -/
theorem quantumPeriodOnLattice_eq_classical_add {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ}
    (hker : KernelInclusionConjecture Z Zħ)
    (h0 : ∀ c : H, PowerSeries.constantCoeff (Zħ c) = Z c) (γ : PhysicalChargeLattice Z) :
    quantumPeriodOnLattice hker γ =
      PowerSeries.C (classicalPeriodOnLattice Z γ) +
        PowerSeries.X * regularQuantumPeriod hker γ := by
  rcases physicalChargeMk_surjective Z γ with ⟨c, rfl⟩
  have hX := X_mul_regularQuantumPeriod hker (physicalChargeMk Z c)
  rw [quantumPeriodOnLattice_mk, h0 c] at hX
  rw [hX, classicalPeriodOnLattice_mk, quantumPeriodOnLattice_mk]
  ring

/-- The formal Voros symbol
$\mathcal{U}_\gamma = e^{Z_\gamma / \hbar} \exp(V_\gamma^{\mathrm{reg}}) \in \mathbb{C}[[\hbar]]$
associated to a physical charge $\gamma \in \Gamma$. -/
noncomputable def vorosSymbol {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ}
    (hker : KernelInclusionConjecture Z Zħ) (ħ : ℂ) (γ : PhysicalChargeLattice Z) :
    PowerSeries ℂ :=
  PowerSeries.C (Complex.exp (classicalPeriodOnLattice Z γ / ħ)) *
    formalExpSeries (regularQuantumPeriod hker γ)

theorem vorosSymbol_def {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ}
    (hker : KernelInclusionConjecture Z Zħ) (ħ : ℂ) (γ : PhysicalChargeLattice Z) :
    vorosSymbol hker ħ γ =
      PowerSeries.C (Complex.exp (classicalPeriodOnLattice Z γ / ħ)) *
        formalExpSeries (regularQuantumPeriod hker γ) := by rfl

@[simp]
theorem vorosSymbol_zero {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ}
    (hker : KernelInclusionConjecture Z Zħ) (ħ : ℂ) :
    vorosSymbol hker ħ 0 = 1 := by
  simp [vorosSymbol_def]

/-- Multiplicativity of Voros symbols on the physical charge lattice:
$\mathcal{U}_{\gamma_1 + \gamma_2} = \mathcal{U}_{\gamma_1} \mathcal{U}_{\gamma_2}$. -/
theorem vorosSymbol_add {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ}
    (hker : KernelInclusionConjecture Z Zħ) (ħ : ℂ) (γ₁ γ₂ : PhysicalChargeLattice Z) :
    vorosSymbol hker ħ (γ₁ + γ₂) = vorosSymbol hker ħ γ₁ * vorosSymbol hker ħ γ₂ := by
  rw [vorosSymbol_def, vorosSymbol_def, vorosSymbol_def, map_add, add_div, Complex.exp_add,
    map_mul, map_add, formalExpSeries_add]
  ring

/-- Inversion identity $\mathcal{U}_\gamma \mathcal{U}_{-\gamma} = 1$ for Voros symbols. -/
theorem vorosSymbol_neg {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ}
    (hker : KernelInclusionConjecture Z Zħ) (ħ : ℂ) (γ : PhysicalChargeLattice Z) :
    vorosSymbol hker ħ γ * vorosSymbol hker ħ (-γ) = 1 := by
  rw [← vorosSymbol_add, add_neg_cancel, vorosSymbol_zero]

/-- Constant-term formula for the Voros symbol on a cycle representative $c \in H$. -/
theorem constantCoeff_vorosSymbol {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ}
    (hker : KernelInclusionConjecture Z Zħ) (ħ : ℂ) (c : H) :
    PowerSeries.constantCoeff (vorosSymbol hker ħ (physicalChargeMk Z c)) =
      Complex.exp (Z c / ħ) * Complex.exp (PowerSeries.coeff 1 (Zħ c)) := by
  rw [vorosSymbol_def, map_mul, PowerSeries.constantCoeff_C, classicalPeriodOnLattice_mk,
    constantCoeff_formalExpSeries, ← PowerSeries.coeff_zero_eq_constantCoeff,
    coeff_regularQuantumPeriod, quantumPeriodOnLattice_mk]

/-- When the $\hbar^1$ coefficient of $Z_\hbar(c)$ vanishes, the leading term of the Voros symbol
is $e^{Z(c)/\hbar}$. -/
theorem constantCoeff_vorosSymbol_of_coeff_one_eq_zero {Z : H →+ ℂ} {Zħ : H →+ PowerSeries ℂ}
    (hker : KernelInclusionConjecture Z Zħ) (ħ : ℂ) {c : H}
    (h1 : PowerSeries.coeff 1 (Zħ c) = 0) :
    PowerSeries.constantCoeff (vorosSymbol hker ħ (physicalChargeMk Z c)) =
      Complex.exp (Z c / ħ) := by
  rw [constantCoeff_vorosSymbol, h1, Complex.exp_zero, mul_one]

end ChargeLattice

section ChargeLatticeWitness

/-- Concrete classical central charge on $H = \mathbb{Z} \times \mathbb{Z}$ given by
$Z(m, n) = 2\pi i m$, whose kernel $\{(0, n) \mid n \in \mathbb{Z}\}$ models the logarithmic
covering ambiguity. -/
noncomputable def witnessClassicalCharge : ℤ × ℤ →+ ℂ where
  toFun p := (p.1 : ℂ) * (2 * Real.pi * I)
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Int.cast_add]
    ring

theorem witnessClassicalCharge_def (p : ℤ × ℤ) :
    witnessClassicalCharge p = (p.1 : ℂ) * (2 * Real.pi * I) := by rfl

@[simp]
theorem witnessClassicalCharge_apply (m n : ℤ) :
    witnessClassicalCharge (m, n) = (m : ℂ) * (2 * Real.pi * I) := by rfl

/-- Concrete quantum central charge on $H = \mathbb{Z} \times \mathbb{Z}$ with nontrivial
$\hbar^2$ deformation $Z_\hbar(m, n) = 2\pi i m + m \hbar^2$. -/
noncomputable def witnessQuantumCharge : ℤ × ℤ →+ PowerSeries ℂ where
  toFun p := PowerSeries.C ((p.1 : ℂ) * (2 * Real.pi * I)) +
    PowerSeries.X ^ 2 * PowerSeries.C (p.1 : ℂ)
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Int.cast_add, add_mul, map_add]
    ring

theorem witnessQuantumCharge_def (p : ℤ × ℤ) :
    witnessQuantumCharge p =
      PowerSeries.C ((p.1 : ℂ) * (2 * Real.pi * I)) +
        PowerSeries.X ^ 2 * PowerSeries.C (p.1 : ℂ) := by rfl

@[simp]
theorem witnessQuantumCharge_apply (m n : ℤ) :
    witnessQuantumCharge (m, n) =
      PowerSeries.C ((m : ℂ) * (2 * Real.pi * I)) +
        PowerSeries.X ^ 2 * PowerSeries.C (m : ℂ) := by rfl

/-- Non-vacuity witness: `witnessClassicalCharge` and `witnessQuantumCharge` satisfy the
kernel-inclusion conjecture with a nontrivial physical charge lattice and multiplicative Voros
symbols. -/
theorem witness_kernelInclusionConjecture :
    KernelInclusionConjecture witnessClassicalCharge witnessQuantumCharge := by
  intro ⟨m, n⟩ hm
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) I_ne_zero
  have hm0 : (m : ℂ) = 0 := (mul_eq_zero.mp hm).resolve_right h2piI
  simp [hm0]

theorem witness_physicalChargeLattice_nontrivial :
    Nontrivial (PhysicalChargeLattice witnessClassicalCharge) := by
  refine ⟨⟨physicalChargeMk witnessClassicalCharge (1, 0), 0, ?_⟩⟩
  intro h0
  rw [physicalChargeMk_eq_zero_iff] at h0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi) I_ne_zero
  simp [h2piI] at h0

theorem witness_vorosSymbol_leading (ħ : ℂ) (m n : ℤ) :
    PowerSeries.constantCoeff
      (vorosSymbol witness_kernelInclusionConjecture ħ
        (physicalChargeMk witnessClassicalCharge (m, n))) =
      Complex.exp ((m : ℂ) * (2 * Real.pi * I) / ħ) := by
  refine constantCoeff_vorosSymbol_of_coeff_one_eq_zero witness_kernelInclusionConjecture ħ ?_
  simp [witnessQuantumCharge_apply, sq, mul_assoc, PowerSeries.coeff_succ_X_mul]

theorem witness_vorosSymbol_add (ħ : ℂ) (p q : ℤ × ℤ) :
    vorosSymbol witness_kernelInclusionConjecture ħ
        (physicalChargeMk witnessClassicalCharge (p + q)) =
      vorosSymbol witness_kernelInclusionConjecture ħ
          (physicalChargeMk witnessClassicalCharge p) *
        vorosSymbol witness_kernelInclusionConjecture ħ
          (physicalChargeMk witnessClassicalCharge q) := by
  rw [map_add, vorosSymbol_add]

end ChargeLatticeWitness

/-! ### 2. Voros Parallel-Transport Matrices -/

/-- Off-diagonal parallel-transport matrix
$U(Y) = \begin{pmatrix} 0 & iY \\ iY^{-1} & 0 \end{pmatrix}$ between square-root branch points
of opposite signature. -/
noncomputable def transportOffDiag (Y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else I * Y)
    else (if j = 0 then I * Y⁻¹ else 0)

theorem transportOffDiag_def (Y : ℂ) :
    transportOffDiag Y = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else I * Y)
      else (if j = 0 then I * Y⁻¹ else 0) := by rfl

@[simp]
theorem transportOffDiag_apply (Y : ℂ) (i j : Fin 2) :
    transportOffDiag Y i j =
      if i = 0 then (if j = 0 then 0 else I * Y)
      else (if j = 0 then I * Y⁻¹ else 0) := by rfl

theorem det_transportOffDiag {Y : ℂ} (hY : Y ≠ 0) : (transportOffDiag Y).det = 1 := by
  simp only [Matrix.det_fin_two, transportOffDiag_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, mul_zero, zero_sub]
  calc -(I * Y * (I * Y⁻¹)) = -(I * I) * (Y * Y⁻¹) := by ring
    _ = 1 := by rw [I_mul_I, mul_inv_cancel₀ hY]; ring

theorem transportOffDiag_sq {Y : ℂ} (hY : Y ≠ 0) : (transportOffDiag Y) ^ 2 = -1 := by
  rw [sq]
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, transportOffDiag_apply, Matrix.neg_apply,
      Matrix.one_apply_eq, Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, zero_add]
    calc I * Y * (I * Y⁻¹) = (I * I) * (Y * Y⁻¹) := by ring
      _ = -1 := by rw [I_mul_I, mul_inv_cancel₀ hY, mul_one]
  | 0, 1 => simp [Matrix.mul_apply]
  | 1, 0 => simp [Matrix.mul_apply]
  | 1, 1 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, transportOffDiag_apply, Matrix.neg_apply,
      Matrix.one_apply_eq, Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, add_zero]
    calc I * Y⁻¹ * (I * Y) = (I * I) * (Y⁻¹ * Y) := by ring
      _ = -1 := by rw [I_mul_I, inv_mul_cancel₀ hY, mul_one]

theorem transportOffDiag_mul_neg {Y : ℂ} (hY : Y ≠ 0) :
    transportOffDiag Y * (-transportOffDiag Y) = 1 := by
  rw [mul_neg, ← sq, transportOffDiag_sq hY, neg_neg]

theorem transportOffDiag_inv_eq {Y : ℂ} (hY : Y ≠ 0) :
    (transportOffDiag Y)⁻¹ = -transportOffDiag Y :=
  Matrix.inv_eq_right_inv (transportOffDiag_mul_neg hY)

/-- Diagonal parallel-transport matrix
$\tilde{U}(Y) = \begin{pmatrix} Y & 0 \\ 0 & Y^{-1} \end{pmatrix}$ between square-root branch
points of the same signature. -/
noncomputable def transportDiag (Y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then Y else Y⁻¹) else 0

theorem transportDiag_def (Y : ℂ) :
    transportDiag Y = Matrix.of fun i j ↦
      if i = j then (if i = 0 then Y else Y⁻¹) else 0 := by rfl

@[simp]
theorem transportDiag_apply (Y : ℂ) (i j : Fin 2) :
    transportDiag Y i j = if i = j then (if i = 0 then Y else Y⁻¹) else 0 := by rfl

theorem transportDiag_one : transportDiag 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem det_transportDiag {Y : ℂ} (hY : Y ≠ 0) : (transportDiag Y).det = 1 := by
  simp [Matrix.det_fin_two, mul_inv_cancel₀ hY]

theorem transportDiag_mul (Y₁ Y₂ : ℂ) :
    transportDiag Y₁ * transportDiag Y₂ = transportDiag (Y₁ * Y₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, mul_comm]

theorem transportDiag_mul_inv {Y : ℂ} (hY : Y ≠ 0) :
    transportDiag Y * transportDiag Y⁻¹ = 1 := by
  rw [transportDiag_mul, mul_inv_cancel₀ hY, transportDiag_one]

theorem transportDiag_inv_eq {Y : ℂ} (hY : Y ≠ 0) :
    (transportDiag Y)⁻¹ = transportDiag Y⁻¹ :=
  Matrix.inv_eq_right_inv (transportDiag_mul_inv hY)

theorem branchCutMatrix_inv_eq : branchCutMatrix⁻¹ = -branchCutMatrix := by
  refine Matrix.inv_eq_right_inv ?_
  rw [mul_neg, ← sq, branchCutMatrix_sq, neg_neg]

theorem branchCutMatrix_mul_transportOffDiag (Y : ℂ) :
    branchCutMatrix * transportOffDiag Y = -transportDiag Y⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← mul_assoc]

theorem transportOffDiag_mul_branchCutMatrix (Y : ℂ) :
    transportOffDiag Y * branchCutMatrix = -transportDiag Y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Y * I_sq
  · linear_combination Y⁻¹ * I_sq

theorem branchCutMatrix_mul_transportDiag (Y : ℂ) :
    branchCutMatrix * transportDiag Y = transportOffDiag Y⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply]

theorem transportDiag_mul_branchCutMatrix (Y : ℂ) :
    transportDiag Y * branchCutMatrix = transportOffDiag Y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Conjugating a diagonal transport matrix by the branch-cut matrix $\beta$ inverts the Voros
parameter $Y \mapsto Y^{-1}$. -/
theorem branchCutMatrix_conj_transportDiag (Y : ℂ) :
    branchCutMatrix * transportDiag Y * branchCutMatrix⁻¹ = transportDiag Y⁻¹ := by
  rw [branchCutMatrix_mul_transportDiag, branchCutMatrix_inv_eq, mul_neg,
    transportOffDiag_mul_branchCutMatrix, neg_neg]

/-- Laurent-polynomial lift of the off-diagonal transport matrix $U(Y)$. -/
noncomputable def transportOffDiagLaurent (Y : ℂ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
  (transportOffDiag Y).map LaurentPolynomial.C

theorem transportOffDiagLaurent_def (Y : ℂ) :
    transportOffDiagLaurent Y = (transportOffDiag Y).map LaurentPolynomial.C := by rfl

@[simp]
theorem transportOffDiagLaurent_apply (Y : ℂ) (i j : Fin 2) :
    transportOffDiagLaurent Y i j = LaurentPolynomial.C (transportOffDiag Y i j) := by rfl

theorem det_transportOffDiagLaurent {Y : ℂ} (hY : Y ≠ 0) :
    (transportOffDiagLaurent Y).det = 1 := by
  rw [transportOffDiagLaurent_def, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    det_transportOffDiag hY, map_one]

theorem transportOffDiagLaurent_inv_eq {Y : ℂ} (hY : Y ≠ 0) :
    (transportOffDiagLaurent Y)⁻¹ = -transportOffDiagLaurent Y := by
  refine Matrix.inv_eq_right_inv ?_
  rw [mul_neg, transportOffDiagLaurent_def, ← Matrix.map_mul, ← sq, transportOffDiag_sq hY]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Laurent-polynomial lift of the diagonal transport matrix $\tilde{U}(Y)$. -/
noncomputable def transportDiagLaurent (Y : ℂ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
  (transportDiag Y).map LaurentPolynomial.C

theorem transportDiagLaurent_def (Y : ℂ) :
    transportDiagLaurent Y = (transportDiag Y).map LaurentPolynomial.C := by rfl

@[simp]
theorem transportDiagLaurent_apply (Y : ℂ) (i j : Fin 2) :
    transportDiagLaurent Y i j = LaurentPolynomial.C (transportDiag Y i j) := by rfl

theorem det_transportDiagLaurent {Y : ℂ} (hY : Y ≠ 0) :
    (transportDiagLaurent Y).det = 1 := by
  rw [transportDiagLaurent_def, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    det_transportDiag hY, map_one]

theorem transportDiagLaurent_mul (Y₁ Y₂ : ℂ) :
    transportDiagLaurent Y₁ * transportDiagLaurent Y₂ = transportDiagLaurent (Y₁ * Y₂) := by
  rw [transportDiagLaurent_def, transportDiagLaurent_def, transportDiagLaurent_def,
    ← Matrix.map_mul, transportDiag_mul]

theorem transportDiagLaurent_inv_eq {Y : ℂ} (hY : Y ≠ 0) :
    (transportDiagLaurent Y)⁻¹ = transportDiagLaurent Y⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [transportDiagLaurent_mul, mul_inv_cancel₀ hY, transportDiagLaurent_def, transportDiag_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-! ### 3. Two-Dimensional Wronskian Wedge Product and Fock–Goncharov Cross-Ratios -/

/-- Two-dimensional Wronskian wedge product $u \wedge v = u_0 v_1 - u_1 v_0$ on $\mathbb{C}^2$. -/
def wedge2 (u v : Fin 2 → ℂ) : ℂ :=
  u 0 * v 1 - u 1 * v 0

theorem wedge2_def (u v : Fin 2 → ℂ) :
    wedge2 u v = u 0 * v 1 - u 1 * v 0 := by rfl

theorem wedge2_antisymm (u v : Fin 2 → ℂ) : wedge2 u v = -wedge2 v u := by
  simp only [wedge2_def]
  ring

@[simp]
theorem wedge2_self (u : Fin 2 → ℂ) : wedge2 u u = 0 := by
  simp only [wedge2_def]
  ring

@[simp]
theorem wedge2_zero_left (v : Fin 2 → ℂ) : wedge2 0 v = 0 := by
  simp [wedge2_def]

@[simp]
theorem wedge2_zero_right (u : Fin 2 → ℂ) : wedge2 u 0 = 0 := by
  simp [wedge2_def]

theorem wedge2_neg_left (u v : Fin 2 → ℂ) : wedge2 (-u) v = -wedge2 u v := by
  simp only [wedge2_def, Pi.neg_apply]
  ring

theorem wedge2_neg_right (u v : Fin 2 → ℂ) : wedge2 u (-v) = -wedge2 u v := by
  simp only [wedge2_def, Pi.neg_apply]
  ring

theorem wedge2_add_left (u₁ u₂ v : Fin 2 → ℂ) :
    wedge2 (u₁ + u₂) v = wedge2 u₁ v + wedge2 u₂ v := by
  simp only [wedge2_def, Pi.add_apply]
  ring

theorem wedge2_add_right (u v₁ v₂ : Fin 2 → ℂ) :
    wedge2 u (v₁ + v₂) = wedge2 u v₁ + wedge2 u v₂ := by
  simp only [wedge2_def, Pi.add_apply]
  ring

theorem wedge2_smul_left (c : ℂ) (u v : Fin 2 → ℂ) :
    wedge2 (c • u) v = c * wedge2 u v := by
  simp only [wedge2_def, Pi.smul_apply, smul_eq_mul]
  ring

theorem wedge2_smul_right (c : ℂ) (u v : Fin 2 → ℂ) :
    wedge2 u (c • v) = c * wedge2 u v := by
  simp only [wedge2_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- The wedge product of the two columns of a $2 \times 2$ matrix equals its determinant. -/
theorem wedge2_eq_det (M : Matrix (Fin 2) (Fin 2) ℂ) :
    wedge2 (fun i ↦ M i 0) (fun i ↦ M i 1) = M.det := by
  simp only [wedge2_def, Matrix.det_fin_two]
  ring

theorem wedge2_cols_rev_eq_neg_det (M : Matrix (Fin 2) (Fin 2) ℂ) :
    wedge2 (fun i ↦ M i 1) (fun i ↦ M i 0) = -M.det := by
  rw [wedge2_antisymm, wedge2_eq_det]

/-- Right multiplication of a $2 \times 2$ fundamental matrix by $M$ scales the Wronskian wedge
product of its columns by $\det M$. -/
theorem wedge2_mul_right (Ψ M : Matrix (Fin 2) (Fin 2) ℂ) :
    wedge2 (fun i ↦ (Ψ * M) i 0) (fun i ↦ (Ψ * M) i 1) =
      M.det * wedge2 (fun i ↦ Ψ i 0) (fun i ↦ Ψ i 1) := by
  rw [wedge2_eq_det, wedge2_eq_det, Matrix.det_mul, mul_comm]

private theorem col_mul_eq (Ψ M : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    (fun i ↦ (Ψ * M) i j) =
      M 0 j • (fun i ↦ Ψ i 0) + M 1 j • (fun i ↦ Ψ i 1) := by
  ext i
  simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- The Fock–Goncharov edge cross-ratio
$\mathcal{U}_E = -\frac{(s_1 \wedge s_2)(s_3 \wedge s_4)}{(s_2 \wedge s_3)(s_4 \wedge s_1)}$
associated to four two-component solution vectors. -/
noncomputable def fgCrossRatio (s₁ s₂ s₃ s₄ : Fin 2 → ℂ) : ℂ :=
  -(wedge2 s₁ s₂ * wedge2 s₃ s₄) / (wedge2 s₂ s₃ * wedge2 s₄ s₁)

theorem fgCrossRatio_def (s₁ s₂ s₃ s₄ : Fin 2 → ℂ) :
    fgCrossRatio s₁ s₂ s₃ s₄ =
      -(wedge2 s₁ s₂ * wedge2 s₃ s₄) / (wedge2 s₂ s₃ * wedge2 s₄ s₁) := by rfl

/-- Equivalent unsigned form of the Fock–Goncharov cross-ratio using antisymmetry of `wedge2`. -/
theorem fgCrossRatio_eq_unsigned (s₁ s₂ s₃ s₄ : Fin 2 → ℂ) :
    fgCrossRatio s₁ s₂ s₃ s₄ =
      (wedge2 s₁ s₂ * wedge2 s₃ s₄) / (wedge2 s₂ s₃ * wedge2 s₁ s₄) := by
  rw [fgCrossRatio_def, wedge2_antisymm s₄ s₁, mul_neg, neg_div_neg_eq]

/-- Projective invariance of the Fock–Goncharov cross-ratio under nonzero rescaling of each
solution vector. -/
theorem fgCrossRatio_smul {c₁ c₂ c₃ c₄ : ℂ} (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) (h₃ : c₃ ≠ 0)
    (h₄ : c₄ ≠ 0) (s₁ s₂ s₃ s₄ : Fin 2 → ℂ) :
    fgCrossRatio (c₁ • s₁) (c₂ • s₂) (c₃ • s₃) (c₄ • s₄) =
      fgCrossRatio s₁ s₂ s₃ s₄ := by
  rw [fgCrossRatio_def, fgCrossRatio_def, wedge2_smul_left, wedge2_smul_right,
    wedge2_smul_left, wedge2_smul_right, wedge2_smul_left, wedge2_smul_right,
    wedge2_smul_left, wedge2_smul_right]
  have hc : c₁ * c₂ * c₃ * c₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) h₃) h₄
  have hnum : -(c₁ * (c₂ * wedge2 s₁ s₂) * (c₃ * (c₄ * wedge2 s₃ s₄))) =
      (c₁ * c₂ * c₃ * c₄) * -(wedge2 s₁ s₂ * wedge2 s₃ s₄) := by ring
  have hden : c₂ * (c₃ * wedge2 s₂ s₃) * (c₄ * (c₁ * wedge2 s₄ s₁)) =
      (c₁ * c₂ * c₃ * c₄) * (wedge2 s₂ s₃ * wedge2 s₄ s₁) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hc]

/-- Explicit transition matrix $S^{(\ell')}(\xi_{\mathfrak{b}'}) U(Y)^{-1}
(S^{(\ell)}(\xi_{\mathfrak{b}}))^{-1}$ for a pair of $q$-difference branch points of opposite
signature. -/
theorem qFG_case1_transition_matrix {Y : ℂ} (hY : Y ≠ 0) (ξb ξb' : ℂ) (ℓ ℓ' : ℤ) :
    stokesMatrix ξb' ℓ' * (transportOffDiag Y)⁻¹ * (stokesMatrix ξb ℓ)⁻¹ =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then ξb' ^ ℓ' * Y else -I * (Y⁻¹ + ξb' ^ ℓ' * ξb ^ ℓ * Y))
        else (if j = 0 then -I * Y else -(ξb ^ ℓ) * Y) := by
  rw [transportOffDiag_inv_eq hY, stokesMatrix_inv_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -(ξb' ^ ℓ' * Y) * I_sq
  · linear_combination (I * Y⁻¹) * I_sq
  · linear_combination (I * Y) * I_sq
  · linear_combination (ξb ^ ℓ * Y) * I_sq

theorem det_qFG_case1_transition_matrix {Y : ℂ} (hY : Y ≠ 0) (ξb ξb' : ℂ) (ℓ ℓ' : ℤ) :
    (stokesMatrix ξb' ℓ' * (transportOffDiag Y)⁻¹ * (stokesMatrix ξb ℓ)⁻¹).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, det_stokesMatrix, transportOffDiag_inv_eq hY,
    Matrix.det_neg, Fintype.card_fin, det_transportOffDiag hY, stokesMatrix_inv_eq,
    det_stokesMatrixInv]
  norm_num

/-- Explicit transition matrix $S U(Y)^{-1} S^2$ connecting adjacent regions across a pair of
Schrödinger turning points. -/
theorem schrodinger_transition_matrix {Y : ℂ} (hY : Y ≠ 0) :
    stokesMatrix 1 0 * (transportOffDiag Y)⁻¹ * (stokesMatrix 1 0) ^ 2 =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then Y else -I * (Y⁻¹ + Y))
        else (if j = 0 then -I * Y else -Y) := by
  have hsq : (stokesMatrix 1 0) ^ 2 = (stokesMatrix 1 0)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc stokesMatrix 1 0 * (stokesMatrix 1 0) ^ 2
        = (stokesMatrix 1 0) ^ 3 := by rw [← pow_succ']
      _ = 1 := stokesMatrix_zero_cube 1
  rw [hsq, qFG_case1_transition_matrix hY 1 1 0 0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem det_schrodinger_transition_matrix {Y : ℂ} (hY : Y ≠ 0) :
    (stokesMatrix 1 0 * (transportOffDiag Y)⁻¹ * (stokesMatrix 1 0) ^ 2).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_pow, det_stokesMatrix,
    transportOffDiag_inv_eq hY, Matrix.det_neg, Fintype.card_fin, det_transportOffDiag hY]
  norm_num

/-- General Fock–Goncharov cross-ratio evaluation for any unimodular $2 \times 2$ transition matrix
$M \in \mathrm{SL}_2(\mathbb{C})$: setting $\Psi = \Psi' M$, the four boundary Wronskian wedge
products and cross-ratio depend only on the diagonal entries $M_{00}$ and $M_{11}$. -/
theorem fgCrossRatio_of_transition_matrix {Ψ' M : Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ' : Ψ'.det ≠ 0) (hM : M.det = 1) :
    let Ψ := Ψ' * M
    wedge2 (fun i ↦ Ψ i 1) (fun i ↦ Ψ i 0) = wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) ∧
      wedge2 (fun i ↦ Ψ' i 0) (fun i ↦ Ψ i 1) =
        -(M 1 1) * wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) ∧
      wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ i 0) =
        M 0 0 * wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) ∧
      fgCrossRatio (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) (fun i ↦ Ψ i 1) (fun i ↦ Ψ i 0) =
        -(M 0 0 * M 1 1)⁻¹ := by
  dsimp only
  set s₁ : Fin 2 → ℂ := fun i ↦ Ψ' i 1
  set s₂ : Fin 2 → ℂ := fun i ↦ Ψ' i 0
  set s₃ : Fin 2 → ℂ := fun i ↦ (Ψ' * M) i 1
  set s₄ : Fin 2 → ℂ := fun i ↦ (Ψ' * M) i 0
  have hs₃ : s₃ = M 0 1 • s₂ + M 1 1 • s₁ := col_mul_eq Ψ' M 1
  have hs₄ : s₄ = M 0 0 • s₂ + M 1 0 • s₁ := col_mul_eq Ψ' M 0
  have hw34 : wedge2 s₃ s₄ = wedge2 s₁ s₂ := by
    rw [wedge2_cols_rev_eq_neg_det, wedge2_cols_rev_eq_neg_det, Matrix.det_mul, hM, mul_one]
  have hw23 : wedge2 s₂ s₃ = -(M 1 1) * wedge2 s₁ s₂ := by
    rw [hs₃, wedge2_add_right, wedge2_smul_right, wedge2_self, mul_zero, zero_add,
      wedge2_smul_right, wedge2_antisymm s₂ s₁]
    ring
  have hw14 : wedge2 s₁ s₄ = M 0 0 * wedge2 s₁ s₂ := by
    rw [hs₄, wedge2_add_right, wedge2_smul_right, wedge2_smul_right, wedge2_self, mul_zero,
      add_zero]
  have hw12_ne : wedge2 s₁ s₂ ≠ 0 := by
    rw [wedge2_cols_rev_eq_neg_det]
    exact neg_ne_zero.mpr hΨ'
  refine ⟨hw34, hw23, hw14, ?_⟩
  rw [fgCrossRatio_eq_unsigned, hw34, hw23, hw14]
  have hsq_ne : wedge2 s₁ s₂ * wedge2 s₁ s₂ ≠ 0 := mul_ne_zero hw12_ne hw12_ne
  calc wedge2 s₁ s₂ * wedge2 s₁ s₂ /
          (-(M 1 1) * wedge2 s₁ s₂ * (M 0 0 * wedge2 s₁ s₂))
      = (1 * (wedge2 s₁ s₂ * wedge2 s₁ s₂)) /
          (-(M 0 0 * M 1 1) * (wedge2 s₁ s₂ * wedge2 s₁ s₂)) := by ring
    _ = 1 / -(M 0 0 * M 1 1) := mul_div_mul_right _ _ hsq_ne
    _ = -(M 0 0 * M 1 1)⁻¹ := by rw [one_div, inv_neg]

private lemma fgCrossRatio_of_diag_entries {Ψ' M : Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ' : Ψ'.det ≠ 0) (hM : M.det = 1) {a d : ℂ} (h00 : M 0 0 = a) (h11 : M 1 1 = d) :
    let Ψ := Ψ' * M
    wedge2 (fun i ↦ Ψ i 1) (fun i ↦ Ψ i 0) = wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) ∧
      wedge2 (fun i ↦ Ψ' i 0) (fun i ↦ Ψ i 1) =
        (-d) * wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) ∧
      wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ i 0) =
        a * wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) ∧
      fgCrossRatio (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) (fun i ↦ Ψ i 1) (fun i ↦ Ψ i 0) =
        -(a * d)⁻¹ := by
  simpa [h00, h11] using fgCrossRatio_of_transition_matrix hΨ' hM

/-- Fock–Goncharov cross-ratio theorem for Schrödinger equations: the Wronskian cross-ratio of the
four vanishing WKB solutions around two neighboring turning points equals $Y^{-2}$. -/
theorem fgCrossRatio_schrodinger {Ψ' : Matrix (Fin 2) (Fin 2) ℂ} (hΨ' : Ψ'.det ≠ 0)
    {Y : ℂ} (hY : Y ≠ 0) :
    let Ψ := Ψ' * (stokesMatrix 1 0 * (transportOffDiag Y)⁻¹ * (stokesMatrix 1 0) ^ 2)
    wedge2 (fun i ↦ Ψ i 1) (fun i ↦ Ψ i 0) = wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) ∧
      wedge2 (fun i ↦ Ψ' i 0) (fun i ↦ Ψ i 1) =
        Y * wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) ∧
      wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ i 0) =
        Y * wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) ∧
      fgCrossRatio (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) (fun i ↦ Ψ i 1) (fun i ↦ Ψ i 0) =
        Y⁻¹ ^ 2 := by
  have hM := schrodinger_transition_matrix hY
  have hgen := fgCrossRatio_of_diag_entries hΨ' (det_schrodinger_transition_matrix hY)
    (a := Y) (d := -Y) (by rw [hM]; simp) (by rw [hM]; simp)
  rcases hgen with ⟨hw34, hw23, hw14, hfg⟩
  refine ⟨hw34, by simpa using hw23, hw14, ?_⟩
  rw [hfg]
  field_simp [hY]

/-- Fock–Goncharov cross-ratio theorem for $q$-difference branch points of opposite signature:
the $q$-Wronskian cross-ratio equals $Y^{-2} \xi_{\mathfrak{b}}^{-\ell}
\xi_{\mathfrak{b}'}^{-\ell'}$. -/
theorem fgCrossRatio_qDE_case1 {Ψ' : Matrix (Fin 2) (Fin 2) ℂ} (hΨ' : Ψ'.det ≠ 0)
    {Y ξb ξb' : ℂ} (hY : Y ≠ 0) (hξb : ξb ≠ 0) (hξb' : ξb' ≠ 0) (ℓ ℓ' : ℤ) :
    let Ψ := Ψ' * (stokesMatrix ξb' ℓ' * (transportOffDiag Y)⁻¹ * (stokesMatrix ξb ℓ)⁻¹)
    wedge2 (fun i ↦ Ψ i 1) (fun i ↦ Ψ i 0) = wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) ∧
      wedge2 (fun i ↦ Ψ' i 0) (fun i ↦ Ψ i 1) =
        ξb ^ ℓ * Y * wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) ∧
      wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ i 0) =
        ξb' ^ ℓ' * Y * wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) ∧
      fgCrossRatio (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) (fun i ↦ Ψ i 1) (fun i ↦ Ψ i 0) =
        Y ^ (-2 : ℤ) * ξb ^ (-ℓ) * ξb' ^ (-ℓ') := by
  have hM := qFG_case1_transition_matrix hY ξb ξb' ℓ ℓ'
  have hgen := fgCrossRatio_of_diag_entries hΨ'
    (det_qFG_case1_transition_matrix hY ξb ξb' ℓ ℓ')
    (a := ξb' ^ ℓ' * Y) (d := -(ξb ^ ℓ) * Y) (by rw [hM]; simp) (by rw [hM]; simp)
  rcases hgen with ⟨hw34, hw23, hw14, hfg⟩
  have hξb_pow : ξb ^ ℓ ≠ 0 := zpow_ne_zero ℓ hξb
  have hξb'_pow : ξb' ^ ℓ' ≠ 0 := zpow_ne_zero ℓ' hξb'
  refine ⟨hw34, by simpa using hw23, hw14, ?_⟩
  rw [hfg, _root_.zpow_neg, _root_.zpow_neg, _root_.zpow_neg,
    show (Y ^ (2 : ℤ)) = Y ^ (2 : ℕ) from zpow_natCast Y 2]
  field_simp [hY, hξb_pow, hξb'_pow]

/-- Right-multiplying the second fundamental matrix by a logarithmic-cut jump matrix
$\xi^{m\sigma_3}$ rescales its columns diagonally and leaves the Fock–Goncharov cross-ratio
invariant. -/
theorem fgCrossRatio_mul_logCutJump (Ψ' Ψ : Matrix (Fin 2) (Fin 2) ℂ) {ξ : ℂ} (hξ : ξ ≠ 0)
    (m : ℤ) :
    let Ψm := Ψ * logCutJump ξ m
    fgCrossRatio (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) (fun i ↦ Ψm i 1) (fun i ↦ Ψm i 0) =
      fgCrossRatio (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) (fun i ↦ Ψ i 1) (fun i ↦ Ψ i 0) := by
  dsimp only
  have hcol1 : (fun i ↦ (Ψ * logCutJump ξ m) i 1) = (ξ ^ (-m)) • (fun i ↦ Ψ i 1) := by
    rw [col_mul_eq]
    simp
  have hcol0 : (fun i ↦ (Ψ * logCutJump ξ m) i 0) = (ξ ^ m) • (fun i ↦ Ψ i 0) := by
    rw [col_mul_eq]
    simp
  rw [hcol1, hcol0]
  have h1 : (1 : ℂ) • (fun i ↦ Ψ' i 1) = (fun i ↦ Ψ' i 1) := one_smul _ _
  have h2 : (1 : ℂ) • (fun i ↦ Ψ' i 0) = (fun i ↦ Ψ' i 0) := one_smul _ _
  conv_lhs => rw [← h1, ← h2]
  exact fgCrossRatio_smul one_ne_zero one_ne_zero (zpow_ne_zero (-m) hξ) (zpow_ne_zero m hξ)
    (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) (fun i ↦ Ψ i 1) (fun i ↦ Ψ i 0)

/-- Explicit transition matrix $S^{(\ell')}(\xi_{\mathfrak{b}'}) \tilde{U}(Y)^{-1}
(S^{(\ell)}(\xi_{\mathfrak{b}}))^{-1}$ for a pair of $q$-difference branch points of the same
signature. -/
theorem qFG_case2_transition_matrix {Y : ℂ} (hY : Y ≠ 0) (ξb ξb' : ℂ) (ℓ ℓ' : ℤ) :
    stokesMatrix ξb' ℓ' * (transportDiag Y)⁻¹ * (stokesMatrix ξb ℓ)⁻¹ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then Y else I * (ξb' ^ ℓ' * Y⁻¹ - ξb ^ ℓ * Y))
        else (if j = 0 then 0 else Y⁻¹) := by
  rw [transportDiag_inv_eq hY, stokesMatrix_inv_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -Y * I_sq
  · ring
  · linear_combination -Y⁻¹ * I_sq

theorem det_qFG_case2_transition_matrix {Y : ℂ} (hY : Y ≠ 0) (ξb ξb' : ℂ) (ℓ ℓ' : ℤ) :
    (stokesMatrix ξb' ℓ' * (transportDiag Y)⁻¹ * (stokesMatrix ξb ℓ)⁻¹).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, det_stokesMatrix, transportDiag_inv_eq hY,
    det_transportDiag (inv_ne_zero hY), stokesMatrix_inv_eq, det_stokesMatrixInv, mul_one,
    mul_one]

/-- Fock–Goncharov cross-ratio theorem for $q$-difference branch points of the same signature:
the fourth solution vector is proportional to the second ($s_4 = Y s_2$) and the $q$-Wronskian
cross-ratio collapses to the constant $-1$, independent of the Voros parameter $Y$. -/
theorem fgCrossRatio_qDE_case2 {Ψ' : Matrix (Fin 2) (Fin 2) ℂ} (hΨ' : Ψ'.det ≠ 0)
    {Y : ℂ} (hY : Y ≠ 0) (ξb ξb' : ℂ) (ℓ ℓ' : ℤ) :
    let Ψ := Ψ' * (stokesMatrix ξb' ℓ' * (transportDiag Y)⁻¹ * (stokesMatrix ξb ℓ)⁻¹)
    (fun i ↦ Ψ i 0) = Y • (fun i ↦ Ψ' i 0) ∧
      wedge2 (fun i ↦ Ψ i 1) (fun i ↦ Ψ i 0) = wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) ∧
      wedge2 (fun i ↦ Ψ' i 0) (fun i ↦ Ψ i 1) =
        -(Y⁻¹) * wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) ∧
      wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ i 0) =
        Y * wedge2 (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) ∧
      fgCrossRatio (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) (fun i ↦ Ψ i 1) (fun i ↦ Ψ i 0) = -1 := by
  have hM := qFG_case2_transition_matrix hY ξb ξb' ℓ ℓ'
  have hgen := fgCrossRatio_of_diag_entries hΨ'
    (det_qFG_case2_transition_matrix hY ξb ξb' ℓ ℓ')
    (a := Y) (d := Y⁻¹) (by rw [hM]; simp) (by rw [hM]; simp)
  have hs₄ : (fun i ↦ (Ψ' * (stokesMatrix ξb' ℓ' * (transportDiag Y)⁻¹ *
      (stokesMatrix ξb ℓ)⁻¹)) i 0) = Y • (fun i ↦ Ψ' i 0) := by
    have hc := col_mul_eq Ψ'
      (stokesMatrix ξb' ℓ' * (transportDiag Y)⁻¹ * (stokesMatrix ξb ℓ)⁻¹) 0
    conv_rhs at hc => rw [hM]
    simpa using hc
  rcases hgen with ⟨hw34, hw23, hw14, hfg⟩
  refine ⟨hs₄, hw34, hw23, hw14, ?_⟩
  rw [hfg, mul_inv_cancel₀ hY, inv_one]

/-! ### 4. Equivariant Monodromy Trace and Infinite-Dimensional Matrix Representation -/

/-- Laurent-polynomial shift variable $\xi = c \cdot T \in \mathbb{C}[T, T^{-1}]$ representing
$x^{2\pi i / \hbar}$ rescaled by a branch-point constant $c$. -/
noncomputable def laurentXi (c : ℂ) : LaurentPolynomial ℂ :=
  LaurentPolynomial.C c * LaurentPolynomial.T 1

theorem laurentXi_def (c : ℂ) :
    laurentXi c = LaurentPolynomial.C c * LaurentPolynomial.T 1 := by rfl

theorem coeff_C_mul_T (a : ℂ) (k n : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T k).coeff n = if n = k then a else 0 := by
  rw [LaurentPolynomial.coeff_C_mul, ← mul_one (LaurentPolynomial.T k),
    LaurentPolynomial.coeff_T_mul, LaurentPolynomial.coeff_one]
  simp only [sub_eq_zero]
  split_ifs <;> simp

theorem coeff_C_mul_T_zero (a : ℂ) (k : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T k).coeff 0 = if k = 0 then a else 0 := by
  rw [coeff_C_mul_T]
  simp [eq_comm]

@[simp]
theorem coeff_laurentXi (c : ℂ) (n : ℤ) :
    (laurentXi c).coeff n = if n = 1 then c else 0 :=
  coeff_C_mul_T c 1 n

theorem laurentXi_pow (c : ℂ) (n : ℕ) :
    laurentXi c ^ n = LaurentPolynomial.C (c ^ n) * LaurentPolynomial.T (n : ℤ) := by
  induction n with
  | zero => simp [laurentXi_def]
  | succ n ih =>
    rw [pow_succ, ih, laurentXi_def]
    calc LaurentPolynomial.C (c ^ n) * LaurentPolynomial.T (n : ℤ) *
            (LaurentPolynomial.C c * LaurentPolynomial.T 1)
        = (LaurentPolynomial.C (c ^ n) * LaurentPolynomial.C c) *
            (LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T 1) := by ring
      _ = LaurentPolynomial.C (c ^ (n + 1)) * LaurentPolynomial.T ((n + 1 : ℕ) : ℤ) := by
            rw [← map_mul, ← pow_succ, ← LaurentPolynomial.T_add, Nat.cast_add, Nat.cast_one]

theorem laurentXi_mul_inv {c : ℂ} (hc : c ≠ 0) :
    laurentXi c * (LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T (-1)) = 1 := by
  rw [laurentXi_def]
  calc LaurentPolynomial.C c * LaurentPolynomial.T 1 *
          (LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T (-1))
      = (LaurentPolynomial.C c * LaurentPolynomial.C c⁻¹) *
          (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by ring
    _ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hc, map_one, ← LaurentPolynomial.T_add,
            add_neg_cancel, LaurentPolynomial.T_zero, mul_one]

theorem isUnit_laurentXi {c : ℂ} (hc : c ≠ 0) : IsUnit (laurentXi c) :=
  isUnit_iff_exists_inv.mpr ⟨_, laurentXi_mul_inv hc⟩

/-- Equivariant monodromy trace on $M_2(\mathbb{C}[T, T^{-1}])$, extracting the $T^0$ coefficient
of the matrix trace $\mathrm{Tr}\,M(T)$. -/
noncomputable def equivariantTrace (M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)) : ℂ :=
  (Matrix.trace M).coeff 0

theorem equivariantTrace_def (M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)) :
    equivariantTrace M = (Matrix.trace M).coeff 0 := by rfl

theorem equivariantTrace_eq_sum (M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)) :
    equivariantTrace M = (M 0 0).coeff 0 + (M 1 1).coeff 0 := by
  rw [equivariantTrace_def, Matrix.trace_fin_two]
  simp

@[simp]
theorem equivariantTrace_zero : equivariantTrace 0 = 0 := by
  simp [equivariantTrace_def]

@[simp]
theorem equivariantTrace_one : equivariantTrace 1 = 2 := by
  rw [equivariantTrace_eq_sum]
  simp
  norm_num

@[simp]
theorem equivariantTrace_add (A B : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)) :
    equivariantTrace (A + B) = equivariantTrace A + equivariantTrace B := by
  simp [equivariantTrace_def, Matrix.trace_add]

@[simp]
theorem equivariantTrace_sub (A B : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)) :
    equivariantTrace (A - B) = equivariantTrace A - equivariantTrace B := by
  simp [equivariantTrace_def, Matrix.trace_sub]

@[simp]
theorem equivariantTrace_neg (A : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)) :
    equivariantTrace (-A) = -equivariantTrace A := by
  simp [equivariantTrace_def, Matrix.trace_neg]

@[simp]
theorem equivariantTrace_C_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)) :
    equivariantTrace (LaurentPolynomial.C c • A) = c * equivariantTrace A := by
  rw [equivariantTrace_def, equivariantTrace_def, Matrix.trace_smul, smul_eq_mul,
    LaurentPolynomial.coeff_C_mul]

theorem equivariantTrace_transpose (A : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)) :
    equivariantTrace Aᵀ = equivariantTrace A := by
  rw [equivariantTrace_def, Matrix.trace_transpose, equivariantTrace_def]

/-- Cyclicity of the equivariant trace on $M_2(\mathbb{C}[T, T^{-1}])$. -/
theorem equivariantTrace_mul_comm (A B : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)) :
    equivariantTrace (A * B) = equivariantTrace (B * A) := by
  rw [equivariantTrace_def, equivariantTrace_def, Matrix.trace_mul_comm]

/-- Gauge invariance of the regularized equivariant trace under conjugation by any invertible
Laurent-polynomial matrix. -/
theorem equivariantTrace_conj (U M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ))
    (hU : IsUnit U) :
    equivariantTrace
      (U * M * (↑hU.unit⁻¹ : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ))) =
      equivariantTrace M := by
  rw [equivariantTrace_mul_comm, ← Matrix.mul_assoc]
  have hinv : (↑hU.unit⁻¹ : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)) * U = 1 := by
    simpa [hU.unit_spec] using hU.unit.inv_mul
  rw [hinv, Matrix.one_mul]

/-- For constant monodromy matrices lifted via `LaurentPolynomial.C`, the equivariant trace
coincides with the ordinary matrix trace. -/
theorem equivariantTrace_map_C (A : Matrix (Fin 2) (Fin 2) ℂ) :
    equivariantTrace (A.map LaurentPolynomial.C) = A.trace := by
  rw [equivariantTrace_eq_sum, Matrix.trace_fin_two]
  simp [LaurentPolynomial.C_apply]

theorem equivariantTrace_stokesMatrixLaurent (c : ℂ) (ℓ : ℤ) :
    equivariantTrace (stokesMatrixLaurent c ℓ) = if ℓ = 0 then -1 else 0 := by
  rw [equivariantTrace_eq_sum]
  simp only [stokesMatrixLaurent_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  have h0 : (0 : LaurentPolynomial ℂ).coeff 0 = 0 := by simp
  have hneg : (-(LaurentPolynomial.C (c ^ ℓ) * LaurentPolynomial.T ℓ)).coeff 0 =
      -((LaurentPolynomial.C (c ^ ℓ) * LaurentPolynomial.T ℓ).coeff 0) := by simp
  rw [h0, add_zero, hneg, coeff_C_mul_T_zero]
  split_ifs with h
  · subst h; simp
  · simp

theorem equivariantTrace_logCutJumpLaurent (c : ℂ) (ℓ : ℤ) :
    equivariantTrace (logCutJumpLaurent c ℓ) = if ℓ = 0 then 2 else 0 := by
  rw [equivariantTrace_eq_sum]
  simp only [logCutJumpLaurent_apply, Fin.isValue, ↓reduceIte, one_ne_zero, coeff_C_mul_T_zero,
    neg_eq_zero]
  split_ifs with h
  · subst h; simp; norm_num
  · simp

theorem equivariantTrace_transportOffDiagLaurent (Y : ℂ) :
    equivariantTrace (transportOffDiagLaurent Y) = 0 := by
  rw [transportOffDiagLaurent_def, equivariantTrace_map_C, Matrix.trace_fin_two]
  simp

theorem equivariantTrace_transportDiagLaurent (Y : ℂ) :
    equivariantTrace (transportDiagLaurent Y) = Y + Y⁻¹ := by
  rw [transportDiagLaurent_def, equivariantTrace_map_C, Matrix.trace_fin_two]
  simp

/-- The $(m, n)$-th $2 \times 2$ block $\mathbb{M}_{m, n} = M_{m - n}$ of the infinite-dimensional
$\mathbb{Z}$-indexed shift matrix associated to a Laurent-polynomial monodromy matrix
$M(T) = \sum_k M_k T^k$. -/
noncomputable def toInfiniteMonodromy (M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ))
    (m n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M.map fun p ↦ p.coeff (m - n)

theorem toInfiniteMonodromy_def (M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ)) (m n : ℤ) :
    toInfiniteMonodromy M m n = M.map fun p ↦ p.coeff (m - n) := by rfl

@[simp]
theorem toInfiniteMonodromy_apply (M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ))
    (m n : ℤ) (i j : Fin 2) :
    toInfiniteMonodromy M m n i j = (M i j).coeff (m - n) := by rfl

/-- Toeplitz shift invariance $\mathbb{M}_{m + k, n + k} = \mathbb{M}_{m, n}$ of the
infinite-dimensional monodromy matrix. -/
theorem toInfiniteMonodromy_shift (M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ))
    (m n k : ℤ) :
    toInfiniteMonodromy M (m + k) (n + k) = toInfiniteMonodromy M m n := by
  ext i j
  simp [add_sub_add_right_eq_sub]

/-- A constant matrix lifts to a block-diagonal infinite-dimensional monodromy matrix. -/
theorem toInfiniteMonodromy_map_C (A : Matrix (Fin 2) (Fin 2) ℂ) (m n : ℤ) :
    toInfiniteMonodromy (A.map LaurentPolynomial.C) m n = if m = n then A else 0 := by
  ext i j
  simp only [toInfiniteMonodromy_apply, Matrix.map_apply, LaurentPolynomial.C_apply, sub_eq_zero]
  split_ifs <;> simp

/-- The trace of every diagonal $2 \times 2$ block $\mathbb{M}_{n, n}$ of the infinite-dimensional
monodromy matrix equals the equivariant monodromy trace of $M$. -/
theorem trace_toInfiniteMonodromy_diag (M : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ))
    (n : ℤ) :
    (toInfiniteMonodromy M n n).trace = equivariantTrace M := by
  rw [Matrix.trace_fin_two, equivariantTrace_eq_sum]
  simp

end Papers.arxiv_2406_00175

end
