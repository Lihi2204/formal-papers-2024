module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akinori Nishino, Naomichi Hatano, "Exact
   time-evolving scattering states in open quantum-dot systems with an interaction: Discovery of
   time-evolving resonant states", arXiv:2403.10251 (v1), https://arxiv.org/abs/2403.10251, DOI:
   https://doi.org/10.1088/1751-8121/ad4d31. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10251.DoubleQuantumDot
public import Papers.arxiv_2403_10251.Wavefunctions
public import Papers.arxiv_2403_10251.SchrodingerEq
public import Papers.arxiv_2403_10251.TwoElectronScatteringDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Slater Determinant and Interaction Kernel Definition for Two-Electron Scattering

This module defines the interaction-kernel two-electron wavefunction `interactionKernelWavefunction`
parametrized by a transient dot amplitude $X_\alpha(\tau)$, establishes the exact decomposition of
`DoubleQuantumDot.twoElectronScatteringWavefunction` as a Slater determinant plus this kernel, and
proves that `twoElectronSlaterWavefunction ψ₁ ψ₂` solves the two-electron Schrödinger equations when
$U' = 0$ (and satisfies every component equation except the $U'$ source term in general).

## Main declarations

- `interactionKernelLead`, `interactionKernelLeadDot`, `interactionKernelDoubleOcc`,
  `interactionKernelWavefunction`: interaction-induced two-electron kernel parametrized by
  $X_\alpha(\tau)$.
- `twoElectronScatteringWavefunction_eq_slater_add_kernel`: exact decomposition of
  `DoubleQuantumDot.twoElectronScatteringWavefunction` into the one-electron scattering Slater
  determinant plus `interactionKernelWavefunction`.
- `twoElectronSlaterWavefunction_antisymm`, `twoElectronSlaterWavefunction_lead_pde`,
  `twoElectronSlaterWavefunction_lead_characteristic`,
  `twoElectronSlaterWavefunction_lead_matching`, `twoElectronSlaterWavefunction_leadDot_pde`,
  `twoElectronSlaterWavefunction_leadDot_matching`, `twoElectronSlaterWavefunction_doubleOcc_ode`:
  componentwise Schrödinger identities for Slater determinants of one-electron solutions.
- `twoElectronSlaterWavefunction_isSol`: noninteracting ($U' = 0$) Slater determinant theorem.

## Source correspondence

- `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v1`):
  - Two-electron interaction ansatz and $U' = 0$ Slater reduction: Section 3.2, lines 1203–1246
    and 1471–1473.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_10251

open DoubleQuantumDot
  (twoElectronSlaterWavefunction twoElectronSlaterWavefunction_lead
    twoElectronSlaterWavefunction_leadDot twoElectronSlaterWavefunction_doubleOcc
    twoElectronScatteringWavefunction_lead twoElectronScatteringWavefunction_leadDot
    twoElectronScatteringWavefunction_doubleOcc)

/-! ### Private projection helpers -/

private lemma oneElectronScatteringWavefunction_lead_eq
    (dqd : DoubleQuantumDot) (l : Fin 2) (k : ℝ) (m : Fin 2) (x t : ℝ) :
    (dqd.oneElectronScatteringWavefunction l k).lead m x t =
      dqd.oneElectronScatteringLead l k m x t := rfl

private lemma oneElectronScatteringWavefunction_dot_eq
    (dqd : DoubleQuantumDot) (l : Fin 2) (k : ℝ) (α : Fin 2) (t : ℝ) :
    (dqd.oneElectronScatteringWavefunction l k).dot α t =
      dqd.oneElectronScatteringDot l k α t := rfl

private lemma twoElectronScatteringLead_eq
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    dqd.twoElectronScatteringLead l₁ l₂ k₁ k₂ m₁ m₂ x₁ x₂ t =
      (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
        dqd.oneElectronScatteringLead (![l₁, l₂] (P 0)) (![k₁, k₂] (P 0)) m₁ x₁ t *
        dqd.oneElectronScatteringLead (![l₁, l₂] (P 1)) (![k₁, k₂] (P 1)) m₂ x₂ t) -
      Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
        (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
          dqd.couplingY (![m₁, m₂] (Q 1)) α s *
          dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α ((![x₁, x₂] (Q 1)) - t) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
            ((![x₁, x₂] (Q 1) : ℂ) - ![x₁, x₂] (Q 0))) *
          heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
          heavisideHalf (![x₁, x₂] (Q 0)) := rfl

private lemma twoElectronScatteringLeadDot_eq
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (m α : Fin 2) (x t : ℝ) :
    dqd.twoElectronScatteringLeadDot l₁ l₂ k₁ k₂ m α x t =
      (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
        dqd.oneElectronScatteringLead (![l₁, l₂] (P 0)) (![k₁, k₂] (P 0)) m x t *
        dqd.oneElectronScatteringDot (![l₁, l₂] (P 1)) (![k₁, k₂] (P 1)) α t) -
      (∑ s : BranchSign, dqd.couplingY m α s * dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α (x - t) *
        Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (x : ℂ))) *
        heavisideHalf x := rfl

private lemma twoElectronScatteringDoubleOcc_eq
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α β : Fin 2) (t : ℝ) :
    dqd.twoElectronScatteringDoubleOcc l₁ l₂ k₁ k₂ α β t =
      if α = β then 0
      else
        (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
          dqd.oneElectronScatteringDot (![l₁, l₂] (P 0)) (![k₁, k₂] (P 0)) α t *
          dqd.oneElectronScatteringDot (![l₁, l₂] (P 1)) (![k₁, k₂] (P 1)) (otherDot α) t) +
        dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α (-t) := rfl

/-! ### Interaction kernel definition and Slater decomposition -/

/-- Interaction-induced two-lead kernel amplitude parametrized by $X_\alpha(\tau)$. -/
noncomputable def interactionKernelLead
    (dqd : DoubleQuantumDot) (X : Fin 2 → ℝ → ℂ)
    (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) : ℂ :=
  let m : Fin 2 → Fin 2 := ![m₁, m₂]
  let x : Fin 2 → ℝ := ![x₁, x₂]
  (-Complex.I) * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
    (Equiv.Perm.sign Q : ℂ) * dqd.v (m (Q 0)) α * dqd.couplingY (m (Q 1)) α s *
      X α (x (Q 1) - t) *
      Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * ((x (Q 1) : ℂ) - x (Q 0))) *
      heavisideHalf (x (Q 1) - x (Q 0)) * heavisideHalf (x (Q 0))

/-- Interaction-induced mixed lead-dot kernel amplitude parametrized by $X_\alpha(\tau)$. -/
noncomputable def interactionKernelLeadDot
    (dqd : DoubleQuantumDot) (X : Fin 2 → ℝ → ℂ) (m α : Fin 2) (x t : ℝ) : ℂ :=
  -(∑ s : BranchSign, dqd.couplingY m α s * X α (x - t) *
    Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (x : ℂ))) * heavisideHalf x

/-- Interaction-induced double-occupancy kernel amplitude parametrized by $X_\alpha(\tau)$. -/
noncomputable def interactionKernelDoubleOcc
    (X : Fin 2 → ℝ → ℂ) (α β : Fin 2) (t : ℝ) : ℂ :=
  if α = β then 0 else X α (-t)

/-- Two-electron interaction-kernel wavefunction parametrized by $X_\alpha(\tau)$. -/
noncomputable def interactionKernelWavefunction
    (dqd : DoubleQuantumDot) (X : Fin 2 → ℝ → ℂ) : TwoElectronWavefunction where
  lead := interactionKernelLead dqd X
  leadDot := interactionKernelLeadDot dqd X
  doubleOcc := interactionKernelDoubleOcc X

@[simp, grind =]
theorem interactionKernelWavefunction_lead
    (dqd : DoubleQuantumDot) (X : Fin 2 → ℝ → ℂ) (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    (interactionKernelWavefunction dqd X).lead m₁ m₂ x₁ x₂ t =
      interactionKernelLead dqd X m₁ m₂ x₁ x₂ t := rfl

@[simp, grind =]
theorem interactionKernelWavefunction_leadDot
    (dqd : DoubleQuantumDot) (X : Fin 2 → ℝ → ℂ) (m α : Fin 2) (x t : ℝ) :
    (interactionKernelWavefunction dqd X).leadDot m α x t =
      interactionKernelLeadDot dqd X m α x t := rfl

@[simp, grind =]
theorem interactionKernelWavefunction_doubleOcc
    (X : Fin 2 → ℝ → ℂ) (dqd : DoubleQuantumDot) (α β : Fin 2) (t : ℝ) :
    (interactionKernelWavefunction dqd X).doubleOcc α β t =
      interactionKernelDoubleOcc X α β t := rfl

/-- Decomposition of `dqd.twoElectronScatteringWavefunction l₁ l₂ k₁ k₂` as the Slater
determinant of one-electron scattering states plus the interaction kernel generated by
`dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂`. -/
theorem twoElectronScatteringWavefunction_eq_slater_add_kernel
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) :
    dqd.twoElectronScatteringWavefunction l₁ l₂ k₁ k₂ =
      twoElectronSlaterWavefunction
          (dqd.oneElectronScatteringWavefunction l₁ k₁)
          (dqd.oneElectronScatteringWavefunction l₂ k₂) +
        interactionKernelWavefunction dqd (dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂) := by
  refine TwoElectronWavefunction.ext ?_ ?_ ?_
  · funext m₁ m₂ x₁ x₂ t
    simp only [twoElectronScatteringWavefunction_lead, twoElectronScatteringLead_eq,
      TwoElectronWavefunction.add_lead, twoElectronSlaterWavefunction_lead,
      oneElectronScatteringWavefunction_lead_eq, interactionKernelWavefunction_lead,
      interactionKernelLead]
    have hperm := sum_perm_fin2 (fun i j : Fin 2 ↦
      dqd.oneElectronScatteringLead (![l₁, l₂] i) (![k₁, k₂] i) m₁ x₁ t *
      dqd.oneElectronScatteringLead (![l₁, l₂] j) (![k₁, k₂] j) m₂ x₂ t)
    simp only [mul_assoc] at hperm ⊢
    rw [hperm]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · funext m α x t
    simp only [twoElectronScatteringWavefunction_leadDot, twoElectronScatteringLeadDot_eq,
      TwoElectronWavefunction.add_leadDot, twoElectronSlaterWavefunction_leadDot,
      oneElectronScatteringWavefunction_lead_eq, oneElectronScatteringWavefunction_dot_eq,
      interactionKernelWavefunction_leadDot, interactionKernelLeadDot]
    have hperm := sum_perm_fin2 (fun i j : Fin 2 ↦
      dqd.oneElectronScatteringLead (![l₁, l₂] i) (![k₁, k₂] i) m x t *
      dqd.oneElectronScatteringDot (![l₁, l₂] j) (![k₁, k₂] j) α t)
    simp only [mul_assoc] at hperm ⊢
    rw [hperm]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · funext α β t
    simp only [twoElectronScatteringWavefunction_doubleOcc, twoElectronScatteringDoubleOcc_eq,
      TwoElectronWavefunction.add_doubleOcc, twoElectronSlaterWavefunction_doubleOcc,
      oneElectronScatteringWavefunction_dot_eq, interactionKernelWavefunction_doubleOcc,
      interactionKernelDoubleOcc]
    split_ifs with h
    · subst h; ring
    · have hother : otherDot α = β := by
        fin_cases α <;> fin_cases β <;> simp at h ⊢
      rw [hother]
      have hperm := sum_perm_fin2 (fun i j : Fin 2 ↦
        dqd.oneElectronScatteringDot (![l₁, l₂] i) (![k₁, k₂] i) α t *
        dqd.oneElectronScatteringDot (![l₁, l₂] j) (![k₁, k₂] j) β t)
      simp only [mul_assoc] at hperm ⊢
      rw [hperm]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ### Slater determinant Schrödinger identities -/

/-- Fermionic antisymmetry of `twoElectronSlaterWavefunction ψ₁ ψ₂`. -/
theorem twoElectronSlaterWavefunction_antisymm
    (ψ₁ ψ₂ : OneElectronWavefunction) :
    (twoElectronSlaterWavefunction ψ₁ ψ₂).IsAntisymmetric := by
  refine ⟨fun m₁ m₂ x₁ x₂ t ↦ ?_, fun α β t ↦ ?_⟩ <;>
    simp only [twoElectronSlaterWavefunction_lead, twoElectronSlaterWavefunction_doubleOcc] <;>
    ring

/-- Two-lead chiral transport PDE for `twoElectronSlaterWavefunction ψ₁ ψ₂`. -/
theorem twoElectronSlaterWavefunction_lead_pde
    {dqd : DoubleQuantumDot} {ψ₁ ψ₂ : OneElectronWavefunction}
    (hψ₁ : IsOneElectronSchrodingerSol dqd ψ₁) (hψ₂ : IsOneElectronSchrodingerSol dqd ψ₂)
    {t : ℝ} (ht : 0 < t) {m₁ m₂ : Fin 2} {x₁ x₂ : ℝ}
    (hx10 : x₁ ≠ 0) (hx20 : x₂ ≠ 0) (hx1t : x₁ ≠ t) (hx2t : x₂ ≠ t) :
    ∃ gx₁ gx₂ gt : ℂ,
      HasDerivAt (fun y₁ ↦ (twoElectronSlaterWavefunction ψ₁ ψ₂).lead m₁ m₂ y₁ x₂ t) gx₁ x₁ ∧
      HasDerivAt (fun y₂ ↦ (twoElectronSlaterWavefunction ψ₁ ψ₂).lead m₁ m₂ x₁ y₂ t) gx₂ x₂ ∧
      HasDerivAt (fun τ ↦ (twoElectronSlaterWavefunction ψ₁ ψ₂).lead m₁ m₂ x₁ x₂ τ) gt t ∧
      Complex.I * gt = (1 / Complex.I) * (gx₁ + gx₂) := by
  obtain ⟨gx1a, gt1a, hgx1a, hgt1a, hpde1a⟩ := hψ₁.lead_pde t ht m₁ x₁ hx10 hx1t
  obtain ⟨gx2a, gt2a, hgx2a, hgt2a, hpde2a⟩ := hψ₁.lead_pde t ht m₂ x₂ hx20 hx2t
  obtain ⟨gx1b, gt1b, hgx1b, hgt1b, hpde1b⟩ := hψ₂.lead_pde t ht m₁ x₁ hx10 hx1t
  obtain ⟨gx2b, gt2b, hgx2b, hgt2b, hpde2b⟩ := hψ₂.lead_pde t ht m₂ x₂ hx20 hx2t
  refine ⟨gx1a * ψ₂.lead m₂ x₂ t - gx1b * ψ₁.lead m₂ x₂ t,
    ψ₁.lead m₁ x₁ t * gx2b - ψ₂.lead m₁ x₁ t * gx2a,
    (gt1a * ψ₂.lead m₂ x₂ t + ψ₁.lead m₁ x₁ t * gt2b) -
      (gt1b * ψ₁.lead m₂ x₂ t + ψ₂.lead m₁ x₁ t * gt2a), ?_, ?_, ?_, ?_⟩
  · exact (hgx1a.mul_const _).sub (hgx1b.mul_const _)
  · exact (hgx2b.const_mul _).sub (hgx2a.const_mul _)
  · exact (hgt1a.mul hgt2b).sub (hgt1b.mul hgt2a)
  · linear_combination ψ₂.lead m₂ x₂ t * hpde1a + ψ₁.lead m₁ x₁ t * hpde2b -
      ψ₂.lead m₁ x₁ t * hpde2a - ψ₁.lead m₂ x₂ t * hpde1b

/-- Characteristic translation invariance for `twoElectronSlaterWavefunction ψ₁ ψ₂`. -/
theorem twoElectronSlaterWavefunction_lead_characteristic
    {dqd : DoubleQuantumDot} {ψ₁ ψ₂ : OneElectronWavefunction}
    (hψ₁ : IsOneElectronSchrodingerSol dqd ψ₁) (hψ₂ : IsOneElectronSchrodingerSol dqd ψ₂)
    (m₁ m₂ : Fin 2) {x₁ x₂ : ℝ} (hx10 : x₁ ≠ 0) (hx20 : x₂ ≠ 0) {t : ℝ} (ht : 0 ≤ t)
    {a : ℝ} (hx1a : 0 < x₁ * (x₁ + a)) (hx2a : 0 < x₂ * (x₂ + a)) (hta : 0 ≤ t + a) :
    (twoElectronSlaterWavefunction ψ₁ ψ₂).lead m₁ m₂ (x₁ + a) (x₂ + a) (t + a) =
      (twoElectronSlaterWavefunction ψ₁ ψ₂).lead m₁ m₂ x₁ x₂ t := by
  simp only [twoElectronSlaterWavefunction_lead,
    hψ₁.lead_characteristic m₁ x₁ hx10 t ht a hx1a hta,
    hψ₂.lead_characteristic m₂ x₂ hx20 t ht a hx2a hta,
    hψ₂.lead_characteristic m₁ x₁ hx10 t ht a hx1a hta,
    hψ₁.lead_characteristic m₂ x₂ hx20 t ht a hx2a hta]

/-- Second-coordinate jump matching and midpoint rule for `twoElectronSlaterWavefunction`. -/
theorem twoElectronSlaterWavefunction_lead_matching_second
    {dqd : DoubleQuantumDot} {ψ₁ ψ₂ : OneElectronWavefunction}
    (hψ₁ : IsOneElectronSchrodingerSol dqd ψ₁) (hψ₂ : IsOneElectronSchrodingerSol dqd ψ₂)
    {t : ℝ} (ht : 0 < t) (x : ℝ) (m₁ m₂ : Fin 2) :
    ∃ g2Plus g2Minus : ℂ,
      Filter.Tendsto
        (fun y ↦ (twoElectronSlaterWavefunction ψ₁ ψ₂).lead m₁ m₂ x y t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds g2Plus) ∧
      Filter.Tendsto
        (fun y ↦ (twoElectronSlaterWavefunction ψ₁ ψ₂).lead m₁ m₂ x y t)
        (nhdsWithin 0 (Set.Iio 0)) (nhds g2Minus) ∧
      g2Plus - g2Minus +
        Complex.I * ∑ α : Fin 2,
          dqd.v m₂ α * (twoElectronSlaterWavefunction ψ₁ ψ₂).leadDot m₁ α x t = 0 ∧
      (twoElectronSlaterWavefunction ψ₁ ψ₂).lead m₁ m₂ x 0 t =
        (1 / 2 : ℂ) * (g2Plus + g2Minus) := by
  obtain ⟨gp1, gm1, hgp1, hgm1, hj1, hmid1⟩ := hψ₁.lead_matching t ht m₂
  obtain ⟨gp2, gm2, hgp2, hgm2, hj2, hmid2⟩ := hψ₂.lead_matching t ht m₂
  refine ⟨ψ₁.lead m₁ x t * gp2 - ψ₂.lead m₁ x t * gp1,
    ψ₁.lead m₁ x t * gm2 - ψ₂.lead m₁ x t * gm1, ?_, ?_, ?_, ?_⟩
  · exact (hgp2.const_mul _).sub (hgp1.const_mul _)
  · exact (hgm2.const_mul _).sub (hgm1.const_mul _)
  · simp only [twoElectronSlaterWavefunction_leadDot, mul_sub, Finset.sum_sub_distrib]
    have hmul : ∀ (c : ℂ) (e : Fin 2 → ℂ),
        (∑ α : Fin 2, dqd.v m₂ α * (c * e α)) = c * ∑ α : Fin 2, dqd.v m₂ α * e α := by
      intro c e
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hmul _ (fun α ↦ ψ₂.dot α t), hmul _ (fun α ↦ ψ₁.dot α t)]
    linear_combination ψ₁.lead m₁ x t * hj2 - ψ₂.lead m₁ x t * hj1
  · simp only [twoElectronSlaterWavefunction_lead, hmid1, hmid2]
    ring

/-- Mixed lead-dot PDE for `twoElectronSlaterWavefunction ψ₁ ψ₂`. -/
theorem twoElectronSlaterWavefunction_leadDot_pde
    {dqd : DoubleQuantumDot} {ψ₁ ψ₂ : OneElectronWavefunction}
    (hψ₁ : IsOneElectronSchrodingerSol dqd ψ₁) (hψ₂ : IsOneElectronSchrodingerSol dqd ψ₂)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx0 : x ≠ 0) (hxt : x ≠ t) (m α : Fin 2) :
    ∃ ex et : ℂ,
      HasDerivAt (fun y ↦ (twoElectronSlaterWavefunction ψ₁ ψ₂).leadDot m α y t) ex x ∧
      HasDerivAt (fun τ ↦ (twoElectronSlaterWavefunction ψ₁ ψ₂).leadDot m α x τ) et t ∧
      Complex.I * et =
        (1 / Complex.I) * ex +
          (dqd.epsD α : ℂ) * (twoElectronSlaterWavefunction ψ₁ ψ₂).leadDot m α x t +
          (∑ n : Fin 2, star (dqd.v n α) * (twoElectronSlaterWavefunction ψ₁ ψ₂).lead m n x 0 t) +
          dqd.vPrimeDot α * (twoElectronSlaterWavefunction ψ₁ ψ₂).leadDot m (otherDot α) x t := by
  obtain ⟨gx1, gt1, hgx1, hgt1, hpde1⟩ := hψ₁.lead_pde t ht m x hx0 hxt
  obtain ⟨gx2, gt2, hgx2, hgt2, hpde2⟩ := hψ₂.lead_pde t ht m x hx0 hxt
  obtain ⟨et1, het1, hode1⟩ := hψ₁.dot_ode t ht α
  obtain ⟨et2, het2, hode2⟩ := hψ₂.dot_ode t ht α
  refine ⟨gx1 * ψ₂.dot α t - gx2 * ψ₁.dot α t,
    (gt1 * ψ₂.dot α t + ψ₁.lead m x t * et2) - (gt2 * ψ₁.dot α t + ψ₂.lead m x t * et1),
    ?_, ?_, ?_⟩
  · exact (hgx1.mul_const _).sub (hgx2.mul_const _)
  · exact (hgt1.mul het2).sub (hgt2.mul het1)
  · simp only [twoElectronSlaterWavefunction_leadDot, twoElectronSlaterWavefunction_lead,
      mul_sub, Finset.sum_sub_distrib]
    have hsum : ∀ (c : ℂ) (g : Fin 2 → ℂ),
        (∑ n : Fin 2, star (dqd.v n α) * (c * g n)) =
          c * ∑ n : Fin 2, star (dqd.v n α) * g n := by
      intro c g
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hsum _ (fun n ↦ ψ₂.lead n 0 t), hsum _ (fun n ↦ ψ₁.lead n 0 t)]
    linear_combination ψ₂.dot α t * hpde1 - ψ₁.dot α t * hpde2 +
      ψ₁.lead m x t * hode2 - ψ₂.lead m x t * hode1

/-- Lead-dot jump matching and midpoint rule at $x = 0$ for `twoElectronSlaterWavefunction`. -/
theorem twoElectronSlaterWavefunction_leadDot_matching
    {dqd : DoubleQuantumDot} {ψ₁ ψ₂ : OneElectronWavefunction}
    (hψ₁ : IsOneElectronSchrodingerSol dqd ψ₁) (hψ₂ : IsOneElectronSchrodingerSol dqd ψ₂)
    {t : ℝ} (ht : 0 < t) (m α : Fin 2) :
    ∃ ePlus eMinus : ℂ,
      Filter.Tendsto
        (fun x ↦ (twoElectronSlaterWavefunction ψ₁ ψ₂).leadDot m α x t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ePlus) ∧
      Filter.Tendsto
        (fun x ↦ (twoElectronSlaterWavefunction ψ₁ ψ₂).leadDot m α x t)
        (nhdsWithin 0 (Set.Iio 0)) (nhds eMinus) ∧
      ePlus - eMinus -
        Complex.I * dqd.v m (otherDot α) *
          (twoElectronSlaterWavefunction ψ₁ ψ₂).doubleOcc α (otherDot α) t = 0 ∧
      (twoElectronSlaterWavefunction ψ₁ ψ₂).leadDot m α 0 t = (1 / 2 : ℂ) * (ePlus + eMinus) := by
  obtain ⟨gp1, gm1, hgp1, hgm1, hj1, hmid1⟩ := hψ₁.lead_matching t ht m
  obtain ⟨gp2, gm2, hgp2, hgm2, hj2, hmid2⟩ := hψ₂.lead_matching t ht m
  refine ⟨gp1 * ψ₂.dot α t - gp2 * ψ₁.dot α t, gm1 * ψ₂.dot α t - gm2 * ψ₁.dot α t,
    ?_, ?_, ?_, ?_⟩
  · exact (hgp1.mul_const _).sub (hgp2.mul_const _)
  · exact (hgm1.mul_const _).sub (hgm2.mul_const _)
  · simp only [twoElectronSlaterWavefunction_doubleOcc]
    have hj :
        (gp1 - gm1) * ψ₂.dot α t - (gp2 - gm2) * ψ₁.dot α t =
          (-Complex.I * ∑ β : Fin 2, dqd.v m β * ψ₁.dot β t) * ψ₂.dot α t -
            (-Complex.I * ∑ β : Fin 2, dqd.v m β * ψ₂.dot β t) * ψ₁.dot α t := by
      rw [hj1, hj2]
    have hrhs :
        (-Complex.I * ∑ β : Fin 2, dqd.v m β * ψ₁.dot β t) * ψ₂.dot α t -
          (-Complex.I * ∑ β : Fin 2, dqd.v m β * ψ₂.dot β t) * ψ₁.dot α t =
          Complex.I * dqd.v m (otherDot α) *
            (ψ₁.dot α t * ψ₂.dot (otherDot α) t - ψ₂.dot α t * ψ₁.dot (otherDot α) t) := by
      fin_cases α <;> simp <;> ring
    linear_combination hj + hrhs
  · simp only [twoElectronSlaterWavefunction_leadDot, hmid1, hmid2]
    ring

/-- Double-occupancy ODE identity for `twoElectronSlaterWavefunction ψ₁ ψ₂` (without the
interaction $U'$ term). -/
theorem twoElectronSlaterWavefunction_doubleOcc_ode
    {dqd : DoubleQuantumDot} {ψ₁ ψ₂ : OneElectronWavefunction}
    (hψ₁ : IsOneElectronSchrodingerSol dqd ψ₁) (hψ₂ : IsOneElectronSchrodingerSol dqd ψ₂)
    {t : ℝ} (ht : 0 < t) (α : Fin 2) :
    ∃ ft : ℂ,
      HasDerivAt ((twoElectronSlaterWavefunction ψ₁ ψ₂).doubleOcc α (otherDot α)) ft t ∧
      Complex.I * ft =
        2 * (dqd.epsBar : ℂ) * (twoElectronSlaterWavefunction ψ₁ ψ₂).doubleOcc α (otherDot α) t +
          ∑ m : Fin 2,
            (star (dqd.v m α) * (twoElectronSlaterWavefunction ψ₁ ψ₂).leadDot m (otherDot α) 0 t -
              star (dqd.v m (otherDot α)) *
                (twoElectronSlaterWavefunction ψ₁ ψ₂).leadDot m α 0 t) := by
  obtain ⟨e1a, he1a, ho1a⟩ := hψ₁.dot_ode t ht α
  obtain ⟨e1b, he1b, ho1b⟩ := hψ₁.dot_ode t ht (otherDot α)
  obtain ⟨e2a, he2a, ho2a⟩ := hψ₂.dot_ode t ht α
  obtain ⟨e2b, he2b, ho2b⟩ := hψ₂.dot_ode t ht (otherDot α)
  refine ⟨(e1a * ψ₂.dot (otherDot α) t + ψ₁.dot α t * e2b) -
      (e2a * ψ₁.dot (otherDot α) t + ψ₂.dot α t * e1b), ?_, ?_⟩
  · exact (he1a.mul he2b).sub (he2a.mul he1b)
  · simp only [twoElectronSlaterWavefunction_doubleOcc, twoElectronSlaterWavefunction_leadDot]
    have heps : ((dqd.epsD α : ℂ) + (dqd.epsD (otherDot α) : ℂ)) = 2 * (dqd.epsBar : ℂ) := by
      rw [dqd.epsBar_eq_alpha α]
      push_cast
      ring
    have hv1 : dqd.vPrimeDot (otherDot α) * ψ₁.dot (otherDot (otherDot α)) t =
        dqd.vPrimeDot (otherDot α) * ψ₁.dot α t := by
      rw [otherDot_otherDot]
    have hv2 : dqd.vPrimeDot (otherDot α) * ψ₂.dot (otherDot (otherDot α)) t =
        dqd.vPrimeDot (otherDot α) * ψ₂.dot α t := by
      rw [otherDot_otherDot]
    rw [hv1] at ho1b
    rw [hv2] at ho2b
    have hsum_eq :
        (∑ m : Fin 2,
          (star (dqd.v m α) *
              (ψ₁.lead m 0 t * ψ₂.dot (otherDot α) t - ψ₂.lead m 0 t * ψ₁.dot (otherDot α) t) -
            star (dqd.v m (otherDot α)) *
              (ψ₁.lead m 0 t * ψ₂.dot α t - ψ₂.lead m 0 t * ψ₁.dot α t))) =
        (∑ m : Fin 2, star (dqd.v m α) * ψ₁.lead m 0 t) * ψ₂.dot (otherDot α) t -
        (∑ m : Fin 2, star (dqd.v m α) * ψ₂.lead m 0 t) * ψ₁.dot (otherDot α) t -
        (∑ m : Fin 2, star (dqd.v m (otherDot α)) * ψ₁.lead m 0 t) * ψ₂.dot α t +
        (∑ m : Fin 2, star (dqd.v m (otherDot α)) * ψ₂.lead m 0 t) * ψ₁.dot α t := by
      simp only [sum_fin2]
      ring
    rw [hsum_eq]
    linear_combination ψ₂.dot (otherDot α) t * ho1a + ψ₁.dot α t * ho2b -
      ψ₁.dot (otherDot α) t * ho2a - ψ₂.dot α t * ho1b +
      (ψ₁.dot α t * ψ₂.dot (otherDot α) t - ψ₂.dot α t * ψ₁.dot (otherDot α) t) * heps

/-- For noninteracting leads ($U' = 0$), the antisymmetrized Slater determinant of two
one-electron Schrödinger solutions solves the two-electron time-dependent Schrödinger equations. -/
theorem twoElectronSlaterWavefunction_isSol
    {dqd : DoubleQuantumDot} (hu : dqd.uPrime = 0)
    {ψ₁ ψ₂ : OneElectronWavefunction}
    (hψ₁ : IsOneElectronSchrodingerSol dqd ψ₁) (hψ₂ : IsOneElectronSchrodingerSol dqd ψ₂) :
    IsTwoElectronSchrodingerSol dqd (twoElectronSlaterWavefunction ψ₁ ψ₂) where
  antisymm := twoElectronSlaterWavefunction_antisymm ψ₁ ψ₂
  lead_pde t ht _ _ _ _ hx10 hx20 _ hx1t hx2t :=
    twoElectronSlaterWavefunction_lead_pde hψ₁ hψ₂ ht hx10 hx20 hx1t hx2t
  lead_characteristic m₁ m₂ _ _ hx10 hx20 _ ht _ hx1a hx2a hta :=
    twoElectronSlaterWavefunction_lead_characteristic hψ₁ hψ₂ m₁ m₂ hx10 hx20 ht hx1a hx2a hta
  lead_matching t ht x _ _ m₁ m₂ :=
    ⟨twoElectronSlaterWavefunction_lead_matching_second hψ₁ hψ₂ ht x m₁ m₂,
      lead_matching_first_of_second (twoElectronSlaterWavefunction_antisymm ψ₁ ψ₂)
        (twoElectronSlaterWavefunction_lead_matching_second hψ₁ hψ₂ ht x m₂ m₁)⟩
  leadDot_pde t ht x hx0 hxt m α :=
    twoElectronSlaterWavefunction_leadDot_pde hψ₁ hψ₂ ht hx0 hxt m α
  leadDot_matching t ht m α := twoElectronSlaterWavefunction_leadDot_matching hψ₁ hψ₂ ht m α
  doubleOcc_ode t ht α := by
    obtain ⟨ft, hft, hode⟩ := twoElectronSlaterWavefunction_doubleOcc_ode hψ₁ hψ₂ ht α
    refine ⟨ft, hft, ?_⟩
    rw [hode, hu, Complex.ofReal_zero, add_zero]

end Papers.arxiv_2403_10251
