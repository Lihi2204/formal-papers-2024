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
public import Papers.arxiv_2403_10251.StationaryResonantStates
public import Papers.arxiv_2403_10251.OneElectronScattering

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Time-Evolving Two-Electron Scattering States: Definitions and Initial Conditions

This module defines the stationary and time-evolving two-electron scattering wavefunctions of the
open double quantum-dot (DQD) system with interdot Coulomb interaction $U'$ (Section 3.2 of
Nishino and Hatano, `arXiv:2403.10251v1`), together with their fermionic antisymmetry, initial
two-electron plane-wave conditions at $t = 0$, and noninteracting ($U' = 0$) Slater-determinant
reduction.

## Main declarations

- `DoubleQuantumDot.twoElectronStationaryZComplex`, `DoubleQuantumDot.twoElectronStationaryZ`:
  interaction-induced double-occupancy amplitude $Z_{\alpha, k_1 k_2}^{(\ell_1\ell_2)}$.
- `DoubleQuantumDot.twoElectronStationaryLeadComplex`,
  `DoubleQuantumDot.twoElectronStationaryLead`,
  `DoubleQuantumDot.twoElectronStationaryLeadDotComplex`,
  `DoubleQuantumDot.twoElectronStationaryLeadDot`,
  `DoubleQuantumDot.twoElectronStationaryDoubleOccComplex`,
  `DoubleQuantumDot.twoElectronStationaryDoubleOcc`: stationary two-electron scattering
  eigenstates $(g_{m_1 m_2, k_1 k_2}^{(\ell_1\ell_2)}(x_1, x_2),
  e_{m,\alpha, k_1 k_2}^{(\ell_1\ell_2)}(x),
  f_{\alpha\beta, k_1 k_2}^{(\ell_1\ell_2)})$.
- `DoubleQuantumDot.twoElectronScatteringCorr`: transient interaction amplitude
  $X_{\alpha, k_1 k_2}^{(\ell_1\ell_2)}(\tau)$ (with the corrected antisymmetrized two-plane-wave
  term matching the ODE integral in the proof of Proposition 3.2).
- `DoubleQuantumDot.twoElectronScatteringCorrSource`: unedited source formula from
  `\label{eq:2-state_GDQD_X}`, retained for the compiling counterexample in
  `Papers.arxiv_2403_10251.TwoElectronScatteringSol`.
- `DoubleQuantumDot.twoElectronScatteringLead`, `DoubleQuantumDot.twoElectronScatteringLeadDot`,
  `DoubleQuantumDot.twoElectronScatteringDoubleOcc`,
  `DoubleQuantumDot.twoElectronScatteringWavefunction`: time-evolving two-electron scattering
  wavefunction for $\eta \neq 0$, its fermionic antisymmetry
  (`DoubleQuantumDot.twoElectronScatteringWavefunction_antisymm`), initial plane-wave conditions
  (`DoubleQuantumDot.twoElectronScatteringWavefunction_initial`), and $U' = 0$ reduction
  (`DoubleQuantumDot.twoElectronScatteringWavefunction_uPrime_eq_zero`).

## Source correspondence

- `t-dep-DQD_20240223_arXiv.tex` (`arXiv:2403.10251v1`):
  - Two-electron plane-wave initial conditions: lines
    1185–1197.
  - Proposition 3.2 wavefunctions (`\label{eq:2-scattering-state_GDQD_g}`, and
    `\label{eq:2-state_GDQD_X}`): lines 1203–1288; intermediate ODE solution
    `\label{eq:2-state_GDQD_f}`: lines 1441–1458.
  - Stationary two-electron scattering eigenstates: lines 1738–1798.

## Formalization Notes

In Eq. (`\label{eq:2-state_GDQD_X}`, lines 1250–1280 of `arXiv:2403.10251v1`), the first term inside
$\sum_P \mathrm{sgn}(P)$ is printed as
$\frac{1}{2} Z_{\alpha, k_1 k_2}^{(\ell_1\ell_2)}
(\e^{-\mathrm{i}(k_1+k_2)t} - \e^{-\mathrm{i}E_R^{(2)}t})$,
which is independent of $P \in S_2$ and therefore sums to zero over $P$ because
$\sum_P \mathrm{sgn}(P) = 0$. Inside $\sum_P \mathrm{sgn}(P)$, the intended coefficient is
$\frac{U'}{k_{P_1}+k_{P_2}-E_R^{(2)}} e_{\alpha,k_{P_1}}^{(\ell_{P_1})}
e_{\overline{\alpha},k_{P_2}}^{(\ell_{P_2})}$ (whose alternating sum equals
$Z_{\alpha, k_1 k_2}^{(\ell_1\ell_2)}$, matching lines 1444–1448 and 1743–1747). In the third
term, relabeling $\overline{\beta} \to \beta$ and $\overline{s} \to s$ is algebraically exact
because the sign flip $(-1)^{\alpha+\overline{\beta}} = -(-1)^{\alpha+\beta}$ is absorbed into
reversing the exponential difference. `DoubleQuantumDot.twoElectronScatteringCorr` uses the
corrected first term (and displays the equivalent relabeled third term).
-/

@[expose] public section

namespace Papers.arxiv_2403_10251

namespace DoubleQuantumDot

/-! ### Stationary two-electron scattering eigenstates -/

/-- Interaction-induced double-occupancy amplitude
$Z_{\alpha, k_1 k_2}^{(\ell_1\ell_2)} =
\frac{U'}{k_1 + k_2 - E_R^{(2)}}
\bigl(e_{\alpha, k_1}^{(\ell_1)} e_{\overline{\alpha}, k_2}^{(\ell_2)} -
e_{\alpha, k_2}^{(\ell_2)} e_{\overline{\alpha}, k_1}^{(\ell_1)}\bigr)$
for complex wavenumbers $k_1, k_2 \in \mathbb{C}$. -/
noncomputable def twoElectronStationaryZComplex
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℂ) (α : Fin 2) : ℂ :=
  ((dqd.uPrime : ℂ) / (k₁ + k₂ - dqd.twoBodyResEnergy)) *
    (dqd.oneElectronStationaryDot l₁ α k₁ *
        dqd.oneElectronStationaryDot l₂ (otherDot α) k₂ -
      dqd.oneElectronStationaryDot l₂ α k₂ *
        dqd.oneElectronStationaryDot l₁ (otherDot α) k₁)

/-- Interaction-induced double-occupancy amplitude $Z_{\alpha, k_1 k_2}^{(\ell_1\ell_2)}$ for real
wavenumbers $k_1, k_2 \in \mathbb{R}$. -/
noncomputable def twoElectronStationaryZ
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) : ℂ :=
  dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α

@[simp]
theorem twoElectronStationaryZComplex_ofReal
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) :
    dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α =
      dqd.twoElectronStationaryZ l₁ l₂ k₁ k₂ α :=
  rfl

theorem twoElectronStationaryZComplex_otherDot
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℂ) (α : Fin 2) :
    dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ (otherDot α) =
      -dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α := by
  simp only [twoElectronStationaryZComplex, otherDot_otherDot]
  ring

theorem twoElectronStationaryZ_otherDot
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) :
    dqd.twoElectronStationaryZ l₁ l₂ k₁ k₂ (otherDot α) =
      -dqd.twoElectronStationaryZ l₁ l₂ k₁ k₂ α :=
  dqd.twoElectronStationaryZComplex_otherDot l₁ l₂ k₁ k₂ α

theorem twoElectronStationaryZComplex_eq_sum_perm
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℂ) (α : Fin 2) :
    (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
      ((dqd.uPrime : ℂ) / ((![k₁, k₂] (P 0)) + (![k₁, k₂] (P 1)) - dqd.twoBodyResEnergy)) *
        dqd.oneElectronStationaryDot (![l₁, l₂] (P 0)) α (![k₁, k₂] (P 0)) *
        dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) (otherDot α) (![k₁, k₂] (P 1))) =
      dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α := by
  have hperm := sum_perm_fin2 (fun i j : Fin 2 ↦
    ((dqd.uPrime : ℂ) / ((![k₁, k₂] i) + (![k₁, k₂] j) - dqd.twoBodyResEnergy)) *
      dqd.oneElectronStationaryDot (![l₁, l₂] i) α (![k₁, k₂] i) *
      dqd.oneElectronStationaryDot (![l₁, l₂] j) (otherDot α) (![k₁, k₂] j))
  have hsum :
      (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
        ((dqd.uPrime : ℂ) / ((![k₁, k₂] (P 0)) + (![k₁, k₂] (P 1)) - dqd.twoBodyResEnergy)) *
          dqd.oneElectronStationaryDot (![l₁, l₂] (P 0)) α (![k₁, k₂] (P 0)) *
          dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) (otherDot α) (![k₁, k₂] (P 1))) =
        (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
          (((dqd.uPrime : ℂ) /
              ((![k₁, k₂] (P 0)) + (![k₁, k₂] (P 1)) - dqd.twoBodyResEnergy)) *
            dqd.oneElectronStationaryDot (![l₁, l₂] (P 0)) α (![k₁, k₂] (P 0)) *
            dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) (otherDot α)
              (![k₁, k₂] (P 1)))) := by
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    ring
  rw [hsum, hperm]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, twoElectronStationaryZComplex]
  rw [add_comm k₂ k₁]
  ring

/-- Stationary two-electron scattering lead eigenstate
$g_{m_1 m_2, k_1 k_2}^{(\ell_1\ell_2)}(x_1, x_2)$ analytically continued to complex wavenumbers
$k_1, k_2 \in \mathbb{C}$. -/
noncomputable def twoElectronStationaryLeadComplex
    (dqd : DoubleQuantumDot) (l₁ l₂ m₁ m₂ : Fin 2) (k₁ k₂ : ℂ) (x₁ x₂ : ℝ) : ℂ :=
  let l : Fin 2 → Fin 2 := ![l₁, l₂]
  let k : Fin 2 → ℂ := ![k₁, k₂]
  let m : Fin 2 → Fin 2 := ![m₁, m₂]
  let x : Fin 2 → ℝ := ![x₁, x₂]
  (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
    dqd.oneElectronStationaryLeadComplex (l (P 0)) m₁ (k (P 0)) x₁ *
    dqd.oneElectronStationaryLeadComplex (l (P 1)) m₂ (k (P 1)) x₂) -
  Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
    (Equiv.Perm.sign Q : ℂ) * dqd.v (m (Q 0)) α * dqd.couplingY (m (Q 1)) α s *
      dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α *
      Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * ((x (Q 1) : ℂ) - x (Q 0)) +
        Complex.I * (k₁ + k₂) * (x (Q 1) : ℂ)) *
      heavisideHalf (x (Q 1) - x (Q 0)) * heavisideHalf (x (Q 0))

/-- Stationary two-electron scattering lead eigenstate
$g_{m_1 m_2, k_1 k_2}^{(\ell_1\ell_2)}(x_1, x_2)$ for real wavenumbers $k_1, k_2 \in \mathbb{R}$. -/
noncomputable def twoElectronStationaryLead
    (dqd : DoubleQuantumDot) (l₁ l₂ m₁ m₂ : Fin 2) (k₁ k₂ : ℝ) (x₁ x₂ : ℝ) : ℂ :=
  dqd.twoElectronStationaryLeadComplex l₁ l₂ m₁ m₂ k₁ k₂ x₁ x₂

@[simp]
theorem twoElectronStationaryLeadComplex_ofReal
    (dqd : DoubleQuantumDot) (l₁ l₂ m₁ m₂ : Fin 2) (k₁ k₂ x₁ x₂ : ℝ) :
    dqd.twoElectronStationaryLeadComplex l₁ l₂ m₁ m₂ k₁ k₂ x₁ x₂ =
      dqd.twoElectronStationaryLead l₁ l₂ m₁ m₂ k₁ k₂ x₁ x₂ :=
  rfl

/-- Stationary two-electron mixed lead-dot scattering eigenstate
$e_{m,\alpha, k_1 k_2}^{(\ell_1\ell_2)}(x)$ analytically continued to $k_1, k_2 \in \mathbb{C}$. -/
noncomputable def twoElectronStationaryLeadDotComplex
    (dqd : DoubleQuantumDot) (l₁ l₂ m α : Fin 2) (k₁ k₂ : ℂ) (x : ℝ) : ℂ :=
  let l : Fin 2 → Fin 2 := ![l₁, l₂]
  let k : Fin 2 → ℂ := ![k₁, k₂]
  (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
    dqd.oneElectronStationaryLeadComplex (l (P 0)) m (k (P 0)) x *
    dqd.oneElectronStationaryDot (l (P 1)) α (k (P 1))) -
  (∑ s : BranchSign, dqd.couplingY m α s * dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α *
    Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (x : ℂ) +
      Complex.I * (k₁ + k₂) * (x : ℂ))) *
    heavisideHalf x

/-- Stationary two-electron mixed lead-dot scattering eigenstate
$e_{m,\alpha, k_1 k_2}^{(\ell_1\ell_2)}(x)$ for real wavenumbers $k_1, k_2 \in \mathbb{R}$. -/
noncomputable def twoElectronStationaryLeadDot
    (dqd : DoubleQuantumDot) (l₁ l₂ m α : Fin 2) (k₁ k₂ : ℝ) (x : ℝ) : ℂ :=
  dqd.twoElectronStationaryLeadDotComplex l₁ l₂ m α k₁ k₂ x

@[simp]
theorem twoElectronStationaryLeadDotComplex_ofReal
    (dqd : DoubleQuantumDot) (l₁ l₂ m α : Fin 2) (k₁ k₂ x : ℝ) :
    dqd.twoElectronStationaryLeadDotComplex l₁ l₂ m α k₁ k₂ x =
      dqd.twoElectronStationaryLeadDot l₁ l₂ m α k₁ k₂ x :=
  rfl

/-- Stationary two-electron double-occupancy scattering amplitude
$f_{\alpha\beta, k_1 k_2}^{(\ell_1\ell_2)}$ for complex wavenumbers $k_1, k_2 \in \mathbb{C}$. -/
noncomputable def twoElectronStationaryDoubleOccComplex
    (dqd : DoubleQuantumDot) (l₁ l₂ α β : Fin 2) (k₁ k₂ : ℂ) : ℂ :=
  if α = β then 0
  else
    let l : Fin 2 → Fin 2 := ![l₁, l₂]
    let k : Fin 2 → ℂ := ![k₁, k₂]
    (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
      dqd.oneElectronStationaryDot (l (P 0)) α (k (P 0)) *
      dqd.oneElectronStationaryDot (l (P 1)) (otherDot α) (k (P 1))) +
    dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α

/-- Stationary two-electron double-occupancy scattering amplitude
$f_{\alpha\beta, k_1 k_2}^{(\ell_1\ell_2)}$ for real wavenumbers $k_1, k_2 \in \mathbb{R}$. -/
noncomputable def twoElectronStationaryDoubleOcc
    (dqd : DoubleQuantumDot) (l₁ l₂ α β : Fin 2) (k₁ k₂ : ℝ) : ℂ :=
  dqd.twoElectronStationaryDoubleOccComplex l₁ l₂ α β k₁ k₂

@[simp]
theorem twoElectronStationaryDoubleOccComplex_ofReal
    (dqd : DoubleQuantumDot) (l₁ l₂ α β : Fin 2) (k₁ k₂ : ℝ) :
    dqd.twoElectronStationaryDoubleOccComplex l₁ l₂ α β k₁ k₂ =
      dqd.twoElectronStationaryDoubleOcc l₁ l₂ α β k₁ k₂ :=
  rfl

@[simp]
theorem twoElectronStationaryDoubleOccComplex_diag
    (dqd : DoubleQuantumDot) (l₁ l₂ α : Fin 2) (k₁ k₂ : ℂ) :
    dqd.twoElectronStationaryDoubleOccComplex l₁ l₂ α α k₁ k₂ = 0 := by
  simp [twoElectronStationaryDoubleOccComplex]

theorem twoElectronStationaryDoubleOccComplex_antisymm
    (dqd : DoubleQuantumDot) (l₁ l₂ α β : Fin 2) (k₁ k₂ : ℂ) :
    dqd.twoElectronStationaryDoubleOccComplex l₁ l₂ α β k₁ k₂ =
      -dqd.twoElectronStationaryDoubleOccComplex l₁ l₂ β α k₁ k₂ := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
  · simp
  · have ha := sum_perm_fin2 (fun i j : Fin 2 ↦
      dqd.oneElectronStationaryDot (![l₁, l₂] i) 0 (![k₁, k₂] i) *
      dqd.oneElectronStationaryDot (![l₁, l₂] j) 1 (![k₁, k₂] j))
    have hb := sum_perm_fin2 (fun i j : Fin 2 ↦
      dqd.oneElectronStationaryDot (![l₁, l₂] i) 1 (![k₁, k₂] i) *
      dqd.oneElectronStationaryDot (![l₁, l₂] j) 0 (![k₁, k₂] j))
    have hz : dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ 1 =
        -dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ 0 := by
      simpa using dqd.twoElectronStationaryZComplex_otherDot l₁ l₂ k₁ k₂ 0
    simp only [twoElectronStationaryDoubleOccComplex, h01, h01.symm, ↓reduceIte,
      otherDot_zero, otherDot_one, mul_assoc]
    rw [ha, hb, hz]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · have ha := sum_perm_fin2 (fun i j : Fin 2 ↦
      dqd.oneElectronStationaryDot (![l₁, l₂] i) 1 (![k₁, k₂] i) *
      dqd.oneElectronStationaryDot (![l₁, l₂] j) 0 (![k₁, k₂] j))
    have hb := sum_perm_fin2 (fun i j : Fin 2 ↦
      dqd.oneElectronStationaryDot (![l₁, l₂] i) 0 (![k₁, k₂] i) *
      dqd.oneElectronStationaryDot (![l₁, l₂] j) 1 (![k₁, k₂] j))
    have hz : dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ 1 =
        -dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ 0 := by
      simpa using dqd.twoElectronStationaryZComplex_otherDot l₁ l₂ k₁ k₂ 0
    simp only [twoElectronStationaryDoubleOccComplex, h01, h01.symm, ↓reduceIte,
      otherDot_zero, otherDot_one, mul_assoc]
    rw [ha, hb, hz]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp

private lemma sum_perm_fin2_comm
    (f : Equiv.Perm (Fin 2) → Fin 2 → BranchSign → ℂ) :
    (∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign, f Q α s) =
      ∑ s : BranchSign, ∑ α : Fin 2, ∑ Q : Equiv.Perm (Fin 2), f Q α s := by
  calc
    (∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign, f Q α s)
      = ∑ Q : Equiv.Perm (Fin 2), ∑ s : BranchSign, ∑ α : Fin 2, f Q α s :=
          Finset.sum_congr rfl fun Q _ ↦ Finset.sum_comm
    _ = ∑ s : BranchSign, ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, f Q α s :=
          Finset.sum_comm
    _ = ∑ s : BranchSign, ∑ α : Fin 2, ∑ Q : Equiv.Perm (Fin 2), f Q α s :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm

theorem twoElectronStationaryLeadComplex_antisymm
    (dqd : DoubleQuantumDot) (l₁ l₂ m₁ m₂ : Fin 2) (k₁ k₂ : ℂ) (x₁ x₂ : ℝ) :
    dqd.twoElectronStationaryLeadComplex l₁ l₂ m₁ m₂ k₁ k₂ x₁ x₂ =
      -dqd.twoElectronStationaryLeadComplex l₁ l₂ m₂ m₁ k₁ k₂ x₂ x₁ := by
  have h1 :
      (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
        dqd.oneElectronStationaryLeadComplex (![l₁, l₂] (P 0)) m₁ (![k₁, k₂] (P 0)) x₁ *
        dqd.oneElectronStationaryLeadComplex (![l₁, l₂] (P 1)) m₂ (![k₁, k₂] (P 1)) x₂) =
      -(∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
        dqd.oneElectronStationaryLeadComplex (![l₁, l₂] (P 0)) m₂ (![k₁, k₂] (P 0)) x₂ *
        dqd.oneElectronStationaryLeadComplex (![l₁, l₂] (P 1)) m₁ (![k₁, k₂] (P 1)) x₁) := by
    have ha := sum_perm_fin2 (fun i j : Fin 2 ↦
      dqd.oneElectronStationaryLeadComplex (![l₁, l₂] i) m₁ (![k₁, k₂] i) x₁ *
      dqd.oneElectronStationaryLeadComplex (![l₁, l₂] j) m₂ (![k₁, k₂] j) x₂)
    have hb := sum_perm_fin2 (fun i j : Fin 2 ↦
      dqd.oneElectronStationaryLeadComplex (![l₁, l₂] i) m₂ (![k₁, k₂] i) x₂ *
      dqd.oneElectronStationaryLeadComplex (![l₁, l₂] j) m₁ (![k₁, k₂] j) x₁)
    simp only [mul_assoc]
    rw [ha, hb]
    ring
  have h2 :
      (∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
        (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
          dqd.couplingY (![m₁, m₂] (Q 1)) α s *
          dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
            ((![x₁, x₂] (Q 1) : ℂ) - ![x₁, x₂] (Q 0)) +
            Complex.I * (k₁ + k₂) * (![x₁, x₂] (Q 1) : ℂ)) *
          heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
          heavisideHalf (![x₁, x₂] (Q 0))) =
      -(∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
        (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₂, m₁] (Q 0)) α *
          dqd.couplingY (![m₂, m₁] (Q 1)) α s *
          dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
            ((![x₂, x₁] (Q 1) : ℂ) - ![x₂, x₁] (Q 0)) +
            Complex.I * (k₁ + k₂) * (![x₂, x₁] (Q 1) : ℂ)) *
          heavisideHalf (![x₂, x₁] (Q 1) - ![x₂, x₁] (Q 0)) *
          heavisideHalf (![x₂, x₁] (Q 0))) := by
    rw [sum_perm_fin2_comm, sum_perm_fin2_comm (fun Q α s ↦
      (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₂, m₁] (Q 0)) α *
        dqd.couplingY (![m₂, m₁] (Q 1)) α s *
        dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α *
        Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
          ((![x₂, x₁] (Q 1) : ℂ) - ![x₂, x₁] (Q 0)) +
          Complex.I * (k₁ + k₂) * (![x₂, x₁] (Q 1) : ℂ)) *
        heavisideHalf (![x₂, x₁] (Q 1) - ![x₂, x₁] (Q 0)) *
        heavisideHalf (![x₂, x₁] (Q 0)))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have ha := sum_perm_fin2 (fun i j : Fin 2 ↦
      dqd.v (![m₁, m₂] i) α * dqd.couplingY (![m₁, m₂] j) α s *
        dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α *
        Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
          ((![x₁, x₂] j : ℂ) - ![x₁, x₂] i) +
          Complex.I * (k₁ + k₂) * (![x₁, x₂] j : ℂ)) *
        heavisideHalf (![x₁, x₂] j - ![x₁, x₂] i) *
        heavisideHalf (![x₁, x₂] i))
    have hb := sum_perm_fin2 (fun i j : Fin 2 ↦
      dqd.v (![m₂, m₁] i) α * dqd.couplingY (![m₂, m₁] j) α s *
        dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α *
        Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
          ((![x₂, x₁] j : ℂ) - ![x₂, x₁] i) +
          Complex.I * (k₁ + k₂) * (![x₂, x₁] j : ℂ)) *
        heavisideHalf (![x₂, x₁] j - ![x₂, x₁] i) *
        heavisideHalf (![x₂, x₁] i))
    have ha' :
        (∑ Q : Equiv.Perm (Fin 2),
          (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
            dqd.couplingY (![m₁, m₂] (Q 1)) α s *
            dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
              ((![x₁, x₂] (Q 1) : ℂ) - ![x₁, x₂] (Q 0)) +
              Complex.I * (k₁ + k₂) * (![x₁, x₂] (Q 1) : ℂ)) *
            heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
            heavisideHalf (![x₁, x₂] (Q 0))) =
        ∑ Q : Equiv.Perm (Fin 2), (Equiv.Perm.sign Q : ℂ) *
          (dqd.v (![m₁, m₂] (Q 0)) α * dqd.couplingY (![m₁, m₂] (Q 1)) α s *
            dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
              ((![x₁, x₂] (Q 1) : ℂ) - ![x₁, x₂] (Q 0)) +
              Complex.I * (k₁ + k₂) * (![x₁, x₂] (Q 1) : ℂ)) *
            heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
            heavisideHalf (![x₁, x₂] (Q 0))) := by
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      ring
    have hb' :
        (∑ Q : Equiv.Perm (Fin 2),
          (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₂, m₁] (Q 0)) α *
            dqd.couplingY (![m₂, m₁] (Q 1)) α s *
            dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
              ((![x₂, x₁] (Q 1) : ℂ) - ![x₂, x₁] (Q 0)) +
              Complex.I * (k₁ + k₂) * (![x₂, x₁] (Q 1) : ℂ)) *
            heavisideHalf (![x₂, x₁] (Q 1) - ![x₂, x₁] (Q 0)) *
            heavisideHalf (![x₂, x₁] (Q 0))) =
        ∑ Q : Equiv.Perm (Fin 2), (Equiv.Perm.sign Q : ℂ) *
          (dqd.v (![m₂, m₁] (Q 0)) α * dqd.couplingY (![m₂, m₁] (Q 1)) α s *
            dqd.twoElectronStationaryZComplex l₁ l₂ k₁ k₂ α *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
              ((![x₂, x₁] (Q 1) : ℂ) - ![x₂, x₁] (Q 0)) +
              Complex.I * (k₁ + k₂) * (![x₂, x₁] (Q 1) : ℂ)) *
            heavisideHalf (![x₂, x₁] (Q 1) - ![x₂, x₁] (Q 0)) *
            heavisideHalf (![x₂, x₁] (Q 0))) := by
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      ring
    rw [ha', hb', ha, hb]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp only [twoElectronStationaryLeadComplex]
  rw [h1, h2]
  ring

theorem twoElectronStationaryLead_antisymm
    (dqd : DoubleQuantumDot) (l₁ l₂ m₁ m₂ : Fin 2) (k₁ k₂ x₁ x₂ : ℝ) :
    dqd.twoElectronStationaryLead l₁ l₂ m₁ m₂ k₁ k₂ x₁ x₂ =
      -dqd.twoElectronStationaryLead l₁ l₂ m₂ m₁ k₁ k₂ x₂ x₁ :=
  dqd.twoElectronStationaryLeadComplex_antisymm l₁ l₂ m₁ m₂ k₁ k₂ x₁ x₂

/-! ### Time-evolving two-electron scattering state definitions ($\eta \neq 0$) -/

/-- Transient two-electron interaction amplitude $X_{\alpha, k_1 k_2}^{(\ell_1\ell_2)}(\tau)$,
evaluated at $\tau = -t$ in $f_{\alpha\overline{\alpha}}(t)$ and at $\tau = x_{Q_2} - t$ in
$g_{m_1 m_2}(x_1, x_2, t)$ and $e_{m,\alpha}(x, t)$. -/
noncomputable def twoElectronScatteringCorr
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) (τ : ℝ) : ℂ :=
  let l : Fin 2 → Fin 2 := ![l₁, l₂]
  let k : Fin 2 → ℝ := ![k₁, k₂]
  heavisideZero (-τ) *
    ∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
      (((dqd.uPrime : ℂ) / ((k (P 0) : ℂ) + (k (P 1) : ℂ) - dqd.twoBodyResEnergy)) *
          dqd.oneElectronStationaryDot (l (P 0)) α (k (P 0)) *
          dqd.oneElectronStationaryDot (l (P 1)) (otherDot α) (k (P 1)) *
          (Complex.exp (Complex.I * ((k (P 0) : ℂ) + (k (P 1) : ℂ)) * (τ : ℂ)) -
            Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ))) -
        dqd.oneElectronStationaryDot (l (P 0)) α (k (P 0)) *
          dqd.oneElectronStationaryDot (l (P 1)) (otherDot α) (k (P 1)) *
          (Complex.exp (2 * Complex.I * ((dqd.epsBar : ℂ) - Complex.I * dqd.gammaBar) * (τ : ℂ)) -
            Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ))) +
        (1 / Real.sqrt (2 * Real.pi)) * ∑ β : Fin 2, ∑ s : BranchSign,
          dotSign α * dotSign β *
            ((Complex.I * dqd.conjCouplingY (l (P 0)) (otherDot β) s.flip * (dqd.uPrime : ℂ)) /
              (((k (P 0) : ℂ) - dqd.oneBodyResEnergy s.flip) *
                ((k (P 0) : ℂ) - dqd.oneBodyResEnergy s.flip - (dqd.uPrime : ℂ)))) *
            dqd.oneElectronStationaryDot (l (P 1)) β (k (P 1)) *
            (Complex.exp (Complex.I * ((k (P 0) : ℂ) + dqd.oneBodyResEnergy s) * (τ : ℂ)) -
              Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ))))

/-- Unedited expression for $X_{\alpha, k_1 k_2}^{(\ell_1\ell_2)}(\tau)$ with a
permutation-invariant first summand $\frac{1}{2} Z_{\alpha, k_1 k_2}^{(\ell_1\ell_2)}$ inside
$\sum_P \mathrm{sgn}(P)$. -/
noncomputable def twoElectronScatteringCorrSource
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) (τ : ℝ) : ℂ :=
  let l : Fin 2 → Fin 2 := ![l₁, l₂]
  let k : Fin 2 → ℝ := ![k₁, k₂]
  heavisideZero (-τ) *
    ∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
      ((1 / 2 : ℂ) * dqd.twoElectronStationaryZ l₁ l₂ k₁ k₂ α *
          (Complex.exp (Complex.I * ((k₁ : ℂ) + k₂) * (τ : ℂ)) -
            Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ))) -
        dqd.oneElectronStationaryDot (l (P 0)) α (k (P 0)) *
          dqd.oneElectronStationaryDot (l (P 1)) (otherDot α) (k (P 1)) *
          (Complex.exp (2 * Complex.I * ((dqd.epsBar : ℂ) - Complex.I * dqd.gammaBar) * (τ : ℂ)) -
            Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ))) +
        (1 / Real.sqrt (2 * Real.pi)) * ∑ β : Fin 2, ∑ s : BranchSign,
          dotSign α * dotSign β *
            ((Complex.I * dqd.conjCouplingY (l (P 0)) β s * (dqd.uPrime : ℂ)) /
              (((k (P 0) : ℂ) - dqd.oneBodyResEnergy s) *
                ((k (P 0) : ℂ) - dqd.oneBodyResEnergy s - (dqd.uPrime : ℂ)))) *
            dqd.oneElectronStationaryDot (l (P 1)) (otherDot β) (k (P 1)) *
            (Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ)) -
              Complex.exp (Complex.I * ((k (P 0) : ℂ) + dqd.oneBodyResEnergy s.flip) * (τ : ℂ))))

@[simp]
theorem twoElectronScatteringCorr_nonneg
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) {τ : ℝ} (hτ : 0 ≤ τ) :
    dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α τ = 0 := by
  have hnτ : -τ ≤ 0 := neg_nonpos.mpr hτ
  simp [twoElectronScatteringCorr, heavisideZero_nonpos hnτ]

theorem twoElectronScatteringCorr_zero
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) :
    dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α 0 = 0 :=
  dqd.twoElectronScatteringCorr_nonneg l₁ l₂ k₁ k₂ α le_rfl

theorem twoElectronScatteringCorr_otherDot
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) (τ : ℝ) :
    dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ (otherDot α) τ =
      -dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α τ := by
  simp only [twoElectronScatteringCorr, otherDot_otherDot, dotSign_otherDot]
  rw [← mul_neg]
  congr 1
  set E12 : Fin 2 → Fin 2 → ℂ := fun i j ↦
    Complex.exp (Complex.I * ((![k₁, k₂] i : ℂ) + (![k₁, k₂] j : ℂ)) * (τ : ℂ)) -
      Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ))
  set Ebar : ℂ :=
    Complex.exp (2 * Complex.I * ((dqd.epsBar : ℂ) - Complex.I * dqd.gammaBar) * (τ : ℂ)) -
      Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ))
  set C3 : Fin 2 → Fin 2 → ℂ := fun i j ↦
    (1 / Real.sqrt (2 * Real.pi)) * ∑ β : Fin 2, ∑ s : BranchSign,
      dotSign α * dotSign β *
        ((Complex.I * dqd.conjCouplingY (![l₁, l₂] i) (otherDot β) s.flip * (dqd.uPrime : ℂ)) /
          (((![k₁, k₂] i : ℂ) - dqd.oneBodyResEnergy s.flip) *
            ((![k₁, k₂] i : ℂ) - dqd.oneBodyResEnergy s.flip - (dqd.uPrime : ℂ)))) *
        dqd.oneElectronStationaryDot (![l₁, l₂] j) β (![k₁, k₂] j) *
        (Complex.exp (Complex.I * ((![k₁, k₂] i : ℂ) + dqd.oneBodyResEnergy s) * (τ : ℂ)) -
          Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ)))
  have h1 :
      (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
        (((dqd.uPrime : ℂ) / ((![k₁, k₂] (P 0) : ℂ) + (![k₁, k₂] (P 1) : ℂ) -
          dqd.twoBodyResEnergy)) *
            dqd.oneElectronStationaryDot (![l₁, l₂] (P 0)) (otherDot α) (![k₁, k₂] (P 0)) *
            dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) α (![k₁, k₂] (P 1)) *
            E12 (P 0) (P 1) -
          dqd.oneElectronStationaryDot (![l₁, l₂] (P 0)) (otherDot α) (![k₁, k₂] (P 0)) *
            dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) α (![k₁, k₂] (P 1)) * Ebar +
          (1 / Real.sqrt (2 * Real.pi)) * ∑ β : Fin 2, ∑ s : BranchSign,
            -dotSign α * dotSign β *
              ((Complex.I * dqd.conjCouplingY (![l₁, l₂] (P 0)) (otherDot β) s.flip *
                (dqd.uPrime : ℂ)) /
                (((![k₁, k₂] (P 0) : ℂ) - dqd.oneBodyResEnergy s.flip) *
                  ((![k₁, k₂] (P 0) : ℂ) - dqd.oneBodyResEnergy s.flip -
                    (dqd.uPrime : ℂ)))) *
              dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) β (![k₁, k₂] (P 1)) *
              (Complex.exp (Complex.I * ((![k₁, k₂] (P 0) : ℂ) + dqd.oneBodyResEnergy s) *
                (τ : ℂ)) - Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ))))) =
      -(∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
        (((dqd.uPrime : ℂ) / ((![k₁, k₂] (P 0) : ℂ) + (![k₁, k₂] (P 1) : ℂ) -
          dqd.twoBodyResEnergy)) *
            dqd.oneElectronStationaryDot (![l₁, l₂] (P 0)) α (![k₁, k₂] (P 0)) *
            dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) (otherDot α) (![k₁, k₂] (P 1)) *
            E12 (P 0) (P 1) -
          dqd.oneElectronStationaryDot (![l₁, l₂] (P 0)) α (![k₁, k₂] (P 0)) *
            dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) (otherDot α) (![k₁, k₂] (P 1)) *
            Ebar +
          C3 (P 0) (P 1))) := by
    have ha := sum_perm_fin2 (fun i j : Fin 2 ↦
      ((dqd.uPrime : ℂ) / ((![k₁, k₂] i : ℂ) + (![k₁, k₂] j : ℂ) - dqd.twoBodyResEnergy)) *
        dqd.oneElectronStationaryDot (![l₁, l₂] i) (otherDot α) (![k₁, k₂] i) *
        dqd.oneElectronStationaryDot (![l₁, l₂] j) α (![k₁, k₂] j) * E12 i j -
      dqd.oneElectronStationaryDot (![l₁, l₂] i) (otherDot α) (![k₁, k₂] i) *
        dqd.oneElectronStationaryDot (![l₁, l₂] j) α (![k₁, k₂] j) * Ebar - C3 i j)
    have hb := sum_perm_fin2 (fun i j : Fin 2 ↦
      ((dqd.uPrime : ℂ) / ((![k₁, k₂] i : ℂ) + (![k₁, k₂] j : ℂ) - dqd.twoBodyResEnergy)) *
        dqd.oneElectronStationaryDot (![l₁, l₂] i) α (![k₁, k₂] i) *
        dqd.oneElectronStationaryDot (![l₁, l₂] j) (otherDot α) (![k₁, k₂] j) * E12 i j -
      dqd.oneElectronStationaryDot (![l₁, l₂] i) α (![k₁, k₂] i) *
        dqd.oneElectronStationaryDot (![l₁, l₂] j) (otherDot α) (![k₁, k₂] j) * Ebar + C3 i j)
    have ha' :
        (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
          (((dqd.uPrime : ℂ) / ((![k₁, k₂] (P 0) : ℂ) + (![k₁, k₂] (P 1) : ℂ) -
            dqd.twoBodyResEnergy)) *
              dqd.oneElectronStationaryDot (![l₁, l₂] (P 0)) (otherDot α) (![k₁, k₂] (P 0)) *
              dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) α (![k₁, k₂] (P 1)) *
              E12 (P 0) (P 1) -
            dqd.oneElectronStationaryDot (![l₁, l₂] (P 0)) (otherDot α) (![k₁, k₂] (P 0)) *
              dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) α (![k₁, k₂] (P 1)) * Ebar +
            (1 / Real.sqrt (2 * Real.pi)) * ∑ β : Fin 2, ∑ s : BranchSign,
              -dotSign α * dotSign β *
                ((Complex.I * dqd.conjCouplingY (![l₁, l₂] (P 0)) (otherDot β) s.flip *
                  (dqd.uPrime : ℂ)) /
                  (((![k₁, k₂] (P 0) : ℂ) - dqd.oneBodyResEnergy s.flip) *
                    ((![k₁, k₂] (P 0) : ℂ) - dqd.oneBodyResEnergy s.flip -
                      (dqd.uPrime : ℂ)))) *
                dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) β (![k₁, k₂] (P 1)) *
                (Complex.exp (Complex.I * ((![k₁, k₂] (P 0) : ℂ) + dqd.oneBodyResEnergy s) *
                  (τ : ℂ)) - Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ))))) =
        ∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
          (((dqd.uPrime : ℂ) / ((![k₁, k₂] (P 0) : ℂ) + (![k₁, k₂] (P 1) : ℂ) -
            dqd.twoBodyResEnergy)) *
              dqd.oneElectronStationaryDot (![l₁, l₂] (P 0)) (otherDot α) (![k₁, k₂] (P 0)) *
              dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) α (![k₁, k₂] (P 1)) *
              E12 (P 0) (P 1) -
            dqd.oneElectronStationaryDot (![l₁, l₂] (P 0)) (otherDot α) (![k₁, k₂] (P 0)) *
              dqd.oneElectronStationaryDot (![l₁, l₂] (P 1)) α (![k₁, k₂] (P 1)) * Ebar -
            C3 (P 0) (P 1)) := by
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      simp only [C3, neg_mul, mul_neg, Finset.sum_neg_distrib]
      ring
    rw [ha', ha, hb]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, E12]
    rw [add_comm (k₂ : ℂ) (k₁ : ℂ)]
    ring
  dsimp only [C3, E12, Ebar] at h1 ⊢
  exact h1

private lemma twoBodyResEnergy_eq (dqd : DoubleQuantumDot) :
    dqd.twoBodyResEnergy = 2 * dqd.epsBar + dqd.uPrime - 2 * Complex.I * dqd.gammaBar := rfl

@[simp]
theorem twoElectronScatteringCorr_uPrime_eq_zero
    (dqd : DoubleQuantumDot) (hu : dqd.uPrime = 0)
    (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) (τ : ℝ) :
    dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α τ = 0 := by
  have hER2 : dqd.twoBodyResEnergy = 2 * (dqd.epsBar : ℂ) - 2 * Complex.I * dqd.gammaBar := by
    rw [twoBodyResEnergy_eq, hu]
    simp
  have hexp :
      Complex.exp (2 * Complex.I * ((dqd.epsBar : ℂ) - Complex.I * dqd.gammaBar) * (τ : ℂ)) -
        Complex.exp (Complex.I * dqd.twoBodyResEnergy * (τ : ℂ)) = 0 := by
    rw [hER2]
    have harg :
        2 * Complex.I * ((dqd.epsBar : ℂ) - Complex.I * dqd.gammaBar) * (τ : ℂ) =
          Complex.I * (2 * (dqd.epsBar : ℂ) - 2 * Complex.I * dqd.gammaBar) * (τ : ℂ) := by
      ring
    rw [harg, sub_self]
  simp [twoElectronScatteringCorr, hu, hexp]

/-- Time-evolving two-electron scattering two-lead wavefunction
$g_{m_1 m_2, k_1 k_2}^{(\ell_1\ell_2)}(x_1, x_2, t)$ for $\eta \neq 0$. -/
noncomputable def twoElectronScatteringLead
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ)
    (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) : ℂ :=
  let l : Fin 2 → Fin 2 := ![l₁, l₂]
  let k : Fin 2 → ℝ := ![k₁, k₂]
  let m : Fin 2 → Fin 2 := ![m₁, m₂]
  let x : Fin 2 → ℝ := ![x₁, x₂]
  (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
    dqd.oneElectronScatteringLead (l (P 0)) (k (P 0)) m₁ x₁ t *
    dqd.oneElectronScatteringLead (l (P 1)) (k (P 1)) m₂ x₂ t) -
  Complex.I * ∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
    (Equiv.Perm.sign Q : ℂ) * dqd.v (m (Q 0)) α * dqd.couplingY (m (Q 1)) α s *
      dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α (x (Q 1) - t) *
      Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * ((x (Q 1) : ℂ) - x (Q 0))) *
      heavisideHalf (x (Q 1) - x (Q 0)) * heavisideHalf (x (Q 0))

/-- Time-evolving two-electron scattering lead-dot wavefunction
$e_{m,\alpha, k_1 k_2}^{(\ell_1\ell_2)}(x, t)$ for $\eta \neq 0$. -/
noncomputable def twoElectronScatteringLeadDot
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (m α : Fin 2) (x t : ℝ) : ℂ :=
  let l : Fin 2 → Fin 2 := ![l₁, l₂]
  let k : Fin 2 → ℝ := ![k₁, k₂]
  (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
    dqd.oneElectronScatteringLead (l (P 0)) (k (P 0)) m x t *
    dqd.oneElectronScatteringDot (l (P 1)) (k (P 1)) α t) -
  (∑ s : BranchSign, dqd.couplingY m α s * dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α (x - t) *
    Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (x : ℂ))) * heavisideHalf x

/-- Time-evolving two-electron scattering double-occupancy amplitude
$f_{\alpha\beta, k_1 k_2}^{(\ell_1\ell_2)}(t)$ for $\eta \neq 0$. -/
noncomputable def twoElectronScatteringDoubleOcc
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α β : Fin 2) (t : ℝ) : ℂ :=
  if α = β then 0
  else
    let l : Fin 2 → Fin 2 := ![l₁, l₂]
    let k : Fin 2 → ℝ := ![k₁, k₂]
    (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
      dqd.oneElectronScatteringDot (l (P 0)) (k (P 0)) α t *
      dqd.oneElectronScatteringDot (l (P 1)) (k (P 1)) (otherDot α) t) +
    dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α (-t)

/-- Time-evolving two-electron scattering wavefunction
$(g_{m_1 m_2, k_1 k_2}^{(\ell_1\ell_2)}, e_{m,\alpha, k_1 k_2}^{(\ell_1\ell_2)},
f_{\alpha\beta, k_1 k_2}^{(\ell_1\ell_2)})$ for $\eta \neq 0$. -/
noncomputable def twoElectronScatteringWavefunction
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) : TwoElectronWavefunction where
  lead := dqd.twoElectronScatteringLead l₁ l₂ k₁ k₂
  leadDot := dqd.twoElectronScatteringLeadDot l₁ l₂ k₁ k₂
  doubleOcc := dqd.twoElectronScatteringDoubleOcc l₁ l₂ k₁ k₂

@[simp, grind =]
theorem twoElectronScatteringWavefunction_lead
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ)
    (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    (dqd.twoElectronScatteringWavefunction l₁ l₂ k₁ k₂).lead m₁ m₂ x₁ x₂ t =
      dqd.twoElectronScatteringLead l₁ l₂ k₁ k₂ m₁ m₂ x₁ x₂ t :=
  rfl

@[simp, grind =]
theorem twoElectronScatteringWavefunction_leadDot
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ)
    (m α : Fin 2) (x t : ℝ) :
    (dqd.twoElectronScatteringWavefunction l₁ l₂ k₁ k₂).leadDot m α x t =
      dqd.twoElectronScatteringLeadDot l₁ l₂ k₁ k₂ m α x t :=
  rfl

@[simp, grind =]
theorem twoElectronScatteringWavefunction_doubleOcc
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ)
    (α β : Fin 2) (t : ℝ) :
    (dqd.twoElectronScatteringWavefunction l₁ l₂ k₁ k₂).doubleOcc α β t =
      dqd.twoElectronScatteringDoubleOcc l₁ l₂ k₁ k₂ α β t :=
  rfl

@[simp]
theorem twoElectronScatteringDoubleOcc_diag
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) (α : Fin 2) (t : ℝ) :
    dqd.twoElectronScatteringDoubleOcc l₁ l₂ k₁ k₂ α α t = 0 := by
  simp [twoElectronScatteringDoubleOcc]

theorem twoElectronScatteringWavefunction_antisymm
    (dqd : DoubleQuantumDot) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) :
    (dqd.twoElectronScatteringWavefunction l₁ l₂ k₁ k₂).IsAntisymmetric := by
  refine ⟨fun m₁ m₂ x₁ x₂ t ↦ ?_, fun α β t ↦ ?_⟩
  · simp only [twoElectronScatteringWavefunction_lead, twoElectronScatteringLead]
    have h1 :
        (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
          dqd.oneElectronScatteringLead (![l₁, l₂] (P 0)) (![k₁, k₂] (P 0)) m₁ x₁ t *
          dqd.oneElectronScatteringLead (![l₁, l₂] (P 1)) (![k₁, k₂] (P 1)) m₂ x₂ t) =
        -(∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
          dqd.oneElectronScatteringLead (![l₁, l₂] (P 0)) (![k₁, k₂] (P 0)) m₂ x₂ t *
          dqd.oneElectronScatteringLead (![l₁, l₂] (P 1)) (![k₁, k₂] (P 1)) m₁ x₁ t) := by
      have ha := sum_perm_fin2 (fun i j : Fin 2 ↦
        dqd.oneElectronScatteringLead (![l₁, l₂] i) (![k₁, k₂] i) m₁ x₁ t *
        dqd.oneElectronScatteringLead (![l₁, l₂] j) (![k₁, k₂] j) m₂ x₂ t)
      have hb := sum_perm_fin2 (fun i j : Fin 2 ↦
        dqd.oneElectronScatteringLead (![l₁, l₂] i) (![k₁, k₂] i) m₂ x₂ t *
        dqd.oneElectronScatteringLead (![l₁, l₂] j) (![k₁, k₂] j) m₁ x₁ t)
      simp only [mul_assoc]
      rw [ha, hb]
      ring
    have h2 :
        (∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
          (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
            dqd.couplingY (![m₁, m₂] (Q 1)) α s *
            dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α ((![x₁, x₂] (Q 1)) - t) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
              ((![x₁, x₂] (Q 1) : ℂ) - ![x₁, x₂] (Q 0))) *
            heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
            heavisideHalf (![x₁, x₂] (Q 0))) =
        -(∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
          (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₂, m₁] (Q 0)) α *
            dqd.couplingY (![m₂, m₁] (Q 1)) α s *
            dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α ((![x₂, x₁] (Q 1)) - t) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
              ((![x₂, x₁] (Q 1) : ℂ) - ![x₂, x₁] (Q 0))) *
            heavisideHalf (![x₂, x₁] (Q 1) - ![x₂, x₁] (Q 0)) *
            heavisideHalf (![x₂, x₁] (Q 0))) := by
      rw [sum_perm_fin2_comm, sum_perm_fin2_comm (fun Q α s ↦
        (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₂, m₁] (Q 0)) α *
          dqd.couplingY (![m₂, m₁] (Q 1)) α s *
          dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α ((![x₂, x₁] (Q 1)) - t) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
            ((![x₂, x₁] (Q 1) : ℂ) - ![x₂, x₁] (Q 0))) *
          heavisideHalf (![x₂, x₁] (Q 1) - ![x₂, x₁] (Q 0)) *
          heavisideHalf (![x₂, x₁] (Q 0)))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have ha := sum_perm_fin2 (fun i j : Fin 2 ↦
        dqd.v (![m₁, m₂] i) α * dqd.couplingY (![m₁, m₂] j) α s *
          dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α ((![x₁, x₂] j) - t) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
            ((![x₁, x₂] j : ℂ) - ![x₁, x₂] i)) *
          heavisideHalf (![x₁, x₂] j - ![x₁, x₂] i) *
          heavisideHalf (![x₁, x₂] i))
      have hb := sum_perm_fin2 (fun i j : Fin 2 ↦
        dqd.v (![m₂, m₁] i) α * dqd.couplingY (![m₂, m₁] j) α s *
          dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α ((![x₂, x₁] j) - t) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
            ((![x₂, x₁] j : ℂ) - ![x₂, x₁] i)) *
          heavisideHalf (![x₂, x₁] j - ![x₂, x₁] i) *
          heavisideHalf (![x₂, x₁] i))
      have ha' :
          (∑ Q : Equiv.Perm (Fin 2), (Equiv.Perm.sign Q : ℂ) *
            dqd.v (![m₁, m₂] (Q 0)) α * dqd.couplingY (![m₁, m₂] (Q 1)) α s *
            dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α ((![x₁, x₂] (Q 1)) - t) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
              ((![x₁, x₂] (Q 1) : ℂ) - ![x₁, x₂] (Q 0))) *
            heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
            heavisideHalf (![x₁, x₂] (Q 0))) =
          ∑ Q : Equiv.Perm (Fin 2), (Equiv.Perm.sign Q : ℂ) *
            (dqd.v (![m₁, m₂] (Q 0)) α * dqd.couplingY (![m₁, m₂] (Q 1)) α s *
              dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α ((![x₁, x₂] (Q 1)) - t) *
              Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
                ((![x₁, x₂] (Q 1) : ℂ) - ![x₁, x₂] (Q 0))) *
              heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
              heavisideHalf (![x₁, x₂] (Q 0))) := by
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        ring
      have hb' :
          (∑ Q : Equiv.Perm (Fin 2), (Equiv.Perm.sign Q : ℂ) *
            dqd.v (![m₂, m₁] (Q 0)) α * dqd.couplingY (![m₂, m₁] (Q 1)) α s *
            dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α ((![x₂, x₁] (Q 1)) - t) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
              ((![x₂, x₁] (Q 1) : ℂ) - ![x₂, x₁] (Q 0))) *
            heavisideHalf (![x₂, x₁] (Q 1) - ![x₂, x₁] (Q 0)) *
            heavisideHalf (![x₂, x₁] (Q 0))) =
          ∑ Q : Equiv.Perm (Fin 2), (Equiv.Perm.sign Q : ℂ) *
            (dqd.v (![m₂, m₁] (Q 0)) α * dqd.couplingY (![m₂, m₁] (Q 1)) α s *
              dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α ((![x₂, x₁] (Q 1)) - t) *
              Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
                ((![x₂, x₁] (Q 1) : ℂ) - ![x₂, x₁] (Q 0))) *
              heavisideHalf (![x₂, x₁] (Q 1) - ![x₂, x₁] (Q 0)) *
              heavisideHalf (![x₂, x₁] (Q 0))) := by
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        ring
      rw [ha', hb', ha, hb]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [h1, h2]
    ring
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl
    · simp
    · have ha := sum_perm_fin2 (fun i j : Fin 2 ↦
        dqd.oneElectronScatteringDot (![l₁, l₂] i) (![k₁, k₂] i) 0 t *
        dqd.oneElectronScatteringDot (![l₁, l₂] j) (![k₁, k₂] j) 1 t)
      have hb := sum_perm_fin2 (fun i j : Fin 2 ↦
        dqd.oneElectronScatteringDot (![l₁, l₂] i) (![k₁, k₂] i) 1 t *
        dqd.oneElectronScatteringDot (![l₁, l₂] j) (![k₁, k₂] j) 0 t)
      have hx : dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ 1 (-t) =
          -dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ 0 (-t) := by
        simpa using dqd.twoElectronScatteringCorr_otherDot l₁ l₂ k₁ k₂ 0 (-t)
      simp only [twoElectronScatteringWavefunction_doubleOcc, twoElectronScatteringDoubleOcc,
        h01, h01.symm, ↓reduceIte, otherDot_zero, otherDot_one, mul_assoc]
      rw [ha, hb, hx]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · have ha := sum_perm_fin2 (fun i j : Fin 2 ↦
        dqd.oneElectronScatteringDot (![l₁, l₂] i) (![k₁, k₂] i) 1 t *
        dqd.oneElectronScatteringDot (![l₁, l₂] j) (![k₁, k₂] j) 0 t)
      have hb := sum_perm_fin2 (fun i j : Fin 2 ↦
        dqd.oneElectronScatteringDot (![l₁, l₂] i) (![k₁, k₂] i) 0 t *
        dqd.oneElectronScatteringDot (![l₁, l₂] j) (![k₁, k₂] j) 1 t)
      have hx : dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ 1 (-t) =
          -dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ 0 (-t) := by
        simpa using dqd.twoElectronScatteringCorr_otherDot l₁ l₂ k₁ k₂ 0 (-t)
      simp only [twoElectronScatteringWavefunction_doubleOcc, twoElectronScatteringDoubleOcc,
        h01, h01.symm, ↓reduceIte, otherDot_zero, otherDot_one, mul_assoc]
      rw [ha, hb, hx]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp

/-- Initial two-electron plane-wave scattering conditions at $t = 0$:
$g_{m_1 m_2, k_1 k_2}^{(\ell_1\ell_2)}(x_1, x_2, 0) =
\frac{1}{2\pi} \sum_P \mathrm{sgn}(P) \delta_{m_1, \ell_{P_1}} \delta_{m_2, \ell_{P_2}}
\e^{\mathrm{i}(k_{P_1} x_1 + k_{P_2} x_2)}$,
$e_{m,\alpha, k_1 k_2}^{(\ell_1\ell_2)}(x, 0) = 0$, and
$f_{\alpha\beta, k_1 k_2}^{(\ell_1\ell_2)}(0) = 0$ for $\eta \neq 0$. -/
theorem twoElectronScatteringWavefunction_initial
    (dqd : DoubleQuantumDot) (hη : dqd.eta ≠ 0) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) :
    (∀ m₁ m₂ : Fin 2, ∀ x₁ x₂ : ℝ,
      (dqd.twoElectronScatteringWavefunction l₁ l₂ k₁ k₂).lead m₁ m₂ x₁ x₂ 0 =
        (1 / (2 * Real.pi)) * ∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
          (if m₁ = ![l₁, l₂] (P 0) then (1 : ℂ) else 0) *
          (if m₂ = ![l₁, l₂] (P 1) then (1 : ℂ) else 0) *
          Complex.exp (Complex.I * ((![k₁, k₂] (P 0) : ℂ) * x₁ + (![k₁, k₂] (P 1) : ℂ) * x₂))) ∧
    (∀ m α : Fin 2, ∀ x : ℝ,
      (dqd.twoElectronScatteringWavefunction l₁ l₂ k₁ k₂).leadDot m α x 0 = 0) ∧
    (∀ α β : Fin 2,
      (dqd.twoElectronScatteringWavefunction l₁ l₂ k₁ k₂).doubleOcc α β 0 = 0) := by
  have h1 := fun P : Equiv.Perm (Fin 2) ↦
    dqd.oneElectronScatteringWavefunction_initial hη (![l₁, l₂] (P 0)) (![k₁, k₂] (P 0))
  have h2 := fun P : Equiv.Perm (Fin 2) ↦
    dqd.oneElectronScatteringWavefunction_initial hη (![l₁, l₂] (P 1)) (![k₁, k₂] (P 1))
  refine ⟨fun m₁ m₂ x₁ x₂ ↦ ?_, fun m α x ↦ ?_, fun α β ↦ ?_⟩
  · simp only [twoElectronScatteringWavefunction_lead, twoElectronScatteringLead]
    have hzero :
        (∑ Q : Equiv.Perm (Fin 2), ∑ α : Fin 2, ∑ s : BranchSign,
          (Equiv.Perm.sign Q : ℂ) * dqd.v (![m₁, m₂] (Q 0)) α *
            dqd.couplingY (![m₁, m₂] (Q 1)) α s *
            dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α ((![x₁, x₂] (Q 1)) - 0) *
            Complex.exp (-Complex.I * dqd.oneBodyResEnergy s *
              ((![x₁, x₂] (Q 1) : ℂ) - ![x₁, x₂] (Q 0))) *
            heavisideHalf (![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0)) *
            heavisideHalf (![x₁, x₂] (Q 0))) = 0 := by
      refine Finset.sum_eq_zero fun Q _ ↦ Finset.sum_eq_zero fun α _ ↦
        Finset.sum_eq_zero fun s _ ↦ ?_
      rcases le_or_gt 0 (![x₁, x₂] (Q 1)) with hq1 | hq1
      · have hsub : 0 ≤ ![x₁, x₂] (Q 1) - 0 := sub_nonneg.mpr hq1
        rw [dqd.twoElectronScatteringCorr_nonneg l₁ l₂ k₁ k₂ α hsub]
        simp
      · rcases lt_or_ge (![x₁, x₂] (Q 0)) 0 with hq0 | hq0
        · simp [heavisideHalf_neg hq0]
        · have hdiff : ![x₁, x₂] (Q 1) - ![x₁, x₂] (Q 0) < 0 := by linarith
          simp [heavisideHalf_neg hdiff]
    rw [hzero, mul_zero, sub_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hg1 : dqd.oneElectronScatteringLead (![l₁, l₂] (P 0)) (![k₁, k₂] (P 0)) m₁ x₁ 0 =
        (1 / Real.sqrt (2 * Real.pi)) * (if m₁ = ![l₁, l₂] (P 0) then (1 : ℂ) else 0) *
          Complex.exp (Complex.I * (![k₁, k₂] (P 0) : ℂ) * x₁) :=
      (h1 P).1 m₁ x₁
    have hg2 : dqd.oneElectronScatteringLead (![l₁, l₂] (P 1)) (![k₁, k₂] (P 1)) m₂ x₂ 0 =
        (1 / Real.sqrt (2 * Real.pi)) * (if m₂ = ![l₁, l₂] (P 1) then (1 : ℂ) else 0) *
          Complex.exp (Complex.I * (![k₁, k₂] (P 1) : ℂ) * x₂) :=
      (h2 P).1 m₂ x₂
    rw [hg1, hg2]
    have hsqrt :
        ((1 / (Real.sqrt (2 * Real.pi) : ℂ)) * (if m₁ = ![l₁, l₂] (P 0) then (1 : ℂ) else 0)) *
          ((1 / (Real.sqrt (2 * Real.pi) : ℂ)) * (if m₂ = ![l₁, l₂] (P 1) then (1 : ℂ) else 0)) =
        (1 / ((2 * Real.pi : ℝ) : ℂ)) *
          ((if m₁ = ![l₁, l₂] (P 0) then (1 : ℂ) else 0) *
            (if m₂ = ![l₁, l₂] (P 1) then (1 : ℂ) else 0)) := by
      have hs : (1 / (Real.sqrt (2 * Real.pi) : ℂ)) * (1 / (Real.sqrt (2 * Real.pi) : ℂ)) =
          1 / ((2 * Real.pi : ℝ) : ℂ) := by
        rw [one_div_mul_one_div, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (le_of_lt Real.two_pi_pos)]
      linear_combination
        ((if m₁ = ![l₁, l₂] (P 0) then (1 : ℂ) else 0) *
          (if m₂ = ![l₁, l₂] (P 1) then (1 : ℂ) else 0)) * hs
    have hexp :
        Complex.exp (Complex.I * (![k₁, k₂] (P 0) : ℂ) * (x₁ : ℂ)) *
          Complex.exp (Complex.I * (![k₁, k₂] (P 1) : ℂ) * (x₂ : ℂ)) =
        Complex.exp (Complex.I * ((![k₁, k₂] (P 0) : ℂ) * (x₁ : ℂ) +
          (![k₁, k₂] (P 1) : ℂ) * (x₂ : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      (Equiv.Perm.sign P : ℂ) *
          ((1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
            (if m₁ = ![l₁, l₂] (P 0) then (1 : ℂ) else 0) *
            Complex.exp (Complex.I * (![k₁, k₂] (P 0) : ℂ) * (x₁ : ℂ))) *
          ((1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
            (if m₂ = ![l₁, l₂] (P 1) then (1 : ℂ) else 0) *
            Complex.exp (Complex.I * (![k₁, k₂] (P 1) : ℂ) * (x₂ : ℂ)))
        = (Equiv.Perm.sign P : ℂ) *
            (((1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
              (if m₁ = ![l₁, l₂] (P 0) then (1 : ℂ) else 0)) *
              ((1 / (Real.sqrt (2 * Real.pi) : ℂ)) *
                (if m₂ = ![l₁, l₂] (P 1) then (1 : ℂ) else 0))) *
            (Complex.exp (Complex.I * (![k₁, k₂] (P 0) : ℂ) * (x₁ : ℂ)) *
              Complex.exp (Complex.I * (![k₁, k₂] (P 1) : ℂ) * (x₂ : ℂ))) := by
            ring
      _ = (Equiv.Perm.sign P : ℂ) *
            ((1 / ((2 * Real.pi : ℝ) : ℂ)) *
              ((if m₁ = ![l₁, l₂] (P 0) then (1 : ℂ) else 0) *
                (if m₂ = ![l₁, l₂] (P 1) then (1 : ℂ) else 0))) *
            Complex.exp (Complex.I * ((![k₁, k₂] (P 0) : ℂ) * (x₁ : ℂ) +
              (![k₁, k₂] (P 1) : ℂ) * (x₂ : ℂ))) := by
            rw [hsqrt, hexp]
      _ = _ := by
            push_cast
            ring
  · simp only [twoElectronScatteringWavefunction_leadDot, twoElectronScatteringLeadDot]
    have h1_zero :
        (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
          dqd.oneElectronScatteringLead (![l₁, l₂] (P 0)) (![k₁, k₂] (P 0)) m x 0 *
          dqd.oneElectronScatteringDot (![l₁, l₂] (P 1)) (![k₁, k₂] (P 1)) α 0) = 0 := by
      refine Finset.sum_eq_zero fun P _ ↦ ?_
      have he2 : dqd.oneElectronScatteringDot (![l₁, l₂] (P 1)) (![k₁, k₂] (P 1)) α 0 = 0 :=
        (h2 P).2 α
      simp [he2]
    have h2_zero :
        (∑ s : BranchSign, dqd.couplingY m α s *
          dqd.twoElectronScatteringCorr l₁ l₂ k₁ k₂ α (x - 0) *
          Complex.exp (-Complex.I * dqd.oneBodyResEnergy s * (x : ℂ))) *
          heavisideHalf x = 0 := by
      rcases le_or_gt 0 x with hx | hx
      · have hx0 : 0 ≤ x := hx
        rw [sub_zero]
        simp [dqd.twoElectronScatteringCorr_nonneg l₁ l₂ k₁ k₂ α hx0]
      · simp [heavisideHalf_neg hx]
    rw [h1_zero, h2_zero, sub_zero]
  · simp only [twoElectronScatteringWavefunction_doubleOcc, twoElectronScatteringDoubleOcc]
    split_ifs
    · rfl
    · have h1_zero :
          (∑ P : Equiv.Perm (Fin 2), (Equiv.Perm.sign P : ℂ) *
            dqd.oneElectronScatteringDot (![l₁, l₂] (P 0)) (![k₁, k₂] (P 0)) α 0 *
            dqd.oneElectronScatteringDot (![l₁, l₂] (P 1)) (![k₁, k₂] (P 1)) (otherDot α) 0) =
          0 := by
        refine Finset.sum_eq_zero fun P _ ↦ ?_
        have he1 : dqd.oneElectronScatteringDot (![l₁, l₂] (P 0)) (![k₁, k₂] (P 0)) α 0 = 0 :=
          (h1 P).2 α
        simp [he1]
      rw [h1_zero, zero_add, neg_zero, dqd.twoElectronScatteringCorr_zero]

/-- Antisymmetrized two-electron Slater determinant wavefunction constructed from two
one-electron wavefunctions $\psi_1$ and $\psi_2$. -/
noncomputable def twoElectronSlaterWavefunction
    (ψ₁ ψ₂ : OneElectronWavefunction) : TwoElectronWavefunction where
  lead m₁ m₂ x₁ x₂ t := ψ₁.lead m₁ x₁ t * ψ₂.lead m₂ x₂ t - ψ₂.lead m₁ x₁ t * ψ₁.lead m₂ x₂ t
  leadDot m α x t := ψ₁.lead m x t * ψ₂.dot α t - ψ₂.lead m x t * ψ₁.dot α t
  doubleOcc α β t := ψ₁.dot α t * ψ₂.dot β t - ψ₂.dot α t * ψ₁.dot β t

@[simp, grind =]
theorem twoElectronSlaterWavefunction_lead
    (ψ₁ ψ₂ : OneElectronWavefunction) (m₁ m₂ : Fin 2) (x₁ x₂ t : ℝ) :
    (twoElectronSlaterWavefunction ψ₁ ψ₂).lead m₁ m₂ x₁ x₂ t =
      ψ₁.lead m₁ x₁ t * ψ₂.lead m₂ x₂ t - ψ₂.lead m₁ x₁ t * ψ₁.lead m₂ x₂ t :=
  rfl

@[simp, grind =]
theorem twoElectronSlaterWavefunction_leadDot
    (ψ₁ ψ₂ : OneElectronWavefunction) (m α : Fin 2) (x t : ℝ) :
    (twoElectronSlaterWavefunction ψ₁ ψ₂).leadDot m α x t =
      ψ₁.lead m x t * ψ₂.dot α t - ψ₂.lead m x t * ψ₁.dot α t :=
  rfl

@[simp, grind =]
theorem twoElectronSlaterWavefunction_doubleOcc
    (ψ₁ ψ₂ : OneElectronWavefunction) (α β : Fin 2) (t : ℝ) :
    (twoElectronSlaterWavefunction ψ₁ ψ₂).doubleOcc α β t =
      ψ₁.dot α t * ψ₂.dot β t - ψ₂.dot α t * ψ₁.dot β t :=
  rfl

/-- In the noninteracting limit $U' = 0$, the time-evolving two-electron scattering state reduces
to the antisymmetrized Slater determinant of the one-electron scattering states. -/
theorem twoElectronScatteringWavefunction_uPrime_eq_zero
    (dqd : DoubleQuantumDot) (hu : dqd.uPrime = 0) (l₁ l₂ : Fin 2) (k₁ k₂ : ℝ) :
    dqd.twoElectronScatteringWavefunction l₁ l₂ k₁ k₂ =
      twoElectronSlaterWavefunction
        (dqd.oneElectronScatteringWavefunction l₁ k₁)
        (dqd.oneElectronScatteringWavefunction l₂ k₂) := by
  refine TwoElectronWavefunction.ext ?_ ?_ ?_
  · funext m₁ m₂ x₁ x₂ t
    simp only [twoElectronScatteringWavefunction_lead, twoElectronScatteringLead,
      dqd.twoElectronScatteringCorr_uPrime_eq_zero hu, mul_zero, zero_mul,
      Finset.sum_const_zero, sub_zero, twoElectronSlaterWavefunction_lead]
    have hperm := sum_perm_fin2 (fun i j : Fin 2 ↦
      dqd.oneElectronScatteringLead (![l₁, l₂] i) (![k₁, k₂] i) m₁ x₁ t *
      dqd.oneElectronScatteringLead (![l₁, l₂] j) (![k₁, k₂] j) m₂ x₂ t)
    simp only [mul_assoc] at hperm ⊢
    rw [hperm]
    rfl
  · funext m α x t
    simp only [twoElectronScatteringWavefunction_leadDot, twoElectronScatteringLeadDot,
      dqd.twoElectronScatteringCorr_uPrime_eq_zero hu, mul_zero, zero_mul,
      Finset.sum_const_zero, sub_zero, twoElectronSlaterWavefunction_leadDot]
    have hperm := sum_perm_fin2 (fun i j : Fin 2 ↦
      dqd.oneElectronScatteringLead (![l₁, l₂] i) (![k₁, k₂] i) m x t *
      dqd.oneElectronScatteringDot (![l₁, l₂] j) (![k₁, k₂] j) α t)
    simp only [mul_assoc] at hperm ⊢
    rw [hperm]
    rfl
  · funext α β t
    simp only [twoElectronScatteringWavefunction_doubleOcc, twoElectronScatteringDoubleOcc,
      dqd.twoElectronScatteringCorr_uPrime_eq_zero hu, add_zero,
      twoElectronSlaterWavefunction_doubleOcc]
    split_ifs with h
    · subst h
      change (0 : ℂ) =
        dqd.oneElectronScatteringDot l₁ k₁ α t * dqd.oneElectronScatteringDot l₂ k₂ α t -
          dqd.oneElectronScatteringDot l₂ k₂ α t * dqd.oneElectronScatteringDot l₁ k₁ α t
      ring
    · have hother : otherDot α = β := by
        fin_cases α <;> fin_cases β <;> simp at h ⊢
      rw [hother]
      have hperm := sum_perm_fin2 (fun i j : Fin 2 ↦
        dqd.oneElectronScatteringDot (![l₁, l₂] i) (![k₁, k₂] i) α t *
        dqd.oneElectronScatteringDot (![l₁, l₂] j) (![k₁, k₂] j) β t)
      simp only [mul_assoc] at hperm ⊢
      rw [hperm]
      rfl

end DoubleQuantumDot

end Papers.arxiv_2403_10251

