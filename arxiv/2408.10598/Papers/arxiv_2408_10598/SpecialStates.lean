module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Baradaran, L. M. Nieto, S. Zarrinkamar,
   "Dirac Equation with Space Contributions Embedded in a Quantum-Corrected Gravitational
   Field", arXiv:2408.10598 (v3), https://arxiv.org/abs/2408.10598v3, DOI:
   https://doi.org/10.1016/j.aop.2025.170033. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2408_10598.GeneralSolution

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Special States: Ground State, First Excited State, and Pure Coulomb Limit

Formalization of Sections 3.2–3.4 of Baradaran, Nieto, and Zarrinkamar (`arXiv:2408.10598v3`,
Ann. Phys. 478, 170033 (2025)) under standard Lean axioms.

## Main declarations

* **Section 3.2 ($n = 0$, Eqs. 3.17–3.19)**: `groundEnergy`, `groundWavefunction`,
  `groundPotentialV`, `groundPotentialW`, equivalence bridges to `generalEnergy`/`potentialVExpr`/
  `potentialWExpr`, end-to-end ODE theorems (`isQuantumDiracEq_groundWavefunction`,
  `isReducedDiracEq_groundWavefunction`, `isDiracRadialSystem_groundWavefunction`),
  `L^2((0, ∞))` normalizability (`groundWavefunction_memLp_two`,
  `groundWavefunction_groundEnergy_memLp_two`), and explicit witnesses
  `groundState_posBranch_witness` and `groundState_negBranch_witness`.
* **Section 3.3 ($n = 1$, Eqs. 3.20–3.23)**: `firstExcitedEnergy`, `firstExcitedWavefunction`,
  `firstExcitedPotentialV`, `firstExcitedPotentialW`, `IsFirstExcitedBetheRoot`, equivalence
  bridges, end-to-end ODE theorems, `L^2((0, ∞))` normalizability, and `firstExcitedState_witness`.
* **Section 3.4 (Coulomb $v = w = 0$, Eqs. 3.24–3.25)**: `coulombAuxA`, `coulombAuxB`,
  `coulombEnergyF`, `coulombEnergyRadicand`, `coulombEnergy`, `coulombEnergyUnit`, locus bridges
  on $(b - a C)\alpha = 3 S / (2 u)$, `isReducedDiracEq_coulombEnergy`,
  `coulombWavefunction_memLp_two`, and witnesses `coulomb_negU_witness` and `coulomb_posU_witness`.

## Source correspondence

* `main.tex` (`arXiv:2408.10598v3`):
  - Section `\label{sect:Grn0}`: Eqs. `\label{n0Energsimp}` (3.17), `\label{WavAnsn0}` (3.18),
    and `\label{vw,n0}` (3.19).
  - Section `\label{sect:Grn01}`: Eqs. `\label{n1Energsimp}` (3.20), `\label{WavAnsn1}` (3.21),
    `\label{vw,n1}` (3.22), and `\label{BArootsn1}` (3.23).
  - Section `\label{sect:CoulombGrn0}`: Eqs. `\label{ABv01}` (3.24), `\label{n0Energsimpv01u}`
    (3.25), and `\label{n0Energsimpv01}`.

## Formalization Notes

* Eqs. (3.24)–(3.25) agree with `auxA`, `auxB`, `groundEnergy`, and the Coulomb ODE indicial
  relation on `(b - a C) * α = 3 * S / (2 * u)` (`v = w = 0`) and diverge off that locus; see
  `Papers/arxiv_2408_10598/Errata.lean`. Notice also that `groundState_posBranch_witness` and
  `firstExcitedState_witness` realize `v > 0` rather than the standing sign assumption `v < 0`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2408_10598

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

private lemma rt {x : ℝ} (y : ℝ) (h : 0 ≤ y ∧ x = y ^ 2) : Real.sqrt x = y :=
  h.2 ▸ Real.sqrt_sq h.1

private lemma isQuantumDiracEq_const_mul {α C S ε a b u v w c : ℝ} {ρ₁ : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (h : IsQuantumDiracEq α C S ε a b u v w ρ₁ I) :
    IsQuantumDiracEq α C S ε a b u v w (fun r ↦ c * ρ₁ r) I := by
  rw [isQuantumDiracEq_iff] at h ⊢; intro r hr; rcases h r hr with ⟨h1, hd1, heq⟩
  have hev : deriv (fun x ↦ c * ρ₁ x) =ᶠ[𝓝 r] fun x ↦ c * deriv ρ₁ x := by
    filter_upwards [hI.mem_nhds hr] with x hx; exact deriv_const_mul c (h x hx).1
  refine ⟨h1.const_mul c, (hd1.const_mul c).congr_of_eventuallyEq hev, ?_⟩
  rw [hev.deriv_eq, deriv_const_mul c hd1]; linear_combination c * heq

private lemma isDiracRadialSystem_of_isReducedDiracEq {α η κ ε a b u v w : ℝ} {ρ₁ : ℝ → ℝ}
    (hα : α ≠ 0) (hC : Real.cos (2 * η) ≠ 0) (hS : Real.sin (2 * η) ≠ 0)
    (hCε : Real.cos (2 * η) + ε ≠ 0)
    (hred : IsReducedDiracEq α η ε a b (quantumCorrectedPotential u v w) ρ₁ (Set.Ioi 0)) :
    let z := quantumCorrectedPotential u v w; let V := fun r ↦ a * z r; let U := fun r ↦ b * z r
    let ρ₂ := secondComponentFromFirst α η ε V U ρ₁
    IsDiracRadialSystem α κ ε V U (diracVectorPotential α η κ V U)
      (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).1)
      (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).2) (Set.Ioi 0) := by
  intro z V U ρ₂; have hcs := Real.cos_sq_add_sin_sq η
  have hrot1 : (fun r ↦ (rotatedSpinorComponents η
      (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).1)
      (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).2) r).1) = ρ₁ := by
    funext r; simp only [rotatedSpinorComponents_fst, rotatedSpinorComponents_snd,
      Real.cos_neg, Real.sin_neg]; linear_combination ρ₁ r * hcs
  have hiff := isDiracRadialSystem_iff_isReducedDiracEq α η κ ε a b z
    (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).1)
    (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).2) isOpen_Ioi hα hC hS hCε
    fun _ hr ↦ (hasDerivAt_quantumCorrectedPotential u v w hr.ne').differentiableAt
  dsimp only at hiff; rw [hrot1] at hiff; refine hiff.mpr ⟨hred, fun r _ ↦ ?_⟩
  simp only [rotatedSpinorComponents_fst, rotatedSpinorComponents_snd,
    Real.cos_neg, Real.sin_neg]; linear_combination ρ₂ r * hcs

private lemma witness_trig {η : ℝ} (hη : η = Real.arcsin (3 / 5) / 2) :
    Real.sin (2 * η) = 3 / 5 ∧ Real.cos (2 * η) = 4 / 5 := by
  have h2 : 2 * η = Real.arcsin (3 / 5) := by rw [hη]; ring
  exact ⟨by rw [h2, Real.sin_arcsin (by norm_num) (by norm_num)],
    by rw [h2, Real.cos_arcsin]; exact rt (4 / 5) (by norm_num)⟩

/-! ### 1. Ground State Solution ($n = 0$, Eqs. 3.17–3.19) -/

/-- Ground-state energy $\epsilon_0$ in Eq. (3.17). -/
def groundEnergy (plus : Bool) (α C S a b u : ℝ) : ℝ :=
  let A := auxA α C S a b; let B := auxB α C S a b u
  (-4 * a * α ^ 2 * A ^ 2 * b * u ^ 2 + (if plus then 1 else -1) * Real.sqrt (4 * α ^ 2 * A ^ 2 *
      u ^ 2 * (a ^ 2 - b ^ 2) * (B - 3 * A) ^ 2 + (B - 3 * A) ^ 4)) /
    (4 * a ^ 2 * α ^ 2 * A ^ 2 * u ^ 2 + (B - 3 * A) ^ 2)

theorem groundEnergy_def (plus : Bool) (α C S a b u : ℝ) :
    groundEnergy plus α C S a b u = let A := auxA α C S a b; let B := auxB α C S a b u
      (-4 * a * α ^ 2 * A ^ 2 * b * u ^ 2 + (if plus then 1 else -1) * Real.sqrt (4 * α ^ 2 *
          A ^ 2 * u ^ 2 * (a ^ 2 - b ^ 2) * (B - 3 * A) ^ 2 + (B - 3 * A) ^ 4)) /
        (4 * a ^ 2 * α ^ 2 * A ^ 2 * u ^ 2 + (B - 3 * A) ^ 2) := rfl

@[simp] theorem groundEnergy_true (α C S a b u : ℝ) :
    groundEnergy true α C S a b u = let A := auxA α C S a b; let B := auxB α C S a b u
      (-4 * a * α ^ 2 * A ^ 2 * b * u ^ 2 + Real.sqrt (4 * α ^ 2 * A ^ 2 * u ^ 2 *
          (a ^ 2 - b ^ 2) * (B - 3 * A) ^ 2 + (B - 3 * A) ^ 4)) /
        (4 * a ^ 2 * α ^ 2 * A ^ 2 * u ^ 2 + (B - 3 * A) ^ 2) := by simp [groundEnergy_def]

@[simp] theorem groundEnergy_false (α C S a b u : ℝ) :
    groundEnergy false α C S a b u = let A := auxA α C S a b; let B := auxB α C S a b u
      (-4 * a * α ^ 2 * A ^ 2 * b * u ^ 2 - Real.sqrt (4 * α ^ 2 * A ^ 2 * u ^ 2 *
          (a ^ 2 - b ^ 2) * (B - 3 * A) ^ 2 + (B - 3 * A) ^ 4)) /
        (4 * a ^ 2 * α ^ 2 * A ^ 2 * u ^ 2 + (B - 3 * A) ^ 2) := by
  simp [groundEnergy_def, sub_eq_add_neg]

/-- Exact equality between `groundEnergy` (Eq. 3.17) and `generalEnergy` at $n = 0$. -/
theorem groundEnergy_eq_generalEnergy (plus : Bool) (α C S a b u : ℝ) :
    groundEnergy plus α C S a b u = generalEnergy plus α C S a b u 0 := by
  rw [groundEnergy_def, generalEnergy_def, generalEnergyRadicand_apply, generalEnergyDenom_apply]
  dsimp only; simp only [Nat.cast_zero, mul_zero, zero_sub]
  rw [show auxB α C S a b u - auxA α C S a b * (0 + 3) = auxB α C S a b u - 3 * auxA α C S a b
      by ring,
    show -(3 * auxA α C S a b) + auxB α C S a b u = auxB α C S a b u - 3 * auxA α C S a b by ring]

/-- Ground-state wavefunction $\rho_{1,0}(r) = c_0 e^{\Delta(r)}$ in Eq. (3.18). -/
def groundWavefunction (c₀ α C S ε a b u v w r : ℝ) : ℝ :=
  c₀ * Real.exp (ansatzExponent (ansatzDelta α C S a b u w) (ansatzLam α ε)
    (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) r)

@[simp] theorem groundWavefunction_apply (c₀ α C S ε a b u v w r : ℝ) :
    groundWavefunction c₀ α C S ε a b u v w r = c₀ * Real.exp (ansatzExponent
      (ansatzDelta α C S a b u w) (ansatzLam α ε) (ansatzGamma α C S a b w)
      (ansatzBeta α C S a b v w) r) := rfl

/-- Exact relation between `groundWavefunction` and `generalWavefunction` at $n = 0$. -/
theorem groundWavefunction_eq_smul_generalWavefunction (c₀ α C S ε a b u v w r : ℝ) :
    groundWavefunction c₀ α C S ε a b u v w r =
      c₀ * generalWavefunction α C S ε a b u v w Fin.elim0 r := by
  rw [groundWavefunction_apply, generalWavefunction_apply, bethePoly_zero,
    Polynomial.eval_one, mul_one]

/-- Ground-state potential constraint for $v$ in Eq. (3.19a). -/
def groundPotentialV (α C S ε a b u : ℝ) : ℝ :=
  ((3 * S - 2 * α * u * (b - a * C)) * (S * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) +
      α * (b - a * C))) / (2 * α * S * (b - a * C) *
    (a * ε + b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2)))

@[simp] theorem groundPotentialV_apply (α C S ε a b u : ℝ) :
    groundPotentialV α C S ε a b u = ((3 * S - 2 * α * u * (b - a * C)) *
        (S * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) + α * (b - a * C))) /
      (2 * α * S * (b - a * C) * (a * ε + b - Real.sqrt (1 - ε ^ 2) *
        Real.sqrt ((b - a * C) ^ 2 / S ^ 2))) := rfl

/-- Exact equality between `groundPotentialV` (Eq. 3.19a) and `potentialVExpr` at $n = 0$. -/
theorem groundPotentialV_eq_potentialVExpr (α C S ε a b u : ℝ) :
    groundPotentialV α C S ε a b u = potentialVExpr α C S ε a b u Fin.elim0 := by
  rw [groundPotentialV_apply, potentialVExpr_apply]
  simp only [Nat.cast_zero, Finset.univ_eq_empty, Finset.sum_empty]; congr 1 <;> ring

/-- Ground-state potential constraint for $w$ in Eq. (3.19b). -/
def groundPotentialW (α C S ε a b v : ℝ) : ℝ :=
  (α * (b - a * C) * (S * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) + α * (b - a * C)) * v) /
    (2 * Real.sqrt (α ^ 2 * (1 - ε ^ 2)) * (b - a * C) ^ 2 -
      2 * (a * ε + b) * Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2))

@[simp] theorem groundPotentialW_apply (α C S ε a b v : ℝ) :
    groundPotentialW α C S ε a b v = (α * (b - a * C) * (S * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 /
        S ^ 2) + α * (b - a * C)) * v) / (2 * Real.sqrt (α ^ 2 * (1 - ε ^ 2)) * (b - a * C) ^ 2 -
      2 * (a * ε + b) * Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2)) := rfl

/-- Exact equality between `groundPotentialW` (Eq. 3.19b) and `potentialWExpr` at $n = 0$. -/
theorem groundPotentialW_eq_potentialWExpr (α C S ε a b u v : ℝ) :
    groundPotentialW α C S ε a b v = potentialWExpr α C S ε a b u v Fin.elim0 := by
  rw [groundPotentialW_apply, potentialWExpr_apply]
  simp only [Nat.cast_zero, Finset.univ_eq_empty, Finset.sum_empty]; congr 1; ring

/-- End-to-end ground-state solution theorem for Eq. (3.2) (`IsQuantumDiracEq`). -/
theorem isQuantumDiracEq_groundWavefunction (plus : Bool) (c₀ α C S a b u v w : ℝ)
    (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0) (hu : u < 0) (hbaC : b - a * C ≠ 0)
    (hR : 0 ≤ generalEnergyRadicand α C S a b u 0)
    (hsign : u * (a * groundEnergy plus α C S a b u + b) ≤ 0)
    (hv : v = groundPotentialV α C S (groundEnergy plus α C S a b u) a b u)
    (hw_eq : w = groundPotentialW α C S (groundEnergy plus α C S a b u) a b v)
    (hdenom : b - Real.sqrt (1 - groundEnergy plus α C S a b u ^ 2) *
        Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * groundEnergy plus α C S a b u ≠ 0) :
    IsQuantumDiracEq α C S (groundEnergy plus α C S a b u) a b u v w
      (groundWavefunction c₀ α C S (groundEnergy plus α C S a b u) a b u v w) (Set.Ioi 0) := by
  rw [show groundWavefunction c₀ α C S (groundEnergy plus α C S a b u) a b u v w =
      fun r ↦ c₀ * generalWavefunction α C S (generalEnergy plus α C S a b u 0) a b u v w
        Fin.elim0 r from funext fun r ↦ by
      rw [groundWavefunction_eq_smul_generalWavefunction, groundEnergy_eq_generalEnergy],
    groundEnergy_eq_generalEnergy]
  refine isQuantumDiracEq_const_mul isOpen_Ioi (isQuantumDiracEq_generalWavefunction plus α C S a b
    u v w Fin.elim0 hα hS hw hu hbaC hR (groundEnergy_eq_generalEnergy plus α C S a b u ▸ hsign)
    (by rwa [← groundEnergy_eq_generalEnergy, ← groundPotentialV_eq_potentialVExpr])
    (by rwa [← groundEnergy_eq_generalEnergy, ← groundPotentialW_eq_potentialWExpr])
    (groundEnergy_eq_generalEnergy plus α C S a b u ▸ hdenom)
    (fun i ↦ i.elim0) (fun i ↦ i.elim0) fun i ↦ i.elim0)

/-- End-to-end ground-state solution theorem for Eq. (2.10) (`IsReducedDiracEq`). -/
theorem isReducedDiracEq_groundWavefunction (plus : Bool) (c₀ α η a b u v w : ℝ)
    (hα : α ≠ 0) (hS : Real.sin (2 * η) ≠ 0) (hw : w < 0) (hu : u < 0)
    (hbaC : b - a * Real.cos (2 * η) ≠ 0)
    (hR : 0 ≤ generalEnergyRadicand α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u 0)
    (hsign : u * (a * groundEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u + b) ≤ 0)
    (hv : v = groundPotentialV α (Real.cos (2 * η)) (Real.sin (2 * η))
      (groundEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u) a b u)
    (hw_eq : w = groundPotentialW α (Real.cos (2 * η)) (Real.sin (2 * η))
      (groundEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u) a b v)
    (hdenom : b - Real.sqrt (1 - groundEnergy plus α (Real.cos (2 * η))
          (Real.sin (2 * η)) a b u ^ 2) * Real.sqrt ((b - a * Real.cos (2 * η)) ^ 2 /
        Real.sin (2 * η) ^ 2) + a * groundEnergy plus α (Real.cos (2 * η))
        (Real.sin (2 * η)) a b u ≠ 0) :
    IsReducedDiracEq α η (groundEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u) a b
      (quantumCorrectedPotential u v w) (groundWavefunction c₀ α (Real.cos (2 * η))
        (Real.sin (2 * η)) (groundEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u)
        a b u v w) (Set.Ioi 0) :=
  (isQuantumDiracEq_iff_isReducedDiracEq α η _ a b u v w _ (Set.Ioi 0) hS
    fun _ hr ↦ hr.ne').mp (isQuantumDiracEq_groundWavefunction plus c₀ α _ _ a b u v w hα hS hw hu
      hbaC hR hsign hv hw_eq hdenom)

/-- End-to-end ground-state solution theorem for Eq. (2.5) (`IsDiracRadialSystem`). -/
theorem isDiracRadialSystem_groundWavefunction (plus : Bool) (c₀ α η κ a b u v w : ℝ)
    (hα : α ≠ 0) (hC : Real.cos (2 * η) ≠ 0) (hS : Real.sin (2 * η) ≠ 0)
    (hw : w < 0) (hu : u < 0) (hbaC : b - a * Real.cos (2 * η) ≠ 0)
    (hR : 0 ≤ generalEnergyRadicand α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u 0)
    (hsign : u * (a * groundEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u + b) ≤ 0)
    (hCε : Real.cos (2 * η) +
      groundEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u ≠ 0)
    (hv : v = groundPotentialV α (Real.cos (2 * η)) (Real.sin (2 * η))
      (groundEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u) a b u)
    (hw_eq : w = groundPotentialW α (Real.cos (2 * η)) (Real.sin (2 * η))
      (groundEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u) a b v)
    (hdenom : b - Real.sqrt (1 - groundEnergy plus α (Real.cos (2 * η))
          (Real.sin (2 * η)) a b u ^ 2) * Real.sqrt ((b - a * Real.cos (2 * η)) ^ 2 /
        Real.sin (2 * η) ^ 2) + a * groundEnergy plus α (Real.cos (2 * η))
        (Real.sin (2 * η)) a b u ≠ 0) :
    let ε := groundEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u
    let z := quantumCorrectedPotential u v w; let V := fun r ↦ a * z r; let U := fun r ↦ b * z r
    let ρ₁ := groundWavefunction c₀ α (Real.cos (2 * η)) (Real.sin (2 * η)) ε a b u v w
    let ρ₂ := secondComponentFromFirst α η ε V U ρ₁
    IsDiracRadialSystem α κ ε V U (diracVectorPotential α η κ V U)
      (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).1)
      (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).2) (Set.Ioi 0) :=
  isDiracRadialSystem_of_isReducedDiracEq hα hC hS hCε
    (isReducedDiracEq_groundWavefunction plus c₀ α η a b u v w hα hS hw hu hbaC hR hsign hv
      hw_eq hdenom)

/-- $L^2((0, \infty))$ square-integrability of `groundWavefunction` for $|\epsilon| < 1$. -/
theorem groundWavefunction_memLp_two (c₀ α C S ε a b u v w : ℝ)
    (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0) (hbaC : b - a * C ≠ 0) (hε : |ε| < 1) :
    MeasureTheory.MemLp (groundWavefunction c₀ α C S ε a b u v w) 2
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
  rw [show groundWavefunction c₀ α C S ε a b u v w =
      fun r ↦ c₀ • generalWavefunction α C S ε a b u v w Fin.elim0 r from
    funext (groundWavefunction_eq_smul_generalWavefunction c₀ α C S ε a b u v w)]
  exact (generalWavefunction_memLp_two α C S ε a b u v w Fin.elim0 hα hS hw hbaC hε).const_smul c₀

/-- $L^2((0, \infty))$ square-integrability of `groundWavefunction` at `groundEnergy`. -/
theorem groundWavefunction_groundEnergy_memLp_two (plus : Bool) (c₀ α C S a b u v w : ℝ)
    (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0) (hu : u < 0) (hbaC : b - a * C ≠ 0)
    (hR : 0 ≤ generalEnergyRadicand α C S a b u 0)
    (hne : u * (a * groundEnergy plus α C S a b u + b) ≠ 0) :
    MeasureTheory.MemLp
      (groundWavefunction c₀ α C S (groundEnergy plus α C S a b u) a b u v w) 2
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
  have hε := generalEnergy_abs_lt_one plus α C S a b u 0 hα hS hu hbaC hR
    (groundEnergy_eq_generalEnergy plus α C S a b u ▸ hne)
  rw [← groundEnergy_eq_generalEnergy] at hε
  exact groundWavefunction_memLp_two c₀ α C S _ a b u v w hα hS hw hbaC hε

/-- Concrete rational/trigonometric non-vacuity witness for the $n = 0$ `plus = true` branch. -/
theorem groundState_posBranch_witness (c₀ κ : ℝ) :
    (let η : ℝ := Real.arcsin (3 / 5) / 2; let α : ℝ := 1 / 2; let a : ℝ := 26 / 7
    let b : ℝ := 146 / 35; let u : ℝ := -1; let v : ℝ := 25 / 24; let w : ℝ := -125 / 576
    let C : ℝ := Real.cos (2 * η); let S : ℝ := Real.sin (2 * η)
    let ε : ℝ := groundEnergy true α C S a b u; let z := quantumCorrectedPotential u v w
    let V := fun r ↦ a * z r; let U := fun r ↦ b * z r
    let ρ₁ := groundWavefunction c₀ α C S ε a b u v w
    let ρ₂ := secondComponentFromFirst α η ε V U ρ₁
    ε = 3 / 5 ∧ groundPotentialV α C S ε a b u = 25 / 24 ∧
      groundPotentialW α C S ε a b v = -125 / 576 ∧
      ansatzDelta α C S a b u w = 4 ∧ ansatzLam α ε = -8 / 5 ∧
      IsQuantumDiracEq α C S ε a b u v w ρ₁ (Set.Ioi 0) ∧
      IsReducedDiracEq α η ε a b z ρ₁ (Set.Ioi 0) ∧
      IsDiracRadialSystem α κ ε V U (diracVectorPotential α η κ V U)
        (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).1)
        (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).2) (Set.Ioi 0) ∧
      MeasureTheory.MemLp ρ₁ 2 (MeasureTheory.volume.restrict (Set.Ioi 0))) := by
  intro η α a b u v w C S ε z V U ρ₁ ρ₂
  rcases witness_trig (η := η) rfl with ⟨hS, hC⟩
  have hS' : S = 3 / 5 := hS; have hC' : C = 4 / 5 := hC
  have hA : auxA α C S a b = 9 / 25 := by
    rw [auxA_apply, hS', hC']; exact rt (9 / 25) (by norm_num)
  have hB : auxB α C S a b u = -9 / 5 := by rw [auxB_apply, hS', hC']; norm_num
  have hε : ε = 3 / 5 := by
    dsimp only [ε]; rw [groundEnergy_true, hA, hB]; dsimp only
    rw [rt (176256 / 21875) (by norm_num)]; norm_num
  have hk1 : Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) = 1 := by
    rw [hS', hC']; exact rt 1 (by norm_num)
  have hk2 : Real.sqrt ((b - a * C) ^ 2 / S ^ 2) = 2 := by rw [hS', hC']; exact rt 2 (by norm_num)
  have hs1 : Real.sqrt (1 - ε ^ 2) = 4 / 5 := by rw [hε]; exact rt (4 / 5) (by norm_num)
  have hv_eq : groundPotentialV α C S ε a b u = 25 / 24 := by
    rw [groundPotentialV_apply, hk1, hk2, hs1, hS', hC', hε]; norm_num
  have hw_eq : groundPotentialW α C S ε a b v = -125 / 576 := by
    rw [groundPotentialW_apply, hk1, show Real.sqrt (α ^ 2 * (1 - ε ^ 2)) = 2 / 5 by
        rw [hε]; exact rt (2 / 5) (by norm_num),
      show Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2) = 9 / 25 from hA, hS', hC', hε]; norm_num
  have hS0 : S ≠ 0 := by rw [hS']; norm_num
  have hbaC : b - a * C ≠ 0 := by rw [hC']; norm_num
  have hR : 0 ≤ generalEnergyRadicand α C S a b u 0 := by
    rw [generalEnergyRadicand_apply, hA, hB]; norm_num
  have hq := isQuantumDiracEq_groundWavefunction true c₀ α C S a b u v w (by norm_num) hS0
    (by norm_num) (by norm_num) hbaC hR (by change u * (a * ε + b) ≤ 0; rw [hε]; norm_num)
    hv_eq.symm hw_eq.symm
    (by change b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε ≠ 0
        rw [hs1, hk2, hε]; norm_num)
  have hred := (isQuantumDiracEq_iff_isReducedDiracEq α η ε a b u v w ρ₁ (Set.Ioi 0) hS0
    (fun _ hr ↦ hr.ne')).mp hq
  exact ⟨hε, hv_eq, hw_eq, by rw [ansatzDelta_apply, ansatzSigma_apply, hS', hC',
      rt (125 / 576) (by norm_num)]; norm_num,
    by rw [ansatzLam_apply, hε, rt (8 / 5) (by norm_num)]; norm_num,
    hq, hred, isDiracRadialSystem_of_isReducedDiracEq (by norm_num) (by rw [hC]; norm_num) hS0
      (by change C + ε ≠ 0; rw [hC', hε]; norm_num) hred,
    groundWavefunction_groundEnergy_memLp_two true c₀ α C S a b u v w (by norm_num) hS0
      (by norm_num) (by norm_num) hbaC hR (by change u * (a * ε + b) ≠ 0; rw [hε]; norm_num)⟩

/-- Concrete rational/trigonometric non-vacuity witness for the $n = 0$ `plus = false` branch. -/
theorem groundState_negBranch_witness (c₀ κ : ℝ) :
    (let η : ℝ := Real.arcsin (3 / 5) / 2; let α : ℝ := 1 / 2; let a : ℝ := -7 / 2
    let b : ℝ := -7 / 10; let u : ℝ := -1; let v : ℝ := 325 / 84; let w : ℝ := -8125 / 2016
    let C : ℝ := Real.cos (2 * η); let S : ℝ := Real.sin (2 * η)
    let ε : ℝ := groundEnergy false α C S a b u; let z := quantumCorrectedPotential u v w
    let V := fun r ↦ a * z r; let U := fun r ↦ b * z r
    let ρ₁ := groundWavefunction c₀ α C S ε a b u v w
    let ρ₂ := secondComponentFromFirst α η ε V U ρ₁
    ε = -24 / 25 ∧ groundPotentialV α C S ε a b u = 325 / 84 ∧
      groundPotentialW α C S ε a b v = -8125 / 2016 ∧
      IsQuantumDiracEq α C S ε a b u v w ρ₁ (Set.Ioi 0) ∧
      IsReducedDiracEq α η ε a b z ρ₁ (Set.Ioi 0) ∧
      IsDiracRadialSystem α κ ε V U (diracVectorPotential α η κ V U)
        (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).1)
        (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).2) (Set.Ioi 0) ∧
      MeasureTheory.MemLp ρ₁ 2 (MeasureTheory.volume.restrict (Set.Ioi 0))) := by
  intro η α a b u v w C S ε z V U ρ₁ ρ₂
  rcases witness_trig (η := η) rfl with ⟨hS, hC⟩
  have hS' : S = 3 / 5 := hS; have hC' : C = 4 / 5 := hC
  have hA : auxA α C S a b = 63 / 100 := by
    rw [auxA_apply, hS', hC']; exact rt (63 / 100) (by norm_num)
  have hB : auxB α C S a b u = -819 / 200 := by rw [auxB_apply, hS', hC']; norm_num
  have hε : ε = -24 / 25 := by
    dsimp only [ε]; rw [groundEnergy_false, hA, hB]; dsimp only
    rw [rt (7616511 / 200000) (by norm_num)]; norm_num
  have hk1 : Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) = 7 / 4 := by
    rw [hS', hC']; exact rt (7 / 4) (by norm_num)
  have hk2 : Real.sqrt ((b - a * C) ^ 2 / S ^ 2) = 7 / 2 := by
    rw [hS', hC']; exact rt (7 / 2) (by norm_num)
  have hs1 : Real.sqrt (1 - ε ^ 2) = 7 / 25 := by rw [hε]; exact rt (7 / 25) (by norm_num)
  have hv_eq : groundPotentialV α C S ε a b u = 325 / 84 := by
    rw [groundPotentialV_apply, hk1, hk2, hs1, hS', hC', hε]; norm_num
  have hw_eq : groundPotentialW α C S ε a b v = -8125 / 2016 := by
    rw [groundPotentialW_apply, hk1, show Real.sqrt (α ^ 2 * (1 - ε ^ 2)) = 7 / 50 by
        rw [hε]; exact rt (7 / 50) (by norm_num),
      show Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2) = 63 / 100 from hA, hS', hC', hε]; norm_num
  have hS0 : S ≠ 0 := by rw [hS']; norm_num
  have hbaC : b - a * C ≠ 0 := by rw [hC']; norm_num
  have hR : 0 ≤ generalEnergyRadicand α C S a b u 0 := by
    rw [generalEnergyRadicand_apply, hA, hB]; norm_num
  have hq := isQuantumDiracEq_groundWavefunction false c₀ α C S a b u v w (by norm_num) hS0
    (by norm_num) (by norm_num) hbaC hR (by change u * (a * ε + b) ≤ 0; rw [hε]; norm_num)
    hv_eq.symm hw_eq.symm
    (by change b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε ≠ 0
        rw [hs1, hk2, hε]; norm_num)
  have hred := (isQuantumDiracEq_iff_isReducedDiracEq α η ε a b u v w ρ₁ (Set.Ioi 0) hS0
    (fun _ hr ↦ hr.ne')).mp hq
  exact ⟨hε, hv_eq, hw_eq, hq, hred, isDiracRadialSystem_of_isReducedDiracEq
      (by norm_num) (by rw [hC]; norm_num) hS0 (by change C + ε ≠ 0; rw [hC', hε]; norm_num) hred,
    groundWavefunction_groundEnergy_memLp_two false c₀ α C S a b u v w (by norm_num) hS0
      (by norm_num) (by norm_num) hbaC hR (by change u * (a * ε + b) ≠ 0; rw [hε]; norm_num)⟩

/-! ### 2. First Excited State Solution ($n = 1$, Eqs. 3.20–3.23) -/

/-- First excited-state energy $\epsilon_1$ in Eq. (3.20). -/
def firstExcitedEnergy (plus : Bool) (α C S a b u : ℝ) : ℝ :=
  let A := auxA α C S a b; let B := auxB α C S a b u
  (-4 * a * α ^ 2 * A ^ 2 * b * u ^ 2 + (if plus then 1 else -1) * Real.sqrt (4 * α ^ 2 * A ^ 2 *
      u ^ 2 * (a ^ 2 - b ^ 2) * (B - 5 * A) ^ 2 + (B - 5 * A) ^ 4)) /
    (4 * a ^ 2 * α ^ 2 * A ^ 2 * u ^ 2 + (B - 5 * A) ^ 2)

theorem firstExcitedEnergy_def (plus : Bool) (α C S a b u : ℝ) :
    firstExcitedEnergy plus α C S a b u = let A := auxA α C S a b; let B := auxB α C S a b u
      (-4 * a * α ^ 2 * A ^ 2 * b * u ^ 2 + (if plus then 1 else -1) * Real.sqrt (4 * α ^ 2 *
          A ^ 2 * u ^ 2 * (a ^ 2 - b ^ 2) * (B - 5 * A) ^ 2 + (B - 5 * A) ^ 4)) /
        (4 * a ^ 2 * α ^ 2 * A ^ 2 * u ^ 2 + (B - 5 * A) ^ 2) := rfl

@[simp] theorem firstExcitedEnergy_true (α C S a b u : ℝ) :
    firstExcitedEnergy true α C S a b u = let A := auxA α C S a b; let B := auxB α C S a b u
      (-4 * a * α ^ 2 * A ^ 2 * b * u ^ 2 + Real.sqrt (4 * α ^ 2 * A ^ 2 * u ^ 2 *
          (a ^ 2 - b ^ 2) * (B - 5 * A) ^ 2 + (B - 5 * A) ^ 4)) /
        (4 * a ^ 2 * α ^ 2 * A ^ 2 * u ^ 2 + (B - 5 * A) ^ 2) := by simp [firstExcitedEnergy_def]

@[simp] theorem firstExcitedEnergy_false (α C S a b u : ℝ) :
    firstExcitedEnergy false α C S a b u = let A := auxA α C S a b; let B := auxB α C S a b u
      (-4 * a * α ^ 2 * A ^ 2 * b * u ^ 2 - Real.sqrt (4 * α ^ 2 * A ^ 2 * u ^ 2 *
          (a ^ 2 - b ^ 2) * (B - 5 * A) ^ 2 + (B - 5 * A) ^ 4)) /
        (4 * a ^ 2 * α ^ 2 * A ^ 2 * u ^ 2 + (B - 5 * A) ^ 2) := by
  simp [firstExcitedEnergy_def, sub_eq_add_neg]

/-- Exact equality between `firstExcitedEnergy` (Eq. 3.20) and `generalEnergy` at $n = 1$. -/
theorem firstExcitedEnergy_eq_generalEnergy (plus : Bool) (α C S a b u : ℝ) :
    firstExcitedEnergy plus α C S a b u = generalEnergy plus α C S a b u 1 := by
  rw [firstExcitedEnergy_def, generalEnergy_def, generalEnergyRadicand_apply,
    generalEnergyDenom_apply]; dsimp only; simp only [Nat.cast_one]
  rw [show auxB α C S a b u - auxA α C S a b * (2 * 1 + 3) = auxB α C S a b u - 5 * auxA α C S a b
      by ring,
    show -2 * auxA α C S a b * 1 - 3 * auxA α C S a b + auxB α C S a b u =
      auxB α C S a b u - 5 * auxA α C S a b by ring]

/-- First excited-state wavefunction $\rho_{1,1}(r) = c_1 (r - r_1) e^{\Delta(r)}$ in
Eq. (3.21). -/
def firstExcitedWavefunction (c₁ α C S ε a b u v w r₁ r : ℝ) : ℝ :=
  c₁ * (r - r₁) * Real.exp (ansatzExponent (ansatzDelta α C S a b u w) (ansatzLam α ε)
    (ansatzGamma α C S a b w) (ansatzBeta α C S a b v w) r)

@[simp] theorem firstExcitedWavefunction_apply (c₁ α C S ε a b u v w r₁ r : ℝ) :
    firstExcitedWavefunction c₁ α C S ε a b u v w r₁ r = c₁ * (r - r₁) * Real.exp
      (ansatzExponent (ansatzDelta α C S a b u w) (ansatzLam α ε) (ansatzGamma α C S a b w)
        (ansatzBeta α C S a b v w) r) := rfl

/-- Exact relation between `firstExcitedWavefunction` and `generalWavefunction` at $n = 1$. -/
theorem firstExcitedWavefunction_eq_smul_generalWavefunction
    (c₁ α C S ε a b u v w r₁ r : ℝ) :
    firstExcitedWavefunction c₁ α C S ε a b u v w r₁ r =
      c₁ * generalWavefunction α C S ε a b u v w ![r₁] r := by
  rw [firstExcitedWavefunction_apply, generalWavefunction_apply, bethePoly_def]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]; ring

/-- First excited-state potential constraint for $v$ in Eq. (3.22a). -/
def firstExcitedPotentialV (α C S ε a b u r₁ : ℝ) : ℝ :=
  (2 * S * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) * (3 * S - 2 * α * u * (b - a * C)) -
      2 * α * (b - a * C) * (α * u * (b - a * C) + S * (r₁ * Real.sqrt ((1 - ε ^ 2) / α ^ 2) -
        3))) / (2 * α * S * (b - a * C) *
    (a * ε + b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2)))

@[simp] theorem firstExcitedPotentialV_apply (α C S ε a b u r₁ : ℝ) :
    firstExcitedPotentialV α C S ε a b u r₁ = (2 * S * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 /
        S ^ 2) * (3 * S - 2 * α * u * (b - a * C)) - 2 * α * (b - a * C) * (α * u *
        (b - a * C) + S * (r₁ * Real.sqrt ((1 - ε ^ 2) / α ^ 2) - 3))) /
      (2 * α * S * (b - a * C) * (a * ε + b - Real.sqrt (1 - ε ^ 2) *
        Real.sqrt ((b - a * C) ^ 2 / S ^ 2))) := rfl

/-- Exact equality between `firstExcitedPotentialV` (Eq. 3.22a) and `potentialVExpr` at
$n = 1$. -/
theorem firstExcitedPotentialV_eq_potentialVExpr (α C S ε a b u r₁ : ℝ) :
    firstExcitedPotentialV α C S ε a b u r₁ = potentialVExpr α C S ε a b u ![r₁] := by
  rw [firstExcitedPotentialV_apply, potentialVExpr_apply]
  simp only [Nat.cast_one, Fin.sum_univ_one, Matrix.cons_val_zero]; congr 1 <;> ring

/-- First excited-state potential constraint for $w$ in Eq. (3.22b). -/
def firstExcitedPotentialW (α C S ε a b u v r₁ : ℝ) : ℝ :=
  (S * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) * (α * v * (b - a * C) +
        r₁ * S * (2 * r₁ * Real.sqrt ((1 - ε ^ 2) / α ^ 2) - 3)) + α * (b - a * C) *
      (α * (b - a * C) * (2 * r₁ * u + 3 * v) - 3 * r₁ * S)) /
    (2 * Real.sqrt (α ^ 2 * (1 - ε ^ 2)) * (b - a * C) ^ 2 -
      2 * (a * ε + b) * Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2))

@[simp] theorem firstExcitedPotentialW_apply (α C S ε a b u v r₁ : ℝ) :
    firstExcitedPotentialW α C S ε a b u v r₁ = (S * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) *
          (α * v * (b - a * C) + r₁ * S * (2 * r₁ * Real.sqrt ((1 - ε ^ 2) / α ^ 2) - 3)) +
        α * (b - a * C) * (α * (b - a * C) * (2 * r₁ * u + 3 * v) - 3 * r₁ * S)) /
      (2 * Real.sqrt (α ^ 2 * (1 - ε ^ 2)) * (b - a * C) ^ 2 -
        2 * (a * ε + b) * Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2)) := rfl

/-- Exact equality between `firstExcitedPotentialW` (Eq. 3.22b) and `potentialWExpr` at
$n = 1$. -/
theorem firstExcitedPotentialW_eq_potentialWExpr (α C S ε a b u v r₁ : ℝ) :
    firstExcitedPotentialW α C S ε a b u v r₁ = potentialWExpr α C S ε a b u v ![r₁] := by
  rw [firstExcitedPotentialW_apply, potentialWExpr_apply]
  simp only [Nat.cast_one, Fin.sum_univ_one, Matrix.cons_val_zero]; congr 1; ring

/-- Explicit Bethe-ansatz root equation for $n = 1$ in Eq. (3.23). -/
def IsFirstExcitedBetheRoot (α C S ε a b u v w r₁ : ℝ) : Prop :=
  (r₁ * v + w) * Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) -
    r₁ ^ 2 / 2 * (α * (b - a * C) * (3 * S - 2 * α * u * (b - a * C)) /
      Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2) + 3) +
    r₁ ^ 3 * Real.sqrt ((1 - ε ^ 2) / α ^ 2) = 0

theorem isFirstExcitedBetheRoot_iff {α C S ε a b u v w r₁ : ℝ} :
    IsFirstExcitedBetheRoot α C S ε a b u v w r₁ ↔ (r₁ * v + w) *
        Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) - r₁ ^ 2 / 2 * (α * (b - a * C) *
          (3 * S - 2 * α * u * (b - a * C)) / Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2) + 3) +
        r₁ ^ 3 * Real.sqrt ((1 - ε ^ 2) / α ^ 2) = 0 := Iff.rfl

/-- Equivalence between `IsFirstExcitedBetheRoot` (Eq. 3.23) and `betheRootExplicitEq` at
$n = 1$ for every $r_1 \neq 0$. -/
theorem isFirstExcitedBetheRoot_iff_betheRootExplicitEq (α C S ε a b u v w r₁ : ℝ)
    (hr₁ : r₁ ≠ 0) :
    IsFirstExcitedBetheRoot α C S ε a b u v w r₁ ↔
      betheRootExplicitEq α C S ε a b u v w ![r₁] := by
  rw [isFirstExcitedBetheRoot_iff, betheRootExplicitEq_iff]
  set A := Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2)
  set K := Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2)
  set L := Real.sqrt ((1 - ε ^ 2) / α ^ 2)
  set M := α * (b - a * C) * (3 * S - 2 * α * u * (b - a * C))
  have hid : (r₁ * v + w) * K - r₁ ^ 2 / 2 * (M / A + 3) + r₁ ^ 3 * L =
      -r₁ ^ 3 * (-(r₁ * v + w) / r₁ ^ 3 * K + M / (2 * r₁ * A) + 3 / (2 * r₁) - L) := by
    rw [show M / (2 * r₁ * A) = M * A⁻¹ / (2 * r₁) by
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring,
      show M / A = M * A⁻¹ from div_eq_mul_inv M A]; field_simp [hr₁]; ring
  have hsingle : ∀ i : Fin 1, (∑ j ∈ Finset.univ.erase i, 1 / (![r₁] i - ![r₁] j)) -
        (![r₁] i * v + w) / ![r₁] i ^ 3 * K + M / (2 * ![r₁] i * A) + 3 / (2 * ![r₁] i) - L =
      -(r₁ * v + w) / r₁ ^ 3 * K + M / (2 * r₁ * A) + 3 / (2 * r₁) - L := by
    intro i; fin_cases i; simp [Finset.univ_unique]; ring
  constructor
  · intro h i; rw [hsingle i]; rw [hid, mul_eq_zero] at h
    exact h.resolve_left (neg_ne_zero.mpr (pow_ne_zero 3 hr₁))
  · intro h; have h0 := h 0; rw [hsingle 0] at h0; rw [hid, h0, mul_zero]

/-- End-to-end first-excited-state solution theorem for Eq. (3.2) (`IsQuantumDiracEq`). -/
theorem isQuantumDiracEq_firstExcitedWavefunction (plus : Bool) (c₁ α C S a b u v w r₁ : ℝ)
    (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0) (hu : u < 0) (hbaC : b - a * C ≠ 0)
    (hR : 0 ≤ generalEnergyRadicand α C S a b u 1)
    (hsign : u * (a * firstExcitedEnergy plus α C S a b u + b) ≤ 0)
    (hv : v = firstExcitedPotentialV α C S (firstExcitedEnergy plus α C S a b u) a b u r₁)
    (hw_eq : w = firstExcitedPotentialW α C S (firstExcitedEnergy plus α C S a b u) a b u v r₁)
    (hdenom : b - Real.sqrt (1 - firstExcitedEnergy plus α C S a b u ^ 2) *
        Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * firstExcitedEnergy plus α C S a b u ≠ 0)
    (hr₁ : r₁ ≠ 0)
    (hroot : IsFirstExcitedBetheRoot α C S (firstExcitedEnergy plus α C S a b u) a b u v w r₁) :
    IsQuantumDiracEq α C S (firstExcitedEnergy plus α C S a b u) a b u v w
      (firstExcitedWavefunction c₁ α C S (firstExcitedEnergy plus α C S a b u) a b u v w r₁)
      (Set.Ioi 0) := by
  rw [show firstExcitedWavefunction c₁ α C S (firstExcitedEnergy plus α C S a b u) a b u v w r₁ =
      fun r ↦ c₁ * generalWavefunction α C S (generalEnergy plus α C S a b u 1) a b u v w ![r₁]
        r from funext fun r ↦ by
      rw [firstExcitedWavefunction_eq_smul_generalWavefunction,
        firstExcitedEnergy_eq_generalEnergy], firstExcitedEnergy_eq_generalEnergy]
  refine isQuantumDiracEq_const_mul isOpen_Ioi (isQuantumDiracEq_generalWavefunction plus α C S a b
    u v w ![r₁] hα hS hw hu hbaC hR (firstExcitedEnergy_eq_generalEnergy plus α C S a b u ▸ hsign)
    (by rwa [← firstExcitedEnergy_eq_generalEnergy, ← firstExcitedPotentialV_eq_potentialVExpr])
    (by rwa [← firstExcitedEnergy_eq_generalEnergy, ← firstExcitedPotentialW_eq_potentialWExpr])
    (firstExcitedEnergy_eq_generalEnergy plus α C S a b u ▸ hdenom)
    (fun i j _ ↦ Subsingleton.elim i j) (fun i ↦ by fin_cases i; exact hr₁)
    (by rw [← firstExcitedEnergy_eq_generalEnergy]; exact
      (isFirstExcitedBetheRoot_iff_betheRootExplicitEq α C S
        (firstExcitedEnergy plus α C S a b u) a b u v w r₁ hr₁).mp hroot))

/-- End-to-end first-excited-state solution theorem for Eq. (2.10) (`IsReducedDiracEq`). -/
theorem isReducedDiracEq_firstExcitedWavefunction (plus : Bool) (c₁ α η a b u v w r₁ : ℝ)
    (hα : α ≠ 0) (hS : Real.sin (2 * η) ≠ 0) (hw : w < 0) (hu : u < 0)
    (hbaC : b - a * Real.cos (2 * η) ≠ 0)
    (hR : 0 ≤ generalEnergyRadicand α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u 1)
    (hsign :
      u * (a * firstExcitedEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u + b) ≤ 0)
    (hv : v = firstExcitedPotentialV α (Real.cos (2 * η)) (Real.sin (2 * η))
      (firstExcitedEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u) a b u r₁)
    (hw_eq : w = firstExcitedPotentialW α (Real.cos (2 * η)) (Real.sin (2 * η))
      (firstExcitedEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u) a b u v r₁)
    (hdenom : b - Real.sqrt (1 - firstExcitedEnergy plus α (Real.cos (2 * η))
          (Real.sin (2 * η)) a b u ^ 2) * Real.sqrt ((b - a * Real.cos (2 * η)) ^ 2 /
        Real.sin (2 * η) ^ 2) + a * firstExcitedEnergy plus α (Real.cos (2 * η))
        (Real.sin (2 * η)) a b u ≠ 0) (hr₁ : r₁ ≠ 0)
    (hroot : IsFirstExcitedBetheRoot α (Real.cos (2 * η)) (Real.sin (2 * η))
      (firstExcitedEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u) a b u v w r₁) :
    IsReducedDiracEq α η (firstExcitedEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u)
      a b (quantumCorrectedPotential u v w) (firstExcitedWavefunction c₁ α (Real.cos (2 * η))
        (Real.sin (2 * η)) (firstExcitedEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η))
          a b u) a b u v w r₁) (Set.Ioi 0) :=
  (isQuantumDiracEq_iff_isReducedDiracEq α η _ a b u v w _ (Set.Ioi 0) hS
    fun _ hr ↦ hr.ne').mp (isQuantumDiracEq_firstExcitedWavefunction plus c₁ α _ _ a b u v w r₁
      hα hS hw hu hbaC hR hsign hv hw_eq hdenom hr₁ hroot)

/-- End-to-end first-excited-state solution theorem for Eq. (2.5) (`IsDiracRadialSystem`). -/
theorem isDiracRadialSystem_firstExcitedWavefunction (plus : Bool) (c₁ α η κ a b u v w r₁ : ℝ)
    (hα : α ≠ 0) (hC : Real.cos (2 * η) ≠ 0) (hS : Real.sin (2 * η) ≠ 0)
    (hw : w < 0) (hu : u < 0) (hbaC : b - a * Real.cos (2 * η) ≠ 0)
    (hR : 0 ≤ generalEnergyRadicand α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u 1)
    (hsign :
      u * (a * firstExcitedEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u + b) ≤ 0)
    (hCε : Real.cos (2 * η) +
      firstExcitedEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u ≠ 0)
    (hv : v = firstExcitedPotentialV α (Real.cos (2 * η)) (Real.sin (2 * η))
      (firstExcitedEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u) a b u r₁)
    (hw_eq : w = firstExcitedPotentialW α (Real.cos (2 * η)) (Real.sin (2 * η))
      (firstExcitedEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u) a b u v r₁)
    (hdenom : b - Real.sqrt (1 - firstExcitedEnergy plus α (Real.cos (2 * η))
          (Real.sin (2 * η)) a b u ^ 2) * Real.sqrt ((b - a * Real.cos (2 * η)) ^ 2 /
        Real.sin (2 * η) ^ 2) + a * firstExcitedEnergy plus α (Real.cos (2 * η))
        (Real.sin (2 * η)) a b u ≠ 0) (hr₁ : r₁ ≠ 0)
    (hroot : IsFirstExcitedBetheRoot α (Real.cos (2 * η)) (Real.sin (2 * η))
      (firstExcitedEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u) a b u v w r₁) :
    let ε := firstExcitedEnergy plus α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u
    let z := quantumCorrectedPotential u v w; let V := fun r ↦ a * z r; let U := fun r ↦ b * z r
    let ρ₁ := firstExcitedWavefunction c₁ α (Real.cos (2 * η)) (Real.sin (2 * η)) ε a b u v w r₁
    let ρ₂ := secondComponentFromFirst α η ε V U ρ₁
    IsDiracRadialSystem α κ ε V U (diracVectorPotential α η κ V U)
      (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).1)
      (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).2) (Set.Ioi 0) :=
  isDiracRadialSystem_of_isReducedDiracEq hα hC hS hCε
    (isReducedDiracEq_firstExcitedWavefunction plus c₁ α η a b u v w r₁ hα hS hw hu hbaC hR
      hsign hv hw_eq hdenom hr₁ hroot)

/-- $L^2((0, \infty))$ square-integrability of `firstExcitedWavefunction` for $|\epsilon| < 1$. -/
theorem firstExcitedWavefunction_memLp_two (c₁ α C S ε a b u v w r₁ : ℝ)
    (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0) (hbaC : b - a * C ≠ 0) (hε : |ε| < 1) :
    MeasureTheory.MemLp (firstExcitedWavefunction c₁ α C S ε a b u v w r₁) 2
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
  rw [show firstExcitedWavefunction c₁ α C S ε a b u v w r₁ =
      fun r ↦ c₁ • generalWavefunction α C S ε a b u v w ![r₁] r from
    funext (firstExcitedWavefunction_eq_smul_generalWavefunction c₁ α C S ε a b u v w r₁)]
  exact (generalWavefunction_memLp_two α C S ε a b u v w ![r₁] hα hS hw hbaC hε).const_smul c₁

/-- $L^2((0, \infty))$ square-integrability of `firstExcitedWavefunction` at
`firstExcitedEnergy`. -/
theorem firstExcitedWavefunction_firstExcitedEnergy_memLp_two
    (plus : Bool) (c₁ α C S a b u v w r₁ : ℝ)
    (hα : α ≠ 0) (hS : S ≠ 0) (hw : w < 0) (hu : u < 0) (hbaC : b - a * C ≠ 0)
    (hR : 0 ≤ generalEnergyRadicand α C S a b u 1)
    (hne : u * (a * firstExcitedEnergy plus α C S a b u + b) ≠ 0) :
    MeasureTheory.MemLp
      (firstExcitedWavefunction c₁ α C S (firstExcitedEnergy plus α C S a b u) a b u v w r₁) 2
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
  have hε := generalEnergy_abs_lt_one plus α C S a b u 1 hα hS hu hbaC hR
    (firstExcitedEnergy_eq_generalEnergy plus α C S a b u ▸ hne)
  rw [← firstExcitedEnergy_eq_generalEnergy] at hε
  exact firstExcitedWavefunction_memLp_two c₁ α C S _ a b u v w r₁ hα hS hw hbaC hε

/-- Concrete rational/trigonometric non-vacuity witness for the $n = 1$ `plus = true` branch. -/
theorem firstExcitedState_witness (c₁ κ : ℝ) :
    (let η : ℝ := Real.arcsin (3 / 5) / 2; let α : ℝ := 1 / 2; let a : ℝ := 44 / 7
    let b : ℝ := 428 / 35; let u : ℝ := -1; let v : ℝ := 45 / 16; let w : ℝ := -225 / 64
    let r₁ : ℝ := 15 / 4; let C : ℝ := Real.cos (2 * η); let S : ℝ := Real.sin (2 * η)
    let ε : ℝ := firstExcitedEnergy true α C S a b u; let z := quantumCorrectedPotential u v w
    let V := fun r ↦ a * z r; let U := fun r ↦ b * z r
    let ρ₁ := firstExcitedWavefunction c₁ α C S ε a b u v w r₁
    let ρ₂ := secondComponentFromFirst α η ε V U ρ₁
    ε = 3 / 5 ∧ firstExcitedPotentialV α C S ε a b u r₁ = 45 / 16 ∧
      firstExcitedPotentialW α C S ε a b u v r₁ = -225 / 64 ∧
      IsFirstExcitedBetheRoot α C S ε a b u v w r₁ ∧
      IsQuantumDiracEq α C S ε a b u v w ρ₁ (Set.Ioi 0) ∧
      IsReducedDiracEq α η ε a b z ρ₁ (Set.Ioi 0) ∧
      IsDiracRadialSystem α κ ε V U (diracVectorPotential α η κ V U)
        (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).1)
        (fun r ↦ (rotatedSpinorComponents (-η) ρ₁ ρ₂ r).2) (Set.Ioi 0) ∧
      MeasureTheory.MemLp ρ₁ 2 (MeasureTheory.volume.restrict (Set.Ioi 0))) := by
  intro η α a b u v w r₁ C S ε z V U ρ₁ ρ₂
  rcases witness_trig (η := η) rfl with ⟨hS, hC⟩
  have hS' : S = 3 / 5 := hS; have hC' : C = 4 / 5 := hC
  have hA : auxA α C S a b = 54 / 25 := by
    rw [auxA_apply, hS', hC']; exact rt (54 / 25) (by norm_num)
  have hB : auxB α C S a b u = -162 / 5 := by rw [auxB_apply, hS', hC']; norm_num
  have hε : ε = 3 / 5 := by
    dsimp only [ε]; rw [firstExcitedEnergy_true, hA, hB]; dsimp only
    rw [rt (6951744 / 4375) (by norm_num)]; norm_num
  have hk1 : Real.sqrt (α ^ 2 * (b - a * C) ^ 2 / S ^ 2) = 6 := by
    rw [hS', hC']; exact rt 6 (by norm_num)
  have hk2 : Real.sqrt ((b - a * C) ^ 2 / S ^ 2) = 12 := by
    rw [hS', hC']; exact rt 12 (by norm_num)
  have hL : Real.sqrt ((1 - ε ^ 2) / α ^ 2) = 8 / 5 := by rw [hε]; exact rt (8 / 5) (by norm_num)
  have hs1 : Real.sqrt (1 - ε ^ 2) = 4 / 5 := by rw [hε]; exact rt (4 / 5) (by norm_num)
  have hv_eq : firstExcitedPotentialV α C S ε a b u r₁ = 45 / 16 := by
    rw [firstExcitedPotentialV_apply, hk1, hk2, hL, hs1, hS', hC', hε]; norm_num
  have hw_eq : firstExcitedPotentialW α C S ε a b u v r₁ = -225 / 64 := by
    rw [firstExcitedPotentialW_apply, hk1, hL, show Real.sqrt (α ^ 2 * (1 - ε ^ 2)) = 2 / 5 by
        rw [hε]; exact rt (2 / 5) (by norm_num),
      show Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2) = 54 / 25 from hA, hS', hC', hε]; norm_num
  have hroot : IsFirstExcitedBetheRoot α C S ε a b u v w r₁ := by
    rw [isFirstExcitedBetheRoot_iff, hk1, hL,
      show Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2) = 54 / 25 from hA, hS', hC']; norm_num
  have hS0 : S ≠ 0 := by rw [hS']; norm_num
  have hbaC : b - a * C ≠ 0 := by rw [hC']; norm_num
  have hR : 0 ≤ generalEnergyRadicand α C S a b u 1 := by
    rw [generalEnergyRadicand_apply, hA, hB]; norm_num
  have hq := isQuantumDiracEq_firstExcitedWavefunction true c₁ α C S a b u v w r₁ (by norm_num)
    hS0 (by norm_num) (by norm_num) hbaC hR (by change u * (a * ε + b) ≤ 0; rw [hε]; norm_num)
    hv_eq.symm hw_eq.symm
    (by change b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) + a * ε ≠ 0
        rw [hs1, hk2, hε]; norm_num)
    (by norm_num) hroot
  have hred := (isQuantumDiracEq_iff_isReducedDiracEq α η ε a b u v w ρ₁ (Set.Ioi 0) hS0
    (fun _ hr ↦ hr.ne')).mp hq
  exact ⟨hε, hv_eq, hw_eq, hroot, hq, hred, isDiracRadialSystem_of_isReducedDiracEq
      (by norm_num) (by rw [hC]; norm_num) hS0 (by change C + ε ≠ 0; rw [hC', hε]; norm_num) hred,
    firstExcitedWavefunction_firstExcitedEnergy_memLp_two true c₁ α C S a b u v w r₁
      (by norm_num) hS0 (by norm_num) (by norm_num) hbaC hR
      (by change u * (a * ε + b) ≠ 0; rw [hε]; norm_num)⟩

/-! ### 3. Pure Coulomb Interaction ($v = w = 0$, Eqs. 3.24–3.25) -/

/-- Coulomb auxiliary parameter $\mathcal{A} = \frac{3 S^2}{2 \sqrt{u^2}}$ in Eq. (3.24). -/
def coulombAuxA (S u : ℝ) : ℝ := 3 * S ^ 2 / (2 * Real.sqrt (u ^ 2))

@[simp] theorem coulombAuxA_apply (S u : ℝ) :
    coulombAuxA S u = 3 * S ^ 2 / (2 * Real.sqrt (u ^ 2)) := rfl

/-- Coulomb auxiliary parameter $\mathcal{B} = 3 \alpha S (b - a C) - \frac{9 S^2}{2 u}$ in
Eq. (3.24). -/
def coulombAuxB (α C S a b u : ℝ) : ℝ := 3 * α * S * (b - a * C) - 9 * S ^ 2 / (2 * u)

@[simp] theorem coulombAuxB_apply (α C S a b u : ℝ) :
    coulombAuxB α C S a b u = 3 * α * S * (b - a * C) - 9 * S ^ 2 / (2 * u) := rfl

/-- Auxiliary quantity $\mathcal{F} := 3 S - 2 \alpha u (b - a C)$ below Eq. (3.25). -/
def coulombEnergyF (α C S a b u : ℝ) : ℝ := 3 * S - 2 * α * u * (b - a * C)

@[simp] theorem coulombEnergyF_apply (α C S a b u : ℝ) :
    coulombEnergyF α C S a b u = 3 * S - 2 * α * u * (b - a * C) := rfl

/-- Radicand in the Coulomb ground-state energy formula Eq. (3.25). -/
def coulombEnergyRadicand (u a b C S α : ℝ) : ℝ :=
  4 * α ^ 2 * S ^ 2 * (a ^ 2 - b ^ 2) * (coulombEnergyF α C S a b u * |u| + 3 * S * u) ^ 2 +
    (coulombEnergyF α C S a b u + 3 * S * Real.sign u) ^ 4

@[simp] theorem coulombEnergyRadicand_apply (u a b C S α : ℝ) :
    coulombEnergyRadicand u a b C S α =
      4 * α ^ 2 * S ^ 2 * (a ^ 2 - b ^ 2) * (coulombEnergyF α C S a b u * |u| + 3 * S * u) ^ 2 +
        (coulombEnergyF α C S a b u + 3 * S * Real.sign u) ^ 4 := rfl

/-- Pure Coulomb ground-state energy $\epsilon_0^C(u; a, b, C, S, \alpha)$ in Eq. (3.25). -/
def coulombEnergy (plus : Bool) (u a b C S α : ℝ) : ℝ :=
  (-4 * a * α ^ 2 * b * S ^ 2 * u ^ 4 +
      (if plus then 1 else -1) * u ^ 2 * Real.sqrt (coulombEnergyRadicand u a b C S α)) /
    (4 * a ^ 2 * α ^ 2 * S ^ 2 * u ^ 4 + (coulombEnergyF α C S a b u * |u| + 3 * S * u) ^ 2)

theorem coulombEnergy_def (plus : Bool) (u a b C S α : ℝ) :
    coulombEnergy plus u a b C S α = (-4 * a * α ^ 2 * b * S ^ 2 * u ^ 4 +
        (if plus then 1 else -1) * u ^ 2 * Real.sqrt (coulombEnergyRadicand u a b C S α)) /
      (4 * a ^ 2 * α ^ 2 * S ^ 2 * u ^ 4 +
        (coulombEnergyF α C S a b u * |u| + 3 * S * u) ^ 2) := rfl

@[simp] theorem coulombEnergy_true (u a b C S α : ℝ) :
    coulombEnergy true u a b C S α = (-4 * a * α ^ 2 * b * S ^ 2 * u ^ 4 +
        u ^ 2 * Real.sqrt (coulombEnergyRadicand u a b C S α)) /
      (4 * a ^ 2 * α ^ 2 * S ^ 2 * u ^ 4 +
        (coulombEnergyF α C S a b u * |u| + 3 * S * u) ^ 2) := by simp [coulombEnergy_def]

@[simp] theorem coulombEnergy_false (u a b C S α : ℝ) :
    coulombEnergy false u a b C S α = (-4 * a * α ^ 2 * b * S ^ 2 * u ^ 4 -
        u ^ 2 * Real.sqrt (coulombEnergyRadicand u a b C S α)) /
      (4 * a ^ 2 * α ^ 2 * S ^ 2 * u ^ 4 +
        (coulombEnergyF α C S a b u * |u| + 3 * S * u) ^ 2) := by
  simp [coulombEnergy_def, sub_eq_add_neg]

/-- Unit-coupling ($a = Z, u = 1$) Coulomb ground-state energy in `\label{n0Energsimpv01}`. -/
def coulombEnergyUnit (plus : Bool) (Z b C S α : ℝ) : ℝ :=
  let L := -α * b + α * C * Z + 3 * S
  (-α ^ 2 * b * S ^ 2 * Z +
      (if plus then 1 else -1) * Real.sqrt (L ^ 2 * (α ^ 2 * S ^ 2 * (Z ^ 2 - b ^ 2) + L ^ 2))) /
    (-6 * α * S * (b - C * Z) + α ^ 2 * (b - C * Z) ^ 2 + S ^ 2 * (α ^ 2 * Z ^ 2 + 9))

theorem coulombEnergyUnit_def (plus : Bool) (Z b C S α : ℝ) :
    coulombEnergyUnit plus Z b C S α = let L := -α * b + α * C * Z + 3 * S
      (-α ^ 2 * b * S ^ 2 * Z + (if plus then 1 else -1) *
          Real.sqrt (L ^ 2 * (α ^ 2 * S ^ 2 * (Z ^ 2 - b ^ 2) + L ^ 2))) /
        (-6 * α * S * (b - C * Z) + α ^ 2 * (b - C * Z) ^ 2 +
          S ^ 2 * (α ^ 2 * Z ^ 2 + 9)) := rfl

@[simp] theorem coulombEnergyUnit_true (Z b C S α : ℝ) :
    coulombEnergyUnit true Z b C S α = let L := -α * b + α * C * Z + 3 * S
      (-α ^ 2 * b * S ^ 2 * Z + Real.sqrt (L ^ 2 * (α ^ 2 * S ^ 2 * (Z ^ 2 - b ^ 2) + L ^ 2))) /
        (-6 * α * S * (b - C * Z) + α ^ 2 * (b - C * Z) ^ 2 + S ^ 2 * (α ^ 2 * Z ^ 2 + 9)) := by
  simp [coulombEnergyUnit_def]

@[simp] theorem coulombEnergyUnit_false (Z b C S α : ℝ) :
    coulombEnergyUnit false Z b C S α = let L := -α * b + α * C * Z + 3 * S
      (-α ^ 2 * b * S ^ 2 * Z - Real.sqrt (L ^ 2 * (α ^ 2 * S ^ 2 * (Z ^ 2 - b ^ 2) + L ^ 2))) /
        (-6 * α * S * (b - C * Z) + α ^ 2 * (b - C * Z) ^ 2 + S ^ 2 * (α ^ 2 * Z ^ 2 + 9)) := by
  simp [coulombEnergyUnit_def, sub_eq_add_neg]

private lemma sign_mul_abs (u : ℝ) : Real.sign u * |u| = u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [Real.sign_of_neg hu, abs_of_neg hu]; ring
  · simp
  · rw [Real.sign_of_pos hu, abs_of_pos hu]; ring

/-- Substitution of `coulombAuxA` and `coulombAuxB` (Eq. 3.24) into Eq. (3.17) yields
`coulombEnergy` (Eq. 3.25) for all $S \neq 0$ and $u \neq 0$. -/
theorem coulombEnergy_eq_groundEnergy_coulombAux (plus : Bool) {u a b C S α : ℝ}
    (hS : S ≠ 0) (hu : u ≠ 0) :
    coulombEnergy plus u a b C S α =
      let A := coulombAuxA S u; let B := coulombAuxB α C S a b u
      (-4 * a * α ^ 2 * A ^ 2 * b * u ^ 2 + (if plus then 1 else -1) * Real.sqrt
          (4 * α ^ 2 * A ^ 2 * u ^ 2 * (a ^ 2 - b ^ 2) * (B - 3 * A) ^ 2 + (B - 3 * A) ^ 4)) /
        (4 * a ^ 2 * α ^ 2 * A ^ 2 * u ^ 2 + (B - 3 * A) ^ 2) := by
  dsimp only; set F := coulombEnergyF α C S a b u; set A := coulombAuxA S u
  set B := coulombAuxB α C S a b u; set k : ℝ := 9 * S ^ 2 / (4 * u ^ 4)
  have hk_pos : 0 < k := by positivity
  have hA_eq : A = 3 * S ^ 2 / (2 * |u|) := by
    dsimp only [A]; rw [coulombAuxA_apply, Real.sqrt_sq_eq_abs]
  have hA2u2 : A ^ 2 * u ^ 2 = k * (S ^ 2 * u ^ 4) := by
    rw [hA_eq, div_pow, mul_pow, mul_pow, sq_abs]; dsimp only [k]; field_simp [hu]; ring
  have hBA2 : (B - 3 * A) ^ 2 = k * (F * |u| + 3 * S * u) ^ 2 := by
    have hB_eq : B = -3 * S * F / (2 * u) := by
      dsimp only [B, F]; rw [coulombAuxB_apply, coulombEnergyF_apply]; field_simp [hu]; ring
    rw [show B - 3 * A = -(3 * S / (2 * u * |u|)) * (F * |u| + 3 * S * u) by
        rw [hB_eq, hA_eq]; field_simp [hu, abs_ne_zero.mpr hu]; ring,
      mul_pow, neg_sq, div_pow, mul_pow, mul_pow, sq_abs]; dsimp only [k]; field_simp [hu]; ring
  have hBA4 : (B - 3 * A) ^ 4 = (k * u ^ 2) ^ 2 * (F + 3 * S * Real.sign u) ^ 4 := by
    rw [show (B - 3 * A) ^ 4 = ((B - 3 * A) ^ 2) ^ 2 by ring, hBA2,
      show F * |u| + 3 * S * u = (F + 3 * S * Real.sign u) * |u| by
        linear_combination 3 * S * (sign_mul_abs u).symm, mul_pow, mul_pow, mul_pow, sq_abs]; ring
  have hsqrt : Real.sqrt (4 * α ^ 2 * A ^ 2 * u ^ 2 * (a ^ 2 - b ^ 2) * (B - 3 * A) ^ 2 +
        (B - 3 * A) ^ 4) = k * u ^ 2 * Real.sqrt (coulombEnergyRadicand u a b C S α) := by
    rw [show 4 * α ^ 2 * A ^ 2 * u ^ 2 * (a ^ 2 - b ^ 2) * (B - 3 * A) ^ 2 + (B - 3 * A) ^ 4 =
        (k * u ^ 2) ^ 2 * coulombEnergyRadicand u a b C S α by
        rw [mul_assoc (4 * α ^ 2) (A ^ 2), hA2u2, hBA2, hBA4, coulombEnergyRadicand_apply]
        dsimp only [F]; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [coulombEnergy_def, hsqrt, mul_assoc (4 * a ^ 2 * α ^ 2) (A ^ 2), hA2u2, hBA2,
    show -4 * a * α ^ 2 * A ^ 2 * b * u ^ 2 = -4 * a * α ^ 2 * b * (A ^ 2 * u ^ 2) by ring,
    hA2u2, show -4 * a * α ^ 2 * b * (k * (S ^ 2 * u ^ 4)) + (if plus then 1 else -1) *
        (k * u ^ 2 * Real.sqrt (coulombEnergyRadicand u a b C S α)) =
      k * (-4 * a * α ^ 2 * b * S ^ 2 * u ^ 4 + (if plus then 1 else -1) * u ^ 2 *
        Real.sqrt (coulombEnergyRadicand u a b C S α)) by ring,
    show 4 * a ^ 2 * α ^ 2 * (k * (S ^ 2 * u ^ 4)) + k * (F * |u| + 3 * S * u) ^ 2 =
      k * (4 * a ^ 2 * α ^ 2 * S ^ 2 * u ^ 4 + (F * |u| + 3 * S * u) ^ 2) by
        dsimp only [F]; ring, mul_div_mul_left _ _ hk_pos.ne']

/-- Exact simplification of `coulombEnergy` (Eq. 3.25) at $a = Z, u = 1$ to
`coulombEnergyUnit`. -/
theorem coulombEnergyUnit_eq_coulombEnergy (plus : Bool) (Z b C S α : ℝ) :
    coulombEnergyUnit plus Z b C S α = coulombEnergy plus 1 Z b C S α := by
  rw [coulombEnergyUnit_def, coulombEnergy_def, coulombEnergyRadicand_apply, coulombEnergyF_apply]
  simp only [abs_one, one_pow, mul_one, Real.sign_one]; set L := -α * b + α * C * Z + 3 * S
  rw [show 4 * α ^ 2 * S ^ 2 * (Z ^ 2 - b ^ 2) * ((3 * S - 2 * α * (b - Z * C)) + 3 * S) ^ 2 +
        ((3 * S - 2 * α * (b - Z * C)) + 3 * S) ^ 4 =
      4 ^ 2 * (L ^ 2 * (α ^ 2 * S ^ 2 * (Z ^ 2 - b ^ 2) + L ^ 2)) by dsimp only [L]; ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4),
    show -4 * Z * α ^ 2 * b * S ^ 2 + (if plus then 1 else -1) * (4 * Real.sqrt (L ^ 2 *
        (α ^ 2 * S ^ 2 * (Z ^ 2 - b ^ 2) + L ^ 2))) = 4 * (-α ^ 2 * b * S ^ 2 * Z +
      (if plus then 1 else -1) * Real.sqrt (L ^ 2 * (α ^ 2 * S ^ 2 * (Z ^ 2 - b ^ 2) + L ^ 2)))
      by dsimp only [L]; ring,
    show 4 * Z ^ 2 * α ^ 2 * S ^ 2 + ((3 * S - 2 * α * (b - Z * C)) + 3 * S) ^ 2 =
      4 * (-6 * α * S * (b - C * Z) + α ^ 2 * (b - C * Z) ^ 2 + S ^ 2 * (α ^ 2 * Z ^ 2 + 9)) by
        ring, mul_div_mul_left _ _ (by norm_num)]

/-- On $(b - a C)\alpha = 3 S / (2 u)$ with $u \neq 0$, `coulombAuxA` coincides with `auxA`. -/
theorem coulombAuxA_eq_auxA_of_locus {α C S a b u : ℝ} (hu : u ≠ 0)
    (hloc : (b - a * C) * α = 3 * S / (2 * u)) : coulombAuxA S u = auxA α C S a b := by
  have hnum : α * S * (b - a * C) = 3 * S ^ 2 / (2 * u) := by
    have hm := congrArg (fun t : ℝ ↦ S * (2 * u * t)) hloc
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hu)] at hm
    field_simp [hu]
    linear_combination hm
  rw [coulombAuxA_apply, Real.sqrt_sq_eq_abs, auxA_eq_abs, hnum, abs_div, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg (sq_nonneg S),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- On $(b - a C)\alpha = 3 S / (2 u)$ with $u \neq 0$, `coulombAuxB` coincides with `auxB`. -/
theorem coulombAuxB_eq_auxB_of_locus {α C S a b u : ℝ} (hu : u ≠ 0)
    (hloc : (b - a * C) * α = 3 * S / (2 * u)) : coulombAuxB α C S a b u = auxB α C S a b u := by
  rw [coulombAuxB_apply, auxB_apply]
  have hm := congrArg (fun t : ℝ ↦ 2 * u * t) hloc
  rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hu)] at hm
  rw [show 2 * α * u * (b - a * C) - 3 * S = 0 by linear_combination hm, mul_zero,
    show 3 * α * S * (b - a * C) - 9 * S ^ 2 / (2 * u) = 0 by linear_combination 3 * S * hloc]

/-- On $(b - a C)\alpha = 3 S / (2 u)$ with nonvanishing structural parameters and Eq. (3.19a)
denominator (which holds on the $u > 0$ Coulomb branch `coulomb_posU_witness`, while degenerating
to $0/0$ for $u < 0$), `groundPotentialV` vanishes. -/
theorem groundPotentialV_eq_zero_of_locus {α C S ε a b u : ℝ} (hα : α ≠ 0) (hS : S ≠ 0)
    (hu : u ≠ 0) (hbaC : b - a * C ≠ 0)
    (hdenom : a * ε + b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) ≠ 0)
    (hloc : (b - a * C) * α = 3 * S / (2 * u)) : groundPotentialV α C S ε a b u = 0 := by
  have hden_ne : 2 * α * S * (b - a * C) *
      (a * ε + b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hα) hS) hbaC) hdenom
  have hm := congrArg (fun t : ℝ ↦ 2 * u * t) hloc
  rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hu)] at hm
  rw [groundPotentialV_apply, div_eq_iff hden_ne, zero_mul,
    show 3 * S - 2 * α * u * (b - a * C) = 0 by linear_combination -hm, zero_mul]

/-- When $v = 0$ and the Eq. (3.19b) denominator is nonzero (which holds on the $u > 0$ Coulomb
branch `coulomb_posU_witness`), `groundPotentialW` vanishes. -/
theorem groundPotentialW_zero (α C S ε a b : ℝ)
    (hdenom : 2 * Real.sqrt (α ^ 2 * (1 - ε ^ 2)) * (b - a * C) ^ 2 -
      2 * (a * ε + b) * Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2) ≠ 0) :
    groundPotentialW α C S ε a b 0 = 0 := by
  rw [groundPotentialW_apply, mul_zero, div_eq_iff hdenom, zero_mul]

/-- On $(b - a C)\alpha = 3 S / (2 u)$, `coulombEnergy` equals `groundEnergy`. -/
theorem coulombEnergy_eq_groundEnergy_of_locus (plus : Bool) {u a b C S α : ℝ}
    (hS : S ≠ 0) (hu : u ≠ 0) (hloc : (b - a * C) * α = 3 * S / (2 * u)) :
    coulombEnergy plus u a b C S α = groundEnergy plus α C S a b u := by
  rw [coulombEnergy_eq_groundEnergy_coulombAux plus hS hu, coulombAuxA_eq_auxA_of_locus hu hloc,
    coulombAuxB_eq_auxB_of_locus hu hloc, groundEnergy_def]

private lemma coulomb_energy_locus_relations (plus : Bool) {u a b C S α : ℝ}
    (hS : S ≠ 0) (hu : u ≠ 0) (hloc : (b - a * C) * α = 3 * S / (2 * u))
    (hR : 0 ≤ coulombEnergyRadicand u a b C S α) :
    let ε := coulombEnergy plus u a b C S α
    ε ^ 2 ≤ 1 ∧ 9 * (1 - ε ^ 2) = 4 * α ^ 2 * u ^ 2 * (a * ε + b) ^ 2 := by
  intro ε
  have hF : coulombEnergyF α C S a b u = 0 := by
    rw [coulombEnergyF_apply]; have hm := congrArg (fun t : ℝ ↦ 2 * u * t) hloc
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hu)] at hm; linear_combination -hm
  have hsgn_4 : Real.sign u ^ 4 = 1 := by
    have hsq : Real.sign u ^ 2 = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero u hu with h | h <;> rw [h] <;> norm_num
    rw [show Real.sign u ^ 4 = (Real.sign u ^ 2) ^ 2 by ring, hsq, one_pow]
  set R₀ : ℝ := 4 * α ^ 2 * u ^ 2 * (a ^ 2 - b ^ 2) + 9
  set D : ℝ := 4 * a ^ 2 * α ^ 2 * u ^ 2 + 9
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hrad_eq : coulombEnergyRadicand u a b C S α = (3 * S ^ 2) ^ 2 * R₀ := by
    rw [coulombEnergyRadicand_apply, hF]; dsimp only [R₀]
    rw [show 4 * α ^ 2 * S ^ 2 * (a ^ 2 - b ^ 2) * (0 * |u| + 3 * S * u) ^ 2 +
          (0 + 3 * S * Real.sign u) ^ 4 = 36 * α ^ 2 * S ^ 4 * u ^ 2 * (a ^ 2 - b ^ 2) +
          81 * S ^ 4 * Real.sign u ^ 4 by ring, hsgn_4]; ring
  have hR₀ : 0 ≤ R₀ := (mul_nonneg_iff_of_pos_left (by positivity : 0 < (3 * S ^ 2) ^ 2)).mp
    (hrad_eq ▸ hR)
  have hε_eq : ε = (-4 * a * b * α ^ 2 * u ^ 2 +
      (if plus then 1 else -1) * 3 * Real.sqrt R₀) / D := by
    dsimp only [ε]
    rw [coulombEnergy_def, hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), hF,
      show -4 * a * α ^ 2 * b * S ^ 2 * u ^ 4 + (if plus then 1 else -1) * u ^ 2 *
          (3 * S ^ 2 * Real.sqrt R₀) = (S ^ 2 * u ^ 2) * (-4 * a * b * α ^ 2 * u ^ 2 +
          (if plus then 1 else -1) * 3 * Real.sqrt R₀) by ring,
      show 4 * a ^ 2 * α ^ 2 * S ^ 2 * u ^ 4 + (0 * |u| + 3 * S * u) ^ 2 =
          (S ^ 2 * u ^ 2) * D by dsimp only [D]; ring,
      mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 2 hS) (pow_ne_zero 2 hu))]
  have hsq : D * (4 * α ^ 2 * u ^ 2 * (a * ε + b) ^ 2 - 9 * (1 - ε ^ 2)) = 0 := by
    have hs2 : ((if plus then (1 : ℝ) else -1) ^ 2) = 1 := by cases plus <;> norm_num
    have hlin : D * ε + 4 * a * b * α ^ 2 * u ^ 2 = (if plus then 1 else -1) * 3 * Real.sqrt R₀ :=
      by rw [hε_eq, mul_div_cancel₀ _ hD_pos.ne']; ring
    have h0 : (D * ε + 4 * a * b * α ^ 2 * u ^ 2) ^ 2 - 9 * R₀ = 0 := by
      rw [hlin, mul_pow, mul_pow, hs2, Real.sq_sqrt hR₀]; ring
    rwa [show (D * ε + 4 * a * b * α ^ 2 * u ^ 2) ^ 2 - 9 * R₀ = D * (4 * α ^ 2 * u ^ 2 *
      (a * ε + b) ^ 2 - 9 * (1 - ε ^ 2)) by dsimp only [D, R₀]; ring] at h0
  have hrel : 9 * (1 - ε ^ 2) = 4 * α ^ 2 * u ^ 2 * (a * ε + b) ^ 2 := by
    have h0 := (mul_eq_zero.mp hsq).resolve_left hD_pos.ne'; linarith
  have h1 : ε ^ 2 ≤ 1 := by
    have hrhs : 0 ≤ 4 * α ^ 2 * u ^ 2 * (a * ε + b) ^ 2 := by positivity
    dsimp only [ε] at hrel ⊢; linarith
  exact ⟨h1, hrel⟩

/-- Bound-state energy range $\epsilon_0^C{}^2 \le 1$ on $(b - a C)\alpha = 3 S / (2 u)$. -/
theorem coulombEnergy_sq_le_one_of_locus (plus : Bool) {u a b C S α : ℝ}
    (hS : S ≠ 0) (hu : u ≠ 0) (hloc : (b - a * C) * α = 3 * S / (2 * u))
    (hR : 0 ≤ coulombEnergyRadicand u a b C S α) : coulombEnergy plus u a b C S α ^ 2 ≤ 1 :=
  (coulomb_energy_locus_relations plus hS hu hloc hR).1

/-- Strict bound $|\epsilon_0^C| < 1$ on $(b - a C)\alpha = 3 S / (2 u)$ when
$u(a \epsilon_0^C + b) \neq 0$. -/
theorem coulombEnergy_abs_lt_one_of_locus (plus : Bool) {u a b C S α : ℝ}
    (hα : α ≠ 0) (hS : S ≠ 0) (hu : u ≠ 0) (hloc : (b - a * C) * α = 3 * S / (2 * u))
    (hR : 0 ≤ coulombEnergyRadicand u a b C S α)
    (hne : u * (a * coulombEnergy plus u a b C S α + b) ≠ 0) :
    |coulombEnergy plus u a b C S α| < 1 := by
  have hrel := (coulomb_energy_locus_relations plus hS hu hloc hR).2
  have hpos : 0 < 4 * α ^ 2 * (u * (a * coulombEnergy plus u a b C S α + b)) ^ 2 := by positivity
  have hsq : coulombEnergy plus u a b C S α ^ 2 < 1 := by
    have h9 : 0 < 9 * (1 - coulombEnergy plus u a b C S α ^ 2) := by
      rw [hrel]; linear_combination hpos
    linarith
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- Pure Coulomb ODE solution theorem: on $(b - a C)\alpha = 3 S / (2 u)$, `coulombEnergy` solves
`IsReducedDiracEq` (Eq. 2.10) for $z(r) = u / r$ via `isReducedDiracEq_coulomb`. -/
theorem isReducedDiracEq_coulombEnergy (plus : Bool) (α η a b u : ℝ)
    (hα : α ≠ 0) (hS : Real.sin (2 * η) ≠ 0) (hu : u ≠ 0)
    (hloc : (b - a * Real.cos (2 * η)) * α = 3 * Real.sin (2 * η) / (2 * u))
    (hR : 0 ≤ coulombEnergyRadicand u a b (Real.cos (2 * η)) (Real.sin (2 * η)) α)
    (hsign : u * (a * coulombEnergy plus u a b (Real.cos (2 * η)) (Real.sin (2 * η)) α + b) ≤ 0) :
    let ε := coulombEnergy plus u a b (Real.cos (2 * η)) (Real.sin (2 * η)) α
    IsReducedDiracEq α η ε a b (fun r ↦ u / r)
      (fun r ↦ r ^ (3 / 2 : ℝ) * Real.exp (ansatzLam α ε * r)) (Set.Ioi 0) := by
  intro ε; obtain ⟨hε, hrel⟩ := coulomb_energy_locus_relations plus hS hu hloc hR
  have hfac : α / Real.sin (2 * η) * (a * Real.cos (2 * η) - b) * u = -3 / 2 := by
    have hm := congrArg (fun t : ℝ ↦ u / Real.sin (2 * η) * (-t)) hloc
    field_simp [hS, hu] at hm ⊢; linear_combination hm
  have hcoup_sq : (2 * (3 / 2 : ℝ) * ansatzLam α ε) ^ 2 = (2 * (b + ε * a) * u) ^ 2 := by
    have h1 : (2 * (3 / 2 : ℝ) * ansatzLam α ε) ^ 2 = 9 * (1 - ε ^ 2) / α ^ 2 := by
      rw [mul_pow, ansatzLam_sq hε]; ring
    dsimp only [ε] at h1 ⊢; rw [h1, hrel]; field_simp [hα]; ring
  have hLHS : 2 * (3 / 2 : ℝ) * ansatzLam α ε ≤ 0 := by
    rw [ansatzLam_apply]; linarith [Real.sqrt_nonneg ((1 - ε ^ 2) / α ^ 2)]
  have hRHS : 2 * (b + ε * a) * u ≤ 0 := by linear_combination 2 * hsign
  exact isReducedDiracEq_coulomb α η ε a b u (3 / 2) (ansatzLam α ε) hα hS
    (by rw [ansatzLam_sq hε]; field_simp [hα]; ring)
    (by have hsq : (α / Real.sin (2 * η) * (a * Real.cos (2 * η) - b) * u) ^ 2 = (-3 / 2) ^ 2 :=
          by rw [hfac]
        linear_combination -hsq - hfac)
    (by rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcoup_sq with h | h <;> linarith)

/-- $L^2((0, \infty))$ square-integrability of $r^{3/2} e^{\lambda r}$ whenever
$\alpha \neq 0$ and $|\epsilon| < 1$. -/
theorem coulombWavefunction_memLp_two (α ε : ℝ) (hα : α ≠ 0) (hε : |ε| < 1) :
    MeasureTheory.MemLp (fun r : ℝ ↦ r ^ (3 / 2 : ℝ) * Real.exp (ansatzLam α ε * r)) 2
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
  set lam := ansatzLam α ε; have hlam : lam < 0 := ansatzLam_neg hα hε
  let ψ : ℝ → ℝ := fun r ↦ r ^ (3 / 2 : ℝ) * Real.exp (lam * r)
  have hcont_Ici0 : ContinuousOn ψ (Set.Ici 0) :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)).mul
      (Real.continuous_exp.comp (continuous_const_mul lam)).continuousOn
  have hcont_Ioi : ContinuousOn ψ (Set.Ioi 0) := hcont_Ici0.mono Set.Ioi_subset_Ici_self
  rw [MeasureTheory.memLp_two_iff_integrable_sq
    (hcont_Ioi.aestronglyMeasurable measurableSet_Ioi)]
  change IntegrableOn (fun r : ℝ ↦ ψ r ^ 2) (Set.Ioi 0)
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union
    (((hcont_Ici0.mono Set.Icc_subset_Ici_self).pow 2).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self) (integrable_of_isBigO_exp_neg (neg_pos.mpr hlam)
      ((hcont_Ioi.pow 2).mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx) ?_)
  refine (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (-lam)
    (neg_pos.mpr hlam)).isBigO_one ℝ).mul
      (Asymptotics.isBigO_refl (fun r : ℝ ↦ Real.exp (-(-lam) * r)) Filter.atTop)).congr'
    ?_ (Filter.Eventually.of_forall fun _ ↦ one_mul _)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
  have hrpow : (r ^ (3 / 2 : ℝ)) ^ 2 = r ^ (3 : ℝ) := by rw [sq, ← Real.rpow_add hr]; norm_num
  have hexp : Real.exp (lam * r) ^ 2 = Real.exp (-(-lam) * r) * Real.exp (-(-lam) * r) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  dsimp only [ψ]; rw [mul_pow, hrpow, hexp]; ring

/-- Concrete pure Coulomb non-vacuity witness for $u = -1$ ($\sin(2\eta) = 3/5$, $\alpha = 1/2$,
$a = 3$, $b = 3/5$, $\epsilon_0^C = 3/5$). -/
theorem coulomb_negU_witness :
    let η : ℝ := Real.arcsin (3 / 5) / 2; let α : ℝ := 1 / 2
    let a : ℝ := 3; let b : ℝ := 3 / 5; let u : ℝ := -1
    let C : ℝ := Real.cos (2 * η); let S : ℝ := Real.sin (2 * η)
    let ε : ℝ := coulombEnergy true u a b C S α
    (b - a * C) * α = 3 * S / (2 * u) ∧ ε = 3 / 5 ∧ groundEnergy true α C S a b u = 3 / 5 ∧
      IsReducedDiracEq α η ε a b (fun r ↦ u / r)
        (fun r ↦ r ^ (3 / 2 : ℝ) * Real.exp (ansatzLam α ε * r)) (Set.Ioi 0) ∧
      MeasureTheory.MemLp (fun r ↦ r ^ (3 / 2 : ℝ) * Real.exp (ansatzLam α ε * r)) 2
        (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
  intro η α a b u C S ε; rcases witness_trig (η := η) rfl with ⟨hS, hC⟩
  have hS' : S = 3 / 5 := hS; have hC' : C = 4 / 5 := hC
  have hloc : (b - a * C) * α = 3 * S / (2 * u) := by rw [hS', hC']; norm_num
  have hF : coulombEnergyF α C S a b u = 0 := by rw [coulombEnergyF_apply, hS', hC']; norm_num
  have hrad : coulombEnergyRadicand u a b C S α = (567 / 125 : ℝ) ^ 2 := by
    rw [coulombEnergyRadicand_apply, hF, hS', show |u| = 1 by norm_num,
      Real.sign_of_neg (by norm_num : u < 0)]; norm_num
  have hε : ε = 3 / 5 := by
    dsimp only [ε]; rw [coulombEnergy_true, hrad, Real.sqrt_sq (by norm_num), hF, hS',
      show |u| = 1 by norm_num]; norm_num
  have hS0 : S ≠ 0 := by rw [hS']; norm_num
  exact ⟨hloc, hε,
    (coulombEnergy_eq_groundEnergy_of_locus true hS0 (by norm_num) hloc).symm.trans hε,
    isReducedDiracEq_coulombEnergy true α η a b u (by norm_num) hS0 (by norm_num) hloc
      (by rw [hrad]; positivity) (by change u * (a * ε + b) ≤ 0; rw [hε]; norm_num),
    coulombWavefunction_memLp_two α ε (by norm_num) (by rw [hε]; norm_num)⟩

/-- Concrete pure Coulomb non-vacuity witness for $u = 1$ ($\sin(2\eta) = 3/5$, $\alpha = 1/2$,
$a = -3$, $b = -3/5$, $\epsilon_0^C = 3/5$). -/
theorem coulomb_posU_witness :
    let η : ℝ := Real.arcsin (3 / 5) / 2; let α : ℝ := 1 / 2
    let a : ℝ := -3; let b : ℝ := -3 / 5; let u : ℝ := 1
    let C : ℝ := Real.cos (2 * η); let S : ℝ := Real.sin (2 * η)
    let ε : ℝ := coulombEnergy true u a b C S α
    (b - a * C) * α = 3 * S / (2 * u) ∧ ε = 3 / 5 ∧
      coulombEnergyUnit true a b C S α = 3 / 5 ∧ groundEnergy true α C S a b u = 3 / 5 ∧
      groundPotentialV α C S ε a b u = 0 ∧ groundPotentialW α C S ε a b 0 = 0 ∧
      IsReducedDiracEq α η ε a b (fun r ↦ u / r)
        (fun r ↦ r ^ (3 / 2 : ℝ) * Real.exp (ansatzLam α ε * r)) (Set.Ioi 0) ∧
      MeasureTheory.MemLp (fun r ↦ r ^ (3 / 2 : ℝ) * Real.exp (ansatzLam α ε * r)) 2
        (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
  intro η α a b u C S ε; rcases witness_trig (η := η) rfl with ⟨hS, hC⟩
  have hS' : S = 3 / 5 := hS; have hC' : C = 4 / 5 := hC
  have hloc : (b - a * C) * α = 3 * S / (2 * u) := by rw [hS', hC']; norm_num
  have hF : coulombEnergyF α C S a b u = 0 := by rw [coulombEnergyF_apply, hS', hC']; norm_num
  have hrad : coulombEnergyRadicand u a b C S α = (567 / 125 : ℝ) ^ 2 := by
    rw [coulombEnergyRadicand_apply, hF, hS', show |u| = 1 by norm_num,
      Real.sign_of_pos (by norm_num : 0 < u)]; norm_num
  have hε : ε = 3 / 5 := by
    dsimp only [ε]; rw [coulombEnergy_true, hrad, Real.sqrt_sq (by norm_num), hF, hS',
      show |u| = 1 by norm_num]; norm_num
  have hS0 : S ≠ 0 := by rw [hS']; norm_num
  have hbaC : b - a * C ≠ 0 := by rw [hC']; norm_num
  have hdenV : a * ε + b - Real.sqrt (1 - ε ^ 2) * Real.sqrt ((b - a * C) ^ 2 / S ^ 2) ≠ 0 := by
    rw [hε, hS', hC', rt (4 / 5) (by norm_num), rt 3 (by norm_num)]; norm_num
  have hdenW : 2 * Real.sqrt (α ^ 2 * (1 - ε ^ 2)) * (b - a * C) ^ 2 -
      2 * (a * ε + b) * Real.sqrt (α ^ 2 * S ^ 2 * (b - a * C) ^ 2) ≠ 0 := by
    rw [hε, hS', hC', rt (2 / 5) (by norm_num), rt (27 / 50) (by norm_num)]; norm_num
  exact ⟨hloc, hε, (coulombEnergyUnit_eq_coulombEnergy true a b C S α).trans hε,
    (coulombEnergy_eq_groundEnergy_of_locus true hS0 (by norm_num) hloc).symm.trans hε,
    groundPotentialV_eq_zero_of_locus (by norm_num) hS0 (by norm_num) hbaC hdenV hloc,
    groundPotentialW_zero α C S ε a b hdenW,
    isReducedDiracEq_coulombEnergy true α η a b u (by norm_num) hS0 (by norm_num) hloc
      (by rw [hrad]; positivity) (by change u * (a * ε + b) ≤ 0; rw [hε]; norm_num),
    coulombWavefunction_memLp_two α ε (by norm_num) (by rw [hε]; norm_num)⟩

end Papers.arxiv_2408_10598
