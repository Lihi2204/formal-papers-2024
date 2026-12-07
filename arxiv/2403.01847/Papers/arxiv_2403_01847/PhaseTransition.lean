module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Mossier, Steven Jöns,
   Simone Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz, "Numerical Simulation of Phase
   Transition with the Hyperbolic Godunov-Peshkov-Romenski Model", arXiv:2403.01847 (v1),
   https://arxiv.org/abs/2403.01847. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interfacial Rankine–Hugoniot Jumps, Entropy Production, and Onsager Relations (`arxiv-2403.01847`)

Lean 4 formalization of the interfacial jump conditions, Young–Laplace pressure jump, enthalpy–heat
jump balance, interfacial entropy production, and Onsager reciprocity relations from Section 2.2 of
Pascal Mossier, Steven Jöns, Simone Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz, *Numerical
Simulation of Phase Transition with the Hyperbolic Godunov-Peshkov-Romenski Model*
(`arXiv:2403.01847v1`).

## Main declarations

- **Interfacial Rankine–Hugoniot jumps and Young–Laplace law**:
  `phaseJump`, `youngLaplaceJump`, `interfaceNormalSpeed`, `relMassFlux`, `NormalFluidState`,
  `NormalFluidState.conservedVec`, `NormalFluidState.normalFlux`, `interfaceSourceVec`,
  `SatisfiesInterfaceJump`, `satisfiesInterfaceJump_iff_pillboxRH`,
  `enthalpyHeatJump_eq_neg_kineticThermalJump`, and concrete evaporating witnesses
  `sampleEvaporatingLiquid`, `sampleEvaporatingVapor`, `satisfiesInterfaceJump_sampleEvaporating`.
- **Interfacial entropy production and Onsager relations**:
  `interfaceEntropyProd`, `massThermoForce`, `heatThermoForce`, `rewrittenEntropyProd`,
  `interfaceEntropyProd_sub_rewrittenEntropyProd`,
  `interfaceEntropyProd_eq_rewrittenEntropyProd_of_enthalpyBalance`, `onsagerMassFlux`,
  `onsagerHeatFlux`, `onsagerEntropyQuadratic_eq`, `onsagerEntropyNonneg_iff`, and
  `onsagerEntropy_pos_of_posDef`.

## Source correspondence

Corresponds to `gpr_paper_23.tex` (`arXiv:2403.01847v1`),
Section 2.2 (lines 259–327): interfacial jump conditions,
Young–Laplace pressure jump, interfacial entropy production, and Onsager phenomenological relations.

## Formalization Notes

Line 326 prints the Onsager reciprocal relation as $L_{me} = L_{me}$ rather than
$L_{me} = L_{em}$; see `README.md#formalization-notes` (Item 4).
-/

public section

namespace Papers.arxiv_2403_01847

/-! ### Section 2.2: Interfacial Rankine–Hugoniot Jump Conditions & Young–Laplace Law -/

/-- Interfacial jump operator $\llbracket z \rrbracket = z_v - z_l$ across the phase boundary. -/
@[expose]
def phaseJump (zL zV : ℝ) : ℝ := zV - zL

/-- Definitional equality for `phaseJump`. -/
theorem phaseJump_def (zL zV : ℝ) : phaseJump zL zV = zV - zL := rfl

@[simp, grind =]
theorem phaseJump_self (z : ℝ) : phaseJump z z = 0 := sub_self z

@[simp, grind =]
theorem phaseJump_neg (zL zV : ℝ) : phaseJump (-zL) (-zV) = -phaseJump zL zV := by
  simp only [phaseJump_def]; ring

@[simp, grind =]
theorem phaseJump_add (aL aV bL bV : ℝ) :
    phaseJump (aL + bL) (aV + bV) = phaseJump aL aV + phaseJump bL bV := by
  simp only [phaseJump_def]; ring

@[simp, grind =]
theorem phaseJump_sub (aL aV bL bV : ℝ) :
    phaseJump (aL - bL) (aV - bV) = phaseJump aL aV - phaseJump bL bV := by
  simp only [phaseJump_def]; ring

@[simp, grind =]
theorem phaseJump_mul_left (c zL zV : ℝ) :
    phaseJump (c * zL) (c * zV) = c * phaseJump zL zV := by
  simp only [phaseJump_def]; ring

@[simp, grind =]
theorem phaseJump_mul_right (zL zV c : ℝ) :
    phaseJump (zL * c) (zV * c) = phaseJump zL zV * c := by
  simp only [phaseJump_def]; ring

@[simp, grind =]
theorem phaseJump_div_const (zL zV c : ℝ) :
    phaseJump (zL / c) (zV / c) = phaseJump zL zV / c := by
  simp only [phaseJump_def]; ring

/-- Reversing the liquid and vapor sides negates the interfacial jump. -/
theorem phaseJump_swap (zL zV : ℝ) : phaseJump zV zL = -phaseJump zL zV := by
  simp only [phaseJump_def]; ring

/-- Young–Laplace capillary pressure jump $\Delta p_\sigma = 2 \kappa \sigma$. -/
@[expose]
def youngLaplaceJump (κ σ : ℝ) : ℝ := 2 * κ * σ

/-- Definitional equality for `youngLaplaceJump`. -/
theorem youngLaplaceJump_def (κ σ : ℝ) : youngLaplaceJump κ σ = 2 * κ * σ := rfl

@[simp, grind =]
theorem youngLaplaceJump_zero_left (σ : ℝ) : youngLaplaceJump 0 σ = 0 := by
  simp only [youngLaplaceJump_def]; ring

@[simp, grind =]
theorem youngLaplaceJump_zero_right (κ : ℝ) : youngLaplaceJump κ 0 = 0 := by
  simp only [youngLaplaceJump_def, mul_zero]

/-- Interface-normal velocity $s^\# = \mathbf{n} \cdot \mathbf{s}_\Gamma$ in $\mathbb{R}^3$. -/
@[expose]
noncomputable def interfaceNormalSpeed (n sGamma : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ n sGamma

/-- Definitional equality for `interfaceNormalSpeed`. -/
theorem interfaceNormalSpeed_def (n sGamma : EuclideanSpace ℝ (Fin 3)) :
    interfaceNormalSpeed n sGamma = inner ℝ n sGamma := rfl

/-- Cauchy–Schwarz bound on the interface-normal velocity. -/
theorem abs_interfaceNormalSpeed_le_norm (n sGamma : EuclideanSpace ℝ (Fin 3)) :
    |interfaceNormalSpeed n sGamma| ≤ ‖n‖ * ‖sGamma‖ := by
  simpa only [interfaceNormalSpeed_def] using abs_real_inner_le_norm n sGamma

/-- Mass flux relative to a surface moving at normal speed $s$: $\dot{m} = \rho (u - s)$. -/
@[expose]
def relMassFlux (ρ u s : ℝ) : ℝ := ρ * (u - s)

/-- Definitional equality for `relMassFlux`. -/
theorem relMassFlux_def (ρ u s : ℝ) : relMassFlux ρ u s = ρ * (u - s) := rfl

/-- One-dimensional interface-normal fluid state for the inviscid heat-conducting GPR model. -/
@[ext]
structure NormalFluidState where
  /-- Mass density $\rho$. -/
  ρ : ℝ
  /-- Interface-normal fluid velocity $u$. -/
  u : ℝ
  /-- Thermodynamic pressure $p$. -/
  p : ℝ
  /-- Specific total energy $e$. -/
  e : ℝ
  /-- Interface-normal specific thermal impulse $j$. -/
  j : ℝ
  /-- Absolute temperature $T$. -/
  T : ℝ
  /-- Interface-normal heat flux $q$. -/
  q : ℝ

namespace NormalFluidState

/-- Conservative 1D GPR state vector $(\rho, \rho u, \rho e, \rho j)^T$ normal to the interface. -/
@[expose]
def conservedVec (s : NormalFluidState) : Fin 4 → ℝ
  | 0 => s.ρ
  | 1 => s.ρ * s.u
  | 2 => s.ρ * s.e
  | 3 => s.ρ * s.j

/-- Definitional equality for `NormalFluidState.conservedVec`. -/
theorem conservedVec_def (s : NormalFluidState) (i : Fin 4) :
    s.conservedVec i = match i with
      | 0 => s.ρ
      | 1 => s.ρ * s.u
      | 2 => s.ρ * s.e
      | 3 => s.ρ * s.j := rfl

/-- Interface-normal conservative GPR flux $(\rho u, \rho u^2 + p, (\rho e + p) u + q,
$\rho u j + T)^T$. -/
@[expose]
def normalFlux (s : NormalFluidState) : Fin 4 → ℝ
  | 0 => s.ρ * s.u
  | 1 => s.ρ * s.u ^ 2 + s.p
  | 2 => (s.ρ * s.e + s.p) * s.u + s.q
  | 3 => s.ρ * s.u * s.j + s.T

/-- Definitional equality for `NormalFluidState.normalFlux`. -/
theorem normalFlux_def (s : NormalFluidState) (i : Fin 4) :
    s.normalFlux i = match i with
      | 0 => s.ρ * s.u
      | 1 => s.ρ * s.u ^ 2 + s.p
      | 2 => (s.ρ * s.e + s.p) * s.u + s.q
      | 3 => s.ρ * s.u * s.j + s.T := rfl

end NormalFluidState

/-- Interfacial Rankine–Hugoniot source vector $(0, \Delta p_\sigma, s^\# \Delta p_\sigma,
$\Delta T)^T$ encoding surface tension work and the interfacial temperature jump. -/
@[expose]
def interfaceSourceVec (sSharp ΔpSigma ΔT : ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => ΔpSigma
  | 2 => sSharp * ΔpSigma
  | 3 => ΔT

/-- Definitional equality for `interfaceSourceVec`. -/
theorem interfaceSourceVec_def (sSharp ΔpSigma ΔT : ℝ) (i : Fin 4) :
    interfaceSourceVec sSharp ΔpSigma ΔT i = match i with
      | 0 => 0
      | 1 => ΔpSigma
      | 2 => sSharp * ΔpSigma
      | 3 => ΔT := rfl

/-- Interfacial Rankine–Hugoniot jump relations across a phase boundary moving at normal speed
`sSharp` with capillary pressure jump `ΔpSigma` and interfacial temperature jump `ΔT`. -/
@[expose]
def SatisfiesInterfaceJump (sL sV : NormalFluidState) (sSharp ΔpSigma ΔT : ℝ) : Prop :=
  relMassFlux sV.ρ sV.u sSharp = relMassFlux sL.ρ sL.u sSharp ∧
    relMassFlux sL.ρ sL.u sSharp * (sV.u - sL.u) + (sV.p - sL.p) = ΔpSigma ∧
    relMassFlux sL.ρ sL.u sSharp * (sV.e - sL.e) + (sV.u * sV.p - sL.u * sL.p) +
      (sV.q - sL.q) = sSharp * ΔpSigma ∧
    relMassFlux sL.ρ sL.u sSharp * (sV.j - sL.j) + (sV.T - sL.T) = ΔT

/-- Definitional equality for `SatisfiesInterfaceJump`. -/
theorem satisfiesInterfaceJump_def (sL sV : NormalFluidState) (sSharp ΔpSigma ΔT : ℝ) :
    SatisfiesInterfaceJump sL sV sSharp ΔpSigma ΔT =
      (relMassFlux sV.ρ sV.u sSharp = relMassFlux sL.ρ sL.u sSharp ∧
        relMassFlux sL.ρ sL.u sSharp * (sV.u - sL.u) + (sV.p - sL.p) = ΔpSigma ∧
        relMassFlux sL.ρ sL.u sSharp * (sV.e - sL.e) + (sV.u * sV.p - sL.u * sL.p) +
          (sV.q - sL.q) = sSharp * ΔpSigma ∧
        relMassFlux sL.ρ sL.u sSharp * (sV.j - sL.j) + (sV.T - sL.T) = ΔT) := rfl

@[grind =]
theorem satisfiesInterfaceJump_iff (sL sV : NormalFluidState) (sSharp ΔpSigma ΔT : ℝ) :
    SatisfiesInterfaceJump sL sV sSharp ΔpSigma ΔT ↔
      relMassFlux sV.ρ sV.u sSharp = relMassFlux sL.ρ sL.u sSharp ∧
        relMassFlux sL.ρ sL.u sSharp * (sV.u - sL.u) + (sV.p - sL.p) = ΔpSigma ∧
        relMassFlux sL.ρ sL.u sSharp * (sV.e - sL.e) + (sV.u * sV.p - sL.u * sL.p) +
          (sV.q - sL.q) = sSharp * ΔpSigma ∧
        relMassFlux sL.ρ sL.u sSharp * (sV.j - sL.j) + (sV.T - sL.T) = ΔT := Iff.rfl

private theorem forall_fin_four {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Equivalence between `SatisfiesInterfaceJump` and the conservative pillbox Rankine–Hugoniot
system $-s^\# (\mathbf{Q}_v - \mathbf{Q}_l) + (\mathbf{F}_v - \mathbf{F}_l) =
\mathbf{S}_\Gamma$. -/
theorem satisfiesInterfaceJump_iff_pillboxRH (sL sV : NormalFluidState)
    (sSharp ΔpSigma ΔT : ℝ) :
    SatisfiesInterfaceJump sL sV sSharp ΔpSigma ΔT ↔
      -sSharp • (sV.conservedVec - sL.conservedVec) + (sV.normalFlux - sL.normalFlux) =
        interfaceSourceVec sSharp ΔpSigma ΔT := by
  rw [satisfiesInterfaceJump_iff, funext_iff, forall_fin_four]
  simp only [relMassFlux_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    NormalFluidState.conservedVec_def, NormalFluidState.normalFlux_def, interfaceSourceVec_def]
  constructor
  · rintro ⟨hm, hu, he, hj⟩
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · linear_combination hu + sV.u * hm
    · linear_combination he + sV.e * hm
    · linear_combination hj + sV.j * hm
  · rintro ⟨h0, h1, h2, h3⟩
    have hm : sV.ρ * (sV.u - sSharp) = sL.ρ * (sL.u - sSharp) := by linarith
    refine ⟨hm, ?_, ?_, ?_⟩
    · linear_combination h1 - sV.u * hm
    · linear_combination h2 - sV.e * hm
    · linear_combination h3 - sV.j * hm

/-- Exact enthalpy-heat jump identity across a phase interface satisfying `SatisfiesInterfaceJump`:
$\dot{m} (h_v - h_l) + (q_v - q_l) = -\dot{m} \llbracket \tfrac{1}{2}(u - s^\#)^2 +
\tfrac{1}{2}\alpha^2 j^2 \rrbracket$. -/
theorem enthalpyHeatJump_eq_neg_kineticThermalJump {sL sV : NormalFluidState}
    {sSharp ΔpSigma ΔT α εL εV hL hV : ℝ}
    (hjump : SatisfiesInterfaceJump sL sV sSharp ΔpSigma ΔT)
    (hρL : sL.ρ ≠ 0) (hρV : sV.ρ ≠ 0)
    (heL : sL.e = εL + (1 / 2) * sL.u ^ 2 + (1 / 2) * α ^ 2 * sL.j ^ 2)
    (heV : sV.e = εV + (1 / 2) * sV.u ^ 2 + (1 / 2) * α ^ 2 * sV.j ^ 2)
    (hhL : hL = εL + sL.p / sL.ρ) (hhV : hV = εV + sV.p / sV.ρ) :
    relMassFlux sL.ρ sL.u sSharp * (hV - hL) + (sV.q - sL.q) =
      -(relMassFlux sL.ρ sL.u sSharp) *
        (((1 / 2) * (sV.u - sSharp) ^ 2 + (1 / 2) * α ^ 2 * sV.j ^ 2) -
          ((1 / 2) * (sL.u - sSharp) ^ 2 + (1 / 2) * α ^ 2 * sL.j ^ 2)) := by
  rcases hjump with ⟨hm, hu, he, _⟩
  simp only [relMassFlux_def] at hm hu he ⊢
  have hpv : sL.ρ * (sL.u - sSharp) * (sV.p / sV.ρ) = (sV.u - sSharp) * sV.p := by
    rw [← hm]; field_simp
  have hpl : sL.ρ * (sL.u - sSharp) * (sL.p / sL.ρ) = (sL.u - sSharp) * sL.p := by
    field_simp
  have hΔp : sV.p - sL.p = ΔpSigma - sL.ρ * (sL.u - sSharp) * (sV.u - sL.u) := by linarith
  have hε : sL.ρ * (sL.u - sSharp) * (εV - εL) =
      sL.ρ * (sL.u - sSharp) * (sV.e - sL.e) -
        sL.ρ * (sL.u - sSharp) *
          (((1 / 2) * sV.u ^ 2 + (1 / 2) * α ^ 2 * sV.j ^ 2) -
            ((1 / 2) * sL.u ^ 2 + (1 / 2) * α ^ 2 * sL.j ^ 2)) := by
    rw [heL, heV]; ring
  calc
    sL.ρ * (sL.u - sSharp) * (hV - hL) + (sV.q - sL.q)
        = sL.ρ * (sL.u - sSharp) * (εV - εL) +
            sL.ρ * (sL.u - sSharp) * (sV.p / sV.ρ) -
            sL.ρ * (sL.u - sSharp) * (sL.p / sL.ρ) + (sV.q - sL.q) := by
          rw [hhL, hhV]; ring
    _ = sL.ρ * (sL.u - sSharp) * (sV.e - sL.e) + (sV.u * sV.p - sL.u * sL.p) + (sV.q - sL.q) -
          sSharp * (sV.p - sL.p) -
          sL.ρ * (sL.u - sSharp) *
            (((1 / 2) * sV.u ^ 2 + (1 / 2) * α ^ 2 * sV.j ^ 2) -
              ((1 / 2) * sL.u ^ 2 + (1 / 2) * α ^ 2 * sL.j ^ 2)) := by
          rw [hpv, hpl, hε]; ring
    _ = sSharp * ΔpSigma - sSharp * (ΔpSigma - sL.ρ * (sL.u - sSharp) * (sV.u - sL.u)) -
          sL.ρ * (sL.u - sSharp) *
            (((1 / 2) * sV.u ^ 2 + (1 / 2) * α ^ 2 * sV.j ^ 2) -
              ((1 / 2) * sL.u ^ 2 + (1 / 2) * α ^ 2 * sL.j ^ 2)) := by
          rw [he, hΔp]
    _ = -(sL.ρ * (sL.u - sSharp)) *
          (((1 / 2) * (sV.u - sSharp) ^ 2 + (1 / 2) * α ^ 2 * sV.j ^ 2) -
            ((1 / 2) * (sL.u - sSharp) ^ 2 + (1 / 2) * α ^ 2 * sL.j ^ 2)) := by
          ring

/-- Concrete non-degenerate evaporating liquid state for jump-condition validation. -/
@[expose]
noncomputable def sampleEvaporatingLiquid : NormalFluidState :=
  { ρ := 500, u := 1001 / 1000, p := 1, e := 1, j := 1 / 10, T := 2, q := 1 }

/-- Concrete non-degenerate vapor state matching `sampleEvaporatingLiquid` at a curved
evaporating interface (`sSharp = 1`, `ΔpSigma = 1/10`, `ΔT = -9/20`). -/
@[expose]
noncomputable def sampleEvaporatingVapor : NormalFluidState :=
  { ρ := 5
    u := 11 / 10
    p := 2101 / 2000
    e := 2
    j := 1 / 5
    T := 3 / 2
    q := 8909 / 20000 }

/-- The concrete liquid–vapor pair `(sampleEvaporatingLiquid, sampleEvaporatingVapor)` satisfies
the interfacial Rankine–Hugoniot jump conditions with Young–Laplace pressure jump
`youngLaplaceJump (1 / 20) 1`. -/
theorem satisfiesInterfaceJump_sampleEvaporating :
    SatisfiesInterfaceJump sampleEvaporatingLiquid sampleEvaporatingVapor
      1 (youngLaplaceJump (1 / 20) 1) (-9 / 20) := by
  simp only [satisfiesInterfaceJump_iff, relMassFlux_def, youngLaplaceJump_def,
    sampleEvaporatingLiquid, sampleEvaporatingVapor]
  norm_num

/-! ### Section 2.2: Interfacial Entropy Production & Onsager Phenomenological Relations -/

/-- Interfacial entropy production rate $\chi^\Gamma = \dot{m} \llbracket \chi \rrbracket +
\llbracket q / T \rrbracket$. -/
@[expose]
noncomputable def interfaceEntropyProd (mDot χL χV qL qV TL TV : ℝ) : ℝ :=
  mDot * (χV - χL) + (qV / TV - qL / TL)

/-- Definitional equality for `interfaceEntropyProd`. -/
theorem interfaceEntropyProd_def (mDot χL χV qL qV TL TV : ℝ) :
    interfaceEntropyProd mDot χL χV qL qV TL TV = mDot * (χV - χL) + (qV / TV - qL / TL) := rfl

/-- Mass-transfer thermodynamic force $\llbracket (-g + h_v) / T \rrbracket$. -/
@[expose]
noncomputable def massThermoForce (gL gV hV TL TV : ℝ) : ℝ :=
  (-gV + hV) / TV - (-gL + hV) / TL

/-- Definitional equality for `massThermoForce`. -/
theorem massThermoForce_def (gL gV hV TL TV : ℝ) :
    massThermoForce gL gV hV TL TV = (-gV + hV) / TV - (-gL + hV) / TL := rfl

/-- Heat-transfer thermodynamic force $\llbracket 1 / T \rrbracket = 1 / T_v - 1 / T_l$. -/
@[expose]
noncomputable def heatThermoForce (TL TV : ℝ) : ℝ := 1 / TV - 1 / TL

/-- Definitional equality for `heatThermoForce`. -/
theorem heatThermoForce_def (TL TV : ℝ) : heatThermoForce TL TV = 1 / TV - 1 / TL := rfl

/-- Rewritten interfacial entropy production rate
$\dot{m} \llbracket (-g + h_v) / T \rrbracket + q_v \llbracket 1 / T \rrbracket$. -/
@[expose]
noncomputable def rewrittenEntropyProd (mDot qV gL gV hV TL TV : ℝ) : ℝ :=
  mDot * massThermoForce gL gV hV TL TV + qV * heatThermoForce TL TV

/-- Definitional equality for `rewrittenEntropyProd`. -/
theorem rewrittenEntropyProd_def (mDot qV gL gV hV TL TV : ℝ) :
    rewrittenEntropyProd mDot qV gL gV hV TL TV =
      mDot * massThermoForce gL gV hV TL TV + qV * heatThermoForce TL TV := rfl

/-- Exact algebraic discrepancy between `interfaceEntropyProd` and `rewrittenEntropyProd` under
the Gibbs relation $g = h - T \chi$: it equals $(\dot{m}(h_v - h_l) + (q_v - q_l)) / T_l$. -/
theorem interfaceEntropyProd_sub_rewrittenEntropyProd
    {mDot χL χV qL qV gL gV hL hV TL TV : ℝ}
    (hgL : gL = hL - TL * χL) (hgV : gV = hV - TV * χV)
    (hTL : TL ≠ 0) (hTV : TV ≠ 0) :
    interfaceEntropyProd mDot χL χV qL qV TL TV -
        rewrittenEntropyProd mDot qV gL gV hV TL TV =
      (mDot * (hV - hL) + (qV - qL)) / TL := by
  simp only [interfaceEntropyProd_def, rewrittenEntropyProd_def, massThermoForce_def,
    heatThermoForce_def, hgL, hgV]
  field_simp
  ring

/-- When the enthalpy-heat jump balance $\dot{m}(h_v - h_l) + (q_v - q_l) = 0$ holds,
`interfaceEntropyProd` and `rewrittenEntropyProd` coincide identically. -/
theorem interfaceEntropyProd_eq_rewrittenEntropyProd_of_enthalpyBalance
    {mDot χL χV qL qV gL gV hL hV TL TV : ℝ}
    (hgL : gL = hL - TL * χL) (hgV : gV = hV - TV * χV)
    (hTL : TL ≠ 0) (hTV : TV ≠ 0)
    (hbal : mDot * (hV - hL) + (qV - qL) = 0) :
    interfaceEntropyProd mDot χL χV qL qV TL TV =
      rewrittenEntropyProd mDot qV gL gV hV TL TV := by
  have hsub := interfaceEntropyProd_sub_rewrittenEntropyProd (mDot := mDot)
    (qL := qL) (qV := qV) hgL hgV hTL hTV
  rw [hbal, zero_div] at hsub
  linarith

/-- Onsager phenomenological relation for the interfacial mass flux
$\dot{m} = L_{mm} X_m + L_{em} X_e$. -/
@[expose]
def onsagerMassFlux (Lmm Lem Xm Xe : ℝ) : ℝ := Lmm * Xm + Lem * Xe

/-- Definitional equality for `onsagerMassFlux`. -/
theorem onsagerMassFlux_def (Lmm Lem Xm Xe : ℝ) :
    onsagerMassFlux Lmm Lem Xm Xe = Lmm * Xm + Lem * Xe := rfl

/-- Onsager phenomenological relation for the vapor-side interfacial heat flux
$q_v = L_{me} X_m + L_{ee} X_e$. -/
@[expose]
def onsagerHeatFlux (Lme Lee Xm Xe : ℝ) : ℝ := Lme * Xm + Lee * Xe

/-- Definitional equality for `onsagerHeatFlux`. -/
theorem onsagerHeatFlux_def (Lme Lee Xm Xe : ℝ) :
    onsagerHeatFlux Lme Lee Xm Xe = Lme * Xm + Lee * Xe := rfl

/-- Under Onsager reciprocity $L_{em} = L_{me}$, the entropy production rate expands as the
symmetric quadratic form $L_{mm} X_m^2 + 2 L_{me} X_m X_e + L_{ee} X_e^2$. -/
theorem onsagerEntropyQuadratic_eq (Lmm Lme Lee Xm Xe : ℝ) :
    onsagerMassFlux Lmm Lme Xm Xe * Xm + onsagerHeatFlux Lme Lee Xm Xe * Xe =
      Lmm * Xm ^ 2 + 2 * Lme * Xm * Xe + Lee * Xe ^ 2 := by
  simp only [onsagerMassFlux_def, onsagerHeatFlux_def]
  ring

/-- Sylvester criterion for a symmetric $2 \times 2$ Onsager matrix: non-negativity of the
entropy production quadratic form holds for all thermodynamic forces $(X_m, X_e)$ if and only if
$L_{mm} \ge 0$, $L_{ee} \ge 0$, and $L_{me}^2 \le L_{mm} L_{ee}$. -/
theorem onsagerEntropyNonneg_iff (Lmm Lme Lee : ℝ) :
    (∀ Xm Xe : ℝ, 0 ≤ onsagerMassFlux Lmm Lme Xm Xe * Xm +
        onsagerHeatFlux Lme Lee Xm Xe * Xe) ↔
      0 ≤ Lmm ∧ 0 ≤ Lee ∧ Lme ^ 2 ≤ Lmm * Lee := by
  simp_rw [onsagerEntropyQuadratic_eq]
  constructor
  · intro h
    have hLmm : 0 ≤ Lmm := by simpa using h 1 0
    have hLee : 0 ≤ Lee := by simpa using h 0 1
    refine ⟨hLmm, hLee, ?_⟩
    rcases eq_or_lt_of_le hLmm with rfl | hLmm_pos
    · have hLme : Lme = 0 := by
        by_contra hne
        have hbad := h (-(Lee + 1) / (2 * Lme)) 1
        have hcalc : (0 : ℝ) * (-(Lee + 1) / (2 * Lme)) ^ 2 +
            2 * Lme * (-(Lee + 1) / (2 * Lme)) * 1 + Lee * 1 ^ 2 = -1 := by
          field_simp; ring
        linarith
      simp [hLme]
    · have hdet := h (-Lme) Lmm
      have hid : Lmm * (-Lme) ^ 2 + 2 * Lme * (-Lme) * Lmm + Lee * Lmm ^ 2 =
          Lmm * (Lmm * Lee - Lme ^ 2) := by ring
      rw [hid] at hdet
      have hsub : 0 ≤ Lmm * Lee - Lme ^ 2 := nonneg_of_mul_nonneg_right hdet hLmm_pos
      linarith
  · rintro ⟨hLmm, hLee, hdet⟩ Xm Xe
    rcases eq_or_lt_of_le hLmm with rfl | hLmm_pos
    · have hLme_sq : Lme ^ 2 ≤ 0 := by linarith
      have hLme : Lme = 0 := sq_eq_zero_iff.mp (le_antisymm hLme_sq (sq_nonneg Lme))
      simp only [hLme, zero_mul, mul_zero, zero_add]
      positivity
    · have hid : Lmm * (Lmm * Xm ^ 2 + 2 * Lme * Xm * Xe + Lee * Xe ^ 2) =
          (Lmm * Xm + Lme * Xe) ^ 2 + (Lmm * Lee - Lme ^ 2) * Xe ^ 2 := by ring
      have hrhs : 0 ≤ Lmm * (Lmm * Xm ^ 2 + 2 * Lme * Xm * Xe + Lee * Xe ^ 2) := by
        rw [hid]
        have h1 : 0 ≤ (Lmm * Xm + Lme * Xe) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (Lmm * Lee - Lme ^ 2) * Xe ^ 2 :=
          mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg Xe)
        linarith
      exact nonneg_of_mul_nonneg_right hrhs hLmm_pos

/-- Strict Second-Law positivity for a positive definite symmetric $2 \times 2$ Onsager matrix:
when $L_{mm} > 0$ and $L_{me}^2 < L_{mm} L_{ee}$, any nonzero force $(X_m, X_e) \ne (0, 0)$
produces strictly positive interfacial entropy. -/
theorem onsagerEntropy_pos_of_posDef {Lmm Lme Lee Xm Xe : ℝ}
    (hLmm : 0 < Lmm) (hdet : Lme ^ 2 < Lmm * Lee) (hX : (Xm, Xe) ≠ (0, 0)) :
    0 < onsagerMassFlux Lmm Lme Xm Xe * Xm + onsagerHeatFlux Lme Lee Xm Xe * Xe := by
  rw [onsagerEntropyQuadratic_eq]
  have hid : Lmm * (Lmm * Xm ^ 2 + 2 * Lme * Xm * Xe + Lee * Xe ^ 2) =
      (Lmm * Xm + Lme * Xe) ^ 2 + (Lmm * Lee - Lme ^ 2) * Xe ^ 2 := by ring
  have hmul : 0 < Lmm * (Lmm * Xm ^ 2 + 2 * Lme * Xm * Xe + Lee * Xe ^ 2) := by
    rw [hid]
    by_cases hXe : Xe = 0
    · have hXm : Xm ≠ 0 := fun h ↦ hX (Prod.ext h hXe)
      have hsq : 0 < (Lmm * Xm + Lme * Xe) ^ 2 := by
        rw [hXe, mul_zero, add_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero hLmm.ne' hXm)
      simp only [hXe, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      simpa only [hXe, mul_zero, add_zero] using hsq
    · have h1 : 0 ≤ (Lmm * Xm + Lme * Xe) ^ 2 := sq_nonneg _
      have h2 : 0 < (Lmm * Lee - Lme ^ 2) * Xe ^ 2 :=
        mul_pos (sub_pos.mpr hdet) (sq_pos_of_ne_zero hXe)
      linarith
  exact pos_of_mul_pos_right hmul hLmm.le

end Papers.arxiv_2403_01847
