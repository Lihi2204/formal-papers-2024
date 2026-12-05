module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. J. J. Heuts, M. C. F. Donkers, "A
   Modelling Framework for Energy-Management and Eco-Driving Problems using Convex Relaxations",
   arXiv:2405.00447 (v1), https://arxiv.org/abs/2405.00447v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian
public import Papers.arxiv_2405_00447.ConstraintQualification
public import Papers.arxiv_2405_00447.ExactRelaxation
public import Papers.arxiv_2405_00447.SecondOrderCone

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Port-Hamiltonian Energy-Management Example

This module formalizes, under standard Lean axioms, Example 3 of
`arXiv:2405.00447v1` (port-Hamiltonian energy-management modelling, energy balance, power-node
interconnection, discrete telescoping, and SOCP-representable convex relaxation):

1. **Continuous-time port-Hamiltonian energy and passivity**: quadratic Hamiltonian
   `phEnergy Q x = (1 / 2) * (x ⬝ᵥ Q *ᵥ x)`, energy change `phEnergyChange Q x₀ xK`, exact
   integral energy-dissipation balance and Willems passivity for both linear
   (`IsLinearPortHamiltonian`) and state-dependent (`J(x), b(x)`) port-Hamiltonian systems,
   skew-symmetric power-conserving interconnection, and dc-dc converter power-balance decomposition.
2. **Discrete-time telescoping and convexity boundary**: stagewise Hamiltonian differences
   `phStageEnergyDiff` telescope across `Fin K` to `phEnergyChange Q (x 0) (x (Fin.last K))`, but
   the stage difference `(1/2) x_{k+1}ᵀ Q x_{k+1} - (1/2) x_kᵀ Q x_k - y_k` fails convexity
   whenever `Q` has a positive quadratic direction (`phStageEnergyDiff_not_convexOn`), whereas the
   fixed-initial convex epigraph `phTerminalConverter` is globally convex for `Q.PosSemidef`.
3. **Canonical SOCP-representable Port-Hamiltonian OCP (`phTerminalSOCOCP`)**: two-converter
   discretized linear port-Hamiltonian power network combining a PSD quadratic Hamiltonian
   converter (`SOCConverterRep.ofQuadPosSemidef`) and a positive-branch hyperbolic converter
   (`SOCConverterRep.ofHyperbolicConverter`), verifying `ReqConvex`, `ReqStrictDecOutput`,
   `ReqNonnegCostAndGain`, `ReqNoSelfLoop`, `ReqFullRowRank`, `IsSOCRepresentableConverter`,
   unconditional relaxation exactness `pCR = pNC`, and a concrete `Fin 2` nonconvex-feasible
   witness `phTerminalSampleTraj`.

## Main declarations

- `Papers.arxiv_2405_00447.phEnergy`, `Papers.arxiv_2405_00447.phEnergyChange`,
  `Papers.arxiv_2405_00447.phContinuous_energy_balance`,
  `Papers.arxiv_2405_00447.phStateDep_energy_balance`,
  `Papers.arxiv_2405_00447.phInterconnect_passivity`,
  `Papers.arxiv_2405_00447.phDcdc_power_conservation_iff`.
- `Papers.arxiv_2405_00447.phStageEnergyDiff`,
  `Papers.arxiv_2405_00447.phStageEnergyDiff_sum_eq_energyChange`,
  `Papers.arxiv_2405_00447.phStageEnergyDiff_not_convexOn`,
  `Papers.arxiv_2405_00447.phTerminalConverter`,
  `Papers.arxiv_2405_00447.convexOn_phTerminalConverter`.
- `Papers.arxiv_2405_00447.phNx`, `Papers.arxiv_2405_00447.phNu`,
  `Papers.arxiv_2405_00447.phTerminalSOCOCP`,
  `Papers.arxiv_2405_00447.phTerminalSOCOCP_reqs_and_exact`,
  `Papers.arxiv_2405_00447.phTerminalSampleTraj`,
  `Papers.arxiv_2405_00447.phTerminalSampleTraj_mem_nonconvexFeasibleSet`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.00447v1`), Example 3
(`\label{exmp:pH}`, lines 186–234).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Matrix MeasureTheory intervalIntegral
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2405_00447

section PHContinuous

/-- Quadratic internal energy (Hamiltonian) $\mathcal{H}(x) = \tfrac{1}{2} x^\top Q x$. -/
noncomputable def phEnergy {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ Q *ᵥ x)

theorem phEnergy_def {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (x : n → ℝ) :
    phEnergy Q x = (1 / 2 : ℝ) * (x ⬝ᵥ Q *ᵥ x) := rfl

@[simp, grind =] theorem phEnergy_apply {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (x : n → ℝ) :
    phEnergy Q x = (1 / 2 : ℝ) * (x ⬝ᵥ Q *ᵥ x) := rfl

/-- Stored energy change $\Delta\mathcal{H} = \mathcal{H}(x_K) - \mathcal{H}(x_0)$. -/
noncomputable def phEnergyChange {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (x₀ xK : n → ℝ) : ℝ :=
  phEnergy Q xK - phEnergy Q x₀

theorem phEnergyChange_def {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (x₀ xK : n → ℝ) :
    phEnergyChange Q x₀ xK = phEnergy Q xK - phEnergy Q x₀ := rfl

@[simp, grind =] theorem phEnergyChange_apply {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    (x₀ xK : n → ℝ) : phEnergyChange Q x₀ xK = phEnergy Q xK - phEnergy Q x₀ := rfl

/-- Exact energy-dissipation balance and Willems passivity for a linear port-Hamiltonian system
`(J, R, Q)` with quadratic Hamiltonian `phEnergy Q`:
`ΔH = ∫ yᵀ u - ∫ (Qx)ᵀ R (Qx) ≤ ∫ yᵀ u`. -/
theorem phContinuous_energy_balance {m n : Type*} [Fintype m] [Fintype n]
    {J R Q : Matrix n n ℝ} {B : Matrix n m ℝ} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hLPH : Dynamics.IsLinearPortHamiltonian J R Q)
    (htraj : Dynamics.IsPortHamiltonianTrajectoryOn J R B (fun z ↦ Q *ᵥ z) x u (Set.Icc t₀ t₁))
    (hsup : IntervalIntegrable (fun t ↦ Dynamics.phOutput B (fun z ↦ Q *ᵥ z) (x t) ⬝ᵥ u t)
      volume t₀ t₁)
    (hdiss : IntervalIntegrable (fun t ↦ (Q *ᵥ x t) ⬝ᵥ R *ᵥ (Q *ᵥ x t)) volume t₀ t₁) :
    phEnergyChange Q (x t₀) (x t₁) =
        (∫ t in t₀..t₁, Dynamics.phOutput B (fun z ↦ Q *ᵥ z) (x t) ⬝ᵥ u t) -
          ∫ t in t₀..t₁, (Q *ᵥ x t) ⬝ᵥ R *ᵥ (Q *ᵥ x t) ∧
      phEnergyChange Q (x t₀) (x t₁) ≤
        ∫ t in t₀..t₁, Dynamics.phOutput B (fun z ↦ Q *ᵥ z) (x t) ⬝ᵥ u t := by
  have hPH := hLPH.isPortHamiltonian
  refine ⟨Dynamics.H_sub_H_eq_integral_supply_sub_dissipation hPH
      (by rwa [Set.uIcc_of_le ht]) hsup hdiss,
    Dynamics.H_sub_H_le_integral_supply ht hPH htraj hsup hdiss⟩

/-- Exact energy balance for a lossless (`R = 0`) state-dependent port-Hamiltonian system
`ẋ = J(x) ∇H(x) + b(x) u`, `y = b(x)ᵀ ∇H(x)` with skew-symmetric `J(x)`:
`H(x t₁) - H(x t₀) = ∫ t in t₀..t₁, y(t) ⬝ᵥ u(t)`. -/
theorem phStateDep_energy_balance {m n : Type*} [Fintype m] [Fintype n]
    {J : (n → ℝ) → Matrix n n ℝ} {b : (n → ℝ) → Matrix n m ℝ}
    {H : (n → ℝ) → ℝ} {gradH : (n → ℝ) → (n → ℝ)} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hJ : ∀ z, (J z)ᵀ = -J z)
    (hH : ∀ z, HasFDerivAt H (Dynamics.dotProductCLM (gradH z)) z)
    (htraj : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt x (J (x t) *ᵥ gradH (x t) + b (x t) *ᵥ u t) t)
    (hsup : IntervalIntegrable
      (fun t ↦ Dynamics.phOutput (b (x t)) gradH (x t) ⬝ᵥ u t) volume t₀ t₁) :
    H (x t₁) - H (x t₀) =
      ∫ t in t₀..t₁, Dynamics.phOutput (b (x t)) gradH (x t) ⬝ᵥ u t := by
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁,
      HasDerivAt (fun τ ↦ H (x τ)) (Dynamics.phOutput (b (x t)) gradH (x t) ⬝ᵥ u t) t := by
    intro t ht'
    rw [Set.uIcc_of_le ht] at ht'
    have hbal := Dynamics.dotProduct_gradH_phVectorField (R := (0 : Matrix n n ℝ)) (hJ (x t))
      (b (x t)) gradH (x t) (u t)
    simp only [Dynamics.phVectorField_def, sub_zero, zero_mulVec, dotProduct_zero, sub_zero] at hbal
    rw [← hbal]
    exact Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM (htraj t ht') (hH (x t))
  exact (integral_eq_sub_of_hasDerivAt hderiv hsup).symm

/-- Skew-symmetric power-conserving interconnection of two port-Hamiltonian subsystems yields a
composite port-Hamiltonian system with zero net coupling power. -/
theorem phInterconnect_passivity {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {J₁ R₁ : Matrix n₁ n₁ ℝ} {J₂ R₂ : Matrix n₂ n₂ ℝ}
    {H₁ : (n₁ → ℝ) → ℝ} {gradH₁ : (n₁ → ℝ) → (n₁ → ℝ)}
    {H₂ : (n₂ → ℝ) → ℝ} {gradH₂ : (n₂ → ℝ) → (n₂ → ℝ)}
    (K : Matrix n₁ n₂ ℝ) (h1 : Dynamics.IsPortHamiltonian J₁ R₁ H₁ gradH₁)
    (h2 : Dynamics.IsPortHamiltonian J₂ R₂ H₂ gradH₂) :
    Dynamics.IsPortHamiltonian (fromBlocks J₁ K (-Kᵀ) J₂) (fromBlocks R₁ 0 0 R₂)
        (fun x ↦ H₁ (x ∘ Sum.inl) + H₂ (x ∘ Sum.inr))
        (fun x ↦ Sum.elim (gradH₁ (x ∘ Sum.inl)) (gradH₂ (x ∘ Sum.inr))) ∧
      ∀ (v₁ : n₁ → ℝ) (v₂ : n₂ → ℝ),
        Sum.elim v₁ v₂ ⬝ᵥ
          (fromBlocks (0 : Matrix n₁ n₁ ℝ) K (-Kᵀ) (0 : Matrix n₂ n₂ ℝ)) *ᵥ
            Sum.elim v₁ v₂ = 0 :=
  ⟨Dynamics.isPortHamiltonian_interconnect K h1 h2,
    Dynamics.interconnect_coupling_power_eq_zero K⟩

/-- Power-conservation decomposition of an ideal dc-dc converter:
`y_1 ⬝ᵥ u_1 + y_2 ⬝ᵥ u_2 = 0` holds iff there exist port powers `p_1, p_2` satisfying
`p_1 = y_1 ⬝ᵥ u_1`, `p_2 = y_2 ⬝ᵥ u_2`, and the conservative node balance `p_1 + p_2 = 0`. -/
theorem phDcdc_power_conservation_iff {p₁ p₂ : Type*} [Fintype p₁] [Fintype p₂]
    (u₁ y₁ : p₁ → ℝ) (u₂ y₂ : p₂ → ℝ) :
    y₁ ⬝ᵥ u₁ + y₂ ⬝ᵥ u₂ = 0 ↔
      ∃ P₁ P₂ : ℝ, P₁ = y₁ ⬝ᵥ u₁ ∧ P₂ = y₂ ⬝ᵥ u₂ ∧ P₁ + P₂ = 0 :=
  ⟨fun h ↦ ⟨y₁ ⬝ᵥ u₁, y₂ ⬝ᵥ u₂, rfl, rfl, h⟩, fun ⟨_, _, h1, h2, hsum⟩ ↦ by linarith⟩

end PHContinuous

section PHDiscrete

/-- Stagewise discrete Hamiltonian difference converter
`phStageEnergyDiff Q x_k x_{k+1} y = (1/2) x_{k+1}ᵀ Q x_{k+1} - (1/2) x_kᵀ Q x_k - y`. -/
noncomputable def phStageEnergyDiff {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    (x_k x_next : n → ℝ) (y : ℝ) : ℝ :=
  phEnergy Q x_next - phEnergy Q x_k - y

theorem phStageEnergyDiff_def {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    (x_k x_next : n → ℝ) (y : ℝ) :
    phStageEnergyDiff Q x_k x_next y = phEnergy Q x_next - phEnergy Q x_k - y := rfl

@[simp, grind =] theorem phStageEnergyDiff_apply {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    (x_k x_next : n → ℝ) (y : ℝ) :
    phStageEnergyDiff Q x_k x_next y = phEnergy Q x_next - phEnergy Q x_k - y := rfl

/-- Exact discrete telescoping of stagewise port-Hamiltonian energy differences across horizon `K`:
if `phStageEnergyDiff Q (x k.castSucc) (x k.succ) (y k) = 0` for all `k : Fin K`, then
`∑ k : Fin K, y k = phEnergyChange Q (x 0) (x (Fin.last K))`. -/
theorem phStageEnergyDiff_sum_eq_energyChange {n : Type*} [Fintype n] {K : ℕ}
    (Q : Matrix n n ℝ) (x : Fin (K + 1) → n → ℝ) (y : Fin K → ℝ)
    (h : ∀ k : Fin K, phStageEnergyDiff Q (x k.castSucc) (x k.succ) (y k) = 0) :
    (∑ k : Fin K, y k) = phEnergyChange Q (x 0) (x (Fin.last K)) := by
  have hy : (∑ k : Fin K, y k) =
      ∑ k : Fin K, (phEnergy Q (x k.succ) - phEnergy Q (x k.castSucc)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hk := h k; rw [phStageEnergyDiff_apply] at hk; linarith
  rw [hy, phEnergyChange_apply]
  suffices htel : ∀ {N : ℕ} (f : Fin (N + 1) → ℝ),
      (∑ k : Fin N, (f k.succ - f k.castSucc)) = f (Fin.last N) - f 0 from
    htel (fun i ↦ phEnergy Q (x i))
  intro N
  induction N with
  | zero => intro f; simp
  | succ N ih =>
    intro f
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i ↦ f i.castSucc)
    have hsucc_last : (Fin.last N).succ = Fin.last (N + 1) := rfl
    have hzero : (0 : Fin (N + 1)).castSucc = (0 : Fin (N + 2)) := rfl
    have hcast_eq :
        ∀ k : Fin N, (k.succ : Fin (N + 1)).castSucc = (k.castSucc : Fin (N + 1)).succ :=
      fun _ ↦ rfl
    simp_rw [hcast_eq] at hprev
    rw [hzero] at hprev
    rw [hprev, hsucc_last]
    ring

/-- The stagewise energy-difference converter `(x_k, x_{k+1}, y) ↦ H(x_{k+1}) - H(x_k) - y` is
not convex on `Set.univ` whenever `Q` has a strictly positive quadratic direction `0 < v ⬝ᵥ Q *ᵥ v`
(because `-H(x_k)` is strictly concave along `v`). -/
theorem phStageEnergyDiff_not_convexOn {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hv : ∃ v : n → ℝ, 0 < v ⬝ᵥ Q *ᵥ v) :
    ¬ ConvexOn ℝ Set.univ
        (fun z : (n → ℝ) × (n → ℝ) × ℝ ↦ phStageEnergyDiff Q z.1 z.2.1 z.2.2) := by
  rcases hv with ⟨v, hv⟩
  intro hconv
  have hmid := hconv.2 (mem_univ (v, (0 : n → ℝ), (0 : ℝ)))
    (mem_univ (-v, (0 : n → ℝ), (0 : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • (v, (0 : n → ℝ), (0 : ℝ)) +
      (1 / 2 : ℝ) • (-v, (0 : n → ℝ), (0 : ℝ)) = ((0 : n → ℝ), (0 : n → ℝ), (0 : ℝ)) := by
    ext i <;> simp [smul_eq_mul]
  rw [hcomb] at hmid
  simp only [phStageEnergyDiff_apply, phEnergy_apply, mulVec_zero, dotProduct_zero, mul_zero,
    sub_zero, zero_sub, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, smul_eq_mul] at hmid
  linarith

/-- Fixed-initial terminal Hamiltonian epigraph converter
`phTerminalConverter Q x₀ x y = (1/2) xᵀ Q x - (1/2) x₀ᵀ Q x₀ - y`. -/
noncomputable def phTerminalConverter {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (x₀ x : Fin d → ℝ) (y : ℝ) : ℝ :=
  phEnergy Q x - phEnergy Q x₀ - y

theorem phTerminalConverter_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (x₀ x : Fin d → ℝ) (y : ℝ) :
    phTerminalConverter Q x₀ x y = phEnergy Q x - phEnergy Q x₀ - y := rfl

@[simp, grind =] theorem phTerminalConverter_apply {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (x₀ x : Fin d → ℝ) (y : ℝ) :
    phTerminalConverter Q x₀ x y = phEnergy Q x - phEnergy Q x₀ - y := rfl

/-- Global convexity of `phTerminalConverter Q x₀` on `(Fin d → ℝ) × ℝ` whenever `Q.PosSemidef`. -/
theorem convexOn_phTerminalConverter {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef)
    (x₀ : Fin d → ℝ) :
    ConvexOn ℝ Set.univ (fun z : (Fin d → ℝ) × ℝ ↦ phTerminalConverter Q x₀ z.1 z.2) := by
  have hq := convexOn_quadConstraintFun_of_posSemidef hQ (0 : Fin d → ℝ) (-phEnergy Q x₀)
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hle := hq.2 (mem_univ z₁.1) (mem_univ z₂.1) ha hb hab
  simp only [quadConstraintFun_apply, zero_dotProduct, add_zero, smul_eq_mul,
    phEnergy_apply] at hle
  simp only [phTerminalConverter_apply, phEnergy_apply, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hconst : (a + b) * ((1 / 2 : ℝ) * (x₀ ⬝ᵥ Q *ᵥ x₀)) = (1 / 2 : ℝ) * (x₀ ⬝ᵥ Q *ᵥ x₀) := by
    rw [hab, one_mul]
  linarith

end PHDiscrete

section PHTerminalSOCOCP

/-- Subsystem state dimensions `![2, 0]` for the discretized port-Hamiltonian SOCP benchmark
(`0 = PH storage buffer`, `1 = ideal hyperbolic power-ratio converter`). -/
abbrev phNx : Fin 2 → ℕ
  | 0 => 2
  | 1 => 0

/-- Subsystem input dimensions `![1, 1]` for the discretized port-Hamiltonian SOCP benchmark. -/
abbrev phNu : Fin 2 → ℕ := fun _ ↦ 1

/-- Diagonal quadratic Hessian `diag(q₀, q₁, r_u, 0)` on the stacked `(x, u, y) ∈ ℝ⁴` vector
of the port-Hamiltonian storage subsystem. -/
noncomputable def phQuadMat (q₀ q₁ r_u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![q₀, q₁, r_u, 0]

/-- Linear coefficient vector `![0, 0, α_u, -1]` on the stacked `(x, u, y) ∈ ℝ⁴` vector of the
port-Hamiltonian storage subsystem. -/
noncomputable def phLinVec (α_u : ℝ) : Fin 4 → ℝ := ![0, 0, α_u, -1]

private lemma phQuadMat_posSemidef {q₀ q₁ r_u : ℝ} (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁) (hr : 0 ≤ r_u) :
    (phQuadMat q₀ q₁ r_u).PosSemidef := by
  rw [phQuadMat, Matrix.posSemidef_diagonal_iff]
  intro i; fin_cases i <;> simp [hq₀, hq₁, hr]

private lemma phQuad_eval (q₀ q₁ r_u α_u β : ℝ) (xm : Fin 2 → ℝ) (um : Fin 1 → ℝ) (ym : ℝ) :
    quadConstraintFun (phQuadMat q₀ q₁ r_u) (phLinVec α_u) β (stackSubsysVec (xm, um, ym)) =
      (1 / 2) * (q₀ * (xm 0) ^ 2 + q₁ * (xm 1) ^ 2 + r_u * (um 0) ^ 2) + α_u * um 0 - ym + β := by
  simp only [quadConstraintFun_apply, phQuadMat, phLinVec, Matrix.mulVec_diagonal, dotProduct,
    Fin.sum_univ_four]
  have hs0 : stackSubsysVec (xm, um, ym) 0 = xm 0 := rfl
  have hs1 : stackSubsysVec (xm, um, ym) 1 = xm 1 := rfl
  have hs2 : stackSubsysVec (xm, um, ym) 2 = um 0 := rfl
  have hs3 : stackSubsysVec (xm, um, ym) 3 = ym := rfl
  rw [hs0, hs1, hs2, hs3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Canonical `K`-stage discretized port-Hamiltonian `PowerNetworkOCP` (`M = 2`, `J = 2`
dissipative nodes) combining a `Fin 2` linear port-Hamiltonian storage subsystem with PSD
quadratic Hamiltonian epigraph `quadConstraintFun (phQuadMat q₀ q₁ r_u) (phLinVec α_u) (-H₀)`
and a positive-branch hyperbolic power-ratio converter `hyperbolicConverter 0`. -/
noncomputable def phTerminalSOCOCP (K : ℕ) (q₀ q₁ r_u α_u : ℝ)
    (A_ph : Matrix (Fin 2) (Fin 2) ℝ) (B_ph : Matrix (Fin 2) (Fin 1) ℝ) (x₀ : Fin 2 → ℝ)
    (v_load : Fin K → Fin 2 → ℝ) (x_low x_upp u0_low u0_upp u1_low u1_upp : ℝ) :
    PowerNetworkOCP 2 2 K phNx phNu where
  a _ := 0
  b := ![1, 1]
  h sub xm um ym := match sub with
    | 0 => quadConstraintFun (phQuadMat q₀ q₁ r_u) (phLinVec α_u)
        (-phEnergy (Matrix.diagonal ![q₀, q₁]) x₀) (stackSubsysVec (xm, um, ym))
    | 1 => hyperbolicConverter 0 (um 0) ym
  A p q := match p, q with
    | ⟨0, i⟩, ⟨0, j⟩ => A_ph i j
    | _, _ => 0
  B p q := match p, q with
    | ⟨0, i⟩, ⟨0, j⟩ => B_ph i j
    | _, _ => 0
  xInit p := match p with
    | ⟨0, i⟩ => x₀ i
    | ⟨1, i⟩ => Fin.elim0 i
  f _ _ := 0
  E _ _ := 0
  F _ _ := 0
  G := Matrix.of fun j m ↦ if j.val = m.val then 1 else 0
  v := v_load
  isDissipative := ![true, true]
  xLower _ _ := x_low
  xUpper _ _ := x_upp
  uLower _ q := ![u0_low, u1_low] q.1
  uUpper _ q := ![u0_upp, u1_upp] q.1

private lemma phTerminalSOCOCP_reqConvex {K : ℕ} {q₀ q₁ r_u α_u : ℝ}
    {A_ph : Matrix (Fin 2) (Fin 2) ℝ} {B_ph : Matrix (Fin 2) (Fin 1) ℝ} {x₀ : Fin 2 → ℝ}
    {v_load : Fin K → Fin 2 → ℝ} {x_low x_upp u0_low u0_upp u1_low u1_upp : ℝ}
    (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁) (hr : 0 ≤ r_u) (hu1 : 0 < u1_low) :
    (phTerminalSOCOCP K q₀ q₁ r_u α_u A_ph B_ph x₀ v_load
      x_low x_upp u0_low u0_upp u1_low u1_upp).ReqConvex := by
  let P := phTerminalSOCOCP K q₀ q₁ r_u α_u A_ph B_ph x₀ v_load
    x_low x_upp u0_low u0_upp u1_low u1_upp
  let β : ℝ := -phEnergy (Matrix.diagonal ![q₀, q₁]) x₀
  have hQpsd := phQuadMat_posSemidef hq₀ hq₁ hr
  rw [PowerNetworkOCP.reqConvex_iff]; intro k sub
  fin_cases sub
  · refine ⟨P.convex_subsysCyl k 0, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    have hq := (convexOn_quadConstraintFun_of_posSemidef hQpsd (phLinVec α_u) β).2
      (mem_univ (stackSubsysVec z₁)) (mem_univ (stackSubsysVec z₂)) ha hb hab
    simpa only [PowerNetworkOCP.hTuple_apply, P, phTerminalSOCOCP, β, ← map_smul, ← map_add]
      using hq
  · exact P.convexOn_subsysCyl_of_hyperbolicConverter k 1 0 0
      (by change -0 < u1_low; linarith) (fun _ _ _ ↦ rfl)

private lemma phTerminalSOCOCP_reqStrictDecOutput {K : ℕ} {q₀ q₁ r_u α_u : ℝ}
    {A_ph : Matrix (Fin 2) (Fin 2) ℝ} {B_ph : Matrix (Fin 2) (Fin 1) ℝ} {x₀ : Fin 2 → ℝ}
    {v_load : Fin K → Fin 2 → ℝ} {x_low x_upp u0_low u0_upp u1_low u1_upp : ℝ}
    (hu1 : 0 < u1_low) :
    (phTerminalSOCOCP K q₀ q₁ r_u α_u A_ph B_ph x₀ v_load
      x_low x_upp u0_low u0_upp u1_low u1_upp).ReqStrictDecOutput := by
  let P := phTerminalSOCOCP K q₀ q₁ r_u α_u A_ph B_ph x₀ v_load
    x_low x_upp u0_low u0_upp u1_low u1_upp
  let β : ℝ := -phEnergy (Matrix.diagonal ![q₀, q₁]) x₀
  have h0_eq : ∀ (xm : Fin 2 → ℝ) (um : Fin 1 → ℝ) (ym : ℝ),
      P.h 0 xm um ym =
        (1 / 2) * (q₀ * (xm 0) ^ 2 + q₁ * (xm 1) ^ 2 + r_u * (um 0) ^ 2) +
          α_u * um 0 - ym + β := fun xm um ym ↦
    phQuad_eval q₀ q₁ r_u α_u β xm um ym
  rw [PowerNetworkOCP.reqStrictDecOutput_iff]; intro k sub xm um ym hbox
  fin_cases sub
  · dsimp only [Fin.zero_eta, Fin.isValue] at xm um hbox ⊢
    refine ⟨?_, ?_⟩
    · have hfn : P.hTuple 0 = fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) × ℝ ↦
          (1 / 2) * (q₀ * (z.1 0) ^ 2 + q₁ * (z.1 1) ^ 2 + r_u * (z.2.1 0) ^ 2) +
            α_u * z.2.1 0 - z.2.2 + β :=
        funext fun z ↦ h0_eq z.1 z.2.1 z.2.2
      change DifferentiableAt ℝ (P.hTuple 0) (xm, um, ym)
      rw [hfn]
      have hx0 : DifferentiableAt ℝ (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ z.1 0)
          (xm, um, ym) := (differentiableAt_pi.1 differentiableAt_fst) 0
      have hx1 : DifferentiableAt ℝ (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ z.1 1)
          (xm, um, ym) := (differentiableAt_pi.1 differentiableAt_fst) 1
      have hu0 : DifferentiableAt ℝ (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ z.2.1 0)
          (xm, um, ym) :=
        (differentiableAt_pi.1 (differentiableAt_fst.comp (xm, um, ym) differentiableAt_snd)) 0
      have hy : DifferentiableAt ℝ (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) × ℝ ↦ z.2.2)
          (xm, um, ym) := differentiableAt_snd.comp (xm, um, ym) differentiableAt_snd
      exact (((((differentiableAt_const (1 / 2 : ℝ)).fun_mul
          ((((differentiableAt_const q₀).fun_mul (hx0.fun_pow 2)).fun_add
            ((differentiableAt_const q₁).fun_mul (hx1.fun_pow 2))).fun_add
            ((differentiableAt_const r_u).fun_mul (hu0.fun_pow 2)))).fun_add
          ((differentiableAt_const α_u).fun_mul hu0)).fun_sub hy).fun_add
          (differentiableAt_const β))
    · have hfn : (fun y : ℝ ↦ P.h 0 xm um y) = fun y ↦
          (1 / 2) * (q₀ * (xm 0) ^ 2 + q₁ * (xm 1) ^ 2 + r_u * (um 0) ^ 2) +
            α_u * um 0 - y + β :=
        funext fun y ↦ h0_eq xm um y
      change deriv (fun y ↦ P.h 0 xm um y) ym < 0
      rw [hfn]
      have hd := ((hasDerivAt_const ym
          ((1 / 2 : ℝ) * (q₀ * (xm 0) ^ 2 + q₁ * (xm 1) ^ 2 + r_u * (um 0) ^ 2) +
            α_u * um 0)).fun_sub (hasDerivAt_id' ym)).fun_add (hasDerivAt_const ym β)
      rw [hd.deriv]; norm_num
  · dsimp only [Fin.mk_one, Fin.isValue] at xm um hbox ⊢
    have hlow : u1_low ≤ um 0 := ((P.mem_subsysBox_iff k 1).mp hbox).2 0 |>.1
    refine ⟨?_, ?_⟩
    · have hfn : P.hTuple 1 = fun z : (Fin 0 → ℝ) × (Fin 1 → ℝ) × ℝ ↦
          hyperbolicConverter 0 (z.2.1 0) z.2.2 := rfl
      change DifferentiableAt ℝ (P.hTuple 1) (xm, um, ym)
      rw [hfn]; exact differentiableAt_hyperbolicConverter (z := (xm, um, ym)) 0 (by linarith)
    · have hfn : (fun y : ℝ ↦ P.h 1 xm um y) = fun y ↦ hyperbolicConverter 0 (um 0) y := rfl
      change deriv (fun y ↦ P.h 1 xm um y) ym < 0
      rw [hfn]; exact deriv_hyperbolicConverter_output_neg 0 (um 0) ym

private lemma phTerminalSOCOCP_reqFullRowRank {K : ℕ} {q₀ q₁ r_u α_u : ℝ}
    {A_ph : Matrix (Fin 2) (Fin 2) ℝ} {B_ph : Matrix (Fin 2) (Fin 1) ℝ} {x₀ : Fin 2 → ℝ}
    {v_load : Fin K → Fin 2 → ℝ} {x_low x_upp u0_low u0_upp u1_low u1_upp : ℝ}
    (hu1 : 0 < u1_low) (hslope0 : ∀ u : ℝ, u0_low ≤ u → u ≤ u0_upp → r_u * u + α_u ≠ 0) :
    (phTerminalSOCOCP K q₀ q₁ r_u α_u A_ph B_ph x₀ v_load
      x_low x_upp u0_low u0_upp u1_low u1_upp).ReqFullRowRank := by
  let P := phTerminalSOCOCP K q₀ q₁ r_u α_u A_ph B_ph x₀ v_load
    x_low x_upp u0_low u0_upp u1_low u1_upp
  let β : ℝ := -phEnergy (Matrix.diagonal ![q₀, q₁]) x₀
  have h0_eq : ∀ (xm : Fin 2 → ℝ) (um : Fin 1 → ℝ) (ym : ℝ),
      P.h 0 xm um ym =
        (1 / 2) * (q₀ * (xm 0) ^ 2 + q₁ * (xm 1) ^ 2 + r_u * (um 0) ^ 2) +
          α_u * um 0 - ym + β := fun xm um ym ↦
    phQuad_eval q₀ q₁ r_u α_u β xm um ym
  rw [PowerNetworkOCP.reqFullRowRank_iff]; intro w hw k
  have hbox := ((P.isOmegaFeasible_iff w).1 ((P.isRelaxedFeasible_iff w).1
    ((P.mem_relaxedFeasibleSet_iff).1 hw)).1).2.1
  have huB := ((P.isBoxFeasible_iff w).1 hbox).2
  have hu0b : u0_low ≤ w.u k ⟨0, 0⟩ ∧ w.u k ⟨0, 0⟩ ≤ u0_upp := huB k ⟨0, 0⟩
  have hu1_pos : 0 < w.u k ⟨1, 0⟩ := hu1.trans_le (huB k ⟨1, 0⟩).1
  let M := P.F + P.G * P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k)
  have hd0 : -(P.outputPartial 0 (subsysState (w.x k.castSucc) 0) (subsysInput (w.u k) 0)
      (w.y k 0))⁻¹ * P.inputPartial 0 (subsysState (w.x k.castSucc) 0)
      (subsysInput (w.u k) 0) (w.y k 0) 0 = r_u * w.u k ⟨0, 0⟩ + α_u := by
    rw [P.outputPartial_apply, P.inputPartial_apply]
    have hout : (fun y : ℝ ↦ P.h 0 (subsysState (w.x k.castSucc) 0)
        (subsysInput (w.u k) 0) y) = fun y ↦
        (1 / 2) * (q₀ * (w.x k.castSucc ⟨0, 0⟩) ^ 2 + q₁ * (w.x k.castSucc ⟨0, 1⟩) ^ 2 +
          r_u * (w.u k ⟨0, 0⟩) ^ 2) + α_u * w.u k ⟨0, 0⟩ - y + β :=
      funext fun y ↦ h0_eq _ _ y
    have hin : (fun t : ℝ ↦ P.h 0 (subsysState (w.x k.castSucc) 0)
        (Function.update (subsysInput (w.u k) 0) 0 t) (w.y k 0)) = fun t ↦
        (1 / 2) * (q₀ * (w.x k.castSucc ⟨0, 0⟩) ^ 2 + q₁ * (w.x k.castSucc ⟨0, 1⟩) ^ 2 +
          r_u * t ^ 2) + α_u * t - w.y k 0 + β :=
      funext fun t ↦ by
        simpa only [Function.update_self, subsysState_apply] using
          h0_eq (subsysState (w.x k.castSucc) 0)
            (Function.update (subsysInput (w.u k) 0) 0 t) (w.y k 0)
    have hdo : deriv (fun y : ℝ ↦
        (1 / 2) * (q₀ * (w.x k.castSucc ⟨0, 0⟩) ^ 2 + q₁ * (w.x k.castSucc ⟨0, 1⟩) ^ 2 +
          r_u * (w.u k ⟨0, 0⟩) ^ 2) + α_u * w.u k ⟨0, 0⟩ - y + β) (w.y k 0) = -1 := by
      have hd := ((hasDerivAt_const (w.y k 0)
          ((1 / 2 : ℝ) * (q₀ * (w.x k.castSucc ⟨0, 0⟩) ^ 2 +
            q₁ * (w.x k.castSucc ⟨0, 1⟩) ^ 2 + r_u * (w.u k ⟨0, 0⟩) ^ 2) +
            α_u * w.u k ⟨0, 0⟩)).fun_sub (hasDerivAt_id' (w.y k 0))).fun_add
        (hasDerivAt_const (w.y k 0) β)
      rw [hd.deriv]; ring
    have hdi : deriv (fun t : ℝ ↦
        (1 / 2) * (q₀ * (w.x k.castSucc ⟨0, 0⟩) ^ 2 + q₁ * (w.x k.castSucc ⟨0, 1⟩) ^ 2 +
          r_u * t ^ 2) + α_u * t - w.y k 0 + β)
        (w.u k ⟨0, 0⟩) = r_u * w.u k ⟨0, 0⟩ + α_u := by
      have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * w.u k ⟨0, 0⟩) (w.u k ⟨0, 0⟩) := by
        simpa [pow_one] using (hasDerivAt_id' (w.u k ⟨0, 0⟩)).fun_pow 2
      have hd := (((((hasDerivAt_const (w.u k ⟨0, 0⟩)
            (q₀ * (w.x k.castSucc ⟨0, 0⟩) ^ 2 + q₁ * (w.x k.castSucc ⟨0, 1⟩) ^ 2)).fun_add
          (hp.const_mul r_u)).const_mul (1 / 2 : ℝ)).fun_add
          ((hasDerivAt_id' (w.u k ⟨0, 0⟩)).const_mul α_u)).fun_sub
          (hasDerivAt_const (w.u k ⟨0, 0⟩) (w.y k 0))).fun_add
          (hasDerivAt_const (w.u k ⟨0, 0⟩) β)
      rw [hd.deriv]; ring
    rw [hout, hin, hdo, subsysInput_apply, hdi]; ring
  have hd1 : -(P.outputPartial 1 (subsysState (w.x k.castSucc) 1) (subsysInput (w.u k) 1)
      (w.y k 1))⁻¹ * P.inputPartial 1 (subsysState (w.x k.castSucc) 1)
      (subsysInput (w.u k) 1) (w.y k 1) 0 = -((w.u k ⟨1, 0⟩) ^ 2)⁻¹ := by
    rw [P.outputPartial_apply, P.inputPartial_apply]
    have hout : (fun y : ℝ ↦ P.h 1 (subsysState (w.x k.castSucc) 1)
        (subsysInput (w.u k) 1) y) = fun y ↦ (w.u k ⟨1, 0⟩)⁻¹ - y := by
      ext y; simp [P, phTerminalSOCOCP]
    have hin : (fun t : ℝ ↦ P.h 1 (subsysState (w.x k.castSucc) 1)
        (Function.update (subsysInput (w.u k) 1) 0 t) (w.y k 1)) =
        fun t ↦ t⁻¹ - w.y k 1 := by ext t; simp [P, phTerminalSOCOCP]
    have hdo : deriv (fun y : ℝ ↦ (w.u k ⟨1, 0⟩)⁻¹ - y) (w.y k 1) = -1 := by
      have hd := (hasDerivAt_const (w.y k 1) ((w.u k ⟨1, 0⟩)⁻¹)).fun_sub
        (hasDerivAt_id' (w.y k 1))
      rw [hd.deriv]; ring
    have hdi : deriv (fun t : ℝ ↦ t⁻¹ - w.y k 1) (w.u k ⟨1, 0⟩) = -((w.u k ⟨1, 0⟩) ^ 2)⁻¹ := by
      have hd := ((hasDerivAt_id' (w.u k ⟨1, 0⟩)).fun_inv hu1_pos.ne').fun_sub
        (hasDerivAt_const (w.u k ⟨1, 0⟩) (w.y k 1))
      rw [hd.deriv]; ring
    rw [hout, hin, hdo, subsysInput_apply, hdi]; ring
  have h00 : M 0 ⟨0, 0⟩ ≠ 0 := by
    dsimp only [M]; rw [Matrix.add_apply, P.mul_implicitInputJac_apply, hd0]
    simp only [P, phTerminalSOCOCP, Matrix.of_apply, zero_add, one_mul, ↓reduceIte]
    exact hslope0 _ hu0b.1 hu0b.2
  have h01 : M 0 ⟨1, 0⟩ = 0 := by
    dsimp only [M]; rw [Matrix.add_apply, P.mul_implicitInputJac_apply]
    simp [P, phTerminalSOCOCP]
  have h10 : M 1 ⟨0, 0⟩ = 0 := by
    dsimp only [M]; rw [Matrix.add_apply, P.mul_implicitInputJac_apply]
    simp [P, phTerminalSOCOCP]
  have h11 : M 1 ⟨1, 0⟩ ≠ 0 := by
    dsimp only [M]; rw [Matrix.add_apply, P.mul_implicitInputJac_apply, hd1]
    simp [P, phTerminalSOCOCP, hu1_pos.ne']
  have hsurj : Function.Surjective M.mulVecLin := fun v ↦ by
    refine ⟨fun c ↦ if c = ⟨0, 0⟩ then v 0 / M 0 ⟨0, 0⟩ else v 1 / M 1 ⟨1, 0⟩, funext fun j ↦ ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rcases j with ⟨_ | _ | j', hj'⟩
    · change M 0 ⟨0, 0⟩ * _ + M 0 ⟨1, 0⟩ * _ = v 0
      rw [h01, zero_mul, add_zero]; simp [mul_div_cancel₀ _ h00]
    · change M 1 ⟨0, 0⟩ * _ + M 1 ⟨1, 0⟩ * _ = v 1
      rw [h10, zero_mul, zero_add]; simp [mul_div_cancel₀ _ h11]
    · omega
  rw [Matrix.rank, LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_pi,
    Fintype.card_fin]

/-- `phTerminalSOCOCP` satisfies the structural requirements (`ReqConvex`, `ReqStrictDecOutput`,
`ReqNonnegCostAndGain`, `ReqNoSelfLoop`, `ReqFullRowRank`), `IsSOCRepresentableConverter` on
every converter, unconditional relaxation exactness `pCR = pNC`, and exact converter equality at
every relaxed global minimizer. -/
theorem phTerminalSOCOCP_reqs_and_exact {K : ℕ} {q₀ q₁ r_u α_u : ℝ}
    {A_ph : Matrix (Fin 2) (Fin 2) ℝ} {B_ph : Matrix (Fin 2) (Fin 1) ℝ} {x₀ : Fin 2 → ℝ}
    {v_load : Fin K → Fin 2 → ℝ} {x_low x_upp u0_low u0_upp u1_low u1_upp : ℝ}
    (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁) (hr : 0 ≤ r_u) (hu1 : 0 < u1_low)
    (hslope0 : ∀ u : ℝ, u0_low ≤ u → u ≤ u0_upp → r_u * u + α_u ≠ 0) :
    let P := phTerminalSOCOCP K q₀ q₁ r_u α_u A_ph B_ph x₀ v_load
      x_low x_upp u0_low u0_upp u1_low u1_upp
    P.ReqConvex ∧ P.ReqStrictDecOutput ∧ P.ReqNonnegCostAndGain ∧ P.ReqNoSelfLoop ∧
      P.ReqFullRowRank ∧ (∀ sub : Fin 2, P.IsSOCRepresentableConverter sub) ∧
      P.pCR = P.pNC ∧
      ∀ w ∈ P.relaxedFeasibleSet, IsMinOn P.objective P.relaxedFeasibleSet w →
        w ∈ P.nonconvexFeasibleSet ∧ IsMinOn P.objective P.nonconvexFeasibleSet w := by
  let P := phTerminalSOCOCP K q₀ q₁ r_u α_u A_ph B_ph x₀ v_load
    x_low x_upp u0_low u0_upp u1_low u1_upp
  let β : ℝ := -phEnergy (Matrix.diagonal ![q₀, q₁]) x₀
  have hQpsd := phQuadMat_posSemidef hq₀ hq₁ hr
  have hconv : P.ReqConvex := phTerminalSOCOCP_reqConvex hq₀ hq₁ hr hu1
  have hdec : P.ReqStrictDecOutput := phTerminalSOCOCP_reqStrictDecOutput hu1
  have hnn : P.ReqNonnegCostAndGain :=
    P.reqNonnegCostAndGain_iff.2 ⟨fun m ↦ by fin_cases m <;> norm_num [P, phTerminalSOCOCP],
      fun j m ↦ by fin_cases j <;> fin_cases m <;> norm_num [P, phTerminalSOCOCP]⟩
  have hnoself : P.ReqNoSelfLoop := by
    rw [PowerNetworkOCP.reqNoSelfLoop_iff]; intro j sub _
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hrank : P.ReqFullRowRank := phTerminalSOCOCP_reqFullRowRank hu1 hslope0
  have hsoc : ∀ sub : Fin 2, P.IsSOCRepresentableConverter sub := fun sub ↦ by
    fin_cases sub
    · exact PowerNetworkOCP.IsSOCRepresentableConverter.of_quadPosSemidef P 0 hQpsd
        (phLinVec α_u) β (fun _ _ _ ↦ rfl)
    · exact PowerNetworkOCP.IsSOCRepresentableConverter.of_hyperbolicConverter P 1 0 0
        (fun _ ↦ by change -0 < u1_low; linarith) (fun _ _ _ ↦ rfl)
  have hdiss : P.IsOutputNodeDissipative :=
    PowerNetworkOCP.IsOutputNodeDissipative.of_forall_isDissipative fun j ↦ by
      fin_cases j <;> rfl
  refine ⟨hconv, hdec, hnn, hnoself, hrank, hsoc,
    P.pCR_eq_pNC_of_outputNodeDissipative hconv hdec hnn hdiss, fun w hw hmin ↦ ?_⟩
  exact P.mem_nonconvexFeasibleSet_of_isMinOn_of_forall_pos_b hconv hdec
    (fun j m ↦ by fin_cases j <;> fin_cases m <;> norm_num [P, phTerminalSOCOCP])
    hdiss (fun m ↦ by fin_cases m <;> norm_num [P, phTerminalSOCOCP]) hw hmin

/-- Concrete `Fin 2` linear port-Hamiltonian benchmark matrices `J = !![0, 1; -1, 0]`,
`R = diag(1/4, 1/4)`, `Q = diag(2, 1)` verifying `Dynamics.IsLinearPortHamiltonian`. -/
theorem phBenchmark_isLinearPortHamiltonian :
    Dynamics.IsLinearPortHamiltonian
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then (1 : ℝ) else if i = 1 ∧ j = 0 then -1 else 0)
      (Matrix.diagonal ![1 / 4, 1 / 4]) (Matrix.diagonal ![2, 1]) := by
  rw [Dynamics.isLinearPortHamiltonian_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  · rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num

/-- Concrete non-degenerate single-stage nonconvex-feasible trajectory for `phTerminalSOCOCP`
with `Q = diag(2, 1)`, `r_u = 1`, `α_u = 1`, `x₀ = ![1, 0]`, `A_ph = I + (1/2)(J - R)Q`,
`B_ph = ![1, 0]ᵀ`, `u = ![1, 1]`, `y = ![3/2, 1]`, `s = ![1/2, 1]`, `v = ![2, 2]`. -/
noncomputable def phTerminalSampleTraj : Trajectory 2 2 1 phNx phNu where
  x k p := match p with
    | ⟨0, i⟩ => if k.val = 0 then ![1, 0] i else ![7 / 4, -1] i
    | ⟨1, i⟩ => Fin.elim0 i
  u _ _ := 1
  y _ := ![3 / 2, 1]
  s _ := ![1 / 2, 1]

/-- Non-vacuity witness: `phTerminalSampleTraj` lies in `nonconvexFeasibleSet` of the concrete
discretized `Fin 2` port-Hamiltonian `phTerminalSOCOCP` whose structural requirements and
exactness `pCR = pNC` hold unconditionally. -/
theorem phTerminalSampleTraj_mem_nonconvexFeasibleSet :
    let J_ph : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let R_ph : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 1 / 4]
    let Q_ph : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let A_ph : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 / 2 : ℝ) • ((J_ph - R_ph) * Q_ph)
    let B_ph : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 0] i
    let P := phTerminalSOCOCP 1 2 1 1 1 A_ph B_ph ![1, 0] (fun _ ↦ ![2, 2])
      (-5) 5 (1 / 2) 5 (1 / 2) 5
    phTerminalSampleTraj ∈ P.nonconvexFeasibleSet ∧ P.pCR = P.pNC := by
  let J_ph : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let R_ph : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 1 / 4]
  let Q_ph : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let A_ph : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 / 2 : ℝ) • ((J_ph - R_ph) * Q_ph)
  let B_ph : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 0] i
  let P := phTerminalSOCOCP 1 2 1 1 1 A_ph B_ph ![1, 0] (fun _ ↦ ![2, 2])
    (-5) 5 (1 / 2) 5 (1 / 2) 5
  have hstate_sum : ∀ φ : StateIdx phNx → ℝ,
      (∑ q : StateIdx phNx, φ q) = φ ⟨0, 0⟩ + φ ⟨0, 1⟩ := by
    intro φ; rw [Fintype.sum_sigma, Fin.sum_univ_two]
    have h1 : (∑ i : Fin (phNx 1), φ ⟨1, i⟩) = 0 := Fintype.sum_empty (fun i ↦ φ ⟨1, i⟩)
    rw [Fin.sum_univ_two, h1, add_zero]
  have hinput_sum : ∀ φ : InputIdx phNu → ℝ,
      (∑ q : InputIdx phNu, φ q) = φ ⟨0, 0⟩ + φ ⟨1, 0⟩ := by
    intro φ; rw [Fintype.sum_sigma, Fin.sum_univ_two]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hmem : phTerminalSampleTraj ∈ P.nonconvexFeasibleSet := by
    rw [P.mem_nonconvexFeasibleSet_iff, P.isNonconvexFeasible_iff, P.isOmegaFeasible_iff,
      P.isDynamicsFeasible_iff, P.isBoxFeasible_iff, P.isSlackFeasible_iff,
      P.isNetworkFeasible_iff]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩,
        ⟨?_, fun _ j hj ↦ by fin_cases j <;> simp [P, phTerminalSOCOCP] at hj⟩⟩, ?_, ?_⟩
    · ext ⟨m, i⟩; fin_cases m
      · fin_cases i <;> rfl
      · exact Fin.elim0 i
    · intro k; ext ⟨m, i⟩; fin_cases k; fin_cases m
      · fin_cases i
        · change phTerminalSampleTraj.x 1 ⟨0, 0⟩ =
              (P.A *ᵥ phTerminalSampleTraj.x 0 + P.B *ᵥ phTerminalSampleTraj.u 0 + P.f 0) ⟨0, 0⟩
          rw [Pi.add_apply, Pi.add_apply, Matrix.mulVec, dotProduct, hstate_sum, Matrix.mulVec,
            dotProduct, hinput_sum]
          have hA00 : P.A ⟨0, 0⟩ ⟨0, 0⟩ = 1 - 1 / 4 := by
            simp [P, phTerminalSOCOCP, A_ph, J_ph, R_ph, Q_ph, Matrix.mul_apply, Fin.sum_univ_two]
            norm_num
          have hA01 : P.A ⟨0, 0⟩ ⟨0, 1⟩ = 1 / 2 := by
            simp [P, phTerminalSOCOCP, A_ph, J_ph, R_ph, Q_ph, Matrix.mul_apply, Fin.sum_univ_two]
          have hB00 : P.B ⟨0, 0⟩ ⟨0, 0⟩ = 1 := rfl
          have hB01 : P.B ⟨0, 0⟩ ⟨1, 0⟩ = 0 := rfl
          rw [hA00, hA01, hB00, hB01]
          simp [P, phTerminalSOCOCP, phTerminalSampleTraj]
          norm_num
        · change phTerminalSampleTraj.x 1 ⟨0, 1⟩ =
              (P.A *ᵥ phTerminalSampleTraj.x 0 + P.B *ᵥ phTerminalSampleTraj.u 0 + P.f 0) ⟨0, 1⟩
          rw [Pi.add_apply, Pi.add_apply, Matrix.mulVec, dotProduct, hstate_sum, Matrix.mulVec,
            dotProduct, hinput_sum]
          have hA10 : P.A ⟨0, 1⟩ ⟨0, 0⟩ = -1 := by
            simp [P, phTerminalSOCOCP, A_ph, J_ph, R_ph, Q_ph, Matrix.mul_apply, Fin.sum_univ_two]
          have hA11 : P.A ⟨0, 1⟩ ⟨0, 1⟩ = 1 - 1 / 8 := by
            simp [P, phTerminalSOCOCP, A_ph, J_ph, R_ph, Q_ph, Matrix.mul_apply, Fin.sum_univ_two]
            norm_num
          have hB10 : P.B ⟨0, 1⟩ ⟨0, 0⟩ = 0 := rfl
          have hB11 : P.B ⟨0, 1⟩ ⟨1, 0⟩ = 0 := rfl
          rw [hA10, hA11, hB10, hB11]
          simp [P, phTerminalSOCOCP, phTerminalSampleTraj]
      · exact Fin.elim0 i
    · intro k ⟨m, i⟩; fin_cases m
      · fin_cases i <;> fin_cases k
        · simp [P, phTerminalSOCOCP, phTerminalSampleTraj]; norm_num
        · simp [P, phTerminalSOCOCP, phTerminalSampleTraj]; norm_num
        · simp [P, phTerminalSOCOCP, phTerminalSampleTraj]
        · simp [P, phTerminalSOCOCP, phTerminalSampleTraj]; norm_num
      · exact Fin.elim0 i
    · intro k ⟨m, i⟩; fin_cases m <;> fin_cases i <;> fin_cases k <;>
        (simp [P, phTerminalSOCOCP, phTerminalSampleTraj]; norm_num)
    · intro k j; fin_cases k; fin_cases j <;> simp [phTerminalSampleTraj]
    · intro k; ext j; fin_cases k; fin_cases j <;>
        (simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hstate_sum, hinput_sum,
          Fin.sum_univ_two, P, phTerminalSOCOCP, phTerminalSampleTraj, Matrix.of_apply]; norm_num)
    · intro k m; rw [P.evalConverter_apply]; fin_cases k; fin_cases m
      · change quadConstraintFun (phQuadMat 2 1 1) (phLinVec 1)
          (-phEnergy (Matrix.diagonal ![2, 1]) ![1, 0])
          (stackSubsysVec (subsysState (phTerminalSampleTraj.x 0) 0,
            subsysInput (phTerminalSampleTraj.u 0) 0, phTerminalSampleTraj.y 0 0)) = 0
        rw [phQuad_eval]
        simp [phTerminalSampleTraj, phEnergy_apply, Matrix.mulVec_diagonal, dotProduct,
          Fin.sum_univ_two]
        norm_num
      · simp [P, phTerminalSOCOCP, phTerminalSampleTraj]
  have hexact := (phTerminalSOCOCP_reqs_and_exact (K := 1) (q₀ := 2) (q₁ := 1) (r_u := 1)
    (α_u := 1) (A_ph := A_ph) (B_ph := B_ph) (x₀ := ![1, 0]) (v_load := fun _ ↦ ![2, 2])
    (x_low := -5) (x_upp := 5) (u0_low := 1 / 2) (u0_upp := 5) (u1_low := 1 / 2) (u1_upp := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun u hu _ ↦ by linarith)).2.2.2.2.2.2.1
  exact ⟨hmem, hexact⟩

end PHTerminalSOCOCP

end Papers.arxiv_2405_00447
