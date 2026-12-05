module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rothkopf, W. A. Horowitz, Jan
   Nordström, "Exact symmetry conservation and automatic mesh refinement in discrete initial
   boundary value problems", arXiv:2404.18676, https://arxiv.org/abs/2404.18676, DOI:
   https://doi.org/10.1016/j.jcp.2024.113686. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2404_18676.ContinuumNoether

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Galley / Schwinger–Keldysh IBVP, Connecting Conditions, and Lagrange-Multiplier Action

Doubled-field Galley / Schwinger–Keldysh initial boundary value formulation, Appendix A connecting
conditions, and explicit Lagrange-multiplier boundary action for Rothkopf, Horowitz, and Nordström
(`arXiv:2404.18676`, Sections 2.2–2.3 and Appendix A):

1. **Galley / Schwinger–Keldysh Doubled-Field IBVP & Appendix A (`eq:novelactionEIVP`–
   `eq:SKconnecting`, `eq:varEIVP`–`eq:fieldSKderiv`)**:
   forward-minus-backward action `novelIBVPAction`, Keldysh mean/difference basis (`keldyshPlus`,
   `keldyshMinus`, `keldyshFwd`, `keldyshBwd`, `keldyshLinearEquiv`), hyperplane tangential
   derivative agreement (`partialVec_slice_eq_of_eq_on_hyperplane`,
   `jacobianMatrix_slice_eq_of_eq_on_hyperplane`), first variation in Keldysh coordinates
   (`hasDerivAt_novelIBVPAction_keldysh`), causal vanishing of all temporal boundary terms under
   initial data + final-slice connecting conditions **without** fixing `δX₊(τᶠ)` or `δφ₊(τᶠ)`
   (`novelIBVP_temporal_boundary_vanish_of_connecting`), and physical-limit Euler–Lagrange
   recovery (`novelIBVP_physical_limit_eq_bvp`).
2. **Continuum Lagrange-Multiplier IBVP & Modified Charge (`eq:novelactionEIVPl1`–
   `eq:NoetherChrgDenmodL`)**:
   explicit initial/connecting/spatial-Dirichlet multiplier action `novelIBVPLagrangeAction`,
   linear variations against arbitrary fixed background multipliers
   (`novelIBVPLagrange_multiplier_stationarity`, `novelIBVPLagrange_gamTildeX_stationarity`,
   `novelIBVPLagrange_kapφ_stationarity`) with pointwise constraint recovery on continuous faces
   (`novelIBVPLagrange_initial_constraint_eq_of_stationary`,
   `novelIBVPLagrange_spatial_constraint_eq_of_stationary`), and Dirac-delta modified Noether charge
   pairing `modifiedNoetherChargePairing` (`MeasureTheory.Measure.dirac`).

## Main declarations

- **Schwinger–Keldysh IBVP & Appendix A**: `novelIBVPAction`, `novelIBVPAction_def`,
  `keldyshPlus`, `keldyshMinus`, `keldyshFwd`, `keldyshBwd`, `keldyshLinearEquiv`,
  `partialVec_slice_eq_of_eq_on_hyperplane`, `jacobianMatrix_slice_eq_of_eq_on_hyperplane`,
  `hasDerivAt_novelIBVPAction_keldysh`, `novelIBVP_temporal_boundary_vanish_of_connecting`,
  `novelIBVP_physical_limit_eq_bvp`.
- **Lagrange-multiplier IBVP & Dirac charge**: `novelIBVPLagrangeAction`,
  `novelIBVPLagrangeAction_def`, `novelIBVPLagrange_multiplier_stationarity`,
  `novelIBVPLagrange_gamTildeX_stationarity`, `novelIBVPLagrange_kapφ_stationarity`,
  `novelIBVPLagrange_initial_constraint_eq_of_stationary`,
  `novelIBVPLagrange_spatial_constraint_eq_of_stationary`, `modifiedNoetherChargePairing`,
  `modifiedNoetherChargePairing_def`, `modifiedNoetherChargePairing_eval`.

## Source correspondence

- `main.tex` (Sections 2.2–2.3 lines 532–614 and Appendix A lines
  1194–1254, strictly before `\end{document}` at line 1303):
  - `\label{eq:novelactionEIVP}`–`\label{eq:SKconnecting}` (lines 532–575) & Appendix A
    `\label{eq:varEIVP}`–`\label{eq:fieldSKderiv}` (lines 1194–1254): `novelIBVPAction`,
    `keldyshLinearEquiv`, `partialVec_slice_eq_of_eq_on_hyperplane`,
    `hasDerivAt_novelIBVPAction_keldysh`, `novelIBVP_temporal_boundary_vanish_of_connecting`,
    `novelIBVP_physical_limit_eq_bvp`.
  - `\label{eq:novelactionEIVPl1}`–`\label{eq:NoetherChrgDenmodL}` (lines 577–612):
    `novelIBVPLagrangeAction`, `novelIBVPLagrange_multiplier_stationarity`,
    `novelIBVPLagrange_gamTildeX_stationarity`, `novelIBVPLagrange_kapφ_stationarity`,
    `novelIBVPLagrange_initial_constraint_eq_of_stationary`,
    `novelIBVPLagrange_spatial_constraint_eq_of_stationary`, `modifiedNoetherChargePairing`,
    `modifiedNoetherChargePairing_eval`.

## Formalization Notes

Repaired formulas are used where the compiled source has minor typographical slips:
`∂₀ X₁^μ - ∂₀ X₂^μ` in `eq:novelactionEIVPl1` (line 587 prints `∂₀ X₂^μ - ∂₀ X₂^μ`), matching
left/right labels `sBCL` at `σ_j^i` and `sBCR` at `σ_j^f` in `eq:novelactionEIVPl1` (lines
592–595), and the `φ₋` boundary term in `eq:tauBCEvarphiIVP` (line 1208 duplicates `φ₊`). See
`Papers/arxiv_2404_18676/Errata.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2404_18676

open Matrix MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped Matrix.Norms.Operator

/-! ### 1. Galley / Schwinger–Keldysh Doubled-Field IBVP & Appendix A Connecting Conditions -/

section SchwingerKeldyshIBVP

/-- Doubled-field Galley / Schwinger–Keldysh IBVP action functional
`ℰ_IBVP = ℰ_BVP[X₁, φ₁] - ℰ_BVP[X₂, φ₂]` (`eq:novelactionEIVP`). -/
noncomputable def novelIBVPAction {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V : ℝ → ℝ) (a b : Fin (d + 1) → ℝ)
    (X₁ X₂ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ₁ φ₂ : (Fin (d + 1) → ℝ) → ℝ) : ℝ :=
  novelSquaredBVPAction G T V a b X₁ φ₁ - novelSquaredBVPAction G T V a b X₂ φ₂

/-- Definitional unfolding lemma for `novelIBVPAction`. -/
lemma novelIBVPAction_def {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V : ℝ → ℝ) (a b : Fin (d + 1) → ℝ)
    (X₁ X₂ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ₁ φ₂ : (Fin (d + 1) → ℝ) → ℝ) :
    novelIBVPAction G T V a b X₁ X₂ φ₁ φ₂ =
      novelSquaredBVPAction G T V a b X₁ φ₁ - novelSquaredBVPAction G T V a b X₂ φ₂ := rfl

/-- Classical/mean Schwinger–Keldysh combination `u_+ = (1 / 2) • (u₁ + u₂)` (Appendix A,
line 1197). -/
noncomputable def keldyshPlus {E : Type*} [AddCommGroup E] [Module ℝ E] (u₁ u₂ : E) : E :=
  (2⁻¹ : ℝ) • (u₁ + u₂)

/-- Quantum/difference Schwinger–Keldysh combination `u_- = u₁ - u₂` (Appendix A, line 1197). -/
def keldyshMinus {E : Type*} [AddCommGroup E] (u₁ u₂ : E) : E := u₁ - u₂

/-- Inverse Schwinger–Keldysh forward branch `u₁ = u_+ + (1 / 2) • u_-` (Appendix A, line 1220). -/
noncomputable def keldyshFwd {E : Type*} [AddCommGroup E] [Module ℝ E] (uPlus uMinus : E) : E :=
  uPlus + (2⁻¹ : ℝ) • uMinus

/-- Inverse Schwinger–Keldysh backward branch `u₂ = u_+ - (1 / 2) • u_-` (Appendix A, line 1220). -/
noncomputable def keldyshBwd {E : Type*} [AddCommGroup E] [Module ℝ E] (uPlus uMinus : E) : E :=
  uPlus - (2⁻¹ : ℝ) • uMinus

@[simp, grind =]
lemma keldyshFwd_plus_minus {E : Type*} [AddCommGroup E] [Module ℝ E] (u₁ u₂ : E) :
    keldyshFwd (keldyshPlus u₁ u₂) (keldyshMinus u₁ u₂) = u₁ := by
  simp only [keldyshFwd, keldyshPlus, keldyshMinus, smul_add, smul_sub]
  module

@[simp, grind =]
lemma keldyshBwd_plus_minus {E : Type*} [AddCommGroup E] [Module ℝ E] (u₁ u₂ : E) :
    keldyshBwd (keldyshPlus u₁ u₂) (keldyshMinus u₁ u₂) = u₂ := by
  simp only [keldyshBwd, keldyshPlus, keldyshMinus, smul_add, smul_sub]
  module

@[simp, grind =]
lemma keldyshPlus_fwd_bwd {E : Type*} [AddCommGroup E] [Module ℝ E] (uP uM : E) :
    keldyshPlus (keldyshFwd uP uM) (keldyshBwd uP uM) = uP := by
  simp only [keldyshPlus, keldyshFwd, keldyshBwd, smul_add, smul_sub]
  module

@[simp, grind =]
lemma keldyshMinus_fwd_bwd {E : Type*} [AddCommGroup E] [Module ℝ E] (uP uM : E) :
    keldyshMinus (keldyshFwd uP uM) (keldyshBwd uP uM) = uM := by
  simp only [keldyshMinus, keldyshFwd, keldyshBwd]
  module

/-- Bundled `ℝ`-linear equivalence `(u₁, u₂) ≃ₗ[ℝ] (u_+, u_-)` between forward/backward branch
variables and Schwinger–Keldysh `(+, -)` variables. -/
noncomputable def keldyshLinearEquiv (E : Type*) [AddCommGroup E] [Module ℝ E] :
    (E × E) ≃ₗ[ℝ] (E × E) where
  toFun p := (keldyshPlus p.1 p.2, keldyshMinus p.1 p.2)
  invFun q := (keldyshFwd q.1 q.2, keldyshBwd q.1 q.2)
  map_add' p₁ p₂ := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, keldyshPlus, smul_add]; module
    · simp only [Prod.fst_add, Prod.snd_add, keldyshMinus]; module
  map_smul' r p := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, keldyshPlus, smul_add]; module
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, keldyshMinus, smul_sub]
  left_inv p := Prod.ext (keldyshFwd_plus_minus p.1 p.2) (keldyshBwd_plus_minus p.1 p.2)
  right_inv q := Prod.ext (keldyshPlus_fwd_bwd q.1 q.2) (keldyshMinus_fwd_bwd q.1 q.2)

@[simp]
lemma keldyshLinearEquiv_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (p : E × E) :
    keldyshLinearEquiv E p = (keldyshPlus p.1 p.2, keldyshMinus p.1 p.2) := rfl

@[simp]
lemma keldyshLinearEquiv_symm_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (q : E × E) :
    (keldyshLinearEquiv E).symm q = (keldyshFwd q.1 q.2, keldyshBwd q.1 q.2) := rfl

/-- **Hyperplane tangential derivative lemma (Appendix A, line 1251)**: if two differentiable
functions `u₁, u₂` agree everywhere on the final-time hyperplane `{ξ | ξ 0 = τ_f}` near
`Fin.cons τ_f σ`, then all spatial partial derivatives `∂_{i+1} u₁` and `∂_{i+1} u₂` (`i : Fin d`)
automatically coincide at `Fin.cons τ_f σ`. Combining this with temporal derivative equality
`∂₀ u₁ = ∂₀ u₂` yields full gradient equality `partialVec u₁ = partialVec u₂` (`eq:fieldSKderiv`).
-/
theorem partialVec_slice_eq_of_eq_on_hyperplane {d : ℕ}
    {u₁ u₂ : (Fin (d + 1) → ℝ) → ℝ} {τ_f : ℝ} {σ : Fin d → ℝ}
    (hu₁ : DifferentiableAt ℝ u₁ (Fin.cons τ_f σ))
    (hu₂ : DifferentiableAt ℝ u₂ (Fin.cons τ_f σ))
    (hval : ∀ σ' : Fin d → ℝ, u₁ (Fin.cons τ_f σ') = u₂ (Fin.cons τ_f σ'))
    (htime : partialVec u₁ (Fin.cons τ_f σ) 0 = partialVec u₂ (Fin.cons τ_f σ) 0) :
    partialVec u₁ (Fin.cons τ_f σ) = partialVec u₂ (Fin.cons τ_f σ) := by
  ext a
  refine Fin.cases htime (fun i ↦ ?_) a
  let γ : ℝ → Fin (d + 1) → ℝ := fun s ↦ Fin.cons τ_f (σ + s • Pi.single i 1)
  have hγ0 : γ 0 = Fin.cons τ_f σ := by simp [γ]
  have hγ_deriv : HasDerivAt γ (Pi.single i.succ 1) 0 := by
    rw [hasDerivAt_pi]
    intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simpa [γ] using hasDerivAt_const (0 : ℝ) τ_f
    · simp only [γ, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        Fin.succ_inj]
      exact ((hasDerivAt_const (0 : ℝ) (σ j)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const
          (if j = i then (1 : ℝ) else 0))).congr_deriv (by ring)
  have hu₁' : HasFDerivAt u₁ (fderiv ℝ u₁ (Fin.cons τ_f σ)) (γ 0) := by
    rw [hγ0]; exact hu₁.hasFDerivAt
  have hu₂' : HasFDerivAt u₂ (fderiv ℝ u₂ (Fin.cons τ_f σ)) (γ 0) := by
    rw [hγ0]; exact hu₂.hasFDerivAt
  have hd₁ : HasDerivAt (u₁ ∘ γ) (partialVec u₁ (Fin.cons τ_f σ) i.succ) 0 :=
    hu₁'.comp_hasDerivAt 0 hγ_deriv
  have hd₂ : HasDerivAt (u₂ ∘ γ) (partialVec u₂ (Fin.cons τ_f σ) i.succ) 0 :=
    hu₂'.comp_hasDerivAt 0 hγ_deriv
  have heq : u₁ ∘ γ = u₂ ∘ γ := funext fun s ↦ hval (σ + s • Pi.single i 1)
  rw [heq] at hd₁
  exact hd₁.unique hd₂

/-- Vector-valued version of `partialVec_slice_eq_of_eq_on_hyperplane`: matching coordinate values
`X₁(τ_f, σ') = X₂(τ_f, σ')` across the final-time hyperplane together with matching `∂₀ X₁ = ∂₀ X₂`
forces full Jacobian equality `jacobianMatrix X₁ (τ_f, σ) = jacobianMatrix X₂ (τ_f, σ)`
(`eq:coordSKderiv`, line 1251). -/
theorem jacobianMatrix_slice_eq_of_eq_on_hyperplane {d : ℕ}
    {X₁ X₂ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)} {τ_f : ℝ} {σ : Fin d → ℝ}
    (hX₁ : DifferentiableAt ℝ X₁ (Fin.cons τ_f σ))
    (hX₂ : DifferentiableAt ℝ X₂ (Fin.cons τ_f σ))
    (hval : ∀ σ' : Fin d → ℝ, X₁ (Fin.cons τ_f σ') = X₂ (Fin.cons τ_f σ'))
    (htime : ∀ μ : Fin (d + 1),
      jacobianMatrix X₁ (Fin.cons τ_f σ) μ 0 = jacobianMatrix X₂ (Fin.cons τ_f σ) μ 0) :
    jacobianMatrix X₁ (Fin.cons τ_f σ) = jacobianMatrix X₂ (Fin.cons τ_f σ) := by
  have hcoord : ∀ (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
      (hX : DifferentiableAt ℝ X (Fin.cons τ_f σ)) (μ a : Fin (d + 1)),
      jacobianMatrix X (Fin.cons τ_f σ) μ a =
        partialVec (fun ξ ↦ X ξ μ) (Fin.cons τ_f σ) a := fun X hX μ a ↦ by
    let pμ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) μ
    have hcomp : fderiv ℝ (pμ ∘ X) (Fin.cons τ_f σ) = pμ.comp (fderiv ℝ X (Fin.cons τ_f σ)) :=
      (pμ.hasFDerivAt.comp _ hX.hasFDerivAt).fderiv
    change jacobianMatrix X _ μ a = fderiv ℝ (pμ ∘ X) _ (Pi.single a 1)
    simp [jacobianMatrix_apply, hcomp, pμ]
  ext μ a
  rw [hcoord X₁ hX₁ μ a, hcoord X₂ hX₂ μ a]
  let pμ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) μ
  have hd₁ : DifferentiableAt ℝ (fun ξ ↦ X₁ ξ μ) (Fin.cons τ_f σ) :=
    pμ.differentiableAt.comp _ hX₁
  have hd₂ : DifferentiableAt ℝ (fun ξ ↦ X₂ ξ μ) (Fin.cons τ_f σ) :=
    pμ.differentiableAt.comp _ hX₂
  have h0 : partialVec (fun ξ ↦ X₁ ξ μ) (Fin.cons τ_f σ) 0 =
      partialVec (fun ξ ↦ X₂ ξ μ) (Fin.cons τ_f σ) 0 := by
    rw [← hcoord X₁ hX₁ μ 0, ← hcoord X₂ hX₂ μ 0]
    exact htime μ
  exact congrFun (partialVec_slice_eq_of_eq_on_hyperplane hd₁ hd₂
    (fun σ' ↦ congrFun (hval σ') μ) h0) a

/-- **First variation of `novelIBVPAction` in Schwinger–Keldysh `(+, -)` variables
(`eq:varEIVP`–`eq:tauBCEvarphiIVP`)**: includes the repaired `δφ_-` boundary term (where line 1208
of `main.tex` accidentally duplicated `δφ_+`). -/
theorem hasDerivAt_novelIBVPAction_keldysh {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) {V V' : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hVV' : ∀ y, HasDerivAt V (V' y) y)
    {a b : Fin (d + 1) → ℝ} (hle : a ≤ b) {U : Set (Fin (d + 1) → ℝ)} (hU : IsOpen U)
    (hsub : Icc a b ⊆ U)
    {XP XM δXP δXM : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)}
    {φP φM δφP δφM : (Fin (d + 1) → ℝ) → ℝ}
    (hXP : ContDiffOn ℝ 2 XP U) (hXM : ContDiffOn ℝ 2 XM U)
    (hφP : ContDiffOn ℝ 2 φP U) (hφM : ContDiffOn ℝ 2 φM U)
    (hδXP : ContDiffOn ℝ 1 δXP U) (hδXM : ContDiffOn ℝ 1 δXM U)
    (hδφP : ContDiffOn ℝ 1 δφP U) (hδφM : ContDiffOn ℝ 1 δφM U) :
    let X₁ := keldyshFwd XP XM
    let X₂ := keldyshBwd XP XM
    let φ₁ := keldyshFwd φP φM
    let φ₂ := keldyshBwd φP φM
    HasDerivAt
      (fun ε : ℝ ↦ novelIBVPAction G T V a b
        (keldyshFwd (fun ξ ↦ XP ξ + ε • δXP ξ) (fun ξ ↦ XM ξ + ε • δXM ξ))
        (keldyshBwd (fun ξ ↦ XP ξ + ε • δXP ξ) (fun ξ ↦ XM ξ + ε • δXM ξ))
        (keldyshFwd (fun ξ ↦ φP ξ + ε • δφP ξ) (fun ξ ↦ φM ξ + ε • δφM ξ))
        (keldyshBwd (fun ξ ↦ φP ξ + ε • δφP ξ) (fun ξ ↦ φM ξ + ε • δφM ξ)))
      ((∫ ξ in Icc a b,
          (∑ μ : Fin (d + 1),
              (elOperatorX G T V X₁ φ₁ ξ μ - elOperatorX G T V X₂ φ₂ ξ μ) * δXP ξ μ +
            (elOperatorφ G T V' X₁ φ₁ ξ - elOperatorφ G T V' X₂ φ₂ ξ) * δφP ξ +
            ∑ μ : Fin (d + 1),
              ((2⁻¹ : ℝ) * (elOperatorX G T V X₁ φ₁ ξ μ + elOperatorX G T V X₂ φ₂ ξ μ)) *
                δXM ξ μ +
            ((2⁻¹ : ℝ) * (elOperatorφ G T V' X₁ φ₁ ξ + elOperatorφ G T V' X₂ φ₂ ξ)) * δφM ξ)) +
        TauCeti.boxBoundarySum a b (fun n ξ ↦
          ∑ μ : Fin (d + 1),
            (bvpMomentumX G T V X₁ φ₁ ξ μ n - bvpMomentumX G T V X₂ φ₂ ξ μ n) * δXP ξ μ +
          ∑ μ : Fin (d + 1),
            ((2⁻¹ : ℝ) * (bvpMomentumX G T V X₁ φ₁ ξ μ n + bvpMomentumX G T V X₂ φ₂ ξ μ n)) *
              δXM ξ μ +
          (bvpMomentumφ G T X₁ φ₁ ξ n - bvpMomentumφ G T X₂ φ₂ ξ n) * δφP ξ +
          ((2⁻¹ : ℝ) * (bvpMomentumφ G T X₁ φ₁ ξ n + bvpMomentumφ G T X₂ φ₂ ξ n)) * δφM ξ))
      0 := by
  intro X₁ X₂ φ₁ φ₂
  let δX₁ := keldyshFwd δXP δXM
  let δX₂ := keldyshBwd δXP δXM
  let δφ₁ := keldyshFwd δφP δφM
  let δφ₂ := keldyshBwd δφP δφM
  have hX₁ : ContDiffOn ℝ 2 X₁ U := hXP.add (hXM.const_smul (2⁻¹ : ℝ))
  have hX₂ : ContDiffOn ℝ 2 X₂ U := hXP.sub (hXM.const_smul (2⁻¹ : ℝ))
  have hφ₁ : ContDiffOn ℝ 2 φ₁ U := hφP.add (hφM.const_smul (2⁻¹ : ℝ))
  have hφ₂ : ContDiffOn ℝ 2 φ₂ U := hφP.sub (hφM.const_smul (2⁻¹ : ℝ))
  have hδX₁ : ContDiffOn ℝ 1 δX₁ U := hδXP.add (hδXM.const_smul (2⁻¹ : ℝ))
  have hδX₂ : ContDiffOn ℝ 1 δX₂ U := hδXP.sub (hδXM.const_smul (2⁻¹ : ℝ))
  have hδφ₁ : ContDiffOn ℝ 1 δφ₁ U := hδφP.add (hδφM.const_smul (2⁻¹ : ℝ))
  have hδφ₂ : ContDiffOn ℝ 1 δφ₂ U := hδφP.sub (hδφM.const_smul (2⁻¹ : ℝ))
  have hd₁ := hasDerivAt_novelSquaredBVPAction G T hV hVV' hle hU hsub hX₁ hφ₁ hδX₁ hδφ₁
  have hd₂ := hasDerivAt_novelSquaredBVPAction G T hV hVV' hle hU hsub hX₂ hφ₂ hδX₂ hδφ₂
  have hfun : (fun ε : ℝ ↦ novelIBVPAction G T V a b
      (keldyshFwd (fun ξ ↦ XP ξ + ε • δXP ξ) (fun ξ ↦ XM ξ + ε • δXM ξ))
      (keldyshBwd (fun ξ ↦ XP ξ + ε • δXP ξ) (fun ξ ↦ XM ξ + ε • δXM ξ))
      (keldyshFwd (fun ξ ↦ φP ξ + ε • δφP ξ) (fun ξ ↦ φM ξ + ε • δφM ξ))
      (keldyshBwd (fun ξ ↦ φP ξ + ε • δφP ξ) (fun ξ ↦ φM ξ + ε • δφM ξ))) =
      fun ε : ℝ ↦ novelSquaredBVPAction G T V a b (fun ξ ↦ X₁ ξ + ε • δX₁ ξ)
        (fun ξ ↦ φ₁ ξ + ε • δφ₁ ξ) -
        novelSquaredBVPAction G T V a b (fun ξ ↦ X₂ ξ + ε • δX₂ ξ)
        (fun ξ ↦ φ₂ ξ + ε • δφ₂ ξ) := by
    ext ε
    simp only [novelIBVPAction_def]
    congr 2 <;> (ext ξ; simp only [X₁, X₂, φ₁, φ₂, δX₁, δX₂, δφ₁, δφ₂, keldyshFwd, keldyshBwd,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; module)
  rw [hfun]
  refine (hd₁.sub hd₂).congr_deriv ?_
  have hMomX₁ := contDiffOn_bvpMomentumX_entry G T hU hV hX₁ hφ₁
  have hMomX₂ := contDiffOn_bvpMomentumX_entry G T hU hV hX₂ hφ₂
  have hMomφ₁ := contDiffOn_bvpMomentumφ_entry G T hU hX₁ hφ₁
  have hMomφ₂ := contDiffOn_bvpMomentumφ_entry G T hU hX₂ hφ₂
  have hV'c : Continuous V' := Continuous.congr (hV.continuous_deriv le_rfl) fun y ↦ (hVV' y).deriv
  have hel_cont : ∀ (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (φ : (Fin (d + 1) → ℝ) → ℝ),
      ContDiffOn ℝ 2 X U → ContDiffOn ℝ 2 φ U →
      (∀ μ, ContinuousOn (fun ξ ↦ elOperatorX G T V X φ ξ μ) (Icc a b)) ∧
        ContinuousOn (elOperatorφ G T V' X φ) (Icc a b) := fun X φ hX hφ ↦ by
    have hmX := contDiffOn_bvpMomentumX_entry G T hU hV hX hφ
    have hmφ := contDiffOn_bvpMomentumφ_entry G T hU hX hφ
    refine ⟨fun μ ↦ (continuousOn_finsetSum Finset.univ fun c _ ↦ ?_).neg, ?_⟩
    · have hdc : ContDiffOn ℝ 0
          (fun ξ ↦ fderiv ℝ (fun ξ' ↦ bvpMomentumX G T V X φ ξ' μ c) ξ (Pi.single c 1)) U :=
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single c 1)).contDiff.comp_contDiffOn
          ((hmX μ c).fderiv_of_isOpen hU (by norm_num))
      exact hdc.continuousOn.mono hsub
    have hdet : ContinuousOn (fun ζ ↦ (inducedMetric G (jacobianMatrix X ζ)).det) (Icc a b) := by
      classical
      simp only [Matrix.det_apply, inducedMetric_apply]
      refine continuousOn_finsetSum _ fun σ _ ↦
        (continuousOn_finsetProd _ fun i _ ↦ continuousOn_finsetSum _ fun μ _ ↦
          continuousOn_finsetSum _ fun ν _ ↦ (continuousOn_const.mul
            ((contDiffOn_jacobianMatrix_entry hU (m := 1) (by norm_num) hX μ
              (σ i)).continuousOn.mono hsub)).mul
            ((contDiffOn_jacobianMatrix_entry hU (m := 1) (by norm_num) hX ν
              i).continuousOn.mono hsub)).const_smul (Equiv.Perm.sign σ : ℤ)
    have hforce : ContinuousOn (bvpForceφ G T V' X φ) (Icc a b) :=
      continuousOn_const.mul (((hV'c.comp_continuousOn
        ((hφ.of_le (by decide : (0 : WithTop ℕ∞) ≤ 2)).continuousOn.mono hsub)).div_const T).mul
        hdet)
    have hdiv : ContinuousOn (fun ζ ↦
        ∑ c : Fin (d + 1), fderiv ℝ (fun ζ' ↦ bvpMomentumφ G T X φ ζ' c) ζ (Pi.single c 1))
        (Icc a b) :=
      continuousOn_finsetSum _ fun c _ ↦ by
        have hdc : ContDiffOn ℝ 0
            (fun ζ ↦ fderiv ℝ (fun ζ' ↦ bvpMomentumφ G T X φ ζ' c) ζ (Pi.single c 1)) U :=
          (ContinuousLinearMap.apply ℝ ℝ (Pi.single c 1)).contDiff.comp_contDiffOn
            ((hmφ c).fderiv_of_isOpen hU (by norm_num))
        exact hdc.continuousOn.mono hsub
    exact hforce.sub hdiv
  obtain ⟨helX₁_c, helφ₁_c⟩ := hel_cont X₁ φ₁ hX₁ hφ₁
  obtain ⟨helX₂_c, helφ₂_c⟩ := hel_cont X₂ φ₂ hX₂ hφ₂
  have hint₁ : IntegrableOn
      (fun ξ ↦ ∑ μ, elOperatorX G T V X₁ φ₁ ξ μ * δX₁ ξ μ + elOperatorφ G T V' X₁ φ₁ ξ * δφ₁ ξ)
      (Icc a b) volume :=
    ((continuousOn_finsetSum _ fun μ _ ↦
      (helX₁_c μ).mul ((continuousOn_pi.mp hδX₁.continuousOn μ).mono hsub)).add
      (helφ₁_c.mul (hδφ₁.continuousOn.mono hsub))).integrableOn_Icc
  have hint₂ : IntegrableOn
      (fun ξ ↦ ∑ μ, elOperatorX G T V X₂ φ₂ ξ μ * δX₂ ξ μ + elOperatorφ G T V' X₂ φ₂ ξ * δφ₂ ξ)
      (Icc a b) volume :=
    ((continuousOn_finsetSum _ fun μ _ ↦
      (helX₂_c μ).mul ((continuousOn_pi.mp hδX₂.continuousOn μ).mono hsub)).add
      (helφ₂_c.mul (hδφ₂.continuousOn.mono hsub))).integrableOn_Icc
  have hbulk_sub : (∫ ξ in Icc a b,
        (∑ μ, elOperatorX G T V X₁ φ₁ ξ μ * δX₁ ξ μ + elOperatorφ G T V' X₁ φ₁ ξ * δφ₁ ξ)) -
      (∫ ξ in Icc a b,
        (∑ μ, elOperatorX G T V X₂ φ₂ ξ μ * δX₂ ξ μ + elOperatorφ G T V' X₂ φ₂ ξ * δφ₂ ξ)) =
      ∫ ξ in Icc a b,
        (∑ μ : Fin (d + 1),
            (elOperatorX G T V X₁ φ₁ ξ μ - elOperatorX G T V X₂ φ₂ ξ μ) * δXP ξ μ +
          (elOperatorφ G T V' X₁ φ₁ ξ - elOperatorφ G T V' X₂ φ₂ ξ) * δφP ξ +
          ∑ μ : Fin (d + 1),
            ((2⁻¹ : ℝ) * (elOperatorX G T V X₁ φ₁ ξ μ + elOperatorX G T V X₂ φ₂ ξ μ)) *
              δXM ξ μ +
          ((2⁻¹ : ℝ) * (elOperatorφ G T V' X₁ φ₁ ξ + elOperatorφ G T V' X₂ φ₂ ξ)) * δφM ξ) := by
    rw [← integral_sub hint₁ hint₂]
    refine setIntegral_congr_fun measurableSet_Icc fun ξ _ ↦ ?_
    dsimp only [Pi.sub_apply, δX₁, δX₂, δφ₁, δφ₂, keldyshFwd, keldyshBwd]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsumX : (∑ μ : Fin (d + 1), elOperatorX G T V X₁ φ₁ ξ μ * (δXP ξ μ + 2⁻¹ * δXM ξ μ)) -
        (∑ μ : Fin (d + 1), elOperatorX G T V X₂ φ₂ ξ μ * (δXP ξ μ - 2⁻¹ * δXM ξ μ)) =
        (∑ μ : Fin (d + 1),
          (elOperatorX G T V X₁ φ₁ ξ μ - elOperatorX G T V X₂ φ₂ ξ μ) * δXP ξ μ) +
        (∑ μ : Fin (d + 1),
          (2⁻¹ * (elOperatorX G T V X₁ φ₁ ξ μ + elOperatorX G T V X₂ φ₂ ξ μ)) * δXM ξ μ) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hsumX, show elOperatorφ G T V' X₁ φ₁ ξ * (δφP ξ + 2⁻¹ * δφM ξ) -
        elOperatorφ G T V' X₂ φ₂ ξ * (δφP ξ - 2⁻¹ * δφM ξ) =
        (elOperatorφ G T V' X₁ φ₁ ξ - elOperatorφ G T V' X₂ φ₂ ξ) * δφP ξ +
        (2⁻¹ * (elOperatorφ G T V' X₁ φ₁ ξ + elOperatorφ G T V' X₂ φ₂ ξ)) * δφM ξ by ring]
  have hbnd_sub :
      (TauCeti.boxBoundarySum a b (fun n ξ ↦ ∑ μ, bvpMomentumX G T V X₁ φ₁ ξ μ n * δX₁ ξ μ) +
        TauCeti.boxBoundarySum a b (fun n ξ ↦ bvpMomentumφ G T X₁ φ₁ ξ n * δφ₁ ξ)) -
      (TauCeti.boxBoundarySum a b (fun n ξ ↦ ∑ μ, bvpMomentumX G T V X₂ φ₂ ξ μ n * δX₂ ξ μ) +
        TauCeti.boxBoundarySum a b (fun n ξ ↦ bvpMomentumφ G T X₂ φ₂ ξ n * δφ₂ ξ)) =
      TauCeti.boxBoundarySum a b (fun n ξ ↦
        ∑ μ : Fin (d + 1),
          (bvpMomentumX G T V X₁ φ₁ ξ μ n - bvpMomentumX G T V X₂ φ₂ ξ μ n) * δXP ξ μ +
        ∑ μ : Fin (d + 1),
          ((2⁻¹ : ℝ) * (bvpMomentumX G T V X₁ φ₁ ξ μ n + bvpMomentumX G T V X₂ φ₂ ξ μ n)) *
            δXM ξ μ +
        (bvpMomentumφ G T X₁ φ₁ ξ n - bvpMomentumφ G T X₂ φ₂ ξ n) * δφP ξ +
        ((2⁻¹ : ℝ) * (bvpMomentumφ G T X₁ φ₁ ξ n + bvpMomentumφ G T X₂ φ₂ ξ n)) * δφM ξ) := by
    simp only [TauCeti.boxBoundarySum_def]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hface_int : ∀ (v : ℝ) (hv : v = a n ∨ v = b n),
        let dom := Icc (a ∘ n.succAbove) (b ∘ n.succAbove)
        (∫ σ in dom, ∑ μ, bvpMomentumX G T V X₁ φ₁ (n.insertNth v σ) μ n *
            δX₁ (n.insertNth v σ) μ) +
          (∫ σ in dom, bvpMomentumφ G T X₁ φ₁ (n.insertNth v σ) n * δφ₁ (n.insertNth v σ)) -
        ((∫ σ in dom, ∑ μ, bvpMomentumX G T V X₂ φ₂ (n.insertNth v σ) μ n *
            δX₂ (n.insertNth v σ) μ) +
          (∫ σ in dom, bvpMomentumφ G T X₂ φ₂ (n.insertNth v σ) n * δφ₂ (n.insertNth v σ))) =
        ∫ σ in dom,
          (∑ μ : Fin (d + 1),
              (bvpMomentumX G T V X₁ φ₁ (n.insertNth v σ) μ n -
                bvpMomentumX G T V X₂ φ₂ (n.insertNth v σ) μ n) * δXP (n.insertNth v σ) μ +
            ∑ μ : Fin (d + 1),
              ((2⁻¹ : ℝ) * (bvpMomentumX G T V X₁ φ₁ (n.insertNth v σ) μ n +
                bvpMomentumX G T V X₂ φ₂ (n.insertNth v σ) μ n)) * δXM (n.insertNth v σ) μ +
            (bvpMomentumφ G T X₁ φ₁ (n.insertNth v σ) n -
              bvpMomentumφ G T X₂ φ₂ (n.insertNth v σ) n) * δφP (n.insertNth v σ) +
            ((2⁻¹ : ℝ) * (bvpMomentumφ G T X₁ φ₁ (n.insertNth v σ) n +
              bvpMomentumφ G T X₂ φ₂ (n.insertNth v σ) n)) * δφM (n.insertNth v σ)) :=
      fun v hv ↦ by
        intro dom
        have hins_cont : Continuous
            (fun σ : Fin d → ℝ ↦ (n.insertNth (α := fun _ ↦ ℝ) v σ : Fin (d + 1) → ℝ)) :=
          continuous_pi fun k ↦ by
            by_cases hk : k = n
            · subst hk
              simpa [Fin.insertNth_apply_same] using (continuous_const : Continuous fun _ ↦ v)
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
              simpa [Fin.insertNth_apply_succAbove] using continuous_apply j
        have hins_maps : MapsTo (fun σ : Fin d → ℝ ↦ n.insertNth v σ) dom U := fun σ hσ ↦ by
          refine hsub ⟨fun k ↦ ?_, fun k ↦ ?_⟩
          · by_cases hk : k = n
            · subst hk; simp only [Fin.insertNth_apply_same]
              rcases hv with h | h <;> [rw [h]; linarith [hle k, h]]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
              simpa [Fin.insertNth_apply_succAbove] using hσ.1 j
          · by_cases hk : k = n
            · subst hk; simp only [Fin.insertNth_apply_same]
              rcases hv with h | h <;> [linarith [hle k, h]; rw [h]]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
              simpa [Fin.insertNth_apply_succAbove] using hσ.2 j
        have hiX₁ : IntegrableOn (fun σ ↦ ∑ μ, bvpMomentumX G T V X₁ φ₁ (n.insertNth v σ) μ n *
            δX₁ (n.insertNth v σ) μ) dom volume :=
          (continuousOn_finsetSum _ fun μ _ ↦
            ((hMomX₁ μ n).continuousOn.comp hins_cont.continuousOn hins_maps).mul
              ((continuousOn_pi.mp hδX₁.continuousOn μ).comp hins_cont.continuousOn
                hins_maps)).integrableOn_Icc
        have hiφ₁ : IntegrableOn (fun σ ↦ bvpMomentumφ G T X₁ φ₁ (n.insertNth v σ) n *
            δφ₁ (n.insertNth v σ)) dom volume :=
          (((hMomφ₁ n).continuousOn.comp hins_cont.continuousOn hins_maps).mul
            (hδφ₁.continuousOn.comp hins_cont.continuousOn hins_maps)).integrableOn_Icc
        have hiX₂ : IntegrableOn (fun σ ↦ ∑ μ, bvpMomentumX G T V X₂ φ₂ (n.insertNth v σ) μ n *
            δX₂ (n.insertNth v σ) μ) dom volume :=
          (continuousOn_finsetSum _ fun μ _ ↦
            ((hMomX₂ μ n).continuousOn.comp hins_cont.continuousOn hins_maps).mul
              ((continuousOn_pi.mp hδX₂.continuousOn μ).comp hins_cont.continuousOn
                hins_maps)).integrableOn_Icc
        have hiφ₂ : IntegrableOn (fun σ ↦ bvpMomentumφ G T X₂ φ₂ (n.insertNth v σ) n *
            δφ₂ (n.insertNth v σ)) dom volume :=
          (((hMomφ₂ n).continuousOn.comp hins_cont.continuousOn hins_maps).mul
            (hδφ₂.continuousOn.comp hins_cont.continuousOn hins_maps)).integrableOn_Icc
        have hadd₁ : (∫ σ in dom, ∑ μ, bvpMomentumX G T V X₁ φ₁ (n.insertNth v σ) μ n *
            δX₁ (n.insertNth v σ) μ) +
            (∫ σ in dom, bvpMomentumφ G T X₁ φ₁ (n.insertNth v σ) n * δφ₁ (n.insertNth v σ)) =
            ∫ σ in dom, (∑ μ, bvpMomentumX G T V X₁ φ₁ (n.insertNth v σ) μ n *
              δX₁ (n.insertNth v σ) μ) +
              bvpMomentumφ G T X₁ φ₁ (n.insertNth v σ) n * δφ₁ (n.insertNth v σ) :=
          (integral_add hiX₁ hiφ₁).symm
        have hadd₂ : (∫ σ in dom, ∑ μ, bvpMomentumX G T V X₂ φ₂ (n.insertNth v σ) μ n *
            δX₂ (n.insertNth v σ) μ) +
            (∫ σ in dom, bvpMomentumφ G T X₂ φ₂ (n.insertNth v σ) n * δφ₂ (n.insertNth v σ)) =
            ∫ σ in dom, (∑ μ, bvpMomentumX G T V X₂ φ₂ (n.insertNth v σ) μ n *
              δX₂ (n.insertNth v σ) μ) +
              bvpMomentumφ G T X₂ φ₂ (n.insertNth v σ) n * δφ₂ (n.insertNth v σ) :=
          (integral_add hiX₂ hiφ₂).symm
        have hsub_int := (integral_sub (hiX₁.add hiφ₁) (hiX₂.add hiφ₂)).symm
        dsimp only [Pi.add_apply, Pi.sub_apply] at hsub_int
        rw [hadd₁, hadd₂, hsub_int]
        refine setIntegral_congr_fun measurableSet_Icc fun σ _ ↦ ?_
        dsimp only [Pi.add_apply, Pi.sub_apply, δX₁, δX₂, δφ₁, δφ₂, keldyshFwd, keldyshBwd]
        simp only [Pi.smul_apply, smul_eq_mul]
        have hs : (∑ μ : Fin (d + 1), bvpMomentumX G T V X₁ φ₁ (n.insertNth v σ) μ n *
              (δXP (n.insertNth v σ) μ + 2⁻¹ * δXM (n.insertNth v σ) μ)) -
            (∑ μ : Fin (d + 1), bvpMomentumX G T V X₂ φ₂ (n.insertNth v σ) μ n *
              (δXP (n.insertNth v σ) μ - 2⁻¹ * δXM (n.insertNth v σ) μ)) =
            (∑ μ : Fin (d + 1),
              (bvpMomentumX G T V X₁ φ₁ (n.insertNth v σ) μ n -
                bvpMomentumX G T V X₂ φ₂ (n.insertNth v σ) μ n) * δXP (n.insertNth v σ) μ) +
            (∑ μ : Fin (d + 1),
              (2⁻¹ * (bvpMomentumX G T V X₁ φ₁ (n.insertNth v σ) μ n +
                bvpMomentumX G T V X₂ φ₂ (n.insertNth v σ) μ n)) * δXM (n.insertNth v σ) μ) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith [hs, show bvpMomentumφ G T X₁ φ₁ (n.insertNth v σ) n *
            (δφP (n.insertNth v σ) + 2⁻¹ * δφM (n.insertNth v σ)) -
            bvpMomentumφ G T X₂ φ₂ (n.insertNth v σ) n *
            (δφP (n.insertNth v σ) - 2⁻¹ * δφM (n.insertNth v σ)) =
            (bvpMomentumφ G T X₁ φ₁ (n.insertNth v σ) n -
              bvpMomentumφ G T X₂ φ₂ (n.insertNth v σ) n) * δφP (n.insertNth v σ) +
            (2⁻¹ * (bvpMomentumφ G T X₁ φ₁ (n.insertNth v σ) n +
              bvpMomentumφ G T X₂ φ₂ (n.insertNth v σ) n)) * δφM (n.insertNth v σ) by ring]
    linarith [hface_int (b n) (Or.inr rfl), hface_int (a n) (Or.inl rfl)]
  linarith [hbulk_sub, hbnd_sub]

/-- **Appendix A Causal Connecting-Condition Cancellation (`eq:SKconnecting`, `eq:connval`–
`eq:fieldSKderiv`)**: when initial variations vanish at `τ = a 0` (`δX_±(a 0, σ) = 0`,
`δφ_±(a 0, σ) = 0`), relative variations vanish at `τ = b 0` (`δX_-(b 0, σ) = 0`,
`δφ_-(b 0, σ) = 0`), and the forward/backward branches satisfy the connecting conditions
`X₁(b 0, σ) = X₂(b 0, σ)`, `φ₁(b 0, σ) = φ₂(b 0, σ)`, `∂₀ X₁(b 0, σ) = ∂₀ X₂(b 0, σ)`, and
`∂₀ φ₁(b 0, σ) = ∂₀ φ₂(b 0, σ)`, the entire temporal (`n = 0`) boundary integrand in
`hasDerivAt_novelIBVPAction_keldysh` vanishes identically **without** requiring `δX_+(b 0, σ) = 0`
or `δφ_+(b 0, σ) = 0`! -/
theorem novelIBVP_temporal_boundary_vanish_of_connecting {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (a b : Fin (d + 1) → ℝ)
    {X₁ X₂ δXP δXM : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)}
    {φ₁ φ₂ δφP δφM : (Fin (d + 1) → ℝ) → ℝ}
    (hX₁_diff : ∀ σ : Fin d → ℝ, DifferentiableAt ℝ X₁ (Fin.cons (b 0) σ))
    (hX₂_diff : ∀ σ : Fin d → ℝ, DifferentiableAt ℝ X₂ (Fin.cons (b 0) σ))
    (hφ₁_diff : ∀ σ : Fin d → ℝ, DifferentiableAt ℝ φ₁ (Fin.cons (b 0) σ))
    (hφ₂_diff : ∀ σ : Fin d → ℝ, DifferentiableAt ℝ φ₂ (Fin.cons (b 0) σ))
    (hconnX : ∀ σ : Fin d → ℝ, X₁ (Fin.cons (b 0) σ) = X₂ (Fin.cons (b 0) σ))
    (hconnφ : ∀ σ : Fin d → ℝ, φ₁ (Fin.cons (b 0) σ) = φ₂ (Fin.cons (b 0) σ))
    (hconn_dX : ∀ (σ : Fin d → ℝ) (μ : Fin (d + 1)),
      jacobianMatrix X₁ (Fin.cons (b 0) σ) μ 0 = jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0)
    (hconn_dφ : ∀ σ : Fin d → ℝ,
      partialVec φ₁ (Fin.cons (b 0) σ) 0 = partialVec φ₂ (Fin.cons (b 0) σ) 0)
    (hinit_XP : ∀ σ ∈ Icc (a ∘ (0 : Fin (d + 1)).succAbove) (b ∘ (0 : Fin (d + 1)).succAbove),
      δXP ((0 : Fin (d + 1)).insertNth (a 0) σ) = 0)
    (hinit_XM : ∀ σ ∈ Icc (a ∘ (0 : Fin (d + 1)).succAbove) (b ∘ (0 : Fin (d + 1)).succAbove),
      δXM ((0 : Fin (d + 1)).insertNth (a 0) σ) = 0)
    (hinit_φP : ∀ σ ∈ Icc (a ∘ (0 : Fin (d + 1)).succAbove) (b ∘ (0 : Fin (d + 1)).succAbove),
      δφP ((0 : Fin (d + 1)).insertNth (a 0) σ) = 0)
    (hinit_φM : ∀ σ ∈ Icc (a ∘ (0 : Fin (d + 1)).succAbove) (b ∘ (0 : Fin (d + 1)).succAbove),
      δφM ((0 : Fin (d + 1)).insertNth (a 0) σ) = 0)
    (hfin_XM : ∀ σ ∈ Icc (a ∘ (0 : Fin (d + 1)).succAbove) (b ∘ (0 : Fin (d + 1)).succAbove),
      δXM ((0 : Fin (d + 1)).insertNth (b 0) σ) = 0)
    (hfin_φM : ∀ σ ∈ Icc (a ∘ (0 : Fin (d + 1)).succAbove) (b ∘ (0 : Fin (d + 1)).succAbove),
      δφM ((0 : Fin (d + 1)).insertNth (b 0) σ) = 0) :
    (∫ σ in Icc (a ∘ (0 : Fin (d + 1)).succAbove) (b ∘ (0 : Fin (d + 1)).succAbove),
        (∑ μ : Fin (d + 1),
            (bvpMomentumX G T V X₁ φ₁ ((0 : Fin (d + 1)).insertNth (b 0) σ) μ 0 -
              bvpMomentumX G T V X₂ φ₂ ((0 : Fin (d + 1)).insertNth (b 0) σ) μ 0) *
              δXP ((0 : Fin (d + 1)).insertNth (b 0) σ) μ +
          ∑ μ : Fin (d + 1),
            ((2⁻¹ : ℝ) * (bvpMomentumX G T V X₁ φ₁ ((0 : Fin (d + 1)).insertNth (b 0) σ) μ 0 +
              bvpMomentumX G T V X₂ φ₂ ((0 : Fin (d + 1)).insertNth (b 0) σ) μ 0)) *
              δXM ((0 : Fin (d + 1)).insertNth (b 0) σ) μ +
          (bvpMomentumφ G T X₁ φ₁ ((0 : Fin (d + 1)).insertNth (b 0) σ) 0 -
            bvpMomentumφ G T X₂ φ₂ ((0 : Fin (d + 1)).insertNth (b 0) σ) 0) *
            δφP ((0 : Fin (d + 1)).insertNth (b 0) σ) +
          ((2⁻¹ : ℝ) * (bvpMomentumφ G T X₁ φ₁ ((0 : Fin (d + 1)).insertNth (b 0) σ) 0 +
            bvpMomentumφ G T X₂ φ₂ ((0 : Fin (d + 1)).insertNth (b 0) σ) 0)) *
            δφM ((0 : Fin (d + 1)).insertNth (b 0) σ))) -
      (∫ σ in Icc (a ∘ (0 : Fin (d + 1)).succAbove) (b ∘ (0 : Fin (d + 1)).succAbove),
        (∑ μ : Fin (d + 1),
            (bvpMomentumX G T V X₁ φ₁ ((0 : Fin (d + 1)).insertNth (a 0) σ) μ 0 -
              bvpMomentumX G T V X₂ φ₂ ((0 : Fin (d + 1)).insertNth (a 0) σ) μ 0) *
              δXP ((0 : Fin (d + 1)).insertNth (a 0) σ) μ +
          ∑ μ : Fin (d + 1),
            ((2⁻¹ : ℝ) * (bvpMomentumX G T V X₁ φ₁ ((0 : Fin (d + 1)).insertNth (a 0) σ) μ 0 +
              bvpMomentumX G T V X₂ φ₂ ((0 : Fin (d + 1)).insertNth (a 0) σ) μ 0)) *
              δXM ((0 : Fin (d + 1)).insertNth (a 0) σ) μ +
          (bvpMomentumφ G T X₁ φ₁ ((0 : Fin (d + 1)).insertNth (a 0) σ) 0 -
            bvpMomentumφ G T X₂ φ₂ ((0 : Fin (d + 1)).insertNth (a 0) σ) 0) *
            δφP ((0 : Fin (d + 1)).insertNth (a 0) σ) +
          ((2⁻¹ : ℝ) * (bvpMomentumφ G T X₁ φ₁ ((0 : Fin (d + 1)).insertNth (a 0) σ) 0 +
            bvpMomentumφ G T X₂ φ₂ ((0 : Fin (d + 1)).insertNth (a 0) σ) 0)) *
            δφM ((0 : Fin (d + 1)).insertNth (a 0) σ))) = 0 := by
  have hins_eq_cons : ∀ (v : ℝ) (σ : Fin d → ℝ),
      (0 : Fin (d + 1)).insertNth (α := fun _ ↦ ℝ) v σ = Fin.cons v σ :=
    fun v σ ↦ funext fun k ↦ Fin.cases (by simp) (fun j ↦ by simp) k
  have htop : ∀ σ ∈ Icc (a ∘ (0 : Fin (d + 1)).succAbove) (b ∘ (0 : Fin (d + 1)).succAbove),
      ∑ μ : Fin (d + 1),
          (bvpMomentumX G T V X₁ φ₁ ((0 : Fin (d + 1)).insertNth (b 0) σ) μ 0 -
            bvpMomentumX G T V X₂ φ₂ ((0 : Fin (d + 1)).insertNth (b 0) σ) μ 0) *
            δXP ((0 : Fin (d + 1)).insertNth (b 0) σ) μ +
        ∑ μ : Fin (d + 1),
          ((2⁻¹ : ℝ) * (bvpMomentumX G T V X₁ φ₁ ((0 : Fin (d + 1)).insertNth (b 0) σ) μ 0 +
            bvpMomentumX G T V X₂ φ₂ ((0 : Fin (d + 1)).insertNth (b 0) σ) μ 0)) *
            δXM ((0 : Fin (d + 1)).insertNth (b 0) σ) μ +
        (bvpMomentumφ G T X₁ φ₁ ((0 : Fin (d + 1)).insertNth (b 0) σ) 0 -
          bvpMomentumφ G T X₂ φ₂ ((0 : Fin (d + 1)).insertNth (b 0) σ) 0) *
          δφP ((0 : Fin (d + 1)).insertNth (b 0) σ) +
        ((2⁻¹ : ℝ) * (bvpMomentumφ G T X₁ φ₁ ((0 : Fin (d + 1)).insertNth (b 0) σ) 0 +
          bvpMomentumφ G T X₂ φ₂ ((0 : Fin (d + 1)).insertNth (b 0) σ) 0)) *
          δφM ((0 : Fin (d + 1)).insertNth (b 0) σ) = 0 := fun σ hσ ↦ by
    have hJ := jacobianMatrix_slice_eq_of_eq_on_hyperplane (hX₁_diff σ) (hX₂_diff σ) hconnX
      (hconn_dX σ)
    have hdφ := partialVec_slice_eq_of_eq_on_hyperplane (hφ₁_diff σ) (hφ₂_diff σ) hconnφ
      (hconn_dφ σ)
    have hXM0 := hfin_XM σ hσ
    have hφM0 := hfin_φM σ hσ
    rw [hins_eq_cons] at hXM0 hφM0 ⊢
    have hmX : ∀ μ, bvpMomentumX G T V X₁ φ₁ (Fin.cons (b 0) σ) μ 0 =
        bvpMomentumX G T V X₂ φ₂ (Fin.cons (b 0) σ) μ 0 := fun μ ↦ by
      simp only [bvpMomentumX_apply, hJ, hconnφ σ, hdφ]
    have hmφ : bvpMomentumφ G T X₁ φ₁ (Fin.cons (b 0) σ) 0 =
        bvpMomentumφ G T X₂ φ₂ (Fin.cons (b 0) σ) 0 := by
      simp only [bvpMomentumφ_apply, hJ, hdφ]
    simp_rw [hmX, hmφ, hXM0, hφM0]; simp
  have hbot : ∀ σ ∈ Icc (a ∘ (0 : Fin (d + 1)).succAbove) (b ∘ (0 : Fin (d + 1)).succAbove),
      ∑ μ : Fin (d + 1),
          (bvpMomentumX G T V X₁ φ₁ ((0 : Fin (d + 1)).insertNth (a 0) σ) μ 0 -
            bvpMomentumX G T V X₂ φ₂ ((0 : Fin (d + 1)).insertNth (a 0) σ) μ 0) *
            δXP ((0 : Fin (d + 1)).insertNth (a 0) σ) μ +
        ∑ μ : Fin (d + 1),
          ((2⁻¹ : ℝ) * (bvpMomentumX G T V X₁ φ₁ ((0 : Fin (d + 1)).insertNth (a 0) σ) μ 0 +
            bvpMomentumX G T V X₂ φ₂ ((0 : Fin (d + 1)).insertNth (a 0) σ) μ 0)) *
            δXM ((0 : Fin (d + 1)).insertNth (a 0) σ) μ +
        (bvpMomentumφ G T X₁ φ₁ ((0 : Fin (d + 1)).insertNth (a 0) σ) 0 -
          bvpMomentumφ G T X₂ φ₂ ((0 : Fin (d + 1)).insertNth (a 0) σ) 0) *
          δφP ((0 : Fin (d + 1)).insertNth (a 0) σ) +
        ((2⁻¹ : ℝ) * (bvpMomentumφ G T X₁ φ₁ ((0 : Fin (d + 1)).insertNth (a 0) σ) 0 +
          bvpMomentumφ G T X₂ φ₂ ((0 : Fin (d + 1)).insertNth (a 0) σ) 0)) *
          δφM ((0 : Fin (d + 1)).insertNth (a 0) σ) = 0 := fun σ hσ ↦ by
    simp_rw [hinit_XP σ hσ, hinit_XM σ hσ, hinit_φP σ hσ, hinit_φM σ hσ]; simp
  rw [setIntegral_congr_fun measurableSet_Icc htop, setIntegral_congr_fun measurableSet_Icc hbot]
  simp

/-- **Physical-Limit Recovery (`X_- = 0`, `φ_- = 0`, Section 2.2 lines 568–573)**: in the physical
limit `X₁ = X₂ = X` and `φ₁ = φ₂ = φ`, the `X_+` and `φ_+` Euler–Lagrange equations vanish
identically, while the `X_-` and `φ_-` Euler–Lagrange equations in
`hasDerivAt_novelIBVPAction_keldysh` reduce directly to `elOperatorX G T V X φ` and
`elOperatorφ G T V' X φ`. -/
theorem novelIBVP_physical_limit_eq_bvp {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V V' : ℝ → ℝ)
    (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (φ : (Fin (d + 1) → ℝ) → ℝ)
    (ξ : Fin (d + 1) → ℝ) :
    let X₁ := keldyshFwd X 0
    let X₂ := keldyshBwd X 0
    let φ₁ := keldyshFwd φ 0
    let φ₂ := keldyshBwd φ 0
    (∀ μ : Fin (d + 1), elOperatorX G T V X₁ φ₁ ξ μ - elOperatorX G T V X₂ φ₂ ξ μ = 0) ∧
      (elOperatorφ G T V' X₁ φ₁ ξ - elOperatorφ G T V' X₂ φ₂ ξ = 0) ∧
      (∀ μ : Fin (d + 1),
        (2⁻¹ : ℝ) * (elOperatorX G T V X₁ φ₁ ξ μ + elOperatorX G T V X₂ φ₂ ξ μ) =
          elOperatorX G T V X φ ξ μ) ∧
      ((2⁻¹ : ℝ) * (elOperatorφ G T V' X₁ φ₁ ξ + elOperatorφ G T V' X₂ φ₂ ξ) =
        elOperatorφ G T V' X φ ξ) := by
  intro X₁ X₂ φ₁ φ₂
  have hX₁ : X₁ = X := by simp [X₁, keldyshFwd]
  have hX₂ : X₂ = X := by simp [X₂, keldyshBwd]
  have hφ₁ : φ₁ = φ := by simp [φ₁, keldyshFwd]
  have hφ₂ : φ₂ = φ := by simp [φ₂, keldyshBwd]
  rw [hX₁, hX₂, hφ₁, hφ₂]
  refine ⟨fun _ ↦ sub_self _, sub_self _, fun _ ↦ by ring, by ring⟩

end SchwingerKeldyshIBVP

/-! ### 2. Continuum Lagrange-Multiplier IBVP Action & Modified Noether Charge -/

section LagrangeMultiplierIBVP

/-- Full continuum Lagrange-multiplier IBVP action `ℰ_IBVP^L` (`eq:novelactionEIVPl1`),
incorporating initial conditions (`λ, λ̃`), forward-backward connecting conditions (`γ, γ̃`, with
repaired `∂₀ X₁ - ∂₀ X₂`), and spatial Dirichlet boundary conditions (`κ, κ̃, ξ, ξ̃`, with matching
`sBCL` at `a j.succ` and `sBCR` at `b j.succ`). -/
noncomputable def novelIBVPLagrangeAction {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (a b : Fin (d + 1) → ℝ)
    (XIC dXIC : (Fin d → ℝ) → (Fin (d + 1) → ℝ)) (φIC dφIC : (Fin d → ℝ) → ℝ)
    (XsBCL XsBCR : Fin d → (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (φsBCL φsBCR : Fin d → (Fin d → ℝ) → ℝ)
    (X₁ X₂ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ₁ φ₂ : (Fin (d + 1) → ℝ) → ℝ)
    (lamX lamTildeX gamX gamTildeX : (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (lamφ lamTildeφ gamφ gamTildeφ : (Fin d → ℝ) → ℝ)
    (kapX kapTildeX xiX xiTildeX : Fin d → (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (kapφ kapTildeφ xiφ xiTildeφ : Fin d → (Fin d → ℝ) → ℝ) : ℝ :=
  novelIBVPAction G T V a b X₁ X₂ φ₁ φ₂ +
    (∫ σ in Icc (fun i : Fin d ↦ a i.succ) (fun i : Fin d ↦ b i.succ),
      (∑ μ : Fin (d + 1), lamX σ μ * (X₁ (Fin.cons (a 0) σ) μ - XIC σ μ) +
        lamφ σ * (φ₁ (Fin.cons (a 0) σ) - φIC σ) +
        ∑ μ : Fin (d + 1),
          lamTildeX σ μ * (jacobianMatrix X₁ (Fin.cons (a 0) σ) μ 0 - dXIC σ μ) +
        lamTildeφ σ * (partialVec φ₁ (Fin.cons (a 0) σ) 0 - dφIC σ) +
        ∑ μ : Fin (d + 1), gamX σ μ * (X₁ (Fin.cons (b 0) σ) μ - X₂ (Fin.cons (b 0) σ) μ) +
        gamφ σ * (φ₁ (Fin.cons (b 0) σ) - φ₂ (Fin.cons (b 0) σ)) +
        ∑ μ : Fin (d + 1), gamTildeX σ μ *
          (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ 0 -
            jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0) +
        gamTildeφ σ *
          (partialVec φ₁ (Fin.cons (b 0) σ) 0 - partialVec φ₂ (Fin.cons (b 0) σ) 0))) +
    ∑ j : Fin d,
      (∫ ζ in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
        (∑ μ : Fin (d + 1),
            kapX j ζ μ * (X₁ (j.succ.insertNth (a j.succ) ζ) μ - XsBCL j ζ μ) +
          ∑ μ : Fin (d + 1),
            xiX j ζ μ * (X₂ (j.succ.insertNth (a j.succ) ζ) μ - XsBCL j ζ μ) +
          ∑ μ : Fin (d + 1),
            kapTildeX j ζ μ * (X₁ (j.succ.insertNth (b j.succ) ζ) μ - XsBCR j ζ μ) +
          ∑ μ : Fin (d + 1),
            xiTildeX j ζ μ * (X₂ (j.succ.insertNth (b j.succ) ζ) μ - XsBCR j ζ μ) +
          kapφ j ζ * (φ₁ (j.succ.insertNth (a j.succ) ζ) - φsBCL j ζ) +
          xiφ j ζ * (φ₂ (j.succ.insertNth (a j.succ) ζ) - φsBCL j ζ) +
          kapTildeφ j ζ * (φ₁ (j.succ.insertNth (b j.succ) ζ) - φsBCR j ζ) +
          xiTildeφ j ζ * (φ₂ (j.succ.insertNth (b j.succ) ζ) - φsBCR j ζ)))

/-- Definitional unfolding lemma for `novelIBVPLagrangeAction`. -/
lemma novelIBVPLagrangeAction_def {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (a b : Fin (d + 1) → ℝ)
    (XIC dXIC : (Fin d → ℝ) → (Fin (d + 1) → ℝ)) (φIC dφIC : (Fin d → ℝ) → ℝ)
    (XsBCL XsBCR : Fin d → (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (φsBCL φsBCR : Fin d → (Fin d → ℝ) → ℝ)
    (X₁ X₂ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ₁ φ₂ : (Fin (d + 1) → ℝ) → ℝ)
    (lamX lamTildeX gamX gamTildeX : (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (lamφ lamTildeφ gamφ gamTildeφ : (Fin d → ℝ) → ℝ)
    (kapX kapTildeX xiX xiTildeX : Fin d → (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (kapφ kapTildeφ xiφ xiTildeφ : Fin d → (Fin d → ℝ) → ℝ) :
    novelIBVPLagrangeAction G T V a b XIC dXIC φIC dφIC XsBCL XsBCR φsBCL φsBCR X₁ X₂ φ₁ φ₂
      lamX lamTildeX gamX gamTildeX lamφ lamTildeφ gamφ gamTildeφ
      kapX kapTildeX xiX xiTildeX kapφ kapTildeφ xiφ xiTildeφ =
      novelIBVPAction G T V a b X₁ X₂ φ₁ φ₂ +
        (∫ σ in Icc (fun i : Fin d ↦ a i.succ) (fun i : Fin d ↦ b i.succ),
          (∑ μ : Fin (d + 1), lamX σ μ * (X₁ (Fin.cons (a 0) σ) μ - XIC σ μ) +
            lamφ σ * (φ₁ (Fin.cons (a 0) σ) - φIC σ) +
            ∑ μ : Fin (d + 1),
              lamTildeX σ μ * (jacobianMatrix X₁ (Fin.cons (a 0) σ) μ 0 - dXIC σ μ) +
            lamTildeφ σ * (partialVec φ₁ (Fin.cons (a 0) σ) 0 - dφIC σ) +
            ∑ μ : Fin (d + 1), gamX σ μ * (X₁ (Fin.cons (b 0) σ) μ - X₂ (Fin.cons (b 0) σ) μ) +
            gamφ σ * (φ₁ (Fin.cons (b 0) σ) - φ₂ (Fin.cons (b 0) σ)) +
            ∑ μ : Fin (d + 1), gamTildeX σ μ *
              (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ 0 -
                jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0) +
            gamTildeφ σ *
              (partialVec φ₁ (Fin.cons (b 0) σ) 0 - partialVec φ₂ (Fin.cons (b 0) σ) 0))) +
        ∑ j : Fin d,
          (∫ ζ in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
            (∑ μ : Fin (d + 1),
                kapX j ζ μ * (X₁ (j.succ.insertNth (a j.succ) ζ) μ - XsBCL j ζ μ) +
              ∑ μ : Fin (d + 1),
                xiX j ζ μ * (X₂ (j.succ.insertNth (a j.succ) ζ) μ - XsBCL j ζ μ) +
              ∑ μ : Fin (d + 1),
                kapTildeX j ζ μ * (X₁ (j.succ.insertNth (b j.succ) ζ) μ - XsBCR j ζ μ) +
              ∑ μ : Fin (d + 1),
                xiTildeX j ζ μ * (X₂ (j.succ.insertNth (b j.succ) ζ) μ - XsBCR j ζ μ) +
              kapφ j ζ * (φ₁ (j.succ.insertNth (a j.succ) ζ) - φsBCL j ζ) +
              xiφ j ζ * (φ₂ (j.succ.insertNth (a j.succ) ζ) - φsBCL j ζ) +
              kapTildeφ j ζ * (φ₁ (j.succ.insertNth (b j.succ) ζ) - φsBCR j ζ) +
              xiTildeφ j ζ * (φ₂ (j.succ.insertNth (b j.succ) ζ) - φsBCR j ζ))) := rfl

/-- **Initial scalar multiplier variation (`eq:novelactionEIVPl1`)**: varying `lamφ` linearly
around arbitrary fixed background multipliers `(lamX ... xiTildeφ)` yields the exact initial-face
boundary integral of `δlamφ * (φ₁(a 0, σ) - φIC σ)`. -/
theorem novelIBVPLagrange_multiplier_stationarity {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (a b : Fin (d + 1) → ℝ)
    (XIC dXIC : (Fin d → ℝ) → (Fin (d + 1) → ℝ)) (φIC dφIC : (Fin d → ℝ) → ℝ)
    (XsBCL XsBCR : Fin d → (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (φsBCL φsBCR : Fin d → (Fin d → ℝ) → ℝ)
    (X₁ X₂ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ₁ φ₂ : (Fin (d + 1) → ℝ) → ℝ)
    (lamX lamTildeX gamX gamTildeX : (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (lamφ lamTildeφ gamφ gamTildeφ : (Fin d → ℝ) → ℝ)
    (kapX kapTildeX xiX xiTildeX : Fin d → (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (kapφ kapTildeφ xiφ xiTildeφ : Fin d → (Fin d → ℝ) → ℝ)
    (δlamφ : (Fin d → ℝ) → ℝ)
    (hbase : IntegrableOn (fun σ ↦
        ∑ μ : Fin (d + 1), lamX σ μ * (X₁ (Fin.cons (a 0) σ) μ - XIC σ μ) +
          lamφ σ * (φ₁ (Fin.cons (a 0) σ) - φIC σ) +
          ∑ μ : Fin (d + 1),
            lamTildeX σ μ * (jacobianMatrix X₁ (Fin.cons (a 0) σ) μ 0 - dXIC σ μ) +
          lamTildeφ σ * (partialVec φ₁ (Fin.cons (a 0) σ) 0 - dφIC σ) +
          ∑ μ : Fin (d + 1), gamX σ μ * (X₁ (Fin.cons (b 0) σ) μ - X₂ (Fin.cons (b 0) σ) μ) +
          gamφ σ * (φ₁ (Fin.cons (b 0) σ) - φ₂ (Fin.cons (b 0) σ)) +
          ∑ μ : Fin (d + 1), gamTildeX σ μ *
            (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ 0 -
              jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0) +
          gamTildeφ σ *
            (partialVec φ₁ (Fin.cons (b 0) σ) 0 - partialVec φ₂ (Fin.cons (b 0) σ) 0))
      (Icc (fun i : Fin d ↦ a i.succ) (fun i : Fin d ↦ b i.succ)) volume)
    (hδ : IntegrableOn (fun σ ↦ δlamφ σ * (φ₁ (Fin.cons (a 0) σ) - φIC σ))
      (Icc (fun i : Fin d ↦ a i.succ) (fun i : Fin d ↦ b i.succ)) volume) :
    HasDerivAt
      (fun ε : ℝ ↦ novelIBVPLagrangeAction G T V a b XIC dXIC φIC dφIC XsBCL XsBCR φsBCL φsBCR
        X₁ X₂ φ₁ φ₂ lamX lamTildeX gamX gamTildeX (fun σ ↦ lamφ σ + ε * δlamφ σ) lamTildeφ
        gamφ gamTildeφ kapX kapTildeX xiX xiTildeX kapφ kapTildeφ xiφ xiTildeφ)
      (∫ σ in Icc (fun i : Fin d ↦ a i.succ) (fun i : Fin d ↦ b i.succ),
        δlamφ σ * (φ₁ (Fin.cons (a 0) σ) - φIC σ)) 0 := by
  have hlin : (fun ε : ℝ ↦
      novelIBVPLagrangeAction G T V a b XIC dXIC φIC dφIC XsBCL XsBCR φsBCL φsBCR
        X₁ X₂ φ₁ φ₂ lamX lamTildeX gamX gamTildeX (fun σ ↦ lamφ σ + ε * δlamφ σ) lamTildeφ
        gamφ gamTildeφ kapX kapTildeX xiX xiTildeX kapφ kapTildeφ xiφ xiTildeφ) =
      fun ε : ℝ ↦
        novelIBVPLagrangeAction G T V a b XIC dXIC φIC dφIC XsBCL XsBCR φsBCL φsBCR
          X₁ X₂ φ₁ φ₂ lamX lamTildeX gamX gamTildeX lamφ lamTildeφ gamφ gamTildeφ
          kapX kapTildeX xiX xiTildeX kapφ kapTildeφ xiφ xiTildeφ +
          ε * ∫ σ in Icc (fun i : Fin d ↦ a i.succ) (fun i : Fin d ↦ b i.succ),
            δlamφ σ * (φ₁ (Fin.cons (a 0) σ) - φIC σ) := by
    ext ε
    rw [novelIBVPLagrangeAction_def, novelIBVPLagrangeAction_def]
    have hcongr : ∀ σ : Fin d → ℝ,
        (∑ μ : Fin (d + 1), lamX σ μ * (X₁ (Fin.cons (a 0) σ) μ - XIC σ μ) +
          (lamφ σ + ε * δlamφ σ) * (φ₁ (Fin.cons (a 0) σ) - φIC σ) +
          ∑ μ : Fin (d + 1),
            lamTildeX σ μ * (jacobianMatrix X₁ (Fin.cons (a 0) σ) μ 0 - dXIC σ μ) +
          lamTildeφ σ * (partialVec φ₁ (Fin.cons (a 0) σ) 0 - dφIC σ) +
          ∑ μ : Fin (d + 1), gamX σ μ * (X₁ (Fin.cons (b 0) σ) μ - X₂ (Fin.cons (b 0) σ) μ) +
          gamφ σ * (φ₁ (Fin.cons (b 0) σ) - φ₂ (Fin.cons (b 0) σ)) +
          ∑ μ : Fin (d + 1), gamTildeX σ μ *
            (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ 0 -
              jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0) +
          gamTildeφ σ *
            (partialVec φ₁ (Fin.cons (b 0) σ) 0 - partialVec φ₂ (Fin.cons (b 0) σ) 0)) =
        (∑ μ : Fin (d + 1), lamX σ μ * (X₁ (Fin.cons (a 0) σ) μ - XIC σ μ) +
          lamφ σ * (φ₁ (Fin.cons (a 0) σ) - φIC σ) +
          ∑ μ : Fin (d + 1),
            lamTildeX σ μ * (jacobianMatrix X₁ (Fin.cons (a 0) σ) μ 0 - dXIC σ μ) +
          lamTildeφ σ * (partialVec φ₁ (Fin.cons (a 0) σ) 0 - dφIC σ) +
          ∑ μ : Fin (d + 1), gamX σ μ * (X₁ (Fin.cons (b 0) σ) μ - X₂ (Fin.cons (b 0) σ) μ) +
          gamφ σ * (φ₁ (Fin.cons (b 0) σ) - φ₂ (Fin.cons (b 0) σ)) +
          ∑ μ : Fin (d + 1), gamTildeX σ μ *
            (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ 0 -
              jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0) +
          gamTildeφ σ *
            (partialVec φ₁ (Fin.cons (b 0) σ) 0 - partialVec φ₂ (Fin.cons (b 0) σ) 0)) +
          ε * (δlamφ σ * (φ₁ (Fin.cons (a 0) σ) - φIC σ)) := fun σ ↦ by ring
    simp_rw [hcongr]
    rw [integral_add hbase (hδ.const_mul ε), integral_const_mul]
    ring
  rw [hlin]
  exact ((hasDerivAt_const (0 : ℝ) _).add
    ((hasDerivAt_id (0 : ℝ)).mul_const _)).congr_deriv (by ring)

/-- **Connecting coordinate-velocity multiplier variation (`eq:novelactionEIVPl1`)**: varying
component `μ₀` of `gamTildeX` linearly around arbitrary fixed background multipliers yields the
final-slice connecting velocity integral `∫ σ, δgamTildeX σ * (∂₀ X₁(b 0, σ) μ₀ - ∂₀ X₂(b 0, σ)
μ₀)`. -/
theorem novelIBVPLagrange_gamTildeX_stationarity {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (a b : Fin (d + 1) → ℝ)
    (XIC dXIC : (Fin d → ℝ) → (Fin (d + 1) → ℝ)) (φIC dφIC : (Fin d → ℝ) → ℝ)
    (XsBCL XsBCR : Fin d → (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (φsBCL φsBCR : Fin d → (Fin d → ℝ) → ℝ)
    (X₁ X₂ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ₁ φ₂ : (Fin (d + 1) → ℝ) → ℝ)
    (lamX lamTildeX gamX gamTildeX : (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (lamφ lamTildeφ gamφ gamTildeφ : (Fin d → ℝ) → ℝ)
    (kapX kapTildeX xiX xiTildeX : Fin d → (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (kapφ kapTildeφ xiφ xiTildeφ : Fin d → (Fin d → ℝ) → ℝ)
    (μ₀ : Fin (d + 1)) (δgamTildeX : (Fin d → ℝ) → ℝ)
    (hbase : IntegrableOn (fun σ ↦
        ∑ μ : Fin (d + 1), lamX σ μ * (X₁ (Fin.cons (a 0) σ) μ - XIC σ μ) +
          lamφ σ * (φ₁ (Fin.cons (a 0) σ) - φIC σ) +
          ∑ μ : Fin (d + 1),
            lamTildeX σ μ * (jacobianMatrix X₁ (Fin.cons (a 0) σ) μ 0 - dXIC σ μ) +
          lamTildeφ σ * (partialVec φ₁ (Fin.cons (a 0) σ) 0 - dφIC σ) +
          ∑ μ : Fin (d + 1), gamX σ μ * (X₁ (Fin.cons (b 0) σ) μ - X₂ (Fin.cons (b 0) σ) μ) +
          gamφ σ * (φ₁ (Fin.cons (b 0) σ) - φ₂ (Fin.cons (b 0) σ)) +
          ∑ μ : Fin (d + 1), gamTildeX σ μ *
            (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ 0 -
              jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0) +
          gamTildeφ σ *
            (partialVec φ₁ (Fin.cons (b 0) σ) 0 - partialVec φ₂ (Fin.cons (b 0) σ) 0))
      (Icc (fun i : Fin d ↦ a i.succ) (fun i : Fin d ↦ b i.succ)) volume)
    (hδ : IntegrableOn (fun σ ↦ δgamTildeX σ *
        (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ₀ 0 - jacobianMatrix X₂ (Fin.cons (b 0) σ) μ₀ 0))
      (Icc (fun i : Fin d ↦ a i.succ) (fun i : Fin d ↦ b i.succ)) volume) :
    HasDerivAt
      (fun ε : ℝ ↦ novelIBVPLagrangeAction G T V a b XIC dXIC φIC dφIC XsBCL XsBCR φsBCL φsBCR
        X₁ X₂ φ₁ φ₂ lamX lamTildeX gamX
        (fun σ μ ↦ if μ = μ₀ then gamTildeX σ μ + ε * δgamTildeX σ else gamTildeX σ μ)
        lamφ lamTildeφ gamφ gamTildeφ kapX kapTildeX xiX xiTildeX kapφ kapTildeφ xiφ xiTildeφ)
      (∫ σ in Icc (fun i : Fin d ↦ a i.succ) (fun i : Fin d ↦ b i.succ),
        δgamTildeX σ * (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ₀ 0 -
          jacobianMatrix X₂ (Fin.cons (b 0) σ) μ₀ 0)) 0 := by
  have hlin : (fun ε : ℝ ↦
      novelIBVPLagrangeAction G T V a b XIC dXIC φIC dφIC XsBCL XsBCR φsBCL φsBCR
        X₁ X₂ φ₁ φ₂ lamX lamTildeX gamX
        (fun σ μ ↦ if μ = μ₀ then gamTildeX σ μ + ε * δgamTildeX σ else gamTildeX σ μ)
        lamφ lamTildeφ gamφ gamTildeφ kapX kapTildeX xiX xiTildeX kapφ kapTildeφ xiφ xiTildeφ) =
      fun ε : ℝ ↦
        novelIBVPLagrangeAction G T V a b XIC dXIC φIC dφIC XsBCL XsBCR φsBCL φsBCR
          X₁ X₂ φ₁ φ₂ lamX lamTildeX gamX gamTildeX lamφ lamTildeφ gamφ gamTildeφ
          kapX kapTildeX xiX xiTildeX kapφ kapTildeφ xiφ xiTildeφ +
          ε * ∫ σ in Icc (fun i : Fin d ↦ a i.succ) (fun i : Fin d ↦ b i.succ),
            δgamTildeX σ * (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ₀ 0 -
              jacobianMatrix X₂ (Fin.cons (b 0) σ) μ₀ 0) := by
    ext ε
    rw [novelIBVPLagrangeAction_def, novelIBVPLagrangeAction_def]
    have hsum : ∀ σ : Fin d → ℝ,
        (∑ μ : Fin (d + 1),
          (if μ = μ₀ then gamTildeX σ μ + ε * δgamTildeX σ else gamTildeX σ μ) *
            (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ 0 -
              jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0)) =
        (∑ μ : Fin (d + 1), gamTildeX σ μ *
          (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ 0 -
            jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0)) +
          ε * (δgamTildeX σ * (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ₀ 0 -
            jacobianMatrix X₂ (Fin.cons (b 0) σ) μ₀ 0)) := fun σ ↦ by
      have hdiff : ∀ μ : Fin (d + 1),
          (if μ = μ₀ then gamTildeX σ μ + ε * δgamTildeX σ else gamTildeX σ μ) *
            (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ 0 -
              jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0) =
          gamTildeX σ μ * (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ 0 -
              jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0) +
            if μ = μ₀ then ε * (δgamTildeX σ * (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ 0 -
              jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0)) else 0 := fun μ ↦ by
        split_ifs <;> ring
      simp only [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hsum]
    have hcongr : ∀ σ : Fin d → ℝ,
        (∑ μ : Fin (d + 1), lamX σ μ * (X₁ (Fin.cons (a 0) σ) μ - XIC σ μ) +
          lamφ σ * (φ₁ (Fin.cons (a 0) σ) - φIC σ) +
          ∑ μ : Fin (d + 1),
            lamTildeX σ μ * (jacobianMatrix X₁ (Fin.cons (a 0) σ) μ 0 - dXIC σ μ) +
          lamTildeφ σ * (partialVec φ₁ (Fin.cons (a 0) σ) 0 - dφIC σ) +
          ∑ μ : Fin (d + 1), gamX σ μ * (X₁ (Fin.cons (b 0) σ) μ - X₂ (Fin.cons (b 0) σ) μ) +
          gamφ σ * (φ₁ (Fin.cons (b 0) σ) - φ₂ (Fin.cons (b 0) σ)) +
          ((∑ μ : Fin (d + 1), gamTildeX σ μ *
              (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ 0 -
                jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0)) +
            ε * (δgamTildeX σ * (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ₀ 0 -
              jacobianMatrix X₂ (Fin.cons (b 0) σ) μ₀ 0))) +
          gamTildeφ σ *
            (partialVec φ₁ (Fin.cons (b 0) σ) 0 - partialVec φ₂ (Fin.cons (b 0) σ) 0)) =
        (∑ μ : Fin (d + 1), lamX σ μ * (X₁ (Fin.cons (a 0) σ) μ - XIC σ μ) +
          lamφ σ * (φ₁ (Fin.cons (a 0) σ) - φIC σ) +
          ∑ μ : Fin (d + 1),
            lamTildeX σ μ * (jacobianMatrix X₁ (Fin.cons (a 0) σ) μ 0 - dXIC σ μ) +
          lamTildeφ σ * (partialVec φ₁ (Fin.cons (a 0) σ) 0 - dφIC σ) +
          ∑ μ : Fin (d + 1), gamX σ μ * (X₁ (Fin.cons (b 0) σ) μ - X₂ (Fin.cons (b 0) σ) μ) +
          gamφ σ * (φ₁ (Fin.cons (b 0) σ) - φ₂ (Fin.cons (b 0) σ)) +
          ∑ μ : Fin (d + 1), gamTildeX σ μ *
            (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ 0 -
              jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0) +
          gamTildeφ σ *
            (partialVec φ₁ (Fin.cons (b 0) σ) 0 - partialVec φ₂ (Fin.cons (b 0) σ) 0)) +
          ε * (δgamTildeX σ * (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ₀ 0 -
            jacobianMatrix X₂ (Fin.cons (b 0) σ) μ₀ 0)) := fun σ ↦ by ring
    simp_rw [hcongr]
    rw [integral_add hbase (hδ.const_mul ε), integral_const_mul]
    ring
  rw [hlin]
  exact ((hasDerivAt_const (0 : ℝ) _).add
    ((hasDerivAt_id (0 : ℝ)).mul_const _)).congr_deriv (by ring)

/-- **Spatial Dirichlet scalar multiplier variation (`eq:novelactionEIVPl1`)**: varying `kapφ j₀`
on spatial face `j₀` linearly around arbitrary fixed background multipliers yields the face
boundary integral `∫ ζ, δkapφ ζ * (φ₁(j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ)`. -/
theorem novelIBVPLagrange_kapφ_stationarity {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (a b : Fin (d + 1) → ℝ)
    (XIC dXIC : (Fin d → ℝ) → (Fin (d + 1) → ℝ)) (φIC dφIC : (Fin d → ℝ) → ℝ)
    (XsBCL XsBCR : Fin d → (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (φsBCL φsBCR : Fin d → (Fin d → ℝ) → ℝ)
    (X₁ X₂ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ₁ φ₂ : (Fin (d + 1) → ℝ) → ℝ)
    (lamX lamTildeX gamX gamTildeX : (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (lamφ lamTildeφ gamφ gamTildeφ : (Fin d → ℝ) → ℝ)
    (kapX kapTildeX xiX xiTildeX : Fin d → (Fin d → ℝ) → (Fin (d + 1) → ℝ))
    (kapφ kapTildeφ xiφ xiTildeφ : Fin d → (Fin d → ℝ) → ℝ)
    (j₀ : Fin d) (δkapφ : (Fin d → ℝ) → ℝ)
    (hbase : IntegrableOn (fun ζ ↦
        ∑ μ : Fin (d + 1),
            kapX j₀ ζ μ * (X₁ (j₀.succ.insertNth (a j₀.succ) ζ) μ - XsBCL j₀ ζ μ) +
          ∑ μ : Fin (d + 1),
            xiX j₀ ζ μ * (X₂ (j₀.succ.insertNth (a j₀.succ) ζ) μ - XsBCL j₀ ζ μ) +
          ∑ μ : Fin (d + 1),
            kapTildeX j₀ ζ μ * (X₁ (j₀.succ.insertNth (b j₀.succ) ζ) μ - XsBCR j₀ ζ μ) +
          ∑ μ : Fin (d + 1),
            xiTildeX j₀ ζ μ * (X₂ (j₀.succ.insertNth (b j₀.succ) ζ) μ - XsBCR j₀ ζ μ) +
          kapφ j₀ ζ * (φ₁ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ) +
          xiφ j₀ ζ * (φ₂ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ) +
          kapTildeφ j₀ ζ * (φ₁ (j₀.succ.insertNth (b j₀.succ) ζ) - φsBCR j₀ ζ) +
          xiTildeφ j₀ ζ * (φ₂ (j₀.succ.insertNth (b j₀.succ) ζ) - φsBCR j₀ ζ))
      (Icc (a ∘ j₀.succ.succAbove) (b ∘ j₀.succ.succAbove)) volume)
    (hδ : IntegrableOn (fun ζ ↦
        δkapφ ζ * (φ₁ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ))
      (Icc (a ∘ j₀.succ.succAbove) (b ∘ j₀.succ.succAbove)) volume) :
    HasDerivAt
      (fun ε : ℝ ↦ novelIBVPLagrangeAction G T V a b XIC dXIC φIC dφIC XsBCL XsBCR φsBCL φsBCR
        X₁ X₂ φ₁ φ₂ lamX lamTildeX gamX gamTildeX lamφ lamTildeφ gamφ gamTildeφ
        kapX kapTildeX xiX xiTildeX
        (fun j ζ ↦ if j = j₀ then kapφ j ζ + ε * δkapφ ζ else kapφ j ζ)
        kapTildeφ xiφ xiTildeφ)
      (∫ ζ in Icc (a ∘ j₀.succ.succAbove) (b ∘ j₀.succ.succAbove),
        δkapφ ζ * (φ₁ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ)) 0 := by
  have hlin : (fun ε : ℝ ↦
      novelIBVPLagrangeAction G T V a b XIC dXIC φIC dφIC XsBCL XsBCR φsBCL φsBCR
        X₁ X₂ φ₁ φ₂ lamX lamTildeX gamX gamTildeX lamφ lamTildeφ gamφ gamTildeφ
        kapX kapTildeX xiX xiTildeX
        (fun j ζ ↦ if j = j₀ then kapφ j ζ + ε * δkapφ ζ else kapφ j ζ)
        kapTildeφ xiφ xiTildeφ) =
      fun ε : ℝ ↦
        novelIBVPLagrangeAction G T V a b XIC dXIC φIC dφIC XsBCL XsBCR φsBCL φsBCR
          X₁ X₂ φ₁ φ₂ lamX lamTildeX gamX gamTildeX lamφ lamTildeφ gamφ gamTildeφ
          kapX kapTildeX xiX xiTildeX kapφ kapTildeφ xiφ xiTildeφ +
          ε * ∫ ζ in Icc (a ∘ j₀.succ.succAbove) (b ∘ j₀.succ.succAbove),
            δkapφ ζ * (φ₁ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ) := by
    ext ε
    rw [novelIBVPLagrangeAction_def, novelIBVPLagrangeAction_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase (f := fun j : Fin d ↦
        ∫ ζ in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove), _) _ (Finset.mem_univ j₀)]
    have hrest : (∑ j ∈ Finset.univ.erase j₀,
        ∫ ζ in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
          (∑ μ : Fin (d + 1),
              kapX j ζ μ * (X₁ (j.succ.insertNth (a j.succ) ζ) μ - XsBCL j ζ μ) +
            ∑ μ : Fin (d + 1),
              xiX j ζ μ * (X₂ (j.succ.insertNth (a j.succ) ζ) μ - XsBCL j ζ μ) +
            ∑ μ : Fin (d + 1),
              kapTildeX j ζ μ * (X₁ (j.succ.insertNth (b j.succ) ζ) μ - XsBCR j ζ μ) +
            ∑ μ : Fin (d + 1),
              xiTildeX j ζ μ * (X₂ (j.succ.insertNth (b j.succ) ζ) μ - XsBCR j ζ μ) +
            (if j = j₀ then kapφ j ζ + ε * δkapφ ζ else kapφ j ζ) *
              (φ₁ (j.succ.insertNth (a j.succ) ζ) - φsBCL j ζ) +
            xiφ j ζ * (φ₂ (j.succ.insertNth (a j.succ) ζ) - φsBCL j ζ) +
            kapTildeφ j ζ * (φ₁ (j.succ.insertNth (b j.succ) ζ) - φsBCR j ζ) +
            xiTildeφ j ζ * (φ₂ (j.succ.insertNth (b j.succ) ζ) - φsBCR j ζ))) =
        ∑ j ∈ Finset.univ.erase j₀,
          ∫ ζ in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
            (∑ μ : Fin (d + 1),
                kapX j ζ μ * (X₁ (j.succ.insertNth (a j.succ) ζ) μ - XsBCL j ζ μ) +
              ∑ μ : Fin (d + 1),
                xiX j ζ μ * (X₂ (j.succ.insertNth (a j.succ) ζ) μ - XsBCL j ζ μ) +
              ∑ μ : Fin (d + 1),
                kapTildeX j ζ μ * (X₁ (j.succ.insertNth (b j.succ) ζ) μ - XsBCR j ζ μ) +
              ∑ μ : Fin (d + 1),
                xiTildeX j ζ μ * (X₂ (j.succ.insertNth (b j.succ) ζ) μ - XsBCR j ζ μ) +
              kapφ j ζ * (φ₁ (j.succ.insertNth (a j.succ) ζ) - φsBCL j ζ) +
              xiφ j ζ * (φ₂ (j.succ.insertNth (a j.succ) ζ) - φsBCL j ζ) +
              kapTildeφ j ζ * (φ₁ (j.succ.insertNth (b j.succ) ζ) - φsBCR j ζ) +
              xiTildeφ j ζ * (φ₂ (j.succ.insertNth (b j.succ) ζ) - φsBCR j ζ)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]
    have hj0_congr : ∀ ζ : Fin d → ℝ,
        (∑ μ : Fin (d + 1),
            kapX j₀ ζ μ * (X₁ (j₀.succ.insertNth (a j₀.succ) ζ) μ - XsBCL j₀ ζ μ) +
          ∑ μ : Fin (d + 1),
            xiX j₀ ζ μ * (X₂ (j₀.succ.insertNth (a j₀.succ) ζ) μ - XsBCL j₀ ζ μ) +
          ∑ μ : Fin (d + 1),
            kapTildeX j₀ ζ μ * (X₁ (j₀.succ.insertNth (b j₀.succ) ζ) μ - XsBCR j₀ ζ μ) +
          ∑ μ : Fin (d + 1),
            xiTildeX j₀ ζ μ * (X₂ (j₀.succ.insertNth (b j₀.succ) ζ) μ - XsBCR j₀ ζ μ) +
          (if j₀ = j₀ then kapφ j₀ ζ + ε * δkapφ ζ else kapφ j₀ ζ) *
            (φ₁ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ) +
          xiφ j₀ ζ * (φ₂ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ) +
          kapTildeφ j₀ ζ * (φ₁ (j₀.succ.insertNth (b j₀.succ) ζ) - φsBCR j₀ ζ) +
          xiTildeφ j₀ ζ * (φ₂ (j₀.succ.insertNth (b j₀.succ) ζ) - φsBCR j₀ ζ)) =
        (∑ μ : Fin (d + 1),
            kapX j₀ ζ μ * (X₁ (j₀.succ.insertNth (a j₀.succ) ζ) μ - XsBCL j₀ ζ μ) +
          ∑ μ : Fin (d + 1),
            xiX j₀ ζ μ * (X₂ (j₀.succ.insertNth (a j₀.succ) ζ) μ - XsBCL j₀ ζ μ) +
          ∑ μ : Fin (d + 1),
            kapTildeX j₀ ζ μ * (X₁ (j₀.succ.insertNth (b j₀.succ) ζ) μ - XsBCR j₀ ζ μ) +
          ∑ μ : Fin (d + 1),
            xiTildeX j₀ ζ μ * (X₂ (j₀.succ.insertNth (b j₀.succ) ζ) μ - XsBCR j₀ ζ μ) +
          kapφ j₀ ζ * (φ₁ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ) +
          xiφ j₀ ζ * (φ₂ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ) +
          kapTildeφ j₀ ζ * (φ₁ (j₀.succ.insertNth (b j₀.succ) ζ) - φsBCR j₀ ζ) +
          xiTildeφ j₀ ζ * (φ₂ (j₀.succ.insertNth (b j₀.succ) ζ) - φsBCR j₀ ζ)) +
          ε * (δkapφ ζ * (φ₁ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ)) := fun ζ ↦ by
      simp only [↓reduceIte]; ring
    have hj0_int : (∫ ζ in Icc (a ∘ j₀.succ.succAbove) (b ∘ j₀.succ.succAbove),
        (∑ μ : Fin (d + 1),
            kapX j₀ ζ μ * (X₁ (j₀.succ.insertNth (a j₀.succ) ζ) μ - XsBCL j₀ ζ μ) +
          ∑ μ : Fin (d + 1),
            xiX j₀ ζ μ * (X₂ (j₀.succ.insertNth (a j₀.succ) ζ) μ - XsBCL j₀ ζ μ) +
          ∑ μ : Fin (d + 1),
            kapTildeX j₀ ζ μ * (X₁ (j₀.succ.insertNth (b j₀.succ) ζ) μ - XsBCR j₀ ζ μ) +
          ∑ μ : Fin (d + 1),
            xiTildeX j₀ ζ μ * (X₂ (j₀.succ.insertNth (b j₀.succ) ζ) μ - XsBCR j₀ ζ μ) +
          (if j₀ = j₀ then kapφ j₀ ζ + ε * δkapφ ζ else kapφ j₀ ζ) *
            (φ₁ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ) +
          xiφ j₀ ζ * (φ₂ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ) +
          kapTildeφ j₀ ζ * (φ₁ (j₀.succ.insertNth (b j₀.succ) ζ) - φsBCR j₀ ζ) +
          xiTildeφ j₀ ζ * (φ₂ (j₀.succ.insertNth (b j₀.succ) ζ) - φsBCR j₀ ζ))) =
        (∫ ζ in Icc (a ∘ j₀.succ.succAbove) (b ∘ j₀.succ.succAbove),
          (∑ μ : Fin (d + 1),
              kapX j₀ ζ μ * (X₁ (j₀.succ.insertNth (a j₀.succ) ζ) μ - XsBCL j₀ ζ μ) +
            ∑ μ : Fin (d + 1),
              xiX j₀ ζ μ * (X₂ (j₀.succ.insertNth (a j₀.succ) ζ) μ - XsBCL j₀ ζ μ) +
            ∑ μ : Fin (d + 1),
              kapTildeX j₀ ζ μ * (X₁ (j₀.succ.insertNth (b j₀.succ) ζ) μ - XsBCR j₀ ζ μ) +
            ∑ μ : Fin (d + 1),
              xiTildeX j₀ ζ μ * (X₂ (j₀.succ.insertNth (b j₀.succ) ζ) μ - XsBCR j₀ ζ μ) +
            kapφ j₀ ζ * (φ₁ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ) +
            xiφ j₀ ζ * (φ₂ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ) +
            kapTildeφ j₀ ζ * (φ₁ (j₀.succ.insertNth (b j₀.succ) ζ) - φsBCR j₀ ζ) +
            xiTildeφ j₀ ζ * (φ₂ (j₀.succ.insertNth (b j₀.succ) ζ) - φsBCR j₀ ζ))) +
        ε * ∫ ζ in Icc (a ∘ j₀.succ.succAbove) (b ∘ j₀.succ.succAbove),
          δkapφ ζ * (φ₁ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ) := by
      rw [setIntegral_congr_fun measurableSet_Icc fun ζ _ ↦ hj0_congr ζ,
        integral_add hbase (hδ.const_mul ε), integral_const_mul]
    rw [hj0_int, hrest]
    ring
  rw [hlin]
  exact ((hasDerivAt_const (0 : ℝ) _).add
    ((hasDerivAt_id (0 : ℝ)).mul_const _)).congr_deriv (by ring)

/-- **Pointwise initial-condition recovery (`eq:novelactionEIVPl1`)**: for `d = m + 1 ≥ 1`
spatial dimensions, if `φ₁(a 0, ·)` and `φIC` are continuous on `Icc (fun i ↦ a i.succ) (fun i ↦
b i.succ)` and `novelIBVPLagrangeAction` is stationary against all interior-supported `C^1`
variations `δlamφ`, then `φ₁ (Fin.cons (a 0) σ) = φIC σ` pointwise on the initial face. -/
theorem novelIBVPLagrange_initial_constraint_eq_of_stationary {m : ℕ}
    (G : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    {a b : Fin (m + 2) → ℝ} (hlt : ∀ i : Fin (m + 1), a i.succ < b i.succ)
    (XIC dXIC : (Fin (m + 1) → ℝ) → (Fin (m + 2) → ℝ)) (φIC dφIC : (Fin (m + 1) → ℝ) → ℝ)
    (XsBCL XsBCR : Fin (m + 1) → (Fin (m + 1) → ℝ) → (Fin (m + 2) → ℝ))
    (φsBCL φsBCR : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ)
    (X₁ X₂ : (Fin (m + 2) → ℝ) → (Fin (m + 2) → ℝ))
    (φ₁ φ₂ : (Fin (m + 2) → ℝ) → ℝ)
    (lamX lamTildeX gamX gamTildeX : (Fin (m + 1) → ℝ) → (Fin (m + 2) → ℝ))
    (lamφ lamTildeφ gamφ gamTildeφ : (Fin (m + 1) → ℝ) → ℝ)
    (kapX kapTildeX xiX xiTildeX : Fin (m + 1) → (Fin (m + 1) → ℝ) → (Fin (m + 2) → ℝ))
    (kapφ kapTildeφ xiφ xiTildeφ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ)
    (hφ₁ : ContinuousOn (fun σ : Fin (m + 1) → ℝ ↦ φ₁ (Fin.cons (a 0) σ))
      (Icc (fun i : Fin (m + 1) ↦ a i.succ) (fun i : Fin (m + 1) ↦ b i.succ)))
    (hφIC : ContinuousOn φIC
      (Icc (fun i : Fin (m + 1) ↦ a i.succ) (fun i : Fin (m + 1) ↦ b i.succ)))
    (hbase : IntegrableOn (fun σ ↦
        ∑ μ : Fin (m + 2), lamX σ μ * (X₁ (Fin.cons (a 0) σ) μ - XIC σ μ) +
          lamφ σ * (φ₁ (Fin.cons (a 0) σ) - φIC σ) +
          ∑ μ : Fin (m + 2),
            lamTildeX σ μ * (jacobianMatrix X₁ (Fin.cons (a 0) σ) μ 0 - dXIC σ μ) +
          lamTildeφ σ * (partialVec φ₁ (Fin.cons (a 0) σ) 0 - dφIC σ) +
          ∑ μ : Fin (m + 2), gamX σ μ * (X₁ (Fin.cons (b 0) σ) μ - X₂ (Fin.cons (b 0) σ) μ) +
          gamφ σ * (φ₁ (Fin.cons (b 0) σ) - φ₂ (Fin.cons (b 0) σ)) +
          ∑ μ : Fin (m + 2), gamTildeX σ μ *
            (jacobianMatrix X₁ (Fin.cons (b 0) σ) μ 0 -
              jacobianMatrix X₂ (Fin.cons (b 0) σ) μ 0) +
          gamTildeφ σ *
            (partialVec φ₁ (Fin.cons (b 0) σ) 0 - partialVec φ₂ (Fin.cons (b 0) σ) 0))
      (Icc (fun i : Fin (m + 1) ↦ a i.succ) (fun i : Fin (m + 1) ↦ b i.succ)) volume)
    (hstat : ∀ δlamφ : (Fin (m + 1) → ℝ) → ℝ, ContDiff ℝ 1 δlamφ →
      (∀ σ, σ ∉ (pi Set.univ fun i : Fin (m + 1) ↦ Ioo (a i.succ) (b i.succ)) → δlamφ σ = 0) →
      deriv (fun ε : ℝ ↦ novelIBVPLagrangeAction G T V a b XIC dXIC φIC dφIC XsBCL XsBCR φsBCL
        φsBCR X₁ X₂ φ₁ φ₂ lamX lamTildeX gamX gamTildeX (fun σ ↦ lamφ σ + ε * δlamφ σ) lamTildeφ
        gamφ gamTildeφ kapX kapTildeX xiX xiTildeX kapφ kapTildeφ xiφ xiTildeφ) 0 = 0) :
    ∀ σ ∈ Icc (fun i : Fin (m + 1) ↦ a i.succ) (fun i : Fin (m + 1) ↦ b i.succ),
      φ₁ (Fin.cons (a 0) σ) = φIC σ := by
  let a_s : Fin (m + 1) → ℝ := fun i ↦ a i.succ
  let b_s : Fin (m + 1) → ℝ := fun i ↦ b i.succ
  let r : (Fin (m + 1) → ℝ) → ℝ := fun σ ↦ φ₁ (Fin.cons (a 0) σ) - φIC σ
  have hr_cont : ContinuousOn r (Icc a_s b_s) := hφ₁.sub hφIC
  have hr0 := eq_zero_on_Icc_of_integral_mul_bump_eq_zero hlt hr_cont fun η hη hsupp ↦ by
    have hη_cont : ContinuousOn η (Icc a_s b_s) := hη.continuous.continuousOn
    have hint : IntegrableOn (fun σ ↦ η σ * r σ) (Icc a_s b_s) volume :=
      (hη_cont.mul hr_cont).integrableOn_Icc
    have hd := novelIBVPLagrange_multiplier_stationarity G T V a b XIC dXIC φIC dφIC XsBCL XsBCR
      φsBCL φsBCR X₁ X₂ φ₁ φ₂ lamX lamTildeX gamX gamTildeX lamφ lamTildeφ gamφ gamTildeφ
      kapX kapTildeX xiX xiTildeX kapφ kapTildeφ xiφ xiTildeφ η hbase hint
    have hvan := (hd.deriv.symm).trans (hstat η hη hsupp)
    rw [setIntegral_congr_fun measurableSet_Icc fun σ _ ↦ mul_comm (r σ) (η σ)]
    exact hvan
  intro σ hσ
  exact sub_eq_zero.mp (hr0 σ hσ)

/-- **Pointwise spatial Dirichlet recovery (`eq:novelactionEIVPl1`)**: for `d = m + 1 ≥ 1`
spatial dimensions, if `φ₁` and `φsBCL j₀` are continuous on spatial face `j₀` and
`novelIBVPLagrangeAction` is stationary against all interior-supported `C^1` variations `δkapφ`,
then `φ₁ (j₀.succ.insertNth (a j₀.succ) ζ) = φsBCL j₀ ζ` pointwise on face `j₀`. -/
theorem novelIBVPLagrange_spatial_constraint_eq_of_stationary {m : ℕ}
    (G : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    {a b : Fin (m + 2) → ℝ} (j₀ : Fin (m + 1))
    (hlt : ∀ i : Fin (m + 1), (a ∘ j₀.succ.succAbove) i < (b ∘ j₀.succ.succAbove) i)
    (XIC dXIC : (Fin (m + 1) → ℝ) → (Fin (m + 2) → ℝ)) (φIC dφIC : (Fin (m + 1) → ℝ) → ℝ)
    (XsBCL XsBCR : Fin (m + 1) → (Fin (m + 1) → ℝ) → (Fin (m + 2) → ℝ))
    (φsBCL φsBCR : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ)
    (X₁ X₂ : (Fin (m + 2) → ℝ) → (Fin (m + 2) → ℝ))
    (φ₁ φ₂ : (Fin (m + 2) → ℝ) → ℝ)
    (lamX lamTildeX gamX gamTildeX : (Fin (m + 1) → ℝ) → (Fin (m + 2) → ℝ))
    (lamφ lamTildeφ gamφ gamTildeφ : (Fin (m + 1) → ℝ) → ℝ)
    (kapX kapTildeX xiX xiTildeX : Fin (m + 1) → (Fin (m + 1) → ℝ) → (Fin (m + 2) → ℝ))
    (kapφ kapTildeφ xiφ xiTildeφ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ)
    (hφ₁ : ContinuousOn (fun ζ : Fin (m + 1) → ℝ ↦ φ₁ (j₀.succ.insertNth (a j₀.succ) ζ))
      (Icc (a ∘ j₀.succ.succAbove) (b ∘ j₀.succ.succAbove)))
    (hφBC : ContinuousOn (φsBCL j₀)
      (Icc (a ∘ j₀.succ.succAbove) (b ∘ j₀.succ.succAbove)))
    (hbase : IntegrableOn (fun ζ ↦
        ∑ μ : Fin (m + 2),
            kapX j₀ ζ μ * (X₁ (j₀.succ.insertNth (a j₀.succ) ζ) μ - XsBCL j₀ ζ μ) +
          ∑ μ : Fin (m + 2),
            xiX j₀ ζ μ * (X₂ (j₀.succ.insertNth (a j₀.succ) ζ) μ - XsBCL j₀ ζ μ) +
          ∑ μ : Fin (m + 2),
            kapTildeX j₀ ζ μ * (X₁ (j₀.succ.insertNth (b j₀.succ) ζ) μ - XsBCR j₀ ζ μ) +
          ∑ μ : Fin (m + 2),
            xiTildeX j₀ ζ μ * (X₂ (j₀.succ.insertNth (b j₀.succ) ζ) μ - XsBCR j₀ ζ μ) +
          kapφ j₀ ζ * (φ₁ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ) +
          xiφ j₀ ζ * (φ₂ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ) +
          kapTildeφ j₀ ζ * (φ₁ (j₀.succ.insertNth (b j₀.succ) ζ) - φsBCR j₀ ζ) +
          xiTildeφ j₀ ζ * (φ₂ (j₀.succ.insertNth (b j₀.succ) ζ) - φsBCR j₀ ζ))
      (Icc (a ∘ j₀.succ.succAbove) (b ∘ j₀.succ.succAbove)) volume)
    (hstat : ∀ δkapφ : (Fin (m + 1) → ℝ) → ℝ, ContDiff ℝ 1 δkapφ →
      (∀ ζ, ζ ∉ (pi Set.univ fun i : Fin (m + 1) ↦
          Ioo ((a ∘ j₀.succ.succAbove) i) ((b ∘ j₀.succ.succAbove) i)) → δkapφ ζ = 0) →
      deriv (fun ε : ℝ ↦ novelIBVPLagrangeAction G T V a b XIC dXIC φIC dφIC XsBCL XsBCR φsBCL
        φsBCR X₁ X₂ φ₁ φ₂ lamX lamTildeX gamX gamTildeX lamφ lamTildeφ gamφ gamTildeφ
        kapX kapTildeX xiX xiTildeX
        (fun j ζ ↦ if j = j₀ then kapφ j ζ + ε * δkapφ ζ else kapφ j ζ)
        kapTildeφ xiφ xiTildeφ) 0 = 0) :
    ∀ ζ ∈ Icc (a ∘ j₀.succ.succAbove) (b ∘ j₀.succ.succAbove),
      φ₁ (j₀.succ.insertNth (a j₀.succ) ζ) = φsBCL j₀ ζ := by
  let a_f := a ∘ j₀.succ.succAbove
  let b_f := b ∘ j₀.succ.succAbove
  let r : (Fin (m + 1) → ℝ) → ℝ := fun ζ ↦ φ₁ (j₀.succ.insertNth (a j₀.succ) ζ) - φsBCL j₀ ζ
  have hr_cont : ContinuousOn r (Icc a_f b_f) := hφ₁.sub hφBC
  have hr0 := eq_zero_on_Icc_of_integral_mul_bump_eq_zero hlt hr_cont fun η hη hsupp ↦ by
    have hη_cont : ContinuousOn η (Icc a_f b_f) := hη.continuous.continuousOn
    have hint : IntegrableOn (fun ζ ↦ η ζ * r ζ) (Icc a_f b_f) volume :=
      (hη_cont.mul hr_cont).integrableOn_Icc
    have hd := novelIBVPLagrange_kapφ_stationarity G T V a b XIC dXIC φIC dφIC XsBCL XsBCR
      φsBCL φsBCR X₁ X₂ φ₁ φ₂ lamX lamTildeX gamX gamTildeX lamφ lamTildeφ gamφ gamTildeφ
      kapX kapTildeX xiX xiTildeX kapφ kapTildeφ xiφ xiTildeφ j₀ η hbase hint
    have hvan := (hd.deriv.symm).trans (hstat η hη hsupp)
    rw [setIntegral_congr_fun measurableSet_Icc fun ζ _ ↦ mul_comm (r ζ) (η ζ)]
    exact hvan
  intro ζ hζ
  exact sub_eq_zero.mp (hr0 ζ hζ)

/-- Measure-theoretic distributional pairing of the Lagrange-multiplier modified Noether charge
`Q^L(τ)` (`eq:NoetherChrgDenmodL`, `eq:1p1dnoethcontl`) against a temporal test function `ψ` on
`[τ_i, τ_f]`, combining Lebesgue integration of `noetherCharge` with `MeasureTheory.Measure.dirac`
masses at `τ_i` and `τ_f` weighted by `λ̃_μ` and `γ̃_μ`. -/
noncomputable def modifiedNoetherChargePairing {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (τ_i τ_f : ℝ) (a_s b_s : Fin d → ℝ)
    (X₁ δX : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (φ₁ : (Fin (d + 1) → ℝ) → ℝ)
    (lamTildeX gamTildeX : (Fin d → ℝ) → (Fin (d + 1) → ℝ)) (ψ : ℝ → ℝ) : ℝ :=
  (∫ τ in Icc τ_i τ_f, ψ τ * noetherCharge G T V a_s b_s X₁ δX φ₁ τ) +
    (∫ τ, ψ τ * (∫ σ in Icc a_s b_s,
      ∑ μ : Fin (d + 1), lamTildeX σ μ * δX (Fin.cons τ_i σ) μ) ∂Measure.dirac τ_i) +
    (∫ τ, ψ τ * (∫ σ in Icc a_s b_s,
      ∑ μ : Fin (d + 1), gamTildeX σ μ * δX (Fin.cons τ_f σ) μ) ∂Measure.dirac τ_f)

/-- Definitional unfolding lemma for `modifiedNoetherChargePairing`. -/
lemma modifiedNoetherChargePairing_def {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (τ_i τ_f : ℝ) (a_s b_s : Fin d → ℝ)
    (X₁ δX : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (φ₁ : (Fin (d + 1) → ℝ) → ℝ)
    (lamTildeX gamTildeX : (Fin d → ℝ) → (Fin (d + 1) → ℝ)) (ψ : ℝ → ℝ) :
    modifiedNoetherChargePairing G T V τ_i τ_f a_s b_s X₁ δX φ₁ lamTildeX gamTildeX ψ =
      (∫ τ in Icc τ_i τ_f, ψ τ * noetherCharge G T V a_s b_s X₁ δX φ₁ τ) +
        (∫ τ, ψ τ * (∫ σ in Icc a_s b_s,
          ∑ μ : Fin (d + 1), lamTildeX σ μ * δX (Fin.cons τ_i σ) μ) ∂Measure.dirac τ_i) +
        (∫ τ, ψ τ * (∫ σ in Icc a_s b_s,
          ∑ μ : Fin (d + 1), gamTildeX σ μ * δX (Fin.cons τ_f σ) μ) ∂Measure.dirac τ_f) := rfl

/-- Evaluation of the Dirac-delta boundary terms in `modifiedNoetherChargePairing` via
`MeasureTheory.integral_dirac` (`eq:NoetherChrgDenmodL`, `eq:1p1dnoethcontl`). -/
theorem modifiedNoetherChargePairing_eval {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (τ_i τ_f : ℝ) (a_s b_s : Fin d → ℝ)
    (X₁ δX : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (φ₁ : (Fin (d + 1) → ℝ) → ℝ)
    (lamTildeX gamTildeX : (Fin d → ℝ) → (Fin (d + 1) → ℝ)) (ψ : ℝ → ℝ) :
    modifiedNoetherChargePairing G T V τ_i τ_f a_s b_s X₁ δX φ₁ lamTildeX gamTildeX ψ =
      (∫ τ in Icc τ_i τ_f, ψ τ * noetherCharge G T V a_s b_s X₁ δX φ₁ τ) +
        ψ τ_i * (∫ σ in Icc a_s b_s,
          ∑ μ : Fin (d + 1), lamTildeX σ μ * δX (Fin.cons τ_i σ) μ) +
        ψ τ_f * (∫ σ in Icc a_s b_s,
          ∑ μ : Fin (d + 1), gamTildeX σ μ * δX (Fin.cons τ_f σ) μ) := by
  rw [modifiedNoetherChargePairing_def, MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]

end LagrangeMultiplierIBVP

end Papers.arxiv_2404_18676
