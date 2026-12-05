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

public import Papers.arxiv_2404_18676.ContinuumIBVP

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuum Noether Conservation and Coupled `(1+1)`D Traveling-Wave Witness

Continuum Noether conservation laws for spacetime symmetries and an intended-domain coupled
`(1+1)`D traveling-wave solution witness for Rothkopf, Horowitz, and Nordström
(`arXiv:2404.18676`, Section 2.1):

1. **Continuum Noether Theorem (`eq:derivN1`–`eq:defQ`)**:
   infinitesimal `G`-isometries (`IsInfinitesimalLorentz`), exact vanishing of the Lagrangian
   symmetry variation for spacetime translations and infinitesimal Lorentz transformations
   (`novelSquaredBVPJDeriv_infinitesimalLorentz`, `noether_symmetry_deriv_eq_zero_translation`,
   `noether_symmetry_deriv_eq_zero_lorentz`), Noether current `noetherCurrent`, on-shell zero
   divergence `noether_divergence_eq_zero`, spatial slice Noether charge `noetherCharge`, time
   derivative via boundary flux `hasDerivAt_noetherCharge`, and exact conservation on `[a₀, b₀]`
   when spatial boundary fluxes vanish (`noetherCharge_const_of_boundary_zero`).
2. **Coupled `(1+1)`D Continuum Traveling-Wave Non-Vacuity Witness**:
   `X(τ, σ) = (τ, σ)` and `φ(τ, σ) = sin(π(τ - σ))` on `[0, 1] × [0, 2]` with `G = diag(1, -1)`,
   `V = 0`, `T = 2`, satisfying `elOperatorX = 0` and `elOperatorφ = 0` simultaneously, vanishing
   Noether divergence, periodic/vanishing net spatial boundary flux, and nontrivial conserved
   Noether charge `Q_t(τ) = 2 + π² / 2`.

## Main declarations

- **Infinitesimal symmetries & Noether**: `IsInfinitesimalLorentz`, `isInfinitesimalLorentz_def`,
  `isInfinitesimalLorentz_iff`, `novelSquaredBVPJDeriv_infinitesimalLorentz`, `noetherCurrent`,
  `noetherCurrent_def`, `noetherCharge`, `noetherCharge_def`,
  `noether_symmetry_deriv_eq_zero_translation`, `noether_symmetry_deriv_eq_zero_lorentz`,
  `noether_divergence_eq_zero`, `hasDerivAt_noetherCharge`,
  `noetherCharge_const_of_boundary_zero`.
- **Intended-domain witness**: `travelingWavePhi`, `travelingWavePhi_def`,
  `travelingWave_coupled_eom_and_noether_witness`.

## Source correspondence

- `main.tex` (Section 2.1 lines 513–530, strictly before
  `\end{document}` at line 1303):
  - `\label{eq:derivN1}`–`\label{eq:defQ}` (lines 513–530): `IsInfinitesimalLorentz`,
    `noetherCurrent`, `noetherCharge`, `noether_divergence_eq_zero`, `hasDerivAt_noetherCharge`,
    `noetherCharge_const_of_boundary_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_18676

open Matrix MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped Matrix.Norms.Operator

/-! ### 1. Continuum Noether Theorem for Spacetime Symmetries -/

section ContinuumNoether

/-- Predicate asserting that `A` is an infinitesimal `G`-Lorentz generator (`so(G)`):
`Aᵀ * G + G * A = 0`. -/
def IsInfinitesimalLorentz {d : ℕ} (G A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Prop :=
  Aᵀ * G + G * A = 0

/-- Definitional unfolding lemma for `IsInfinitesimalLorentz`. -/
lemma isInfinitesimalLorentz_def {d : ℕ} (G A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    IsInfinitesimalLorentz G A = (Aᵀ * G + G * A = 0) := rfl

/-- Characterization of `IsInfinitesimalLorentz G A` as `Aᵀ * G + G * A = 0`. -/
@[simp, grind =]
lemma isInfinitesimalLorentz_iff {d : ℕ} (G A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    IsInfinitesimalLorentz G A ↔ Aᵀ * G + G * A = 0 := Iff.rfl

/-- An infinitesimal Lorentz perturbation `H = A * J` leaves `inducedMetric G J` unchanged at
first order (`inducedMetricFDeriv G J (A * J) = 0`). -/
theorem inducedMetricFDeriv_infinitesimalLorentz {d : ℕ}
    {G A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hA : IsInfinitesimalLorentz G A)
    (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    inducedMetricFDeriv G J (A * J) = 0 := by
  rw [isInfinitesimalLorentz_iff] at hA
  calc
    inducedMetricFDeriv G J (A * J) = Jᵀ * (Aᵀ * G + G * A) * J := by
      simp only [inducedMetricFDeriv_apply, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_assoc]
    _ = 0 := by rw [hA, Matrix.mul_zero, Matrix.zero_mul]

/-- Exact vanishing of the Jacobian derivative of `novelSquaredBVPLagrangian` along any
infinitesimal Lorentz generator `A * J`. -/
theorem novelSquaredBVPJDeriv_infinitesimalLorentz {d : ℕ}
    {G A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hA : IsInfinitesimalLorentz G A)
    (T : ℝ) (V : ℝ → ℝ) (J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (φ : ℝ) (dφ : Fin (d + 1) → ℝ) :
    novelSquaredBVPJDeriv G T V J φ dφ (A * J) = 0 := by
  have h0 := inducedMetricFDeriv_infinitesimalLorentz hA J
  rw [inducedMetricFDeriv_apply] at h0
  rw [novelSquaredBVPJDeriv_apply, h0, Matrix.mul_zero, Matrix.mul_zero, Matrix.trace_zero]
  ring

/-- Continuum Noether current `J^a(ξ) = ∑ μ, (∂E_BVP / ∂(∂_a X^μ)) δX^μ(ξ)` associated with a
coordinate variation `δX` (`eq:derivN1`, `eq:NoetherCur`). -/
noncomputable def noetherCurrent {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V : ℝ → ℝ) (X δX : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ : (Fin (d + 1) → ℝ) → ℝ) (a : Fin (d + 1)) (ξ : Fin (d + 1) → ℝ) : ℝ :=
  ∑ μ : Fin (d + 1), bvpMomentumX G T V X φ ξ μ a * δX ξ μ

/-- Definitional unfolding lemma for `noetherCurrent`. -/
lemma noetherCurrent_def {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V : ℝ → ℝ) (X δX : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ : (Fin (d + 1) → ℝ) → ℝ) (a : Fin (d + 1)) (ξ : Fin (d + 1) → ℝ) :
    noetherCurrent G T V X δX φ a ξ =
      ∑ μ : Fin (d + 1), bvpMomentumX G T V X φ ξ μ a * δX ξ μ := rfl

@[simp, grind =]
lemma noetherCurrent_apply {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V : ℝ → ℝ) (X δX : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ : (Fin (d + 1) → ℝ) → ℝ) (a : Fin (d + 1)) (ξ : Fin (d + 1) → ℝ) :
    noetherCurrent G T V X δX φ a ξ =
      ∑ μ : Fin (d + 1), bvpMomentumX G T V X φ ξ μ a * δX ξ μ := rfl

/-- Continuum Noether charge `Q(τ) = ∫ σ in Icc a_s b_s, J^0(τ, σ)` integrating the temporal
component `J^0` over the spatial parameter box `Icc a_s b_s` (`eq:defQ`). -/
noncomputable def noetherCharge {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V : ℝ → ℝ) (a_s b_s : Fin d → ℝ)
    (X δX : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (φ : (Fin (d + 1) → ℝ) → ℝ)
    (τ : ℝ) : ℝ :=
  ∫ σ in Icc a_s b_s, noetherCurrent G T V X δX φ 0 (Fin.cons τ σ)

/-- Definitional unfolding lemma for `noetherCharge`. -/
lemma noetherCharge_def {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V : ℝ → ℝ) (a_s b_s : Fin d → ℝ)
    (X δX : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (φ : (Fin (d + 1) → ℝ) → ℝ) (τ : ℝ) :
    noetherCharge G T V a_s b_s X δX φ τ =
      ∫ σ in Icc a_s b_s, noetherCurrent G T V X δX φ 0 (Fin.cons τ σ) := rfl

/-- Spacetime translation invariance of the Lagrangian density: for any constant shift `v`,
`δX(ξ) = v` has zero Jacobian and therefore zero Lagrangian variation (`eq:derivN1`). -/
theorem noether_symmetry_deriv_eq_zero_translation {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (φ : (Fin (d + 1) → ℝ) → ℝ)
    (v : Fin (d + 1) → ℝ) (ξ : Fin (d + 1) → ℝ) :
    novelSquaredBVPJDeriv G T V (jacobianMatrix X ξ) (φ ξ) (partialVec φ ξ)
      (jacobianMatrix (fun _ ↦ v) ξ) = 0 := by
  have hJ0 : jacobianMatrix (fun _ : Fin (d + 1) → ℝ ↦ v) ξ = 0 := by
    ext μ a; simp [jacobianMatrix_apply]
  rw [hJ0, map_zero]

/-- Infinitesimal Poincaré (`δX(ξ) = A *ᵥ X(ξ) + v` with `IsInfinitesimalLorentz G A`) invariance
of the Lagrangian density at any differentiable point `ξ` of `X` (`eq:derivN1`). -/
theorem noether_symmetry_deriv_eq_zero_lorentz {d : ℕ}
    {G A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hA : IsInfinitesimalLorentz G A)
    (T : ℝ) (V : ℝ → ℝ) {X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)}
    (φ : (Fin (d + 1) → ℝ) → ℝ) (v : Fin (d + 1) → ℝ) {ξ : Fin (d + 1) → ℝ}
    (hX : DifferentiableAt ℝ X ξ) :
    novelSquaredBVPJDeriv G T V (jacobianMatrix X ξ) (φ ξ) (partialVec φ ξ)
      (jacobianMatrix (poincareTransform A v X) ξ) = 0 := by
  rw [jacobianMatrix_poincareTransform A v hX]
  exact novelSquaredBVPJDeriv_infinitesimalLorentz hA T V (jacobianMatrix X ξ) (φ ξ)
    (partialVec φ ξ)

/-- **Continuum Noether Current Conservation (`eq:derivN1`–`eq:NoetherCur`)**: at any point `ξ` in
an open set `U` where `X, φ` are `C^2`, `δX` is `C^1`, `novelSquaredBVPJDeriv ... (jacobianMatrix
δX ξ) = 0`, and `X` satisfies its Euler–Lagrange equation `elOperatorX G T V X φ ξ = 0`, the
divergence `∑ a, ∂_a J^a(ξ)` vanishes identically. -/
theorem noether_divergence_eq_zero {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    {U : Set (Fin (d + 1) → ℝ)} (hU : IsOpen U)
    {X δX : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)} {φ : (Fin (d + 1) → ℝ) → ℝ}
    (hX : ContDiffOn ℝ 2 X U) (hφ : ContDiffOn ℝ 2 φ U) (hδX : ContDiffOn ℝ 1 δX U)
    {ξ : Fin (d + 1) → ℝ} (hξ : ξ ∈ U)
    (hsym : novelSquaredBVPJDeriv G T V (jacobianMatrix X ξ) (φ ξ) (partialVec φ ξ)
      (jacobianMatrix δX ξ) = 0)
    (heom : ∀ μ : Fin (d + 1), elOperatorX G T V X φ ξ μ = 0) :
    ∑ a : Fin (d + 1), fderiv ℝ (noetherCurrent G T V X δX φ a) ξ (Pi.single a 1) = 0 := by
  have hMomX := contDiffOn_bvpMomentumX_entry G T hU hV hX hφ
  have hnhds := hU.mem_nhds hξ
  have hdδX := (hδX.differentiableOn one_ne_zero ξ hξ).differentiableAt hnhds
  have hterm : ∀ a : Fin (d + 1),
      fderiv ℝ (noetherCurrent G T V X δX φ a) ξ (Pi.single a 1) =
        ∑ μ : Fin (d + 1),
          (fderiv ℝ (fun ξ' ↦ bvpMomentumX G T V X φ ξ' μ a) ξ (Pi.single a 1) * δX ξ μ +
            bvpMomentumX G T V X φ ξ μ a * jacobianMatrix δX ξ μ a) := fun a ↦ by
    have hfderiv : HasFDerivAt (noetherCurrent G T V X δX φ a)
        (∑ μ : Fin (d + 1),
          (δX ξ μ • fderiv ℝ (fun ξ' ↦ bvpMomentumX G T V X φ ξ' μ a) ξ +
            bvpMomentumX G T V X φ ξ μ a • fderiv ℝ (fun ξ' ↦ δX ξ' μ) ξ)) ξ := by
      refine HasFDerivAt.fun_sum fun μ _ ↦ ?_
      have hm1 := ((hMomX μ a).differentiableOn one_ne_zero ξ hξ).differentiableAt hnhds
      have hm2 := ((contDiffOn_pi.mp hδX μ).differentiableOn one_ne_zero ξ hξ).differentiableAt
        hnhds
      exact (hm1.hasFDerivAt.mul hm2.hasFDerivAt).congr_fderiv (add_comm _ _)
    rw [hfderiv.fderiv, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    let pμ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) μ
    have hcomp : fderiv ℝ (pμ ∘ δX) ξ = pμ.comp (fderiv ℝ δX ξ) :=
      (pμ.hasFDerivAt.comp ξ hdδX.hasFDerivAt).fderiv
    change (δX ξ μ • fderiv ℝ (fun ξ' ↦ bvpMomentumX G T V X φ ξ' μ a) ξ +
        bvpMomentumX G T V X φ ξ μ a • fderiv ℝ (pμ ∘ δX) ξ) (Pi.single a 1) = _
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hcomp,
      ContinuousLinearMap.comp_apply, pμ, ContinuousLinearMap.proj_apply, jacobianMatrix_apply]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hel_sum : (∑ μ : Fin (d + 1), ∑ a : Fin (d + 1),
      fderiv ℝ (fun ξ' ↦ bvpMomentumX G T V X φ ξ' μ a) ξ (Pi.single a 1) * δX ξ μ) = 0 := by
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have hμ := heom μ
    rw [elOperatorX_def, neg_eq_zero] at hμ
    rw [← Finset.sum_mul, hμ, zero_mul]
  have hsym_sum : (∑ a : Fin (d + 1), ∑ μ : Fin (d + 1),
      bvpMomentumX G T V X φ ξ μ a * jacobianMatrix δX ξ μ a) = 0 := by
    rw [Finset.sum_comm, bvpMomentumX_sum]
    exact hsym
  rw [hel_sum, hsym_sum, add_zero]

private lemma contDiffOn_noetherCurrent {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    {U : Set (Fin (d + 1) → ℝ)} (hU : IsOpen U)
    {X δX : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)} {φ : (Fin (d + 1) → ℝ) → ℝ}
    (hX : ContDiffOn ℝ 2 X U) (hφ : ContDiffOn ℝ 2 φ U) (hδX : ContDiffOn ℝ 1 δX U)
    (a : Fin (d + 1)) :
    ContDiffOn ℝ 1 (noetherCurrent G T V X δX φ a) U := by
  have hMomX := contDiffOn_bvpMomentumX_entry G T hU hV hX hφ
  exact ContDiffOn.sum fun μ _ ↦ (hMomX μ a).mul (contDiffOn_pi.mp hδX μ)

private lemma hasDerivAt_cons_zero {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ}
    {τ : ℝ} {σ : Fin d → ℝ} (hf : DifferentiableAt ℝ f (Fin.cons τ σ)) :
    HasDerivAt (fun s ↦ f (Fin.cons s σ)) (fderiv ℝ f (Fin.cons τ σ) (Pi.single 0 1)) τ := by
  have hcons : HasDerivAt (fun s : ℝ ↦ (Fin.cons s σ : Fin (d + 1) → ℝ)) (Pi.single 0 1) τ := by
    rw [hasDerivAt_pi]
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change HasDerivAt (fun s : ℝ ↦ s) 1 τ
      exact hasDerivAt_id τ
    · simpa [Fin.succ_ne_zero] using hasDerivAt_const τ (σ j)
  exact hf.hasFDerivAt.comp_hasDerivAt τ hcons

/-- **Time derivative of the continuum Noether charge (`eq:defQ`, lines 526–529)**: when the
Noether current is divergence-free on `U`, `dQ/dτ` equals minus the spatial boundary flux across
`∂(Icc a_s b_s)`. When `d = 0` (the `(0+1)`D world-line case), `TauCeti.boxBoundarySum` is not
invoked and `dQ/dτ = 0` directly; for `d + 1` spatial dimensions (`d = m + 1`), it equals
`-TauCeti.boxBoundarySum a_s b_s (fun i σ ↦ J^{i+1}(τ, σ))`. -/
theorem hasDerivAt_noetherCharge {m : ℕ}
    (G : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (T : ℝ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    {a_s b_s : Fin (m + 1) → ℝ} (hle : a_s ≤ b_s)
    {u : Set ℝ} (hu : IsOpen u) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ u)
    {U : Set (Fin (m + 2) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ τ ∈ u, ∀ σ ∈ Icc a_s b_s, Fin.cons τ σ ∈ U)
    {X δX : (Fin (m + 2) → ℝ) → (Fin (m + 2) → ℝ)} {φ : (Fin (m + 2) → ℝ) → ℝ}
    (hX : ContDiffOn ℝ 2 X U) (hφ : ContDiffOn ℝ 2 φ U) (hδX : ContDiffOn ℝ 1 δX U)
    (hsym : ∀ ξ ∈ U, novelSquaredBVPJDeriv G T V (jacobianMatrix X ξ) (φ ξ) (partialVec φ ξ)
      (jacobianMatrix δX ξ) = 0)
    (heom : ∀ ξ ∈ U, ∀ μ : Fin (m + 2), elOperatorX G T V X φ ξ μ = 0) :
    HasDerivAt (noetherCharge G T V a_s b_s X δX φ)
      (-TauCeti.boxBoundarySum a_s b_s
        (fun i σ ↦ noetherCurrent G T V X δX φ i.succ (Fin.cons τ₀ σ))) τ₀ := by
  have hJ_c1 : ∀ a, ContDiffOn ℝ 1 (noetherCurrent G T V X δX φ a) U :=
    contDiffOn_noetherCurrent G T hV hU hX hφ hδX
  have hcons_cont : Continuous
      (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (m + 2) → ℝ)) :=
    continuous_pi fun k ↦ Fin.cases (motive := fun k ↦
      Continuous fun p : ℝ × (Fin (m + 1) → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (m + 2) → ℝ) k)
      continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) k
  have hmaps : MapsTo (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ Fin.cons p.1 p.2) (u ×ˢ Icc a_s b_s) U :=
    fun p hp ↦ hsub p.1 hp.1 p.2 hp.2
  let F : ℝ → (Fin (m + 1) → ℝ) → ℝ := fun τ σ ↦
    noetherCurrent G T V X δX φ 0 (Fin.cons τ σ)
  let F' : ℝ → (Fin (m + 1) → ℝ) → ℝ := fun τ σ ↦
    fderiv ℝ (noetherCurrent G T V X δX φ 0) (Fin.cons τ σ) (Pi.single 0 1)
  have hFc : ContinuousOn F.uncurry (u ×ˢ Icc a_s b_s) :=
    (hJ_c1 0).continuousOn.comp hcons_cont.continuousOn hmaps
  have hF'c : ContinuousOn F'.uncurry (u ×ˢ Icc a_s b_s) := by
    have hd0 : ContDiffOn ℝ 0
        (fun ξ ↦ fderiv ℝ (noetherCurrent G T V X δX φ 0) ξ (Pi.single 0 1)) U :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)).contDiff.comp_contDiffOn
        ((hJ_c1 0).fderiv_of_isOpen hU (by norm_num))
    exact hd0.continuousOn.comp hcons_cont.continuousOn hmaps
  have hderiv : ∀ τ ∈ u, ∀ σ ∈ Icc a_s b_s, HasDerivAt (F · σ) (F' τ σ) τ := fun τ hτ σ hσ ↦ by
    have hmem := hsub τ hτ σ hσ
    exact hasDerivAt_cons_zero
      (((hJ_c1 0).differentiableOn one_ne_zero _ hmem).differentiableAt (hU.mem_nhds hmem))
  have hd_int := hasDerivAt_setIntegral_Icc_of_continuousOn hu hτ₀ hFc hF'c hderiv
  refine hd_int.congr_deriv ?_
  let Js : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ := fun i σ ↦
    noetherCurrent G T V X δX φ i.succ (Fin.cons τ₀ σ)
  let emb : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 2) → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ Fin.cons 0 w
        map_add' := fun w₁ w₂ ↦ by ext k; refine Fin.cases (by simp) (fun _ ↦ rfl) k
        map_smul' := fun r w ↦ by ext k; refine Fin.cases (by simp) (fun _ ↦ rfl) k }
  have hemb_single : ∀ i : Fin (m + 1), emb (Pi.single i 1) = Pi.single i.succ 1 := fun i ↦ by
    ext k; refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp [emb, (Fin.succ_ne_zero i).symm]
    · simp [emb, Pi.single_apply, Fin.succ_inj]
  let Js' : Fin (m + 1) → (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] ℝ := fun i σ ↦
    (fderiv ℝ (noetherCurrent G T V X δX φ i.succ) (Fin.cons τ₀ σ)).comp emb
  have hcons_τ₀ : Continuous (fun σ : Fin (m + 1) → ℝ ↦ (Fin.cons τ₀ σ : Fin (m + 2) → ℝ)) :=
    continuous_pi fun k ↦ Fin.cases (motive := fun k ↦
      Continuous fun σ : Fin (m + 1) → ℝ ↦ (Fin.cons τ₀ σ : Fin (m + 2) → ℝ) k)
      continuous_const (fun j ↦ continuous_apply j) k
  have hmaps_τ₀ : MapsTo (fun σ : Fin (m + 1) → ℝ ↦ Fin.cons τ₀ σ) (Icc a_s b_s) U :=
    fun σ hσ ↦ hsub τ₀ hτ₀ σ hσ
  have hJs_cont : ∀ i, ContinuousOn (Js i) (Icc a_s b_s) := fun i ↦
    (hJ_c1 i.succ).continuousOn.comp hcons_τ₀.continuousOn hmaps_τ₀
  have hJs_deriv : ∀ σ ∈ (pi Set.univ fun i ↦ Ioo (a_s i) (b_s i)) \ ∅, ∀ i,
      HasFDerivAt (Js i) (Js' i σ) σ := fun σ hσ i ↦ by
    have hσ_Icc : σ ∈ Icc a_s b_s :=
      ⟨fun k ↦ (hσ.1 k (mem_univ k)).1.le, fun k ↦ (hσ.1 k (mem_univ k)).2.le⟩
    have hmem := hsub τ₀ hτ₀ σ hσ_Icc
    have hdf := ((hJ_c1 i.succ).differentiableOn one_ne_zero _ hmem).differentiableAt
      (hU.mem_nhds hmem)
    have haff : HasFDerivAt (fun σ' : Fin (m + 1) → ℝ ↦ (Fin.cons τ₀ σ' : Fin (m + 2) → ℝ))
        emb σ := by
      have hconst : HasFDerivAt
          (fun _ : Fin (m + 1) → ℝ ↦ (Fin.cons τ₀ (0 : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ))
          (0 : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 2) → ℝ)) σ :=
        hasFDerivAt_const _ σ
      refine (hconst.add emb.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun σ' ↦ ?_) |>.congr_fderiv (zero_add emb)
      ext k; refine Fin.cases (by simp [emb]) (fun j ↦ by simp [emb]) k
    exact hdf.hasFDerivAt.comp σ haff
  have hJs_div_cont : ContinuousOn (fun σ ↦ ∑ i, Js' i σ (Pi.single i 1)) (Icc a_s b_s) := by
    refine continuousOn_finsetSum _ fun i _ ↦ ?_
    have hd_i : ContDiffOn ℝ 0 (fun ξ ↦
        fderiv ℝ (noetherCurrent G T V X δX φ i.succ) ξ (Pi.single i.succ 1)) U :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single i.succ 1)).contDiff.comp_contDiffOn
        ((hJ_c1 i.succ).fderiv_of_isOpen hU (by norm_num))
    refine (hd_i.continuousOn.comp hcons_τ₀.continuousOn hmaps_τ₀).congr fun σ _ ↦ ?_
    simp [Js', ContinuousLinearMap.comp_apply, hemb_single]
  have hJs_int : IntegrableOn (fun σ ↦ ∑ i, Js' i σ (Pi.single i 1)) (Icc a_s b_s) volume :=
    hJs_div_cont.integrableOn_Icc
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a_s b_s hle Js Js' ∅
    countable_empty hJs_cont hJs_deriv hJs_int
  have hpt : ∀ σ ∈ Icc a_s b_s, F' τ₀ σ = -∑ i : Fin (m + 1), Js' i σ (Pi.single i 1) :=
      fun σ hσ ↦ by
    have hmem := hsub τ₀ hτ₀ σ hσ
    have h0 := noether_divergence_eq_zero G T hV hU hX hφ hδX hmem (hsym _ hmem) (heom _ hmem)
    rw [Fin.sum_univ_succ] at h0
    have hsum_eq : (∑ i : Fin (m + 1), Js' i σ (Pi.single i 1)) =
        ∑ i : Fin (m + 1),
          fderiv ℝ (noetherCurrent G T V X δX φ i.succ) (Fin.cons τ₀ σ) (Pi.single i.succ 1) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Js', ContinuousLinearMap.comp_apply, hemb_single]
    dsimp only [F']
    linarith [h0, hsum_eq]
  rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_neg, hdiv, TauCeti.boxBoundarySum_def]

/-- **Exact Conservation of the Continuum Noether Charge (`eq:defQ`)**: if `X, φ` solve the
coordinate Euler–Lagrange equations on an open neighborhood `U` of `[τ_i, τ_f] × Icc a_s b_s`,
`δX` is an infinitesimal symmetry (`novelSquaredBVPJDeriv ... (jacobianMatrix δX ξ) = 0`), and the
net spatial boundary flux vanishes for every `τ ∈ (τ_i, τ_f)`, then `noetherCharge` takes the
exact same value at all `τ₁, τ₂ ∈ [τ_i, τ_f]`. -/
theorem noetherCharge_const_of_boundary_zero {m : ℕ}
    (G : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (T : ℝ) {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V)
    {τ_i τ_f : ℝ} (hτ : τ_i ≤ τ_f) {a_s b_s : Fin (m + 1) → ℝ} (hle : a_s ≤ b_s)
    {U : Set (Fin (m + 2) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ τ ∈ Icc τ_i τ_f, ∀ σ ∈ Icc a_s b_s, Fin.cons τ σ ∈ U)
    {X δX : (Fin (m + 2) → ℝ) → (Fin (m + 2) → ℝ)} {φ : (Fin (m + 2) → ℝ) → ℝ}
    (hX : ContDiffOn ℝ 2 X U) (hφ : ContDiffOn ℝ 2 φ U) (hδX : ContDiffOn ℝ 1 δX U)
    (hsym : ∀ ξ ∈ U, novelSquaredBVPJDeriv G T V (jacobianMatrix X ξ) (φ ξ) (partialVec φ ξ)
      (jacobianMatrix δX ξ) = 0)
    (heom : ∀ ξ ∈ U, ∀ μ : Fin (m + 2), elOperatorX G T V X φ ξ μ = 0)
    (hbnd : ∀ τ ∈ Ioo τ_i τ_f,
      TauCeti.boxBoundarySum a_s b_s
        (fun i σ ↦ noetherCurrent G T V X δX φ i.succ (Fin.cons τ σ)) = 0) :
    ∀ τ₁ ∈ Icc τ_i τ_f, ∀ τ₂ ∈ Icc τ_i τ_f,
      noetherCharge G T V a_s b_s X δX φ τ₁ = noetherCharge G T V a_s b_s X δX φ τ₂ := by
  rcases eq_or_lt_of_le hτ with rfl | hlt_τ
  · intro τ₁ h₁ τ₂ h₂
    rw [Set.mem_Icc, le_antisymm_iff.symm] at h₁ h₂
    rw [h₁.symm, h₂.symm]
  · let Q := noetherCharge G T V a_s b_s X δX φ
    let F : ℝ → (Fin (m + 1) → ℝ) → ℝ := fun τ σ ↦
      noetherCurrent G T V X δX φ 0 (Fin.cons τ σ)
    have hJ_c1 := contDiffOn_noetherCurrent G T hV hU hX hφ hδX 0
    have hcons_cont : Continuous
        (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (m + 2) → ℝ)) :=
      continuous_pi fun k ↦ Fin.cases (motive := fun k ↦
        Continuous fun p : ℝ × (Fin (m + 1) → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (m + 2) → ℝ) k)
        continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) k
    have hmaps : MapsTo (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ Fin.cons p.1 p.2)
        (Icc τ_i τ_f ×ˢ Icc a_s b_s) U := fun p hp ↦ hsub p.1 hp.1 p.2 hp.2
    have hF_cont : ContinuousOn F.uncurry (Icc τ_i τ_f ×ˢ Icc a_s b_s) :=
      hJ_c1.continuousOn.comp hcons_cont.continuousOn hmaps
    have hcompact : IsCompact (Icc τ_i τ_f ×ˢ Icc a_s b_s) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hcompact.bddAbove_image hF_cont.norm
    have hIcc_ne_top : volume (Icc a_s b_s) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
    have hQ_cont : ContinuousOn Q (Icc τ_i τ_f) := by
      refine MeasureTheory.continuousOn_of_dominated (F := F) (bound := fun _ ↦ B) ?_ ?_
        (integrableOn_const hIcc_ne_top) ?_
      · intro τ hτ_mem
        exact (hF_cont.uncurry_left τ hτ_mem).aestronglyMeasurable_of_subset_isCompact
          isCompact_Icc measurableSet_Icc Subset.rfl
      · intro τ hτ_mem
        exact ae_restrict_of_forall_mem measurableSet_Icc fun σ hσ ↦
          hB ⟨(τ, σ), ⟨hτ_mem, hσ⟩, rfl⟩
      · refine ae_restrict_of_forall_mem measurableSet_Icc fun σ hσ ↦ ?_
        exact hF_cont.comp (f := fun τ : ℝ ↦ (τ, σ))
          (continuous_id.prodMk continuous_const).continuousOn (fun τ hτ_mem ↦ ⟨hτ_mem, hσ⟩)
    have hQ_deriv : ∀ τ ∈ Ioo τ_i τ_f, HasDerivAt Q 0 τ := fun τ hτ_mem ↦ by
      have hd := hasDerivAt_noetherCharge G T hV hle isOpen_Ioo hτ_mem hU
        (fun s hs σ hσ ↦ hsub s (Ioo_subset_Icc_self hs) σ hσ) hX hφ hδX hsym heom
      rw [hbnd τ hτ_mem, neg_zero] at hd
      exact hd
    have hconst_Ioo : ∀ x ∈ Ioo τ_i τ_f, ∀ y ∈ Ioo τ_i τ_f, Q x = Q y := fun x hx y hy ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs ↦ (hQ_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hQ_deriv s hs).deriv) hx hy
    let mid : ℝ := (τ_i + τ_f) / 2
    have hmid : mid ∈ Ioo τ_i τ_f := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hval : ∀ τ ∈ Icc τ_i τ_f, Q τ = Q mid := fun τ hτ_mem ↦ by
      have hcl : τ ∈ closure (Ioo τ_i τ_f) := by rw [closure_Ioo hlt_τ.ne]; exact hτ_mem
      obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hcl
      have hQ_lim : Tendsto (Q ∘ seq) atTop (𝓝 (Q τ)) :=
        (hQ_cont τ hτ_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
            (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hseq_mem n)))
      have hQ_const_seq : Q ∘ seq = fun _ ↦ Q mid :=
        funext fun n ↦ hconst_Ioo (seq n) (hseq_mem n) mid hmid
      rw [hQ_const_seq] at hQ_lim
      exact tendsto_nhds_unique hQ_lim tendsto_const_nhds
    exact fun τ₁ h₁ τ₂ h₂ ↦ (hval τ₁ h₁).trans (hval τ₂ h₂).symm

end ContinuumNoether

/-! ### 2. Coupled `(1+1)`D Continuum Solution & Non-Vacuity Witness -/

section TravelingWaveWitness

/-- `(1+1)`-dimensional traveling-wave field `φ(τ, σ) = sin(π (τ - σ))` on parameter space
`Fin 2 → ℝ`. -/
noncomputable def travelingWavePhi (ξ : Fin 2 → ℝ) : ℝ :=
  Real.sin (Real.pi * (ξ 0 - ξ 1))

/-- Definitional unfolding lemma for `travelingWavePhi`. -/
lemma travelingWavePhi_def (ξ : Fin 2 → ℝ) :
    travelingWavePhi ξ = Real.sin (Real.pi * (ξ 0 - ξ 1)) := rfl

private lemma hasFDerivAt_travelingWaveArg (ξ : Fin 2 → ℝ) :
    HasFDerivAt (fun ζ : Fin 2 → ℝ ↦ Real.pi * (ζ 0 - ζ 1))
      (Real.pi • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0 -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1)) ξ := by
  let L := Real.pi • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (0 : Fin 2) -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (1 : Fin 2))
  exact L.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ by simp [L])

private lemma partialVec_travelingWavePhi (ξ : Fin 2 → ℝ) :
    partialVec travelingWavePhi ξ =
      ![Real.pi * Real.cos (Real.pi * (ξ 0 - ξ 1)),
        -(Real.pi * Real.cos (Real.pi * (ξ 0 - ξ 1)))] := by
  have hf : HasFDerivAt travelingWavePhi
      (Real.cos (Real.pi * (ξ 0 - ξ 1)) •
        (Real.pi • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0 -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1))) ξ :=
    (Real.hasDerivAt_sin _).comp_hasFDerivAt ξ (hasFDerivAt_travelingWaveArg ξ)
  ext a
  fin_cases a <;> simp [partialVec_apply, hf.fderiv, mul_comm]

private lemma bvpMomentumX_travelingWave (T : ℝ) (ξ : Fin 2 → ℝ) :
    bvpMomentumX (minkowskiMetric 1 1) T (fun _ ↦ 0) (fun ζ ↦ ζ) travelingWavePhi ξ =
      let k := (Real.pi * Real.cos (Real.pi * (ξ 0 - ξ 1))) ^ 2 / T
      mat2 (1 + k) k (-k) (1 - k) := by
  have hJ : jacobianMatrix (fun ζ : Fin 2 → ℝ ↦ ζ) ξ = 1 := by
    ext μ a; simp [jacobianMatrix_apply, Matrix.one_apply, Pi.single_apply]
  have hg : inducedMetric (minkowskiMetric 1 1) (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      mat2 1 0 0 (-1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [inducedMetric_apply, Fin.sum_univ_two]
  have hadj1 : (mat2 1 0 0 (-1)).adjugate = mat2 (-1) 0 0 1 := by
    rw [Matrix.adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  set c_val := Real.pi * Real.cos (Real.pi * (ξ 0 - ξ 1))
  have hdφ : partialVec travelingWavePhi ξ = ![c_val, -c_val] := partialVec_travelingWavePhi ξ
  have hadj2 : (mat2 1 0 0 (-1) + Matrix.vecMulVec ![c_val, -c_val] ![c_val, -c_val]).adjugate =
      mat2 (-1 + c_val ^ 2) (c_val ^ 2) (c_val ^ 2) (1 + c_val ^ 2) := by
    have hsum : mat2 1 0 0 (-1) + Matrix.vecMulVec ![c_val, -c_val] ![c_val, -c_val] =
        mat2 (1 + c_val ^ 2) (-c_val ^ 2) (-c_val ^ 2) (-1 + c_val ^ 2) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [hsum, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  ext μ a
  rw [bvpMomentumX_apply, novelSquaredBVPJDeriv_apply_of_isSymm (minkowskiMetric_isSymm 1 1),
    hJ, hg, hdφ, hadj1, hadj2]
  fin_cases μ <;> fin_cases a <;>
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.single_apply] <;> ring

/-- **Joint Intended-Domain Non-Vacuity Theorem**: on the `(1+1)`-dimensional box
`[0, 1] × [0, 2]` with Minkowski metric `G = diag(1, -1)`, `V = 0`, `T = 2`, coordinate map
`X(τ, σ) = (τ, σ)`, and nonzero field `φ(τ, σ) = sin(π(τ - σ))`:
1. Both coupled Euler–Lagrange equations `elOperatorX` and `elOperatorφ` vanish identically at
   every `ξ ∈ [0, 1] × [0, 2]`.
2. For time-translation `δX(ξ) = ![1, 0]`, the Noether divergence vanishes everywhere on `ℝ²`.
3. The net spatial boundary flux vanishes for every `τ`, and the continuum Noether charge is
   strictly positive, nontrivial (`Q_t(τ) = 2 + π² / 2`), and conserved across all
   `τ₁, τ₂ ∈ [0, 1]`. -/
theorem travelingWave_coupled_eom_and_noether_witness :
    let G := minkowskiMetric 1 1
    let T : ℝ := 2
    let V : ℝ → ℝ := fun _ ↦ 0
    let a : Fin 2 → ℝ := ![0, 0]
    let b : Fin 2 → ℝ := ![1, 2]
    let X : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ξ ↦ ξ
    let δt : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ ![1, 0]
    (∀ ξ ∈ Icc a b, ∀ μ : Fin 2, elOperatorX G T V X travelingWavePhi ξ μ = 0) ∧
      (∀ ξ ∈ Icc a b, elOperatorφ G T V X travelingWavePhi ξ = 0) ∧
      (∀ ξ : Fin 2 → ℝ,
        ∑ c : Fin 2, fderiv ℝ (noetherCurrent G T V X δt travelingWavePhi c) ξ (Pi.single c 1) =
          0) ∧
      (∀ τ₁ ∈ Icc (0 : ℝ) 1, ∀ τ₂ ∈ Icc (0 : ℝ) 1,
        noetherCharge G T V (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 2) X δt travelingWavePhi τ₁ =
          noetherCharge G T V (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 2) X δt travelingWavePhi τ₂) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        noetherCharge G T V (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 2) X δt travelingWavePhi τ =
          2 + Real.pi ^ 2 / 2) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        0 < noetherCharge G T V (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 2) X δt travelingWavePhi τ) ∧
      travelingWavePhi ![1 / 2, 0] = 1 := by
  intro G T V a b X δt
  have harg_smooth : ContDiff ℝ ⊤ (fun ζ : Fin 2 → ℝ ↦ Real.pi * (ζ 0 - ζ 1)) :=
    contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).sub
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1))
  have hX_smooth : ContDiffOn ℝ 2 X univ := contDiff_id.contDiffOn
  have hφ_smooth : ContDiffOn ℝ 2 travelingWavePhi univ :=
    ((Real.contDiff_sin.comp harg_smooth).of_le le_top).contDiffOn
  have hδt_smooth : ContDiffOn ℝ 1 δt univ := contDiffOn_const
  let k : (Fin 2 → ℝ) → ℝ := fun ξ ↦ (Real.pi * Real.cos (Real.pi * (ξ 0 - ξ 1))) ^ 2 / T
  let L_arg : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    Real.pi • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0 -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1)
  have hcos_f : ∀ ξ : Fin 2 → ℝ,
      HasFDerivAt (fun Y : Fin 2 → ℝ ↦ Real.pi * Real.cos (Real.pi * (Y 0 - Y 1)))
        (Real.pi • ((-Real.sin (Real.pi * (ξ 0 - ξ 1))) • L_arg)) ξ := fun ξ ↦ by
    have hc := (Real.hasDerivAt_cos (Real.pi * (ξ 0 - ξ 1))).comp_hasFDerivAt ξ
      (hasFDerivAt_travelingWaveArg ξ)
    exact (hc.const_smul Real.pi).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hk_f : ∀ ξ : Fin 2 → ℝ,
      HasFDerivAt k
        (T⁻¹ • ((2 * (Real.pi * Real.cos (Real.pi * (ξ 0 - ξ 1)))) •
          (Real.pi • ((-Real.sin (Real.pi * (ξ 0 - ξ 1))) • L_arg)))) ξ := fun ξ ↦ by
    have hp := (hasDerivAt_pow 2 (Real.pi * Real.cos (Real.pi * (ξ 0 - ξ 1)))).comp_hasFDerivAt
      ξ (hcos_f ξ)
    have hpk := (hp.const_smul T⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ by
      change k ζ = T⁻¹ * (Real.pi * Real.cos (Real.pi * (ζ 0 - ζ 1))) ^ 2
      simp only [k, div_eq_mul_inv, mul_comm])
    exact hpk.congr_fderiv (by simp)
  have hk_deriv : ∀ ξ : Fin 2 → ℝ,
      let dk := -(Real.pi ^ 3 * 2 * Real.cos (Real.pi * (ξ 0 - ξ 1)) *
        Real.sin (Real.pi * (ξ 0 - ξ 1)) / T)
      fderiv ℝ k ξ (Pi.single 0 1) = dk ∧ fderiv ℝ k ξ (Pi.single 1 1) = -dk := fun ξ ↦ by
    intro dk
    rw [(hk_f ξ).fderiv]
    constructor
    · simp only [L_arg, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.proj_apply,
        Pi.single_apply, smul_eq_mul, dk]
      norm_num; ring
    · simp only [L_arg, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.proj_apply,
        Pi.single_apply, smul_eq_mul, dk]
      norm_num; ring
  have helX : ∀ ξ : Fin 2 → ℝ, ∀ μ : Fin 2, elOperatorX G T V X travelingWavePhi ξ μ = 0 := by
    intro ξ μ
    obtain ⟨hk0, hk1⟩ := hk_deriv ξ
    have hdk := hk_f ξ
    rw [elOperatorX_def, Fin.sum_univ_two]
    fin_cases μ
    · have hm00 : (fun ζ ↦ bvpMomentumX G T V X travelingWavePhi ζ 0 0) = fun ζ ↦ 1 + k ζ :=
        funext fun ζ ↦ by rw [bvpMomentumX_travelingWave T ζ]; rfl
      have hm01 : (fun ζ ↦ bvpMomentumX G T V X travelingWavePhi ζ 0 1) = k :=
        funext fun ζ ↦ by rw [bvpMomentumX_travelingWave T ζ]; rfl
      change -(fderiv ℝ (fun ζ ↦ bvpMomentumX G T V X travelingWavePhi ζ 0 0) ξ (Pi.single 0 1) +
        fderiv ℝ (fun ζ ↦ bvpMomentumX G T V X travelingWavePhi ζ 0 1) ξ (Pi.single 1 1)) = 0
      rw [hm00, hm01]
      have hf : HasFDerivAt (fun ζ ↦ 1 + k ζ)
          (0 + T⁻¹ • ((2 * (Real.pi * Real.cos (Real.pi * (ξ 0 - ξ 1)))) •
            (Real.pi • ((-Real.sin (Real.pi * (ξ 0 - ξ 1))) • L_arg)))) ξ :=
        ((hasFDerivAt_const (1 : ℝ) ξ).add hdk).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hd0 : fderiv ℝ (fun ζ ↦ 1 + k ζ) ξ (Pi.single 0 1) = fderiv ℝ k ξ (Pi.single 0 1) := by
        rw [hf.fderiv, hdk.fderiv, zero_add]
      rw [hd0, hk0, hk1]; ring
    · have hm10 : (fun ζ ↦ bvpMomentumX G T V X travelingWavePhi ζ 1 0) = fun ζ ↦ -k ζ :=
        funext fun ζ ↦ by rw [bvpMomentumX_travelingWave T ζ]; rfl
      have hm11 : (fun ζ ↦ bvpMomentumX G T V X travelingWavePhi ζ 1 1) = fun ζ ↦ 1 - k ζ :=
        funext fun ζ ↦ by rw [bvpMomentumX_travelingWave T ζ]; rfl
      change -(fderiv ℝ (fun ζ ↦ bvpMomentumX G T V X travelingWavePhi ζ 1 0) ξ (Pi.single 0 1) +
        fderiv ℝ (fun ζ ↦ bvpMomentumX G T V X travelingWavePhi ζ 1 1) ξ (Pi.single 1 1)) = 0
      rw [hm10, hm11]
      have hfn : HasFDerivAt (fun ζ ↦ -k ζ)
          (-(T⁻¹ • ((2 * (Real.pi * Real.cos (Real.pi * (ξ 0 - ξ 1)))) •
            (Real.pi • ((-Real.sin (Real.pi * (ξ 0 - ξ 1))) • L_arg))))) ξ :=
        hdk.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hfs : HasFDerivAt (fun ζ ↦ 1 - k ζ)
          (0 - T⁻¹ • ((2 * (Real.pi * Real.cos (Real.pi * (ξ 0 - ξ 1)))) •
            (Real.pi • ((-Real.sin (Real.pi * (ξ 0 - ξ 1))) • L_arg)))) ξ :=
        ((hasFDerivAt_const (1 : ℝ) ξ).sub hdk).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hd0 : fderiv ℝ (fun ζ ↦ -k ζ) ξ (Pi.single 0 1) = -(fderiv ℝ k ξ (Pi.single 0 1)) := by
        rw [hfn.fderiv, hdk.fderiv]; rfl
      have hd1 : fderiv ℝ (fun ζ ↦ 1 - k ζ) ξ (Pi.single 1 1) =
          -(fderiv ℝ k ξ (Pi.single 1 1)) := by
        rw [hfs.fderiv, hdk.fderiv, zero_sub]; rfl
      rw [hd0, hd1, hk0, hk1]; ring
  have helφ : ∀ ξ : Fin 2 → ℝ, elOperatorφ G T V X travelingWavePhi ξ = 0 := fun ξ ↦ by
    have hwave := elOperatorφ_trivialX_eq_stdWave (d := 1) (c := 1) one_ne_zero ⟨0, rfl⟩ T
      (φ := travelingWavePhi) ξ
    change elOperatorφ (minkowskiMetric 1 1) T (fun _ ↦ 0) (fun ζ ↦ ζ) travelingWavePhi ξ = 0
    rw [hwave, stdWaveOperator_def, Fin.sum_univ_one]
    have hp0 : (fun Y ↦ partialVec travelingWavePhi Y 0) =
        fun Y ↦ Real.pi * Real.cos (Real.pi * (Y 0 - Y 1)) :=
      funext fun Y ↦ by rw [partialVec_travelingWavePhi]; rfl
    have hp1 : (fun Y ↦ partialVec travelingWavePhi Y (0 : Fin 1).succ) =
        fun Y ↦ -(Real.pi * Real.cos (Real.pi * (Y 0 - Y 1))) :=
      funext fun Y ↦ by rw [partialVec_travelingWavePhi]; rfl
    have hneg : HasFDerivAt (fun Y ↦ -(Real.pi * Real.cos (Real.pi * (Y 0 - Y 1))))
        (-(Real.pi • ((-Real.sin (Real.pi * (ξ 0 - ξ 1))) • L_arg))) ξ :=
      (hcos_f ξ).neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [hp0, hp1, (hcos_f ξ).fderiv, hneg.fderiv]
    simp only [L_arg, Fin.succ_zero_eq_one, _root_.neg_apply, _root_.smul_apply, _root_.sub_apply,
      ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
    norm_num
  have hdiv0 : ∀ ξ : Fin 2 → ℝ,
      ∑ c : Fin 2, fderiv ℝ (noetherCurrent G T V X δt travelingWavePhi c) ξ (Pi.single c 1) =
        0 := fun ξ ↦
    noether_divergence_eq_zero G T contDiff_const isOpen_univ hX_smooth hφ_smooth hδt_smooth
      (mem_univ ξ) (noether_symmetry_deriv_eq_zero_translation G T V X travelingWavePhi ![1, 0] ξ)
      (helX ξ)
  have hbnd0 : ∀ τ ∈ Ioo (0 : ℝ) 1,
      TauCeti.boxBoundarySum (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (2 : ℝ))
        (fun i σ ↦ noetherCurrent G T V X δt travelingWavePhi i.succ (Fin.cons τ σ)) = 0 := by
    intro τ _
    rw [TauCeti.boxBoundarySum_def, Fin.sum_univ_one]
    have hcur1 : ∀ s : ℝ,
        noetherCurrent G T V X δt travelingWavePhi 1 ![τ, s] = k ![τ, s] := fun s ↦ by
      rw [noetherCurrent_def, Fin.sum_univ_two, bvpMomentumX_travelingWave T]
      simp [δt, k]
    have hins : ∀ (v : ℝ) (x : Fin 0 → ℝ),
        Fin.cons τ ((0 : Fin 1).insertNth v x) = ![τ, v] := fun v x ↦ by
      ext i; fin_cases i <;> rfl
    simp_rw [Fin.succ_zero_eq_one, hins, hcur1]
    have hper : k ![τ, 2] = k ![τ, 0] := by
      simp only [k, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      have harg : Real.pi * (τ - 2) = Real.pi * τ - 2 * Real.pi := by ring
      rw [harg, Real.cos_sub_two_pi]
    rw [hper, sub_self]
  have hQ_const : ∀ τ₁ ∈ Icc (0 : ℝ) 1, ∀ τ₂ ∈ Icc (0 : ℝ) 1,
      noetherCharge G T V (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 2) X δt travelingWavePhi τ₁ =
        noetherCharge G T V (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 2) X δt travelingWavePhi τ₂ :=
    noetherCharge_const_of_boundary_zero G T contDiff_const zero_le_one
      (fun _ ↦ by norm_num) isOpen_univ (fun _ _ _ _ ↦ mem_univ _) hX_smooth hφ_smooth
      hδt_smooth
      (fun ξ _ ↦ noether_symmetry_deriv_eq_zero_translation G T V X travelingWavePhi ![1, 0] ξ)
      (fun ξ _ ↦ helX ξ) hbnd0
  have hQ0_fin1 :
      noetherCharge G T V (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 2) X δt travelingWavePhi 0 =
        ∫ σ in Icc (0 : ℝ) 2, (1 + Real.pi ^ 2 * (Real.cos (Real.pi * σ)) ^ 2 / 2) := by
    rw [noetherCharge_def]
    have hcongr :
        (∫ x in Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (2 : ℝ)),
          noetherCurrent G T V X δt travelingWavePhi 0 (Fin.cons 0 x)) =
          ∫ x in Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (2 : ℝ)),
            (1 + Real.pi ^ 2 * (Real.cos (Real.pi * x 0)) ^ 2 / 2) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      rw [show Fin.cons (0 : ℝ) x = ![0, x 0] from by ext i; fin_cases i <;> rfl,
        noetherCurrent_def, Fin.sum_univ_two, bvpMomentumX_travelingWave T]
      simp only [δt, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
        zero_sub, mul_neg, Real.cos_neg]
      change 1 + (Real.pi * Real.cos (Real.pi * x 0)) ^ 2 / 2 =
        1 + Real.pi ^ 2 * (Real.cos (Real.pi * x 0)) ^ 2 / 2
      ring
    rw [hcongr]
    let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hpre : e ⁻¹' Icc (0 : ℝ) 2 = Icc (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (2 : ℝ)) := by
      ext x; simp only [mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_one]; rfl
    rw [← hpre, ← (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      e.measurableEmbedding (fun σ ↦ 1 + Real.pi ^ 2 * (Real.cos (Real.pi * σ)) ^ 2 / 2)
      (Icc 0 2)]
    rfl
  have hQ0_val :
      noetherCharge G T V (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 2) X δt travelingWavePhi 0 =
        2 + Real.pi ^ 2 / 2 := by
    rw [hQ0_fin1, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    let f : ℝ → ℝ := fun σ ↦ 1 + Real.pi ^ 2 * (Real.cos (Real.pi * σ)) ^ 2 / 2
    let F : ℝ → ℝ := fun σ ↦ (1 + Real.pi ^ 2 / 4) * σ + (Real.pi / 8) * Real.sin (2 * Real.pi * σ)
    have hf_cont : Continuous f :=
      continuous_const.add ((continuous_const.mul ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).pow 2)).div_const 2)
    have hF_deriv : ∀ σ ∈ Set.uIcc 0 2, HasDerivAt F (f σ) σ := fun σ _ ↦ by
      have harg : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) σ := by
        simpa using (hasDerivAt_id σ).const_mul (2 * Real.pi)
      have hsin := ((Real.hasDerivAt_sin (2 * Real.pi * σ)).comp σ harg).const_mul (Real.pi / 8)
      have hlin : HasDerivAt (fun x : ℝ ↦ (1 + Real.pi ^ 2 / 4) * x) (1 + Real.pi ^ 2 / 4) σ := by
        simpa using (hasDerivAt_id σ).const_mul (1 + Real.pi ^ 2 / 4)
      refine (hlin.add hsin).congr_deriv ?_
      have hcos2 : Real.cos (2 * Real.pi * σ) = 2 * Real.cos (Real.pi * σ) ^ 2 - 1 := by
        rw [show 2 * Real.pi * σ = 2 * (Real.pi * σ) by ring, Real.cos_two_mul]
      dsimp only [f]
      rw [hcos2]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hf_cont.intervalIntegrable 0 2)]
    have h4pi : Real.sin (2 * Real.pi * 2) = 0 := by
      rw [show (2 * Real.pi * 2 : ℝ) = ((4 : ℕ) : ℝ) * Real.pi by norm_num; ring,
        Real.sin_nat_mul_pi]
    simp only [F, h4pi, mul_zero, add_zero, Real.sin_zero, sub_zero]
    ring
  have hQ_eval : ∀ τ ∈ Icc (0 : ℝ) 1,
      noetherCharge G T V (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 2) X δt travelingWavePhi τ =
        2 + Real.pi ^ 2 / 2 := fun τ hτ ↦
    (hQ_const τ hτ 0 ⟨le_rfl, zero_le_one⟩).trans hQ0_val
  refine ⟨fun ξ _ ↦ helX ξ, fun ξ _ ↦ helφ ξ, hdiv0, hQ_const, hQ_eval,
    fun τ hτ ↦ (hQ_eval τ hτ).symm ▸ by positivity, ?_⟩
  · rw [travelingWavePhi_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]

end TravelingWaveWitness

end Papers.arxiv_2404_18676
