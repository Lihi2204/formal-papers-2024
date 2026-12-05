module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Brojatsch, Bastian Harrach, "On the
   required number of electrodes for uniqueness and convex reformulation in an inverse
   coefficient problem", arXiv:2411.00482, https://arxiv.org/abs/2411.00482, DOI:
   https://doi.org/10.1088/1361-6420/ae1055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2411_00482.ShuntSpace

import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Forward Shunt Electrode Robin Transmission Problem

Variational Lax--Milgram solvability, Neumann-to-Dirichlet shunt forward map
$\mathcal{F} : \mathbb{R}^n_+ \to \mathbb{S}^m_+$, positive (semi)definiteness, infinite
differentiability, exact Fréchet derivative, and Loewner antitonicity and convexity for the shunt
electrode Robin transmission problem (`arXiv:2411.00482`).

## Main declarations

* General $L^\infty_+(\Gamma)$ variational solvability:
  `shuntMeasSolution`, `apply_shuntMeasSolution_eq`, `eq_shuntMeasSolution`,
  `existsUnique_shuntMeasSolution`, `shuntMeasSolution_add`, `shuntMeasSolution_smul`,
  `shuntMeasSolution_eq_zero_iff`.
* Piecewise-constant shunt forward map:
  `shuntSolution`, `apply_shuntSolution_eq`, `eq_shuntSolution`, `shuntSolution_add`,
  `shuntSolution_smul`, `shuntSolution_eq_sum_single`, `shuntSolution_eq_zero_iff`,
  `shuntForwardMap`, `shuntForwardMap_mulVec_apply`, `dotProduct_shuntForwardMap_mulVec`,
  `shuntForwardMap_isSymm`, `shuntForwardMap_posSemidef`,
  `shuntForwardMap_posDef_iff_linearIndependent`, `shuntForwardMap_posDef_of_isSeparatedElectrodes`.
* Smoothness, exact Fréchet derivative, antitonicity, and convexity:
  `shuntForwardMap_contDiffOn`, `shuntForwardMap_continuousOn`,
  `shuntForwardMap_differentiableAt`, `shuntForwardMap_fderiv_dotProduct`,
  `shuntForwardMap_fderiv_isSymm`, `shuntForwardMap_fderiv_nonpos`,
  `shuntForwardMap_fderiv_le_sub`, `shuntForwardMap_antitone`, `shuntForwardMap_convex`.

## Source correspondence

`requirednumberofelectrodes.tex` (`arXiv:2411.00482`), lines 227–246,
364–386, 426–435:
* Lines 227–232: `shuntMeasSolution`, `existsUnique_shuntMeasSolution`.
* Lines 232–240: `shuntSolution`, `shuntForwardMap`,
  `dotProduct_shuntForwardMap_mulVec`, `shuntForwardMap_isSymm`, `shuntForwardMap_posSemidef`,
  `shuntForwardMap_posDef_of_isSeparatedElectrodes`.
* `\label{monoton}` (lines 364–385, 426–435): `shuntForwardMap_contDiffOn`,
  `shuntForwardMap_fderiv_dotProduct`, `shuntForwardMap_fderiv_nonpos`,
  `shuntForwardMap_fderiv_le_sub`, `shuntForwardMap_antitone`, `shuntForwardMap_convex`.

## Formalization Notes

* Line 237 asserts strict positive definiteness $\mathcal{F}(\gamma) \in \mathbb{S}^m_+$ for
  arbitrary measurable electrodes of positive measure; in general $\mathcal{F}(\gamma)$ is positive
  semidefinite (`shuntForwardMap_posSemidef`), and strictly positive definite if and only if
  `electrodeVoltageL` is linearly independent (`shuntForwardMap_posDef_iff_linearIndependent`),
  which holds under `IsSeparatedElectrodes` (`shuntForwardMap_posDef_of_isSeparatedElectrodes`).
* Line 367 writes $\mathrm{d}x$ rather than $\mathrm{d}s$ in the boundary integral over
  $\Gamma_i$; `shuntForwardMap_fderiv_dotProduct` integrates the Robin traces against
  `euclideanSurfaceMeasure Ω₁` restricted to `Γ i`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_00482

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Section 1: General `L^∞_+(Γ)` Variational Solvability -/

section MeasurableSolvability

variable {d : ℕ} (hd : 0 < d) {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))}
  (hshunt : IsShuntDomain Ω Ω₁) {m : ℕ} (E : Fin m → Set (EuclideanSpace ℝ (Fin d)))

/-- Unique Lax--Milgram variational solution of the shunt electrode Robin transmission problem for a
general measurable bounded positive transmission coefficient `γ_fn ∈ L^∞_+(Γ)`. -/
def shuntMeasSolution {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {γ_fn : EuclideanSpace ℝ (Fin d) → ℝ} (hγ_meas : Measurable γ_fn)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hγ_bound : ∀ᵐ x ∂(euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))),
      γ_fn x ∈ Set.Icc c₀ C₀)
    (I : Fin m → ℝ) :
    shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E :=
  (isCoercive_shuntMeasBilinearForm hd hshunt E hσ₁ hσ₂ hγ_meas hc₀ hγ_bound).solutionOfFunctional
    (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I)

/-- Existence and uniqueness of the variational solution to the shunt electrode Robin problem for
every measurable bounded positive `γ_fn ∈ L^∞_+(Γ)` and applied current vector `I : Fin m → ℝ`. -/
theorem existsUnique_shuntMeasSolution {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {γ_fn : EuclideanSpace ℝ (Fin d) → ℝ} (hγ_meas : Measurable γ_fn)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (hγ_bound : ∀ᵐ x ∂(euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))),
      γ_fn x ∈ Set.Icc c₀ C₀)
    (I : Fin m → ℝ) :
    ∃! u : shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E,
      ∀ v : shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E,
        shuntMeasBilinearForm hd hshunt.isBoundedLipschitzDomain_outer
          hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E σ₁ σ₂ hγ_meas hγ_bound
          u v = currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I v :=
  (isCoercive_shuntMeasBilinearForm hd hshunt E hσ₁ hσ₂ hγ_meas hc₀
    hγ_bound).existsUnique_forall_eq
    (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I)

section MeasurableSolvabilityAPI

variable {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
  {γ_fn : EuclideanSpace ℝ (Fin d) → ℝ} (hγ_meas : Measurable γ_fn)
  {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
  (hγ_bound : ∀ᵐ x ∂(euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))),
    γ_fn x ∈ Set.Icc c₀ C₀)

theorem shuntMeasSolution_def (I : Fin m → ℝ) :
    shuntMeasSolution hd hshunt E hσ₁ hσ₂ hγ_meas hc₀ hγ_bound I =
      (isCoercive_shuntMeasBilinearForm hd hshunt E hσ₁ hσ₂ hγ_meas hc₀
        hγ_bound).solutionOfFunctional
        (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I) := by rfl

/-- Variational equation satisfied by `shuntMeasSolution`. -/
theorem apply_shuntMeasSolution_eq (I : Fin m → ℝ)
    (v : shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) :
    shuntMeasBilinearForm hd hshunt.isBoundedLipschitzDomain_outer
      hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E σ₁ σ₂ hγ_meas hγ_bound
      (shuntMeasSolution hd hshunt E hσ₁ hσ₂ hγ_meas hc₀ hγ_bound I) v =
      currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I v :=
  (isCoercive_shuntMeasBilinearForm hd hshunt E hσ₁ hσ₂ hγ_meas hc₀
    hγ_bound).apply_solutionOfFunctional_eq _ v

/-- Uniqueness characterization of `shuntMeasSolution`. -/
theorem eq_shuntMeasSolution {I : Fin m → ℝ}
    {u : shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hu : ∀ v : shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E,
      shuntMeasBilinearForm hd hshunt.isBoundedLipschitzDomain_outer
        hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E σ₁ σ₂ hγ_meas hγ_bound
        u v = currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I v) :
    u = shuntMeasSolution hd hshunt E hσ₁ hσ₂ hγ_meas hc₀ hγ_bound I :=
  (isCoercive_shuntMeasBilinearForm hd hshunt E hσ₁ hσ₂ hγ_meas hc₀
    hγ_bound).eq_solutionOfFunctional hu

/-- Additivity of `shuntMeasSolution` in the applied current vector `I`. -/
theorem shuntMeasSolution_add (I J : Fin m → ℝ) :
    shuntMeasSolution hd hshunt E hσ₁ hσ₂ hγ_meas hc₀ hγ_bound (I + J) =
      shuntMeasSolution hd hshunt E hσ₁ hσ₂ hγ_meas hc₀ hγ_bound I +
        shuntMeasSolution hd hshunt E hσ₁ hσ₂ hγ_meas hc₀ hγ_bound J := by
  symm
  refine eq_shuntMeasSolution hd hshunt E hσ₁ hσ₂ hγ_meas hc₀ hγ_bound fun v ↦ ?_
  simp only [map_add, add_apply,
    apply_shuntMeasSolution_eq hd hshunt E hσ₁ hσ₂ hγ_meas hc₀ hγ_bound,
    currentForcingL_add]

/-- Scalar homogeneity of `shuntMeasSolution` in the applied current vector `I`. -/
theorem shuntMeasSolution_smul (c : ℝ) (I : Fin m → ℝ) :
    shuntMeasSolution hd hshunt E hσ₁ hσ₂ hγ_meas hc₀ hγ_bound (c • I) =
      c • shuntMeasSolution hd hshunt E hσ₁ hσ₂ hγ_meas hc₀ hγ_bound I := by
  symm
  refine eq_shuntMeasSolution hd hshunt E hσ₁ hσ₂ hγ_meas hc₀ hγ_bound fun v ↦ ?_
  simp only [map_smul, smul_apply,
    apply_shuntMeasSolution_eq hd hshunt E hσ₁ hσ₂ hγ_meas hc₀ hγ_bound,
    currentForcingL_smul]

/-- `shuntMeasSolution` vanishes if and only if the applied current functional `currentForcingL`
vanishes. -/
theorem shuntMeasSolution_eq_zero_iff (I : Fin m → ℝ) :
    shuntMeasSolution hd hshunt E hσ₁ hσ₂ hγ_meas hc₀ hγ_bound I = 0 ↔
      currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I = 0 := by
  constructor
  · intro h0
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 := apply_shuntMeasSolution_eq hd hshunt E hσ₁ hσ₂ hγ_meas hc₀ hγ_bound I v
    simp only [h0, map_zero, zero_apply] at h1
    exact h1.symm
  · intro hf0
    symm
    refine eq_shuntMeasSolution hd hshunt E hσ₁ hσ₂ hγ_meas hc₀ hγ_bound fun v ↦ ?_
    simp only [map_zero, zero_apply, hf0]

end MeasurableSolvabilityAPI

end MeasurableSolvability

/-! ### Section 2: Piecewise-Constant Forward Operator and Positive (Semi)Definiteness -/

section ForwardMapAPI

variable {d : ℕ} (hd : 0 < d) {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))}
  (hshunt : IsShuntDomain Ω Ω₁) {m n : ℕ}
  (E : Fin m → Set (EuclideanSpace ℝ (Fin d)))

/-- Variational Lax--Milgram solution `u_γ^{(I)} ∈ H¹_□(Ω)` of the shunt electrode Robin
transmission problem for piecewise-constant `γ : Fin n → ℝ` (defined as `0` outside the positive
orthant). -/
def shuntSolution {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (γ : Fin n → ℝ) (I : Fin m → ℝ) :
    shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E :=
  if hγ : ∀ i, 0 < γ i then
    (isCoercive_shuntBilinearForm hd hshunt E hΓ hσ₁ hσ₂ hγ).solutionOfFunctional
      (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I)
  else 0

section ForwardMapDefs

variable {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
  {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)

theorem shuntSolution_def (γ : Fin n → ℝ) (I : Fin m → ℝ) :
    shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I =
      if hγ : ∀ i, 0 < γ i then
        (isCoercive_shuntBilinearForm hd hshunt E hΓ hσ₁ hσ₂ hγ).solutionOfFunctional
          (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I)
      else 0 := by rfl

/-- Variational equation satisfied by `shuntSolution` on `posOrthant n`. -/
theorem apply_shuntSolution_eq {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) (I : Fin m → ℝ)
    (v : shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) :
    shuntBilinearForm hd hshunt.isBoundedLipschitzDomain_outer
      hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ
      (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I) v =
      currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I v := by
  simp only [shuntSolution_def, dite_eq_left_of_eq_true (eq_true hγ)]
  exact (isCoercive_shuntBilinearForm hd hshunt E hΓ hσ₁ hσ₂ hγ).apply_solutionOfFunctional_eq
    (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I) v

/-- Uniqueness characterization of `shuntSolution` on `posOrthant n`. -/
theorem eq_shuntSolution {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) {I : Fin m → ℝ}
    {u : shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hu : ∀ v : shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E,
      shuntBilinearForm hd hshunt.isBoundedLipschitzDomain_outer
        hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ u v =
        currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I v) :
    u = shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I := by
  rw [shuntSolution_def, dite_eq_left_of_eq_true (eq_true hγ)]
  exact (isCoercive_shuntBilinearForm hd hshunt E hΓ hσ₁ hσ₂ hγ).eq_solutionOfFunctional hu

/-- Additivity of `shuntSolution` in the applied current vector `I`. -/
theorem shuntSolution_add {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) (I J : Fin m → ℝ) :
    shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ (I + J) =
      shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I +
        shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ J := by
  symm
  refine eq_shuntSolution hd hshunt E hΓ hσ₁ hσ₂ hγ fun v ↦ ?_
  simp only [map_add, add_apply, apply_shuntSolution_eq hd hshunt E hΓ hσ₁ hσ₂ hγ,
    currentForcingL_add]

/-- Scalar homogeneity of `shuntSolution` in the applied current vector `I`. -/
theorem shuntSolution_smul {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) (c : ℝ) (I : Fin m → ℝ) :
    shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ (c • I) =
      c • shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I := by
  symm
  refine eq_shuntSolution hd hshunt E hΓ hσ₁ hσ₂ hγ fun v ↦ ?_
  simp only [map_smul, smul_apply, apply_shuntSolution_eq hd hshunt E hΓ hσ₁ hσ₂ hγ,
    currentForcingL_smul]

/-- Basis expansion of `shuntSolution` along unit electrode currents `Pi.single k 1`. -/
theorem shuntSolution_eq_sum_single {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) (I : Fin m → ℝ) :
    shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I =
      ∑ k : Fin m, I k • shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ (Pi.single k 1) := by
  symm
  refine eq_shuntSolution hd hshunt E hΓ hσ₁ hσ₂ hγ fun v ↦ ?_
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, apply_shuntSolution_eq hd hshunt E hΓ hσ₁ hσ₂ hγ]
  rw [currentForcingL_eq_sum_single, FunLike.coe_sum, Finset.sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- `shuntSolution` vanishes if and only if `currentForcingL` vanishes. -/
theorem shuntSolution_eq_zero_iff {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) (I : Fin m → ℝ) :
    shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I = 0 ↔
      currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I = 0 := by
  constructor
  · intro h0
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have h1 := apply_shuntSolution_eq hd hshunt E hΓ hσ₁ hσ₂ hγ I v
    simp only [h0, map_zero, zero_apply] at h1
    exact h1.symm
  · intro hf0
    symm
    refine eq_shuntSolution hd hshunt E hΓ hσ₁ hσ₂ hγ fun v ↦ ?_
    simp only [map_zero, zero_apply, hf0]

/-- Shunt-electrode Neumann-to-Dirichlet forward map `F : ℝ^n → Matrix (Fin m) (Fin m) ℝ`
sending piecewise-constant Robin parameter `γ` to the current-to-voltage matrix whose `(j, k)`
entry is the voltage on electrode `E j` under unit current applied to `E k`. -/
def shuntForwardMap (γ : Fin n → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j k ↦ electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E j
    (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ (Pi.single k 1))

theorem shuntForwardMap_def (γ : Fin n → ℝ) :
    shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ =
      Matrix.of fun j k ↦ electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E j
        (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ (Pi.single k 1)) := by rfl

@[simp, grind =]
theorem shuntForwardMap_apply (γ : Fin n → ℝ) (j k : Fin m) :
    shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ j k =
      electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E j
        (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ (Pi.single k 1)) := by rfl

/-- Action of `shuntForwardMap` on any applied current vector `I : Fin m → ℝ` yields the vector
of electrode voltages `U_j = electrodeVoltageL j (shuntSolution γ I)`. -/
theorem shuntForwardMap_mulVec_apply {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) (I : Fin m → ℝ)
    (j : Fin m) :
    (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ *ᵥ I) j =
      electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E j
        (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I) := by
  simp only [shuntSolution_eq_sum_single hd hshunt E hΓ hσ₁ hσ₂ hγ I, map_sum, map_smul,
    Matrix.mulVec, dotProduct, shuntForwardMap_apply, smul_eq_mul, mul_comm]

/-- Variational energy identity `Iᵀ F(γ) J = b_γ(u_γ^{(I)}, u_γ^{(J)})`. -/
theorem dotProduct_shuntForwardMap_mulVec {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i)
    (I J : Fin m → ℝ) :
    I ⬝ᵥ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ *ᵥ J) =
      shuntBilinearForm hd hshunt.isBoundedLipschitzDomain_outer
        hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ
        (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I)
        (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ J) := by
  rw [apply_shuntSolution_eq hd hshunt E hΓ hσ₁ hσ₂ hγ I, currentForcingL_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [shuntForwardMap_mulVec_apply hd hshunt E hΓ hσ₁ hσ₂ hγ J j]

private lemma single_dotProduct_mulVec_single {k₀ : ℕ} (M : Matrix (Fin k₀) (Fin k₀) ℝ)
    (j k : Fin k₀) :
    Pi.single j (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single k 1) = M j k := by
  classical
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-- Symmetry of the shunt-electrode measurement matrix `F(γ)` for all `γ ∈ ℝ^n_+`. -/
theorem shuntForwardMap_isSymm {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) :
    (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ).IsSymm := by
  refine Matrix.IsSymm.ext fun j k ↦ ?_
  calc
    (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ) k j
      = Pi.single k (1 : ℝ) ⬝ᵥ
          (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ *ᵥ Pi.single j 1) :=
        (single_dotProduct_mulVec_single _ k j).symm
    _ = shuntBilinearForm hd hshunt.isBoundedLipschitzDomain_outer
          hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ
          (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ (Pi.single k 1))
          (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ (Pi.single j 1)) :=
        dotProduct_shuntForwardMap_mulVec hd hshunt E hΓ hσ₁ hσ₂ hγ _ _
    _ = shuntBilinearForm hd hshunt.isBoundedLipschitzDomain_outer
          hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ
          (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ (Pi.single j 1))
          (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ (Pi.single k 1)) :=
        shuntBilinearForm_symm _ _ _ _ _ _ _ _ _ _ _
    _ = Pi.single j (1 : ℝ) ⬝ᵥ
          (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ *ᵥ Pi.single k 1) :=
        (dotProduct_shuntForwardMap_mulVec hd hshunt E hΓ hσ₁ hσ₂ hγ _ _).symm
    _ = (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ) j k :=
        single_dotProduct_mulVec_single _ j k

/-- Positive semidefiniteness of `F(γ)` for all `γ ∈ ℝ^n_+`. -/
theorem shuntForwardMap_posSemidef {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) :
    (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (shuntForwardMap_isSymm hd hshunt E hΓ hσ₁ hσ₂ hγ),
      fun I ↦ ?_⟩
  rw [star_trivial, dotProduct_shuntForwardMap_mulVec hd hshunt E hΓ hσ₁ hσ₂ hγ I I]
  exact shuntBilinearForm_self_nonneg hd hshunt.isBoundedLipschitzDomain_outer
    hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ hσ₁.le hσ₂.le
    (fun i ↦ (hγ i).le) (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I)

private theorem shuntBilinearForm_pos_of_ne_zero_aux
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩ₁ : IsBoundedLipschitzDomain (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))) (hsub : Ω₁ ≤ Ω)
    {K : ℝ} (hK : 0 < K)
    (hpoinc : ∀ u : W1p volume Ω 2,
      K * ‖u‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 + ‖robinTraceL hd hΩ₁ hsub u‖ ^ 2)
    {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {γ : Fin n → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hγc : ∀ i, c₀ ≤ γ i) :
    ∀ u : shuntSubmodule hd hΩ E, u ≠ 0 →
      0 < shuntBilinearForm hd hΩ hΩ₁ hsub E Γ σ₁ σ₂ γ u u := by
  let α := min (min σ₁ σ₂) c₀
  have hα : 0 < α := lt_min (lt_min hσ₁ hσ₂) hc₀
  intro u hu
  have hnorm : 0 < ‖(u : W1p volume Ω 2)‖ := norm_pos_iff.mpr fun h0 ↦ hu (Subtype.ext h0)
  have hpos : 0 < α * K * ‖(u : W1p volume Ω 2)‖ ^ 2 := by positivity
  have hcond := conductivityForm_self_ge Ω Ω₁ σ₁ σ₂ (u : W1p volume Ω 2)
  have hrob : c₀ * ‖robinTraceL hd hΩ₁ hsub (u : W1p volume Ω 2)‖ ^ 2 ≤
      ∑ i : Fin n, γ i * boundaryRobinForm hd hΩ₁ hsub (Γ i)
        (u : W1p volume Ω 2) (u : W1p volume Ω 2) := by
    rw [← sum_boundaryRobinForm_eq_norm_sq hd hΩ₁ hsub hΓ (u : W1p volume Ω 2), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hγc i)
      (boundaryRobinForm_self_nonneg hd hΩ₁ hsub (Γ i) (u : W1p volume Ω 2))
  have h1 : α * K * ‖(u : W1p volume Ω 2)‖ ^ 2 ≤
      α * (‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 +
        ‖robinTraceL hd hΩ₁ hsub (u : W1p volume Ω 2)‖ ^ 2) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hpoinc (u : W1p volume Ω 2)) hα.le
  have h2 : α * (‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 +
      ‖robinTraceL hd hΩ₁ hsub (u : W1p volume Ω 2)‖ ^ 2) ≤
      min σ₁ σ₂ * ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 +
        c₀ * ‖robinTraceL hd hΩ₁ hsub (u : W1p volume Ω 2)‖ ^ 2 := by
    rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have h3 := add_le_add hcond hrob
  rw [← shuntBilinearForm_apply hd hΩ hΩ₁ hsub E Γ σ₁ σ₂ γ u u] at h3
  exact hpos.trans_le (h1.trans (h2.trans h3))

/-- Exact characterization of strict positive definiteness: `F(γ)` is positive definite iff the
electrode voltage functionals are linearly independent on `H¹_□(Ω)`. -/
theorem shuntForwardMap_posDef_iff_linearIndependent {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) :
    (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ).PosDef ↔
      LinearIndependent ℝ (electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E) := by
  obtain ⟨K, hK, hpoinc⟩ := exists_robin_poincare_const hd hshunt
  rw [Matrix.posDef_iff_dotProduct_mulVec, Fintype.linearIndependent_iff]
  have hsymm : (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (shuntForwardMap_isSymm hd hshunt E hΓ hσ₁ hσ₂ hγ)
  have : Nonempty (Fin n) := hΓ.nonempty_index hshunt.surfaceMeasure_frontier_inner_pos
  let γmin : ℝ := Finset.univ.inf' Finset.univ_nonempty γ
  have hγmin_pos : 0 < γmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hγ i
  have hγmin_le : ∀ i, γmin ≤ γ i := fun i ↦ Finset.inf'_le γ (Finset.mem_univ i)
  have hpos_all := shuntBilinearForm_pos_of_ne_zero_aux hd E
    hshunt.isBoundedLipschitzDomain_outer hshunt.isBoundedLipschitzDomain_inner
    hshunt.inner_le_outer hK hpoinc hΓ hσ₁ hσ₂ hγmin_pos hγmin_le
  constructor
  · rintro ⟨_, hpos⟩ I hI0
    by_contra hne
    have hgt := hpos (fun h0 ↦ hne (fun k ↦ congrFun h0 k))
    have hdot := dotProduct_shuntForwardMap_mulVec hd hshunt E hΓ hσ₁ hσ₂ hγ I I
    have hsol0 : shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I = 0 :=
      (shuntSolution_eq_zero_iff hd hshunt E hΓ hσ₁ hσ₂ hγ I).mpr
        (by rw [currentForcingL_def]; exact hI0)
    have hzero : I ⬝ᵥ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ *ᵥ I) = 0 :=
      hdot.trans <| (congrArg (fun x ↦
        shuntBilinearForm hd hshunt.isBoundedLipschitzDomain_outer
          hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ x x)
        hsol0).trans (by simp)
    rw [star_trivial, hzero] at hgt
    exact lt_irrefl 0 hgt
  · refine fun hlin ↦ ⟨hsymm, fun I hI_ne ↦ ?_⟩
    have hdot := dotProduct_shuntForwardMap_mulVec hd hshunt E hΓ hσ₁ hσ₂ hγ I I
    have hsol_ne : shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I ≠ 0 := fun h0 ↦
      hI_ne (eq_zero_of_linearIndependent_of_currentForcingL_eq_zero hd
        hshunt.isBoundedLipschitzDomain_outer (Fintype.linearIndependent_iff.mpr hlin)
        ((shuntSolution_eq_zero_iff hd hshunt E hΓ hσ₁ hσ₂ hγ I).mp h0))
    rw [star_trivial, hdot]
    exact hpos_all (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I) hsol_ne

/-- Strict positive definiteness `F(γ) ∈ \mathbb{S}^m_+` for separated electrodes. -/
theorem shuntForwardMap_posDef_of_isSeparatedElectrodes
    (hE : IsElectrodeConfiguration Ω E) (hsep : IsSeparatedElectrodes E)
    {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) :
    (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ).PosDef :=
  (shuntForwardMap_posDef_iff_linearIndependent hd hshunt E hΓ hσ₁ hσ₂ hγ).mpr
    (linearIndependent_electrodeVoltageL_of_isSeparatedElectrodes hd
      hshunt.isBoundedLipschitzDomain_outer hE hsep)

end ForwardMapDefs

end ForwardMapAPI

/-! ### Section 3: Smoothness, Exact Fréchet Derivative, Antitonicity, and Convexity -/

section MonotonLemma

variable {d : ℕ} (hd : 0 < d) {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))}
  (hshunt : IsShuntDomain Ω Ω₁) {m n : ℕ}
  (E : Fin m → Set (EuclideanSpace ℝ (Fin d)))

private def shuntOperator (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (σ₁ σ₂ : ℝ) (γ : Fin n → ℝ) :
    shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E →L[ℝ]
      shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E :=
  InnerProductSpace.continuousLinearMapOfBilin
    (shuntBilinearForm hd hshunt.isBoundedLipschitzDomain_outer
      hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ)

private def shuntRobinSlopeCLM (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))) :
    (Fin n → ℝ) →L[ℝ]
      (shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E →L[ℝ]
        shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) :=
  ∑ i : Fin n, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).smulRight
    (InnerProductSpace.continuousLinearMapOfBilin
      (boundaryRobinOnShunt hd hshunt.isBoundedLipschitzDomain_outer
        hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E (Γ i)))

private lemma shuntOperator_eq_add_slope (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (σ₁ σ₂ : ℝ) (γ : Fin n → ℝ) :
    shuntOperator hd hshunt E Γ σ₁ σ₂ γ =
      InnerProductSpace.continuousLinearMapOfBilin
        (conductivityOnShunt hd hshunt.isBoundedLipschitzDomain_outer E Ω₁ σ₁ σ₂) +
      shuntRobinSlopeCLM hd hshunt E Γ γ := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine ext_inner_right ℝ fun w ↦ ?_
  simp only [shuntOperator, shuntRobinSlopeCLM, add_apply, inner_add_left,
    InnerProductSpace.continuousLinearMapOfBilin_apply, shuntBilinearForm_def, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, sum_inner, real_inner_smul_left, smul_eq_mul]

private lemma isInvertible_shuntOperator {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFrontierPartition Ω₁ Γ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) :
    (shuntOperator hd hshunt E Γ σ₁ σ₂ γ).IsInvertible := by
  let hcoer := isCoercive_shuntBilinearForm hd hshunt E hΓ hσ₁ hσ₂ hγ
  refine ⟨hcoer.continuousLinearEquivOfBilin, ?_⟩
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine ext_inner_right ℝ fun w ↦ ?_
  simp only [shuntOperator, ContinuousLinearEquiv.coe_coe,
    IsCoercive.continuousLinearEquivOfBilin_apply,
    InnerProductSpace.continuousLinearMapOfBilin_apply]

section MonotonProofs

variable {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
  {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)

private lemma inverse_shuntOperator_toDual_eq {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i)
    (I : Fin m → ℝ) :
    (shuntOperator hd hshunt E Γ σ₁ σ₂ γ).inverse
        ((InnerProductSpace.toDual ℝ
          (shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)).symm
          (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I)) =
      shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I := by
  have hinv := isInvertible_shuntOperator hd hshunt E hΓ hσ₁ hσ₂ hγ
  refine eq_shuntSolution hd hshunt E hΓ hσ₁ hσ₂ hγ fun v ↦ ?_
  have h1 : shuntBilinearForm hd hshunt.isBoundedLipschitzDomain_outer
      hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ
      ((shuntOperator hd hshunt E Γ σ₁ σ₂ γ).inverse
        ((InnerProductSpace.toDual ℝ _).symm
          (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I))) v =
      ⟪shuntOperator hd hshunt E Γ σ₁ σ₂ γ ((shuntOperator hd hshunt E Γ σ₁ σ₂ γ).inverse
        ((InnerProductSpace.toDual ℝ _).symm
          (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I))), v⟫_ℝ := by
    simp only [shuntOperator, InnerProductSpace.continuousLinearMapOfBilin_apply]
  rw [h1, ContinuousLinearMap.IsInvertible.self_apply_inverse hinv,
    InnerProductSpace.toDual_symm_apply]

private def forwardAssemblyCLM :
    (shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E →L[ℝ]
      shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) →L[ℝ]
      Matrix (Fin m) (Fin m) ℝ :=
  ∑ j : Fin m, ∑ k : Fin m,
    ((electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E j).comp
      (ContinuousLinearMap.apply ℝ _ ((InnerProductSpace.toDual ℝ _).symm
        (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E
          (Pi.single k 1))))).smulRight
      (Matrix.single j k (1 : ℝ))

private lemma matrix_sum_single_apply {k₀ : ℕ} (c : Fin k₀ → Fin k₀ → ℝ) (j₀ k₁ : Fin k₀) :
    (∑ j : Fin k₀, ∑ k : Fin k₀, c j k • Matrix.single j k (1 : ℝ)) j₀ k₁ = c j₀ k₁ := by
  classical
  rw [Matrix.sum_apply, Finset.sum_eq_single j₀]
  · rw [Matrix.sum_apply, Finset.sum_eq_single k₁]
    · simp
    · intro k _ hk; simp [hk]
    · intro hk; exact absurd (Finset.mem_univ k₁) hk
  · intro j _ hj
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hj]
  · intro hj; exact absurd (Finset.mem_univ j₀) hj

private lemma forwardAssemblyCLM_apply
    (T : shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E →L[ℝ]
      shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) (j k : Fin m) :
    forwardAssemblyCLM hd hshunt E T j k =
      electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E j
        (T ((InnerProductSpace.toDual ℝ _).symm
          (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E (Pi.single k 1)))) := by
  simp only [forwardAssemblyCLM, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  exact matrix_sum_single_apply _ j k

private lemma shuntForwardMap_eq_forwardAssemblyCLM_on_pos {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) :
    shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ =
      forwardAssemblyCLM hd hshunt E ((shuntOperator hd hshunt E Γ σ₁ σ₂ γ).inverse) := by
  ext j k
  simp only [shuntForwardMap_apply, forwardAssemblyCLM_apply,
    inverse_shuntOperator_toDual_eq hd hshunt E hΓ hσ₁ hσ₂ hγ]

private lemma isOpen_posOrthant_local (k₀ : ℕ) : IsOpen {γ : Fin k₀ → ℝ | ∀ i, 0 < γ i} := by
  have heq : {γ : Fin k₀ → ℝ | ∀ i, 0 < γ i} =
      ⋂ i : Fin k₀, (fun γ : Fin k₀ → ℝ ↦ γ i) ⁻¹' Set.Ioi (0 : ℝ) := by
    ext γ; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

/-- Infinite differentiability (`ContDiffOn ℝ ⊤`) of the shunt forward map on `ℝ^n_+`. -/
theorem shuntForwardMap_contDiffOn :
    ContDiffOn ℝ ⊤ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) {γ : Fin n → ℝ | ∀ i, 0 < γ i} := by
  have hop : ContDiff ℝ ⊤ (shuntOperator hd hshunt E Γ σ₁ σ₂) := by
    have hfun : shuntOperator hd hshunt E Γ σ₁ σ₂ =
        fun γ ↦ InnerProductSpace.continuousLinearMapOfBilin
          (conductivityOnShunt hd hshunt.isBoundedLipschitzDomain_outer E Ω₁ σ₁ σ₂) +
          shuntRobinSlopeCLM hd hshunt E Γ γ :=
      funext (shuntOperator_eq_add_slope hd hshunt E Γ σ₁ σ₂)
    rw [hfun]
    exact contDiff_const.add (shuntRobinSlopeCLM hd hshunt E Γ).contDiff
  have hinv : ContDiffOn ℝ ⊤ (fun γ ↦ (shuntOperator hd hshunt E Γ σ₁ σ₂ γ).inverse)
      {γ : Fin n → ℝ | ∀ i, 0 < γ i} :=
    hop.contDiffOn.clm_inverse fun γ hγ ↦ isInvertible_shuntOperator hd hshunt E hΓ hσ₁ hσ₂ hγ
  have hcomp : ContDiffOn ℝ ⊤
      (fun γ ↦ forwardAssemblyCLM hd hshunt E ((shuntOperator hd hshunt E Γ σ₁ σ₂ γ).inverse))
      {γ : Fin n → ℝ | ∀ i, 0 < γ i} :=
    (forwardAssemblyCLM hd hshunt E).contDiff.comp_contDiffOn hinv
  exact hcomp.congr fun γ hγ ↦
    shuntForwardMap_eq_forwardAssemblyCLM_on_pos hd hshunt E hΓ hσ₁ hσ₂ hγ

/-- Continuity of the shunt forward map on `ℝ^n_+`. -/
theorem shuntForwardMap_continuousOn :
    ContinuousOn (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) {γ : Fin n → ℝ | ∀ i, 0 < γ i} :=
  (shuntForwardMap_contDiffOn hd hshunt E hΓ hσ₁ hσ₂).continuousOn

/-- Fréchet differentiability of the shunt forward map at every `γ ∈ ℝ^n_+`. -/
theorem shuntForwardMap_differentiableAt {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) :
    DifferentiableAt ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) γ :=
  ((shuntForwardMap_contDiffOn hd hshunt E hΓ hσ₁ hσ₂).differentiableOn
    (by simp)).differentiableAt ((isOpen_posOrthant_local n).mem_nhds hγ)

private lemma hasFDerivAt_const_add_clm {U W : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (c : W) (L : U →L[ℝ] W) (γ : U) :
    HasFDerivAt (fun x ↦ c + L x) L γ := by
  have h := (hasFDerivAt_const c γ).add L.hasFDerivAt
  rw [zero_add] at h
  exact h

private lemma fderiv_comp_clm_inverse {n m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (L : (V →L[ℝ] V) →L[ℝ] Matrix (Fin m) (Fin m) ℝ)
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    {A : (Fin n → ℝ) → V →L[ℝ] V} {A' : (Fin n → ℝ) →L[ℝ] (V →L[ℝ] V)} {γ : Fin n → ℝ}
    (hA : HasFDerivAt A A' γ) (hinv : (A γ).IsInvertible)
    (hev : F =ᶠ[𝓝 γ] fun γ' ↦ L ((A γ').inverse)) (δ : Fin n → ℝ) :
    fderiv ℝ F γ δ = L (-((A γ).inverse.comp ((A' δ).comp (A γ).inverse))) := by
  have hinv_diff := hA.differentiableAt.clm_inverse_of_completeSpace hinv
  have hcomp := (L.hasFDerivAt.comp γ hinv_diff.hasFDerivAt).congr_of_eventuallyEq hev
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
    hA.differentiableAt.fderiv_clm_inverse hinv δ, hA.fderiv]

private lemma clm_sum_smul_eval {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
    (T : V →L[ℝ] V) (g : V →L[ℝ] ℝ) (c : Fin m → ℝ) (v : Fin m → V) :
    g (T (∑ k : Fin m, c k • v k)) = ∑ k : Fin m, g (T (v k)) * c k := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]

private lemma dotProduct_mulVec_eq_sum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (I J : Fin m → ℝ) :
    I ⬝ᵥ (M *ᵥ J) = ∑ j : Fin m, I j * ∑ k : Fin m, M j k * J k := by rfl

private lemma toDual_symm_sum_smul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {m : ℕ}
    (c : Fin m → ℝ) (f : Fin m → StrongDual ℝ V) :
    (InnerProductSpace.toDual ℝ V).symm (∑ k : Fin m, c k • f k) =
      ∑ k : Fin m, c k • (InnerProductSpace.toDual ℝ V).symm (f k) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _

private lemma forwardAssemblyCLM_dotProduct {d : ℕ} (hd : 0 < d)
    {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))} (hshunt : IsShuntDomain Ω Ω₁)
    {m : ℕ} (E : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (T : shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E →L[ℝ]
      shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)
    (I J : Fin m → ℝ) :
    I ⬝ᵥ (forwardAssemblyCLM hd hshunt E T *ᵥ J) =
      currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I
        (T ((InnerProductSpace.toDual ℝ
          (shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)).symm
          (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E J))) := by
  have hsum_k :
      (InnerProductSpace.toDual ℝ
        (shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)).symm
        (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E J) =
      ∑ k : Fin m, J k •
        ((InnerProductSpace.toDual ℝ
          (shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)).symm
          (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E (Pi.single k 1))) :=
    (congrArg
      (InnerProductSpace.toDual ℝ
        (shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)).symm
      (currentForcingL_eq_sum_single hd hshunt.isBoundedLipschitzDomain_outer E J)).trans
      (toDual_symm_sum_smul J _)
  have hrow : ∀ j : Fin m,
      ∑ k : Fin m, forwardAssemblyCLM hd hshunt E T j k * J k =
        electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E j
          (T ((InnerProductSpace.toDual ℝ
            (shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)).symm
            (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E J))) := fun j ↦
    calc
      ∑ k : Fin m, forwardAssemblyCLM hd hshunt E T j k * J k
        = ∑ k : Fin m, electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E j
            (T ((InnerProductSpace.toDual ℝ
              (shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)).symm
              (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E
                (Pi.single k 1)))) * J k :=
          Finset.sum_congr rfl fun k _ ↦
            congrArg (· * J k) (forwardAssemblyCLM_apply hd hshunt E T j k)
      _ = electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E j
            (T (∑ k : Fin m, J k •
              (InnerProductSpace.toDual ℝ
                (shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)).symm
                (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E
                  (Pi.single k 1)))) :=
          (clm_sum_smul_eval T
            (electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E j) J _).symm
      _ = electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E j
            (T ((InnerProductSpace.toDual ℝ
              (shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)).symm
              (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E J))) :=
          congrArg (fun x ↦
            electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E j (T x)) hsum_k.symm
  calc
    I ⬝ᵥ (forwardAssemblyCLM hd hshunt E T *ᵥ J)
      = ∑ j : Fin m, I j * ∑ k : Fin m, forwardAssemblyCLM hd hshunt E T j k * J k :=
        dotProduct_mulVec_eq_sum (forwardAssemblyCLM hd hshunt E T) I J
    _ = ∑ j : Fin m, I j * electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E j
          (T ((InnerProductSpace.toDual ℝ
            (shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)).symm
            (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E J))) :=
        Finset.sum_congr rfl fun j _ ↦ congrArg (I j * ·) (hrow j)
    _ = currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I
          (T ((InnerProductSpace.toDual ℝ
            (shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)).symm
            (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E J))) :=
        (currentForcingL_apply hd hshunt.isBoundedLipschitzDomain_outer E I _).symm

/-- Exact Fréchet derivative quadratic-form formula
`Iᵀ (F'(γ) δ) J = - ∑ i, δ i * ∫_{Γ_i} u_γ^{(I)} u_γ^{(J)} ds`. -/
theorem shuntForwardMap_fderiv_dotProduct {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i)
    (δ : Fin n → ℝ) (I J : Fin m → ℝ) :
    I ⬝ᵥ ((fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) γ δ) *ᵥ J) =
      - ∑ i : Fin n, δ i *
        ∫ x, robinTraceL hd hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer
            (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I : W1p volume Ω 2) x *
          robinTraceL hd hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer
            (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ J : W1p volume Ω 2) x
          ∂((euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))).restrict (Γ i)) := by
  let V := shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E
  let A : (Fin n → ℝ) → V →L[ℝ] V := shuntOperator hd hshunt E Γ σ₁ σ₂
  let A' : (Fin n → ℝ) →L[ℝ] (V →L[ℝ] V) := shuntRobinSlopeCLM hd hshunt E Γ
  have hA : HasFDerivAt A A' γ := by
    have hfun : A = fun γ' ↦ InnerProductSpace.continuousLinearMapOfBilin
        (conductivityOnShunt hd hshunt.isBoundedLipschitzDomain_outer E Ω₁ σ₁ σ₂) + A' γ' :=
      funext (shuntOperator_eq_add_slope hd hshunt E Γ σ₁ σ₂)
    rw [hfun]
    exact hasFDerivAt_const_add_clm _ A' γ
  have hinv_at : (A γ).IsInvertible := isInvertible_shuntOperator hd hshunt E hΓ hσ₁ hσ₂ hγ
  have hev : shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ =ᶠ[𝓝 γ]
      fun γ' ↦ forwardAssemblyCLM hd hshunt E ((A γ').inverse) := by
    filter_upwards [(isOpen_posOrthant_local n).mem_nhds hγ] with γ' hγ'
    exact shuntForwardMap_eq_forwardAssemblyCLM_on_pos hd hshunt E hΓ hσ₁ hσ₂ hγ'
  have hfderiv_eq : fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) γ δ =
      forwardAssemblyCLM hd hshunt E (-((A γ).inverse.comp ((A' δ).comp (A γ).inverse))) :=
    fderiv_comp_clm_inverse (forwardAssemblyCLM hd hshunt E) hA hinv_at hev δ
  let uI : V := shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I
  let uJ : V := shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ J
  let T : V →L[ℝ] V := -((A γ).inverse.comp ((A' δ).comp (A γ).inverse))
  have hdot_T : I ⬝ᵥ (forwardAssemblyCLM hd hshunt E T *ᵥ J) =
      currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I
        (T ((InnerProductSpace.toDual ℝ V).symm
          (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E J))) :=
    forwardAssemblyCLM_dotProduct hd hshunt E T I J
  have hT_rhs : T ((InnerProductSpace.toDual ℝ V).symm
      (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E J)) =
      -(A γ).inverse (A' δ uJ) := by
    simp only [T, neg_apply, ContinuousLinearMap.comp_apply]
    exact congrArg (fun x ↦ -(A γ).inverse (A' δ x))
      (inverse_shuntOperator_toDual_eq hd hshunt E hΓ hσ₁ hσ₂ hγ J)
  have hdual_adj : ∀ w : V,
      currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I ((A γ).inverse w) =
        ⟪w, uI⟫_ℝ := fun w ↦ by
    have h1 := (shuntBilinearForm_symm hd hshunt.isBoundedLipschitzDomain_outer
      hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ
      ((A γ).inverse w) uI).trans
      (apply_shuntSolution_eq hd hshunt E hΓ hσ₁ hσ₂ hγ I ((A γ).inverse w))
    have h2 : ⟪A γ ((A γ).inverse w), uI⟫_ℝ =
        shuntBilinearForm hd hshunt.isBoundedLipschitzDomain_outer
          hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ
          ((A γ).inverse w) uI :=
      InnerProductSpace.continuousLinearMapOfBilin_apply _ _ _
    exact ((h2.trans h1).symm).trans (congrArg (⟪·, uI⟫_ℝ) (hinv_at.self_apply_inverse w))
  have hinner_eq :
      ⟪A' δ uJ, uI⟫_ℝ = ∑ i : Fin n, δ i *
        ∫ x, robinTraceL hd hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer
            (uI : W1p volume Ω 2) x *
          robinTraceL hd hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer
            (uJ : W1p volume Ω 2) x
          ∂((euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))).restrict (Γ i)) := by
    simp only [A', shuntRobinSlopeCLM, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, smul_apply, sum_inner, real_inner_smul_left,
      InnerProductSpace.continuousLinearMapOfBilin_apply]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (δ i * ·) ?_
    rw [boundaryRobinOnShunt_apply, boundaryRobinForm_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  calc
    I ⬝ᵥ ((fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) γ δ) *ᵥ J)
      = I ⬝ᵥ (forwardAssemblyCLM hd hshunt E T *ᵥ J) :=
        congrArg (fun M ↦ I ⬝ᵥ (M *ᵥ J)) hfderiv_eq
    _ = currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I
          (T ((InnerProductSpace.toDual ℝ V).symm
            (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E J))) := hdot_T
    _ = currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I
          (-(A γ).inverse (A' δ uJ)) := congrArg _ hT_rhs
    _ = -currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I
          ((A γ).inverse (A' δ uJ)) := ContinuousLinearMap.map_neg _ _
    _ = -⟪A' δ uJ, uI⟫_ℝ := congrArg (-·) (hdual_adj (A' δ uJ))
    _ = - ∑ i : Fin n, δ i *
          ∫ x, robinTraceL hd hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer
              (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I : W1p volume Ω 2) x *
            robinTraceL hd hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer
              (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ J : W1p volume Ω 2) x
            ∂((euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))).restrict (Γ i)) :=
        congrArg (-·) hinner_eq

/-- Symmetry of the Fréchet derivative `fderiv ℝ F γ δ` at `γ ∈ ℝ^n_+`. -/
theorem shuntForwardMap_fderiv_isSymm {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i) (δ : Fin n → ℝ) :
    (fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) γ δ).IsSymm := by
  refine Matrix.IsSymm.ext fun j k ↦ ?_
  calc
    (fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) γ δ) k j
      = Pi.single k (1 : ℝ) ⬝ᵥ
          ((fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) γ δ) *ᵥ Pi.single j 1) :=
        (single_dotProduct_mulVec_single _ k j).symm
    _ = - ∑ i : Fin n, δ i *
          ∫ x, robinTraceL hd hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer
              (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ (Pi.single k 1) : W1p volume Ω 2) x *
            robinTraceL hd hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer
              (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ (Pi.single j 1) : W1p volume Ω 2) x
            ∂((euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))).restrict (Γ i)) :=
        shuntForwardMap_fderiv_dotProduct hd hshunt E hΓ hσ₁ hσ₂ hγ δ _ _
    _ = - ∑ i : Fin n, δ i *
          ∫ x, robinTraceL hd hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer
              (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ (Pi.single j 1) : W1p volume Ω 2) x *
            robinTraceL hd hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer
              (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ (Pi.single k 1) : W1p volume Ω 2) x
            ∂((euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))).restrict (Γ i)) :=
        congrArg (-·) (Finset.sum_congr rfl fun i _ ↦ congrArg (δ i * ·)
          (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)))
    _ = Pi.single j (1 : ℝ) ⬝ᵥ
          ((fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) γ δ) *ᵥ Pi.single k 1) :=
        (shuntForwardMap_fderiv_dotProduct hd hshunt E hΓ hσ₁ hσ₂ hγ δ _ _).symm
    _ = (fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) γ δ) j k :=
        single_dotProduct_mulVec_single _ j k

/-- Differential monotonicity: `F'(γ) δ ≤ 0` for all `γ ∈ ℝ^n_+` and `0 ≤ δ`. -/
theorem shuntForwardMap_fderiv_nonpos {γ : Fin n → ℝ} (hγ : ∀ i, 0 < γ i)
    {δ : Fin n → ℝ} (hδ : 0 ≤ δ) :
    fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) γ δ ≤ 0 := by
  rw [Matrix.le_iff, zero_sub, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr
    (shuntForwardMap_fderiv_isSymm hd hshunt E hΓ hσ₁ hσ₂ hγ δ).neg, fun I ↦ ?_⟩
  rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg,
    shuntForwardMap_fderiv_dotProduct hd hshunt E hΓ hσ₁ hσ₂ hγ δ I I, neg_nonpos]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hδ i) (integral_nonneg fun _ ↦ mul_self_nonneg _)

private lemma bilin_sub_self_expand {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : V →L[ℝ] V →L[ℝ] ℝ) (u u₀ : V) (hsym : b u₀ u = b u u₀) :
    b (u - u₀) (u - u₀) = b u u - 2 * b u u₀ + b u₀ u₀ := by
  rw [map_sub, map_sub, sub_apply, sub_apply, hsym]
  ring

private lemma star_dotProduct_sub_sub_mulVec {m : ℕ} (M₁ M₂ M₃ : Matrix (Fin m) (Fin m) ℝ)
    (I : Fin m → ℝ) :
    star I ⬝ᵥ ((M₁ - M₂ - M₃) *ᵥ I) =
      I ⬝ᵥ (M₁ *ᵥ I) - I ⬝ᵥ (M₂ *ᵥ I) - I ⬝ᵥ (M₃ *ᵥ I) := by
  rw [star_trivial, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub]

private lemma real_convex_bilin_finish
    {L1 L2 L3 buu buu₀ bu₀u₀_g bu₀u₀ bdiff fVal : ℝ}
    (h1 : 0 ≤ bdiff) (h2 : bdiff = buu - 2 * buu₀ + bu₀u₀_g)
    (h3 : buu₀ = fVal) (h4 : bu₀u₀ = fVal)
    (h5 : L1 = buu) (h6 : L2 = bu₀u₀) (h7 : L3 = -(bu₀u₀_g - bu₀u₀)) :
    0 ≤ L1 - L2 - L3 := by
  linarith

/-- Differential convexity inequality `F'(γ₀)(γ - γ₀) ≤ F(γ) - F(γ₀)` for all `γ₀, γ ∈ ℝ^n_+`,
proved directly from `0 ≤ b_γ(u_γ - u_{γ₀}, u_γ - u_{γ₀})`. -/
theorem shuntForwardMap_fderiv_le_sub {γ₀ γ : Fin n → ℝ} (hγ₀ : ∀ i, 0 < γ₀ i)
    (hγ : ∀ i, 0 < γ i) :
    fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) γ₀ (γ - γ₀) ≤
      shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ - shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ₀ := by
  have hsymm_diff : (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ -
      shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ₀ -
      fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) γ₀ (γ - γ₀)).IsSymm :=
    ((shuntForwardMap_isSymm hd hshunt E hΓ hσ₁ hσ₂ hγ).sub
      (shuntForwardMap_isSymm hd hshunt E hΓ hσ₁ hσ₂ hγ₀)).sub
      (shuntForwardMap_fderiv_isSymm hd hshunt E hΓ hσ₁ hσ₂ hγ₀ (γ - γ₀))
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm_diff, fun I ↦ ?_⟩
  let b := shuntBilinearForm hd hshunt.isBoundedLipschitzDomain_outer
    hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂
  let u := shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I
  let u₀ := shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ₀ I
  have hu_sol : b γ u u₀ = currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I u₀ :=
    apply_shuntSolution_eq hd hshunt E hΓ hσ₁ hσ₂ hγ I u₀
  have hu₀_sol : b γ₀ u₀ u₀ = currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I u₀ :=
    apply_shuntSolution_eq hd hshunt E hΓ hσ₁ hσ₂ hγ₀ I u₀
  have hquad_u : I ⬝ᵥ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ *ᵥ I) = b γ u u :=
    dotProduct_shuntForwardMap_mulVec hd hshunt E hΓ hσ₁ hσ₂ hγ I I
  have hquad_u₀ : I ⬝ᵥ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ₀ *ᵥ I) = b γ₀ u₀ u₀ :=
    dotProduct_shuntForwardMap_mulVec hd hshunt E hΓ hσ₁ hσ₂ hγ₀ I I
  have hquad_der :
      I ⬝ᵥ ((fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) γ₀ (γ - γ₀)) *ᵥ I) =
        -(b γ u₀ u₀ - b γ₀ u₀ u₀) := by
    refine (shuntForwardMap_fderiv_dotProduct hd hshunt E hΓ hσ₁ hσ₂ hγ₀ (γ - γ₀) I I).trans ?_
    congr 1
    simp only [b, shuntBilinearForm_apply, boundaryRobinForm_apply, Pi.sub_apply]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnonneg : 0 ≤ b γ (u - u₀) (u - u₀) :=
    shuntBilinearForm_self_nonneg hd hshunt.isBoundedLipschitzDomain_outer
      hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ hσ₁.le hσ₂.le
      (fun i ↦ (hγ i).le) (u - u₀)
  have hsym_u : b γ u₀ u = b γ u u₀ :=
    shuntBilinearForm_symm hd hshunt.isBoundedLipschitzDomain_outer
      hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ u₀ u
  have hexpand : b γ (u - u₀) (u - u₀) = b γ u u - 2 * b γ u u₀ + b γ u₀ u₀ :=
    bilin_sub_self_expand (b γ) u u₀ hsym_u
  rw [star_dotProduct_sub_sub_mulVec]
  exact real_convex_bilin_finish hnonneg hexpand hu_sol hu₀_sol hquad_u hquad_u₀ hquad_der

/-- Pointwise Loewner antitonicity: `0 < γ₀ ≤ γ₁` implies `F(γ₁) ≤ F(γ₀)`. -/
theorem shuntForwardMap_antitone {γ₀ γ₁ : Fin n → ℝ} (hγ₀ : ∀ i, 0 < γ₀ i) (hle : γ₀ ≤ γ₁) :
    shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ₁ ≤ shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ₀ := by
  have hγ₁ : ∀ i, 0 < γ₁ i := fun i ↦ (hγ₀ i).trans_le (hle i)
  have hsub := shuntForwardMap_fderiv_le_sub hd hshunt E hΓ hσ₁ hσ₂ hγ₁ hγ₀
  have hder := shuntForwardMap_fderiv_nonpos hd hshunt E hΓ hσ₁ hσ₂ hγ₁ (sub_nonneg.mpr hle)
  rw [← neg_sub γ₀ γ₁, map_neg, neg_nonpos] at hder
  exact sub_nonneg.mp (hder.trans hsub)

/-- Pointwise Loewner convexity: for `γ₀, γ₁ ∈ ℝ^n_+` and `t ∈ [0, 1]`,
`F((1 - t) • γ₀ + t • γ₁) ≤ (1 - t) • F(γ₀) + t • F(γ₁)`. -/
theorem shuntForwardMap_convex {γ₀ γ₁ : Fin n → ℝ} (hγ₀ : ∀ i, 0 < γ₀ i)
    (hγ₁ : ∀ i, 0 < γ₁ i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ ((1 - t) • γ₀ + t • γ₁) ≤
      (1 - t) • shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ₀ +
        t • shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ₁ := by
  let γt := (1 - t) • γ₀ + t • γ₁
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hγt : ∀ i, 0 < γt i := fun i ↦ by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa [γt] using hγ₀ i
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ht1 (hγ₀ i).le) (mul_pos ht_pos (hγ₁ i))
  have hs0 : (1 - t) • fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) γt (γ₀ - γt) ≤
      (1 - t) • (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ₀ -
        shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γt) := by
    rw [Matrix.le_iff, ← smul_sub]
    exact Matrix.PosSemidef.smul
      (shuntForwardMap_fderiv_le_sub hd hshunt E hΓ hσ₁ hσ₂ hγt hγ₀) ht1
  have hs1 : t • fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) γt (γ₁ - γt) ≤
      t • (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ₁ -
        shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γt) := by
    rw [Matrix.le_iff, ← smul_sub]
    exact Matrix.PosSemidef.smul
      (shuntForwardMap_fderiv_le_sub hd hshunt E hΓ hσ₁ hσ₂ hγt hγ₁) ht0
  have hsum := add_le_add hs0 hs1
  have hlhs : (1 - t) • (γ₀ - γt) + t • (γ₁ - γt) = 0 := by
    ext i
    simp only [γt, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  rw [← map_smul, ← map_smul, ← map_add, hlhs, map_zero] at hsum
  have hrhs : (1 - t) • (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ₀ -
        shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γt) +
      t • (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ₁ -
        shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γt) =
      ((1 - t) • shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ₀ +
        t • shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γ₁) -
        shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γt := by
    ext j k; simp; ring
  rw [hrhs, sub_nonneg] at hsum
  exact hsum

end MonotonProofs

end MonotonLemma

end Papers.arxiv_2411_00482

