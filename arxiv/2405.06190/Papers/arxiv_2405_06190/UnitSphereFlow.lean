module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Clayton Shonkwiler, "Geometric
   approaches to matrix normalization and graph balancing", arXiv:2405.06190,
   https://arxiv.org/abs/2405.06190, DOI: https://doi.org/10.1017/fms.2025.10105. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_06190/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Papers.arxiv_2405_06190.SphereGradient

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Unit-Sphere Gradient Flow, Orbit Formula, and Gradient Inner Product

This module formalizes the unit-sphere negative gradient flow $\overline{\Phi}$, its
$\mathrm{SL}_d(\mathbb{C}) \times \mathbb{R}_{>0}$ orbital structure, and the Riemannian gradient
inner product with $s(A) = \sum_{i=1}^d |\lambda_i|^2$ (together with a genuine $d = 3$ unit-sphere
non-differentiability counterexample) in §3.1 of Needham and Shonkwiler, *Geometric Approaches to
Matrix Normalization and Graph Balancing* (`arXiv:2405.06190`, `main.tex:416-515`), under standard
Lean axioms. Critical points, spherical Łojasiewicz convergence, absence of spurious local minima,
and spherical strong deformation retracts are proved in `UnitSphereConvergence.lean`.

## Main declarations

* Global unit-sphere negative gradient flow `sphereEnergyFlow`:
  `existsUnique_sphereEnergyFlow`, `sphereEnergyFlow`, `sphereEnergyFlow_zero`,
  `sphereEnergyFlow_mem_unitSphereMatrices`, `norm_sphereEnergyFlow`,
  `hasDerivAt_sphereEnergyFlow`, `continuousOn_sphereEnergyFlow`,
  `sphereEnergyFlow_eqOn_of_hasDerivWithinAt`, `sphereEnergyFlow_add`,
  `sphereEnergyFlow_eq_self_of_mem_unitNormalMatrices`, `sphereEnergyFlow_map_star`,
  `isRealMatrix_sphereEnergyFlow`, `hasDerivAt_nonNormalEnergy_sphereEnergyFlow`,
  `antitoneOn_nonNormalEnergy_sphereEnergyFlow`, `nonNormalEnergy_sphereEnergyFlow_le`.
* $\mathrm{SL}_d(\mathbb{C}) \times \mathbb{R}_{>0}$ orbit formula, directional derivative of
  `eigNormSqSum`, and sharp `lem:gradient dot product` + $d = 3$ counterexample:
  `hasDerivAt_four_smul_exp_conj_selfCommutator`, `sphereEnergyFlow_eq_smul_conj_sl`,
  `eigNormSqSum_sphereEnergyFlow`, `eigNormSqSum_le_sphereEnergyFlow`,
  `hasDerivWithinAt_eigNormSqSum_sphereEnergyFlow`, `hasDerivAt_eigNormSqSum_sphereEnergyFlow`,
  `inner_gradEnergy_gradEigNormSqSum`, `inner_neg_riemGradEnergy_riemGradEigNormSqSum`,
  `exists_unitSphere_not_differentiableAt_eigNormSqSum`.

## Source correspondence

* §3.1 (`main.tex:422-426`, `main.tex:471-475`): `sphereEnergyFlow`, `hasDerivAt_sphereEnergyFlow`,
  `hasDerivAt_four_smul_exp_conj_selfCommutator`, `sphereEnergyFlow_eq_smul_conj_sl`.
* §3.1 (`lem:gradient dot product`, `main.tex:479-512`): `eigNormSqSum_sphereEnergyFlow`,
  `hasDerivAt_eigNormSqSum_sphereEnergyFlow`, `inner_gradEnergy_gradEigNormSqSum`,
  `inner_neg_riemGradEnergy_riemGradEigNormSqSum`,
  `exists_unitSphere_not_differentiableAt_eigNormSqSum`.

## Formalization Notes

In `lem:gradient dot product` (`main.tex:483-488`), the eigenvalue norm-square sum
$s(A) = \sum_{i=1}^d |\lambda_i|^2$ is treated as differentiable everywhere on $\mathcal{U}_d$; at
matrices with non-semisimple repeated eigenvalues such as
$A = \frac{1}{\sqrt{2}}(E_{00} + E_{12}) \in \mathcal{U}_3$, $s$ fails to be differentiable both on
$\mathbb{C}^{3 \times 3}$ and along $\mathcal{U}_3$
(`exists_unitSphere_not_differentiableAt_eigNormSqSum`). The Riemannian gradient identity holds at
every point where $s$ is differentiable (`inner_neg_riemGradEnergy_riemGradEigNormSqSum`), while the
orbital derivative $\frac{d}{dt} s(\overline{\Phi}(A_0, t)) = 8 s(\overline{\Phi}(A_0, t))
\overline{E}(\overline{\Phi}(A_0, t))$ holds unconditionally for all $A_0 \in \mathcal{U}_d$ via the
$\mathrm{SL}_d(\mathbb{C}) \times \mathbb{R}_{>0}$ orbit formula
(`hasDerivAt_eigNormSqSum_sphereEnergyFlow`), preserving all downstream results.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Filter Matrix MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Matrix.Norms.Frobenius
open scoped RealInnerProductSpace Topology

/-! ### Global Unit-Sphere Negative Gradient Flow -/

section SphereFlow

local instance instCompleteSpaceComplexMatrixSphere (d : ℕ) :
    @CompleteSpace (Matrix (Fin d) (Fin d) ℂ)
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace :=
  inferInstanceAs (CompleteSpace (Fin d → Fin d → ℂ))

private def sphereShell (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {A | (1 / 2 : ℝ) < ‖A‖}

private lemma isOpen_sphereShell (d : ℕ) : IsOpen (sphereShell d) :=
  isOpen_lt continuous_const continuous_norm

private def sphereProjField {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  -gradEnergy A + (4 * nonNormalEnergy A / ‖A‖ ^ 2) • A

private lemma contDiff_frobenius_norm_sq (d : ℕ) :
    ContDiff ℝ ⊤ (fun A : Matrix (Fin d) (Fin d) ℂ ↦ ‖A‖ ^ 2) := by
  have heq : (fun A : Matrix (Fin d) (Fin d) ℂ ↦ ‖A‖ ^ 2) =
      fun A ↦ ‖frobEuclideanCLE d A‖ ^ 2 := by
    ext A
    rw [norm_frobEuclideanCLE]
  rw [heq]
  exact ((frobEuclideanCLE d).contDiff (n := ⊤)).norm_sq ℝ

private lemma contDiffOn_sphereProjField (d : ℕ) :
    ContDiffOn ℝ 1 (sphereProjField (d := d)) (sphereShell d) := by
  have hnum : ContDiff ℝ ⊤ (fun A : Matrix (Fin d) (Fin d) ℂ ↦ 4 * nonNormalEnergy A) :=
    contDiff_const.mul (contDiff_nonNormalEnergy d)
  have hden_ne : ∀ A ∈ sphereShell d, ‖A‖ ^ 2 ≠ 0 := fun A hA ↦ by
    have hpos : (0 : ℝ) < ‖A‖ := lt_trans (by norm_num) hA
    exact pow_ne_zero 2 hpos.ne'
  have hquot : ContDiffOn ℝ ⊤
      (fun A : Matrix (Fin d) (Fin d) ℂ ↦ 4 * nonNormalEnergy A / ‖A‖ ^ 2) (sphereShell d) :=
    hnum.contDiffOn.div (contDiff_frobenius_norm_sq d).contDiffOn hden_ne
  have hv : ContDiffOn ℝ ⊤ (sphereProjField (d := d)) (sphereShell d) :=
    (contDiff_gradEnergy d).neg.contDiffOn.add (hquot.smul contDiffOn_id)
  exact hv.of_le (by simp)

private lemma inner_self_sphereProjField {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ sphereShell d) :
    ⟪A, sphereProjField A⟫_ℝ = 0 := by
  have hpos : (0 : ℝ) < ‖A‖ := lt_trans (by norm_num) hA
  have hsq : ‖A‖ ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  rw [sphereProjField, inner_add_right, inner_neg_right, inner_self_gradEnergy, real_inner_comm,
    Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hsq]
  ring

private lemma sphereProjField_eq_neg_riemGradEnergy {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ unitSphereMatrices d) :
    sphereProjField A = -riemGradEnergy A := by
  have hnorm : ‖A‖ = 1 := hA
  rw [sphereProjField, hnorm, one_pow, div_one, riemGradEnergy_def, inner_gradEnergy_self,
    neg_sub, sub_eq_add_neg, add_comm]

private lemma hasFDerivAt_norm_sq_sub_one_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    HasFDerivAt (fun X : Matrix (Fin d) (Fin d) ℂ ↦ (‖X‖ ^ 2 - 1) ^ 2)
      ((4 * (‖A‖ ^ 2 - 1)) • frobInnerSL A) A := by
  have h1 := ((hasFDerivAt_frobenius_norm_sq A).sub_const 1).pow 2
  refine h1.congr_fderiv ?_
  ext B
  change ((2 : ℕ) • (‖A‖ ^ 2 - 1) ^ 1) * (2 * ⟪A, B⟫_ℝ) = (4 * (‖A‖ ^ 2 - 1)) * ⟪A, B⟫_ℝ
  simp only [nsmul_eq_mul, Nat.cast_ofNat, pow_one]
  ring

/-- Global forward existence and uniqueness on $[0, \infty)$ for the unit-sphere negative gradient
flow $\dot{A} = -\mathrm{grad}\,\overline{E}(A)$ starting at $A_0 \in \mathcal{U}_d$. -/
theorem existsUnique_sphereEnergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) :
    ∃ γ : ℝ → Matrix (Fin d) (Fin d) ℂ,
      γ 0 = A₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        γ t ∈ unitSphereMatrices d ∧ HasDerivAt γ (-riemGradEnergy (γ t)) t) ∧
      ∀ δ : ℝ → Matrix (Fin d) (Fin d) ℂ, δ 0 = A₀ →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt δ (-riemGradEnergy (δ t)) (Set.Ici 0) t) →
        Set.EqOn δ γ (Set.Ici 0) := by
  have hA₀_norm : ‖A₀‖ = 1 := hA₀
  have hA₀_mem : A₀ ∈ sphereShell d := by
    change (1 / 2 : ℝ) < ‖A₀‖
    rw [hA₀_norm]
    norm_num
  let φ0 : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ := 0
  let W : Matrix (Fin d) (Fin d) ℂ → ℝ := fun X ↦ (‖X‖ ^ 2 - 1) ^ 2
  have hWA₀ : W A₀ = 0 := by simp [W, hA₀_norm]
  have hsublevel : {x ∈ sphereShell d | φ0 x = φ0 A₀ ∧ W x ≤ W A₀} = unitSphereMatrices d := by
    ext x
    change ((1 / 2 : ℝ) < ‖x‖ ∧ (0 : ℝ) = 0 ∧ (‖x‖ ^ 2 - 1) ^ 2 ≤ W A₀) ↔ ‖x‖ = 1
    rw [hWA₀]
    constructor
    · rintro ⟨_, -, hle⟩
      have h0 : ‖x‖ ^ 2 - 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      have hsq : ‖x‖ ^ 2 = 1 ^ 2 := by linarith
      exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp hsq
    · intro hx
      rw [hx]
      norm_num
  obtain ⟨γ, hγ0, hγsol, -⟩ := ODE.existsUnique_globalForward_of_lyapunov_compactSublevel
    (isOpen_sphereShell d) (contDiffOn_sphereProjField d)
    (fun X _ ↦ hasFDerivAt_norm_sq_sub_one_sq X)
    (fun X hX ↦ by
      change 4 * (‖X‖ ^ 2 - 1) * ⟪X, sphereProjField X⟫_ℝ ≤ 0
      rw [inner_self_sphereProjField hX, mul_zero])
    φ0 (fun _ _ ↦ rfl) hA₀_mem (hsublevel ▸ isCompact_unitSphereMatrices d)
  have hγ_unit : ∀ t ∈ Set.Ici (0 : ℝ),
      γ t ∈ unitSphereMatrices d ∧ HasDerivAt γ (-riemGradEnergy (γ t)) t := by
    intro t ht
    obtain ⟨hU, hφ, hW, hd⟩ := hγsol t ht
    have hmem : γ t ∈ unitSphereMatrices d := by
      rw [← hsublevel]
      exact ⟨hU, hφ, hW⟩
    rw [sphereProjField_eq_neg_riemGradEnergy hmem] at hd
    exact ⟨hmem, hd⟩
  have hcd_riem : ContDiffOn ℝ 1
      (fun A : Matrix (Fin d) (Fin d) ℂ ↦ -riemGradEnergy A) Set.univ :=
    ((contDiff_riemGradEnergy d).neg.of_le (by simp)).contDiffOn
  refine ⟨γ, hγ0, hγ_unit, fun δ hδ0 hδ ↦ ?_⟩
  exact ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hcd_riem
    (fun t ht ↦ ⟨Set.mem_univ _, hδ t ht⟩)
    (fun t ht ↦ ⟨Set.mem_univ _, (hγ_unit t ht).2.hasDerivWithinAt⟩)
    (hδ0.trans hγ0.symm)

/-- The unit-sphere negative gradient flow $\overline{\Phi}(A_0, t)$ of `restrictedNonNormalEnergy`
for $A_0 \in \mathcal{U}_d$ (extended as constant $A_0$ off $\mathcal{U}_d$). -/
def sphereEnergyFlow (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  @dite _ (A₀ ∈ unitSphereMatrices d) (Classical.propDecidable _)
    (fun hA₀ ↦ Classical.choose (existsUnique_sphereEnergyFlow hA₀) t) (fun _ ↦ A₀)

/-- Initial condition `sphereEnergyFlow d A₀ 0 = A₀`. -/
@[simp]
theorem sphereEnergyFlow_zero (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    sphereEnergyFlow d A₀ 0 = A₀ := by
  dsimp only [sphereEnergyFlow]
  split_ifs with hA₀
  · exact (Classical.choose_spec (existsUnique_sphereEnergyFlow hA₀)).1
  · rfl

/-- `sphereEnergyFlow` remains in `unitSphereMatrices d` for all $t \ge 0$. -/
theorem sphereEnergyFlow_mem_unitSphereMatrices {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    sphereEnergyFlow d A₀ t ∈ unitSphereMatrices d := by
  dsimp only [sphereEnergyFlow]
  rw [dite_eq_left hA₀]
  exact ((Classical.choose_spec (existsUnique_sphereEnergyFlow hA₀)).2.1 t ht).1

/-- Frobenius norm conservation `‖sphereEnergyFlow d A₀ t‖ = 1` for $A_0 \in \mathcal{U}_d$ and
$t \ge 0$. -/
@[simp]
theorem norm_sphereEnergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    ‖sphereEnergyFlow d A₀ t‖ = 1 :=
  sphereEnergyFlow_mem_unitSphereMatrices hA₀ ht

/-- Differential equation
$\frac{d}{dt}\overline{\Phi}(A_0, t) = -\mathrm{grad}\,\overline{E}(\overline{\Phi}(A_0, t))$ for
$A_0 \in \mathcal{U}_d$ and $t \ge 0$. -/
theorem hasDerivAt_sphereEnergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (sphereEnergyFlow d A₀) (-riemGradEnergy (sphereEnergyFlow d A₀ t)) t := by
  have heq : sphereEnergyFlow d A₀ = Classical.choose (existsUnique_sphereEnergyFlow hA₀) :=
    funext fun _ ↦ dite_eq_left hA₀
  rw [heq]
  exact ((Classical.choose_spec (existsUnique_sphereEnergyFlow hA₀)).2.1 t ht).2

/-- Continuity of `sphereEnergyFlow d A₀` on $[0, \infty)$. -/
theorem continuousOn_sphereEnergyFlow {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    ContinuousOn (sphereEnergyFlow d A₀) (Set.Ici 0) := by
  by_cases hA₀ : A₀ ∈ unitSphereMatrices d
  · exact fun _ ht ↦ (hasDerivAt_sphereEnergyFlow hA₀ ht).continuousAt.continuousWithinAt
  · have heq : sphereEnergyFlow d A₀ = fun _ ↦ A₀ := funext fun _ ↦ dite_eq_right hA₀
    rw [heq]
    exact continuousOn_const

/-- Forward uniqueness on $[0, \infty)$ for `sphereEnergyFlow`. -/
theorem sphereEnergyFlow_eqOn_of_hasDerivWithinAt {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {δ : ℝ → Matrix (Fin d) (Fin d) ℂ} (hδ0 : δ 0 = A₀)
    (hδ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt δ (-riemGradEnergy (δ t)) (Set.Ici 0) t) :
    Set.EqOn δ (sphereEnergyFlow d A₀) (Set.Ici 0) := by
  intro t ht
  dsimp only [sphereEnergyFlow]
  rw [dite_eq_left hA₀]
  exact (Classical.choose_spec (existsUnique_sphereEnergyFlow hA₀)).2.2 δ hδ0 hδ ht

/-- Semigroup property $\overline{\Phi}(A_0, t + s) = \overline{\Phi}(\overline{\Phi}(A_0, t), s)$
for $A_0 \in \mathcal{U}_d$ and $t, s \ge 0$. -/
theorem sphereEnergyFlow_add {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    sphereEnergyFlow d A₀ (t + s) = sphereEnergyFlow d (sphereEnergyFlow d A₀ t) s := by
  have hAt : sphereEnergyFlow d A₀ t ∈ unitSphereMatrices d :=
    sphereEnergyFlow_mem_unitSphereMatrices hA₀ ht
  let δ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun u ↦ sphereEnergyFlow d A₀ (t + u)
  have hδ0 : δ 0 = sphereEnergyFlow d A₀ t := by simp [δ]
  have hδ : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt δ (-riemGradEnergy (δ u)) (Set.Ici 0) u := fun u hu ↦ by
    have htu : 0 ≤ t + u := add_nonneg ht hu
    exact ((hasDerivAt_sphereEnergyFlow hA₀ htu).comp_const_add t u).hasDerivWithinAt
  exact sphereEnergyFlow_eqOn_of_hasDerivWithinAt hAt hδ0 hδ hs

/-- Every unit-norm normal matrix is stationary under `sphereEnergyFlow` on $[0, \infty)$. -/
theorem sphereEnergyFlow_eq_self_of_mem_unitNormalMatrices {d : ℕ}
    {A₀ : Matrix (Fin d) (Fin d) ℂ} (hA₀ : A₀ ∈ unitNormalMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    sphereEnergyFlow d A₀ t = A₀ := by
  have hg0 : -riemGradEnergy A₀ = 0 := by
    rw [neg_eq_zero, riemGradEnergy_def, inner_gradEnergy_self,
      (nonNormalEnergy_eq_zero_iff A₀).mpr hA₀.2, mul_zero, zero_smul, sub_zero,
      gradEnergy_eq_zero_iff]
    exact hA₀.2
  have heq := sphereEnergyFlow_eqOn_of_hasDerivWithinAt hA₀.1 (δ := fun _ ↦ A₀) rfl fun u _ ↦ by
    rw [hg0]
    exact (hasDerivAt_const u A₀).hasDerivWithinAt
  exact (heq ht).symm

private lemma riemGradEnergy_map_star {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (riemGradEnergy A).map star = riemGradEnergy (A.map star) := by
  have hmul : ∀ X Y : Matrix (Fin d) (Fin d) ℂ, (X * Y).map star = X.map star * Y.map star :=
    fun _ _ ↦ Matrix.map_mul (f := (starRingEnd ℂ : ℂ →+* ℂ))
  have hct : ∀ X : Matrix (Fin d) (Fin d) ℂ, (Xᴴ).map star = (X.map star)ᴴ := fun X ↦ by
    ext i j; simp [Matrix.conjTranspose_apply]
  have hsub : ∀ X Y : Matrix (Fin d) (Fin d) ℂ, (X - Y).map star = X.map star - Y.map star :=
    fun _ _ ↦ by ext i j; simp
  have hadd : ∀ X Y : Matrix (Fin d) (Fin d) ℂ, (X + Y).map star = X.map star + Y.map star :=
    fun _ _ ↦ by ext i j; simp
  have hsmul : ∀ (r : ℝ) (X : Matrix (Fin d) (Fin d) ℂ), (r • X).map star = r • X.map star :=
    fun r X ↦ by ext i j; simp [Complex.real_smul]
  have hnorm_star : ∀ X : Matrix (Fin d) (Fin d) ℂ, ‖X.map star‖ = ‖X‖ := fun X ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.map_apply, RCLike.star_def, Complex.normSq_conj]
  have hE : nonNormalEnergy (A.map star) = nonNormalEnergy A := by
    rw [nonNormalEnergy_def, nonNormalEnergy_def, ← hct, ← hmul, ← hmul, ← hsub, hnorm_star]
  rw [riemGradEnergy_eq, riemGradEnergy_eq, hE, hsmul, hadd, hsub, hmul, hmul, hsub, hmul, hmul,
    hct, hsmul]

/-- Entrywise complex conjugation commutes with `sphereEnergyFlow` on $\mathcal{U}_d$. -/
theorem sphereEnergyFlow_map_star {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    (sphereEnergyFlow d A₀ t).map star = sphereEnergyFlow d (A₀.map star) t := by
  have hA₀_star : A₀.map star ∈ unitSphereMatrices d := by
    have hA₀_norm : ‖A₀‖ = 1 := hA₀
    rw [mem_unitSphereMatrices_iff, ← hA₀_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.map_apply, RCLike.star_def, Complex.normSq_conj]
  let mapStarCLM : Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M.map star
        map_add' := fun _ _ ↦ by ext i j; simp
        map_smul' := fun _ _ ↦ by ext i j; simp [Complex.real_smul] }
  let δ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun τ ↦ mapStarCLM (sphereEnergyFlow d A₀ τ)
  have hδ0 : δ 0 = A₀.map star := by simp [δ, mapStarCLM]
  have hδ : ∀ τ ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt δ (-riemGradEnergy (δ τ)) (Set.Ici 0) τ := fun τ hτ ↦ by
    have hd := mapStarCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_sphereEnergyFlow hA₀ hτ)
    have heq : mapStarCLM (-riemGradEnergy (sphereEnergyFlow d A₀ τ)) = -riemGradEnergy (δ τ) := by
      rw [map_neg]
      exact congrArg Neg.neg (riemGradEnergy_map_star (sphereEnergyFlow d A₀ τ))
    exact (hd.congr_deriv heq).hasDerivWithinAt
  exact sphereEnergyFlow_eqOn_of_hasDerivWithinAt hA₀_star hδ0 hδ ht

/-- Real unit-norm matrices are invariant under `sphereEnergyFlow` for all $t \ge 0$. -/
theorem isRealMatrix_sphereEnergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hreal : IsRealMatrix A₀) {t : ℝ} (ht : 0 ≤ t) :
    IsRealMatrix (sphereEnergyFlow d A₀ t) := by
  have hA₀_star : A₀.map star = A₀ := by
    ext i j
    simpa [Matrix.map_apply, RCLike.star_def, Complex.conj_eq_iff_im] using hreal i j
  have hflow_star : (sphereEnergyFlow d A₀ t).map star = sphereEnergyFlow d A₀ t := by
    rw [sphereEnergyFlow_map_star hA₀ ht, hA₀_star]
  intro i j
  have hij := congrFun (congrFun hflow_star i) j
  simpa [Matrix.map_apply, RCLike.star_def, Complex.conj_eq_iff_im] using hij

/-- Time derivative of `nonNormalEnergy` along `sphereEnergyFlow`:
$\frac{d}{dt} E(\overline{\Phi}(A_0, t)) = -\|\mathrm{grad}\,\overline{E}(\overline{\Phi}(A_0,
t))\|_{\mathrm{F}}^2$ for $A_0 \in \mathcal{U}_d$ and $t \ge 0$. -/
theorem hasDerivAt_nonNormalEnergy_sphereEnergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ nonNormalEnergy (sphereEnergyFlow d A₀ s))
      (-‖riemGradEnergy (sphereEnergyFlow d A₀ t)‖ ^ 2) t := by
  set At := sphereEnergyFlow d A₀ t
  have hAt : At ∈ unitSphereMatrices d := sphereEnergyFlow_mem_unitSphereMatrices hA₀ ht
  refine (hasDerivAt_nonNormalEnergy_comp (hasDerivAt_sphereEnergyFlow hA₀ ht)).congr_deriv ?_
  have hdecomp : gradEnergy At = riemGradEnergy At + (4 * nonNormalEnergy At) • At := by
    rw [riemGradEnergy_def, inner_gradEnergy_self, sub_add_cancel]
  rw [inner_neg_right, hdecomp, inner_add_left, real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm,
    inner_riemGradEnergy_self_of_mem_unitSphere hAt, mul_zero, add_zero]

/-- `nonNormalEnergy` is non-increasing along `sphereEnergyFlow` on $[0, \infty)$. -/
theorem antitoneOn_nonNormalEnergy_sphereEnergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) :
    AntitoneOn (fun t ↦ nonNormalEnergy (sphereEnergyFlow d A₀ t)) (Set.Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (f' := fun t ↦ -‖riemGradEnergy (sphereEnergyFlow d A₀ t)‖ ^ 2)
    ((contDiff_nonNormalEnergy d).continuous.continuousOn.comp (continuousOn_sphereEnergyFlow A₀)
      (Set.mapsTo_univ _ _))
    (fun t ht ↦ ?_) (fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _))
  rw [interior_Ici] at ht
  exact (hasDerivAt_nonNormalEnergy_sphereEnergyFlow hA₀ ht.le).hasDerivWithinAt

/-- Monotonicity inequality $E(\overline{\Phi}(A_0, t)) \le E(\overline{\Phi}(A_0, s))$ for
$A_0 \in \mathcal{U}_d$ and $0 \le s \le t$. -/
theorem nonNormalEnergy_sphereEnergyFlow_le {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    nonNormalEnergy (sphereEnergyFlow d A₀ t) ≤ nonNormalEnergy (sphereEnergyFlow d A₀ s) :=
  antitoneOn_nonNormalEnergy_sphereEnergyFlow hA₀ hs (hs.trans hst) hst

end SphereFlow

/-! ### $\mathrm{SL}_d(\mathbb{C}) \times \mathbb{R}_{>0}$ Orbit, `lem:gradient dot product`, and
$d = 3$ Counterexample -/

section InfinitesimalOrbit

/-- Local rational normed-algebra structure on $M_d(\mathbb{C})$ under the Frobenius norm. -/
local instance instFrobNormedAlgebraRatSphere (d : ℕ) :
    NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) :=
  TauCeti.normedAlgebraRatOfReal

/-- Infinitesimal $\mathrm{SL}_d(\mathbb{C}) \times \mathbb{R}_{>0}$ orbit identity
(`main.tex:472-475`):
$\mathrm{grad}\,\overline{E}(A) = 4 \left.\frac{d}{d\varepsilon}\right|_{\varepsilon = 0}
e^{-\varepsilon E(A)} e^{\varepsilon [A, A^{\mathrm{H}}]} A e^{-\varepsilon [A, A^{\mathrm{H}}]}$.
-/
theorem hasDerivAt_four_smul_exp_conj_selfCommutator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    HasDerivAt
      (fun ε : ℝ ↦ (4 : ℝ) • (Real.exp (-ε * nonNormalEnergy A) •
        (NormedSpace.exp (ε • (A * Aᴴ - Aᴴ * A)) * A *
          NormedSpace.exp ((-ε) • (A * Aᴴ - Aᴴ * A)))))
      (riemGradEnergy A) 0 := by
  have hexp : HasDerivAt (fun ε : ℝ ↦ Real.exp (-ε * nonNormalEnergy A))
      (-nonNormalEnergy A) 0 := by
    have hlin : HasDerivAt (fun ε : ℝ ↦ -ε * nonNormalEnergy A) (-nonNormalEnergy A) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (nonNormalEnergy A))
    simpa using hlin.exp
  have hprod := (hexp.smul (hasDerivAt_conj_exp_selfCommutator A)).const_smul (4 : ℝ)
  refine hprod.congr_deriv ?_
  simp only [neg_zero, zero_mul, Real.exp_zero, zero_smul, neg_zero, NormedSpace.exp_zero,
    Matrix.one_mul, Matrix.mul_one, one_smul]
  rw [smul_add, smul_smul, smul_smul, riemGradEnergy_def, inner_gradEnergy_self]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
  push_cast
  ring

private def sphereEntryCLM {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma hasDerivAt_sphereEnergyFlow_entry {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) (i j : Fin d) :
    HasDerivAt (fun s ↦ sphereEnergyFlow d A₀ s i j)
      (-riemGradEnergy (sphereEnergyFlow d A₀ t) i j) t :=
  (sphereEntryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sphereEnergyFlow hA₀ ht)

private lemma continuousOn_sphereEnergyFlow_entry {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin d) :
    ContinuousOn (fun s ↦ sphereEnergyFlow d A₀ s i j) (Set.Ici 0) :=
  (sphereEntryCLM i j).continuous.continuousOn.comp (continuousOn_sphereEnergyFlow A₀)
    (Set.mapsTo_univ _ _)

private lemma continuous_nonNormalEnergy_sphereEnergyFlow_max {d : ℕ}
    (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (fun τ : ℝ ↦ nonNormalEnergy (sphereEnergyFlow d A₀ (max τ 0))) :=
  ((contDiff_nonNormalEnergy d).continuous.continuousOn.comp
    (continuousOn_sphereEnergyFlow A₀) (Set.mapsTo_univ _ _)).comp_continuous
    (continuous_id.max continuous_const) fun τ ↦ le_max_right τ 0

end InfinitesimalOrbit

section SLOrbitOperatorAux

open scoped Matrix.Norms.Operator

private lemma sphereEnergyFlow_eq_smul_conj_sl_aux {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    ∃ g : Matrix.SpecialLinearGroup (Fin d) ℂ,
      sphereEnergyFlow d A₀ t =
        Real.exp (4 * ∫ τ in (0 : ℝ)..t, nonNormalEnergy (sphereEnergyFlow d A₀ τ)) •
          ((g : Matrix (Fin d) (Fin d) ℂ) * A₀ * (g : Matrix (Fin d) (Fin d) ℂ)⁻¹) := by
  let ofCLM : (Fin d → Fin d → ℂ) →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hflow_cont_Ici : ContinuousOn (sphereEnergyFlow d A₀) (Set.Ici 0) := by
    have hpi : ContinuousOn (fun s : ℝ ↦ fun i j : Fin d ↦ sphereEnergyFlow d A₀ s i j)
        (Set.Ici 0) :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
        continuousOn_sphereEnergyFlow_entry A₀ i j
    exact ofCLM.continuous.comp_continuousOn hpi
  have hflow_deriv : ∀ τ : ℝ, 0 ≤ τ →
      HasDerivAt (sphereEnergyFlow d A₀) (-riemGradEnergy (sphereEnergyFlow d A₀ τ)) τ :=
    fun τ hτ ↦ by
      have hpi : HasDerivAt (fun s : ℝ ↦ fun i j : Fin d ↦ sphereEnergyFlow d A₀ s i j)
          (fun i j : Fin d ↦ -riemGradEnergy (sphereEnergyFlow d A₀ τ) i j) τ :=
        hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
          hasDerivAt_sphereEnergyFlow_entry hA₀ hτ i j
      exact ofCLM.hasFDerivAt.comp_hasDerivAt τ hpi
  let Aext : ℝ → Matrix (Fin d) (Fin d) ℂ := fun τ ↦ sphereEnergyFlow d A₀ (max τ 0)
  have hAext_cont : Continuous Aext :=
    hflow_cont_Ici.comp_continuous (continuous_id.max continuous_const) fun τ ↦ le_max_right τ 0
  let ctCLM : Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.conjTranspose
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun r M ↦ by ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] }
  let p : ℝ → Matrix (Fin d) (Fin d) ℂ :=
    fun τ ↦ (-4 : ℝ) • (Aext τ * (Aext τ)ᴴ - (Aext τ)ᴴ * Aext τ)
  have hp_cont : Continuous p := by
    change Continuous (fun τ ↦ (-4 : ℝ) • (Aext τ * ctCLM (Aext τ) - ctCLM (Aext τ) * Aext τ))
    exact ((hAext_cont.mul (ctCLM.continuous.comp hAext_cont)).sub
      ((ctCLM.continuous.comp hAext_cont).mul hAext_cont)).const_smul (-4 : ℝ)
  have hp_trace : ∀ τ : ℝ, (p τ).trace = 0 := fun τ ↦ by
    simp only [p, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm (Aext τ), sub_self,
      smul_zero]
  let G : ℝ → Matrix (Fin d) (Fin d) ℂ := fun τ ↦ TauCeti.linearPropagator p τ 0
  let K : ℝ → Matrix (Fin d) (Fin d) ℂ := fun τ ↦ TauCeti.linearPropagator p 0 τ
  have hG0 : G 0 = 1 := TauCeti.linearPropagator_self hp_cont 0
  have hK0 : K 0 = 1 := TauCeti.linearPropagator_self hp_cont 0
  have hGK : ∀ τ : ℝ, G τ * K τ = 1 := fun τ ↦ TauCeti.linearPropagator_mul_swap hp_cont τ 0
  have hG_deriv : ∀ τ : ℝ, HasDerivAt G (p τ * G τ) τ := fun τ ↦
    TauCeti.hasDerivAt_linearPropagator_left hp_cont τ 0
  have hK_deriv : ∀ τ : ℝ, HasDerivAt K (-(K τ * p τ)) τ := fun τ ↦
    TauCeti.hasDerivAt_linearPropagator_right hp_cont 0 τ
  have hdet_deriv : ∀ τ : ℝ, HasDerivAt (fun s ↦ (G s).det) 0 τ := fun τ ↦ by
    have hd := Matrix.hasDerivAt_det_of_mul_left (ι := ℝ) (𝕜 := ℂ) (hG_deriv τ)
    rwa [hp_trace τ, zero_mul] at hd
  have hdet_const : ∀ τ : ℝ, (G τ).det = 1 := fun τ ↦ by
    have heq := is_const_of_deriv_eq_zero (fun s ↦ (hdet_deriv s).differentiableAt)
      (fun s ↦ (hdet_deriv s).deriv) τ 0
    rwa [hG0, Matrix.det_one] at heq
  let Eext : ℝ → ℝ := fun τ ↦ nonNormalEnergy (sphereEnergyFlow d A₀ (max τ 0))
  have hEext_cont : Continuous Eext := continuous_nonNormalEnergy_sphereEnergyFlow_max A₀
  let r : ℝ → ℝ := fun τ ↦ Real.exp (-4 * ∫ u in (0 : ℝ)..τ, Eext u)
  have hr_deriv : ∀ τ : ℝ, HasDerivAt r (-4 * Eext τ * r τ) τ := fun τ ↦ by
    have hint : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, Eext u) (Eext τ) τ :=
      intervalIntegral.integral_hasDerivAt_right (hEext_cont.intervalIntegrable 0 τ)
        (hEext_cont.stronglyMeasurableAtFilter volume (𝓝 τ)) hEext_cont.continuousAt
    refine ((hint.const_mul (-4 : ℝ)).exp).congr_deriv ?_
    dsimp [r]
    ring
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr fun τ ↦ (hr_deriv τ).continuousAt
  let Ψ : ℝ → Matrix (Fin d) (Fin d) ℂ :=
    fun τ ↦ r τ • (K τ * sphereEnergyFlow d A₀ τ * G τ)
  have hG_cont : Continuous G :=
    (TauCeti.continuous_linearPropagator hp_cont).comp (continuous_id.prodMk continuous_const)
  have hK_cont : Continuous K :=
    (TauCeti.continuous_linearPropagator hp_cont).comp (continuous_const.prodMk continuous_id)
  have hΨ_cont : ContinuousOn Ψ (Set.Ici 0) :=
    hr_cont.continuousOn.smul ((hK_cont.continuousOn.mul hflow_cont_Ici).mul hG_cont.continuousOn)
  have hΨ_deriv : ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt Ψ 0 τ := fun τ hτ ↦ by
    set Aτ := sphereEnergyFlow d A₀ τ
    set M := Aτ * Aτᴴ - Aτᴴ * Aτ
    have hpτ : p τ = (-4 : ℝ) • M := by simp only [p, Aext, max_eq_left hτ.le, Aτ, M]
    have hEτ : Eext τ = nonNormalEnergy Aτ := by simp only [Eext, max_eq_left hτ.le, Aτ]
    have hriem_eq : -riemGradEnergy Aτ = p τ * Aτ - Aτ * p τ + (4 * Eext τ) • Aτ := by
      rw [hpτ, hEτ, riemGradEnergy_eq]
      rw [Matrix.smul_mul, Matrix.mul_smul]
      ext i j
      simp only [M, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
        Complex.real_smul]
      push_cast
      ring
    have hKAG := ((hK_deriv τ).mul (hflow_deriv τ hτ.le)).mul (hG_deriv τ)
    have hKAG' : HasDerivAt (fun s ↦ K s * sphereEnergyFlow d A₀ s * G s)
        ((4 * Eext τ) • (K τ * Aτ * G τ)) τ := by
      refine hKAG.congr_deriv ?_
      change (-(K τ * p τ) * Aτ + K τ * (-riemGradEnergy Aτ)) * G τ +
        (K τ * Aτ) * (p τ * G τ) = (4 * Eext τ) • (K τ * Aτ * G τ)
      rw [hriem_eq]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      abel
    refine ((hr_deriv τ).smul hKAG').congr_deriv ?_
    rw [smul_smul]
    have hzero_coeff : r τ * (4 * Eext τ) + -4 * Eext τ * r τ = 0 := by ring
    rw [← add_smul, hzero_coeff, zero_smul]
  have hΨ_eq : Ψ t = A₀ := by
    have hr0 : r 0 = 1 := by simp [r]
    have hΨ0 : Ψ 0 = A₀ := by simp [Ψ, hr0, hK0, hG0]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hΨ0
    · have h1 : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), Ψ x = Ψ y :=
        fun x hx y hy ↦ isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
          (fun z hz ↦ (hΨ_deriv z hz).differentiableAt.differentiableWithinAt)
          (fun z hz ↦ (hΨ_deriv z hz).deriv) hx hy
      have hlim := (hΨ_cont 0 le_rfl).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
      have hconst_ev : Filter.Tendsto Ψ (𝓝[>] 0) (𝓝 (Ψ t)) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ h1 t ht_pos y hy)
      exact (tendsto_nhds_unique hlim hconst_ev).symm.trans hΨ0
  have hint_eq : ∫ u in (0 : ℝ)..t, Eext u =
      ∫ u in (0 : ℝ)..t, nonNormalEnergy (sphereEnergyFlow d A₀ u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le ht] at hu
    simp [Eext, max_eq_left hu.1]
  have hG_inv : (G t)⁻¹ = K t := Matrix.inv_eq_right_inv (hGK t)
  have hexp_mul : Real.exp (4 * ∫ u in (0 : ℝ)..t, Eext u) * r t = 1 := by
    dsimp only [r]
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  refine ⟨⟨G t, hdet_const t⟩, ?_⟩
  change sphereEnergyFlow d A₀ t =
    Real.exp (4 * ∫ τ in (0 : ℝ)..t, nonNormalEnergy (sphereEnergyFlow d A₀ τ)) •
      (G t * A₀ * (G t)⁻¹)
  calc sphereEnergyFlow d A₀ t
      = 1 * sphereEnergyFlow d A₀ t * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (G t * K t) * sphereEnergyFlow d A₀ t * (G t * K t) := by rw [hGK t]
    _ = G t * ((1 : ℝ) • (K t * sphereEnergyFlow d A₀ t * G t)) * K t := by
          simp only [one_smul, Matrix.mul_assoc]
    _ = G t * ((Real.exp (4 * ∫ u in (0 : ℝ)..t, Eext u) * r t) •
          (K t * sphereEnergyFlow d A₀ t * G t)) * K t := by rw [hexp_mul]
    _ = Real.exp (4 * ∫ u in (0 : ℝ)..t, Eext u) • (G t * Ψ t * K t) := by
          dsimp only [Ψ]
          rw [← smul_smul, Matrix.mul_smul, Matrix.smul_mul]
    _ = Real.exp (4 * ∫ τ in (0 : ℝ)..t, nonNormalEnergy (sphereEnergyFlow d A₀ τ)) •
          (G t * A₀ * (G t)⁻¹) := by rw [hint_eq, hΨ_eq, hG_inv]

end SLOrbitOperatorAux

section OrbitAndGradientDotProduct

/-- Local rational normed-algebra structure on $M_d(\mathbb{C})$ under the Frobenius norm. -/
local instance instFrobNormedAlgebraRatDot (d : ℕ) :
    NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) :=
  TauCeti.normedAlgebraRatOfReal

/-- **$\mathrm{SL}_d(\mathbb{C}) \times \mathbb{R}_{>0}$ orbital formula for `sphereEnergyFlow`**:
for $A_0 \in \mathcal{U}_d$ and $t \ge 0$,
$\overline{\Phi}(A_0, t) = \exp\big(4 \int_0^t E(\overline{\Phi}(A_0, \tau))\,d\tau\big)\,
g A_0 g^{-1}$ for some $g \in \mathrm{SL}_d(\mathbb{C})$. -/
theorem sphereEnergyFlow_eq_smul_conj_sl {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    ∃ g : Matrix.SpecialLinearGroup (Fin d) ℂ,
      sphereEnergyFlow d A₀ t =
        Real.exp (4 * ∫ τ in (0 : ℝ)..t, nonNormalEnergy (sphereEnergyFlow d A₀ τ)) •
          ((g : Matrix (Fin d) (Fin d) ℂ) * A₀ * (g : Matrix (Fin d) (Fin d) ℂ)⁻¹) :=
  sphereEnergyFlow_eq_smul_conj_sl_aux hA₀ ht

/-- Exact exponential evolution of $s(A) = \sum_{i=1}^d |\lambda_i|^2$ along `sphereEnergyFlow`:
$s(\overline{\Phi}(A_0, t)) = \exp\big(8 \int_0^t E(\overline{\Phi}(A_0, \tau))\,d\tau\big)\,
s(A_0)$ for $A_0 \in \mathcal{U}_d$ and $t \ge 0$. -/
theorem eigNormSqSum_sphereEnergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    eigNormSqSum (sphereEnergyFlow d A₀ t) =
      Real.exp (8 * ∫ τ in (0 : ℝ)..t, nonNormalEnergy (sphereEnergyFlow d A₀ τ)) *
        eigNormSqSum A₀ := by
  obtain ⟨g, hg⟩ := sphereEnergyFlow_eq_smul_conj_sl hA₀ ht
  set I := ∫ τ in (0 : ℝ)..t, nonNormalEnergy (sphereEnergyFlow d A₀ τ)
  have hsmul_c : Real.exp (4 * I) •
      ((g : Matrix (Fin d) (Fin d) ℂ) * A₀ * (g : Matrix (Fin d) (Fin d) ℂ)⁻¹) =
      ((Real.exp (4 * I) : ℝ) : ℂ) •
        ((g : Matrix (Fin d) (Fin d) ℂ) * A₀ * (g : Matrix (Fin d) (Fin d) ℂ)⁻¹) := by
    ext i j
    simp [Complex.real_smul]
  have hunit : IsUnit (g : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Matrix.isUnit_iff_isUnit_det, g.2]
    exact isUnit_one
  rw [hg, hsmul_c, eigNormSqSum_smul, eigNormSqSum_conj_isUnit hunit, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul]
  congr 2
  ring

/-- `eigNormSqSum` is non-decreasing along `sphereEnergyFlow`:
$s(A_0) \le s(\overline{\Phi}(A_0, t))$ for $A_0 \in \mathcal{U}_d$ and $t \ge 0$. -/
theorem eigNormSqSum_le_sphereEnergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    eigNormSqSum A₀ ≤ eigNormSqSum (sphereEnergyFlow d A₀ t) := by
  rw [eigNormSqSum_sphereEnergyFlow hA₀ ht]
  have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, nonNormalEnergy (sphereEnergyFlow d A₀ τ) :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ nonNormalEnergy_nonneg _
  have hexp_ge : 1 ≤ Real.exp (8 * ∫ τ in (0 : ℝ)..t, nonNormalEnergy (sphereEnergyFlow d A₀ τ)) :=
    Real.one_le_exp (mul_nonneg (by norm_num) hint_nn)
  simpa using mul_le_mul_of_nonneg_right hexp_ge (eigNormSqSum_nonneg A₀)

/-- Right-hand / forward orbital derivative of `eigNormSqSum` along `sphereEnergyFlow` on
$[0, \infty)$, valid unconditionally for all $A_0 \in \mathcal{U}_d$ and $t \ge 0$. -/
theorem hasDerivWithinAt_eigNormSqSum_sphereEnergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ eigNormSqSum (sphereEnergyFlow d A₀ s))
      (8 * eigNormSqSum (sphereEnergyFlow d A₀ t) * nonNormalEnergy (sphereEnergyFlow d A₀ t))
      (Set.Ici 0) t := by
  let Eext : ℝ → ℝ := fun τ ↦ nonNormalEnergy (sphereEnergyFlow d A₀ (max τ 0))
  have hEext_cont : Continuous Eext := continuous_nonNormalEnergy_sphereEnergyFlow_max A₀
  let φ : ℝ → ℝ := fun s ↦ Real.exp (8 * ∫ τ in (0 : ℝ)..s, Eext τ) * eigNormSqSum A₀
  have hint : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, Eext τ) (Eext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hEext_cont.intervalIntegrable 0 t)
      (hEext_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hEext_cont.continuousAt
  have hφ_deriv : HasDerivAt φ
      (8 * eigNormSqSum (sphereEnergyFlow d A₀ t) * nonNormalEnergy (sphereEnergyFlow d A₀ t))
      t := by
    refine (((hint.const_mul 8).exp).mul_const (eigNormSqSum A₀)).congr_deriv ?_
    have hEt : Eext t = nonNormalEnergy (sphereEnergyFlow d A₀ t) := by
      simp [Eext, max_eq_left ht]
    have hint_t : ∫ τ in (0 : ℝ)..t, Eext τ =
        ∫ τ in (0 : ℝ)..t, nonNormalEnergy (sphereEnergyFlow d A₀ τ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le ht] at hτ
      simp [Eext, max_eq_left hτ.1]
    rw [hEt, hint_t, eigNormSqSum_sphereEnergyFlow hA₀ ht]
    ring
  have heq : Set.EqOn (fun s ↦ eigNormSqSum (sphereEnergyFlow d A₀ s)) φ (Set.Ici 0) :=
    fun s hs ↦ by
      have hint_s : ∫ τ in (0 : ℝ)..s, Eext τ =
          ∫ τ in (0 : ℝ)..s, nonNormalEnergy (sphereEnergyFlow d A₀ τ) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le hs] at hτ
        simp [Eext, max_eq_left hτ.1]
      dsimp only [φ]
      rw [eigNormSqSum_sphereEnergyFlow hA₀ hs, hint_s]
  exact (hφ_deriv.hasDerivWithinAt (s := Set.Ici 0)).congr heq (heq ht)

/-- Two-sided orbital derivative
$\frac{d}{dt} s(\overline{\Phi}(A_0, t)) = 8 s(\overline{\Phi}(A_0, t))
E(\overline{\Phi}(A_0, t))$ for all $A_0 \in \mathcal{U}_d$ and $t > 0$ (unconditional on the
differentiability of `eigNormSqSum`). -/
theorem hasDerivAt_eigNormSqSum_sphereEnergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ eigNormSqSum (sphereEnergyFlow d A₀ s))
      (8 * eigNormSqSum (sphereEnergyFlow d A₀ t) * nonNormalEnergy (sphereEnergyFlow d A₀ t))
      t :=
  (hasDerivWithinAt_eigNormSqSum_sphereEnergyFlow hA₀ ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Conjugation-orbit orthogonality $\langle \nabla E(A), \nabla s(A) \rangle_{\mathbb{R}} = 0$ at
every matrix $A \in M_d(\mathbb{C})$ where `eigNormSqSum` is differentiable (`main.tex:502-505`). -/
theorem inner_gradEnergy_gradEigNormSqSum {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hs : DifferentiableAt ℝ (eigNormSqSum (d := d)) A) :
    ⟪gradEnergy A, gradEigNormSqSum A⟫_ℝ = 0 := by
  set H := A * Aᴴ - Aᴴ * A
  let γ : ℝ → Matrix (Fin d) (Fin d) ℂ :=
    fun ε ↦ NormedSpace.exp (ε • H) * A * NormedSpace.exp ((-ε) • H)
  have hγ0 : γ 0 = A := by simp [γ]
  have hγ_deriv : HasDerivAt γ ((1 / 4 : ℝ) • gradEnergy A) 0 :=
    hasDerivAt_conj_exp_selfCommutator A
  have hs_fderiv : HasFDerivAt (eigNormSqSum (d := d)) (frobInnerSL (gradEigNormSqSum A)) (γ 0) :=
    hγ0.symm ▸ hasFDerivAt_eigNormSqSum_of_differentiableAt hs
  have hcomp : HasDerivAt (fun ε ↦ eigNormSqSum (γ ε))
      ⟪gradEigNormSqSum A, (1 / 4 : ℝ) • gradEnergy A⟫_ℝ 0 :=
    hs_fderiv.comp_hasDerivAt 0 hγ_deriv
  have hconst : (fun ε ↦ eigNormSqSum (γ ε)) = fun _ ↦ eigNormSqSum A := by
    funext ε
    have hcomm : Commute (ε • H) ((-ε) • H) := by
      rw [neg_smul]
      exact (Commute.refl (ε • H)).neg_right
    have hmul : NormedSpace.exp (ε • H) * NormedSpace.exp ((-ε) • H) = 1 :=
      (NormedSpace.exp_add_of_commute hcomm).symm.trans
        (by rw [neg_smul, add_neg_cancel, NormedSpace.exp_zero])
    have hmul' : NormedSpace.exp ((-ε) • H) * NormedSpace.exp (ε • H) = 1 :=
      (NormedSpace.exp_add_of_commute hcomm.symm).symm.trans
        (by rw [neg_smul, neg_add_cancel, NormedSpace.exp_zero])
    have hunit : IsUnit (NormedSpace.exp (ε • H)) :=
      isUnit_iff_exists.mpr ⟨NormedSpace.exp ((-ε) • H), hmul, hmul'⟩
    have hinv : (NormedSpace.exp (ε • H))⁻¹ = NormedSpace.exp ((-ε) • H) :=
      Matrix.inv_eq_right_inv hmul
    dsimp only [γ]
    rw [← hinv]
    exact eigNormSqSum_conj_isUnit hunit A
  rw [hconst] at hcomp
  have hzero : ⟪gradEigNormSqSum A, (1 / 4 : ℝ) • gradEnergy A⟫_ℝ = 0 :=
    hcomp.unique (hasDerivAt_const 0 (eigNormSqSum A))
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial] at hzero
  linarith

/-- **Riemannian gradient inner product (`lem:gradient dot product`, `main.tex:483-512`)**: for any
$A \in \mathcal{U}_d$ at which `eigNormSqSum` is differentiable,
$\langle -\mathrm{grad}\,\overline{E}(A), \mathrm{grad}\,s(A) \rangle_{\mathbb{R}} =
8 s(A) \overline{E}(A)$. -/
theorem inner_neg_riemGradEnergy_riemGradEigNormSqSum {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ unitSphereMatrices d) (hs : DifferentiableAt ℝ (eigNormSqSum (d := d)) A) :
    ⟪-riemGradEnergy A, riemGradEigNormSqSum A⟫_ℝ = 8 * eigNormSqSum A * nonNormalEnergy A := by
  have hneg_riem : -riemGradEnergy A = -gradEnergy A + (4 * nonNormalEnergy A) • A := by
    rw [riemGradEnergy_def, inner_gradEnergy_self, neg_sub, sub_eq_add_neg, add_comm]
  have hperp_s : ⟪A, riemGradEigNormSqSum A⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_riemGradEigNormSqSum_self_of_mem_unitSphere hA]
  rw [hneg_riem, inner_add_left, Matrix.frobenius_inner_smul_left, conj_trivial, hperp_s,
    mul_zero, add_zero, riemGradEigNormSqSum_def, inner_sub_right, inner_neg_left,
    inner_gradEnergy_gradEigNormSqSum hs, neg_zero, inner_neg_left, real_inner_comm,
    Matrix.frobenius_inner_smul_left, conj_trivial, inner_gradEigNormSqSum_self hs,
    inner_self_gradEnergy]
  ring

private def counterexampleBlock3 (a b c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.single 0 0 a + Matrix.single 1 2 b + Matrix.single 2 1 c

private lemma frobenius_norm_sq_counterexampleBlock3 (a b c : ℝ) :
    ‖counterexampleBlock3 (a : ℂ) (b : ℂ) (c : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Fin.sum_univ_three, Fin.isValue, counterexampleBlock3, Matrix.add_apply,
    Matrix.single_apply]
  norm_num [Fin.ext_iff, Complex.normSq_ofReal]
  ring

private lemma charpoly_counterexampleBlock3 (a b c : ℂ) :
    (counterexampleBlock3 a b c).charpoly =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X ^ 2 - Polynomial.C (b * c)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Fin.isValue, counterexampleBlock3, Matrix.add_apply,
    Matrix.single_apply]
  norm_num [Fin.ext_iff]
  ring

private lemma eigNormSqSum_of_charpoly_three {M : Matrix (Fin 3) (Fin 3) ℂ} (z w : ℂ)
    (hchar : M.charpoly =
      (Polynomial.X - Polynomial.C z) *
        ((Polynomial.X - Polynomial.C w) * (Polynomial.X - Polynomial.C (-w)))) :
    eigNormSqSum M = ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have hmon₁ : (Polynomial.X - Polynomial.C z) ≠ 0 := (Polynomial.monic_X_sub_C z).ne_zero
  have hmon₂ : (Polynomial.X - Polynomial.C w) ≠ 0 := (Polynomial.monic_X_sub_C w).ne_zero
  have hmon₃ : (Polynomial.X - Polynomial.C (-w)) ≠ 0 := (Polynomial.monic_X_sub_C (-w)).ne_zero
  have hroots : M.charpoly.roots = {z} + ({w} + {-w}) := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero hmon₁ (mul_ne_zero hmon₂ hmon₃)),
      Polynomial.roots_mul (mul_ne_zero hmon₂ hmon₃), Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rw [eigNormSqSum_def, hroots]
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton,
    norm_neg]
  ring

/-- **Genuine $d = 3$ unit-sphere counterexample to global differentiability of `eigNormSqSum`**
(`README.md#formalization-notes` anchor for `lem:gradient dot product`): at the real unit-norm
matrix
$A = \frac{1}{\sqrt{2}}(E_{00} + E_{12}) \in \mathcal{U}_3$, $s(A) = \sum_{i=1}^3 |\lambda_i|^2$
fails to be differentiable both along $\mathcal{U}_3$ and on $M_3(\mathbb{C})$. -/
theorem exists_unitSphere_not_differentiableAt_eigNormSqSum :
    ∃ A : Matrix (Fin 3) (Fin 3) ℂ,
      A ∈ unitSphereMatrices 3 ∧ IsRealMatrix A ∧
      ¬DifferentiableWithinAt ℝ (eigNormSqSum (d := 3)) (unitSphereMatrices 3) A ∧
      ¬DifferentiableAt ℝ (eigNormSqSum (d := 3)) A := by
  let s2inv : ℝ := Real.sqrt (1 / 2)
  let A : Matrix (Fin 3) (Fin 3) ℂ := counterexampleBlock3 (s2inv : ℂ) (s2inv : ℂ) 0
  have hs2_sq : s2inv ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hA_unit : A ∈ unitSphereMatrices 3 := by
    rw [mem_unitSphereMatrices_iff]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    dsimp only [A]
    rw [one_pow, show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl, frobenius_norm_sq_counterexampleBlock3,
      hs2_sq]
    norm_num
  have hA_real : IsRealMatrix A := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A, counterexampleBlock3, Fin.ext_iff]
  have hnot_within :
      ¬DifferentiableWithinAt ℝ (eigNormSqSum (d := 3)) (unitSphereMatrices 3) A := by
    intro hdiff_within
    let α : ℝ → ℝ := fun t ↦ Real.sqrt ((1 - t ^ 2) / 2)
    let γ : ℝ → Matrix (Fin 3) (Fin 3) ℂ :=
      fun t ↦ counterexampleBlock3 (α t : ℂ) (α t : ℂ) (t : ℂ)
    have hα0 : α 0 = s2inv := by simp [α, s2inv]
    have hγ0 : γ 0 = A := by simp [γ, A, hα0]
    have hγ_maps : Set.MapsTo γ (Set.Ioo (-1 : ℝ) 1) (unitSphereMatrices 3) := fun t ht ↦ by
      rw [mem_unitSphereMatrices_iff]
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, frobenius_norm_sq_counterexampleBlock3,
        Real.sq_sqrt (by nlinarith [ht.1, ht.2])]
      ring
    have h1_deriv0 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) / 2) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_sub 1).div_const 2
    have hα_deriv0 : HasDerivAt α 0 0 :=
      (h1_deriv0.sqrt (by norm_num : (1 - (0 : ℝ) ^ 2) / 2 ≠ 0)).congr_deriv (by norm_num)
    have hγ_eq : γ = fun t : ℝ ↦
        α t • counterexampleBlock3 1 1 0 + t • counterexampleBlock3 0 0 1 := by
      ext t i j
      fin_cases i <;> fin_cases j <;>
        simp [γ, counterexampleBlock3, Complex.real_smul, Fin.ext_iff]
    have hγ_deriv0 : HasDerivAt γ (counterexampleBlock3 0 0 1) 0 := by
      rw [hγ_eq]
      have h1 := hα_deriv0.smul_const (counterexampleBlock3 1 1 0)
      have h2 := (hasDerivAt_id (0 : ℝ)).smul_const (counterexampleBlock3 0 0 1)
      exact (h1.add h2).congr_deriv (by simp)
    have hcomp_diff : DifferentiableAt ℝ (eigNormSqSum ∘ γ) 0 := by
      have hA_diff : DifferentiableWithinAt ℝ (eigNormSqSum (d := 3)) (unitSphereMatrices 3)
          (γ 0) := hγ0 ▸ hdiff_within
      exact (hA_diff.comp 0 hγ_deriv0.differentiableAt.differentiableWithinAt
        hγ_maps).differentiableAt (Ioo_mem_nhds (by norm_num) (by norm_num))
    have hs_val : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        eigNormSqSum (γ t) = (1 - t ^ 2) / 2 + 2 * |t| * α t := by
      intro t ht
      have hα_nn : 0 ≤ α t := Real.sqrt_nonneg _
      have hα_sq : α t ^ 2 = (1 - t ^ 2) / 2 := Real.sq_sqrt (by nlinarith [ht.1, ht.2])
      let w : ℂ := @ite _ (0 ≤ t) (Classical.propDecidable _)
        (Real.sqrt (t * α t) : ℂ) ((Real.sqrt ((-t) * α t) : ℂ) * Complex.I)
      have hw_sq : w ^ 2 = (α t : ℂ) * (t : ℂ) := by
        dsimp only [w]
        split_ifs with h0t
        · rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg h0t hα_nn)]; push_cast; ring
        · rw [mul_pow, Complex.I_sq, mul_neg_one, ← Complex.ofReal_pow,
            Real.sq_sqrt (mul_nonneg (by linarith) hα_nn)]
          push_cast; ring
      have hw_norm : ‖w‖ ^ 2 = |t| * α t := by
        dsimp only [w]
        split_ifs with h0t
        · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (mul_nonneg h0t hα_nn),
            abs_of_nonneg h0t]
        · have ht_neg : t < 0 := not_le.mp h0t
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt (mul_nonneg (by linarith) hα_nn), abs_of_neg ht_neg]
      have hchar : (γ t).charpoly =
          (Polynomial.X - Polynomial.C (α t : ℂ)) *
            ((Polynomial.X - Polynomial.C w) * (Polynomial.X - Polynomial.C (-w))) := by
        rw [charpoly_counterexampleBlock3]; congr 1; rw [← hw_sq, map_pow, map_neg]; ring
      rw [eigNormSqSum_of_charpoly_three (α t : ℂ) w hchar, hw_norm, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, hα_sq]
      ring
    have h2t_deriv : HasDerivAt (fun t : ℝ ↦ 2 * t * α t) (2 * s2inv) 0 := by
      have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
      exact (h2t.mul hα_deriv0).congr_deriv (by rw [hα0]; ring)
    have hgPos_deriv : HasDerivAt (fun t ↦ (1 - t ^ 2) / 2 + 2 * t * α t) (2 * s2inv) 0 :=
      (h1_deriv0.add h2t_deriv).congr_deriv (by ring)
    have hgNeg_deriv : HasDerivAt (fun t ↦ (1 - t ^ 2) / 2 - 2 * t * α t) (-(2 * s2inv)) 0 :=
      (h1_deriv0.sub h2t_deriv).congr_deriv (by ring)
    have hright : HasDerivWithinAt (eigNormSqSum ∘ γ) (2 * s2inv) (Set.Ico 0 1) 0 := by
      refine (hgPos_deriv.hasDerivWithinAt (s := Set.Ico 0 1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_) ?_
      · rw [Function.comp_apply, hs_val t ⟨by linarith [ht.1], ht.2⟩, abs_of_nonneg ht.1]
      · simp [Function.comp_apply, hs_val 0 ⟨by norm_num, by norm_num⟩]
    have hleft : HasDerivWithinAt (eigNormSqSum ∘ γ) (-(2 * s2inv)) (Set.Ioc (-1) 0) 0 := by
      refine (hgNeg_deriv.hasDerivWithinAt (s := Set.Ioc (-1) 0)).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_) ?_
      · rw [Function.comp_apply, hs_val t ⟨ht.1, by linarith [ht.2]⟩, abs_of_nonpos ht.2]
        ring
      · simp [Function.comp_apply, hs_val 0 ⟨by norm_num, by norm_num⟩]
    have hu_right := uniqueDiffOn_Ico (0 : ℝ) 1 0 ⟨le_rfl, zero_lt_one⟩
    have hu_left := uniqueDiffOn_Ioc (-1 : ℝ) 0 0 ⟨by norm_num, le_rfl⟩
    have hL_pos : deriv (eigNormSqSum ∘ γ) 0 = 2 * s2inv :=
      ((hcomp_diff.hasDerivAt.hasDerivWithinAt
        (s := Set.Ico 0 1)).derivWithin hu_right).symm.trans (hright.derivWithin hu_right)
    have hL_neg : deriv (eigNormSqSum ∘ γ) 0 = -(2 * s2inv) :=
      ((hcomp_diff.hasDerivAt.hasDerivWithinAt
        (s := Set.Ioc (-1) 0)).derivWithin hu_left).symm.trans (hleft.derivWithin hu_left)
    have hs2_pos : 0 < s2inv := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact ⟨A, hA_unit, hA_real, hnot_within, fun hd ↦ hnot_within hd.differentiableWithinAt⟩

end OrbitAndGradientDotProduct

end Papers.arxiv_2405_06190

end
