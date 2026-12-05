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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_06190.SphereGradient

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unit-Sphere Matrix Balancing Flow and $\mathrm{DSL}_d(\mathbb{C}) \times \mathbb{R}_{>0}$ Scaling

This module formalizes the unit-sphere negative gradient flow $\overline{\Phi}_{\mathrm{B}}$ of the
restricted unbalanced energy $\overline{B} : \mathcal{U}_d \to \mathbb{R}$, its entrywise
$\mathrm{DSL}_d(\mathbb{C}) \times \mathbb{R}_{>0}$ scaling formula, sparsity and sign invariance,
and unconditional eigenvalue norm-square evolution in §4.2 of Needham and Shonkwiler,
*Geometric Approaches to Matrix Normalization and Graph Balancing* (`arXiv:2405.06190`,
`main.tex:793-854`), under standard Lean axioms.

## Main declarations

* Global unit-sphere negative gradient flow:
  `existsUnique_sphereBenergyFlow`, `sphereBenergyFlow`, `sphereBenergyFlow_zero`,
  `sphereBenergyFlow_mem_unitSphereMatrices`, `hasDerivAt_sphereBenergyFlow`,
  `eq_sphereBenergyFlow_of_hasDerivWithinAt`, `continuousOn_sphereBenergyFlow`,
  `sphereBenergyFlow_add`, `sphereBenergyFlow_eq_self_of_riemGradBenergy_eq_zero`,
  `sphereBenergyFlow_eq_self_of_mem_unitBalancedMatrices`,
  `hasDerivAt_unbalancedEnergy_sphereBenergyFlow`, `unbalancedEnergy_sphereBenergyFlow_le`.
* Entrywise $\mathrm{DSL}_d(\mathbb{C}) \times \mathbb{R}_{>0}$ scaling and invariants:
  `sphereFlowLogDiag`, `sphereFlowLogDiag_def`, `sphereFlowScaleLog`, `sphereFlowScaleLog_def`,
  `sphereBenergyFlow_apply_eq_exp_mul`, `exists_specialLinear_sphereBenergyFlow`,
  `sphereBenergyFlow_eq_zero_iff`, `isRealMatrix_sphereBenergyFlow`,
  `isNonnegMatrix_sphereBenergyFlow`, `eigNormSqSum_sphereBenergyFlow`,
  `hasDerivAt_eigNormSqSum_sphereBenergyFlow`.

## Source correspondence

* §4.2 (`main.tex:802-805`, `main.tex:838`): unit-sphere gradient flow
  $\overline{\Phi}_{\mathrm{B}}$ on $\mathcal{U}_d$, entrywise exponential scaling,
  $\mathrm{DSL}_d(\mathbb{C}) \times \mathbb{R}_{>0}$ conjugation, and preservation of zero
  entries, realness, and nonnegativity.
* §4.2 (`main.tex:842-854`): exact orbital scaling and unconditional time derivative
  `hasDerivAt_eigNormSqSum_sphereBenergyFlow` of $s(A_t)$ along `sphereBenergyFlow`.

## Formalization Notes

None in the flow construction and scaling identities of this module; see
`SphereGraphConvergence.lean` and `README.md#formalization-notes` for
`lem:torus gradient dot product` and
`thm:topology_balanced_graphs`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Filter Matrix MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Matrix.Norms.Frobenius
open scoped RealInnerProductSpace Topology

/-! ### Global Unit-Sphere Negative Gradient Flow `sphereBenergyFlow` -/

section SphereFlow

private def entryCLM {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
private lemma entryCLM_apply {d : ℕ} (i j : Fin d) (A : Matrix (Fin d) (Fin d) ℂ) :
    entryCLM i j A = A i j := rfl

private def shellOpen (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {A | (1 / 2 : ℝ) < ‖A‖}

private lemma isOpen_shellOpen (d : ℕ) : IsOpen (shellOpen d) :=
  isOpen_lt continuous_const continuous_norm

private lemma norm_sq_pos_of_mem_shellOpen {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ shellOpen d) : 0 < ‖A‖ ^ 2 := by
  have hpos : 0 < ‖A‖ := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hA
  exact sq_pos_of_pos hpos

private lemma mem_shellOpen_of_mem_unitSphere {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ unitSphereMatrices d) : A ∈ shellOpen d := by
  change (1 / 2 : ℝ) < ‖A‖
  rw [mem_unitSphereMatrices_iff.mp hA]
  norm_num

private def sphereBenergyField (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  -gradBenergy A + ((‖A‖ ^ 2)⁻¹ * ⟪gradBenergy A, A⟫_ℝ) • A

private lemma contDiff_frobenius_norm_sq (d : ℕ) :
    ContDiff ℝ ⊤ (fun A : Matrix (Fin d) (Fin d) ℂ ↦ ‖A‖ ^ 2) := by
  have heq : (fun A : Matrix (Fin d) (Fin d) ℂ ↦ ‖A‖ ^ 2) =
      fun A ↦ ∑ i : Fin d, ∑ j : Fin d,
        ((Complex.reCLM (entryCLM i j A)) ^ 2 + (Complex.imCLM (entryCLM i j A)) ^ 2) := by
    ext A
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [entryCLM_apply, Complex.normSq_apply, sq]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (((Complex.reCLM.comp (entryCLM i j)).contDiff.pow 2).add
      ((Complex.imCLM.comp (entryCLM i j)).contDiff.pow 2))

private lemma contDiffOn_sphereBenergyField (d : ℕ) :
    ContDiffOn ℝ 1 (sphereBenergyField d) (shellOpen d) := by
  have heq : sphereBenergyField d =
      fun A ↦ -gradBenergy A + ((‖A‖ ^ 2)⁻¹ * (4 * unbalancedEnergy A)) • A := by
    ext A i j
    dsimp only [sphereBenergyField]
    rw [inner_gradBenergy_self]
  rw [heq]
  have hinv : ContDiffOn ℝ ⊤ (fun A : Matrix (Fin d) (Fin d) ℂ ↦ (‖A‖ ^ 2)⁻¹) (shellOpen d) :=
    (contDiff_frobenius_norm_sq d).contDiffOn.inv fun _ hA ↦ (norm_sq_pos_of_mem_shellOpen hA).ne'
  have hsc : ContDiffOn ℝ ⊤
      (fun A : Matrix (Fin d) (Fin d) ℂ ↦ (‖A‖ ^ 2)⁻¹ * (4 * unbalancedEnergy A)) (shellOpen d) :=
    hinv.mul (contDiff_const.mul (contDiff_unbalancedEnergy d)).contDiffOn
  exact (((contDiff_gradBenergy d).neg.contDiffOn).add (hsc.smul contDiffOn_id)).of_le (by simp)

private lemma inner_self_sphereBenergyField {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ shellOpen d) : ⟪A, sphereBenergyField d A⟫_ℝ = 0 := by
  have hne : ‖A‖ ^ 2 ≠ 0 := (norm_sq_pos_of_mem_shellOpen hA).ne'
  dsimp only [sphereBenergyField]
  rw [inner_add_right, inner_neg_right, inner_self_gradBenergy, inner_gradBenergy_self,
    real_inner_comm (_ • A) A, Matrix.frobenius_inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq, mul_right_comm, inv_mul_cancel₀ hne, one_mul, neg_add_cancel]

private lemma sphereBenergyField_eq_of_mem_unitSphere {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A ∈ unitSphereMatrices d) :
    sphereBenergyField d A = -riemGradBenergy A := by
  have hnorm : ‖A‖ = 1 := hA
  dsimp only [sphereBenergyField]
  rw [hnorm, one_pow, inv_one, one_mul, riemGradBenergy_def, neg_sub, sub_eq_neg_add]

private def sphereLyapunov (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (‖A‖ ^ 2 - 1) ^ 2

private def sphereLyapunovFDeriv (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ :=
  (4 * (‖A‖ ^ 2 - 1)) • frobInnerSL A

private lemma hasFDerivAt_sphereLyapunov {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    HasFDerivAt (sphereLyapunov d) (sphereLyapunovFDeriv d A) A := by
  have heq : sphereLyapunov d = fun X : Matrix (Fin d) (Fin d) ℂ ↦ (‖X‖ ^ 2 - 1) * (‖X‖ ^ 2 - 1) :=
    funext fun X ↦ sq (‖X‖ ^ 2 - 1)
  rw [heq]
  have h1 : HasFDerivAt (fun X : Matrix (Fin d) (Fin d) ℂ ↦ ‖X‖ ^ 2 - 1)
      ((2 : ℝ) • frobInnerSL A) A :=
    (hasFDerivAt_frobenius_norm_sq A).sub_const 1
  refine (h1.mul h1).congr_fderiv ?_
  ext H
  change (‖A‖ ^ 2 - 1) * (2 * ⟪A, H⟫_ℝ) + (‖A‖ ^ 2 - 1) * (2 * ⟪A, H⟫_ℝ) =
    4 * (‖A‖ ^ 2 - 1) * ⟪A, H⟫_ℝ
  ring

/-- Global forward existence and uniqueness on $[0, \infty)$ for the negative Riemannian gradient
flow of `restrictedUnbalancedEnergy` initialized at $A_0 \in \mathcal{U}_d$. -/
theorem existsUnique_sphereBenergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) :
    ∃ γ : ℝ → Matrix (Fin d) (Fin d) ℂ,
      γ 0 = A₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        γ t ∈ unitSphereMatrices d ∧ HasDerivAt γ (-riemGradBenergy (γ t)) t) ∧
      ∀ δ : ℝ → Matrix (Fin d) (Fin d) ℂ, δ 0 = A₀ →
        (∀ t ∈ Ici (0 : ℝ),
          δ t ∈ unitSphereMatrices d ∧ HasDerivWithinAt δ (-riemGradBenergy (δ t)) (Ici 0) t) →
        EqOn δ γ (Ici 0) := by
  let φ0 : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ := 0
  have hsub_eq : {x ∈ shellOpen d | φ0 x = φ0 A₀ ∧ sphereLyapunov d x ≤ sphereLyapunov d A₀} =
      unitSphereMatrices d := by
    ext x
    change (x ∈ shellOpen d ∧ (0 : ℝ) = 0 ∧ (‖x‖ ^ 2 - 1) ^ 2 ≤ (‖A₀‖ ^ 2 - 1) ^ 2) ↔ ‖x‖ = 1
    rw [mem_unitSphereMatrices_iff.mp hA₀]
    constructor
    · rintro ⟨_, _, hle⟩
      have hle0 : (‖x‖ ^ 2 - 1) ^ 2 ≤ 0 := by linarith
      have hsq0 : (‖x‖ ^ 2 - 1) ^ 2 = 0 := le_antisymm hle0 (sq_nonneg _)
      have hnorm_sq : ‖x‖ ^ 2 = 1 ^ 2 := by linarith [sq_eq_zero_iff.mp hsq0]
      exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp hnorm_sq
    · intro hx
      refine ⟨?_, rfl, by rw [hx]⟩
      change (1 / 2 : ℝ) < ‖x‖
      rw [hx]
      norm_num
  have hres := ODE.existsUnique_globalForward_of_lyapunov_compactSublevel
    (E := Matrix (Fin d) (Fin d) ℂ) (U := shellOpen d) (isOpen_shellOpen d)
    (v := sphereBenergyField d) (contDiffOn_sphereBenergyField d)
    (W := sphereLyapunov d) (W' := sphereLyapunovFDeriv d)
    (fun A _ ↦ hasFDerivAt_sphereLyapunov A)
    (fun A hA ↦ by
      change 4 * (‖A‖ ^ 2 - 1) * ⟪A, sphereBenergyField d A⟫_ℝ ≤ 0
      rw [inner_self_sphereBenergyField hA, mul_zero])
    φ0 (fun _ _ ↦ rfl) (mem_shellOpen_of_mem_unitSphere hA₀)
    (hsub_eq ▸ isCompact_unitSphereMatrices d)
  rcases hres with ⟨γ, hγ0, hγsol, huniq⟩
  refine ⟨γ, hγ0, fun t ht ↦ ?_, fun δ hδ0 hδ ↦ huniq δ hδ0 fun t ht ↦ ?_⟩
  · obtain ⟨hsh, _, hW, hd⟩ := hγsol t ht
    have hmem : γ t ∈ unitSphereMatrices d := by
      rw [← hsub_eq]
      exact ⟨hsh, rfl, hW⟩
    rw [sphereBenergyField_eq_of_mem_unitSphere hmem] at hd
    exact ⟨hmem, hd⟩
  · obtain ⟨hmem, hd⟩ := hδ t ht
    rw [← sphereBenergyField_eq_of_mem_unitSphere hmem] at hd
    exact ⟨mem_shellOpen_of_mem_unitSphere hmem, hd⟩

/-- The unit-sphere negative gradient flow $\overline{\Phi}_{\mathrm{B}}(A_0, t)$ of
`restrictedUnbalancedEnergy` for $A_0 \in \mathcal{U}_d$ (extended as the constant map $A_0$ off
$\mathcal{U}_d$). -/
def sphereBenergyFlow (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℂ := by
  classical
  exact if hA₀ : A₀ ∈ unitSphereMatrices d then
    Classical.choose (existsUnique_sphereBenergyFlow hA₀) t
  else A₀

/-- Initial condition `sphereBenergyFlow d A₀ 0 = A₀`. -/
@[simp]
theorem sphereBenergyFlow_zero (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    sphereBenergyFlow d A₀ 0 = A₀ := by
  classical
  dsimp only [sphereBenergyFlow]
  split_ifs with hA₀
  · exact (Classical.choose_spec (existsUnique_sphereBenergyFlow hA₀)).1
  · rfl

/-- Sphere invariance: `sphereBenergyFlow d A₀ t ∈ unitSphereMatrices d` for
$A_0 \in \mathcal{U}_d$ and $t \ge 0$. -/
theorem sphereBenergyFlow_mem_unitSphereMatrices {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    sphereBenergyFlow d A₀ t ∈ unitSphereMatrices d := by
  classical
  have heq : sphereBenergyFlow d A₀ t = Classical.choose (existsUnique_sphereBenergyFlow hA₀) t :=
    dite_eq_left hA₀
  rw [heq]
  exact ((Classical.choose_spec (existsUnique_sphereBenergyFlow hA₀)).2.1 t ht).1

/-- ODE identity `HasDerivAt (sphereBenergyFlow d A₀) (-riemGradBenergy (sphereBenergyFlow d A₀ t))`
for $A_0 \in \mathcal{U}_d$ and $t \ge 0$. -/
theorem hasDerivAt_sphereBenergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (sphereBenergyFlow d A₀) (-riemGradBenergy (sphereBenergyFlow d A₀ t)) t := by
  classical
  have heq_fn : sphereBenergyFlow d A₀ = Classical.choose (existsUnique_sphereBenergyFlow hA₀) :=
    funext fun _ ↦ dite_eq_left hA₀
  rw [heq_fn]
  exact ((Classical.choose_spec (existsUnique_sphereBenergyFlow hA₀)).2.1 t ht).2

/-- Forward uniqueness on $[0, \infty)$ for curves on `unitSphereMatrices d` tangent to
`-riemGradBenergy`. -/
theorem eq_sphereBenergyFlow_of_hasDerivWithinAt {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {δ : ℝ → Matrix (Fin d) (Fin d) ℂ} (hδ0 : δ 0 = A₀)
    (hδ_mem : ∀ t ∈ Ici (0 : ℝ), δ t ∈ unitSphereMatrices d)
    (hδ_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt δ (-riemGradBenergy (δ t)) (Ici 0) t) :
    EqOn δ (sphereBenergyFlow d A₀) (Ici 0) := by
  classical
  intro t ht
  have heq_t : sphereBenergyFlow d A₀ t = Classical.choose (existsUnique_sphereBenergyFlow hA₀) t :=
    dite_eq_left hA₀
  rw [heq_t]
  exact (Classical.choose_spec (existsUnique_sphereBenergyFlow hA₀)).2.2 δ hδ0
    (fun s hs ↦ ⟨hδ_mem s hs, hδ_deriv s hs⟩) ht

/-- Continuity of `t ↦ sphereBenergyFlow d A₀ t` on $[0, \infty)$. -/
theorem continuousOn_sphereBenergyFlow {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    ContinuousOn (sphereBenergyFlow d A₀) (Ici 0) := by
  classical
  by_cases hA₀ : A₀ ∈ unitSphereMatrices d
  · exact fun _ ht ↦ (hasDerivAt_sphereBenergyFlow hA₀ ht).continuousAt.continuousWithinAt
  · have heq : sphereBenergyFlow d A₀ = fun _ ↦ A₀ := funext fun _ ↦ dite_eq_right hA₀
    rw [heq]
    exact continuousOn_const

/-- Semigroup property $\overline{\Phi}_{\mathrm{B}}(A_0, s + t) =
\overline{\Phi}_{\mathrm{B}}(\overline{\Phi}_{\mathrm{B}}(A_0, s), t)$ for $s, t \ge 0$. -/
theorem sphereBenergyFlow_add {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    sphereBenergyFlow d A₀ (s + t) = sphereBenergyFlow d (sphereBenergyFlow d A₀ s) t := by
  have hAs : sphereBenergyFlow d A₀ s ∈ unitSphereMatrices d :=
    sphereBenergyFlow_mem_unitSphereMatrices hA₀ hs
  let δ : ℝ → Matrix (Fin d) (Fin d) ℂ := fun r ↦ sphereBenergyFlow d A₀ (s + r)
  have huniq := eq_sphereBenergyFlow_of_hasDerivWithinAt hAs
    (by change sphereBenergyFlow d A₀ (s + 0) = _; rw [add_zero])
    (fun r hr ↦ sphereBenergyFlow_mem_unitSphereMatrices hA₀ (add_nonneg hs hr))
    (fun r hr ↦ ((hasDerivAt_sphereBenergyFlow hA₀ (add_nonneg hs hr)).comp_const_add s
      r).hasDerivWithinAt)
  exact huniq ht

/-- Any critical point $A_0 \in \mathcal{U}_d$ with `riemGradBenergy A₀ = 0` is a stationary point
of `sphereBenergyFlow`. -/
theorem sphereBenergyFlow_eq_self_of_riemGradBenergy_eq_zero {d : ℕ}
    {A₀ : Matrix (Fin d) (Fin d) ℂ} (hA₀ : A₀ ∈ unitSphereMatrices d)
    (hcrit : riemGradBenergy A₀ = 0) {t : ℝ} (ht : 0 ≤ t) :
    sphereBenergyFlow d A₀ t = A₀ := by
  symm
  exact eq_sphereBenergyFlow_of_hasDerivWithinAt hA₀ rfl (fun _ _ ↦ hA₀)
    (fun r _ ↦ by
      rw [hcrit, neg_zero]
      exact (hasDerivAt_const r A₀).hasDerivWithinAt) ht

/-- Every unit-norm balanced matrix $A_0 \in \mathcal{U}\mathcal{B}_d$ is fixed by
`sphereBenergyFlow` for all $t \ge 0$. -/
theorem sphereBenergyFlow_eq_self_of_mem_unitBalancedMatrices {d : ℕ}
    {A₀ : Matrix (Fin d) (Fin d) ℂ} (hA₀ : A₀ ∈ unitBalancedMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    sphereBenergyFlow d A₀ t = A₀ := by
  have hgrad0 : gradBenergy A₀ = 0 := (criticalPoint_unbalancedEnergy_iff A₀).mpr hA₀.2
  have hriem0 : riemGradBenergy A₀ = 0 := by simp [riemGradBenergy_def, hgrad0]
  exact sphereBenergyFlow_eq_self_of_riemGradBenergy_eq_zero hA₀.1 hriem0 ht

/-- Energy dissipation identity $\frac{d}{dt} B(\overline{\Phi}_{\mathrm{B}}(A_0, t)) =
-\|\mathrm{grad}\,\overline{B}(\overline{\Phi}_{\mathrm{B}}(A_0, t))\|_{\mathrm{F}}^2$ for
$A_0 \in \mathcal{U}_d$ and $t \ge 0$. -/
theorem hasDerivAt_unbalancedEnergy_sphereBenergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ unbalancedEnergy (sphereBenergyFlow d A₀ s))
      (-‖riemGradBenergy (sphereBenergyFlow d A₀ t)‖ ^ 2) t := by
  set At := sphereBenergyFlow d A₀ t
  have hAt : At ∈ unitSphereMatrices d := sphereBenergyFlow_mem_unitSphereMatrices hA₀ ht
  refine (hasDerivAt_unbalancedEnergy_comp (hasDerivAt_sphereBenergyFlow hA₀ ht)).congr_deriv ?_
  have hdecomp : gradBenergy At = riemGradBenergy At + (4 * unbalancedEnergy At) • At := by
    rw [riemGradBenergy_def, inner_gradBenergy_self, sub_add_cancel]
  rw [hdecomp, inner_neg_right, inner_add_left, real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm (riemGradBenergy At) At,
    inner_riemGradBenergy_self_of_mem_unitSphere hAt, mul_zero, add_zero]

/-- Monotonicity of `unbalancedEnergy` along `sphereBenergyFlow`: for $0 \le s \le t$,
$B(\overline{\Phi}_{\mathrm{B}}(A_0, t)) \le B(\overline{\Phi}_{\mathrm{B}}(A_0, s))$. -/
theorem unbalancedEnergy_sphereBenergyFlow_le {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    unbalancedEnergy (sphereBenergyFlow d A₀ t) ≤
      unbalancedEnergy (sphereBenergyFlow d A₀ s) := by
  have hsub : uIcc s t ⊆ Ici 0 := fun τ hτ ↦ hs.trans ((uIcc_of_le hst).symm ▸ hτ).1
  have hcont_int : ContinuousOn
      (fun τ ↦ -‖riemGradBenergy (sphereBenergyFlow d A₀ τ)‖ ^ 2) (uIcc s t) :=
    ((contDiff_riemGradBenergy d).continuous.norm.pow 2).neg.continuousOn.comp
      ((continuousOn_sphereBenergyFlow A₀).mono hsub) (mapsTo_univ _ _)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hasDerivAt_unbalancedEnergy_sphereBenergyFlow hA₀ (hsub hτ))
    hcont_int.intervalIntegrable
  have hle0 : ∫ τ in s..t, (-‖riemGradBenergy (sphereBenergyFlow d A₀ τ)‖ ^ 2) ≤
      ∫ _τ in s..t, (0 : ℝ) :=
    intervalIntegral.integral_mono_on hst hcont_int.intervalIntegrable
      intervalIntegrable_const fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _)
  rw [intervalIntegral.integral_const, smul_zero, hFTC] at hle0
  linarith

end SphereFlow

/-! ### Entrywise $\mathrm{DSL}_d(\mathbb{C}) \times \mathbb{R}_{>0}$ Scaling & Invariants -/

section ScalingAndInvariants

private def rowColDiff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) : ℝ :=
  (∑ j : Fin d, ‖A i j‖ ^ 2) - ∑ j : Fin d, ‖A j i‖ ^ 2

private lemma sum_rowColDiff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∑ i : Fin d, rowColDiff A i = 0 := by
  simp only [rowColDiff, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact sub_self _

private lemma continuous_rowColDiff {d : ℕ} (i : Fin d) :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℂ ↦ rowColDiff A i) := by
  simp only [rowColDiff]
  exact (continuous_finsetSum Finset.univ fun j _ ↦ (entryCLM i j).continuous.norm.pow 2).sub
    (continuous_finsetSum Finset.univ fun j _ ↦ (entryCLM j i).continuous.norm.pow 2)

/-- Integrated diagonal scaling exponent
$4 \int_0^t (\|A_\tau(i, \cdot)\|^2 - \|A_\tau(\cdot, i)\|^2)\,d\tau$ along `sphereBenergyFlow`. -/
def sphereFlowLogDiag (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) (t : ℝ) : ℝ :=
  4 * ∫ τ in (0 : ℝ)..t,
    ((∑ j : Fin d, ‖sphereBenergyFlow d A₀ τ i j‖ ^ 2) -
      ∑ j : Fin d, ‖sphereBenergyFlow d A₀ τ j i‖ ^ 2)

/-- Explicit integral formula for `sphereFlowLogDiag`. -/
theorem sphereFlowLogDiag_def (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) (t : ℝ) :
    sphereFlowLogDiag d A₀ i t =
      4 * ∫ τ in (0 : ℝ)..t,
        ((∑ j : Fin d, ‖sphereBenergyFlow d A₀ τ i j‖ ^ 2) -
          ∑ j : Fin d, ‖sphereBenergyFlow d A₀ τ j i‖ ^ 2) := by
  rfl

/-- Integrated radial scaling exponent $4 \int_0^t B(A_\tau)\,d\tau$ along `sphereBenergyFlow`. -/
def sphereFlowScaleLog (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) : ℝ :=
  4 * ∫ τ in (0 : ℝ)..t, unbalancedEnergy (sphereBenergyFlow d A₀ τ)

/-- Explicit integral formula for `sphereFlowScaleLog`. -/
theorem sphereFlowScaleLog_def (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    sphereFlowScaleLog d A₀ t =
      4 * ∫ τ in (0 : ℝ)..t, unbalancedEnergy (sphereBenergyFlow d A₀ τ) := by
  rfl

private lemma sphereFlowLogDiag_eq (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) (t : ℝ) :
    sphereFlowLogDiag d A₀ i t =
      4 * ∫ τ in (0 : ℝ)..t, rowColDiff (sphereBenergyFlow d A₀ τ) i := by
  rfl

private lemma continuousOn_rowColDiff_sphereFlow {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ)
    (i : Fin d) :
    ContinuousOn (fun τ ↦ rowColDiff (sphereBenergyFlow d A₀ τ) i) (Ici 0) :=
  (continuous_rowColDiff i).continuousOn.comp (continuousOn_sphereBenergyFlow A₀) (mapsTo_univ _ _)

private lemma continuousOn_unbalancedEnergy_sphereFlow {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    ContinuousOn (fun τ ↦ unbalancedEnergy (sphereBenergyFlow d A₀ τ)) (Ici 0) :=
  (contDiff_unbalancedEnergy d).continuous.continuousOn.comp (continuousOn_sphereBenergyFlow A₀)
    (mapsTo_univ _ _)

private lemma hasDerivAt_integral_Ici_of_pos {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ c * ∫ τ in (0 : ℝ)..s, f τ) (c * f t) t := by
  have hint : IntervalIntegrable f volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht.le]
    exact hf.mono Icc_subset_Ici_self
  have hcont : ContinuousAt f t := hf.continuousAt (Ici_mem_nhds ht)
  have hmeas : StronglyMeasurableAtFilter f (𝓝 t) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hf.mono Ioi_subset_Ici_self) t ht
  exact ((intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).const_mul
    c).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma continuousOn_integral_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (c : ℝ) :
    ContinuousOn (fun s ↦ c * ∫ τ in (0 : ℝ)..s, f τ) (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hint : IntegrableOn f (uIcc 0 (t + 1)) volume := by
    rw [uIcc_of_le (by linarith)]
    exact (hf.mono Icc_subset_Ici_self).integrableOn_Icc
  have hprim : ContinuousOn (fun s ↦ c * ∫ τ in (0 : ℝ)..s, f τ) (Icc 0 (t + 1)) := by
    rw [← uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)]
    exact continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval hint)
  have hwithin : ContinuousWithinAt (fun s ↦ c * ∫ τ in (0 : ℝ)..s, f τ) (Icc 0 (t + 1)) t :=
    hprim t ⟨ht0, by linarith⟩
  have hnhds : Ico 0 (t + 1) ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
  exact hwithin.mono_left (nhdsWithin_le_of_mem
    (Filter.mem_of_superset hnhds fun x hx ↦ ⟨hx.1, hx.2.le⟩))

private lemma hasDerivAt_sphereFlowLogDiag {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) (i : Fin d)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (sphereFlowLogDiag d A₀ i) (4 * rowColDiff (sphereBenergyFlow d A₀ t) i) t :=
  hasDerivAt_integral_Ici_of_pos (continuousOn_rowColDiff_sphereFlow A₀ i) 4 ht

private lemma continuousOn_sphereFlowLogDiag {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    ContinuousOn (sphereFlowLogDiag d A₀ i) (Ici 0) :=
  continuousOn_integral_Ici (continuousOn_rowColDiff_sphereFlow A₀ i) 4

private lemma hasDerivAt_sphereFlowScaleLog {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (sphereFlowScaleLog d A₀) (4 * unbalancedEnergy (sphereBenergyFlow d A₀ t)) t :=
  hasDerivAt_integral_Ici_of_pos (continuousOn_unbalancedEnergy_sphereFlow A₀) 4 ht

private lemma continuousOn_sphereFlowScaleLog {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    ContinuousOn (sphereFlowScaleLog d A₀) (Ici 0) :=
  continuousOn_integral_Ici (continuousOn_unbalancedEnergy_sphereFlow A₀) 4

private lemma sum_sphereFlowLogDiag {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i : Fin d, sphereFlowLogDiag d A₀ i t = 0 := by
  simp_rw [sphereFlowLogDiag_eq]
  rw [← Finset.mul_sum]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      IntervalIntegrable (fun τ ↦ rowColDiff (sphereBenergyFlow d A₀ τ) i) volume 0 t :=
    fun i _ ↦ by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht]
      exact (continuousOn_rowColDiff_sphereFlow A₀ i).mono Icc_subset_Ici_self
  have hsum : ∀ s : Finset (Fin d),
      (∑ i ∈ s, ∫ τ in (0 : ℝ)..t, rowColDiff (sphereBenergyFlow d A₀ τ) i) =
        ∫ τ in (0 : ℝ)..t, ∑ i ∈ s, rowColDiff (sphereBenergyFlow d A₀ τ) i := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hints : IntervalIntegrable
          (fun τ ↦ ∑ i ∈ s, rowColDiff (sphereBenergyFlow d A₀ τ) i) volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht]
        exact ((continuous_finsetSum s fun i _ ↦ continuous_rowColDiff i).continuousOn.comp
          (continuousOn_sphereBenergyFlow A₀) (mapsTo_univ _ _)).mono Icc_subset_Ici_self
      rw [Finset.sum_insert ha, ih,
        ← intervalIntegral.integral_add (hint a (Finset.mem_univ a)) hints]
      exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [Finset.sum_insert ha]
  rw [hsum]
  simp [sum_rowColDiff]

/-- Explicit entrywise positive-exponential scaling formula along `sphereBenergyFlow` for
$A_0 \in \mathcal{U}_d$ and $t \ge 0$ (`main.tex:838`). -/
theorem sphereBenergyFlow_apply_eq_exp_mul {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) (i j : Fin d) :
    sphereBenergyFlow d A₀ t i j =
      ((Real.exp (sphereFlowScaleLog d A₀ t +
          sphereFlowLogDiag d A₀ j t - sphereFlowLogDiag d A₀ i t) : ℝ) : ℂ) * A₀ i j := by
  let α : ℝ → ℝ := fun τ ↦
    -sphereFlowScaleLog d A₀ τ + sphereFlowLogDiag d A₀ i τ - sphereFlowLogDiag d A₀ j τ
  let ψ : ℝ → ℂ := fun τ ↦ ((Real.exp (α τ) : ℝ) : ℂ) * sphereBenergyFlow d A₀ τ i j
  have hderiv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt ψ 0 τ := fun τ hτ ↦ by
    have hα_d : HasDerivAt α
        (-(4 * unbalancedEnergy (sphereBenergyFlow d A₀ τ)) +
          4 * rowColDiff (sphereBenergyFlow d A₀ τ) i -
          4 * rowColDiff (sphereBenergyFlow d A₀ τ) j) τ :=
      ((hasDerivAt_sphereFlowScaleLog A₀ hτ).neg.add
        (hasDerivAt_sphereFlowLogDiag A₀ i hτ)).sub (hasDerivAt_sphereFlowLogDiag A₀ j hτ)
    have hdiff_exp := hα_d.exp
    have hdiff_A : HasDerivAt (fun s ↦ sphereBenergyFlow d A₀ s i j)
        (-riemGradBenergy (sphereBenergyFlow d A₀ τ) i j) τ :=
      (entryCLM i j).hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_sphereBenergyFlow hA₀ hτ.le)
    refine (hdiff_exp.ofReal_comp.mul hdiff_A).congr_deriv ?_
    set Aτ := sphereBenergyFlow d A₀ τ
    have hriem : riemGradBenergy Aτ i j =
        gradBenergy Aτ i j - ((4 * unbalancedEnergy Aτ : ℝ) : ℂ) * Aτ i j := by
      rw [riemGradBenergy_def, inner_gradBenergy_self, Matrix.sub_apply, Matrix.smul_apply,
        Complex.real_smul]
    change (((Real.exp (α τ) *
        (-(4 * unbalancedEnergy Aτ) + 4 * rowColDiff Aτ i - 4 * rowColDiff Aτ j) : ℝ) : ℂ) *
          Aτ i j +
        ((Real.exp (α τ) : ℝ) : ℂ) * (-(riemGradBenergy Aτ i j))) = 0
    rw [hriem, gradBenergy_apply, rowColDiff, rowColDiff]
    push_cast
    ring
  have hcont_α : ContinuousOn α (Ici 0) :=
    ((continuousOn_sphereFlowScaleLog A₀).neg.add (continuousOn_sphereFlowLogDiag A₀ i)).sub
      (continuousOn_sphereFlowLogDiag A₀ j)
  have hcont : ContinuousOn ψ (Ici 0) :=
    (Complex.continuous_ofReal.continuousOn.comp
      (Real.continuous_exp.continuousOn.comp hcont_α (mapsTo_univ _ _)) (mapsTo_univ _ _)).mul
      ((entryCLM i j).continuous.continuousOn.comp (continuousOn_sphereBenergyFlow A₀)
        (mapsTo_univ _ _))
  have hconst_Ioi : ∀ τ ∈ Ioi (0 : ℝ), ψ τ = ψ 0 := fun τ hτ ↦ by
    have h1 : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ), ψ x = ψ y :=
      fun x hx y hy ↦ isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hderiv z hz).deriv) hx hy
    have hlim := (hcont 0 (le_refl 0)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hconst_ev : Tendsto ψ (𝓝[>] 0) (𝓝 (ψ τ)) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ h1 τ hτ y hy)
    exact (tendsto_nhds_unique hlim hconst_ev).symm
  have hψt : ψ t = A₀ i j := by
    have hψ0 : ψ 0 = A₀ i j := by simp [ψ, α, sphereFlowScaleLog, sphereFlowLogDiag]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hψ0
    · exact (hconst_Ioi t ht_pos).trans hψ0
  have hne : ((Real.exp (α t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  calc sphereBenergyFlow d A₀ t i j
      = (((Real.exp (α t) : ℝ) : ℂ)⁻¹ * ((Real.exp (α t) : ℝ) : ℂ)) *
          sphereBenergyFlow d A₀ t i j := by rw [inv_mul_cancel₀ hne, one_mul]
    _ = ((Real.exp (α t) : ℝ) : ℂ)⁻¹ * ψ t := by simp [ψ]
    _ = ((Real.exp (sphereFlowScaleLog d A₀ t +
          sphereFlowLogDiag d A₀ j t - sphereFlowLogDiag d A₀ i t) : ℝ) : ℂ) * A₀ i j := by
        rw [hψt, ← Complex.ofReal_inv, ← Real.exp_neg]
        congr 3
        dsimp only [α]
        ring

/-- $\mathrm{DSL}_d(\mathbb{C}) \times \mathbb{R}_{>0}$ conjugation identity along
`sphereBenergyFlow`: for $A_0 \in \mathcal{U}_d$ and $t \ge 0$, there exists a diagonal
$D \in \mathrm{SL}_d(\mathbb{C})$ such that
$A_t = \exp(4 \int_0^t B(A_\tau)\,d\tau) \cdot (D A_0 D^{-1})$. -/
theorem exists_specialLinear_sphereBenergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    ∃ D : Matrix.SpecialLinearGroup (Fin d) ℂ,
      (D : Matrix (Fin d) (Fin d) ℂ).IsDiag ∧
      sphereBenergyFlow d A₀ t =
        Real.exp (sphereFlowScaleLog d A₀ t) •
          ((D : Matrix (Fin d) (Fin d) ℂ) * A₀ * (D : Matrix (Fin d) (Fin d) ℂ)⁻¹) := by
  let u : Fin d → ℂ := fun i ↦ ((Real.exp (-sphereFlowLogDiag d A₀ i t) : ℝ) : ℂ)
  let DMat : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal u
  have hdet : DMat.det = 1 := by
    rw [Matrix.det_diagonal]
    have hprod : ∏ i : Fin d, u i =
        ((Real.exp (∑ i : Fin d, -sphereFlowLogDiag d A₀ i t) : ℝ) : ℂ) := by
      simp only [u, ← Complex.ofReal_prod, Real.exp_sum]
    rw [hprod, Finset.sum_neg_distrib, sum_sphereFlowLogDiag A₀ ht, neg_zero, Real.exp_zero,
      Complex.ofReal_one]
  refine ⟨⟨DMat, hdet⟩, Matrix.isDiag_diagonal u, ?_⟩
  have hinv :
      DMat⁻¹ = Matrix.diagonal fun i ↦ ((Real.exp (sphereFlowLogDiag d A₀ i t) : ℝ) : ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, u, ← Complex.ofReal_mul,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  change sphereBenergyFlow d A₀ t =
    Real.exp (sphereFlowScaleLog d A₀ t) • (DMat * A₀ * DMat⁻¹)
  rw [hinv]
  ext i j
  rw [sphereBenergyFlow_apply_eq_exp_mul hA₀ ht, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Complex.real_smul]
  dsimp only [u]
  rw [mul_right_comm _ (A₀ i j), ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Real.exp_add, ← Real.exp_add]
  congr 3
  ring

/-- Exact sparsity preservation along `sphereBenergyFlow`: for $A_0 \in \mathcal{U}_d$ and
$t \ge 0$, $(A_t)_{ij} = 0 \iff (A_0)_{ij} = 0$. -/
theorem sphereBenergyFlow_eq_zero_iff {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) (i j : Fin d) :
    sphereBenergyFlow d A₀ t i j = 0 ↔ A₀ i j = 0 := by
  rw [sphereBenergyFlow_apply_eq_exp_mul hA₀ ht, mul_eq_zero]
  have hne : ((Real.exp (sphereFlowScaleLog d A₀ t +
      sphereFlowLogDiag d A₀ j t - sphereFlowLogDiag d A₀ i t) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  exact ⟨fun h ↦ h.resolve_left hne, Or.inr⟩

/-- Realness is preserved along `sphereBenergyFlow` for $A_0 \in \mathcal{U}_d$ and $t \ge 0$. -/
theorem isRealMatrix_sphereBenergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hreal : IsRealMatrix A₀) {t : ℝ} (ht : 0 ≤ t) :
    IsRealMatrix (sphereBenergyFlow d A₀ t) := fun i j ↦ by
  rw [sphereBenergyFlow_apply_eq_exp_mul hA₀ ht]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hreal i j,
    zero_mul, mul_zero, add_zero]

/-- Entrywise nonnegativity is preserved along `sphereBenergyFlow` for $A_0 \in \mathcal{U}_d$
and $t \ge 0$. -/
theorem isNonnegMatrix_sphereBenergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) (hnn : IsNonnegMatrix A₀) {t : ℝ} (ht : 0 ≤ t) :
    IsNonnegMatrix (sphereBenergyFlow d A₀ t) := fun i j ↦ by
  rw [sphereBenergyFlow_apply_eq_exp_mul hA₀ ht]
  refine ⟨by simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, (hnn i j).1,
    zero_mul, mul_zero, add_zero], ?_⟩
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (Real.exp_pos _).le (hnn i j).2

/-- Exact spectral norm-square scaling along `sphereBenergyFlow`: for $A_0 \in \mathcal{U}_d$ and
$t \ge 0$, $s(A_t) = \exp(8 \int_0^t B(A_\tau)\,d\tau)\,s(A_0)$. -/
theorem eigNormSqSum_sphereBenergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 ≤ t) :
    eigNormSqSum (sphereBenergyFlow d A₀ t) =
      Real.exp (8 * ∫ τ in (0 : ℝ)..t, unbalancedEnergy (sphereBenergyFlow d A₀ τ)) *
        eigNormSqSum A₀ := by
  obtain ⟨D, -, hD⟩ := exists_specialLinear_sphereBenergyFlow hA₀ ht
  have hsmul : Real.exp (sphereFlowScaleLog d A₀ t) •
      ((D : Matrix (Fin d) (Fin d) ℂ) * A₀ * (D : Matrix (Fin d) (Fin d) ℂ)⁻¹) =
      ((Real.exp (sphereFlowScaleLog d A₀ t) : ℝ) : ℂ) •
        ((D : Matrix (Fin d) (Fin d) ℂ) * A₀ * (D : Matrix (Fin d) (Fin d) ℂ)⁻¹) := by
    ext i j
    simp [Complex.real_smul]
  have hunit : IsUnit (D : Matrix (Fin d) (Fin d) ℂ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [D.2]; exact isUnit_one)
  rw [hD, hsmul, eigNormSqSum_smul, eigNormSqSum_conj_isUnit hunit, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, ← Real.exp_nat_mul, Nat.cast_ofNat, sphereFlowScaleLog_def]
  congr 2
  ring

/-- Unconditional orbital derivative of `eigNormSqSum` along `sphereBenergyFlow` for $t > 0$:
$\frac{d}{dt} s(A_t) = 8 s(A_t) B(A_t)$ without any differentiability assumption on
`eigNormSqSum`. -/
theorem hasDerivAt_eigNormSqSum_sphereBenergyFlow {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hA₀ : A₀ ∈ unitSphereMatrices d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ eigNormSqSum (sphereBenergyFlow d A₀ τ))
      (8 * eigNormSqSum (sphereBenergyFlow d A₀ t) *
        unbalancedEnergy (sphereBenergyFlow d A₀ t)) t := by
  have hd_int : HasDerivAt
      (fun s ↦ 8 * ∫ τ in (0 : ℝ)..s, unbalancedEnergy (sphereBenergyFlow d A₀ τ))
      (8 * unbalancedEnergy (sphereBenergyFlow d A₀ t)) t :=
    hasDerivAt_integral_Ici_of_pos (continuousOn_unbalancedEnergy_sphereFlow A₀) 8 ht
  have hd_rhs : HasDerivAt
      (fun s ↦ Real.exp (8 * ∫ τ in (0 : ℝ)..s, unbalancedEnergy (sphereBenergyFlow d A₀ τ)) *
        eigNormSqSum A₀)
      (8 * eigNormSqSum (sphereBenergyFlow d A₀ t) *
        unbalancedEnergy (sphereBenergyFlow d A₀ t)) t := by
    refine (hd_int.exp.mul_const (eigNormSqSum A₀)).congr_deriv ?_
    rw [eigNormSqSum_sphereBenergyFlow hA₀ ht.le]
    ring
  refine hd_rhs.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with τ hτ
  exact eigNormSqSum_sphereBenergyFlow hA₀ hτ.le

end ScalingAndInvariants

end Papers.arxiv_2405_06190

end
