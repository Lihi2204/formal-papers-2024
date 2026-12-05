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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_06190.UnbalancedCritical
public import TauCeti.Analysis.Normed.Algebra.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Unconstrained Matrix Balancing Flow and Weighted Digraph Convergence

This module formalizes the unconstrained negative gradient flow $\Phi_{\mathrm{B}}$ of the
unbalanced energy $B$, its $\mathrm{DSL}_d(\mathbb{C})$ conjugation orbit structure, spectral and
minor invariants, global convergence to balanced matrices, and convergence to zero on weighted
directed acyclic graphs in §4.1 of Needham and Shonkwiler, *Geometric Approaches to Matrix
Normalization and Graph Balancing* (`arXiv:2405.06190`, `main.tex:765-792`), under standard Lean
axioms.

## Main declarations

* Global negative gradient flow: `existsUnique_benergyFlow`, `benergyFlow`, `benergyFlow_zero`,
  `hasDerivAt_benergyFlow`, `norm_benergyFlow_le`, `benergyFlow_eqOn_of_hasDerivWithinAt`.
* Orbit tangency and $\mathrm{DSL}_d(\mathbb{C})$ conjugation:
  `hasDerivAt_conj_exp_diag_commutator`, `flowLogDiag`, `flowLogDiag_def`,
  `benergyFlow_apply_eq_exp_mul`, `benergyFlow_eq_conj_diagonal`.
* Invariants and sign/sparsity preservation: `benergyFlow_charpoly`,
  `benergyFlow_principalMinor_emb`, `benergyFlow_principalMinor_finset`, `benergyFlow_diag`,
  `benergyFlow_eq_zero_of_eq_zero`, `benergyFlow_eq_zero_of_eq_zero_at`,
  `benergyFlow_isRealMatrix`, `benergyFlow_isNonnegMatrix`.
* Asymptotic convergence: `tendsto_benergyFlow`, `benergyFlow_nilpotent_nonneg_tendsto_zero`.

## Source correspondence

* §4.1 (`main.tex:765-777`, `eq:torus gradient in orbit`): global ODE $\Phi_{\mathrm{B}}(A_0, 0) =
  A_0$, $\frac{d}{dt}\Phi_{\mathrm{B}}(A_0, t) = -\nabla B(\Phi_{\mathrm{B}}(A_0, t))$,
  infinitesimal and integrated $\mathrm{DSL}_d(\mathbb{C})$ conjugation, preservation of
  eigenvalues, principal minors, diagonal entries, zero entries, realness, and nonnegativity.
* §4.1 (`thm:benergy flow`, `main.tex:779-781`): existence and properties of
  $A_\infty = \lim_{t \to \infty} \Phi_{\mathrm{B}}(A_0, t)$ (noting the prose copy-paste slip
  "normal" at `main.tex:769`, superseded by "balanced" in `thm:benergy flow`).
* §4.1 (`main.tex:790`): convergence $\lim_{t \to \infty} \Phi_{\mathrm{B}}(A_0, t) = 0$ for
  nonnegative nilpotent matrices (weighted DAGs).

## Formalization Notes

None in the numbered statements of §4.1 (at `main.tex:769` the informal prose briefly writes
"normal" where Theorem `thm:benergy flow` at `main.tex:780` states "balanced").
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Matrix
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius
open scoped RealInnerProductSpace Topology

/-! ### Global Existence, Uniqueness, and $\mathrm{DSL}_d(\mathbb{C})$ Conjugation -/

section BenergyFlow

private def rowColDiff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) : ℝ :=
  (∑ j : Fin d, ‖A i j‖ ^ 2) - ∑ j : Fin d, ‖A j i‖ ^ 2

private lemma sum_rowColDiff {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∑ i : Fin d, rowColDiff A i = 0 := by
  simp only [rowColDiff, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact sub_self _

private def entryCLM {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
private lemma entryCLM_apply {d : ℕ} (i j : Fin d) (A : Matrix (Fin d) (Fin d) ℂ) :
    entryCLM i j A = A i j := rfl

/-- Global forward existence and uniqueness for the negative gradient flow of
`unbalancedEnergy`. -/
theorem existsUnique_benergyFlow (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    ∃ γ : ℝ → Matrix (Fin d) (Fin d) ℂ,
      γ 0 = A₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        γ t ∈ Set.univ ∧ γ t ∈ Metric.closedBall 0 ‖A₀‖ ∧
        HasDerivAt γ (-gradBenergy (γ t)) t) ∧
      ∀ δ : ℝ → Matrix (Fin d) (Fin d) ℂ, δ 0 = A₀ →
        (∀ t ∈ Set.Ici (0 : ℝ),
          δ t ∈ Set.univ ∧ HasDerivWithinAt δ (-gradBenergy (δ t)) (Set.Ici 0) t) →
        Set.EqOn δ γ (Set.Ici 0) := by
  have hcd : ContDiffOn ℝ 1 (fun A : Matrix (Fin d) (Fin d) ℂ ↦ -gradBenergy A) Set.univ :=
    ((contDiff_gradBenergy d).neg.of_le (by simp)).contDiffOn
  let φ0 : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ := 0
  have hres := ODE.existsUnique_globalForward_of_lyapunov_compactSublevel
    (E := Matrix (Fin d) (Fin d) ℂ) (U := Set.univ) isOpen_univ
    (v := fun A ↦ -gradBenergy A) hcd
    (W := fun A ↦ ‖A‖ ^ 2) (W' := fun A ↦ (2 : ℝ) • frobInnerSL A)
    (fun A _ ↦ hasFDerivAt_frobenius_norm_sq A)
    (fun A _ ↦ by
      change 2 * ⟪A, -gradBenergy A⟫_ℝ ≤ 0
      rw [inner_neg_right, inner_self_gradBenergy]
      linarith [unbalancedEnergy_nonneg A])
    φ0 (fun _ _ ↦ rfl) (Set.mem_univ A₀)
    (by
      convert isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℂ) ‖A₀‖ using 1
      ext x
      change (x ∈ Set.univ ∧ (0 : ℝ) = 0 ∧ ‖x‖ ^ 2 ≤ ‖A₀‖ ^ 2) ↔ x ∈ Metric.closedBall 0 ‖A₀‖
      simp [Metric.mem_closedBall, dist_zero_right, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)])
  rcases hres with ⟨γ, hγ0, hγsol, huniq⟩
  refine ⟨γ, hγ0, fun t ht ↦ ?_, huniq⟩
  have h1 := hγsol t ht
  exact ⟨h1.1, Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1.2.2.1), h1.2.2.2⟩

/-- The global negative gradient flow $\Phi_{\mathrm{B}}(A_0, t)$ of `unbalancedEnergy`. -/
def benergyFlow (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Classical.choose (existsUnique_benergyFlow d A₀) t

/-- Initial condition `benergyFlow d A₀ 0 = A₀`. -/
@[simp]
theorem benergyFlow_zero (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    benergyFlow d A₀ 0 = A₀ :=
  (Classical.choose_spec (existsUnique_benergyFlow d A₀)).1

/-- ODE identity `HasDerivAt (benergyFlow d A₀) (-gradBenergy (benergyFlow d A₀ t)) t` for
`t ≥ 0`. -/
theorem hasDerivAt_benergyFlow (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (benergyFlow d A₀) (-gradBenergy (benergyFlow d A₀ t)) t :=
  ((Classical.choose_spec (existsUnique_benergyFlow d A₀)).2.1 t ht).2.2

/-- Forward Frobenius-norm bound `‖benergyFlow d A₀ t‖ ≤ ‖A₀‖` for `t ≥ 0`. -/
theorem norm_benergyFlow_le (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖benergyFlow d A₀ t‖ ≤ ‖A₀‖ := by
  simpa [benergyFlow, Metric.mem_closedBall, dist_zero_right] using
    ((Classical.choose_spec (existsUnique_benergyFlow d A₀)).2.1 t ht).2.1

/-- Forward uniqueness on `[0, ∞)` for `benergyFlow`. -/
theorem benergyFlow_eqOn_of_hasDerivWithinAt {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    {δ : ℝ → Matrix (Fin d) (Fin d) ℂ} (hδ0 : δ 0 = A₀)
    (hδ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt δ (-gradBenergy (δ t)) (Set.Ici 0) t) :
    Set.EqOn δ (benergyFlow d A₀) (Set.Ici 0) :=
  (Classical.choose_spec (existsUnique_benergyFlow d A₀)).2.2 δ hδ0 fun t ht ↦
    ⟨Set.mem_univ _, hδ t ht⟩

private lemma continuousOn_benergyFlow {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    ContinuousOn (benergyFlow d A₀) (Set.Ici 0) := fun _ ht ↦
  (hasDerivAt_benergyFlow d A₀ ht).continuousAt.continuousWithinAt

private local instance instFrobNormedAlgebraRatTorus (d : ℕ) :
    NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) :=
  TauCeti.normedAlgebraRatOfReal

/-- Infinitesimal conjugation identity showing that `gradBenergy A` is tangent to the
$\mathrm{DSL}_d(\mathbb{C})$ conjugation orbit of $A$:
$\nabla B(A) = 4 \left.\frac{d}{d\varepsilon}\right|_{\varepsilon = 0}
e^{\varepsilon \mathrm{diag}([A, A^{\mathrm{H}}])} A
e^{-\varepsilon \mathrm{diag}([A, A^{\mathrm{H}}])}$. -/
theorem hasDerivAt_conj_exp_diag_commutator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    HasDerivAt
      (fun ε : ℝ ↦ (4 : ℝ) •
        (NormedSpace.exp (ε • Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag) * A *
          NormedSpace.exp (ε • (-Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag))))
      (gradBenergy A) 0 := by
  set D := Matrix.diagonal (A * Aᴴ - Aᴴ * A).diag
  refine ((TauCeti.hasDerivAt_exp_mul_const_mul_exp_neg D A).const_smul (4 : ℝ)).congr_deriv ?_
  rw [gradBenergy_def]
  ext i j
  simp only [D, Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul]
  push_cast
  ring

/-- Integrated diagonal scaling exponent $4 \int_0^t (\|A(\tau)_i\|^2 - \|A(\tau)^i\|^2)\,d\tau$
generating the $\mathrm{DSL}_d(\mathbb{C})$ conjugation along `benergyFlow`. -/
def flowLogDiag (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) (t : ℝ) : ℝ :=
  4 * ∫ τ in (0 : ℝ)..t,
    ((∑ j : Fin d, ‖benergyFlow d A₀ τ i j‖ ^ 2) - ∑ j : Fin d, ‖benergyFlow d A₀ τ j i‖ ^ 2)

/-- Explicit integral formula for `flowLogDiag`. -/
theorem flowLogDiag_def (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) (t : ℝ) :
    flowLogDiag d A₀ i t =
      4 * ∫ τ in (0 : ℝ)..t,
        ((∑ j : Fin d, ‖benergyFlow d A₀ τ i j‖ ^ 2) -
          ∑ j : Fin d, ‖benergyFlow d A₀ τ j i‖ ^ 2) := by
  rfl

private lemma flowLogDiag_eq (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) (t : ℝ) :
    flowLogDiag d A₀ i t = 4 * ∫ τ in (0 : ℝ)..t, rowColDiff (benergyFlow d A₀ τ) i := rfl

private lemma continuous_rowColDiff {d : ℕ} (i : Fin d) :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℂ ↦ rowColDiff A i) := by
  simp only [rowColDiff]
  exact (continuous_finsetSum Finset.univ fun j _ ↦ (entryCLM i j).continuous.norm.pow 2).sub
    (continuous_finsetSum Finset.univ fun j _ ↦ (entryCLM j i).continuous.norm.pow 2)

private lemma continuousOn_rowColDiff_flow {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    ContinuousOn (fun τ ↦ rowColDiff (benergyFlow d A₀ τ) i) (Set.Ici 0) :=
  (continuous_rowColDiff i).continuousOn.comp (continuousOn_benergyFlow A₀) (Set.mapsTo_univ _ _)

private lemma hasDerivAt_flowLogDiag {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) (i : Fin d)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (flowLogDiag d A₀ i) (4 * rowColDiff (benergyFlow d A₀ t) i) t := by
  have hint : IntervalIntegrable (fun τ ↦ rowColDiff (benergyFlow d A₀ τ) i)
      MeasureTheory.volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht.le]
    exact (continuousOn_rowColDiff_flow A₀ i).mono Set.Icc_subset_Ici_self
  have hcont : ContinuousAt (fun τ ↦ rowColDiff (benergyFlow d A₀ τ) i) t :=
    (continuous_rowColDiff i).continuousAt.comp (hasDerivAt_benergyFlow d A₀ ht.le).continuousAt
  have hmeas : StronglyMeasurableAtFilter
      (fun τ ↦ rowColDiff (benergyFlow d A₀ τ) i) (𝓝 t) MeasureTheory.volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
      ((continuousOn_rowColDiff_flow A₀ i).mono Set.Ioi_subset_Ici_self) t ht
  exact ((intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).const_mul
    4).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma continuousOn_flowLogDiag {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    ContinuousOn (flowLogDiag d A₀ i) (Set.Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hint : MeasureTheory.IntegrableOn (fun τ ↦ rowColDiff (benergyFlow d A₀ τ) i)
      (Set.uIcc 0 (t + 1)) MeasureTheory.volume := by
    rw [Set.uIcc_of_le (by linarith)]
    exact ((continuousOn_rowColDiff_flow A₀ i).mono Set.Icc_subset_Ici_self).integrableOn_Icc
  have hprim : ContinuousOn (fun s ↦ 4 * ∫ τ in (0 : ℝ)..s, rowColDiff (benergyFlow d A₀ τ) i)
      (Set.Icc 0 (t + 1)) := by
    rw [← Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)]
    exact continuousOn_const.mul (intervalIntegral.continuousOn_primitive_interval hint)
  have hwithin : ContinuousWithinAt (flowLogDiag d A₀ i) (Set.Icc 0 (t + 1)) t :=
    hprim t ⟨ht0, by linarith⟩
  have hnhds : Set.Ico 0 (t + 1) ∈ 𝓝[Set.Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, lt_add_one t, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
  exact hwithin.mono_left (nhdsWithin_le_of_mem
    (Filter.mem_of_superset hnhds fun x hx ↦ ⟨hx.1, hx.2.le⟩))

private lemma sum_flowLogDiag {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i : Fin d, flowLogDiag d A₀ i t = 0 := by
  simp_rw [flowLogDiag_eq]
  rw [← Finset.mul_sum]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      IntervalIntegrable (fun τ ↦ rowColDiff (benergyFlow d A₀ τ) i)
        MeasureTheory.volume 0 t := fun i _ ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht]
    exact (continuousOn_rowColDiff_flow A₀ i).mono Set.Icc_subset_Ici_self
  have hsum : ∀ s : Finset (Fin d),
      (∑ i ∈ s, ∫ τ in (0 : ℝ)..t, rowColDiff (benergyFlow d A₀ τ) i) =
        ∫ τ in (0 : ℝ)..t, ∑ i ∈ s, rowColDiff (benergyFlow d A₀ τ) i := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hints : IntervalIntegrable (fun τ ↦ ∑ i ∈ s, rowColDiff (benergyFlow d A₀ τ) i)
          MeasureTheory.volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le ht]
        exact ((continuous_finsetSum s fun i _ ↦ continuous_rowColDiff i).continuousOn.comp
          (continuousOn_benergyFlow A₀) (Set.mapsTo_univ _ _)).mono Set.Icc_subset_Ici_self
      rw [Finset.sum_insert ha, ih,
        ← intervalIntegral.integral_add (hint a (Finset.mem_univ a)) hints]
      exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [Finset.sum_insert ha]
  rw [hsum]
  simp [sum_rowColDiff]

/-- Explicit entrywise exponential formula for `benergyFlow d A₀ t` when `t ≥ 0`. -/
theorem benergyFlow_apply_eq_exp_mul (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ} (ht : 0 ≤ t)
    (i j : Fin d) :
    benergyFlow d A₀ t i j =
      ((Real.exp (flowLogDiag d A₀ j t - flowLogDiag d A₀ i t) : ℝ) : ℂ) * A₀ i j := by
  let ψ : ℝ → ℂ := fun τ ↦
    ((Real.exp (flowLogDiag d A₀ i τ - flowLogDiag d A₀ j τ) : ℝ) : ℂ) *
      benergyFlow d A₀ τ i j
  have hderiv : ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt ψ 0 τ := fun τ hτ ↦ by
    have hdiff_exp := ((hasDerivAt_flowLogDiag A₀ i hτ).sub (hasDerivAt_flowLogDiag A₀ j hτ)).exp
    have hdiff_A : HasDerivAt (fun s ↦ benergyFlow d A₀ s i j)
        (-gradBenergy (benergyFlow d A₀ τ) i j) τ :=
      (entryCLM i j).hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_benergyFlow d A₀ hτ.le)
    refine (hdiff_exp.ofReal_comp.mul hdiff_A).congr_deriv ?_
    change (((Real.exp (flowLogDiag d A₀ i τ - flowLogDiag d A₀ j τ) *
        (4 * rowColDiff (benergyFlow d A₀ τ) i - 4 * rowColDiff (benergyFlow d A₀ τ) j) : ℝ) :
          ℂ) * benergyFlow d A₀ τ i j +
      (Real.exp (flowLogDiag d A₀ i τ - flowLogDiag d A₀ j τ) : ℂ) *
        (-(gradBenergy (benergyFlow d A₀ τ) i j))) = 0
    rw [gradBenergy_apply, rowColDiff, rowColDiff]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat]
    ring
  have hcont : ContinuousOn ψ (Set.Ici 0) :=
    (Complex.continuous_ofReal.continuousOn.comp
      (Real.continuous_exp.continuousOn.comp
        ((continuousOn_flowLogDiag A₀ i).sub (continuousOn_flowLogDiag A₀ j))
        (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)).mul
      ((entryCLM i j).continuous.continuousOn.comp (continuousOn_benergyFlow A₀)
        (Set.mapsTo_univ _ _))
  have hconst_Ioi : ∀ τ ∈ Set.Ioi (0 : ℝ), ψ τ = ψ 0 := fun τ hτ ↦ by
    have h1 : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), ψ x = ψ y :=
      fun x hx y hy ↦ isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt)
        (fun z hz ↦ (hderiv z hz).deriv) hx hy
    have hlim := (hcont 0 (le_refl 0)).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    have hconst_ev : Filter.Tendsto ψ (𝓝[>] 0) (𝓝 (ψ τ)) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ h1 τ hτ y hy)
    exact (tendsto_nhds_unique hlim hconst_ev).symm
  have hψt : ψ t = A₀ i j := by
    have hψ0 : ψ 0 = A₀ i j := by simp [ψ, flowLogDiag]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact hψ0
    · exact (hconst_Ioi t ht_pos).trans hψ0
  have hne : ((Real.exp (flowLogDiag d A₀ i t - flowLogDiag d A₀ j t) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  calc benergyFlow d A₀ t i j
      = (((Real.exp (flowLogDiag d A₀ i t - flowLogDiag d A₀ j t) : ℝ) : ℂ)⁻¹ *
          ((Real.exp (flowLogDiag d A₀ i t - flowLogDiag d A₀ j t) : ℝ) : ℂ)) *
          benergyFlow d A₀ t i j := by rw [inv_mul_cancel₀ hne, one_mul]
    _ = ((Real.exp (flowLogDiag d A₀ i t - flowLogDiag d A₀ j t) : ℝ) : ℂ)⁻¹ * ψ t := by
        simp [ψ]
    _ = ((Real.exp (flowLogDiag d A₀ j t - flowLogDiag d A₀ i t) : ℝ) : ℂ) * A₀ i j := by
        rw [hψt, ← Complex.ofReal_inv, ← Real.exp_neg, neg_sub]

/-- Diagonal $\mathrm{SL}_d(\mathbb{C})$ conjugation along `benergyFlow`: for every $t \ge 0$,
`benergyFlow d A₀ t` is conjugate to `A₀` by a diagonal matrix $g \in \mathrm{SL}_d(\mathbb{C})$. -/
theorem benergyFlow_eq_conj_diagonal (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ}
    (ht : 0 ≤ t) :
    ∃ g : Matrix.SpecialLinearGroup (Fin d) ℂ,
      (g : Matrix (Fin d) (Fin d) ℂ).IsDiag ∧
      benergyFlow d A₀ t =
        (g : Matrix (Fin d) (Fin d) ℂ)⁻¹ * A₀ * (g : Matrix (Fin d) (Fin d) ℂ) := by
  let u : Fin d → ℂ := fun i ↦ ((Real.exp (flowLogDiag d A₀ i t) : ℝ) : ℂ)
  let gMat : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal u
  have hdet : gMat.det = 1 := by
    rw [Matrix.det_diagonal]
    have hprod : ∏ i : Fin d, u i = ((Real.exp (∑ i : Fin d, flowLogDiag d A₀ i t) : ℝ) : ℂ) := by
      simp only [u, ← Complex.ofReal_prod, Real.exp_sum]
    rw [hprod, sum_flowLogDiag A₀ ht, Real.exp_zero, Complex.ofReal_one]
  refine ⟨⟨gMat, hdet⟩, Matrix.isDiag_diagonal u, ?_⟩
  have hinv : gMat⁻¹ = Matrix.diagonal fun i ↦ ((Real.exp (-flowLogDiag d A₀ i t) : ℝ) : ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, u, ← Complex.ofReal_mul,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  change benergyFlow d A₀ t = gMat⁻¹ * A₀ * gMat
  rw [hinv]
  ext i j
  rw [benergyFlow_apply_eq_exp_mul d A₀ ht, Matrix.mul_diagonal, Matrix.diagonal_mul]
  dsimp only [u]
  rw [mul_right_comm _ (A₀ i j), ← Complex.ofReal_mul, ← Real.exp_add, sub_eq_add_neg, add_comm]

/-- Characteristic polynomial invariance along `benergyFlow` for $t \ge 0$. -/
theorem benergyFlow_charpoly (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    (benergyFlow d A₀ t).charpoly = A₀.charpoly := by
  obtain ⟨g, -, hg⟩ := benergyFlow_eq_conj_diagonal d A₀ ht
  have hgg : (g : Matrix (Fin d) (Fin d) ℂ) * (g : Matrix (Fin d) (Fin d) ℂ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (g : Matrix (Fin d) (Fin d) ℂ) (by rw [g.2]; exact isUnit_one)
  rw [hg, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hgg, Matrix.one_mul]

/-- Principal-minor invariance along `benergyFlow` for embeddings `Fin k ↪ Fin d`. -/
theorem benergyFlow_principalMinor_emb (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ}
    (ht : 0 ≤ t) {k : ℕ} (f : Fin k ↪ Fin d) :
    ((benergyFlow d A₀ t).submatrix f f).det = (A₀.submatrix f f).det := by
  have hsub : (benergyFlow d A₀ t).submatrix f f =
      (Matrix.diagonal fun r : Fin k ↦ ((Real.exp (-flowLogDiag d A₀ (f r) t) : ℝ) : ℂ)) *
        (A₀.submatrix f f) *
        (Matrix.diagonal fun r : Fin k ↦ ((Real.exp (flowLogDiag d A₀ (f r) t) : ℝ) : ℂ)) := by
    ext r s
    rw [Matrix.submatrix_apply, benergyFlow_apply_eq_exp_mul d A₀ ht, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.submatrix_apply, mul_right_comm _ (A₀ (f r) (f s)),
      ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [hsub, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    Matrix.diagonal_mul_diagonal]
  have hid : Matrix.diagonal (fun r : Fin k ↦
      ((Real.exp (-flowLogDiag d A₀ (f r) t) : ℝ) : ℂ) *
        ((Real.exp (flowLogDiag d A₀ (f r) t) : ℝ) : ℂ)) = 1 := by
    ext r s
    by_cases hrs : r = s
    · subst hrs
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    · simp [Matrix.diagonal_apply_ne _ hrs, Matrix.one_apply_ne hrs]
  rw [hid, Matrix.det_one, one_mul]

/-- Principal-minor invariance along `benergyFlow` for subsets `s : Finset (Fin d)`. -/
theorem benergyFlow_principalMinor_finset (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ}
    (ht : 0 ≤ t) (s : Finset (Fin d)) :
    ((benergyFlow d A₀ t).submatrix (Subtype.val : s → Fin d) Subtype.val).det =
      (A₀.submatrix (Subtype.val : s → Fin d) Subtype.val).det := by
  let e : Fin s.card ≃ s := s.equivFin.symm
  let f : Fin s.card ↪ Fin d := ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective⟩
  have h1 := benergyFlow_principalMinor_emb d A₀ ht f
  have hreidx (M : Matrix (Fin d) (Fin d) ℂ) :
      M.submatrix f f = (M.submatrix (Subtype.val : s → Fin d) Subtype.val).submatrix e e := rfl
  rw [hreidx, hreidx, Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self] at h1
  exact h1

/-- Diagonal entries are invariant along `benergyFlow` for $t \ge 0$. -/
theorem benergyFlow_diag (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin d) :
    benergyFlow d A₀ t i i = A₀ i i := by
  rw [benergyFlow_apply_eq_exp_mul d A₀ ht, sub_self, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- Zero entries remain zero along `benergyFlow` for $t \ge 0$. -/
theorem benergyFlow_eq_zero_of_eq_zero {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ} {i j : Fin d}
    (h0 : A₀ i j = 0) {t : ℝ} (ht : 0 ≤ t) :
    benergyFlow d A₀ t i j = 0 := by
  rw [benergyFlow_apply_eq_exp_mul d A₀ ht, h0, mul_zero]

/-- If the $(i, j)$ entry of `benergyFlow d A₀` vanishes at some $t_0 \ge 0$, then it vanishes at
$t_0 + s$ for all $s \ge 0$. -/
theorem benergyFlow_eq_zero_of_eq_zero_at {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ} {i j : Fin d}
    {t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (hs : 0 ≤ s) (h0 : benergyFlow d A₀ t₀ i j = 0) :
    benergyFlow d A₀ (t₀ + s) i j = 0 := by
  rw [benergyFlow_apply_eq_exp_mul d A₀ ht₀] at h0
  have hexp_ne : ((Real.exp (flowLogDiag d A₀ j t₀ - flowLogDiag d A₀ i t₀) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  exact benergyFlow_eq_zero_of_eq_zero ((mul_eq_zero.mp h0).resolve_left hexp_ne)
    (add_nonneg ht₀ hs)

/-- Realness is preserved along `benergyFlow` for $t \ge 0$. -/
theorem benergyFlow_isRealMatrix {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hreal : IsRealMatrix A₀) {t : ℝ} (ht : 0 ≤ t) :
    IsRealMatrix (benergyFlow d A₀ t) := fun i j ↦ by
  rw [benergyFlow_apply_eq_exp_mul d A₀ ht]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hreal i j,
    zero_mul, mul_zero, add_zero]

/-- Nonnegativity is preserved along `benergyFlow` for $t \ge 0$. -/
theorem benergyFlow_isNonnegMatrix {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hnn : IsNonnegMatrix A₀) {t : ℝ} (ht : 0 ≤ t) :
    IsNonnegMatrix (benergyFlow d A₀ t) := fun i j ↦ by
  rw [benergyFlow_apply_eq_exp_mul d A₀ ht]
  refine ⟨by simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, (hnn i j).1,
    zero_mul, mul_zero, add_zero], ?_⟩
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (Real.exp_pos _).le (hnn i j).2

end BenergyFlow

/-! ### Asymptotic Convergence and Weighted DAGs -/

section TendstoFlow

private lemma lim_const_of_continuous {d : ℕ} {A₀ A_inf : Matrix (Fin d) (Fin d) ℂ}
    (hlim : Filter.Tendsto (benergyFlow d A₀) Filter.atTop (𝓝 A_inf))
    {α : Type*} [TopologicalSpace α] [T2Space α] (F : Matrix (Fin d) (Fin d) ℂ → α)
    (hcont : Continuous F) (hinv : ∀ t ≥ (0 : ℝ), F (benergyFlow d A₀ t) = F A₀) :
    F A_inf = F A₀ :=
  tendsto_nhds_unique ((hcont.tendsto A_inf).comp hlim)
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hinv t ht).symm⟩))

private lemma hasDerivAt_unbalancedEnergy_flow {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ unbalancedEnergy (benergyFlow d A₀ s))
      (-‖gradBenergy (benergyFlow d A₀ t)‖ ^ 2) t := by
  refine (hasDerivAt_unbalancedEnergy_comp (hasDerivAt_benergyFlow d A₀ ht)).congr_deriv ?_
  rw [inner_neg_right, real_inner_self_eq_norm_sq]

private lemma exists_tendsto_benergyFlow {d : ℕ} (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    ∃ A_inf : Matrix (Fin d) (Fin d) ℂ,
      Filter.Tendsto (benergyFlow d A₀) Filter.atTop (𝓝 A_inf) := by
  set γ := benergyFlow d A₀
  have hcont_grad : Continuous (gradBenergy (d := d)) := (contDiff_gradBenergy d).continuous
  have hcont_flow : ContinuousOn γ (Set.Ici 0) := continuousOn_benergyFlow A₀
  by_cases hex0 : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ unbalancedEnergy (γ t₀) = 0
  · obtain ⟨t₀, ht₀, hB0⟩ := hex0
    have hconst : ∀ t ≥ t₀, γ t = γ t₀ := fun t ht ↦ by
      have hcont_intB : ContinuousOn (fun τ ↦ -‖gradBenergy (γ τ)‖ ^ 2) (Set.uIcc t₀ t) :=
        (hcont_grad.norm.pow 2).neg.continuousOn.comp
          (hcont_flow.mono fun τ hτ ↦ ht₀.trans ((Set.uIcc_of_le ht).symm ▸ hτ).1)
          (Set.mapsTo_univ _ _)
      have hderiv_B : ∀ τ ∈ Set.uIcc t₀ t,
          HasDerivAt (fun s ↦ unbalancedEnergy (γ s)) (-‖gradBenergy (γ τ)‖ ^ 2) τ := fun τ hτ ↦
        hasDerivAt_unbalancedEnergy_flow A₀ (ht₀.trans ((Set.uIcc_of_le ht).symm ▸ hτ).1)
      have hFTC_B := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_B
        hcont_intB.intervalIntegrable
      have hle0 : ∫ τ in t₀..t, (-‖gradBenergy (γ τ)‖ ^ 2) ≤ ∫ _τ in t₀..t, (0 : ℝ) :=
        intervalIntegral.integral_mono_on ht hcont_intB.intervalIntegrable
          intervalIntegrable_const fun τ _ ↦ neg_nonpos.mpr (sq_nonneg _)
      rw [intervalIntegral.integral_const, smul_zero, hFTC_B, hB0, sub_zero] at hle0
      have hgrad_zero : ∀ τ ∈ Set.uIcc t₀ t, -gradBenergy (γ τ) = 0 := fun τ hτ ↦ by
        rw [Set.uIcc_of_le ht] at hτ
        have hcont_sub : ContinuousOn (fun s ↦ -‖gradBenergy (γ s)‖ ^ 2) (Set.uIcc t₀ τ) :=
          (hcont_grad.norm.pow 2).neg.continuousOn.comp
            (hcont_flow.mono fun s hs ↦ ht₀.trans ((Set.uIcc_of_le hτ.1).symm ▸ hs).1)
            (Set.mapsTo_univ _ _)
        have hderiv_sub : ∀ s ∈ Set.uIcc t₀ τ,
            HasDerivAt (fun u ↦ unbalancedEnergy (γ u)) (-‖gradBenergy (γ s)‖ ^ 2) s := fun s hs ↦
          hasDerivAt_unbalancedEnergy_flow A₀ (ht₀.trans ((Set.uIcc_of_le hτ.1).symm ▸ hs).1)
        have hFTC_sub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_sub
          hcont_sub.intervalIntegrable
        have hle_sub : ∫ s in t₀..τ, (-‖gradBenergy (γ s)‖ ^ 2) ≤ ∫ _s in t₀..τ, (0 : ℝ) :=
          intervalIntegral.integral_mono_on hτ.1 hcont_sub.intervalIntegrable
            intervalIntegrable_const fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _)
        rw [intervalIntegral.integral_const, smul_zero, hFTC_sub, hB0, sub_zero] at hle_sub
        have hBτ0 : unbalancedEnergy (γ τ) = 0 :=
          le_antisymm hle_sub (unbalancedEnergy_nonneg _)
        rw [neg_eq_zero, criticalPoint_unbalancedEnergy_iff, mem_balancedMatrices_iff]
        exact hBτ0
      have hcont_v : ContinuousOn (fun τ ↦ -gradBenergy (γ τ)) (Set.uIcc t₀ t) :=
        hcont_grad.neg.continuousOn.comp
          (hcont_flow.mono fun τ hτ ↦ ht₀.trans ((Set.uIcc_of_le ht).symm ▸ hτ).1)
          (Set.mapsTo_univ _ _)
      have hderiv_γ : ∀ τ ∈ Set.uIcc t₀ t, HasDerivAt γ (-gradBenergy (γ τ)) τ := fun τ hτ ↦
        hasDerivAt_benergyFlow d A₀ (ht₀.trans ((Set.uIcc_of_le ht).symm ▸ hτ).1)
      have hFTC_γ := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_γ
        hcont_v.intervalIntegrable
      have hint0 : ∫ τ in t₀..t, (-gradBenergy (γ τ)) = 0 := by
        rw [intervalIntegral.integral_congr hgrad_zero, intervalIntegral.integral_zero]
      exact sub_eq_zero.mp (hFTC_γ.symm.trans hint0)
    exact ⟨γ t₀, tendsto_const_nhds.congr'
      (Filter.eventually_atTop.mpr ⟨t₀, fun t ht ↦ (hconst t ht).symm⟩)⟩
  · have hpos : ∀ t : ℝ, 0 ≤ t → 0 < unbalancedEnergy (γ t) := fun t ht ↦
      lt_of_le_of_ne (unbalancedEnergy_nonneg _) fun h0 ↦ hex0 ⟨t, ht, h0.symm⟩
    set c := benergyLojasiewiczConst d
    have hc : 0 < c := benergyLojasiewiczConst_pos d
    let Ψ : ℝ → ℝ := fun t ↦ (4 / c) * unbalancedEnergy (γ t) ^ (1 / 4 : ℝ)
    let Ψ' : ℝ → ℝ :=
      fun t ↦ -(1 / c) * unbalancedEnergy (γ t) ^ (-3 / 4 : ℝ) * ‖gradBenergy (γ t)‖ ^ 2
    have hΨ_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt Ψ (Ψ' t) t := fun t ht ↦ by
      have hf_pos := hpos t ht
      have hf_d := hasDerivAt_unbalancedEnergy_flow A₀ ht
      refine ((hf_d.rpow_const (Or.inl hf_pos.ne')).const_mul (4 / c)).congr_deriv ?_
      dsimp only [Ψ']
      rw [show (1 / 4 : ℝ) - 1 = -3 / 4 by norm_num]
      ring
    have hΨ'_cont : ContinuousOn Ψ' (Set.Ici 0) := by
      have hB_cont : ContinuousOn (fun t ↦ unbalancedEnergy (γ t)) (Set.Ici 0) :=
        (contDiff_unbalancedEnergy d).continuous.continuousOn.comp hcont_flow
          (Set.mapsTo_univ _ _)
      have hrpow_cont : ContinuousOn (fun t ↦ unbalancedEnergy (γ t) ^ (-3 / 4 : ℝ))
          (Set.Ici 0) :=
        hB_cont.rpow_const fun t ht ↦ Or.inl (hpos t ht).ne'
      exact (continuousOn_const.mul hrpow_cont).mul
        ((hcont_grad.norm.pow 2).continuousOn.comp hcont_flow (Set.mapsTo_univ _ _))
    have hgrad_le : ∀ t : ℝ, 0 ≤ t → ‖gradBenergy (γ t)‖ ≤ -Ψ' t := fun t ht ↦ by
      have hf_pos := hpos t ht
      have hloj := lojasiewicz_unbalancedEnergy (γ t)
      have hmul1 : (1 / c) * unbalancedEnergy (γ t) ^ (-3 / 4 : ℝ) *
          (c * unbalancedEnergy (γ t) ^ (3 / 4 : ℝ)) ≤
          (1 / c) * unbalancedEnergy (γ t) ^ (-3 / 4 : ℝ) * ‖gradBenergy (γ t)‖ :=
        mul_le_mul_of_nonneg_left hloj
          (mul_nonneg (one_div_nonneg.mpr hc.le) (Real.rpow_nonneg hf_pos.le _))
      have hcancel : (1 / c) * unbalancedEnergy (γ t) ^ (-3 / 4 : ℝ) *
          (c * unbalancedEnergy (γ t) ^ (3 / 4 : ℝ)) = 1 := by
        calc (1 / c) * unbalancedEnergy (γ t) ^ (-3 / 4 : ℝ) *
              (c * unbalancedEnergy (γ t) ^ (3 / 4 : ℝ))
            = ((1 / c) * c) *
                (unbalancedEnergy (γ t) ^ (-3 / 4 : ℝ) * unbalancedEnergy (γ t) ^ (3 / 4 : ℝ)) := by
              ring
          _ = 1 * 1 := by
              rw [one_div_mul_cancel hc.ne', ← Real.rpow_add hf_pos]
              norm_num
          _ = 1 := one_mul 1
      rw [hcancel] at hmul1
      have hmul2 := mul_le_mul_of_nonneg_right hmul1 (norm_nonneg (gradBenergy (γ t)))
      dsimp only [Ψ']
      linarith [show 1 * ‖gradBenergy (γ t)‖ = ‖gradBenergy (γ t)‖ from one_mul _,
        show (1 / c) * unbalancedEnergy (γ t) ^ (-3 / 4 : ℝ) * ‖gradBenergy (γ t)‖ *
          ‖gradBenergy (γ t)‖ =
          -(-(1 / c) * unbalancedEnergy (γ t) ^ (-3 / 4 : ℝ) * ‖gradBenergy (γ t)‖ ^ 2) by ring]
    have hdist_le : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ‖γ t - γ s‖ ≤ Ψ s - Ψ t := fun {s t} hs hst ↦ by
      have hsub_Ici : Set.uIcc s t ⊆ Set.Ici 0 := fun τ hτ ↦
        hs.trans ((Set.uIcc_of_le hst).symm ▸ hτ).1
      have hcont_v : ContinuousOn (fun τ ↦ -gradBenergy (γ τ)) (Set.uIcc s t) :=
        hcont_grad.neg.continuousOn.comp (hcont_flow.mono hsub_Ici) (Set.mapsTo_univ _ _)
      have hFTC_γ := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ hasDerivAt_benergyFlow d A₀ (hsub_Ici hτ)) hcont_v.intervalIntegrable
      have hcont_n : ContinuousOn (fun τ ↦ ‖gradBenergy (γ τ)‖) (Set.uIcc s t) :=
        hcont_grad.norm.continuousOn.comp (hcont_flow.mono hsub_Ici) (Set.mapsTo_univ _ _)
      have hcont_negΨ' : ContinuousOn (fun τ ↦ -Ψ' τ) (Set.uIcc s t) :=
        (hΨ'_cont.mono hsub_Ici).neg
      have hFTC_Ψ := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ (hΨ_deriv τ (hsub_Ici hτ)).neg) hcont_negΨ'.intervalIntegrable
      calc ‖γ t - γ s‖
          = ‖∫ τ in s..t, (-gradBenergy (γ τ))‖ := by rw [hFTC_γ]
        _ ≤ ∫ τ in s..t, ‖gradBenergy (γ τ)‖ :=
            intervalIntegral.norm_integral_le_of_norm_le hst
              (Filter.Eventually.of_forall fun τ _ ↦ by rw [norm_neg])
              hcont_n.intervalIntegrable
        _ ≤ ∫ τ in s..t, (-Ψ' τ) :=
            intervalIntegral.integral_mono_on hst hcont_n.intervalIntegrable
              hcont_negΨ'.intervalIntegrable fun τ hτ ↦ hgrad_le τ (hs.trans hτ.1)
        _ = -Ψ t - -Ψ s := hFTC_Ψ
        _ = Ψ s - Ψ t := by ring
    have hΨ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ Ψ t := fun t ht ↦
      mul_nonneg (div_nonneg (by norm_num) hc.le) (Real.rpow_nonneg (hpos t ht).le _)
    have hbdd : BddBelow (Ψ '' Set.Ici 0) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact hΨ_nonneg t ht
    have hne_set : (Ψ '' Set.Ici 0).Nonempty := ⟨Ψ 0, 0, le_refl 0, rfl⟩
    set L := sInf (Ψ '' Set.Ici 0)
    have hca : Cauchy (Filter.map γ Filter.atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨ inferInstance, fun ε hε ↦ ?_⟩
      have hexT : ∃ T : ℝ, 0 ≤ T ∧ Ψ T < L + ε / 2 := by
        by_contra hall
        push Not at hall
        have hleL : L + ε / 2 ≤ L := le_csInf hne_set (by
          rintro _ ⟨t, ht, rfl⟩
          exact hall t ht)
        linarith
      obtain ⟨T, hT0, hΨT⟩ := hexT
      refine ⟨γ '' Set.Ici T, Filter.image_mem_map (Filter.mem_atTop T), ?_⟩
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      have hbound : ∀ t : ℝ, T ≤ t → dist (γ t) (γ T) < ε / 2 := fun t ht ↦ by
        have hL_le : L ≤ Ψ t := csInf_le hbdd ⟨t, hT0.trans ht, rfl⟩
        rw [dist_eq_norm]
        linarith [hdist_le hT0 ht]
      calc dist (γ t₁) (γ t₂)
          ≤ dist (γ t₁) (γ T) + dist (γ t₂) (γ T) := dist_triangle_right (γ t₁) (γ t₂) (γ T)
        _ < ε / 2 + ε / 2 := add_lt_add (hbound t₁ ht₁) (hbound t₂ ht₂)
        _ = ε := add_halves ε
    exact cauchy_map_iff_exists_tendsto.mp hca

/-- For any $A_0 \in \mathbb{C}^{d \times d}$, $\lim_{t \to \infty} \Phi_{\mathrm{B}}(A_0, t) =
A_\infty$ exists, is balanced, has the same characteristic polynomial and all principal minors as
$A_0$, preserves zero entries, and preserves `IsRealMatrix` and `IsNonnegMatrix`. -/
theorem tendsto_benergyFlow (d : ℕ) (A₀ : Matrix (Fin d) (Fin d) ℂ) :
    ∃ A_inf : Matrix (Fin d) (Fin d) ℂ,
      Filter.Tendsto (benergyFlow d A₀) Filter.atTop (𝓝 A_inf) ∧
      A_inf ∈ balancedMatrices d ∧
      A_inf.charpoly = A₀.charpoly ∧
      (∀ {k : ℕ} (f : Fin k ↪ Fin d), (A_inf.submatrix f f).det = (A₀.submatrix f f).det) ∧
      (∀ s : Finset (Fin d),
        (A_inf.submatrix (Subtype.val : s → Fin d) Subtype.val).det =
          (A₀.submatrix (Subtype.val : s → Fin d) Subtype.val).det) ∧
      (∀ i j : Fin d, A₀ i j = 0 → A_inf i j = 0) ∧
      (IsRealMatrix A₀ → IsRealMatrix A_inf) ∧
      (IsNonnegMatrix A₀ → IsNonnegMatrix A_inf) := by
  obtain ⟨A_inf, hlim⟩ := exists_tendsto_benergyFlow A₀
  have hcont_grad : Continuous (gradBenergy (d := d)) := (contDiff_gradBenergy d).continuous
  have hcont_flow : ContinuousOn (benergyFlow d A₀) (Set.Ici 0) := continuousOn_benergyFlow A₀
  refine ⟨A_inf, hlim, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← criticalPoint_unbalancedEnergy_iff]
    by_contra hgrad_ne
    set ε := ‖gradBenergy A_inf‖ / 2
    have hε : 0 < ε := half_pos (norm_pos_iff.mpr hgrad_ne)
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
      (((hcont_grad.norm.tendsto A_inf).comp hlim).eventually
        (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hgrad_ne))))
    set T := max T₀ 0
    let N : ℝ := (unbalancedEnergy (benergyFlow d A₀ T) + 1) / ε ^ 2
    have hN_pos : 0 < N := div_pos
      (add_pos_of_nonneg_of_pos (unbalancedEnergy_nonneg _) zero_lt_one) (sq_pos_of_pos hε)
    have hderiv_B : ∀ τ ∈ Set.uIcc T (T + N),
        HasDerivAt (fun s ↦ unbalancedEnergy (benergyFlow d A₀ s))
          (-‖gradBenergy (benergyFlow d A₀ τ)‖ ^ 2) τ := fun τ hτ ↦ by
      rw [Set.uIcc_of_le (by linarith : T ≤ T + N)] at hτ
      exact hasDerivAt_unbalancedEnergy_flow A₀ ((le_max_right T₀ 0).trans hτ.1)
    have hcont_int : ContinuousOn (fun τ ↦ -‖gradBenergy (benergyFlow d A₀ τ)‖ ^ 2)
        (Set.uIcc T (T + N)) :=
      (hcont_grad.norm.pow 2).neg.continuousOn.comp
        (hcont_flow.mono fun τ hτ ↦ by
          rw [Set.uIcc_of_le (by linarith : T ≤ T + N)] at hτ
          exact (le_max_right T₀ 0).trans hτ.1)
        (Set.mapsTo_univ _ _)
    have hFTC :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_B hcont_int.intervalIntegrable
    have hbound : ∫ τ in T..(T + N), (-‖gradBenergy (benergyFlow d A₀ τ)‖ ^ 2) ≤
        ∫ _τ in T..(T + N), (-ε ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith) hcont_int.intervalIntegrable
        intervalIntegrable_const fun τ hτ ↦ ?_
      have hgeε : ε ≤ ‖gradBenergy (benergyFlow d A₀ τ)‖ :=
        (hT₀ τ ((le_max_left _ _).trans hτ.1)).le
      linarith [sq_le_sq' (by linarith) hgeε]
    rw [intervalIntegral.integral_const, smul_eq_mul, show T + N - T = N by ring, hFTC] at hbound
    have hN_mul : N * (-ε ^ 2) = -(unbalancedEnergy (benergyFlow d A₀ T) + 1) := by
      dsimp [N]
      field_simp [hε.ne']
    linarith [unbalancedEnergy_nonneg (benergyFlow d A₀ (T + N))]
  · refine Polynomial.funext fun z ↦ lim_const_of_continuous hlim
      (fun A ↦ A.charpoly.eval z) ?_ (fun t ht ↦ by rw [benergyFlow_charpoly d A₀ ht])
    simp_rw [Matrix.eval_charpoly]
    exact Continuous.matrix_det (continuous_const.sub
      (continuous_matrix fun i j ↦ (entryCLM i j).continuous))
  · exact fun f ↦ lim_const_of_continuous hlim (fun A ↦ (A.submatrix f f).det)
      (Continuous.matrix_det (continuous_matrix fun i j ↦ (entryCLM (f i) (f j)).continuous))
      (fun t ht ↦ benergyFlow_principalMinor_emb d A₀ ht f)
  · exact fun s ↦ lim_const_of_continuous hlim
      (fun A ↦ (A.submatrix (Subtype.val : s → Fin d) Subtype.val).det)
      (Continuous.matrix_det (continuous_matrix fun i j ↦ (entryCLM i.1 j.1).continuous))
      (fun t ht ↦ benergyFlow_principalMinor_finset d A₀ ht s)
  · exact fun i j h0 ↦ (lim_const_of_continuous hlim (fun A ↦ A i j) (entryCLM i j).continuous
      (fun t ht ↦ (benergyFlow_eq_zero_of_eq_zero h0 ht).trans h0.symm)).trans h0
  · exact fun hreal i j ↦ (lim_const_of_continuous hlim (fun A ↦ (A i j).im)
      (Complex.continuous_im.comp (entryCLM i j).continuous)
      (fun t ht ↦ (benergyFlow_isRealMatrix hreal ht i j).trans (hreal i j).symm)).trans
      (hreal i j)
  · intro hnn i j
    refine ⟨(lim_const_of_continuous hlim (fun A ↦ (A i j).im)
      (Complex.continuous_im.comp (entryCLM i j).continuous)
      (fun t ht ↦ ((benergyFlow_isNonnegMatrix hnn ht i j).1).trans (hnn i j).1.symm)).trans
      (hnn i j).1, ?_⟩
    exact ge_of_tendsto (((Complex.continuous_re.comp (entryCLM i j).continuous).tendsto
      A_inf).comp hlim)
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (benergyFlow_isNonnegMatrix hnn ht i j).2⟩)

private lemma real_nonneg_balanced_zero_of_trace_pow_zero {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (hnn : ∀ i j, 0 ≤ R i j)
    (hbal : ∀ i, (∑ j : Fin d, R i j ^ 2) = ∑ j : Fin d, R j i ^ 2)
    (htr : ∀ k : ℕ, 1 ≤ k → (R ^ k).trace = 0) : R = 0 := by
  have hpow_nn : ∀ (k : ℕ) (i j : Fin d), 0 ≤ (R ^ k) i j := fun k ↦ by
    induction k with
    | zero =>
      intro i j
      by_cases h : i = j <;> simp [h]
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ih i x) (hnn x j)
  by_contra hR_ne
  obtain ⟨u, v, huv⟩ : ∃ u v : Fin d, 0 < R u v := by
    by_contra hnone
    push Not at hnone
    exact hR_ne (Matrix.ext fun u v ↦ le_antisymm (hnone u v) (hnn u v))
  have hstep : ∀ x : Fin d, (∃ w : Fin d, 0 < R w x) → ∃ y : Fin d, 0 < R x y := by
    rintro x ⟨w, hwx⟩
    have hsum_pos : 0 < ∑ y : Fin d, R x y ^ 2 := by
      rw [hbal x]
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨w, Finset.mem_univ _, sq_pos_of_pos hwx⟩
    by_contra hnone
    push Not at hnone
    have hsum0 : ∑ y : Fin d, R x y ^ 2 = 0 := Finset.sum_eq_zero fun y _ ↦ by
      rw [le_antisymm (hnone y) (hnn x y)]
      simp
    linarith
  let next : {p : Fin d // ∃ w : Fin d, 0 < R w p} →
      {p : Fin d // ∃ w : Fin d, 0 < R w p} := fun p ↦
    ⟨Classical.choose (hstep p.1 p.2), p.1, Classical.choose_spec (hstep p.1 p.2)⟩
  let walk : ℕ → {p : Fin d // ∃ w : Fin d, 0 < R w p} := fun n ↦
    Nat.iterate next n ⟨v, u, huv⟩
  have hwalk_pos : ∀ n : ℕ, 0 < R (walk n).1 (walk (n + 1)).1 := fun n ↦ by
    simp only [walk, Function.iterate_succ_apply']
    exact Classical.choose_spec (hstep (next^[n] ⟨v, u, huv⟩).1 (next^[n] ⟨v, u, huv⟩).2)
  have hwalk_pow : ∀ (m s : ℕ), 0 < (R ^ (m + 1)) (walk s).1 (walk (s + m + 1)).1 := fun m ↦ by
    induction m with
    | zero =>
      intro s
      simpa using hwalk_pos s
    | succ m ih =>
      intro s
      rw [pow_succ, Matrix.mul_apply]
      have h1 := ih s
      have h2 : 0 < R (walk (s + m + 1)).1 (walk (s + (m + 1) + 1)).1 := by
        simpa [Nat.add_assoc] using hwalk_pos (s + m + 1)
      exact Finset.sum_pos' (fun _ _ ↦ mul_nonneg (hpow_nn _ _ _) (hnn _ _))
        ⟨(walk (s + m + 1)).1, Finset.mem_univ _, mul_pos h1 h2⟩
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun m : Fin (d + 1) ↦ (walk m.1).1) (by simp)
  have hcycle (p q : Fin (d + 1)) (hpq : p.1 < q.1) (hpq_eq : (walk p.1).1 = (walk q.1).1) :
      False := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hpq).ne'
    have hdiag_pos : 0 < (R ^ (q.1 - p.1)) (walk p.1).1 (walk p.1).1 := by
      rw [hm, Nat.succ_eq_add_one]
      have h := hwalk_pow m p.1
      rwa [show p.1 + m + 1 = q.1 by omega, ← hpq_eq] at h
    have htr_pos : 0 < (R ^ (q.1 - p.1)).trace :=
      Finset.sum_pos' (fun x _ ↦ hpow_nn (q.1 - p.1) x x)
        ⟨(walk p.1).1, Finset.mem_univ _, hdiag_pos⟩
    linarith [htr (q.1 - p.1) (Nat.sub_pos_of_lt hpq)]
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · exact hcycle a b hlt hab_eq
  · exact hab_ne (Fin.ext heq)
  · exact hcycle b a hgt hab_eq.symm

/-- Weighted DAG convergence: if $A_0$ has real nonnegative entries (`IsNonnegMatrix A₀`) and is
nilpotent (`IsNilpotent A₀`), then `benergyFlow d A₀ t` converges to $0$ as $t \to \infty$. -/
theorem benergyFlow_nilpotent_nonneg_tendsto_zero {d : ℕ} {A₀ : Matrix (Fin d) (Fin d) ℂ}
    (hnn : IsNonnegMatrix A₀) (hnil : IsNilpotent A₀) :
    Filter.Tendsto (benergyFlow d A₀) Filter.atTop (𝓝 0) := by
  obtain ⟨A_inf, hlim, hbal, hchar, -, -, -, -, hnn_inf⟩ := tendsto_benergyFlow d A₀
  have hnil_inf : IsNilpotent A_inf := by
    rw [isNilpotent_iff_charpoly_eq_X_pow, hchar, ← isNilpotent_iff_charpoly_eq_X_pow]
    exact hnil
  have htr_zero : ∀ k : ℕ, 1 ≤ k → (A_inf ^ k).trace = 0 := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp [Matrix.trace]
    · obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A_inf
      rw [Matrix.trace_pow_eq_sum_diag_pow_of_mem_unitaryGroup_isUpperTriangular hU hT k]
      have hroots := Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT
      have hcharX : A_inf.charpoly = Polynomial.X ^ d :=
        (isNilpotent_iff_charpoly_eq_X_pow A_inf).mp hnil_inf
      rw [hcharX, Polynomial.roots_X_pow, Multiset.nsmul_singleton] at hroots
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hmem : (star U * A_inf * U) i i ∈ Multiset.replicate d (0 : ℂ) := by
        rw [hroots]
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rw [(Multiset.mem_replicate.mp hmem).2, zero_pow (by omega)]
  have hnn_inf' := hnn_inf hnn
  let R : Matrix (Fin d) (Fin d) ℝ := A_inf.map Complex.re
  have hR_eq : realToComplexMatrix d R = A_inf := by
    ext i j
    exact Complex.ext rfl (hnn_inf' i j).1.symm
  have hR_tr : ∀ k : ℕ, 1 ≤ k → (R ^ k).trace = 0 := fun k hk ↦ by
    have hc := htr_zero k hk
    rw [← hR_eq, ← realToComplexMatrix_pow] at hc
    have htr : (realToComplexMatrix d (R ^ k)).trace = (((R ^ k).trace : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, realToComplexMatrix_apply, Complex.ofReal_sum]
    rw [htr] at hc
    exact Complex.ofReal_injective hc
  have hR_bal : ∀ i : Fin d, (∑ j : Fin d, R i j ^ 2) = ∑ j : Fin d, R j i ^ 2 := fun i ↦ by
    have hi := mem_balancedMatrices_iff_forall.mp hbal i
    have heq (x y : Fin d) : ‖A_inf x y‖ ^ 2 = R x y ^ 2 := by
      rw [← hR_eq, realToComplexMatrix_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [heq] at hi
    exact hi
  have hR0 : R = 0 :=
    real_nonneg_balanced_zero_of_trace_pow_zero R (fun i j ↦ (hnn_inf' i j).2) hR_bal hR_tr
  have hA0 : A_inf = 0 := by
    rw [← hR_eq, hR0, map_zero]
  rwa [hA0] at hlim

end TendstoFlow

end Papers.arxiv_2405_06190

end
