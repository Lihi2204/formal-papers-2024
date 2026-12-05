module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Prediction of
   Multivalued Functions from Point Samples", arXiv:2412.09894,
   https://arxiv.org/abs/2412.09894. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2412_09894.DependentRecovery

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Optimal Recovery in Spaces of Continuous Functions and Truncated SDP Certificates

This module formalizes optimal recovery for nonnegative continuous functions on compact metric
spaces (`CorCNonneg`), the point-sampling optimal prediction theorem on simplex-constrained
continuous functions (`ThmIntroCont`), and a-posteriori near-optimality and monotonicity
certificates for truncated cosine-moment Toeplitz semidefinite relaxations from Simon Foucart,
*Optimal Prediction of Multivalued Functions from Point Samples* (`arXiv:2412.09894`, v1), under
standard Lean axioms.

## Main declarations

- `nonnegContinuousCone`, `convex_nonnegContinuousCone`, `smul_mem_nonnegContinuousCone`,
  `one_mem_interior_nonnegContinuousCone`, `mem_strongDualCone_nonnegContinuousCone_iff`:
  cone of nonnegative functions in $C(\mathcal{X}, \mathbb{R})$, nonempty interior via the
  constant function $1$, and Riesz–Markov identification of its dual cone with $B_+(\mathcal{X})$.
- `continuousNonnegProgramFeasible`,
  `continuousNonnegProgramFeasible_iff_intersectionProgramFeasible`, `corCNonneg`:
  measure-valued convex optimization program and optimal recovery theorem (`CorCNonneg`) for
  approximability sets intersected with the nonnegative continuous cone.
- `continuousEvalCLM`, `signedRieszMarkovEquiv_continuousEvalCLM`,
  `continuousIntroProgramFeasible`,
  `continuousIntroProgramFeasible_iff_continuousNonnegProgramFeasible`, `thmIntroCont`:
  point-evaluation functionals, Dirac measure correspondence, and optimal prediction of
  simplex-constrained multivalued continuous functions from point samples (`ThmIntroCont`).
- `isNearOptimalRecovery_of_lower_upper_cert`, `cosineMomentSeq`, `truncToeplitz`,
  `truncToeplitz_posSemidef_of_nonneg`, `truncToeplitz_mono`: a-posteriori near-optimality
  certificate from lower and upper bounds and positive-semidefiniteness / truncation monotonicity
  of cosine-moment Toeplitz matrices.

## Source correspondence

Corresponds to `main.tex`:
- Introduction Theorem `ThmIntroCont` (lines 446–475): `continuousEvalCLM`,
  `continuousIntroProgramFeasible`, `thmIntroCont`.
- Subsection `SubSecCX`, Corollary `CorCNonneg` (lines 1350–1386): `nonnegContinuousCone`,
  `mem_strongDualCone_nonnegContinuousCone_iff`, `continuousNonnegProgramFeasible`, `corCNonneg`.
- Subsection `SubSecCX`, Equation `SDPInf` and truncated SDP hierarchy (lines 1389–1474):
  `cosineMomentSeq`, `truncToeplitz`, `truncToeplitz_posSemidef_of_nonneg`, `truncToeplitz_mono`,
  `isNearOptimalRecovery_of_lower_upper_cert`.
-/

public section

open Module Set Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2412_09894

/-! ### Internal helpers -/

private theorem ereal_coe_add_sum_ite_le_coe_iff {N : ℕ} (r₀ rhs : ℝ)
    (P : Fin N → Prop) [DecidablePred P] (a : Fin N → ℝ) :
    ((r₀ : EReal) + ∑ n, if P n then (a n : EReal) else ⊤) ≤ (rhs : EReal) ↔
      (∀ n, P n) ∧ r₀ + ∑ n, a n ≤ rhs := by
  have hconv : (∀ n, P n) → ((r₀ : EReal) + ∑ n, if P n then (a n : EReal) else ⊤) =
      ((r₀ + ∑ n, a n : ℝ) : EReal) := fun hP ↦ by
    have hite : ∀ n, (if P n then (a n : EReal) else ⊤) = (a n : EReal) :=
      fun n ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hP n) h
    rw [Finset.sum_congr rfl fun n _ ↦ hite n, ← EReal.coe_finsetSum, ← EReal.coe_add]
  refine ⟨fun hle ↦ ?_, fun ⟨hP, hsum⟩ ↦ (hconv hP).symm ▸ EReal.coe_le_coe_iff.2 hsum⟩
  have hP : ∀ n, P n := fun n₀ ↦ by
    by_contra hnot
    have hsum_ne_bot : ∀ s : Finset (Fin N), (∑ y ∈ s, if P y then (a y : EReal) else ⊤) ≠ ⊥ := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx]
        by_cases hPx : P x
        · simp [hPx, ih]
        · simp [hPx, ih]
    have hterm_top : (if P n₀ then (a n₀ : EReal) else ⊤) = ⊤ :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    have hsum_top : (∑ n, if P n then (a n : EReal) else ⊤) = ⊤ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n₀), hterm_top]
      exact EReal.top_add_of_ne_bot (hsum_ne_bot _)
    rw [hsum_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot r₀), top_le_iff] at hle
    exact EReal.coe_ne_top rhs hle
  refine ⟨hP, EReal.coe_le_coe_iff.1 ?_⟩
  rwa [hconv hP] at hle

/-! ### 1. Nonnegative Continuous Cone and Riesz–Markov Dual Cone -/

/-- Cone $\mathcal{C} = \{f \in C(\mathcal{X}, \mathbb{R}) : f \ge 0\}$ of nonnegative continuous
functions. -/
def nonnegContinuousCone (X : Type*) [TopologicalSpace X] : Set C(X, ℝ) :=
  {f : C(X, ℝ) | 0 ≤ f}

/-- Defining formula for `nonnegContinuousCone`. -/
theorem nonnegContinuousCone_def (X : Type*) [TopologicalSpace X] :
    nonnegContinuousCone X = {f : C(X, ℝ) | 0 ≤ f} := by
  rw [nonnegContinuousCone]

/-- Membership characterization for `nonnegContinuousCone`. -/
@[simp, grind =]
theorem mem_nonnegContinuousCone_iff {X : Type*} [TopologicalSpace X] {f : C(X, ℝ)} :
    f ∈ nonnegContinuousCone X ↔ 0 ≤ f := by
  rw [nonnegContinuousCone_def]; rfl

/-- `nonnegContinuousCone X` is convex. -/
theorem convex_nonnegContinuousCone (X : Type*) [TopologicalSpace X] :
    Convex ℝ (nonnegContinuousCone X) := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb _
  rw [mem_nonnegContinuousCone_iff] at hf₁ hf₂ ⊢
  intro x
  change 0 ≤ a * f₁ x + b * f₂ x
  exact add_nonneg (mul_nonneg ha (hf₁ x)) (mul_nonneg hb (hf₂ x))

/-- `nonnegContinuousCone X` is closed under positive scalar multiplication. -/
theorem smul_mem_nonnegContinuousCone {X : Type*} [TopologicalSpace X] {t : ℝ} (ht : 0 < t)
    {f : C(X, ℝ)} (hf : f ∈ nonnegContinuousCone X) :
    t • f ∈ nonnegContinuousCone X := by
  rw [mem_nonnegContinuousCone_iff] at hf ⊢
  intro x
  exact mul_nonneg ht.le (hf x)

/-- The constant function `1` lies in the topological interior of `nonnegContinuousCone X` on any
compact space `X`. -/
theorem one_mem_interior_nonnegContinuousCone (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    (1 : C(X, ℝ)) ∈ interior (nonnegContinuousCone X) := by
  refine interior_maximal (fun f hf ↦ mem_nonnegContinuousCone_iff.mpr fun x ↦ ?_)
    Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
  rw [Metric.mem_ball, dist_eq_norm] at hf
  have hpt : |f x - 1| < 1 := by
    have hle := ContinuousMap.norm_coe_le_norm (f - 1) x
    rw [ContinuousMap.sub_apply, ContinuousMap.one_apply, Real.norm_eq_abs] at hle
    exact hle.trans_lt hf
  change 0 ≤ f x
  linarith [(abs_lt.mp hpt).1]

/-- Under the compact signed Riesz–Markov–Kakutani equivalence, the continuous dual cone of
`nonnegContinuousCone X` is identified with the nonnegative Radon measures $0 \le \mu$. -/
theorem mem_strongDualCone_nonnegContinuousCone_iff {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (φ : StrongDual ℝ C(X, ℝ)) :
    φ ∈ strongDualCone (nonnegContinuousCone X) ↔ 0 ≤ signedRieszMarkovEquiv φ := by
  rw [mem_strongDualCone_iff, signedRieszMarkovEquiv_nonneg_iff]
  simp only [mem_nonnegContinuousCone_iff]

/-! ### 2. Measure-Valued Dual Program on $C(\mathcal{X}, \mathbb{R})$ (`CorCNonneg`) -/

/-- Measure-valued dual feasibility for the $j$-th coordinate convex program (`CorCNonneg`) over
approximability sets intersected with the cone of nonnegative continuous functions on a compact
metric space $\mathcal{X}$. -/
def continuousNonnegProgramFeasible {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {M N L : ℕ}
    (V : Fin N → Submodule ℝ C(X, ℝ)) (ε : Fin N → ℝ)
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → C(X, ℝ))
    (lam : Fin M → StrongDual ℝ C(X, ℝ)) (γ : Fin N → StrongDual ℝ C(X, ℝ)) (j : Fin N)
    (μ_pos μ_neg : Fin L → RadonSignedMeasure X)
    (ν_pos ν_neg : Fin N → RadonSignedMeasure X)
    (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ) : Prop :=
  ((∑ ℓ, (μ_pos ℓ).toContinuousMapDual (b ℓ)) + ∑ n, ε n * ‖ν_pos n‖ ≤ e + d) ∧
  (∀ n, ∀ v ∈ V n, (ν_pos n).toContinuousMapDual v = 0) ∧
  (∀ n, 0 ≤ ν_pos n - ((if j = n then signedRieszMarkovEquiv (γ j) else 0) -
    ∑ m, c m n • signedRieszMarkovEquiv (lam m) - ∑ ℓ, A ℓ n • μ_pos ℓ)) ∧
  (-(∑ ℓ, (μ_neg ℓ).toContinuousMapDual (b ℓ)) + ∑ n, ε n * ‖ν_neg n‖ ≤ e - d) ∧
  (∀ n, ∀ v ∈ V n, (ν_neg n).toContinuousMapDual v = 0) ∧
  (∀ n, 0 ≤ ν_neg n + ((if j = n then signedRieszMarkovEquiv (γ j) else 0) -
    ∑ m, c m n • signedRieszMarkovEquiv (lam m) - ∑ ℓ, A ℓ n • μ_neg ℓ))

/-- Defining formula for `continuousNonnegProgramFeasible`. -/
theorem continuousNonnegProgramFeasible_def {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {M N L : ℕ}
    (V : Fin N → Submodule ℝ C(X, ℝ)) (ε : Fin N → ℝ)
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → C(X, ℝ))
    (lam : Fin M → StrongDual ℝ C(X, ℝ)) (γ : Fin N → StrongDual ℝ C(X, ℝ)) (j : Fin N)
    (μ_pos μ_neg : Fin L → RadonSignedMeasure X)
    (ν_pos ν_neg : Fin N → RadonSignedMeasure X)
    (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ) :
    continuousNonnegProgramFeasible V ε A b lam γ j μ_pos μ_neg ν_pos ν_neg c d e =
      (((∑ ℓ, (μ_pos ℓ).toContinuousMapDual (b ℓ)) + ∑ n, ε n * ‖ν_pos n‖ ≤ e + d) ∧
        (∀ n, ∀ v ∈ V n, (ν_pos n).toContinuousMapDual v = 0) ∧
        (∀ n, 0 ≤ ν_pos n - ((if j = n then signedRieszMarkovEquiv (γ j) else 0) -
          ∑ m, c m n • signedRieszMarkovEquiv (lam m) - ∑ ℓ, A ℓ n • μ_pos ℓ)) ∧
        (-(∑ ℓ, (μ_neg ℓ).toContinuousMapDual (b ℓ)) + ∑ n, ε n * ‖ν_neg n‖ ≤ e - d) ∧
        (∀ n, ∀ v ∈ V n, (ν_neg n).toContinuousMapDual v = 0) ∧
        (∀ n, 0 ≤ ν_neg n + ((if j = n then signedRieszMarkovEquiv (γ j) else 0) -
          ∑ m, c m n • signedRieszMarkovEquiv (lam m) - ∑ ℓ, A ℓ n • μ_neg ℓ))) := by
  rw [continuousNonnegProgramFeasible]

/-- Unfolding characterization of `continuousNonnegProgramFeasible`. -/
@[simp, grind =]
theorem continuousNonnegProgramFeasible_iff {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {M N L : ℕ}
    {V : Fin N → Submodule ℝ C(X, ℝ)} {ε : Fin N → ℝ}
    {A : Matrix (Fin L) (Fin N) ℝ} {b : Fin L → C(X, ℝ)}
    {lam : Fin M → StrongDual ℝ C(X, ℝ)} {γ : Fin N → StrongDual ℝ C(X, ℝ)} {j : Fin N}
    {μ_pos μ_neg : Fin L → RadonSignedMeasure X}
    {ν_pos ν_neg : Fin N → RadonSignedMeasure X}
    {c : Matrix (Fin M) (Fin N) ℝ} {d e : ℝ} :
    continuousNonnegProgramFeasible V ε A b lam γ j μ_pos μ_neg ν_pos ν_neg c d e ↔
      ((∑ ℓ, (μ_pos ℓ).toContinuousMapDual (b ℓ)) + ∑ n, ε n * ‖ν_pos n‖ ≤ e + d) ∧
      (∀ n, ∀ v ∈ V n, (ν_pos n).toContinuousMapDual v = 0) ∧
      (∀ n, 0 ≤ ν_pos n - ((if j = n then signedRieszMarkovEquiv (γ j) else 0) -
        ∑ m, c m n • signedRieszMarkovEquiv (lam m) - ∑ ℓ, A ℓ n • μ_pos ℓ)) ∧
      (-(∑ ℓ, (μ_neg ℓ).toContinuousMapDual (b ℓ)) + ∑ n, ε n * ‖ν_neg n‖ ≤ e - d) ∧
      (∀ n, ∀ v ∈ V n, (ν_neg n).toContinuousMapDual v = 0) ∧
      (∀ n, 0 ≤ ν_neg n + ((if j = n then signedRieszMarkovEquiv (γ j) else 0) -
        ∑ m, c m n • signedRieszMarkovEquiv (lam m) - ∑ ℓ, A ℓ n • μ_neg ℓ)) := by
  rw [continuousNonnegProgramFeasible_def]

/-- Exact equivalence between `continuousNonnegProgramFeasible` on Radon signed measures and
`intersectionProgramFeasible` on `epsApproxSet (V n) (ε n)` and `nonnegContinuousCone X` under
`signedRieszMarkovEquiv`. -/
theorem continuousNonnegProgramFeasible_iff_intersectionProgramFeasible {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {M N L : ℕ}
    {V : Fin N → Submodule ℝ C(X, ℝ)} {ε : Fin N → ℝ} (hε : ∀ n, 0 ≤ ε n)
    {A : Matrix (Fin L) (Fin N) ℝ} {b : Fin L → C(X, ℝ)}
    {lam : Fin M → StrongDual ℝ C(X, ℝ)} {γ : Fin N → StrongDual ℝ C(X, ℝ)} {j : Fin N}
    {μ_pos μ_neg : Fin L → RadonSignedMeasure X}
    {ν_pos ν_neg : Fin N → RadonSignedMeasure X}
    {c : Matrix (Fin M) (Fin N) ℝ} {d e : ℝ} :
    continuousNonnegProgramFeasible V ε A b lam γ j μ_pos μ_neg ν_pos ν_neg c d e ↔
      intersectionProgramFeasible
        (fun n ↦ epsApproxSet (V n) (ε n)) (fun _ ↦ nonnegContinuousCone X) A b lam γ j
        (fun ℓ ↦ signedRieszMarkovEquiv.symm (μ_pos ℓ))
        (fun ℓ ↦ signedRieszMarkovEquiv.symm (μ_neg ℓ))
        (fun n ↦ signedRieszMarkovEquiv.symm (ν_pos n))
        (fun n ↦ signedRieszMarkovEquiv.symm (ν_neg n)) c d e := by
  classical
  have hnorm_pos : ∀ n, ‖(signedRieszMarkovEquiv (K := X)).symm (ν_pos n)‖ = ‖ν_pos n‖ :=
    fun n ↦ (signedRieszMarkovEquiv (K := X)).symm.norm_map (ν_pos n)
  have hnorm_neg : ∀ n, ‖(signedRieszMarkovEquiv (K := X)).symm (ν_neg n)‖ = ‖ν_neg n‖ :=
    fun n ↦ (signedRieszMarkovEquiv (K := X)).symm.norm_map (ν_neg n)
  have hpos_sup :
      (((∑ ℓ, signedRieszMarkovEquiv.symm (μ_pos ℓ) (b ℓ) : ℝ) : EReal) +
        ∑ n, supportFun (epsApproxSet (V n) (ε n))
          (signedRieszMarkovEquiv.symm (ν_pos n)).toLinearMap ≤ ((e + d : ℝ) : EReal)) ↔
      (∀ n, ∀ v ∈ V n, (ν_pos n).toContinuousMapDual v = 0) ∧
        (∑ ℓ, (μ_pos ℓ).toContinuousMapDual (b ℓ)) + ∑ n, ε n * ‖ν_pos n‖ ≤ e + d := by
    simp_rw [supportFun_epsApproxSet (V _) (hε _), hnorm_pos, signedRieszMarkovEquiv_symm_apply]
    exact ereal_coe_add_sum_ite_le_coe_iff _ _ _ _
  have hneg_sup :
      (((-∑ ℓ, signedRieszMarkovEquiv.symm (μ_neg ℓ) (b ℓ) : ℝ) : EReal) +
        ∑ n, supportFun (epsApproxSet (V n) (ε n))
          (signedRieszMarkovEquiv.symm (ν_neg n)).toLinearMap ≤ ((e - d : ℝ) : EReal)) ↔
      (∀ n, ∀ v ∈ V n, (ν_neg n).toContinuousMapDual v = 0) ∧
        -(∑ ℓ, (μ_neg ℓ).toContinuousMapDual (b ℓ)) + ∑ n, ε n * ‖ν_neg n‖ ≤ e - d := by
    simp_rw [supportFun_epsApproxSet (V _) (hε _), hnorm_neg, signedRieszMarkovEquiv_symm_apply]
    exact ereal_coe_add_sum_ite_le_coe_iff _ _ _ _
  have hcone_pos : ∀ n,
      (signedRieszMarkovEquiv.symm (ν_pos n) -
        ((if j = n then γ j else 0) - ∑ m, c m n • lam m -
          ∑ ℓ, A ℓ n • signedRieszMarkovEquiv.symm (μ_pos ℓ)) ∈
        strongDualCone (nonnegContinuousCone X)) ↔
      0 ≤ ν_pos n - ((if j = n then signedRieszMarkovEquiv (γ j) else 0) -
        ∑ m, c m n • signedRieszMarkovEquiv (lam m) - ∑ ℓ, A ℓ n • μ_pos ℓ) := fun n ↦ by
    rw [mem_strongDualCone_nonnegContinuousCone_iff]
    simp only [map_sub, apply_ite, map_zero, map_sum, map_smul,
      LinearIsometryEquiv.apply_symm_apply]
  have hcone_neg : ∀ n,
      (signedRieszMarkovEquiv.symm (ν_neg n) +
        ((if j = n then γ j else 0) - ∑ m, c m n • lam m -
          ∑ ℓ, A ℓ n • signedRieszMarkovEquiv.symm (μ_neg ℓ)) ∈
        strongDualCone (nonnegContinuousCone X)) ↔
      0 ≤ ν_neg n + ((if j = n then signedRieszMarkovEquiv (γ j) else 0) -
        ∑ m, c m n • signedRieszMarkovEquiv (lam m) - ∑ ℓ, A ℓ n • μ_neg ℓ) := fun n ↦ by
    rw [mem_strongDualCone_nonnegContinuousCone_iff]
    simp only [map_add, map_sub, apply_ite, map_zero, map_sum, map_smul,
      LinearIsometryEquiv.apply_symm_apply]
  rw [continuousNonnegProgramFeasible_iff, intersectionProgramFeasible_iff,
    hpos_sup, hneg_sup, forall_congr' hcone_pos, forall_congr' hcone_neg]
  tauto

/-- Optimal recovery for nonnegative continuous functions on a compact metric space
(`CorCNonneg`): under joint interior Slater qualification, coordinatewise measure-valued
minimizers of `continuousNonnegProgramFeasible` yield an $\ell_\infty$-optimal affine recovery
map over $\boldsymbol{\mathcal{K}}^{\mathrm{dep}}$ with model sets
$\mathcal{K}_n = \{f \in C(\mathcal{X}, \mathbb{R}) : \mathrm{dist}(f, V_n) \le \varepsilon_n,\,
f \ge 0\}$. -/
theorem corCNonneg {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {M N L : ℕ}
    (V : Fin N → Submodule ℝ C(X, ℝ)) (ε : Fin N → ℝ)
    (A : Matrix (Fin L) (Fin N) ℝ) (b : Fin L → C(X, ℝ))
    (lam : Fin M → StrongDual ℝ C(X, ℝ)) (γ : Fin N → StrongDual ℝ C(X, ℝ))
    (hSlater : ∃ f₀ : Fin N → C(X, ℝ),
      (∀ n, Metric.infDist (f₀ n) (V n : Set C(X, ℝ)) < ε n ∧
        f₀ n ∈ interior (nonnegContinuousCone X)) ∧
      ∀ ℓ, ∑ n, A ℓ n • f₀ n = b ℓ)
    (μ_pos μ_neg : Fin N → Fin L → RadonSignedMeasure X)
    (ν_pos ν_neg : Fin N → Fin N → RadonSignedMeasure X)
    (c : Fin N → Matrix (Fin M) (Fin N) ℝ) (d e : Fin N → ℝ)
    (hfeas : ∀ j, continuousNonnegProgramFeasible V ε A b lam γ j
      (μ_pos j) (μ_neg j) (ν_pos j) (ν_neg j) (c j) (d j) (e j))
    (hmin : ∀ (j : Fin N) (μ_pos' μ_neg' : Fin L → RadonSignedMeasure X)
      (ν_pos' ν_neg' : Fin N → RadonSignedMeasure X) (c' : Matrix (Fin M) (Fin N) ℝ) (d' e' : ℝ),
      continuousNonnegProgramFeasible V ε A b lam γ j μ_pos' μ_neg' ν_pos' ν_neg' c' d' e' →
        e j ≤ e') :
    IsOptimalRecovery
        (depModelSet (fun n ↦ epsApproxSet (V n) (ε n) ∩ nonnegContinuousCone X) A b)
        (multiObsMap (fun m ↦ (lam m).toLinearMap))
        (multiQoI ⊤ (fun n ↦ (γ n).toLinearMap)) (affineRecoveryMap ⊤ c d) ∧
      gwce (depModelSet (fun n ↦ epsApproxSet (V n) (ε n) ∩ nonnegContinuousCone X) A b)
          (multiObsMap (fun m ↦ (lam m).toLinearMap))
          (multiQoI ⊤ (fun n ↦ (γ n).toLinearMap)) (affineRecoveryMap ⊤ c d) =
        ⨆ j : Fin N, ENNReal.ofReal (e j) := by
  rcases hSlater with ⟨f₀, hf₀, hf₀A⟩
  have hε_nonneg : ∀ n, 0 ≤ ε n :=
    fun n ↦ Metric.infDist_nonneg.trans (hf₀ n).1.le
  refine thmIntersection
    (fun n ↦ convex_epsApproxSet (V n) (ε n))
    (fun _ ↦ convex_nonnegContinuousCone X)
    (fun _ _ ht _ hf ↦ smul_mem_nonnegContinuousCone ht hf)
    A b lam γ
    ⟨f₀, fun n ↦ ⟨mem_interior_epsApproxSet_of_infDist_lt (hf₀ n).1, (hf₀ n).2⟩, hf₀A⟩
    (fun j ℓ ↦ signedRieszMarkovEquiv.symm (μ_pos j ℓ))
    (fun j ℓ ↦ signedRieszMarkovEquiv.symm (μ_neg j ℓ))
    (fun j n ↦ signedRieszMarkovEquiv.symm (ν_pos j n))
    (fun j n ↦ signedRieszMarkovEquiv.symm (ν_neg j n))
    c d e
    (fun j ↦ (continuousNonnegProgramFeasible_iff_intersectionProgramFeasible hε_nonneg).mp
      (hfeas j))
    ?_
  intro j μ_pos' μ_neg' ν_pos' ν_neg' c' d' e' hfeas'
  have hfeas_meas : continuousNonnegProgramFeasible V ε A b lam γ j
      (fun ℓ ↦ signedRieszMarkovEquiv (μ_pos' ℓ))
      (fun ℓ ↦ signedRieszMarkovEquiv (μ_neg' ℓ))
      (fun n ↦ signedRieszMarkovEquiv (ν_pos' n))
      (fun n ↦ signedRieszMarkovEquiv (ν_neg' n)) c' d' e' := by
    rw [continuousNonnegProgramFeasible_iff_intersectionProgramFeasible hε_nonneg]
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hfeas'
  exact hmin j _ _ _ _ c' d' e' hfeas_meas

/-! ### 3. Point-Sample Prediction on Simplex-Constrained Continuous Functions (`ThmIntroCont`) -/

/-- Point evaluation $f \mapsto f(x)$ as a continuous linear functional on $C(\mathcal{X},
\mathbb{R})$. -/
def continuousEvalCLM {X : Type*} [TopologicalSpace X] (x : X) : StrongDual ℝ C(X, ℝ) where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const x

/-- Defining formula for `continuousEvalCLM`. -/
theorem continuousEvalCLM_def {X : Type*} [TopologicalSpace X] (x : X) :
    (continuousEvalCLM x : C(X, ℝ) → ℝ) = fun f ↦ f x := by
  rw [continuousEvalCLM]; rfl

/-- Application of `continuousEvalCLM`. -/
@[simp, grind =]
theorem continuousEvalCLM_apply {X : Type*} [TopologicalSpace X] (x : X) (f : C(X, ℝ)) :
    continuousEvalCLM x f = f x := by
  rw [continuousEvalCLM]; rfl

/-- Under `signedRieszMarkovEquiv`, point evaluation `continuousEvalCLM x` corresponds to the
Dirac measure `RadonSignedMeasure.dirac x`. -/
@[simp]
theorem signedRieszMarkovEquiv_continuousEvalCLM {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (x : X) :
    signedRieszMarkovEquiv (continuousEvalCLM x) = RadonSignedMeasure.dirac x := by
  apply (signedRieszMarkovEquiv (K := X)).symm.injective
  ext f
  rw [LinearIsometryEquiv.symm_apply_apply, signedRieszMarkovEquiv_symm_dirac,
    continuousEvalCLM_apply]

/-- Measure-valued dual feasibility for the $j$-th coordinate convex program (`ThmIntroCont`) of
predicting $\mathbf{f}(x^{(0)}) \in \mathbb{R}^N$ from point samples
$\mathbf{f}(x^{(1)}), \ldots, \mathbf{f}(x^{(M)}) \in \mathbb{R}^N$ on simplex-constrained
nonnegative continuous functions $f_1 + \cdots + f_N = 1$, $f_n \ge 0$. -/
def continuousIntroProgramFeasible {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {M N : ℕ}
    (V : Fin N → Submodule ℝ C(X, ℝ)) (ε : Fin N → ℝ)
    (x_samp : Fin M → X) (x₀ : X) (j : Fin N)
    (μ_pos μ_neg : RadonSignedMeasure X)
    (ν_pos ν_neg : Fin N → RadonSignedMeasure X)
    (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ) : Prop :=
  (μ_pos.toContinuousMapDual 1 + ∑ n, ε n * ‖ν_pos n‖ ≤ e + d) ∧
  (∀ n, ∀ v ∈ V n, (ν_pos n).toContinuousMapDual v = 0) ∧
  (∀ n, 0 ≤ ν_pos n - ((if j = n then RadonSignedMeasure.dirac x₀ else 0) -
    ∑ m, c m n • RadonSignedMeasure.dirac (x_samp m) - μ_pos)) ∧
  (-(μ_neg.toContinuousMapDual 1) + ∑ n, ε n * ‖ν_neg n‖ ≤ e - d) ∧
  (∀ n, ∀ v ∈ V n, (ν_neg n).toContinuousMapDual v = 0) ∧
  (∀ n, 0 ≤ ν_neg n + ((if j = n then RadonSignedMeasure.dirac x₀ else 0) -
    ∑ m, c m n • RadonSignedMeasure.dirac (x_samp m) - μ_neg))

/-- Defining formula for `continuousIntroProgramFeasible`. -/
theorem continuousIntroProgramFeasible_def {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {M N : ℕ}
    (V : Fin N → Submodule ℝ C(X, ℝ)) (ε : Fin N → ℝ)
    (x_samp : Fin M → X) (x₀ : X) (j : Fin N)
    (μ_pos μ_neg : RadonSignedMeasure X)
    (ν_pos ν_neg : Fin N → RadonSignedMeasure X)
    (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ) :
    continuousIntroProgramFeasible V ε x_samp x₀ j μ_pos μ_neg ν_pos ν_neg c d e =
      ((μ_pos.toContinuousMapDual 1 + ∑ n, ε n * ‖ν_pos n‖ ≤ e + d) ∧
        (∀ n, ∀ v ∈ V n, (ν_pos n).toContinuousMapDual v = 0) ∧
        (∀ n, 0 ≤ ν_pos n - ((if j = n then RadonSignedMeasure.dirac x₀ else 0) -
          ∑ m, c m n • RadonSignedMeasure.dirac (x_samp m) - μ_pos)) ∧
        (-(μ_neg.toContinuousMapDual 1) + ∑ n, ε n * ‖ν_neg n‖ ≤ e - d) ∧
        (∀ n, ∀ v ∈ V n, (ν_neg n).toContinuousMapDual v = 0) ∧
        (∀ n, 0 ≤ ν_neg n + ((if j = n then RadonSignedMeasure.dirac x₀ else 0) -
          ∑ m, c m n • RadonSignedMeasure.dirac (x_samp m) - μ_neg))) := by
  rw [continuousIntroProgramFeasible]

/-- Unfolding characterization of `continuousIntroProgramFeasible`. -/
@[simp, grind =]
theorem continuousIntroProgramFeasible_iff {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {M N : ℕ}
    {V : Fin N → Submodule ℝ C(X, ℝ)} {ε : Fin N → ℝ}
    {x_samp : Fin M → X} {x₀ : X} {j : Fin N}
    {μ_pos μ_neg : RadonSignedMeasure X}
    {ν_pos ν_neg : Fin N → RadonSignedMeasure X}
    {c : Matrix (Fin M) (Fin N) ℝ} {d e : ℝ} :
    continuousIntroProgramFeasible V ε x_samp x₀ j μ_pos μ_neg ν_pos ν_neg c d e ↔
      (μ_pos.toContinuousMapDual 1 + ∑ n, ε n * ‖ν_pos n‖ ≤ e + d) ∧
      (∀ n, ∀ v ∈ V n, (ν_pos n).toContinuousMapDual v = 0) ∧
      (∀ n, 0 ≤ ν_pos n - ((if j = n then RadonSignedMeasure.dirac x₀ else 0) -
        ∑ m, c m n • RadonSignedMeasure.dirac (x_samp m) - μ_pos)) ∧
      (-(μ_neg.toContinuousMapDual 1) + ∑ n, ε n * ‖ν_neg n‖ ≤ e - d) ∧
      (∀ n, ∀ v ∈ V n, (ν_neg n).toContinuousMapDual v = 0) ∧
      (∀ n, 0 ≤ ν_neg n + ((if j = n then RadonSignedMeasure.dirac x₀ else 0) -
        ∑ m, c m n • RadonSignedMeasure.dirac (x_samp m) - μ_neg)) := by
  rw [continuousIntroProgramFeasible_def]

/-- Identification of `continuousIntroProgramFeasible` as the $L = 1$, $A = [1 \cdots 1]$, $b = 1$,
point-evaluation specialization of `continuousNonnegProgramFeasible`. -/
theorem continuousIntroProgramFeasible_iff_continuousNonnegProgramFeasible {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {M N : ℕ}
    (V : Fin N → Submodule ℝ C(X, ℝ)) (ε : Fin N → ℝ)
    (x_samp : Fin M → X) (x₀ : X) (j : Fin N)
    (μ_pos μ_neg : RadonSignedMeasure X)
    (ν_pos ν_neg : Fin N → RadonSignedMeasure X)
    (c : Matrix (Fin M) (Fin N) ℝ) (d e : ℝ) :
    continuousIntroProgramFeasible V ε x_samp x₀ j μ_pos μ_neg ν_pos ν_neg c d e ↔
      continuousNonnegProgramFeasible V ε
        (Matrix.of fun (_ : Fin 1) (_ : Fin N) ↦ (1 : ℝ)) ![(1 : C(X, ℝ))]
        (fun m ↦ continuousEvalCLM (x_samp m)) (fun _ ↦ continuousEvalCLM x₀) j
        (fun _ ↦ μ_pos) (fun _ ↦ μ_neg) ν_pos ν_neg c d e := by
  simp [continuousIntroProgramFeasible, continuousNonnegProgramFeasible]

/-- Identification of the dependent model set for $L = 1$, $A = [1 \cdots 1]$, $b = 1$ with the
simplex-constrained nonnegative continuous approximability set. -/
theorem depModelSet_sum_one_eq {X : Type*} [MetricSpace X] [CompactSpace X] {N : ℕ}
    (V : Fin N → Submodule ℝ C(X, ℝ)) (ε : Fin N → ℝ) :
    depModelSet (fun n ↦ epsApproxSet (V n) (ε n) ∩ nonnegContinuousCone X)
        (Matrix.of fun (_ : Fin 1) (_ : Fin N) ↦ (1 : ℝ)) ![(1 : C(X, ℝ))] =
      {f : Fin N → C(X, ℝ) |
        (∀ n, Metric.infDist (f n) (V n : Set C(X, ℝ)) ≤ ε n ∧ 0 ≤ f n) ∧ ∑ n, f n = 1} := by
  ext f
  simp

/-- Optimal prediction of multivalued continuous functions from point samples (`ThmIntroCont`):
over nonnegative $\mathbf{f} \in C(\mathcal{X}, \mathbb{R})^N$ with
$\mathrm{dist}(f_n, V_n) \le \varepsilon_n$ and $f_1 + \cdots + f_N = 1$, coordinatewise
measure-valued minimizers of `continuousIntroProgramFeasible` yield an $\ell_\infty$-optimal
affine predictor of $\mathbf{f}(x^{(0)})$ from $\mathbf{f}(x^{(1)}), \ldots,
\mathbf{f}(x^{(M)})$. -/
theorem thmIntroCont {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {M N : ℕ}
    (V : Fin N → Submodule ℝ C(X, ℝ)) (ε : Fin N → ℝ)
    (x_samp : Fin M → X) (x₀ : X)
    (hSlater : ∃ f₀ : Fin N → C(X, ℝ),
      (∀ n, Metric.infDist (f₀ n) (V n : Set C(X, ℝ)) < ε n ∧
        f₀ n ∈ interior (nonnegContinuousCone X)) ∧
      ∑ n, f₀ n = 1)
    (μ_pos μ_neg : Fin N → RadonSignedMeasure X)
    (ν_pos ν_neg : Fin N → Fin N → RadonSignedMeasure X)
    (c : Fin N → Matrix (Fin M) (Fin N) ℝ) (d e : Fin N → ℝ)
    (hfeas : ∀ j, continuousIntroProgramFeasible V ε x_samp x₀ j
      (μ_pos j) (μ_neg j) (ν_pos j) (ν_neg j) (c j) (d j) (e j))
    (hmin : ∀ (j : Fin N) (μ_pos' μ_neg' : RadonSignedMeasure X)
      (ν_pos' ν_neg' : Fin N → RadonSignedMeasure X) (c' : Matrix (Fin M) (Fin N) ℝ) (d' e' : ℝ),
      continuousIntroProgramFeasible V ε x_samp x₀ j μ_pos' μ_neg' ν_pos' ν_neg' c' d' e' →
        e j ≤ e') :
    IsOptimalRecovery
        {f : Fin N → C(X, ℝ) |
          (∀ n, Metric.infDist (f n) (V n : Set C(X, ℝ)) ≤ ε n ∧ 0 ≤ f n) ∧ ∑ n, f n = 1}
        (multiObsMap (fun m ↦ (continuousEvalCLM (x_samp m)).toLinearMap))
        (multiQoI ⊤ (fun _ : Fin N ↦ (continuousEvalCLM x₀).toLinearMap))
        (affineRecoveryMap ⊤ c d) ∧
      gwce
        {f : Fin N → C(X, ℝ) |
          (∀ n, Metric.infDist (f n) (V n : Set C(X, ℝ)) ≤ ε n ∧ 0 ≤ f n) ∧ ∑ n, f n = 1}
        (multiObsMap (fun m ↦ (continuousEvalCLM (x_samp m)).toLinearMap))
        (multiQoI ⊤ (fun _ : Fin N ↦ (continuousEvalCLM x₀).toLinearMap))
        (affineRecoveryMap ⊤ c d) =
        ⨆ j : Fin N, ENNReal.ofReal (e j) := by
  rw [← depModelSet_sum_one_eq V ε]
  rcases hSlater with ⟨f₀, hf₀, hf₀_sum⟩
  refine corCNonneg V ε (Matrix.of fun (_ : Fin 1) (_ : Fin N) ↦ (1 : ℝ)) ![(1 : C(X, ℝ))]
    (fun m ↦ continuousEvalCLM (x_samp m)) (fun _ ↦ continuousEvalCLM x₀)
    ⟨f₀, hf₀, by simp [hf₀_sum]⟩
    (fun j _ ↦ μ_pos j) (fun j _ ↦ μ_neg j) ν_pos ν_neg c d e
    (fun j ↦ (continuousIntroProgramFeasible_iff_continuousNonnegProgramFeasible
      V ε x_samp x₀ j (μ_pos j) (μ_neg j) (ν_pos j) (ν_neg j) (c j) (d j) (e j)).mp (hfeas j))
    ?_
  intro j μ_pos' μ_neg' ν_pos' ν_neg' c' d' e' hfeas'
  have hμ_pos : (fun _ : Fin 1 ↦ μ_pos' 0) = μ_pos' :=
    funext fun ℓ ↦ congrArg μ_pos' (Subsingleton.elim 0 ℓ)
  have hμ_neg : (fun _ : Fin 1 ↦ μ_neg' 0) = μ_neg' :=
    funext fun ℓ ↦ congrArg μ_neg' (Subsingleton.elim 0 ℓ)
  rw [← hμ_pos, ← hμ_neg] at hfeas'
  exact hmin j (μ_pos' 0) (μ_neg' 0) ν_pos' ν_neg' c' d' e'
    ((continuousIntroProgramFeasible_iff_continuousNonnegProgramFeasible
      V ε x_samp x₀ j (μ_pos' 0) (μ_neg' 0) ν_pos' ν_neg' c' d' e').mpr hfeas')

/-! ### 4. A-Posteriori Certificate and Truncated Cosine-Moment Toeplitz Hierarchy -/

/-- A-posteriori near-optimality certificate: if
$0 < \mathrm{lb} \le \inf_\Delta \mathrm{gwce}(\Delta)$ and
$\mathrm{gwce}(\Delta_r) \le \mathrm{ub}$ with $0 \le \mathrm{ub}$, then
$\Delta_r$ is near-optimal with factor $\mathrm{ub} / \mathrm{lb}$. -/
theorem isNearOptimalRecovery_of_lower_upper_cert {F Y Z : Type*} [SeminormedAddCommGroup Z]
    {S : Set F} {Λ : F → Y} {Γ : F → Z} {Δ_r : Y → Z} {lb ub : ℝ}
    (hlb : 0 < lb) (hub : 0 ≤ ub)
    (hlower : ENNReal.ofReal lb ≤ ⨅ Δ : Y → Z, gwce S Λ Γ Δ)
    (hupper : gwce S Λ Γ Δ_r ≤ ENNReal.ofReal ub) :
    IsNearOptimalRecovery S Λ Γ (ENNReal.ofReal (ub / lb)) Δ_r := by
  intro Δ
  have h1 : ENNReal.ofReal lb ≤ gwce S Λ Γ Δ := hlower.trans (iInf_le _ Δ)
  have h2 : ENNReal.ofReal ub = ENNReal.ofReal (ub / lb) * ENNReal.ofReal lb := by
    rw [← ENNReal.ofReal_mul (div_nonneg hub hlb.le), div_mul_cancel₀ ub hlb.ne']
  calc gwce S Λ Γ Δ_r
      ≤ ENNReal.ofReal ub := hupper
    _ = ENNReal.ofReal (ub / lb) * ENNReal.ofReal lb := h2
    _ ≤ ENNReal.ofReal (ub / lb) * gwce S Λ Γ Δ :=
        mul_le_mul_of_nonneg_left h1 zero_le

/-- The $k$-th cosine mode $\theta \mapsto \cos(k \theta)$ in $C([0, \pi], \mathbb{R})$. -/
noncomputable def cosineMode (k : ℕ) : C(Set.Icc (0 : ℝ) Real.pi, ℝ) where
  toFun θ := Real.cos ((k : ℝ) * (θ : ℝ))
  continuous_toFun := Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)

/-- Defining formula for `cosineMode`. -/
theorem cosineMode_def (k : ℕ) :
    (cosineMode k : Set.Icc (0 : ℝ) Real.pi → ℝ) =
      fun θ : Set.Icc (0 : ℝ) Real.pi ↦ Real.cos ((k : ℝ) * (θ : ℝ)) := by
  rw [cosineMode]; rfl

/-- Evaluation of `cosineMode`. -/
@[simp, grind =]
theorem cosineMode_apply (k : ℕ) (θ : Set.Icc (0 : ℝ) Real.pi) :
    cosineMode k θ = Real.cos ((k : ℝ) * (θ : ℝ)) := by
  rw [cosineMode]; rfl

/-- Trigonometric cosine moment sequence $y_k = \int_0^\pi \cos(k \theta) \, d\mu(\theta)$ of a
Radon signed measure $\mu$ on $[0, \pi]$. -/
noncomputable def cosineMomentSeq (μ : RadonSignedMeasure (Set.Icc (0 : ℝ) Real.pi)) (k : ℕ) :
    ℝ :=
  μ.toContinuousMapDual (cosineMode k)

/-- Defining formula for `cosineMomentSeq`. -/
theorem cosineMomentSeq_def (μ : RadonSignedMeasure (Set.Icc (0 : ℝ) Real.pi)) (k : ℕ) :
    cosineMomentSeq μ k = μ.toContinuousMapDual (cosineMode k) := by
  rw [cosineMomentSeq]

/-- Evaluation of `cosineMomentSeq`. -/
@[simp, grind =]
theorem cosineMomentSeq_apply (μ : RadonSignedMeasure (Set.Icc (0 : ℝ) Real.pi)) (k : ℕ) :
    cosineMomentSeq μ k = μ.toContinuousMapDual (cosineMode k) := by
  rw [cosineMomentSeq_def]

/-- Truncated $r \times r$ symmetric Toeplitz matrix $\mathrm{Toep}_r(y)_{i,j} = y_{|i - j|}$
built from a moment sequence $y : \mathbb{N} \to \mathbb{R}$. -/
def truncToeplitz (y : ℕ → ℝ) (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j ↦ y (Int.natAbs ((i : ℤ) - (j : ℤ)))

/-- Defining formula for `truncToeplitz`. -/
theorem truncToeplitz_def (y : ℕ → ℝ) (r : ℕ) :
    truncToeplitz y r = fun (i j : Fin r) ↦ y (Int.natAbs ((i : ℤ) - (j : ℤ))) := by
  ext i j
  rw [truncToeplitz]

/-- Entry evaluation of `truncToeplitz`. -/
@[simp, grind =]
theorem truncToeplitz_apply (y : ℕ → ℝ) (r : ℕ) (i j : Fin r) :
    truncToeplitz y r i j = y (Int.natAbs ((i : ℤ) - (j : ℤ))) := by
  rw [truncToeplitz_def]

/-- `truncToeplitz y r` is always symmetric (Hermitian over $\mathbb{R}$). -/
theorem truncToeplitz_isHermitian (y : ℕ → ℝ) (r : ℕ) :
    (truncToeplitz y r).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, truncToeplitz_apply]
  rw [← Int.natAbs_neg, neg_sub]

/-- For every nonnegative Radon measure $0 \le \mu$ on $[0, \pi]$ and every truncation order $r$,
the cosine-moment Toeplitz matrix $\mathrm{Toep}_r(y(\mu))$ is positive semidefinite via the
sum-of-squares identity
$\sum_{i,j} v_i v_j \cos(|i-j|\theta) = (\sum_i v_i \cos(i\theta))^2 +
(\sum_i v_i \sin(i\theta))^2 \ge 0$. -/
theorem truncToeplitz_posSemidef_of_nonneg
    {μ : RadonSignedMeasure (Set.Icc (0 : ℝ) Real.pi)} (hμ : 0 ≤ μ) (r : ℕ) :
    (truncToeplitz (cosineMomentSeq μ) r).PosSemidef := by
  refine ⟨truncToeplitz_isHermitian (cosineMomentSeq μ) r, fun v ↦ ?_⟩
  let Q : C(Set.Icc (0 : ℝ) Real.pi, ℝ) :=
    v.sum fun i vi ↦ v.sum fun j vj ↦
      (vi * vj) • cosineMode (Int.natAbs ((i : ℤ) - (j : ℤ)))
  have hQ_eval : μ.toContinuousMapDual Q =
      v.sum fun i vi ↦ v.sum fun j vj ↦
        star vi * truncToeplitz (cosineMomentSeq μ) r i j * vj := by
    simp only [Q, map_finsuppSum, map_smul, smul_eq_mul, cosineMomentSeq_apply,
      truncToeplitz_apply, star_trivial]
    refine Finsupp.sum_congr fun i _ ↦ Finsupp.sum_congr fun j _ ↦ ?_
    ring
  have hQ_nonneg : (0 : C(Set.Icc (0 : ℝ) Real.pi, ℝ)) ≤ Q := by
    intro θ
    set t : ℝ := (θ : ℝ)
    have hcos_id : ∀ i j : Fin r,
        Real.cos ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) * t) =
          Real.cos ((i : ℝ) * t) * Real.cos ((j : ℝ) * t) +
            Real.sin ((i : ℝ) * t) * Real.sin ((j : ℝ) * t) := fun i j ↦ by
      have habs : (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) = |(i : ℝ) - (j : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub,
          Int.cast_natCast, Int.cast_natCast]
      calc Real.cos ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) * t)
          = Real.cos (|(i : ℝ) - (j : ℝ)| * t) := by rw [habs]
        _ = Real.cos (|((i : ℝ) - (j : ℝ)) * t|) := by rw [abs_mul, abs_of_nonneg θ.2.1]
        _ = Real.cos (((i : ℝ) - (j : ℝ)) * t) := Real.cos_abs _
        _ = Real.cos ((i : ℝ) * t - (j : ℝ) * t) := by rw [sub_mul]
        _ = Real.cos ((i : ℝ) * t) * Real.cos ((j : ℝ) * t) +
              Real.sin ((i : ℝ) * t) * Real.sin ((j : ℝ) * t) := Real.cos_sub _ _
    have hsum_eq : Q θ =
        (v.sum fun i vi ↦ vi * Real.cos ((i : ℝ) * t)) ^ 2 +
          (v.sum fun i vi ↦ vi * Real.sin ((i : ℝ) * t)) ^ 2 := by
      dsimp only [Q]
      simp only [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul, cosineMode_apply]
      rw [show (θ : ℝ) = t from rfl]
      simp_rw [hcos_id, mul_add, Finset.sum_add_distrib]
      rw [sq, sq, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    change 0 ≤ Q θ
    rw [hsum_eq]
    positivity
  rw [← hQ_eval]
  have hnonneg := (signedRieszMarkovEquiv_symm_nonneg_iff μ).mp hμ Q hQ_nonneg
  rwa [signedRieszMarkovEquiv_symm_apply] at hnonneg

/-- Truncating a Toeplitz matrix from order $s$ to any smaller order $r \le s$ preserves positive
semidefiniteness. -/
theorem truncToeplitz_posSemidef_of_le {y : ℕ → ℝ} {r s : ℕ} (hrs : r ≤ s)
    (h : (truncToeplitz y s).PosSemidef) :
    (truncToeplitz y r).PosSemidef :=
  h.submatrix (Fin.castLE hrs)

/-- Truncation monotonicity: positive semidefiniteness of the $(r + 1) \times (r + 1)$ truncated
Toeplitz matrix implies positive semidefiniteness of the $r \times r$ truncated Toeplitz matrix
(so truncated SDP lower bounds satisfy $\mathrm{lb}_r \le \mathrm{lb}_{r+1} \le \inf_\Delta
\mathrm{gwce}_\infty(\Delta)$). -/
theorem truncToeplitz_mono {y : ℕ → ℝ} {r : ℕ}
    (h : (truncToeplitz y (r + 1)).PosSemidef) :
    (truncToeplitz y r).PosSemidef :=
  h.submatrix Fin.castSucc

end Papers.arxiv_2412_09894
