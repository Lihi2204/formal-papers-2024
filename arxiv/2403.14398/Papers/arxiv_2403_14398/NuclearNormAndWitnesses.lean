module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zih-Syuan Huang, Ching-pei Lee,
   "Regularized Adaptive Momentum Dual Averaging with an Efficient Inexact Subproblem Solver for
   Training Structured Neural Network", arXiv:2403.14398 (v2), https://arxiv.org/abs/2403.14398.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14398.SubproblemSolver

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nuclear-Norm Proximal Operator, Subproblem Witnesses, and Case-1 Errata Counterexamples

This module formalizes the Appendix E matrix nuclear-norm proximal characterization and
constant-rank active manifold, finite-dimensional non-vacuity witnesses for
the convex, nonconvex, and matrix proximal subproblems, and standard-Lean-axioms counterexample
theorems for Case-1 errata in Algorithms 1 and 3 and Appendix B of `arXiv:2403.14398v2`.

All declarations reside in `namespace Papers.arxiv_2403_14398` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Matrix nuclear-norm proximal operator and fixed-rank manifold**:
  `nuclearNorm_singularValueThreshold`, `singularValueThreshold_eq_svd_max`,
  `isMinOn_singularValueThreshold`, `isMinOn_nuclearNorm_prox_iff_eq_singularValueThreshold`,
  `rank_singularValueThreshold`, `singularValueThreshold_mem_fixedRankManifold_iff`.
* **Non-vacuity witnesses**:
  `convexSubproblem_fin_two_witness`, `nonconvexSubproblem_fin_two_witness`,
  `singularValueThreshold_fin_two_witness`.
* **Case-1 source discrepancy counterexamples**:
  `alg_proxGen_unscaled_theta_counterexample_convex`,
  `alg_proxGen_unscaled_theta_counterexample_nonconvex`, `alg_ramda_unscaled_tol_counterexample`,
  `appB_strong_convexity_and_unsquared_step_counterexamples`.

## Source correspondence

* `\label{app:nuc}` (`ramda.tex`:1980–1993):
  `nuclearNorm_singularValueThreshold`, `singularValueThreshold_eq_svd_max`,
  `isMinOn_nuclearNorm_prox_iff_eq_singularValueThreshold`, `rank_singularValueThreshold`,
  `singularValueThreshold_mem_fixedRankManifold_iff`.
* Case-1 errata (`ramda.tex`:547–549, 1138, 1174–1183, 1526–1531):
  `alg_proxGen_unscaled_theta_counterexample_convex`,
  `alg_proxGen_unscaled_theta_counterexample_nonconvex`, `alg_ramda_unscaled_tol_counterexample`,
  `appB_strong_convexity_and_unsquared_step_counterexamples`.

## Formalization Notes

See `README.md#formalization-notes`. In particular: (1) Algorithm 1 (`ramda.tex`:547–549)
passes unscaled `ε_t` rather than `ε_t / α_t` to `PG` on `α_t⁻¹ Q_t` (refuted in
`alg_ramda_unscaled_tol_counterexample`); (2) Algorithm 3 (`ramda.tex`:1526–1531) sets
`θ_t = 1 / ‖P^t‖₂` despite passing `η_t⁻¹ P^t` to `PG` (refuted in
`alg_proxGen_unscaled_theta_counterexample_convex` and `_nonconvex`); (3) Appendix B contains
strong-convexity modulus and unsquared step-norm slips (`ramda.tex`:1174, 1179, 1183; refuted in
`appB_strong_convexity_and_unsquared_step_counterexamples`).
-/

public section

open Filter Finset Function Set
open scoped Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_14398

/-! ### Matrix nuclear-norm proximal operator and constant-rank active manifold -/

section NuclearNormProximal

/-- Singular-value nuclear-norm formula for `Matrix.singularValueThreshold`:
`‖Matrix.singularValueThreshold lam X‖_* = ∑ i, max 0 (σ i - lam)` whenever
`X = U * Matrix.diagonal σ * Vᵀ` with `Uᵀ * U = 1`, `Vᵀ * V = 1`, `0 ≤ σ`, and `0 ≤ lam`
(`\label{app:nuc}`, `ramda.tex`:1981–1987). -/
theorem nuclearNorm_singularValueThreshold {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ}
    {X : Matrix m n ℝ} {lam : ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hX : X = U * Matrix.diagonal σ * Vᵀ) (hlam : 0 ≤ lam) :
    Matrix.nuclearNorm (Matrix.singularValueThreshold lam X) = ∑ i : r, max 0 (σ i - lam) := by
  rw [Matrix.nuclearNorm_singularValueThreshold_eq_of_svd hU hV hσ hX hlam]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.nonnegVecShrinkage_apply, max_comm]

/-- Explicit SVD soft-thresholding formula `Matrix.singularValueThreshold lam X =
U * Matrix.diagonal (fun i ↦ max 0 (σ i - lam)) * Vᵀ` (`\label{app:nuc}`,
`ramda.tex`:1985–1987). -/
theorem singularValueThreshold_eq_svd_max {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ}
    {X : Matrix m n ℝ} {lam : ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hX : X = U * Matrix.diagonal σ * Vᵀ) (hlam : 0 ≤ lam) :
    Matrix.singularValueThreshold lam X =
      U * Matrix.diagonal (fun i ↦ max 0 (σ i - lam)) * Vᵀ := by
  rw [Matrix.singularValueThreshold_eq_of_svd hU hV hσ hX hlam]
  refine congrArg (fun d ↦ U * Matrix.diagonal d * Vᵀ) (funext fun i ↦ ?_)
  rw [Matrix.nonnegVecShrinkage_apply, max_comm]

section ProximalAndManifold

open scoped Matrix.Norms.Frobenius

/-- Optimality and quadratic margin inequality for `Matrix.singularValueThreshold lam X`: for
`0 ≤ lam` and every `Z : Matrix m n ℝ`, the proximal objective at `Z` exceeds that at
`Matrix.singularValueThreshold lam X` by at least `(1 / 2) * ‖Z - Y‖ ^ 2`. -/
theorem isMinOn_singularValueThreshold {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (Z : Matrix m n ℝ) :
    let Y := Matrix.singularValueThreshold lam X
    (1 / 2 : ℝ) * ‖Y - X‖ ^ 2 + lam * Matrix.nuclearNorm Y + (1 / 2 : ℝ) * ‖Z - Y‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖Z - X‖ ^ 2 + lam * Matrix.nuclearNorm Z := by
  have hgap := Matrix.nuclearProxObj_gap_singularValueThreshold hlam X Z
  simp only [Matrix.nuclearProxObj_def] at hgap
  dsimp only
  linarith

/-- Uniqueness and exact characterization of the nuclear-norm proximal operator: for `0 ≤ lam`,
`Z` minimizes `W ↦ (1 / 2 : ℝ) * ‖W - X‖ ^ 2 + lam * Matrix.nuclearNorm W` globally on
`Matrix m n ℝ` if and only if `Z = Matrix.singularValueThreshold lam X`. -/
theorem isMinOn_nuclearNorm_prox_iff_eq_singularValueThreshold {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (Z : Matrix m n ℝ) :
    IsMinOn (fun W : Matrix m n ℝ ↦
        (1 / 2 : ℝ) * ‖W - X‖ ^ 2 + lam * Matrix.nuclearNorm W) Set.univ Z ↔
      Z = Matrix.singularValueThreshold lam X := by
  rw [isMinOn_univ_iff]
  have heq : (∀ W : Matrix m n ℝ,
      (1 / 2 : ℝ) * ‖Z - X‖ ^ 2 + lam * Matrix.nuclearNorm Z ≤
        (1 / 2 : ℝ) * ‖W - X‖ ^ 2 + lam * Matrix.nuclearNorm W) ↔
      (∀ W : Matrix m n ℝ, Matrix.nuclearProxObj lam X Z ≤ Matrix.nuclearProxObj lam X W) := by
    simp only [Matrix.nuclearProxObj_def, add_comm]
  exact heq.trans (Matrix.isMin_nuclearProxObj_iff_eq_singularValueThreshold hlam X Z)

end ProximalAndManifold

section RankAndActiveManifold

/-- Exact rank formula for `Matrix.singularValueThreshold lam X`: equals the number of singular
values strictly exceeding `lam` (`\label{app:nuc}`, `ramda.tex`:1985–1993). -/
theorem rank_singularValueThreshold {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq n] [DecidableEq r] {U : Matrix m r ℝ} {V : Matrix n r ℝ} {σ : r → ℝ}
    {X : Matrix m n ℝ} {lam : ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hX : X = U * Matrix.diagonal σ * Vᵀ) (hlam : 0 ≤ lam) :
    (Matrix.singularValueThreshold lam X).rank = Fintype.card {i : r // lam < σ i} := by
  rw [Matrix.rank_singularValueThreshold_eq_of_svd hU hV hσ hX hlam, Fintype.card_subtype]

/-- Active constant-rank manifold membership characterization: when `X = U * diagonal σ * Vᵀ`
with `Uᵀ * U = 1`, `Vᵀ * V = 1`, `0 ≤ σ`, and `0 ≤ lam`,
`Matrix.singularValueThreshold lam X ∈ fixedRankManifold X` iff every positive singular value
`σ i > 0` exceeds `lam` (`ramda.tex`:1991–1993). -/
theorem singularValueThreshold_mem_fixedRankManifold_iff {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] [DecidableEq n] [DecidableEq r] {U : Matrix m r ℝ} {V : Matrix n r ℝ}
    {σ : r → ℝ} {X : Matrix m n ℝ} {lam : ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hX : X = U * Matrix.diagonal σ * Vᵀ) (hlam : 0 ≤ lam) :
    Matrix.singularValueThreshold lam X ∈ fixedRankManifold X ↔ ∀ i, 0 < σ i → lam < σ i := by
  rw [mem_fixedRankManifold_iff, Matrix.rank_singularValueThreshold_eq_of_svd hU hV hσ hX hlam]
  have hX_rank : X.rank = (Finset.univ.filter fun i : r ↦ (0 : ℝ) < σ i).card := by
    simpa only [Matrix.singularValueThreshold_zero_left] using
      Matrix.rank_singularValueThreshold_eq_of_svd hU hV hσ hX le_rfl
  rw [hX_rank]
  have hsub : (Finset.univ.filter fun i : r ↦ lam < σ i) ⊆
      Finset.univ.filter fun i : r ↦ (0 : ℝ) < σ i := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ i, hlam.trans_lt hi.2⟩
  constructor
  · intro hcard i hi
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hmem : i ∈ Finset.univ.filter fun i : r ↦ lam < σ i := by
      rw [heq, Finset.mem_filter]
      exact ⟨Finset.mem_univ i, hi⟩
    exact (Finset.mem_filter.1 hmem).2
  · intro hforall
    congr 1
    refine Finset.Subset.antisymm hsub fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ i, hforall i hi.2⟩

end RankAndActiveManifold

end NuclearNormProximal

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` and `Matrix` -/

section Witnesses

/-- Non-vacuity witness for convex PG subproblem solving on `EuclideanSpace ℝ (Fin 2)` with an
anisotropic preconditioner `diag ![1, 2]` and `weightedL1 1` regularizer: the solver achieves
`SatisfiesInexactSubproblem` within the explicit logarithmic iteration budget from a starting
point `z₀ ≠ zStar` with nontrivial first iterate `Z 1 ≠ z₀`. -/
theorem convexSubproblem_fin_two_witness :
    let ψ : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ (Optimization.weightedL1 1 z : EReal)
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-2 : ℝ), 0]
    let p : Fin 2 → ℝ := ![1, 2]
    let zStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let θ : ℝ≥0 := 1 / 2
    let K : ℕ :=
      Nat.ceil (2 * (2 / (1 : ℝ)) * Real.log (4 * 2 * ‖0 - zStar‖ / (1 / 2))) + 1
    let wHat := pgSolverRun (TauCeti.erealCompositeObj (pgSmoothPart 0 v p) ψ) ψ true
      0 0 v p θ K (1 / 2)
    zStar ≠ 0 ∧
      pgSolverIter ψ 0 v p θ 0 1 ≠ 0 ∧
      SatisfiesInexactSubproblem
        (TauCeti.erealCompositeObj (pgSmoothPart 0 v p) ψ) 0 wHat (1 / 2) := by
  intro ψ v p zStar θ K wHat
  have hne_zStar : zStar ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp [zStar] at h0
  have hstep1 : pgSolverIter ψ 0 v p θ 0 1 = WithLp.toLp 2 ![(1 / 2 : ℝ), 0] := by
    rw [pgSolverIter_succ, pgSolverIter_zero, TauCeti.proxGradStep_def]
    have harg : (0 : EuclideanSpace ℝ (Fin 2)) - (θ : ℝ) • pgSmoothGrad 0 v p 0 =
        WithLp.toLp 2 ![(1 : ℝ), 0] := by
      ext i
      fin_cases i <;> simp [θ, v, pgSmoothGrad_apply]
    rw [harg]
    have hθ_pos : (0 : ℝ≥0) < θ := by norm_num [θ]
    have hprox := Optimization.proximalMap_weightedL1 (ι := Fin 2) zero_le_one hθ_pos
      (WithLp.toLp 2 ![(1 : ℝ), 0])
    dsimp only [ψ]
    rw [hprox]
    ext i
    fin_cases i
    · rw [EuclideanSpace.softThreshold_apply, Real.softThreshold_def]
      simp [θ]
      norm_num
    · rw [EuclideanSpace.softThreshold_apply, Real.softThreshold_def]
      simp [θ]
  have hne_step1 : pgSolverIter ψ 0 v p θ 0 1 ≠ 0 := by
    rw [hstep1]
    intro h
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    norm_num at h0
  have hzStar_min : ∀ y : EuclideanSpace ℝ (Fin 2), ψ y ≠ ⊤ →
      TauCeti.compositeObj (pgSmoothPart 0 v p) ψ zStar ≤
        TauCeti.compositeObj (pgSmoothPart 0 v p) ψ y := by
    intro y _
    rw [TauCeti.compositeObj_def, TauCeti.compositeObj_def]
    dsimp only [ψ]
    rw [EReal.toReal_coe, EReal.toReal_coe, pgSmoothPart_apply, pgSmoothPart_apply,
      Optimization.weightedL1_def, Optimization.weightedL1_def]
    simp only [sub_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, diagLin_apply,
      Fin.sum_univ_two, zStar, v, p]
    norm_num
    nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1), neg_le_abs (y 0), le_abs_self (y 0),
      abs_nonneg (y 1)]
  have hp_lower : ∀ i : Fin 2, (1 : ℝ) ≤ p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp_upper : ∀ i : Fin 2, p i ≤ 2 := fun i ↦ by fin_cases i <;> norm_num [p]
  have hθ_eq : (θ : ℝ) = 1 / 2 := by norm_num [θ]
  refine ⟨hne_zStar, hne_step1, ?_⟩
  exact pgSolverRun_convex_satisfiesInexactSubproblem 0 v 0
    (Optimization.isProper_weightedL1_ereal 1)
    (Optimization.lowerSemicontinuous_weightedL1_ereal 1)
    (Optimization.convex_epigraph_weightedL1_ereal zero_le_one)
    zero_lt_one hp_lower hp_upper (by norm_num) hθ_eq (EReal.coe_ne_top _) hzStar_min
    (by norm_num) le_rfl

/-- Non-vacuity witness for nonconvex PG subproblem solving on `EuclideanSpace ℝ (Fin 2)` with a
nonconvex coordinatewise `cappedQuadReg` penalty (`¬ Convex` epigraph) and anisotropic
preconditioner `diag ![1, 2]`: `pgSolverRun` produces an iterate satisfying
`SatisfiesInexactSubproblem` in the explicit `O(ε⁻²)` budget. -/
theorem nonconvexSubproblem_fin_two_witness :
    let ψ : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun z ↦ Optimization.cappedQuadReg (z 0) + Optimization.cappedQuadReg (z 1)
    let p : Fin 2 → ℝ := ![1, 2]
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(4 : ℝ), 0]
    let θ : ℝ≥0 := 1 / 2
    let Q₀ := TauCeti.compositeObj (pgSmoothPart 0 0 p) ψ z₀
    let K : ℕ := Nat.ceil (36 * (Q₀ - 0)) + 1
    let wHat := pgSolverRun (TauCeti.erealCompositeObj (pgSmoothPart 0 0 p) ψ) ψ false
      z₀ 0 0 p θ K 1
    ¬ Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | ψ q.1 ≤ (q.2 : EReal)} ∧
      SatisfiesInexactSubproblem
        (TauCeti.erealCompositeObj (pgSmoothPart 0 0 p) ψ) z₀ wHat 1 := by
  intro ψ p z₀ θ Q₀ K wHat
  have hψ_eq : ψ = fun z ↦ ((min (z 0 ^ 2) 1 + min (z 1 ^ 2) 1 : ℝ) : EReal) := by
    ext z
    simp [ψ, Optimization.cappedQuadReg_apply, ← EReal.coe_add]
  have hnonconv : ¬ Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | ψ q.1 ≤ (q.2 : EReal)} := by
    intro hc
    have h0 : (0, (0 : ℝ)) ∈ {q : EuclideanSpace ℝ (Fin 2) × ℝ | ψ q.1 ≤ (q.2 : EReal)} := by
      simp [hψ_eq]
    have h1 : (WithLp.toLp 2 ![(2 : ℝ), 0], (1 : ℝ)) ∈
        {q : EuclideanSpace ℝ (Fin 2) × ℝ | ψ q.1 ≤ (q.2 : EReal)} := by
      simp only [Set.mem_ofPred_eq, hψ_eq, EReal.coe_le_coe_iff]
      norm_num
    have hmid := hc h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hψ_eq,
      EReal.coe_le_coe_iff] at hmid
    norm_num at hmid
  have hproper : TauCeti.IsProper ψ := by
    rw [hψ_eq]
    exact TauCeti.isProper_coe _
  have hlsc : LowerSemicontinuous ψ := by
    rw [hψ_eq]
    refine continuous_coe_real_ereal.comp ?_ |>.lowerSemicontinuous
    have hc0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ min (z 0 ^ 2) 1 :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).min continuous_const
    have hc1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ min (z 1 ^ 2) 1 :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2).min continuous_const
    exact hc0.add hc1
  have hQStar : ∀ z : EuclideanSpace ℝ (Fin 2), ψ z ≠ ⊤ →
      (0 : ℝ) ≤ TauCeti.compositeObj (pgSmoothPart 0 0 p) ψ z := by
    intro z _
    rw [TauCeti.compositeObj_def, pgSmoothPart_apply, hψ_eq, EReal.toReal_coe]
    simp only [inner_zero_left, sub_zero, zero_add]
    have hdiag : 0 ≤ ⟪z, diagLin p z⟫ := by
      have hp0 : ∀ i : Fin 2, (0 : ℝ) ≤ p i := fun i ↦ by fin_cases i <;> norm_num [p]
      simpa using lower_quad_diagLin hp0 z
    have hreg : 0 ≤ min (z 0 ^ 2) 1 + min (z 1 ^ 2) 1 :=
      add_nonneg (le_min (sq_nonneg _) zero_le_one) (le_min (sq_nonneg _) zero_le_one)
    linarith
  have hp_abs : ∀ i : Fin 2, |p i| ≤ 2 := fun i ↦ by fin_cases i <;> norm_num [p]
  have hθ_eq : (θ : ℝ) = 1 / 2 := by norm_num [θ]
  have hz₀_top : ψ z₀ ≠ ⊤ := by
    rw [hψ_eq]
    exact EReal.coe_ne_top _
  have hT₂ : 18 * (2 : ℝ) * (Q₀ - 0) ≤ (1 : ℝ) ^ 2 * (K : ℝ) := by
    have hceil : 36 * (Q₀ - 0) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by norm_cast; exact Nat.le_succ _)
    linarith
  refine ⟨hnonconv, ?_⟩
  exact pgSolverRun_nonconvex_satisfiesInexactSubproblem 0 0 z₀ (by norm_num : (0 : ℝ) < 2)
    hp_abs hproper hlsc hθ_eq hz₀_top hQStar one_pos (by omega) hT₂

open scoped Matrix.Norms.Frobenius in
/-- Concrete `Matrix (Fin 2) (Fin 2) ℝ` witness for nuclear-norm soft thresholding: for
`X = diagonal ![3, 1 / 2]`, threshold `1` produces unique proximal minimizer `diagonal ![2, 0]` of
rank `1 < 2 = X.rank` (outside `fixedRankManifold X`), whereas threshold `1 / 4` preserves rank
and lies in `fixedRankManifold X`. -/
theorem singularValueThreshold_fin_two_witness :
    let σ : Fin 2 → ℝ := ![(3 : ℝ), 1 / 2]
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal σ
    let Y₁ := Matrix.singularValueThreshold 1 X
    let Y₂ := Matrix.singularValueThreshold (1 / 4) X
    Y₁ = Matrix.diagonal ![(2 : ℝ), 0] ∧
      Matrix.nuclearNorm X = 7 / 2 ∧
      Matrix.nuclearNorm Y₁ = 2 ∧
      Y₁.rank = 1 ∧
      X.rank = 2 ∧
      Y₁ ∉ fixedRankManifold X ∧
      Y₂ ∈ fixedRankManifold X ∧
      ∀ Z : Matrix (Fin 2) (Fin 2) ℝ,
        IsMinOn (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦
            (1 / 2 : ℝ) * ‖W - X‖ ^ 2 + 1 * Matrix.nuclearNorm W) Set.univ Z ↔ Z = Y₁ := by
  intro σ X Y₁ Y₂
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1 := by simp
  have hσ : ∀ i : Fin 2, 0 ≤ σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hX : X = 1 * Matrix.diagonal σ * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by simp [X]
  have hY₁ : Y₁ = Matrix.diagonal ![(2 : ℝ), 0] := by
    dsimp only [Y₁, X]
    rw [Matrix.singularValueThreshold_diagonal_of_nonneg hσ zero_le_one]
    congr 1
    funext i
    fin_cases i <;> norm_num [σ, Matrix.nonnegVecShrinkage_apply]
  have hnn_X : Matrix.nuclearNorm X = 7 / 2 := by
    dsimp only [X]
    rw [Matrix.nuclearNorm_diagonal, Fin.sum_univ_two]
    norm_num [σ]
  have hnn_Y₁ : Matrix.nuclearNorm Y₁ = 2 := by
    rw [hY₁, Matrix.nuclearNorm_diagonal, Fin.sum_univ_two]
    norm_num
  have hrank_Y₁ : Y₁.rank = 1 := by
    rw [rank_singularValueThreshold h1 h1 hσ hX zero_le_one]
    have hset : (Finset.univ.filter fun i : Fin 2 ↦ (1 : ℝ) < σ i) = {0} := by
      ext i
      fin_cases i <;> norm_num [σ]
    rw [Fintype.card_subtype, hset, Finset.card_singleton]
  have hrank_X : X.rank = 2 := by
    have hX_eq : X = Matrix.singularValueThreshold 0 X :=
      (Matrix.singularValueThreshold_zero_left X).symm
    rw [hX_eq, rank_singularValueThreshold h1 h1 hσ hX le_rfl]
    have hset : (Finset.univ.filter fun i : Fin 2 ↦ (0 : ℝ) < σ i) = Finset.univ := by
      ext i
      fin_cases i <;> norm_num [σ]
    rw [Fintype.card_subtype, hset, Finset.card_univ, Fintype.card_fin]
  have hmem₁ : Y₁ ∉ fixedRankManifold X := by
    rw [mem_fixedRankManifold_iff, hrank_Y₁, hrank_X]
    decide
  have hmem₂ : Y₂ ∈ fixedRankManifold X := by
    rw [singularValueThreshold_mem_fixedRankManifold_iff h1 h1 hσ hX (by norm_num)]
    intro i _
    fin_cases i <;> norm_num [σ]
  refine ⟨hY₁, hnn_X, hnn_Y₁, hrank_Y₁, hrank_X, hmem₁, hmem₂, fun Z ↦ ?_⟩
  exact isMinOn_nuclearNorm_prox_iff_eq_singularValueThreshold X zero_le_one Z

end Witnesses

/-! ### Case-1 source discrepancy counterexamples -/

section ErrataCounterexamples

private lemma not_satisfiesInexactSubproblem_pgSolverRun_of_forall_lt
    {ι : Type*} [Fintype ι] {Q ψ : EuclideanSpace ℝ ι → EReal} {isConvex : Bool}
    {z₀ wAnchor v : EuclideanSpace ℝ ι} {p : ι → ℝ} {θ : ℝ≥0} {T₂ : ℕ} {εHat : ℝ}
    (hT₂ : 1 ≤ T₂)
    (hlt : ∀ j ≥ 1,
      Q z₀ < Q (pgSolverIter ψ wAnchor v p (pgEffectiveStep isConvex θ) z₀ j)) :
    ¬ SatisfiesInexactSubproblem Q z₀
        (pgSolverRun Q ψ isConvex z₀ wAnchor v p θ T₂ εHat) εHat := by
  intro hsat
  obtain ⟨j, hj1, _, heq⟩ := pgSolverRun_exists_iter_ge_one (Q := Q) (ψ := ψ)
    (isConvex := isConvex) (z₀ := z₀) (wAnchor := wAnchor) (v := v) (p := p) (θ := θ)
    (εHat := εHat) hT₂
  rw [heq] at hsat
  exact (hlt j hj1).not_ge (satisfiesInexactSubproblem_iff.mp hsat).2

private lemma mem_innerLimitingSubdiff_zero_ereal_iff {ι : Type*} [Fintype ι]
    (z u : EuclideanSpace ℝ ι) :
    u ∈ VariationalAnalysis.innerLimitingSubdiff (0 : EuclideanSpace ℝ ι → EReal) z ↔ u = 0 := by
  have hzero : (0 : EuclideanSpace ℝ ι → EReal) = fun _ ↦ ((0 : ℝ) : EReal) := by ext; rfl
  rw [hzero, VariationalAnalysis.innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn
    (convexOn_const (0 : ℝ) convex_univ), TauCeti.mem_subdifferential_iff]
  refine ⟨fun h ↦ ?_, fun hu ↦ ?_⟩
  · have h1 := h.2.2 (z + u)
    rw [_root_.innerₗ_apply_apply, add_sub_cancel_left, real_inner_self_eq_norm_sq,
      ← EReal.coe_add, zero_add, EReal.coe_le_coe_iff] at h1
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _)))
  · refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun x' ↦ ?_⟩
    rw [hu, _root_.innerₗ_apply_apply, inner_zero_right, ← EReal.coe_add, add_zero]

/-- **Case-1 erratum counterexample (`ramda.tex`:1526–1531, convex mode)**: setting
`θ = 1 / ramdaMaxDiag p` as written in Algorithm 3 line 5 (`ramda.tex`:1526) when calling `PG`
with scaled preconditioner `η⁻¹ • p` (`ramda.tex`:1530–1531) violates `SatisfiesInexactSubproblem`
on `proxGenSubproblemObj` whenever `η < 1` (e.g. `δ = 1, L = 1, η = 1 / 3 ≤ δ / (3 * L)`).
With `ψ = 0`, `wPrev = 0`, `m = ![1, 0]`, `p = ![1, 1]`, the iterates satisfy
`Z j = (((-2 : ℝ) ^ j - 1) / 3) • m` with strictly higher objective value than `Q wPrev` for all
`j ≥ 1`, refuting `SatisfiesInexactSubproblem` for every `T₂ ≥ 1` and `εTol`. -/
theorem alg_proxGen_unscaled_theta_counterexample_convex :
    let δ : ℝ := 1
    let L : ℝ := 1
    let η : ℝ := 1 / 3
    let p : Fin 2 → ℝ := ![1, 1]
    let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let wPrev : EuclideanSpace ℝ (Fin 2) := 0
    let ψ : EuclideanSpace ℝ (Fin 2) → EReal := 0
    let θ : ℝ≥0 := 1
    let Q := proxGenSubproblemObj ψ wPrev m η p
    0 < δ ∧ 0 < L ∧ 0 < η ∧ η ≤ δ / (3 * L) ∧ (∀ i, δ ≤ p i) ∧
      (θ : ℝ) = 1 / ramdaMaxDiag p ∧
      (∀ j ≥ 1,
        pgSolverIter ψ wPrev m (η⁻¹ • p) (pgEffectiveStep true θ) wPrev j =
          ((((-2 : ℝ) ^ j - 1) / 3 : ℝ) • m) ∧
        Q wPrev < Q (pgSolverIter ψ wPrev m (η⁻¹ • p) (pgEffectiveStep true θ) wPrev j)) ∧
      ∀ T₂ ≥ 1, ∀ εTol : ℝ,
        ¬ SatisfiesInexactSubproblem Q wPrev
            (pgSolverRun Q ψ true wPrev wPrev m (η⁻¹ • p) θ T₂ εTol) εTol := by
  intro δ L η p m wPrev ψ θ Q
  have hmax : ramdaMaxDiag p = 1 := by
    refine le_antisymm ?_ (by simpa [p] using le_ramdaMaxDiag p 0)
    rw [ramdaMaxDiag_def]
    exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> norm_num [p]
  have hiter : ∀ j : ℕ,
      pgSolverIter ψ wPrev m (η⁻¹ • p) (pgEffectiveStep true θ) wPrev j =
        ((((-2 : ℝ) ^ j - 1) / 3 : ℝ) • m) := by
    intro j
    induction j with
    | zero =>
      rw [pgSolverIter_zero]
      norm_num [wPrev]
    | succ k ih =>
      rw [pgSolverIter_def, TauCeti.proxGradIter_zero_regularizer_succ, ← pgSolverIter_def, ih]
      ext i
      fin_cases i
      · simp only [pgEffectiveStep_true, pgSmoothGrad_apply, diagLin_apply, Pi.smul_apply,
          smul_eq_mul, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, pow_succ]
        simp [wPrev, m, p, η, θ]
        ring
      · simp only [pgEffectiveStep_true, pgSmoothGrad_apply, diagLin_apply, Pi.smul_apply,
          smul_eq_mul, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
        simp [wPrev, m, p, η, θ]
  have hQ0 : Q wPrev = 0 := by
    dsimp only [Q, wPrev, ψ]
    simp
  have hgt : ∀ j ≥ 1,
      Q wPrev < Q (pgSolverIter ψ wPrev m (η⁻¹ • p) (pgEffectiveStep true θ) wPrev j) := by
    intro j hj
    rw [hQ0, hiter j]
    dsimp only [Q, wPrev, ψ]
    simp only [proxGenSubproblemObj_apply, proxGenSmoothPart_apply, Pi.zero_apply, add_zero,
      sub_zero, EReal.coe_pos]
    have hm1 : ⟪m, m⟫ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [m]
    have hm2 : ⟪m, diagLin p m⟫ = 1 := by
      rw [inner_diagLin_self, Fin.sum_univ_two]
      simp [m, p]
    rw [inner_smul_right, map_smul, inner_smul_left, inner_smul_right, hm1, hm2, conj_trivial]
    have h4 : ((-2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
      rw [← pow_mul, mul_comm j 2, pow_mul]
      norm_num
    have hpow : (4 : ℝ) ≤ (4 : ℝ) ^ j := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hj
    have hval : ((((-2 : ℝ) ^ j - 1) / 3 : ℝ) * 1 +
        1 / (2 * η) * ((((-2 : ℝ) ^ j - 1) / 3) * ((((-2 : ℝ) ^ j - 1) / 3) * 1))) =
        ((4 : ℝ) ^ j - 1) / 6 := by
      dsimp only [η]
      calc (((-2 : ℝ) ^ j - 1) / 3 * 1 +
            1 / (2 * (1 / 3)) * (((-2 : ℝ) ^ j - 1) / 3 * (((-2 : ℝ) ^ j - 1) / 3 * 1)))
          = (((-2 : ℝ) ^ j) ^ 2 - 1) / 6 := by ring
        _ = ((4 : ℝ) ^ j - 1) / 6 := by rw [h4]
    rw [hval]
    linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    fun i ↦ by fin_cases i <;> norm_num [p, δ], by rw [hmax]; norm_num [θ],
    fun j hj ↦ ⟨hiter j, hgt j hj⟩,
    fun T₂ hT₂ εTol ↦ not_satisfiesInexactSubproblem_pgSolverRun_of_forall_lt hT₂ hgt⟩

/-- **Case-1 erratum counterexample (`ramda.tex`:1526–1531, nonconvex mode)**: under the same
setup with `η = 1 / 6 ≤ δ / (3 * L)` and `isConvex = false` (`pgEffectiveStep false 1 = 1 / 2`),
the unscaled step size `θ = 1 / ramdaMaxDiag p` yields `Z j = (((-2 : ℝ) ^ j - 1) / 6) • m` and
strictly increases `Q` above `Q wPrev` for all `j ≥ 1`. -/
theorem alg_proxGen_unscaled_theta_counterexample_nonconvex :
    let δ : ℝ := 1
    let L : ℝ := 1
    let η : ℝ := 1 / 6
    let p : Fin 2 → ℝ := ![1, 1]
    let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let wPrev : EuclideanSpace ℝ (Fin 2) := 0
    let ψ : EuclideanSpace ℝ (Fin 2) → EReal := 0
    let θ : ℝ≥0 := 1
    let Q := proxGenSubproblemObj ψ wPrev m η p
    0 < δ ∧ 0 < L ∧ 0 < η ∧ η ≤ δ / (3 * L) ∧ (∀ i, δ ≤ p i) ∧
      (θ : ℝ) = 1 / ramdaMaxDiag p ∧
      (∀ j ≥ 1,
        pgSolverIter ψ wPrev m (η⁻¹ • p) (pgEffectiveStep false θ) wPrev j =
          ((((-2 : ℝ) ^ j - 1) / 6 : ℝ) • m) ∧
        Q wPrev < Q (pgSolverIter ψ wPrev m (η⁻¹ • p) (pgEffectiveStep false θ) wPrev j)) ∧
      ∀ T₂ ≥ 1, ∀ εTol : ℝ,
        ¬ SatisfiesInexactSubproblem Q wPrev
            (pgSolverRun Q ψ false wPrev wPrev m (η⁻¹ • p) θ T₂ εTol) εTol := by
  intro δ L η p m wPrev ψ θ Q
  have hmax : ramdaMaxDiag p = 1 := by
    refine le_antisymm ?_ (by simpa [p] using le_ramdaMaxDiag p 0)
    rw [ramdaMaxDiag_def]
    exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> norm_num [p]
  have hiter : ∀ j : ℕ,
      pgSolverIter ψ wPrev m (η⁻¹ • p) (pgEffectiveStep false θ) wPrev j =
        ((((-2 : ℝ) ^ j - 1) / 6 : ℝ) • m) := by
    intro j
    induction j with
    | zero =>
      rw [pgSolverIter_zero]
      norm_num [wPrev]
    | succ k ih =>
      rw [pgSolverIter_def, TauCeti.proxGradIter_zero_regularizer_succ, ← pgSolverIter_def, ih]
      ext i
      fin_cases i
      · simp only [pgEffectiveStep_false, NNReal.coe_div, NNReal.coe_ofNat, pgSmoothGrad_apply,
          diagLin_apply, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply, pow_succ]
        simp [wPrev, m, p, η, θ]
        ring
      · simp only [pgEffectiveStep_false, NNReal.coe_div, NNReal.coe_ofNat, pgSmoothGrad_apply,
          diagLin_apply, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.add_apply,
          PiLp.smul_apply]
        simp [wPrev, m, p, η, θ]
  have hQ0 : Q wPrev = 0 := by
    dsimp only [Q, wPrev, ψ]
    simp
  have hgt : ∀ j ≥ 1,
      Q wPrev < Q (pgSolverIter ψ wPrev m (η⁻¹ • p) (pgEffectiveStep false θ) wPrev j) := by
    intro j hj
    rw [hQ0, hiter j]
    dsimp only [Q, wPrev, ψ]
    simp only [proxGenSubproblemObj_apply, proxGenSmoothPart_apply, Pi.zero_apply, add_zero,
      sub_zero, EReal.coe_pos]
    have hm1 : ⟪m, m⟫ = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [m]
    have hm2 : ⟪m, diagLin p m⟫ = 1 := by
      rw [inner_diagLin_self, Fin.sum_univ_two]
      simp [m, p]
    rw [inner_smul_right, map_smul, inner_smul_left, inner_smul_right, hm1, hm2, conj_trivial]
    have h4 : ((-2 : ℝ) ^ j) ^ 2 = (4 : ℝ) ^ j := by
      rw [← pow_mul, mul_comm j 2, pow_mul]
      norm_num
    have hpow : (4 : ℝ) ≤ (4 : ℝ) ^ j := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hj
    have hval : ((((-2 : ℝ) ^ j - 1) / 6 : ℝ) * 1 +
        1 / (2 * η) * ((((-2 : ℝ) ^ j - 1) / 6) * ((((-2 : ℝ) ^ j - 1) / 6) * 1))) =
        ((4 : ℝ) ^ j - 1) / 12 := by
      dsimp only [η]
      calc (((-2 : ℝ) ^ j - 1) / 6 * 1 +
            1 / (2 * (1 / 6)) * (((-2 : ℝ) ^ j - 1) / 6 * (((-2 : ℝ) ^ j - 1) / 6 * 1)))
          = (((-2 : ℝ) ^ j) ^ 2 - 1) / 12 := by ring
        _ = ((4 : ℝ) ^ j - 1) / 12 := by rw [h4]
    rw [hval]
    linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    fun i ↦ by fin_cases i <;> norm_num [p, δ], by rw [hmax]; norm_num [θ],
    fun j hj ↦ ⟨hiter j, hgt j hj⟩,
    fun T₂ hT₂ εTol ↦ not_satisfiesInexactSubproblem_pgSolverRun_of_forall_lt hT₂ hgt⟩

/-- **Case-1 erratum counterexample (`ramda.tex`:547–549, Algorithm 1 line 5)**: passing unscaled
`εTol` instead of `εTol / α` to `pgSolverRun` on `ramdaScaledSubproblemObj` fails Eq. (7) for
`ramdaSubproblemObj` when `α > 1`. With `α = 2, εTol = 1 / 2, p = ![2, 4], w₀ = 0, v = 0,
wPrev = ![1, 0], T₂ = 1`, `pgSolverRun ... εTol` outputs `wHat = ![1 / 2, 0]`, which satisfies
`SatisfiesInexactSubproblem` for `ramdaScaledSubproblemObj` at `εTol` yet violates it for
`ramdaSubproblemObj` at `εTol` (unique subgradient norm `1 > 1 / 2`), whereas passing `εTol / α`
with `T₂ = 2` succeeds. -/
theorem alg_ramda_unscaled_tol_counterexample :
    let α : ℝ := 2
    let εTol : ℝ := 1 / 2
    let p : Fin 2 → ℝ := ![2, 4]
    let w₀ : EuclideanSpace ℝ (Fin 2) := 0
    let v : EuclideanSpace ℝ (Fin 2) := 0
    let wPrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let ψ : EuclideanSpace ℝ (Fin 2) → EReal := 0
    let θScaled : ℝ≥0 := 1 / 2
    let wHat := pgSolverRun (ramdaScaledSubproblemObj ψ α w₀ v p) ψ true
      wPrev w₀ (α⁻¹ • v) (α⁻¹ • p) θScaled 1 εTol
    let wRepaired := pgSolverRun (ramdaScaledSubproblemObj ψ α w₀ v p) ψ true
      wPrev w₀ (α⁻¹ • v) (α⁻¹ • p) θScaled 2 (εTol / α)
    (θScaled : ℝ) = 1 / ramdaMaxDiag (α⁻¹ • p) ∧
      wHat = WithLp.toLp 2 ![(1 / 2 : ℝ), 0] ∧
      SatisfiesInexactSubproblem (ramdaScaledSubproblemObj ψ α w₀ v p) wPrev wHat εTol ∧
      ¬ SatisfiesInexactSubproblem (ramdaSubproblemObj ψ α w₀ v p) wPrev wHat εTol ∧
      SatisfiesInexactSubproblem (ramdaSubproblemObj ψ α w₀ v p) wPrev wRepaired εTol := by
  intro α εTol p w₀ v wPrev ψ θScaled wHat wRepaired
  have hmax : ramdaMaxDiag (α⁻¹ • p) = 2 := by
    refine le_antisymm ?_ ?_
    · rw [ramdaMaxDiag_def]
      exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> norm_num [α, p]
    · simpa [α, p, show (2 : ℝ)⁻¹ * 4 = 2 from by norm_num] using le_ramdaMaxDiag (α⁻¹ • p) 1
  have hscaled_subdiff : ∀ z s : EuclideanSpace ℝ (Fin 2),
      s ∈ VariationalAnalysis.innerLimitingSubdiff (ramdaScaledSubproblemObj ψ α w₀ v p) z ↔
        s = ramdaScaledSmoothGrad α w₀ v p z := by
    intro z s
    have hsmooth := hasLipschitzGrad_ramdaScaledSmoothPart α w₀ v (p := p)
      (by norm_num : (0 : ℝ) ≤ 2) (fun i ↦ by fin_cases i <;> norm_num [α, p])
    rw [ramdaScaledSubproblemObj_def,
      VariationalAnalysis.mem_innerLimitingSubdiff_erealCompositeObj_iff_of_hasLipschitzGrad
        hsmooth,
      show ψ = (0 : EuclideanSpace ℝ (Fin 2) → EReal) from rfl,
      mem_innerLimitingSubdiff_zero_ereal_iff, sub_eq_zero]
  have hunscaled_subdiff : ∀ z s : EuclideanSpace ℝ (Fin 2),
      s ∈ VariationalAnalysis.innerLimitingSubdiff (ramdaSubproblemObj ψ α w₀ v p) z ↔
        s = ramdaSmoothGrad w₀ v p z := by
    intro z s
    have hsmooth := hasLipschitzGrad_pgSmoothPart w₀ v (p := p) (by norm_num : (0 : ℝ) ≤ 4)
      (fun i ↦ by fin_cases i <;> norm_num [p])
    have hobj : ramdaSubproblemObj ψ α w₀ v p =
        TauCeti.erealCompositeObj (pgSmoothPart w₀ v p) 0 := by
      ext x
      simp [ramdaSubproblemObj_apply, pgSmoothPart_def, ψ]
    rw [hobj,
      VariationalAnalysis.mem_innerLimitingSubdiff_erealCompositeObj_iff_of_hasLipschitzGrad
        hsmooth,
      mem_innerLimitingSubdiff_zero_ereal_iff, sub_eq_zero, pgSmoothGrad_def]
  let Z := pgSolverIter ψ w₀ (α⁻¹ • v) (α⁻¹ • p) (pgEffectiveStep true θScaled) wPrev
  have hZ1 : Z 1 = WithLp.toLp 2 ![(1 / 2 : ℝ), 0] := by
    dsimp only [Z, ψ]
    rw [pgSolverIter_def, TauCeti.proxGradIter_zero_regularizer_succ, TauCeti.proxGradIter_zero]
    ext i
    fin_cases i <;>
      simp [pgSmoothGrad_apply, diagLin_apply, wPrev, w₀, v, p, α, θScaled]
    norm_num
  have hZ2 : Z 2 = WithLp.toLp 2 ![(1 / 4 : ℝ), 0] := by
    have h1 : pgSolverIter (0 : EuclideanSpace ℝ (Fin 2) → EReal)
        w₀ (α⁻¹ • v) (α⁻¹ • p) (pgEffectiveStep true θScaled) wPrev 1 =
        WithLp.toLp 2 ![(1 / 2 : ℝ), 0] := hZ1
    dsimp only [Z, ψ]
    rw [pgSolverIter_def, TauCeti.proxGradIter_zero_regularizer_succ, ← pgSolverIter_def, h1]
    ext i
    fin_cases i <;>
      simp [pgSmoothGrad_apply, diagLin_apply, w₀, v, p, α, θScaled]
    norm_num
  have hsat1 : SatisfiesInexactSubproblem (ramdaScaledSubproblemObj ψ α w₀ v p)
      wPrev (Z 1) εTol := by
    rw [satisfiesInexactSubproblem_iff]
    refine ⟨⟨ramdaScaledSmoothGrad α w₀ v p (Z 1), (hscaled_subdiff _ _).2 rfl, ?_⟩, ?_⟩
    · have hsq : ‖ramdaScaledSmoothGrad α w₀ v p (Z 1)‖ ^ 2 = εTol ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hZ1]
        simp [ramdaScaledSmoothGrad_apply, diagLin_apply, w₀, v, p, α, εTol]
      have habs := sq_le_sq.1 hsq.le
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by norm_num [εTol])] at habs
    · simp only [ramdaScaledSubproblemObj_apply, ramdaScaledSmoothPart_apply, ψ, Pi.zero_apply,
        add_zero, EReal.coe_le_coe_iff]
      rw [hZ1, inner_diagLin_self, inner_diagLin_self, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [wPrev, w₀, v, p, α]
      norm_num
  have hwHat_eq : wHat = WithLp.toLp 2 ![(1 / 2 : ℝ), 0] := by
    obtain ⟨j, hj1, hj2, heq⟩ := pgSolverRun_exists_iter_ge_one
      (Q := ramdaScaledSubproblemObj ψ α w₀ v p) (ψ := ψ) (isConvex := true)
      (z₀ := wPrev) (wAnchor := w₀) (v := α⁻¹ • v) (p := α⁻¹ • p) (θ := θScaled)
      (εHat := εTol) (T₂ := 1) le_rfl
    have hj : j = 1 := by omega
    rw [hj] at heq
    exact heq.trans hZ1
  have hfail_unscaled :
      ¬ SatisfiesInexactSubproblem (ramdaSubproblemObj ψ α w₀ v p) wPrev wHat εTol := by
    intro hsat
    rw [satisfiesInexactSubproblem_iff] at hsat
    obtain ⟨⟨s, hs_mem, hs_norm⟩, _⟩ := hsat
    rw [hunscaled_subdiff, hwHat_eq] at hs_mem
    have hsq : ‖s‖ ^ 2 = 1 := by
      rw [hs_mem, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [ramdaSmoothGrad_apply, diagLin_apply, w₀, v, p]
    have hnorm : ‖s‖ = 1 := (sq_eq_one_iff.1 hsq).resolve_right (by linarith [norm_nonneg s])
    dsimp only [εTol] at hs_norm
    linarith
  have hsat2 : SatisfiesInexactSubproblem (ramdaScaledSubproblemObj ψ α w₀ v p)
      wPrev (Z 2) (εTol / α) := by
    rw [satisfiesInexactSubproblem_iff]
    refine ⟨⟨ramdaScaledSmoothGrad α w₀ v p (Z 2), (hscaled_subdiff _ _).2 rfl, ?_⟩, ?_⟩
    · have hsq : ‖ramdaScaledSmoothGrad α w₀ v p (Z 2)‖ ^ 2 = (εTol / α) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hZ2]
        simp [ramdaScaledSmoothGrad_apply, diagLin_apply, w₀, v, p, α, εTol]
        norm_num
      have habs := sq_le_sq.1 hsq.le
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by norm_num [εTol, α])] at habs
    · simp only [ramdaScaledSubproblemObj_apply, ramdaScaledSmoothPart_apply, ψ, Pi.zero_apply,
        add_zero, EReal.coe_le_coe_iff]
      rw [hZ2, inner_diagLin_self, inner_diagLin_self, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [wPrev, w₀, v, p, α]
      norm_num
  have hsat_rep_scaled : SatisfiesInexactSubproblem (ramdaScaledSubproblemObj ψ α w₀ v p)
      wPrev wRepaired (εTol / α) :=
    pgSolverRun_satisfies_of_exists ⟨2, by omega, le_rfl, hsat2⟩
  refine ⟨by rw [hmax]; norm_num [θScaled], hwHat_eq, ?_, hfail_unscaled,
    satisfiesInexactSubproblem_ramda_of_scaled (by norm_num [α]) hsat_rep_scaled⟩
  rwa [hwHat_eq, ← hZ1]

/-- **Case-1 erratum counterexample (`ramda.tex`:1174, 1179, 1183, Appendix B)**:
(1) `bar Q = ramdaScaledSubproblemObj` is `(εStab / α)`-strongly convex rather than `εStab`-strongly
convex (`ramda.tex`:1174): for `α = 2, εStab = 1, p = ![1, 1], z = ![1, 0]`, `∀ i, εStab ≤ p i` yet
`ramdaScaledSmoothPart` violates `εStab`-strong convexity (`1 / 4 < 1 / 2`), and with
`L = ramdaMaxDiag (α⁻¹ • p) = 1 / 2`, the contraction factor `1 - εStab / L = -1 < 0` in
`\label{eq:norm2}` (`ramda.tex`:1183) becomes negative;
(2) `\label{eq:norm1}` (`ramda.tex`:1179) omits the exponent `2` on `‖Z^{j+1} - Z^j‖`: for
`L = 1, p = ![1, 1], z₀ = ![1 / 2, 0], θ = 1`, one PG step gives `Z 1 = 0` and
`Q̄(Z 0) - Q̄(Z 1) = 1 / 8 < 1 / 4 = (L / 2) * ‖Z 1 - Z 0‖`. -/
theorem appB_strong_convexity_and_unsquared_step_counterexamples :
    let α : ℝ := 2
    let εStab : ℝ := 1
    let p₁ : Fin 2 → ℝ := ![1, 1]
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let Z1 := pgSolverIter (0 : EuclideanSpace ℝ (Fin 2) → EReal) 0 0 p₁ 1 z₀ 1
    (∀ i, εStab ≤ p₁ i) ∧
      ramdaScaledSmoothPart α 0 0 p₁ z = 1 / 4 ∧
      ramdaScaledSmoothPart α 0 0 p₁ z <
        ramdaScaledSmoothPart α 0 0 p₁ 0 +
          ⟪ramdaScaledSmoothGrad α 0 0 p₁ 0, z - 0⟫ + (εStab / 2) * ‖z - 0‖ ^ 2 ∧
      (let L := ramdaMaxDiag (α⁻¹ • p₁);
        (L / 2) * (1 - εStab / L) ^ 1 * ‖z - 0‖ ^ 2 < 0) ∧
      Z1 = 0 ∧
      TauCeti.compositeObj (pgSmoothPart 0 0 p₁) 0 z₀ -
          TauCeti.compositeObj (pgSmoothPart 0 0 p₁) 0 Z1 <
        ((1 : ℝ) / 2) * ‖Z1 - z₀‖ := by
  intro α εStab p₁ z z₀ Z1
  have hval : ramdaScaledSmoothPart α 0 0 p₁ z = 1 / 4 := by
    rw [ramdaScaledSmoothPart_apply, sub_zero, smul_zero, inner_zero_left, zero_add,
      inner_diagLin_self, Fin.sum_univ_two]
    norm_num [α, p₁, z]
  have hznorm : ‖z - 0‖ ^ 2 = 1 := by
    rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [z]
  have hmax : ramdaMaxDiag (α⁻¹ • p₁) = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [ramdaMaxDiag_def]
      exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by
        fin_cases i <;> norm_num [α, p₁]
    · simpa [α, p₁, show (2 : ℝ)⁻¹ * 1 = 1 / 2 from by norm_num] using
        le_ramdaMaxDiag (α⁻¹ • p₁) 0
  have hZ1 : Z1 = 0 := by
    dsimp only [Z1]
    rw [pgSolverIter_def, TauCeti.proxGradIter_zero_regularizer_succ, TauCeti.proxGradIter_zero]
    ext i
    fin_cases i <;> simp [pgSmoothGrad_apply, diagLin_apply, p₁, z₀]
  have hz₀norm : ‖Z1 - z₀‖ = 1 / 2 := by
    have hsq : ‖Z1 - z₀‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [hZ1, zero_sub, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [z₀]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 hsq
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [p₁, εStab], hval, ?_, ?_, hZ1, ?_⟩
  · have hz0 : ramdaScaledSmoothPart α 0 0 p₁ 0 = 0 := by
      rw [ramdaScaledSmoothPart_apply, sub_zero, smul_zero, inner_zero_left, map_zero,
        inner_zero_right, mul_zero, add_zero]
    have hg0 : ramdaScaledSmoothGrad α 0 0 p₁ 0 = 0 := by
      rw [ramdaScaledSmoothGrad_apply, sub_zero, smul_zero, map_zero, add_zero]
    rw [hval, hz0, hg0, inner_zero_left, zero_add, zero_add, hznorm]
    norm_num [εStab]
  · dsimp only
    rw [hmax, hznorm]
    norm_num [εStab]
  · have hp0 : pgSmoothPart 0 0 p₁ 0 = 0 := by
      rw [pgSmoothPart_apply, sub_zero, inner_zero_left, map_zero, inner_zero_right,
        mul_zero, add_zero]
    have hpz₀ : pgSmoothPart 0 0 p₁ z₀ = 1 / 8 := by
      rw [pgSmoothPart_apply, sub_zero, inner_zero_left, zero_add, inner_diagLin_self,
        Fin.sum_univ_two]
      norm_num [p₁, z₀]
    rw [TauCeti.compositeObj_zero_right, TauCeti.compositeObj_zero_right, hz₀norm, hZ1, hp0, hpz₀]
    norm_num

end ErrataCounterexamples

end Papers.arxiv_2403_14398
